import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 61026184060943) (lf 14832804051) (lf 3326251)) (node (lf 5570256915) (lf 16443187381) (lf 8389369947) (lf 133051108442136)) (node (lf 121506572230805) (lf 106115557187765) (lf 9150666052579048063176) (lf 548918)) (node (lf 811043) (lf 14564335817) (lf 112434528969722038816768052) (lf 16108003440))) (node (node (lf 110511187435657) (lf 26941189365777) (lf 119311441748167) (lf 3211591)) (node (lf 118208171548823) (lf 66524279136297) (lf 6376087583) (lf 131951865233436)) (node (lf 3468267126628559306766) (lf 4228309023) (lf 68727060930667) (lf 15369453626)) (node (lf 15503532199) (lf 14832738507) (lf 16712016089) (lf 133057014022256))) (node (node (lf 17043571204107) (lf 97318524493969) (lf 5973385241) (lf 3187075)) (node (lf 119307817394313) (lf 1531963) (lf 133056612303075) (lf 131951999451166)) (node (lf 18144022437905) (lf 581699) (lf 62129856946257) (lf 136352327729216)) (node (lf 58827831877675) (lf 7583965261) (lf 68727329235005) (lf 58827831877675))) (node (node (lf 97316510998665) (lf 92487031301390908245950482) (lf 51133398278171) (lf 133050571571216)) (node (lf 50029859659787) (lf 102816283967642) (lf 128108608413863) (lf 11677384750)) (node (lf 88521357631633) (lf 1646791) (lf 549502933931933746) (lf 133055269191766)) (node (lf 7315267629) (lf 63228026216531) (lf 3162371) (lf 7315267629)))) (node (node (node (lf 1630345) (lf 4058562945784431820814) (lf 16443449557) (lf 3211577)) (node (lf 117108525703317) (lf 31339772698647) (lf 6241820701) (lf 10469269532)) (node (lf 103914386137229) (lf 103916399599773) (lf 1925227) (lf 1876022)) (node (lf 1482921) (lf 8560262142083443769480) (lf 1117027414004498612) (lf 16644874360))) (node (node (lf 2885804043) (lf 35737416622097) (lf 118761685926086) (lf 3342667)) (node (lf 1253401) (lf 66524816023577) (lf 51683221241888) (lf 10603487262)) (node (lf 88521357615247) (lf 35737953509409) (lf 132507057873069) (lf 133053390143546)) (node (lf 3825541159) (lf 15906513101) (lf 8389615723) (lf 16241361010))) (node (node (lf 11745239183) (lf 132503030849681) (lf 136903762043093) (lf 86871082516496)) (node (lf 7969822190145161576596) (lf 67623924883483) (lf 958565) (lf 11677319203)) (node (lf 2214846481) (lf 11953940565911115726914) (lf 16175177961) (lf 15435874371)) (node (lf 90068884532266470469812234) (lf 7583965201) (lf 563017030879117372) (lf 90068884532266470469812234))) (node (node (lf 114910844690577) (lf 16241819827) (lf 4501428942383386017818) (lf 86871619387416)) (node (lf 102815008792731) (lf 35738222026781) (lf 1044962122311188646) (lf 117659421818926)) (node (lf 106113677910161) (lf 15503909063) (lf 134706483585203) (lf 15369715802)) (node (lf 11611234445) (lf 133605361361107) (lf 3326211) (lf 11611234445)))) (node (node (node (lf 1368215) (lf 97318524477583) (lf 9003002018649834406036) (lf 3350935)) (node (lf 1237015) (lf 279253966913847318) (lf 121510733455517) (lf 105563585773596)) (node (lf 8117414157133615939732) (lf 4362592315) (lf 130307900334283) (lf 16241279030)) (node (lf 1876149) (lf 15772262603) (lf 66528306077785) (lf 131956831289446))) (node (node (lf 5033517067) (lf 62126769446957) (lf 118211594469526) (lf 3228003)) (node (lf 84122774184073) (lf 136901614280857) (lf 1859683) (lf 105563719991326)) (node (lf 87971601793166) (lf 292768064398032928) (lf 7584211051) (lf 117660629778496)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 8255332443) (lf 15637749927))) (node (node (lf 11745239183) (lf 8855301943827363070096) (lf 136903762043033) (lf 105562780467216)) (node (lf 1269787) (lf 4501284809600976371738) (lf 2007269) (lf 14362001443)) (node (lf 35736342732817) (lf 1745101) (lf 16175145169) (lf 16643981379)) (node (lf 129205167055019) (lf 14027399313) (lf 909407) (lf 129205167055019))) (node (node (lf 7674638256168252850316) (lf 7852204085) (lf 120960977617098) (lf 105563317338136)) (node (lf 102265185861787) (lf 68723570860061) (lf 66528037642343) (lf 126455514972206)) (node (lf 106113677861009) (lf 1646665) (lf 134156727763122) (lf 133055537627226)) (node (lf 12684992653) (lf 133055538430163) (lf 3195173) (lf 12684992653)))) (node (node (node (lf 10268844169) (lf 96768768655502) (lf 423386749323591750) (lf 3260741)) (node (lf 30238650327059) (lf 66524279136309) (lf 778331) (lf 10469810204)) (node (lf 1302559) (lf 4228341815) (lf 129758144512170) (lf 12482797626)) (node (lf 56628540203047) (lf 5436448843) (lf 66528238829624) (lf 131957099724906))) (node (node (lf 112711552966797) (lf 106114751783085) (lf 8120901719) (lf 3285391)) (node (lf 119309428007063) (lf 1116998273120764072) (lf 106994141370980030466244642) (lf 10604027934)) (node (lf 18144022470681) (lf 12953526449) (lf 7449960495) (lf 126456722931776)) (node (lf 15637881001) (lf 13960298638) (lf 8255135803) (lf 15637881001))) (node (node (lf 11745353871) (lf 63225878454323) (lf 977398781112287384) (lf 15369109520)) (node (lf 50031738724379) (lf 102816351084699) (lf 495453140528414758) (lf 16107044899)) (node (lf 2214797329) (lf 1630279) (lf 1085497268139327664) (lf 15369683030)) (node (lf 1417261) (lf 1080978823225868432) (lf 2040049) (lf 1417261))) (node (node (lf 1812127763) (lf 12148170901) (lf 120410617757850) (lf 15369175064)) (node (lf 1286173) (lf 68723839311917) (lf 132506789404873) (lf 136351119769646)) (node (lf 864779649611399312) (lf 5436416009) (lf 68727597867123) (lf 15436914790)) (node (lf 26941189349415) (lf 6241853525) (lf 3309863) (lf 26941189349415))))) (node (node (node (node (lf 1171593) (lf 61026049777679) (lf 16443416787) (lf 3244337)) (node (lf 5570453523) (lf 16443220149) (lf 6241869853) (lf 136349643374616)) (node (lf 103914386186381) (lf 106115557187757) (lf 8855486620552901755048) (lf 14362001462)) (node (lf 434221) (lf 15638077641) (lf 136905641320661) (lf 16241279077))) (node (node (lf 900812294652559497) (lf 62125695688749) (lf 119311441748119) (lf 3342663)) (node (lf 14429659287) (lf 66524279136281) (lf 6376054815) (lf 133051376877596)) (node (lf 3468267126628559273998) (lf 4228243487) (lf 68726792233005) (lf 126456320278586)) (node (lf 15503581351) (lf 15906480331) (lf 16712016057) (lf 136355548954736))) (node (node (lf 25840603766799) (lf 132503030849705) (lf 8120901705) (lf 3219847)) (node (lf 119309428007049) (lf 67624059232283) (lf 827491) (lf 133051511095326)) (node (lf 35736342749209) (lf 614467) (lf 62129856946225) (lf 12885917760)) (node (lf 58827831894059) (lf 5436448785) (lf 563017031416119388) (lf 58827831894059))) (node (node (lf 114910844559501) (lf 92487031319405306755432466) (lf 4501428942933745877066) (lf 136349106503696)) (node (lf 50031738740763) (lf 1548349) (lf 127008828350631) (lf 102266258800686)) (node (lf 106113677910173) (lf 127008023060679) (lf 549502933931802674) (lf 136353804124246)) (node (lf 7315365933) (lf 102157552558725185994768402) (lf 3187075) (lf 7315365933)))) (node (node (node (lf 1237135) (lf 4058562945234340462606) (lf 14564368533) (lf 3277113)) (node (lf 98966516727957) (lf 30239992635415) (lf 8389369933) (lf 95667980976156)) (node (lf 121508719730829) (lf 106115557138589) (lf 4501501009324950700106) (lf 15435874358)) (node (lf 1876137) (lf 1663051) (lf 1103514964915290292) (lf 1015909))) (node (node (lf 5033287691) (lf 62126769446959) (lf 118761685926038) (lf 3162451)) (node (lf 31338296188951) (lf 94300641436780481642561560) (lf 51683221176352) (lf 95668115193886)) (node (lf 720663361889681550) (lf 292768064666533936) (lf 130307900154029) (lf 136351925076026)) (node (lf 3825606697) (lf 14027432077) (lf 8389615707) (lf 16644014200))) (node (node (lf 1187983) (lf 106114751766673) (lf 119311441764505) (lf 95667175669776)) (node (lf 7969822186296669536392) (lf 4501284810151336230954) (lf 1876195) (lf 442403)) (node (lf 4362346527) (lf 1679561) (lf 16175177937) (lf 15704342595)) (node (lf 102816082665643) (lf 16174948557) (lf 1007727) (lf 102816082665643))) (node (node (lf 6493974569610265067656) (lf 1482805) (lf 121510733439179) (lf 95667712540696)) (node (lf 120407194837147) (lf 68723839311931) (lf 127558852591782) (lf 119858445107246)) (node (lf 88521223381137) (lf 1761479) (lf 133605898215603) (lf 126458467762266)) (node (lf 15906218155) (lf 133605361377491) (lf 3350935) (lf 15906218155)))) (node (node (node (lf 1630359) (lf 792729753094504590) (lf 1761367) (lf 3178821)) (node (lf 30238650343447) (lf 279253416822489110) (lf 121510733389981) (lf 10469531676)) (node (lf 8117414157133615939724) (lf 4362592311) (lf 130307900137643) (lf 16643981366)) (node (lf 125356406571176) (lf 129207314784459) (lf 66528305946681) (lf 133056342933606))) (node (node (lf 42333143965709) (lf 62126769446953) (lf 1777753) (lf 3342691)) (node (lf 101715094462613) (lf 106115288604825) (lf 63229100089443) (lf 10603749406)) (node (lf 87971601760398) (lf 12953559225) (lf 7584211047) (lf 119859653066816)) (node (lf 12416589993) (lf 14027415751) (lf 8255332411) (lf 12416589993))) (node (node (lf 11745353871) (lf 1466419) (lf 136903762026649) (lf 9664225296)) (node (lf 17044376608779) (lf 103916399648939) (lf 1892455) (lf 14630469667)) (node (lf 2214830097) (lf 1876173) (lf 16175145137) (lf 1015875)) (node (lf 102266259734699) (lf 16174948497) (lf 909375) (lf 102266259734699))) (node (node (lf 7674638256168252850312) (lf 7852236853) (lf 120960977617050) (lf 10201096216)) (node (lf 119857371906203) (lf 35738221977629) (lf 66527500755017) (lf 128654538260526)) (node (lf 725166411895472272) (lf 5436416071) (lf 1099011914909499570) (lf 136354072559706)) (node (lf 15906349229) (lf 133055538446547) (lf 3227941) (lf 15906349229)))) (node (node (node (lf 11342651529) (lf 96218677297294) (lf 423386749323591702) (lf 3293509)) (node (lf 47830836371475) (lf 35737953558569) (lf 778327) (lf 15369207836)) (node (lf 18144022454287) (lf 4228341807) (lf 129758144315562) (lf 117660227125306)) (node (lf 10847144907794660253730) (lf 6241787981) (lf 66527433523256) (lf 133056611369066))) (node (node (lf 112161729937549) (lf 97318524526737) (lf 5973401625) (lf 3342703)) (node (lf 101715094446217) (lf 1116998273120764056) (lf 133606435250403) (lf 15369224222)) (node (lf 18144022470673) (lf 12953526433) (lf 7449927727) (lf 128655746220096)) (node (lf 8560118009301034123400) (lf 13960265870) (lf 68727732084829) (lf 8560118009301034123400))) (node (node (lf 1187857) (lf 32439284424723) (lf 1117012018962432152) (lf 126453501706256)) (node (lf 32437673615379) (lf 103366643826858) (lf 495453140528185382) (lf 16241279011)) (node (lf 4362346521) (lf 1468229558448218178) (lf 1990771) (lf 126458199326806)) (node (lf 3288703019) (lf 1728595) (lf 2040001) (lf 3288703019))) (node (node (lf 3422740499) (lf 16443154611) (lf 1810525) (lf 126454038577176)) (node (lf 3394471143134332141580) (lf 68723839311901) (lf 132506789404841) (lf 11677958190)) (node (lf 319523) (lf 14027399367) (lf 68727329415253) (lf 15704342629)) (node (lf 26941189349391) (lf 7852466261) (lf 3162411) (lf 26941189349391))))) (node (node (node (node (lf 1237129) (lf 4058562945784431853606) (lf 14295916693) (lf 3309875)) (node (lf 10182981059645553156114) (lf 16443154581) (lf 68725718605853) (lf 10201563160)) (node (lf 103914654638221) (lf 106115557187741) (lf 9150634525732254580904) (lf 14630469686)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 136905641320629) (lf 16242221170))) (node (node (lf 2885787659) (lf 35737416622121) (lf 119311441649815) (lf 3195211)) (node (lf 14429708439) (lf 66524816023605) (lf 6241853473) (lf 136349911810076)) (node (lf 3468267126078467915790) (lf 1581121) (lf 110016382146554406048989228) (lf 128655343566906)) (node (lf 1384489) (lf 13758980237) (lf 1121530463204868280) (lf 16107143280))) (node (node (lf 25840603750411) (lf 106114751783057) (lf 5973286937) (lf 83572547584016)) (node (lf 6789122479188201341064) (lf 32439015923739) (lf 860261) (lf 136350046027806)) (node (lf 2214846489) (lf 680003) (lf 62129856716849) (lf 14362001475)) (node (lf 90067113590792198824411146) (lf 7583965257) (lf 563017031416119356) (lf 90067113590792198824411146))) (node (node (lf 97317584773257) (lf 133603213615283) (lf 4501428942933745877018) (lf 9664692240)) (node (lf 50031738707987) (lf 35738222026805) (lf 127558852821190) (lf 105564793733166)) (node (lf 88521357598865) (lf 14430052551) (lf 549502383035138098) (lf 14362312790)) (node (lf 11879686315) (lf 120410953392339) (lf 3195139) (lf 11879686315)))) (node (node (node (lf 1368207) (lf 97318524510375) (lf 16443482325) (lf 3309881)) (node (lf 116560313385109) (lf 279253966913945638) (lf 6241755165) (lf 10469425180)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 4501501009324950700074) (lf 15704342582)) (node (lf 1482925) (lf 12175328511995280900106) (lf 1117027413064843444) (lf 1876092))) (node (node (lf 2885902347) (lf 62125695688721) (lf 972895731106496662) (lf 3318163)) (node (lf 3246879176145877778452) (lf 106115288703129) (lf 51682952740896) (lf 10603642910)) (node (lf 720663361889681550) (lf 292768064666533920) (lf 132507057627309) (lf 12483264570)) (node (lf 11879653543) (lf 15906611405) (lf 8389615675) (lf 11879653543))) (node (node (lf 96217938927759) (lf 106114751733905) (lf 136903762043081) (lf 9664118800)) (node (lf 7969822190145161576584) (lf 4501284810151336230938) (lf 1908965) (lf 12482723875)) (node (lf 35736342732825) (lf 1745097) (lf 16175177905) (lf 16107044931)) (node (lf 129204361732267) (lf 14027432081) (lf 1007711) (lf 129204361732267))) (node (node (lf 7674566190327676371080) (lf 3825639475) (lf 121510733439131) (lf 10200989720)) (node (lf 120409073885339) (lf 68723570860085) (lf 127008761233574) (lf 11677769774)) (node (lf 106113677893785) (lf 1892551) (lf 134156727894226) (lf 128657491050586)) (node (lf 12685025453) (lf 119861130461395) (lf 3178773) (lf 12685025453)))) (node (node (node (lf 1630375) (lf 96768768688294) (lf 48934106587207) (lf 3195205)) (node (lf 47830836387863) (lf 1515577) (lf 121510666272924) (lf 117658213859356)) (node (lf 8117414155484147122316) (lf 4362592303) (lf 129207851638955) (lf 1015862)) (node (lf 1368103) (lf 15772377291) (lf 66528238960728) (lf 136354877866086))) (node (node (lf 95118293082253) (lf 62126769446929) (lf 5973401685) (lf 3309933)) (node (lf 119307817394327) (lf 136902151184537) (lf 106993846205060452603936802) (lf 117658348077086)) (node (lf 87421510402190) (lf 12953559217) (lf 7584210991) (lf 12885729344)) (node (lf 11879653513) (lf 13960298694) (lf 8255266907) (lf 11879653513))) (node (node (lf 1302671) (lf 32439284441139) (lf 136903761928345) (lf 117657408552976)) (node (lf 32437673631771) (lf 103916399648923) (lf 61029942616163) (lf 15435874339)) (node (lf 4362346525) (lf 1876181) (lf 132506789224625) (lf 119861129461846)) (node (lf 128654538801323) (lf 132505178579089) (lf 778303) (lf 128654538801323))) (node (node (lf 7674638256168252833928) (lf 12416622771) (lf 120960977551514) (lf 117657945423896)) (node (lf 119859250954395) (lf 68723839311925) (lf 66527500754985) (lf 131953073193006)) (node (lf 864779649745649808) (lf 5973286983) (lf 133605831098546) (lf 14630748250)) (node (lf 15906218125) (lf 1744981) (lf 3309861) (lf 15906218125)))) (node (node (node (lf 13490135177) (lf 1450033) (lf 423386749323493398) (lf 3342661)) (node (lf 47832447049751) (lf 35737953558553) (lf 778271) (lf 126454307012636)) (node (lf 17044242358287) (lf 4228341791) (lf 129207784521898) (lf 119859250413626)) (node (lf 11745435815) (lf 7315529805) (lf 16712114393) (lf 136355146301546))) (node (node (lf 112161730035853) (lf 132503030849709) (lf 66526426882073) (lf 3309941)) (node (lf 119309428007061) (lf 1116994424494424216) (lf 128658297356515) (lf 126454441230366)) (node (lf 35736342749213) (lf 12953460897) (lf 13503521126143666995246) (lf 131954281152576)) (node (lf 1400875) (lf 13557612686) (lf 68727732084797) (lf 1400875))) (node (node (lf 97316511015053) (lf 63225878470707) (lf 1117012018828214424) (lf 128652524994576)) (node (lf 50029859659795) (lf 103366643826842) (lf 495452590436827174) (lf 16643981347)) (node (lf 4362346513) (lf 14430052551) (lf 64329148424243) (lf 128657222615126)) (node (lf 4094009387) (lf 63227757764691) (lf 1974465) (lf 4094009387))) (node (node (lf 5570224147) (lf 12685090997) (lf 6241869909) (lf 128653061865496)) (node (lf 86322065875085) (lf 68723570745373) (lf 136904835915977) (lf 12482723894)) (node (lf 352291) (lf 14564270279) (lf 68727597867093) (lf 15705350250)) (node (lf 26941189316623) (lf 6241820693) (lf 3244331) (lf 26941189316623))))) (node (node (node (node (lf 1368201) (lf 4058562945784431853582) (lf 14832836821) (lf 3326259)) (node (lf 99516339658901) (lf 9002857885867424759956) (lf 8389369941) (lf 86871887822876)) (node (lf 121508719763613) (lf 103916399665309) (lf 9150666052578913616040) (lf 827446)) (node (lf 1417385) (lf 15638012041) (lf 134706483601589) (lf 16643981413))) (node (node (lf 1812062219) (lf 62125695688745) (lf 118211661586583) (lf 3244363)) (node (lf 117658348617879) (lf 66524816023593) (lf 51683221241936) (lf 10469998620)) (node (lf 88521357615255) (lf 35738222010417) (lf 132507057873101) (lf 131953878499386)) (node (lf 3288670247) (lf 14832771277) (lf 8389615731) (lf 136355683172466))) (node (node (lf 10671497359) (lf 132504104607919) (lf 8120901657) (lf 85771570872336)) (node (lf 7969714099905612644488) (lf 67623924949019) (lf 893029) (lf 10604216350)) (node (lf 35736342749201) (lf 811075) (lf 62129722499121) (lf 14630469699)) (node (lf 90068884478223274941366282) (lf 5436416017) (lf 563017031415988284) (lf 90068884478223274941366282))) (node (node (lf 114910844559497) (lf 12483723443) (lf 4501428942933745811482) (lf 85772107743256)) (node (lf 50031738707979) (lf 35738222026797) (lf 127558852821158) (lf 11677491246)) (node (lf 106113677910169) (lf 15503794375) (lf 134706483716307) (lf 14630559834)) (node (lf 12684992683) (lf 133605092925651) (lf 3293443) (lf 12684992683)))) (node (node (node (lf 1630351) (lf 97318524510351) (lf 14832803989) (lf 3309885)) (node (lf 116560313417877) (lf 279253966913945622) (lf 8389369885) (lf 102265050841116)) (node (lf 8117288054694580748428) (lf 864795044384964764) (lf 4501501008774590709802) (lf 16107044918)) (node (lf 1876141) (lf 14698520779) (lf 2039929) (lf 128658296356966))) (node (node (lf 5033385995) (lf 35737416605713) (lf 118761685827734) (lf 3162467)) (node (lf 3246879176145877778440) (lf 136902151184565) (lf 50583441113120) (lf 102265185058846)) (node (lf 87971601793174) (lf 292768064666468384) (lf 1080994217999302828) (lf 12885450816)) (node (lf 12416524455) (lf 14832738445) (lf 8255332459) (lf 12416524455))) (node (node (lf 10671497359) (lf 8855234388183685070992) (lf 119311441666201) (lf 102264245534736)) (node (lf 7969822190145161560200) (lf 4501284810151336165402) (lf 1941733) (lf 12885426211)) (node (lf 2214830105) (lf 1876169) (lf 132507057660081) (lf 16241279043)) (node (lf 129205167038635) (lf 16174948553) (lf 1007679) (lf 129205167038635))) (node (node (lf 7674638247921714299016) (lf 4094107701) (lf 120410684874907) (lf 102264782405656)) (node (lf 120409073901723) (lf 68723570860077) (lf 1908841) (lf 15369355310)) (node (lf 106113677893777) (lf 15503909063) (lf 134156727894194) (lf 131956025983066)) (node (lf 15906250925) (lf 133055269994707) (lf 3178789) (lf 15906250925)))) (node (node (node (lf 891803995751956616) (lf 96768768688270) (lf 48934106587159) (lf 3227973)) (node (lf 47832447000599) (lf 35737953558581) (lf 121510263619740) (lf 119857237147676)) (node (lf 8117414157133615890572) (lf 4362592287) (lf 129758144512202) (lf 105565599039546)) (node (lf 30239724216359) (lf 128657491853515) (lf 66528238960696) (lf 15436054630))) (node (node (lf 112710479126669) (lf 91882494649641645356941328) (lf 5973401673) (lf 3211631)) (node (lf 119307280507017) (lf 136901614182553) (lf 106994141352965631956762658) (lf 119857371365406)) (node (lf 1318945) (lf 12953559201) (lf 7449960551) (lf 15369502784)) (node (lf 15637815465) (lf 114362766901390) (lf 8255266875) (lf 15637815465))) (node (node (lf 1433743) (lf 63225610018867) (lf 1117012018962530504) (lf 119856431841296)) (node (lf 50029859676187) (lf 103916399583387) (lf 495453140528414790) (lf 15704342563)) (node (lf 35736342700049) (lf 125358554317000) (lf 16174948529) (lf 14362124374)) (node (lf 128655344107691) (lf 132505178546321) (lf 67077592039486) (lf 128655344107691))) (node (node (lf 1812111379) (lf 12685058227) (lf 990912328639266970) (lf 119856968712216)) (node (lf 119859250970779) (lf 35738221912093) (lf 136905372803303) (lf 133052584837166)) (node (lf 864779649745617040) (lf 5973352521) (lf 2007157) (lf 15435874405)) (node (lf 1433647) (lf 6241820755) (lf 3326245) (lf 1433647)))) (node (node (node (lf 92919001391241) (lf 35737416622125) (lf 423386199232135190) (lf 3162439)) (node (lf 10671562903) (lf 66524816023607) (lf 6376087639) (lf 128653330300956)) (node (lf 3468267126628559306774) (lf 4228309039) (lf 1941613) (lf 12483076154)) (node (lf 127005338443943) (lf 14027432139) (lf 136905641238745) (lf 15704490090))) (node (node (lf 1171471) (lf 106114751783081) (lf 8120901717) (lf 3252619)) (node (lf 101715631349897) (lf 1116998273120665752) (lf 133056343867619) (lf 128653464518686)) (node (lf 2214846493) (lf 869298094524989600) (lf 1974385) (lf 133053792796736)) (node (lf 32438747504683) (lf 1712209) (lf 68727329366109) (lf 32438747504683))) (node (node (lf 97316511015049) (lf 63225610002451) (lf 1794139) (lf 131951059927056)) (node (lf 32437673615371) (lf 103366643761306) (lf 128108608643271) (lf 1015843)) (node (lf 88521357631641) (lf 15503794375) (lf 549502933931933778) (lf 131955757547606)) (node (lf 3020251149) (lf 63228026200147) (lf 16644964544) (lf 3020251149))) (node (node (lf 3422773267) (lf 12416622741) (lf 6241869901) (lf 131951596797976)) (node (lf 103914386186389) (lf 95507501207548606221221916) (lf 136904835915945) (lf 12885426230)) (node (lf 417827) (lf 15638012103) (lf 68727597867061) (lf 16107044965)) (node (lf 61026184060967) (lf 14564368595) (lf 3309867) (lf 61026184060967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b923d6c3eb0851 0x19423d7c22d046a 0x1ec63d7864b0456 0xee23d9c38106ad) (w 0x10ba3dac3bd06f6 0x14d437847b78146 0x14ec37a47b98f22 0x81a3dcc7b90a66)) (q (w 0x8a419847bb8086 0x1efe0cc84dc8f7b 0x47a3e0c4470cf5 0x111c33f47c381c6) (w 0xf341dc47c58f46 0x1e523e4c0510f8f 0x34416e47c18f82 0x1f3611a83308f97))) (q (q (w 0x10ba3e7c4bb09c9 0x1f4e1dd87d18016 0x16523eac44f06ad 0xc4c37047d789e2) (w 0xaa419847d9862a 0x52c24e84ac8fb7 0x1f7e18b81228fbb 0x1f863c883c90cb5)) (q (w 0x175a3f1c00d0775 0xa7c14647e58a66 0x65426c47e78626 0x1fae00583bc8fd3) (w 0x141a3f6c39508e1 0xfac23847ef8362 0x1fce00583ba8fe3 0xeec3fac39f0f65)))) (q (q (q (w 0xf341e883568fef 0x1fee0e8821a8ff3 0x12b23fec1990409 0x8ac19847ff877e) (w 0x1dbc24186a09003 0x52c04e87c29007 0xba435047c38936 0x201e21c8598900b)) (q (w 0x202635581d10d5d 0x1f5a405c3d10775 0x13bc2ca480d8872 0xf240ac84ac901f) (w 0x1bfc19086b09023 0x16d42db871c9027 0xc4418986fc902b 0x14c429b8790902f))) (q (q (w 0x126424d87549033 0x207607181209037 0x1ada3fbc7f70779 0x81a40fc499093a) (w 0x57c34a48218386 0x111c3aa86750906 0x4dc25684ab0872 0x20960d184ea9047)) (q (w 0x13861bf84e10a09 0x1632413c2eb0655 0x8ac10248298502 0xdec1c0842e9057) (w 0x136e27884da905b 0x48a417c4f10b35 0xc840a288318126 0x20d613a82669067))))) (q (q (q (q (w 0x20de0a582eb0659 0x20e634b83950d3d 0x64a3fac3ff0fe9 0x164098483b855a) (w 0x20fe02c86e0907b 0x1ada420c311065d 0xc643574843893e 0x1c742d5872c908b)) (q (w 0xd242f5861c908f 0xda41da48498bee 0x20ee159883a9097 0x1cc23eac44b0fa9) (w 0x126c374484d8936 0x214624c8768909f 0x1d8a429c2530599 0x21563988703053e))) (q (q (w 0x215e38184390e25 0x17c242cc5350411 0x17c60c286090c86 0x1bec304c2390325) (w 0x16410b485b8f1a 0x217e2d385c690bb 0x216e42d823f0df5 0xd22430c7590325)) (q (w 0x1e340c948638c26 0x6142f585f690cb 0x17de18986ac8bd7 0x219e26584d10add) (w 0x1c6a434c0ef0269 0xc7c372486b8936 0x21be37f805910db 0x21bc18a8313107d)))) (q (q (q (w 0x21c60e8851a90df 0xeea439c0590269 0xf84232487586ba 0x1c942dc876c90ef) (w 0x210c35a4815902a 0x128c25087549087 0x14c435f48439086 0xba435348798d82)) (q (w 0x169c2eb487b85d6 0x1a2c17d86fa90fb 0x103c080808e90ff 0x126c24e86b48203) (w 0x220e24e86bc9103 0x127436184b30d7d 0x221e13c808e910b 0x15b2444c49d0d75))) (q (q (w 0x822445c4cb09a2 0x14b42ac488d8646 0x14cc3cc452d8796 0xe7c1ec488f8a6e) (w 0xeec1de83811123 0x1e6429c86f49127 0x14d429886f2912b 0x10e437c4895912a)) (q (w 0x13e41c448978dd2 0x133c1d4852e9133 0xd341a883d89137 0x227e2bc8598913b) (w 0xcb2450c36d0775 0x70c16748a385f6 0x62415d48a585e2 0x63415e42bb857e)))))) (q (q (q (q (q (w 0x97416642bf830e 0x22a60af812e914f 0xdac00b48ab8142 0x1c140cc876a915b) (w 0x22c62238598915f 0x125a459c5210b85 0x6e41c448b5874e 0x9d413e82dc8713)) (q (w 0x22e632085e0916f 0x22ee0c280010bde 0x1b1245ec4ef0b2d 0xb8c16e48bf8af2) (w 0x230e0ca84dc9183 0x1cea205c40b011d 0x1b1a462c79d053e 0xbc442f48bf917e))) (q (q (w 0x178c2f08000918f 0x178e22384ae8bc3 0x1722458c2a31161 0x4c1dd48c98a42) (w 0x233615182909197 0xb3a467c29d0521 0x75a468c217037a 0x215419648d383ca)) (q (w 0x235e200849691ab 0xa3a46cc21d065d 0x65414848db84a6 0xa7414f868291bb) (w 0x2386259850e91bf 0x238e370829f0dc9 0x1662472c0ef08e5 0x15c0e948e78546)))) (q (q (q (w 0xf3c1ab48e981da 0x173412e82d091d7 0x66410548ed8baa 0x213414e867491df) (w 0x12fe26584be91e3 0xef2479c0550265 0xe5440d48f5872a 0x23e60cc820891ef)) (q (w 0xa3247dc29f0661 0xe5440f48fd8332 0x240600a821891ff 0xa32481c1d1042d) (w 0x1274334490584ba 0x242614f86b0920f 0x1592485c49d0d59 0x8b4103490d84ba))) (q (q (w 0x2446049828e921f 0x127435549138546 0x245e24e86be922b 0x24660f381ed042d) (w 0x159248dc1ad042d 0x59c33a491d87b6 0x1aa48fc8550546 0xf3c1dd4921849a)) (q (w 0x12be1e484ae9247 0xcba492c2530519 0x1904315492785c6 0xa3a494c6130c57) (w 0xe5423c492b812e 0x24be277859a925b 0x197a3e6c5d50f99 0x7dc11586f50452))))) (q (q (q (q (w 0x24ce2bb85969263 0x1d0249ac0550779 0x4409a49378546 0xd74217493980aa) (w 0x24f623781349277 0xef249fc3eb08f1 0xbc4348494186d2 0x251627885969287)) (q (w 0x251e00880150861 0xee24a4c40706ad 0xd741da494b80b2 0x253e1be842a929b) (w 0x10ba4a8c18d04a1 0xdac21847f58fea 0x255624c873292a7 0x255423789531099))) (q (q (w 0x127409a86b092ab 0x1754466495592aa 0x25662bc855e92af 0x255424e80550d61) (w 0x256e1d0847292ab 0x255424e89350d61 0x257600783b892ab 0x2556426836b12a9)) (q (w 0x255424e80a50d61 0x257e0cc84d892ab 0x255a4b0c25d0ac5 0x255442649578332) (w 0x255602c83bc909b 0xd2400088b90c25 0x95412d88ba9173 0x96e141858c84ab)))) (q (q (q (w 0x6124b1c4b10add 0x36434a48499092 0x127c37549658eaa 0x66433d49678dd2) (w 0x12f626584bc92d3 0x10aa4b5c3c90959 0x1f543db496d87d6 0x11cc206856c8f6f)) (q (w 0xba4420496f87d2 0x25ce1ca83b492e3 0x25d62e6843b0951 0x19324a7c94f0861) (w 0x173408f49778086 0x256e4ad847892f3 0x21da4bdc4e3097d 0xdec27548778b72))) (q (q (w 0x3bc16e497d8706 0x26063ec85d692ff 0x15b427785770b29 0x1484285498389ca) (w 0x47a4c2c5a90a62 0x119a4c3c0e3063a 0x35408f498981c6 0x111c2cd498b863a)) (q (w 0xda4218498d89e2 0x16ac2408466931f 0x246e48d821a9323 0x175a4aec95d0769) (w 0x59409949938f72 0x27c4cbc04f132b 0x266e1c787c69333 0x4c24cec0e90261))))))) (q (q (q (q (q (q (w 0x14a4283499f81d6 0x26862c385830326 0x10724d1c0970839 0x27408f49a5813a) (w 0x16ac37d49a78642 0x13ee27d84e69353 0x12a24d5c4470951 0x11ec25449ad8902)) (q (w 0x26c609f868a935f 0x170a4d9c1450cd5 0x123c25449b58902 0x15dc4da86fa936f) (w 0x18741a449a99352 0x4dc064866a8c3b 0x16b42eb40ab8156 0x26ee00c80c49373))) (q (q (w 0x34407689b1023d 0x26f619086e09363 0x64c29781a109f5 0x270600a84e6937f) (w 0x61c4d089c389ca 0x12ec2b68587137e 0x1f5c37a49a186a2 0x271627884d6937f)) (q (w 0x26b24e3c6f50f72 0x176428149c98296 0x99c41a81890b4a 0x271e4e386f09397) (w 0x1b92488c3211221 0xefc25549cd8bba 0x27462ec83d8939f 0x12a24e9c481094d)))) (q (q (q (w 0x52425649d58292 0x27662d585d693af 0x1bc24c0c9810dc9 0x36416649bf937e) (w 0x4c21549db85e2 0x2944a949dd8852 0x1b8415189110d56 0x112437c844b0cd6)) (q (w 0x2774204857104a6 0x27862ed86e493bf 0x4cc09a816301e9 0x27961df84a693c7) (w 0x176c4c049e792ba 0x259c24089e69303 0x26024f4c6eb13be 0x27a44ef88970b56))) (q (q (w 0x277e37589df12ce 0x27a64a9836b0fd5 0x274c4f5c5d9112d 0x1ee44ae83bf13d2) (w 0x277e37589df0ba2 0x1bea26bc35909ad 0x26a42b649df93be 0x147c37589df0a22)) (q (w 0x277e0aa84a89353 0x1aaa4f6c49b13cd 0x1f6414780ef013a 0x169414a86e11396) (w 0x14bc37281870a06 0x94c37785d90bb6 0x15c437489ed112e 0x11ec203840d13ba))))) (q (q (q (q (w 0x26a41a8847908e2 0x27b64dc86e29397 0x21fc4f7c14b0659 0x99c07780ed0d56) (w 0x177437288e30fb2 0x160c37c8897137e 0x10244ee85770b0e 0x14442b6857512de)) (q (w 0x119a288c9a91396 0xb640e949a9890a 0x1bbc4d08510937f 0x26862bb85c28a23) (w 0x26024e5c7d913c1 0x13c35549818f72 0xe8c4ae49f18c96 0x14444f9c3570752))) (q (q (w 0x13fc4e145118dde 0x27de17582ca93eb 0x52c35549f98622 0x1bec2d5898093f7) (w 0x25724ffc49913fb 0x2440554a018752 0x166c20d84ad052a 0x1ba444b895d077e)) (q (w 0xd5c1f3840507fe 0x27fc37c84f11402 0x14441ed86ef0dea 0x2792055c4990de2) (w 0x25744ffc4810932 0xd5c1f385d9112e 0x1bbc05585270df6 0x126423140ab8a22)))) (q (q (q (w 0x192c0a486aa9407 0x16ac2408462940b 0x1264055838b0df6 0x2602055c51107b6) (w 0x27ca4c0c6e90936 0x144405586eb07d2 0x3bc35540ab8dde 0x12842eb49f38dc6)) (q (w 0x18bc3208612940f 0xe2c23146138692 0x282e20183ec9413 0x118c0f5838b0a39) (w 0x4ca506c3510a5e 0x192c0508a0f808e 0x56c0ae86ab0cd6 0x64a508c1370296))) (q (q (w 0x100c2c283570a56 0x14744df84749427 0xd5c1d183ad0a56 0xd224dfc4bb07d2) (w 0xea442546178c2e 0x2ac1ab83ed0746 0x283428886ef08be 0x12ec1ed84990902)) (q (w 0x144437d85ab0156 0x27d45094a0d8dde 0x283437589bf0ade 0x2ac25d85110dde) (w 0x28561b684ec9427 0x1fbe27287ef09d9 0x16340c485071381 0x1bac1f489bf0ade)))))) (q (q (q (q (q (w 0x1bbc50987ef141a 0x26fe05584bb0a22 0xdb44e0c7e309d9 0x225c4ff4a0d8976) (w 0x1bac2ec86fb141a 0x149c1ab83e907ce 0x2ac28886ef137e 0x144624c89d28157)) (q (w 0x1aaa4dfc39113d1 0x5744f049b39366 0x276624c89d893ff 0x26fe37789bf06ad) (w 0x27ce18c832113e5 0x192a506c093023d 0x4ca509c6e502ba 0x16ac4c04a1782ce))) (q (q (w 0x286600c806c9303 0x3bc355809d1361 0x27cc2eb85ad0dc6 0x126c4c086eb12b6) (w 0x1ba43dc86ef06ae 0xe444ae49818dc2 0x1bec4df89809363 0x186e30d83489303)) (q (w 0x281a4f9c39308e1 0x9ec2c64a078b56 0x279a50dc56d0aea 0x127c44b84810722) (w 0x1bbc4c083570dd2 0xe9c4ae4981937e 0x2604375839308e2 0x260637d86ef06ae)))) (q (q (q (w 0x26fe0a5815d13e1 0xd5c1c883cb12b9 0x283a4c0c9810dde 0x120425549e7814a) (w 0x287621984a893e3 0x2772494c9290691 0x27fc2554a1f8892 0x259c2ec89fc93ff)) (q (w 0x259e4c08a1f08be 0x146c23c82d913d9 0x272c37d839513db 0x1ba424d85830ae2) (w 0x1bac2ec87b9143e 0x259e4c080ab12ce 0x119a4c4c5b91311 0x264a4e5c5b901b2))) (q (q (w 0x26f435549fd8b56 0x287e0448410937b 0x4bc510c00b0261 0xf62512c0e91447) (w 0x289e4ae83bd009e 0x28a637183190dc1 0xd4424a8163144a 0x3a41334a2b937a)) (q (w 0x5a44cc81310116 0xd6402a83bb07b2 0x28ac2088279138e 0xd444fe85df137a) (w 0x15b4258845f1302 0x22e4b386f90ae2 0x28ae28d81bd0595 0x57c516c09f11e5))))) (q (q (q (q (w 0x238c495866b145f 0x94c37484950dc2 0x26b224ac6e50fb2 0x24ae372868b02aa) (w 0x19ac518c15b1359 0x1254208892b0112 0x177437289c90d56 0x26041a888970116)) (q (w 0x15c422f89670df2 0x1774471408b8df6 0x225c3eb85990dea 0x259c37c808b0aee) (w 0x154449408b8de2 0x26f44e3899906b2 0x104637c845b13fa 0x2664325815d1359))) (q (q (w 0x177437289c90d56 0x1bec219845b0822 0x22c204856d0962 0x10c2045c9671302) (w 0x10464e38359014a 0x104435581451359 0x28c437244118df2 0x1f5433584110bba)) (q (w 0x15b425889dd0866 0x259c4c083510dde 0x10244ee44118116 0x22c4c0841108b7) (w 0xd64513408b8df6 0xe544f689bd138e 0x12c42b883510156 0x1be404586eb0ada)))) (q (q (q (w 0x1bec3dc89671302 0xb6451586e28823 0x27b423c887f0b96 0x1fb41ca84910a36) (w 0x177437d86e50fb2 0x2ac2b882530822 0x104604586eb1302 0x2604208840d0fd9)) (q (w 0x27a2045c08b0dd6 0x101c4ee4411872a 0x126420886ea892b 0xb72045c08b109e) (w 0x238e074887f860a 0x1be44e18897101d 0x160c204857713ba 0xda4214480f8ada))) (q (q (w 0x22c25d880e9257 0x203c1c88356901f 0x22c25d85170dde 0xaa4196408b8156) (w 0x259e14e8330901f 0x13822c5c4d10b15 0x13442c444e1899a 0x20a626888288b13)) (q (w 0x14022c6c4d10b19 0x13342814501899a 0x141e26685068a07 0x1412297c4cf0a5d) (w 0x15440f4505899a 0x96e206825a9303 0xe320e3c17d038d 0x5f40e4438d8686)))))))) (q (q (q (q (q (q (q (w 0x160626485808393 0x982131c17f04c5 0x131c292426182fe 0xf8e1a283e28a4b) (w 0x66a0e2c17d0389 0xd041ad419b82f6 0x12de0c084b686b7 0x12e225ac1810969)) (q (w 0x127441944b98302 0x261e25089869067 0x209a4c8c4991321 0x247c3b149c78622) (w 0x1f0e19087c2923f 0x208a452c5ad1149 0xc5c41b48239036 0x272618c8292906f))) (q (q (w 0xa3a489c3211225 0x126c20e49ed8642 0x289e2d58462883b 0x47a515c4991359) (w 0x12642324a31893a 0x268e21d89a29467 0x22f3c5e70001 0x179400045e98bd2)) (q (w 0x17962f781848003 0x6122f7c5f30309 0x18541a441858bea 0xd2630c83488be7) (w 0x14f22fac6370a79 0x1904317453d8c76 0x1866320861e8c2b 0x18922fdc6410bf5)))) (q (q (q (w 0x190c000461f8c86 0x17ce32185f28003 0x17ba312c63f0c61 0x18fc30b45ef8c7e) (w 0xd2631c83488c2f 0x186a2f3c62d0bcd 0x1844300461b8c5a 0x181e30886068c03)) (q (w 0x12da2f4c6110bd1 0xd1c25a44b7868e 0x12e61a384b8896b 0x12d225bc4c3096d) (w 0x130c25c44b58986 0x130626584c08973 0x96a270c1b109c1 0x128c4d3425b89a2))) (q (q (w 0xc6e18d88a48c23 0x2692316c4a11311 0x127c43b462f8946 0x18de1ac83b48c63) (w 0x175a31cc5370bad 0x13d4424463b8b6a 0x79c0ea463f89e6 0x2102320c2e105ba)) (q (w 0x179c302464385d6 0x212604e841a8c0b 0x15ca43bc38f12b9 0x16a42eb48a587b6) (w 0x15bc20185749313 0x269e04e89ec934b 0x1aaa4f6c8950bad 0x261437a4a358242))))) (q (q (q (q (w 0x18ec3794a378de6 0x12c44c2463b912a 0x17aa51cc6f30dea 0xdb41de4a3b85f2) (w 0x28fe0098132947b 0x258a520c3db0ae1 0x274091496384a6 0x29162d489ec9487)) (q (w 0x1192523c2a30b2d 0x25420d4a4981b2 0x7ac2974a4b887a 0x145c527c51d149b) (w 0x149430d863494a3 0x11d20f1c1e30a4b 0x16bc2eb4635872a 0x295600983bc94a7))) (q (q (w 0x257252bc5310bad 0x16cc2eb4a5988de 0x2976052813294b7 0x157a463c485118d) (w 0x188c1ad4a5f87c2 0x34423946238bd2 0x29461ca8a5094c3 0x10c2531c0d10c21)) (q (w 0x282428b4a65801e 0x29a625e856c94cf 0x118a535c4b10ac9 0xf6c5334a6d87b6) (w 0x10a2533c08b0976 0x2842174a6f87e2 0x177450886e494e3 0x29d625d8a1a94e7)))) (q (q (q (w 0x22a53bc4bb0a2d 0x29e6377835707d2 0xf8a53dc0470261 0x20e2b0855f0106) (w 0xf8e29383930a2d 0x26ce05280a31365 0x171a53ec3eb13b9 0xd340454a7f85d6)) (q (w 0x20a53ac6ef14ea 0xd2c29749299252 0x29dc28e80ab03d6 0xd9c2764a818976) (w 0x2a1627789c29507 0x1632543c92f09d5 0xdbc2174a898506 0x2a3613b82689517))) (q (q (w 0x2632547c2e105be 0x9942b74a918546 0x15c406888529527 0xe2c5364a9588e6) (w 0x14ba53aca8114ea 0x2a5e28e8517039e 0x294a54cc3db0ac5 0x12aa54dc6f3112a)) (q (w 0xa541964a9d891e 0x124c2488356953f 0x2a8e005812e9543 0x2932552c0eb1445) (w 0x293628b851d075a 0x17f62f785fd038d 0x10ba553c0a51515 0x16fc2854aa9814a)))))) (q (q (q (q (q (w 0x16fe0b08a7a8a17 0x142c2af4a7b81d6 0x11cc23a83db0716 0x142e247868b01d6) (w 0xd5a555c5270a2d 0x74a556c44d0892 0x2abe28b851d0a56 0xd5a558c4fd09c9)) (q (w 0x1842559c45508a6 0x1eca530c3db14c2 0x11c23d9c407074e 0x9a416d4ab587de) (w 0x17942fd81c4956f 0x2ae625d89c2838b 0x2ae27e80ab14cd 0x2682533c0911461))) (q (q (w 0xe9c1ab49a18a42 0x2af64c486f29577 0x2afe2c282650ae1 0x1aa309c6130971) (w 0x3b40984ac1806a 0x5540a5868b0d56 0xfb42b64ac3826e 0x12e430a85e4958b)) (q (w 0x18de1c58636958f 0x118a564c1610261 0x10cc31bc4190c6e 0x29341a88ab49597) (w 0xda42724acd94a2 0x13c4d98132959f 0x5140ac86ab0c96 0xf8420c4ad1826e)))) (q (q (q (w 0x2b561ff87ec95a7 0x2b463358ad10951 0x28d2565c9e51595 0x28aa51ac03f00aa) (w 0x2b5e37284331422 0x2b5c37483e11595 0x2b2e37b85a70866 0x1a2c3558a7b0c95)) (q (w 0x12a40aa814b02ba 0x1bec3728acb0dd6 0x74a53dc4330bb6 0xdac3e94acb83d6) (w 0x2b5e25f85168fa7 0xf1430b857b0abd 0x187c31285f5096a 0xe64017838d0c4e))) (q (q (w 0x1b9c376846308ca 0x100c3f6402f8b62 0x12c1dc457b881a 0xf240a984aa8c2f) (w 0x18964e787d28c3f 0x1b9453d86279422 0x26fc4504a118bb6 0x2b6e14a85a495b3)) (q (w 0xee44df802f0955 0x1bec284887d07c2 0x2b6e2bb8ada805f 0x176c3728a09005d) (w 0x134c1f086fb0b4e 0x1bec2d385d913da 0x2b764df8a3c805f 0x1bec2d38a090956))))) (q (q (q (q (w 0x1b9401783bf07c2 0x1ee443e402f8bb6 0x1bac50886e9005e 0xbe37b86fb0bb2) (w 0x189e2ed86270dc9 0x192a504c3951599 0x12ac30bc3c90c2e 0x176437a839515ba)) (q (w 0x2b0a508c5db0dca 0x273c5084ac3937e 0xe5450484bf15ba 0x169c017862713da) (w 0x17642ed86fb0dca 0x32a017ca7b0dee 0x11d2313c0130012 0x1f545684a119542))) (q (q (w 0x1bbc425839114f7 0xd6c20c4acd8866 0x18de1f0863695a3 0x2b761a6835d14dd) (w 0x1f4a56ac40715a9 0x28c3354acd959a 0x2b7e2198447085e 0xda456683bf094e)) (q (w 0x264c566c02f0df2 0x2b8637b86eb0b62 0x1892555c3911555 0x2b8453984a90866) (w 0x29ce1ca895c8c4b 0x7ac539854b1135 0x2b3425f85170a3a 0x18da312c625072a)))) (q (q (q (w 0x185c25346378b62 0x1fb452c8474959b 0x26fc2544a59872a 0x2b3437a85dd0dca) (w 0x18dc37583950772 0x225c4f286e90dee 0x217a312c02f0c4a 0xda44e046378af2)) (q (w 0x15441c187ee90bf 0x1bbc1b48acf10be 0x1b9456c84a890bf 0x225c4f28a9b0bba) (w 0x1894260802f10be 0xf6c218402f8dee 0xed41c584631366 0x26ce31c86f090bf))) (q (q (w 0x189437985af005e 0x8cc2f5402f8dee 0x15042e146258462 0x22a2a0c579094e) (w 0x2b6437249c186ba 0x2b3602583ba9537 0x27ec3724ad986da 0x192c56c899293f7)) (q (w 0x129c1df86f50792 0x1bac56189e095c3 0x2b842d685ab0dc6 0x4d24f0c6fb0952) (w 0x18f42c04ac380aa 0xdac21745818c36 0x291652286f28c7b 0x25224f0c9e10df1))))))) (q (q (q (q (q (q (w 0x16ac53a4ae18742 0x2a0253ac63b0df6 0x1bac5228a81872a 0x278437d858f14ea) (w 0xfac20849e1805e 0x129c1df86168823 0x2af437586f5072a 0x1bec4f087b913fa)) (q (w 0xe0c1c287d28c2f 0x1bbc25d87cf0fde 0x2a0437549e186d2 0x1bec2d485ab0de6) (w 0x29d64ec86ea93fb 0x27f44f686fb1502 0xdb405587ce95c7 0x2b8c44a8a810dd6))) (q (q (w 0x1602055c6f913fa 0x1f4a139c27307f6 0x160c2b643fb877e 0x172413985c28b03) (w 0x27064e0842884e7 0xbc374841114e9 0xd841dd44118df6 0x29d602589fd87a2)) (q (w 0x29d41dc83cd14f1 0x27fa53cc3950096 0x1bac53c864b0792 0x1be437a89930b56) (w 0x2af401786fb0156 0xbc37d80ab0f72 0x1bac4f0863a8157 0x163c44b83690f5a)))) (q (q (q (w 0x10e4208463b8866 0x185c055863b0f72 0x1ee437d8abd005e 0x2ac01786170c76) (w 0x10461c887c68157 0x1bbc53a804b06ae 0x22c21083b48c2f 0xffc045463b8722)) (q (w 0x1f1e1c883b48117 0x1f4a475c3cb11d5 0xf9c37783570796 0xf3c4a649939382) (w 0x1bcc2d48638929b 0x2ac2ec86f88c73 0x1bac536898e9383 0x212c1c5838f0146))) (q (q (w 0xfac42f86ea93c3 0x12f450d84a90842 0x117437985a913c2 0x1bbc1a583510c76) (w 0x10cc4e0858f005e 0x10cc3778a7b0df6 0x261a31dc43313ca 0x177454d485f813a)) (q (w 0x22e045845693c3 0xdf41dd89bf1399 0x10241ff8a68937f 0x27844df84570116) (w 0x163c055802f143a 0x10cc4f2863b1382 0x1f4c1f388ea8117 0x1f4a31dc6ef1256))))) (q (q (q (q (w 0x1bc431c8993079e 0x99a31dc6fb0c76 0x2664355499384ee 0x5740a5866b0c96) (w 0x12a42ee86e502b6 0x22c31d858f112e 0xbe4e080ab005e 0x2b3a045c89510f9)) (q (w 0xda456f40ab89ee 0x11ec3ff8a588c77 0xbc24086eb137f 0x29424e0c6f70116) (w 0x2c54584bf155e 0x11d4076836b077a 0x10cc04589cd872a 0x123c345847b1382))) (q (q (w 0xbc37d84810dd6 0x12c51e49c18dee 0x282455a84bf113a 0x27b44f2ca59072a) (w 0x1204375847b1382 0x1bec37b85a7005e 0x26fe4df802e9383 0xf3c1ab83e513d6)) (q (w 0x1bbc52c87ed0796 0xbc24086eb08f6 0x28762bc859493ff 0x2b3c05584ef0df2) (w 0x1bcc37d85a71366 0x18ec37c4a698dd2 0x110c49440ab8156 0x12cc2ec86f90af2)))) (q (q (q (w 0x1ba453480ab0de2 0x122c24386e70dda 0x1bec2d3802f0902 0x2a142ca40ab8de6) (w 0x13042ec86f90af2 0x1bdc4e086fb13fe 0x27fc37985a71366 0x27ac37b89c10df6)) (q (w 0x27fc26080ab0826 0x2ae37d86f71382 0x169c25985370a15 0x3ac23a83950de6) (w 0x1bac23d848f0d16 0x254a285c02f0902 0x34407586ab14ce 0x1a2c23d83eb08e6))) (q (q (w 0x120437580ab091e 0x13aa31dc02f0df6 0xdb41e784f90fc6 0x11cc1c783e906ae) (w 0xeea494c6ef08ea 0x24a41b680d1146a 0x1bac05589bf148a 0xbc23d86fb0902)) (q (w 0x26fc31c47ff8ffe 0x120437587ff0de2 0x28da3ffc02f0df6 0x11d4494838b072a) (w 0x2a044f649298df6 0x3b437185ad0bb2 0x156c26984b71252 0x1204375848f0d16)))))) (q (q (q (q (q (w 0x12de017847b0df6 0x1bec23a83950c71 0xb3c17682608c73 0x4842f4802905a2) (w 0x181c08f809d0136 0x3ac37186ab0b5a 0x1bc431c80d101da 0x18744318615096e)) (q (w 0x1ba43ff8897086e 0x1a2c055855b0c76 0x123c243848b0dd6 0x1b9c37686fb0902) (w 0x2ae017847b0d92 0x1fba130c3ff07e1 0x2ac2176c4e5070a 0xea41ab44b786be))) (q (q (w 0x266c4fe83568c73 0x18ee37783e90096 0x1b260a4899f0d55 0x1bb64f28ad51399) (w 0x169c05589e113d9 0x1204375847b14b2 0x17744fd46ef805e 0x1bbc378808b0a16)) (q (w 0x1bac055847b14b2 0x142e37b802f0902 0x11d407586171409 0x284a30bc3950dda) (w 0x22a376c3d30bba 0x11ec28586ed0c2e 0x1a2c24086eb0156 0x1bdc01786fb091e)))) (q (q (q (w 0x12c02a8a048117 0xecc51c89828a17 0x176c23886f90716 0x52c32586e50c76) (w 0x2a044cf86ab0292 0x142c45084a5026e 0x123c345808b0156 0x1bec24086eb08f6)) (q (w 0x142c45086ed005e 0x29e455e46178156 0x1204375808b0c96 0x1b2231dc02f0df6) (w 0x14dc31d46c9826e 0x1b243258a790de6 0x123c34580ab0a16 0x1bec24086eb0116))) (q (q (w 0xbe30b86f1005e 0x29c2045c3e10835 0x15e447340ab8faa 0x185e1ae87ac8a17) (w 0x272231dc48308cd 0xf2454e46c984ba 0x1bb624785c68dcb 0x1362377c15312d5)) (q (w 0x6dc28346f18962 0xe9401d46f3870a 0x225e1e484aa8fff 0x12f2494c4bb0fdd) (w 0x260e0e882190346 0x126c09a80a50e05 0x29409a499b9216 0x26fe24d84a89367))))) (q (q (q (q (w 0x1c324e0c4810e29 0x26bc23a49c98b6a 0x26b64d68714935f 0x11c4e6c09f0265) (w 0x56c32686ad0cda 0x278609b815d0296 0x16ac37e80ef0e09 0x177437f49e58b5a)) (q (w 0x27ae11682290e1e 0x1a344f6c9710df9 0x5844db868c93f7 0x27fe154871293fb) (w 0x12aa502c0a10cd9 0x7441704a138906 0x4cc09b8a9c946b 0x28de38a868d00aa))) (q (q (w 0x1c4c51cc4471455 0x8d438785d90e2a 0x29143218714948b 0x1bfc38286fd0cda) (w 0x58c07580e902be 0x1540998137146e 0x1a340758704946f 0x29660088218948b)) (q (w 0x299e10e89eb0dc2 0x1c4c42b84471409 0x123c4cf868c940b 0x1c54534c7050952) (w 0x126c0ad843b135a 0x294381812700aa 0x175a4d6c09f0cda 0x28ac5344a6d8a6a)))) (q (q (q (w 0x91410c4a6980aa 0x29e61c583bc94e3 0x1a3407587051322 0x281424d8a69029e) (w 0x26b437f85db0e2a 0x4c09380d100aa 0x27c33680a50e06 0x28161df83ba935b)) (q (w 0x29a61de83cd072d 0x1b8253dc4850e29 0x1c5411589e511a2 0xaa438985d90e1e) (w 0x19b409b80d1065a 0xba440b821d02ca 0x1bfc0b0868d0dfa 0x1544d6813302d2))) (q (q (w 0xef2468c0ef0c9a 0x2a064a9836b08de 0xdac21783ff0fed 0x27f438a4a9b92a6) (w 0x1c2454d87030876 0x4cc0b2866d026e 0x234402a87050932 0x1192468c64d135a)) (q (w 0x10ac38a83db13ca 0x344219843b0e06 0x1a3453d81650cda 0x1544d6813302c2) (w 0x1a3453d84a90c9a 0x4cc09b864d02c2 0x27b24fec055135a 0x1a344fe870501de))))))))) (q (q (q (q (q (q (q (q (w 0x5a437f88d102c2 0x26b409981370c9a 0x2a6c38148d180aa 0x26b446889ed8936) (w 0x27b2468c0550e12 0x215a4d6c0550e12 0xf2438785d91536 0x28dc46849ed8e12)) (q (w 0x26b4468805513da 0x49c4d684a9024e 0x27b6223896a935b 0xb3a4d6c9c11359) (w 0x85c0de871513ca 0xcbc10e89eb0dc2 0x1bf440b868d05d2 0x26b438280ef01d6))) (q (q (w 0x205e46880d100aa 0x294381843b137d 0x205c099809f0cda 0x27ea4d6c9c100aa) (w 0x26b4382899f01de 0x15440b813314ce 0x1204522481791a2 0x225c38749ad891e)) (q (w 0x1c544d688d10bba 0x2a6a40bc8170dfe 0x205c24d8703014a 0x19b240bc0550e12) (w 0x4dc0998159013e 0x205e02a88d1102e 0x234621d849b0959 0x205c09a80131409)))) (q (q (q (w 0x19b421d84ad00aa 0x126c0988137013e 0x205c09a80a50e06 0x16b437e49ad80aa) (w 0x23262d488c8937f 0x17a24e0c22b065d 0xcb24f2c0db01be 0x171a4f5c2a505ea)) (q (w 0x8942f2427184e2 0x1f4c42b49fb843e 0x12ac25483bf0866 0x13b428a821a93fb) (w 0xe443e44a378346 0x299e13b82e0948b 0x153c1dd4a7b85be 0x2af607682de9563))) (q (q (w 0x2b7e29c80570dc1 0x1fdc1da83950e1a 0xd3438484810e0a 0x2b8e38a838106fa) (w 0xeec385800d09d5 0x2b961be83850702 0x14435689d50c99 0x10cc38487f7107e)) (q (w 0x2b8c1be834d0ba2 0x20fe572853b0dc2 0x27563868adf0775 0x2b7e20483ff0ad9) (w 0x2b8e2e8843312d5 0x176438a848113f9 0x1c142e88ae30e1e 0x1ab40a489d512e6))))) (q (q (q (q (w 0x27844fe4ae3935a 0x177438a86ff0902 0x1b8429a870f0bb2 0x1c14571864d00a2) (w 0x27542e889730776 0x27f6024821893ab 0x274a571c5d113a5 0x85a4e9c5d10866)) (q (w 0x74416f4ae58492 0x2ba6114864295cf 0x1c52575c4bb15bd 0x274e4ea83bf13a6) (w 0x1c3c02b85350dc1 0x2b543fb83570796 0x2bb638489d5107e 0x274e57689d30e09))) (q (q (w 0x19344d689d70d59 0xefc21985d107a6 0x274c38685310e1e 0xffc1f649d393aa) (w 0x275e569871093ab 0x12a2576c0150435 0x1c5437f848113c2 0x27862e884330bba)) (q (w 0x12ec22b859d1589 0x20fc22f89d715d6 0x1c2c1b487030866 0xd644f0870f0a66) (w 0x1c2a2cec5d113a6 0x1c3c29989d786da 0x2b541b584570bb2 0x274c41f859d0e0a)))) (q (q (q (w 0x864469821a8b3b 0x1c3429b89d6907f 0x8622cec9d30b3a 0x26b435648d38492) (w 0x275e02c83ba93a7 0xb6a4f0c39f072d 0x1c240c94aef84ca 0x2bce186830b15e3)) (q (w 0x293a57ac5cd094d 0xd5a527ca770976 0x12ec57589c3070a 0x9942c2856e95ef) (w 0x2bee0cf821495f3 0x2bf6181830115e1 0x2bfe10b800d0429 0x43c08881f10075))) (q (q (w 0xab41598af083e3 0x2c0e1af83569603 0x22c2582c36b1101 0x241c55686c5117e) (w 0x220440f838f0faa 0x22c2583c49d1112 0x2c1c361856d0aee 0x11bc47f84d3097a)) (q (w 0x1f544838aad0d8a 0x2224440881f071e 0x251c5434b07893a 0xa8c58386bd06d2) (w 0x2ab43ea86c5120e 0x2204444838f08de 0x2a1e219849d103e 0x146c36081bd121d)))))) (q (q (q (q (q (w 0xd5c26083cb0752 0x20b42768649122a 0x12c02b83eb07ca 0xfc4f4800b001a) (w 0x17544258369077a 0x207c44088890ba2 0x664485490f893a 0xf2c360822d0412)) (q (w 0x15c1ab8649122a 0xef4416803f0096 0x220c2e885d512ba 0xdac4a983e5121e) (w 0x2224440881f093a 0x243e0a986869107 0xd5c1f2849508e1 0x12564448881103e))) (q (q (w 0x11cc48aca871215 0x12541d984290f66 0x2204444835707ca 0xece1e683d1103e) (w 0xecc24ac36b1599 0x12c428743b39102 0x220448a8428950f 0x22043f98430922b)) (q (w 0x2b364f488808fe7 0x1ecc566891508e5 0x2204214881f0fe6 0x1fce440836b1112) (w 0x1734566c8bf0abd 0x2c261e783b4960f 0xf6c2e685d91599 0x1fcc1f588850d86)))) (q (q (q (w 0x157a566c881103e 0x21340ae87cd15b6 0xd5c55683830bb6 0x2c4414adb8b9a) (w 0x2b6c1c78883877a 0xf6c1d986491112 0x207c1f586c307ca 0xed21d9c6c11102)) (q (w 0x2c1c1d989850716 0x2b3436089170d8e 0x207c1f586c3110a 0xdac3f983db1102) (w 0x25341ab43b39102 0x2c144b983a91136 0x12fc28b851d03d6 0x220444483eb07ca))) (q (q (w 0x23fc4f488ff103e 0xece26988810766 0x143a3f9c36b1105 0x442174883837a) (w 0x1b1445f8594910b 0x13bc4428433155a 0x1b0c26084e509da 0xecc35e83691112)) (q (w 0x207c1c788ff1102 0xe1446e84ea91ff 0x101c48583570546 0x11cc04886c5120e) (w 0x263c48a8aad0faa 0xe3c47f83eb0f5a 0xda440f88890baa 0x1fcc44083b30d7a))))) (q (q (q (q (w 0x237427643b39102 0xece24e83b28fe7 0x213240fc0570779 0x220610e833d12e2) (w 0x2202444c1370432 0xa741964881826e 0x23fe13b830e91bb 0x10ba483c29d051d)) (q (w 0x2941d9490b84c2 0x11d42008aba922b 0x25c61bd891788f2 0x444aa88f7107d) (w 0x23de1d980a50026 0x15d42b6827b04cd 0x220644082169577 0x25544f0c9e10775))) (q (q (w 0x1fd63fa83ba959b 0x2b6e1b5895312aa 0x15d2582c3eb0ae9 0x2c1e1f5856d04f6) (w 0x15d2585c1dd1175 0x2c1e1f58b0704ce 0x190a483c5d5120d 0x111c2574b0d846a)) (q (w 0xbac16e871a895f 0x23c43e64b0f85c6 0x155c19e875f109a 0xeec10c80690caa) (w 0x4c008809f1336 0x4c409a8137014a 0x1f361d980590936 0x99c2ba88ed0ec1)))) (q (q (q (w 0x1c0c0de81d7031a 0xe5423784bd1102 0x222400a81a312aa 0x34424d886b0d2a) (w 0x3bc47b813301d6 0x22061d980590f9a 0xdac4a9846f12a9 0x1f3407788f71102)) (q (w 0x2b6a3e6c3b300b2 0x1d54440c059014a 0x126c24c87cd0ed2 0x260409947cd8766) (w 0x222640d83b3014a 0x10ba476c15b12cd 0x23c61b5895307fe 0x4ba47bc4050191))) (q (q (w 0xc041344981814a 0x145a4cdc2df05c2 0x13aa565c51d1596 0xda42764adb870a) (w 0xe3c48b83b49623 0x1541d94b138696 0x2c5409983b2962b 0x3bc18d886a962f)) (q (w 0x1d74098876501a2 0x22241d983bd072a 0x126c3e686e9162a 0x2c662ed87628637) (w 0x4c18d899f0d29 0x126c58a88890766 0xef44b883b88637 0xc6e18d8b169113))))))) (q (q (q (q (q (q (w 0xc6a1b1c36306ad 0xc6e1d98b17014a 0x13724b8c1691099 0x214454d4b158962) (w 0x2a0418d83b3024e 0x214618d83b3024e 0x259a2fdc5fb0bc9 0xe9c1ec4a818456)) (q (w 0x2c6e2ea8a80962f 0x21441d989150269 0x1334567877890a3 0x94c48349158996) (w 0x58c083884d05ba 0x25043fa898e820f 0x10843fb47f586d2 0xda4275442187fe))) (q (q (w 0x2c7e10e8642963b 0xb2a590c5030b49 0x7cc2974b238386 0x3400784ec83e7) (w 0xecc02a8850964b 0x21443e6884e90a3 0xc6c09b8ae88f9b 0x178c3b1484f8f9a)) (q (w 0x1a5433a848f0bb6 0x213c426816302ce 0x214418d81370766 0x21ac3b283c90936) (w 0x13b22f1c49b10a2 0x12c43ad884f8026 0x8244c281950332 0x2ba61c583950eba)))) (q (q (q (w 0x19d41db81071169 0x11d4200809f0026 0x17442ea8ae908f2 0x4d404887cd0636) (w 0x1d9440d83b301de 0x178c428870310a2 0x1543e6822d0936 0x2c6c38141078766)) (q (w 0x5a40b2884d0cea 0x4dc1d981070caa 0x126c3e688510636 0x241c04f8674820f) (w 0x1c0c49382dd04a6 0x4d404881370baa 0x25f41ec43b781de 0x444508b130bc7))) (q (q (w 0xecc07781350026 0x2c6245ac8511036 0x22d43ad490792ae 0x5a433a8703120e) (w 0xc6c1db884d02ce 0x126c3ac853f0f9a 0x41c01f81350122 0x214440d83b301de)) (q (w 0x8ac4b88654820f 0x123c25743b7845a 0x19542ed87650ec6 0x59c0b486950cea) (w 0xc6c24d813702c6 0x2102257c8510766 0x206e426831b026e 0x57c33a8a810e05))))) (q (q (q (q (w 0x213440d82e90d2a 0xedc083886b095e 0x4dc1d985d50936 0x41e3e688510636) (w 0x1d7a1dbc40107dd 0x41e08388510936 0x4dc0b2880f0ce9 0x1a52257c5d90ec6)) (q (w 0x1d940b084af05f6 0x57c3ed8674895f 0x1d9409b82fb0d2a 0x195411485d90ec6) (w 0x17541d9831b095e 0x41c2ee884d0936 0x8a419787cd10a2 0x213424d84af0caa))) (q (q (w 0x4dc1d985d50bba 0x214408387cd0636 0xc6e1b08922820f 0x23321d9c0090775) (w 0x15445044af812e 0x1f6e1af8ada8f9b 0x158240dc229065d 0xe8c28e48418966)) (q (w 0x21b437f484d8a32 0x28ac3b747d98fb2 0xc7c35648518f4a 0x28ac399486b8646) (w 0x22d6115888c90db 0x233635881490ca1 0x146247ec31f11f9 0x7cc16f45298a52)))) (q (q (q (w 0x16920f9c84d0a32 0x27da483c3810706 0x173c31d49238b5a 0x91439f463b8baa) (w 0x1e140c949278cc2 0x182611f860892af 0x4ca4b8c7210325 0x2b6e04f89f780a6)) (q (w 0x231a422c8450d59 0xf8451948c78af2 0xc8418e86fc95d3 0x26f643589bc9627) (w 0x2bfa422cb131089 0x1aec0c98b138396 0xc845898b009633 0x28b44de88451632))) (q (q (w 0xab415983390676 0x204c18b85f68677 0x204e1f085628bef 0x2c6e236840107e1) (w 0x64a593c6bb0325 0x2cae39b8b298396 0x20a2596c7370325 0x17da414c56f134a)) (q (w 0x14c10c4b2f8676 0x2cce029821a9663 0xc6438b87d91656 0x2cc45974b2b8dfe) (w 0x2cc619d81b30fb2 0x1cfa59ac9cd165d 0x10e45698a33114a 0x5c1ac88ad0e62)))))) (q (q (q (q (q (w 0x1a442428b35017e 0x34407780e90e66 0x142425e85d50b9e 0xac43a0809f0502) (w 0x2cbc5988b2b04ea 0xcec37f83190e2e 0x14c597809f026a 0x2fe19d8b2f0fb2)) (q (w 0x142409a80ef1599 0x5438b809f00a6 0x2cbc3ec86ff0632 0xae205fc0bf0676) (w 0x1f32452c1af04ea 0x1a4424785d5139e 0x2cbc19d813702be 0x21bc59740bf817e))) (q (q (w 0x2fc4e688ad8676 0xcec3ec40bf965e 0x273e25d84ec939b 0x4d2595c4bb09cd) (w 0x1bfa456cb2f115a 0x2cc60e887170632 0x1c5a59ac33b0436 0xae418c827d05b6)) (q (w 0x6bc4e6820d0dfe 0x2cc215cc33b114a 0x26a43484b318676 0x3bc074838b0e66) (w 0xc640f787170a36 0xae415886ff165a 0x22b406885d50b9e 0x6bc5988217165e)))) (q (q (q (w 0xcec05f873b166a 0x2cbc4e68053139a 0xb6a05fcb2f013e 0x173c574427d84fa) (w 0x26a620083ec8573 0x2fe19d80bf0e85 0xcee10d81cd107d 0x27360e5891905bd)) (q (w 0x22b6597809f1159 0x2cba13ec27504f9 0x2fc18988ad102e 0x120424186a6817f) (w 0x13ce2798612902f 0x199a15cc4830571 0x19da309c6a5088e 0x2042456c773088e))) (q (q (w 0x2944394b31888e 0x1cec189870c966b 0x2ce60748b34966f 0x242e007890b14c9) (w 0x4d259dc0ef05bd 0x1c1259ec0a5001e 0x26aa375c6eb063e 0x123c3ba4b3f891e)) (q (w 0x16625a0c8170d2e 0x10f42854b438866 0x1c3c18f86f48a17 0x1c0c18f86e88deb) (w 0x1cc1d5803c968b 0x176c37c4b4780d6 0x288409789bc9693 0xc7c3264a21937a))))) (q (q (q (q (w 0x102c062464b8c96 0x27c00d840b819a 0x17540a789aa9697 0x265c30f864a969b) (w 0x1be45a6866b013e 0x1bd418f88170d16 0x1bac2ee85db135a 0x26f451080e901de)) (q (w 0x1bba325c5d50fb2 0x19fc34186450872 0x17742ed8a710cea 0x19c433380a50022) (w 0x26b456d81330626 0x1bae32580530baa 0x834062827905b5 0x2c205420d800e))) (q (q (w 0x102e00d819d0432 0x192c19f830115fa 0x91444b864c8ddf 0x1c5409f848f0dde) (w 0x1ab459785dd0e1e 0x192c2ea868d0cda 0x187a377c6eb0bee 0x1b0432486c7091e)) (q (w 0x2c9a30fc247048a 0xcfc18183010816 0x1a1c3348b2f0c3e 0x1bac2fb86ef0642) (w 0x20f2205c64b0baa 0x19b4190866901d2 0x192a30fc40b0c96 0xc8457846eb80a6)))) (q (q (q (w 0x31413c86ef964e 0x8fc16d800b0006 0xc1419f820f0472 0x102c32586eb0bee) (w 0x832375c61f017e 0x2684143420d8022 0x86c40482d90d7e 0x1adc2408087041a)) (q (w 0xb0436086c7164e 0x27c2106c0ed03ee 0x1c540a486f58792 0xc8432687050e1e) (w 0x17542e780ed041a 0x8e412285dd0dd6 0x102c182833f047e 0x17dc325861f017e))) (q (q (w 0x4441d7803a841b 0x21c122820d021a 0xcfc11c823f0dde 0x17dc32580bf060a) (w 0x1bac4ce840b0c3e 0x20f4325420d8816 0x2bc2205c0e9075f 0x1a4230fcb2d0626)) (q (w 0x2b32375c68d0626 0x142437cc1330026 0x4ca40bc64b01de 0x265e3fd88978022) (w 0x192c0298817166e 0x74428e4817875e 0x265e0298996933b 0x1e6c4d0c5771481)))))))) (q (q (q (q (q (q (q (w 0x123c28588b11466 0xb642ed879d0f3e 0x294008875d1666 0x1c343b680530266) (w 0x192c2e789970d3e 0x3bc068840b041a 0x1be2205c817075e 0x102c28483af01de)) (q (w 0x1b021d7c64b00a6 0x1922205c70f0642 0x12c4286450b9022 0x176c59886c48df3) (w 0x19340a289ec902f 0x176c122840b0e26 0x192c2ea833f0bba 0xc841d785f7041a))) (q (q (w 0x17dc180833913db 0x173c37c49f1875e 0x1c4237cc1bd0ba6 0x148437c856f113e) (w 0x1c540e884470e1a 0x27c42ee8aff0816 0xabc13a82810e26 0x192c18089ed052a)) (q (w 0xc841d785f7041a 0x13ac4c6870a855f 0x6bc0dc8219001e 0x176c20582bd0e26) (w 0xc842fb80a90bba 0x175459f49ed852a 0x8344f6864a93e3 0x2cfa4f6c2af075e)))) (q (q (q (w 0xc14389868d028a 0x17544f6833f0bb6 0xc841d785f7041a 0x1bba4f6c3210e2a) (w 0xabc4f68239047e 0xabe1d785f70c96 0x102a236c46d1351 0x9141238649102e)) (q (w 0x17dc106864b0baa 0x86240bc3af055e 0x288659289ed8346 0x1afc4c686f90d7a) (w 0x74435f852103a2 0x1b14180833f04fa 0x27f237cc6c70bb6 0x72c5938a41833a))) (q (q (w 0x2bf4024821695fb 0x111c37c850b15fb 0x176c20586c50546 0x83432585d50bba) (w 0xebc15786ad0bee 0x124109420d902e 0xabe120819d0427 0x2c621d7c00b14b1)) (q (w 0x142e0f78187031a 0x29222e6c5cd0959 0xf842b2464b8b72 0xf5e1eb83568df3) (w 0x141a40bc0ed08e5 0x120435b4a49870a 0x2cbe1e587c694b3 0x2cce1c2837d0f9d))))) (q (q (q (q (w 0x2cde1c9896f06ad 0xd5a59fc5d903e5 0x293a5a6c52709f2 0x2d365a685070696) (w 0x2be45a7c1a303a5 0x15bc1328b4e96a3 0x2d3c2c38b4c969f 0x7ac2898b2716a2)) (q (w 0x12ec27681b10d76 0x1ab25a6c36d0f9e 0xd5a523c6c5148e 0x2d4e35d84f91556) (w 0xbb452380cb0cd1 0x1f3c277800716a6 0x161c00882850aee 0x2d445a782810d76))) (q (q (w 0x12ec1b684ed031a 0xe4c4428a0a948f 0x163427e859f06ae 0x1aec133856f134a) (w 0x2c9c0e78b4d14ee 0x12ec27681b1148e 0x99c2ba836d0f9e 0x6c45238b27039e)) (q (w 0xdb43e784bb09da 0x63428582668b3f 0xa6415085fa8a17 0x82414680290392) (w 0x1bc324822d040a 0xb0435689bd164a 0x142c355853504ce 0xe1c2c6856f04a6)))) (q (q (q (w 0x1b14283834d0706 0x65428486b90d52 0xdb43e784ed0362 0x7bc0ec818d0d82) (w 0x1464426852f03ea 0x27620fac4bb0b3e 0x15b41f486b7137a 0x1f3c27e83570b06)) (q (w 0x12ec2cf884d06da 0x142c35585350d76 0x7d427e8357134a 0x1f3c35d86c10a5e) (w 0x167c426851906da 0x1f3c2a486c70976 0x12ec2cf851906da 0xe1e1ca83b883eb))) (q (q (w 0x13f635785ad0d8d 0x2112285c3830a0d 0xc6618c82c1135a 0x152621c843b0d05) (w 0x19a22cfc4470ce9 0x167c3b145fb888e 0x120c32545498a92 0x176c22386c48b3f)) (q (w 0x1a1a325c6b10cd2 0x5c40b686490dca 0x28c06646a9826e 0x7d436146b98036) (w 0x6dc0d882188dcb 0x283609c8a0c9417 0x291e38183130e61 0x2d3623d84731681)))))) (q (q (q (q (q (w 0x1922314c6010c51 0x44a5a7c14b02ba 0x9345784b51874a 0xea428d4b538496) (w 0xbc406a82cc96ab 0x2d6604380ce96af 0x2d62410c5391041 0x11625adcab30562)) (q (w 0x17da5aec34b06a2 0x2d3c466486f90de 0x21262518848919b 0x276a045c49f0115) (w 0x128440e49db8b56 0x20762518a428943 0x286a4bcc5cf12f1 0x126c4d1488b9116))) (q (q (w 0x286e1898a809347 0x2992521c155136d 0x6245a54a658016 0x2d2e0c88b5a9503) (w 0x11a2251c4a31495 0x127c2314a4b893e 0x2d6e24c84aa88c7 0x248a5afc31312cd)) (q (w 0x131431f43118622 0x18fe18988ec898b 0x1502491c3151001 0x126425445418ba2) (w 0xc7618e84a096c3 0x2b7224fc49f15a5 0xc8440e444d889a 0x203e0ad880e8943)))) (q (q (q (w 0x295a40ec0591599 0x59c3544acd8b52 0x2b4e09f86a68d53 0x2b764d2858d0add) (w 0x11ca4e2c5331389 0xe544444b6388f6 0x2d9e2ea89b696cb 0x292a5b4c2f10c6d)) (q (w 0x1a425b5c3b90716 0x2a0c2834b6d829e 0xe9401e4b6f89ce 0x1e5c27887aa807b) (w 0x2dc60e98518874b 0x292a5b9c0550635 0x15c4654a4b87c2 0x1464426852e96eb))) (q (q (w 0x1e4c27887a6909b 0x2de63c4819296ef 0x2dee3b085790ec9 0x138610c84e10775) (w 0x2df618183010325 0x1e325bfc7b308e5 0x2e063c487850af2 0x132c0c94b838326)) (q (w 0x7160ee81c4970b 0x77634383210d19 0x1754324864b12d5 0x17742058137064a) (w 0x8342fb816d02de 0x176c3894b87908a 0x19343368b311713 0x5bc0b68b870642))))) (q (q (q (q (w 0x8342ea82fd03ba 0x17dc2ee840b108a 0xbfc135826885fb 0x205c30782dd07d6) (w 0x1c0c382861b01da 0x110423d84810916 0x2044255843b088a 0x83409b83190baa)) (q (w 0xf24383870105c6 0x102c192864d0cda 0x5b40b782fd0bba 0x211410685f703ba) (w 0xbfe02b821885fb 0x9e4593860f833a 0x2e1a408c7ff022a 0xbf60ee82fd0642))) (q (q (w 0x2e1e35b83210e09 0x100e2028403050d 0x1c4a5c5c48f05f9 0x2e3e3888b8d8af2) (w 0x2e3c19088bf0d85 0x2e4607982de971f 0x2bfa5c9c0571479 0x2a4c3774b9583a2)) (q (w 0x8644c181cb033a 0x26f44228057042e 0x2a4e2ed85f68ddf 0x2a4c2bb86ef171d) (w 0x1bbe5c585cf0b86 0x1bbc12286a902e5 0x211410689bd0baa 0x3e42fb85dd0816)))) (q (q (q (w 0x111c5c4417385fa 0x19340b8866d0ddf 0xc8425484ab0792 0x83409b85d502e6) (w 0x17dc2ee840b108a 0xc8438641739716 0xe545c84a938d7e 0x148454981d110e2)) (q (w 0xbf407c81730a3e 0x102c4de884505c6 0x12fa0b9c5f70bba 0xcf457f42fd8346) (w 0x17dc19e820c90e3 0x2bfc4de4b89908a 0x23242054b8b9712 0x2a4c0b985f70bba))) (q (q (w 0x2e461f5856c971f 0x21145c581d1171d 0x1bbc2fb4b8f937a 0x193433683c9095a) (w 0x123c0ee816f02da 0x83409b85d5171e 0x21142fb85dd0816 0x2e3e07684748ddf)) (q (w 0x3b423a881105b9 0xc145c48481170e 0x26f45c581cb0bee 0x11ec3778321108a) (w 0x204424781dc9023 0x17dc2ee840b1192 0x2e2c0e88a9302e6 0x204602d89bd108a))))))) (q (q (q (q (q (q (w 0x5bc0ee848f1191 0x102c10688110c92 0x2a4c0b985f70bba 0x26f44228b8b03a2) (w 0x86a0b9c6ef0642 0x189430e440b8092 0x204602b821a8ddf 0x2522422c8bf0b31)) (q (w 0x2326215843106fa 0x1b1a45ec8bd09cd 0x53c5b3494982e6 0x21340f785189527) (w 0x2e1e1ed8b6296cf 0x268623289a10b8d 0x202435e8afb0d55 0x1b0443c85330a6a))) (q (q (w 0x2bea355c3350bba 0x14cc35e4afb847e 0x2c9c16086aa9713 0x29ca355c3030602) (w 0x1afc35b8b8b877e 0x2e5e2d485ab15ea 0x25242eb84390d8e 0x25245cb85d69733)) (q (w 0x10cc35c864a972f 0xc945cc86b5172e 0xccc1818301164e 0x123c2ed86c5066e) (w 0x41c36383050d0e 0x7d435f464b8d56 0x169c2d486ab8d86 0xc64106866e8d73)))) (q (q (q (w 0x2e6633c8192972f 0xb3a5cdc77d0325 0x14e43c74b9d8632 0x28a40174b9f8a76) (w 0x2e8606a86969453 0xb3a591c3191645 0xc7c37e4ba38b6e 0x16cc4534ba58632)) (q (w 0x2e860718ba0914f 0x2e9e04b843b0115 0x2ea62d985af0e49 0x2eae04e80930ce9) (w 0x1a025d6c25d051d 0x19124d5c1071356 0x45a5d7c153029e 0xc644824bb18076))) (q (q (w 0x3640718686920b 0x19b404a87029767 0x41c2534bab9756 0x64a5dac447094f) (w 0x6644464bb78ef2 0x256c46484729773 0xe043d64bbb87d6 0xc644dc437b86f6)) (q (w 0x2ef604e82909373 0x258a5dfc3190599 0x165c3f384d90aee 0x2f060cc84ae92c7) (w 0xfac53289470ff5 0x48e0838122928f 0xcb25e1c3d30ab1 0x2d9a5e2c29d0286))))) (q (q (q (q (w 0x71a5e3c5190a9a 0xc6416582cd005a 0x2f2602187de859b 0x175a4b0c3e112c1) (w 0x41c2eb4bcb8632 0x24c43d8873c979b 0x1c340cc878e8f63 0x119a410c2091042)) (q (w 0x21405649318b72 0x67410c40858bda 0x2f3e01f831c8bdb 0x176c3af882b0e61) (w 0x7dc5a2853b0bb2 0x8125e8c7030332 0x6640fb8b450a76 0x249456e4bd38e06))) (q (q (w 0x88c2f5826b0532 0x1b443ab8bd3044e 0x1c0c0cc81f7168a 0x15fc2cb49258ec6) (w 0x156c25c86330bd6 0x2f4c5bd859697a7 0x1d943b186d10eae 0x18cc4f585ea97a7)) (q (w 0x2f562e185a70972 0x52c5ea851f1785 0x1b443ab89990d6a 0x2f562ee87310eca) (w 0x122c25289eb0989 0x16442a48bd5087e 0x1d943b186d10e8a 0x164627785dd0e62)))) (q (q (q (w 0x18cc2f5857f0b31 0x2f4c2c8887d0972 0x1d8c368875710aa 0xc5429d8765020e) (w 0x1ad22c8c5dd0e62 0x15e425c4bd39332 0x179426286150b2a 0x8a42c88654898b)) (q (w 0x17743988225043e 0x144c5e14591843a 0x14410b83b909c2 0x15bc5bd44e187a6) (w 0x1f9c2cb82530aee 0xa9c38185dd0e62 0x1cc43b184f5034e 0x15fc56345138bba))) (q (q (w 0x2e5438d4ac78af2 0x1cc43b282eb1787 0x7845634bd58bba 0x17125ebc5c70b92) (w 0xcb40c2859303c2 0x122c252861b13d6 0x786221843f17ae 0x12963b285ad1785)) (q (w 0x1d5c3a2851303c1 0x1cc43b287630da2 0x1ba42528bd50bba 0x12c43ae821d0b22) (w 0x1d7c2ee8a470ebe 0x13d4153859a83c3 0x144e2ee87310ec6 0x19541178ac70b29)))))) (q (q (q (q (q (w 0x1b443ab84d509c2 0x177439887650ec6 0x16443748513043a 0x21f427944d58eba) (w 0x138432a44f38b36 0x13cc15284c5045e 0x13545eb848b090e 0x1b443ab87450a26)) (q (w 0x1cc43b281070ec6 0x1ba42528bd50bba 0x291c3ae821d0b22 0x7863af85dd03c2) (w 0x195438d815d0c85 0x13165e3824903a2 0x1cc45ea88550655 0x1d7425884c50bba))) (q (q (w 0x1d7c2ee87310eca 0x16f42cb44c583c2 0x13d41538bcd0656 0x177439887650ec6) (w 0x1ba429d81e10ebe 0xbd451d44d5898a 0x2154319832b09c3 0x1b443ab85a70972)) (q (w 0x1d7c2ee87310eca 0x14ec2eb84d503c2 0x291c08384c50dd2 0x2bfa0f0c75f0bba) (w 0x1c6c262c1d1178e 0x7445e344d585d6 0x12962d684a50e36 0x4dc0a58adb0d69)))) (q (q (q (w 0x1952279c15b0cea 0x52c0ae86b51332 0x78227ac15b0cea 0x1d92289c1070fca) (w 0xe5428e44a5894a 0x12943748925037a 0x1d8425c87550c66 0x1d9428985a70b56)) (q (w 0x7860f0875d0962 0xc6438d84c51689 0x786258875d03c2 0x1d94289c1071599) (w 0x1ad451286948b23 0x164e09b814b02aa 0x271c38d85958662 0x41c4c487648b2f))) (q (q (w 0x291a0f0c1e10a6e 0x59c106461b864a 0x1c6c417854902e6 0x1d7c3b287630632) (w 0x247c10647e58bba 0xc6438d870302e6 0x186c39887e50eca 0x21f43b041e183c2)) (q (w 0x1f9601481c88c37 0x1d9427ac4f50c85 0x1d94083861a905f 0x7842ec875f0a66) (w 0x17ac0ec884c8c37 0x2f4414b829b037a 0x156c25c86330e06 0x165c36887570c36))))) (q (q (q (q (w 0x1c6c26286e90eca 0x17642ed8731105e 0x186e258875d03c2 0xb32417c1071371) (w 0x14cc5e642cd84da 0x131438d85ad123f 0x1d7c30d822b0dd2 0x176c39887650bb2)) (q (w 0x186e258875d03c2 0x1d7c3b285a9123d 0x186e30d81e10bb2 0x249624584870c39) (w 0x7842ed8a470c35 0x186e0de884c83c3 0x1f9410441d983b2 0x13d438d47e5840a))) (q (q (w 0x17ac14d870289eb 0x165c19782f505f2 0x13d42c986d10eae 0x13d60f084b50c66) (w 0x1d7c262822b0dd1 0x13cc166832c9477 0x8ac11886250dd2 0x1b443ab85d90ebe)) (q (w 0xb3617585ad0c02 0xc9437484f311a9 0x18cc27a82cd05d6 0x19d2312c1e1096a) (w 0x27ac407814b17a6 0x189411489fb0caa 0x1d5c17582cd0ec6 0x12d430a86330da2)))) (q (w 0x2352166c4f503c2 0x27ac4fd86e917aa 0x28ec2ec87630b26 0x1b443ab82cd0e36) (w 0x18543ae83250962 0x13d410e81e1096a 0x59b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950939722170378),(23,95663820357678),(30,111611974221965),(65,836884343074577904961510359124),(66,64469342855604394662855955021918552082),(69,517963990832963606),(85,8412683683694915084441),(95,12416393279),(128,121508115734677),(131,95),(145,279240771163570190),(185,10604224575),(194,14905419600110310195234),(205,1324114368627277863),(226,2028392006581302911773276692037642),(227,10994736874783114616842),(228,10994736881380184383498),(236,1080993118352154667),(238,86871888093212),(240,117654657196118),(241,2271899778577775247328590166507581),(248,66498447071048940483936400),(249,8855495625550381531290),(250,1094503917570736158),(262,12550668351),(265,792729753094504593),(298,2028404386284037923462673126932490),(301,136355885326525),(304,133055538471123),(305,11289920815357093109778),(312,4612235508163488981045),(313,170161456621576387110593497139729249402946),(318,102816753819818),(343,96218677321873),(348,4243161012352271491098),(349,136352328261784),(351,136351858401432),(358,64682143512837080333426750),(374,74962256293719262833090758),(382,133056142106791),(383,11812593830),(392,562985691509047338),(396,516155),(397,16174882958),(398,409860003831472142),(413,837765749569536142),(420,14794739153262386675778),(429,179227241021511),(433,8523422700980582056135),(445,1094495120404390089),(451,129207314808974),(452,65289669010057027776749704),(454,1486246156249423882),(466,1117019159747502185),(471,11812593815),(473,13959807113),(475,133055739773139),(491,8892357580805304320145),(497,1085496717980950733),(509,14497275985),(513,7859263338288086687922),(517,96218677297297),(520,129206374768782),(526,48384350666774),(528,1026940026482221198),(550,1121529362753708233),(557,134704604553426),(561,4501419935184466886730),(566,121510397894811),(586,14430109841),(591,517963990832963654),(592,391843406298734606),(593,544983389170819097),(594,8670987645818764222550),(595,6174736464),(599,4464503913093844484121),(602,194620672491619),(603,136904701657289),(604,194621209395299),(606,15705358563),(607,16242229475),(608,16242262243),(610,129207784399023),(618,581900130668931617958685843517),(619,896276805966422114),(621,4464621033075656671270),(624,123617277192009961460531234),(633,963866533296611361),(637,1085494518957285542),(638,102265185591326),(640,1117024664621465800),(641,1080992019110232232),(642,1117020816129196200),(643,1117024664621220008),(645,1117024664621293736),(648,68725584363600),(649,68727060914238),(658,2271899778577775247328590166507564),(660,1085496717980573866),(662,1085495067303870637),(663,131957301805228),(670,15053047628335269330990),(672,309521886523473356839325499480),(676,136353804386393),(701,134705946779861),(704,1121529913046376658),(708,136355885498548),(709,134706416484532),(710,136355885252788),(712,963832449845608510),(713,963873130366378017),(714,64684430819011534462058544),(715,64682143422746394477658160),(718,14563532854),(719,423388398255300637),(735,87421711761553),(742,67625871343648),(752,1751936541212688394),(753,8855477601807164031120),(754,14315123789751604543522),(755,1823994135250616330),(756,1842008533760098314),(757,15089887040847405711394),(758,96768768680078),(759,14647165183078376472610),(760,11548112178695171801122),(761,14499591248083033849922),(762,14462751817976563679278),(763,12886196287),(765,711652312129151006),(766,2150183021712667094620374800023562),(768,3350827),(770,1382641371768307722),(771,3350835),(772,1026926829993599151),(775,11812593833),(776,391843406298734618),(777,1116978479696125980),(778,3187043),(779,1094495120471548105),(780,3187015),(781,1080993118353195051),(782,15052993570294320398402),(783,864790096045735999),(785,30830265051111517839310858),(787,972886933268275348),(788,2711851),(789,3187027),(790,414381198463688735),(791,396364600662482975),(792,4243165518152532975642),(794,129207382007962),(795,563016481593065532),(796,1067478470241165512),(797,409868252249038874),(798,14497276054),(799,35737819283481),(800,1053945129088696474),(801,562985691509030944),(805,869298644481982494),(852,58336611337117062203686942),(853,1040418382992457758),(860,1040418383730794526),(868,517946396431925270),(882,1058472916629209118),(885,105563585765404),(886,563017031415726109),(887,18777373889419200718953653516160606242),(888,1022377595532795942),(889,1117024664621359281),(890,4612194976868434444305),(892,4501523521824455581746),(982,1094495120471548102),(983,864786793550454801),(984,8855301942176215605295),(985,125359158403281),(986,13557637262),(987,1026938926232289433),(988,131956831797359),(989,33247747651866065744683025),(990,2398355983548618637329),(991,4058747620858488348719),(992,1117019161626460249),(993,3357699270320807403551),(994,1117024659184681049),(995,129206576586950),(996,112713499271313),(997,103366643826715),(998,15503851679),(999,1094503917638443206),(1000,118761685827727),(1001,14497276112),(1002,1026940026482163865),(1003,544999334170386520),(1004,12886327359),(1005,127008157278374),(1006,48383880863775),(1007,3468280637427441385486),(1008,1080990364070625361),(1009,13960265895),(1010,6044430440735662447284741625708582),(1011,544971292731129894),(1012,752161617890566242),(1013,13557612695),(1014,129207382008018),(1015,74962256293719262832951494),(1016,1094495670428688586),(1017,69823804902812966394978326),(1018,1040456872677785742),(1019,1026940026280788110),(1020,125358554357905),(1021,1058448728514674830),(1022,33249260347934903160397866),(1023,111611974123661),(1024,4169256928722756689952),(1025,1080983767806247005),(1026,8855139778499468304443),(1027,66528238821432),(1028,8670739917045080899614),(1029,110514207334542),(1030,544999334170386519),(1031,544971293200973849),(1032,11745444006),(1033,4501528034769931788338),(1034,128657491705979),(1035,990912328639144093),(1036,131956831281259),(1037,2398355985747641892881),(1038,1053962172861112479),(1039,13557612719),(1040,579425455678748761662148698126),(1041,8043744274978979127376),(1042,127558852591791),(1043,4611978786491987329072),(1044,1117026313418776754),(1045,34156212980577554080808998),(1046,118211527385238),(1047,8389509179),(1048,28412044404924499361996814),(1049,30238650343438),(1050,12483764403),(1051,562985691509096479),(1052,914316493377454108),(1053,1026926830329102489),(1054,96218006151322),(1055,1053944579131490446),(1056,4501528034771005661234),(1057,119861130018911),(1058,74959230532233083786559518),(1059,119859250683962),(1060,396364601467789343),(1061,127008023118026),(1062,1080993118353195178),(1063,127008760971415),(1064,1080983764853260320),(1065,6604483851631446155290),(1066,1117010368217661497),(1067,136353803870262),(1068,4169243410226689130510),(1069,869293696008290350),(1070,96768768688287),(1071,3357699267022003896351),(1072,963869287847886934),(1073,14315123807345938333762),(1074,98967590600828),(1075,16309330098),(1076,986391133402873998),(1077,10603716655),(1078,8043645175991202480160),(1079,12886073407),(1080,106114617524385),(1081,96217939001494),(1082,118211460276366),(1083,14698545357),(1084,1080992564033478686),(1085,85766269542459),(1086,563013182722654270),(1087,869297544366366874),(1088,125358755405983),(1089,6309335972843526832202),(1090,118761685827751),(1091,116560246309013),(1092,1026941125120966798),(1093,1117026313418997970),(1094,4058499894839288782862),(1095,131957099716711),(1096,1080978823158759568),(1097,1080983220869267598),(1098,131957100232815),(1099,91819959640206),(1100,72846304000435343800713352),(1101,131957301846188),(1102,131955691233424),(1103,563016481593032760),(1104,15503851662),(1105,4611978786491785805853),(1106,1116998273120755879),(1107,4243030393119402549274),(1108,716158662750707862),(1109,968361341596418201),(1110,1117012564556595289),(1111,1035947767102824487),(1112,66528238559257),(1113,4612235521361185693788),(1114,34156212980569307139530766),(1115,102816753819802),(1116,247613398103517356855681761290),(1117,247607957051759260403119570954),(1118,8523413666837184806968),(1119,1116979576859156510),(1120,102816283836477),(1121,752161617823416390),(1122,9150639008432972570679),(1123,4612231017210325721117),(1124,8412710711340798935190),(1125,13959880846),(1126,105563720646689),(1127,2398355982998258786326),(1128,47834124779545),(1129,1085463728604979342),(1130,614082944100835068621523222560),(1131,121510196510876),(1132,797172872333721632),(1133,806178421918326806),(1134,2398355985748178763801),(1135,1116976274834137143),(1136,36876480744837932821069866),(1137,869297544366383261),(1138,990912328639144095),(1139,544999332492271641),(1140,8080448617439472869519),(1141,132506453704913),(1142,292768064330924057),(1143,33249260347934903093248014),(1144,14430150806),(1145,10738720918),(1146,129207314727054),(1147,65289853522526062886723734),(1148,33249260347934903160397838),(1149,4464404833902042415136),(1150,463901551636135983),(1151,864795044317855900),(1152,109413219557518),(1153,1058448728581857422),(1154,517946396499173414),(1155,1121530461661241528),(1156,7084261359569871495198),(1157,1089990971020722319),(1158,4501523521823851372599),(1159,711654505246343185),(1160,252231819058208793),(1161,544965794837291033),(1162,15369691238),(1163,8412701700842472407194),(1164,103915594293390),(1165,96218677321870),(1166,950326599302791218),(1167,67077793439806),(1168,58336906516558436010918024),(1169,508942495779250208),(1170,15053106169082238533698),(1171,8929021365024385925136),(1172,614091710584585833374241325254),(1173,127008090284242),(1174,129207314825370),(1175,128101225529400),(1176,3468402267055859392538),(1177,134698295427128),(1178,13557612703),(1179,9150449786876590481433),(1180,11208482970),(1181,118761685852310),(1182,8080624275417260540046),(1183,1094495120404332698),(1184,127008023068814),(1185,7084252354570109820987),(1186,544999334170386488),(1187,8966176086146227331247),(1188,10603716638),(1189,114362766712991),(1190,132505581207753),(1191,118211594494102),(1192,8855301946026721869968),(1193,14430126230),(1194,111063963394207),(1195,1089970077414260850),(1196,4612235524110098907218),(1197,120410617782426),(1198,1704138),(1199,4058752127208773836847),(1200,36876517660835281210138679),(1201,4928925148426160401121841047330854),(1202,8043744272225300602907),(1203,2398355982998929932313),(1204,8486186851289478258712),(1205,508958440845213713),(1206,1094495120471548054),(1207,1094498968963555482),(1208,837768498281513018),(1209,129207314809030),(1210,553993337540182041),(1211,648548036309671951),(1212,553960348433203222),(1213,133056142303399),(1214,127007620407462),(1215,986391685037965471),(1216,118208238706842),(1217,8375664079363223412878),(1218,563012083009732682),(1219,409860003831472150),(1220,563010433742258238),(1221,3468253615829677219862),(1222,544997684231471129),(1223,127008023134358),(1224,68725584248858),(1225,12685099187),(1226,716156463458951310),(1227,1058448728514625695),(1228,10671562897),(1229,1089977225246490778),(1230,1058470170803527855),(1231,986376289995956366),(1232,4929066278124774800297141605990426),(1233,47833453879321),(1234,133605831123122),(1235,391843957598208031),(1236,121510666354899),(1237,8928908745346887942176),(1238,1302582),(1239,8080583716078216740896),(1240,15772287181),(1241,118208171557006),(1242,563017031416119387),(1243,563001636373659677),(1244,68726859481147),(1245,6789122479188201341073),(1246,11678236735),(1247,102262970998838),(1248,4169256928723025125408),(1249,15571149026),(1250,544997684231815238),(1251,562985691509096496),(1252,128651115585590),(1253,3468402267055859392541),(1254,842269349196808334),(1255,1094503917571063974),(1256,1121511219872202896),(1257,442398),(1258,119861331804371),(1259,114362498277535),(1260,68726859456574),(1261,4612095880082298912797),(1262,14497276114),(1263,423388948413816861),(1264,1053962173196845198),(1265,8043649713130699931790),(1266,15089733922307694649371),(1267,118208238706833),(1268,14430126282),(1270,127005405601934),(1271,292768064666533919),(1272,4612230988619063730201),(1273,1058466873409683661),(1274,136904701657257),(1275,96218006151318),(1276,4612235493320014839850),(1277,117269494144196338226946082),(1278,96768768655505),(1279,1116928445541433369),(1280,15906480330),(1281,549489738181656650),(1282,13288718417),(1283,563010432668254239),(1284,8929305124793776562390),(1285,128104850071694),(1286,28412044404923949471973401),(1287,87971601760401),(1288,8412701696994047139994),(1289,423388398120861725),(1290,15503999142),(1291,869282149525799054),(1292,7674566194725924225164),(1293,4169256924873861890073),(1294,563016481593163864),(1295,73752592536779443454320793),(1296,127008761053359),(1297,10738720922),(1298,102815075917981),(1299,4612109407376003186762),(1300,102266259095598),(1301,68725584363552),(1302,10738720921),(1303,10671595673),(1304,279240771163602966),(1305,549489738181656602),(1306,1058448728716075162),(1307,8671010157771131052174),(1308,563016479981961241),(1310,15503802510),(1311,109412145684622),(1312,96768768680081),(1313,563001636373930013),(1314,129206375014545),(1315,117660629778495),(1316,1117024664621359272),(1317,4501523517975896342554),(1318,1080993118353596618),(1319,8966198612941531087050),(1320,1080993118353580236),(1321,517974437468553278),(1322,13557227662),(1323,549501284127588414),(1324,981871588574732318),(1325,517974436595875899),(1326,118208238706830),(1327,4501528034770401583191),(1328,66499000144567690397483039),(1329,698105774689484831),(1330,14430126223),(1331,851283146058317978),(1332,8634058126127090770062),(1333,1022384193340588082),(1334,549501283254911023),(1335,8929206035155875692742),(1336,869290946491195534),(1337,15772377296),(1338,1646737),(1339,1094504467595583690),(1340,13288718411),(1341,102816485294234),(1342,133605361385687),(1343,4612235521359776063547),(1344,6789163015433742418073),(1345,127008761258150),(1346,15503999081),(1347,8375371309098996416554),(1348,136355885252797),(1349,127008090284182),(1350,16241893555),(1351,133053457711258),(1352,544997684231462937),(1353,562998336161030169),(1354,4949509648649100976788615798947899),(1355,8855495625551522644155),(1356,950326599370039346),(1357,125358755201166),(1358,563001635836788765),(1359,833201669352685600),(1360,1026942225773822109),(1361,87971601793167),(1362,120407261962397),(1363,127008090284191),(1364,118761685827743),(1365,132506923581645),(1366,1121521666105204940),(1367,8670987640872774353070),(1368,1085497815613186190),(1369,1121521666105114777),(1370,8929215044004330766538),(1371,1089974476467503274),(1372,133606435258599),(1373,133605831098554),(1374,986391685037899933),(1375,1121529911972421813),(1376,53199119357155448965939336),(1377,10671571094),(1378,9003105606939157643476),(1379,2535600817310957248905853299654690),(1380,716158662750642318),(1381,1058470170803519662),(1382,563012083009699902),(1383,127558852821207),(1384,98531217857770063810674760),(1385,85770228736031),(1386,129207314882773),(1387,1090000867968205002),(1388,15503851665),(1389,96218006151321),(1390,1117026313418735794),(1391,133605831155925),(1392,1026942225639629000),(1393,563010982424281168),(1394,1085463728873414798),(1395,1058449279075868826),(1396,4501523518525920698394),(1397,1094503917571219669),(1398,109413152407694),(1399,1094478076094881962),(1400,98967590600758),(1401,869298643206905910),(1402,67626139844688),(1403,8966176092744169758924),(1404,1121529913046163637),(1405,1040437628540108969),(1406,56523923687580201645121566),(1407,11812593834),(1408,869296444452053046),(1409,1040456872476901575),(1410,1094498968963571890),(1411,1094498968963571898),(1412,132504708784326),(1413,2028404386888390116774549011972106),(1414,4612194960923368357905),(1415,64684099083895969310842941),(1416,127008761372838),(1417,102816149790893),(1418,1022377595465416742),(1419,1080985420631179408),(1420,56523923687580202316316702),(1421,133055739748507),(1422,127558852731046),(1423,797205857883873312),(1424,616567892894588971334980010152),(1425,4501487472134567903279),(1426,15503999119),(1427,810742502202261534),(1428,8412557569709665771688),(1429,1094503917638443174),(1430,864790096045736000),(1431,132506923409606),(1432,544997683627237393),(1433,1094503917571219657),(1434,118209245339802),(1435,601709891897330404602477609114),(1436,968376735967207581),(1437,986391685037899935),(1438,118210855952538),(1439,9187537018877153460378),(1440,14631010397),(1441,119305132736568),(1443,53199082463666751791022216),(1444,106114550005806),(1445,75263159357832243644145800),(1446,115459191160925),(1447,86871082803233),(1448,66498484158208914712928410),(1449,869293696008462390),(1450,1058460825156141226),(1451,37783433147766762685849629),(1452,65288783476248604570755208),(1453,50583642439712),(1454,119311374590104),(1455,292764215570333721),(1456,50583642505248),(1457,120410617364573),(1458,1058471271455735950),(1459,1080993118353236138),(1460,4612231017210392829981),(1461,62869382044766838754787354),(1462,864776894657339417),(1463,9150666051479267508390),(1464,8707921672960638042284),(1465,16174882975),(1466,13960077463),(1467,9150675058121249792105),(1468,1116991675178483832),(1469,1089988765688963158),(1470,1026926830597660840),(1471,8412701705241055862938),(1472,136355684065397),(1473,9150675030637351862389),(1474,124806650757288),(1475,120406858768467),(1476,1035914783298019358),(1477,15772377169),(1478,1116961434917298230),(1479,990912328102273181),(1480,1099011914909573335),(1481,15503802543),(1482,129205167063215),(1483,87971131285528),(1484,810742502202212376),(1485,1053941280395296874),(1486,549472143847800858),(1487,128658296397871),(1488,981870484633411611),(1489,3947882487940049616922),(1490,12482764847),(1491,517963990765592601),(1492,128655343706227),(1493,117657944973335),(1494,4243030392569445408790),(1495,83572547657757),(1496,544755279439118145865691332752),(1497,711654509138894875),(1498,66526628151321),(1499,1035926881885814886),(1500,33249260316405857410867214),(1501,8966144560948835467414),(1502,3210012722792375828511),(1503,549472143847866394),(1504,36573806464468972835561497),(1505,8670933581732514545722),(1506,2398355985748178755609),(1507,129207784317098),(1508,28412155049360144600317969),(1509,67077592039483),(1510,8188182590),(1511,644064778452729887),(1514,72846451565363140290592829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17640838a570ebd 0x18960d18a1489eb 0x175a4f5c5a909e9 0x165a51dc6e90a72) (w 0x27ac192859790aa 0x12c45104a57859a 0x41c51d81e10eb6 0xb342d48a57043a)) (q (w 0x282c5b742cd8eca 0x18943744a3b89ce 0x12c42eb853514af 0x1d7c08381e10eb6) (w 0x1cc43b285ad0bba 0xa642f54b45859a 0x28543ad42998542 0x98a150c4b103c2))) (q (q (w 0xa34148818300f6 0x1c0c15081950fca 0x1d9408385d70b4e 0x12d431986070c02) (w 0x1314374853503c2 0x12c45a2871b0eba 0xb3439885dd0ebe 0x17742c8875e80f7)) (q (w 0x8120c1c2cd0e62 0x1c0c0ca829903b2 0x1d8c36887570542 0x12d4319807b0bb6) (w 0x1314374853503c2 0x2d1438d81830eba 0x1cc42ee875f0962 0x2d1438d407b859a)))) (q (q (q (w 0x14d43ae86e9098a 0x17743af84b10a62 0x22f20c1c2cd0e62 0x2b74129828d032a) (w 0x88c2f58ac704d6 0x18cc3748703044e 0x1d7425a8761098a 0x2d142d485a70e36)) (q (w 0x12c436887570bae 0x1d9408381e10eb6 0x176c3b185dd0ebe 0x60c03d82cd0e62) (w 0x1c0c111829883b3 0x12d426286330dd2 0x7642d4871b0eba 0x1b443ab85d7168a))) (q (q (w 0x1d9408381e10962 0x176c3b185dd0ebe 0x60c03d82cd0e62 0x1ec2ed8a4680f7) (w 0x766523807a8307 0x78633a8b310ca9 0x5cc106816702d2 0x88e18c871b0baa)) (q (w 0x1ea113c0e90b7d 0x1d940c187630446 0x1774523418383b2 0x1ee03d81830ebe) (w 0x13cc3b284d5065d 0x76632187648307 0xbd40e2829b0b29 0x26142868031065e))))) (q (q (q (q (w 0x7dc03d86d10eae 0x148429885a909e6 0x60c3ae81d90e36 0xc6381876509e6) (w 0xb7c07480ed1085 0x1a542eb850d037a 0x1c6c19582e305f6 0xc43984183938e)) (q (w 0x3b44c887548063 0x147459f838b01a2 0x1c6c2c9832e838b 0x29b437441d98b5a) (w 0x7660ec81070447 0x66443089f50eb5 0x73c3b0820515f2 0x175c0e285a7037a))) (q (q (w 0x14d408387030dd2 0x1a54175871b0dd2 0x7163ae81d905f6 0x177a0ecc0ed0c69) (w 0xc4398853f038a 0x27ac42a8182838b 0x1ba429a873100f6 0x71429085a90062)) (q (w 0x15c3fd40318eca 0x1d942798642838b 0x1d540ec86948533 0xa8623d8481091e) (w 0xf241dd80510ca9 0x25ec15084ab077e 0x174439884f3038a 0xc4299875b0976)))) (q (q (q (w 0x1cc43b282990e36 0x2f320e2c6e90eba 0x1a5214cc7650b5a 0xbec16f82a181da) (w 0x16ac3aa832f05c6 0x74408385d709e6 0x1cc43b282990e36 0x7163ae86e9038a)) (q (w 0xa6617d82a1161d 0x23d2150c5351799 0x13741048359007e 0x1d5425d875b0332) (w 0xa842d385ab0ec2 0xc403d87650e06 0xc63ae81c50a6a 0x1484298807b0305))) (q (q (w 0x16a427a88550b52 0xeea018c0310e62 0xc43b24183807e 0x71602889ec8063) (w 0x195410e85330eb6 0xc411586e9046a 0x20bc3b242cd8e62 0x1ba410e8bc3059a)) (q (w 0x1d7439880310456 0x13160268130859b 0x1cc41158a210dd1 0x1d9226ac031043a) (w 0x26e227ac2cd13d6 0x1fa44fe450d8a62 0x1ec26a875b09e2 0x195411586e9043a)))))) (q (q (q (q (q (w 0x14c43988031046a 0x135627a8763059a 0x87426a81c50979 0x8d432a822b0dd2) (w 0xb3428487310062 0x38c2df86b48063 0x1d5449880d112ca 0x16a4252875c859b)) (q (w 0x18943ad44a58eca 0x1d72252c4a5123e 0x28dc1de44d5959a 0x135402b836d09eb) (w 0x218226ac765020e 0x8fc11c82db04ca 0x13640ca8215066a 0x13c44dc871b03a2))) (q (q (w 0x1d6c25e84bf0a66 0x41c03d84a509aa 0xc42ed87630eca 0x88e0838223094b) (w 0xe545288a010a2d 0x1d843aa84bb09ab 0x14fc11185a70b56 0x257c38142238eca)) (q (w 0x1294374853500f6 0x176c3b1875b09e2 0x2622018c2230062 0xc43ae4223820e) (w 0x17642cb40318b22 0x1d7c3b285dd0e62 0xefc4ae44a58062 0x165602b883e8b23)))) (q (q (q (w 0x1fb41f488eb12b9 0x11ec2408755072a 0x23522cbc7650eb2 0x1d9417585d18bb2) (w 0x1d7c2ee873109e6 0xb32279c71b0062 0x2b2c2cb838b072a 0x14ec3ae875b0976)) (q (w 0x195438d81070a72 0x177439886e90452 0x41c2eb80310ebe 0x13cc3b2871b0b5a) (w 0x18ac4fd42cd894a 0x121c2b0808304b2 0x1d845bd86370902 0xbac27986e9059a))) (q (q (w 0x1b443ab871b0b5a 0x1774398876500f6 0xc43af85d90ec6 0x164c2e8407b894a) (w 0x1d7c2ee873100f6 0xf4c56c40838062 0x14ec32a875b04b3 0x1cc4166c6e90452)) (q (w 0x15c4c144f38bba 0x1d7429b875b0c4a 0x13cc0418bd515fe 0x129410e80310ebe) (w 0x164e5e684f380f6 0x6643ad84bb09f5 0x73c43087e7032a 0x94c13282df0e06))))) (q (q (q (q (w 0x16ac3aa829901da 0x1d745ea86e90b26 0x1ec10e85d90ec6 0xbec34a84a505c6) (w 0x1d942ee87310106 0x13cc4c480310ebe 0xb3203dc765020e 0x1d7410e808317aa)) (q (w 0x1d7c2ee8731094a 0x169c08385d70062 0xc63b2807b0ec2 0x14dc29c8a570eb5) (w 0xc428484c10bae 0x41c03d87610b4e 0x58c51140318eca 0x7843b1407b81d2))) (q (q (w 0x176c0b481670ebe 0x5cc523820d0bba 0xc418c871b0baa 0x37c2f040318eca) (w 0x78618c832c8107 0xe4428d429985d6 0xfa423942cd8a4e 0x13ce0a38b0c894b)) (q (w 0xfb227dc0d110e5 0xa62293c575134a 0xc645ab4575853e 0xf0437745938b5a) (w 0x174629b875a8b2f 0xee2300c319114d 0x190a303c7b5162e 0xe441dc462b8456)))) (q (q (q (w 0x19560ff89048c6b 0x20a165c3190595 0x16b45ce408381b6 0x178604c85e08ceb) (w 0x179a368c1990fcd 0x2eac35a46e9808a 0x120407189a08ddf 0xc6407188530b5a)) (q (w 0x7bc28d47038b5a 0xf541eb41ef83ca 0xf5e18c8a5a87ab 0x1b23acc5b71795) (w 0x15e435340b7816e 0x223c3c747e58d46 0xa7c19647e99032 0x16a42d5876c9087))) (q (q (w 0x2156436874290a7 0x1dc2436c29f0d19 0x181413148a78b4e 0x1eac240877284c7) (w 0x22f600380ca8c0b 0x1c1246aca2b0ee5 0x8a447d495f9456 0x260e02184a092cb)) (q (w 0xc3a4c4c6110e21 0xc3e16e82e103ce 0x16624d0c53914a5 0xd1420f49b98fca) (w 0x86401749eb8682 0x87401f819503fa 0x5fc03f826293eb 0x98e02b89ec80ff))))))) (q (q (q (q (q (q (w 0x21e436081f51711 0x27b6308870483eb 0x1e6a453c5ab114d 0x32a500c5a90b4e) (w 0x184438a4a158866 0x102e0e8840a9443 0x1fea523c253134d 0x14c43b74a57832a)) (q (w 0x29b601f84a094b7 0x5cc4a483210e29 0x1dd42d887a882e7 0x10e43d148a7914e) (w 0x2b1e25584a90792 0x1c5227fc4ff09d5 0x8ec10b4acd8b52 0x1b02587c1cb161b))) (q (q (w 0x19b258bc6ad1436 0x19c24ffc8df13fe 0x19a249bc8df126e 0x2cc62098bab012e) (w 0x19da4afc95f0e29 0x184437f4b3f9456 0x11925abc6b1168b 0x14ec47c4417882e)) (q (w 0x6860d08a8288cb 0x47a47cc29f1001 0x106a20bc4a9082e 0x47e254811f08c2) (w 0x2dee331829f0c99 0x2e26197832d0452 0x195a5e1c48116b5 0x1b1a5e8c6650902)))) (q (q (q (w 0xbec3d24a5994b2 0xa7c4514bd38d42 0x1234244861c9147 0x1ab442186c48913) (w 0x38c2dc8416891b 0x1ccc42f86b0882f 0x2f5e2e5881297ab 0x1dd25ecc6ab0d79)) (q (w 0x7ec18e4bdb8b5a 0x38c1758643059e 0x52c30841fb8b72 0x1d5404e8704859f) (w 0x171c1ce81e28eab 0x16ac38a41e38b86 0x52c18b833097bb 0x12ac1cc846697bf))) (q (q (w 0x10e4515439988fe 0x2f8e00f806a97c3 0x2006196880117a5 0x22525e9c4e11249) (w 0x1c525f2c7b90976 0x16b43934be79456 0x38c37e4be98f4a 0x1244044810e97d7)) (q (w 0x2f6e2dc8bda821f 0x7ea5f6c29f17bd 0x138c25e41fb862e 0x2fc618a85d697df) (w 0x2fce0aa815d0c8d 0x2fd63d285a90f31 0x214c3ba85b50f3d 0xa7c21c859a90a7))))) (q (q (q (q (w 0x101c20780c697ef 0x2fee13282dc97f3 0x2ff63d285ab0edd 0x4ae04f80470255) (w 0x2ffe1848307164d 0x2de2436c86d0d49 0x1be2578caf1053e 0x12043b64c0184ba)) (q (w 0x39c2f34c038f3e 0x17c415540e581ca 0x17c609f869081cf 0x64a602c5b30e2d) (w 0x16bc3cf4c0783ca 0x302e182869e9813 0x303639585b70f39 0x303e35f85b70d5d))) (q (q (w 0x304609f81490c8d 0x1cb2609c5ad0e49 0x1b1a60ac5b70b52 0x16dc3864c1795a6) (w 0xc743634c198dfa 0x16a43634c1b8e5a 0xe2c23b4c1d8d7e 0x3044487864888ef)) (q (w 0x8345d28a28921f 0x1b0a4dec9bd02ce 0x2f6c4234a298b66 0x262e09f898a908f) (w 0x25c64b885ad10c9 0x2e962d985ad0f51 0x2e9439685a70e51 0x2f6e2d58656974b)))) (q (q (q (w 0x1992608c5ab0ed5 0x56c39e4bdb97b6 0x16e43944c1f8cfe 0x5143384c218b62) (w 0x16cc3b84c238296 0x19a2610cc210e3a 0x19ba612c14b02b6 0x1bf2613c6770b72)) (q (w 0x47a614c7050b72 0x199a04ac43b012a 0x1a1a08fc145027e 0x47e08f8669029e) (w 0x64a615c7810325 0x111c3954c2d8ed2 0x199c0ac8646985f 0x111c3d54baf975e))) (q (q (w 0x30bc3374c318d0a 0x30ce24786a4985f 0x30d63d2848f0d41 0x30de342843b0ec9) (w 0x19a2619cc330f55 0x191261cc14902b2 0x30e661c8649028a 0x56433b84810d09)) (q (w 0x53c3504c3b97a2 0x53c34d4c3d8cfe 0xcfa61fc1931732 0x310e0b78c418496) (w 0x304a622c30b12ad 0xe545654c13982a 0x31262ee86c0988f 0x30b2625c24b1581)))))) (q (q (q (q (q (w 0x1c9a616c30d0616 0x1ea2626c7990b6e 0x2932500ca011812 0x302623a84790ad6) (w 0x304e60a8c130f3d 0x1dd2627cadf1115 0xc346214c1b9836 0x1cb407187749887)) (q (w 0x314e176842e98a3 0x117262ac04b1535 0x24546294c5786a2 0x1f5c34e4c5386d2) (w 0x316628583ba8faf 0x314a62dc01116dd 0x13342724c5389a6 0xc140b7833e98bb))) (q (q (w 0x31860e18b9c98bf 0x10ac218837d08b9 0x318e1b487f688bb 0x164a632c16f0221) (w 0x14ec2eb459384a6 0x31a62ee867e98cf 0x64a635c5a710c9 0x169c3b24c6d8d36)) (q (w 0xc140b6833e98df 0x31061818c4098e3 0x31ce33f843b0ebd 0x31d632383c90d41) (w 0x31de337843b0e35 0x31e6333843b0d29 0x1ec263dc3eb14c9 0x26f43ec47b183ee)))) (q (q (q (w 0xb4618c82d0937b 0x2e8a4edc31913b5 0x12642cf4ba38632 0x127624e898a8b3f) (w 0x2f124c5c3211419 0x126437a4a0d8626 0x1ef618a87bc8deb 0x2582292c4c70a49)) (q (w 0x16dc59149618b62 0x259618a89649647 0x2f22232c31f08c9 0xc7c47c4bc5828e) (w 0x2f262d88c0091f3 0xcaa410c3191041 0xc4c47d4c01862a 0x9560bf825491f7))) (q (q (w 0xa4a24dc49b158d 0xc6454a4ac7863e 0x238629b88e0952b 0x1c0a246c9490919) (w 0x58c4cf44998932 0x17562ea89bc8e07 0x2eb24dec3211779 0x172c2a04bad8632)) (q (w 0x20865cf88208a83 0x23824f7c31713dd 0x7940ea48e18b5e 0x2ef60778a2283cb) (w 0x31f632b84830c8d 0x2e720f5c1eb0325 0x5643374c7f81a2 0x16a432e4c818c9e))))) (q (q (q (q (w 0xd6447a4c838cca 0x193c2dc8656990b 0x10c116888c990f 0xc0c18089569913) (w 0x2af61828abc9917 0x1d12646c30b067d 0x25ac32749eb93d6 0x1c6a647c3190e4e)) (q (w 0x10e4045471b8872 0x1e6c29b87929923 0x1e7c29b87969927 0x17462e8875c992b) (w 0x1c8a3b2c4390ec9 0x1a7a64bc7250a6e 0x1db264cc69d0a6e 0x197264dc76b0a6e))) (q (q (w 0x169c3d24c9d8086 0x32862d387aa993f 0x150237ac6f50c9d 0x6c462d4ca38902) (w 0x314e5678b1118a6 0x1daa3ddc22d0f75 0x1c8a62dc7230b72 0xb2a652c7270a66)) (q (w 0x10e45bc4ca7837a 0x28a43574ca990c2 0x1e8c21c875e9453 0x32ae2d9872a8ebf) (w 0x128a38dc71b0e55 0x91464744a387b6 0x32b60ca883e991f 0xcfa4f8c9f10cd5)))) (q (q (q (w 0x14cc3ca4caf849a 0xaa44914cb18f46 0x308c61286b09967 0x32de0ac8650996b) (w 0x1be039810500dd 0x41638b815b0cdd 0x1a424cac04d1329 0x32dc33842b98572)) (q (w 0x10e42158030996f 0x17c43584cb98866 0x32ee0b5810c8be3 0x151625685450661) (w 0x16be39d85af0e7d 0x32f638b85b90e65 0x1a1a2a2c5450bad 0x175e2f881550296))) (q (q (w 0x17c639c814b0d79 0x159265fc2e70bd5 0xc20c0c17f0302 0x14dc39d4cc18872) (w 0x28ac3964cc38e72 0x12042bc8a7e998b 0x331e47583b494ff 0x1afa664c2fb0dd9)) (q (w 0x1912665c6bd0a6e 0x2cb2322c15d02b6 0x54c3284ccd8296 0x2b925f9cbf30d22) (w 0x52c39b4ae580a2 0xf4c1dd4ccf8d76 0xe5448b897299a3 0x335615487bc99a7)))))))) (q (q (q (q (q (q (q (w 0x12fa66bc2eb1739 0xe5447a8acb06da 0x86c0d98b2899b3 0xfc44a94cdb8432) (w 0x4dc49143f191e2 0x337620280c691e3 0xe8e1a883a31569 0x1bba176cc5d05d9)) (q (w 0xf9c4ee46ef9662 0x2656050899498bb 0x1eb266fc9ff0661 0xe5c1de436386c6) (w 0x33863c083568f5b 0x338e15180971759 0x2b0a600c2e31801 0xdb447a4ce5814a))) (q (q (w 0x33413f808e99cf 0x24dc37f4ce9818e 0x1bf4232872299d7 0x1f4600787d099db) (w 0x33be0a3813d0c8d 0x1cea678c6430d61 0x52c3994cf38296 0x33de0ae865c99eb)) (q (w 0x1afa67cccf50d6d 0x4e43584cfb99e6 0x199a09cc6910ce2 0x41c4e54cfd8286) (w 0x2f2e0838bca9397 0x19f267fc9990cb9 0x12a2680c73b02b6 0xa8c3f944a9820e)))) (q (q (q (w 0x340e2ba87048fe7 0x2b6a682c9990cf9 0x4dc5114d0782be 0x244612989109a13) (w 0x2b22685c22d08c9 0x41c2554ac980a6 0x28663e88a188957 0x1eda67ec13d19f9)) (q (w 0x13344e14d0d86ca 0xba40f04d0f8996 0x32de3228cb683c3 0x2a1a688c0931461) (w 0x201439e4a878386 0x19a40a68686900b 0x270209cc13919fa 0x99459449c1862a))) (q (q (w 0x33f61d78a8a9653 0xb72689c4331455 0x712594c2df1652 0x41c0904d158492) (w 0x345e01a81d48243 0x2f325f8c10717e1 0xdbc4124d1990a6 0x13fe0cf84fe9a37)) (q (w 0xdbc68ec1a309d9 0x34860de8afe9a3f 0x2bfa691c2b318e1 0xa7c4b14d25843a) (w 0x2f6a693c19912c7 0x6643874d298292 0x41c4c54d2b8f22 0x20c608388309317))))) (q (q (q (q (w 0x34b634381510c91 0x1a82692cd250661 0x52c3624d2f82aa 0x34ce0a586ac9a63) (w 0x34b24e4c9c90e09 0x41c20c4cef99de 0x12b608384ac8833 0x119a092c1070249)) (q (w 0x41c20f4467820e 0x106e083841a883f 0x1f7a234c10708d1 0x41c43e47df820e) (w 0x289e0838a2690fb 0x2a724b5c10712d5 0x41c1eb4a9d820e 0xbe083802e87af))) (q (q (w 0x290a568c10715a1 0x41c5294a43820e 0x1d66083875894a7 0x1aa24efc10713bd) (w 0x41c49846a9820e 0x1436083850c9263 0x2682509c1071425 0x41c20b49a1820e)) (q (w 0x27d608389f4882f 0x2f121ccc1070731 0x41c04a4bc5820e 0x319e0838c66812b) (w 0x27aa4dbc107136d 0x41c2a249eb820e 0x26be08389ae8a8b 0x11a2083c107191d)))) (q (q (q (w 0x85c0174c8f81a2 0x2eac37786ac9a5b 0x2eae1ed84188ddf 0xba563c199158d) (w 0xe3c4254d358432 0x242e005890a9a6f 0x1f7a69cc8851621 0x2a743514d3b8126)) (q (w 0x34fe2ec87a09a7b 0x18726a0c47b0955 0x1ca2220c441088a 0x35c4c544458532) (w 0x35164f284409a87 0x1a8c3b88161133d 0x28c26a3c48f0902 0xfc3ef4d4981a2))) (q (q (w 0x353632187a89a97 0x1ef26a7c9230ded 0xe2c513415782ae 0x35461df84aa944f) (w 0xcc26a9c5dd0f41 0xefc2564d5582ba 0xfdc04088b89aaf 0xff403b88b88103)) (q (w 0xb40d48b0a80ef 0x484104820700f2 0x1e9a03cc26f0246 0x1e419743f78bb2) (w 0x12043d440798662 0x3a40b0812e87fb 0x2c2e21984ac9173 0x1b0c34089990cc1)))))) (q (q (q (q (q (w 0x35660a5815b02ba 0x129a6adc3bf094d 0x176c3d34d5d8872 0x19846a387a89abf) (w 0x2ed26a3c68102b2 0x247c3c98ad9077e 0x1a042ee87a11abe 0x1ca418c899f1842)) (q (w 0x255a5dac13101d2 0xc3418581031242 0x11c6a38bb49243 0x19846ac873f026e) (w 0x2ed604f868102b2 0x176c1df8d5d0f4d 0x351e18c82a09843 0x1a8c0a7809f0d01))) (q (q (w 0x9344ab4bb5976a 0x2cc043806b1886 0xab44ab40b18162 0x92c12680cf1abf) (w 0x1b403581170f66 0xeea6b0c7850162 0xacc6af4d6380c6 0xd46b1833f1abf)) (q (w 0x1400989211ac2 0x1984340873f0016 0x14443b849218d46 0xe0422b83ff08e6) (w 0xefc06784331566 0x1e1400280a300e6 0xcfc084810b0f52 0x115e01a8d5f006e)))) (q (q (q (w 0x101c1ab837d0fed 0x21c1858b5918ca 0x115c126806112ae 0x1e1401a80371abe) (w 0x9345f144578d46 0x434186830b12ae 0x2c35184570162 0x4fc34086611242)) (q (w 0x2ed436181450292 0x2c66ac873f026e 0xd5c4168d5d0ec1 0x1e9c03a83bf074e) (w 0xad423d840f0176 0xc346218113021a 0x103e3c2824b006a 0x1d41c083cd06ad))) (q (q (w 0x255c126801f019a 0x357c3c28089010e 0x7c62243cd881e 0x357c1e680c5021a) (w 0x32bc4ab43cd881e 0x357c043810908af 0x18464689568a23 0xf3428880c5003e)) (q (w 0x1984351840f1abe 0x4bc3618149027e 0x2c46ac873f026e 0xcfc03080c4879b) (w 0xee2207c10301fa 0x45c02f806715c2 0x844ab830b067e 0x1e1406280c9003e))))) (q (q (q (q (w 0x21c22b405f9abe 0x357c207805f01fe 0x10e45bb859a80bf 0x3c006876109d6) (w 0x1ac03a850b0fa2 0x1e8414a80bb017a 0x1ecc03a40ff8f4e 0xfc092440f818e)) (q (w 0x1d8404e8c2100e2 0x2c6c20780c30856 0x1c4407f811708f6 0x310c2ee85db017e) (w 0x61c1258035061a 0x1a8c068878500be 0x4dc0a4813f0cc2 0xf340588d590e7e))) (q (q (w 0x17c47986c280bf 0x198202fc0b1026e 0x5140ac86c3141e 0x4dc058805f0d02) (w 0x1c6031811680bf 0x1cfa058c0e30ee1 0xbec4e040bf8bba 0xf3650d871081ff)) (q (w 0x1b0a22bc53517e1 0xdf44b945119066 0x21ac04a437d8702 0x20b62198d56812b) (w 0x46443585350f75 0x34407482b88f77 0x21ae4f083bc8573 0x1d0a490c091083d)))) (q (q (q (w 0x10ec54949c18af2 0x2b861f08a029527 0x2dd4468c3bf11a1 0x1c5c10681370fb2) (w 0x17dc04f86710632 0x2dde43781349637 0xc6438b873301de 0x20725dacb1b0bee)) (q (w 0x1640d1836d0ff6 0xc6415c871697c7 0x17dc4398bb50bee 0x1c5a15cc7d91636) (w 0x149a610c319041a 0x12f400a881105b2 0x3084094841310d6 0x1f645f182b90e7e))) (q (q (w 0x1c5c2fb8bb508be 0xe2c31d42b98632 0x1fec00a863b92aa 0x3445da87d90572) (w 0x3a43488c210252 0x2ddc2fb83190e2e 0x17da15ccb1b0bee 0x2c6e15c8731014a)) (q (w 0xdac348863b0e65 0x1c5c06880e901de 0xae439887d90632 0x2c6c09a42b98bee) (w 0xae62fb886f0572 0x2ba22d8c5b11799 0xebc09a4485890a 0xadc15881928c77))))))) (q (q (q (q (q (q (w 0x1bfc5d386708fb3 0x2c6e1c58a4a90df 0xba064c1750191 0x25c37f4b778436) (w 0x27fc6754bb58ce2 0x308612e82d097c7 0x482622c29d1759 0x20846764c8d8086)) (q (w 0x32be11e8b129043 0x1e5a675c14316bd 0x7446924c119822 0xe3431481c699db) (w 0xe360e68b0c838f 0xbf6205826505f9 0x18a6024801900e5 0x31a586c47b0951))) (q (q (w 0x1d403980fd0016 0xc1416f4d598032 0x35861e484aa9abf 0x358e0e5823915fd) (w 0x2c0a675c22b19d5 0x1fe41dc83bb071e 0x35962988bcc9607 0x7626b3c1a31021)) (q (w 0x14e45e641d99542 0x35ae02783ba9ad3 0x35a26b6c1d505b5 0x14ec3fe4d6f8b52) (w 0x35c614e828c8ffb 0x35ce18c820d0df9 0x2e8c01481c11175 0x18720e0c3190242)))) (q (q (q (w 0x1c5245dc435086e 0x120c4e54ba3936e 0xbac2d685c89aeb 0x35e61718b9c9aef) (w 0x1ada6bdc7e91799 0x35f624f841d0eaa 0x35fe395829f0e2d 0x1c44361805f0941)) (q (w 0x1dbc07187269b03 0x36161c083d89b07 0x2842685c0431a15 0x10e42544d878726) (w 0x362e3fa87609b13 0x11d26c6c091007e 0xa840174d8f9a92 0x24404e8d8a9b23))) (q (q (w 0x27420f4d8b8f0a 0x365619089489b27 0x1ed200ec01d0195 0x6b43fd4d97872a) (w 0x1c26ccc1d1042e 0x10e4256407180d2 0x36762e781229b37 0x34d610e822b1a69)) (q (w 0x11e26cfc17100e9 0x48a46bc47511ae 0x8f40c943238646 0x368e3dc8bcc9b43) (w 0x369635e81450cf5 0x369e2548b870835 0x36a634285a70d01 0x12a25aac39f16a9))))) (q (q (q (q (w 0x29642554dab969a 0x36be17d86469b5b 0x1df46d8c1d10a31 0x1c8c2d687969b67) (w 0x1cb437a871c9b6b 0x16e45e646f58e4e 0x36e624084169b6f 0x4926ddc5d90e25)) (q (w 0x12aa6dec1191b2a 0xcf410c4dbf9682 0xeba6e1c0151b83 0xc4c15c820d067a) (w 0xc4c6e182b89b8b 0x7444384dc3841a 0x4d40778dc310d6 0xc4c15c820d1b8a))) (q (q (w 0x3204083487180b2 0xcf44408adb18ee 0x91412383190e42 0x1cb2083c3130572) (w 0x58c1df868f153a 0x5447989d7026e 0xc4c15c83190022 0x21c402c81070432)) (q (w 0x17544f841079292 0x8340b1868b026e 0xc4c15c83190dc6 0xae45a4831f0df6) (w 0x2524083831f0626 0x41c4d68948820f 0x17565a084a8820f 0x41c371c11902e5)))) (q (q (q (w 0xef41cf83ba820f 0x21c60b48a0e8df7 0x21024f8c38b11c1 0x1cec39c873f0b5e) (w 0x210664686608b5f 0x210a16bc2d715fd 0x133c0f54a0f8b9e 0x1c5c2db873a83d7)) (q (w 0x1a3c2db869e9693 0x934159833e98ef 0x1ac409d86509b87 0x2e6a677ccef0d22) (w 0x7dc42d823f0b52 0x16a409f869e90b7 0x2ef40768c1d182e 0x304c429813705ba))) (q (q (w 0x19f45408c1c9b8b 0x4dc34f814f027e 0x16a45de8c169503 0xccc56e8b851502) (w 0x37141808303060a 0x304c09b8a010bb6 0x26643324a8190a6 0x5340a886c70d0a)) (q (w 0x2a8c4cf4b85827a 0x2a8c0a58c1c9547 0x1d0c5c286a701da 0x2a044298c13026e) (w 0x2a8c6798c1c970b 0x214c609813701da 0x2a8e5408b850b52 0x54460e8cff0cf9)))))) (q (q (q (q (q (w 0x2a8c34f813d029a 0x2a045c285a90e76 0x5360a58742827b 0x308a0a8ccf30b52) (w 0x73c2944a818152 0x2a8e0b88dc28a53 0x136a3fec31f0ff9 0xeb41d144db8a66)) (q (w 0xeb61a58d0c8747 0x20aa5c2c1431a75 0x16cc5df482b862a 0x23be29d88ee9847) (w 0x17f2190c3211461 0x5ac6ac45fd82fa 0x105e18c841699e7 0x20204ac1190129))) (q (q (w 0xc545c44081868a 0x33fe2098d7c9713 0x1e218ac3151001 0xd3c1d64079862e) (w 0xeb629a882a862f 0x252400c31f11dd 0xae45e64095828a 0x23be30880309057)) (q (w 0x2c14218836f0979 0x28c4018809107d6 0x4f450085cf0c22 0x34ee2288a7c9a1b) (w 0x214c0688d0d0e19 0x16a468687149ab3 0x356642980d11ab2 0x1c32686c0d11a19)))) (q (q (q (w 0x96c2394acd959a 0x304c500857105ba 0x1d944244d7d90a6 0x1eac6be83db0826) (w 0xa4a6becacd1ab2 0xcbc14b807f13ea 0xb042ad85db0e86 0x12840138753013a)) (q (w 0x173c16e82e30c22 0x28042d48d7d027a 0x370e6098acd1ab2 0x370c19685db0e85) (w 0x4f42d48d7d0b9e 0x304c6ac82dd05c6 0x304c6ac86409afb 0x35f66be879e9b87))) (q (q (w 0x370a6e2c6411825 0x228c34f4dc383ee 0x173c57c83070f3a 0x17b2451c5a91402) (w 0x228c0c9803f11b2 0x4f404e82e31b3a 0xbc17082dd03ce 0x2b346ac85cf1b86)) (q (w 0x35f42d4877d1826 0x35f42d4873b097a 0xd5c55084a49147 0x67c18784eb06be) (w 0x22241c781891416 0x68c4be88a0861f 0xa0c2b883e906ae 0xe3c451830f1736))))) (q (q (q (q (w 0x28046ce803f1112 0x1df404e8853027a 0x356417082dd03ce 0x370c0178c13159a) (w 0xa0e6be85a90b9e 0x16a43be860f0325 0x79c180885b1afa 0x304c6ac82e105ba)) (q (w 0xa0c2e78dc3005e 0x346c37982188507 0x176c0d18a6514fa 0x2c1425e83eb0bba) (w 0x34346e28a0110a6 0xc44298acd061f 0x24dc2cc44a58506 0x1f54556879d1147))) (q (q (w 0x11cc20683630866 0x2b342528d5912b6 0x15dc58284bd10ce 0xc442983eb0ae2) (w 0x1eaa252ca010506 0x10cc3ea8aad1146 0x256c239840d06c6 0x12f44338acd1ab2)) (q (w 0xfac2b88577160a 0x2804141803110a6 0xc418784a50b52 0xa0e56688530506) (w 0xc3e34288dd0e85 0x3bc252c09f10e5 0x1904451cc1310a6 0x214c1418c1d01de)))) (q (q (q (w 0x2d7c39d495b9826 0x173c18785a90cfa 0x4d42ed83af043a 0x214c60980ef00a6) (w 0x256c0ea82e3183a 0x25fc0f3813d159a 0xa0c60e80ef05c2 0x1cea4adcc1310a6)) (q (w 0x24dc18785a9065a 0x96c2b8430f8b9e 0x1e742d487aa84b7 0x30740778640926f) (w 0x299660988530506 0x14c180885b0c75 0x256c53288a3061e 0x25fc17082e303ce))) (q (q (w 0x2b341418c1d01de 0x4f609e8c1310a6 0x1c4a0f3c0eb1151 0x15c62c42838c22) (w 0xdb44128263036e 0x18ee48486ac861f 0x26f2412ca611091 0x5d4066485b93ea)) (q (w 0x228e3fc849482eb 0x2c941b48c631109 0x18e41dc48a99622 0x180c11b46398f6a) (w 0x2a7463c42378bde 0x19da2f7c4ad186e 0x12ac21d8c370902 0x85a301c413095a))))))))) (q (q (q (q (q (q (q (q (w 0x2f74382490996ce 0x19dc049870492b7 0x27d652c8a0292ff 0x29863578cf10d8d) (w 0x1d0a532c1cd15fd 0xc8261bc7330b56 0x9b403f43218126 0x31e6698874098b3)) (q (w 0x1bf2678c63b0d89 0xa7c3d14d0d9afe 0x2f3268dc70f0e7a 0x2a443604d31827a) (w 0x1af435686c50cd2 0x1026204858c9ab3 0x1922506c2eb1419 0x298435886c1046a))) (q (q (w 0x1bfc049867094c3 0x17de2fb86b10246 0x21ec34782fb0e59 0x6645ee88ae90f7) (w 0x16ac3634bdd9822 0x3dc0884d7d8d6e 0x36761218da09aff 0x11e26d0c36b10d5)) (q (w 0x14721dbc475076e 0x1cc20f5c51703d6 0x57c338843b19ca 0x4dc2568a9d0d22) (w 0x2dd449e4dc3877e 0x1d0a49ec0590772 0x371649e8dc39b86 0x21cc41e8dc316e9)))) (q (q (q (w 0x68c6618bcc9b87 0x16415c8b49107e 0x35026e3cdc301de 0xe1c3f68d41877e) (w 0x371e02c81371b8e 0x4400988f5107d 0x3bc6e388f31b93 0x37146e1c0591b86)) (q (w 0x23c58586269b8b 0x227412881890366 0xfa425f4dc7877e 0x371c2a788eb0a2e) (w 0x20fc19d806902f2 0xef41b680150432 0x3ac6e1846f127a 0x4dc02c873701de))) (q (q (w 0x1cf4298882a8a9f 0x153e2a78dc48e6f 0x4c409980ef1b91 0x149a2a7c0590a9e) (w 0x292c39f82d104a6 0x6f428a8717197a 0x29410d87fb0e62 0x1ccc4aa838b0022)) (q (w 0x4cc09880d10a9e 0x164099801300b2 0x1cf429987389057 0x370e00a87fa927b) (w 0x28526e2c0591201 0x12b40c481b3011e 0xcf41288179113a 0x23cc03483bf026e))))) (q (q (q (q (w 0x371400a833b0012 0x1fa400980591b86 0x371e44e83ec942b 0x1a450a8dc981d6) (w 0x4c479836b1b8a 0x372e2998796942b 0x24f43218dcd8f4a 0x28541c380f502c6)) (q (w 0x329400988f3026e 0x87402c87e91b86 0x10bc6e44a159b8a 0x372609981611126) (w 0x2ec65d889930a4d 0x1c26e7c5490835 0x6f428a8bb11af2 0xfb410d833b080a))) (q (q (w 0xebc093846d07e6 0x3d46e480a50022 0x23d44eb89550df6 0x3443f485cb142a) (w 0x49e3dc8059194a 0xb44175825d0f51 0x2d441e42d1973a 0x27435e40b590e6)) (q (w 0x16cc388446d8e16 0xfc4184a158dfa 0x26fe4df87149763 0x23226bcc5ad0e85) (w 0x16b43374dc987d6 0xe0c4b94dd18d0a 0xdfe423837f1826 0x3744082815b1af1)))) (q (q (q (w 0x745988a309ba7 0x29d400589bf119a 0x34408080eb09fa 0xc42ed8585125a) (w 0x185c3da85a50ace 0x125c1ca837d14a2 0x173c1a5834d06fe 0x304c42385d9174a)) (q (w 0x140c0c48266803b 0xfa420685a50ae2 0x293426584bb06ae 0xe9c4d84101872a) (w 0x1ecc4ae41018202 0xe5452684cb0202 0x304c42385d9174a 0x21ec1964101803a))) (q (q (w 0x176c3a1815506ff 0xa5455086a70b9e 0x10363c688470202 0x1032281c2b51ba1) (w 0x2cc0f3440d8b5a 0x2cc600810c8167 0xd4262802f0456 0x13f4332886501d6)) (q (w 0x52c0ae82b70562 0x4dc2ed87431ba6 0xa545f488470b9e 0x8d40288664821b) (w 0x173c4918331005e 0xad44ba8dd08b0b 0xa542d685850e86 0x185c24b810d0062)))))) (q (q (q (q (q (w 0x741ca837d0f6a 0x16b4206834b069a 0x304c423847b174a 0xe1a00ec5d917d2) (w 0x211c23d810d9aa2 0x1c5a206c0551826 0x5540a784978a06 0x2cc04f80c68a07)) (q (w 0x57422a864f0042 0x2a842ed87171ba6 0x103409b85030d1e 0x40400e8721108e) (w 0x52c0a284968043 0x43601f810c8167 0x48c01880911b91 0xe4c49f440d8942))) (q (q (w 0x344250840d0062 0x2e942e789bf0242 0x2cc3908c13108e 0x74080802109fa) (w 0x8427e80b3021a 0x304c423847b0202 0x63c4b8401d803a 0x35e2010c1910316)) (q (w 0x2744bc80b30296 0x1992059c2b5137e 0x4063a18c171886 0x1c5c3478c430c9d) (w 0x52c0a481010b5a 0x3c2080c119027e 0x17341df83b10072 0x14ac08c80b30202)))) (q (q (q (w 0xe4c00e847501a2 0x24d2059c8471826 0x2cc27e841906b2 0x10cc00e847107b6) (w 0x2acc1c984510062 0x2ce60988470042 0xef4080c3590831 0xe4c23883db00ae)) (q (w 0xc46098847003a 0xec64d88c12821b 0xea40e9851b1825 0x10cc059810d0762) (w 0x84559839308a2 0x1162059c8471826 0x304c423837d15aa 0x1992059c4130166))) (q (q (w 0x2ab2086c64f0b5a 0x2cc01887f10726 0x304c423801d174a 0xe5460940b38042) (w 0x2eac23843b1908e 0x29f4018843b0762 0x2e9400e88470166 0x3474557440d9ba2)) (q (w 0x12ec3e784f7149e 0x30e409084fc8827 0xef43fc803f00aa 0x11c406883e912e6) (w 0xec401085cf08ea 0x211c609840d06b2 0x3232206cba5003a 0x43401784fd0292))))) (q (q (q (q (w 0xef43fc805700aa 0x8442385cf12e6 0x2746c744559826 0x211c2e784fd119a) (w 0xbc3d787fc88b3 0x282c2d244978b9e 0x371419d87d904a2 0x176c4df8459092e)) (q (w 0x145c28d8567037a 0x543fc8639021a 0x845f4895d001e 0x11546da840d0062) (w 0xfa460980b314fa 0x211c23a80d108e2 0x17645d283b1003a 0x741b68412803b))) (q (q (w 0x761d88c13174a 0x2ce65e815b184d 0xb2c01681db0bf9 0x904593433b977e) (w 0x103657e83b18476 0x1b02209c64b1545 0xc1408f4455923e 0x25245e64459996a)) (q (w 0x32d42ee845488e3 0x71435e8949183a 0x1b0428986c688ab 0x252435f84550492) (w 0x1ab40ca8d7088ab 0xb6c35882530816 0x11544048b95048a 0x19a4160894903ee)))) (q (q (q (w 0xab458c440b88b2 0xc0c5934455867e 0x91420984550602 0x10360c4840c8827) (w 0x175a22ac1a30435 0x104e09b840b0826 0xec416d82fd16cd 0x7dc4048b950492)) (q (w 0x307423842fd8582 0xbf4238c87908b3 0xbf6209840d17fe 0xbf412483d30c51) (w 0x1de217ec40b026e 0xab419f440b8a66 0x1c9c2988724881b 0x33413f80c68827))) (q (q (w 0x35c5d9868e84ff 0x1cca06bcba10e3a 0x1c1224bc677053a 0x1f5c35244f797d6) (w 0xa8c34645038d42 0x1f7421b84888a57 0x57433144898956 0x14ae29586668acf)) (q (w 0x161650082650279 0x17361f3844b0855 0x55633381550ce1 0x185e1ca854d0a35) (w 0x86c325c01510d5 0xdf41ab47af80b2 0x295c38b47b595aa 0x20cc1488bad007e))))))) (q (q (q (q (q (q (w 0x2f8c37f80930572 0xde403b47d78ce2 0x2bc056804500ef 0x12a41cd88331462) (w 0x1cbc39a82b9095a 0x24c54084470d9e 0x19c415c87d7005e 0xde65f186ff0e82)) (q (w 0x1d0a3ebc55b1215 0x10e420d47d98b52 0x14ec02b802e8fbb 0x1d0a404c7390572) (w 0x273c404873313b2 0x21e615c800d001e 0x1ac401f84a10dfd 0x21e463d873100aa))) (q (q (w 0x1cc402588cc8e63 0x14ec26e473180aa 0x14ec58a48798332 0x25d61808bfa9217) (w 0x2f5a4bcc30115dd 0xbb24d8c57904ba 0x3572505c4e50b42 0x366c3a04a4f8902)) (q (w 0x29d621c8d5694af 0xfa40788aa10fd9 0x11a2557c34d16ca 0x10c03c4aef81c6) (w 0xffc06342298452 0x2c561e98d7a95fb 0x1d9c3c18a5f0ead 0x130e45384c90986)))) (q (q (q (w 0x276220cc4390831 0x7dc6d147578a76 0x197c02186c094bf 0x2c9e51886c29633) (w 0x50e34181430d89 0x2cc6150814b0d81 0x25725d0cca9093d 0xe4456543a18742)) (q (w 0xe861d383a09597 0x2eae25683bf1141 0x2bf2465c00b1195 0x12c3fb4afd880a) (w 0x19dc2d586849767 0xbc10e8b1297af 0xcb418a833110f6 0x2fae2ed86ea9627))) (q (q (w 0x190c25585471aed 0x1a4432186a68a8f 0x37c12a4bfb8bb6 0x85c0de8b9d0622) (w 0x8c401786470092 0x87411582350466 0x1a84349869917f6 0x16b43468beb0bb2)) (q (w 0x176c34886a705d6 0xebc63f81348463 0x191c0268217037a 0x8741158235005e) (w 0x16b45f585d90d42 0x176c34886a705d6 0x268a118c2310d0e 0x8c45fd423386b2))))) (q (q (q (q (w 0x2fcc4cc81548463 0x8c412ac5d702b6 0x2b9a118c5db0d22 0x165a47fca3511fe) (w 0xcb424383c505ea 0x56c25484ad0c7e 0x10cc2288667053a 0x1a8434986890d32)) (q (w 0x176c34886a70bb2 0x31d217ac68d17d6 0xba243c3bf092a 0xcc410e822b075e) (w 0x175c0518667053a 0x1a443508aa9085e 0x17643468beb0bb6 0x6241428b208b2f))) (q (q (w 0x199a31fc405011e 0x34d431f80cb11da 0x5400983650012 0x176c34886a10b2e) (w 0xbd43e8868d17d6 0xdbc2cb46898bb2 0x359a17ac2f50d12 0xbc34f859783a2)) (q (w 0x31d2344c5350a62 0x20e234cc3bf15b2 0x12c1de89d90a26 0x1a3c34486a711db) (w 0x17643508beb0462 0x23d400689ce946b 0x322554c3ed07de 0x227420287cd1196)))) (q (q (q (w 0x1a7c14e86671552 0x191c11a85130662 0x1a443538a3517e6 0x2fac17a868d0bb6) (w 0x371a064c5d90d42 0x28d62ec83bb11ea 0x2c02a800302e9 0x1a7c14e8667146a)) (q (w 0x191c11a85130662 0x176c34886a717e6 0x1a8417a868d17d6 0x1a7429988ed0bb2) (w 0x1a9c2ec86a10192 0xd8431f40c997d6 0x268c33380cb06da 0xd6417a86950d1a))) (q (q (w 0x176406480090026 0x1a541ed81008193 0x40617a80c90866 0x176434d8bb318e9) (w 0x10cc1ff8101095a 0x176c34882550192 0x1a4412a8b0a8193 0x184434341018bb6)) (q (w 0x2d045a688e501a2 0x1a3c34684ab08f6 0x176c34882550462 0x4044ee86950192) (w 0x1a2434e40c98192 0x16ac2d488388203 0xee42998bcd02eb 0x31d434c869d0096)))))) (q (q (q (q (q (w 0x176435080c9077e 0x34b2064cbeb0d4e 0x2c4a118c21d0456 0x176c17ac6910bb2) (w 0x18fe5f580c9052a 0x18fc5f98053161d 0x14c66d463f8bb6 0x32434d8c6d035e)) (q (w 0x4f46b2869e8d13 0x1a2413e827503a2 0x3242ec86a10c7e 0x3444333463f97d6) (w 0x22dc15880d10d1a 0xbd2158cbeb0192 0x175c5f580c9052a 0x336a17ac5db0c7e))) (q (q (w 0x6bc34686671762 0xac417a8c6d056e 0x1a6c31f86870bae 0xac65f580c90bb6) (w 0x32414a82550661 0xbc2ed86910456 0x17643508beb0562 0x2fac54f80c88563)) (q (w 0xac42ed869110f6 0x3262ed869104aa 0x2542080c5330201 0x277401842b18312) (w 0x8642a984e685eb 0x201a31fc1a3164a 0x1a942ee869110da 0x170425446898192)))) (q (q (q (w 0x1a24375886d065a 0x1a9c06486a50872 0x17062ee869104aa 0x184c3e880a31535) (w 0x1a26064869b0866 0x12a241ccc4f13b9 0x177434882550d12 0x32441c83eb1682)) (q (w 0x21b22e0c5c10062 0x4442746898192 0x1ac0f48b46909f 0x87411a82310c8e) (w 0x1c196832b026e 0x17043508689001a 0x191c024868a8463 0xcac69a82350456))) (q (q (w 0x1a242e086a10462 0x14ac4c686668463 0x2c940d18a3a8657 0x1fec111869e8c8f) (w 0x1a544d386868d13 0x15bc3e8805304a6 0x6542bb84330d12 0x13c44b189450b36)) (q (w 0x21ec08086470d3a 0x1a94346886d0d4e 0x8c42e086a10192 0x1a32080c3250dd6) (w 0x40401785351a4e 0x1a8427883250dd6 0x8c606486a50b82 0x6e627381b916dd))))) (q (q (q (q (w 0x6e60dc88a51051 0x23c44382850add 0x1a5425786670196 0x1fbc176834d1516) (w 0x1a6c0ca8007002a 0x6e434686eb0d4a 0xc94118869d109e 0x332142c0c90b82)) (q (w 0x10cc21e866711e2 0xdbc27786950b36 0xa1427684e70012 0x1a74427886d0372) (w 0x1bac080802f0462 0x1a8406486a5064a 0x2cdc60441018b82 0x213434b826705b2))) (q (q (w 0x6240c38a4f15ba 0xdbc1b38b6f0d2a 0x1a9c352869b002a 0x6e62e080c90d32) (w 0x6e43f783831141 0x1a8434d85130d3e 0x1a2c18f8b250d4e 0x1a3406485c10c8e)) (q (w 0x285c34341b99386 0x10744d1809d0cce 0x32434686a50872 0xa1654d80308463) (w 0x404348869b0462 0x8c6007801306b2 0x1a2c10680531b81 0xc640b9831f0d1e)))) (q (q (q (w 0x28c195443d8d1a 0xcae35080c90d4a 0x1a7c52788f50d2d 0x1a943538a050a26) (w 0xcac018459b8192 0xcae35080170b36 0x129e2198b41094d 0x2c243842f18f6)) (q (w 0x1a74118843d0656 0x170408086910372 0x1a8448f869c890f 0x2bd42dd880c8b37) (w 0x10e4350869d0b36 0x31d22cdc0c90d4a 0x121c34a859b0096 0x1a9c2e0843d0656))) (q (q (w 0x6e434e81010d22 0x41c2cd432b8462 0xfac25344878d4e 0x121c0188839085e) (w 0xcac0068011140a 0x170406481b90462 0x10f42cd82848373 0x1c0028a0509da)) (q (w 0x1a9c0dc80090006 0x1a6c2e081010d22 0xcc442d84a08007 0xc41f589e88203) (w 0x1a5c4ae83bf0b36 0x1a7448f85ab02ea 0xc289869f0976 0x1a420bac6a70a7e)))))))) (q (q (q (q (q (q (q (w 0x7720dcc0c910da 0x6e40eec20d02ce 0x1a3c06486a50a56 0x77434741b98632) (w 0x1a720eec6eb0632 0x1a2c4c6843d0346 0x199c375868d063e 0x32435281b903ba)) (q (w 0xf4c465417582ea 0x177412a86908373 0x1a92118c1750d42 0x1a44064886d0b32) (w 0x15dc0ba86a10bba 0x10e417a42558ae2 0x1a9412a82858866 0x1bac1bf42f58192))) (q (q (w 0x177434880c910da 0x28ca195c1750d42 0x1a9c34b8b410b56 0x1a1c0808694887b) (w 0x1bac21e80ef07d6 0x1a44064886d0d1a 0x3440ba86a10bba 0xbd4195843d87b6)) (q (w 0x23041bf42f58462 0x32443686eb065a 0x5d435085dd0d22 0x36aa17ac2f50462) (w 0xbd42b58cb90462 0xcae06486a50006 0x2d0407782990d1d 0x34430886870952)))) (q (q (q (w 0x21b434686a70656 0x32e411885dd0d22 0x1a8400182f50ad6 0xcae06486a502ea) (w 0x15ac19589530061 0x236a001c00305ea 0x324436868d0dd6 0x5d435085dd0d22)) (q (w 0x95217ac0030122 0xb8c43d82dd087a 0x5d435085dd0d22 0x21b4375832d05ea) (w 0x1a842ee86910192 0x28c018417582ea 0x8c40ba84390c26 0xe06486a50006))) (q (q (w 0xc40bac0a30c79 0x32435284390c26 0xc3c34542318866 0xc29589b884ab) (w 0x77411880c90d4a 0x1a9400189b883bb 0x32443682310192 0x14d412a42f58d22)) (q (w 0x1a943f285030d42 0x177400182310192 0x774353887d05ea 0x1722001c0030d46) (w 0x264c12d40c98a86 0x8c65f1829883bb 0x95632e82350e75 0x2b3c58885550fc5))))) (q (q (q (q (w 0x4454d425b86d2 0xcae588800d05eb 0xeea1bfc6fb06ad 0x154631443d979e) (w 0x24541bf44878996 0x26b40b9437f86d2 0x129e01f890282e7 0x12fa281c0a513c5)) (q (w 0x91c304890912f2 0x1e722a1c1d11206 0x28c22cdc72b0a1a 0x24422ddc3190106) (w 0x2d9c5ca45c18546 0xcbc39f461383a2 0x1a2e0838bcc8d13 0x1a56500892d114d))) (q (q (w 0x229c077805516c9 0x14d45e687851402 0x1bdc08385dd0f42 0x1bae08381228d33) (w 0xfc5008b65114d 0x1e8429a8323179a 0x41c3c285dd00be 0x1a6436187110126)) (q (w 0x10e44db43238dee 0x1f9602f86ea8fc7 0x1792406c5351aa5 0x82c10381970442) (w 0x34c4cd85e1037a 0x1b6c3f2880d0242 0x1c4408387830e9e 0x198402186a300be)))) (q (q (q (w 0x34e0b8816d0d86 0xfc26085151479 0x6643c9820716de 0x6f429a8205032a) (w 0x17742ed8a8f0f42 0x1a04069833f043a 0x1c4437b81070646 0x9ac0c48a8d0d32)) (q (w 0x1d82069c26904ea 0x28c4048809d18aa 0x1c440838785032f 0x41c420805f01a2) (w 0x34434c86c30dee 0x13aa069c05f01a6 0x33c00980110de6 0x3232103c019018a))) (q (q (w 0x17c0cb413b8276 0x41c3c2813b0cc2 0xfc209dc7110dee 0x28c407687610122) (w 0x41c02f887f0c22 0x34c09d86a30e22 0x314225808e8277 0x48c3b08091019a)) (q (w 0x17c08c81071b02 0x198400f8b47007e 0xccc19a81bd0f76 0xc0c6458301066e) (w 0x21fc16e82e10f42 0x1bdc09d80d10bba 0x59c516408f81a6 0x23e04786c30277)))))) (q (q (q (q (q (w 0x1c440cbc1071061 0x26dc3d442218d02 0x1e9c22388e30d46 0x884361868101a6) (w 0x88602f85db011e 0x280445380ef16c9 0x14d4345803f0f0a 0xc0e11086f70f42)) (q (w 0x1a8c18287cb1461 0x24c06981071a86 0xc0c361805f0e22 0xc8e3b8808f0d02) (w 0x1902199c1071a91 0x1e14191833316ca 0x1c44049803f01a6 0x88418186c300be))) (q (q (w 0x21fa047c08f0d02 0x177404740d381da 0x88602a8502811f 0x20ba181cd690f35) (w 0x1e843d483238a6a 0x1bdc04787290bba 0xaa40ad8d4e811f 0x1442154c08f0e7e)) (q (w 0xe1c388803f009e 0x29cc18143359402 0x1bdc08383d3066a 0xaa634082a90f42) (w 0x1cfc0ad83cd0ded 0x1e9c3408d3f011e 0x26ac1fb42a98552 0x41c37b82a10f42)))) (q (q (q (w 0xff4047873f02b6 0xaa445386810ee2 0x1cfc14e87108553 0x1a040ad87bd011e) (w 0x198437b808f0e7e 0x56c66a42a98552 0xcd600988f48607 0xcde23d805f1aa1)) (q (w 0x1014313829517bd 0x1ed41ab83370fda 0x365c20888f50772 0x1cfc11582a90f0a) (w 0x229c1ca86f7011e 0x11a219bc04b1402 0x2f3203eca3100fa 0x1bdc0838535066e))) (q (q (w 0x1f606e807c866f 0x17c5158a730ee1 0x1e4a1e6c7610872 0x1e8437b853b04b2) (w 0x29cc45343fd866e 0xf4c1fe868b1402 0x323219bc3370f42 0xe541e7891701a2)) (q (w 0x17c37b81070f0a 0x8a21fec3370cc2 0x1d3c36d879b0a72 0x1cfc02f86f70f06) (w 0x140e19b8661011e 0xff43d085350451 0x17c3c1874f0db6 0xcdc330808f0e7e))))) (q (q (q (q (w 0x140c53985030dee 0x1ea41e687a687fb 0x140c29a87a10bb2 0x17c19b86610452) (w 0x1d3c3c1808f0e7e 0x1f4a114c6f70db6 0x25741c882290faa 0x8a628182a90f0a)) (q (w 0x8a41df8bc30f51 0x8a602f83fd0ee2 0x8a436189990551 0x1a8c0af8a24866f) (w 0x1cfc17582fb0e52 0x8a436182a9011e 0xcdc40d86608453 0x1cfc02f86f7020e))) (q (q (w 0x23e3d48229011e 0x247c3d04229932e 0xcde683808e8553 0xf366cc8d4b0e7d) (w 0x232c27485550f41 0x1e6c2608c930a62 0x23c1d780110026 0x28040838bcd07fb)) (q (w 0x4400587fa89d3 0x13a604784e90a07 0x229c48f830f0f25 0x14fc047810711ea) (w 0x1a22288c00b0026 0x123c3d44555848e 0x24041dd46278d46 0x155610e85548d33)))) (q (q (q (w 0x36437bcb650ee1 0x71a3a7c78501a2 0x119c0ef80250066 0x2b5a012c0fb173a) (w 0x3dc47a839506da 0x484361403380ae 0x71e253812081f7 0x1cfc171810711b1)) (q (w 0x4dc08386c3038e 0x36c20e3c08f01a2 0x68c25f86131562 0x4a410d8217002a) (w 0x4a604781d1038e 0x3ea0e3c5110265 0x23c083803f00b2 0x77e66b873e81f7))) (q (q (w 0x29cc075889b0065 0x12043b8839508ea 0x28c2019c08f08f6 0x3ec08384679b16) (w 0x34f401984aa894f 0x1e841e485130f36 0x41c11c8247124e 0xce19282c1011e)) (q (w 0x5bc02883b300e5 0x23c1df83c90cc2 0x19d417886a30956 0x119c36140338066) (w 0x3ec38881070e06 0x123c24086a30ee2 0xaa2019cd530066 0x41c01987930bba))))))) (q (q (q (q (q (q (w 0xce2d681df0b5a 0x5be04781070aa9 0x1c42019c0330f51 0xcc39441df813a) (w 0xbc621c83f68553 0x23c0838ced0889 0x23a1d9c29f00be 0x28045d28445972a)) (q (w 0x98c04744678d16 0x16c19789268a23 0x87402f808f020e 0x9422aac2e308ce) (w 0xc060f681890602 0xc044ab823f0d11 0x17c04781070a7e 0x15540f682e3043a))) (q (q (w 0x5bc3d0430188ce 0x119c171805f0602 0x34402f89888603 0x2b9c0e88b3b0d86) (w 0x229c0478a010602 0xdac40f43018d16 0xc043b08467872a 0x1a2c4538a01011e)) (q (w 0x1472180c68b174a 0x1dc22aac95512f6 0x15541c583951aea 0x155604780590436) (w 0x1d84178862713bd 0x1e84123825b0e7e 0x13043cd8c930a62 0xc0404780f90aaa)))) (q (q (q (w 0x96e5af873e81f3 0x14c43d082470e22 0xc0402f808f0f36 0x17c6a642f1843a) (w 0x58c0e387a08aab 0x155439f82470bb6 0xbc410e808f00b2 0x3e435183370d02)) (q (w 0x3e602f8033037a 0x71e18380e915cd 0x290c3fd84331179 0x9e43d4805302f2) (w 0x1cfc27482db0452 0x71c35181d104fa 0x4a44fb4229811e 0x255c0e3822911fe))) (q (q (w 0x91c121823d0492 0x1e4a094c4e9011e 0x4a43d085331ace 0x4a6047830103a2) (w 0x21cc077836d10d5 0x13a40948c9300b2 0x21ca094c301011e 0x1ca407c80d107fa)) (q (w 0x71e180808f0252 0x1ca407c80d10949 0x96a114c08f0252 0x1d3c38886a302c6) (w 0x14c09882290d02 0x1ca407c80d1038e 0x17c047821d0252 0x244467871081f3))))) (q (q (q (q (w 0x8640ca8681020e 0x4a604780f900b2 0x6f402f80d10065 0x23c42e81d10e52) (w 0x58c094873e838f 0x23c0e38873107a 0x1d3c019412981f2 0x74439481290d46)) (q (w 0x16442e81bd00be 0x324a094c0f9011e 0x23c09481c784c6 0x23c25280f90602) (w 0x74432582188253 0x4a40778aff00a6 0xca114c0f9011e 0x17c04780d11a42))) (q (q (w 0x4a4114872901f2 0x23c0e383008067 0x1ca407186f681f3 0x18446c0803f1206) (w 0x1b0c02f808f0f0a 0x4a638880f90066 0x85c48181bd0551 0x1d8467e808e838f)) (q (w 0x111407c42298252 0x1a8c6c38770847b 0x8f439480d501c6 0x20cc34087d5089e) (w 0x17c08387850242 0x1c4407c80330d86 0x4a611481290ec2 0x1e145b280b1094d)))) (q (q (q (w 0xfc481872900be 0xcc361808f0252 0x1ea2058c71101f2 0x1e841fb87110766) (w 0x1e4c29987a1017e 0x2c607c83010162 0x3ec02f81c7011d 0x2c4068805f1926)) (q (w 0xfda058c5110602 0x91c39f8331054e 0x874083805f011e 0x41c09040bf8162) (w 0xcc361805f01f3 0x146400a8ab081f7 0x7443fd84d3097e 0x190c27087290a7a))) (q (q (w 0x1e0c36d816f0f52 0x874180805f03ee 0x91c39f853f0a12 0x3ec01f80b1011e) (w 0x26246c640bf817e 0x41c3c28121164e 0x1e4c01986c300be 0xc0405f87a10a66)) (q (w 0x1dc41ca81ee817f 0x7b4573872901c6 0x2c401986c3011e 0x1bca07dc0bf01a2) (w 0xda410884eb0b42 0x77c3b087f51516 0x1e1429f85330f26 0xcc3618301011e)))))) (w 0x90c0910162 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950939722170378),(1,1277980),(14,16711630971),(16,15369453691),(18,166075409194569127064610619286742699819025),(23,11677450286),(24,1753174),(25,16241647730),(30,111611974221965),(47,16241279009),(55,62871116281940435107168392),(56,66498631664601462463430801),(59,16617236411973846406574652797659201545),(60,18278913346430690420807794767205490702),(61,106115422740637),(62,36875595138968064400547859),(63,34456821090472030252523530),(64,247616118444883924500303011850),(65,14351864159359312584731),(66,64469342855604394662855955021918552082),(69,517963990832963606),(71,16241770610),(74,409875398000893977),(85,8412683683694915084441),(88,16241786994),(89,8043645209530602577953),(90,977377337078399129),(91,537328847096122237376208683148),(95,133056678477850),(100,37783433377478933802876977),(105,986394433817034909),(107,8043618172539943247899),(114,14942272563558670942235),(115,2434136759790973803798492227059736),(124,17594266632206),(125,133056678961266),(127,4612194960922563051549),(128,26296534932601733705367583),(130,864793393237540897),(131,63),(134,102264246067216),(135,66196547657538609962229900),(143,86871888822305),(144,133048558297111),(145,279240771163570190),(146,279240221072211982),(147,72544035629513443504250991),(149,720663361889706129),(156,864778000343957537),(157,12953313433),(158,15704932475),(161,9150296712871999447073),(166,105561438035999),(168,1053947874175623199),(170,864776900562919448),(171,292764765258981393),(185,516150),(186,14497276057),(192,67077927485475),(193,13960265743),(194,14905419600110310195234),(203,247715573772001294),(205,1324114368627277863),(208,127008761258153),(220,16174473361),(224,1193225992035504769351963476334033625973735442),(226,127005405601937),(228,10994736881380184383498),(236,8670996655768476278941),(238,9150679556779517911226),(240,292766415130460189),(241,170161456540441796331366764112777616883778),(242,128654740144299),(243,986375740105891990),(245,1058470170803470504),(247,129206173704365),(248,66498447071048940483936400),(249,8855495625550381531290),(250,1094506661450473502),(253,37782289463144991374442527),(259,5030631862746726529459935096504465),(262,12550668351),(265,792729753094504593),(272,981902929220288671),(273,68726859587646),(275,102815008792721),(280,74960485050447180499214368),(281,109407245885465),(283,2271877482961575959455378239143952),(298,8633940996796946661425),(300,16175128721),(304,133055538471123),(305,15503589551),(312,4612235508163488981045),(313,170161456621576387110593497139729249402946),(319,7969808679346279465096),(321,9150125540346125606938),(322,14093852761),(332,562985691509096480),(336,67077793103919),(343,96218677321873),(344,1080969475833340048),(348,12885426239),(349,136352328261784),(351,136351858401432),(357,549472143847866410),(358,132506923409578),(359,391848905400377370),(360,73144513385005465263751194),(363,851283145722814619),(374,9150666051479267909830),(378,125358755340430),(382,6899870500373311791134),(383,11812593830),(384,16241279086),(385,544971292194054161),(391,136355549864111),(392,562985691509047338),(394,8855139752660340957216),(395,14430052505),(396,516155),(397,16174882958),(398,409860003831472142),(400,247715573772009497),(401,68727060521007),(405,127008895680727),(409,85214298890262),(410,129207314342030),(413,20272877118744098060168285864786772008),(420,14794739153262386675778),(429,179227241021511),(433,601708682971479263127449272524),(444,74962071650596351377932319),(445,1094495120404390089),(446,129207314882761),(447,8523364152535352983654),(451,129207314808974),(452,65289669010057027776749704),(454,1058442131310518414),(460,549489187485909018),(464,1810637),(465,1090001416650145997),(466,1117019159747502185),(470,508942495175229478),(471,11812593815),(472,6641625099887354978334),(475,1089991520709853338),(486,40213913714176062122664397462393053206),(490,1085492868750647441),(491,7718420539),(497,1085496717980950733),(504,133055538454678),(509,14497275985),(513,7859263338288086687922),(516,136355885293748),(517,126459206049903),(518,7121289988699447361689),(519,37887480728195765903539943364824760456),(520,129206374768782),(521,1080992565912526906),(523,3394610784961363705887),(524,66526292623430),(525,48384350765078),(526,48384350666774),(527,47834259308566),(528,1026940026482221198),(542,7674737297421131579423),(544,15052993573043099418649),(550,1121529362753708233),(554,127005338452110),(555,67077793128495),(556,128653464551454),(557,134704604553426),(558,9150553451042148909206),(561,4501419935184466886730),(562,463901001410535438),(563,129207314866351),(564,549489187821797402),(566,1035914782559625239),(568,131957100101662),(571,990912328638873675),(578,37783433386475137605541914),(579,8523418198480667705503),(580,8275470732594826961968748109750301),(582,9150296665039216836638),(586,14430109841),(587,8043645190834743615543),(588,8965680619808069476383),(589,9150665975053880131601),(590,32437673631766),(591,517963990832963654),(592,391843406298734606),(593,950326047667380249),(594,96217939001497),(596,6174736416),(597,6174670880),(598,5906235424),(599,4464503913093844484121),(602,194620672491619),(603,136904701657289),(604,194621209395299),(606,15705358563),(607,16242229475),(608,16242262243),(609,133055538446437),(610,788217906391629969),(618,131957167767771),(619,896276805966422114),(621,544997684231585830),(633,4612194960923368349713),(634,1058472919314063502),(635,981886976972283931),(637,96217938968603),(638,102265185591326),(639,1121523314097250473),(640,1117024664621465800),(641,129205167054999),(642,1117020816129196200),(643,1117024664621220008),(645,1117024664621293736),(646,68727060914235),(649,68727060914238),(658,277331515939597768003812868140),(659,1094498968896454834),(660,1085496717980688557),(661,702645112874147868),(662,1085495067303870637),(663,131957301805228),(672,37783396492999086425473112),(673,71032878431560200871075982),(674,36876406858759353684918304),(675,4612194975767178207264),(676,136353804386393),(679,986393883255758912),(691,1116971880478679073),(698,4612230989720387510304),(701,134705946779861),(704,1121529913046376658),(706,128655411290235),(708,136355885498548),(709,134706416484532),(710,136355885252788),(712,1654865),(713,806213056735731741),(714,128655344132262),(715,129208119943343),(717,9150639005135713271921),(718,14563532854),(719,50033282474013),(727,73148646198845036336513074),(728,63229301317694),(733,117570471193471488761258006),(735,87421711761553),(736,806210857444040729),(742,1094492921246458006),(744,1053968771004096598),(746,119857237131296),(747,105563720744993),(752,117570471175457090184601610),(753,8855477601807164031120),(754,14315123789751604543522),(755,1823994135250616330),(756,1842008533760098314),(757,15089887040847405711394),(758,96768768680078),(759,963856092365455392),(760,1035933478015516705),(761,14499591248083033849922),(762,14462751817976563679278),(763,7084261376612771299342),(765,711652312129151006),(766,262473513392659557448776220682),(768,517946946456313882),(769,981868287489605664),(770,136354072559709),(771,1080985420160958606),(772,1026926829993599151),(775,11812593833),(776,391843406298734618),(777,1080993118353318063),(778,3187043),(779,1085496717510844586),(780,3187015),(781,1080993118353195051),(782,15052993570294320398402),(783,864790096045735999),(785,30830265051111517839310858),(786,15503999151),(788,7674638264415596781713),(789,4612194960923368480800),(790,414381198463688735),(791,396364600662482975),(792,4243165518152532975642),(794,129206576586894),(795,563016481593065532),(796,1067478470241108110),(797,864777997994369054),(798,14497276054),(799,132506655146159),(800,1053945129088696474),(801,562985691509030944),(802,83572547919905),(803,1117024664487215279),(805,128657491550350),(810,34760712756848120325087279),(837,999534),(842,133055001084027),(844,114361021882510),(852,7121168376112922632222),(853,1040418382992457758),(860,1040418383730794526),(868,517946396431925270),(872,4464575972337149952047),(881,516127),(882,1058472916629209118),(884,122406174417886809864421391),(885,17594266599438),(886,563017031415726109),(887,117658348617751),(888,1022377595532795942),(889,1117024664621359281),(890,8855419042363597078560),(892,4501523521824455581746),(893,13758939278),(897,986394431937814670),(909,1117010367815032890),(920,1094503914953367616),(923,1080969471873343552),(938,981902372550991895),(939,563006584377557039),(940,7382851643),(943,1117024663345430617),(946,117656066662489),(982,1053962173263954062),(983,1053962171317567647),(984,1080969473349263407),(985,125359158403281),(986,1058471271456252108),(987,1026938926232289433),(988,131956831797359),(989,508932599234945041),(990,292764765259038737),(991,4058747620858488348719),(992,1117019161626460249),(993,3357699270320807403551),(994,1117024659184681049),(995,129206576586950),(996,112713499271313),(998,15503851679),(999,1094503917638443206),(1000,14497276047),(1001,14497276112),(1002,1026940026482163865),(1003,119861197004915),(1004,105561371533376),(1005,127008157278374),(1006,66526292623382),(1007,292751570045681678),(1008,1080990364070625361),(1009,563016479713525789),(1011,544971292731129894),(1012,131957100691567),(1013,13557612695),(1014,129207382008018),(1015,74962256293719262832951494),(1016,1094495670428688586),(1017,571996609764109536384212213782),(1018,1040456872677785742),(1019,1026940026280788110),(1020,125358554357905),(1021,1058448728514674830),(1022,463901001410535466),(1023,111611974123661),(1024,463901001343385614),(1025,1080983767806247005),(1026,8855301932278463569979),(1027,66528238821432),(1028,1035933477008957504),(1029,110514207334542),(1031,544971293200973849),(1032,11745444006),(1033,4501528034769931788338),(1034,128657491705979),(1035,990912328639144093),(1036,131956831281259),(1038,1053962172861112479),(1040,8634112156668168364046),(1041,8043744274978979127376),(1042,66499000149073489048109087),(1043,4611978786491987329072),(1045,8670834501989950545984),(1046,14564335648),(1047,8389509179),(1050,12483764403),(1051,562985691509096479),(1052,1117026313419022546),(1053,1026926830329102489),(1054,96218006151322),(1055,1053944579131490446),(1057,4464404833902378016800),(1058,74959230532233083786559518),(1059,14631256187),(1060,396364601467789343),(1061,127008023118026),(1062,1080993118353195178),(1063,15503999127),(1064,1080983764853260320),(1065,15705260155),(1066,981890277789138976),(1067,136353803870262),(1068,4169243410226689130510),(1070,96768768688287),(1071,3357699267022003896351),(1072,963869287847886934),(1073,14315123807345938333762),(1074,98967590600828),(1075,16309330098),(1076,986391133402873998),(1077,128657491804302),(1078,1116978473857392668),(1079,7084234334675854352448),(1080,106113543618705),(1081,96217939001494),(1082,118211460276366),(1083,14698545357),(1084,463924642386993199),(1085,102265050898493),(1086,68727195156542),(1087,869297544366366874),(1088,125358755405983),(1089,6309335972843526832202),(1090,118761685827751),(1092,1026941125120966798),(1093,1117026313418997970),(1094,4058499894839288782862),(1095,131957099716711),(1096,1080978823158759568),(1097,1080983220869267598),(1098,131957100232815),(1099,91819959640206),(1100,72846304000435343800713352),(1101,131957301846188),(1102,131955691233424),(1103,563016481593032760),(1104,15503851662),(1105,125358755709073),(1107,16242131067),(1108,1040456873416515796),(1109,968361341596418201),(1110,1117012564556595289),(1111,1035947767102824487),(1112,66528238559257),(1113,4612235521361185693788),(1114,34156212980569307139530766),(1116,842260552030011537),(1117,15052993573043837698114),(1119,1116979576859156510),(1121,752161617823416390),(1122,9150639008432972570679),(1123,4612231017210325721117),(1124,8412710711340798935190),(1125,1704087),(1126,105563720646689),(1128,114904803835929),(1129,1085463728604979342),(1130,9150566914006234890272),(1131,986400482137440410),(1134,2398355985748178763801),(1135,1116976274834137143),(1136,517972787932512298),(1138,990912328639144095),(1139,544999332492271641),(1140,8080448617439472869519),(1141,132506453704913),(1143,963800558974787610),(1145,10738720918),(1146,129207314727054),(1147,65289853522526062886723734),(1148,4464621008333423632416),(1149,544971292731113504),(1150,463901551636135983),(1152,109413219557518),(1153,1058448728581857422),(1154,517946396499173414),(1155,1121530461661241528),(1157,1022373744959938598),(1158,4501523521823851372599),(1159,86871888756769),(1161,544965794837291033),(1162,15369691238),(1163,8412701700842472407194),(1164,103915594293390),(1165,96218677321870),(1166,950326599302791218),(1167,67077793439806),(1168,83018967040070),(1169,508942495779250208),(1170,15053106169082238533698),(1172,614091710584585833374241325254),(1173,127008090284242),(1174,129207314825370),(1175,128101225529400),(1176,414381198463688730),(1177,134698295427128),(1178,13557612703),(1179,136355146326136),(1180,11208482970),(1181,118761685852310),(1182,1080990367291924544),(1183,1094495120404332698),(1184,127008023068814),(1185,7084252354570109820987),(1187,8966176086146227331247),(1188,10603716638),(1189,114362766712991),(1190,132505581207753),(1191,118211594494102),(1193,14430126230),(1194,111063963394207),(1195,1089970077414260850),(1196,4612235524110098907218),(1197,14630740022),(1198,1704138),(1199,119852673450016),(1200,4280162589091381600311),(1202,4464404830053214715921),(1203,2398355982998929932313),(1204,8486186851289478258712),(1205,62128312811537),(1206,1094495120471548054),(1207,1094498968963555482),(1208,837768498281513083),(1209,129207314809030),(1210,1094480824873951386),(1211,648548036309671951),(1212,1094480824873951402),(1214,127007620407462),(1215,981868287690530839),(1216,118208238706842),(1217,3209981192645638348817),(1218,563012083009732682),(1219,409860003831472150),(1221,247715023881977881),(1222,544997684231471129),(1223,127008023134358),(1224,68725584248858),(1225,12685099187),(1226,968370137823649937),(1228,10671562897),(1230,1058470170803527855),(1231,986376289995956366),(1232,63229099753519),(1234,133605831123122),(1235,391843957598208031),(1236,121510666354899),(1238,1302582),(1239,986399379404029984),(1240,309521584070639497802768932919),(1241,118208171557006),(1242,563017031416119387),(1243,68725382578205),(1245,6789122479188201341073),(1246,391843957598109727),(1247,12483256374),(1248,864757656761294912),(1249,15571149026),(1250,544997684231815238),(1251,562985691509096496),(1252,128657491189814),(1253,414381198463688733),(1254,842269349196808334),(1255,1094503917571063974),(1256,1121511219872202896),(1257,442398),(1258,119861331804371),(1259,114362498277535),(1260,68726859456574),(1261,562999985160208413),(1262,14497276114),(1264,1053962173196845198),(1266,15089733922307694649371),(1267,118208238706833),(1268,14430126282),(1269,14361845782),(1270,8043185787934731395098),(1271,35738154893343),(1272,914293953456300074),(1273,1058466873409683661),(1274,65892286889613770061594654),(1276,4612235493320014839850),(1277,117269494144196338226946082),(1278,96768768655505),(1279,136349642924089),(1280,16242262139),(1281,549489738181656650),(1282,13288718417),(1283,563010432668254239),(1284,8929305124793776562390),(1285,1080990919330308294),(1286,4611978784842451247129),(1287,4538444013425616412704),(1288,8412701696994047139994),(1289,50033148035101),(1290,133053390217270),(1292,65289927295978364233457804),(1293,4169256924873861890073),(1294,563016481593163864),(1295,73752592536779443454320793),(1296,558494184697487386),(1297,10738720922),(1298,102815075917981),(1299,914299450007707730),(1300,1089973375009251358),(1301,68725584363552),(1302,10738720921),(1303,10671595673),(1304,279240771163602966),(1305,549489738181656602),(1306,75264303204611641637470350),(1307,8671010157771131052174),(1308,563016479981961241),(1311,109412145684622),(1312,96768768680081),(1313,68725382848541),(1314,129206375014545),(1315,806192165813674015),(1316,1117024664621359272),(1317,4501523517975896342554),(1318,1080993118353596618),(1319,563016479982411856),(1320,1080993118353580236),(1321,63229301448766),(1322,13557227662),(1323,9150449799522517778464),(1324,119857371389982),(1325,1080983764786307162),(1326,118208238706830),(1327,1080990362593902639),(1328,72542633564358456723636254),(1329,698105774689484831),(1330,129204428857517),(1331,851283146058317978),(1332,8634058126127090770062),(1333,1022384193340588082),(1334,644062579161038879),(1335,8929206035155875692742),(1336,869290946491195534),(1337,15772377296),(1338,114907085987872),(1339,1094504467595583690),(1340,13288718411),(1341,102816485294234),(1342,133605361385687),(1343,37783433413509929778028603),(1344,105555331112985),(1345,127008761258150),(1346,15503999081),(1347,68611041764138978644549679),(1348,136355885252797),(1349,127008090284182),(1351,133053457711258),(1352,544997684231462937),(1353,562997786405216281),(1354,604188189532360959080641560635),(1355,8855495625551522644155),(1356,950326599370039346),(1357,125358755201166),(1358,68724845707293),(1360,1026942225773822109),(1361,869298093518168209),(1362,120407261962397),(1363,127008090284191),(1365,132506923581645),(1366,1121521666105204940),(1367,601709891897298876105409937550),(1369,1121521666105114777),(1370,8929215044004330766538),(1371,1089974476467503274),(1372,133606435258599),(1373,133605831098554),(1374,986394433816969373),(1375,1121529911972421813),(1376,53199119357155448965939336),(1377,10671571094),(1378,9003105606939157643476),(1379,463901001544753174),(1380,788217356501598353),(1381,1058470171004846254),(1382,15704481846),(1383,127558852821207),(1384,12027736551604970209352),(1385,85770228736031),(1386,129207314882773),(1388,15503851665),(1389,96218006151321),(1390,1117026313418735794),(1391,133605831155925),(1392,4501523518525920698442),(1393,563010982424281168),(1394,132502896590993),(1395,1058449279075868826),(1396,4501523518525920698394),(1397,1094503917571219669),(1398,109413152407694),(1399,4501415426636164587551),(1400,9150395803062139101241),(1401,869298643206905910),(1403,8966176092744169758924),(1404,1121529913046163637),(1405,1040437628540108969),(1406,7859263322892843270280),(1407,11812593834),(1408,869296444452053046),(1409,8523422703179604828302),(1410,1094498968963571890),(1411,1094498968963571898),(1412,132504708784326),(1414,14831779872),(1415,842269349196734606),(1416,127008761372838),(1418,8634112169319062257726),(1419,72541378640764859150745625),(1420,8855148803294063091727),(1421,7489927596308643373082),(1422,127558852731046),(1423,797205857883873312),(1425,481918149437308975),(1426,15503999119),(1428,73450656103665879947215002),(1429,1094503917638443174),(1430,864790096045736000),(1431,132506923409606),(1432,72541378897479935528919073),(1433,1094503917571219657),(1434,118209245339802),(1436,968376735967207581),(1438,118210855952538),(1439,8043465032006107398168),(1440,14631010397),(1441,119305132736568),(1442,7083941572658568880154),(1443,53199082463666751791022216),(1444,1053947878404218944),(1445,75263159357832243644145800),(1447,86871082803233),(1448,66498484158208914712928410),(1449,869293696008462390),(1450,129206643695786),(1451,7084261340878643396634),(1452,65288783476248604570755208),(1453,50583642439712),(1454,119311374590104),(1455,292764215570333721),(1456,50583642505248),(1457,120410617364573),(1458,1058471271455735950),(1459,1080993118353236138),(1460,4612231017210392829981),(1461,62869382044766838754787354),(1462,864776894657339417),(1464,8707921672960638042284),(1465,16174882975),(1466,13960077463),(1467,765703205648056366),(1468,1116991675178483832),(1469,1116971876787626000),(1470,1026926830597660840),(1471,8412701705241055862938),(1472,136355684065397),(1473,9150675030637351862389),(1474,292764214429425678),(1475,120406858768467),(1476,9150233614644433772576),(1477,15772377169),(1478,1116961434917298230),(1479,990912328102273181),(1480,1099011914909573335),(1481,15503802543),(1482,129205167063215),(1483,87971131285528),(1484,810742502202212376),(1485,1053941280395296874),(1486,549472143847800858),(1487,128658296397871),(1488,5030567474450436727184209516093510),(1489,48382135762973),(1490,16241868923),(1491,517963990765592601),(1492,128655343706227),(1493,127003123187744),(1494,517946396499173398),(1495,85772108693537),(1498,864774697177841687),(1499,1035926881885814886),(1500,33249260316405857410867214),(1501,8966144560948835467414),(1502,120409073909919),(1503,549472143847866394),(1504,36573806464468972835561497),(1505,68725584298016),(1506,292759816382890001),(1507,129207784317098),(1508,4243192539750297198647),(1509,8188182587),(1510,8188182590),(1511,644064778452729887),(1512,119856431865872),(1513,2535548816574497813508442351271970),(1514,539799891397330277704535564320),(1515,119856968982552),(1516,711631420401696798),(1517,119856432111632),(1518,1035947769317416999),(1519,35737886392351),(1520,563016479982411808),(1521,136352327991353),(1522,1094506666081501295),(1523,50033685086240),(1524,131953878589552),(1526,544971292731113503),(1527,128658095792295),(1528,67077591801903),(1529,105563586428961),(1530,131957099815024),(1531,544992735355478071),(1532,8154420235271450837128),(1534,131956026073200),(1537,128657491050589),(1538,864793391291850816),(1539,1026919682966642856),(1540,73451099037210425460940954),(1541,8633945525140551712796),(1542,1117021362931589240),(1543,1053944577990287390),(1544,126458467934310),(1545,15704998011),(1546,12483256427),(1547,86871888592929),(1548,128655343706166),(1549,8043618172537795772430),(1550,128653464657950),(1551,1080969473886650401),(1552,4501523500381562552346),(1553,517946946456272922),(1554,86871619674145),(1556,119859250683958),(1557,1080962878159519856),(1558,8043649714780571410522),(1559,1116994972370542650),(1560,136349643407449),(1561,136349911810141),(1562,131951865233501),(1563,119859653337152),(1564,86871620321313),(1565,981868291314917409),(1566,1080949682677350433),(1567,6641602578040793268257),(1568,7121285486748886106257),(1569,869295894763380881),(1570,4243043903368260165654),(1571,1058470171944370350),(1572,106113476198430),(1573,58337054090517622958440584),(1574,1080992565912625264),(1576,981886981669904411),(1577,1117024664487215319),(1578,125358755201169),(1579,1117012018358452376),(1580,34456821090474779031592970),(1581,1035947773545898086),(1582,133605160050901),(1583,7121285486749087408273),(1584,4501487472134567878682),(1585,8523422702080295075982),(1586,66498041368780108440174737),(1587,67077122015279),(1588,106113073545240),(1589,810742502201974899),(1591,117655999504470),(1592,7121285486749087408281),(1593,1080981568514555993),(1594,1080949682140225564),(1595,1053944577856069660),(1596,1116998271308333089),(1597,133605361377423),(1598,981870490338172944),(1599,698125016478736426),(1600,837753103238774817),(1601,128652525133840),(1602,129207314268231),(1603,981886983012835344),(1604,4169459582458443063313),(1606,2287607951916737445905),(1607,698125018559299658),(1608,544998782938046486),(1609,1089999768120082543),(1610,128658296504431),(1611,1053968769125048378),(1612,1053968767111782428),(1613,1053968771272532058),(1614,8633724803119682150415),(1615,131949650665584),(1616,136347697217651),(1617,37783396492999086425464920),(1618,1080990366889271354),(1619,770182610516664370),(1620,9150548929847785488473),(1621,1116994970424639603),(1622,1053944579131293735),(1623,132503701938349),(1624,1117024664419237999),(1625,4464621008332886638617),(1626,105563720712225),(1627,105563317993505),(1629,56825306493165181198278796),(1630,981890284366291008),(1631,1012665177679282912195445588002),(1632,14362288217),(1633,1053968769527701568),(1634,837719564376031264),(1635,1085492868750590150),(1636,563017031415767069),(1637,1053968767246000158),(1638,7084360466806669058079),(1639,125906967576609),(1640,132504439890062),(1641,8670996655768476369050),(1644,8929282597996861964430),(1645,68915671633582329186009230),(1646,65289853522512868277403784),(1647,9150269643441586962464),(1648,1080980472493310064),(1649,4464630027627574779929),(1650,14429708442),(1651,129208120205454),(1652,65289816399338940839149704),(1653,4169256924873861881881),(1654,71031291772808704465240096),(1655,864778000343892001),(1656,1116998271307816990),(1657,65289668897444495090720913),(1658,981890277923102751),(1659,1053921484755968033),(1660,981890282486972449),(1661,1053947876525031457),(1663,8043492048106313932870),(1664,1053947876122378273),(1665,65891069400000754707030048),(1666,1053929733710757912),(1668,10671570977),(1669,4169428061659701960721),(1670,1116998273186873401),(1671,1892581),(1673,119305400967200),(1674,132506654728337),(1675,8633859946850014077069),(1676,128657491083326),(1677,1117024661869035577),(1679,127008761372847),(1681,7121285482350571135129),(1682,6457126073473285160992),(1684,981863891858628639),(1685,1080990361922691111),(1687,1080949679992610849),(1688,128654806728766),(1689,86865781112865),(1690,6124958605745427300401),(1691,1040451924875935949),(1692,1040455773233799366),(1693,1121529912576630937),(1696,14832771104),(1698,2028461336664185648710412946071577),(1699,67077793079343),(1704,14026506272),(1706,292768064398032913),(1707,14026473504),(1708,9150666050924948160542),(1709,14026506328),(1711,869297543829495962),(1712,62128581246993),(1713,106115422871725),(1714,67077793472574),(1715,15503581354),(1716,67077390450735),(1717,114362498146449),(1718,8633923006042299809964),(1719,68726657892399),(1721,10737934390),(1725,1080992568865407038),(1726,119857371635742),(1727,544759510679549847462653173908),(1729,8855419042361449373723),(1730,1080983221607956624),(1732,66526628208672),(1736,95665699823678),(1737,391858252256043039),(1738,10603716663),(1739,129207314751630),(1740,1058448728514699406),(1741,66526292607008),(1742,1085492866602901679),(1743,62871263855890825760309384),(1744,128657491943566),(1745,1080990366084055102),(1746,1035914785915191329),(1747,8080367507011749019670),(1748,133051108515864),(1750,981871585554333726),(1751,5756032738067560767504),(1752,1062978719843836079),(1753,8707894651362940936298),(1754,126456320450662),(1755,60479246942267),(1756,37782289562225833249341471),(1757,16174219318),(1758,247715023680618510),(1759,119857237065760),(1761,1058455326389821582),(1765,126452159619183),(1766,131956831387759),(1767,9150548914448917741590),(1768,102264782938136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc45b2820f0c2d 0x1b0c068878501c6 0x4843d080bf0066 0x2b9a094c0b1011e) (w 0x4a439481d114ce 0x4843d0824312ae 0x2fc06880b1011e 0x8fc1e6412181f6)) (q (w 0x2b9c170827712ae 0x1b0c02f808f03a2 0x2fc06880b10066 0x2c2202fc12101f6) (w 0x14bc25f812186be 0x83c249851b0a3a 0xe545b284751422 0x35407186a30ee2))) (q (q (w 0x1e1407d805f0e52 0x2c401986c3011e 0x23a019c0bf01a2 0x1e8464984c10c7e) (w 0xc04019879b0a62 0x6dc0d684ea8067 0x23e0fb81d480bf 0x2f32058c3eb1529)) (q (w 0x317401940bf9ba2 0x12ec1f18af681ab 0x1804230856281f7 0x16b42bc825d0c6e) (w 0x19fc12c867a8253 0x5be33585350a76 0x19fc29984f50cf5 0x440098249107e)))) (q (q (q (w 0x13409980e9075e 0xca0b7c16f098a 0x120449841ad939e 0x11f423f8862836f) (w 0x4dc51280b2838f 0x77e1928155184a 0x84609b8b971799 0x55422f81df02de)) (q (w 0x4dc3228c25064a 0x24140fc82ca82df 0x2a9433b41df84ba 0xc940aa813702de) (w 0x2ab41b14155984a 0xca0fcc4930922 0xc8c3354229960a 0x34c19f866f048a))) (q (q (w 0x19fc342827b0502 0x96e1f5845a847b 0x176c11e85890b1a 0x55433881370bba) (w 0x2a2412d8588847b 0x19c411e830b0bb6 0xdec24a423d82aa 0x9de54c89dc84b7)) (q (w 0xdf4019866f04ba 0x9ee33686791542 0x3b416e825304ed 0x22cc33e837d04f6) (w 0x96c0198da90af2 0x1a0c2ee867f0d0a 0x96e33c8aa108f6 0x2502108cda90421))))) (q (q (q (q (w 0x19f433d8051072a 0x14d429885330cd6 0xfac40b80be84ef 0x9dc5cb825b0422) (w 0x19c409b85dd0cfe 0x55433885db02aa 0xfac0ee80b0817f 0x3445c340b185c6)) (q (w 0x97430086370ac6 0x1a0c05880330af2 0xc143378dd10bb6 0x19b411e80bf05c6) (w 0x2c60aa86710d0a 0x4dc0588aa51871 0x2fe4f38bae8163 0x2c609b80b1023e))) (q (q (w 0x36da0eec4990065 0x4dc0588677172e 0x1b140a486628423 0x96e24d8662847b) (w 0x9de33f80970e1d 0x9ee4b58c7d0951 0x1e943cb822d1771 0x2e9c3ba427d8086)) (q (w 0x143c25980328553 0x21ac09e8537160a 0x74416c879d097a 0xef41c58795037a) (w 0x2042178c36b00ae 0x15c3c482f105ea 0x23d444080f685e3 0xbd61b580570f12)))) (q (q (q (w 0x1e7460685371799 0xbc417a81070f2a 0xbd609f86a485e3 0xa0a180c09d0fbd) (w 0x359c178876301a2 0xbc602b891a8507 0xb7c5bc80571231 0xa0a191c2f114f6)) (q (w 0x7b45bc830705ea 0x198a183caff05e2 0x50c0a08741048a 0x4400380c50d06) (w 0x9d413c8283026e 0x46457f82f116f2 0xc8c18382db1022 0x198c0a382828283))) (q (q (w 0x5046b1823b0e82 0x284a0a0c32315fe 0x1dcc47983bf026e 0x4400a86a50776) (w 0x15c07480ef0436 0x50619181410d8a 0x1a120a1c2d31a61 0x1e3a0a3c67d0b52)) (q (w 0x55433842838b52 0x90466683b085e3 0x144c39342418476 0x1802183c72d0e4a) (w 0xa5c19d432385d6 0x199219bc1ab04ba 0x17ec362433b8a26 0xec61f5803286c7)))))) (q (q (q (q (q (w 0xca132c2650065 0x15bc01943b38b0e 0xfae2b68032879b 0xca1fbc5710065) (w 0x12ec01943fd8ae6 0x116e2ad858a888b 0xca22fc55b0981 0x156c13444618ad6)) (q (w 0xf9e1f3803284d3 0xfba1f4c3e90065 0x156c1f943ef8ab6 0x12662b4803287e7) (w 0xca24dc5830065 0x156c25f44a7927e 0x12fe4b780328977 0x29ba260c88b0065))) (q (q (w 0x1f3c01944c58ab6 0x13a64d2803289c3 0x2ad227aca770065 0x2b1401945118ab6) (w 0x14f649480328a33 0x11322aacadf0065 0x2bac019444d8ab6 0x15a62ad8a088ac7)) (q (w 0xca2b5cb070065 0x2bdc019456d95f2 0x15c659980328adf 0xca2b9cadd0065) (w 0x29f401945839572 0x16265c880328b0f 0x2e0a2c5c55b1701 0x2afc019458d8ab6)))) (q (q (q (w 0x17ee55d80328b43 0xca30bc9470065 0xdec019462792da 0x19165dd803286f7) (w 0xca293c5270065 0x2f9401941f583ea 0x19ae2ad8ba48cc3 0xe8a33acc090065)) (q (w 0x156c1f843a38ab6 0x1a062ad8a2887e3 0xca344c55b19b1 0x2ca401946a38fe2) (w 0x1b6e2ad8ab68d87 0x16ba37bcb2b0065 0x156c54745af8ab6 0x9862ad82608e23))) (q (q (w 0x2802394c55b114d 0x34ec019473f8ab6 0x1d862ad8da88e9f 0xca3b1c8670065) (w 0x156c1db45818b02 0x1dc62ad8a14876f 0xca168c55b05a1 0x25e4019478392ea)) (q (w 0x1cc639880328f0b 0xca261c55b0985 0x20e401945cd8b9a 0x156e2ad86948f27) (w 0xca34acaaf0065 0x3ec019479b98f6 0xce0fc803281f7 0x1c9a0fccb7b0ca1))))) (q (q (q (q (w 0x102c1ab47a1900a 0x1fa40f5839119c2 0xae618982b88817 0x4cc21981370951) (w 0x544428053014a 0x2cd40778b391682 0x1e9e1b5881c8627 0x1e9a2a9c5530de5)) (q (w 0x2cd407783130ff6 0x1cfc5e6431380a6 0x30403280228de7 0x5c275838500be) (w 0xdbc55381330432 0x8e05280530346 0x1dca02fc7291799 0x14e401740658872))) (q (q (w 0x296c3b640c18ba6 0x1c34298870e8ba7 0x5be0ad816e8f4f 0x4fc35f47a9965a) (w 0x21f438a47cb8d3e 0x1f960a789b68f9f 0x5ce0b9859d0f9d 0x2da23e7c34b18ad)) (q (w 0x169c38a47f1891e 0xae0158a4a900b 0x274a406c14513a5 0x27c096481b8292) (w 0x26b409f86ac825b 0x232c062481f8d1a 0x34cc37f4829826e 0x3f45a9812d1063)))) (q (q (q (w 0x1b40398829010e 0x34ca096c81f026e 0x3f419f86ff0256 0x20a640f81370212) (w 0x1c1419f810316fd 0x34cc52783ff0dfe 0x27c018871306ae 0x3143ea8ab30702)) (q (w 0x4dc3848829019e 0x207c1d583bf0e2a 0xc2c5a943ab80c6 0x1bfc04f8d329067) (w 0x1ecc03888331073 0x4dc38480cf018a 0x26646994071903e 0x1c40438b530dfe))) (q (q (w 0x4dc09683ab00d6 0x2243fc4071903e 0x312096c709103e 0x4dc09683ab8016) (w 0x4dc1d5412d80e2 0x20a403a43ab80e2 0x4b61d5812d026e 0x11c0968b531061)) (q (w 0x207c03883ab010e 0x2bcc207811680e3 0x1c2415682b316a6 0x2f405c881f026e) (w 0xeae4df8bcc825b 0x4dc6b98d331172 0x1c405c859d103e 0xd409640b98dfe))))))) (q (q (q (q (q (q (w 0x1c440f80b91602 0x31c07e812a8173 0x207c05c8137013e 0xd458086ff1a66) (w 0x1aa07ec071103e 0x4dc1568b530016 0x4ae07e80711072 0x34cc45c88270df9)) (q (w 0x1c546b9806b043a 0x4ac07e8071052a 0x34ca038c81f026e 0x1d2038c071008e) (w 0x1c437f8b530ff2 0x22438480fd04fe 0x2e409b812b018e 0x1932038c019103e))) (q (q (w 0x19b2038c0711036 0xc2038c071101a 0xe4c35140b98946 0x4ae279864c81fb) (w 0x1b8430984450e15 0x1c3c29a87a70a66 0x103e2228612825b 0x128e02883d30d31)) (q (w 0x1a663958d0d100d 0x1d02370c4a10061 0x3643b945678ace 0xc7c5e640d98d4a) (w 0x148e29185c8901b 0x20ec2e4c019019d 0xbc40ad8b6c9037 0x209e09f8696903f)))) (q (q (q (w 0x1cea414c5b31a8d 0x2e8c34647d98fb2 0x10cc1d88071102e 0x1b8e3718a309063) (w 0xeaa418c8310b0d 0x1bf418c85870b3a 0x1c425443ab9062 0x161c1d5847b0866)) (q (w 0x11062f484408757 0x9a2418c3e115a1 0x20ce16e811104f2 0x258241cc5490951) (w 0x6c06248418af2 0x115602984548037 0x125e38284970521 0x216e43d89430e85))) (q (q (w 0x63c0c8818b0c3d 0x219e4d0802e8c3f 0xba442c61f1799 0x14dc29d877d1b62) (w 0x1e32443c4cf0996 0x1802445c7690b56 0x132c52848a581c6 0xe5428b48a786a6)) (q (w 0x1e2245bc4cf0996 0x222a45cc1990fce 0x16a43c6488b914e 0x31aa3c6c88b0efa) (w 0x222e0c7818b0322 0x36c401785d91171 0x842d4877d0e12 0x222c3b1825310ca))))) (q (q (q (q (w 0x132c3c68d0f176e 0x6440c58b2d099e 0x2eda010c61f031e 0x132c01789c30da2) (w 0x6440c58b2d099a 0x1b46384861f031e 0x25c35d81e70cf1 0x1a6c14789a70122)) (q (w 0x17645788ca91486 0x1d8c129861f165a 0x6440c7858910c2 0x132c26887090316) (w 0x162629d887c83cf 0x1df23c6c0211109 0x32a42cc4885916e 0x1e344438779159e))) (q (q (w 0x1e2430f84cd0996 0x2bc443281e70b1a 0x63c0c58191165a 0x355432c41e78bb2) (w 0x62c596821d0492 0x221e30f818f0322 0x2cb432c815d0955 0xefc0c781910316)) (q (w 0x1ea44cc8cce8cb3 0x15641df86591786 0x1da424084cd110e 0x63c0c5886503ce) (w 0x2bc22acc4cf0322 0x62c59685590bb2 0x21822acc18f0322 0x13941ac89151742)))) (q (q (q (w 0x62c26581910ef2 0x17642c484cd031e 0x62c43281e70ed2 0x15640178191031e) (w 0xe5c2c845598c3e 0x36c41898ccf0956 0x94c2ec87890da2 0x12042ac87630a32)) (q (w 0x134426581e70ed2 0x2194267835506a6 0x79e0c8818f0316 0x19e435d815f1079) (w 0x203c06880e30d36 0x1da424081b71396 0x1df40f5838b072a 0xbac30f84cb0a6e))) (q (q (w 0x63c0c8818b165a 0x21940f387210f1a 0x1e240c8818f0316 0xf6c23b41b78bb2) (w 0x11ec2af850f0ed2 0x163431b84b313b2 0x318412980d1079a 0x14ec3be8b230386)) (q (w 0x132c0db802f16e2 0x8430f84cf09a2 0x2cb40f3872105d6 0x6440c7818b10ca) (w 0x1d8a0dbc5d90f12 0x24140f5c19104ce 0x139c0ca870915e2 0x132c2ec81b70ef2)))))) (q (q (q (q (q (w 0x2cb40f38721099a 0x6de0c8818f0316 0x79e14f84390a89 0x6dc596861b0621) (w 0x63c0c588650e42 0x1c2412e84cb0322 0x144c3be43118e42 0x6dc3c0861f0622)) (q (w 0x6440c7818b10ca 0x35943be431183d6 0x187c26784cb1b62 0xc440db87810042) (w 0x187c0db87811b22 0x14ec5db40218042 0x132c0c8802f1386 0x6de266818f0316))) (q (q (w 0x132c0db85311b65 0x6de3c08bcd099e 0x16ac2d488850ed1 0x63c0c58865036e) (w 0x21920dbc1070322 0x1e042988721105e 0x62c0c8818f036e 0x11de2ed80208623)) (q (w 0xd3c567840b07ad 0x7ac39084cd06aa 0x6440c584cb036e 0xd3c4098860869f) (w 0xd4c2658a510ed2 0x62c0c8818f12e2 0x1df4390870904ba 0x7ac23b858b0622)))) (q (q (q (w 0x8601085dd036e 0xd5a0c5cdcf0061 0x1bec22f897d07d2 0x2c27688f51196) (w 0x30464e418f8042 0x52c39e4191805e 0x1bec4e888ca836f 0xfbc1a680130016)) (q (w 0x23d4083873f162a 0x7ae009800b1196 0x48c021833b1631 0xcee60e8bcc8623) (w 0x1e6213ec27d0cc9 0x1c3432e878f1a16 0x1fa4017833b0622 0x2f4c2554311919a))) (q (q (w 0x126466d89068677 0x2f3409e8c130b0a 0x23ac3f485db0622 0x7ac1f483570ff2) (w 0x23d40088091020e 0x2c00988cb0df6 0x1d943d541eb8042 0xfa447585de8623)) (q (w 0xd3e01081eb1196 0x1c5a1a9c557075d 0x232a1aac85b10f6 0x2274433835386a6) (w 0x232c083834f07de 0xd3c3ee879c869f 0x23d401883db0122 0xd3e0f5800b0026))))) (q (q (q (q (w 0x48c0218595005d 0x7a401d440b820e 0x357c182816d0226 0x198c255840b1866) (w 0xf6c04887dd0d8a 0x23d400880a70062 0x11bc46583bf0df6 0x2c00983bd08d6)) (q (w 0xc4201dc34f03d6 0xc420d875f0a26 0x1afc0a4865c869f 0x7c404488eb069e) (w 0x41c01d8137121e 0x1bec05383db0122 0xef4235846f1196 0x7ac005801311ea))) (q (q (w 0x1bcc1f4403b8042 0xec1e987f90fd2 0x4c46588f5020e 0x243a01dc0210016) (w 0x63c01d41eb83e2 0x1c5201dc0130022 0x14cc3b5427d84fa 0xf64465434f8ede)) (q (w 0xec1f68351069a 0x7ae09b81ea8817 0x1e5a23bc5d90815 0x12663b5879517c2) (w 0x1262259cbd10955 0x177446644cb98ce 0xbc23b84cb099b 0x102c018810706a6)))) (q (q (q (w 0xec1f98011035a 0x133409143538026 0x2f6c281802f0086 0x2440838353108e) (w 0x1eb21a9c03b0816 0xba205c00b0026 0x232a23bc1070eae 0x3dc0f584cb9aa2)) (q (w 0x1adc36384770a06 0x6b41a986bd14b2 0x26a400980110816 0xfb4202835107e6) (w 0x276436341eb8076 0x1e521a9c1f50d6e 0x1f743b9440b8fba 0x102e299840a88ef))) (q (q (w 0x102c4ec83110835 0x102e018809108ee 0x1dbc3d18a4f0f49 0x132a205c0310816) (w 0x1e9439e84810296 0x140c39144778ede 0x12043dc85330c5a 0x5ac6df44cf93b2)) (q (w 0x34d45ef8295019e 0x4426787430296 0x162ed800b000a 0xcc414d833b065d) (w 0x1ccc20d8d35086e 0x1d9c382877519f2 0x11dc00287470da6 0xefc0088091020e)))))))) (q (q (q (q (q (q (q (w 0x4c1de838b1196 0xd4c20585db0016 0xef41df8397035a 0xc41ed81071196) (w 0xfcc00580130022 0x6e41f6840506a2 0x29c01d81eb13aa 0x141f388a2800b)) (q (w 0x22bc644403b8042 0x29e35b86570ede 0x132a0dcc0a30009 0x29c13e81eb8902) (w 0x41c0178c391b5a 0x440d6803b0f72 0xf9c21388eb077e 0x1421181b90fa6))) (q (q (w 0x16ec43140a78042 0x1d1c36987670e3a 0xfe462884810916 0x36b42558a31095a) (w 0xec61c8091020e 0x1bec1ab8371077e 0x1f4c1f384270016 0x29c28180050846)) (q (w 0x28c201dc0210372 0x311435740a781ae 0x29c35886ad0cd2 0x3dc2ee817703e2) (w 0x29e61c80910a06 0x1f7a06bca590995 0x195c39980f78086 0x199407b874282ef)))) (q (q (q (w 0x35c2ee817703d6 0x1f4c44e80a7005e 0xd4404881071872 0xec2628401080a) (w 0x28c0028423084e 0x289c28e40a7800a 0x19dc6a2871c81ef 0x122c3a386d30ece)) (q (w 0x12ac2568c5103d6 0x5de04881071462 0x12b424b85db1159 0x11020f8c107115e) (w 0x1a143a986df0f16 0x9f62568a0708fe 0x9c0f8807d1406 0xbc3dc81231462))) (q (q (w 0x24408381770a06 0x12541e983bf0e52 0x2c1de838b014e 0xec0dc80d7084e) (w 0x9f20bbc3db000a 0x48c518807d004e 0x1cb4281802f0a6a 0x41c0f584cb0f4a)) (q (w 0xefc3948091130e 0x2f3429a8b7680fb 0x2c4428a807d0ede 0x1ca408380d702ee) (w 0x12541e980110076 0x2c1de838b014e 0x1f600284270372 0x35e35781450cdd))))) (q (q (q (q (w 0x14d46d28a37005d 0x1b1c36089d90a66 0x51433b4177914a 0xb8c6bf41eb8d6e) (w 0x47c09b82c102ee 0x323c088417783d6 0x7ac0bb80d7060a 0x10143948107023e)) (q (w 0xef41c58cb5026e 0x6e424a83d30016 0x1f40388401014e 0xec2118427098a) (w 0x23d201dc3db000a 0x109c01d807d8016 0x2c446bd403b800a 0x44083873f08be))) (q (q (w 0x29e00283b10076 0xf9405388eb1195 0x3464053c021000a 0x446083803b1996) (w 0x443e8897d06fd 0xf9c21187d309a6 0x34e20bbc0050222 0x108c088817708be)) (q (w 0x44601d8005084e 0x13141a883970fd5 0x140538423084e 0x28c61c41778076) (w 0x48c01f886a8373 0x109c04881b9020e 0x14088803b014e 0x1fe421383ba8077)))) (q (q (q (w 0x140bb83e70076 0x294002c00b0042 0xf42df87fe8077 0x29e23589a8807b) (w 0x2941ed80910315 0x2782088c5d9000a 0x1402a8011031e 0x2d7c34241778026)) (q (w 0x1cea0c5c7150e86 0x144c386867d12ce 0x6e411187988373 0xfa43fc87b10316) (w 0x62e01087e9020e 0xfbc44e85bf0bdd 0x4520c5c3bf0316 0x22740bc808d0286))) (q (q (w 0x273403482b1007a 0x165410d883d05fe 0x41c1dd818b005e 0x1402a8011014e) (w 0x4440bb87e90026 0xf601d839708de 0x1a61a8838f07d9 0xeec053c3bf0c05)) (q (w 0x4c034803d072a 0x1401d803100aa 0xf62ed8dce8077 0xec01883db0122) (w 0x1404f8005014a 0xec49a80048077 0x11141cb403b8026 0x440c784ed07e6)))))) (q (q (q (q (q (w 0x4c37d83bd014a 0x2f32088c00500aa 0x288c40f8227024e 0x15242ed85d9146a) (w 0x15401d8137020e 0x1404f80a50026 0xc41ed80910836 0x2ca08ac005014a)) (q (w 0xf465b881f044e 0xf6c0488397022a 0x294018809f0076 0x11bc098403d800a) (w 0xef437d8111007a 0x4dc00280550026 0x112c3fb40058076 0x10a201dc021084a))) (q (q (w 0x136c395403d800a 0x4463358bcc8167 0x4563b68c0316c1 0xd5a093c5851825) (w 0x843fb41438042 0x62e01087d482ef 0x1fba0c7c0210f6d 0x840c941b98042)) (q (w 0x7c60108aac8327 0x2a82111c0210f65 0x8455942278042 0xcee010853c84fb) (w 0x2aa1a9c0211535 0x8444040ab8042 0xe5e01087f486af 0x22221f7c021122d)))) (q (q (q (w 0x8430443f38042 0x1006010856e87f3 0x23aa205c0210841 0x845be44218042) (w 0x109601088c88847 0x318a213c0210c89 0x8450844298042 0x11be0108cc68883)) (q (w 0x1b0a23bc02119a5 0x841ea447f8042 0x76601081d887ab 0x1fe224bc021180d) (w 0x8445144c58042 0x133e0108c548997 0x18e2268c0211151 0x8441d44db8042))) (q (q (w 0x14660108d9c89cf 0x2d9229ec0211605 0x8419545598042 0x150e01085428657) (w 0x1ed22afc0210d29 0x84019456f8042 0x3ee01080fa8067 0x2ba010c0211035)) (q (w 0x1de1cd80ad00ee 0xbc060853b17b1 0xbf45a740ad9292 0x1d1404e89ea815f) (w 0xd141a389588b13 0x163620c87508b17 0x164649580051515 0x1d122cac5a90ea5))))) (q (q (q (q (w 0x7c42c845ef8832 0x177415c8bcc8c13 0x228230dc0c10b2a 0x155e02b82630aae) (w 0xfc5c2461b8c36 0x18b61ab86b28c3f 0x1c622c4c5890d65 0x162a31ccced0532)) (q (w 0x2aac200458b8b4e 0x2b542374645888a 0xd1c2d9890c8cb3 0xd0c5774679868a) (w 0xda432c4695868a 0x191232cc3950b22 0x1a6e32c85910e52 0xd141a085d90b19))) (q (q (w 0x19142c8458d8e8a 0x163630d874b0b1a 0x17643a8858b0ea5 0xd5c373458d8b1a) (w 0x189c3a389d90a76 0x19cc21987530142 0x186e2ec8751088e 0x1cbc29d86390dcd)) (q (w 0x1d1a31cc7530bba 0x52c31c89d90b0e 0x1cbc219861b0d66 0x24b230dc7530bba) (w 0x19ca31cc3b101da 0x1acc0ad80eb1156 0x1c6417589ef065a 0x1a4c4ec87470c72)))) (q (q (q (w 0x89a31cc7531486 0xec41ca87ed129a 0x1acc4ca86528c8b 0x12a40a5815d02de) (w 0x1b9c32287470902 0x290c34986390a76 0x1d4c2ee872f0c36 0x5be1d8879282bb)) (q (w 0x12f429b89d90e8e 0x17643a4815d0e96 0xa7c2c585ef0ea6 0x1cbc15c87510ea6) (w 0xd141a085dd0bb2 0xd0420c415d8b1a 0x16e434a4419868a 0x1aca2c6c7470b17))) (q (q (w 0x13ee2c5846909f6 0x13ea2f7c6790e31 0x24ca27dc3450686 0x21e4373461b89de) (w 0xd1c1a088788c73 0xd0431c46538e92 0x2a4c3494639868e 0x58c3a287530ce6)) (q (w 0x19ce6ca831302ce 0x19e6397814b0d65 0x1d341a383431309 0x203234ac75302ba) (w 0x5743a686b38a6a 0x1b0e2d387528d77 0x1d3429a831f179a 0x4d218fc6e702ba))))))) (q (q (q (q (q (q (w 0x1d1c0778b25109e 0x1d2422287530b56 0x3fc34946398c72 0x5743a6855901da) (w 0x1cbc33c8b250ea6 0x1b9c34a874b088a 0x1d4c2d58747063e 0x1a543a5831f0c72)) (q (w 0x1b9a18fc6e70ca6 0x18e60ae874d0d66 0xec44f4431f863e 0x1d1c33cc3950ca7) (w 0x16a42d385ab0e96 0x1d4234ac7530d76 0x1a543a285db0832 0x1d4a18fc31f0dce))) (q (q (w 0x1c6431c84198b5a 0x1114623431f863e 0x16442aa84d08c73 0x161c2c64695888a) (w 0x654408458d8e32 0x7441a3834109ba 0x1634281863c8d67 0x161c435458d863e)) (q (w 0x16362c687d106d6 0x1aee02b836b02ed 0x163418f84bd0aaa 0x163602b83528aab) (w 0x1b9e18f86d18a06 0x1c642c584670e8d 0x18b418f85550dce 0x24427d4555863e)))) (q (q (q (w 0xd141a085b9083e 0x1d2c44187ae89f7 0x1c641a383430d66 0x15543a2874709f6) (w 0x5743a687490a66 0x230c3fd4343863e 0x1c641a185b50e96 0xd1c1a0874709f6)) (q (w 0x5743a687490a66 0xc7c02c85550e8a 0xd0449088728687 0xc7c2aa8745068a) (w 0x176c0f0872e89f7 0x4cc3a88289026e 0x107c04889c509ba 0x3ac07786930e32))) (q (q (w 0xd0402c834309f6 0x1d242998345068e 0x1d1418f815d0e9a 0x7862aa85890aaa) (w 0x1cfc39483951339 0x1d34299831f179a 0x12ec2f7810702ba 0x8320f0c74903c2)) (q (w 0x83618f82b90ce6 0x57420784190e31 0x16543a54289863e 0xa260f086c30512) (w 0x83618c820d0e31 0x1d2a15cc4450c49 0x1d342cb83199aca 0xa240f0820d02ba))))) (q (q (q (q (w 0xc7a1a0c5ef063e 0x7841a084450c4a 0x5743a682890632 0x212a0aec701041a) (w 0x2a5a0f0c5910446 0x83622284f50752 0xd7c144c3910285 0x84e11d82128633)) (q (w 0x1ca218fc4330b21 0xc7c25d873f09aa 0x1cfc009807c8683 0xf94237407d8e52) (w 0x1f41b58395085a 0xd04394873f0866 0xf946cb814280fb 0x1ca439f89dd0fa2))) (q (q (w 0x1a9c4c586c68683 0x1ca406880ed01de 0x1c441a1c66b0b4e 0x1c541a0818b0ec2) (w 0x29ca1a0c66b0b4e 0xd04394873f16aa 0x1ec18187428683 0x11c46b8ca10cca)) (q (w 0x10bc09a876103e2 0x3bc59e80a50156 0x1ca42e781d1005e 0xd0439f866b0b4e) (w 0x1f40a284a8808f 0xc5c3b0847508f6 0x1ca423c83e50286 0x11e2d380470d8e)))) (q (q (q (w 0x277403ec3e50285 0xd0c342818b062e 0x169c3948715008e 0x2ae3dd86c6808f) (w 0x327a09ac0ef1365 0x11bc02a86650156 0xd441b583bd0996 0xbc0de85a7008e)) (q (w 0x1cfc335834103a2 0x1cfc39483950b9e 0x2ae0788474808f 0x36644e68a7b0325) (w 0xe54253430383a2 0xd061e98494862f 0xd0e215840708b9 0x106a03ec07d0849))) (q (q (w 0x9c62c43458102 0x18442508293137a 0x10e442a434782ba 0x15046298cc0880f) (w 0x103e22f853f0fd2 0xd641b4862f0061 0x10960a786a68833 0x211c09b80e91301)) (q (w 0x11760a286c6885b 0xf32212c425085a 0x4f422286f70c36 0xa3c1488253032a) (w 0x2c942b18428885b 0x10c2214c4451516 0x2a2c1b78a0b08c2 0x11e6048839688df)))))) (q (q (q (q (q (w 0x80419844958062 0x62c6ab87c6894f 0xc454583690866 0x244049809d0cfe) (w 0x225425381230e1e 0xc9468d81f717e2 0x37431144cb94be 0x28c420f8437004e)) (q (w 0x5741f0808b0246 0x137622286468247 0xc0a27ac10713b1 0x1284308803f01a2) (w 0xa3e083828e89f7 0x25022aac433125d 0xdbc005856393c2 0x30434545898d2a))) (q (q (w 0x1e642c4839700ae 0x5da2c4cbfd0d2a 0x1ee434a83690fae 0xda4176458b912a) (w 0x2f3435d858a85db 0x162e083844b17fa 0x3b41138b510881 0x113c182816d0b16)) (q (w 0x314a0bac1750316 0x1b6a2c5c59108a2 0x1cf2184c309039e 0x1b443dc4595848a) (w 0x16d629d868a8b2f 0x173e350813f0d81 0xeea2f7c1450d81 0x29b42ac461b94da)))) (q (q (q (w 0x18b63f4868a8c47 0x30aa339c10711b9 0x55a349c2b3055a 0x30f42544157853a) (w 0xf6c53546b39006 0x1b0e6398a2a8d77 0x1a2a368c1071781 0x41c42146e797fa)) (q (w 0x1bde50687268de7 0x1fa2380cbad0e4d 0xb3c39e42ed85da 0x41c10442cf8e1e) (w 0x81608382048413 0xcc2105c1070415 0x41c1974331820e 0x4960838124865f))) (q (q (w 0xcb2148c1070521 0x41c146432d820e 0xa4e0838292851b 0x179a384c10710f9) (w 0x5742f445e782ba 0xd260ae83488bd3 0x17ca30ec15d0c39 0x57400045f382ba)) (q (w 0x9ce0ae82728003 0xba38cc107101d 0x5744f2402f820e 0x144e08385128e43) (w 0x12ba397c10714a5 0x57429244af820e 0x1d160ae89248a4b 0x1782374c15d0dd1))))) (q (q (q (q (w 0x57404145e182ba 0x1d1e08389a08107 0x1fa0f1c15d03c5 0x574072407f82ba) (w 0x1d26083891e81cb 0x337a2a2c1070a89 0x41c692474b820e 0x1d4608387f28e9b)) (q (w 0x1e23a9c10710b1 0x41c2d8407982ba 0x7060ae81c08b63 0x22ea3abc1071919) (w 0x41c676476182ba 0x1d960838d6e8ec7 0x12223b4c1071b71 0x41c598448982ba))) (q (q (w 0xa8608382a08ef3 0x4023bec1071b45 0x5742dd4101820e 0x1e060838d688b77) (w 0x71a183c107060d 0x41c0f341c782ba 0x446083811083cf 0x64202fc10700bd)) (q (w 0x57403b4191820e 0x576083834680ef 0x297a1a3c1070859 0x41c253442d820e) (w 0x132e08384ca894f 0xa42083c1070245 0x48e387802f1a56 0x1b8a3c4c3b112a5)))) (q (q (q (w 0x173c3c4878d8122 0x3ce08c80d101e6 0x24c33f81450dc5 0x1c3c07981750cfe) (w 0xc4c3be40f381a2 0x1b04077858917fa 0x15c3be40f381e6 0x16245fe836b02ee)) (q (w 0x28c31e80a30b9a 0xfe45ca862c8627 0xa8c3c180930246 0x1c3c33f85db0f46) (w 0x1ea467286c08f53 0xc4c2c48bfd01e6 0x1ea6129828e8627 0x11ec33f85ef0951))) (q (q (w 0x11cc21980a3014a 0xc4c1d88587084e 0x2c3423940f381e6 0x52c2c384330762) (w 0x1a8452187a48627 0x3cc39e831301da 0x1b02189c5870866 0x4d63cd8313026a)) (q (w 0xc4e09a8bfd0c59 0x2ff421485970d15 0x16241894587826a 0x21aa189c587026a) (w 0x19fc14e81230a06 0x28c009800b0b12 0x24409a80f30e7a 0xc22079c70f0626))))))))) (q (q (q (q (q (q (q (q (w 0x2e7c3454135831a 0xc4e282852c8613 0x1a7a282c09d0d91 0x16a4345452d8a62) (w 0x162639f868a8b0f 0x1cec39285750f39 0x1a2a2f7c79f0e1a 0x1cfc21646c99826)) (q (w 0x4340a484fc8f37 0x1ece5cf85888f5b 0x1afa324cd610c91 0x2a7436347b58eca) (w 0x303c5e547b78d0e 0x97c14947bb8d5e 0xbc6238b9e84bf 0x1f5600e868a8fa7))) (q (q (w 0x50a3ebc3b108e5 0x211c34547dd86ca 0x61c0f783128fd7 0xb3442581d30bb2) (w 0xb361c8834b0796 0xba189c0d101f1 0x1574147434b95b6 0x1a2a2aec29f0b32)) (q (w 0xfc07c47ef992a 0x5ac00c80cc8fe7 0x1fd6447868a82d7 0x1fde14e80930e01) (w 0x12523fcc3970061 0x360c38084958c22 0xa601485fc8e03 0x17f66c186010e4d)))) (q (q (q (w 0x1144020816b0cbd 0x1b8c01880910bc2 0x179436c80f90c22 0x1dfc14a829b1a36) (w 0x1fdc33f8d830db2 0xc943d082e705ca 0x1da020c7270bfa 0x1b8c25484ad01c2)) (q (w 0x111c03bc093028a 0x196c0ac867a82d7 0x29040298c388bfb 0x14c0248c388f43) (w 0x4cc3a48da48fef 0x240c6e883af0346 0x177433f87f70432 0x225a3fbc2f1026e))) (q (q (w 0x177432f47ff80b2 0x1ffe09b87fe9007 0x34022cac2490b29 0x9142ca85311056) (w 0x165609b804d0432 0x176c299830f0bf9 0x16410c82470cbe 0x1ffc2ca8cb702b2)) (q (w 0x27f22cac0a902b6 0x14cc62445fd848a 0x30e42fe81a31b4a 0x5140548595196a) (w 0x2a46248cb48b2b 0x6b22fec02f0a6a 0x1dbc0188c730116 0x24405280130022))))) (q (q (q (q (w 0x225402788710e06 0xbc29a80a90bba 0x1c0c2ee87b88e07 0x1c0c2ee8c3c8e07) (w 0x17f401785350152 0x1f32381c1450b2a 0x1c0c39e873907a6 0xbc29d853502b6)) (q (w 0x17f60a285950bfa 0x14d42fe8803196d 0x2a40ac8595005e 0x30ec3188c8082b3) (w 0xc40d680d101d2 0x19ec09886770022 0x23cc05280130cfa 0x14ec5168055154a))) (q (q (w 0x56409b802f0182 0x14cc187867a8b2b 0xebc123867f0bb6 0x165402c8133013e) (w 0x1b022cac159026e 0xc3a2fec65f0292 0x52432d86318bb6 0x17f429a802f0a66)) (q (w 0x1af232fc5950bba 0x14cc017865f0c62 0x16542ee85fd0a6a 0xf6c11387ec8b2b) (w 0x18c609b8a2c8bfb 0x16562ca890f175e 0x14c4017882b0e75 0x233232fc73d0a6a)))) (q (q (q (w 0x2f2422247038c62 0x1c0c17847ff8962 0xbc2381c59502b2 0xbc638181591332) (w 0x1b022fdc4450bf5 0x52c35741b7836e 0x53436348038e2e 0xadc13e80ce829b)) (q (w 0x203604e8c90856f 0x15ba0e2c2450389 0x244a407c5910f9e 0x239c337481384ba) (w 0x1b8a40dc72b185e 0x8ac03c483b81ba 0x1ccc07187169087 0x8ec11c88cc90b3))) (q (q (w 0x28c00c827e8473 0x21860ac868a90b7 0x11760ac870908b9 0xec433a85150f25) (w 0x307406980ed05be 0x177443084fd1afa 0x11760a2845d023e 0xc143c9c4fd0d15)) (q (w 0x5140ac811f08ba 0x4dc55280be88bb 0x16ac03d8696817f 0x2fc4308425108e) (w 0x2fe2ed845d029e 0x1a12212c13714b9 0x1176171866f03ba 0x19ea15fc2bf1885)))))) (q (q (q (q (q (w 0x30429d867d0d2a 0x117419f4863805e 0x117633b824d18be 0xcfc12282a1005d) (w 0x2e6418585dd0cfe 0x4dc058866908ba 0x47c61c85db057e 0x2fc0588bd7017e)) (q (w 0x2fc0588bd6857f 0x1174431868a88bb 0x2fbc435445d817e 0xa0413a87f7079a) (w 0x14410c81af057a 0x2fc058845d048a 0x6be15f85db1872 0x84429887f70cf9))) (q (q (w 0x30e4414802f048a 0x2fc63480bf035e 0x9d6187802e8423 0x1a2c20785350b2e) (w 0x6bc39486850902 0x2c433b85db0d06 0x84406b85dd0cfe 0x15421240b1817e)) (q (w 0x1cb2058c0b1017f 0x231c00140d78e12 0x846429868a835f 0x1d2140c0010c41) (w 0x28c26742bd898a 0x10aa1e6c0b1057f 0xe32207cce919ba 0xa4a212c02f00a2)))) (q (q (q (w 0x4fc001445d832a 0x6242ee824e899f 0xab4185833f031a 0x2c41e6890f026e) (w 0xe5c01d8590849f 0x93c051858c8077 0x6c0c9424f8162 0x10ba00dc0a309ce)) (q (w 0x62c06380098012 0x45c051801b0072 0xf3448780b1026e 0xc3400d4039849e) (w 0x93c1e6890f0072 0x10ba00dc1370162 0x28c1b583a10316 0x1a2a00dc0b10036))) (q (q (w 0x52436340398b2a 0x28c05843a18cca 0x4dc00480cc8d07 0x7ba004c6830162) (w 0x65427588210722 0x8420f7c5950412 0x3b429a846116ce 0xb7c0ba86db05b6)) (q (w 0xbc24b830d0bba 0x243c05881930472 0x5da230c3cd049e 0x10c423081ef007e) (w 0x62c341808906d6 0x1774004844f0a0e 0x8e4017821d0bb6 0x64c1868137067e))))) (q (q (q (q (w 0xf34487824f0036 0x1eb401c41778162 0xa840ba4039879a 0x17741e6890f0162) (w 0x3f611380fc82eb 0x7be0238c1d1afa 0x5245ed80fd0cb9 0x5d402385a903de)) (q (w 0x240c58039089e 0x261e6890f0162 0xbc11f8c710071 0x243c05881770012) (w 0x2f431e4009879a 0x1a0c058801b0012 0x6e532802e8013 0x261e680090741))) (q (q (w 0x2409b80a111e5 0x98421840098162 0x20fc0174039885e 0x64c1b283888163) (w 0x2f601b80350286 0x2446681371431 0x2fc0048cb5017e 0x2fc0048cb481fb)) (q (w 0x31c04480bc82eb 0x233400c885b019a 0x4dc07e81750146 0x103a05ec0bf0012) (w 0x4e467780a30032 0x2fc0048137017a 0xfc23285f0817b 0x2334024802f043a)))) (q (q (q (w 0x13ac03880bf0012 0x3c00684510aa6 0x4dc00c806d00ea 0x23342eb818b006e) (w 0x32d400480bf017a 0x2332024c0bf0012 0x32d2036c0bf0012 0x2fc004806d0032)) (q (w 0x2f604484c480db 0x1b40248137018e 0x32d405188cd0bae 0x177a036c009017e) (w 0x233422583d508a2 0x2405f8cb500da 0x13141dc40098092 0x1b62cd87aa8093))) (q (q (w 0xba05fc1a90525 0x14401740c795ca 0x4e6120802e81fb 0xa420bac249005d) (w 0x14d44214177853a 0x10bc205843083df 0x246421181d68483 0x85c538833f033e)) (q (w 0x16543f48051048a 0x12920ebc1370bba 0x348c19f87cb05aa 0x4f46b18b9b07f2) (w 0x93e09b8c130b0a 0x19f419f814f1815 0x304c2c2824f07f2 0x75e09b81d70d16))))))) (q (q (q (q (q (q (w 0x2e6c15987a10bd9 0x304c09383391ac6 0x2b6c68041d783ae 0x75e09b81d719f6) (w 0x33ec680899919ed 0x13146cf424f8e76 0x345c00c81e5021e 0xc14076865d05be)) (q (w 0x4dc35f87cb0292 0x93c609885303ae 0x214c6098137177a 0x1afc03d869e821f) (w 0x43c33e8145029e 0x29a2087c24f1826 0x3120ebcad906da 0x1ac03a800b017a))) (q (q (w 0x2e6c159824d003e 0x4dc127830d0616 0xfdc045876c80d7 0xe040a183ff08e6) (w 0xc44c9800b00de 0x2e6c12683050012 0x10cc127830d0616 0x31415b84090122)) (q (w 0x4240818037019e 0xacc00f806b0216 0x4dc185830d1736 0xd641dd401f849e) (w 0x3142198091083a 0x18c02e806116b2 0x2e6c1568087067e 0x240188137006a)))) (q (q (q (w 0xd6127801f1546 0xde4dd800b016d 0xda010cc430041 0x21c08b80210446) (w 0x2a8c09b8c431736 0x8601a824f003e 0xde11180c31b3d 0x11ec01b8d5b19e5)) (q (w 0xd409b8cbb022e 0xc415a879d0872 0xab45cd824b0012 0x93c00f8aa30042) (w 0x22405d82bc806f 0xab45cd824b006e 0x7c55181370042 0x218200fc035049e))) (q (q (w 0x7e00f867d021e 0x43c00f87030d15 0x19740a78d04803f 0x7c34f87cb02a6) (w 0x1640028132803f 0xd62ed879c8043 0x1763ae80378872 0x1862ee845f0b15)) (q (w 0x1e3c2ee87490f31 0x254a030c73f00c2 0x1e3a031c3b10146 0x18c429406b8fea) (w 0x1ae2ee806100d6 0x263a037cbcf0075 0x18403ac3b10146 0x10cc08a406180d6))))) (q (q (q (q (w 0x7c03580610b22 0x7c515879e80c3 0x1d7401b876d00d7 0x7c308403780c2) (w 0x4ec35f80610eba 0x148c1a440898e1a 0xaac073860b05de 0x2dc1378270816f)) (q (w 0xf7421a841a816f 0x7c21b84a88177 0x2da05ec0610eba 0xc9405480bd017e) (w 0x1c9412e879f0176 0x1843ae809d0e7e 0x1dec386813b0d7e 0x1843ae8d890dae))) (q (q (w 0x1c9412e89a7003e 0x1d7409d86bf0e1a 0xdcc04040b780c2 0x18402e4081895a) (w 0x2124040841c80bb 0x7c02e861101be 0x1afc030875d013a 0x1c943bd86d70276)) (q (w 0x1e7c05b848b0e1a 0x7c02e84a88103 0x2ee2bc8806816f 0x20ca05ec01f0951) (w 0x123c34f816d060a 0x22406880b708f6 0x348a040c0810f3e 0x7a45cd81d5047e)))) (q (q (q (w 0x3b413282df0226 0x2260b680d3060a 0xdc43a287210c21 0x11d41f480690286) (w 0x7c3bd86d708e6 0x1afc386847b0eba 0x22439280610276 0x20423d848f0d3e)) (q (w 0x27400f8333006e 0x1afc38680610eba 0x3446d340378276 0x2f401b879e80c3) (w 0x32b4149403780ba 0xd202ec6eb007e 0xd601b867d088e 0x1e3a034c7a90279))) (q (q (w 0x17743cc8749061e 0x65425740818bb6 0x1d7404b828e8113 0x1c3401b867d0546) (w 0x5bc05bc13d04a6 0x1cfc2ed879d097a 0xebc23740bd8102 0x177409383f9016e)) (q (w 0x20409e873f017a 0x12a460185db0f3a 0x1aa01ac035003e 0x19f42ed879d088e) (w 0x22c43ce406b806e 0xdc33e870d0bb6 0x1b5c04180848103 0x1e7422382a3003e)))))) (q (q (q (q (q (w 0x19f438680930bb6 0x15fc2be80db006e 0x1e74190879f0102 0x19f438686bf0bb6) (w 0x34a040c01f006e 0x1afc04087250b82 0x19f42ed879d0e1a 0x1ac3b6869f006e)) (q (w 0x2062ee889480d7 0x1ac03d8c130d16 0x1a201ac69f006a 0x123c3cf40698546) (w 0x1e7422384a9006a 0x7c01b867d0bb6 0x1ccc5218774806b 0x6a410240378d2e))) (q (q (w 0x14c4345406b8356 0x2160e5802e8107 0xba05bc9cd005d 0xbac33940bd89fe) (w 0x30e27d802e817f 0x269a067cd7d0d15 0xde435840e78546 0x42614c86c68207)) (q (w 0x1d42085c647005d 0xba087c4450466 0x1d8c01741178e9a 0x72e523813c82a7) (w 0x1aba0eac303005d 0x157420d41e58ec6 0x9c1cd8344840b 0x1b8c37584a906e6)))) (q (q (q (w 0x1b4c3b384ad083a 0xfa42c042238116 0x92e045871c8467 0x1baa03bc29d00ed) (w 0xa42127c29d094e 0x18640e34261832a 0x12b424f83731062 0x28ac3b541c78952)) (q (w 0x66c2f385f884e3 0xab619383368337 0xfc18942b3975a 0x92e38d824a856b) (w 0x1d7c21c85310f39 0xaf6064832e856f 0x190a16ac48105d6 0x217c2e942b38566))) (q (q (w 0x81604e82048607 0x1a2a185c71b1989 0x3294345430d8d02 0x1d8404d85e8864f) (w 0x71e0e381070732 0xcde3ca85370f39 0x1c9219cc5370e19 0x1db4386873b0f86)) (q (w 0x1c5442f872c868b 0xd2638a84fb0eea 0xc720f2c57503c9 0x1bf427b81c70056) (w 0xae39483e10302 0x604015809d020d 0xc41f087290986 0x1c3c299870a8057))))) (q (q (q (q (w 0x71e29686a0820f 0xd963d285310f3d 0x12321b8c93d0d15 0x1abc1b9c6b105d6) (w 0xe06678829886f3 0xe2638685130e1d 0x18fa10bc217005d 0x340c3ba439b888a)) (q (w 0xf3638e87330ee6 0x1d0438983230f55 0x1a121ffc0e307bb 0x10a401843218642) (w 0x1b8c204c091013a 0xfc23c440b81c6 0x106e6898590881f 0xc220ec71b1455))) (q (q (w 0x103c18e431f863e 0xac06b840f930e 0x33440c840d789a6 0x29d45b54191807e) (w 0xf84071831d007e 0x1cac5a185908847 0xc404e824a8853 0x343439685790852)) (q (w 0x1f1a125c72b0dfa 0x10a6225818b0842 0x10a4338442f8d0a 0x1674409842f0646) (w 0xc2191c59106d2 0x28743a144238846 0x2b3c0ca84ef0fce 0x167422f825d1622)))) (q (q (q (w 0x108c2c883230866 0x35c12580e307fe 0x217c01840d78e52 0xc8e1b4843c8497) (w 0x263a1ffcd130e59 0xc8c21083e70f1a 0x35c2c883ff01c6 0x38c3b48a2081af)) (q (w 0x35e06b830b0062 0xc2e2c88555159d 0x233206bc0d70799 0x35c08c832384b2) (w 0xf3612484a281af 0xf9e21985910e35 0x10e4211c5910061 0xfd418c44298866))) (q (q (w 0x346c5e787008633 0xfd606b870f0e4e 0x103c217cd0d0a89 0x134c01585910866) (w 0x10ba1fac3f50e52 0xc7c2a2440f87ce 0x8d611a8330885f 0x1c140f3829f085d)) (q (w 0x35c1fa87730ede 0xf846c943f58e52 0xfd60a583f4885f 0xaa21ac5350b61) (w 0xea21ec4d300de 0x10f4338444b8fe6 0x1c5c39986ff1026 0x1c44208742887b)))))))) (q (q (q (q (q (q (q (w 0x1d0421e80090062 0xfd61fa87330e2e 0x1a2a21ec409068d 0x174c34544618826) (w 0x122e028856288df 0x3434393843d081d 0xfd406b872b0dfa 0x35c205870e881f)) (q (w 0xae2205c40f07ea 0x215c2a2443d87ea 0x10f422b802e891b 0x102e20785b90816) (w 0x102c40a80d708c1 0x122c02b8892881f 0xbc2c88369087b 0xb3c01844618996))) (q (q (w 0x102c40a80d708c2 0x1fe2167c40f01c6 0x261c01f8091013a 0x122e3898461863a) (w 0x10cc2a2806f13fd 0x32fc0e0406f8b22 0x11f41e2809b0c3a 0x105c6cd89870732)) (q (w 0xa9c38386cb0e1a 0x26e071829f054a 0xc404d885f0919 0x2054167848b00de) (w 0x79a037c40f0816 0x10246298031068e 0x1dcc14f876f088a 0x26c40a846e8137)))) (q (q (q (w 0xfd406b806f0e0a 0x1c5c23086fe80df 0x52c037c06f0e66 0xfc40581b88137) (w 0x1c404e8dbd0832 0x46422288cd0872 0x1d0406b885907ea 0x1bc00480310136)) (q (w 0x1bc041873a80df 0x35c04d8cbd0e7a 0x20e2f385fe80df 0x29ca04dc39b005d) (w 0x6e621c80d79aae 0xad434441c18062 0x110406883dc83cf 0xc404e849d0d4a))) (q (q (w 0x48439587130cb2 0xc2152c06f072a 0xf9c37e8659040a 0x1c545318440854f) (w 0x1c52167c2eb06aa 0xb3e16786370de6 0x11d21ccc3951725 0xc4167847b03ce)) (q (w 0x48415383990cb2 0x79e152806f072a 0x132a152cd890061 0x2e4c335802f08ae) (w 0x2e4c01742a7872a 0x1bc0f382a6859f 0x11143128c4683cf 0x79e03781e7054f))))) (q (q (q (q (w 0xe6e38b8c051795 0x113c23b80d10895 0x26ba1eec59106d2 0x10e404e83f58666) (w 0x1bfc08183dd0062 0xe540f387410232 0x2e4c62341e780de 0x1bc1ca81e7088a)) (q (w 0xf761aa86f283cf 0x29ca205c3e90bf5 0xf441da440f87a6 0x6457e43b586be) (w 0x1fb42888417800a 0x113e1ca83b5044e 0x50c1ea83671131 0x111407d83e30816))) (q (q (w 0x32d403785df0032 0x1ba07dc119119a 0x175c0048137089e 0x4640f388cd196a) (w 0x162407dc1e701f6 0x5cc14f830a83cf 0xd6c20f43678b22 0x128c33143d5886e)) (q (w 0x1792227c21d045e 0x1b743c3844f0b76 0x1c4c14b829b013a 0x2eb43d582eb065e) (w 0x30468f8031013a 0x117c395879d0e26 0x1cb2227c0fb03ce 0x11861f38d0d113e)))) (q (q (q (w 0x1894060446f889e 0x113c0f3829f0e1a 0x1c5223ec0fb08be 0x81621c8299040a) (w 0x11bc1b3803108fa 0xd9e07d845f089e 0x79c1b386251129 0x79e0a580fb08be)) (q (w 0x12b40c583bf1a6d 0x1644185843317c6 0xefc20c81828617 0xc452b84390942) (w 0x3ec22f806f0616 0xc8c0f386ff0e82 0x79c39d87370232 0x1f5a0c1c0fb0e7e))) (q (q (w 0x12a4371847b01a2 0xec4219898f0122 0xc2e03781e78b22 0x186a1b3c09d0939) (w 0x113e389835f079e 0x10841f4833308e5 0x113c11380571142 0xd9c352868b0182)) (q (w 0x1cac1858031013a 0x1c4c07d879d181a 0x1b43d1430b80de 0x3ec08c8c790616) (w 0x3454017406d8306 0x113e07d86c88617 0x1b8a237c4270061 0xeb436c406180c2)))))) (q (q (q (q (q (w 0x15c5d543ad82f6 0xeac38688570182 0x11ec21c882488fb 0x1236018848b9b12) (w 0x113c23e849d83ce 0x1bc0c1806d01f6 0x1be21c806080db 0xa4a0c1c14b00d9)) (q (w 0x2d2434542c5858a 0x14c41e681b688fb 0x1b4466844f0182 0x3ec08c81830e76) (w 0x1c343d3872e80db 0x113e028853c8307 0x1cec3a1850d0e79 0x325c345449f8e2e))) (q (q (w 0xcdc3ac879c8947 0xce619c870a894f 0x1562261ccab0d15 0x119c01844ef81a2) (w 0x13ee3f4858889ef 0xa6432182ad0e25 0x1e5439587ab0a76 0x1424335806d0f0e)) (q (w 0x14fc0f184aa855b 0x12042cc8443087e 0x78e2bc871f1a1a 0x1c7423386990061) (w 0x15e429d802f03c6 0x19ac036872d0e46 0x78e08882ad0a12 0x1f9c16881a70051)))) (q (q (q (w 0xb9c172825d063a 0x14ec38a88fb0c02 0x1dd43cb8c510f16 0xab4284866b00da) (w 0x340a014c1e30222 0xab4335802914fe 0x13da014c1e30222 0x17120d3c29f040a)) (q (w 0x69c38a8b8d05d6 0x1f4c1ca85170a3e 0x12ec15681e30052 0xa6088866b00da) (w 0x1e920d3c66b064d 0x78e33587970e92 0x1a2a102ccb10985 0x81453f82ad869e))) (q (q (w 0x69c0f184d500da 0xa4335806d0976 0x69e33584a28053 0x1b4014866b0fdd) (w 0xa425381a683c7 0x15d419c420580da 0x78c102868b05a3 0x1b401481a70cd6)) (q (w 0x1d0a0d3c39b0053 0x20242ac41e38052 0x69c66180d110b2 0x1492102c02900da) (w 0x12ac254839d06ee 0x28cc17783df136a 0x120437f825d1846 0x14dc2bc8c050e2e))))) (q (q (q (q (w 0x1bfa173c7390a66 0xe5428e81bd1842 0x12ec10282e70e66 0x1d040f18c050e2e) (w 0x1b401481a71986 0x69e21083ba8053 0x78e048809d08dd 0xb0c3d58a0f137d)) (q (w 0x19ba102c68b0e5a 0x1cac366871f02d6 0x131443a814282d7 0xb9e2c6802e8587) (w 0x12f460c856b11dd 0xe4c58686a285df 0x1a1431384330316 0x24404e80930062))) (q (q (w 0x1a2c17787150dc6 0xa403682050fd6 0x206c2de8718840b 0x1cac34580a31ba2) (w 0x1fac10284270dfa 0x182177c0d10052 0xbbc018809d0e36 0x1b8c177c6fd0fd6)) (q (w 0x1a8c249868e86ef 0x10cc0c583931486 0x24404986270cde 0x1b42b584bd06ee) (w 0x1bf43f582050052 0x20bc37e82ef11de 0x10cc1fd4205840a 0x10742408a2b0956)))) (q (q (q (w 0x15c2ac42ef8e3a 0x325c06882ef06ef 0xbbe391853b005e 0x9041dc835d0511) (w 0x173421080f9007e 0x23bc0b586e30122 0x325c68682ef0dfa 0xa4102872d194a)) (q (w 0x119c477416b80da 0x1bf4177816b0e3a 0x325c29d802f0e5a 0x5ae102806d0e46) (w 0xa2637180910b19 0x24412085cd0fb9 0x46460d86e3007e 0xf2c1dc42ef98a2))) (q (q (w 0x306c177803f0722 0x1e5c29987a50232 0x288401842ef992a 0x1c54628832105de) (w 0xbbe0368029040a 0x46432280f1062d 0x325429987a50382 0x1b43d582ef0f2e)) (q (w 0x772177c2050052 0x18d40a1432185d6 0xa419087728737 0x1c12190c16b05de) (w 0xe76175829f03ba 0xf2e0c5893b0285 0xe6a1cec39d0531 0xe6e2e6835d0842))))))) (q (q (q (q (q (w 0x5ac177839d0641 0x15d408343218052 0x1914078439d9962 0x34438988ef0232) (w 0xcdc29d802f06ee 0xfc2ac43df8f2a 0x184425080d107f7 0xf7c23381c0883b)) (q (w 0x1b401482050642 0xfbc0688756887f 0x29cc1e983cf0cb6 0x10fc017853b072a) (w 0xb4403682050642 0xbbc102806d07be 0xe74014832102d6 0x1b4102816b05de))) (q (q (w 0x9041cd867082d7 0x1cc44c380910126 0x1ccc38b86ff0496 0x32f41b8802902d6) (w 0x1a2a102c06d02d6 0x5ac65e82051986 0x1cc42af420580da 0x1a8c5a280308483)) (q (w 0x90421084c50c0e 0xe542ac838701a2 0x5ac01487310232 0x330c23e4029840a) (w 0xa6036816b0052 0x5ae39585ad0f55 0x1d0a102c14b0051 0x814120c717105e)))) (q (q (q (w 0x234c00380728497 0xf4c01780510492 0x92c49e853b119a 0xa409b82050e72) (w 0x1764014c11900da 0x816526847480db 0x5ee0d4817b0335 0x66e2ee84dd1825)) (q (w 0x2eb406d817b0525 0x1dc4345417b84ba 0x2d540c388e88353 0x141c23b81e10156) (w 0x19641ca89730ade 0x3422f8b1d0fb6 0xda41cb805f164a 0x24404e80310b22))) (q (q (w 0x355c1dd40ab8232 0xda40f0c6eb007e 0x782124c5910866 0x9741f3824b8832) (w 0xfc068855900ba 0x2ac02f86eb0dc6 0x9bc30682aa80bb 0x1b74591806b0dd2)) (q (w 0x9745d680db0386 0xc438d84390876 0x3442ac80350496 0xc9437586e3007e) (w 0xbc055805f0492 0xc74337405d80ba 0xe5c228803f12fe 0x27404980310b22))))) (q (q (w 0x1f5402e406b8122 0x1644224837e80bb 0x1740d440ab89a6 0x30640cd863880bb) (w 0x176c02e868b1852 0x12c425f853c81b7 0x70c24e850f0cc6 0x15641c580350b6e)) (w 0xfc02180d107e6 0x17406d84a10c22 0xe1c02f0062 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,216056316706826),(1,1277980),(2,1728663),(4,1761313),(13,129204428841006),(14,16711630971),(15,15704342561),(16,116010222092447),(17,127008022847647),(18,166075409194569127064610619286742699819025),(20,136352328269855),(21,539806541522481947975165935647),(23,1425454),(24,1753174),(25,75264155662188648540119154),(26,15705055338),(27,981890282352754776),(28,981902929555538035),(29,127008022667406),(30,118761685827735),(32,39881261899389527615105452986928988191),(35,14429413491),(36,116561789722766),(46,69822587363690046717952031),(47,14630674542),(48,8080070268882895757334),(49,120410952900722),(50,1117012560395837527),(52,8633630235774381400086),(53,616563963073820237641376063511),(54,132504037572639),(55,8080218887670598983702),(56,442401),(58,1040451924875485298),(59,247615514166392008981061296153),(60,2231312664056356490545854004060174),(61,106115422740637),(62,8154447287109207785622),(63,4206118886174890352650),(64,128655813886063),(65,164379270201354),(66,102815948431406),(68,752167664063275033),(69,517963990832963606),(71,128654404575279),(74,409875398000893977),(77,1085496718315634734),(83,981899627933130784),(85,1121523315238305934),(86,783713204232380446),(87,6899870500367943082014),(88,1053944578527313966),(89,74960263513865816224776230),(90,977377337078399129),(91,842268248410013742),(92,963886326854443033),(93,563016481593024568),(94,1121523314097201198),(95,4611978784842451255321),(96,11677851755),(97,71031291376486438624559135),(99,132502560841774),(100,37783433377478933802876977),(103,119857371529246),(105,986394433817034909),(106,118761685950578),(107,129207313825824),(108,9150566931048664883227),(109,69822587363687294180786207),(114,1824007880823816219),(115,4464503909245218185241),(121,1080982120619196528),(123,71032730596361443035799634),(124,17594266632206),(125,9150643533478849101855),(126,9731956782),(127,4612194960922563051549),(128,3210026233591257890847),(129,74962071650599652396261440),(130,864793393237540897),(131,131956831281206),(132,5829463893707348770846),(133,1117024664487215150),(134,102264246067216),(135,581901638394836998065106395158),(136,12483190894),(138,1053962166686384160),(139,765647674539360288),(143,86871888822305),(144,132506654949577),(145,8855473078959908257814),(146,17044175241230),(147,15704957051),(148,37783396492986988374745143),(149,43525941701087573657960479),(150,1080966722557435958),(154,1058448728380383347),(156,58035080966592741018812449),(157,12953313433),(158,15704932475),(160,1116995523670524024),(161,14228750536),(163,128653062004760),(166,105563720482849),(168,1053947874175623199),(169,8670811923511693918240),(170,83567246057496),(171,292764215503167505),(172,7449354265),(174,282276625233713352284232212502),(181,136351925100664),(183,1117016967100424306),(185,14563565622),(186,132503030603822),(187,292764214899187734),(189,2332729662021641504676528798220298),(192,67077927485475),(193,131957099749430),(194,14905419600110310195234),(197,119311441690777),(199,118211191816345),(200,72846414599816295026515983),(201,12081004712),(203,247715573772001294),(205,74961924081166057053577330),(208,127008761258153),(211,132505379848334),(212,102262299803702),(214,1058472919313989746),(215,5755947167478973161531),(219,1080969474289303585),(220,1058466317076193312),(224,1058466323317596192),(225,337598493886326845075561442491374411972639),(226,127006546452625),(227,1080992563899260956),(228,10994736881380184383498),(229,8633630217082751082527),(234,1058448727105191982),(235,1053969321028624526),(236,1058466322378612893),(238,4612199478816714219551),(239,302092128416821739677337133103),(240,891761106878717974),(241,8080367521303252688919),(242,39049622189089378619321477798050398238),(243,8523382168577357643807),(245,981871590386647073),(247,279804674422274725315143262222),(248,136903762043084),(249,8855495625550381531290),(250,1080950779638833182),(252,1116998270368292880),(253,37782289463144991374442527),(258,8855495625552529277082),(259,5030631862746726529459935096504465),(260,495422350444249102),(261,495421800352890894),(262,72544220187038820416839794),(264,15705260142),(265,788225053955506321),(267,96768432914478),(272,981902929220288671),(273,65890700316498841330507798),(275,121510733349021),(276,1017933926738837618),(280,74960485050447180499214368),(281,1121520566727778418),(282,508942495779127313),(283,2271877482961575959455378239143952),(284,797233352923136033),(286,1116979578671136801),(288,105565599416384),(293,8522792109059738951702),(295,274842335795276693636498268182),(298,8633940996796946661425),(300,16175128721),(301,74962255901846712630304800),(303,517944196267687955),(304,91812979466262),(305,15503589551),(306,102816485367922),(308,12081062003),(312,8486484127351483072544),(313,20771662185251023817211120256314605640),(314,136355549863982),(315,1080947480969535511),(317,8043483056851655524384),(318,136903761952921),(319,7969808679346279465096),(320,179772432990218),(321,1053968765031506022),(322,14093852761),(324,968370129299824666),(326,30790016974886),(327,30790016974870),(328,30790016876566),(329,30239925518358),(332,562985691509096480),(336,8188207151),(338,117655865098272),(339,1058472920723439730),(340,8043338925718915964953),(342,1080990369036845146),(343,96218677321873),(344,1080969475833340048),(345,170161456520144529632563518983695174467606),(346,85221747982367),(347,74962256307222357415239767),(348,129208119844978),(349,136352328261784),(350,309521886228307425713503830048),(351,14429659281),(353,968390481808597134),(354,2176963522319282823190),(357,549472143847866410),(358,8892389107651694772398),(359,15503802414),(362,309521886228307425163748007968),(363,851283145722814619),(371,14429634606),(374,74962256307228961599578223),(376,105563787485217),(378,1116978477548183583),(382,6899870500373311791134),(383,11812593830),(384,3210026233039958564878),(385,4868357726705339197743253506228255),(387,131957100331066),(388,128658296487983),(389,132506654482478),(390,837756399827927070),(391,136355549864111),(392,136353804157017),(393,85214298890254),(394,8855139752660340957216),(395,1058466323384975474),(396,1058472919649804373),(397,16174882958),(399,15502876758),(401,1085494516675493921),(403,1080990366889361466),(405,15503999191),(406,35738154893344),(407,35738154827808),(408,35737886392352),(409,85214298890262),(410,129207314342030),(411,1117021365884354671),(412,128658296397878),(413,74962256311735308865028210),(416,16174997649),(417,9150580474289180573846),(418,70730204092665334235586591),(419,69820004526785198222139414),(420,71032435470973711727984671),(421,87971601784878),(423,1080990369036755034),(425,14429634702),(426,105565599793213),(427,14429839519),(429,179227241021511),(433,1116979579207753758),(434,131957099823215),(435,391845606865494045),(440,1080990367292014656),(441,74960485077468777860562974),(443,129207314538650),(444,74960485203587713797980190),(445,986406529921523826),(446,129207314882761),(448,614076293754624231534078722078),(451,129207314808974),(452,131957099831350),(454,1058442131310518414),(459,127008022642830),(460,129208120205487),(464,86871083286561),(465,1067473522573025395),(466,1117019159747502185),(469,120410952581174),(470,1080899647851282467),(471,11812593815),(472,120410953375858),(473,134704470073458),(474,127007150645393),(475,986405979695562867),(485,968390481808662678),(486,16174669969),(490,12027736552154726023190),(491,7718420539),(494,58035302232925687024902176),(497,1085496717980950733),(499,1117019713663868986),(500,120410819158130),(501,134155586912370),(503,986403230916870298),(504,119861197062259),(505,120410080493710),(506,8080583679790171807766),(507,134154512908402),(508,106114953126063),(509,129207314366479),(510,1099002567986659442),(511,977383379828162592),(512,1058472920589369458),(513,7859263338288086687922),(515,8043645173792112115744),(516,8671010108833265868823),(517,8671010166568230797426),(518,7121289988699447361689),(519,132506923524241),(520,129206374768782),(521,1080992565912526906),(523,959382729845317777),(524,1040440921235578911),(525,1040449719811924000),(526,8670956050794330456095),(527,47834259308566),(528,16174973137),(529,15503917142),(530,129204227285038),(531,986406526230118514),(532,15503138905),(534,131956831371311),(535,4243161012352741466143),(538,63229502644271),(542,594281949540807653842321195183),(544,986399382491603098),(546,129208120270962),(549,8523364120088484765722),(550,1121516168412733555),(551,1040451924674338961),(554,127005338452127),(555,67077793128495),(556,128653464551454),(557,134704402956403),(558,91812912316438),(559,15705333875),(560,74961924076662453802262586),(561,4501419935184466886730),(562,463901001410535438),(563,129207314866351),(564,549489187821797402),(566,1035914782559625239),(568,131957100101662),(572,127008022577175),(575,6936818041063652671602),(578,37783433386475137605541914),(579,8523418198480667705503),(580,1010189298412454462578980282397),(581,8080218887672142495775),(582,8080637741129185624095),(586,69820705205777342123950103),(587,98967926169768),(588,9150621008327846060064),(589,136905641074802),(591,1080992566315794496),(592,391843406298734606),(594,96217939001497),(596,6174736416),(597,6174670880),(598,5906235424),(599,544983387358937113),(601,981863888972939280),(602,194620672491619),(603,136904701657289),(604,194621209395299),(605,15436898419),(606,15705358563),(607,1017933926604423282),(608,1117016966630621298),(610,14228791441),(613,614090799536235486981126357023),(614,132501755527201),(615,10469253151),(616,127008761372884),(618,131957167767771),(619,896276805966422114),(621,130306356625550),(624,1058473471284658290),(627,106115288629401),(628,124259109585010),(631,129207314268187),(633,4612194960923368349713),(634,8389509211),(637,131957100691571),(638,102265185591326),(640,1117024664621465800),(641,129205167054999),(642,4243142982560062423071),(643,1117024664621220008),(645,1117024664621293736),(646,68727060914235),(649,8389533803),(652,132503232192687),(659,1017933376915914866),(660,1085496717980688557),(661,702645112874147868),(663,131957301805228),(670,1040451924674093198),(672,37783396492999086425473112),(673,8671005648673207345294),(675,4612194975767178207264),(676,136353804386393),(679,986393883255758912),(683,16175128751),(684,129207314366606),(685,115459056689267),(687,71032472535632734613258354),(691,1116998270368808993),(692,8855495625552529375347),(693,1017933926738903154),(694,1121520564580032626),(695,129207314882764),(696,1058472920589344882),(697,1117016964482875506),(698,4612230989720387510304),(701,134705946779861),(704,1121520566325100658),(705,129208187412594),(707,8389509227),(708,15704416366),(710,14429839510),(712,15503917271),(713,806213056735731741),(714,106112536666145),(715,8855495627751283974255),(718,14563532854),(719,50033282474013),(720,1121511768487010418),(727,70730646814484620961644594),(728,7718420571),(730,8188125231),(735,87421711761553),(740,7969822190145161560209),(742,968391028141899890),(743,1080950782457413665),(744,1053968771004096598),(745,1080992568060010586),(746,119857237131296),(747,105563720744993),(752,14351814606019314769930),(753,8855477601807164031120),(754,14315123789751604543522),(756,224852409729034),(757,15089887040847405711394),(759,9150639008438341681184),(760,1035933478015516705),(761,1769969634775760968),(762,14462751817976563679278),(763,7084261376612771299342),(765,1058472920119459954),(766,1058466322378367059),(769,981868287489605664),(770,136354072559709),(772,136904701567180),(775,11812593833),(776,391843406298734618),(777,1080993118353318063),(778,3187043),(779,8670956121171934175346),(783,644050484533125145),(785,71032472269865923859709983),(786,15503999151),(787,986407080079573106),(788,7674638264415596781713),(789,4612194960923368480800),(790,131957100691578),(791,396364600662482975),(792,10671562785),(796,8671010166566418759794),(797,864777997994369054),(800,1053945129088696474),(801,562985691509030944),(804,5829819707767140909086),(805,128657491550350),(809,120410953302130),(810,34760712756848120325087279),(812,1085496718316495063),(815,8855301934480641351744),(816,1080988716816547951),(821,12483256435),(826,72544220132991775053922418),(828,129207314866290),(832,837756400364838942),(836,8670956105228142887027),(837,999534),(841,8855306451825036828784),(842,129208120172658),(845,1085496718316462203),(849,990912328974811250),(852,7121168376112922632222),(853,1040418382992457758),(857,8855419025871459975256),(860,1040418383730794526),(861,1022433122078056498),(865,72543445067957168524451872),(868,15704997998),(872,4464575984431777832985),(877,846779546363838579),(880,963800558974787598),(881,17594266632214),(882,1058472916629209118),(883,131956025983086),(884,14942074387581001416719),(885,17594266599438),(886,563017031415726109),(887,117658348617751),(888,1022377595532795942),(889,544971293066715168),(890,8855419042363597078560),(891,594267438519785069531676008473),(892,4501523521824455581746),(893,13758939278),(897,9664585761),(900,8389550190),(904,102815746965619),(908,66524816048153),(916,14630740083),(920,1058451475145834560),(927,15704481907),(931,7718395951),(932,8188207207),(933,1116976274834063392),(935,1121516718168154226),(936,69823804902845401920643094),(937,508933149326360590),(938,981902372550991895),(943,1117024663345430617),(944,1837523629521952844),(946,8389484591),(956,8855148791196281069601),(958,131956831797370),(960,8188157999),(961,869297544567668850),(962,869297544567799922),(964,120410952876146),(969,102265185484830),(973,1080992568865349679),(979,131957099716662),(980,98410049232918),(982,837756401774190625),(983,1053962171317567647),(984,1080969473349263407),(985,128658296430639),(986,1053929182612283422),(987,711654508400476190),(988,131956831797359),(989,1053944577990180894),(990,292764765259038737),(991,4058747620858488348719),(992,1117019161626460249),(994,1117024659184681049),(996,112713499271313),(998,15503851679),(999,136354006147224),(1000,14497276047),(1002,16711630958),(1003,990912328974418034),(1004,128655746359360),(1007,292751570045681678),(1008,1080990364070625361),(1009,563016479713525789),(1010,68725382553625),(1011,544971292731129894),(1012,131957100691567),(1013,14631256174),(1014,129207382008018),(1016,563016481592795165),(1017,78617229123610),(1021,1058448728514674830),(1022,463901001410535466),(1023,71032915320488666857955383),(1024,463901001343385614),(1025,864793393640194081),(1026,8255332406),(1027,66528238821432),(1030,4464630029828477083679),(1031,9150643533480661278872),(1032,11745444006),(1033,4464630012234143359001),(1034,128657491705979),(1035,990912328639144093),(1036,131956831281259),(1037,9150422813661297328183),(1038,1053962172861112479),(1039,105563586494497),(1041,8043744274978979127376),(1043,981870486713802783),(1044,63229502382127),(1045,8670834501989950545984),(1046,14564335648),(1049,66497856896837421186105459),(1050,12483764403),(1051,562985691509096479),(1052,1117010365533356064),(1053,409845160357314579),(1054,96218006151322),(1055,1053944579131490446),(1058,74959230532233083786559518),(1059,14631256187),(1061,127008023118026),(1062,1080993118353195178),(1063,15503999127),(1064,1080983764853260320),(1065,15705260155),(1066,981890277789138976),(1067,136353803870262),(1070,96768768688287),(1071,3357699267022003896351),(1076,986391133402873998),(1077,128657491804302),(1078,1116978473857392668),(1079,7084234334675854352448),(1080,106113543618705),(1081,96217939001494),(1083,14698545357),(1085,102265050898493),(1087,869297544366366874),(1094,4058499894839288782862),(1096,1080978823158759568),(1098,131957100232815),(1099,91819959640206),(1101,131957301846188),(1102,131955691233424),(1104,15503851662),(1111,1035947767102824487),(1113,4612235521361185693788),(1114,34156212980569307139530766),(1119,1116979576859156510),(1122,9150639008432972570679),(1125,1704087),(1126,105563720646689),(1128,114904803835929),(1130,9150566914006234890272),(1135,1116976274834137143),(1136,517972787932512298),(1138,990912328639144095),(1143,963800558974787610),(1145,10738720918),(1146,129207314727054),(1147,65289853522526062886723734),(1148,4464621008333423632416),(1149,544971292731113504),(1150,463901551636135983),(1152,109413219557518),(1154,517946396499173414),(1157,1022373744959938598),(1159,86871888756769),(1165,96218677321870),(1166,950326599302791218),(1169,508942495779250208),(1179,136355146326136),(1180,11208482970),(1182,1080990367291924544),(1184,127008023068814),(1189,114362766712991),(1190,132505581207753),(1191,118211594494102),(1194,111063963394207),(1197,14630740022),(1198,1704138),(1199,119852673450016),(1202,4464404830053214715921),(1204,8486186851289478258712),(1205,62128312811537),(1209,129207314809030),(1211,648548036309671951),(1214,127007620407462),(1215,981868287690530839),(1217,3209981192645638348817),(1219,409860003831472150),(1222,544997684231471129),(1223,127008023134358),(1224,68725584248858),(1228,10671562897),(1231,986376289995956366),(1238,1302582),(1240,309521584070639497802768932919),(1243,68725382578205),(1246,391843957598109727),(1247,12483256374),(1248,864757656761294912),(1249,15571149026),(1251,562985691509096496),(1252,128657491189814),(1257,442398),(1258,119861331804371),(1259,114362498277535),(1261,562999985160208413),(1270,8043185787934731395098),(1272,914293953456300074),(1273,1058466873409683661),(1274,65892286889613770061594654),(1276,4612235493320014839850),(1277,117269494144196338226946082),(1282,13288718417),(1293,4169256924873861890073),(1295,73752592536779443454320793),(1296,558494184697487386),(1297,10738720922),(1298,102815075917981),(1301,68725584363552),(1302,10738720921),(1303,10671595673),(1307,8671010157771131052174),(1308,563016479981961241),(1311,109412145684622),(1313,68725382848541),(1314,129206375014545),(1316,1117024664621359272),(1317,4501523517975896342554),(1320,1080993118353580236),(1322,13557227662),(1324,119857371389982),(1328,72542633564358456723636254),(1329,698105774689484831),(1336,869290946491195534),(1337,15772377296),(1340,13288718411),(1341,102816485294234),(1344,105555331112985),(1345,127008761258150),(1346,15503999081),(1347,68611041764138978644549679),(1352,544997684231462937),(1358,68724845707293),(1361,869298093518168209),(1365,132506923581645),(1374,986394433816969373),(1376,53199119357155448965939336),(1377,10671571094),(1379,463901001544753174),(1380,788217356501598353),(1381,1058470171004846254),(1382,15704481846),(1385,85770228736031),(1388,15503851665),(1392,4501523518525920698442),(1393,563010982424281168),(1396,4501523518525920698394),(1398,109413152407694),(1405,1040437628540108969),(1407,11812593834),(1415,842269349196734606),(1419,72541378640764859150745625),(1421,7489927596308643373082),(1422,127558852731046),(1423,797205857883873312),(1426,15503999119),(1431,132506923409606),(1439,8043465032006107398168),(1440,14631010397),(1443,53199082463666751791022216),(1444,1053947878404218944),(1445,75263159357832243644145800),(1450,129206643695786),(1451,7084261340878643396634),(1453,50583642439712),(1454,119311374590104),(1455,292764215570333721),(1456,50583642505248),(1457,120410617364573),(1464,8707921672960638042284),(1465,16174882975),(1466,13960077463),(1469,1116971876787626000),(1474,292764214429425678),(1476,9150233614644433772576),(1477,15772377169),(1479,990912328102273181),(1482,129205167063215),(1486,549472143847800858),(1487,128658296397871),(1492,128655343706227),(1495,85772108693537),(1498,864774697177841687),(1499,1035926881885814886),(1502,120409073909919),(1503,549472143847866394),(1505,68725584298016),(1506,292759816382890001),(1507,129207784317098),(1508,4243192539750297198647),(1509,8188182587),(1514,539799891397330277704535564320),(1515,119856968982552),(1517,119856432111632),(1518,1035947769317416999),(1519,35737886392351),(1520,563016479982411808),(1521,136352327991353),(1523,50033685086240),(1524,131953878589552),(1526,544971292731113503),(1528,67077591801903),(1529,105563586428961),(1530,131957099815024),(1531,544992735355478071),(1532,8154420235271450837128),(1534,131956026073200),(1537,128657491050589),(1542,1117021362931589240),(1543,1053944577990287390),(1544,126458467934310),(1545,15704998011),(1546,12483256427),(1547,86871888592929),(1550,128653464657950),(1551,1080969473886650401),(1556,119859250683958),(1557,1080962878159519856),(1558,8043649714780571410522),(1560,136349643407449),(1561,136349911810141),(1562,131951865233501),(1563,119859653337152),(1564,86871620321313),(1566,1080949682677350433),(1567,6641602578040793268257),(1568,7121285486748886106257),(1571,1058470171944370350),(1572,106113476198430),(1573,58337054090517622958440584),(1574,1080992565912625264),(1576,981886981669904411),(1577,1117024664487215319),(1581,1035947773545898086),(1583,7121285486749087408273),(1586,66498041368780108440174737),(1591,117655999504470),(1593,1080981568514555993),(1594,1080949682140225564),(1595,1053944577856069660),(1599,698125016478736426),(1600,837753103238774817),(1601,128652525133840),(1602,129207314268231),(1603,981886983012835344),(1610,128658296504431),(1611,1053968769125048378),(1612,1053968767111782428),(1613,1053968771272532058),(1616,136347697217651),(1617,37783396492999086425464920),(1618,1080990366889271354),(1619,770182610516664370),(1623,132503701938349),(1624,1117024664419237999),(1625,4464621008332886638617),(1626,105563720712225),(1627,105563317993505),(1633,1053968769527701568),(1636,563017031415767069),(1637,1053968767246000158),(1649,4464630027627574779929),(1650,14429708442),(1651,129208120205454),(1653,4169256924873861881881),(1656,1116998271307816990),(1658,981890277923102751),(1660,981890282486972449),(1663,8043492048106313932870),(1668,10671570977),(1669,4169428061659701960721),(1675,8633859946850014077069),(1684,981863891858628639),(1685,1080990361922691111),(1687,1080949679992610849),(1691,1040451924875935949),(1696,14832771104),(1704,14026506272),(1708,9150666050924948160542),(1712,62128581246993),(1715,15503581354),(1717,114362498146449),(1718,8633923006042299809964),(1726,119857371635742),(1729,8855419042361449373723),(1730,1080983221607956624),(1732,66526628208672),(1739,129207314751630),(1744,128657491943566),(1747,8080367507011749019670),(1751,5756032738067560767504),(1752,1062978719843836079),(1754,126456320450662),(1757,16174219318),(1758,247715023680618510),(1759,119857237065760),(1761,1058455326389821582),(1765,126452159619183),(1766,131956831387759),(1768,102264782938136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1caa124c5dd061d 0x27412481c300de 0x79a0e1c0db0062 0x92a0e1c1c300ba) (w 0x36c137c09d0872 0x2740e189870ee6 0xc2168c0db0062 0xb4439580db04de)) (q (w 0x2c94543802e84df 0xd4425838b0b1a 0x24420483bf072e 0x36c02e824b095a) (w 0x36e13785910866 0x214c34d85710675 0x9bc06d83690b22 0x164202ec05d0386))) (q (q (w 0x70c38e826f07fe 0x1e9a02ec5db00ba 0xc40dc805d0bba 0x70e37080db8e26) (w 0x30441f81950a09 0x1562137c05d006a 0x70c01f826f0666 0x36e01880db013a)) (q (w 0xd40e1c2490181 0x36e02e80db054e 0x1cac0e181b90e49 0x36e02e803101b6) (w 0x164422f85dd05d9 0xfba124c05d01b6 0x23d44b9826f856a 0xda4124839506fa)))) (q (q (q (w 0x36c0f380db0b22 0x27406f817a81b7 0x215c4af40df8c22 0x1dbc40687a282f7) (w 0x92429a80de8493 0x19fa06fc03102f6 0x360c3d188130896 0x172c48e898e8493)) (q (w 0x212c0288d84854f 0x1dca15ac5911282 0xb462b087750af2 0x2bec524845d1639) (w 0x28c3e782b50a2a 0x14d401782a70122 0x12c422f825d0492 0x37c2c88c530b3a))) (q (q (w 0x37e06d805d09a6 0xf9c3938ca30e59 0x37c124c72b0e3a 0x5ea06fc0db00ba) (w 0x360c30842a781b6 0xad6018802f0a6a 0xa9c15a82b90605 0x37c02e80db0062)) (q (w 0x111421e8660854f 0xa9c2c8836918a6 0x36e06f80db00ba 0x14d4153c625005d) (w 0x36c2098727088a 0x1762ee805d01be 0x29cc006897d04dd 0x36e44a83950d12))))) (q (q (q (q (w 0x162202ec5db00b9 0x12c47a40df912a 0xf9c0a4864f0832 0x1a22137c3d700e2) (w 0x17413785950096 0x1d7c04540df81be 0x37c02f85350ede 0x240188071013a)) (q (w 0x37e2ed802f00ba 0x1894137c39908bd 0xadc04542b581be 0x24018809d0ba6) (w 0x30b420642b780e2 0xe3410c819f0326 0x16540f5824500a2 0x2c6c28b419f826e))) (q (q (w 0x144522838d0a5e 0xe820f5c0090062 0x4640f5823d1362 0xc439482b701c6) (w 0x4640cf80710012 0x6bc60b41eb856e 0x4640f5882705ea 0x4640cf8826835f)) (q (w 0xadc0d784b10df2 0xc402f824904ba 0x37c02e80710012 0x37e2ed82b50e52) (w 0x7a0cfc1c50b29 0x177406f40c18182 0x6be2db803481bf 0x18e460941c58d16)))) (q (q (q (w 0x37c2ed868b0336 0x7ae31c88948337 0x165400f840b089d 0x66c2ed81c303d6) (w 0x1fac0cdc0df00ba 0x20d413c85c883d7 0x2b2c200852704ce 0x14d40a285950cfe)) (q (w 0x4dc0178661112a 0x67c06f805d0012 0x17602e819b03d6 0x111420583e30285) (w 0x1762ee805c81bf 0xef20cdc1af0c5a 0xddc1a7419f95da 0x17406880e30d16))) (q (q (w 0xa2447741af8336 0x1740d7868b020e 0x2a440518dd0835f 0x109c6da8be902d6) (w 0x5aa0f5c01d00ba 0xc400e823d8372 0x66c42380d103d6 0x6bc4df81af0b66)) (q (w 0x24426b843083d7 0x1b8c124c3b10b96 0x12c46da8be9074a 0x23bc00e805d0ad6) (w 0x7043894279908e 0x9e438282898756 0x742dc85ad03d6 0x6be0cd81af0b66)))))) (q (q (q (q (q (w 0x1df20f5c4110585 0x82a13cc1af00ba 0x34408e81e3115e 0xc5c11e8030856b) (w 0x8f62d980d1003a 0xad411e8ac718b5 0x16e42d982c70592 0x27cc0c58684847b)) (q (w 0x253c07883b1044e 0x4640f183b10c4e 0x27401880910126 0x10c0f58c86856b) (w 0x25fc2e680f9007e 0x24404e8031056a 0x8f42d685b90b66 0x6bc01787b904f2))) (q (q (w 0x8f4371805d0336 0x6bc3dc802f0336 0x30a20d7c27900ba 0x16cc00e81af0512) (w 0x107a0d7c19b04f2 0x23d41ac80f10bfa 0x23d2078c5591b2e 0x165412280511202)) (q (w 0x7ae0d7819b0d16 0x8f60cc82c51001 0x196c13cc04b0ab1 0x274068811b047a) (w 0x66c0a480710062 0x6bc00481eb005e 0xfc07841eb80ba 0x66c08c81eb1b7a)))) (q (q (q (w 0x1c40048031013a 0x2b8c6e640f1835e 0x10e40038073077e 0x14410c85db1962) (w 0x16543dc834f048a 0xc402e81370d16 0x1e07881af0012 0x1eb4028855918a1)) (q (w 0x1c2d6819b0232 0x36d2039c1af01a2 0x174039802f158e 0x1c40048031013a) (w 0x1ce00382c7035e 0x6bc00381190f59 0x365c2af814281e3 0x104411ec84703d7))) (q (q (w 0x4640788125007e 0x1c40048031013a 0x6bc00385b300e6 0x1fa003c5dd0336) (w 0x2ca039c29104da 0x10c4215835908a2 0x664039829280ff 0x1741934027804e)) (q (w 0x1ca2039c5dd000e 0x12c412440b388ce 0xc405988470ad6 0x1bf402e8723013a) (w 0xc2078c073000e 0x1cac39481b90166 0xccc18b40b3803a 0x2cc42381b90062))))) (q (q (q (q (w 0x1cc00e872b01e2 0x19ac03940b3800e 0x1c9c27880b281e3 0x74395805d0e46) (w 0x1cc609800700e6 0x1c9c1d8807e8167 0x1c8c059802f0332 0x274018809100ba)) (q (w 0x3c437e80930cde 0x1fe0398847000e 0x3c625d8c470e51 0xf2a092c6f1188d) (w 0x50c1ae818b007a 0x1b8c01386ea807b 0x1c8c01780f1004f 0x1bf4059807300fe))) (q (q (w 0x9a03fc05d000e 0x1cfc2b58031013a 0xbc03f84bd10a6 0x1bf402e87230166) (w 0x8f203fc073000e 0x5243278051148a 0x1cc00381190cd6 0x664092884680a3)) (q (w 0x13c42e58051005e 0x1cac02e87230e4e 0x1c03f86fd003a 0x17740398c1300e6) (w 0x16444b883e800f 0x23cc02a833480a3 0xc444b587a480bb 0x17460940738cca)))) (q (q (q (w 0x1fe00384fd108e 0x34dc1c783a70d45 0x20602880808167 0x1af2078c1b90d89) (w 0x1b04299853504ea 0x1a2c00385db0bba 0x174040411980fe 0x49603f868b0232)) (q (w 0x1204110875f16c1 0x13020a4c76f0f4a 0xe2c44e85151496 0xc44aa8a710436) (w 0x8845ba80130022 0x8402c80d10266 0x176c3dc834f107a 0x14d40a440218bba))) (q (q (w 0x1a2c010830f005e 0x176c08c812500fe 0x1a2c08c80810bba 0x1c4e9405980fe) (w 0x12a42ec885680ff 0x496003830c8233 0xba0a4c04d14e1 0x2f2416840238046)) (q (w 0x4ca0c5c25d0e52 0x11140cdc84f164a 0xbc13186bc835f 0x49429a8533067a) (w 0x49600386c100b2 0x8862a489b700e5 0x145c52883a91295 0xa11ec395188e))))))) (q (q (q (q (q (q (w 0x12ec2ed880f0442 0x58c0b48167047a 0x1aca122c059024a 0x276c32b424984f6) (w 0x276c3b742638cca 0x97413183c90f4a 0x2d042558c750dea 0x10cc2c887c084c7)) (q (w 0x2ae22680aa84db 0x58c0b4824504c5 0x1c22092c059024a 0x252c01742458a6a) (w 0x2254312881884c7 0x1cfc01a868b08be 0x1b946ac4125824a 0x1cac548872284f7))) (q (q (w 0x14ac4c642898cde 0xad6333869d0d4a 0x1b0436386a904f5 0x9ee003812500b2) (w 0xade2568a9d1861 0xadc1e4810d0d15 0x1f143f2410d856a 0x43433f86a10f4a)) (q (w 0x9ec0b3816902c6 0x314c110410d80b2 0x59c0b481630006 0x16408686e5088a) (w 0x1e5a086c007024a 0x88629982b5153a 0x1a843d287c5136d 0x14cc3f0822084f7)))) (q (q (q (w 0x1524124422184f6 0x8842228c53047a 0x7d40b3816902c6 0x49402c8007021a) (w 0xae4017410d8bb6 0x1fa400387ba824b 0x7141444163821a 0x58c0b3810d0fd2)) (q (w 0x3134345405980b2 0x16608687e900b2 0x1640e1810d0d91 0x1662ed810d006a) (w 0x12a42568b8b1681 0x58e1548684821b 0x59e3428ce30f55 0x1522034c09700d1))) (q (q (w 0x177402c416984da 0x70e0e6802e80b3 0xba0e2c1d1005d 0x68c017405780ae) (w 0x6760ce802e8347 0xba029c053005d 0x86401741cd842a 0x856121802e83a3)) (q (w 0x74a10cc247005d 0x86c01741d383ee 0x8860fb87b88437 0xba11fc23f005d) (w 0x83c017404d809a 0x8ee11d802e841f 0xba121c1f71129 0x1f24017424792aa))))) (q (q (q (q (w 0x9b648d802e8493 0xba13dca37005d 0xd5c0174289948a 0xad640e802e8553) (w 0xba15bc3f9005d 0x2bfc01742af855e 0xb163fd802e8573 0xba163c873005d)) (q (w 0x275c01742c9875e 0xbb65ba802e85a3 0x2dc2177c617005d 0x204401742f583ee) (w 0xc3e0fb8660861b 0x311a18bcb0f005d 0x7dc344431d83ee 0xc9623f802e8643))) (q (q (w 0x345a193c1f70c81 0x2174017433583ee 0xd5e314802e867b 0x35b21aec83d005d) (w 0x36c4017437783ee 0xdfe5ca802e86fb 0xba1c6cd67005d 0x129401742d785ae)) (q (w 0xe66307802e872f 0xba17ec2fd005d 0x153c01740b5816a 0xe76415802e8737) (w 0xba1d2c519005d 0x1ebc01743a79b86 0xebe309802e8753 0xba1e5c543005d)))) (q (q (q (w 0x140c01742ff85fe 0x5060a0802e87bf 0xba1f1c467005d 0x115401743f9995e) (w 0x2b60fb80ac87ff 0xba057c0af005d 0x84c01744018aae 0x1026564802e8427)) (q (w 0xb32091c1f70245 0x79401742cd83ee 0x8e611c802e83cb 0xba1a4c349005d) (w 0x7dc060426f84de 0x36e0fb80da8183 0x6420a4c149005d 0x144017419183ee))) (q (q (w 0x67e0cf802e80a3 0xba0fbc3cd005d 0x24018402f889e 0x102e2998792879b) (w 0x177400386bd0d82 0x211c0108bca881b 0x4c0a488f51902 0x14c0998a2d0022)) (q (w 0x862068059026e 0x84110805d0fd5 0x17742068059026e 0x4dc1a58bae8043) (w 0x16409b80508293 0x1a2a206c021081a 0xd42068539182a 0x1aec3f640218042)))))) (q (q (q (q (q (w 0xed4113440d863a 0x9ba206c40d072a 0xd43558569048a 0x143436386c10012) (w 0x9be36385dd0d82 0x143435585410e11 0x1b1c21c826f14b2 0x1c35786c10d8a)) (q (w 0x17740108059079a 0x20434540078bb6 0x16409b805d1826 0x9be3f5805d800e) (w 0x244002808b0bf5 0x14d4438876f0ebe 0xf34004826f0e06 0x177402c827500ba))) (q (q (w 0xd401085db000e 0x4dc040826e8043 0x84284800700b2 0x10ec211400780fe) (w 0x41c0d440218866 0x176072818480b3 0x1b1c17581290d6d 0x1c014837880ff)) (q (w 0x20420788cc8103 0x5d41ab4081800e 0x23341e984f50a76 0x1c643348373026e) (w 0x1af436280810d6e 0x1ac435786c705d6 0x102c00380290d82 0x20600380290d7a)))) (q (q (q (w 0x22e51780f5072d 0x28b40aa40e58cfe 0x56c1a5815481eb 0x1c2ef4129826e) (w 0x616003824082eb 0x3d609b815901e9 0xa9201ec5cd0079 0xe6c39984810552)) (q (w 0x1ce404081850a76 0x12b20c2c0070e86 0x64c1df8403050a 0x540ce82d1034e) (w 0x65415d87e704a6 0xd540e8801b145e 0x23ec196821d05c6 0x61414f8175000e))) (q (q (w 0x156200dc08100a6 0x1efa0d3c05301d6 0x24141ac86330972 0x89417283bb0bd6) (w 0xcb41e9804f043e 0x66429d866511f6 0x1b7c3c587970f7a 0x1c8a027c29f0e5a)) (q (w 0x6c02785750b6a 0x6140ba80810a12 0x69c43d86f28037 0x253403e86a2809f) (w 0x7041ca80a5059a 0x6c3358847009e 0x6e0c281750102 0x15640cf81bd18fd))))) (q (q (q (q (w 0x4dc1ce404f872a 0x1f42d685b480fb 0x1c38b87390e86 0x55203ec01b0102) (w 0x6c03e815b0c62 0x4dc1a5401b8102 0x55614c87aa80fb 0x13c3b980d90049)) (q (w 0x30cc1a581650cc6 0x14240298a2f0d4a 0x55446f87ab05d6 0x1cac0b580810252) (w 0x16d4003801b0e82 0x6e00d816b0f2a 0x6c00e800706e1 0x2063ea801a804b))) (q (q (w 0x36635e85330d81 0x2020b5c01d0859 0x13bc3994175994a 0x1bac4c386e3007e) (w 0x24f414c8796830b 0x20dc3d241a7800e 0x24f40ba81a70a66 0x69e04080d9000e)) (q (w 0xbac15684810579 0x1046e58007127a 0x24f406c81a709aa 0x6c00e80070102) (w 0x190a020c1750976 0xb543cb40c98192 0xa7407241a78a66 0xd3c0d387a50532)))) (q (q (q (w 0x104040893d047a 0x6c00e800702ea 0x5ac00d40418976 0x1b0431586c681cb) (w 0x74216804082d7 0x16c467c40418036 0x70600485690353 0x70449e814b01b1)) (q (w 0x70602084bb000e 0x4dc003834b0209 0x4a4003839c820b 0x10b402081370382) (w 0x188a020c01b003a 0xc2094c0310666 0x15c1f1855914c6 0xd3a0e0c04103ea))) (q (q (w 0x373417581c103ba 0x5d4012808103ea 0x7ec3b740258082 0x39401240418c56) (w 0x3960af834a804b 0x1b0a027c053009d 0xd3c0d382a90116 0x24f46e682eb009e)) (q (w 0x740038081194a 0x1efa012c0250036 0x13e39c8731190a 0x6c00e842d0049) (w 0x207c026899e804b 0x22e09b834b196e 0x24f40a580f501b1 0x9601280070102)))))))) (q (q (q (q (q (q (q (w 0x3da040c36b031d 0xefc5ad40f5994e 0x28bc2cf86a681ef 0x58e3ba83e102c6) (w 0x5d63488a2f10dd 0x12040ba82eb01e9 0x1cb207ac3e113b6 0x645a5416382c6)) (q (w 0x6c2ec8024831f 0x960b2834a8037 0xb3a0d3c39b0d61 0x9d400d41c1872a) (w 0x1fe03f86c483bb 0x426362863b0211 0x6c07d86b10d5e 0x42435841f5800e))) (q (q (w 0xf3421c88448213 0x1abc362863b0212 0x426003801b01f6 0x1a3a0fdc0e51035) (w 0x7ec33583550dda 0x1c395872d0af2 0x1d0c05d803083f7 0x3945f140bb8046)) (q (w 0x1d0a05dc7410176 0x1d0405d86910fe2 0x4240fd80070036 0xa6407281668177) (w 0xf740118031053e 0x4240fd80070036 0x39446f40238176 0xc642f9415582aa)))) (q (q (q (w 0xf1c2fa826305a2 0x198c25583bf0786 0x30cc14c88df004a 0x8c3c381550f56) (w 0x14240fd80bb07ae 0x77429f801b09a6 0xc2c65b40238212 0x6c003802300fa)) (q (w 0xa82011c10903ba 0x1c9a03ec6c10d02 0x8c395871711f2 0x20a439e40bb800e) (w 0x2ec00380230213 0xcc432a8bca82ab 0x59e011829f0b66 0x1e8a0aac1550176))) (q (q (w 0x16cc01181550542 0x197c1eb40bb8176 0x3ec011807d0e2e 0x2ec09b80070036) (w 0x2ee150872680fb 0xe541db41558046 0x271a0fdc0eb03bb 0x14d43d282eb03be)) (q (w 0xa7c335815507ae 0x1e8a03ec07d0046 0x8c03e872b1052 0x55632c885480fb) (w 0xe5407581210881 0x2f843f887330d22 0x10a40aa80310e86 0x1ac43a0871700fa))))) (q (q (q (q (w 0x486003801b01f6 0x55600384610e55 0x23520efc3d31ad5 0x87e2c886590866) (w 0x190a11ec0550641 0x62a120c61513f6 0xa6414b8241096a 0x1eac10f8031047a)) (q (w 0x7d40b386dd0f0e 0x6c269850902aa 0x8e011812100fa 0x1c40182f10221) (w 0x48617886b08223 0xbc4466840f00fd 0x1f408883d70242 0x1c00d80fb0046))) (q (q (w 0x62428385828047 0x149c1f68267069a 0x1a54222831d0bf6 0x111404d810a80fb) (w 0x6c011807d00ff 0x37c27c89c280fb 0x10843e6409b888a 0x1a54203803081bf)) (q (w 0x2fda085c09b000e 0x111434a8031150a 0x1f408580230036 0x172085c01b0046) (w 0xa5c1658bbf037e 0x94c02ec2990536 0x1eac17580df09d2 0x1cac3a086dd0f0e)))) (q (q (q (w 0x26c423810b0ee6 0x1b9403f844500fa 0x6c011800701f6 0x37e178868a80ff) (w 0x13a42fd883511ed 0x37c372410b888a 0x211c03f800701f6 0x6c011807d0136)) (q (w 0x1f600e80ba8047 0x1fe1ca81d30a35 0x1fc04dc1c10035 0x8c2ec852f00ff) (w 0xe8c44d8d368177 0x176405d801b00fe 0x1204570407f8046 0x8c00e872d0e3a))) (q (q (w 0x1dd46288a4a8177 0x1c5ea89f90d8e 0x2ec12e8023003a 0x3d439940fb8062) (w 0x6f407d816313f2 0x8c00e8007109a 0x1fc01880bb04ba 0x3ee37c877481eb)) (q (w 0x1d9c35b87550565 0xc428487ff0223 0x9740188bd501f6 0x3d428a83ff0962) (w 0x6c011801d000e 0x1fc018838b0176 0x292c07189f481eb 0x9ea071ccf907c2)))))) (q (q (q (q (q (w 0x38c02981330026 0xe2c05d80f5026e 0x1fc011801d000e 0x200a05dc0310036) (w 0x2ec16740e3820a 0x2ee00d80230c12 0x212a07ac00714c1 0x3ee00d8591105a)) (q (w 0x41642f81110ee9 0x3d407d803117aa 0x8c00e8509000e 0x2ec14486f50722) (w 0xd545ce40f580fe 0x2d7405a8a2f01a2 0xac40d9845b0b4a 0x137c27181d104a2))) (q (q (w 0x1c5aa8517037a 0x98c1238289003a 0xd4402984db0156 0x8c37a80f50722) (w 0x6c05d828900fe 0x32dc5178bf28157 0xa2405588cd016b 0x612055c0bb000e)) (q (w 0x6c00386b100d6 0x1f4011406b8046 0xbac12e805c80fb 0x1dfc39e87a50ede) (w 0x1f434585350db2 0x176011801d000e 0x1c0d48535036d 0x1c9c21a871c8177)))) (q (q (q (w 0x44617883d681eb 0x1c02e80bb01ea 0x176403f80ab00bb 0xe4407d407f8046) (w 0x2ae011801b0c12 0xc45ea89db02e9 0x1d0c399825d0156 0x2ee04d80070e2e)) (q (w 0xcf4304802b0d5d 0x1c7437a823b0512 0x70c011801b09a6 0xc207ac09b00fe) (w 0x109453040fb820a 0x142405d807f01f6 0x7404d80ab01ea 0xcf207dc0070046))) (q (q (w 0xc407d8163163e 0x26c05d80f50156 0x42204dc07f0386 0x36c1eb40ab800e) (w 0x6c04d805d00fa 0x2ec11e816a8177 0x26c02e807d0156 0x22a04dc0230bb2)) (q (w 0x22e0038803047a 0x1c466840d0bad 0x22c12e801d01be 0x6c04d80230382) (w 0x1c071408b800e 0x8e407e82168157 0x2ac08881c3119a 0x1fe04d807f000e))))) (q (q (q (q (w 0x8c03f85d900b9 0x6c092805d8116 0x1c38b872708ae 0x1aa03fc023003a) (w 0x6c02e844509aa 0x22e15087a480d7 0x1fc092806b0082 0x8c222801d09aa)) (q (w 0x6c02e85090d56 0x42c0af86a08083 0xfb44ea825313b6 0x1b0c2fd8527000a) (w 0x1a2c29a87a50ede 0x1354092869500fa 0x6c0118445003a 0xbd200ec04100ba))) (q (q (w 0xfb40c683510a5e 0x4942fd852704ce 0x74004844509aa 0x8c2ec805d0036) (w 0x6c5d4862c8037 0x6c22f82a6803b 0x14c439d401d803a 0x123c06440238e7a)) (q (w 0x307c51781b68083 0x8c00f85311a5e 0x176121868a8047 0x7600d8ba9003a) (w 0x1822035c01b060d 0x164203ec3690df6 0x121c268407f890e 0x26e304859106a2)))) (q (q (q (w 0x2ae04882610161 0x102205dc01b0c59 0xcb41748c7701d6 0x7c49182350cba) (w 0x16dc40a8c0f053e 0x2ec5a48c0d189a 0x1c014806b0036 0x32622885908177)) (q (w 0x2152011c0230d15 0x36e3a081a70852 0x304c02e82750175 0x2ac09940bb8036) (w 0x2ae09b801b00a6 0x37e003801b093d 0x124422983e9143d 0xbe01780e38936))) (q (q (w 0x3ae00d8c130c59 0x6c60983650d15 0x3ee00d86c881eb 0x32405fc0bf0cf9) (w 0xc2c983f6820b 0x14f4017849b07d2 0x954321410981fa 0x3ec29880070212)) (q (w 0x2ec06f80eb01ea 0x42600d801d00d6 0x14c400d80070689 0x42c08480be8217) (w 0x3ec29881050062 0x2ec06f80eb01ea 0x10205fc01b00d6 0x9545af404185d6))))))) (q (q (q (q (q (q (w 0x28bc33e805102c2 0x2fc3558041038e 0x1ac00e80070a62 0x3d407580df1826) (w 0x178a020c01b01f6 0x68c450802f071e 0xd9c02b81c7059e 0xc418180c90062)) (q (w 0x3ac05d801d0192 0x7600d80fb00d6 0x37c00e86f70cfd 0x2c200ec04101ea) (w 0x7436080530346 0x76075801b0082 0x6c00e82430d91 0x1b1c30f86fa803b))) (q (q (w 0x26c30483690d0a 0x38c29e402f8192 0x304c00380228083 0x2c200ec01d0036) (w 0x8743a5402380a6 0x1ae0ff833080a3 0x2ee3a089c10b5d 0x330c64a8575066d)) (q (w 0x2fe00d8c97000e 0x2fa06fc22f0c85 0x2fe00e80fb0bb2 0x1c0c2f880250cf5) (w 0x304661853702b6 0x1c05f801f01f6 0x942b3401f8036 0x1c055829f11be)))) (q (q (q (w 0x1c0c01286708157 0x233205fc6b102b2 0x2ac06080e383ee 0x7a055c0c1017e) (w 0x2fe003802901b6 0xaa401880890161 0x290c3478a2f0cde 0x1cac35783e700a6)) (q (w 0xa400f801b0e5a 0xf7200fc0bf000e 0x8a044c00701ca 0x22434284af032a) (w 0x1eac36382a90062 0x2fc00380290036 0x1c01483808047 0x22605f801f0046))) (q (q (w 0x17aa058c3c31539 0x2c4521876101be 0x21b45bd87870dba 0xa6414f82970536) (w 0xc41188a2f004a 0x2fc00f80230552 0x17ba00fc089000e 0x3ec00d801f0a72)) (q (w 0x7400d80ab000e 0x1764003802901f6 0x12042a3401b803a 0x1bf438787150e0a) (w 0x7600d80070dfe 0x1c014801b0d59 0x26b200fc01b135a 0x6c02c40238036))))) (q (q (q (q (w 0x193412481ea804b 0x9400e84f3072a 0x1c3c37e80070dfe 0xe2400d87150d5a) (w 0x4aa00ec01b0e2a 0x1ab438a801d01fa 0x1c37f86fd0e1e 0x60a00ec0230036)) (q (w 0xac38240258382 0x134c35680250b22 0x8c00d801d02e6 0x4941c487148047) (w 0x1c400d801d0046 0x1b4356401d8036 0x26b400d801d000e 0x9f4065401d8036))) (q (q (w 0x962da86bc8047 0x1cec014c7650e85 0x1bf431587148057 0x1c37f870f00e2) (w 0x7a003c01d0036 0x12a2003c0070bb2 0x12ac1e283c104e6 0xd4a00dc5210902)) (q (w 0x207a00ec055014a 0x1a00fcbf31332 0x6740e640598582 0xe5402b819e80db) (w 0xbf2044c007038a 0x1a055c90f027e 0x2ac00340b1957a 0x2fe38880068157)))) (q (q (q (w 0x1a065c265000d 0x71400340db839e 0x396076800681bf 0x1a075c0ef000d) (w 0x3a400340ed85b2 0x3be182800681d3 0x1a07ac2db000d 0xb7400340fb85be)) (q (w 0x4261708006820b 0x1a085c0590391 0xb4c0034085810a 0x4860f980068223) (w 0x1a092c56d000d 0x2dc003412b858a 0x55640b8006816f 0x1a0adc5a1000d))) (q (q (w 0xc5c003416385de 0x5ae62f800682cf 0x1a0bacc41000d 0x28940034183864a) (w 0x1ee03d8006830b 0x1a0c4c327000d 0x1b6c003418b971e 0x6a64728006834f)) (q (w 0x1a0d9cbbd000d 0x76400341bf90fe 0x70e1bb80068383 0x1a0e2c37d000d) (w 0x54c00341c786fe 0x72616b800682a7 0x1a0e7c529000d 0x1e0c00341d1874e)))))) (q (q (q (q (q (w 0x7663c2800683a7 0x1a0f5c3af000d 0x34c00341f38796 0x7d61ef800681a7) (w 0x1a0a0c141000d 0x20cc00341ff94f6 0x87e1fc8006842f 0x1a096c12d000d)) (q (w 0x83400340af815e 0x8be4348006841b 0x5720eac1d5000d 0x30c003415d80b2) (w 0x4d609a80068187 0x1a118c597000d 0x164013400781e6 0x1661368192804f))) (q (q (w 0xfc0ff80b7816e 0x3ce30884a101a2 0x18b211ac08909f5 0xadc1cc42398112) (w 0x39407781d30306 0x64c11f83988477 0x1a320e9c08503a6 0x8f638987150fc6)) (q (w 0x8fe2d4829f0e85 0x4f407681d30bbd 0x90611a80890472 0x28140028b630955) (w 0xe3c0a18361002e 0x1a2c09e80ed07e6 0x15c1cc819d036a 0x90409282330326)))) (q (q (q (w 0x8d404484bd0fd2 0x3cc018419d810a 0xeec0b383d906f6 0x15c00a80590df6) (w 0x49c5668c1d061a 0x67411a80890472 0x8ec0558002802b 0x5411c8c1d02a2)) (q (w 0x1a2a00ac089046a 0xcda044c0df027a 0x22419c8cc30de6 0xb8c06f80150bba) (w 0x35042394089820a 0x2ae1b583e50776 0x3322079c2150731 0x325464c8cc30af2))) (q (q (w 0x542ee868b066e 0x4f4044810581ca 0x21dc0a1408981be 0x49e02b84210636) (w 0x64c1f483b307f9 0x12f404480f3024e 0x22606f8015043e 0xfcc1c780ab0285)) (q (w 0x49e470879c8157 0x4020b3c0df0b11 0x332c19c8337053e 0x2ec055803102ce) (w 0x37c18d85dd04a6 0x5404480ed00ae 0x2ac07981828157 0x5404480ed0222))))) (q (q (q (q (w 0x7142a682b88113 0x2ae04480150976 0xc405dc32f16ad 0x72410e821902c6) (w 0x3d408482e301a2 0x32c1d282b881e7 0x22400a80ab01e6 0x1cfc08280be8157)) (q (w 0x2ea079c0ab0112 0x344018821d0432 0x42411482e30392 0x64a05dc4bd01ea) (w 0x2ec06583a500da 0x87c04480ab01e6 0x31c466406d802a 0x177407140898bba))) (q (q (w 0x52036c01500da 0xbfa00ac06d0bb2 0x18b2036c0570c96 0x5406f80ab90a6) (w 0x7fc02b80b68177 0xb9a063c0bb016f 0xa7c0a940a38146 0x30c118803081c7)) (q (w 0x3ce34580d9020e 0x3d618680570c95 0x35f2079c0f30c59 0x34442981f30fe6) (w 0x5406380f30bbe 0x14cc27884d8818f 0x4ac2f881b7032a 0x7ac258805703e6)))) (q (q (q (w 0x3cc00a80f481e7 0x2ee05d8141018e 0x9fa061c0c30061 0x26441a440c78866) (w 0x67c01887550716 0x24407c803f05ce 0x1a2a079c0df0dc6 0x36606880f301b2)) (q (w 0x3ce01880d113d9 0xc407985ab0691 0x7d406c8d7d05ce 0x2ac00a80df016e) (w 0x63c02c40d9802a 0x109406f80fd0512 0x176c65a85d7119a 0x16606c81370176))) (q (q (w 0x2be05785db0d61 0x4c09c80c70c5d 0x21ac036801906b2 0x16465a88cd01fa) (w 0xf3403880af0bb6 0x2ec00a80d9026e 0x1774071873280b3 0x7d417340af8e0a)) (q (w 0xa92061c0c30177 0x30c38a84810176 0x50400a8059015e 0x8640e340af81be) (w 0x33c40f286b08177 0x2bc35686c70176 0x176402c80df0282 0x37c02c808900b2))))))))) (q (q (q (q (q (q (q (q (w 0x19f429b81688113 0x2ee14f8116815f 0x2ec036820f1b41 0x330c14f88070ba2) (w 0xcdc64a85dd0af2 0x54044821080db 0x174405180ae8177 0x28e19b8439088e)) (q (w 0x32540518a2b1935 0x5604480150176 0x22626484c70b85 0x133402c85d90029) (w 0x2fa00ac05903ee 0x1e5202cc0eb01be 0x2fc0de8d89024e 0x141c5847308f6))) (q (q (w 0xc402982c707e6 0x54154805901d6 0x28e09b835c80b3 0x16600a80eb00b2) (w 0x12ec06f8bc70679 0x13ec0368210815f 0x5402c80af135a 0x14c51f82b480db)) (q (w 0x1b4057c0af026e 0x14202cc01500b2 0x74c1cd82c9072e 0x16407580b7058e) (w 0x5407580a3002a 0x144154882280a3 0x37c0fa88f30282 0x14c0e882d1077e)))) (q (q (q (w 0x16ac3d5406d802a 0x3b429340b78ee6 0xaa400982c7097a 0x14403683a9056a) (w 0xbb2028c01500b2 0x14239847b1aa2 0x16600a80eb058e 0xb1c0ea80130569)) (q (w 0x1b602c801500a6 0x74416883bf1b7d 0x98a061c0530177 0xefc3b5876d13e2) (w 0xea40de84ab0b62 0x32542428c98818f 0xaa401880c71936 0xea40768b410a4e))) (q (q (w 0x16415480c3097a 0x5403680e901a2 0x30c05d88528187 0x1b4074805900a6) (w 0x3ac1ae4053802a 0x1660298137002a 0x1b600a80a300a5 0xd2c0088213187d)) (q (w 0x49429380ed055e 0x13409981f5097a 0x2bc09b82a90292 0x3a4028805300b2) (w 0x2312008c01500da 0x10bc42b4015847e 0x1360188cff00ca 0x42028c2750021))))) (q (q (q (q (w 0x14e06f845f054e 0x4201bc065006d 0x42028c0510802 0x1ae43454059871a) (w 0x2d04574406d8d8e 0x69a01bc729006e 0x176c12882b103da 0x73407e800f017a)) (q (w 0x14402981a30436 0xdb405e400f8022 0x4402880850326 0x19c158405380b2) (w 0xbfc4508005002e 0x176c0d1836d00ae 0x144029815b0022 0x3e02885d9001e))) (q (q (w 0x88425d84d500bd 0x46007879b001e 0x199200bc42d001d 0x1c5436387971a16) (w 0x95c14b828c80a3 0x15e184800e80a7 0x4202cc5b50e15 0xa7c03540678bba)) (q (w 0x15642b787d080d7 0x179417c85c6810b 0x14c07085e10902 0x2143b580f90dd6) (w 0x2aac03584a10062 0x1ddc3cb85790976 0x14e007853b0daa 0x26f432d83410061)))) (q (q (q (w 0x69402982030086 0x1e5439c8bb7053e 0x73c007868b0a76 0x9403380110976) (w 0xc240078059001e 0xf4c2594067801e 0x15641dd806b877e 0x16d40074085807e)) (q (w 0x442ec80668147 0x76c39a823680cf 0x119440083290356 0xeec1ac804c815f) (w 0x2bc01f83d30ab2 0x14fc2ee88cd00b6 0x95c0bf82910012 0x6641e6809d0526))) (q (q (w 0x17c205dc071001e 0x19c00880a30bba 0x233402d80ae80cf 0x31ba02dc53f0bba) (w 0xfec051c0470942 0x19a057c73f0e52 0x2bc36340bd900a 0x2f603385a7017a)) (q (w 0x1774061c5a70299 0x460088067017a 0x5a033c5dd002d 0x20c08540bd8bb2) (w 0x23ec3ca402d805a 0x20e0338739017a 0x894345820100a5 0x1af400b800f0106)))))) (q (q (q (q (q (w 0x2f43ca80670e72 0x19e04c825e80a7 0x16400785b500a5 0x19c3744053801e) (w 0x14c184405983fa 0x1b1c0578053801e 0x169c38a80530b4e 0x292c67a405380a6)) (q (w 0x46c28e838b0ab2 0x1ff423281bd007e 0xf3425d800f0be2 0x1774038800f004a) (w 0x14c2ee80c300a6 0xaaa033c00f0f66 0x16c02c860d1502 0xa4c19481ab02fe))) (q (q (w 0x66405d858f137a 0x9ac007809d0be2 0x14c2ee8071079a 0x177406180250022) (w 0x1ecc0338053001e 0x15a43944011801e 0x14c00484bb085a 0x8842c4800f0022)) (q (w 0x2642029c00f0022 0xe1c1dc876b0716 0xfc021865b07a6 0x34400787970626) (w 0x9400785b500a6 0x10440404059801e 0x10b202dc6510ce2 0x1b1a02cc00f00b2)))) (q (q (q (w 0x169c0238c6f1442 0x16602980d100b2 0x1eca033c1b90e25 0x1b3a02cc00f00b2) (w 0x314a040c17d075a 0x1254371408380fa 0x20e5928082815f 0x3a05dc05d001d)) (q (w 0x80c14840bd8542 0x1c3a061c8df0d16 0x76c01640c78542 0x339a016c2090416) (w 0x1ca439f80a3007e 0x28c045800e8147 0x1594145802c8117 0x20c4c784b107b6))) (q (q (w 0x27407c80810062 0x3c37580910132 0x3245c2867e805b 0x1cf426586e10e7a) (w 0x3c284802d0a6a 0x20c370402d8146 0xb6016808188be 0x1f401d80c30205)) (q (w 0xee01f8059001e 0x26602c80a30d15 0x188424083d516c1 0x3c02280dd0002) (w 0x1dbc1f0809d0db2 0xc404e8ce70dc6 0x14d439e84cb00fa 0x28c269800f0132))))) (q (q (q (q (w 0x164016803f0116 0x164051800f00ba 0x94c0df810c8003 0x12c421983db0aca) (w 0x3440418591131e 0x24404e80f90062 0xb604080a30dd6 0x2062c884330495)) (q (w 0x20ec1ad81810501 0x1340328375082a 0x156404080310446 0x134c05780d1023a) (w 0xb4022803f0146 0x16400085db001e 0x3c02c80a300ba 0xc40dc8ca08003))) (q (q (w 0xb639480470bb2 0x274018865907e1 0x16400086eb0122 0xf843848774808b) (w 0xec1ac8031083e 0x34408e80850ab2 0x164000802d015e 0x3c0228043007e)) (q (w 0x16423c803a808f 0x339c02c403b807e 0x2fb43d5404d807e 0x2f843a0405d8e86) (w 0x2fb43b940658e66 0xee41c584628103 0x1ae021803f00d6 0xf8403588fb0c09)))) (q (q (q (w 0x13402e80650102 0x80401d80310bb2 0xb40078045008e 0x964331402d8002) (w 0x42ee802c8077 0x274188824a805b 0x23145ef40458062 0x14e4100873b008f)) (q (w 0xc404e86eb0b12 0x3c22f85d90656 0x177402c802d0002 0x1ae405e40018002) (w 0x1b0400080590d8e 0x3c435a402d8002 0x402c86590bb2 0x33c42cc404d805a))) (q (q (w 0x177421988bf0d8a 0x402c85910bb2 0x1764362405d805a 0x1ad401686c717c2) (w 0x402686b700ba 0x3c00086c70f6a 0x1c542d380c68003 0x19a016c001001e)) (q (w 0x5cc2c880310bb2 0x1c145f08dba809b 0x16440188715009a 0x1d1c386404d82e6) (w 0x164000802d009a 0x169c3634001801e 0x1360328742805b 0x16607283b50881))))))) (q (q (q (q (q (q (w 0x89c0a1841702a9 0x32d42eb88cd026e 0x17425b85de80bb 0x1641ca838f08be) (w 0x14c00085d7119a 0x16600085d701ca 0x3c2e7824515a5 0x240ee405d8002)) (q (w 0x2282032c0e50002 0x13940c3800d0a16 0x19422f808f1506 0x3bc10b822706be) (w 0x3c02e80e50162 0x1642ed8001026e 0x14c07284ce80b3 0x29e2029c00100b2))) (q (q (w 0x1666de8469007e 0x6da02ec04b03ad 0x1ca4000800f0542 0x10d42e7406580a6) (w 0x14c02f406b904e 0xcfc04382068103 0x19fc55186931856 0x30409a81590e06)) (q (w 0x1ac07780810a6a 0x4dc00780650bb6 0x162032c0530002 0x10b202cc41f06b2) (w 0x14c394800f00ca 0x196000832300a7 0x1ca467a83e100b1 0x4404e80d101ca)))) (q (q (q (w 0x1942eb83cd00e2 0x14c2ee80530002 0x1ac2016c02d0023 0x44000802d0ef2) (w 0xc8c0004053801e 0x44007802500a6 0x9143634001805a 0x400780111892)) (q (w 0xdbc05280388003 0x634047401181d6 0x960c480bf04d2 0x2fa016c0eb00bd) (w 0xef4276845f0a2a 0xe61b6893900aa 0x3fc33340538002 0xc5414e86850cfe))) (q (q (w 0x142ad842c80b3 0x400780531586 0x17e05283f080a7 0x196000802d00a5) (w 0x1dbc5a080f70f99 0x88401c80eb01d2 0x400780650a6a 0x4dc51180008073)) (q (w 0x7e074801e80cb 0xe601c800100a6 0x4dc000801f1445 0x232c0538030803f) (w 0x2b0c6728559013e 0x3c012800100aa 0xb6000802d00a7 0x3394018809f0c05))))) (q (q (q (q (w 0x7ec56188cb077e 0x4c0ef8179004a 0x2b0c6728131013e 0x3c01c800100aa) (w 0x4401b8030804b 0x3a407580d10bb2 0x460008039004a 0xde00080eb00bd)) (q (w 0x120c01b8ae90eb5 0x344008876b0d3a 0x14ec01280e901d6 0x401685cb001e) (w 0x1e0401a4011803e 0x9600e8000803f 0x4ec5a085db1071 0x9402980eb01d2))) (q (q (w 0x194008c0110002 0x1a5c0a78676804b 0xf4c61e85350b62 0x4dc47988cb175e) (w 0x4401280eb01d2 0x4dc516800f0002 0x1992000c0110002 0x463de832d1b5e)) (q (w 0x9a012cbd70d15 0x51c345402d8126 0xe63b286c6806f 0x109a029c0010d29) (w 0x342202fc0eb014a 0x3a032c81f01d2 0x64a014c73b0052 0xe4c06d81430342)))) (q (q (q (w 0x8140908125097e 0x5da035c001088a 0x1c6387867f1a56 0x1a2a040c0eb1b4d) (w 0x1a40a34083959a 0x286c5eb4069926e 0x9dc091408597fa 0x4dc0d9408b8542)) (q (w 0x1bfc01687388133 0x1cca016c6b10ce2 0x19c437f8095083a 0x28e018800f0d62) (w 0x19c437f809303c1 0x164421983690d62 0x4016800e814b 0x29e00081e6805b))) (q (q (w 0x19b43878cb30e25 0x2e1459f40af801e 0x430480b3005e 0x1644219807d007e) (w 0x430480b312be 0x1ab2017c5910866 0x17dc01786691436 0x3c03e8007007e)) (q (w 0x111426a402f8002 0x19c4010806080fb 0x2ce37780310d62 0x861218021006d) (w 0x90c50d8bf517e1 0x8403040bf801e 0x3c000807d0062 0x30e58b866880c3)))))) (q (q (q (q (q (w 0xbc37780b300c2 0xa8433f4061801e 0x3c05f81470167 0x2fc450d8bfc817f) (w 0x2f5c05940c7801e 0x1c12059c00f018e 0x1dba04ac66d012a 0x1dfc36c8c7300ee)) (q (w 0x25405985350cfe 0xc400786e50146 0xbe000802f00c2 0x18401782430421) (w 0x1a2a017c5d9001e 0x13c37f4061815a 0x162027c001001e 0x25a202cc00f0382))) (q (q (w 0xfc3d8888d170a 0x88402c8d9707a2 0x19b202cca73001e 0xc4539805911a2) (w 0x41ca8653009e 0x3c11084d50962 0x12c402780c3005e 0xbc007822109aa)) (q (w 0x1c343b28714809f 0x13c01680bf00b3 0x13e2ec802f001e 0x19ea03bc02f0059) (w 0x40078ceb004e 0x1c542d582a0812b 0x3c04a80a38e0a 0x7c406a82c2812b)))) (q (q (q (w 0x3c01f89770822 0x24c01240bf8002 0x1c1c05f81ee8187 0x25400780c30d96) (w 0x1dc0008007009e 0x2fe007802f0442 0x1c05f8d7d0541 0x2fe007804f0002)) (q (w 0x2543348b5f0d59 0x3c37780710456 0x25650d800e80e3 0x1dc03880bf0155) (w 0xbe2ec804f005e 0x13e00083470dfd 0x1a2c29c810f0e75 0x3c0528031009e))) (q (q (w 0x24c017874117c6 0x1ac433880010dfe 0x1c63988558809f 0x339a016c04f0059) (w 0x13e0008445164a 0x3c5f88347126d 0x1bbc02780830002 0xb40178be3014e)) (q (w 0x434a821080ef 0x2ae05980ae814b 0x6b406581b10325 0x2be1b6852709c2) (w 0x111405580b3839e 0x1dc05282110002 0x65a03bc02d005e 0xda433e870d0322))))) (q (q (q (q (w 0x3c29c80010d2a 0x19f4127870c814b 0x13c05940ab8a72 0x29437780ab088a) (w 0x1dc2e585350996 0x4016802f001e 0x13c01c86aa809f 0x19e201cc001001e)) (q (w 0x9c608404f8002 0x296000800f00ef 0x13d438a40ab8d16 0x2ac05fc7050167) (w 0x1fb2063c039009e 0x34604883b10686 0x3444bf80c30165 0x31e000802f018e))) (q (q (w 0x31c25e816f0421 0x31e000802f0072 0x19e018812900cd 0x3c000807717e1) (w 0x1bbc01c8067017e 0x19e016802f018e 0x20c00781cb17e1 0x2f8c063803100ce)) (q (w 0x93a033c02f005a 0x14ec385867b0126 0xe4016800f00ce 0x4030800e805b) (w 0x1843c48d7c80c3 0x66414880910dde 0xe401686ad0d7a 0x4007802f17c6)))) (q (q (q (w 0x20442a402d996a 0xbe338843b176a 0xa8201ccc7310a1 0x1f401c809517ae) (w 0x19e00085d9001e 0x25c50d80810071 0x19c0108037001e 0x26c01885d9005e)) (q (w 0x8601689ad001e 0x8341cf816107b1 0x290c3e6819b0d42 0x1cf463987a5096e) (w 0x8429a8243061e 0xb4007809b0bb2 0x7401640218002 0x2ed41b68750805f))) (q (q (w 0x26b422286950062 0x1d043388001005a 0xdc2c3873a806f 0x142a01bc0210e86) (w 0x13840d685510362 0xe600087cd06da 0x13aa033c2a1000d 0xdb449c8bf50aa2)) (q (w 0x51c0758a1b0f9a 0xe401b800f10a6 0x1a2c0168021135a 0x16fc0ab865c806f) (w 0x5a4521869f01d2 0x14e439d867d0f3e 0x26b40108039006e 0x86016800f09a6)))))))) (q (q (q (q (q (q (w 0xde00080eb00e1 0xdc39985ab0859 0x156201bc00f0e86 0x3a038c0eb00aa) (w 0xb403889ad010a 0x8400782210d16 0x8401685d9006e 0x2fd2014c0290103)) (q (w 0x20e56681471436 0x21614e89690525 0x1c5438688b30e1d 0x11ec041808b010a) (w 0x141f581a90aee 0x2b0c12980310122 0x3c075818919ca 0xa400085d9097a))) (q (q (w 0xa601680210102 0xa402bc85300ad 0x3392014c0810042 0xc2040c85301d6) (w 0x1d04368801d803a 0x19c439c800f0dfe 0x2160108029005a 0x30445eb86d1016d)) (q (w 0xbc01880710117 0x84014802d001e 0x3c2da8794812b 0x1e5c51c876a8137) (w 0x1c4018800f0da2 0x25404d802d005e 0x19ea014c0210052 0x3c04a80290b6a)))) (q (q (q (w 0xa601689ad0042 0x77c5b9822702f1 0x1400980830352 0x3ac02a8ac30262) (w 0x214016800f10a6 0xa4184402f8052 0x1940078021005e 0xa62ed8021805a)) (q (w 0xeea016c2830f2d 0x2c94270833b0706 0x176c2ee844506da 0x24c1a3402f8002) (w 0x15649b81470546 0xbc02a85dd0175 0x1b400080210bb6 0x1774007802f0486))) (q (q (w 0x1bbc6d340558042 0x1a341d580e50062 0x19b45f387e50e0a 0x176c0b480550e2a) (w 0x156010800109a6 0x304405b8a9117ad 0x154014804f00cb 0x401085dd000e)) (q (w 0x12f40b7885280db 0xa402a800100da 0x1bbc1ca83f480db 0x1dc041c0290a92) (w 0x1bbc02a8001001e 0x94c073407780da 0x1dc49b813d028e 0x1b6014806d0062))))) (q (q (q (q (w 0x30746be836301ad 0x9c2036c02900da 0x9a03bc79702d2 0x88402780770186) (w 0xa4000800f0bba 0x1da042c02100aa 0xa4000800f004e 0x21404186ef00aa)) (q (w 0x1b402a800f0612 0x4013800e80ef 0x17743a480068107 0x1af436286d10d6a) (w 0x3c03680770cd2 0x8402a80290002 0x5541d580b880ab 0x28ac23d868d0e0a))) (q (q (w 0x1c5422384a9136e 0x154356866d0e26 0x43a02ac0010052 0x8bc05b8bd7012e) (w 0x1a54592884f0062 0x2ff2036c001088a 0x402f85dd00ca 0x154014806d0042)) (q (w 0x196038805480bf 0x1b402f80310116 0x17e0148055001e 0x17c04080690061) (w 0x19a02fc0550052 0x84000800f0bba 0x1942ea406780be 0x1ec01480670a92)))) (q (q (q (w 0x82014c02100aa 0x17c00fc00f003e 0xa602a89ad0052 0x234260846b18c9) (w 0x32c33a8515097e 0x177406980b101ca 0x5140a3405581de 0x2f5a02fc68b183a)) (q (w 0x8843458d7d028a 0x4007802f00aa 0x176c08f8c390bba 0x17a02ac0290042) (w 0xa400780550182 0x17e00081ae80ab 0x19602a8029026e 0xc110814f0049))) (q (q (w 0x26403d800f0bba 0x194010802900aa 0x15404c80288043 0x94429801e804b) (w 0x43a7801f8042 0x3941fd80788043 0x1c5411580ff0d1a 0x1b2c38386ff0e1e)) (q (w 0x3c1108031083a 0x96000804f00fa 0x62c1e8847b0c91 0x1b1c07f86870382) (w 0x257401286b10d82 0xfda012c395001e 0xfa42bd851b01da 0xf3c210854b07de)))))) (q (q (q (q (q (w 0x4012839512ba 0xa604e8082804b 0x17a2027c6ff0e72 0x20ec1e0876101c2) (w 0x2745e18a2b0dc6 0x1bfc39e87430e66 0x6b202ac6cf0e6a 0x4446819506da)) (q (w 0x196007822b0b96 0x6427085a30045 0x1604002840506da 0x10c5ed84110286) (w 0x3c5fe8065007e 0x422284b7003e 0x1284101815c800b 0x3c04e80050d16))) (q (q (w 0x402980310dca 0x1c1409680b2800b 0xc402a8001000a 0x9400086e500a6) (w 0xf24398805a800b 0x1ccc0278bc30062 0x2a4000873d0e86 0x8e0028025003e)) (q (w 0x9a027c8b5001d 0x2f6c208803d0122 0x3044027803f0086 0x7c000800f17ba) (w 0x1c00782210d16 0x88401280bf0002 0x8e011800f000a 0x884345809d0149)))) (q (q (q (w 0x8c01880bf001e 0x3c0028221004a 0x3c0028221019e 0x1540184005804a) (w 0x1b94012832b0047 0x2da027c001088a 0x3c150800f11f2 0x5ec0128005009e)) (q (w 0x14e012800500a6 0x13c0298bfd0995 0x1b940028025001e 0x274013404f8002) (w 0xc2029c031004f 0x1c38787910052 0x1d0a02dc0010d82 0x3c110873309ea))) (q (q (w 0x23e405b868a80cb 0x1940078221001e 0x13c02d800f0146 0x13d2002c025000a) (w 0x1ce439987430a76 0x1764002404f801e 0x73c19580ae80b7 0x140128001088a)) (q (w 0x2cbc1ac890a80cb 0x2ac048803d1556 0x172c000801f001e 0x3c5ee895b1822) (w 0x2f141a0865a80cf 0x2cba034c00f0a76 0x1a4048803d06d6 0x19c000801f0d16))))) (q (q (q (q (w 0x1940028025009e 0x2740418498800b 0x194002803102f6 0x182002c05b004a) (w 0x1601280051afa 0x2f2012c0e500d5 0x175c0db8025186e 0x9642ef85d9000a)) (q (w 0x1562012c005119a 0x30dc000873101ca 0x1429d85d70d16 0x1401285f1001e) (w 0x175c0728278804b 0x9201ec005119a 0x33a002c0050296 0x1400780ad007a))) (q (q (w 0xcc3eb40058002 0xaa012c0e50002 0x7a015c00f000a 0x3fc34f40338192) (w 0x17ac244403d8f3e 0xbcc17b83310536 0xfc45083bf065e 0x1e2c36f86a70602)) (q (w 0x2fd4115803d0b52 0xcc018868b001e 0x3a01ec00f0486 0x176401e404f97e2) (w 0x10c0208664807b 0x7c0008301007e 0x10432e405b801e 0x16a43ef803f0086)))) (q (q (q (w 0x3c00f800100b6 0x78c007824317e2 0x94018800101ca 0x14a012c5d9007a) (w 0x3c000802d0042 0x3c5cf868b004a 0x164002802b004a 0x8a010c005001e)) (q (w 0x2fc2011c0210066 0x14429800f0486 0x8e2ec80210046 0x214c00080bd000d) (w 0x2f40418790800f 0x214c0038031013a 0x176400280210046 0x1c3c00d8714800f))) (w 0x1c14383858f0002 0x1c38689c90bb2 0x1423880050042 0x78bb2)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,1277980),(2,15772156062),(3,136902083854368),(4,1761313),(7,46),(8,5756032705081607839776),(10,74962034757092261442822199),(11,16108011642),(14,1302614),(15,152),(19,34458186280139522952134687),(20,463918594066219039),(23,15772475585),(24,1753174),(26,15705055338),(27,8855495627749740240960),(28,136355214319775),(29,1117025214242160656),(34,74961924175707556314087455),(35,614088988730023213759474303007),(36,116561789722766),(38,9150566950837659631648),(39,8188182593),(40,8486213921820677906479),(42,72543592822032849353048095),(43,15705358554),(44,15703916591),(46,128658364383377),(47,129208119722143),(48,10604199966),(49,120410952900722),(53,9187559541826045829274),(55,8080218887670598983702),(56,15772377247),(57,9150666042127915384864),(58,1040451924875485298),(63,1040456322922479775),(68,68727664844892),(71,128654404575279),(83,1040451924874493983),(88,120409476645021),(90,105563787755553),(93,16108044410),(96,128650309918753),(101,12148170866),(103,119857371529246),(105,120409476710557),(114,14698127515),(117,14698143899),(119,12953559197),(125,12617859226),(138,1053962166686384160),(140,1085485164114919456),(157,12953313433),(158,15704932475),(168,1053947874175623199),(170,120960977617053),(181,869295894964707473),(183,1117016967100424306),(186,869295894763405457),(194,10738720925),(201,12081004712),(225,1053945678844493871),(236,106115020177522),(252,1116998270368292880),(262,8855495628300637257842),(264,15705260142),(272,131956831281199),(286,1116978475333763104),(289,131957099716655),(301,74962255901846712630304800),(313,20771662185251023817211120256314605640),(327,30790016974870),(351,14429659281),(392,136353804157017),(399,15502876758),(405,15503999191),(410,8633846428353745231919),(464,86871083286561),(473,134704470073458),(500,120410819158130),(525,1040449719811924000),(534,131956831371311),(546,129208120270962),(555,67077793128495),(556,128653464551454),(566,1035914782559625239),(581,8080218887672142495775),(582,8080637741129185624095),(587,98967926169768),(596,6174736416),(603,136904701657289),(606,15705358563),(610,14228791441),(627,106115288629401),(640,1117024664621465800),(649,8389533803),(659,1017933376915914866),(697,1117016964482875506),(712,15503917271),(742,968391028141899890),(743,1080950782457413665),(792,10671562785),(826,72544220132991775053922418),(837,999534),(883,131956025983086),(885,17594266599438),(937,508933149326360590),(943,1117024663345430617),(946,8389484591),(980,98410049232918),(987,711654508400476190),(998,15503851679),(1004,128655746359360),(1009,563016479713525789),(1014,129207382008018),(1065,15705260155),(1066,981890277789138976),(1067,136353803870262),(1078,1116978473857392668),(1096,1080978823158759568),(1146,129207314727054),(1148,4464621008333423632416),(1150,463901551636135983),(1159,86871888756769),(1179,136355146326136),(1202,4464404830053214715921),(1217,3209981192645638348817),(1228,10671562897),(1303,10671595673),(1322,13557227662),(1337,15772377296),(1358,68724845707293),(1361,869298093518168209),(1376,53199119357155448965939336),(1377,10671571094),(1382,15704481846),(1388,15503851665),(1440,14631010397),(1443,53199082463666751791022216),(1476,9150233614644433772576),(1487,128658296397871),(1517,119856432111632),(1518,1035947769317416999),(1528,67077591801903),(1529,105563586428961),(1530,131957099815024),(1532,8154420235271450837128),(1534,131956026073200),(1537,128657491050589),(1547,86871888592929),(1550,128653464657950),(1562,131951865233501),(1573,58337054090517622958440584),(1601,128652525133840),(1684,981863891858628639),(1712,62128581246993),(1726,119857371635742),(1732,66526628208672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x6e3a080a70919 0x13c49b88f917e9 0x6e00782430036 0x13c02a831f10a9) (w 0x3c121801b10a6 0x1bfc5668bf08037 0x1400782430036 0x804023401b800e)) (q (w 0x274375804f0a72 0x5600a89368043 0x8e00f800100e9 0xea012c06f0e81) (w 0x27437580430916 0x1c00780230062 0x1400780590036 0x1a2c29c81148047))) (q (q (w 0x3c2c8843310a6 0x132015c0050046 0x3c01580310042 0x140118853000e) (w 0x46420d87048043 0x8438a87050902 0x1ea200dc01b0046 0x2fc404e813d002a)) (q (w 0x3c5cf809d004a 0x40b7803100b2 0x6c002800f097a 0x1402b4007800e) (w 0x182003c0070036 0x1e0038005183a 0x1a2c003800502a1 0x1c002800f0182)))) (q (q (q (w 0x3c00380c108b2 0x3ac0354005800a 0x2d046b040078bb2 0x5945ed815f0037) (w 0x17640038bfd00be 0x2b0a003c005003e 0x214c010c0eb013e 0x1e0038005003e)) (q (w 0x320a011c0390009 0x244097816512ca 0x24dc00a80eb051e 0x94c56688530fb2) (w 0x3c0038023027a 0x832003c005003e 0x59425b87cd1122 0x7c000844500be))) (q (q (w 0x1c05d4015800a 0x266400f4015802a 0xae03f832a804b 0x8c12180070d15) (w 0xaa00ac00f002a 0x7c00080a10b9a 0x86010801e8057 0x14e43ce8c031b11)) (q (w 0xac01880210d16 0x1c00a85d90046 0x2fca003c005001e 0x1c09b81851332) (w 0x12003c005003e 0x28bc00f4015804a 0x1c01b80048047 0x115c00d8bda804b))))) (q (q (q (q (w 0x9400780150046 0x1c4373800500e2 0x1c0078221000a 0x1c11082108037) (w 0x14010800f0036 0x1e002801f0c62 0x7200dc1f90021 0x1c2ec8021009a)) (q (w 0x25943d5401d800a 0x4443682fb0e2a 0x745c480230036 0x1c002800f0bb2) (w 0x1400a80b5002a 0x1402003c5db000b 0x2c0dd80cd070a 0x2d1a005c01f001a))) (q (q (w 0x64c126800b02d6 0x140b8801909ce 0x23f4236400b803e 0x15cc14a8253051e) (w 0x4007818d02ea 0x36002801f02e2 0x34005808f03b1 0x2f741168752801b)) (q (w 0x44a008c00f17b6 0x5c400780fb066a 0x5600280ef003e 0x6e00f800100c5) (w 0x8f43db8a9d0089 0xefc001801d8062 0x86003801b15b2 0xfa4010849102a9)))) (q (q (q (w 0x860008ad9098a 0xfa40098bf90fd9 0x6402584c511ea 0x140b8800114e6) (w 0x40064013803e 0x8400984bd0062 0x6c0028007001e 0x39423d8014801b)) (q (w 0x34389823d1b12 0x4c00d80070062 0x640258ac0801b 0x2a8c065808f092e) (w 0x3c07780d30162 0x7c00281710002 0x173c2898c16802b 0x4c01a800d002a))) (q (q (w 0x224139400d800a 0x10e421b83c10a42 0x74254875f0622 0xc0178031006a) (w 0x172009c001000a 0x560068005005e 0x1e5200ec2bf003d 0x10e442b86c50052)) (q (w 0xc400380150952 0x860068b41003a 0x70c28a8a550189 0x32c0ec80870a4e) (w 0x12c625800b09ce 0x7401080ef0032 0x5c4000800f002a 0x34003801f000a)))))) (q (q (q (q (w 0x14d409f80ce8017 0x2c2e78003001e 0xecc0244015801a 0x149c0e18515050e) (w 0x139c06581d9010e 0x640258c4b0326 0x2400a80ef1546 0x3c0b8800d0016)) (q (w 0x26002801f0002 0x1a1c34e80270d19 0x142005c001001e 0x360078c35091e) (w 0x320c60e89831599 0x1ca00ac009001e 0xc0048013091e 0x1c0178031002a))) (q (q (w 0x96a001c01b000a 0x2c039800d0fc6 0x6c01880070006 0x214c05d40038012) (w 0x140018007805e 0x2ff46b08bda8017 0x1a2c0018b410012 0xe007800b0442)) (q (w 0x44c23d8d8904b5 0x24007808f03d2 0x394058816d01de 0x7c2ed801b0062) (w 0x19d2005c0050006 0x394005800d872a 0x14001800101a6 0xc00380048007)))) (q (q (w 0x2ff40218010800f 0x240078d7d17b6 0x1c00b80070006 0x1e3b280348007) (w 0x2400183a1001e 0x34c072800d000a 0xc48780050002 0xbc00340018012)) (q (w 0xc00483a1001e 0x34a46be4007800a 0xc0008007085a 0x142ee800f0012) (w 0x2801f0276 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  intro h48 h59 h67 h69 h91 h95 h103 h112 h126 h128 h184
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1139,(R u98 Z2148 98),Z3525⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),(R u48 Z2332 48),Z3937⟩,⟨Z704,Z1527,Z2694,(R Z4036 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),Z2989,Z4146⟩⟩,⟨⟨Z185,Z1185,Z2198,Z3644⟩,⟨Z545,Z1403,(R u63 Z2398 63),Z3957⟩,⟨(R Z748 u143 143),(R u63 Z1572 63),Z2755,Z4058⟩,⟨(R u67 Z953 67),(R u98 Z1936 98),(R u128 Z3114 128),Z4162⟩⟩,⟨⟨Z302,Z1214,(R u48 Z2236 48),Z3866⟩,⟨Z609,Z1447,(R (R Z2539 u81 81) u97 97),Z3977⟩,⟨Z782,(R u34 (R u1 Z1663 1) 34),Z2862,Z4077⟩,⟨Z1032,(R u48 Z2025 48),Z3196,Z1032⟩⟩,⟨⟨Z391,Z1259,Z2283,Z3915⟩,⟨Z633,(R (R Z1499 u95 95) u125 125),Z2630,(R Z4017 u91 91)⟩,⟨Z805,(R u103 (R u67 Z1779 67) 103),(R (R Z2934 u59 59) u185 185),Z4121⟩,⟨(R u18 Z1089 18),Z2076,Z3317,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z1154 u151 151),(R u98 Z2157 98),Z3582⟩,⟨Z498,Z1349,(R u48 Z2342 48),Z3941⟩,⟨Z714,Z1534,Z2700,(R Z4043 u91 91)⟩,⟨(R u82 Z907 82),Z1850,(R Z3013 u126 126),Z4150⟩⟩,⟨⟨(R u1 Z206 1),Z1190,(R (R Z2217 u111 111) u123 123),Z3670⟩,⟨Z565,Z1413,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3961⟩,⟨Z752,Z1623,Z2783,Z4062⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),(R u63 Z3126 63),(R Z4166 u126 126)⟩⟩,⟨⟨(R u67 Z332 67),Z1218,Z2252,Z3897⟩,⟨Z614,Z1467,(R u34 (R u18 Z2561 18) 34),Z3981⟩,⟨(R u48 Z786 48),(R u34 (R Z1729 u2 2) 34),(R u128 Z2896 128),Z4091⟩,⟨Z1048,(R u48 Z2031 48),(R (R Z3201 u64 64) u190 190),Z1048⟩⟩,⟨⟨Z399,(R (R (R Z1285 u73 73) u81 81) u91 91),(R Z2302 u173 173),Z3919⟩,⟨Z647,Z1503,(R Z2643 u119 119),Z4023⟩,⟨Z811,(R u103 Z1789 103),Z2948,Z4126⟩,⟨(R u82 Z1108 82),Z2096,Z3327,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1161,Z2166,Z3613⟩,⟨Z512,(R (R Z1366 u59 59) u155 155),Z2362,Z3946⟩,⟨Z720,(R u63 Z1557 63),Z2732,(R Z4047 u91 91)⟩,⟨(R u82 Z914 82),(R u103 Z1881 103),Z3085,Z4154⟩⟩,⟨⟨(R u1 Z213 1),Z1197,(R (R Z2222 u111 111) u123 123),Z3769⟩,⟨Z593,Z1436,Z2488,Z3966⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1631 u64 64) u160 160),(R u63 Z2808 63),Z4068⟩,⟨(R u82 Z1000 82),Z1955,(R u63 Z3136 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u103 Z336 103),Z1234,Z2259,Z3903⟩,⟨Z618,(R Z1473 u157 157),(R u98 (R u82 Z2587 82) 98),Z3995⟩,⟨Z791,(R u98 Z1739 98),(R u128 Z2902 128),Z4099⟩,⟨Z1064,(R u103 Z2044 103),(R u63 Z3244 63),Z1064⟩⟩,⟨⟨Z403,(R u18 Z1303 18),(R (R Z2323 u111 111) u125 125),Z3925⟩,⟨(R (R Z665 u69 69) u73 73),Z1510,Z2652,Z4028⟩,⟨Z820,Z1799,(R (R Z2961 u123 123) u125 125),Z4130⟩,⟨(R u82 Z1119 82),(R (R Z2115 u73 73) u97 97),Z3489,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R Z1180 u95 95) u119 119),(R (R Z2191 u59 59) u171 171),Z3637⟩,⟨Z524,Z1398,(R u63 (R u48 Z2385 48) 63),Z3953⟩,⟨Z724,(R u63 Z1566 63),(R (R Z2748 u119 119) u125 125),Z4051⟩,⟨Z935,(R u34 Z1906 34),(R (R (R Z3094 u59 59) u64 64) u188 188),Z4158⟩⟩,⟨⟨Z293,Z1210,(R u48 Z2229 48),Z3823⟩,⟨Z601,(R Z1442 u91 91),Z2513,Z3973⟩,⟨Z778,(R u128 Z1650 128),(R u63 Z2821 63),Z4073⟩,⟨(R u82 Z1011 82),(R (R (R u103 Z2008 103) u111 111) u119 119),(R u63 Z3140 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R u103 Z346 103),Z1242,(R Z2271 u112 112),Z3911⟩,⟨Z628,Z1490,(R (R Z2616 u59 59) u179 179),Z4009⟩,⟨(R u48 Z795 48),Z1746,(R Z2908 u119 119),Z4117⟩,⟨Z1076,(R Z2063 u112 112),(R u128 (R u127 Z3295 127) 128),Z1076⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1322 82),(R (R Z2328 u111 111) u125 125),Z3933⟩,⟨Z671,Z1515,Z2679,Z4032⟩,⟨(R Z829 u112 112),(R u34 Z1812 34),Z2966,Z4142⟩,⟨Z1130,(R u34 Z2128 34),Z3505,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1148,(R u98 Z2151 98),Z3547⟩,⟨(R u1 Z426 1),(R u82 Z1332 82),(R u48 Z2333 48),Z3938⟩,⟨Z705,Z1528,Z2696,(R Z4039 u91 91)⟩,⟨(R u18 Z894 18),(R u98 Z1837 98),Z2994,Z4147⟩⟩,⟨⟨(R Z193 u66 66),Z1186,Z2200,Z3651⟩,⟨(R u67 Z547 67),Z1404,(R u63 Z2401 63),Z3958⟩,⟨(R Z749 u143 143),(R u63 Z1573 63),Z2773,Z4059⟩,⟨(R u67 Z962 67),(R u98 Z1937 98),(R u128 Z3115 128),Z4163⟩⟩,⟨⟨Z308,Z1215,(R u48 Z2240 48),Z3868⟩,⟨Z611,Z1457,(R u34 (R u18 Z2551 18) 34),Z3978⟩,⟨Z783,(R u34 (R u1 Z1666 1) 34),Z2863,(R Z4078 u126 126)⟩,⟨Z1038,(R u48 Z2026 48),(R (R Z3198 u64 64) u190 190),Z1038⟩⟩,⟨⟨Z395,Z1260,(R Z2297 u173 173),Z3916⟩,⟨Z634,Z1500,Z2636,Z4018⟩,⟨Z806,Z1780,(R (R Z2935 u59 59) u185 185),Z4122⟩,⟨(R u18 Z1094 18),Z2086,Z3318,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z1155 u151 151),(R u98 Z2158 98),Z3585⟩,⟨(R (R Z506 u66 66) u73 73),Z1355,(R u48 Z2343 48),Z3943⟩,⟨Z717,Z1538,(R Z2721 u181 181),(R Z4044 u91 91)⟩,⟨(R u82 Z909 82),Z1852,(R Z3016 u126 126),(R Z4151 u126 126)⟩⟩,⟨⟨(R u1 Z207 1),Z1191,(R (R Z2219 u111 111) u123 123),Z3697⟩,⟨Z571,Z1420,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3963⟩,⟨(R Z771 u95 95),(R (R Z1628 u64 64) u160 160),Z2789,Z4063⟩,⟨(R u18 Z981 18),(R u98 Z1944 98),(R u63 Z3127 63),(R Z4167 u126 126)⟩⟩,⟨⟨(R u103 (R u67 Z333 67) 103),Z1222,Z2253,Z3900⟩,⟨Z615,(R Z1469 u157 157),(R u98 (R u82 Z2577 82) 98),(R Z3983 u91 91)⟩,⟨(R u48 Z787 48),(R u98 Z1735 98),(R u128 Z2899 128),Z4093⟩,⟨Z1051,(R u103 Z2040 103),(R u63 Z3238 63),Z1051⟩⟩,⟨⟨Z400,Z1288,Z2307,Z3922⟩,⟨Z648,Z1504,(R (R Z2645 u119 119) u123 123),Z4024⟩,⟨Z814,(R u103 (R u67 Z1790 67) 103),Z2958,Z4127⟩,⟨(R u82 Z1109 82),Z2102,Z3328,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z1176 u95 95),Z2170,Z3632⟩,⟨Z518,(R (R Z1367 u59 59) u155 155),Z2364,Z3947⟩,⟨Z721,(R u63 Z1560 63),Z2736,(R Z4048 u91 91)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1886,Z3087,Z4155⟩⟩,⟨⟨Z262,Z1200,Z2223,Z3774⟩,⟨Z594,Z1437,Z2499,Z3967⟩,⟨(R (R Z775 u95 95) u111 111),(R u128 Z1645 128),(R u63 Z2811 63),Z4069⟩,⟨(R u82 Z1007 82),(R u103 Z1985 103),(R u63 Z3137 63),(R u82 Z1007 82)⟩⟩,⟨⟨(R u67 Z343 67),Z1235,Z2265,Z3904⟩,⟨Z620,Z1478,Z2594,Z3997⟩,⟨(R u48 Z792 48),(R u98 Z1740 98),(R u128 Z2903 128),(R Z4101 u126 126)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u103 Z2047 103),(R u63 Z3245 63),(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z404,(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3926⟩,⟨(R (R Z666 u69 69) u73 73),Z1512,Z2655,Z4029⟩,⟨(R Z825 u112 112),(R u34 Z1800 34),(R Z2963 u125 125),Z4131⟩,⟨(R u82 Z1120 82),(R (R Z2116 u73 73) u97 97),Z3491,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R Z1181 u95 95) u119 119),(R (R Z2193 u59 59) u171 171),Z3639⟩,⟨Z525,Z1399,(R u63 (R u48 Z2388 48) 63),Z3954⟩,⟨Z726,(R u63 Z1568 63),(R (R Z2750 u119 119) u125 125),Z4054⟩,⟨(R Z940 u3 3),(R u34 Z1916 34),(R (R (R Z3096 u59 59) u64 64) u188 188),Z4159⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1211,(R u48 Z2230 48),Z3825⟩,⟨Z605,(R Z1443 u91 91),Z2525,Z3974⟩,⟨Z779,(R u128 Z1651 128),(R u63 Z2824 63),Z4074⟩,⟨Z1021,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3183,Z1021⟩⟩,⟨⟨Z353,Z1247,(R Z2274 u112 112),Z3912⟩,⟨Z630,(R (R Z1495 u95 95) u125 125),(R (R Z2619 u59 59) u179 179),Z4011⟩,⟨(R u48 Z796 48),(R (R Z1769 u3 3) u39 39),Z2912,Z4118⟩,⟨(R u18 Z1077 18),Z2064,(R u128 (R u127 Z3297 127) 128),(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1323 82),Z2329,Z3934⟩,⟨(R Z695 u142 142),Z1516,Z2680,(R Z4033 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),Z2971,Z4143⟩,⟨Z1132,(R u34 Z2131 34),Z3517,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z1151 u151 151),(R u98 Z2152 98),Z3560⟩,⟨(R Z484 u2 2),(R u82 Z1334 82),Z2339,(R Z3939 u126 126)⟩,⟨Z711,Z1529,Z2697,(R Z4040 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2995,Z4148⟩⟩,⟨⟨(R u1 Z200 1),Z1187,Z2205,Z3663⟩,⟨(R u67 Z556 67),Z1407,(R u48 Z2448 48),Z3959⟩,⟨(R Z750 u143 143),Z1606,Z2776,Z4060⟩,⟨Z970,(R u98 Z1938 98),(R Z3121 u123 123),(R Z4164 u126 126)⟩⟩,⟨⟨Z314,Z1216,(R u48 Z2241 48),Z3895⟩,⟨Z612,Z1464,(R u34 (R u18 Z2557 18) 34),Z3979⟩,⟨(R u48 Z784 48),(R u34 (R u1 Z1668 1) 34),Z2869,Z4081⟩,⟨Z1044,(R u48 Z2028 48),(R (R Z3199 u64 64) u190 190),Z1044⟩⟩,⟨⟨Z396,Z1268,(R Z2299 u173 173),(R Z3917 u126 126)⟩,⟨Z637,Z1501,(R (R Z2641 u119 119) u123 123),Z4019⟩,⟨Z808,(R u67 Z1781 67),(R (R Z2938 u59 59) u185 185),(R Z4123 u126 126)⟩,⟨(R u82 Z1103 82),Z2091,Z3319,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1156,(R u98 Z2160 98),Z3586⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z1363 u59 59) u155 155),(R u48 Z2344 48),(R Z3944 u91 91)⟩,⟨Z718,Z1540,(R Z2722 u181 181),(R Z4045 u91 91)⟩,⟨(R u82 Z910 82),(R Z1875 u39 39),(R Z3017 u126 126),(R Z4152 u126 126)⟩⟩,⟨⟨(R u1 Z211 1),Z1192,(R Z2220 u123 123),Z3756⟩,⟨(R Z588 u140 140),Z1432,(R (R (R u48 Z2460 48) u64 64) u176 176),(R Z3964 u91 91)⟩,⟨(R Z772 u111 111),(R (R Z1629 u64 64) u160 160),Z2795,(R Z4064 u126 126)⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),(R u63 Z3128 63),(R u82 Z997 82)⟩⟩,⟨⟨Z334,Z1225,Z2257,(R Z3901 u91 91)⟩,⟨Z616,(R Z1470 u157 157),(R u98 (R u82 Z2583 82) 98),Z3985⟩,⟨Z789,(R u98 Z1736 98),(R u128 Z2900 128),Z4095⟩,⟨Z1053,(R u103 Z2041 103),(R u63 Z3239 63),Z1053⟩⟩,⟨⟨Z401,(R u18 Z1290 18),Z2309,(R Z3923 u91 91)⟩,⟨Z654,Z1507,(R (R Z2646 u119 119) u123 123),Z4026⟩,⟨Z815,(R u103 (R u67 Z1791 67) 103),(R (R Z2959 u123 123) u125 125),Z4128⟩,⟨(R u82 Z1113 82),(R (R Z2112 u73 73) u97 97),Z3412,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1177 u95 95) u119 119),Z2172,Z3633⟩,⟨Z519,Z1394,(R (R Z2379 u112 112) u126 126),Z3950⟩,⟨Z722,(R u63 Z1562 63),Z2745,(R (R Z4049 u91 91) u126 126)⟩,⟨Z917,(R u103 Z1892 103),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4156⟩⟩,⟨⟨Z287,Z1202,(R u48 Z2224 48),Z3816⟩,⟨Z598,Z1439,Z2511,Z3970⟩,⟨(R (R Z776 u95 95) u111 111),(R u128 Z1647 128),(R u63 Z2815 63),Z4071⟩,⟨(R u82 Z1008 82),(R (R (R u103 Z2005 103) u111 111) u119 119),(R u63 Z3138 63),(R u82 Z1008 82)⟩⟩,⟨⟨(R u103 (R u67 Z344 67) 103),Z1236,Z2269,Z3907⟩,⟨Z621,Z1479,Z2595,Z4005⟩,⟨(R u48 Z793 48),(R u98 Z1742 98),Z2904,Z4114⟩,⟨(R (R Z1072 u69 69) u81 81),Z2053,(R u63 Z3246 63),(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z405,(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3929⟩,⟨(R (R Z669 u69 69) u73 73),Z1513,Z2656,Z4030⟩,⟨(R Z827 u112 112),(R u34 Z1801 34),(R (R Z2964 u123 123) u125 125),(R Z4132 u126 126)⟩,⟨(R u82 Z1121 82),Z2117,Z3495,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z1182,(R (R Z2195 u59 59) u171 171),Z3641⟩,⟨Z531,Z1400,(R u63 (R u48 Z2392 48) 63),Z3955⟩,⟨Z735,(R u63 Z1569 63),(R (R Z2752 u119 119) u125 125),Z4055⟩,⟨(R u67 Z949 67),(R u34 Z1917 34),(R u128 Z3109 128),Z4160⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1212,Z2233,Z3848⟩,⟨Z607,(R Z1444 u91 91),(R (R Z2537 u81 81) u97 97),Z3975⟩,⟨Z780,(R u128 Z1652 128),(R Z2829 u39 39),Z4075⟩,⟨Z1023,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3184,Z1023⟩⟩,⟨⟨Z382,Z1248,(R Z2275 u112 112),Z3913⟩,⟨Z631,(R (R Z1496 u95 95) u125 125),(R (R Z2620 u59 59) u179 179),Z4013⟩,⟨(R u48 Z797 48),(R u103 Z1777 103),Z2922,Z4119⟩,⟨(R u18 Z1081 18),Z2067,(R u128 (R u127 Z3299 127) 128),(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1325 82),(R u48 Z2330 48),Z3935⟩,⟨Z702,Z1520,Z2681,(R Z4034 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z2977,Z4144⟩,⟨Z1135,(R u34 Z2135 34),Z3521,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z1153 u151 151),(R u98 Z2154 98),Z3561⟩,⟨Z497,Z1337,(R u48 Z2341 48),Z3940⟩,⟨Z713,Z1532,Z2699,(R Z4042 u91 91)⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z3001,Z4149⟩⟩,⟨⟨(R u1 Z205 1),Z1189,Z2211,Z3665⟩,⟨(R (R Z561 u73 73) u91 91),Z1412,(R (R (R u48 Z2456 48) u64 64) u176 176),(R Z3960 u126 126)⟩,⟨Z751,Z1617,Z2782,Z4061⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),(R u63 Z3125 63),Z4165⟩⟩,⟨⟨(R u67 Z331 67),Z1217,(R u48 Z2242 48),Z3896⟩,⟨Z613,Z1466,(R u34 (R u18 Z2560 18) 34),(R Z3980 u126 126)⟩,⟨Z785,(R u34 (R u1 Z1669 1) 34),Z2875,Z4083⟩,⟨Z1046,(R u48 Z2029 48),(R (R Z3200 u64 64) u190 190),Z1046⟩⟩,⟨⟨Z398,(R (R (R Z1282 u73 73) u81 81) u91 91),(R Z2300 u173 173),Z3918⟩,⟨Z638,Z1502,(R (R Z2642 u119 119) u123 123),Z4020⟩,⟨Z809,(R u67 Z1782 67),Z2946,Z4125⟩,⟨(R u82 Z1107 82),Z2093,Z3325,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1158,(R u98 Z2161 98),Z3603⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1364 u59 59) u155 155),(R u48 Z2345 48),Z3945⟩,⟨Z719,(R Z1552 u126 126),(R Z2726 u181 181),(R Z4046 u91 91)⟩,⟨(R u82 Z912 82),(R u103 Z1880 103),Z3071,Z4153⟩⟩,⟨⟨(R u1 Z212 1),Z1196,(R (R Z2221 u111 111) u123 123),Z3765⟩,⟨(R Z590 u140 140),Z1433,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3965⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1630 u64 64) u160 160),(R Z2805 u126 126),Z4065⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),(R u63 Z3135 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u103 Z335 103),Z1231,Z2258,Z3902⟩,⟨Z617,(R Z1471 u157 157),(R u98 (R u82 Z2586 82) 98),Z3987⟩,⟨(R u48 Z790 48),(R u98 Z1737 98),Z2901,Z4097⟩,⟨Z1058,(R u103 Z2043 103),(R u63 Z3240 63),Z1058⟩⟩,⟨⟨Z402,(R u18 Z1299 18),Z2320,Z3924⟩,⟨Z660,Z1509,Z2647,Z4027⟩,⟨Z817,(R u67 Z1792 67),(R (R Z2960 u123 123) u125 125),Z4129⟩,⟨(R u82 Z1115 82),(R (R Z2114 u73 73) u97 97),Z3488,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z1179 u95 95) u119 119),Z2174,Z3635⟩,⟨Z522,Z1395,(R (R Z2381 u112 112) u126 126),Z3951⟩,⟨Z723,(R u63 Z1563 63),(R (R Z2747 u119 119) u125 125),Z4050⟩,⟨Z922,(R (R Z1903 u69 69) u97 97),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4157 u126 126)⟩⟩,⟨⟨Z288,Z1208,(R u48 Z2228 48),Z3820⟩,⟨Z600,Z1440,Z2512,Z3971⟩,⟨Z777,(R u128 Z1648 128),(R u63 Z2817 63),Z4072⟩,⟨(R u82 Z1009 82),(R (R u103 Z2006 103) u111 111),(R u63 Z3139 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R u103 (R u67 Z345 67) 103),Z1239,(R Z2270 u112 112),Z3908⟩,⟨Z622,Z1481,(R (R Z2615 u59 59) u179 179),Z4007⟩,⟨Z794,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z2905 128),Z4116⟩,⟨(R (R Z1074 u69 69) u81 81),Z2056,(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1319 82),(R Z2327 u125 125),Z3930⟩,⟨(R (R Z670 u69 69) u73 73),Z1514,Z2678,Z4031⟩,⟨(R Z828 u112 112),(R u34 Z1810 34),Z2965,Z4141⟩,⟨Z1129,(R u34 Z2122 34),Z3496,Z1129⟩⟩⟩,⟨⟨⟨Z184,Z1184,(R (R Z2196 u59 59) u171 171),Z3642⟩,⟨(R u67 Z543 67),Z1401,(R u63 Z2394 63),Z3956⟩,⟨(R Z747 u143 143),(R u63 Z1571 63),Z2753,Z4057⟩,⟨Z950,(R u98 Z1932 98),Z3111,(R Z4161 u126 126)⟩⟩,⟨⟨Z300,Z1213,(R u48 Z2235 48),Z3854⟩,⟨Z608,(R Z1445 u91 91),(R (R Z2538 u81 81) u97 97),Z3976⟩,⟨(R u48 Z781 48),(R Z1653 u95 95),Z2859,Z4076⟩,⟨Z1025,Z2011,Z3194,Z1025⟩⟩,⟨⟨Z385,Z1251,Z2276,Z3914⟩,⟨Z632,(R (R Z1497 u95 95) u125 125),Z2623,(R Z4015 u126 126)⟩,⟨Z804,(R u103 Z1778 103),(R (R Z2933 u59 59) u185 185),Z4120⟩,⟨(R u18 Z1082 18),Z2070,(R u128 (R (R Z3316 u112 112) u126 126) 128),(R u18 Z1082 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1328 82),(R u48 Z2331 48),Z3936⟩,⟨Z703,Z1521,Z2682,(R Z4035 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z2978,Z4145⟩,⟨Z1136,(R u98 Z2145 98),Z3524,Z1136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
