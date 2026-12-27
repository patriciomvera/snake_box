import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2457390 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 52232641372183) (lf 126458467762266) (lf 141838208024582)) (node (lf 12081004712) (lf 1071983720075411622) (lf 12081004712) (lf 12081004712)) (node (lf 11437260579666835947542) (lf 1135043461982617780) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 118210990497927) (lf 3293515) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 5570207763) (lf 136903762043081) (lf 5570207763) (lf 5570207763)) (node (lf 15637881001) (lf 1630361895557480490) (lf 15637881001) (lf 15637881001)) (node (lf 136901614297257) (lf 2072701) (lf 136901614297257) (lf 136901614297257)) (node (lf 1663051) (lf 3457383) (lf 1663051) (lf 1663051))) (node (node (lf 101715094462613) (lf 990912328639266970) (lf 101715094462613) (lf 101715094462613)) (node (lf 15906218125) (lf 16040943823) (lf 15906218125) (lf 15906218125)) (node (lf 103366643826842) (lf 17249050873) (lf 103366643826842) (lf 103366643826842)) (node (lf 14832738507) (lf 3416479) (lf 14832738507) (lf 14832738507))) (node (node (lf 121508719763613) (lf 1859683) (lf 121508719763613) (lf 121508719763613)) (node (lf 102266796671155) (lf 134156727894226) (lf 102266796671155) (lf 102266796671155)) (node (lf 516155) (lf 3244331) (lf 516155) (lf 516155)) (node (lf 63228026216531) (lf 1490998) (lf 63228026216531) (lf 63228026216531)))) (node (node (node (lf 2617434119) (lf 119311441748119) (lf 1982578) (lf 2617434119)) (node (lf 12282306727) (lf 1621361843598311496) (lf 12282306727) (lf 12282306727)) (node (lf 101717107957911) (lf 1693419988130136120) (lf 101717107957911) (lf 101717107957911)) (node (lf 963883583378350214) (lf 3359063) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 1237015) (lf 1117012018828214424) (lf 1237015) (lf 1237015)) (node (lf 163834346430474) (lf 1071986469458690250) (lf 163834346430474) (lf 163834346430474)) (node (lf 1116994424494424216) (lf 1711436585126035516) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 58829174300683) (lf 3375473) (lf 58829174300683) (lf 58829174300683))) (node (node (lf 50031738724379) (lf 139103053766869) (lf 50031738724379) (lf 50031738724379)) (node (lf 15973302438) (lf 1958095) (lf 15973302438) (lf 15973302438)) (node (lf 4094124085) (lf 3293443) (lf 4094124085) (lf 4094124085)) (node (lf 14832738445) (lf 3441023) (lf 14832738445) (lf 14832738445))) (node (node (lf 1310874) (lf 15705358563) (lf 1310874) (lf 1310874)) (node (lf 3825639445) (lf 2007157) (lf 3825639445) (lf 3825639445)) (node (lf 4094107681) (lf 3424567) (lf 4094107681) (lf 4094107681)) (node (lf 119861130461395) (lf 1523770) (lf 119861130461395) (lf 119861130461395)))) (node (node (node (lf 11342520455) (lf 118761685926038) (lf 136355146301546) (lf 11342520455)) (node (lf 127005875314855) (lf 136355080093896) (lf 127005875314855) (lf 127005875314855)) (node (lf 101167352037526) (lf 136905641107641) (lf 101167352037526) (lf 101167352037526)) (node (lf 5973352521) (lf 3359067) (lf 5973352521) (lf 5973352521))) (node (node (lf 10268893319) (lf 12765570287955624935450) (lf 10268893319) (lf 10268893319)) (node (lf 129205167038635) (lf 1071985919098699946) (lf 129205167038635) (lf 129205167038635)) (node (lf 11584834534455804051482) (lf 1153060609204256988) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 120410416439435) (lf 3342709) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 102814874558603) (lf 139103053652125) (lf 102814874558603) (lf 102814874558603)) (node (lf 1466419) (lf 1990771) (lf 1466419) (lf 1466419)) (node (lf 68723570860061) (lf 3547567) (lf 68723570860061) (lf 68723570860061)) (node (lf 1071971074416656582) (lf 100065759117336) (lf 1071971074416656582) (lf 1071971074416656582))) (node (node (lf 2214830105) (lf 57731273252903) (lf 2214830105) (lf 2214830105)) (node (lf 16443154611) (lf 13724936101522781667380) (lf 16443154611) (lf 16443154611)) (node (lf 1679561) (lf 3440955) (lf 1679561) (lf 1679561)) (node (lf 7852499029) (lf 138550948364346) (lf 7852499029) (lf 7852499029)))) (node (node (node (lf 11476885643) (lf 66526426882073) (lf 11476885643) (lf 11476885643)) (node (lf 127005875298439) (lf 58830516477995) (lf 127005875298439) (lf 127005875298439)) (node (lf 3825655833) (lf 1153058410180968632) (lf 3825655833) (lf 3825655833)) (node (lf 15638012103) (lf 3514795) (lf 15638012103) (lf 15638012103))) (node (node (lf 12282159239) (lf 120410684874907) (lf 12282159239) (lf 12282159239)) (node (lf 1053944578930204810) (lf 139104127639757) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 103916399648923) (lf 778303) (lf 103916399648923) (lf 103916399648923)) (node (lf 1053962173263995018) (lf 3539321) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 85837127663781805736280084) (lf 1135028616763637916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816619602099) (lf 1666395641519816754) (lf 102816619602099) (lf 102816619602099)) (node (lf 103916399599773) (lf 3227941) (lf 103916399599773) (lf 103916399599773)) (node (lf 5436465229) (lf 1277980) (lf 5436465229) (lf 5436465229))) (node (node (lf 2392116) (lf 1612345298024710182) (lf 2392116) (lf 2392116)) (node (lf 1499191) (lf 139104664576213) (lf 1499191) (lf 1499191)) (node (lf 1630279) (lf 3522881) (lf 1630279) (lf 1630279)) (node (lf 14832836821) (lf 136353267253326) (lf 14832836821) (lf 14832836821))))) (node (node (node (node (lf 1138823) (lf 12617996333166656897094) (lf 136354072559706) (lf 1138823)) (node (lf 1368103) (lf 1908841) (lf 1368103) (lf 1368103)) (node (lf 11437260579666835849238) (lf 2039929) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 127008023109831) (lf 3342667) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 5570224147) (lf 119311441666201) (lf 5570224147) (lf 5570224147)) (node (lf 1044936279962468488) (lf 131407546245323) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 833265998702641304) (lf 1711436585663037532) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 50033081294923) (lf 3342697) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 101715631349911) (lf 120410617757850) (lf 101715631349911) (lf 101715631349911)) (node (lf 16040419495) (lf 1958123) (lf 16040419495) (lf 16040419495)) (node (lf 103366643761306) (lf 17249042680) (lf 103366643761306) (lf 103366643761306)) (node (lf 15906480331) (lf 3359103) (lf 15906480331) (lf 15906480331))) (node (node (lf 6936696433977169445004) (lf 63229100089443) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 133053122248883) (lf 134156727894194) (lf 133053122248883) (lf 133053122248883)) (node (lf 516151) (lf 3162419) (lf 516151) (lf 516151)) (node (lf 12470404365078758055954) (lf 126456051843126) (lf 12470404365078758055954) (lf 12470404365078758055954)))) (node (node (node (lf 11208417415) (lf 119311441649815) (lf 2031736) (lf 11208417415)) (node (lf 11342766215) (lf 136904835915977) (lf 11342766215) (lf 11342766215)) (node (lf 100617327796375) (lf 1693419987324829752) (lf 100617327796375) (lf 100617327796375)) (node (lf 1035941177416278150) (lf 3424599) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 47832447000599) (lf 51133398278219) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550774955) (lf 1071986469458690218) (lf 12550774955) (lf 12550774955)) (node (lf 1531963) (lf 141304224653533) (lf 1531963) (lf 1531963)) (node (lf 12175256455500821782538) (lf 3482023) (lf 12175256455500821782538) (lf 12175256455500821782538))) (node (node (lf 10537361547) (lf 139103053766861) (lf 10537361547) (lf 10537361547)) (node (lf 1949866) (lf 893033) (lf 1949866) (lf 1949866)) (node (lf 4094124061) (lf 3350935) (lf 4094124061) (lf 4094124061)) (node (lf 12322848423588720623686) (lf 3473791) (lf 12322848423588720623686) (lf 12322848423588720623686))) (node (node (lf 1310870) (lf 16242229475) (lf 1310870) (lf 1310870)) (node (lf 7852204085) (lf 68727597867093) (lf 7852204085) (lf 7852204085)) (node (lf 1441185969646010400) (lf 3473719) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 133055538430163) (lf 126456320278586) (lf 133055538430163) (lf 133055538430163)))) (node (node (node (lf 1812062219) (lf 118761685827734) (lf 138554169589866) (lf 1812062219)) (node (lf 12282290311) (lf 128108541313192) (lf 12282290311) (lf 12282290311)) (node (lf 100617260679318) (lf 141303956185305) (lf 100617260679318) (lf 100617260679318)) (node (lf 7047159881) (lf 3391835) (lf 7047159881) (lf 7047159881))) (node (node (lf 12282175639) (lf 12765570287405265141786) (lf 12282175639) (lf 12282175639)) (node (lf 12550758539) (lf 1941613) (lf 12550758539) (lf 12550758539)) (node (lf 11584834534455803985946) (lf 1153060609204256956) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1053962173398221003) (lf 3252619) (lf 1053962173398221003) (lf 1053962173398221003))) (node (node (lf 12550627467) (lf 1135028616763703500) (lf 12550627467) (lf 12550627467)) (node (lf 32439284441139) (lf 64329148555347) (lf 32439284441139) (lf 32439284441139)) (node (lf 8389107741) (lf 3383707) (lf 8389107741) (lf 8389107741)) (node (lf 130855844045002) (lf 1245208) (lf 130855844045002) (lf 130855844045002))) (node (node (lf 10805813401) (lf 1612345848116297798) (lf 10805813401) (lf 10805813401)) (node (lf 12685090997) (lf 13724936103172250435636) (lf 12685090997) (lf 12685090997)) (node (lf 1745097) (lf 3473723) (lf 1745097) (lf 1745097)) (node (lf 14564368595) (lf 119860592590926) (lf 14564368595) (lf 14564368595)))) (node (node (node (lf 13624369291) (lf 12691900403601361141784) (lf 13624369291) (lf 13624369291)) (node (lf 1035927981128999046) (lf 1630362445917470794) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8120639543) (lf 1153058410180837560) (lf 8120639543) (lf 8120639543)) (node (lf 14564335817) (lf 3342691) (lf 14564335817) (lf 14564335817))) (node (node (lf 14429642887) (lf 120960977617098) (lf 14429642887) (lf 14429642887)) (node (lf 12684992683) (lf 139104127639725) (lf 12684992683) (lf 12684992683)) (node (lf 103916399583387) (lf 25636356158) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241755211) (lf 3187075) (lf 6241755211) (lf 6241755211))) (node (node (lf 121506840682651) (lf 6376087639) (lf 121506840682651) (lf 121506840682651)) (node (lf 133602945179827) (lf 1666395090623021106) (lf 133602945179827) (lf 133602945179827)) (node (lf 139100906021037) (lf 3309861) (lf 139100906021037) (lf 139100906021037)) (node (lf 5436465225) (lf 136349911810076) (lf 5436465225) (lf 5436465225))) (node (node (lf 1417385) (lf 1071984270166999238) (lf 1417385) (lf 1417385)) (node (lf 31339772796967) (lf 139104664576181) (lf 31339772796967) (lf 31339772796967)) (node (lf 56630151028807) (lf 3547567) (lf 56630151028807) (lf 56630151028807)) (node (lf 16443449557) (lf 138552290541646) (lf 16443449557) (lf 16443449557))))) (node (node (node (node (lf 1130630) (lf 12617996333166656798742) (lf 1884262) (lf 1130630)) (node (lf 56628540137479) (lf 8121032807) (lf 56628540137479) (lf 56628540137479)) (node (lf 11437260579116744491030) (lf 1693419988130267224) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 118211393151111) (lf 3490127) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 3422773267) (lf 136903762043033) (lf 3422773267) (lf 3422773267)) (node (lf 1400875) (lf 131407546245291) (lf 1400875) (lf 1400875)) (node (lf 1116994424628740248) (lf 1711436585663037500) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 58829979639883) (lf 3391851) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 119309428072601) (lf 1810525) (lf 119309428072601) (lf 119309428072601)) (node (lf 1392806) (lf 16040911055) (lf 1392806) (lf 1392806)) (node (lf 102816283967642) (lf 3162371) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832771277) (lf 3383707) (lf 14832771277) (lf 14832771277))) (node (node (lf 10805797015) (lf 194621209395299) (lf 10805797015) (lf 10805797015)) (node (lf 133053390684339) (lf 134156727763122) (lf 133053390684339) (lf 133053390684339)) (node (lf 4228341815) (lf 3359031) (lf 4228341815) (lf 4228341815)) (node (lf 133605092925651) (lf 136351656640566) (lf 133605092925651) (lf 133605092925651)))) (node (node (node (lf 13355901063) (lf 118211661586583) (lf 2064508) (lf 13355901063)) (node (lf 15503532199) (lf 136904835915945) (lf 15503532199) (lf 15503532199)) (node (lf 101167352135846) (lf 141303956283609) (lf 101167352135846) (lf 101167352135846)) (node (lf 1035945575462789254) (lf 3490135) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 47832446984211) (lf 12765570287955625001034) (lf 47832446984211) (lf 47832446984211)) (node (lf 11611234443) (lf 1071986469458493610) (lf 11611234443) (lf 11611234443)) (node (lf 33539064422427) (lf 139104664395965) (lf 33539064422427) (lf 33539064422427)) (node (lf 12175328519691929477130) (lf 3391859) (lf 12175328519691929477130) (lf 12175328519691929477130))) (node (node (lf 12550643867) (lf 139103053766813) (lf 12550643867) (lf 12550643867)) (node (lf 1949862) (lf 860241) (lf 1949862) (lf 1949862)) (node (lf 8389107771) (lf 3449251) (lf 8389107771) (lf 8389107771)) (node (lf 12322848423588720590862) (lf 3506559) (lf 12322848423588720590862) (lf 12322848423588720590862))) (node (node (lf 1261718) (lf 16242262243) (lf 1261718) (lf 1261718)) (node (lf 12416622771) (lf 68727597867061) (lf 12416622771) (lf 12416622771)) (node (lf 630857) (lf 3522871) (lf 630857) (lf 630857)) (node (lf 7852433491) (lf 128655343566906) (lf 7852433491) (lf 7852433491)))) (node (node (node (lf 5033287691) (lf 118211594469526) (lf 138555109113976) (lf 5033287691)) (node (lf 15503646887) (lf 136355079848104) (lf 15503646887) (lf 15503646887)) (node (lf 1515577) (lf 141303956185273) (lf 1515577) (lf 1515577)) (node (lf 14027399367) (lf 3490139) (lf 14027399367) (lf 14027399367))) (node (node (lf 14429659287) (lf 121510733439179) (lf 14429659287) (lf 14429659287)) (node (lf 15772115115) (lf 8389501035) (lf 15772115115) (lf 15772115115)) (node (lf 11584834533905444192282) (lf 1153060609204125884) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 981897982156300426) (lf 3375481) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 14698111115) (lf 995415378645057692) (lf 14698111115) (lf 14698111115)) (node (lf 63225878470707) (lf 64329148555315) (lf 63225878470707) (lf 63225878470707)) (node (lf 103916399665309) (lf 3391773) (lf 103916399665309) (lf 103916399665309)) (node (lf 130855844044998) (lf 136349643374616) (lf 130855844044998) (lf 130855844044998))) (node (node (lf 1319069) (lf 1612345848116297766) (lf 1319069) (lf 1319069)) (node (lf 16443220149) (lf 139104933028083) (lf 16443220149) (lf 16443220149)) (node (lf 1745101) (lf 3522875) (lf 1745101) (lf 1745101)) (node (lf 14832804051) (lf 1687630) (lf 14832804051) (lf 14832804051)))) (node (node (node (lf 13624500363) (lf 136903762043093) (lf 13624500363) (lf 13624500363)) (node (lf 12416524455) (lf 1630362445917470762) (lf 12416524455) (lf 12416524455)) (node (lf 8120639513) (lf 1121530463204868280) (lf 8120639513) (lf 8120639513)) (node (lf 15638077641) (lf 3408231) (lf 15638077641) (lf 15638077641))) (node (node (lf 14429905047) (lf 120960977617050) (lf 14429905047) (lf 14429905047)) (node (lf 15906218155) (lf 130307833036972) (lf 15906218155) (lf 15906218155)) (node (lf 102816351084699) (lf 2105583) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315628109) (lf 3375485) (lf 7315628109) (lf 7315628109))) (node (node (lf 121506572230805) (lf 6376087631) (lf 121506572230805) (lf 121506572230805)) (node (lf 133603213615283) (lf 134706483716307) (lf 133603213615283) (lf 133603213615283)) (node (lf 139100906021021) (lf 3326245) (lf 139100906021021) (lf 139100906021021)) (node (lf 1728595) (lf 138548935098396) (lf 1728595) (lf 1728595))) (node (node (lf 1482921) (lf 1071984270166999206) (lf 1482921) (lf 1482921)) (node (lf 30239992635415) (lf 139104933028053) (lf 30239992635415) (lf 30239992635415)) (node (lf 56630687948871) (lf 3178821) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443482325) (lf 1753174) (lf 16443482325) (lf 16443482325))))) (node (node (node (node (lf 1543626759) (lf 12617996332616565440534) (lf 1917034) (lf 1543626759)) (node (lf 161635054706694) (lf 7047274569) (lf 161635054706694) (lf 161635054706694)) (node (lf 101717107957927) (lf 1693419988130267192) (lf 101717107957927) (lf 101717107957927)) (node (lf 127008023044231) (lf 3342675) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 5570256915) (lf 977398781112287384) (lf 5570256915) (lf 5570256915)) (node (lf 58827831861259) (lf 130307900334251) (lf 58827831861259) (lf 58827831861259)) (node (lf 1116994424628641944) (lf 1711436585662906428) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 50033081278475) (lf 3457387) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 1269787) (lf 68725718605853) (lf 1269787) (lf 1269787)) (node (lf 15973302438) (lf 1958119) (lf 15973302438) (lf 15973302438)) (node (lf 1548349) (lf 3187075) (lf 1548349) (lf 1548349)) (node (lf 15906611405) (lf 3408255) (lf 15906611405) (lf 15906611405))) (node (node (lf 10738679958) (lf 133606435250403) (lf 10738679958) (lf 10738679958)) (node (lf 3825639475) (lf 133605831098546) (lf 3825639475) (lf 3825639475)) (node (lf 499769) (lf 3408183) (lf 499769) (lf 499769)) (node (lf 133605361377491) (lf 113262180548666) (lf 133605361377491) (lf 133605361377491)))) (node (node (node (lf 13356032135) (lf 118761685926086) (lf 136354877866086) (lf 13356032135)) (node (lf 100616656707719) (lf 136904835670185) (lf 100616656707719) (lf 100616656707719)) (node (lf 101167352135830) (lf 136905641238745) (lf 101167352135830) (lf 101167352135830)) (node (lf 7047028807) (lf 3178841) (lf 7047028807) (lf 7047028807))) (node (node (lf 47832446984199) (lf 12765570287955625000986) (lf 47832446984199) (lf 47832446984199)) (node (lf 15772000427) (lf 1062978719843958954) (lf 15772000427) (lf 15772000427)) (node (lf 11584834534455804051498) (lf 139104127525053) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 129207314800843) (lf 3424627) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 14698127515) (lf 139103053717661) (lf 14698127515) (lf 14698127515)) (node (lf 15973302438) (lf 202317388120144) (lf 15973302438) (lf 15973302438)) (node (lf 68723570860085) (lf 3482023) (lf 68723570860085) (lf 68723570860085)) (node (lf 12322848423038629232654) (lf 3539327) (lf 12322848423038629232654) (lf 12322848423038629232654))) (node (node (lf 1318945) (lf 1892455) (lf 1318945) (lf 1318945)) (node (lf 12685058227) (lf 13724918087124272185396) (lf 12685058227) (lf 12685058227)) (node (lf 178126521466952) (lf 3391803) (lf 178126521466952) (lf 178126521466952)) (node (lf 7852466261) (lf 136351925076026) (lf 7852466261) (lf 7852466261)))) (node (node (node (lf 2885902347) (lf 1777753) (lf 2885902347) (lf 2885902347)) (node (lf 15503515783) (lf 1925227) (lf 15503515783) (lf 15503515783)) (node (lf 3825655861) (lf 1153058410180968664) (lf 3825655861) (lf 3825655861)) (node (lf 14564270279) (lf 3318163) (lf 14564270279) (lf 14564270279))) (node (node (lf 118207768879239) (lf 121510733439131) (lf 118207768879239) (lf 118207768879239)) (node (lf 15771984011) (lf 8389501005) (lf 15771984011) (lf 15771984011)) (node (lf 103916399648939) (lf 1153060608667254972) (lf 103916399648939) (lf 103916399648939)) (node (lf 1053955576194228362) (lf 3449251) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 14698373275) (lf 1135028616763703452) (lf 14698373275) (lf 14698373275)) (node (lf 11289920813158069854226) (lf 1666395641519816786) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 139100906021045) (lf 3178789) (lf 139100906021045) (lf 139100906021045)) (node (lf 130855776895174) (lf 102265050841116) (lf 130855776895174) (lf 130855776895174))) (node (node (lf 1319065) (lf 1612345848116068390) (lf 1319065) (lf 1319065)) (node (lf 9002857885867424759956) (lf 136905641320629) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14228750536) (lf 3375425) (lf 14228750536) (lf 14228750536)) (node (lf 16443416787) (lf 128656685744206) (lf 16443416787) (lf 16443416787)))) (node (node (node (lf 909820593553113227) (lf 119311441764505) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 15637749927) (lf 1630362445917274154) (lf 15637749927) (lf 15637749927)) (node (lf 136901614297269) (lf 1153058409375531192) (lf 136901614297269) (lf 136901614297269)) (node (lf 15638143177) (lf 3424615) (lf 15638143177) (lf 15638143177))) (node (node (lf 118209782145159) (lf 120960977551514) (lf 118209782145159) (lf 118209782145159)) (node (lf 15906349229) (lf 16040943847) (lf 15906349229) (lf 15906349229)) (node (lf 103366643826858) (lf 2097390) (lf 103366643826858) (lf 103366643826858)) (node (lf 14027432139) (lf 3391869) (lf 14027432139) (lf 14027432139))) (node (node (lf 121508719730843) (lf 6376054863) (lf 121508719730843) (lf 121508719730843)) (node (lf 133603213631667) (lf 133605898215603) (lf 133603213631667) (lf 133603213631667)) (node (lf 1135011022027194524) (lf 3162407) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 63227757764691) (lf 102266795671606) (lf 63227757764691) (lf 63227757764691))) (node (node (lf 1482925) (lf 1071984270166769830) (lf 1482925) (lf 1482925)) (node (lf 11437260579666835947558) (lf 139104933028021) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 127008023060679) (lf 3342661) (lf 127008023060679) (lf 127008023060679)) (node (lf 52232641470487) (lf 1785946) (lf 52232641470487) (lf 52232641470487))))))
set_option maxRecDepth 65536 in
private def p2457390 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5da20bc1e7041d 0x6540e9419b8336 0xa14205441983ae 0xd441bc441b880a) (w 0x1076133827a86f3 0xc12111c22302ed 0xf0c19d4305850a 0x107e1da835386a6)) (q (w 0xe82210c3c50785 0xed2211c279069e 0x107c18244218842 0x109604f8294860b) (w 0x66e0ea81bf0335 0xea61e183c50751 0x4421e1c0b5019d 0x37c09f44278126))) (q (q (w 0x10ae1e6833a8853 0x10b619d8351079d 0xf7a01bc0370425 0xffa1efc16102c6) (w 0x75a12dc3fd04b6 0x25c13f419b8336 0xeec1b1442f867a 0x35e03c80d706ae)) (q (w 0x3821b1c03d00d9 0x2f4199443181da 0xe641c244338176 0xda61a68368870b) (w 0xdba1c8c3c50721 0xe441de44358782 0x10de02580048723 0xd740b7834b06fd)))) (q (q (q (w 0x7460c181d08873 0xdb21e4c3c90675 0x87c111442d885a 0x88e12f83fc843f) (w 0xd9212fc0550009 0x10ee1bb8365878a 0xedc1c5443d8206 0xe261e283888717)) (q (w 0xefa1e2c24b02ed 0x46c205443f8782 0xd72221c3e10883 0xc6a1a5c0790696) (w 0x15c036435d85ea 0x111e0598004888b 0x1b2224c0530009 0x2d4156444b80a6))) (q (q (w 0x113e0b183e0889b 0xd9a228c2c9067d 0xbd41714453886a 0x115e04a80cc88ab) (w 0xf721c9c3c10725 0x101a1eec14d0296 0x2cc065445984c6 0xf361cc83cc88b7)) (q (w 0xf64206824707fd 0x49c03e812488bb 0x49e1db83ae824b 0xc2a22fc2b50651) (w 0x9741ff4461876a 0xeec1a2446387ea 0x119e1e083ac88cb 0x9e41d683c10739))))) (q (q (q (q (w 0x7fe0ff820105b6 0x8061a383450001 0x41213cc1950319 0x9e40e9434588a6) (w 0x46c1ea427983ae 0xad414d43478232 0xce406a8134873b 0xd461a88374875b)) (q (w 0xfa21a7c34f06d5 0x3441b5c0d5028a 0x6400d82b086eb 0xf56142830a8037) (w 0xfd2124c2490789 0x10ec08042238446 0x8dc0a143c582d6 0xe9e1d583a68877))) (q (q (w 0x4c21a7c34f0741 0xf041d243a181aa 0xdc40a58130874b 0x77416d83af069a) (w 0xeae1a8812e869b 0x90a1d7c00b00d9 0xedc1cf445383ce 0x74616281d0873f)) (q (w 0xede005800f0429 0x74a234c1f902ed 0x6406541d38592 0x11b60c2821488d7) (w 0x9de13b834f0205 0xa4a091c0ed0245 0xd3e18b831b0142 0xa7a237c0b7019d)))) (q (q (q (w 0xb240eb4471874e 0x4232837c83af 0xb0c134437d82de 0x3d41804465858e) (w 0x37c08940f5865a 0xcb621c80788603 0x95e12b817504b1 0xb8201bc21f006d)) (q (w 0x28418d425983fa 0x70411e4439862e 0x108418444738486 0xe4c1e343098676) (w 0x8b619d822d0843 0x68e0d181a706f9 0x23400280ad0101 0xb2406541a7812e))) (q (q (w 0x11d608e830a86fb 0x1e223bc07700d5 0x37c171435b86b6 0x11ee06882e488f3) (w 0x11ea216c42d0201 0xed41ea447b85d2 0x11fe0b1810088fb 0xf3619d83cd0719)) (q (w 0xf1a240c3c70675 0xefe19d83bf0782 0xdfc0b743238646 0xdfe037806682df) (w 0xf3a1c6c3990719 0xf1e19d813506a2 0x8421b6c37b06d9 0xcea1bdc20f001a)))))) (q (q (q (q (q (w 0x62c10743cb8796 0x121610b848386f6 0x9f21d4c3a90675 0x36c17144878122) (w 0x109414040db85ee 0xf04240442584f6 0x1226099836f86de 0x122e1a082f50661)) (q (w 0xb82246c09f0525 0xe641ca426184c2 0xaa400e81b4872b 0xdbc09843998556) (w 0xcec210822e86df 0x19a247c0490843 0x7f407a4067808e 0x1246164845a81eb))) (q (q (w 0x1e2000c3490001 0xd6403c434986ae 0xcee1e7833a80f3 0xd7a1aac3c106a9) (w 0xecc03c43578776 0xd661cb838080f3 0x11ba000c3970001 0xd4c23e435f8586)) (q (w 0xe5e0a5816a8703 0x4021d9c35306ed 0x7d412c43bb8232 0xb8c0fb82e684b3) (w 0xca41c882308783 0x5460a882470092 0xb3a123c0390009 0x77413042cf8752)))) (q (q (q (w 0xe460ee82e484c3 0x1aa1d4c1870429 0xadc19643cf8072 0x8b60d2822c856f) (w 0xcb6127825102ed 0x1072237c1eb041d 0x99c154441d857e 0xbe40f282e08553)) (q (w 0x72c00a81ac83cb 0xfc1d44015839a 0x6f40dd829a835b 0x6f61a583a28377) (w 0x9f214dc17f041d 0xe6217cc2810332 0xaa613382a90382 0x38a1ccc1870425))) (q (q (w 0x38e0a2814301de 0xbee17d80dd05c5 0xada1d1c0510285 0xca419382ed05d6) (w 0xbae0be8202856f 0x5fe0b9817f08dd 0x2a21d4c34b0761 0xe6203cc07906c2)) (q (w 0x3b407240a98076 0x2641b0c1130222 0x8740bb43998072 0x5340b5421d8442) (w 0xbfc08f831888df 0x49c16b447d8682 0x78417542d78792 0x2c409f42eb879a))))) (q (q (q (q (w 0x70c11d40b181be 0x92c245423b838e 0x79c11d821c8497 0x7160e281768477) (w 0xb921e6c0df0281 0x7a2249c2f701ba 0x8ec125449583e6 0x57412a423b843a)) (q (w 0xbd41a0848b0666 0x125e0f482e08497 0x9ea24cc07500d1 0xc7224dc2c50306) (w 0x109218ec2e9022a 0x5cc12a449d833e 0x39e07380d6893f 0xc2a250c3a905dd))) (q (q (w 0x29c150441f883e 0x12960f981ea8947 0x1aa13dc49d04f5 0x124117449d8066) (w 0x12a60058004894f 0x32a255c33d0195 0x4741f244ad803a 0x12be00c84aa87cb)) (q (w 0x32a258c33d0199 0x7cc0cd44b3814a 0x61623681850426 0x3bc0a2419b867a) (w 0x7cc170446d8286 0xe2423044b583f6 0x6fe0df81b88713 0x6d2230c00b0199)))) (q (q (q (w 0x6d615882ab0386 0x37606e82f705c5 0x31a0e1c2610739 0x8941e94261811a) (w 0x84a155c1190886 0xe7420642b18952 0x141db80cc85ef 0x12de111846300aa)) (q (w 0x89425cc11907a5 0xdc41b480ff0882 0x35406580a5075a 0x3c049821307c2) (w 0x79c20480cd0106 0xfa4002803b096e 0xce4023805700aa 0xf1225bc4630446))) (q (q (w 0x57a1e2c3390232 0x111c065415f81de 0xeb625983ac8977 0xa41ec814b0789) (w 0xf41f0806900de 0x12dc036803507a6 0x12dc03480750446 0x10242568452897b)) (q (w 0xf41f084bd01aa 0x1b4231803b000a 0xfa2229c223096e 0x1b401d84530976) (w 0x12229c223096e 0x332256c0310922 0xd9408184b78106 0xce408c816b06ee))))))) (q (q (q (q (q (q (w 0x12b41e9802900de 0x114c1f4805700da 0x12b6085814486cb 0xf8401c8447019e) (w 0xfa402b806d06ca 0x51406883c486cb 0xd41f0844707a6 0xa4032803d0076)) (q (w 0x112403643c580de 0x96c1e2819b8336 0xcfc1f4845306ca 0x66e0cd83e886cb) (w 0xec1e2c4470285 0xfa4229819b00ca 0xebc0664065867e 0x50c059819b800a))) (q (q (w 0x51c032825b00ae 0x12032c3e906ca 0x14c12d83658076 0xfa4035806900ae) (w 0x7d40e2406580ca 0x74c0ca8243047e 0x6560d8805503ae 0x118422981c5800a)) (q (w 0xeb40ff834483a7 0x7fe19c80d504c6 0xb9c17080f101c1 0xff40ff8409068b) (w 0x8e42038269076e 0x10141f081d7035e 0x20c04b8093001e 0x11c02a8005019a)))) (q (q (q (w 0x4ac22981d300da 0x11ac03641af80ca 0x75c0df81d483a7 0x74c0c28004837f) (w 0x6160d7825b08a6 0x140e9c04b0931 0x75e0c2846103ab 0x52c08c843d02d5)) (q (w 0xf4c014806f0672 0x61401e83e1006a 0xf64066808304b6 0x19603281af03ae) (w 0x1a40d7c01906f9 0x614230800500ca 0xec12f406588a6 0x88c231806b00d2))) (q (q (w 0x8440cb818a830b 0x106c13b41d7842a 0x26c04e831f0882 0x10220ffc3390106) (w 0x40406882e706d6 0x740ff80c48473 0x83410581990486 0x101419e81790316)) (q (w 0xf41f08029058e 0x118c002805500da 0x5e603282c90446 0xb6c23383670775) (w 0xa419c837503ff 0xf41f0803507a6 0x101c131822300da 0xb2416384050586))))) (q (q (q (q (w 0x3540ff420b80ca 0x98c10580b307d2 0x105c107840903ba 0x101c16384050672) (w 0xd41e980290586 0x154036803d07c2 0xb241118463000a 0x8e20bcc17900ca)) (q (w 0x11041ea83b906da 0x11cc00e821d0816 0x5e410b82090486 0x1b4014803d07c2) (w 0x119419c800500aa 0x88c23182c7080a 0xb9a02ac0650592 0x34406a840903ce))) (q (q (w 0xb8407882e682f3 0x60412440f183ce 0x7741748215066a 0x7fe13182db05b2) (w 0x79c07880e105cd 0x1541db80c481e3 0xd3403282c90446 0x5e4078840904c6)) (q (w 0x1014232833901f2 0x11c1618407058e 0x13c1ec805707d2 0x88c02a803b00da) (w 0x82e03282c908c6 0x82c1f080930189 0x114114420b80aa 0x8440fd83110302)))) (q (q (q (w 0x3940f382e1042a 0x11601d81130222 0xa740ff82b50819 0xdcc1b883a7024e) (w 0x5e4204813504c6 0x2ec02283e101e2 0x29406180b900fe 0x11c02b83e90416)) (q (w 0x154001803b00da 0x88c2028407030a 0x119416382c308c6 0xce4032833d0592) (w 0x15605980e2808b 0x32a032c0b30189 0x24c06640b7816e 0x2ee16480cc8173))) (q (q (w 0xf8200ec01d06f9 0x60c14040c38556 0xccc0e3825481e3 0x4d61718139066a) (w 0x5e60d082b30559 0x84a0c2c0d501fd 0xa440fdc19f0332 0x82e123811083ff)) (q (w 0x594069814f025d 0x59617a8478829f 0x3bc157813701c1 0xae419883330382) (w 0x8d409b82ae841b 0x10ea111c3310666 0xa8c19f4235865e 0xcd409c823e8473)))))) (q (q (q (q (q (w 0xa9419f4235846a 0x10c41118239046a 0x8740cf84970632 0xb8c170820d02ee) (w 0x83625a834105ea 0x20415d815b0665 0xc6c21c843101da 0xbd4171820d0682)) (q (w 0x88e0a983d8841b 0x33211ac2c3067d 0xeac19d4239812e 0xc4035423f829a) (w 0x314163809a8493 0xbe40c4409b8196 0x96e079813e8313 0x7a2063c09d018d))) (q (q (w 0x71c15e427783ea 0x10cc148c3350666 0x2f415e42a3867a 0xcf40ba81fd066e) (w 0x3b412d40bd8546 0x27604e80c482eb 0xfa212dc03108ed 0xcc23b42a38892)) (q (w 0x84418882e0854b 0xabe0d281ca8557 0x6da15cc13d0189 0x1b20dbc24308e6) (w 0x24c08942bd8076 0x6d616181b4865f 0x6d2198c04d00d1 0xb0c1e141b5816a)))) (q (q (q (w 0xcde17483908667 0xc6418d819f0919 0xd360d282308673 0x1072167c2b5059d) (w 0x9f21b3c19f032e 0x108c1e5436b851a 0x67414a437184c6 0xdce10c83d2833b)) (q (w 0xe461fe83758816 0x66610781990905 0x1062072c0e50219 0xcfa0dcc1710372) (w 0x82424a420f858e 0xeb6161844c8757 0x9821b9c37307f9 0xb140784261858e))) (q (q (w 0xcbe01f832e81e3 0x8fa175c25d05d5 0x974116423f82c2 0xaa615f82a8845b) (w 0x84a1d7c09306c1 0x25419c418b8316 0x6fc0dc818c8673 0x6e619c8110831b)) (q (w 0x9f613e82f90529 0x120dec1bd0511 0x82e10582898126 0x4fa0c4c1890501) (w 0x202083c0c5020e 0xa1418340d981b2 0x23c06c810e850b 0x65c23440d98016))))) (q (q (q (q (w 0x9fa14ac211042a 0x9fe1348465030e 0xc9a121c1a10485 0xe541de822f066e) (w 0x40217cc42b06a6 0x31c040433781aa 0x48404040c782ea 0xbd418c4175823e)) (q (w 0xfd40d283fe8673 0x6160b081848773 0xdba1ddc1610795 0x2d4065436f82c2) (w 0xf5606f82e48787 0x926124843700d1 0x12821d9c0450765 0x1141a940eb81d6))) (q (q (w 0x260048086882f 0xa72043c33d016d 0x6c42544419874e 0xc6c0cf82928363) (w 0x236046836a8527 0xef21b5c0190009 0xad4192841d882e 0xb9c1e081e88847)) (q (w 0x7b60f682f283d3 0x322173c3570691 0x11419d40c9812e 0x926039824885e7) (w 0xdba1abc1610741 0xecc0b543a1808a 0xcd617a83348767 0x7b616c81ed05b5)))) (q (q (q (w 0x4cc097802501cd 0x98c16d402582c2 0xcd40cf832c81cf 0xa4a099c35d0672) (w 0x121a149c47d05fe 0x7bc17840a18142 0x7b20f7c3070616 0x46c0b541ed8762)) (q (w 0xc1e05983a285e3 0xc640fc819f044d 0xf941e8419f8636 0x224066430b868e) (w 0xe8e068836e8633 0xdba072c09101c9 0xad41fb43c181aa 0x9060ee824087a3))) (q (q (w 0xf461fd83d10651 0xd7425a828f044d 0x3c0eb42278672 0x84a147c111042a) (w 0x742109c18304f6 0x10940ce817f0362 0x9f40c1849b04f6 0x39603e80e482ff)) (q (w 0xbd41ae83ab05c1 0x8540cb82288307 0xad419141978422 0x6c601e806a833b) (w 0xcd20e8c3410671 0xd041ae42158682 0x4c60b0813084f7 0xaba097c161025d)))))))) (q (q (q (q (q (q (q (w 0xb240df42af84ba 0x31e23280c6837f 0x4ca191c2c708ad 0x5841e341338682) (w 0xce60b08488866b 0xd3219bc161066d 0xd040c1425d84ba 0x636164818c8307)) (q (w 0x9f21a6c2b5080d 0xf0a13ec095058e 0x2bc065435d8586 0x84c04f817e815f) (w 0x27e162849b01e2 0x972078c29b02ed 0x42c06241778092 0xea40f7417f828a))) (q (q (w 0x84e126823c83df 0x62a14dc2c3016d 0x62e0f5817303e6 0x75a073c1e101cd) (w 0x964129418b8316 0xb1604980ba83e7 0x392094c09d0251 0xd423b40a18142)) (q (w 0x10e409182e281cb 0x7040d941238636 0xc6e0b0846e8367 0xa7c12e812d08bd) (w 0xd4c1d38395077a 0xad40b083bb0856 0xe8c17c412d808a 0x94a14fc04502c2)))) (q (q (q (w 0x1aa0b9c17102e6 0x71c0f942f986ca 0xf420f9c2a904ce 0x6940964365829a) (w 0x5341a68328825b 0x1140b08481087e 0x16e02d806a8747 0x521d1c2450745)) (q (w 0xd6c200835902f6 0x76c15982ed0552 0xadc194832702da 0x1204215843f070a) (w 0xfcc14b8161048a 0x562018045029a 0x101a0bdc1f30745 0x12e418d42b3845a))) (q (q (w 0xcec1bc806f00e6 0xf84034804502c2 0x774117804706c6 0x58424083930906) (w 0x5cc12b8245008a 0x16c1b1417b82f6 0x5ec1ff405b807a 0xefc1b2417b881a)) (q (w 0xade1a1820e845f 0x8be0228161045d 0x8bc1ff812d080d 0x914033829e825b) (w 0x8a40398035029a 0x914096801503f2 0x560bd817304ae 0xde418d81190049))))) (q (q (q (q (w 0x584240833b086a 0xab40528045029a 0x8941e982d10586 0x19e0e982f8804b) (w 0x95c012812d80de 0x71c0e080150746 0x10340bd81f904a6 0x9616180b8802b)) (q (w 0x2e6108803d0689 0xaca01bc181006d 0x6061ff817b848a 0x101c0bbc17707b1) (w 0x1140b084810726 0x89612283ff07ea 0x93c07881dd02f5 0xffc0b083f504a2))) (q (q (w 0xfd2078c015044a 0x2e40ee81610302 0x2e609580f104d2 0xaa415f832b067d) (w 0x8408d80d681e3 0x164253816b01d2 0xdbc1aa839306f2 0x1240a584810676)) (q (w 0xb44122840b07b2 0x7ba010c04502c2 0x5840b581490836 0x1aa02cc40b0642) (w 0x47401e83d300e6 0xde41da80590886 0xb44078833b06a6 0x5420580b902c2)))) (q (q (q (w 0x952010c021008a 0xaa413381c703ca 0x8601083fe80b3 0xf62039c171093d) (w 0x35e0228161091e 0x1cc122848303ba 0x19c05c801500b2 0x861ff802100de)) (q (w 0x841a082350171 0x5dc1fa4021802a 0x9142408393080e 0xdba033c04502c2) (w 0x52c0ee830508f6 0xf6406b84050092 0x16402281610816 0x5410b824500ce))) (q (q (w 0xf82033c3ff0042 0xa401e80d1085a 0x774174829505ca 0x584122822d0612) (w 0x474022840707ea 0x101205cc40b07a6 0x47405c83670702 0x102c196821f07a6)) (q (w 0x944010821702c2 0xffc022801500ce 0x54196822480cf 0x8601080670442) (w 0x8405cc3410469 0x70a00ac067002a 0x67411683a505d2 0x8602281a50902)))))) (q (q (q (q (q (w 0xc02033c0450901 0xf3204cc099007e 0x1206bc42906d6 0xb1c11c40e9860e) (w 0xcc403080e881e3 0x3dc04040618152 0x1740558315051a 0x50409f8187085e)) (q (w 0x17616e82df01d2 0x69c146827f0009 0x5640a280810166 0xb7c02e805f02aa) (w 0x17e03083e880bb 0x7a030c187085d 0x984040401f809a 0x1840748159026e))) (q (q (w 0x17c186831305ca 0xfa4107805d0926 0x61c04b828080bb 0xb1c046405f858e) (w 0x17c07481590102 0x541f4805d01ba 0x103202ec257056e 0x244086405f869a)) (q (w 0xaf2030c0df02ea 0xf7c010408d809a 0xf9c1f6824500b6 0xe4c033402187e2) (w 0x14059801e80b7 0x94c0e481b3011a 0x54010826904b2 0x7e1ff825700ba)))) (q (q (q (w 0xeb200ac01507d1 0x120a010c1c70382 0x94c02ec1f503f2 0x7c0b981f30042) (w 0x7f41ea401f802a 0x109c002409183ea 0x3de1a0820e8153 0xb1c22d82390009)) (q (w 0x12141c04137802a 0x101422182b303ba 0x1cc1ff80450816 0x113c122813707ea) (w 0x16602c801e827f 0x174010c02104a9 0x1cc09f8059002a 0x57404680e880b3))) (q (q (w 0x16600a801f00b2 0x1b202ec0450841 0xb8409a834f0756 0x54107826903ca) (w 0x16403982f50682 0x7c02c80b9003e 0x14028806280e7 0x7ec01b80410086)) (q (w 0xa4413480c10246 0x87418b828b0266 0xde1a082f502ba 0x83415d82a7018d) (w 0xcb41288133006e 0x944127824b02ba 0x7c00a805900e6 0xf3400c8428806f))))) (q (q (q (q (w 0xcbc07a80d68033 0x37c09b826908f2 0x2c2020c037002a 0x244010404382b6) (w 0x8601b80150082 0x840ae804d0799 0x8600f8037002a 0x55c0ad80610101)) (q (w 0x6604c80050032 0x5d413d83ab021d 0xf5400c82690086 0x5417a816501be) (w 0x5600f80370042 0x8c200cc0450405 0x114102401f808a 0xde02282068043))) (q (q (w 0x732020c0450465 0x1140e54043808a 0x16602281ce80a3 0xf22030c0450859) (w 0x1142154063808a 0x24602283ca80e7 0x54204cc0450669 0x11411f40b1808a)) (q (w 0x31e02282ce8183 0xb5a06bc04506e1 0x1141dd40df808a 0x3d6022833881d3) (w 0xe02087c0450781 0x11420f4123808a 0x4ce1c68020808b 0xa0209ac2ff0521)))) (q (q (q (w 0x1ec04d4137812a 0x8ec13d407b82be 0xbf40f5409b8306 0x4e0098200827f) (w 0xf620a0c1e1006d 0xd820a8c3e9072e 0x35403040398072 0x55e1c6807282ab)) (q (w 0x2420acc4710121 0x1fc09a415d874e 0x57e1c28072826b 0xca20acc1a502b1) (w 0x7640b74165883a 0x4cc039416b83b6 0x5340b2413382fa 0x5760ae82a082cb))) (q (q (w 0xbba04cc0d50131 0x5340b2832503e2 0x1a20b8c417077a 0x10120b9c25b0892) (w 0x5f40a0417588b2 0x91c08580648283 0x42e0fb81ea80cb 0x3320bbc02b0041)) (q (w 0x4e4083417b8512 0x140498113027a 0x202054c0a900da 0x19408841398632) (w 0x606232833e80cb 0x484032c0650219 0xbd4170408f811e 0x1de03b8172821b))))))) (q (q (q (q (q (q (w 0x4d20b9c161072d 0x5840b241358682 0x47c1a0829282cb 0x61e1a082268307) (w 0x1b209fc2f5027d 0xa34134419d8062 0x10142218284834b 0x101c02f8158834f)) (q (w 0x2020acc3ff07ea 0x6ce10a848b017e 0x122a0d3c1a70815 0xfc205fc215017e) (w 0x54e1ee83d702a6 0x97a0e0c17d0031 0xc603580690062 0x4c4097801700f1))) (q (q (w 0x1e620e845e802f 0x10e202dc05b04b9 0x4c6040812f85ea 0x126024814b01e9) (w 0x9ec09780f30101 0xf62079c341042a 0x3ca097c3d300e2 0x5d417b40bf817e)) (q (w 0xb0405b40f3880e 0x55e0ab8036816f 0x33a0e1c33d08b5 0x24c0368113027a) (w 0x44e1638136819f 0x62400680cf0731 0x44e16380950226 0x5fa09bc16107d1)))) (q (q (q (w 0x5fe12380b300a6 0x113c0bf844b0152 0x16c1fa40a9826e 0xec40b8405b880e) (w 0x3041a582d5026f 0xe9c15a814f053a 0x108c179835101d2 0x4da0a7c161029a)) (q (w 0xff209bc1610696 0x14400c83f9013e 0xe341c2829905a6 0x1c010401985a2) (w 0x6ac0f180010086 0xb6c1ce822b004e 0x64c143840f0032 0xe341c2816f031e))) (q (q (w 0x119c07483a700e6 0x53421181f100ce 0x29c15a816502c2 0x61c3838307de) (w 0x5b40dd82630379 0x3a41d382cd0002 0xad409b834b02ca 0xfe2000c35b07de)) (q (w 0x4063816b06fa 0xb4406a835704da 0x53c1a58137014a 0x108c0f882f306a2) (w 0xad40b28161029a 0xdfa000c3ef0822 0x4041d08029008e 0x408b80d30636))))) (q (q (q (q (w 0x584179836d06f2 0xcca000c3ef029a 0x8640bb40078016 0x660af82ae8017) (w 0x5a013c02b07a5 0x1022021c0d5022e 0xb8c204405183ce 0x29e168826c813f)) (q (w 0x7aa074c2df0811 0xbd4204414f85a2 0x586168826a82bf 0xd820b5c2d10731) (w 0x374204416d85a2 0x156168805481bb 0x10220b7c2ab0811 0x744204417188aa))) (q (q (w 0x5fe17d840882ef 0x102206dc0db0811 0x61c204418983d2 0x62e168818a830f) (w 0x1022050c2d10141 0xb4401c4015802a 0x43608684088073 0x38a04dc09b0811)) (q (w 0xb4425240e385a2 0x42e168810a831f 0x1022098c1310811 0xb441d741938366) (w 0x44e16881128357 0x2ba05fc0bf0811 0x113c03340af8586 0x101c1dc80410726)))) (q (q (q (w 0xb2402b804707fe 0xedc0ee80930586 0x4f40944093857a 0x3b6088832f01da) (w 0x2040cb814f02fd 0x2940548159017a 0x2f400880a2817b 0x49406280ab0276)) (q (w 0xb1c23281ff01da 0xaf402b82c30592 0x2f601d84770126 0x3b6187813f0421) (w 0x42c051831106f5 0x28e148817101da 0xb0c076c0a902b1 0x44051410b8592))) (q (q (w 0x4ec08581350102 0x119419e80a50156 0xaf402b80c50586 0xae401d80bd0126) (w 0x33a008c093057a 0xffa01dc0110076 0x5fc040405d80ba 0xd7406582690156)) (q (w 0x7740b1805c8127 0xedc01d83e1008e 0x117201dc2bd00ae 0xedc0c7803b0126) (w 0x25c007808b0562 0xaf402b808d0006 0x4600880cd0022 0x1201dc3b901e5)))))) (q (q (q (q (q (w 0x22e029805d8022 0x50c0a281d300f5 0x22c02e83630166 0x113c1d940118022) (w 0x20404e809b0616 0x1bc01a833f08ca 0x51c236805500d2 0x440ad83630896)) (q (w 0x22c02e80b30286 0x1b2008c05d0386 0x98c20c40358096 0xd2c0f6404b8122) (w 0x1ee03e818280bb 0x54203ec0ad06f9 0x2407f408b8886 0x7c406f40098202))) (q (q (w 0x14c02a408d83be 0x12e15a804a8123 0x3aa01fc03f0355 0x108c03c83b303e2) (w 0x47c06c806480f3 0x28413e407f80fe 0x1fc04780808127 0x1d603a81b080ff)) (q (w 0x2060c381a502ed 0x23e1e9802b00c1 0x1b2038c07102e5 0x8d4134409784be) (w 0x4c1c7409b8682 0x68c10d80590082 0x10605482f28027 0x2a406b80fd006d)))) (q (q (q (w 0x1660548102806f 0x18204ec0a90209 0x2a420b40618152 0x18e05480628143) (w 0x1ca033c0a900cd 0x2a411640738152 0x2b605482ea8147 0x35a05ec0a9018d)) (q (w 0x2a409140c58152 0x1160548044818f 0x4ca065c0a902a1 0x2a421140cf8152) (w 0x366054815c81af 0x16a06fc0a90765 0x2a400c405b8152 0x3ae05482f08033))) (q (q (w 0x55a025c0a90095 0x2a40aa40fd8152 0x26054800881ff 0x1e2046c0a90119) (w 0x2a404540798152 0x23e054808e8117 0x2a613480e90359 0xd22074c1a90945)) (q (w 0x54c08741018402 0x4b4072812e8207 0x60008414820b 0x3fe087816901fd) (w 0x1012085c1150195 0x59c021412384e2 0x2841bb831b0087 0x1e2092c067086a))))) (q (q (q (q (w 0x10342038129829a 0x261738008825b 0x12c2038c11d00e1 0x52400441338106) (w 0x209dc0eb0013 0x16c1ff40018236 0x35408d813a80b7 0xda4050837707c6)) (q (w 0x294255413b80c6 0x7c0bc8328827b 0xc6c141831c803f 0x2f60a680bd01ae) (w 0x48404482090221 0x22605f8193021a 0x432057c0af0271 0xb0c057409b8136))) (q (q (w 0x35e0cc8316815f 0x2a088c1250825 0xa6c00241258712 0x3860708170827f) (w 0xb6c0ee824301b1 0x1aa06cc063024e 0x4141fe4145801a 0x54612d8004829f)) (q (w 0x1041b684b70309 0xfa408d82c302ab 0xb0c021815482af 0x10e0208351052e) (w 0x7ba0aac15707de 0x28406f83b50292 0xc840abc41b0236 0x10120aac3e902aa)))) (q (q (q (w 0x4fc12d8391018e 0x102c08d8155020a 0xf4c1c88124818f 0x2941be412587fa) (w 0x37c0a6840c82ab 0x31e063811b07d2 0x16401081230089 0x1ac12d802906e6)) (q (w 0x53c082806f027e 0xe34020836d0236 0x8620580c700e6 0x82063c34108a1) (w 0x10c1f441238172 0x99413a84048087 0x4dc1a582cb0736 0x5c07d8063073e))) (q (q (w 0x10340a6831b022e 0x1041bb835107d2 0x48c18182970142 0x16200bc0430042) (w 0xf4c01381190266 0x53c11a829b02a2 0x5e020836d002e 0x1041b6800901bd)) (q (w 0xd7c002400981aa 0x9e07880048043 0x5e00b820f010e 0x13c087814b07b1) (w 0x12dc04e4043808e 0x264023806d0052 0xdb4164837d014a 0x8f2043c0d50082))))))))) (q (q (q (q (q (q (w 0x49c16d81dd0086 0x103a021c0d500c6 0x93404540998276 0x101c04c82630086) (w 0xfa4050837701f2 0x45c02e408b802e 0x5d4021824d0196 0x2841bb808b0606)) (q (w 0x5c031812701aa 0x402021c3e90642 0x37c04280230292 0x1041b68185066e) (w 0x110c1fa80e90047 0x101c04c826305b6 0xe94031812701f2 0x35a02ec0d500ce))) (q (q (w 0x77417480230186 0xb6c16c80e907fa 0xfd41ff817501ce 0x1741a08407080a) (w 0x49c07c80870086 0x5c03383a500c6 0x40a011c3e901aa 0x902021c047009e)) (q (w 0x59416d81a1048a 0x17c206817501e6 0xe9403181270086 0xfa406a801700ce) (w 0x21c1f440438046 0x17401d811080bb 0xe941f480230086 0x3fa011c01700ce)))) (q (q (q (w 0x1ac03480470052 0x8c01dc3e900de 0xddc075840a8047 0x9241ed40438142) (w 0x46c02183470296 0xfa407b826f0012 0x302004c03b0046 0x354206833f027a)) (q (w 0xfa40048023058e 0x38407781348013 0x2400b80f902e2 0x102a011c3410302) (w 0x2419083e902ae 0x27c17481a68077 0x2408d806101a2 0x5c05083b504d2))) (q (q (w 0x3e4037806b0052 0x75201dc03b0816 0x46c0b983d901e2 0xfa420580a106ee) (w 0x110c02c40438076 0x1ac01480cd0106 0x1bc07c803b058e 0x8c021804106da)) (q (w 0x418d840c8047 0x8c1f480a106ee 0x13c097403b802e 0x11fc06881890062) (w 0x403580690052 0x414037800904d2 0x8c01d804106da 0x601182b7002e))))) (q (q (q (q (w 0x8c1f480090259 0xc60008303002e 0x184047802908ed 0x103409b811701a6) (w 0xc0c018814f00be 0x2400b80230002 0xb240bd400187d2 0x5e00083e08013)) (q (w 0x122004c0350011 0x112011c3d9027a 0xf4c01e811d06e6 0xffa018c2490012) (w 0xc419f81c50046 0xb141f4840b0836 0x5a011c2c9002e 0x8e01180318646))) (q (q (w 0x2dc105811f015d 0x12a01ac023002e 0xfb41f583f10966 0x55407a403b8592) (w 0xd8c004804702a6 0x740c64009807a 0xb2401d800904f2 0xb140e28035018e)) (q (w 0x4e2004c0170046 0x1200ec2c900fa 0x1201ac2c5016e 0xee1628363035e) (w 0x36c01d801d0319 0xb140e2803504d2 0x260118009002e 0x241648457002d)))) (q (q (q (w 0x5e05380928013 0x7624a8277017d 0x2540c5803d012d 0x2401f803d02da) (w 0xf4a011c00107c2 0x106c152837508ea 0x8400b40358816 0xd4163809502d6)) (q (w 0x2841da800107c2 0x82a00bc02307fa 0x103418d81150536 0x42c18f40218172) (w 0x2f201dc3410426 0x97c01d840d059a 0x3f41ff821703ba 0xe40148141019e))) (q (q (w 0x9cc041828302da 0x10140be8175018a 0xddc00483f507d2 0xe7c039838d0142) (w 0x101c00083e100c6 0xe405381128073 0x2841bb80170042 0xf841f4802307fa)) (q (w 0x22200bc0090002 0x8e05c807b04d2 0x5bc01280a9065d 0xe6028828f03ae) (w 0x9400284af06c5 0x8dc0364025846a 0x57c0dc81210326 0x67c0c9403b8682)))))) (q (q (q (q (q (w 0xec01981090102 0x26c134809f003a 0x2e40af807b0682 0xf6403883d28067) (w 0xd41fe807501ca 0x1040508379076a 0xfa400083e10816 0xde401084068077)) (q (w 0xcc20680410252 0x5c01d830307d2 0xf62010c00107c2 0x17c1dc80b100ea) (w 0x8c2068025080e 0xe200ac01507fe 0xec0108015007a 0x41f0800907d2))) (q (q (w 0x4ba004c031002e 0x1bc1e7849d03aa 0x2400083e1002b 0x2600e810c8003) (w 0x200bc12b0001 0x2d4000401d81c6 0x8e02b80008043 0x2012c0530001)) (q (w 0x50c0004031809a 0xe605580008067 0x201dc0b30001 0x1244000403d82b6) (w 0x10606e8000807f 0xa8a021c0550001 0x6d40004017802e 0x12622d8000808b)))) (q (q (q (w 0x2025c1070001 0x1dc000404d878a 0x1461ae8000809f 0x2029c0650001) (w 0xcc40004007800e 0x15e223800080ab 0x2008c0110001 0x1fc00040598122)) (q (w 0x17e256800080bb 0x37a000c4450001 0x3c0df40618886 0x84076400f8176) (w 0x6c0224021814a 0x3c0c6401b8586 0x6c0218044801f 0x17402b401b82c2))) (q (q (w 0xfc00740438072 0x6fc0a2818c808b 0x66a02bc011007e 0x19601182c9032a) (w 0x2c026819d07a5 0x18c030838b028e 0x102c1f0801107fa 0x106c027812480c3)) (q (w 0x102c22183f502fa 0xff403283e1080a 0x44007404f8022 0x13c0088044801f) (w 0x96c1e9404580a2 0x1841c680170016 0x102c1fa817d00e6 0x441fe83e1080a))))) (q (q (q (q (w 0x96c00b4045808a 0x154097801780d2 0x1c09f405580de 0xf4a003c06b00ae) (w 0x5f41c6800b002e 0x102c00383f500e6 0x11403783e1080a 0x1e00883fd009e)) (q (w 0x441fe83b50069 0xda003c0070142 0x29406c81b703ba 0x8c00e817500b2) (w 0xfd40be840707c2 0x1cc1c6840507fa 0x85c0e0400b8022 0x43401e81dd0262))) (q (q (w 0x103200bc0410682 0x1340a3801700f2 0xc0c039838d0016 0x101401183fd000e) (w 0x144203826907ea 0x3f2005c01100ca 0x6dc00081dd0052 0xfd40be800b0006)) (q (w 0x8c202806500a2 0x632000c01107fa 0x1b402881bf001a 0x3a001c011007e) (w 0x9a4004400b804a 0x14400540098172 0x4a001c0010006 0xac0168191011a)))) (q (q (q (w 0x28c1c28395005e 0x1cc0ba80fd0032 0x6c0f080ad080e 0xfd40be83ff07c2) (w 0xc004800b880a 0xc0c00883fd0002 0x51c03c4009800e 0x840288033080e)) (q (w 0xc0c00883fd0016 0x242068003000e 0x88c00f400b8002 0xc422e805b0586) (w 0xe541de800b008e 0x103401080730142 0x41ff80030012 0x17c036400180aa))) (q (q (w 0x37c08a80530086 0x13401c805c8007 0x1c00181470066 0x51c02540038002) (w 0x82c021811501be 0x1c0008003004a 0x12000c001002a 0x2001c0c90092)) (w 0xb1c001803b004e 0x2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2457390 : (runProg 5 (evenMask 217) (s2457390,get4 s2457390 0) p2457390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h48 h55 h56 h59 h61 h73 h79 h95 h111 h112 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u72 := (R (R (R Z3909 u8 8) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have good : Claims4 f s2457390 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2188,Z4127,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2646 u123 123),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1364 u59 59),(R Z3017 u114 114),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z1781,Z3668,Z1781,Z1781⟩⟩,⟨⟨(R u1 Z415 1),Z2257,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u82 Z1011 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1429,Z3177,Z1429,Z1429⟩,⟨Z1852,Z3789,Z1852,Z1852⟩⟩,⟨⟨Z594,(R Z2327 u125 125),Z594,Z594⟩,⟨(R u82 Z1121 82),(R u127 Z2846 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u127 Z3291 127),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z1936 98),Z3875,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z713,Z2488,Z713,Z713⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2959 u123 123) u125 125),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3521,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2076,(R (R Z4041 u48 48) u112 112),Z2076,Z2076⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2200,(R (R Z4138 u48 48) u112 112),(R u1 Z102 1)⟩,⟨(R u87 Z948 87),(R (R Z2671 u20 20) u50 50),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1370,(R (R Z3094 u59 59) u64 64),Z1370,Z1370⟩,⟨(R Z1794 u97 97),Z3716,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨Z512,(R Z2275 u112 112),Z512,Z512⟩,⟨(R (R (R Z1046 u17 17) u22 22) u23 23),(R Z2747 u125 125),(R (R (R Z1046 u17 17) u22 22) u23 23),(R (R (R Z1046 u17 17) u22 22) u23 23)⟩,⟨(R Z1446 u96 96),(R (R Z3201 u61 61) u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z1868,Z3826,Z1868,Z1868⟩⟩,⟨⟨Z628,Z2361,Z628,Z628⟩,⟨(R (R u87 (R Z1178 u71 71) 87) u88 88),(R u127 (R u87 Z2852 87) 127),(R (R u87 (R Z1178 u71 71) 87) u88 88),(R (R u87 (R Z1178 u71 71) 87) u88 88)⟩,⟨(R u32 Z1501 32),Z3325,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u98 Z1949 98),Z3883,(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111)⟩,⟨(R u18 Z1302 18),Z2965,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u32 Z1618 32),Z3575,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R (R Z2112 u73 73) u97 97),(R (R Z4056 u48 48) u112 112),(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z2219 u111 111) u123 123),Z4160,(R u72 Z173 72)⟩,⟨Z952,(R (R Z2694 u114 114) u120 120),Z952,Z952⟩,⟨(R (R Z1392 u95 95) u123 123),Z3113,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u34 Z1810 34),Z3733,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨(R u79 Z543 79),(R Z2300 u61 61),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1058,(R Z2752 u125 125),Z1058,Z1058⟩,⟨(R Z1470 u61 61),(R Z3224 u125 125),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z1893,Z3849,Z1893,Z1893⟩⟩,⟨⟨Z652,Z2375,Z652,Z652⟩,⟨Z1235,Z2912,Z1235,Z1235⟩,⟨Z1510,Z3339,Z1510,Z1510⟩,⟨(R Z2005 u111 111),Z3923,(R Z2005 u111 111),(R Z2005 u111 111)⟩⟩,⟨⟨(R u32 Z789 32),Z2604,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u82 Z1323 82),(R Z2990 u50 50),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1735 98),Z3593,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R u34 Z2134 34),Z4064,(R u34 Z2134 34),(R u34 Z2134 34)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z2233,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z963,Z2719,Z963,Z963⟩,⟨(R u32 Z1400 32),(R Z3119 u123 123),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u98 Z1828 98),Z3763,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u79 Z555 79),Z2320,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1074 u81 81),Z2787,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1479,(R u63 Z3246 63),Z1479,Z1479⟩,⟨(R Z1903 u97 97),Z3864,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩,⟨⟨Z694,(R Z2379 u112 112),Z694,Z694⟩,⟨Z1262,(R (R Z2934 u59 59) u61 61),Z1262,Z1262⟩,⟨Z1534,Z3491,Z1534,Z1534⟩,⟨(R u56 Z2014 56),(R (R Z3952 u48 48) u112 112),(R u56 Z2014 56),(R u56 Z2014 56)⟩⟩,⟨⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),(R (R Z2620 u55 55) u59 59),(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50)⟩,⟨Z1341,Z2997,Z1341,Z1341⟩,⟨Z1746,Z3619,Z1746,Z1746⟩,⟨(R u98 Z2154 98),Z4112,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2191 u59 59),Z4131,(R u65 Z24 65)⟩,⟨Z917,Z2647,Z917,Z917⟩,⟨(R Z1366 u59 59),Z3071,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z1789,Z3670,Z1789,Z1789⟩⟩,⟨⟨(R u1 Z421 1),Z2258,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1021 u88 88),Z2729,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z1441 u96 96),(R (R Z3198 u61 61) u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z1854,Z3800,Z1854,Z1854⟩⟩,⟨⟨Z597,(R (R Z2328 u111 111) u125 125),Z597,Z597⟩,⟨(R u87 Z1168 87),(R u127 (R u87 Z2847 87) 127),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u98 Z1937 98),Z3880,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z718,Z2499,Z718,Z718⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2960 u123 123) u125 125),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3553,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R Z2086 u33 33),Z4044,(R Z2086 u33 33),(R Z2086 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2205,(R (R Z4139 u48 48) u112 112),(R u65 Z128 65)⟩,⟨(R u87 Z949 87),Z2681,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1381,(R (R Z3096 u59 59) u64 64),Z1381,Z1381⟩,⟨(R Z1795 u97 97),Z3719,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨Z522,Z2281,Z522,Z522⟩,⟨(R u87 Z1051 87),(R Z2748 u125 125),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1447,Z3217,Z1447,Z1447⟩,⟨(R Z1874 u33 33),Z3830,(R Z1874 u33 33),(R Z1874 u33 33)⟩⟩,⟨⟨(R u79 Z646 79),Z2363,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),(R u56 (R u24 Z2872 24) 56),(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95)⟩,⟨(R u32 Z1503 32),Z3328,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z1979 u55 55),Z3884,(R Z1979 u55 55),(R Z1979 u55 55)⟩⟩,⟨⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111)⟩,⟨(R u18 Z1303 18),Z2977,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R u32 Z1629 32) u64 64),Z3577,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R (R Z2115 u73 73) u97 97),Z4059,(R (R Z2115 u73 73) u97 97),(R (R Z2115 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z2221 u111 111) u123 123),Z4161,(R u1 Z205 1)⟩,⟨(R u87 Z960 87),(R (R Z2696 u114 114) u120 120),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3114,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u34 Z1813 34),Z3735,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨(R u79 Z544 79),(R Z2302 u61 61),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u87 Z1063 87),Z2753,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R Z1471 u61 61),(R Z3225 u125 125),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z1899 u97 97),Z3854,(R Z1899 u97 97),(R Z1899 u97 97)⟩⟩,⟨⟨(R u79 Z658 79),(R Z2376 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1236,Z2920,Z1236,Z1236⟩,⟨(R u32 Z1516 32),Z3341,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2008 u71 71) u111 111),(R (R Z3931 u48 48) u112 112),(R (R Z2008 u71 71) u111 111),(R (R Z2008 u71 71) u111 111)⟩⟩,⟨⟨(R u79 Z804 79),(R (R Z2615 u55 55) u59 59),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R u82 Z1325 82),(R Z2991 u50 50),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1736 98),Z3594,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R u98 Z2145 98),Z4104,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z2249 u48 48),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z967 u81 81),(R (R Z2721 u55 55) u61 61),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u32 Z1401 32),(R Z3120 u123 123),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u98 Z1836 98),Z3774,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z2323 u111 111) u125 125),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u82 Z1107 82),Z2788,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1481,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1481,Z1481⟩,⟨(R u34 Z1910 34),Z3866,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨Z701,(R u63 Z2394 63),Z701,Z701⟩,⟨Z1265,(R (R Z2938 u59 59) u61 61),Z1265,Z1265⟩,⟨Z1535,Z3495,Z1535,Z1535⟩,⟨(R u56 Z2017 56),Z3959,(R u56 Z2017 56),(R u56 Z2017 56)⟩⟩,⟨⟨(R u82 Z906 82),(R Z2641 u123 123),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1343,Z2998,Z1343,Z1343⟩,⟨Z1752,Z3620,Z1752,Z1752⟩,⟨(R u98 Z2157 98),Z4113,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R Z2195 u59 59),(R (R Z4135 u48 48) u112 112),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z937,(R u56 Z2652 56),Z937,Z937⟩,⟨(R Z1367 u59 59),(R (R Z3092 u59 59) u64 64),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z1790,Z3686,Z1790,Z1790⟩⟩,⟨⟨(R u1 Z423 1),Z2259,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1023,Z2730,Z1023,Z1023⟩,⟨(R Z1443 u96 96),(R (R Z3199 u61 61) u64 64),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z1866,Z3803,Z1866,Z1866⟩⟩,⟨⟨Z610,Z2329,Z610,Z610⟩,⟨(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),(R u127 Z2849 127),(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3317,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u98 Z1942 98),Z3881,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2961 u123 123) u125 125),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u63 Z1566 63),Z3572,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2093,Z4048,Z2093,Z2093⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2211,(R (R Z4140 u48 48) u112 112),(R u65 Z129 65)⟩,⟨(R u87 Z950 87),Z2682,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3109,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z1796 u97 97),Z3722,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨Z528,(R Z2297 u61 61),Z528,Z528⟩,⟨(R u87 Z1052 87),(R Z2750 u125 125),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1455,Z3222,Z1455,Z1455⟩,⟨(R Z1877 u33 33),Z3835,(R Z1877 u33 33),(R Z1877 u33 33)⟩⟩,⟨⟨(R u79 Z647 79),Z2365,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),(R u56 (R u24 Z2878 24) 56),(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95)⟩,⟨(R u32 Z1504 32),Z3333,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z1983 u55 55),Z3885,(R Z1983 u55 55),(R Z1983 u55 55)⟩⟩,⟨⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,⟨(R u82 Z1316 82),Z2978,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u34 Z1719 34),Z3579,(R u34 Z1719 34),(R u34 Z1719 34)⟩,⟨(R u34 Z2125 34),Z4060,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z2222 u111 111) u123 123),Z4167,(R u1 Z207 1)⟩,⟨(R u87 Z961 87),(R (R Z2699 u114 114) u120 120),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1394,Z3115,Z1394,Z1394⟩,⟨(R u98 Z1826 98),Z3739,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u79 Z545 79),Z2307,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u87 Z1064 87),(R u56 Z2755 56),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R Z1473 u61 61),(R Z3226 u125 125),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z1900 u97 97),Z3858,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩,⟨⟨(R u79 Z659 79),(R Z2377 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1248,Z2921,Z1248,Z1248⟩,⟨Z1532,Z3452,Z1532,Z1532⟩,⟨(R (R Z2009 u71 71) u111 111),Z3938,(R (R Z2009 u71 71) u111 111),(R (R Z2009 u71 71) u111 111)⟩⟩,⟨⟨(R u79 (R u72 Z805 72) 79),(R (R Z2616 u55 55) u59 59),(R u79 (R u72 Z805 72) 79),(R u79 (R u72 Z805 72) 79)⟩,⟨(R u82 Z1332 82),Z2992,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1739 98),Z3596,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u98 Z2148 98),(R (R Z4105 u48 48) u112 112),(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z2252,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z998 82),(R (R Z2722 u55 55) u61 61),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u32 Z1413 32),(R Z3121 u123 123),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u98 Z1837 98),Z3786,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z2325 u111 111) u125 125),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u82 Z1109 82),(R (R Z2802 u114 114) u120 120),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1490,(R u127 Z3250 127),Z1490,Z1490⟩,⟨(R u34 Z1922 34),Z3873,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z704,(R u63 Z2396 63),Z704,Z704⟩,⟨Z1268,Z2946,Z1268,Z1268⟩,⟨Z1536,Z3496,Z1536,Z1536⟩,⟨Z2064,Z3960,Z2064,Z2064⟩⟩,⟨⟨(R u82 Z907 82),(R Z2642 u123 123),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1355,Z3003,Z1355,Z1355⟩,⟨Z1763,Z3632,Z1763,Z1763⟩,⟨(R u98 Z2160 98),(R (R Z4115 u48 48) u112 112),(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z2196 u59 59),(R (R Z4136 u48 48) u112 112),(R u1 Z99 1)⟩,⟨(R (R (R Z940 u17 17) u20 20) u23 23),(R u56 Z2653 56),(R (R (R Z940 u17 17) u20 20) u23 23),(R (R (R Z940 u17 17) u20 20) u23 23)⟩,⟨Z1369,(R (R Z3093 u59 59) u64 64),Z1369,Z1369⟩,⟨Z1792,Z3706,Z1792,Z1792⟩⟩,⟨⟨(R u1 Z424 1),(R Z2271 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1043,Z2733,Z1043,Z1043⟩,⟨(R Z1445 u96 96),(R (R Z3200 u61 61) u64 64),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z1867,Z3806,Z1867,Z1867⟩⟩,⟨⟨Z618,Z2339,Z618,Z618⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R u127 (R u87 Z2850 87) 127),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z1500,Z3318,Z1500,Z1500⟩,⟨(R u98 Z1948 98),Z3882,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2525,(R (R (R u79 Z773 79) u95 95) u111 111),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R u18 Z1290 18),(R (R Z2964 u123 123) u125 125),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z3574,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2102,Z4053,Z2102,Z2102⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2217 u111 111) u123 123),Z4156,(R u65 Z130 65)⟩,⟨Z951,Z2693,Z951,Z951⟩,⟨(R (R Z1390 u95 95) u123 123),Z3111,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u34 Z1802 34),Z3725,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z532,(R Z2299 u61 61),Z532,Z532⟩,⟨(R u87 Z1053 87),(R Z2751 u125 125),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R Z1469 u61 61),Z3223,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z1892,Z3837,Z1892,Z1892⟩⟩,⟨⟨(R u79 Z648 79),Z2374,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R u87 (R Z1181 u71 71) 87) u95 95)⟩,⟨Z1507,Z3335,Z1507,Z1507⟩,⟨(R Z1984 u55 55),Z3886,(R Z1984 u55 55),(R Z1984 u55 55)⟩⟩,⟨⟨Z777,Z2594,Z777,Z777⟩,⟨(R u82 Z1319 82),(R Z2989 u50 50),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3591,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R u34 Z2131 34),Z4063,(R u34 Z2131 34),(R u34 Z2131 34)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z2223,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z962 87),Z2700,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R u32 Z1395 32),(R Z3118 u123 123),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u98 Z1827 98),Z3756,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z547,Z2309,Z547,Z547⟩,⟨(R u87 Z1065 87),(R u56 Z2767 56),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z1478,(R Z3227 u125 125),Z1478,Z1478⟩,⟨(R Z1901 u97 97),Z3861,(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩,⟨⟨(R u79 Z660 79),(R Z2378 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1259 u17 17),(R (R Z2933 u59 59) u61 61),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z1533,Z3488,Z1533,Z1533⟩,⟨(R (R Z2010 u71 71) u111 111),Z3945,(R (R Z2010 u71 71) u111 111),(R (R Z2010 u71 71) u111 111)⟩⟩,⟨⟨(R u79 (R u72 Z808 72) 79),(R (R Z2619 u55 55) u59 59),(R u79 (R u72 Z808 72) 79),(R u79 (R u72 Z808 72) 79)⟩,⟨Z1337,Z2995,Z1337,Z1337⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3614,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨(R u98 Z2151 98),Z4109,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩⟩,⟨⟨⟨(R Z244 u71 71),Z2253,(R Z244 u71 71),(R Z244 u71 71)⟩,⟨(R u82 Z1000 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1424,(R Z3122 u123 123),Z1424,Z1424⟩,⟨(R u98 Z1839 98),Z3787,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z558,(R (R Z2326 u111 111) u125 125),Z558,Z558⟩,⟨(R u82 Z1120 82),(R u127 Z2843 127),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z1932 98),Z3874,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z707,(R u63 Z2399 63),Z707,Z707⟩,⟨Z1274,Z2958,Z1274,Z1274⟩,⟨(R Z1552 u96 96),Z3498,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨Z2067,Z4034,Z2067,Z2067⟩⟩,⟨⟨(R u82 Z910 82),(R Z2645 u123 123),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1363 u59 59),Z3004,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z1780,Z3641,Z1780,Z1780⟩,⟨Z2183,(R (R Z4124 u48 48) u112 112),Z2183,Z2183⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2457390 ok2457390)
