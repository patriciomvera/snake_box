import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 102264782405656) (lf 548875) (lf 548875)) (lf 8633913990596238000266) (lf 6510223437) (lf 1657395038864932912)) (node (node (lf 43431850270727) (lf 16241770610) (lf 43431850270727) (lf 43431850270727)) (lf 7852204085) (lf 53332287348821) (lf 139104664527069)) (node (node (lf 1499271) (lf 138553095848026) (lf 1499271) (lf 1499271)) (lf 11658617006051033448476) (lf 105181121517887267174711324) (lf 3522875)) (node (lf 352291) (lf 13490512009) (lf 1612345848116297798) (lf 3506539))) (node (node (node (lf 1171591) (lf 102265050841116) (lf 1171591) (lf 1171591)) (lf 15906349229) (lf 47834460741651) (lf 133605831098546)) (node (node (lf 1187857) (lf 12482797626) (lf 1187857) (lf 1187857)) (lf 12416639155) (lf 123709622509769) (lf 1056865)) (node (node (lf 1269787) (lf 16913309820) (lf 1269787) (lf 1269787)) (lf 174826577150006) (lf 9298167940976811344076) (lf 3375433)) (node (lf 1876149) (lf 99740291179273090748661770) (lf 66527500754985) (lf 3473779))) (node (node (node (lf 900812294652502150) (lf 12215148598) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524493969) (lf 133605361344659) (lf 139104664576181)) (node (node (lf 1204243) (lf 827459) (lf 1204243) (lf 1204243)) (lf 12416622745) (lf 51133398278219) (lf 3293461)) (node (lf 12550627475) (lf 1876169) (lf 53332287299617) (lf 3473751)) (node (lf 1384489) (lf 7315628109) (lf 15906726115) (lf 3416479))) (node (node (node (lf 11476885643) (lf 15704809578) (lf 11476885643) (lf 11476885643)) (lf 133602945179827) (lf 16443449557) (lf 136905641238745)) (node (node (lf 29139004497941) (lf 119861129461846) (lf 29139004497941) (lf 29139004497941)) (lf 103916399648923) (lf 53332555817045) (lf 3522857)) (node (lf 121506572230797) (lf 118211393167559) (lf 1053968771944571042) (lf 3490145)) (node (lf 15637881001) (lf 12322848423588720590862) (lf 110016824868412175078228012) (lf 100065222246416)))) (node (node (node (node (lf 1335431) (lf 123155503644696) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 6510223377) (lf 64329148424243)) (node (node (lf 9731956871) (lf 12214362166) (lf 9731956871) (lf 9731956871)) (lf 16443154611) (lf 53332287348761) (lf 139104597278908)) (node (node (lf 963870386017157254) (lf 133055940280416) (lf 963870386017157254) (lf 963870386017157254)) (lf 16980091067) (lf 123709890977949) (lf 3309887)) (node (lf 1400995) (lf 15638143177) (lf 15638257891) (lf 3309933))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (lf 11879702699) (lf 50033618214931) (lf 66528306159669)) (node (node (lf 82209907429036952849072140) (lf 123157785346106) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 66524279136309) (lf 136903762043033) (lf 3326211)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 1540280) (lf 9298154428528259072156) (lf 3375437)) (node (lf 56628540137479) (lf 120410282221707) (lf 108807751456828358694338600) (lf 3252619))) (node (node (node (lf 2885804043) (lf 13825761358) (lf 2885804043) (lf 2885804043)) (lf 797232803100295312) (lf 1744981) (lf 9298276040563618513076)) (node (node (lf 5570453523) (lf 16241279043) (lf 5570453523) (lf 5570453523)) (lf 16711622809) (lf 12765570287955624935450) (lf 3490073)) (node (lf 14698373275) (lf 125358554317000) (lf 106390194929471083827036192) (lf 3359067)) (node (lf 3825606697) (lf 15906480331) (lf 129207851638955) (lf 3539325))) (node (node (node (lf 24740957921293) (lf 16912769148) (lf 24740957921293) (lf 24740957921293)) (lf 133603213631667) (lf 1761367) (lf 136905574121688)) (node (node (lf 99516339626131) (lf 126458199326806) (lf 99516339626131) (lf 99516339626131)) (lf 103366643826858) (lf 68725718605909) (lf 3162419)) (node (lf 990878240020267148) (lf 1035941177416278150) (lf 827491) (lf 3228003)) (node (lf 58827831861259) (lf 14027448463) (lf 1067481769849749676) (lf 119856431841296)))) (node (node (node (node (lf 89070240874630) (lf 128653061865496) (lf 89070240874630) (lf 89070240874630)) (lf 7315234829) (lf 114912858284177) (lf 1666395090623021106)) (node (node (lf 13892722831) (lf 123157516910646) (lf 13892722831) (lf 13892722831)) (lf 12685058197) (lf 53332287332377) (lf 1056831)) (node (node (lf 10330573028833030774804) (lf 15436914790) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 16980091061) (lf 139103053766813) (lf 3195205)) (node (lf 1384611) (lf 50033081294923) (lf 15504007367) (lf 3441009))) (node (node (node (lf 40133852274697) (lf 126454307012636) (lf 40133852274697) (lf 40133852274697)) (lf 11745452175) (lf 102158438002440724053245970) (lf 68727597867061)) (node (node (lf 114908697059469) (lf 128655343566906) (lf 114908697059469) (lf 114908697059469)) (lf 66524279119897) (lf 136904298930377) (lf 3514795)) (node (node (lf 10537361547) (lf 136355683172466) (lf 10537361547) (lf 10537361547)) (lf 581699) (lf 6510338127) (lf 3457359)) (node (lf 127005875314855) (lf 129207314768011) (lf 1049465172316979368) (lf 3449251))) (node (node (node (lf 5033517067) (lf 14631067738) (lf 5033517067) (lf 5033517067)) (lf 63225878454323) (lf 6241853525) (lf 2039929)) (node (node (lf 14161191059) (lf 123159127523406) (lf 14161191059) (lf 14161191059)) (lf 34638710399019) (lf 121510733373595) (lf 3178785)) (node (lf 1286173) (lf 56630687899719) (lf 15101296848) (lf 3490139)) (node (lf 89464347826477860678582280) (lf 14027432077) (lf 7315742797) (lf 3441023))) (node (node (node (lf 112710479093899) (lf 13825851470) (lf 112710479093899) (lf 112710479093899)) (lf 8929043885775664726162) (lf 1540282755513507910) (lf 1121530463204868280)) (node (node (lf 14429659283) (lf 138552827412566) (lf 14429659283) (lf 14429659283)) (lf 1548349) (lf 68725987057749) (lf 3424567)) (node (lf 1269903) (lf 5973286983) (lf 1876195) (lf 3408231)) (node (lf 96218878664843) (lf 53331750412365) (lf 1892559) (lf 128652524994576)))) (node (node (node (node (lf 4765048839) (lf 10469269532) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 941365585509941392) (lf 134156727894226)) (node (node (lf 11745222791) (lf 128655075131446) (lf 11745222791) (lf 11745222791)) (lf 34638441930791) (lf 66526963769369) (lf 1056893)) (node (node (lf 14564139161) (lf 16242221170) (lf 14564139161) (lf 14564139161)) (lf 139100905971869) (lf 123709890863261) (lf 3342661)) (node (lf 1482921) (lf 50033081278475) (lf 8121032807) (lf 3539313))) (node (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 3288670225) (lf 133605361361107) (lf 139104933028083)) (node (node (lf 7674638247921714299016) (lf 13825065027) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 136901614297269) (lf 8265118743802991411352) (lf 3522833)) (node (lf 120407060603027) (lf 696393) (lf 1843297) (lf 3342675)) (node (lf 6715398561535624495238) (lf 5436448843) (lf 1630362445917470794) (lf 3187075))) (node (node (node (lf 13624254603) (lf 1876131) (lf 13624254603) (lf 13624254603)) (lf 92484965266054652776169490) (lf 14832804051) (lf 13872528070710125199448)) (node (node (lf 12013756563) (lf 128656685744206) (lf 12013756563) (lf 12013756563)) (lf 32439015923739) (lf 120960977617050) (lf 3260709)) (node (lf 85837127537679366701088780) (lf 56630687883271) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 12416589993) (lf 1695823) (lf 8389501005) (lf 83572547584016))) (node (node (node (lf 918828891648401546) (lf 1425509) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094074931) (lf 14564384967) (lf 14020102025498824900700)) (node (node (lf 14429659271) (lf 126458467762266) (lf 14429659271) (lf 14429659271)) (lf 68723570860077) (lf 68725987057693) (lf 3359035)) (node (lf 53328528777233) (lf 99135754527527676485877768) (lf 1892455) (lf 3309929)) (node (lf 129205167055019) (lf 5436465225) (lf 7315726417) (lf 85772107743256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113259898847256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417261) (lf 5436448785) (lf 1657395038596497456)) (node (node (lf 9731956875) (lf 16644423800) (lf 9731956875) (lf 9731956875)) (lf 7852236853) (lf 66526426882133) (lf 139104664395965)) (node (node (lf 1761415) (lf 15369764960) (lf 1761415) (lf 1761415)) (lf 12685107381) (lf 123709890978005) (lf 3244349)) (node (lf 417827) (lf 14564335817) (lf 1612345848116297766) (lf 3539307))) (node (node (node (lf 11208351879) (lf 10469531676) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 63228026200147) (lf 2007157)) (node (node (lf 9346855575561) (lf 113262180548666) (lf 9346855575561) (lf 9346855575561)) (lf 12416639143) (lf 136904298930391) (lf 3162371)) (node (node (lf 32437539397651) (lf 128658296356966) (lf 32437539397651) (lf 32437539397651)) (lf 12685090993) (lf 8265136760400524181660) (lf 3490121)) (node (lf 1026919682631073954) (lf 99740291233316286277107722) (lf 8121032777) (lf 3178869))) (node (node (node (lf 1138699) (lf 12482723875) (lf 1138699) (lf 1138699)) (lf 11879702673) (lf 981902380739747986) (lf 139104933028053)) (node (node (lf 5570207763) (lf 1876035) (lf 5570207763) (lf 5570207763)) (lf 16711622837) (lf 51133398212635) (lf 3375385)) (node (lf 14698111123) (lf 1745101) (lf 106390194929471084095537232) (lf 3490135)) (node (lf 3288670247) (lf 100344827939109294114947084) (lf 15906726091) (lf 3441021))) (node (node (node (lf 13624369291) (lf 16241279011) (lf 13624369291) (lf 13624369291)) (lf 102816485367955) (lf 14564368533) (lf 136905641238713)) (node (node (lf 46731190542357) (lf 123159664394326) (lf 46731190542357) (lf 46731190542357)) (lf 103916399583387) (lf 53332555817037) (lf 3162411)) (node (lf 121508719730843) (lf 113812943986823) (lf 1089997568963535010) (lf 3514795)) (node (lf 8560118009301034123400) (lf 12322848423038629232654) (lf 139104127639757) (lf 102264245534736)))) (node (node (node (node (lf 1204363) (lf 10201374744) (lf 1204363) (lf 1204363)) (lf 4094042157) (lf 123709085573325) (lf 1666395641519816786)) (node (node (lf 96216999387271) (lf 113261912113206) (lf 96216999387271) (lf 96216999387271)) (lf 12685090997) (lf 66526426882121) (lf 139104060407996)) (node (node (lf 1253401) (lf 136354475212896) (lf 1253401) (lf 1253401)) (lf 139100906021037) (lf 139103053766869) (lf 3350935)) (node (lf 1466531) (lf 14564270217) (lf 128108608643271) (lf 3285391))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 63227757748243) (lf 68727329415253)) (node (node (lf 82209907429036952849072136) (lf 12483076154) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 31339772715033) (lf 136904298930389) (lf 3350935)) (node (node (lf 50031738707987) (lf 133056611369066) (lf 50031738707987) (lf 50031738707987)) (lf 1540272) (lf 9298167940976408625308) (lf 3359055)) (node (lf 10846928731713944436742) (lf 129206375243915) (lf 136904835915977) (lf 3375481))) (node (node (node (lf 5033287691) (lf 14362001443) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 5973385299) (lf 9150688575524852891828)) (node (node (lf 10109185075051814354963) (lf 16912449603) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 136901614182553) (lf 12765570287405265141786) (lf 3522841)) (node (lf 120409073868947) (lf 1630279) (lf 123709890961617) (lf 3391835)) (node (lf 7046832169) (lf 13758980237) (lf 1062978719843958954) (lf 3359103))) (node (node (node (lf 42333143965709) (lf 12215238710) (lf 42333143965709) (lf 42333143965709)) (lf 133602945163411) (lf 48934106587207) (lf 136905574121656)) (node (node (lf 954862087250813074) (lf 128657222615126) (lf 954862087250813074) (lf 954862087250813074)) (lf 103366643826842) (lf 68725718605901) (lf 3309875)) (node (lf 990895282651873428) (lf 1035945575462789254) (lf 860261) (lf 3309923)) (node (lf 10994520700901422022666) (lf 13893197967) (lf 1925351) (lf 123154966773776)))) (node (node (node (node (lf 1105927) (lf 133051108442136) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 123709085573265) (lf 134706483716307)) (node (node (lf 113811198713999) (lf 12214640694) (lf 113811198713999) (lf 113811198713999)) (lf 16443220149) (lf 66526426865689) (lf 778303)) (node (node (lf 10330573028833030774792) (lf 15704342629) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 12684992669) (lf 139103322218709) (lf 3227973)) (node (lf 1417379) (lf 58829174317131) (lf 15504007335) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 128653330300956) (lf 84122371432583) (lf 84122371432583)) (lf 792729753094504590) (lf 102158438020455122562727954) (lf 112434528969722038816768052)) (node (node (lf 114910844559497) (lf 133053390143546) (lf 114910844559497) (lf 114910844559497)) (lf 66524279021593) (lf 123709622395033) (lf 3547567)) (node (node (lf 12550643867) (lf 138554706460786) (lf 12550643867) (lf 12550643867)) (lf 614467) (lf 6376087639) (lf 3490127)) (node (lf 100617059360903) (lf 1053955576194228362) (lf 1117020815994978472) (lf 3473785))) (node (node (node (lf 9597722763) (lf 15033172003) (lf 9597722763) (lf 9597722763)) (lf 32439284424723) (lf 7852466261) (lf 66528306077785)) (node (node (lf 1269907) (lf 13825253454) (lf 1269907) (lf 1269907)) (lf 33539064487963) (lf 120410684874907) (lf 3178789)) (node (lf 33537319477275) (lf 56630687948871) (lf 15101264080) (lf 3539291)) (node (lf 11879653543) (lf 15906611405) (lf 7315742765) (lf 3473791))) (node (node (node (lf 95118293082253) (lf 14362722390) (lf 95118293082253) (lf 95118293082253)) (lf 8929061900174174208146) (lf 1540282755446358086) (lf 2072701)) (node (node (lf 1253511) (lf 123159932829786) (lf 1253511) (lf 1253511)) (lf 33539064504349) (lf 53332555767837) (lf 3506487)) (node (lf 1261710) (lf 7047028807) (lf 1908965) (lf 3424615)) (node (lf 102815948431499) (lf 5436465229) (lf 1892527) (lf 133050571571216)))) (node (node (node (node (lf 9597689991) (lf 10940022812) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 1728595) (lf 134156727894194)) (node (node (lf 13892706439) (lf 133053121708086) (lf 13892706439) (lf 13892706439)) (lf 1396149973103861810) (lf 103972048106303450790821912) (lf 8658067553)) (node (node (lf 119309428007061) (lf 16643981413) (lf 119309428007061) (lf 119309428007061)) (lf 139100905906333) (lf 139103322218653) (lf 3162439)) (node (lf 1876137) (lf 58829174300683) (lf 7047274569) (lf 3359091))) (node (node (node (lf 110512261177481) (lf 1425443) (lf 110512261177481) (lf 110512261177481)) (lf 11879702701) (lf 133605361377491) (lf 136905641320661)) (node (node (lf 936845489248256140) (lf 14362001475) (lf 936845489248256140) (lf 936845489248256140)) (lf 12416639145) (lf 9150562459341049888920) (lf 3522835)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 53332555800657) (lf 3359063)) (node (lf 8486285992611741450374) (lf 6241755211) (lf 1630362445917470762) (lf 3219847))) (node (node (node (lf 10403045515) (lf 15435874339) (lf 10403045515) (lf 10403045515)) (lf 92487031301390908245950482) (lf 16443416787) (lf 13872528070710125199416)) (node (node (lf 14161240211) (lf 133054732320846) (lf 14161240211) (lf 14161240211)) (lf 11584834534455804051482) (lf 120960977551514) (lf 3309861)) (node (lf 85837127663781805736280084) (lf 98530627489893313900199942) (lf 106994141352965631956762658) (lf 3408225)) (node (lf 11879653513) (lf 44535523139655) (lf 8389500973) (lf 85771570872336))) (node (node (node (lf 918828892453707914) (lf 1876142) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852171315) (lf 14430134471) (lf 14020102025498824900668)) (node (node (lf 14429905049) (lf 128657491050586) (lf 14429905049) (lf 14429905049)) (lf 68723570860061) (lf 68725718556701) (lf 3391803)) (node (lf 53328528744465) (lf 14027399367) (lf 57731273482311) (lf 3359083)) (node (lf 129205167022219) (lf 6510223439) (lf 7315726385) (lf 10939990040))))) (node (node (node (node (node (lf 1138823) (lf 117657945423896) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 6510223433) (lf 1990771)) (node (node (lf 96216999387275) (lf 16912859260) (lf 96216999387275) (lf 96216999387275)) (lf 12416622771) (lf 53332287348809) (lf 139104597410012)) (node (node (lf 1761463) (lf 126458870415456) (lf 1761463) (lf 1761463)) (lf 12685107373) (lf 123709890977997) (lf 3326269)) (node (lf 811043) (lf 15638077641) (lf 1612345848116068390) (lf 3178861))) (node (node (node (lf 1368199) (lf 113260167282716) (lf 1368199) (lf 1368199)) (lf 97318524510375) (lf 63227623530515) (lf 68727597867123)) (node (node (lf 26939175854093) (lf 117660227125306) (lf 26939175854093) (lf 26939175854093)) (lf 101167352135846) (lf 123709622509721) (lf 3187075)) (node (node (lf 50029725442067) (lf 133056342933606) (lf 50029725442067) (lf 50029725442067)) (lf 12617973936) (lf 9298167940976811344028) (lf 3162443)) (node (lf 1368103) (lf 120410416455883) (lf 8121032745) (lf 3277173))) (node (node (node (lf 5033271307) (lf 12483584058) (lf 5033271307) (lf 5033271307)) (lf 11879686289) (lf 1089988771796639890) (lf 139104933028021)) (node (node (lf 3422773267) (lf 15435874371) (lf 3422773267) (lf 3422773267)) (lf 12416524441) (lf 12765570287955625001034) (lf 3408153)) (node (lf 12550627467) (lf 1876173) (lf 106390194929471084095537184) (lf 3539287)) (node (lf 3825541159) (lf 14027432139) (lf 15772442827) (lf 3473789))) (node (node (node (lf 15944059559947) (lf 16241680498) (lf 15944059559947) (lf 15944059559947)) (lf 133603213615283) (lf 16443482325) (lf 136905641107641)) (node (node (lf 10182981059645284720658) (lf 14362124374) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 102816351084699) (lf 68725987057755) (lf 3244331)) (node (lf 121508719730837) (lf 127008023060679) (lf 1089999767986790562) (lf 3539297)) (node (lf 1400875) (lf 14027448523) (lf 139104127639725) (lf 113259361976336)))) (node (node (node (node (lf 1335435) (lf 15369175064) (lf 1335435) (lf 1335435)) (lf 7315267629) (lf 114912858316945) (lf 1666395641519816754)) (node (node (lf 113809185431687) (lf 117659958689846) (lf 113809185431687) (lf 113809185431687)) (lf 12416622741) (lf 66526426882073) (lf 1139544861982818492)) (node (node (lf 48932092911641) (lf 138553498501216) (lf 48932092911641) (lf 48932092911641)) (lf 139100906021021) (lf 139103053766861) (lf 3547567)) (node (lf 1859747) (lf 15638012041) (lf 15638257863) (lf 3375473))) (node (node (node (lf 13745036271623) (lf 10469810204) (lf 13745036271623) (lf 13745036271623)) (lf 11879702671) (lf 63228026183699) (lf 68727329415221)) (node (node (lf 82209907429036952849055752) (lf 15369453626) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 66524279136297) (lf 123709622493337) (lf 3449251)) (node (node (lf 50031738707979) (lf 136355146301546) (lf 50031738707979) (lf 50031738707979)) (lf 1507504) (lf 6510338139) (lf 3408207)) (node (lf 100617059377319) (lf 129207314800843) (lf 136904835915945) (lf 3408249))) (node (node (node (lf 2885902347) (lf 14362632278) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 6241820755) (lf 9298262528114529304756)) (node (node (lf 1220755) (lf 117661569302606) (lf 1220755) (lf 1220755)) (lf 9150418326558640242840) (lf 121510733439179) (lf 3391773)) (node (lf 120409073868939) (lf 47834058006599) (lf 123709823844560) (lf 3440987)) (node (lf 7046897705) (lf 14832771277) (lf 1941613) (lf 3383707))) (node (node (node (lf 86321394720907) (lf 12483674170) (lf 86321394720907) (lf 86321394720907)) (lf 133603213598867) (lf 12617996333166656897094) (lf 136905573990584)) (node (node (lf 954862087519248530) (lf 133055269191766) (lf 954862087519248530) (lf 954862087519248530)) (lf 103366643761306) (lf 51133398229021) (lf 3359031)) (node (lf 990895282651873420) (lf 1646665) (lf 893029) (lf 3342691)) (node (lf 10994736873683535806474) (lf 936862535504150670) (lf 1925327) (lf 15369109520)))) (node (node (node (node (lf 2617368583) (lf 136349643374616) (lf 2617368583) (lf 2617368583)) (lf 12684992683) (lf 123709085556881) (lf 134706483716275)) (node (node (lf 11745222795) (lf 15369420854) (lf 11745222795) (lf 11745222795)) (lf 1499191) (lf 66526963769417) (lf 210015311609918)) (node (node (lf 14563877013) (lf 15705350250) (lf 14563877013) (lf 14563877013)) (lf 16980091053) (lf 123709890928797) (lf 3260741)) (node (lf 1482915) (lf 58829979623499) (lf 1044962122311188646) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 133051376877596) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 120410953392339) (lf 112434676543674628493180980)) (node (node (lf 792713258540826760) (lf 136351925076026) (lf 792713258540826760) (lf 792713258540826760)) (lf 11511308765289750364200) (lf 136904298930329) (lf 3383707)) (node (node (lf 14698127515) (lf 138555109113976) (lf 14698127515) (lf 14698127515)) (lf 680003) (lf 6376087631) (lf 3162451)) (node (lf 127005875364007) (lf 1053962173263995018) (lf 1925227) (lf 3506553))) (node (node (node (lf 10403029131) (lf 15033720928) (lf 10403029131) (lf 10403029131)) (lf 63225878470707) (lf 7852499029) (lf 66528306077753)) (node (node (lf 1466515) (lf 15369617486) (lf 1466515) (lf 1466515)) (lf 33539064422427) (lf 120960977617098) (lf 3195173)) (node (lf 51129505521691) (lf 47834057990151) (lf 1859683) (lf 3244381)) (node (lf 12416524455) (lf 14832738445) (lf 68726792478797) (lf 3506559))) (node (node (node (lf 112710479126669) (lf 14631157850) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 119311441748167) (lf 68727329366109)) (node (node (lf 1499289) (lf 14630559834) (lf 1499289) (lf 1499289)) (lf 68723570860085) (lf 68725987057741) (lf 3522871)) (node (lf 18143888220177) (lf 5973352521) (lf 1941733) (lf 3457383)) (node (lf 129205167038635) (lf 44535523155985) (lf 1695919) (lf 136349106503696)))) (node (node (node (node (lf 1122439) (lf 11678220316) (lf 1122439) (lf 1122439)) (lf 15906250925) (lf 50033618231379) (lf 134156727763122)) (node (node (lf 13892968591) (lf 136351656640566) (lf 13892968591) (lf 13892968591)) (lf 1396149973103861798) (lf 123709622509781) (lf 1056889)) (node (node (lf 119309428007049) (lf 16644874360) (lf 119309428007049) (lf 119309428007049)) (lf 9298010295745849426076) (lf 139103053717661) (lf 3211591)) (node (lf 1482925) (lf 58829979607051) (lf 7047274537) (lf 3391859))) (node (node (node (lf 110512261243017) (lf 1425571) (lf 110512261243017) (lf 110512261243017)) (lf 97318524526737) (lf 120410953375891) (lf 136905641320629)) (node (node (lf 936845489248256136) (lf 14630469699) (lf 936845489248256136) (lf 936845489248256136)) (lf 12416639129) (lf 9150593986187708924056) (lf 3178773)) (node (lf 120407060603019) (lf 1679561) (lf 53332555800609) (lf 3408215)) (node (lf 8486322021408760414342) (lf 7315497035) (lf 1630362445917274154) (lf 3375485))) (node (node (node (lf 11476787339) (lf 15436374118) (lf 11476787339) (lf 11476787339)) (lf 92487031319405306755432466) (lf 14295916693) (lf 13872528070710125068344)) (node (node (lf 14161436819) (lf 136353267253326) (lf 14161436819) (lf 14161436819)) (lf 11584834534455803985946) (lf 120410617757850) (lf 3326245)) (node (lf 85837127663781805736280076) (lf 98531217785703672605851654) (lf 106994141370980030466244642) (lf 3440993)) (node (lf 15637815465) (lf 12322848423588720623686) (lf 7315497005) (lf 10939924496))) (node (node (node (lf 1171471) (lf 15436464230) (lf 1171471) (lf 1171471)) (lf 4094107701) (lf 118761685926086) (lf 14020102025498824769596)) (node (node (lf 1499283) (lf 133055537627226) (lf 1499283) (lf 1499283)) (lf 68723570810909) (lf 68725718491165) (lf 3440955)) (node (lf 1297089471455625232) (lf 14564270279) (lf 57731273252903) (lf 3391851)) (node (lf 6862972516324592599178) (lf 53331750412305) (lf 1657395038865129552) (lf 11678187544))))) (node (node (node (node (node (lf 1204359) (lf 119856968712216) (lf 1204359) (lf 1204359)) (lf 4094009387) (lf 5436416017) (lf 64329148555347)) (node (node (lf 113809185431691) (lf 102266795671606) (lf 113809185431691) (lf 113809185431691)) (lf 12685058227) (lf 66526963769431) (lf 139104597409980)) (node (node (lf 14429905031) (lf 128657893703776) (lf 14429905031) (lf 14429905031)) (lf 12685107357) (lf 139103322218715) (lf 3211583)) (node (lf 1368227) (lf 14027399305) (lf 1612345298024710182) (lf 3244397))) (node (node (node (lf 1630343) (lf 117658213859356) (lf 1630343) (lf 1630343)) (lf 97318524510351) (lf 63228026216531) (lf 66528306159701)) (node (node (lf 26940249612303) (lf 119859250413626) (lf 26940249612303) (lf 26940249612303)) (lf 1515577) (lf 136903762043081) (lf 3293443)) (node (node (lf 50029725442059) (lf 136354877866086) (lf 50029725442059) (lf 50029725442059)) (lf 12617973936) (lf 9298167940976811278492) (lf 3244363)) (node (lf 56628540153895) (lf 129207314784459) (lf 7047028777) (lf 3309941))) (node (node (node (lf 1812062219) (lf 13825064995) (lf 1812062219) (lf 1812062219)) (lf 11879653521) (lf 1089990970819895442) (lf 9298276040563618513108)) (node (node (lf 5570256915) (lf 15704342595) (lf 5570256915) (lf 5570256915)) (lf 16711622825) (lf 12765570287955625000986) (lf 3473689)) (node (lf 14698111115) (lf 1876181) (lf 106390194929471084095471648) (lf 3211609)) (node (lf 7046766631) (lf 14832738507) (lf 15772442795) (lf 3506557))) (node (node (node (lf 24740957888523) (lf 16644333688) (lf 24740957888523) (lf 24740957888523)) (lf 102816619585683) (lf 14832803989) (lf 136904835801273)) (node (node (lf 10182981059645553156114) (lf 15369683030) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 846779546229620890) (lf 53332555816989) (lf 3309867)) (node (lf 846763051944411276) (lf 127008023109831) (lf 1876069) (lf 3162467)) (node (lf 58827831877675) (lf 14027448519) (lf 130307900154029) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 123709085573321) (lf 1666395641519685682)) (node (node (lf 11745239183) (lf 119858981978166) (lf 11745239183) (lf 11745239183)) (lf 16443187381) (lf 66526963769429) (lf 1056863)) (node (node (lf 10330573015638421438472) (lf 15435874405) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12685058205) (lf 121510733389981) (lf 3178821)) (node (lf 10773348927599370633250) (lf 1663051) (lf 15638257831) (lf 3408241))) (node (node (node (lf 22541666230281) (lf 15369207836) (lf 22541666230281) (lf 22541666230281)) (lf 11745452199) (lf 102157552558725185994768402) (lf 68727597867093)) (node (node (lf 97316511015053) (lf 126456320278586) (lf 97316511015053) (lf 97316511015053)) (lf 66524279136281) (lf 136903762026649) (lf 3482023)) (node (node (lf 10537361555) (lf 138554169589866) (lf 10537361555) (lf 10537361555)) (lf 12617973936) (lf 6510338135) (lf 3440975)) (node (lf 96218610196615) (lf 120410416439435) (lf 136904835670185) (lf 3424633))) (node (node (node (lf 5033385995) (lf 14630469667) (lf 5033385995) (lf 5033385995)) (lf 63225610018867) (lf 7852433491) (lf 9298276040562678857908)) (node (node (lf 10403094675) (lf 119860592590926) (lf 10403094675) (lf 10403094675)) (lf 1531963) (lf 121510733439131) (lf 3522845)) (node (lf 8043618171440365453450) (lf 56630151028807) (lf 15101296856) (lf 3473755)) (node (lf 7046766601) (lf 15906513101) (lf 8389501035) (lf 3408255))) (node (node (node (lf 95118293049483) (lf 1425475) (lf 95118293049483) (lf 95118293049483)) (lf 6863008549520194945170) (lf 1540282755513507922) (lf 136904768684216)) (node (node (lf 1253523) (lf 136353804124246) (lf 1253523) (lf 1253523)) (lf 102816283967642) (lf 68725718605853) (lf 3408183)) (node (lf 990895282651824268) (lf 5436416071) (lf 958565) (lf 3359079)) (node (lf 102816082665643) (lf 1712209) (lf 1925295) (lf 126453501706256)))) (node (node (node (node (lf 4764852231) (lf 138548666662936) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 123709085524113) (lf 134706483585203)) (node (node (lf 13892706443) (lf 126456051843126) (lf 13892706443) (lf 13892706443)) (lf 34638441930803) (lf 53332287234073) (lf 8658067577)) (node (node (lf 12416393353) (lf 16241279077) (lf 12416393353) (lf 12416393353)) (lf 16980091037) (lf 139103322218701) (lf 3293509)) (node (lf 1417385) (lf 58829979639883) (lf 1908841) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 136349911810076) (lf 92919001391241) (lf 92919001391241)) (lf 3288702993) (lf 133605092925651) (lf 112434676557187076642734132)) (node (node (lf 936828446616682632) (lf 138550948364346) (lf 936828446616682632) (lf 936828446616682632)) (lf 12416639157) (lf 136903761928345) (lf 3457297)) (node (lf 102814874558611) (lf 811075) (lf 6376054863) (lf 3277139)) (node (lf 127005875298439) (lf 1679437) (lf 59930564976683) (lf 3539321))) (node (node (node (lf 11476770955) (lf 1876003) (lf 11476770955) (lf 11476770955)) (lf 63225610002451) (lf 14564368595) (lf 66527500640313)) (node (node (lf 1728659) (lf 126457662455886) (lf 1728659) (lf 1728659)) (lf 34638576115739) (lf 990912328639266970) (lf 3227941)) (node (lf 85835946946058649289785356) (lf 56630151012359) (lf 63229100089443) (lf 3318163)) (node (lf 15637749927) (lf 15906480269) (lf 68726792478765) (lf 3539327))) (node (node (node (lf 112711552868493) (lf 15033811040) (lf 112711552868493) (lf 112711552868493)) (lf 3825639475) (lf 14564384979) (lf 68726792364093)) (node (node (lf 1761433) (lf 15369715802) (lf 1761433) (lf 1761433)) (lf 33539064438813) (lf 53332555702301) (lf 3211577)) (node (lf 53328528777241) (lf 7047159881) (lf 2007269) (lf 3506535)) (node (lf 102816082649227) (lf 53331750412361) (lf 128658297176238) (lf 138548129792016)))) (node (node (node (node (lf 13355786375) (lf 100066027552796) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 63227757764691) (lf 1099011914909499570)) (node (node (lf 7600842263877932630150) (lf 138550679928886) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1396149973036711974) (lf 136903762043093) (lf 8658034785)) (node (node (lf 972878684850651272) (lf 16912449637) (lf 972878684850651272) (lf 972878684850651272)) (lf 4228341815) (lf 139103053652125) (lf 3342663)) (node (lf 1876141) (lf 99739700883462732043010058) (lf 66527500755017) (lf 3424627))) (node (node (node (lf 900812294115631238) (lf 12214255651) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702697) (lf 133605092909203) (lf 139104664576213)) (node (node (lf 936845489248239752) (lf 15033172035) (lf 936845489248239752) (lf 936845489248239752)) (lf 16711622839) (lf 1794139) (lf 3277077)) (node (lf 120409073885339) (lf 1745097) (lf 53332555735073) (lf 3424599)) (node (lf 8486322024707295297670) (lf 6241787981) (lf 1630361895557480490) (lf 3391869))) (node (node (node (lf 13624270987) (lf 15704342563) (lf 13624270987) (lf 13624270987)) (lf 102816619602099) (lf 14832836821) (lf 13872528070709319761976)) (node (node (lf 15944596496403) (lf 138552290541646) (lf 15944596496403) (lf 15944596496403)) (lf 103916399648939) (lf 1810525) (lf 3227943)) (node (lf 103914386186381) (lf 98531217821732469624815622) (lf 133606435250403) (lf 3473761)) (node (lf 12416524425) (lf 12322848423588720623630) (lf 68726792233005) (lf 11678122000))) (node (node (node (lf 43431850270731) (lf 15704899690) (lf 43431850270731) (lf 43431850270731)) (lf 3825639445) (lf 1777753) (lf 14020102025498287898684)) (node (node (lf 1761427) (lf 136354072559706) (lf 1761427) (lf 1761427)) (lf 68723570745373) (lf 105180088500219139439820828) (lf 3506491)) (node (lf 319523) (lf 15638012103) (lf 56631493189671) (lf 3457387)) (node (lf 8633859947400709554314) (lf 5436465169) (lf 1657395038865129520) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178249bc43b08f9 0x14c41ee49398ada 0xcdc2c0493b87f6 0xe0c1a4493d8662) (w 0x25063e6876e927f 0x250e48285991215 0x1eba4a2c12105d5 0x1ec43c849478f62)) (q (w 0x1ec43ae49498f5e 0x25362a4894b8f5e 0x1a524a7c5990cb1 0x1eaa4a8c6b50f96) (w 0x1f343ac49538f9a 0x255e3e687ca92ab 0x15244acc6950eb2 0x16044a087aa92b7))) (q (q (w 0x1be24aec599129e 0x10243f746f98f9a 0x1c5c3ab86da92bf 0x1dd24b0c33b031e) (w 0x25962c389638d5e 0x1a544abc9570f55 0xeb426a4967929e 0x25ae1e2893e92d3)) (q (w 0x1f2c4b6c7cd0f19 0x1034208834892df 0x1c4c3d487868823 0x1a523c3c33b0bc2) (w 0x5ec2a449718faa 0x9b400849738812 0x1ee437449758316 0x25de147864e8dd3)))) (q (q (q (w 0x1a5c31882f50cf5 0x17f44b6876e92f3 0x197c4a485fe92f7 0x25f634b85cf0b32) (w 0x9ba4a2c2f11289 0x85c343497f850a 0x115c4b54981842a 0x136c26c854f0aa2)) (q (w 0x1d543d487129307 0x68a27fc4ff0676 0x12d408f49858582 0x1efc3e0875a930f) (w 0x262e07b88729313 0x263607a80f71119 0x424c7c09d02e5 0x2744454991909a))) (q (q (w 0x254008499390d6 0x265e4358841132b 0x266643489951109 0x1d824cdc6b50f79) (w 0x1e54398499d8ec6 0x19c24d0c7d3133f 0x15dc48e82c9096a 0x1d8c39949a38ae6)) (q (w 0x1bc635686f08e67 0x1d643a4c7cd0e91 0x1bee3e086fa934b 0x1ef2428c8510021) (w 0x21a400849a78e92 0x26ae42a80109353 0xc724d6c8450021 0x26be194832d0432))))) (q (q (q (q (w 0x144c4d8c40f0691 0x26ce2a785530a2e 0x1a524d8c5051361 0x102c2a849b58fa2) (w 0x145c2898348936f 0x1a2c10e832a9373 0xb144c249bb862a 0x14341d284da930b)) (q (w 0x14d429b88e0937b 0x27062838982937f 0x270e298853711c5 0x424e2c40b0691) (w 0x27261a489c790b2 0x272e0a181470021 0x14d429b884d11c2 0x273e12582da939b))) (q (q (w 0x1a12379c6b10de5 0x25ac4e8c5750aee 0x274e283855109aa 0x1cea4eac7b10e7d) (w 0x27663d589d78f9a 0x192c4edc3cf0d09 0x210400849dd8692 0x27863ca87d293bf)) (q (w 0xf8423889d50e5d 0x279611d832a93c7 0x14341a449e7862a 0x2234243889c93d3) (w 0x275c3ac49eb9122 0x27be3e087be93db 0x21cc181823f0345 0x86445288e7109a)))) (q (q (q (w 0x2484434898493e3 0x68a4f9c3050612 0x21a444289f58476 0xc144c249f79242) (w 0x210644388951082 0x22b44c2823b10d9 0x8fc44249f9908a 0x21340d149f793ee)) (q (w 0x1c3c19d49fb91ce 0x6240c582e893fb 0x15d42bb868693ff 0x26164ff89851403) (w 0x21a649088690345 0x261616082c5130a 0x68c4ffc3150655 0x211445689f9116e))) (q (q (w 0x25d2501c2c1058a 0x1aac36e4a05828a 0x2540b946ab831e 0x281e31c866c8dbb) (w 0x186a4fac23f13e9 0xbaa504c5710aee 0xc241944a0b8612 0x25c04a8870941b)) (q (w 0x5140a08850941f 0x5040084a118292 0x1bec3774a13828a 0x285e31c861a942b) (w 0x265250cc99b0e55 0x151a4cac17301fe 0x1f343954a1b8a5e 0x1d2a50fc759143b)))))) (q (q (q (q (q (w 0x288e39e8a218f82 0x19a24c3c2c9130d 0x1a844854a258c72 0x27d44ff4a278d3a) (w 0x240c48688770346 0x7740d1485590aa 0x864336866f0526 0x28a61e3855093ff)) (q (w 0x28ae0c3818b0549 0x194425a89a313fe 0x268e15e8329065a 0xa44233816501d9) (w 0x27fe14382a482cb 0x28b651589f50456 0x27d2517c0cd02c9 0x27fe51581b513fe))) (q (q (w 0x23e2515c3af09a9 0x28ce4928a31884e 0x4251ac83d0021 0x15dc30c4a379092) (w 0x61c0dd4a398ae2 0x28ee3b187d48377 0x28f6181825f05d1 0x28fe2b985770cd5)) (q (w 0x220a357c6af0f25 0x23ca3c9c873090e 0x2906415890d09de 0x197a3bdc7cd0ef5) (w 0x29162fe8a439292 0x291e0cb819d0599 0x1bf43cfc7b10f3d 0x15c02e80b48dfb)))) (q (q (q (w 0x29263e6879a80af 0x136426e83c70765 0x29363e086ee9497 0x19f43cdc99b0f35) (w 0x293e145831c9337 0x1f0a528c7ab0cbd 0x1ab63d7867d0d5a 0x294e08180ff0021)) (q (w 0x1a3c2e785991489 0xa1414582ea948b 0x295e4f787ac94ab 0x23ca52cc1d913f5) (w 0x1a8a52dc8d10a6a 0xc3698a5d8f72 0x189c32e4a5f831e 0x298e3e0879c94c3))) (q (q (w 0x1dc63ce87c10ee1 0x1a8e35286a30005 0x1a9608080fd0021 0x183a3cec9ef0f1d) (w 0x50c4d54a658c4a 0x29a6109820094cf 0x1362535c31d064d 0x14c44674a6d8292)) (q (w 0x1c0252dca5b0a5a 0x15c42b146b38d66 0x1be43de4563831a 0x19e2380c2db0df3) (w 0x14bc4664a6f89f2 0x166432f4a7191a2 0x29d6311860c94e7 0x1a124b6c96d0e55))))) (q (q (q (q (w 0x10243014a778c46 0x290c3014a798b32 0x27a628589e89487 0x270c5384a7b89aa) (w 0x29c6230864a9387 0x29f630585cd14ed 0x27a253fc14b09b1 0x1dfa540c4d506c2)) (q (w 0xa4c342477f8f2a 0xa4c3254a838d16 0xb6a542c68b0d0a 0x1f043be4a8784aa) (w 0x26ac2988a368efb 0x2a2e12380b49513 0x1cd2546c4650d15 0x2a3e38787358f72))) (q (q (w 0x1c3c392c7b90e49 0x26c2548c33b073e 0x27451a49b18a06 0xe2c05f4a938136) (w 0x2a5e1848688952b 0x19fa54cc2350c01 0x275c3c64a9b8b9e 0x2a7e327861a953b)) (q (w 0x1542550c28f0d19 0x10ec26e4aa392d6 0x2a9e2e78600954b 0xd22554c7b10ee5) (w 0x141426a4aab8a0a 0x2abe28184d4955b 0x1caa558c45f0691 0x11841a4472b92a6)))) (q (q (q (w 0x11841c5834892a7 0x127425083489567 0x2ade2588348956b 0x13623a5ca4d0e95) (w 0x11641a44a4d878e 0x19bc147864c9573 0x140c5554abb8cd2 0x2afe3e0873c957b)) (q (w 0x183a560c48d0cb9 0x1a3c12a82fb1336 0x29f653e85b89337 0x2b0e2cb86230cd1) (w 0x16c2562c5970cdd 0x2b1e334866d03c2 0xfb2564c1dd0cdd 0x2b2e4e58171004e))) (q (q (w 0x103c2fa887b0691 0x135428284dd1596 0xfb420789c89597 0x137426a81710a0a) (w 0x271620789c4959b 0x14144e4837d1599 0x21644e285510aa6 0x2b2c004800d001e)) (q (w 0x50c51a4aaf955e 0x2b2e04d809d012e 0x2b36209809107d9 0x28d23fdc7fb0021) (w 0x214429a8a370bea 0x9bc30d4acf81fe 0x111c0d085710aee 0x103c20584590692))))))) (q (q (q (q (q (q (w 0x11ec23b83ed0a9e 0x154c1f3847c88f7 0x2b4643d89c487cf 0xf9c23c849d07da) (w 0x5cc0318a1308f6 0x3fc08285f5012e 0x14d447b447b801a 0x18844ee4ad391aa)) (q (w 0x1a14345829304de 0x23ec522890115ab 0x17cc2f7856111f2 0x201c47f82af10ea) (w 0xf3c1f78535111e 0x2b5446f4ad78692 0x235c2b088d9148a 0xf3c1f785f30bde))) (q (q (w 0xcaa56ac8dd0692 0x92456cc32d0516 0x180a56dc199033a 0x2b544384add8f22) (w 0x222c40188dd055e 0x2b4c0068a1315ae 0x2b5e29a887495ab 0x2b540b98995141e)) (q (w 0x3fc07b81050a96 0x11ec251847f001a 0x2b562508acf093a 0x17bc47c8a4511f5) (w 0x14d41ff88750be6 0x91c02080b6948b 0x1c3a56fc0830176 0x1c3e19d800314ba)))) (q (q (q (w 0x38c06f8031005a 0x1fa252ec1110226 0x23fc48082af148a 0x291629a888f100e) (w 0x236a52ec17514b9 0x92c31186250c3a 0x1bb43da829b0cba 0x1b0c36486b50d62)) (q (w 0x209446f82af14ba 0x222c40187e511ba 0x291442388b911a6 0x26e428c83d515be) (w 0xd241db8ad50aa2 0x11fc251849d0942 0x3dc08286930d1e 0x2b3c23d8ad30086))) (q (q (w 0x17cc56b88708d63 0x154c23e837b06d2 0x1ac6567847b0d62 0x25fc13782870651) (w 0x17cc2f785608d6b 0x9341298a5e8d93 0x186c36488748ddb 0x193a522c5350d6a)) (q (w 0x68a56ac6830526 0xca4523828f03b2 0x291456bcad50656 0xc4c0b34a458ca2) (w 0x3ac0d1813100de 0x18e431e82c70a52 0x2b8600686690cde 0x2b8e46e853511fd))))) (q (q (q (q (w 0xa14572c6c90c35 0x76452382cd0492 0x2b92573c32b0652 0x186a572cadb050e) (w 0x26543648a130d6a 0xc241838528932b 0x2ba4522887095d3 0x2b8c56b8ae7132a)) (q (w 0xd2420b838515c2 0x153c22c83cd088e 0x2b4c35884770aa6 0x3fc567800d08f6) (w 0x153a23dc10501ee 0x64400846b188b2 0x265629a88708323 0x291626784770a9d))) (q (q (w 0x1894177899b1089 0x62c432881b10ce 0x444ef89a90312 0xca40ec82cc908b) (w 0x864196499b8656 0xbbc4cd831d148e 0x20c02e8adb04e2 0x5cc422800d012a)) (q (w 0x19a42bb8aba908b 0x15cc1c28348959f 0x141c2828845159e 0x154c2a784df0a12) (w 0x291408280f708ee 0x106c21d8435087a 0x20c0b9484588f6 0x27240a38419148b)))) (q (q (q (w 0x11f41f380ff06f6 0x2b4e28285030aa6 0x13740b9805f14a5 0x2b4c55a88591396) (w 0x2b4e23d88450a0a 0x50c1c1849d1391 0x15442a783c500c6 0x211456984d509b2)) (q (w 0x153a23dc10308f6 0x12ec422c553079a 0x2332569c33d0686 0x26fe4df88cf0a66) (w 0xd2423085e90d09 0xed41f28a2895af 0x17d44394a298bda 0x21d2570c47b137e))) (q (q (w 0x26fc57085330bea 0x34c0b94ae188f6 0x239c29b88d495c7 0x21c429b887295cf) (w 0x2bb61d985ef15d7 0x137426c83c707d6 0x2c0a1817301ae 0x153a577cae108f6)) (q (w 0xbba578c55112d6 0xaec1944af384d2 0xbb257ac1a3063a 0x283c51b4af7860a) (w 0x2bbc010853715f3 0x2bf610c832895f7 0x2544394aff865a 0x2bbc0108afb1322)))))) (q (q (q (q (q (w 0xe0c2a74afb88f6 0x11843424b018aa2 0x2bfc0ee82489607 0x1352582c32d0cd6) (w 0x12c454f4b0788ae 0x27240c5818d10b2 0x111428385050022 0x2abc2a8855308ae)) (q (w 0xfa404b809b15b6 0x2bec2fa809107d6 0xfa65778ae108f6 0xfae26884cf155d) (w 0xf94557845715a1 0x17d41f585510a9e 0xfae57083e902e6 0x216646c853711d5))) (q (q (w 0x18f433289f50659 0x1b2435a8ad30c36 0x21244fac10101e6 0x21344fa4a9f946e) (w 0x51c54f8537139a 0x11141f481730292 0x2b8422b834915de 0x2b9c2a8854f0706)) (q (w 0x1354575847b07d6 0x2b841f58551078a 0x2bb426a49f588f6 0xe0c4fa834908ae) (w 0x5cc0a385510a9e 0xfac5738ae107d2 0x1ad431049f588f6 0x212454fc1010d92)))) (q (q (q (w 0x213454f4849946e 0x2b9c4248537139a 0x19fc12a87009093 0xbec2e7888d0e03) (w 0x23c445288ed0202 0x1a3c29b89cd104e 0x222a426c1210d26 0x40417d85cf0e02)) (q (w 0x228c41288df11b6 0x2164424884d146e 0x141c2678aeb0bde 0x4d41f589f509be) (w 0x5cc09081470292 0x11ec5708aef07d2 0x209a1f4c6930d1e 0x21d21f5c8e10252))) (q (q (w 0x158223dc8730a66 0xec1a445618ae2 0x14c443b403b8336 0x35c084468f90e2) (w 0x149a380c4dd154a 0x1522292c5250686 0x1d8c3cb45278812 0x14341d384da9093)) (q (w 0x21662328618909b 0x1a224e6c43909b2 0x78433649f58a0e 0x1a244424a9f8cd2) (w 0x293652684dc955f 0x1542568c2690c41 0x255c32e4ae1882a 0x2b9e31289578d2a))))) (q (q (q (q (w 0x1f3a576c9590a89 0x1a542628aef9442 0xbc159811295f7 0x131c3a5829a9613) (w 0x1d2e18f842704aa 0x2c2e1c883990e1d 0x136426a80630765 0x16fc16c8610961b)) (q (w 0x13742e482ee85b3 0x287c2a145c98292 0x16e2587c3fb07be 0xe040204b118b9e) (w 0x27b42a4401f803e 0x1074387438188e2 0x12b41a449ed8852 0x12ac55b4b138966))) (q (q (w 0x188431e826e956f 0xa4c1744b158c32 0x253432f4b178512 0x1024a6c5990932) (w 0x6e05f80bb0036 0x93e20f824f12c1 0x151258cc4e50991 0x1d8258dc4c7134a)) (q (w 0x10142fe48499092 0x4d40b94b1d8b36 0x1bce3798742963f 0x17f2590c2c70345) (w 0x4c440e4b2387f6 0x91c1964b2582ee 0x2ca60e981ba964f 0x1d0a595c3170651)))) (q (q (q (w 0x1a5251dc6951476 0x13e45764b2d8f9e 0x2214186881c965f 0x2abc598c4e509ce) (w 0x13945764b3389ca 0x2cce26f8b32966b 0x1f3a59bc3070651 0x1a543e7c7bf0f82)) (q (w 0xcea59dc6791673 0x2afc23847198e32 0x139433c8abf8f7e 0x2cf6311863f110a) (w 0x2cfe3e6873b08e1 0x27843ba4b418eb2 0x16642c089e18d2a 0x2d161f7854c9687))) (q (q (w 0x18624bdc97b0b01 0x2d262308b478b82 0x25542a14b4b88fa 0x18ec5a349558f96) (w 0x2d3e3b18742969b 0x1f3e34a87cf0cfd 0x14d41a98b3d168d 0x7ec4ba4b3d8b9a)) (q (w 0x21cc3c98b3c96a3 0x2d56232854e96a7 0x21dc5a38b5788c2 0xda45a58b4d16a6) (w 0x21f443a85ed10e2 0x2d361f783dc9697 0x272a5a9c6b30fad 0x2d2c26e8b59907a)))))))) (q (q (q (q (q (q (q (w 0x25242fe4b4b8b86 0x2d6e43e8599129e 0x2d7618f830910d9 0x1bd25afc86b0d2a) (w 0xa6c3eb86f58e1a 0x2d8e1578b618d2a 0x1f3a5b2c2fb1039 0x9c23e4b6785f6)) (q (w 0x21c25a4cb4916d3 0x2cf659e8b6b8bda 0x21f459e8b5710ed 0x2d2c5a48873168e) (w 0x21ec5634b3d90ea 0x2d2c5a487930c76 0x11fc5aa4b4988fe 0x2cf45a48877168e))) (q (q (w 0x2d2617d82da967b 0x2cf426a8465168d 0x2d1e1fd8b5a967b 0x150a2e1c5c31679) (w 0x1d3259ec5fd1092 0x2d2e26487af0f62 0xbc417d82e910d9 0x2db623f854e96ab)) (q (w 0x21da2e1c5eb0b85 0x21ec56386a1156e 0x18ec30c855f16df 0xd0c2e1869d1106) (w 0x165c23f866e8b87 0x21c41fd85fd0a86 0x11f25b8c2c70bda 0x11fc1b4cb6906d2)))) (q (q (q (w 0x17b443883fb0a86 0x8d405d87de96e7 0x1804053c07d014e 0xd4c1fd83e10a8e) (w 0x2dcc43985ed10e2 0x1f043ad872d0f1e 0x186431186790f7e 0x170443e88850d32)) (q (w 0x14b41eb83cf0b9a 0xd242f1888509ca 0x2c825b9c87b0b86 0x2cf42cb866b050a) (w 0x21ec41e8ac708fe 0x2dd62518ac69643 0x21da5bbc4a30a99 0xf4c1e78b730aa2))) (q (q (w 0x2dce2e1887b0692 0x2de615280250375 0x21d25bdc59712f5 0xf4c1e48b7309aa) (w 0x170e43d85c30692 0x13943c983fb1679 0x17ac2e14b738d32 0x1a8430b8b208b87)) (q (w 0x1d6c3c78b709643 0x19e40d187bf0f82 0x21ec41e86230c7a 0x2c8430d47bf8d42) (w 0x21c41fd87bf0b82 0x1efe2e185cd0bda 0x1efa590c9a50a8d 0x178c2f3888509ca))))) (q (q (q (q (w 0x116c56347bf8a5a 0x1efc1a4845716e3 0x1ff23dfc5c310f6 0x11a424c8b7d9316) (w 0xfec5b98b3d16ff 0x1a8429685ed10e2 0x178c44284e51106 0x1efc44185990b9a)) (q (w 0x11b25b9c87d10ee 0xfec1a985fd153a 0x1e4c54ecb6b0d42 0x2dcc1a4843710e6) (w 0x21ec3df88830b32 0x21f42e1841b0b9a 0xf823dfc8770a5a 0x1cbc2a48601014e))) (q (q (w 0x1f343d887590f1a 0x14bc236873b0e7e 0x15745bd40a787f6 0x1d5c165876b0cde) (w 0xcec31e87170346 0x12242408ac70ffa 0xd4c053847f090a 0x21bc2f6887107f6)) (q (w 0x21ec43c883d1076 0x106c2e685b50c0a 0x10ec439887d0b86 0xf5c2f383cf076e) (w 0xd242f188850d36 0x170c3df88750872 0x2a72053c87710f6 0x29c44187930b32)))) (q (q (q (w 0x21d421d88730a5e 0x106c2e688770f7e 0x21b2053c87d0b86 0xf3c2a843d78292) (w 0x2dc23dfc3d30bcf 0x1a5254ec349156e 0x1efc053496f92de 0x1ac622b86b08f7f)) (q (w 0x170c43d87bf0692 0x16642c040a7814e 0x1d744ea846e8b87 0x2dc615d82a48f7f) (w 0x2dce31e82610c35 0x19e2389c7130675 0x29a5bdc5fd0f3a 0xeac2e540a78bd6))) (q (q (w 0x2c54081801116a2 0x1884053883d020a 0x1f7a1d5c62101aa 0x7741964b1594ba) (w 0x68c163866b16a3 0x21b41328a0515ee 0x20f443d886b063e 0x1f5434a8615020a)) (q (w 0x13942a187610ec6 0x1c40b34b818a5a 0xbc45aa881d0262 0x188c31e867d01d6) (w 0x1d8c3e38b810c3a 0x14b427285430ec2 0x2d7a038c83d0022 0x1d8c3ea8b81820a)))))) (q (q (q (q (q (w 0x1a1c26f85430ec2 0x1c444286390d0a 0xeac2e3852d014e 0x12a423f887b0692) (w 0x17b443883fb06d2 0xeae41e8a5280e3 0x1c607f8071000a 0x1a525c1c6390d09)) (q (w 0xf5a5c2c5390d1e 0x41c4e543d7863e 0x20f45c283d710d6 0x150c3b087630faa) (w 0x1a3c1b483fb08fe 0x135426f85ed10e2 0x1c443a8a4d074e 0x1c643d83490a72))) (q (q (w 0x128c083c5ed06d1 0x2e0a038c07110ee 0x1a8444288771372 0x150a5c2c87b0d32) (w 0xd4c1fd8b419682 0x21f423f85ed10e2 0x11ca5c3c8730a5e 0x15742c381a913da)) (q (w 0xcec38b87570ed6 0x24ec24284810732 0x1cfc3b987310a86 0x1f343d887950eb2) (w 0x14bc3e587d10fa6 0x2d025c4c3fb06a6 0xfec1a98b418a5e 0xcb40ee85b09717)))) (q (q (q (w 0x12243fe82c90cde 0x2e1c2f688711716 0x1394439887d10f6 0x272c01980b6970f) (w 0x5e403e87fd0fbe 0x150c50d83e10912 0x1f343ca87590e62 0x14bc41e87cb0fa6)) (q (w 0x21c41a983fb0d2a 0xf541e6881d0bda 0xf5c26a84df0a1e 0x2e1c43a8a4d074e) (w 0x21cc43d83490a5e 0x11c2019c86b10fa 0x154a287c7b10e7e 0x137c2a7473188fe))) (q (q (w 0x272e23f88448f97 0x1ec439f835308e2 0xd2443e86950fa2 0x745094a1b90f6) (w 0x18825c3c173016e 0x20c4ba82ef0b8e 0xf545c3802102e2 0xfbc1ff85510fbe)) (q (w 0xc41bc4b8d907a 0x131c00989ed0b36 0x2e1c0908a130fbe 0xf7403e839902e6) (w 0x1c84397874d07c2 0x1cec39f87cd0f62 0x154c25a87fd08e2 0x21bc26f83d5079a))))) (q (q (q (q (w 0xedc43c883d1076 0x166c2c2472186a6 0x2974263829913da 0x484099881d09de) (w 0x1f403f808102e6 0x1ddc397874d07c2 0x1f343b187b10d86 0x11c439d87430e7e)) (q (w 0x2b8425a87df0ffa 0x20ec43787210a9e 0x21b41a983b710f2 0x21b45c689cb063e) (w 0xd2443e8a1b063e 0x2bac438886b10e6 0x21ec01988770bda 0xa660538b8500e2))) (q (q (w 0x21d4390c3a71559 0xcc43b82990e7f 0x2e14038887b0692 0x2e245af4033814e) (w 0x21d423d887710e2 0x137c4f485170bda 0x221431c8b830d0e 0x20ec437886b0066)) (q (w 0xedc2da860510f2 0x1c4439887b0692 0xce43e80a7170a 0x1ff20ebc1d70b61) (w 0x21c45c5848901ea 0x21f40538b850bda 0x1a9214cc4e510e6 0xd24526883d028e)))) (q (q (q (w 0x1c414c887510f6 0xa6601980a7170a 0x154250dc47f08e1 0x2db42364aad87de) (w 0xbbc0a286a496bf 0x2e1e56882690b8e 0x2e2631e82610c39 0x2e1c15f8aff15e9)) (q (w 0x14645c4887b107a 0x2afc33e4af58ce6 0xca458282f10c46 0x154423f8415057e) (w 0x29c5c28af50a9e 0x4c40758168957f 0x12d41e886a501fa 0x13bc40e854f0aa2))) (q (q (w 0xd2441e8abf09be 0xd4c57580331712 0xa6443b85ed10e2 0x2e14038887310f6) (w 0x21dc39f887d014e 0xce43d83490532 0x17b443b8b8b10e1 0x2b1c26f851708fe)) (q (w 0xcc44286391706 0x21cc43d834910fa 0xce0538b8500e2 0xd3c038c7170675) (w 0x155436d85810eae 0x18c40e48619031e 0x197c30186230c5e 0x1ed43bb8797129e))))))) (q (q (q (q (q (q (w 0x150c2ed87610ec6 0xfec2cc869d167a 0x21d41d384d48533 0x11fc14c84df09ca) (w 0x17b4438868f06d2 0x21e441d886f10ee 0x21ec1a483b710fa 0x1862352c0331106)) (q (w 0x1d8631187178aaa 0x186431082890c9d 0x2bd6082886a957f 0x1f7c1838a5d1039) (w 0x284c0fd8a4505da 0x1b2c34a831f10da 0x1edc3d8870d0fa2 0x21ac157865f0f5e))) (q (q (w 0x40c52981050086 0x20f441d886f0a6a 0x220c2cc869d10f2 0x12943fe873f10fa) (w 0x17b4438836908fe 0x21ec1a483b70d4a 0xa645b541fb8066 0x20ec437879309ca)) (q (w 0x21f444183b710f2 0x21ca352c8730a66 0x1dd43ca87411436 0x21f444185990b02) (w 0x17b44388353108a 0xd2429986a510ee 0x19cc55f855510fa 0x7ec439887b0066)))) (q (q (q (w 0x2bac3c982988d4b 0x14142f6887710e2 0x21d41d384d509be 0x20ec43781fb0d4a) (w 0xd241db887d10f2 0x7ee019888310f6 0x17843d8820d15b9 0x19645a387850f5e)) (q (w 0x18643b386230f72 0x20ec43785550aba 0x1a742da860510f2 0x17861fd887d0b32) (w 0x1d642a184df0d09 0x25743b786230f9a 0x21f42cc869d0b02 0x12f2352c3fb0a5a))) (q (q (w 0x17b41b4873f81ee 0x1f445c0495d8066 0x11fc32c87af0f62 0x17b443883690a6a) (w 0x26e4342868b0c46 0x1a7443d80a712ba 0x21f401988830b32 0x29ea3d7c1fb110a)) (q (w 0x178435247d1874e 0x1e4c2f6887106a6 0x220c1db887d014e 0x22143e8887310ea) (w 0x2cfc3d545e190f6 0x220c2cc869d0cb2 0xd4c3118b6d10e6 0x17b44dc88710d0a))))) (q (q (q (q (w 0x21cc23d85e110ee 0x22143e888750f5e 0xd2443e80a703f6 0x1e1a019c03310f6) (w 0x255434a41fb841a 0x1e1e547833a8bc3 0x2e2a3d7c49f020d 0x2e0c44287d189ca)) (q (w 0x2dbc563847f08be 0x29c43d85ed10e2 0x255631d834310fa 0x21ca3a8c7630ea1) (w 0x2b1a4aac87712aa 0x21ec3d78955156e 0x1ebe019863b0686 0x1714563845f09a9))) (q (q (w 0x25760a684dc92ab 0x21d2509cb530d29 0x186443d87af12aa 0x21c23d7c0330c76) (w 0x21cc3c985ed0fa2 0x118443e87af020e 0x41e019863f110a 0x21f24aacb4310f9)) (q (w 0x1cac4a74a1b92ce 0x21cc3c983531276 0xe3c1d6887106d2 0x220c083887509aa) (w 0x1184311887d0f5e 0x21da083c03308ca 0x119423081070a9e 0x176459e41078066)))) (q (q (q (w 0x166443a84e50532 0x21bc2e284d507f6 0x17b443888791076 0x1ebc441849d10ee) (w 0x221423f861910fa 0x41c019845f0d0a 0x1d042384299814e 0x16642c087750f2a)) (q (w 0x17b443883530e57 0x11fc30c855510fa 0x1ebc441829910e6 0x1e4c3e84299820e) (w 0x1cac43e47d190e6 0x294e18f886c8e57 0x3d45028a7b90d6 0xf8403e817301e6))) (q (q (w 0x12343fe855307de 0x1a543e888770e56 0x1cbc3ba87950fa6 0x16642c087730f62) (w 0x220c43e887306a6 0x21dc3c986a48e57 0x1cac44286850a26 0x18642aa861d1106)) (q (w 0x17b4438887306a6 0xfec2a146a590fa 0x140c43b87930e57 0x1a9443a84d509be) (w 0x16043b787cd0eb2 0xda4439859906a6 0x29c2f685c510e2 0x1ebc441803310fa)))))) (q (q (q (q (q (w 0xa6408386190aaa 0x2bac24e8368820f 0x41c2f682998d1e 0x284c16d41078066) (w 0x1a962e1887c8d1f 0x18fc397c5130d09 0x1a7c44288770edf 0x1a1444247738d2e)) (q (w 0x1f4626f84e50f63 0x1ebc4418773020d 0x131a019c0a70066 0x154a083c69515de) (w 0x1ebe2a8877388be 0x21aa502c50312d1 0xc1c1754a1396ba 0x26e43424a8f8266))) (q (q (w 0x2bbe1a983dc95bb 0x7f259fc3531275 0x11f216fc2df042a 0x17ac019436786ce) (w 0x110a5a1c6b10067 0x11dc2a94b4781ae 0xd242828b47079a 0x2d4e019887b1686)) (q (w 0x2d4c2a784770065 0x2d0e0198b43168e 0x1dd43ca874116bd 0x21cc57583530d4a) (w 0x106c5a98b430876 0x15542f6887110fa 0xafc43546a58066 0x1a545a9c3d70eeb)))) (q (q (q (w 0x19ac5a3850509b6 0x1f543bb85810b2e 0xd4c23687430ec6 0x11fc22b887315d6) (w 0x220c5638b75153a 0x2b7444286990d4a 0x21ec2aa86130b8a 0x21f4019841b014e)) (q (w 0x1a522e2c5ed10e2 0x276423646a59342 0x1dde09082ee8e87 0x21123eac8450691) (w 0x84c19549a188ee 0x20f417282df03fa 0x14142a742df80c2 0x199401282a493b3))) (q (q (w 0x1f343d5894f1106 0x276423f846d0e76 0x188c1a983d710d6 0x1f3651d846c8e77) (w 0x186c39d89d908fe 0x136c030801105be 0xd4c1d385050b96 0x11044398aeb0692)) (q (w 0x20f45a1843b0872 0xcc20d80a710f6 0x17142f6887110fa 0x171634e888285bf) (w 0x29c16f873b970a 0x20f615f866c85bf 0x9ca2b0c18d0ac1 0x61c0dc42738316))))) (q (q (q (q (w 0x6fe0c381be8373 0x192a323c5770c8d 0x15dc326464b8aee 0x15960c685648c9b) (w 0x7f2138c18b04e1 0x62410041fd8312 0x7fe0c481fe8403 0x19220dec1870379)) (q (w 0x62c13746498aee 0x25de2bb897684df 0x17a2327c5770c9d 0x15cc2d845e98aea) (w 0x16ce2b985b28b63 0x2a4a4bfc18b12fd 0x15dc55949d9812e 0x29c62bb8a709477))) (q (q (w 0x1b22534c18914d1 0x119456a46c9831a 0x7b60c081ec9527 0x18d24a7c69d129d) (w 0xcc41af46358ade 0xe8e19983a286bf 0xe7a1d0c3330741 0x15ac2d4439f8666)) (q (w 0x18de2b786368b53 0x972319c56f0c65 0x60c12d425d8306 0x9660c1825884b7) (w 0x10ca0d5c17f0355 0xcd42174433866a 0x10c619a8430885f 0xd720f5c18103d5)))) (q (q (q (w 0xcc41ad435d8662 0x156e0c2855a86b7 0x15722acc1850ab1 0xaf4420455d830a) (w 0x2a762968b189083 0x26124b9c6a112e5 0x62c35a498593e6 0x149e35085268d6b)) (q (w 0x2c3a4f9c32313fd 0x14542a749ff8d42 0xe0629783809567 0x2cd256ac3331615) (w 0xcd44f64b0b8a5a 0x2c3e3508b3c93db 0x253258cc52d1635 0x27444ee494d8d3e))) (q (q (w 0x2b960ca8ae493bb 0xa127c335049d 0x1aa400146a78d4e 0x32e35d80ca8007) (w 0x63a354c6d3031d 0x1b5c0c746bb8daa 0x1b5636c818e8da7 0x7420c7c6db031d)) (q (w 0x1c1c19041d18dc2 0xc8638483208daf 0xcea36cc7110675 0x1c8c1bc433b8e2a) (w 0xf0e39483c286f3 0x1a5236dc7d70d29 0x1f0436646958fa6 0x1ade3ca86b68d9b))))))))) (q (q (q (q (q (q (q (q (w 0x1ae21bcc76306f1 0x1c3436546b98e1a 0x1b3e38686ce8d97 0x742065c70d0195) (w 0x1ee43b341d18e1a 0x1c1e3dc871a8dc3 0x1aea371c7b90dc5 0x1eec36c46bb8f76)) (q (w 0x1c263d487688db3 0x1b4a36fc7a90dbd 0x1ea438946d38f52 0x1b563c586d48e1b) (w 0x1b0219dc78b0675 0x1d5c35346c18eae 0x1c63ab80708d4f 0xa382c70b0e09))) (q (q (w 0x61c00840038e16 0x6560ca8010830f 0x420c6c18d0021 0x62c00841898312) (w 0x64e0c980108317 0x42385c85d0021 0x206c008471190ca 0x1c5643380108e27)) (q (w 0x4238dc8610021 0x240d140118fba 0x3600681a28013 0x156a007c00f0345) (w 0xcdc2ac41a3866e 0x156e19b855c8ab3 0x15620d1c5690345 0x15a42ad45598ad2)))) (q (q (q (w 0x15762b885648ab7 0x2a4a2b2c5710d91 0xf3c2f446c98aee 0x1ca61918a2c8e47) (w 0x2c2a3abc53113fd 0x14cc3a547638d36 0x1d9e1498ae48e97 0x1c2127c183049d)) (q (w 0x253a245c48b0906 0x1dac2ad47438e86 0xb7e2f582de8ed3 0x18623c5c39715dd) (w 0x1e5616f856116ae 0x1e523d4c4570a9d 0x1ac643d83490d62 0x1dd23caca210e59))) (q (q (w 0x4a45a447b9863e 0x1f0618f8af48f77 0x18623e9c2a112fd 0x186a3ebc2df0ac2) (w 0x268422147dd81ba 0x1f5c1a185610fba 0x62a3ebc2df0d62 0x110a40dc00d0012)) (q (w 0x29ca3eec6190fba 0x2cb242ec9510f56 0xe5c57d48619442 0x219e42286b090cb) (w 0x15444d0c40b0bed 0x102c4ca8a1a93ff 0x2afc28b89fe932b 0x1ac41a1856110f6))))) (q (q (q (q (w 0x16844b04a2d85be 0x84084459f8b3e 0x9b417085a182e6 0x2bfc194831d04d2) (w 0x128c25a86650a32 0x18e431e884513fe 0xb7c35885610c42 0x2ca2516c7d7145a)) (q (w 0xcb41528a938202 0x2b96436831f10d6 0x1464577cb650cf9 0x1840ff4afb89be) (w 0xbac174819d1617 0x2c6e4dc86c90c9e 0x26e458d897715c9 0x7fa594c55110f6))) (q (q (w 0x2cd617782eb042a 0x110c572800b01b6 0x219c59484a30cca 0x1ac41a182df1342) (w 0x26863eb8a2d0c2e 0x131a572c87b1635 0x18024a2c67d128a 0xb542de4b1b92de)) (q (w 0x1df433d84cb1653 0x254459687bd1442 0xd0c16f8ae4967b 0x265451685510c2e) (w 0x219c23f89a11106 0x1ac443a87d70c46 0x254423b847a95cb 0x26e44428afb0f7a)))) (q (q (q (w 0x2b94436855110f6 0x21d43588883132a 0x26843eb8a2d0c46 0x11ba4cac86708fe) (w 0x11ec572c971169e 0x11fc4ca84a310e6 0x28b420d89a110ce 0x265634c888490cf)) (q (w 0x1baa4d0c5c50c72 0x268443346a78d4e 0xf142a846eb8fae 0x141416f89fe8faf) (w 0x1cea358c6eb0d62 0x4cc0b546eb879e 0x251c32f4867860e 0x1324194874d054e))) (q (q (w 0x260a3a6c12105c2 0x2686435887b07ae 0x188242cc45910b1 0x220a4ffc61b08b6) (w 0x18fc31d88850d2e 0x2d0e0908172945b 0x1d441ef84c900fa 0x2c443c087331693)) (q (w 0x17c41f78871072e 0x267c5a44b578aa6 0x2d261cb869512e2 0x21fa5aec5f110e1) (w 0x221443a84df16ae 0xd9c4384b578aaa 0x2d5c5afc53508f6 0x144c22c885910ea)))))) (q (q (q (q (q (w 0x1ad25abc45f0a06 0xcac06c82a105c2 0x1f411a8173065a 0x1ccc3c783df0c02) (w 0x173c58887810efa 0x2b5e4dd8ad68f03 0x153c1f78781110a 0xd245ab887f0aa2)) (q (w 0x2d9635882df10f6 0x18745b7c4610a9d 0x2c3443a839716ca 0x21ec1a48b5707b2) (w 0x2d9616f887f0d62 0x2d925c0c12b03d5 0x1dfc34a4b658aaa 0x2d725c2c87f1622))) (q (q (w 0x2dba5b2c6b116ca 0x1ac45b2861916ae 0x2d9616f887b0692 0x27f43738b810d45) (w 0xd3410483c100e2 0x1314265804906aa 0xf7c1ee85b90b7e 0x25c44cf877f0ea2)) (q (w 0x20ec43788790d2a 0x1ea45b246e7872e 0x1ac443d834916ae 0x8842f447a985be) (w 0x1cbc5b7c68916cb 0x10dc58688748e5f 0x17c44388aeb0a6a 0x1ac416f8b570f52)))) (q (q (q (w 0x13223d4c87b0692 0x4a433f8b57934e 0x5a25c0c2fb09de 0x2e1e098817300a6) (w 0x17f25c4c3130655 0x106c38b496f92de 0x2e3642287a88e2f 0x19e25c7c5551621)) (q (w 0x1df44f78b110ec2 0xd544f647618b9e 0x1cb41ef83e307f2 0x49c0b9807d0ec2) (w 0x1314264841b0242 0x1d861cb883b10f2 0x2d5430c80dd0885 0x19e42aa81e50c46))) (q (q (w 0x1ef458885bd0cfe 0x2e463a787490efe 0xedc1a188730ec2 0x137c1cb85cf097e) (w 0x2c525c9c519103a 0x1e0c1578a450d96 0x3fc588886b146a 0x5cc2aa8021020a)) (q (w 0x106c0908127157e 0x21e443d84c50992 0xedc1a1883b10de 0x1d323c1c8830ce6) (w 0xbb403886ab0b4e 0x18bc3b5876d16aa 0x79417882ff0506 0x16f433f86790346))))) (q (q (q (q (w 0x1d243bf87bd1622 0x220c3fe87830e9e 0x2e4c3a6c4a3094a 0x146440e8b8110da) (w 0x20ec437887909be 0x1ea41db85790c0a 0xe5c2e78b8d08fe 0x21fc35885f110e2)) (q (w 0x193c30e4b1585be 0x2afc2aa878115b6 0x154422183ef082a 0x21fc43d84bb01de) (w 0x19cc3d4834305be 0x1e0635885f110e2 0x2e44277876110fd 0x12fc1db834310e6))) (q (q (w 0x21c41cb84ef0f52 0x21fc2e786b10be2 0x2e04436874d05be 0x20ec437887909de) (w 0x11fc1db85790c0a 0x21c41cb85cf171a 0x21fc3d486b10be2 0x3d4435474d85be)) (q (w 0x33414880ea8ec3 0x21aa5aac16902da 0x21b451a831f0202 0x2d540998131025e) (w 0x40c51a4b91896a 0x2d54098812f1727 0x2e443c08b95894a 0x1d3440e855107a2)))) (q (q (q (w 0x17c44388397162a 0x1ea41a186b110fe 0x1d3616f8b8d097e 0x2b82352c6a507bd) (w 0xbc433f47818a32 0x2cb415389ef0652 0x92c134886b16c2 0xc1402e81fe962b)) (q (w 0x2e5e0b982eb05de 0x1d3c310877f171d 0x4840a084c90886 0x13bc25f8b15172e) (w 0x21fc2e78b8110da 0x110c55f4b8f8686 0x12ec5c280ef0aaa 0x12fc3d4834310f6))) (q (q (w 0x1d345c6867305be 0x1d345c787a89733 0x21843c14b8f85be 0x2e3c25184a50ffa) (w 0x21fc1cb847f09de 0xb7c3d48b8d0e9a 0x18043ce867a8e9b 0x2c1411a86230f07)) (q (w 0xc4c00482c7065a 0x2b6c075816f05e2 0x2d54098812f146a 0x2e6256dc87b096a) (w 0x15441e88adb172a 0x207428c8aad0f02 0x2e343d483430e9a 0xb7c43f83970b9e))))))) (q (q (q (q (q (q (w 0x28d23a6c6b116ba 0x2b6e006800f0012 0x284a582c41b0c39 0x15441e7868b01ea) (w 0x12ec5c64b8f8a2e 0x2e363d48b8f0686 0x145c5c685e71705 0x27b42374b8d8f52)) (q (w 0xf7400b807f069a 0xe5c3998b4f07be 0x102c3ef887112e2 0x20ec43c83ef082a) (w 0x154423f887f076e 0x1ea428b82df108a 0x1d344428b8d10e6 0x17c41ff8870971b))) (q (q (w 0x1a2c0828a12971f 0x145c2a88517079e 0x2e5615789569427 0x2bd25ccc007029d) (w 0x11fc25287fd172a 0xf3c56e8623108a 0x2e34509888310f6 0x284e3d4874d110a)) (q (w 0x154256ec5170aa1 0x22143d485171426 0xf3c5bb4a138e9a 0x145c5c68a131706) (w 0x1d363d4874d110a 0x1f3e43f85cf0f9d 0x2e4412481990639 0xd0c20a83cd07a2)))) (q (q (q (w 0x173c5c04a138432 0x268407a8ad295eb 0x2e3628284d50876 0x53415281b71469) (w 0x284c19641b784d2 0xafc0db8329108a 0x136c2208b8d1706 0x26841e283cf09aa)) (q (w 0x141435885510a0a 0x6dc4e58ae4836f 0x6de3d4874d10ea 0x21ca4d0c5cf1635) (w 0x135420d843b036e 0x1d3443a8505078a 0x14142a841b78f52 0x6dc3d4874d10ea))) (q (q (w 0x1d3609a881c836f 0x272e43a853516b9 0x2e4a509c5f115d5 0x293426a83a90286) (w 0x272c2828a130876 0x6de35887a9036e 0x2212358c5131329 0x28b435886990e5e)) (q (w 0x6dc16f887b0692 0xb7c1e9873a85bf 0xb7c3758551036e 0x2cc08f41b7836e) (w 0x275c23942df865a 0xb7c153865b0f56 0xd4c3a1848d0ffa 0xb7e2cc88710832))))) (q (q (q (q (w 0x173c305879b0cf1 0xb7a358c6250aae 0x1ac443f887d0bda 0xb7e43e8625084e) (w 0xb7c43983e706d1 0x1164233845f09be 0x140c43a8513110a 0x6dc440887b0692)) (q (w 0xa641f3847a85bf 0x140c22c845f05be 0xcaa14cc87b0692 0x1ac611a82df85e2) (w 0x1bae040835707c1 0x220a39dc34b07b9 0x1dcc1a442998532 0x288c237477390f6))) (q (q (w 0x1dca3d4c4c70f37 0x269c26242998532 0x21c42e783970cf2 0x1dce2f585f110fe) (w 0xe5c33c8a1907b9 0x17ac43f49cb8b9e 0x21c41a589cb1427 0x109c439836708fa)) (q (w 0xfbc44284df0ee6 0x140c43a845908be 0x6dc44088830c4a 0x21ec1a48513110a) (w 0xd2422f85530532 0x2d7c43a49cb90f6 0x117c14c89cb1433 0x21ec1a4850308b2)))) (q (q (q (w 0x119422f8ac68533 0x272e14c887b0692 0x17f426287510f2d 0x21fc43885cf072e) (w 0xfbc26f85eb0be2 0x11f2516c885084e 0x165c51688730b1a 0x117c4e586690aa6)) (q (w 0x21d423284590a26 0x220443d83490a06 0x2dd22c6c299036e 0x117c2c6847b1432) (w 0xd2423284590a06 0x2b6a14cc29910f6 0x163643d82c3058e 0x21b2190c0710641))) (q (q (w 0x1ee443649cb8f82 0x1eec30484c68f73 0x26141944a198cfa 0x40407e8a34945b) (w 0x1cee39d847c9637 0x21f25afc2990a9d 0x17342fe4b8d8be2 0x22143578b918d0a)) (q (w 0x1d0c23686250e82 0x1dca5cac59906a6 0x25825cdc62509de 0x25e42d185a50416) (w 0x1ef42fe86010cf6 0xb5c3074b9d8f1a 0x2e743a48a490996 0x2074275886710da)))))) (q (q (q (q (q (w 0x18942e78b9b0ee6 0x21fc1cb8ad7110a 0x21c45ca887d0bd6 0x112441d886f10f2) (w 0xd24230846308fe 0xb5e1f7842710f6 0x221431285cf16b5 0x17b42f8887f15ae)) (q (w 0x22042a883ef05ae 0x21cc23f8299036e 0xb5e43d8349093a 0x11fc433c42715c9) (w 0x21ec1a4849d10e6 0x220c16b81b71102 0x1ab432e42d796be 0x251c539887c8d5b))) (q (q (w 0x188c3054ad78bd6 0x2e7e038877896b7 0x21f23c4c0710f11 0x40451a4ba18bd6) (w 0x21ac26a80630286 0x2d7c22b84d907ae 0x21d414c887b0692 0x52426d4ba385ae)) (q (w 0x2da40698a34974b 0x135426c8063174f 0x18942f58a1a9753 0x21ac12a8b629757) (w 0x52451a886d0202 0x135426c80630286 0x2d7c22b84ad0ffa 0xd2416b88751746)))) (q (q (q (w 0x2204441829910f6 0xf942a842d7836e 0x115c23d84d515d6 0xd2416b854f093a) (w 0x258214cc29910f6 0x180a16bc5db0bb2 0xa9c32a832d046a 0x19643c687ab0cbe)) (q (w 0xbc419443e58f56 0x17f2575c67b08f7 0x12ac5af4ba38b9e 0x2d7e43d83490532) (w 0x13525d6cb6f0d09 0x11cc1ee841b071e 0x26d44b889d50e66 0x2ec63118b7a975f))) (q (q (w 0x286627781291431 0x1ec631186250f61 0x192a5d9c84516bd 0xd4c3a14bb58526) (w 0x1894213877310fa 0x2dc0b882ea8e87 0x744166802b050a 0x1b5c0c78295034e)) (q (w 0x21e421186d900e2 0xa9c436883b10de 0x48412582ea8057 0xfe401584c70c1e) (w 0x8d40ec86030492 0xbf40fa83290656 0x19f443685db05e2 0x27bc3578afb0cf2))))) (q (q (q (q (w 0x1eb43d987491492 0x253c2e587b70f56 0x17ac43e85630b32 0xf1c1e98625076e) (w 0x146440e83d5079a 0xae440888309be 0x19742d182af0641 0x108c3e189470cb2)) (q (w 0x173c5cd8b810cf2 0xac43f85f7072e 0x1d0c43984a50ffa 0x21c41db886f10f2) (w 0x220c440862508fe 0xae28c881d09be 0x5a20e8c2bd0651 0x1e6c2658121022a))) (q (q (w 0x20742f5887f072e 0x1d0c5ca84ef10fa 0x220c4398ad3084e 0x15441e883ef08fe) (w 0x19f43588602822b 0x1eb43d989ef0d5e 0xfbc3128599129e 0x197415786d68643)) (q (w 0x1f0c2d189470db2 0x173c5c0867916f6 0x2e6c43f8423072e 0x13bc190887d0bd6) (w 0x18941db886f10f2 0x33c075432187de 0x272a067c16f02da 0xc8440e8b550266)))) (q (q (q (w 0xf4408a84a50ffa 0x21d4438802b0aa2 0x191c441888108fe 0x6dc5af83430ce6) (w 0xf3c542402b9766 0xac44285170aa2 0x2d7c1a181b710f6 0x4563658a5c8057)) (q (w 0x2eac43f85cf15d5 0x2b9c4f78321854e 0x2204312847f165a 0x1a2a1fcc883036e) (w 0x179a323c685176a 0x21ec5428b5f0a2e 0x2d7c28b81b70686 0x2ecc01583f9110a))) (q (q (w 0x1a240538b648057 0xd2431f84df0fa2 0xfec44085e110f6 0xd5402489ec814f) (w 0x1b9c2df893b07be 0xfec41d8879072e 0x25c43998b2d0efa 0x1dac024c1a31426)) (q (w 0x150c2d184e100e2 0x25c44a3899d0cb2 0x21bc43c8873136a 0x15e443883fb1106) (w 0x1b6438e835e87f3 0x24ec1ef85a3002e 0x25c44a387330cb2 0x21e427083fb136a)))))))) (q (q (q (q (q (q (q (w 0x286c2bc83b710de 0x21d41cb84691106 0xd7c19c84308bcf 0x31c001871f0e72) (w 0x13142648017008e 0x1d6450e87491276 0xe5c2f385430eae 0x29c1fd883b10de)) (q (w 0x220c50d857910ea 0x286c1fc8a1308d2 0x21d405383b71106 0xc5c40e40a790e2) (w 0x137c27386890673 0xfec4b8899d0a86 0x21c4053862307f3 0x21ec56d40a790ea))) (q (q (w 0x10c63c384308bcf 0x1a2a053c0a71109 0x2e8236bc4df1662 0x219c43946e786a6) (w 0xd7e00b835e8e73 0x1d0e1fd83df1276 0x21b4178820505b9 0x18a45998689031e)) (q (w 0x137c41d88790c46 0x1dce260860a8eaf 0xe5c26185590eae 0x1c438e876b0e86) (w 0x16642d285a30db2 0x21bc43c85fd0c02 0x1acc1fd84e109c6 0x1ccc4da879f0db6)))) (q (q (q (w 0x130e4a8878d12e2 0x17343abc3170d15 0x11a444184c30f0f 0x21dc273881d09be) (w 0x1782261c73910e2 0x21dc26185e187f6 0x21dc053888510e2 0xc38f40a790ea)) (q (w 0x1d0c2168047002e 0x1314264893b07be 0x147c1a444c387f6 0x2dfc3c947438a3a) (w 0x29c542c8830fa3 0x11fc2f040a790ee 0x284a575c87715b7 0x117c5814afb872e))) (q (q (w 0xb642654b038c8e 0xf7438e835e85b3 0x125429d86d907be 0x180c0e4865a9663) (w 0x16642ac4b338b4a 0x9e413e860d0cb6 0x1c43b58b33031e 0x19e433e85db0bb2)) (q (w 0x27bc3578495091e 0x1a542f0879f128e 0xfec31289b5165a 0x2e562e786789703) (w 0x27bc27286251702 0xf640534b81965a 0x220c5c084bf0a72 0x2e6e43c886f1076))))) (q (q (q (q (w 0xd2c5dac41b08f9 0x2ee649d84c5176f 0x2eee44187d10bc1 0x180411a83170655) (w 0x1abc30286470b9a 0xfec5cd833f0d2a 0x2eec273881d09be 0x20ec4418b81110a)) (q (w 0x11ba5c0c87910de 0x35c2234b9b884e 0xb042f34bbd88fa 0xf725e0c2c5177f) (w 0x26d21afc3df06be 0x11c2287c3530a1e 0x2bec5984bc386aa 0x1abc2fe859910fa))) (q (q (w 0x121c4b886950e66 0x138c43788790a76 0x137c3ab85cd09c2 0x139444284e7103a) (w 0xd7a598cbbb1106 0xfec234887d15f6 0x21bc43c86d90e3a 0x197c140863486bf)) (q (w 0xd7c2cc894f0503 0x29c1b6833b0f4a 0x26d44b889470e66 0x220c1ec886f10f2) (w 0x138427184bf0a72 0x2cc45c08bbb09ca 0xa061408658814f 0x24ea1afc317065d)))) (q (q (q (w 0x21f257dc46d0982 0x21e4038876b0092 0x2bec1a6835310de 0x26d44b889d50e66) (w 0x29c43984e109c6 0x1265988b811776 0xf72053c6410c35 0x11c21dfc3bf0776)) (q (w 0x1d543868afb869a 0x4d426c4b318a02 0x22406b8a349703 0x5cc26c84db00be) (w 0x1804105867a9777 0x9dc0c785db178b 0x1c43b585590c1a 0x2b9c59986590b46))) (q (q (w 0x26d44a3879f0c4a 0x1a543578b2d13de 0x17f433a8658978f 0x9f410583009793) (w 0x1894573867b173a 0x63c4bc81ea973b 0x2e142dd839b040a 0x173c3008b9d0346)) (q (w 0x21bc43c8ba110fe 0x27bc3be89511076 0x1dac34a86af165a 0x1c437287030b32) (w 0x2f242d285a30e1a 0x21e427c84f509e2 0x1abc4da894710de 0x179a372c3fb0d2a)))))) (q (q (q (q (q (w 0x2f261888ba1848e 0x1f7c4dd8329065a 0x8d41af4bcb82f2 0x2f361e0835f8c02) (w 0xa9c5e5881d1662 0xfec26f886f10f2 0x80c5e04bcf910a 0x5dc5e5818f0ffa)) (q (w 0x21bc43c8b3100e2 0x2cc644284df1076 0x11ba5e8c3190bcd 0xf041dd85b90c0e) (w 0x18a42d285a31662 0x27545e789570cbe 0x2cb43be89b5128e 0x26742a486950d5e))) (q (q (w 0x1402598c3fb12e2 0x2f34280c70d0eaa 0xa9c3aacbcb103a 0x221426f886f10f2) (w 0xb144dd85e6979b 0x2f2c31a87fd04ea 0x1c428087a702ee 0x221426f886f10f2)) (q (w 0x11bc20d8618979f 0xeec2dc855517a7 0x255c3118bcf0782 0x2cc44408afb179a) (w 0x275443e85eb10fe 0x1abc596877d136a 0x25c44ce85490d2a 0x21cc3c986e507f6)))) (q (q (q (w 0x11c2372c0491106 0x21cc3728b3186a6 0x1b964da89d50f26 0x2754372844d08dd) (w 0x1b964398793136a 0x183430580c9085d 0x2f36187800c885f 0xf841ee804b0745)) (q (w 0x137c21d8b808097 0x18021d1c4f9103a 0x1c342e78703173a 0xfec4a785a3178e) (w 0xe8c44086250cb2 0x21e427c84f509e2 0x21d4441883b10de 0x251c4a886e50092))) (q (q (w 0x1abc59689ef136a 0x168c3aa47038d2a 0x21e44ab8659054e 0x26d44a384df10de) (w 0x152444286950d5e 0x1ff23aac971133a 0x2e060bb8bcb1782 0x1ec434482210672)) (q (w 0x221426f87550c46 0x25c44ce83fb0a92 0xa9c2e6835e8673 0x13cc5308647103a) (w 0x18141fd83390892 0x26d44a384df1106 0x1c0c44286950d5e 0x18c1d543398092))))) (q (q (q (q (w 0x220421d84d509b2 0x21d437284df0672 0x1b944418b7f0092 0x180c1e081fa8093) (w 0xce62cc81fb8bfa 0xd7e1e083bb0b71 0x17821e0c43b1751 0x4f429540498092)) (q (w 0xd9423e46e5954a 0x19f44c485448e07 0xcf419f86e48eab 0x1b9621d80330762) (w 0x1223d8c21503f9 0x2e52024c8830fa2 0xec426d47d18c4a 0x2e760108a3494c3))) (q (q (w 0x15125d4c30905d9 0xa1c13847bf8f7e 0x2f3e17782ed178f 0x11125eac13b05d9) (w 0x1c845ebc4db01b6 0x1c861a18505074e 0x19ea5eccbab1105 0x122c35585d905f2)) (q (w 0x1564128876b0eda 0xd4c235860b0c1e 0x11fc5a283dd1666 0x189441d886f10f2) (w 0x27bc39986af17b2 0x25c434a879f128e 0x13541c789b5165a 0x21dc2da888310e6)))) (q (q (q (w 0x2ce433e42518092 0x137c284881d05f6 0x12443b88830c4a 0x21dc43d898297b3) (w 0x94422280db0092 0x1c8414c833f17b2 0x2214440804910ee 0x21dc1ec802a84a3)) (q (w 0x12443b8b010092 0x131c169867c8533 0x1e7c51089ef0c1e 0xa6426f89b5165a) (w 0x21cc1288875084e 0x220c44288810c4a 0xa6620f846e84a3 0x4e41a1844509a9))) (q (q (w 0x15444c18b5f078a 0x19ec17d881d1602 0x2204312887b0b9e 0x21fc59689ef1106) (w 0x2bba5ecc04910ee 0x21dc5ec84df0a12 0x220c44086250092 0x2cf2577cb2d13de)) (q (w 0x21d421383970b9e 0x21cc128887f15de 0x220c44288810c4a 0x2a6654c832a84a3) (w 0x273a128c25110d9 0x273e26c861d0242 0x21dc577cb01036d 0xd4c4aa4b3d8092))))))) (q (q (q (q (w 0x156c2f58bd990fa 0x176431780710ed6 0x2cb44f7867f0cfa 0x207417d87cf0b6a) (w 0x21e459e84df0a12 0x21cc442888310de 0x6dc1b6860510da 0x2cf6024887704a2)) (q (w 0x11b426283910915 0x156c3b58abf0836 0x21f45ec83530aaa 0x21e443d85b50bd6) (w 0x1814439888310de 0x21dc12881b7067e 0x275459e88750092 0x2f6e5968a21136a))) (q (q (w 0xe5c2e78b290991 0x22145ed887f0f9e 0x288459e887510da 0x2c02594cb2d0efa) (w 0x9440db8b2909be 0x11b2128c04910ee 0x52c2224b2986a6 0x15441e284d509b6)) (q (w 0xac5af83430a0a 0x944024887707b2 0x1f445d5887e967b 0x2c042a984df08fe) (w 0x2eae59689ef110a 0x63c16b848b0531 0x207410782fd0bb2 0x137c284867d0cf2)))) (q (w 0x2eac1f78b331602 0x21cc41d886f10f2 0x27bc4da894713aa 0x189434a86af165a) (w 0x83e1b688851102 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,62871522110316104501043340),(15,109412682498185),(21,614086269606610206864486432862),(25,1094503916161794222),(29,954875282531164297),(36,74959820859558744681996350),(37,6775141880085588885621298107613254),(43,792727552393306248),(56,14942313105852063088706),(83,1139544311555596466),(101,15975249690491451768851),(103,66498742345067553988214924),(131,38689094629935189986885658),(138,589385676642052962123636704885187606093834),(178,121508719665298),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,14905419600110310195234),(200,92918531571846),(201,95117554827398),(202,99515601338502),(209,194621209362531),(213,1324087979945549830),(219,133605763907758),(220,819750800968704134),(221,1035923583082487942),(222,1035927981128999046),(223,1035927981531652230),(232,12617965721),(235,1049465172316979367),(245,1342104577746755594),(246,1342130966025822218),(253,500916914270835242448950593916315722383426),(254,837765199746654346),(255,1053937981860438154),(256,1053944578930204810),(263,343044839567262908120017510600337307451454),(295,19109680895795185690677181221496520744),(296,5111781303064100817325848305197118),(300,11289668611578937106450),(301,11289920813158069854226),(302,11289920815357093109778),(311,837769598330101906),(312,1089971177462849682),(313,1089973376486105234),(320,7627107077052457967525339046019156),(363,2535571101611267883558907536539682),(364,503678057627796674783938580335646133010491),(367,1441853),(400,517258111025192737236086426367094975610937),(412,4103511361706986547238525150220001306152075330),(413,14794739153262386675778),(429,12027664488512367419398),(430,12027736546106405347334),(431,1630361895557636173),(435,1040450275608510671),(436,8486475169637500305608),(444,129661131472797063147208712),(448,38689205292383034577305632),(463,12175256455500821782538),(464,12175328513094859710474),(465,73450324183862592932683869),(469,14429831306),(479,12322848430735546228806),(480,8966108532151884112046),(481,124523344331401877609070604),(491,986383986308145207),(498,15200693644016407478352),(499,1013428677844287695),(500,1843295),(501,8043744272225300602907),(508,42041784705483078364798083907476643902),(520,1026937277300465809),(535,916177787583101432530488442964),(536,2312442308819152052944432278290450),(537,12470512453668838203410),(573,1507389),(581,122408203798455938494070850),(609,258938448185555096604047474140956459503756805520506914),(639,2028478672963555933725056765018140),(640,2515266406971510306941989988876316),(647,38689426680334067081797694),(658,1135030266232520860),(659,12986944728738331623441),(684,194620672491619),(685,194621209395299),(686,16242262243),(688,15705358563),(689,16242229475),(690,1859759),(710,136901614223532),(719,20106703344301110340738612848971055138),(720,963870386151424146),(724,13282196222757367775272),(728,128108541313192),(729,136355079848104),(737,1612355193965133894),(738,16644423809),(740,8670992152169519997106),(752,38689205319407381657542718),(755,98967724851368),(756,130307833036972),(793,13724918087124272185396),(794,13724936101522781667380),(795,13724936103172250435636),(803,9335169527061367455956),(804,1135043461982863540),(805,1117027414004367540),(806,1135041812513849524),(807,1135043461982617780),(839,38689094494810157191938074),(842,233105055793214),(849,14351864145614343323654),(850,38689094575885396851802126),(851,11326598117525976858630),(852,14315123789751604543522),(853,15089887040847405711394),(854,316950433453554841513812787256),(855,3481969),(856,499761),(857,3547451),(858,102266796662930),(859,3481873),(860,3547409),(861,14499591230488700059682),(864,3318037),(868,136355885326525),(869,3547417),(870,3416349),(871,3547421),(873,14647165183078376472610),(874,14794739135668052885538),(875,76473265796096880548749403),(876,14499591248083033849922),(877,237503102304318),(878,11745312907),(879,3252519),(880,3187043),(881,3186987),(882,5111768930011970680768722793513099),(883,1058441575782801479),(884,3186995),(885,100949106390483070995275783),(886,16616688732438838669006218255830958086),(888,3449143),(889,2810167),(890,3547447),(892,3121467),(893,3416379),(894,3039547),(896,73450324125320197769986182),(897,1040450275608510665),(898,3350845),(899,3187015),(900,3252579),(901,1035908187906162790),(902,14647165200672710262850),(903,2028448957264014187361744988487686),(904,1089951383434608754),(905,702641815480746012),(906,1116972981198831736),(907,134156726853715),(908,15052993570294320398402),(909,1053922586415644778),(912,8929282601297611768013),(913,130307833077932),(914,3187019),(916,1026924631171670191),(917,106390194929471084095537231),(919,76473561155699288189870284),(920,15101198425),(921,3514703),(922,3187027),(924,529890929810180442535871840318),(925,827009236169938972907319976010),(927,9150593986187910349000),(929,1139536064882999453),(932,3383643),(933,284754017687187866719888007194),(934,120408201453596),(936,3514715),(938,2596457949339663019897467078934560),(939,139104060407965),(944,11678195766),(945,4612122917624927993888),(947,1094500066461655184),(948,222109000089699),(951,1139544312227045589),(952,3039591),(953,111829918476946138735534155),(954,136901614223414),(955,102816283967515),(957,3383659),(958,3416427),(959,3481963),(960,123708816728209),(961,38690238436163496750579760),(963,139102986149997),(964,13466573579955298959426),(965,826976288808761382545797021775),(969,1117010367009792089),(970,2842959),(973,1562800753650360402),(974,3121521),(975,3449203),(980,28413151371729298604572698),(983,15101239504),(984,851282595832750218),(988,1121498574213201983),(989,94905288935628472513347613),(991,316941969976585270539126980640),(992,118209177444411),(997,15101263965),(998,38689094611918592454213694),(999,579408531381640689528177410108),(1000,114852675792889122835488860),(1001,102266997989522),(1002,1026944424595849416),(1003,123709823754443),(1006,9003105606939157643476),(1021,684627416971264024),(1037,8412526043962317013138),(1054,136905573990583),(1056,851282044666724406),(1058,15101264077),(1060,3023201),(1062,1139539913039519898),(1064,981864992377716826),(1066,1008905283852796000),(1068,133605831188693),(1070,38690090803656415873843256),(1072,190773858123838),(1074,316944992291134308760995618878),(1075,38689869402193485445652542),(1076,1135006073687965820),(1179,1094495120471548102),(1180,13429788191944845393964),(1181,1504255607157899334),(1182,196819561537603),(1183,1026940026280878284),(1184,3383655),(1185,1117019166458323040),(1186,517286690623895503302918893763445859770450),(1187,3449209),(1188,3088753),(1189,3088737),(1190,299612622926008835875686055961),(1191,1693419988130259032),(1192,227057741840446),(1193,1103507267595632840),(1194,569505011067339635129632473150),(1195,38690090862203211029659704),(1196,194072393007166),(1197,38689205319405182097276960),(1198,986403780672577675),(1199,1035907085978312785),(1200,2028448957264014187371642338213922),(1201,3481959),(1202,1914086473058533414),(1203,38690090862208159234850878),(1204,1058466873409683663),(1205,1026940026280878283),(1206,3023183),(1207,4722852928810314760254),(1208,235304079048766),(1209,12986944728738331566097),(1210,1094477525801844870),(1211,1135043461982617785),(1212,14020088512500382261301),(1213,38689611192819047526432838),(1214,37783396456964790304571440),(1215,837771247731761298),(1216,139104596893867),(1217,1026944424864342170),(1218,842274846687830140),(1219,1121520012542247048),(1220,3121505),(1221,11678195798),(1222,10268360758),(1223,13892968602),(1224,963850593868234838),(1225,100065155334198),(1226,16912859265),(1227,819735406127923254),(1228,1134987380043858044),(1229,1116996073896181912),(1230,3514721),(1231,3481935),(1232,38690238395623403522867248),(1233,136904298651801),(1234,2892123),(1235,3121499),(1236,1134987379708313724),(1237,1008886590141939808),(1238,837749804301860922),(1239,1135009373028253852),(1240,8412728729038447321295),(1241,1139536065151566031),(1242,230906032537662),(1243,123709823770829),(1244,1139536065151606984),(1245,16980345005),(1246,1139531116141191322),(1247,119861130412127),(1248,1139536065151590554),(1249,123159665295455),(1250,1026944424327389391),(1251,125903880405126),(1252,7822338331537795268742),(1253,118209983660095),(1254,1094498968963555482),(1255,6369280803736156874078513518837819),(1256,16980418780),(1257,9335065931624279081170),(1258,3449175),(1259,3383639),(1260,13892731023),(1261,1139544860908986573),(1262,626472622208433566263493066932),(1263,819735405792378934),(1264,197370927890494),(1265,28413003779757911835197454),(1266,12617900205),(1267,16979976365),(1268,1139536064883155144),(1269,9150593984536427307062),(1270,2028466291749516060052333485178886),(1271,3416445),(1272,963874235985084474),(1273,8523422686684984516783),(1274,1139544861244612796),(1275,138550546145404),(1276,837771247396003898),(1277,963869287847886934),(1278,14315123807345938333762),(1279,133605831123122),(1280,16980418748),(1281,837771245785153594),(1282,8670983144970466771151),(1283,1139547611231617208),(1284,16309330098),(1285,139100771729562),(1286,16980074680),(1287,9597706318),(1288,102814740168794),(1289,15503573098),(1290,2580791),(1291,1139547611231699122),(1292,4237612590691432268232205114605303443436822557),(1293,569505011067339645025237270590),(1294,3383631),(1295,2892111),(1296,3416411),(1297,2842967),(1298,1139547611231748312),(1299,16644833409),(1300,1013429776818987146),(1301,990912328639307915),(1302,846779545826828412),(1303,14832607381),(1304,8486484121853924925523),(1305,8929260079443331440723),(1306,95667310641286),(1307,927821796849270862),(1308,16309330130),(1309,134704738697353),(1310,102816619602090),(1311,16711983288),(1312,9298167939323382202461),(1313,38690090808156716429410352),(1314,10335953035),(1315,1116994424628682904),(1316,3383667),(1317,8634062630277010899082),(1318,120410617782426),(1319,9298010295746184970396),(1320,15200693644016407478328),(1321,102266258841655),(1322,102816753819802),(1323,3121529),(1324,7896039728446677811286),(1325,123159933730911),(1326,381132868086438622484051445136945460682762),(1327,2028404384168011861222355525255174),(1328,1058466873409224843),(1329,3416435),(1330,13651153631026661179442),(1331,8265127718561686536288),(1332,1053944579265749130),(1333,76169189653278357254930588),(1334,120960977617083),(1335,114852675792886373586575389),(1336,1117027414004408500),(1337,13872528070709252653112),(1338,1666466560019808306),(1339,139104060407925),(1340,111225898316020939988795409),(1341,102266796621887),(1342,7505387898412235848170025041674314),(1343,990912328639144083),(1344,626466576730762746629197480135),(1345,139104060407989),(1346,136351119581273),(1347,94904919870141509616984090),(1348,8265069166818728394847),(1349,761188061149233288),(1350,1139545411738575036),(1351,12550815901),(1352,2028463814962558657141726528421898),(1353,1035928531488850087),(1354,8006823787225169404044),(1355,139104597278907),(1356,1657428025556172880),(1357,14020102025498220789820),(1358,12765709902292852490266),(1359,136905573990569),(1360,9335115471767989592245),(1361,8412728728488557314251),(1362,1094495120404332698),(1363,13577380167729191452720),(1364,3449191),(1365,8412728729038447345864),(1366,15101296721),(1367,1098999267975348348),(1368,1026942225639637192),(1369,123709555384477),(1370,1026944424662982860),(1371,1121521666642092236),(1372,1026942225236984008),(1373,76171514204269013838266580),(1374,1026944424931451080),(1375,76171477315282266889027794),(1376,113643749955257344492765209),(1377,136903694131305),(1378,136903694680169),(1379,9187577553475574890696),(1380,1121515066820534441),(1381,120410416046223),(1382,1013423729169449105),(1383,9298280542513307254996),(1384,1094498968359362743),(1385,1117016417008984216),(1386,2028466290842674116885172300431366),(1387,127248113267851076154622008),(1388,1482928),(1389,65588948517477349449130046),(1390,139103322112205),(1391,62871522002217068255076486),(1392,123709823754385),(1393,1204366),(1394,4722789869618968805438),(1395,316950433453550339013697060920),(1396,8154442781860312883387),(1397,554662728245607906873984016446),(1398,38689205319407381657403424),(1399,133605764071598),(1400,1026944424864284875),(1401,1094477526070542490),(1402,316950432936946927707447844893),(1403,102815948423322),(1404,927821797184815182),(1405,12617996333166656872521),(1406,12349481133),(1407,1507501),(1408,15101296841),(1409,9335169527061367455961),(1410,134156727500883),(1411,990912329109119178),(1412,84629271881429189285584913),(1413,1053937981860438171),(1414,8634067138824709456076),(1415,32644834489263166379982928),(1416,1630371791766306890),(1417,1026944424662892697),(1418,40379093625797829562071284577995554878),(1419,134702725243050),(1420,316941969902793790644325449754),(1421,12282347658),(1422,13577380158383074320457),(1423,14698127502),(1424,104879037654952797627088928),(1425,13577380158383141429327),(1426,6420165072015734349849),(1427,12349415569),(1428,103366958029716727928602703),(1429,16980050077),(1430,228707009282110),(1431,316950432568012044583183843357),(1432,12618036868861905264719),(1433,113652604423940673194557481),(1434,8633918497494601515146),(1435,12550865053),(1436,209465555796030),(1437,38690238436163497690366014),(1438,41875712504034219535689823223208861758),(1439,12322888965331752706122),(1440,38689205310397983312445510),(1441,1163291),(1442,123709823844433),(1443,119861130461395),(1444,316944992291134308760861401150),(1445,13909268420525617135642),(1446,12323366345242449625158),(1447,3514711),(1448,15637872809),(1449,9187464938742254624831),(1450,8117522241875204046988),(1451,14056842373115293548570),(1452,120408201453702),(1453,1666466560019808338),(1454,15503573070),(1455,1013422079767593088),(1456,4722789855323237048370),(1457,38690090763106424826773529),(1458,130307833036989),(1459,316950432973840416403817455645),(1460,118761685926023),(1461,15772008526),(1462,15101296729),(1463,9335151509913944686796),(1464,100617260703910),(1465,1121529913046130869),(1466,75264635318071910108684488),(1467,1121520017039089872),(1468,8486331036855090659496),(1469,38690238436163498361454672),(1470,11677646872),(1471,968369585517240409),(1472,76472675441738627175161885),(1473,1139547611231781084),(1474,579408531381640691727334981694),(1475,120956816359563),(1476,11812577437),(1477,38689426693847065054339151),(1478,13892960358),(1479,127005270614033),(1480,111230510556046445054328912),(1481,118209178124426),(1482,14020102025498824892508),(1483,1053945129088696474),(1484,8043618171440365387911),(1485,12618090912057635045463),(1486,95667310682250),(1487,13318999627365622546498),(1488,810745251384098961),(1489,13577380167729191649360),(1490,120960977551547),(1491,7969961829222810083466),(1492,139100771664026),(1494,1139544861848600780),(1495,4462672369229669097239945434153022),(1496,74051429380888240625254480),(1497,1013428676837359744),(1498,118761685827667),(1499,118761684885575),(1500,57495885677360311474191558061884825674),(1501,990912326222954641),(1502,8929206035155875692742),(1503,833261600119259289),(1504,101716503920793),(1505,12617996333166656872455),(1506,940945655755223051409396727853),(1507,1089975025887764626),(1508,9334903778945063551121),(1509,76472675486775722960494621),(1510,8412566572510404124811),(1511,8929066404872709161106),(1512,9334903777295661858973),(1513,103372160682657725272490071),(1514,846779545692643467),(1515,73148129640483477639553226),(1516,4665385050663646290981950361034814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92c58084df1289 0x83c43a84270c1e 0x21cc0248877167a 0x28844da879f04a2) (w 0x22043128b2d13de 0x2bbc107c883110a 0x2c2a14cc04910ee 0xba419582eb0426)) (q (w 0x1f3c2e782f1162a 0x2cc443e494590fe 0x11fc4a28aef8bd6 0x94443988850aa6) (w 0x137c10789b513aa 0x94602488770532 0x1f3c2e782f11531 0x251634a86af10fe))) (q (q (w 0xf943b583bd0915 0x16642ad83dd0bfa 0x17ac43e8bd906a6 0x9441f789450b6a) (w 0x2214441886f10f2 0x25c4399895110e6 0x83c30286950d5e 0x68a107c29909be)) (q (w 0x173c43f42518dc2 0xca4517811e8533 0xc140fa82ec945f 0x2c565e08a2e9533) (w 0xfcc59ec5d90bf9 0xcfc1bd8bbc9757 0xcfc1b28bbc9783 0x2f765e0855297b7)))) (q (q (q (w 0x153c23f832115cd 0x21dc59689ef0c4a 0x221444088830092 0xc84282802a8643) (w 0x12443b83d916be 0x1db42ac860a8057 0xb5c35585990896 0xa9c599860315ce)) (q (w 0xcac19483ef046a 0x251c3cf86250aa6 0x176c34a86af136a 0x21e4284881d05fa) (w 0x12841b6883b10de 0x12443b820f0056 0x19f417887d10cf2 0x2cb44f7832109be))) (q (q (w 0x221444088830c4a 0x83c01584a117ba 0x1ff2015c04910ee 0x262c56a83e50926) (w 0x4ae41d88790256 0x4ac4368ae90655 0x13143758603046a 0x288439986af098e)) (q (w 0x2cb44b8869512a2 0x4ae43a84df0b32 0x21f42f5886510fd 0x106c21d88750256) (w 0x105c1bd87df08fa 0x153c2a984df07de 0xcfc19e84691106 0xac0db84a106da))))) (q (q (q (q (w 0xae0248877041e 0x2d7c1e783430c8d 0x2b52107cb010aa2 0x11bc239848306aa) (w 0x288426384c5024a 0x109c4da8b2d13aa 0xdb4441883b10f2 0x21cc2508bdc824b)) (q (w 0x141c40e8875024a 0x83c26f89b90a36 0x12443b802b10f6 0xecc26d41259102) (w 0xe443c28938841f 0xd4c2ad83dd0dc2 0xac339888317b2 0xc8643e81250c0a))) (q (q (w 0xc844398bb50255 0x16642fe8603041a 0x1f7c43f85eb10fa 0xfbc20b837b1692) (w 0xcfc19e88830aa6 0x141c43a84df06da 0x21dc09281b71602 0x1abc4cf802b0092)) (q (w 0x2754577412b8d2a 0x49c4f64321936a 0x2d245e184c907e6 0xc8443f839710ca) (w 0x4ac23f84a110e6 0x26d459689d51442 0x137c1b6883b10f2 0x141c43a851b103a)))) (q (q (q (w 0x21dc09281b71602 0xa92015c02b0092 0x334076404984d2 0x106c23940ed823e) (w 0xd4c5d7412589b2 0x21dc1fd85eb10fa 0x5cc0798b588257 0x21f41a983e100fa)) (q (w 0x12244cf87fd0bd6 0x137c1fd85e10d2a 0x2e4a095c8770256 0x136426d843d0762) (w 0x120c0818b588907 0x124e4ac85468907 0x21cc24184df07f6 0x1f7a3c2c8770256))) (q (q (w 0xeac3fe808302f6 0x2b56439898b02e6 0x2b542678b6916b1 0x137c3c285e108fe) (w 0x21dc09588730906 0x12c39289fc8257 0x12141a983bb0907 0x1e1622883fb167e)) (q (w 0x1ff401c82c9145d 0x5e40bb847f0fbe 0x26741fd85470a86 0x27a4288881d12e2) (w 0x4ae09588748073 0x2eea577cb9f0b51 0xfec2a34b49826a 0x151c4c4867e973f)))))) (q (q (q (q (q (w 0x2e724c4c4f905f6 0x136c0b980d700be 0x1f3a5cec13509b2 0x2e7440e84f905be) (w 0x1a543578601046a 0xfec442887f0b9e 0x2eee03e83e0975f 0x21d25ecc07d02e5)) (q (w 0x2ebe0958877175e 0x136c20d838f14f9 0x2f641ef4a7d89b2 0x21d45ecc4db071e) (w 0x72c1bb896097bf 0x1a2c2e685fd0c02 0xb6c17882f705e6 0x13dc080886b04aa))) (q (q (w 0x2d6409a886d103a 0x11445ef81210292 0x1abc4ce85470a92 0x1a544b886fb133e) (w 0x20ec4378879165a 0xbce1fd88751102 0x20745acc9bb1701 0x267c1fd8bd9026a)) (q (w 0x21dc5d782f30d2a 0xfec4a242f390ea 0x2eea4a2c88509be 0x2e0656a817306a6) (w 0x19bc5d7c2c90ff9 0x151c23f81771777 0xac4b8899d0bc2 0xe44a24bd987f6)))) (q (q (q (w 0x21ec09582f309be 0xe643a88770056 0x4ae253849f0691 0x150a0fec06103f9) (w 0xcb2179c4f10902 0xf3449f49458592 0x133439d493f88be 0x2f5c26a473b871e)) (q (w 0x191416585e697af 0x7ec2cb86690cde 0x114424484850ffa 0x21bc43c85470a92) (w 0xb2433741fb8ce6 0x2f7e0e58aee8597 0x6e209cc13909b1 0x165401281d50546))) (q (q (w 0x165c3308b908373 0x191415c866a8cc3 0x2e461c78bd68573 0x178c34582e30b95) (w 0x9c25f0c3a7109a 0x2f8e17482ed01b2 0x158a5f2c5970bf9 0xe1455d4be78bd6)) (q (w 0x153c01c4be9867e 0x21ec5f4855297d7 0x21d45f5850516be 0x7aa5f5c02b0072) (w 0x153a0f5c6a90dc6 0x21d45f58bed8a0e 0x1e7c3054beb8072 0x2a8c5eb4bef936a))))) (q (q (q (q (w 0x2adc28284ab1547 0x2fac251887510f6 0x11ca01cc0390056 0x17ac43e8beb86a6) (w 0xe42138971169e 0x2c943fe4bf19102 0x131c20d80f7174e 0xfec2a38b810242)) (q (w 0x1ccc3a885eb10fa 0x13944a889710eb2 0x21cc44288770072 0x2b0c2fe4bf397e2) (w 0x27bc3af86af0cf2 0xa4c3264ac38eb6 0x131c20d8ba697eb 0x179418d868a97ef))) (q (q (w 0x1a2454f8bd097f3 0x2fae2138bea97a3 0x17f42cb82c70cdd 0x179c1fd87570b9a) (w 0x20745fc8bd10c8a 0xac43b84df09ce 0xe44a8878d17e6 0x25c45a78bea8eaf)) (q (w 0x19ba5e8c8810072 0x17f42cb8beb8b1a 0x1e225fdc5cd0bca 0xedc49c8491092e) (w 0x3dc1a4820d0ffa 0x165c2d786030bfa 0x19cc437887910f6 0xfec2f0802b0f1a)))) (q (q (q (w 0x190c2f38beb12a2 0x2ef2106c02b0c8a 0x172a248c5b106fe 0x24ec195838f0426) (w 0x207418d8bbd0696 0x8340cb849117b2 0x25c439985b50c86 0x12fc2b183fb17f6)) (q (w 0x1e343ab8bd110e6 0x17ac43e803912a2 0x836015887717e6 0x2a7c563833f0921) (w 0x2f44439820d0cd2 0xac43d85eb10fa 0x2d7a106c039097e 0x154a248c33f0686))) (q (q (w 0x2f745d9449787de 0x2fc44398039097e 0x181c5bd420d841a 0xe5c5c283fb0b9e) (w 0x220401c84e510ca 0x2e523abc59710fe 0x1ef43c4c6690c46 0x139443f802b12a2)) (q (w 0x21dc44287570072 0xc6c2f34757841a 0x207434583198632 0x130a18dc4df09ce) (w 0x21942f0842706e2 0x24ec2fe85cd0636 0x21bc2bc85ad07f6 0x21dc1cb802b1076))))))) (q (q (q (q (q (q (w 0x25443c685970eae 0x21fc4b887510e66 0x130e4408039041a 0xb640f4842d0005) (w 0x138436b871910da 0x20ec437887909c6 0xb662dc85cd0b7e 0x21cc16c8bb510c9)) (q (w 0xd2c1a98357069e 0x130c43e85570b02 0x1d44554879f0efa 0x22044b889b5165a) (w 0xe4106887f072e 0xd3e2cb875710ee 0x18042fe837317bd 0x21e42e683fb1276))) (q (q (w 0x130e2bc865110de 0xd2c18d81d50b29 0x138c33784c31276 0x9543ba431b89c2) (w 0x19a433786230c1a 0x16e42e686d710da 0x1df418d887d0aae 0x2cb43c687330f3e)) (q (w 0x22044a88971136a 0x83443f83970aba 0xac3ab88770072 0x2ee4439431b869e) (w 0x21943998751084e 0x21fc1cb888112e2 0xc6c43b8039041a 0xd3e26f8b448637)))) (q (q (q (w 0xd3c43286070cf1 0x2e143c687bd0bfa 0xe41cb888112a2 0x83443f85cf0636) (w 0xac43d8abb0b2e 0x130e442831b0922 0xd2c1a98bbd10e5 0x1d5e4dc854e8daf)) (q (w 0x16ac18d887b0986 0x1f2c43249398056 0xe418d8881084e 0x2dda55dc20d10fe) (w 0x6e44dc834b169a 0x1ccc55d887317b6 0x157425f887b12e2 0xe4106887f072e))) (q (q (w 0xc6c49c866f0986 0x17e42dc44c38056 0x2aa43be83dd0b02 0x25c44da8b2d0e66) (w 0x130c43e85570dae 0x21fc1cb831b0922 0x220401c84bf041a 0xe42728adb041b)) (q (w 0x139c5fc881c8637 0x2e6c43944c389be 0xfe43328b2a9273 0xe42f084e7103a) (w 0xc6c442820d08fe 0x178218dc8770056 0x109c5944abb89ca 0xc6c251873895b7))))) (q (q (q (q (w 0x220401c820d08fe 0xdfc23e40398056 0x7d4174420d8066 0x10ec106431b84d2) (w 0xfec2e78b0e841b 0x2ca62e68686961f 0x2d1614583150bcd 0x2d361e983c909a9)) (q (w 0x4aa5bbc50d1705 0x15225bdc43b169a 0x20743cb8bcb133a 0x16b418c83fb0cc2) (w 0x2ec218cc47f0cce 0xfec2c586190b9e 0xf642cb837f06d2 0x11f426f888510fe))) (q (q (w 0x198626f867e8b17 0x11fc55dcabb10ed 0xc8623f8320972b 0x11fc43b83a30bc1) (w 0x2e5601c8b9510ea 0x21ca5d1c3fb1745 0x2ec65ca83218642 0x180427a8afb17bd)) (q (w 0x2e8c28785e105e6 0x1e343ac83fb0b9e 0x2bee4b88b4f12a2 0x2e544398bb110fe) (w 0x19444378879110a 0x2e5623f88770056 0x147c40e817715d9 0x178c3fe8b8309be)))) (q (q (q (w 0x21dc43d812b0952 0xe45ca802b08fe 0xfe443b43218642 0x2e54015863908fe) (w 0x2dec5bb43f98072 0x16343354b778256 0x2e0c34482210632 0x18e443b8aeb09be)) (q (w 0xc660158039172a 0xd4c30c841b0f99 0x21cc18c887d0ac2 0xc841fc887516ee) (w 0x21ec23f8b950c72 0x284a18cc02b0072 0x165c4a8878d1746 0xdc41ee432190ee))) (q (q (w 0x112c063843107ee 0xe5c43285d5153a 0x188c33c85eb10fe 0x1ef439987510cd2) (w 0x21bc43c895112e2 0xc6401580390c0a 0xc8455d887709ca 0xa845b0886a87f3)) (q (w 0xe4153861d0496 0x131c0908b808543 0x151c15085d58836 0x1d6443b84e507f6) (w 0x25c43a8873312a2 0x19b444283f910fa 0xcba150c02b0632 0xfec301832f846a)))))) (q (q (q (q (q (w 0x188c331867d05e2 0x139401582a10f9b 0x25443de878d10ee 0x1752150c8850b2e) (w 0x151c4b887510e66 0x13944a8875907f6 0x3245b045d590ee 0xeaa218c44b0862)) (q (w 0x4840b6858d00de 0xdb42908431098e 0x21ac2ea8033067a 0x176440e887f057e) (w 0x21e42f08bd90b9e 0x1d4425f860510de 0x19bc153863b12e2 0x188c33e82f10cf2))) (q (q (w 0xe418c82a10cd2 0x21dc272802b10e6 0xfe443e89510f7a 0xe44038406f910a) (w 0x11b426284850902 0x156c30c876b0836 0xa862aa86050b6a 0xfc402380150e1d)) (q (w 0xf8c20e842907ee 0xe5c432878b153a 0x25c43a8873309ca 0x1f34150404786a6) (w 0x16042c2804710fe 0x2d3c3a88aa906a6 0x26d443e878d0f7a 0x165c190895112e2)))) (q (q (q (w 0xe441d886f10f2 0x11e43b84e50056 0x1784150c489175d 0x11c18c802b0cde) (w 0x2214037887709ca 0xf04106858a808f 0x3fc51a406f8876 0x10ec5b483c10dca)) (q (w 0xe418c804710ea 0x19a431186790532 0xc6443b802b00de 0xe40238875110a) (w 0x12a037c9510f7a 0x121438687270dce 0xfec2f08bab05e6 0x21dc43788790b6a))) (q (q (w 0x1e343ac8047110a 0x21cc4b8873312a2 0x21fa106c59700de 0x21dc2cb820d1746) (w 0x8364a8878d110a 0x188c33c85d90905 0x178417984850cd2 0xac437887907f6)) (q (w 0x11c442831910ee 0x1ccc4a887bd0eb2 0x83437385b512e2 0xaa037c06f10e6) (w 0x1ef444283190f12 0x1bc43f820d12a2 0x21f43c2850e80df 0x21e45d1887f0bd6))))) (q (q (q (q (w 0x1e34442887710de 0x21cc4b8873312a2 0x21d403784df0782 0x165c18c8039008e) (w 0x1c9c242870c841b 0x16d4373804b08e2 0x2eea179c86f10f2 0xbcc43f8afb0912)) (q (w 0x1944437887907f6 0x13c44b88b4f0e66 0x21cc43b888509ea 0xac03784df0782) (w 0xc6401c804710ea 0x2d145944047841a 0x2544037c78d0bfa 0x19b454f887707f6))) (q (q (w 0xc6431c86690b2e 0x11e01580470072 0x12c4106c3850aa5 0xac01c8047036e) (w 0xc66182832685e7 0x1dd2190c26916f1 0xbac43682d316c2 0x106c30b84c70242)) (q (w 0xac0db84b108fa 0x25c43a88875054e 0x25443de867d05e2 0xfde02380390c46) (w 0x19bc1fb837b0aa5 0x6dc25882f30cd2 0x221401580470072 0x1bac4f6847287ef)))) (q (q (q (w 0x21e42a984170fbe 0xe640db836d1076 0xfdc43986e707ba 0x173c43f85eb10fa) (w 0x1ccc5a786790bb2 0x21d44a889710f7a 0xbcc3348623110a 0xe402381b70962)) (q (w 0xbec43643f78056 0x14245d3814d103a 0x10ec1e0873b09ba 0x6ac13c8b608783) (w 0x161c2ce80150da6 0x1b7c43e855b0b02 0x12c39385eb0e12 0xf0443986e707c2))) (q (q (w 0x17642ed85cf10fe 0x1ccc55486790cfa 0x25444b889b50f7a 0x20ec43c83f7097e) (w 0x19a431188850c0a 0x12c4179866f054e 0xac01c8047036e 0x11c0db84b1092e)) (q (w 0x12c43e5802b0072 0xac0238039036e 0x18e410686688357 0xac01c81b70962) (w 0x2862015c1ab008e 0x2440b9403985f6 0x6ae0158b6a808f 0x16c2106c1331039)))))))) (q (q (q (q (q (q (q (w 0x1d3456a42f383ba 0x2c941d543c182ee 0x1ff43b183f795aa 0x1ce423f84690952) (w 0x4d402343f988fe 0x5dc0bd881d0fbe 0x1460288a908863 0x125e33c85bb0c56)) (q (w 0x173c2028401170a 0x150c2f8887d0aae 0x2cb43ac87bd0efa 0x21bc43c83f912a2) (w 0x220423f802b10e2 0xfe644281ab10fe 0x21da287c17b0ff9 0x115c4b443f987f2))) (q (q (w 0xfde23483f68ab7 0x12a43fe858595da 0x220439c847f10ee 0xf04576458b88fe) (w 0x11fc23484a90ffa 0x1b4e1d28bd68bab 0x12dc25789e90692 0x21c42188aec895f)) (q (w 0x12bc3fe847f0056 0x21ec2c588750baa 0xfe443b802b10e2 0x70e0e1896087f3) (w 0xee4103862b0c5a 0x19e42ff8b1d0bfa 0x173c5c285830b76 0x21fc43e87cf0aae)))) (q (q (q (w 0x2aa43be85ed0be2 0x26d4596878d0f7a 0x20ec437887912a2 0x165c440802b10e2) (w 0x17b414c44af910a 0x21c44a887bd0cf2 0x19a431188850056 0x190c5634299895e)) (q (w 0x16145dd44af867e 0x16160d4886a896f 0x16e41ce82bf0006 0x126c1fb85470bf2) (w 0x1c6436c8747096e 0x19bc3058423085a 0x165c2cd83b70c46 0x16042c38349158e))) (q (q (w 0x12bc5de834b06c2 0x17c443f887d0aae 0x2aa43cf877d0bda 0x25444da8b2d0eb2) (w 0x20ec437887910f6 0x12fc328802b10e2 0xfe414c84691102 0x165c165429990ee)) (q (w 0x2340438a34873b 0x27f439283a0811b 0x165c1ac85808743 0x188c06286690d46) (w 0x108e2ab860b0c22 0x182c308827b0c6d 0xe5421189fc885b 0x17b42f8887f10fa))))) (q (q (q (q (w 0x1e7c26284c7009e 0x121424087511552 0x21e44338971136a 0xac438883b10de) (w 0x19b2211c881084e 0x12de30586230592 0x1a1a106c20d10d9 0x108c439458b8bca)) (q (w 0xa661fc88770532 0x1b4a211c48908dd 0xac5ae45d58686 0x190e1c286688c6f) (w 0x21ac02182570005 0x3ec1d5871f0c22 0x6423e835b0836 0x16042c1834b06e2))) (q (q (w 0xe74439883b10de 0x151c2a183c10ffa 0x2e142e7849681f7 0x1ef4015886f10f2) (w 0x21fc596877d12a2 0xfb41d783aa84af 0xd2c23e843d011a 0x21cc01588710b02)) (q (w 0x11f21d5c9b51552 0xe3c305841b1502 0x17e433485b90c46 0x95c44283ab0b2e) (w 0x100420284090fbe 0x1e7c3be80fb07de 0x26d459687591552 0x17b443f855712a2)))) (q (q (q (w 0xac438887b10e6 0x2f9207dc88110ea 0x95c33483ab8772 0x173c33c8b1d0c46) (w 0x1ef43c68557170a 0xebe43f887d12a2 0xf0620481790a8d 0x144440e80910fbe)) (q (w 0xac4388bd707da 0xd2c4a8875908d2 0x19b45a28686887b 0x69c12744978b9a) (w 0x183412582a510d6 0x125c31186630c16 0xd242e885d30b5e 0x10f41c783a50b72))) (q (q (w 0x16042c18351034a 0x21c443c887b0b2e 0x1e7c55485570056 0x2204596877d136a) (w 0xa861508aec849f 0x21c41508431175d 0x12bc127866f0056 0x21fc43d83af110a)) (q (w 0x21d443e80fb0bda 0x93e440802b10e2 0xa86235839d0b01 0x150c21887fd096e) (w 0x1e7c12783ef0a8e 0x25444da87591552 0x3ec2f6887f0aae 0xa6443a863710fa)))))) (q (q (q (q (q (w 0x220443b802b10e2 0x188c33840fb87f2 0xa664248600849f 0x156a1cec1790fbd) (w 0x189433e43af88be 0x10c64a5854487f3 0x1b6400c871d06b5 0x101420086270b06)) (q (w 0x21e44aa8a1b0b32 0x2aa443e802b10de 0x1d642ab8543136a 0x11a4441887d12a2) (w 0x10f6440888316fe 0x174c2ff82050b75 0x160c03881c5031e 0x100431386290cbe))) (q (q (w 0x21e450d8599080a 0x1e342ab883b10de 0x26d455489510f56 0x71643e8b2d0efa) (w 0x1d6421e87930a86 0x220443f888312a2 0x10f636c871c840b 0x21dc0d586370409)) (q (w 0xc442f340fb81f6 0xca41228bc8840b 0x102415387df065a 0x812235c5430cbe) (w 0xcfc2914205862a 0x12de1848a2c892f 0x18ca2adc2bf0651 0x2df2313c0710f4e)))) (q (q (q (w 0x2f4a331c46907ee 0x1ef45a786790c46 0x17c42b0895112e2 0x25642a2866310e6) (w 0x22140d5887f0b9e 0x3ec43b802b10e2 0x23411180b68cc7 0x2d141c6843f0d0e)) (q (w 0x2a7c56386190b1a 0x12a42b0866d0cd2 0x10243fe85f10fbe 0x15142a183f707de) (w 0xac438887b12b2 0x220c33181ab0c72 0x2ac2111c87701f6 0x2dbc5c1438d878e))) (q (q (w 0xfde31c83a5099a 0x158430c841b15c9 0x6ac11188730c6e 0x3ec44186630c72) (w 0x133631187dc8447 0x25443ac87ab08d5 0x2f4a235c87d0b32 0x286c4b88623169e)) (q (w 0x198c31b846a8da7 0x189a111c8770446 0x21fa235c28308a6 0x11ac33c46638bda) (w 0x52c26e446b8cfe 0x82c36a414b8882 0x17f430087a50b3a 0x114c14184010c66))))) (q (q (q (q (w 0x1ef458e867908d6 0x173c4a887cf0f1a 0x18dc43e81ab10fe 0x20ec4378879110a) (w 0x88c07d860510ee 0xfdc262887488a7 0x1f7c04683ed071e 0x25c403787510812)) (q (w 0x18e4015887112a2 0x186430d80dd0836 0x2b1c2b0837f070a 0x2a7c2cb81ab0c6e) (w 0x114c31c866d0cd2 0x3ec43b887b1106 0x262a037c22308fe 0x88c24c87fd090e))) (q (q (w 0x12e2037c06f10ee 0xa1c137408d88ae 0x88e13682ee81f7 0x2efa1fbc3c71571) (w 0x1c43d34453848a 0x17f4424854888d7 0x16ec58e80508973 0x1a545c2877d0d5e)) (q (w 0x21bc43c8557165a 0x2e3443f85cf0056 0x13c401588710356 0x21dc03784e509ea) (w 0xe8c028c8851102 0x1bc44284e510ea 0x110409c43a390ee 0x149c5a487de8273)))) (q (q (q (w 0x1d6426f84f9103a 0x1bc272887512a2 0xb2a2cec877110a 0x25442e7878d17ca) (w 0x221426d83ad10fe 0x1ff409a802b10e2 0x11fc29d87930912 0x20741d188730b3a)) (q (w 0x221427284f910ea 0xb2e03784df10ee 0x17e42c180190b01 0x10b426085b905b2) (w 0x21f43398557038a 0x298c3be89710ea2 0x1e9c4da8aa9165a 0x21bc43c840500e2))) (q (q (w 0x1bc43b84e309c2 0x25443ac85490cc6 0xac43888770596 0xe8e43a88810c6e) (w 0x130416c81050b09 0xddc33486230c16 0x16042c388830b2e 0xb2c037887712aa)) (q (w 0x25c43a8855708fe 0x2aa45968a630efa 0x10b216cc87d136a 0x642c18599176a) (w 0x1c438387a706b6 0xb641a5837113fa 0xb2c339886f10f2 0x21dc03784e109c6))))))) (q (q (q (q (q (q (w 0x155c23f802b10e6 0x26d45548b2d14c6 0x6ac43f85f110fa 0x220401588710746) (w 0x1eac32c42d990ea 0x1d643c681fa86ef 0xb2c2da84c312a2 0x10b20fdc06f10ee)) (q (w 0x21fc2ab8b2d14c6 0x1e9c31b887d03f6 0x121c3c9848500e2 0x109c1d1847f0a76) (w 0x138c27082d908d2 0x21dc437887910ea 0x2204165867300de 0xc0f4886c83f7))) (q (q (w 0x64217842b0612 0x1a142c085830c46 0x16e42e685f90d16 0x27f41c787350b7e) (w 0x106c22684d50e32 0x137c41d886f10f2 0xe2ab835f097e 0x182c22a846b0859)) (q (w 0xd7c0e284050006 0x1df45318aa90a92 0x254459689b50eb2 0x21e42f6887f0aae) (w 0x19cc037887710de 0xac43881fb0596 0xe440863710fa 0x220a0e2ca2b174d)))) (q (q (q (w 0xd2c1b08955158e 0x134c30583ed0c46 0x21c443d81c50836 0xa8421642d98056) (w 0x122403887fd0f4e 0x21cc3c98487090a 0x11fc339886f10f2 0xa8643e88810aae)) (q (w 0x1a2434283cf16c9 0x106c305862306c3 0x2b2c15081c505b2 0x298c554835f14fa) (w 0x155c59689b50efa 0x11fc22885ed10fe 0x7ec31b887d0006 0x21dc01588711102))) (q (q (w 0xe165806f09be 0x188c31c8a1b1105 0x1e343c385fc838b 0xb2c26f859912a2) (w 0x21f429d84e7103a 0x1a220fdc06f10ee 0x207416584df062e 0xa8643b806f09ce)) (q (w 0x18e40e281fb1105 0x17a20fdc0030596 0x7ec15042d98686 0x21d401588710be2) (w 0x188406c8b9283f7 0x13644b485f10ac2 0x1bc26f843b1456 0xac43881fb0006))))) (q (q (q (q (w 0xa86424860281b3 0x19b21d1c4090a4e 0x1e4c2448639175e 0x21b2260c87308fe) (w 0x26f409082e10d1e 0xbc4110824b0bd2 0x21c434286890c36 0x130e2b081c50056)) (q (w 0x36431b84c10356 0x21dc165800303f6 0x2c7a001c06f09be 0x2074028813913b2) (w 0x221427284f910ea 0x1bc26f802b10e2 0x114c3fe405190ee 0xcac162824881b3))) (q (q (w 0x1ff44dd83170652 0x2e8209cc7df02f6 0xca41958689051e 0x28d20d5c3171376) (w 0x6ac40e41fb81e6 0x2d6440e813916b2 0x1bc26f800300a2 0x189450d400390ee)) (q (w 0x1be4ba82ea80a3 0x4e62628a2308e5 0x6ae23f84a31271 0x81c315836f0385) (w 0x16042c185ff0506 0x165c3e786790bfa 0x6ac2a68acf09be 0x27bc35783950b76)))) (q (q (q (w 0x2e145a78aa90efa 0x25c44da8b2d0d2a 0x21bc43c88810aae 0xc24889c51076) (w 0x173c2f8887d10f6 0xac43885ed10fe 0x12c42a941ab910a 0x12444e281ab036e)) (q (w 0xac438887b0006 0x1dcc5c241ab90ea 0x21d42ab86250fa2 0x2cb44f789b50f3e) (w 0x17c443e81ab1106 0xac43885ed10fe 0x133450d41c3910a 0x1584248847f0942))) (q (q (w 0xac43885ed0be2 0x22040db81ab1106 0x27142a980030386 0x21c443d80030922) (w 0x14145eb41ab8056 0x220a0e1cab70946 0x21ec23f81c300a2 0xe3c0d580030922)) (q (w 0x21f44408557170a 0x22142f6887f0be2 0x95a028c02b10e2 0x220c1b68acf0756) (w 0x137c28287d116be 0x27bc35780510a9a 0x155c5968695170a 0xc24889c51102)))))) (q (q (q (q (q (w 0x173c2f8887d10f6 0xac43885ed10fe 0x1460d584bf110a 0x128444186d310e5) (w 0x17c42b0847f0962 0x6dc01588710bda 0x27142a9800300a2 0xac43880030922)) (q (w 0x26e42a8405190f6 0x2714103c4b10357 0x21ec01588710922 0x14212bc00300a2) (w 0x21ec24889c50356 0x6ae001802b10e2 0x1844435824b0549 0x21cc3fe8427055e))) (q (q (w 0xa9c0d584a10966 0x16642c1865f034a 0x2aa43cf89470aae 0x17c44da887f10fa) (w 0x21c412b88830bda 0x21d444080030056 0x12444e2855308fe 0xc015887110f6)) (q (w 0x15840e287dc8357 0x11fc25085ed0be2 0x144248802b10e2 0x154c00181ab036e) (w 0xac4388491138a 0x27d20d5c00310f6 0x17a40ce82210c96 0x7162838ab70c8e)))) (q (q (q (w 0x135423a8acb07d9 0x7141d289bd17ae 0x6ac28385ed0a9a 0x21ec24889c500a2) (w 0x71601588710006 0x11fc0e285f10985 0x6ac283854d0bda 0xc24889c500a2)) (q (w 0xe43d802b10e2 0x19b2015c2050651 0x24fc33440518c8a 0x1a8443b41ab8d0a) (w 0x81e1038552838b 0x1a1a12bc6410d11 0x1e6c26542838c82 0xdbe34c80028597))) (q (q (w 0xdbc442887b040d 0xe5600181c50b8a 0x7941d5c6b305b9 0x158c56d85cb0e8a) (w 0x114e44085eb10fa 0x114c43f83970595 0xc5c436881d0252 0x1a2c21382f10612)) (q (w 0x128c1e783c510e6 0x220434e8883156e 0x11fc1c1893f036e 0xdbc442800310f6) (w 0x6dc31c86428597 0x21c4165854e88a7 0xc0e2839510ea 0x172c1c7813888eb))))) (q (q (q (q (w 0x17ac43e85630dae 0x4e643a8881084e 0x6943a986f50539 0x17dc1cb8595098a) (w 0x84c09c887f0aba 0x1634213832b10d6 0x1a0434182a7057e 0x2f04334866f10e6)) (q (w 0x144c4dc837b070a 0x114c440847509be 0xb2c1b7888510f6 0x21c400181c5072a) (w 0x4e600185c510ea 0xa0e2c6a10005 0x26e44db42cb932a 0x21ec1b7c4b1156e))) (q (q (w 0xb2c0e288770272 0x4e2229c0030b8a 0x21dc229887b1366 0x154209cc2cb038a) (w 0xf145eb44538a0e 0x171455b84a30956 0x141c1ca8383036e 0x71443b8699110a)) (q (w 0xe09c800310f6 0x21da1cac40b156d 0x2fb416541c5838a 0xe0e280030272) (w 0x1a1a09cc28f0651 0x11945fa41c5843a 0x1a1a165c66d0652 0x163c1524475851e)))) (q (q (q (w 0xa1c436831f10d6 0x8642d885e70606 0xe24196832903ba 0xcb2260c0030cce) (w 0xe242d981dd03c2 0x118432641e18982 0xa6429344c18cd6 0xa4c33542998812)) (q (w 0xa9407e82728987 0x133627c87548997 0x134e27c81790ea9 0x283a2a6c6910f05) (w 0x5cc1c0887f0dce 0x1534098817b0b9e 0x3d44398a350ffa 0x21ac07e87c10202))) (q (q (w 0x2074183886d063e 0x91c3ef840909a6 0xcb411a82190bce 0xbc4261866b0c46) (w 0x221400186910652 0x7860f0847f10ee 0x2e2c01984a710e5 0x21d41388b190836)) (q (w 0x2d4c0a0887d10e2 0x17ac17485ed0242 0x11fc34881f505da 0x1ee42c683050586) (w 0x2d4c43a4033857e 0x21fc0198a9909ca 0x1f7c0bd82990b9e 0x1ff41958235048a))))))))) (q (q (q (q (q (q (q (q (w 0x1ee42c682c9060a 0x2214001869103c2 0x2072019c47f10ee 0x139427c8875173a) (w 0x1e5c4ce854309be 0x21f41fd85990c06 0x1a442f685eb10e2 0xc196823508fe)) (q (w 0x3d4287829883c3 0xc7c123886b0fbe 0xc1c187886d0bce 0x86411a80030d22) (w 0xfec5ae887c83eb 0x1abc2ff86010b32 0x207427c867f0f8a 0x78443f85cf03ea))) (q (q (w 0xc348832d046a 0x21dc19482f108fe 0xa5c12c41e19106 0x1564305860d084a) (w 0x1aac354876d0dd2 0x2a3c43641f585ae 0xadc142886b063e 0x137c08d816e84b3)) (q (w 0x10244b985430ffa 0x179c122821b0fbe 0x11fc348825984b2 0xa5e001832b03b2) (w 0x1a4414b8ad70eb9 0xa5e153847f0006 0x1abc30083fb16b9 0x21f42e786910ebe)))) (q (q (q (w 0x21fc12c842592fa 0xa9c23f8691052e 0xc19581d9046a 0x5dc08c87fc84b3) (w 0x1ed414bc99d0a8a 0x11fc00186910cbe 0x3643ef450f854e 0x10942a2817902ee)) (q (w 0x166443e85eb10fe 0x96440e84f90a1e 0x1a44195823503b2 0x366153847f0006) (w 0x179c18f82bb10d5 0xa2c183831310da 0x1a4431286ac84b3 0x143e27c850e8b0b))) (q (q (w 0x173c33f82970f8d 0x166443e85eb10fe 0x96440e84f90a1e 0xc34880d905e2) (w 0x17ec32f40d988fe 0x3640f042978cfe 0x21dc44280331106 0x18c431782d68067)) (q (w 0x16942d181f481b3 0x253c17f82fd05f6 0x1f4433c865d0cb2 0x292434886250cfa) (w 0x251c3ad89ef0eb2 0x1d843fe41e18eba 0xb5c15982ad03eb 0x180c2ff865f080a))))) (q (q (q (q (w 0x1a4441d886f10f2 0x1a442d2865f0392 0x1694159865e8393 0x168c30142b38d22) (w 0x36217ec691080a 0x18c431782fd0392 0x19fc311866d1106 0x1abc4f789470cfa)) (q (w 0x21e43af875b0eba 0x8d4348883b10de 0xc19482f1065a 0xc7c0bb81f48393) (w 0xc0c187886d103a 0x10243ef82470bce 0x1a440e485450a86 0xc194832d0432))) (q (q (w 0x3ac22e84d68393 0x8451a8b8700be 0x4d443580fd01ea 0xc3c436831f163e) (w 0x13e443a881d060e 0x179a0fac4df09ca 0x86433682931592 0x7245428329065a)) (q (w 0x726001832903ea 0x131a17ecb6b10fd 0x724442445d8252 0x172a0e4c03310ee) (w 0x13241c786690c2a 0x2d4c0a0887504e2 0x2a642cb82e90242 0x1d24357887f0c06)))) (q (q (q (w 0xa643ac875f0b9e 0x1f7c0bd840912e6 0x87412282130ffa 0xafc2c682c30592) (w 0x8d400186910f72 0x17ac212887e8a1f 0x251c32f859910fa 0x109600186910eba)) (q (w 0x21ac0bb831f0419 0x179c16082b70ffa 0x1f7c048824502e6 0x150c1fd840910e2) (w 0x143c44184250a8a 0x1a44195823503b2 0x1632106c2a70006 0xa5a287c7b9060a))) (q (q (w 0x1d7421289ef128e 0xa5e00186910eb6 0x2442f3821f0175 0x1f7c3fe8871058a) (w 0x5e40bb83ef07f6 0x220c14b85450a86 0xa2c12c881d0a1e 0x1a4410682f10646)) (q (w 0x5b2106c2a70006 0x9662c68b530436 0x5b410d80af0491 0xcac0ec8135163e) (w 0x13e40fa8875103a 0xc10684df09ca 0x5145fb8874815f 0x21fc54c812116a6)))))) (q (q (q (q (q (w 0x1d6456187490b9e 0x10240bd88730a8e 0x9143fe87df0912 0x1a443dc858d0592) (w 0x96440e41f58006 0x137c27284f910ea 0x2a14287832b03ea 0x22140e48003015e)) (q (w 0x1882019c03310ee 0x23c43540af8b92 0x7d609789de8393 0x1264106c0f70ffd) (w 0x96629c889d13d6 0xb5a14bc2fb0cfd 0x7d2212c5a30b4a 0x122444641f58262))) (q (q (w 0x163e07780ff0ffe 0x167628c85150691 0x16ce176828705dd 0x2254007800d13bd) (w 0x17ee09f82ec8b8b 0x171231bc4e71631 0x115c221464d8012 0x1a0622f8aaa8cc7)) (q (w 0x1b4e26d80db09a9 0x5ca36bc9470cb1 0x115c5a346df8266 0x1bae4eb8a508dcb) (w 0xa02383c26505d1 0x2254326428188d6 0x1936209855088d7 0x91c384c2c50659)))) (q (q (q (w 0xc4c18785c48e1b 0x1c7e16083288b8b 0x9145c44727861e 0x1cee121886a8e73) (w 0x7a3a6c30f0651 0x7e05b80bb03b6 0x1d56189830f08d5 0x186a3adc947129d)) (q (w 0x2c423b9c2650c7a 0xc0c23547178e2e 0x87c03c4775860a 0x1f823c1c16902d6) (w 0x1b8c0f6478587fe 0xb04162846a83db 0x1dc63b8860a8dc7 0x1e1e06a80210315))) (q (q (w 0x9ba3c4c0d50315 0x1e6e31086190512 0x2a223d3c5d70cf5 0x3fc0b98103028e) (w 0x2a223dac9c314b6 0x1ed404a809901fe 0x10ec31047b59386 0x186414486208f83)) (q (w 0x9bc31047c78876 0x1ed23e3c43b0f8e 0x8dc0c747b58bea 0x1f360fb8bce8f97) (w 0x29344ba80af0765 0x3fc42840af8292 0x1ed443a47cf8206 0x219c296887690cf))))) (q (q (q (q (w 0x51c53348678f6a 0x252e3da88769273 0x255612481d90651 0x25a640280ff0ff5) (w 0x252c29787b510e5 0x26560a381729317 0x21c44c580ff13b1 0x252e4a585310f6a)) (q (w 0x252c0b981471725 0x1ed4433898b01fe 0x219e12a860e8f6b 0xd6a4a5ca3f1239) (w 0x183a1adc331087a 0x1a0c5fa443d94c6 0x26de31c86189317 0x26f608080fd1321))) (q (q (w 0x2574222845909b5 0x1400581089387 0xa94080878893d7 0x286e52b867a9433) (w 0x26aa516c4590889 0x74c5354a4981e6 0x4040dd8199032e 0xe342a841bb854a)) (q (w 0x295e2e7867a871b 0xdaa00fc01f1599 0x1a452f436b86fa 0x155c306406580ca) (w 0x299e184868694b7 0x1f92535c35307c1 0xffc3014a7d87f6 0x1a841fd84b89503)))) (q (q (q (w 0x2a1627c85448973 0xf7a544c6990bf9 0x1a845914a9187f6 0x139c59084c89533) (w 0x1fca54ec6930d22 0x243884aab8486 0x22558c919001a 0x2ac255cc23f0476)) (q (w 0x206a55dc23f0476 0x802561c23f0476 0x4642a74acb842a 0x2b361a2834715d2) (w 0x1ddc2644ad5897e 0x240c4871309de 0x2b54349800d1036 0xb041958985060e))) (q (q (w 0x244d64777858a 0x1c6a56ac8ad001a 0x13bc2f7867f0b9e 0x1a4400680090e26) (w 0x1ddc3a487bd159a 0x26142f382f1097e 0xc7c0778ad5060e 0xb0416282bd08d6)) (q (w 0x2544e347778656 0x23dc0a4817301e6 0x2b360a482ee930b 0x206c004818910a2) (w 0x2b543bb8985001a 0x11ac18f85e701de 0x1dde16282c1057a 0x265c4c2c31f1359))))))) (q (q (q (q (q (q (w 0x5cc0798ad7812a 0x26164c289de95b7 0x2b96453831f111d 0x2b6c07981471309) (w 0x29ea57dc0ef15d7 0x17cc0de4a7b857a 0x1e541ef41bd8466 0x2bd23cac6930992)) (q (w 0x264c2f78899072e 0x1a44420881f113e 0x6f418a83130d26 0xaf4162821501e6) (w 0x2bd6195830514f6 0x22c41cb83ff0f29 0x3bc4c24b1d8bde 0x29ec07981bd012a))) (q (q (w 0xb1415e8305042a 0x3438d4b218656 0x6f2591c91501e6 0x2842592c1f7012a) (w 0x62c51b82ef072e 0x3cc594cb250312 0x2b542f785f51646 0x1ddc18f85e701de)) (q (w 0xb0415e8b2108d6 0x5e454e4777858a 0xfec0908a111652 0x44177871b0e26) (w 0x23c2f78307146e 0x26ac0de832b013a 0x3cc59281890316 0x17d45864b2181de)))) (q (q (q (w 0xb1415e8b209647 0xc142f34b218eee 0xb04590832b164b 0x29ee53d8b21858a) (w 0x2b9256dc0ef15b5 0x29ec3718af515d6 0x2b92575c2bd1642 0x2b6c575814315ea)) (q (w 0xaf45908a7b0dc6 0x228c58e87e295d7 0x2b9403e809d011e 0x13e40038143037a) (w 0x16c0de4af58242 0x2b6c57a80f3130a 0xcac18982151042 0x2bd60078ad495b7))) (q (q (w 0x22b44548a0315b6 0x2c8453d8aeb063e 0xb1416082bd0eee 0x280e11d886a8eef) (w 0x29ee15e831f0dc6 0x89c04a818b05cd 0x2b6e07780f302e6 0x5140c4818b05d1)) (q (w 0xc8c0778adb01e6 0x2b6e3bb8a7b13f2 0x3bc176814503f5 0x227a0fdc5e70426) (w 0x2bae26f84ef0d16 0x29ec4fc8adb03f5 0xb1416087770646 0x1dde0fb818883f7))))) (q (q (q (q (w 0x111a4fcc14505d9 0xf7a53dc4cf08b2 0xffc1cb8aa712da 0xe5c5ab8a9a92db) (w 0x25b256dc6930d22 0x25da4b6c6930d22 0x2a7258ec61b13fe 0x652590c39707fa)) (q (w 0x196a594c0950132 0x10c432e4b458b32 0x2d1e14582e88863 0x2f8a5a4c27105d1) (w 0x11642214b538616 0x2a36546864a96af 0x17a24c0c981042e 0x1a243438b5987a6))) (q (q (w 0x2da62f988ae96cb 0x15725b5c5ef1161 0x22622aec5950bd6 0x8c41774b6f8bde) (w 0x2d1e1428b4696ef 0x8ca5bcc5f51115 0x19220eac1d903aa 0x139c41c4649951a)) (q (w 0x5044d54a8d89ca 0x1ff25bdc8a9028a 0x20825bec81d02ee 0x186a5bfc80102ee) (w 0x1a4431b4b818aca 0x20dc24c87f88c6f 0x23fc24c8806970b 0x5ec204894c9717)))) (q (q (q (w 0x1f7c43e8877171b 0x6da5cac8830ffa 0x26456b4b9d8942 0x2b5418f846a95af) (w 0x7c4081898495ab 0x2b5c56a823b0466 0x2e8608282c3058e 0x3c235831f1159)) (q (w 0x2e8607f8ba0974f 0x2b5a5d7c0250379 0x7c40de4bb181fe 0x9456a89850476) (w 0xb1c5d08bb101fe 0x2e863dc81050586 0x13242dc85cd15d5 0x180c3c687490ef6))) (q (q (w 0xe5c2ab859907fe 0x226444b888b1136 0x17bc2f985f51702 0xc8c121828f0fc2) (w 0x6f457282cd046a 0x207c030814703aa 0x4840fa897f130a 0x1a440b980ff0206)) (q (w 0x2e8444e81fb0d26 0x2bae18f810510d6 0x2bac04c80ff132d 0x2bae18f810510d6) (w 0x68a3e5c0710f95 0xf723b6c6ab0eda 0xe5c1ef4bb3872e 0x15441e8816e976b)))))) (q (q (q (q (q (w 0xa3c1664bb98a32 0x18453d81d51702 0x25fc56b89ad02e6 0xdec23e80ff0206) (w 0x153c42285530832 0x17d40508ba103f6 0x414575888714a6 0x754030820094f7)) (q (w 0xb345d88bbb82e6 0x180c11a832b0516 0x11fc32f87b30d5e 0x291c153869114f6) (w 0x22bc2cc85ef03f6 0xffc5d088b50be6 0x221c52985f51146 0x22a253dcaeb020a))) (q (q (w 0x17cc4578a7b171a 0x7ec40082a70d26 0x221c5298ba1116a 0x6f253dc10515d6) (w 0x26b40308b8d83aa 0x23c0b980ff0206 0x294c53d87e30486 0x29ee0828aeb110e)) (q (w 0x4412181891719 0x5cc07f8103028a 0x2540084aeb94f6 0x2baa5d0c099011e) (w 0x2bae07f8ba1020a 0x7dc08180ff0311 0x20bc59089029763 0xb0c16380089643)))) (q (q (q (w 0x2f265d88a7a977f 0x6f4191878905d1 0x7540818105028a 0x2f2e53d8bc902e6) (w 0xc243ca84ef1351 0x1f4116832b07fe 0x17bc38d8bd1872e 0x4840998a110e26)) (q (w 0x26404e8a3715d6 0x29ec07f8bcb012a 0x2f4e3c482ee95d7 0x2f2c04c809515d6) (w 0x2e4a575ca7b1792 0xcac10982ed028a 0x2bac2c6830501fe 0x13e44804bc994f6))) (q (q (w 0x1fca5e5ca8d1052 0x23f25ecc7f70c4a 0x1a442184bdd8c4a 0x17417644318d26) (w 0x2e4c5efc14502e6 0x29ec07f8aeb0612 0x2e765ce80329727 0x220c44084ef0b09)) (q (w 0x14a25f2c81d110a 0xca5f5c54f108a 0x12445f54bed8d26 0x2f7c183869117da) (w 0x4140b9805f0e02 0x2e7407f8a35028a 0x1a4c52a82ef04e2 0x5cc02e8b9303f6))))) (q (q (q (q (w 0x40c51a8145020a 0x1c0653d80ff15d6 0x22023d4c6930f51 0x106c2138b938c3e) (w 0x2fb643a88730b8e 0x1ea426f84ef155d 0x2074441848d17da 0x7fc43a88730ffa)) (q (w 0x524099812113d6 0xa3c1618a5505d2 0x1c040fd819d050a 0x13bc23f87a8955f) (w 0x484099881d17d6 0x1a442488885097e 0x5cc3c382ea97db 0x12245f688768f0f))) (q (q (w 0x221427781210f52 0x2faa5f8c133103a 0xcc24881b70962 0x1a4419581d9059a) (w 0x2fce25f81fb0d26 0xb342f386390389 0x7ec5f9832b03b2 0x76410985e697e7)) (q (w 0x2fcc13882e90656 0x27ac3c380d30266 0x2abe0fd8aaf0e02 0x2abc43a81490f0d) (w 0x2abe38081fb13d6 0x225a5f9c6390d0d 0x84c5a44bf78aae 0x1ea5a4cbbf0586)))) (q (q (q (w 0x2fe605a80bd07a2 0x14e455783090065 0x6741244bfb8d26 0x2c045748aae97fb) (w 0x12441eb81b7067a 0x220a5ffc86b0d22 0xc24246832b1692 0x22042138bed0f52)) (q (w 0x7ec3fe887b17fe 0x28d4090870110e6 0xf5c43a8141028a 0x2d265fd887710d6) (w 0x2ffc2c6828f14e1 0xc244dd86890a9e 0x13bc273888510ee 0x21d440e8b4909be))) (q (q (w 0xf5e43583d70266 0x188c5cb85c70c3d 0x13bc5f286ad0446 0x207444280d7091a) (w 0xc2408487891106 0x84178850f060e 0x1a440b989eb155e 0x1ff43808873054e)) (q (w 0x2e4a111c3d703f6 0x172426f86c90b0a 0x35c5cb848d14fe 0x4243c48883110a) (w 0x84178850f0612 0x21d40b989eb155e 0x21cc3fe83d70446 0x88e15381fb0e02)))))))) (q (q (q (q (q (w 0xf5e51a805d179d 0x2e5c1d68b27013d 0x2c06b80d509ba 0x5cc010822307ae) (w 0x143e18183050bce 0x52c5cb83ad015d 0x8400580d704da 0xf458a40af82e6)) (q (w 0x21ec29583491626 0x1a4c34887be8297 0x11fc3368792875b 0x141443b8179075a) (w 0x116420d86170296 0x136c4ae87df09be 0x17402f808305de 0x143c0578a350212))) (q (q (w 0xc14181881d0bce 0x5cc0108223060e 0x2f7c3c340af88d2 0xf5c02f8aa48297) (w 0x5cc01080ff146a 0xc240578872875b 0x2c92057c14b075a 0x17b404f43ad8606)) (q (w 0x2e5c19683ad048e 0x5cc3c482230296 0x143e010817287af 0x6dc5ce84b30211) (w 0x12445f582ef04e2 0x1a440b9805d0066 0xf5c00580af0d26 0xc0c18483070a1e)))) (q (q (q (w 0x2202057c2230652 0x1ff45f881b7084e 0x52443a86930066 0x14a458043d7815e) (w 0xcc1eb8491067a 0x52409986930d22 0x40c0798873015e 0xc240a28141146a)) (q (w 0x2be1118329015e 0x88e19582e30465 0x27b21ebc3030651 0x2d1a1c8c3990722) (w 0x2ae418183290452 0x2034287c0250446 0x2bc04c817301e6 0x1a1c0fc8b588b1b))) (q (q (w 0xa3c5a385c98d12 0x1e1e0a281728c2f 0x17d438d8adb146d 0xc0c4fb84ef0bde) (w 0x48419482f10612 0x1e1c19681731422 0x1e1c3898793815e 0xbba3dfc1fb01de)) (q (w 0x254113895d8316 0x2662552c32d14ff 0x17bc38d896d141a 0x2a94508832d046a) (w 0x1f40fd8ba1146e 0x3bc057809d012a 0x98c17347bf8f7e 0x8ec11f800f0606))))) (q (q (q (q (w 0x5045bb4263844e 0x2543fd8789141b 0x2abe2c687bf015e 0x1fea56dc14102e5) (w 0x2abc2c687bf0f0e 0xcaa2c6caaf15b6 0x26404a87fb04c6 0x2034099830702e6)) (q (w 0x3bc131c58d015e 0x29fc18383248f0f 0x2bc09980990f0e 0x98e13181fb0b1a) (w 0x59c0b583d500f1 0x163413186de8f0f 0x26453f832484c7 0x16363808108864b))) (q (q (w 0xc1c0b98099064a 0x98c08580af0266 0x4245758aa4864b 0x98c08580af0132) (w 0x2d1c19447bf82e6 0x2641198ab90606 0x2a96114822294ff 0x143a557c6231609)) (q (w 0x17bc38d89150132 0x143e3df8145015e 0xba2171c2e30655 0x2c842a8827115d2) (w 0x235420c87dd02ea 0xd1c41787ed11ee 0x6841a08577068a 0x88c552824314fe)))) (w 0x15942fa8103004a 0xc9413180af0132 0x143c3df81490242 0x447)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,11677712446),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,62871522110316104501043340),(15,557135889458902941634789490828),(21,139100570370216),(25,138553498910814),(28,517286693199637728055689100903967705489437),(29,954875282531164297),(35,13892796561),(36,1094477526137757862),(37,6775141880085588885621298107613254),(40,1139547609419415733),(43,792727552393306248),(50,16616688715103144019930474951534026758),(55,8965964399367460831366),(56,14942313105852063088706),(70,8265118743802924302488),(83,1139544311555596466),(87,102816552435775),(101,15975249690491451768851),(103,66498742345067553988214924),(108,2535600817311067929355453626384418),(118,65289816507438526236926088),(125,851282596369686674),(131,38689094629935189986885658),(138,589385676642052962123636704885187606093834),(146,103371275130816213738512454),(149,1121521666105204940),(156,16443211957),(165,12617998490),(178,121508719665298),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,14905419600110310195234),(200,92918531571846),(201,95117554827398),(202,99515601338502),(209,194621209362531),(213,76473745668182069678473425),(219,133605763907758),(220,8560329705973257543854),(221,623991299897477058095354331292),(222,55012618834602977764950150),(223,1035927981531652230),(225,616567287988934789903635087562),(226,1139544858761240749),(228,100065290084406),(232,12617965721),(234,833262149740863630),(235,1049465172316979367),(240,480499473734255568198226914068165044748317),(245,247605539200120032794440384522),(246,1751958532116537354),(250,819741454247182390),(253,12416393279),(254,837765199746654363),(255,1053937981860438154),(256,1053944578930204810),(258,139100905914536),(259,1139547610225058000),(262,118209714241560),(263,70730278001249820706291850),(273,842273195675410495),(295,1121523865061097589),(296,213862662848611),(299,1139544311153000629),(300,1116992769656299574),(301,11289920813158069854226),(302,11289920815357093109778),(305,102816551526424),(311,837769598330101906),(312,1089971177462849682),(313,1089973376486105234),(320,4192714342501109059612010883309064809450373186),(321,1139544312226742453),(331,114852675792881974466011165),(332,316945294633278682408251818001),(336,1589841044185940016),(345,13872496527367234461721),(348,1139547610493149365),(357,9298280542512569057464),(363,2535571101611267883558907536539682),(364,130307833110700),(367,1441853),(369,102816149758107),(377,128108541313201),(382,11677810766),(396,102816686669997),(397,8966176069101918019757),(400,73450729886136926427529384),(402,842273196413698111),(407,12617973809),(412,4103511361706986547238525150220001306152075330),(413,14794739153262386675778),(423,123709554401361),(429,247614002861602096447494873094),(430,12027736546106405347334),(431,1630361895557636173),(432,1139544861848600785),(435,1040450275608510671),(436,8486475169637500305608),(437,1035947225669755014),(439,9335174022963675209935),(443,15200693644017212915800),(444,129661131472797063147208712),(448,38689205292383034577305632),(454,8412728726838685819080),(456,2028466291749516073564784185065478),(458,9187505493132019638479),(462,783705506509496349),(463,12175256455500821782538),(464,2150183031385254387290908018622474),(465,316944085707459067779077111825),(469,15975159623998677270554),(470,103916399607976),(471,1058466323519676623),(479,12322848430735546228806),(480,106390194929471084095053841),(481,124523344331401877609070604),(491,12550865077),(498,15200693644016407478352),(499,1013428677844287695),(500,1843295),(501,8043744272225300602907),(507,1026942225236975816),(508,114852675792889122835365948),(520,1026937277300465809),(529,12618009847264073891865),(530,2535600814893068716180202670424098),(534,921139219441970303187357958226),(535,916177787583101432530488442964),(536,299616551934913580619765579808),(537,12470512453668838203410),(542,1878064824006098994),(553,139103322202320),(558,104575551798932480008347677),(565,819754099772031030),(570,1139540460714795189),(573,1507389),(577,3724368744495445259213762556098501381221564482),(581,122408203798455938494070850),(584,123709353738368),(585,38689205319407381120532512),(587,8265136760399987286172),(599,9335174024063388156117),(603,1139513521605910652),(604,32644834489263166111473696),(608,76171514204269013099806900),(609,1121523863249158325),(613,8929061902373466046630),(614,2596457949339663019895266176401437),(617,2596457949339663019895266176376849),(639,2028478672963555933725056765018140),(640,2515266406971510306941989988876316),(647,842273195675172927),(658,1135030266232520860),(659,12986944728738331623441),(678,37783211994015006775017520),(684,194620672491619),(685,16711647415),(686,1089998668676251814),(688,15705358563),(689,16242229475),(690,1859759),(706,309521584070553927758970847288),(709,1139544861915447469),(710,6826115045977398231103),(711,819735952796360758),(718,1026944424931295389),(719,20106703344301110340738612848971055138),(720,963870386151424146),(724,13282196222757367775272),(728,128108541313192),(729,102816485294234),(737,1612355193965133894),(738,6973689007363905863734),(740,76473560948512811589664939),(746,8929215044004330725581),(752,38689205319407381657542718),(755,98967724851368),(756,130307833036972),(765,986391685037899933),(779,76471494908671857383563436),(787,2434178864865468816033824912195636),(793,13724918087124272185396),(794,13724936101522781667380),(795,240187873930756292923244126234),(801,1121530462131069129),(803,9335169527061367455956),(804,9150688575525389566132),(805,1117027414004367540),(806,123709823770769),(807,1135043461982617780),(816,14020520861914041778236),(817,981904030141407378),(832,8412728729038447386824),(839,38689094494810157191938074),(842,233105055793214),(849,14351864145614343323654),(850,38689094575885396851802126),(851,11326598117525976858630),(852,14315123789751604543522),(853,15089887040847405711394),(854,316950433453554841513812787256),(855,3481969),(856,499761),(857,3547451),(858,102266796662930),(859,3481873),(860,3547409),(861,14499591230488700059682),(864,3318037),(868,136355885326525),(869,3547417),(870,3416349),(871,3547421),(873,120960977551507),(874,14794739135668052885538),(875,15532735037343984844888),(876,14499591248083033849922),(877,237503102304318),(878,11745312907),(879,12550643854),(880,3187043),(881,833265998165647414),(882,119861331804371),(883,1058441575782801479),(884,3186995),(885,12655042961844489355320),(886,16616688732438838669006218255830958086),(888,3449143),(889,2810167),(890,3547447),(892,3121467),(893,3416379),(894,3039547),(896,14429921343),(897,1040450275608510665),(898,3350845),(899,1094478076094881962),(900,11812544665),(901,1035908187906162790),(902,11342651537),(903,2028448957264014187361744988487686),(904,1089951383434608754),(905,702641815480746012),(906,1116972981198831736),(907,109416789780675346681192522),(908,15052993570294320398402),(909,1053922586415644778),(911,12617949337),(912,8929282601297611768013),(913,130307833077932),(914,3187019),(915,12147990681),(916,1026924631171670191),(917,106390194929471084095537231),(919,76473561155699288189870284),(920,15101198425),(921,3514703),(922,3187027),(924,11611119761),(925,100067437584438),(927,9150593986187910349000),(929,1139536064882999453),(932,3383643),(933,284754017687187866719888007194),(934,12349513885),(936,3514715),(938,851280396406726710),(939,1139536065151566024),(941,1896081971361931352),(944,11678195766),(945,4612122917624927993888),(947,1094500066461655184),(948,222109000089699),(950,282281160255261575416230772770),(951,1139544312227045589),(952,1616856045618741330),(953,1121529913046163637),(954,851283146125410358),(955,842269349062525062),(957,3383659),(958,3416427),(959,3481963),(960,123708816728209),(961,66498447057536491931697290),(962,819734302455095350),(963,56825859908998741122744458),(964,12013617286),(965,826976288808761382545797021775),(969,463045191995706942204500500509),(970,227808473242741080245412249614),(973,8966135548799832473746),(974,3121521),(975,3449203),(979,114852675792886373519163437),(980,27808651554922487624491034),(983,15101239504),(984,851282595832750218),(986,1835103),(988,1121498574213201983),(989,94905288935628472513347613),(991,842273196212371519),(992,1094498968963571890),(995,73450582456316567458594962),(997,16617053857906804222948496783427518481),(998,73146911988719982226849931),(999,119861196963930),(1000,114852675792889122835488860),(1001,102266997989522),(1002,1026944424595849416),(1003,123709823754443),(1006,9003105606939157643476),(1021,684627416971264024),(1037,8412526043962317013138),(1054,136905573990583),(1056,851282044666724406),(1058,15101264077),(1060,3023201),(1062,1139539913039519898),(1064,981864992377716826),(1066,1008905283852796000),(1068,133605831188693),(1070,38690090803656415873843256),(1072,190773858123838),(1074,316944992291134308760995618878),(1075,13651113095329265180727),(1076,1135006073687965820),(1179,1094495120471548102),(1180,1008926723457204320),(1181,1504255607157899334),(1182,196819561537603),(1183,125359158403281),(1184,3383655),(1185,1117019166458323040),(1186,16711549081),(1187,3449209),(1188,3088753),(1189,15369437304),(1190,299612622926008835875686055961),(1191,1693419988130259032),(1192,227057741840446),(1193,1103507267595632840),(1194,846774048403062928),(1195,38690090862203211029659704),(1196,194072393007166),(1197,38689205319405182097276960),(1198,6899847980176219652230),(1199,1035907085978312785),(1200,2028448957264014187371642338213922),(1201,3481959),(1202,1914086473058533414),(1203,38690090862208159234850878),(1204,684623018655924248),(1205,1026940026280878283),(1206,309517351944683000478742749198),(1207,4722852928810314760254),(1208,235304079048766),(1209,12986944728738331566097),(1210,1094477525801844870),(1211,1135043461982617785),(1212,14020088512500382261301),(1213,38689611192819047526432838),(1214,37783396456964790304571440),(1215,837771247731761298),(1216,76473708765660331235451051),(1217,1026944424864342170),(1218,6863008530825745580095),(1219,1121520012542247048),(1220,2596457946921811380661609713369117),(1221,1103514964445528253),(1222,10268360758),(1223,13892968602),(1224,963850593868234838),(1225,100065155334198),(1226,14698004619),(1227,819735406127923254),(1228,1134987380043858044),(1229,1116996073896181912),(1230,3514721),(1231,3481935),(1232,38690238395623403522867248),(1233,136904298651801),(1234,2892123),(1235,3121499),(1236,1134987379708313724),(1237,1008886590141939808),(1238,837749804301860922),(1239,1135009373028253852),(1240,8412728729038447321295),(1241,1139536065151566031),(1242,230906032537662),(1243,1139547611231699154),(1244,1139536065151606984),(1245,16980345005),(1246,117660026224726),(1247,119861130412127),(1248,1139536065151590554),(1249,599229175598864247485581377675),(1250,1026944424327389391),(1251,125903880405126),(1252,7822338331537795268742),(1253,118209983660095),(1254,1094498968963555482),(1255,6369280803736156874078513518837819),(1256,16980418780),(1257,9335065931624279081170),(1258,3449175),(1259,3383639),(1260,13892731023),(1261,1139544860908986573),(1262,626472622208433566263493066932),(1263,819735405792378934),(1264,197370927890494),(1265,28413003779757911835197454),(1266,12617900205),(1267,16979976365),(1268,1139536064883155144),(1269,117659959230603),(1270,2028466291749516060052333485178886),(1271,3416445),(1272,963874235985084474),(1273,8523422686684984516783),(1274,1139544861244612796),(1275,138550546145404),(1276,103366643761291),(1277,963869287847886934),(1278,14315123807345938333762),(1279,133605831123122),(1280,16980418748),(1281,100067437813814),(1282,8670983144970466771151),(1283,1139547611231617208),(1284,16309330098),(1285,139100771729562),(1286,842270998598410383),(1287,9597706318),(1288,102814740168794),(1289,15503573098),(1290,2580791),(1291,1139547611231699122),(1292,101167352037514),(1293,13909421561056567590972),(1294,3383631),(1295,2892111),(1296,3416411),(1297,2842967),(1298,1139547611231748312),(1299,16644833409),(1300,1013429776818987146),(1301,990912328639307915),(1302,1089992620221554834),(1303,995414277253963912),(1304,8486484121853924925523),(1305,8929260079443331440723),(1306,95667310641286),(1307,927821796849270862),(1308,16309330130),(1309,134704738697353),(1310,102816619602090),(1311,16711983288),(1312,9298167939323382202461),(1313,38690090808156716429410352),(1314,10335953035),(1315,1116994424628682904),(1316,1008890438969540704),(1317,8634062630277010899082),(1318,120410617782426),(1319,9298010295746184970396),(1320,15200693644016407478328),(1321,102266258841655),(1322,102816753819802),(1323,14020102025498824892476),(1324,7896039728446677811286),(1325,13651113095330943262770),(1326,381132868086438622484051445136945460682762),(1327,2028404384168011861222355525255174),(1328,1058466873409224843),(1329,3416435),(1330,13651153631026661179442),(1331,139104597409979),(1332,1053944579265749130),(1333,100949106390486919353589774),(1334,120960977617083),(1335,114852675792886373586575389),(1336,1117027414004408500),(1337,13872528070709252653112),(1338,1666466560019808306),(1339,139104060407925),(1340,111225898316020939988795409),(1341,118209983750207),(1342,927820694585745424),(1344,13577380156182440050705),(1345,139104060407989),(1346,871548477895258300936769241117),(1347,94904919870141509616984090),(1348,1657393389597687888),(1349,761188061149233288),(1350,1134992874514653275),(1351,12550815901),(1352,12322861942084184129550),(1353,1035928531488850087),(1354,8006823787225169404044),(1355,139104597278907),(1356,1657384043480358991),(1357,14020102025498220789820),(1358,240187873635572358946872336410),(1359,136905573990569),(1360,9335115471767989592245),(1361,599231896087867832412541731028),(1363,13577380167729191452720),(1364,3449191),(1365,1089968428347703312),(1366,15101296721),(1367,133602609111123),(1368,8929034874177625145458),(1369,123709555384477),(1370,1026944424662982860),(1371,1121521666642092236),(1372,1026919682966675591),(1373,8929034876926873976946),(1374,1026944424931451080),(1375,76171477315282266889027794),(1376,113643749955257344492765209),(1377,8412526043962652614802),(1378,136903694680169),(1379,9187577553475574890696),(1380,1121515066820534441),(1381,1053946229137170570),(1382,120409074057386),(1383,9298280542513307254996),(1384,1094498968359362743),(1385,1117016417008984216),(1386,56221766037665589102788671),(1387,6863008546769201127487),(1388,1482928),(1389,12550561934),(1390,139103322112205),(1391,62871522002217068255076486),(1392,123709823754385),(1393,1204366),(1394,981886985562701887),(1395,316950433453550339013697060920),(1398,38689205319407381657403424),(1399,2434149150677748508063339809095720),(1400,1026944424864284875),(1401,1094477526070542490),(1402,8412553066109837049914),(1403,102815948423322),(1404,927821797184815182),(1405,8080511673882777952319),(1406,12349481133),(1407,1507501),(1408,15101296841),(1409,9335169527061367455961),(1411,990912329109119178),(1412,84629271881429189285584913),(1413,1053937981860438171),(1414,8634067138824709456076),(1415,309517352424379428233867362383),(1416,1630371791766306890),(1417,1026944424662892697),(1419,134702725243050),(1420,316941969902793790644325449754),(1421,12282347658),(1422,9298276039463032791218),(1423,14698127502),(1425,8634067138824709439663),(1428,99517547561103),(1429,16980050077),(1430,228707009282110),(1431,316950432568012044583183843357),(1432,12618036868861905264719),(1433,113652604423940673194557481),(1434,8633918497494601515146),(1435,12550865053),(1436,209465555796030),(1437,38690238436163497690366014),(1438,13577380167728990126157),(1439,12322888965331752706122),(1440,38689205310397983312445510),(1441,1163291),(1442,13872528070710125191224),(1443,102816753819818),(1445,13909268420525617135642),(1446,130306826453197),(1447,3514711),(1448,15637872809),(1449,76473487157030168680571050),(1450,8117522241875204046988),(1451,995415378779332754),(1453,1666466560019808338),(1454,15503573070),(1455,1013422079767593088),(1456,4722789855323237048370),(1457,38690090763106424826773529),(1458,1139544861848338604),(1459,316950432973840416403817455645),(1460,102266326270010),(1461,102266326302778),(1462,15101296729),(1463,100067303047222),(1464,100617260703910),(1465,1121529913046130869),(1466,75264635318071910108684488),(1468,100067302817846),(1469,1008891537675518010),(1470,783712107270774817),(1471,6862891440531216744481),(1472,134156727500975),(1473,1139547611231781084),(1474,9150287705671201398812),(1475,120956816359563),(1476,11812577437),(1477,9150566928848098377817),(1478,55919534564749182701256838),(1479,127005270614033),(1480,8929215044004330766411),(1482,614087780985101512457100967992),(1484,8043618171440365387911),(1485,12618090912057635045463),(1487,106390194929471084095463456),(1488,96217066496016),(1489,111225898334037537991696463),(1490,120960977551547),(1491,56221766037665589102796863),(1492,139100771664026),(1493,13577380167728990117965),(1494,1139544861848600780),(1495,55012618834602977765154958),(1496,118210050777259),(1497,100949253964441708053258310),(1498,100949253964441708053258254),(1499,118761684885575),(1500,1013422628717961364),(1501,70729023469513376548593806),(1502,8929206035155875692742),(1503,1121521663957368967),(1504,8929206035155875668169),(1505,12617996333166656872455),(1506,940945655755223051409396727853),(1507,1089975025887764626),(1508,136903627579455),(1509,1135026963334570077),(1510,8412566572510404124811),(1511,8929066404872709161106),(1512,17083251900258464317587494468141679165361960992785),(1513,842266599142539398),(1514,846779545692643467),(1515,8929215044004330766538),(1516,9298248963432396005392),(1517,8929264583050610270409),(1518,8929205985121787617370),(1520,76473229078274415552733371),(1521,8929070911221921120426),(1523,16242270435),(1524,76171514204266814009647305),(1525,9298172442927037055132),(1527,38689906390261073732845630),(1529,1139547611231781052),(1530,1135041812513849533),(1531,8486321992267675230262),(1532,53199082445646305766228104),(1534,815248851011436688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc116858d0f25 0x88c38982630216 0x98e3df8145064a 0x2745d08bd1146d) (w 0x5140a488510242 0x1e4c1718b8c8b1b 0x88c38982630b1a 0xc943df81450a1e)) (q (w 0x98e56d8223815e 0x2bc1318a0d0445 0x98e06b8a4a815f 0xcfc29442e38016) (w 0x3540574325867a 0x2f2c52040af8446 0x143e1928b008447 0xa822c6c2c70659))) (q (q (w 0xa644b9862f084a 0xa860ba840909a6 0xca23c9c3ef0e61 0x8ca30bc3030c2e) (w 0x9040d7808b8116 0x105420b8348835f 0x26e44f485228483 0x148e2328743079a)) (q (w 0x19ac336838903ad 0x1efe2cc85fe83af 0x1a2a506c309064d 0x1a92291c6870a46) (w 0x1842352c535072e 0xb1c5064a418f3e 0x2a961cb84c894ff 0x25ba3b8c7710b01)))) (q (q (q (w 0x1a2a4b7c6990b9e 0x16ac1a44adb89be 0x2bae15f82a495d3 0x25962ab89650d29) (w 0x2c1645a848d1001 0x2c5644e848d0ffd 0xb0c3aa89e508d5 0xd241c2866f058e)) (q (w 0x572590c8950a2a 0x1f405281730242 0x225c553835307c2 0x1b3c50e86af1132) (w 0x1ef43e285ef0be6 0x1a0c44f867d0f92 0x11ac11d832b05e2 0xb1c1618623111a))) (q (q (w 0x19bc33481751792 0x103c1c287e11116 0xfbc3498691082e 0x153c590881f09be) (w 0x2b1a052c8450aa6 0x23c20c4b218be6 0x11945904b25813a 0x21142a780a50692)) (q (w 0x86423540a5912a 0xca4196829303ba 0x223453d866d0cde 0x11fc05288910912) (w 0x2c8618f82cf10d6 0x3fc2678ad702e5 0x2c9e1bd832508fa 0x2c9c5a4c5f50831))))) (q (q (q (q (w 0x90c3aa846b0622 0xca4196823f0432 0x29ec42285530a9e 0x2c5424c888d1122) (w 0x21ac3ff8b21113a 0x29ee18f82cf08fe 0x2c8619682a30465 0x18459082430831)) (q (w 0x5cc4de85f5164f 0xcb25acc105164a 0x123438a82bf0e52 0x17d459387fb138e) (w 0x154c0b980fd0202 0x1c52593c47f108a 0x2c9a5bbc7fb091a 0x11fc4228553164a))) (q (q (w 0xcac1218b48964f 0x154c53d8b59164e 0x2c82593c47f108a 0x1ca419441f183e2) (w 0x2d261a082b71643 0x2dda5acc2bf0cdd 0x2ae400689fb001e 0xca419682191692)) (q (w 0x8ec0f84b938682 0x26420f8c095001a 0x40407e81f116ee 0x4145ac8b93056e) (w 0x154c5938341070a 0x2862593ca7b08fe 0x340078b93830e 0xcb414982191572)))) (q (q (q (w 0xafc51f866d0652 0x121c2468808972f 0x2054244890a973b 0x4144774bc9973a) (w 0x238c24c880497a3 0x2f245e8810517bf 0x29ec23f8b27172e 0x2f4615d832c964f)) (q (w 0x29ec5938be5847e 0xcfc1a18418964f 0x2f245ef88ee97db 0x200c24488cc9793) (w 0x2fee3c685fc97e3 0xdfe23e837f06d1 0x2ffe48384891021 0x300640984891211))) (q (q (w 0x300e11d8315064d 0x21ca602c22b0549 0x220c2468c07820a 0x154c1a4838516b2) (w 0x21ec23f8491108a 0x21dc2448c069813 0x29ec59387fd1812 0x19b412c4a7b8d22)) (q (w 0x3d4448846b0526 0x8ec11f832908fe 0xc7c3b081fb065a 0xe1c01f4b2794f6) (w 0x28bc11f8243180f 0x3cc2a9854f065a 0x2c9c3b08c0983f6 0x1d8653d831f08fe)))))) (q (q (q (q (q (w 0x1c6a53dc2c90651 0x24545df800d001e 0x2bba593c2c70586 0x2bbe2b58331069a) (w 0x222a605c2c9166d 0x16403d4c0d87f6 0x914123846a80b3 0x30462848982981f)) (q (w 0x304e2a8849d1389 0x92260acab50aa5 0x12843404c178482 0x3bc07989de8d03) (w 0x1c8e10e87229833 0x1b921f4c3e90f69 0x11944c546e588ee 0x26f608289bc9317))) (q (q (w 0x2f7a371c2bd0dc5 0x3d460c4b9d973a 0x2a9e34c8aa697bf 0x206a2c7c0fd0b1d) (w 0x1a5c1fc481b801e 0x306634c8a9a87f3 0x2b525cdc5331735 0x14d43c54ad5974e)) (q (w 0x2e9e1c18bc08f17 0x12e2019c7b50065 0x1a845cf44b98a62 0x2afe51c8abe973f) (w 0x189a257c347095d 0x1a845d146278ade 0xe8619983a09747 0x185a356c6910d59)))) (q (q (q (w 0x28fc0eb4617833a 0xb8e0a182e283af 0x2bba591c5ef1645 0x1a744b34aef86a6) (w 0x1d9e0d0876692cf 0x2b9a56fc00515bd 0x14dc5e14ae78d2e 0x178635085e09783)) (q (w 0x2c3a599c69d1665 0x15b416b4b0f8a62 0xa66350829885af 0x134a212c56b0849) (w 0x15b406c44d38d36 0x167e2b5859e81b3 0x70a5cac7b51729 0x1a741f241c38956))) (q (q (w 0x2eae34c8baa87cb 0x2a42211c52f0845 0x14c45cf4a918a62 0x1f4634e87d0973f) (w 0x1f325e1c50d17c1 0x14c42f047cd8016 0x178629a88648a63 0xce2432c69b1311)) (q (w 0x2cc444543398d3a 0x26262f985f5112e 0xed25f0ca470631 0x2bd2031c06309a2) (w 0x193c30d44d1915a 0x1a4c4f1464f93fe 0xfe427d82d695eb 0x306e188881f113e))))) (q (q (q (q (w 0xd4c60ec5f3112d 0x1d8457acaf5183f 0x2232610c99300fa 0x1f43b080ff15ea) (w 0x21ac1678ad71326 0x8fc2e24af5863e 0x207c0fd832d0652 0x15240bd81790ffe)) (q (w 0x2643b086930d22 0xc7c435808f0fc2 0x278e1a989e28b8b 0x173c11a82df0cf5) (w 0x227431c889f154e 0x226430d8623129e 0x17bc2b286b5112e 0x21ac3b086910be6))) (q (q (w 0x1ef43d5878d063e 0x2bd4167817301a6 0xbc41878c1a85bf 0x306e13a883f1112) (w 0x19743438625113d 0x306c19482a7051e 0x1d8434885a30b4a 0x8ca60dc5cd063e)) (q (w 0x27ac01285ef1596 0xcac0fd87010212 0x2b2e0b980d3065a 0xb0c3358645113d) (w 0x306c44c889d154e 0x226c3de87ab0bde 0x8fc56a860105be 0x8d430185970476)))) (q (q (q (w 0xb3c4358af51596 0xb7e3c68691063e 0x1afc19d85a70da9 0x56c061844f01ca) (w 0x22243b081290c6e 0x2b5413a8893107e 0x1f840bc823b047e 0xc7c43582cf0486)) (q (w 0x30c57d8ae48187 0x1d7c36786af0c06 0x176c2ec85490eca 0x134c0bc886509f2) (w 0x1d54188881f113e 0x42c0fd832905e2 0x8d43b086930d22 0x8fc56a82430fc2))) (q (q (w 0xb3c18f886b0476 0xa84335889c8187 0xa4c188881f113e 0x1a4417883230eaa) (w 0x9d4449883f1112 0x1ffc11d823f15aa 0x1f843498761046a 0xc7c167886b0486)) (q (w 0x364343889e81cb 0x22742d185a50cba 0xca4153828f0586 0x251c301859701ca) (w 0x1d7c3ae85cd0d5e 0x1ffc0bd89730532 0x8fc3f08ad50186 0x1a4411a82430476))))))) (q (q (q (q (q (q (w 0x222443587610d26 0x39618f82cf107e 0x2eea150cbaf0465 0x394565444f8bde) (w 0x39618f82cf10d6 0xcb43808c1f1119 0x1a4c03e886b07c2 0x3944c982df143a)) (q (w 0x297a269c31f1122 0x1160e780450422 0x5ec05580a9005a 0x1ffc300860304ea) (w 0x8ec11f80c315aa 0x1ae435784d3046a 0x3043f087650ebe 0x2b5c04785c507be))) (q (q (w 0x2244072807d1326 0x21ac16786930d22 0xc7c449883f1112 0x2a2060c2df143a) (w 0x21aa022c0ab008a 0x1e1a054c31f045a 0x2c18780e9025e 0x2a60548ae28187)) (q (w 0x15444fe83b70831 0xc426f80e31602 0x1b3c056815d02ae 0xca2072c1750d72) (w 0x176c44f831108ea 0x3943cc86010b9a 0x1a44354806505ee 0x8d4449883f1112)))) (q (q (q (w 0x2b5413a82430fc2 0x4841ec823b047e 0x21ac0548ad702e6 0x39616780c1063e) (w 0xb0c074c4c30651 0x180c1598597113a 0x1d8434887990f6e 0x8ec11f8ad5046a)) (q (w 0x73e167831f10d6 0xd3444684a30149 0x2a044fe879706f2 0x1ac0e6889d01c6) (w 0x2b40898b09021e 0xbc0e786b90d96 0x1d8434886a301ca 0x8d4449883f1112))) (q (q (w 0x5d403f80810182 0xc7c43582430fc2 0x73c365810e814b 0x90c3f08761005e) (w 0x55a017c31f10d6 0x44405182a708f6 0x5d436586cf021e 0x19f406c82b481cb)) (q (w 0xb5c35d84fb0dee 0xbc4188889f0bb6 0x222434882a70652 0x2b5413a8893107e) (w 0xc7c435823b047e 0x2a8444f41cf859e 0x137c17882fb0652 0x1b14366815902ae))))) (q (q (q (q (w 0xc405181cf0222 0x5d411d823f15aa 0x90c3f080e50f92 0x1d84167831f10d6) (w 0x108403840318b9a 0x223444e846f0b46 0x1d8434987010586 0x8fc56a88931112)) (q (w 0xb3c18f886b0476 0x12c1b987188147 0x227c55384ef09f6 0xca4178831102b6) (w 0x63c35587250146 0x2b403580690d52 0x1b1c36286b70d9a 0x18043018031021e))) (q (q (w 0x37c01780e50f32 0x1a4c3488175014a 0x224c41f88890ec2 0x8d416f89d7143a) (w 0x2b5413a82430fc2 0x5cc090823b047e 0xc7c43580a915ae 0x2624446402f859e)) (q (w 0x1a4c0fa81030063 0x5cc18f886b0ec2 0x1a4c3b089888097 0xc7c43582df13ae) (w 0x223c1cb8b6e80d3 0x22340818985028e 0xbc1ef817300d2 0x1a4c56b804b103e)))) (q (q (q (w 0x275c3ff80a9143a 0xc7c167886b05be 0xbe18f886b16f2 0xbc60484a50061) (w 0xc7c43587610d26 0xbe06082df13ae 0x1c044468c211595 0x21ac167802f065a)) (q (w 0xd541f0402f863e 0x21aa018c6930102 0x137c26c404b983a 0x1ae2f9886a80d3) (w 0x21aa051c5eb1131 0x1940ae40a58bde 0x2a60028b9880cb 0x222c56582430f09))) (q (q (w 0xc7c167886b0bea 0x23c3c240ad805e 0x21ac01780ad1326 0xff43fb402f863e) (w 0x2adc41e40ad91be 0xafc32f88828183 0xadc2f3410f854e 0xd4c49441578576)) (q (w 0x1a44266415991be 0x6d40eb415d8d26 0xbc15f832c836b 0x5cc0308232839f) (w 0x1bac23841d7812a 0x1a4c34883530b32 0x28dc38a870b0423 0xbc3b08101137a)))))) (q (q (q (q (q (w 0xcb407e82a703ae 0x17d42f981cf005e 0x9d626f8aac83af 0xad649485991269) (w 0x25416fc13102e5 0x75c151832c85ef 0x17d446841d7805e 0x1f92151c7eb07fe)) (q (w 0x2cc4438431f8bea 0x137c60c887f0bda 0x21cc5698b5f1602 0xcac0fd870105e2) (w 0x1eac4eb8693065a 0x166432f87ad13de 0x1a440e781d71106 0x19cc0eb80330ec2))) (q (q (w 0x75c339803286f3 0x68c1c985b88843 0x1aa435586e10e32 0x1f0c3bd89470566) (w 0x173c60c88710f7a 0x18bc2f5887f0be2 0x137c35685850c62 0x2b4c5af836d1602)) (q (w 0x1c0417887fd0406 0xcb419581fb02ae 0x1a441bc887d0842 0x21e441d802f0ec2) (w 0x73c0eb888310de 0xcac18a81568347 0xbc0d18885065a 0xa9c19641a383ae)))) (q (q (q (w 0x284a0d1c1a3039f 0x75e0d18235154e 0x2582159c2a708f5 0x56c3fe827f01c6) (w 0x91c3ef817901ea 0xca418b8205103a 0xa9c43788791076 0xc4158804481c7)) (q (w 0x2df41ef81230fbe 0x91c4398a0f0ffa 0x2c6c07a807d103a 0x5cc18b82051396) (w 0x8d401786930652 0x21e441d82cf0346 0xc609082a710de 0x38a022c0810155))) (q (q (w 0xbc2e885d30062 0x22143b286cf0d72 0x16942d181d70566 0x8d43af86af0c02) (w 0x150c3ac8a1d0346 0x284c3b086910d26 0x1ff40218a5c8063 0x91c3ef80f51636)) (q (w 0x1a1c43f82050ba2 0x21bc43c883b0bd6 0x1b2c017881d0b9a 0x36444286230eca) (w 0x18043ae89470cba 0x1a4c2a1875f0d5e 0x1a440d182350ec2 0x1a1a055c86f1076))))) (q (q (q (q (w 0x36444280ab062e 0x168c018865d0c46 0x251c437883b0b4a 0x1abc30085cd0eba) (w 0x1d8434985430ebe 0xc634881a3046a 0x18e426581b10055 0x1ee433580330572)) (q (w 0xbc16780311106 0xca2018c5390b2e 0x91c122820502ae 0x1f7c071c0330157) (w 0x38a0adc5390812 0x1a1401940e38a72 0x17341a585950c2a 0x1ff40bd82990702))) (q (q (w 0xa944e580f510e6 0x9240cc81d30996 0x1d84349869102ae 0xb3c0ad8539046a) (w 0x6c63ef802f0346 0x86410e8adb0065 0xc426f80e30362 0x68c017853902b6)) (q (w 0x9442dd40318b2e 0x25e43e882d10d52 0x1e3c3bd89ef0cfe 0x1a442e78aa70f1a) (w 0x21e441d81a3046a 0x15e42f5887f171e 0x2d7c58084df1106 0xafc0fd870115a6)))) (q (q (q (w 0x2d2a0d8c691005e 0x188c438865d072e 0x17ac43f86870be2 0x220c15387610d26) (w 0x141c43a812909be 0x2d7c580851b103a 0xafc0fd870115a6 0x2214348802f0652)) (q (w 0xafc44185a50362 0x91410e83290fbe 0xbc0d182030432 0x1920d8c03110ee) (w 0x39404086cf01c2 0x10a426487950ea6 0x4a43d483ff072e 0x141c2f8887510e2))) (q (q (w 0x2c0443f887309be 0x6dc2f589cb02ea 0x1f7c07a84cb0ffa 0x70412381d3103a) (w 0x1a4c10283111656 0x21e441d81a30ec2 0xca4178802f10de 0x164c30d4065859e)) (q (w 0x91c2f38287054a 0x17c443883ff0fbe 0x6dc25886c902ae 0x15442a981570652) (w 0x15405b40e187de 0x1f7c1c58083148a 0x272c07a83ff0976 0x28d433585f110e2)))))))) (q (q (q (q (q (q (q (w 0x154c070810117ea 0x1f14357860107de 0x8d443f85cf1832 0x3f434884910346) (w 0x2214167832905e2 0x17ac017815700ca 0x6640e984ca81c3 0x154458081b7182e)) (q (w 0x6c40ab80e109be 0x1a4401888770922 0xbc43d82cf0346 0x15456f40318b2e) (w 0x3960708a450712 0xca410c80650639 0x180a032c2cf0346 0x8d4017869102b6))) (q (q (w 0x43a0d8c0310346 0x43e01787610d22 0x26742a480e30739 0x1a440ad81b10f2e) (w 0x68c01787610d26 0x207403280e390ee 0x38e071881c80cb 0x154426f80e50491)) (q (w 0x2c6c07a8c170aa6 0x6640ce80e30922 0x21ec0d1869100ca 0x2a045ae4065805e) (w 0x9143d987df0d5e 0x194071c157021e 0xbc0d182350d22 0x251c08740658062)))) (q (q (q (w 0xcc0d88b2b0f22 0x396032803110ee 0x3ac26f8b871635 0x179c0ee80f501c2) (w 0x1d3407e83290432 0x1244032802f0346 0x1a44071869101ca 0xc40d18235005e)) (q (w 0xca414381ba8063 0x66415b874d0056 0x1e344a085c28057 0x16644388a810dce) (w 0x15542b088830bda 0x2c0434187dd0cd6 0x8d43488491036e 0x91c3ef81dd10fa))) (q (q (w 0x132c19489cb10e6 0x68c018802b03a6 0x27b2032c2cf005e 0x2d041de835906a2) (w 0x139c58c8299153a 0x1d8434986910812 0x21e441d81a3046a 0x386094803110fa)) (q (w 0x21dc0db80650a1d 0x21cc3fe817501c2 0x28644e580f50086 0x91c0e987df0996) (w 0x68c018802b10ea 0x19640e82cf005e 0xac0328afd0bcd 0xb3c01781a30062))))) (q (q (q (q (w 0x283c1ff89e280cb 0x4c4439817300fa 0x74c3ef8a191396 0xca410c85e7048e) (w 0x21f43b0869300ca 0xbc0d180310056 0x9ac4ec4065859e 0x106c1c7862107da)) (q (w 0x2074094845d0992 0x2214343851b0c92 0x17b443f85610b9e 0xfbc438855306fa) (w 0x180c2ff8a8109be 0x2d7c3a486af1602 0x43c56987ab0f66 0x8742cc87df172a))) (q (q (w 0x55c3808883048a 0xa9c0fd8323057e 0x1a4c348802b00ca 0xb3c0d18235005e) (w 0x19643a803110fa 0xa9c0fd82bf1729 0x132a070c031005e 0xae433586391526)) (q (w 0x180c2cb85991106 0x5e4293875f0d5e 0x10240708b2b103a 0x21dc01980ab0fbe) (w 0xbc3b086930d22 0x21f416781a3046a 0x128c5eb40ab8062 0x153c4b581b713ba)))) (q (q (q (w 0x141c18885511602 0x14c04f40e190f6 0x3f45aa89d90042 0x142409a8b1f01ea) (w 0x8642f3831d048e 0xae19480e10056 0x1abc4be8a8105f9 0x43c28387b3110a)) (q (w 0x2d7c2cc87df1602 0x1c045698883048a 0xa9c0fd82bf02ae 0x19405584910056) (w 0x8d401787610d22 0xc443e82cf0346 0xc60808b928057 0x19650c81b3030d))) (q (q (w 0x10241fd8243063d 0x42055c02b0346 0x2e82070cae30202 0x28da070c0e101fa) (w 0x38e04c809d01fa 0x17d45718101146d 0x43e07e806481cb 0x3841ff80e301c9)) (q (w 0x68c121802b005e 0x130c25d40e18056 0xadc5a483290b62 0x1fb2071c45f047e) (w 0x38c0f888d507fe 0x41407a85f50be6 0xfbc01785530aa2 0xac070823f0486)))))) (q (q (q (q (q (w 0x68c12182a30346 0x2342055c0ab0056 0xfe2070c7eb07fe 0x98460240e385f6) (w 0x56e36b879081cb 0x6c649285991261 0x6ce49185991259 0x1d84348815b0c05)) (q (w 0x56e05581a3046a 0x2ae4006800f0e15 0x290a0ddc23f0476 0x68c11a87610d22) (w 0xadc0dd40ab8156 0x3c38a41d79222 0x7c648e8009001a 0x76411d82b7057e))) (q (q (w 0xac0d1802f040b 0x9ae04a899484a3 0x237213fc10f0056 0x9fc01742998bea) (w 0xba13fc02b04a2 0x43e0158251021e 0x3a42d889f30651 0x43c11d8a3f001a)) (q (w 0xac12881a3047e 0xe2426140e9805e 0x340748b970652 0x8ec128802f147e) (w 0x43c0d1802b047e 0x109c30e893081d3 0x24d427787a90836 0xa4c14383110252)))) (q (q (q (w 0x1d843a68329106e 0x23bc13f88ff04a2 0x2474006802f020a 0x8fc087823b01d2) (w 0x19fa074c1a30056 0x94633e810f81b2 0x8ae0d1822b0055 0x9fe476862511e1)) (q (w 0x271c151c1470fb9 0xa1c3948273068e 0x8b42b2832902e6 0x2ac31182a7054a) (w 0xac0d182cf02b6 0x41408080fd01d2 0x2c82055c22b005e 0xbc2f981d71222))) (q (q (w 0x2ac2cc81a30056 0x24c05c402b81d2 0x24e06982ea805f 0x67451e8b0b05d5) (w 0x9a458e40ab8606 0x56e213860a81d3 0x68e24c84f90861 0x122115c5191569)) (q (w 0x2482139c32103a6 0xae648e89190c4a 0x1c544d486251561 0xae4004800d001e) (w 0x34007818c85a3 0x206a17ec5710012 0x3c0c3431f84be 0xc6611d83188643))))) (q (q (q (q (w 0xd463f983ff11b5 0xd6641b84ef11fd 0xde641a84ef11f9 0xc0c51e8225064d) (w 0xdf6312889c844b 0xe06163823f064d 0x18621cecb151119 0x1a441e043bd8876)) (q (w 0x1e7455343c18d26 0x2f9c2e544219832 0x11d613482e88863 0x2a9a23dc0250091) (w 0x192434344919092 0x130c16c864a8987 0x133614782d996ca 0x19ba269c5ef16c9))) (q (q (w 0xbba2b8c3850706 0xffc210457981a6 0xb6410e84c28b0b 0x1a620d80688b2b) (w 0xfe22d3c48d12cd 0x19f22e2c6971672 0x1d443de84c7155e 0x2d622e9c97112a2)) (q (w 0x76c51744c18982 0xb5a0edc32d0a9e 0x1a6433e867f0c5a 0x18de163866a8c2b) (w 0xbf2324c2550535 0x18de33586370586 0x192e01580af1001 0x1ab6234810312d1)))) (q (q (q (w 0x2034006800f0ff5 0x1c6a35bc80d0012 0x2454007800d0012 0x3c00481888d7f) (w 0xaec17e864e8d8b 0x2451b46c7857e 0x1b2e46a800f001a 0x1b36001802b10d9)) (q (w 0x23ca367c6390cd5 0xba236bc8d1072e 0x1a7c24946e18612 0x26ac27388508dcf) (w 0x244d546eb8e26 0x4237bc00d001e 0x1f623b0c71302f2 0x1e23b2c17902ee))) (q (q (w 0x1e60b7816b00aa 0x222a0b5c69f12b5 0x420b7c899176a 0x1a7c2a14785801a) (w 0x240c37b47878932 0x3c004870a8def 0xca23c7c911001a 0x3c55847918622)) (q (w 0xdec1c189368f2b 0xac34c86948f2f 0x1a3e015868e8f3b 0x219a3d4c265014d) (w 0x15cc33447b7884e 0xe5c49145738aee 0x1ee61f083df06a6 0x7f23e2c2430655))))))) (q (q (q (q (q (q (w 0x7f62e58bc30bde 0x1f4601580af1145 0x1f7e2b285c703fd 0xfb241dc2450655) (w 0x271404d83631452 0x1a641ff89a08137 0x2126278807086c7 0x219e0b981311321)) (q (w 0x21ca43cc1330295 0x100459e487d8486 0x13d4278871890ff 0x212627a88489107) (w 0x1db631286310ed9 0x221615682a90d55 0x24de2ff86550cf5 0x5ca4a0c9e10b05))) (q (q (w 0x1dfc2dd4969811e 0x306427c8826930b 0x29124c9c2f1060e 0x5dc0ae49cb8262) (w 0x277625a866c82bb 0x154a1d5c3ab0db5 0x145412049e18826 0x27ce2a989e38a9e)) (q (w 0x295a507c7811626 0xf6c2c04a138c46 0x18844ff844287b7 0x254077899093ff) (w 0x69414f4a198132 0x19fc2db84c8943b 0x28a618989fa8b6f 0x17bc5c08a1311d5)))) (q (q (q (w 0x90c53c87e69427 0xb144fd4a35846a 0x1c9c195832d0626 0x2cb44f78a12947b) (w 0x290e424818e9427 0x1c9c11f823b13f5 0xc3c5144a3d947a 0x102427c84929453)) (q (w 0x5ca52bc7b511c6 0x1d9a50cc1211432 0x27ec16083290486 0x5aa52ec23f0476) (w 0x238c3da88ef1792 0x18741c4808c94bf 0x18f4161866d0cd6 0x236471840914be))) (q (q (w 0x284e34c83e91425 0x1e7253cc8a50056 0x23344df8a810d5e 0x4c408483490136) (w 0x1e40b98b1f0a2a 0x23bc5698b290b32 0x209c161828d0186 0x29e417882fb0652)) (q (w 0x239c04685f311d2 0x1f9c11a88a50056 0x8fc11d89fb0486 0x19b2046ca5d0d32) (w 0x295a52ec63d0586 0xfa43474a578d32 0x209c17d8a1914f3 0x286634c88a50e4e))))) (q (q (q (q (w 0x297c549c2c30e99 0x238c52b8409104e 0xd2404d89be94bf 0x4244f5851516c2) (w 0x2ca45698b1f00f2 0x30c15382c3051a 0x22344738a290e9a 0xdb430a407993f6)) (q (w 0x19f41a482ab0c56 0x137c282850316c2 0x4841f587bd1306 0x239c45d868f12a2) (w 0x95434c802b1096 0x1e41f4882705f6 0xac50c880514be 0x8ec4fd82430fce))) (q (q (w 0x23b412a8699047e 0x236452888d011a 0xac19582f11425 0xaae046809b914a) (w 0x18561f4869916c1 0x23b412a832d054e 0x2294446802b0556 0x1d9c09c408d811a)) (q (w 0x8ec4fd82431702 0x1e447142ab847e 0x20140ba817b104e 0x2d0c34740798fce) (w 0x209c1f4822d05f6 0x23b412a80790e4e 0x8ec4fd86990556 0x2234015823f0486)))) (q (q (q (w 0x26c03cc08d114a 0x23b412a8614811b 0x1e419682a7011a 0x1e6452888d0056) (w 0x422046c2410aa5 0xa144fd409b8132 0xcac194823f0476 0xa1c06a826e8557)) (q (w 0x59a03cc0790556 0x17cc47442ab8436 0x153a315c5990c2b 0x2f244ab49839626) (w 0x284e0158950937f 0x26fa50cc4e708b9 0xac54349bf8f6a 0x1544256824094bf))) (q (q (w 0x18e43444a878a9e 0xc4409c8688953b 0x20140bd86e69543 0x1f9c204802b147a) (w 0x28d430a4aad89be 0x5e42a3875f0d5e 0x2a8426f8aad104e 0x27ec3da88e30812)) (q (w 0x90c3f3823b047e 0x17a230ac8ef0d3a 0x2b4c14786870bde 0xc4430a871f0652) (w 0x229411f823b13f6 0x1a2230ac07911e2 0xc44193875f851e 0x23341fd894c946b)))))) (q (q (q (q (q (w 0x1ed42f985f511d2 0x20140bb88ef055e 0x28d418a89fb0e12 0xc5c4138615111a) (w 0xcac471807911e2 0x1a745a24a358c2a 0x2b4c592844e9543 0x154418a89fb0e12)) (q (w 0x2b64196832b1602 0x185403c88f1146a 0x251c315865e889f 0xabc0bb85450eba) (w 0x209c38488051792 0xc4418a831713f6 0x238c34f87b509be 0x23c4446832b11de))) (q (q (w 0x18ae227861500f2 0x1a3c3ee825511d9 0xfa4178888d0aca 0x144c47786830d3a) (w 0x146c452850707d6 0x113c03c88f10c56 0x124a1f5c6150656 0x27ea227c02b09ce)) (q (w 0x185618883150b1a 0x27ea315c31513f5 0xc4418a8615047e 0x1d7616183288c2b) (w 0xcac1c0823b13f6 0x1e447883eb0c2a 0xfae55b855280f3 0x185628a8519138a)))) (q (q (q (w 0x15442a98519156d 0x1e603c88728f6b 0x1832315c3110c55 0x1dac0c785590c52) (w 0x223606e826e8fbb 0x277251ac63f0d11 0x19942a749dd8592 0x1b643a3849a955b)) (q (w 0x1d1e2ab86108937 0x281c367838905e5 0x98613080a685e7 0xa92367c5ef10e5) (w 0x132a557c2870516 0x17cc43941ad835a 0x1ed455b89e29563 0x2adc2a74acb8f02))) (q (q (w 0x26e256dc551082a 0x2bd61038adb082e 0xaec514883b13f5 0x28a257dc079056e) (w 0x2bec194832d048e 0x27ec315883a95f7 0x2bf603c82b70576 0xca419682470c55)) (q (w 0x189441c4afd95fa 0x1a9c12e4b0b906a 0x24d427288fe84bb 0x2c560fb8bd48d4f) (w 0x2c66198833508e5 0x3160c180c504b9 0x9761a485af0cdd 0x1b2a2d7c40914f9))))) (q (q (q (q (w 0x10242a34a7d86a6 0x13e40f083c0963b 0x13941fe88ce83c3 0x1b121e0c5450a92) (w 0x28e448c46c5801a 0x1e5648c8794964b 0x2cc63fb84e50fd1 0x196259ec24b0d1d)) (q (w 0x13225a0c56f0ad6 0x2cb42498a210772 0x6344ff4b4989c6 0x2400787849697) (w 0x2d7603680b68f0b 0x161a347c2550d1d 0x173c46c4b6f86a6 0x2e3e49f8168970f))) (q (q (w 0x34004800f0e25 0x95421386109727 0x213c45e8960972b 0x139447d48bd91ea) (w 0x3744bf4b97925e 0x9725ccc6190c36 0x18f4335425d895e 0x107e20f870e8c7b)) (q (w 0x1b125d7c9a70cf1 0xc4417e4bb58426 0xc440f84bc3862a 0xc445b24bd5862a) (w 0x206c4ff4be7833a 0x3026188871e980b 0x1b325fec19917f9 0xc1441d4c1b815e)))) (q (q (q (w 0x3c17e8c04983b 0x340048850980b 0x126446e4c1f801e 0x23dc60f4c219006) (w 0x308e24c88b4983f 0xff43fa84990fb1 0x30962a285471842 0xc7c613c6c50dc1)) (q (w 0x5ec3f34c299402 0x1fb43c24c2b900a 0x1fe40bd87da8f0b 0x5dc5c947658eca) (w 0xc5441d4c2d8d6e 0x205c24c8934985f 0x308e61188009863 0x237a619c4f9106d))) (q (q (w 0x2b261ac82509f2 0x2b62a4854509ca 0x30c661284e51861 0x30de40b848911e1) (w 0x2b2619cc331269 0x91c2c640ad9862 0x77402484c09863 0x74e15d819903a6)) (q (w 0x15142a383fb1841 0x30e6244880e8983 0x30ee40181771049 0x5ec40384e5102d) (w 0x2b9c3ca4c3d9662 0x1adc0bb882e987f 0x2e1c33f4c2d985a 0x9fc33e4c4191be))))))))) (q (q (q (q (q (q (q (q (w 0x3aa621c8f111de 0x5b60b3816d08ce 0x285a622c94b1035 0x11541404c479036) (w 0xc6e182831a8503 0xf02624c3fb12b5 0x2b459889011716 0xc4c15540ad984a)) (q (w 0xf061a184bc8557 0x7c2363c2b70d8d 0x2f32612c869187e 0x4f426b4bcd8626) (w 0x236c1fe87f2827b 0x2ae12f80aa987f 0x1fd44af8bd9129d 0x34004832084bf))) (q (q (w 0x257e4a88a508643 0x18620e2c1c516c9 0x294631c8a070dca 0x6222c5c3150b15) (w 0x1b1406b82bb08f6 0xc6c2e3826115a2 0xbac0308a010bee 0x986184847504d2)) (q (w 0x14c44a8867517f5 0xc6e1fd859912ce 0x1eac20084050501 0x25440b58aed12ce) (w 0xc4c35f416b8b32 0x87412442818e4e 0x171e1238b9288f7 0x193a5fdc5cf1675)))) (q (q (q (w 0x9a402480ab0b26 0x20bc5c940ab8bd6 0x256c204825e8b27 0x23c212fc9510f56) (w 0x121c3f3882714ae 0x97e328853904be 0xcb418183050b8d 0x171e59b882f0652)) (q (w 0x23aa52bc4090fb5 0x12244524b3797fe 0x12244134b939002 0x13e452b4bff8ff2) (w 0xc2625caed12b6 0x2652018c9cb01fa 0x18944b349958106 0x313e2988c3a989b))) (q (q (w 0xe1c0204c5195da 0x257a020c0b50176 0x26b4629c5990056 0x68a62ac70b0e2a) (w 0x22cc45a88210c4a 0x2dfc0158801116e 0xf1c0314b7f8056 0x315e07b86ac80c7)) (q (w 0xb7216dc02b05b5 0xac3dd42dd8056 0x6ee48881ba8f77 0x2eca29bc53714d5) (w 0x14b450c4a6b8a6a 0x24e06a80928a5b 0x76a061c19d0185 0x1a6443f41db858a))))) (q (q (q (q (w 0x286634d8a6e90ff 0x1cba3dfc69d0f7d 0xd045f4472f8a26 0x6060c081ea94df) (w 0x1db20d1c1770345 0x1a841d141eb830a 0x14ce29987b88747 0xeaa0c1c1830dd9)) (q (w 0x14bc58e43ab8056 0xe601580388a5f 0x273a376c1971775 0x157c30c476d8056) (w 0x1a4e3498c1a8abf 0x2a92324c02b0c91 0x18fc39745358a6a 0x1cbe1c18a6e8c7f))) (q (q (w 0x8920f5c56f03d5 0x1a644d04225856e 0x7f62f181fc8f73 0x2a124d0c05f1385) (w 0x28624e1c593185a 0x21a416885930b9e 0x3f40c449cf8d7e 0xd0c1074a6f8202)) (q (w 0x83e525844508b2 0x17fc20485cf0fe1 0x29bc4ae4a858c06 0x5cc07e80211342) (w 0x86c124495d8292 0xc1c07e816d0656 0xaf415b82bb0266 0x1c4c0bb87fa8493)))) (q (q (q (w 0x85e10b86c49343 0xe8a537c81b184d 0x5ec40043a38b32 0x17042b04aa58fc6) (w 0x2c761238bd08b83 0xcaa3c8c2b70f21 0x109433d447b88f6 0x251c4f784fb0cb2)) (q (w 0x26d459685c50562 0x189401582fb15ce 0x2eee24688169767 0x12ea5e8c2b707ad) (w 0x10645f4c5530f5e 0x2c144524c1b95a6 0x31660158860984f 0x208262dc1291071))) (q (q (w 0x117262ec8a709de 0xd6445a842718b2 0x12344ab4c5991fe 0xb440f889fb0056) (w 0x315262fc4d10d6e 0x87c0204b7796ee 0x20dc62c893498c3 0x257c57382b498b3)) (q (w 0xa9c15d8c5e98c7 0xadc12281f098cb 0x319e58e83290656 0x31a6182830303e1) (w 0x7c22fdc3070bf5 0x31b639c8c6b861e 0x2baa637cb130aa5 0x24006800f030e)))))) (q (q (q (q (q (w 0x194418181d3188a 0x61e10c82bf147e 0x2e6c0e9c35311f1 0xc7c3704aeb88e2) (w 0x130c2ca85e5042e 0x84c36342179402 0x1ee218fc26908ea 0x173c3df45e587de)) (q (w 0x31ce1ff853698e3 0x22ea055c0ab04e5 0xc1436342739632 0x250c4af46c784d2) (w 0x2a5400d4b19973a 0x13f4038401b8aa6 0x12344084a95831e 0x84c6144b9d91d6))) (q (q (w 0x1e4418484750656 0x340078b7698eb 0x23e25bbc9fb0012 0x253a63bc8310252) (w 0x253a4a4c7bf1292 0x10242484a1b9436 0x24d449687f50a5e 0x2522248c90b11de)) (q (w 0x241c48285cf0c4a 0x164a297c90d1212 0xb4443486b70346 0x1f8c1d188a88347) (w 0x24121d1c02b115e 0x25264868909189a 0x313645284871151 0x6c263ccc710375)))) (q (q (q (w 0x203a631c95f18c6 0x23c263dc8e9091a 0x17d44514bbb9776 0x204c071881698fb) (w 0x17bc3664c7f8ff2 0x1adc0ae825e9903 0x1bdc2c982d110d2 0x2f241788303060a)) (q (w 0x1f8c0f0882082bb 0x22ac45088431152 0x78601588b71166 0x20244158bb31151) (w 0x22fc429890d1212 0x2f240ae81e104be 0x2e7c2f688dc82bb 0xac4a887591866))) (q (q (w 0x253c3c74853916a 0x123433d87c3128e 0xb4443486b70b9e 0xc0c18286bf13f6) (w 0x189450d48bf85e2 0x22cc45785cf160a 0x253e45888a5116e 0x22a21d6c3ad0d99)) (q (w 0x1fe250dc02b16fe 0x2dfe582848d05f6 0x2dfc41382fb1149 0x19ec2778b0a96ff) (w 0x2c2e33d8bdd0cfe 0x81461281a30ded 0x8fc19482a7056e 0x22fc6344bb38476))))) (q (q (q (q (w 0x8fc5d98bdd8bde 0x68c6124bb39792 0xa9c15d86f703e2 0x2b64195832d060a) (w 0x1d6a0d1cbc91766 0xb440dd87c3090e 0x27c437b89cf03e2 0xc6411f83030bde)) (q (w 0x68c15e832d0652 0x1afa0d1c2cf0066 0x2f244fb85ef12fa 0x81411a823b03ae) (w 0x74415382b703b2 0x68c18383290656 0x317a0d1c0330be6 0x8ec11f82a7056e))) (q (q (w 0x5743b2852e8633 0x5dc248415d9792 0x242c6198837102a 0x1d9412f415d82ba) (w 0x214a0f0c1e11292 0x5740f0890b0eca 0x8fc11a83190652 0x17cc07a8bc90486)) (q (w 0x24b46198a9a82bb 0x1ef4631890b126a 0x286c17885ef12a2 0xa9c15e85f31792) (w 0x5760ae832b065a 0xb440dd802b12cd 0xca418784d103e2 0x8fc0ae8bc90632)))) (q (q (q (w 0x259a0f0c5f30476 0xb440dd802b090e 0x1c9c26886f703e2 0x8ec2f981e1147a) (w 0x31920f0c15d047e 0xcb4189825f857a 0x5740f08ad90656 0x143a0aec0330346)) (q (w 0x2b4c0d1cb5f12ba 0x12344be41e182ba 0x1afc4fb86b713f6 0xa9c15b820503ae) (w 0x8fc11a83290bde 0x8fc5ee84918476 0x17cc0d141e183c2 0x3d40ae8ad303c2))) (q (q (w 0x179c12282488347 0x12420f0c1d9056e 0xca40e881e10be6 0x22fa0d1c1a3060e) (w 0x55c0f885f30bde 0xcb418282bd0576 0x55e0d18ad90656 0xc740d1c1a10e51)) (q (w 0x1b3418c83290476 0xac2d341d182ae 0x6ec35b81f105a2 0x7441878a2909a2) (w 0x8ec11f83190652 0x7460ab86cd0be6 0x7862a98c07023d 0x253a0e8c0f503a1))))))) (q (q (q (q (q (q (w 0x31fa124c02b0bde 0x2ce46218b05091a 0x318c23f854f09be 0x2c8a124c2f10492) (w 0x153c58084bb08ae 0x24b460c84df15a6 0x31644a887bd0bde 0x23bc49a88b50056)) (q (w 0x97c18982491262 0x2b640ab86cd02ba 0xaf4153832b05e2 0x1b342f981d1065a) (w 0xc7c195415782ae 0x2ac196415d8652 0x122055c15d0d8e 0x1594074864f044a))) (q (q (w 0x1bda024c2690156 0x90c11f89f71896 0xe8c07286cd0476 0x1245e486cd0486) (w 0x3062055c23502ae 0x11fc5bf896f069e 0x21742cc8b9d1776 0x3a625c8c7c81cb)) (q (w 0x23c20aec40700e1 0x3a20e8c90d090e 0x3a62f788b10b9e 0x8964568b210659) (w 0xbc460c82750bf9 0x1ecc19589ef0d5e 0x25f432f82350f5a 0x892124c5990b9e)))) (q (q (q (w 0x22dc45a8249054e 0x22bc2f788b1184e 0xc4c26842258056 0x2c74195882115b2) (w 0x3a455281770486 0x22bc2cc82251152 0x200445b88b50d9a 0x55c024802b184e)) (q (w 0x55c02486cd0be6 0x2ae055832c81d3 0x217458c8b2f1061 0x2f2407480ab054e) (w 0x242c6198aec8157 0x2ae5e480e90156 0x1bdc0dd85991509 0x8fc121823b061e))) (q (q (w 0x8961968329046a 0x21245bb8203031d 0x216c462891115da 0x2c6431885a50b46) (w 0xaec4df865f10ba 0x2d0411282a7056e 0x2f244a887ab0f1a 0x256c1fd82988493)) (q (w 0x17bc05582491216 0x3a40ab80490d9a 0x5ac49440ab9792 0x232c48f8935121a) (w 0x3a40ab86050156 0x31844e140ab9792 0xcac047810115b2 0x9263b28243163a))))) (q (q (q (q (w 0xcb448582a71631 0x250c2e785ff046a 0x97e4a8878d120e 0x75c14ccb8916ed) (w 0xaec42e81d79222 0x1e3411282a7056e 0x31b2112cbc912a2 0x25cc3fa8c67163a)) (q (w 0x97c1248225102a 0x2f244a887590d9a 0x1fdc0188838844b 0x21744b98177054e) (w 0x24d44868929102e 0x25443ac85ef044a 0x3a40ab80490d9a 0xc72018c0ab1792))) (q (q (w 0xca4121823b0ece 0x55c02486cd065a 0xa5c1018a948157 0x22bc41880d916ee) (w 0x18bc42d88c51222 0x21742d285a30c62 0xadc15d865f0cba 0x1eac5a080ab054e)) (q (w 0x55c02489510f7a 0x115c25d422581d2 0x188c2a78b010eda 0xa5c33d84df06b2) (w 0x24b441b85cf05f6 0x39463d4249916a 0x9240558225054e 0x1bec4a887bd0bde)))) (q (q (q (w 0x12436680e9165a 0x392112c03102ae 0x24d449480ab054e 0x25443de85ef044a) (w 0x3a40ab80490d9a 0x31e435f40ab8062 0x8d411f823b061e 0x75a072c32d0652)) (q (w 0x75e15d82b7054e 0x2e742a983ef12dd 0x75c2cc885d08fe 0x1e3436680e5054e) (w 0x8ec63541d792a2 0x8961968329047e 0xadc15d82050531 0x81648e8225054e))) (q (q (w 0xcb4194830f13ed 0xad4246895f054e 0x8140eb88f1102e 0x12436685ef0156) (w 0xc601880e902ae 0xca2055c31313c9 0x3a615e832d0346 0x13443ce86af01c9)) (q (w 0x3a44fb81f1063a 0xcb4194823f0476 0x17bc2f98031057a 0xc60ab80490d9a) (w 0x1262c1801906b5 0x2582018c1050061 0x19ec1af84550c5a 0x19e2072c2fb052e)))))) (q (q (q (q (q (w 0x572074c62f09f6 0x154a0abc18f0806 0x92c3dd415d8832 0x6b60cc81ac8347) (w 0x75e189823b064d 0x572102c5f30d99 0x1c0c1a4415d908a 0x38e27780e2844b)) (q (w 0x6b2124c2bd0659 0xaec10b41ad8576 0xc241958bd10652 0x65c63a42178062) (w 0xbac03085ed03fe 0x85c134847504c2 0x16520ffc0310612 0x17bc184832b17a2))) (q (q (w 0x30a210bc03103fe 0x29c11781ef16e2 0x17bc13484750ac2 0xc418481ff042e) (w 0x15d440d861a83ff 0x85e2c5868705fa 0x2502117c1ff0d99 0x6942ab802b0b32)) (q (w 0x1e5435f84d103e2 0x1e4419681bb0996 0x8bc0188c03035a 0x69611785ef03fe) (w 0x15dc1a382a300c9 0xcb4116872902e6 0x17bc07e85610652 0x314a032c22f034a)))) (q (q (q (w 0x13440f8878f091a 0xaec4f386b713f6 0x19415382b7057a 0x19611781ff0062) (w 0x27ec0f884870ded 0x6b662688b4834b 0x23fa0ddc23f0659 0x269429a41ff89ce)) (q (w 0x8be09484e7173e 0x19212fc1290a69 0xaec63a4065820a 0xc2419583290b2a) (w 0x1a2a130c6cd0f22 0xc5c2a8832b0e46 0x17ac13042998a36 0x1942f9803100ca))) (q (q (w 0x9860f786c480cb 0x14da151cb2905bd 0x51436e42b587f6 0xb461868878857b) (w 0xc660a081330e25 0xc760a081450e29 0x236a18fc9cb0e29 0x109c3a3434f86a6)) (q (w 0x11c41a7892486b3 0x10ac20f434f9736 0xe8e1d28ab686b7 0x128c24e86e5157d) (w 0x101e2fa887a8807 0x135220fc4a30ae5 0x29c44fa43a98752 0x141c581819d0442))))) (q (q (q (q (w 0xd0c1e48bd68923 0x12e60a182628793 0xa5a265c72f0831 0x233c41288a309de) (w 0xea61d48b0c8a5f 0x1352297cb870a5d 0x2c0a2c1cb0d0762 0x16562518ab5079e)) (q (w 0x297a2d3c6fd14bd 0x5240a545e785e2 0x1b960978b548d8f 0x2c3237ecbb105dd) (w 0x200a381c3430872 0x51c5304729891a 0x2f410d807a8e8f 0x16742a7475b816e))) (q (q (w 0x11941b38b748edb 0xd9e251857308b2 0x11f23d6cae30211 0x291c52747c386f6) (w 0x2912429c32d0656 0x285452f487b828a 0x15cc48e48bf8c92 0x237c29a89009197)) (q (w 0x316c480491f925e 0x250e43085349283 0x1b324a4cc1911f5 0x1a64297494f8dba) (w 0x14be1f486991672 0x253a4aec41b0bc1 0xfa451b89618262 0x1ac63588c1892e7)))) (q (q (q (w 0x218629a83e910c1 0xac41485cf16cd 0x30624bec3e90d32 0x1ef42de853505aa) (w 0x25c44a8877f0ea2 0x173c34c802b0f3a 0x2bb216ac39707d2 0x2a9a3cec3e90d42)) (q (w 0x2cf42e946b18d62 0x14822e9c3e90056 0x241a4d2c33d067e 0x250e1f488d11286) (w 0x20f433680d512fd 0x1164232883d8c3a 0x270e16a8832937f 0x273e12082d51229))) (q (q (w 0x27de1f482cf0409 0x29aa112ca390449 0xb4c2634a158696 0x11f432a8b610836) (w 0x154c1f7837b12de 0x14bc445859d1676 0x2e1c46c88dd1882 0x288403284df11aa)) (q (w 0xb3c34c8b2d13de 0x174a169c3e90056 0x253a297c2fb0252 0x1784263871b0242) (w 0xdec081847d0836 0x21142a989cf0832 0x2cb451082cf01fe 0x14541f4802b0d32)))))))) (q (q (q (q (q (q (q (w 0x137c169852f1386 0x40c4b942d38d32 0x20422e9c2cf01fe 0x24b41fd878701ee) (w 0x25c44ce82d5120e 0x174c1f4802b0d32 0xb4e26f82d30a4a 0x22f40f583931621)) (q (w 0x25bc3dc82390b32 0x25241f787e905f2 0x18bc2a9836d082e 0x16743be89ef0c62) (w 0x137c4be8b2d17f6 0x23fc47b86990056 0x25ba1c9c3e911f6 0xfec2988bfb0ca6))) (q (q (w 0xe4c47985d387d2 0xb4c46788ff11f6 0xb4e34c802b09be 0x9ba1c9c4170aa5) (w 0xb3c6404655887e 0xb4e1f482d30f0f 0x19a245ec3e90f0d 0x145428c857315d2)) (q (w 0x253e041871a9293 0x190e5ba86430f69 0x1f4a4b9c9cb0e35 0x25f631087d381aa) (w 0x270e2e78baf0a69 0x14d24e7c573158d 0x19a24d3cc19134e 0x286e23288590b12)))) (q (q (q (w 0xd942b886130371 0xd2411289490b56 0x15cc2f98a1b0a52 0x28f64df8bea9437) (w 0x2c9a509c3e91425 0x29862fb80ab0b9e 0x305c0c981310555 0xbc41958a610bde)) (q (w 0x284c3de867d0cf2 0xb1c164810301d6 0x167432185710c46 0x286c51e85151526) (w 0xb3c26f88450aa6 0x3ae16980ff0ae6 0xb1c5308bb50b95 0x19e417883290656))) (q (q (w 0xf4c50987bd0cfa 0x188c290861307ee 0x27dc4e789bf06d2 0x3ac29289a51526) (w 0xb4c2b982cf09be 0xb1c564858c81d7 0x3ae34c80ea8557 0x6e633785f30371)) (q (w 0xb4e1b484590fa9 0x24d21fbc921064a 0x25844d446438d3a 0xdec23e843f0206) (w 0xfa4490859d0aa6 0x27dc07582cf07ee 0x5cc010899887ef 0x2cb451084c70242))))) (q (q (q (q (w 0x10fc1f4802b09be 0x24341b486a10836 0x24044fb83f7134a 0xfa424940eb81d6) (w 0x22f42b0840287ef 0x1cfa249c9f701d6 0x124c07589a508be 0x22f611f858c8fab)) (q (w 0x2a4c36680ab0dee 0x117c1f482cf0e7e 0x1b2a39fc9a50a4a 0x5ec3f28c310e72) (w 0x14c454988030f3a 0x149423f802b09be 0x124c3ea84a90e7e 0xfec46740eb81d6))) (q (q (w 0x1cfe1f48c808927 0x2c423eac2c50375 0xfa410247e5872e 0x1e6c06a8620840b) (w 0x125e19e84969243 0x1b324b0c69d11fd 0x3fc082826f1702 0x9be1f48be7059e)) (q (w 0x15845c086550c31 0x8942b046558be6 0x9be13780ea9333 0x4144d2c0f71335) (w 0x3ac13786410d92 0x24864cc892084df 0xfa41678c8104dd 0x266625089b884df)))) (q (q (q (w 0x235451c895d1229 0xafc2b08a5092bb 0x18e45f386550be6 0x15842d686368cab) (w 0x26fe32a86cc8b5b 0xfa413780eb059e 0x6da075c3e90f0e 0x9be19285250be6)) (q (w 0x9bc2b0840317d5 0x188c38b426f8a4a 0x2cb45fd85e10efa 0x16441b44403872e) (w 0x116442c849d08fa 0x9be292832504de 0x149413785ef036d 0xfa420141b7864a))) (q (q (w 0x100e34c864284df 0x16465c386990cf1 0x1ba321c3e90d99 0x25d459a406f962a) (w 0x1c5e18388788cf3 0x16742d583650371 0x252411285730c26 0x6e628a85190946)) (q (w 0x237c46c8b870b75 0x4dc0c482e8844b 0x2c54037813792ea 0x4de09d813680df) (w 0x21d209dc3e90005 0x257400642e98be6 0x19e41768a5503e6 0xca40ec80af026e)))))) (q (q (q (q (q (w 0x305a006c3070656 0x8ac07c8553148e 0x344ae81d90a2a 0xc1c057832b0652) (w 0x137c03285f30c86 0xca006c3e90806 0x6dc00681378be6 0x154c11a85e4801b)) (q (w 0x8ac03280af0656 0x7ce1f4830711ee 0x4da006c00d05d1 0x360db800d0372) (w 0x22a41f7822b0aa5 0x1d3c3578ba30bfa 0xe5c2e78599098a 0x22c445b88b5115e))) (q (q (w 0x100c26f88ad1146 0x6dc075871707d2 0x158442c8abf0836 0x100c0f94137801a) (w 0x2e2a0dcc8fb1202 0x6e44798b0f01ee 0x23ec47f88f90b32 0x4dc4678901114e)) (q (w 0x340db80eb09be 0xcb411f84d0826f 0x1c045298a9303ae 0x6e634c888704de) (w 0x1b340eb8be509a1 0x22dc0dc82bf16e6 0x158426f88a31162 0x2ae403741b987d2)))) (q (q (q (w 0x15cc183832b0bee 0x6dc0dc87730946 0x342b0813701d6 0x1bc55c832a83e7) (w 0xd14019806f860e 0x6e43b981f30a42 0x158442c81b701d6 0x6da019c137001a)) (q (w 0x229c3b988f700de 0x158409b80eb0066 0x17bc0198875001a 0xda2006c3e90d9a) (w 0x6da019c45908be 0x2432006c00d0e2e 0x273a037c6a10d32 0x1c04196413788ca))) (q (q (w 0x16642f08a81046a 0x22d42f988af0d3a 0xe4c3f186430caa 0xe5c262874f0d5e) (w 0x137c49088b10836 0x26e42898517114e 0x1cfc1f488ad1332 0x6de075800d1146)) (q (w 0xda43cd80f10979 0x3dc611872a8373 0x106c26287490eb2 0x8142b080330372) (w 0x229c458839709be 0x22a445a869f1146 0xfa40db849701d6 0x248423f85308067))))) (q (q (q (q (w 0x1a7c45885e10836 0x1c0459541b9916a 0xcc28f851d0372 0x229c0db88a909be) (w 0xce00680eb1146 0xcc1f489bf0019 0x17cc00140338e7e 0x17bc00140eb87d2)) (q (w 0x256426041b787d2 0xc244d241b987d2 0x3401985650f52 0x2d940e28be083e7) (w 0x7cc001426f8612 0xfa4083400387d2 0xcc0578002820f 0x7ce0ec82f28007))) (q (q (w 0xcaa174c2fd188d 0x2a7c1618217038a 0x28041e9812b140e 0x18e4019830914ce) (w 0xe082800d0006 0x3607186f90f75 0xce2ce822b17b5 0x1522071c3e908d9)) (q (w 0xfa42a2421787d2 0x11b61f484c886cb 0x151a25ec3e9098d 0xfa42a144c587d2) (w 0x11c61f48470898f 0x11ba239c3e908e5 0xfa41ef446f87d2 0xf861f483e087bf)))) (q (q (q (w 0xf8a1eec3e907b9 0xfa457643e387d2 0x147e1f485268993 0x2532290c3e915cd) (w 0xfa45b0452787d2 0x15161f48b628a87 0x255a2a3c3e912a1 0xfa436d454987d2)) (q (w 0x184e1f489b48bcb 0x25c232ac3e91659 0xfa434a46cd87d2 0xe61f480388d2b) (w 0x21921dfc3e9077d 0xfa409246db87d2 0x120e1f48482824b 0x117237cc3e912b5))) (q (q (w 0xfa44b7445d87d2 0x1d3e1f489648e57 0x26223c3c3e917dd 0xfa44b347a987d2) (w 0x5be1f4816e90b3 0x1712432c3e91675 0xfa41b145c587d2 0x1b9e1f486e686c7)) (q (w 0x1ee22dbc3e90b6d 0xfa422747b987d2 0x21d61f48b48889f 0x13021d5c3e90755) (w 0xfa434744c187d2 0x5ae1f4816a8d1f 0x217243cc3e918c5 0xfa45fd485d87d2))))))) (q (q (q (q (w 0xc6e1f4831a9243 0x31524a4c3e915d5 0xfa4056494d87d2 0xeb61f483ac815b) (w 0x2cba4a8c3e912bd 0xfa4628495787d2 0x9ce1f4827292b3 0xc2032c3e900c9)) (q (w 0xfa41a7403187d2 0xfa61f48c48869f 0xfd403f808113d9 0xd4c1cb878b07c6) (w 0x31609380c48103 0x22ba1f1cb4f08e1 0x23aa1fac83105f6 0x21a2299c3970a66))) (q (q (w 0xb1c161895b8d32 0xc241618be292bb 0x2804130495f941a 0xc2453f895f0586) (w 0x17cc2d84261941a 0x25962838ba692bf 0xce48c85090065 0xb7c08180ff0e21)) (q (w 0x20d458f88fc92cf 0x22024b7c4f909ca 0x262649589718bde 0x22024d2caab1101) (w 0xd9c4e249b593ce 0x8643ca4367881e 0xafc58e855b065a 0x30420a8ade937f)))) (q (q (q (w 0x137c60c49f78a1e 0x1134063870e941b 0x2240418710818f 0x1b344ce84c6889b) (w 0x2202387c69f090e 0x1c4250dc2df012a 0x266a51cc0f301de 0x30bc18b8bbf0ebe)) (q (w 0x137c4b789331656 0x204c0bd87f31232 0x21742f8892492df 0x236c3508a3d855e) (w 0x2a4c3ca4a518a62 0x29444988c311076 0x23b4600889b1026 0x22cc015853912ce))) (w 0x1e52528c1730266 0xc4c187815f1516 0x2bf 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1094496220117393614),(4,1026919682631073927),(6,37783396492986988307562525),(7,1026919682631073939),(8,657604719695413264),(13,68009751991583457846370444),(15,557135889458902941634789490828),(21,516155),(23,62871780364736984255660168),(24,138555109597312),(25,73148535495878545505493106),(28,7708172398800220013494626989596701),(29,954875282531164297),(32,53198934853679317580349574),(34,673463562802440916150167601159),(35,13892796561),(36,487301631484064890391735115939970007236679),(37,12214648886),(40,1139547609419415733),(43,792727552393306248),(44,918845935957803149),(49,128657693171867),(50,16644497536),(52,120406858768467),(53,15503638582),(55,16913268865),(56,14942313105852063088706),(60,117660227911766),(64,454635022720153215127120197213664087130129),(69,6494042137350181625991),(70,1026944424595849361),(73,12617998483),(77,7896026214897338695823),(81,127005807689782),(82,15772074038),(83,1139544311555596466),(84,981886983818403975),(85,11745468573),(86,58491143595840572172175143684769849376),(87,12550848575),(96,9187577552375861838007),(97,99516339609744),(98,2312420019852856447709170094006278),(99,16617236416925606785221221818539524102),(101,15975249690491451768851),(103,66498742345067553988214924),(108,309521584144417456451582492706),(112,1008919575893114961),(113,1540279456911474758),(114,19084608424911073897227272737965378333444705984738815713230877),(116,114852675792889122365546525),(117,1892414),(118,65289816507438526236926088),(125,851282596369686674),(131,4722780864068645797914),(135,517250467903359840428736478162111164645410),(138,589385676642052962123636704885187606093834),(146,12618563858742213533766),(149,1121521666105204940),(155,9187514498132184047816),(156,16443211957),(157,1425470),(158,8117553796212875042955),(165,12617998490),(171,2028448958774950037906251193794577),(172,9298194954321929101383),(173,13651113095330339184727),(174,1013428677240225936),(175,599220106552076621090846212210),(178,121508719665298),(181,174245177351909002993616636803784030797856),(182,56826155056903920744022156),(183,827014676003959742973000204302),(192,30225285546889652440727562),(193,2028404386284037923462673126735878),(195,9298280513373228949681),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,14905419600110310195234),(200,92918531571846),(201,95117554827398),(202,99515601338502),(209,11585361491348481859613),(210,74961665921321318558793817),(213,76473745668182069678473425),(214,9150593984536695742522),(215,788223404620783751),(216,1117025763930816617),(217,1117021365884239977),(218,9187577528183787217063),(219,1925182),(220,614080524773645482244958568480),(221,12349464745),(222,55012618834602977764950150),(223,1035927981531652230),(225,75264561522086766345658570),(226,1139544861848338609),(228,100065290084406),(231,1441849),(232,9298167937122211668057),(233,8486484108109022879815),(234,833262149740863630),(235,101166815223965),(237,123709555024025),(240,557138306461838821665126088838),(245,37783396502000237560561704),(246,1751958532116537354),(248,1116991675178483832),(249,9335174031210347634857),(250,819741454247182390),(253,12416393279),(254,626468692609219500911581560987),(255,9150566911255912357917),(256,1053944578930204810),(258,1892538),(259,1139547610225058000),(262,118209714241560),(263,599233709255209296722970951818),(264,36573806468986317969023032),(267,12987084341976047943712),(273,1135030266030686301),(274,109417084888092659004588074),(277,8412728729038313152669),(279,32342344752912630836101149),(288,1026944424327389329),(292,12282364057),(295,1121523865061097589),(296,63140926257734354598658716892435644450),(299,1139544311153000629),(300,1116992769656299574),(301,11289920813158069854226),(302,626472923997202643147464048809),(303,104576031414278396255363101),(304,76473745659147929032982703),(305,8634062628074497925258),(309,14698274955),(311,76473708774692819727466648),(312,1089971177462849682),(313,22952984643),(314,15100256337),(319,9298249001915302977622),(320,8633927499195157258346),(321,1139544312226742453),(331,114852675792881974466011165),(332,139103926231197),(336,6715407572583371309198),(337,815247750358777995),(341,16711876777),(345,499769),(346,12322888965331752706062),(348,1135043461781430389),(350,12550791307),(357,9298280542512569057464),(360,16980074653),(361,569521335145023207765188395208),(362,4612167954171158978619),(363,309517956149306867213540851746),(364,76473708765685620539818156),(365,1414163272303001626),(366,1414163272302936090),(367,10537255051),(369,128657558978707),(372,76473745663674068514472104),(377,9335174031210347692209),(379,11745337483),(382,124806650757288),(396,842258351731556380),(397,316950433453496297467436195902),(398,1116995522328051832),(399,9150292205975515480184),(400,1026919682631073959),(402,1135028616763613340),(407,12617973809),(412,500916249595990120877827675837286534676546),(413,14794739153262386675778),(423,103372086837123639960862807),(424,1089984369185931345),(428,111829881547431942942285874),(429,19109680895795185690677187267669344262),(430,12027736546106405347334),(431,1630361895557636173),(432,1139544861848600785),(433,4612167947022386987025),(434,12987084341976316444704),(435,75264044999739704304345295),(436,8486475169637500305608),(437,1035947225669755014),(439,9335174022963675209935),(443,15200693644017212915800),(444,8929206002164486258781),(446,9150404784419448447030),(447,8597218685024632193230),(448,136901815558313),(454,8412728726838685819080),(456,2028466291749516073564784185065478),(457,123709555286161),(458,9187505493132019638479),(462,9150548930945954291766),(463,12175256455500821782538),(464,262473514573395310948597170186),(465,75264044999738604926918859),(468,8634067138824709456011),(469,576493741612023834),(470,12685000872),(471,1058466323519676623),(478,1099011914909573335),(479,1504253408134668358),(480,9150593986187239162008),(481,124523344331401877609070604),(484,8929291605748087439565),(491,12550865077),(493,108202698242201285848326219),(494,1504246261309063238),(495,1504246261309063182),(496,1504246261309030414),(497,235851150450758),(498,1855549573910167632),(499,1013428677844287695),(500,4722803380417313882144),(501,1121521666642018508),(506,8486340029207381065789),(507,4722803382616404246560),(508,14020088512500852293692),(513,16913465473),(515,1876175),(520,1026937277300465809),(527,136904567431383),(528,4612167954170420625456),(529,1540284404713799705),(530,309521583849251543470790049826),(534,921139219441970303187357958226),(535,916177787583101432530488442964),(536,1090000867967975594),(537,12470512453668838203410),(542,1878064824006098994),(550,1089951383904444530),(551,38689205305889983759122461),(553,139103322202320),(558,12765561280206010277917),(565,819754099772031030),(566,1558296054712582170),(567,188022394642514),(568,188022394642502),(569,188022327492678),(570,1094478076094898346),(573,1067456477458137232),(577,454634856505781752285016908601761049657410),(581,122408203798455938494070850),(584,76473708765680674818171053),(585,981897974974726225),(587,1008927827197239452),(589,2434136767347830231678982132613144),(599,1139547610359202005),(603,1139513521605910652),(604,1053962723153567882),(606,1558296054712647706),(608,871584748658466996424765308960),(609,9335169527061367193780),(610,12987084341976316379168),(611,12987084341976316444752),(612,4722803382616941117472),(613,76171514204256367978053776),(614,626472622319213121990771024044),(616,837768498281513018),(617,1139544858761224364),(639,2028478672963555933725056765018140),(640,2515266406971510306941989988876316),(647,1135030815786868892),(655,1585320401054203921),(656,4612231017210124419128),(657,9335115476167445512380),(658,1135030266232520860),(659,36573806509514864780902425),(662,12765583798204147130397),(663,73446966471072129072193565),(664,436899747296043070),(665,6774904233079173723743311811403790),(666,12765628834750780792858),(667,12322888959833724805134),(673,576494840922431538),(674,4722911452513108901913),(675,27717009470),(676,4722911482202137542712),(678,37783211994015006775017520),(684,194620672491619),(685,16711647415),(686,1089998668676251814),(687,1099011915513651410),(688,15705358563),(689,16242229475),(690,1859759),(696,136903225057464),(697,16711983320),(700,102816283967635),(705,8117553796213143863435),(706,37782879880563536007921681),(709,139104597401773),(710,16711549097),(711,80820614930486),(712,114856586867426518167683150),(713,810742502202245148),(714,626470808303217832652583919825),(718,1026944424931295389),(719,2454431560583041301546289728946210),(720,963870386151424146),(723,13688002049638943612954),(724,13282196222757367775272),(726,9187577555674530676905),(727,113259362132049),(728,128108541313192),(729,102816485294234),(731,63145347830456800377835441619514777626),(736,15906685155),(737,1612355193965133894),(738,4612231017210392854588),(739,102816686415900),(740,76473560948512811589664939),(745,316950433453514311866214113342),(746,8929215044004330725581),(752,38689574245281106435366974),(754,28992077886),(755,11585406521845049909274),(756,130307833036972),(765,120409073991837),(777,28186771518),(778,9187505493132288057501),(779,139100771754159),(787,297140974714950986839901093940),(789,1139528366153859158),(793,13724918087124272185396),(794,13724936101522781667380),(795,1121530463204958380),(798,1121529913448792245),(799,9335147004664445837516),(801,1523886),(803,9335169527061367455956),(804,1396179110363332663),(805,100065759191064),(806,123709823770769),(807,9298276039463032750258),(810,27918336062),(816,14020520861914041778236),(817,981904030141407378),(828,73450877460084016599351430),(832,8412728729038447386839),(839,4722884429816101527578),(841,12215238719),(842,28455206974),(849,14351864145614343323654),(850,38689574240771459292577806),(851,9298276025712023183453),(852,14315123789751604543522),(853,15089887040847405711394),(854,118207701663768),(855,3481969),(856,14021182889408789708880),(857,3547451),(858,102266796662930),(859,810742502202212376),(860,3547409),(861,14499591230488700059682),(863,1053941280395296874),(864,3318037),(866,1026919682631098536),(867,14698381499),(868,136355885326525),(869,927840490828922958),(870,28723642430),(871,15772336214),(873,120960977551507),(874,14794739135668052885538),(875,8265123242997524987979),(876,14499591248083033849922),(877,37782916796570231252451357),(878,11745312907),(879,12550643854),(880,139100771729578),(881,101716369547318),(882,8117522241875069788300),(883,4464548965584470523936),(884,3186995),(885,67707889381477186628796509),(886,8633913997743332073614),(888,3449143),(889,2810167),(890,3547447),(891,1008905284121591904),(892,4722803380417380991008),(893,3416379),(894,968376736168665242),(896,14429921343),(897,8966171583096624423118),(898,3350845),(899,1094478076094881962),(900,11812544665),(901,1035908187906162790),(902,11342651537),(903,4464548965584940433470),(904,1089951383434608754),(905,702641815480746012),(906,1116972981198831736),(907,1532061),(908,15052993570294320398402),(909,1053922586415644778),(911,12617949337),(912,8929282601297611768013),(913,130307833077937),(914,3187019),(915,12147990681),(916,7600743172038122463310),(917,563008784273375294),(919,1135044011537080521),(920,15101198425),(921,3514703),(922,3187027),(924,11611119761),(925,100067437584438),(927,1925306),(929,1139536064882999453),(931,129207382007947),(932,3383643),(933,284754017687187866719888007194),(934,12349513885),(935,38689869460746876463071270),(936,3514715),(938,851280396406726710),(939,1139536065151566024),(941,62871669594184056575180936),(942,16711647413),(943,1139531664621772981),(944,47153494062834282639663137),(945,4612122917624927993888),(946,702645114417979425),(947,133603347832976),(948,222109000089699),(950,1026944424595751069),(951,1139544312227045589),(952,35063091988392191936053318),(953,1121529913046163637),(954,851283146125410358),(955,842269349062525062),(957,3383659),(958,3416427),(959,3481963),(960,123708816728209),(961,66498447057536491931697290),(962,810742502202146832),(963,4722888963654916128830),(964,12013617286),(965,100949254004974105169363023),(967,1035926881885814886),(968,16980041909),(969,15100223569),(970,1089970077414260850),(971,1094495120404390089),(973,8966135548799832473746),(974,436899747295903776),(975,3449203),(979,114852675792886373519163437),(980,12618392697762688458806),(982,963870386017124486),(983,15101239504),(984,851282595832750218),(986,1121521666642018461),(987,111829918476942290041921591),(988,563008782662615088),(989,11585118278274758623261),(991,1657391190574424112),(992,1094498968963571890),(993,972895731106586825),(994,12617900177),(995,73450582456316567458594962),(997,16617053857906804222948496783427518481),(998,8929066404873044705419),(999,119861196963930),(1000,113261912113215),(1001,12483764403),(1002,11745435801),(1003,123709823754443),(1006,549957784193497929607120731413282958934050),(1007,124806113878154),(1010,13356005718149586182223),(1021,684627416971264024),(1037,1026919683100868776),(1053,12617883793),(1054,9187577560621595115706),(1056,851282044666724406),(1058,15101264077),(1060,122408351372412926619615298),(1062,1139539913039519898),(1064,981864992377716826),(1065,76171477058551796005568664),(1066,1008905283852796000),(1068,544999333499174974),(1070,4722911475055311962168),(1072,38689574245281106233901082),(1074,4722929496601989447742),(1075,7895913608963064643670),(1076,1135006073687965820),(1082,38689205305888334693007386),(1084,5111781311528204660937307416150072),(1085,12550545547),(1086,117659623628886),(1087,1657393389329195085),(1089,123315045737123898500644930),(1090,123617129618052973334986786),(1094,950361788171845811),(1118,16711540905),(1119,4243021385370190667802),(1125,15369699448),(1167,856730678146176996341057290266),(1168,4722929496601922338878),(1179,7708226811946787259663774789345328),(1180,1008926723457204320),(1181,1504255607157899334),(1182,196819561537603),(1183,125359158403281),(1184,9298140883638609731611),(1185,4746638506656493238599231621021722),(1186,16711549081),(1187,3449209),(1188,103371644061172647422779471),(1189,15369437304),(1190,5030607090344123222985576175829048),(1191,8633733831765856927850),(1192,4722911475605067776056),(1193,1103507267595632840),(1194,846774048403062928),(1195,38690238350584107506073629),(1196,510078449900928356288748519486),(1197,1135006073687965825),(1198,1135044007711572097),(1199,128106527842472),(1200,136354072633434),(1201,3481959),(1202,76473487328188397346496713),(1203,1089989317860900978),(1204,11745312913),(1205,1026940026280878283),(1206,309517351944683000478742749198),(1207,40212838659800686515595449762059100193),(1208,16242270322),(1209,8633783371911648034922),(1210,1094477525801844870),(1211,1135043461982617785),(1212,14020088512500382261301),(1213,38689611192819047526432838),(1214,1094498968359354553),(1215,837771247731761298),(1216,76473708765660331235451051),(1217,1026944424864219289),(1218,1914089222441812010),(1219,1121520012542247048),(1220,16241279082),(1221,134706416558269),(1222,10268360758),(1223,13892968602),(1224,963850593868234838),(1225,940899114361949893303368163414),(1226,14698029195),(1227,819735406127923254),(1228,9335079445721964552407),(1229,1116996073896181912),(1230,3514721),(1231,3481935),(1232,47153715432770366409023521),(1233,136904298651801),(1234,133052786163728),(1235,37782879880570134352855066),(1236,1134987379708313724),(1237,1008886590141939808),(1238,837749804301860922),(1239,1135009373028253852),(1240,8412728729038447321295),(1241,1139536065151566031),(1242,139104462676082),(1243,1139547611231699154),(1244,1139536065151606984),(1245,16980345005),(1246,12282052694),(1247,9187568520434575089778),(1248,1139536065151590554),(1249,316950433269046868380272418842),(1250,1026944424327389391),(1251,125903880405126),(1252,7822338331537795268742),(1253,10537279627),(1254,1094498968963555482),(1255,1121530463070650568),(1256,16980418780),(1257,9335065931624279081170),(1258,3449175),(1259,3383639),(1260,13892731023),(1261,1139544860908986573),(1262,136905574064281),(1263,819735405792378934),(1264,123709555335313),(1265,8412728726288996737169),(1266,12617900205),(1267,16979976365),(1268,1139536064883155144),(1269,117659959230603),(1270,2028466291749516060052333485178886),(1271,3416445),(1272,963874235985084474),(1273,1026944424595398801),(1274,1139544861244612796),(1275,2810232856798390588511587615686567989544583307),(1276,103366643761291),(1277,963869287847886934),(1278,14315123807345938333762),(1279,8966135553199758000274),(1280,16980418748),(1281,100067437813814),(1282,8670983144970466771151),(1283,1139547611231617208),(1284,16309330098),(1285,139100771729562),(1286,1711489362825142332),(1287,1026944420635943057),(1288,102814740168794),(1289,27717009467),(1290,12323321316393806856271),(1291,1139547611231699122),(1292,14020088509751603503133),(1293,133051444191346),(1294,1396207697866973234),(1295,2892111),(1296,3416411),(1297,2842967),(1298,1139547611231748312),(1299,16644833409),(1300,963874235381686358),(1301,990912328639307915),(1302,1089992620221554834),(1303,995414277253963912),(1304,8486484121853924925523),(1305,8929260079443331440723),(1306,1139544311153205436),(1307,927821796849270862),(1308,133051175747698),(1309,134704738697353),(1310,4908855669950059243221754543792153),(1311,16711983288),(1312,1896078671618916402),(1313,20771215915288153484462606280588328994),(1314,10335953035),(1315,1116994424628682904),(1316,1008890438969540704),(1317,8634062630277010899082),(1318,120410617782426),(1319,9298010295746184970396),(1320,40212960416156821916141458341759819868),(1322,102816753819802),(1323,702640713217220636),(1324,7896039728446677811286),(1325,13651113095330943262770),(1326,136905506881717),(1327,11585073225236054728730),(1329,3416435),(1330,13651153631026661179442),(1332,1053944579265749130),(1333,12322906976431257542726),(1334,120960977617083),(1335,9335079424828491792552),(1337,13872528070709252653112),(1338,1666466560019808306),(1339,139104060407925),(1340,576493741612089370),(1341,16711647385),(1342,62266321312731439733334087),(1344,13577380156182440050705),(1345,139104060407989),(1347,1026944424863801489),(1348,1657393389597687888),(1350,1134992874514653275),(1351,12550815901),(1352,1504255607157899278),(1353,16711590045),(1355,139104597278907),(1356,1657384043480358991),(1358,1139547611231649980),(1359,136905573990569),(1360,1693419988130259000),(1361,599231896087867832412541731028),(1362,6862873421734660751393),(1363,1657393389530382384),(1364,3449191),(1366,1121531012490952889),(1367,103916131229862),(1368,15503900758),(1369,123709555384477),(1370,1026944424662982860),(1371,1121521666642092236),(1373,8929034876926873976946),(1374,1026944424931451080),(1375,9298276039463033012434),(1376,113643749955257344492765209),(1377,8412526043962652614802),(1378,136903694680169),(1380,1121515066820534441),(1381,1121521666641600657),(1382,120409074057386),(1383,9298280542513307254996),(1384,1094498968359362743),(1385,1117016417008984216),(1386,6863008549519725232191),(1387,6863008546769201127487),(1388,1482928),(1389,1121521666642116753),(1390,139103322112205),(1392,123709823754385),(1393,1204366),(1394,981886985562701887),(1399,297137346941367964621597106216),(1400,1026944424864284875),(1401,1094477526070542490),(1402,1139547610225057937),(1403,102815948423322),(1404,927821797184815182),(1405,963872585375948886),(1406,1139528365952344150),(1407,1507501),(1408,15101296841),(1409,9335169527061367455961),(1411,990912329109119178),(1412,84629271881429189285584913),(1413,63143441566232495411131400889119375420),(1414,8634067138824709456076),(1416,1630371791766306890),(1417,1026944424662892697),(1419,134702725243050),(1421,12282347658),(1423,14698127502),(1425,990912328639283375),(1426,15369650290),(1427,1121524962492252266),(1428,99517547561103),(1429,16980050077),(1432,9298140877039728304144),(1433,13873608934620693921833),(1435,8634085150470546735193),(1439,12322888965331752706122),(1440,1693423836756484184),(1441,1163291),(1442,13872528070710125191224),(1443,102816753819818),(1445,73450287285873046319087750),(1446,130306826453197),(1447,3514711),(1448,15637872809),(1449,76473487157030168680571050),(1450,8117522241875204046988),(1451,995415378779332754),(1452,136904768684215),(1453,1666466560019808338),(1454,7674552679528794251400),(1458,1139544861848338604),(1460,102266326270010),(1461,102266326302778),(1462,15101296729),(1463,13208332681419566997542),(1468,100067302817846),(1469,1008891537675518010),(1470,783712107270774817),(1472,134156727500975),(1473,1139547611231781084),(1474,9150287705671201398812),(1475,1053955570891857998),(1477,9150566928848098377817),(1478,55919534564749182701256838),(1479,68916778546300497022845068),(1480,8929215044004330766411),(1481,7896044216647773003834),(1482,111829881506892948957519927),(1483,9298212975316300472413),(1484,9003105606937009922230),(1485,1540294300586934359),(1487,1585320401323024416),(1488,96217066496016),(1489,13577366647034503503951),(1490,120960977551547),(1491,1089990971021205705),(1492,139100771664026),(1493,1657393389329047629),(1494,1139544861848600780),(1496,118210050777259),(1498,1026919682966642856),(1499,118761684885575),(1500,1013422628717961364),(1502,8929206035155875692742),(1503,1121521663957368967),(1504,1540279456911450119),(1505,139103456174248),(1506,940945655755223051409396727853),(1507,1089975025887764626),(1508,1117015867252736089),(1509,1135026963334570077),(1510,1026924630164873355),(1511,8929066404872709161106),(1512,12550856885),(1513,842266599142539398),(1514,1139547057851531384),(1515,8929215044004330766538),(1516,9298248963432396005392),(1519,10268786742),(1521,8929070911221921120426),(1522,12282355881),(1523,139104597393589),(1524,9150598488137800417432),(1525,9298172442927037055132),(1526,117112015798416),(1528,7896134288640320413774),(1529,1139547611231781052),(1530,1135041812513849533),(1531,8486321992267675230262),(1532,53199082445646305766228104),(1534,99517682008208),(1535,7895909108658951888924),(1536,8929233021562488823895),(1537,139100570378413),(1538,73450656238788712510881960),(1540,16980025497),(1541,136901748301977),(1542,927841585306673206),(1543,819754100107386934),(1544,1026944424796725402),(1545,8412728728488557338831),(1546,1026944424528707788),(1548,1711436585058926652),(1549,74961702814823761507975312),(1550,12550774929),(1551,981883686357368922),(1552,9150512885652569923662),(1553,9150422813660022513722),(1555,9150548933144977547322),(1557,7895891089862395871265),(1558,54408008319310178454085665),(1559,16979959953),(1560,16711491729),(1561,9298275991627162722397),(1562,9298086840441269624910),(1563,9298122867041077305433),(1564,8486186877131357364311),(1565,7600761203479598972961),(1566,76170370100764090078830625),(1567,8929151952371149709393),(1568,940910600817528768955568209980),(1570,6789212565475876470904),(1575,510078449900788741951252316193),(1579,14429536280),(1582,8043618171438351753274),(1591,1026944424058912921),(1592,13577366654731286274096),(1593,12322888959833657188366),(1595,8486484144393913065499),(1597,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2942529c2431101 0x40400e896f02be 0x1fcc226871102e6 0x286c51c881302f6) (w 0x25be0478880889b 0x1fcc22680d302e6 0x286c51c881302f6 0xdc0de8880889b)) (q (w 0x18402a8a53016a 0x3cc51c808302e6 0x5e440987f301ea 0xde226883502ee) (w 0x113616282c10f29 0x740af87c51101 0x25bc0b98ae30e22 0x1ef4087415f9396))) (q (q (w 0x2202087c5470a92 0xcb41898795047e 0x43a4b7c74d0652 0xb3445981c10056) (w 0x2324178830f060e 0x204c44d82af10c6 0xe44236410f9262 0xac36681070ea2)) (q (w 0x1c4409088b30026 0xa8c46d81730dbe 0x2ff406185f51652 0x245c087832b1336) (w 0x1944b788fd10c6 0x1a742ce836d0a12 0x1ed4498851b1266 0x57c2a884df1232)))) (q (q (q (w 0x8ac47680371212 0xdc48489190aa2 0x22f43ca401388fe 0x306a087c0ab1526) (w 0x1c42115c3830bea 0x25404c83d10dca 0x8ac4b38ab5093a 0x57c01b8909021e)) (q (w 0x220448c8013127e 0xcc56088ec8027 0x2a042d281b101b2 0xdb443188c90c02) (w 0x24cc34c89190b3a 0x942019c9310a36 0x8d411c832b05e2 0x19444d82af0066))) (q (q (w 0x1ef409d810f1262 0x23242a3878d0f56 0xdb426f87f310c6 0x24cc34c89190b3a) (w 0x236c01b89090a36 0x2bc5ac80648067 0x1a64019802b1166 0xfbc499840f070a)) (q (w 0x153c2a9851b0b3a 0x242448c815f0026 0x22ca009c813006e 0x1e8a019c02b015e) (w 0x176c319839903da 0x19f423683ab04f6 0xbec09487bb052e 0x57e2f589ce821f))))) (q (q (q (q (w 0x1e343de86b11256 0xfbc06080330a8e 0x119426f8417082a 0x5d43f982410a9e) (w 0x24644098013106a 0x2622060c0371212 0x1e343de81ed8d62 0x30403280330a8e)) (q (w 0x24241f7854f09be 0x29b458540c1806e 0x8d4195885305e2 0x168c31882d70c02) (w 0x15243c687bd0b4a 0x218c464854712a2 0xabc01986730026 0x24c440980651136))) (q (q (w 0x11fc49f84ab08ae 0xfbc12084490182 0x1fcc01b89091232 0x204c009883502ea) (w 0x1c41f986008183 0xbfc195818f046a 0x18bc16b867f05e2 0x1ef42d285a30c62)) (q (w 0x151c4a885490f1a 0x19444d8033055e 0x218c46489171262 0x1ef420e810e8457) (w 0x151c08387510d66 0xb5409486cd0bca 0xca418188b30056 0x11b2087c6510586)))) (q (q (q (w 0xd541c889ed024e 0x1d44238846f069a 0x26fc01986cd169e 0xedc28288fd021e) (w 0x8ac2518ab711da 0x154c2a8847f09be 0x218c48b89190182 0x5d43f980371212)) (q (w 0x236c0098813106a 0x11b409480c48183 0x11c423783550722 0x15245a7875104f6) (w 0xcc15785450d9a 0xdb447688fd1136 0x2664283893100ca 0x81c23f84df1372))) (q (q (w 0x245c48c85530aa2 0xdc48488631192 0x31600988351026 0xe6427685dd0785) (w 0x1b5419d843300ce 0xd5406487350d46 0x11c423787a30f4a 0x16942d1827b0c6a)) (q (w 0x151c4a88549169e 0xcc15785450d9a 0x24c403288ed1136 0x153c23f84ab093a) (w 0xfbc12084490a26 0x232448b8919018a 0x1fcc01b890910c6 0x204c009883502ea)))))) (q (q (q (q (q (w 0x19e46d80c11266 0x1a644988af51265 0xdc48489190d3a 0x226c0198a3c8183) (w 0x11fc409893100ca 0xf1c1ea801e818b 0x278432680c5156e 0x30403380910826)) (q (w 0x1fcc01b89091232 0x204c009883502ea 0x7e07981e08027 0x1ef44da81ed1265) (w 0x137c1f785470f1a 0x1a7408c854f0aa6 0x24240fd82c91262 0x19e57f8013006e))) (q (q (w 0xfbc3de86610aa1 0x24ac3dc85cf0a8e 0xcb411a893312e2 0x19c226832905e2) (w 0x3d401980371212 0x2202060c69d0026 0x24c406083111576 0x19c2268329065a)) (q (w 0x7a060c01301de 0x76c51781650166 0x30425a854f0aa6 0x1134194832d01de) (w 0xdc484801300ce 0xde25983928027 0x1952033c08716b9 0x268c018408793de)))) (q (q (q (w 0x30610586aa8063 0x18a062c2670af1 0x602031c3ed0bda 0x41a087c20904f6) (w 0xa2c3444119884e 0x6062d387b682cb 0x4ea0f0c1e913d9 0x2d1c5f141ed8bea)) (q (w 0x8ae3a885348413 0x6da11cc2410aa1 0x146c2a742518d22 0x606094818084cf) (w 0x19a213dc3930ead 0x109c25e42a386fe 0xd56213847285ff 0xdfe3228b470cd9))) (q (q (w 0x237a1c8c4ef0a5d 0x2d3c23943998d32 0x21e043867a8787 0x19521e3c53307bd) (w 0x1c7c40243f3887a 0x92403c441582ea 0x5dc09d88050486 0x2bec41388a50056)) (q (w 0x1544ca89f68493 0x26bc4c88293148a 0x4042ad82bf01fa 0x92447180650062) (w 0x2bec57e88f10d32 0x2b62124c8e700f2 0x25a4439443390fa 0x264404480b4887b))))) (q (q (q (q (w 0x10f40a2814100f6 0x20140bb88e315a6 0xc1c16281df104e 0x91c2c6832b065a) (w 0x92460e843313f6 0x209c07788668493 0x238c61587e702f2 0xc1c17644338492)) (q (w 0x17407a8079087b 0x3bc219899100b6 0x30ac3f38179104e 0x30ac079824911c6) (w 0x1b7a219c24911c6 0x1a74032444d8042 0x1e225ec55b11de 0x5d4413844d137a))) (q (q (w 0x1f9c00280f3100a 0x2fb45aa444d8492 0x1943da866f0a96 0xb7c02d8053012e) (w 0x3f447889910d32 0x20140ba8827062e 0x9243f388e701ea 0xcb40ee844d0866)) (q (w 0x100c018405b8576 0x209c0ba88051346 0x1f9c02d8a290c56 0xc625e84330492) (w 0x5d4413813305d9 0xb241618805176a 0x1e412487e711ce 0xcac19481d90062)))) (q (q (q (w 0x3bc4fc899080b7 0x266c5da8079089a 0xca40ec803111ce 0x42202dc05b0656) (w 0xb0420a88270186 0x9243f3832900b6 0x1c2202dc031089a 0x27ec0ba880513e2)) (q (w 0xc1c1818305104e 0xc403c82cf00b6 0x2e3a018c2490fce 0xb0c31e405b8162) (w 0xc0c18289fa812f 0x30e3bf86948163 0x21e2e78699010d 0x9c2011c023037d))) (q (q (w 0xdc4dc40f581ba 0x260410441bf950e 0x9c61fd82168493 0x1e220ac4e708d9) (w 0x185c52c4433815e 0x1136194832b13ce 0x2b843818b010691 0xd8c46644bd8c9a)) (q (w 0x17d43f3823511e2 0x23ac3e2832b089a 0x21cc03c86cf0866 0xb641c086c4889b) (w 0xa260f78b650512 0x2c416789f10b19 0x55a16cc079089a 0x16643df872b046e))))))) (q (q (q (q (q (q (w 0x2ac425e88e90fce 0x13bc13f863111c2 0x19ec07488e309be 0x1abc3de89931832) (w 0x23bc21986950a8e 0x70434c85cf05b2 0xc1c05888f1104e 0x23ac22682f10612)) (q (w 0x22ec42588e50d9e 0x296a03cc07911ce 0x19145b240b18c46 0x1ccc36640e9833a) (w 0x133c06d844282af 0x13941fb40db88b2 0xac057888684ff 0xe7e1dc839e85b3))) (q (q (w 0x227434e8a73112d 0x10ce0ab878a8773 0xcac19481d91769 0x1a6c27c83f68887) (w 0x10560948414889b 0xf8e1a983e30d99 0x12f63c58a1f098d 0xcaa276c62510c9)) (q (w 0x30c2df452f8612 0x14ce349813a8187 0xafc2ad81870659 0x11c43798648830f) (w 0xcdc2dc88c68a8b 0xe0c05c45798666 0x1ea05cc3490076 0x1ee05e80bf00a6)))) (q (q (q (w 0xca40ec828f0f29 0x308c13840bd8656 0x2cac52a844284e3 0xc36099830d05da) (w 0x144c12089550655 0x149e1fd85268b4f 0x23322eec3fb0f71 0x236c46c88d706b2)) (q (w 0x1a4237462b919e 0x1a630989d50992 0x1621aac35306a9 0xdbc4d940598796) (w 0x23f452d88fa86df 0x233a1e5c60f084e 0x16bc07044c99292 0x18ce5be88768c1f))) (q (q (w 0x23231ac3fb17e1 0x27143da408d8ae6 0x90c196463d9116 0x19be24484708cc3) (w 0x1b3e2fa82950fa1 0xa5436780af10d9 0x51458d46cf8056 0x1b56015886d10d6)) (q (w 0x21ac07e89d902e5 0x1b5636788710daa 0x61e2ad8309030d 0x1b3e36a86cf16f1) (w 0x228a372c5f50da9 0x3f451b802b057a 0x1b9436a86cf0202 0xdae23c836a81fb))))) (q (q (q (q (w 0x71223cc623010d 0x1a740f846cf8c72 0x19163228be68dab 0xade15b8aaf0651) (w 0x24a372c6991265 0x2b42049c0c5042a 0x31406b80930fbe 0x1740b940938016)) (q (w 0x176579818915e6 0x1740a281491695 0x24c1348101020a 0x24e0a486fc80bb) (w 0x2c8a062c19d16a5 0x121c1b24269886a 0x11842ca8aa286cb 0x1c6a21ac54f08a6))) (q (q (w 0x3bc07986f3932a 0xc660a283188dfb 0xf2231fc3430c7d 0x28ac1d443c987a6) (w 0xf4e51585828753 0x3f2291ca010a45 0x84407e458392da 0x7f61d381fc8423)) (q (w 0x2482381c3991881 0x1a6c4ab471f8d32 0x31e19a80c68eaf 0xd6a05cc19b0171) (w 0x225431e435b866a 0xc6e350831a8c7b 0x174a124c30b0491 0x1a7443c430b8d3e)))) (q (q (q (w 0xa260fc82888ba7 0x17c4013836b13c1 0x1a7e209809107da 0x100a013c02706d5) (w 0x1a7442e436b92ba 0x13b634b84ec8f47 0x270a1f4c6a107d1 0x152c2ca46978d32)) (q (w 0x9260ce82488a97 0x225a2cac6510ba5 0x1c9c22145d381d6 0x1e9e17c87a68f7f) (w 0xf1c1f081d311c1 0x95e188825683a7 0xf1e1848a0114dd 0x1920b6c05302d9))) (q (q (w 0x100c03247d18daa 0x11d410e84c30fbf 0x67c18284430656 0xc243ef447597a2) (w 0x11d43e882bb0652 0x1a7441b42bb97a2 0x130e34e88b488eb 0xaec3e8cbe50c85)) (q (w 0x1b544f386428fbf 0x19420187910fbe 0xc8415240658576 0xafc328894b188a) (w 0x6d41d642a580ca 0x86415282b70526 0x1942ad82bf065a 0x19603281870fa2)))))) (q (q (q (q (q (w 0x1b6a0c3c23b0c85 0x2ffa0dac3fb0b9e 0xa9637c8c37089a 0x28ca15bc15718e5) (w 0xaee1f98a630796 0x122461b84e5100d 0xafe2348217098a 0x2e0a1e5c2af0a91)) (q (w 0x382110ca9d0442 0x237a070c3df1522 0xabc29343f389ca 0xfce1f988ce8a4f) (w 0x156e26d8a2d09b9 0x104c34f838d13c1 0xde4499438d8a1e 0x10c42f1812a86f3))) (q (q (w 0x136c22b806117ae 0x10c21d8c3b109aa 0xe9c2f1868b0f62 0x3b21d3c50d0762) (w 0x19403c403d807a 0xec620d846e81db 0x4ea09bc45f026d 0xccc241443192d2)) (q (w 0x278a22fc3dd0776 0x120e3c08c15156a 0x26e2006c2550019 0x66c1628b13007a) (w 0x145c289851b0332 0x1b8c1ce83b8807b 0x23b20ccc2a700ca 0x84c06246db977a)))) (q (q (q (w 0x61c10c821d17e6 0xe5c1ef418780ca 0xd4c2ab85c28427 0xf7e2e78a88843b) (w 0x1e4628d882f1371 0xc5419581871335 0x1ea0c3c065033a 0x26e201dc2470076)) (q (w 0x18e454f407b8b56 0x19418b899a8b57 0x1f462d582e88f63 0xf643efc0fd03d9) (w 0x238410e88f88fcf 0x2ba402c8ff11f6 0x1242c0482780ca 0xabc032881e8093))) (q (q (w 0x59614781649097 0x217646e83e91215 0x109c5cd8a2308b9 0x212e42587f890cb) (w 0x27bc60c82f10295 0x1d4429a81210caa 0x99422148678d9a 0x219a132c2eb05da)) (q (w 0xb0c1eb42eb89de 0x209c34c82ea87af 0xbec09489a685d7 0xbae27782eb0fc6) (w 0x16ac2b9828b05d1 0x28d22d5ca9d140e 0x2e64336451d8a3a 0x22c42ab88ae90cf))))) (q (q (q (q (w 0x21c65fb889890db 0x1542439c4870df1 0xdc55e48778b3a 0x88611085aa90f3) (w 0x1c3a2d5c3030e0d 0x8458f470789ca 0x245c0ad88e490fb 0x56e2b7856911ea)) (q (w 0x24aa15dc2bb0ca9 0x2494498893318e2 0x15be5a7846e8ad3 0x14c2452c9950e25) (w 0x1522466c4f1091e 0x23862ed80d9110a 0x220c2128bc51109 0xaa41fd8531119a))) (q (q (w 0x19642d187bd0f1a 0x13b2471c5470f56 0x151c3ac84c70bf2 0x171c17c882091cb) (w 0x17e433d827d0d56 0xa9c40c882d14ae 0x9f406045c7839a 0x1f72060c67b0c02)) (q (w 0x173c2ed842504ee 0x220c42485c70182 0x216432c81cd0b46 0x18944118819105a) (w 0x1ef43d5878d09e2 0x1a74309879f0a8e 0x194442881e84ef 0x2ccc06085db0b8f)))) (q (q (q (w 0x9dc24a853b1106 0x151c3c687ab0f7a 0x1a744118819105a 0xbe42e340c18c4a) (w 0x9de40c882d1042 0x207a2e3c521106d 0x1aac03282790536 0x156404387b90416)) (q (w 0x184c37a879f085e 0x196c5a285a50bca 0x1dac39a85470f56 0x14ec441884913fa) (w 0x3042e38487092a 0x20b454684f109ea 0x19cc34e88231032 0x30641588370c4a))) (q (q (w 0x169421282790fb9 0x189434e865b168a 0xb3c18042798bb6 0x1c1413c827d04ee) (w 0x176c2ec871900e2 0x184c2e284ed0f3e 0x1a744118819105a 0x151c3d586250e3e)) (q (w 0x20dc34e848f092a 0xdda13bc0c11056 0x30413b854711ca 0x20dc312869d1056) (w 0x20cc2f7881c8183 0x9de41b86250e3e 0x20cc27487211051 0x208c40c85cf084a)))))))) (q (q (q (q (q (q (q (w 0x1804178832e84f3 0xa9c15482790cf6 0x12941f785210cb2 0x153c2a8847f1626) (w 0x1e3426f8605105e 0x1a742a387bd0f56 0x304032881f0c4a 0x2072060c83704ee)) (q (w 0x212c5a288310be6 0x1a742a387ab0182 0x1c52060c8370c4a 0x4213bc10301fe) (w 0x3fc0818c5702f6 0x9f6251855284f3 0xc0621b863b1079 0x3ea197c7c306d1))) (q (q (w 0x51c0c640fb887e 0x10ec526810301fe 0x10de61c890486ef 0x5cc36e80991359) (w 0x13b60328692887f 0x119433444f18bde 0x1f2229dc54f17d6 0x269c60c8127022a)) (q (w 0x24fc00d811585d6 0x2284455884301fa 0x200415384f11162 0xbc462e882103f6) (w 0x2adc1db847f043e 0x2ac11d832b0a76 0x19416382c315aa 0x22b433984bf09da)))) (q (q (q (w 0x8e408a41278056 0x12ac55b83b7024e 0x210c07e853b08fe 0x22c445688a11156) (w 0x7ec40082a709e2 0xac0558c5d1042 0x19cc19582f1097e 0xb1c1618ad50476)) (q (w 0x4da08ac06509da 0x199c2a78beb0be6 0x12fc055850f022a 0xb1c1618ad50ce6) (w 0x2da208ac4ed00ca 0x13945c983fb097a 0x7ec03c81151152 0x19427686910e02))) (q (q (w 0x3f401584f11162 0x6740eb89ae822b 0x49e08a84ed0ce6 0x4de03281bb15a9) (w 0xbac11a82f10b09 0x3f4330832d0652 0x2a4c41084f11162 0x13b408a8127026e)) (q (w 0x4dc5498c5d0056 0x13b401584bf024e 0x2d0c2364115822a 0x1e343a4874d18ba) (w 0xffc2c18aa700fa 0x8ec12184d10fc6 0x12fc1968235047e 0x13c4458839709da))))) (q (q (q (q (w 0x2da2093c0fd0056 0x1e409bcc270422 0x49c153870103f6 0x1940158115116a) (w 0xb4022411589da 0x1940578114808b 0x67634d827e824f 0x23f4372837910c1)) (q (w 0x8d41b189a48377 0x16520ebc0650066 0x4ec49885f316da 0x30643ca84df058e) (w 0xcac15382f10626 0x27bc0eb8ad9065a 0x24cc03280330caa 0x168c3e541d78dca))) (q (q (w 0x197c31887b904ff 0x24c43f983ef08fe 0xb1c32685510a9e 0x137c27584e90382) (w 0xc4c60c80870f2a 0xcb419582a705e2 0x245c464886315b2 0x184c4a3865513de)) (q (w 0x24cc37280650066 0x1ed42f8856885d7 0xbac11a860107de 0x16d448c81d711b6) (w 0xcc34a86af0b9e 0x75e49986e500ca 0xd7c2de81e703d5 0x16642d184ff0776)))) (q (q (q (w 0x1e5422a82c71262 0xc1c18980871166 0x2b64196832b05e2 0x1cac35882350396) (w 0x14242a883ef0f72 0x1dfc4f781d711fa 0xcc34a86550d5e 0x54448b88c900ca)) (q (w 0x24cc2e786e50a72 0xce032803283af 0xb9e18387bf05cd 0x59a175c75d0885) (w 0x12d40ed4167851a 0x4fe09f814a851b 0x28e21bcc5f31101 0x1f321ddc88105ee))) (q (q (w 0x514440844380ca 0x1c440698bd288ab 0x8c4571446d88aa 0x1154388888108da) (w 0xcac05e81c488ab 0x1b94236c30913ce 0x11b444044bd9102 0x13c62fa88da88db)) (q (w 0x11b409081490376 0x220401986df02e6 0x11544b880211256 0x115625c87108377) (w 0x11c2236c3fb0899 0x1b941d544b9891a 0x17bc49544ff8ce6 0x13fc17d883503ae)))))) (q (q (q (q (q (w 0x18020ebc6731102 0x151c1fb878d0cee 0x1f1461f832b046a 0x220401984ff05e2) (w 0x75c48486730dca 0x2f20ebc8810bea 0x1e540eb89330622 0x2f9c440823f0476)) (q (w 0x220411f823b0f2a 0x2f64b881d71266 0x1e5227fc0651135 0xcac18883150b1a) (w 0x2f60eb8933017a 0x12bc46d8a151779 0x12fc44085f30bea 0x300424c88ed1262))) (q (q (w 0x25c449583bb1026 0x13942738933106a 0x11fc34a899f0a72 0x1a8401986f907ee) (w 0x79411941d78026 0x22cc38880bd0052 0x4c4408ba5028e 0x1f436984db0242)) (q (w 0xd2c49d83e1071e 0xfdc26f8695133e 0x23f400986a10066 0x15ec54c402983ae) (w 0x2f62e883bf06be 0x48c06f82530195 0x226c22a80430d46 0x27f428081050206)))) (q (q (q (w 0x218c1b883570936 0x19cc22889171192 0x22cc47688db11fa 0x51c22a40cb8376) (w 0x24ec1c784db0206 0xa423e841b0196 0x1be423f85e511da 0x236c05e865109be)) (q (w 0x23f42f989250bea 0xfdc495888103ae 0x1a544cf877f0026 0xcc35085470f1a) (w 0x11a45c88b3e8053 0x249425788db0052 0x267c44085f30bea 0x137c37c847f0d2a))) (q (q (w 0x1a84009803307ee 0x23b2014c1d711fa 0x1264409848701ee 0x1a8401986f91262) (w 0xa601480bd8026 0x2b3c1a1845b1645 0x137c23f88810cd2 0x1be42cb81d711fa)) (q (w 0xa4499872b07ee 0xcc00986a11256 0x32c2f981b08197 0x24ac01489330e56) (w 0xa64b880331102 0x1e5430182c31589 0x1e34440823b047e 0xcc37c847f0a8e))))) (q (q (q (q (w 0xa411a80130d42 0xfec2784013817a 0x1062009c0131102 0x148a014cc150be2) (w 0x1e543dc89330622 0x8d4391823f0476 0xfbc49588810066 0x11fc3d18930817b)) (q (w 0x26e43ca854f0b1a 0x2494019891913ce 0xcb41538ad906f2 0x32e44080131212) (w 0x23b406fc3e311b5 0x165449884a3072a 0x2494019891908fe 0x242419682a706f2))) (q (q (w 0x153a091c6e50026 0x151c3de8123141a 0xbc406589330dca 0x4c48480330656) (w 0xd4205ec0bd1256 0xbc43e286b10bea 0x151c3c687bd1832 0x137c4dc89330dca)) (q (w 0x242444080331232 0x24242a8892b0026 0x1e8a05ec0bd0026 0x242401982af0e62) (w 0x24c41bc89250026 0x2f419e8c6f1026 0xfac48c80131212 0x4c48480bd067a)))) (q (q (q (w 0x1cbc0d840cb9232 0x24cc06583ef0e56 0xcc05e892b06f2 0x23f43c586da8197) (w 0x2c02091c379124a 0xcfc49581230a0e 0x32c01986cd0e66 0x236c1bd838307de)) (q (w 0x4c48480bd081e 0x23b42fa80de8197 0xcc2a98c1508fe 0xcf41bc89251102) (w 0x32c48c80131212 0x1a744984033817a 0x24243728919040e 0x4a445940cb8026))) (q (q (w 0x1cb451084bd0a6a 0x141c41a88fd0246 0x236c58084df0a36 0xfbc207838306f6) (w 0xcfc01986e50196 0x4c484892b017a 0x5ca009c4ff12e2 0x54c1fc403382da)) (q (w 0x1f7c40140bd82aa 0x37e2f787fc8197 0x1712091c5f30ff9 0x1894043415385f6) (w 0xef40018ae0810f 0x21641ff86230fb2 0x203455a847f0e56 0x1584065881107b2))))))) (q (q (q (q (q (q (w 0x128c40a859901be 0x3ea0aac123101e 0x1a2430c861b04de 0x188c42c40fb80ca) (w 0x128c40a847f01f6 0x37c0918561101e 0x205c250880d1372 0x209c40040fb82aa)) (q (w 0x3ee07d81558056 0x205c4dc854b0aa1 0x11fc0aa88590c4a 0x128c40a880d0942) (w 0x48c40780fb0026 0x119422c861c81f7 0x55e0ab8a6a8247 0x1ee110807b1449))) (q (q (w 0x1ff20b6c7971579 0x155c3f241b18dba 0x1c7c06f88108377 0x75e40b80130c4a) (w 0xc5f5845907cd 0x20340eb816d0e2e 0x154c2a784df02aa 0x169a0ebc0fb102a)) (q (w 0xc240c3899b0c2e 0x20342a7855303ae 0xf1a0ebc06501f6 0xbac155818706fe) (w 0x75c07d880d0612 0x5b60b68002830f 0x132c1618c1d0d6d 0xaac1b3816d0596)))) (q (q (q (w 0x3ec4068553108a 0x3ec2a7818703ae 0x75e0b6854e830f 0x153a129c0fb101a) (w 0x259420c426f81f6 0x1a3a1a8c3cd0996 0x205c34c82fb0252 0x2af44dc87f9100e)) (q (w 0x9bc1a883930906 0x3ec40682530026 0x61c40080650ffe 0x1582129c0fb0aa6) (w 0x18e43e888670b16 0x1ee52e806500f6 0x153a137c0fb0aa5 0x2034129826f06ce))) (q (q (w 0x104c014425381f6 0xa6406840f0816 0x26e4403800d102d 0x2acc3fc854f157a) (w 0x1ffc07d880d067e 0x20540c3880100ca 0x28742ae426f84a6 0x10621abc37b070a)) (q (w 0x9bc1208357108a 0x4c12a85e50dea 0x20040aa80fb101a 0x94c40a869d030e) (w 0x75c01480650ffe 0xa607d880d0052 0x48c40b81a30ff1 0x27144d988070b3a))))) (q (q (q (q (w 0x153c0b689b1081e 0x3ec40685e50d66 0x1a740c3880102aa 0x1fe2091c253102a) (w 0x167440b8807001a 0x203420789b31362 0x61c40080650ffe 0x48c0098253102a)) (q (w 0x205a0d1c0fb0a9e 0x2e9c20d850714ca 0x95440682d3065e 0x184c3cf88010026) (w 0x1943ff81870246 0x55412988150d3a 0x68c07d854f0052 0x315a014c0fb0aa6))) (q (q (w 0x4a07dc7fd05ee 0x6c43fd41238f82 0x61e43e80ff026a 0x61c3b289950d59) (w 0x1a8432a41879012 0x37c40885351442 0x48432580cb09ce 0x2024041817300ca)) (q (w 0x32e08187fb100e 0x32a06fc7c50ff9 0x32e0c387f901fe 0x17220c3c4cd16c9) (w 0x8ec1e385ab0c82 0x68e184852f047e 0x2c5a0d8c30909a5 0x8fc1e381b10452)))) (q (q (q (w 0x8240fc81868363 0x1940d8832704c2 0x3120c3c1a30612 0x1940d1818703de) (w 0x61e0328532818b 0x123447f41a3818a 0x11c42398427100e 0x27ac010809e8363)) (q (w 0x227a04fc06502e6 0x22720ebc0650d32 0x6a0fcc0650d3a 0x6e0468241096a) (w 0x9042a885170075 0x82634c8928811b 0xcb44ad83050fa5 0x8a620182870b1a))) (q (q (w 0x4a129c6210025 0x1a8437b42618d9e 0x4a44e0896084df 0x9ba143ca270242) (w 0x1bc2c6832b062a 0x18e42d682e8864f 0xba60098a09142e 0x1b52197c64117cd)) (q (w 0x256a1abc3150622 0xd9e0d0819b033e 0xdc6571814f02e5 0x25021bcc699116d) (w 0x1bec17882db0d32 0xa6c12286ef0656 0x1064153836b0b3a 0x21142a982cb0e5e)))))) (q (q (q (q (q (w 0x9541b386910a9e 0x22fa165c01303ae 0x7e41968287054e 0x7f60fe884c850f) (w 0x97651f812b04b9 0x1b542f781390389 0x4ec195823b047e 0x2e6c03c41398d22)) (q (w 0x3a41338592838b 0x1a4409d81390702 0x3a6074826e86f7 0x4ea1bfc24b1701) (w 0x3a41c1c69113ce 0x4e4348813b0702 0x137c432879081d3 0x1e44fa8689183e))) (q (q (w 0x11fc25184b10cca 0x2e9c2b989b88777 0x307c094874b00f2 0x153c2a984df0a0e) (w 0x11ac26883bb06f6 0xa9c1618013078e 0xe0c19583290d9e 0x4ec1c0806501d2)) (q (w 0x142074c1390d22 0x17bc07440518256 0x1e2074c6910276 0x10d42518c1f0302) (w 0x26e434288450c46 0x4c2b887230832 0x17d451f82f3040e 0xd5c2c9826f0be6)))) (q (q (q (w 0x19411f82430646 0xc5417886910276 0x9440748311062e 0x19944ed8ab68273) (w 0x6064e8854f0aa2 0x297c16d837f0025 0x4a429a87530d66 0x137c3418507183e)) (q (w 0x1afc18b859305e2 0x4ec2fa86cb04a2 0x3a418a83110d22 0x9bc0c0832c84df) (w 0x4e42c641818272 0x4e419641818302 0xb6e1ab80e884df 0x153c58084771835))) (q (q (w 0x1944bf8b810d92 0x1a4409d85f50612 0x18fc04680d701d2 0x3a418b831504de) (w 0xb6c384819b04a2 0x25f2046c1390302 0x17cc2b080e90612 0xcb412886910276)) (q (w 0x11d2046c139011a 0x3a418b82f1050e 0x4e40c082db0336 0x289c046c08d0026) (w 0x3a4188808d064e 0x16340fc408d8272 0x194046846b047e 0xc4418a86910276))))) (q (q (q (q (w 0x22f4268408d81d2 0x1a4409d8311062a 0x130c0748309011a 0x2360748309011a) (w 0x4e64a280e98806 0x12d453d8291003d 0x8ec121806f12b6 0x4ec1648139047e)) (q (w 0x7e074808d0d22 0xca4149866d01d1 0x1a44116813a8273 0x1d9c57881c28303) (w 0x5cc3d680a9157a 0x128c25584b10302 0x1d3419483030272 0x1bc1b3895b06d6))) (q (q (w 0x19411f823b0486 0x3a404686910276 0x194150401f803e 0x3a4348813b0b1a) (w 0xb2c23f85448303 0x824171801306a6 0x17cc2f785650c42 0x75c06b80ff00f2)) (q (w 0xa9c2fa83990452 0xc141bc80e900ca 0x26404a81930656 0x1bc196836b0302) (w 0x7c04686910276 0x8fc09c8bb4803f 0x4ec10a836b065a 0x2341b3801f0d22)))) (q (q (q (w 0x7c1b382ea8273 0x4e6074808d0272 0x6060d381a90305 0xc3c18189eb06e1) (w 0x4e403784b500ca 0x25a0c1c08d01d2 0xd9c36284b112be 0x4ec11f823b00de)) (q (w 0x7c074808d0d22 0xdfc14d41c38272 0x1bd419682a70cca 0x75c1a984710e8a) (w 0x17cc2fa82090732 0x4ec03280790386 0x11fc074808d0d22 0x128c03741c38272))) (q (q (w 0x4e4074808d0386 0xdac10a832a8387 0x75e00f808d065a 0x60c390826b14d1) (w 0x1b1411381c30652 0x8ec1b5801f047e 0x1bc2518367156e 0x4ec0eb80e90272)) (q (w 0xbaa037c08d0d22 0xd9c362806f0606 0x7c0eb823f0476 0x1a4409d808d01d2) (w 0xd141a38528803f 0x23fa037c38d0c9a 0x23600f892d0d4a 0x1b744ba809902e5))))))))) (q (q (q (q (q (q (q (q (w 0x4045e340e985de 0x1e24176800701d2 0x3a617780e90886 0x2b32080c0990639) (w 0x23209cca4b01ba 0x1f4118813907fe 0x27446e8101104e 0x25404c87150bde)) (q (w 0x22da046c08f0fea 0x4060158ae5022a 0x1b3208ac2431289 0x8640674183803e) (w 0x291c0cc40cf8436 0x7c2a141c380ca 0x7e65498c3a83af 0x227c44884f90a61))) (q (q (w 0x4a104c88b103e 0x1904009421b8876 0x8a630d8012844f 0x4a118c61d0025) (w 0x25d400942518c3e 0xa1e302844684df 0x4a10bc01f042d 0x7c32e429b8c72)) (q (w 0xb2e00f865e8543 0x196a16dc01f0cb1 0x10e400942eb803e 0xbce302844485db) (w 0x1802181c4410025 0x7c2fe431d803e 0xd5e00f867e864f 0x19ea1b3c01f0bfd)))) (q (q (q (w 0x7c262436b803e 0xdee00f84c686f3 0x4a1bfc01f0cf9 0x9b400943838c76) (w 0xe3600f860284db 0x4a1ccc6050ac5 0x2afc00943bb939a 0xf8600f897a877b)) (q (w 0x4a1f3c76f0025 0x181432344038c7e 0x10e63028bbc8817 0x152221dc01f0a8d) (w 0x7c2f24441803e 0x111600f86128887 0x1a52223c01f0ca9 0x7c2f04455803e))) (q (q (w 0xe600f803888b3 0x1cba22dc60517ad 0x18145d344758c0a 0x1236302872088fb) (w 0x284a24dc6051605 0x1f1c00944bd803e 0x131600f86f88987 0x2f3a263c7730025)) (q (w 0x18143e644cd8c0a 0x13c63028bf489a7 0x1d3a27fc6051315 0x7c3c34501803e) (w 0x14be00f8a808a47 0x4a29dca170025 0x18145ec45439702 0x151e32780128a8b))))) (q (q (q (q (w 0xae21fbc01f07ed 0x2fcc00942b98c0a 0x29e05380128a93 0x29e22acc79b0025) (w 0x7c2db455d803e 0x15a64ff80128ac7 0x2d02227c01f089d 0x7c43a4583803e)) (q (w 0xeae00f83aa8b0b 0x1a3a260c01f0981 0x7c0b5458b803e 0x1656302859482d7) (w 0x4a072c01f01c9 0x7c4a6455f8abe 0x2b600f80ac8b4f 0xa5a2d5c01f12a1))) (q (q (w 0x7c4ac4297803e 0xd3e302834e8b5b 0xf22265c6050995 0x18142a543c98c0a) (w 0x124630284908a97 0x41a001c0030025 0x7c1c84107803e 0x19e400943918026)) (q (w 0x7ce0f980128b6f 0x83a08cc01f0231 0x3014009420f8c0a 0x17263028be28b8f) (w 0x4a2ecc9b70025 0x7c13845db94ba 0x926302824884e3 0x4a1f1c01f07c5)))) (q (q (q (w 0x7c0614097812e 0xa2630282888187 0x10ca2eac6050ba9 0x7c1b24433803e) (w 0x1a600f806886cb 0x4a15fc01f057d 0x1814315405d80ba 0xa9600f82a48bc3)) (q (w 0xada21ac6050869 0x282400942b7803e 0x17f600f87a68bcb 0x6e22adc6050ab5) (w 0x95c00941b9803e 0x996132801284af 0xe9a1e5c01f0795 0x147400943a78c0a))) (q (q (w 0x17fe00f89428a3b 0xaee302801f0575 0x4a0adc60502b5 0xc0400942218442) (w 0x180600f88e08603 0x3d2301c01f11c5 0xddc00940f58c0a 0x184e00f887286ef)) (q (w 0x24da0abc01f02ad 0x5b4009401f803e 0xd46302835082db 0x4a03dc07b0025) (w 0xcbc00942838506 0xcbe43c8a868027 0x9ba0ffc1ff1215 0x280450581f70512)))))) (q (q (q (q (q (w 0xa260818ba90612 0x2ec426684d30271 0x214209cc5ef00ca 0x1ccc12582130126) (w 0x28dc0c181d707fe 0x277c15780110e36 0x23405780ff18ae 0x25a403e8095013a)) (q (w 0x17bc032810302e6 0x154c265816c8127 0x128c42285730a9e 0x113438944cb92d2) (w 0x1940578265060e 0x6743e74265938e 0x9e430782650272 0x3fc4b489a91356))) (q (q (w 0x19408180af0dba 0x24e14480930996 0x24a09cc43b0f79 0x8ac0c140938bea) (w 0x1722093c12709de 0x65418480650312 0xc6409081271352 0x28dc2f7871b1422)) (q (w 0x50408181450bea 0x13bc34b422b8126 0x1b8411489a90c46 0x28dc11587770316) (w 0x28440c6871b0bea 0x4840a081450632 0x24e08185ef0126 0x13bc17d856305b9)))) (q (q (q (w 0x155c4c2422b8252 0x121c47f426588aa 0xfa4451428991e6 0xfa444542dd9152) (w 0x132e12a81d6889b 0x133611886230881 0x17122b1c1770f39 0x227444f85210566)) (q (w 0x18c2f880268ae7 0x4a408c402782e2 0x5dc4c687fe80c7 0x227c4cc88910f3a) (w 0x137c44a889d02a6 0x207c16c846908fe 0x158c44845c9910e 0x172425484a30ffe))) (q (q (w 0x207c16c847f09be 0x158e0bb87568953 0x222a2e4c09310d5 0x1f82302c3e90be2) (w 0x12a230bc17515c2 0xac421244a98b92 0x14841b582db09f6 0x20fc17d837d02a6)) (q (w 0xb6440f847f1112 0x12f43de87ab113a 0x152c44f42b1910e 0x129401485510562) (w 0x225425485c90946 0x12a62fa886a86fb 0xf6a1e0c33d0781 0x79c314839f0b3e))))) (q (q (q (q (w 0x99421785b903d2 0x2aa441f889710e2 0x11543bf84450f3e 0x27f4392833b0e6e) (w 0x18142da88891126 0xdb423f84c508d2 0x22642f6844c84cb 0x1132132c47f04ca)) (q (w 0x11845d6847f075e 0x17341e082650692 0x13dc279888f0936 0x1e7444f84df09ce) (w 0x11fc44a889d0ac6 0x42c2e4888705b2 0x207c1be889102ee 0x21c420d842c84cb))) (q (q (w 0x1e942f884d5074e 0x222c19d83a50bea 0x13cc44783e9080a 0x1e7c44f84df09ce) (w 0x11142b1879d098a 0xb6423f88891126 0xdf444881770b92 0x4ac1db8651103e)) (q (w 0x54a132c89504ca 0x994106437d89f2 0xbc01180b8841b 0x19942358c0f03c6) (w 0x1642058a830be2 0xd241c48a3b0bd2 0x30bc44a8bad08c2 0x17b45d6846108b6)))) (q (q (q (w 0x147c44587e10baa 0x223c26f82d907d2 0x85c1f7881f09ce 0x116a011c20d08fe) (w 0x10ec3ac402f960e 0x277a011c2d90046 0x3cc05cc0ef132a 0x78e0bc87ff0fc2)) (q (w 0x223c011821782ee 0x1e72011c81f09ce 0xb6440f847f042e 0x68c44342658046) (w 0x8c132888f00c6 0x83403c82d9103e 0x60c5a78b9a8047 0xb6423f888f04cb))) (q (q (w 0x2d21c4c20d00f2 0x22411a846b006a 0x28145f6831d0622 0x274c1f789f5175a) (w 0x50c4ef8453086a 0x11bc20d84d907a6 0x10ec0c1878d169e 0x126c02c85cd0792)) (q (w 0xb6423f88950922 0xe24283802f00f2 0xd610680231122 0xe8c44583e30ba5) (w 0xe24283802f006a 0x11fc44a80231122 0x8e106807905b2 0x2adc28287d7005d))))))) (q (q (q (q (q (q (w 0x2d3c5cd888f112a 0x1e423f82d90306 0x78c3ab4035841a 0x223c01a88910ac6) (w 0x2d3c40f847f1736 0x1e4011889f0306 0x226201ac2d9041a 0x13bc447848d010e)) (q (w 0x1b1c447405987f2 0x171408c888705e2 0x1d5c27c837d017a 0x10ec3de881f08fe) (w 0x1e416c8023113e 0x2f601a889d041a 0xbc417d86c7110d 0x225402c8b1283c7))) (q (q (w 0x223c0f1843b0f7a 0x1e40c18b4f1736 0x2f4448881f041a 0xb64011889f113a) (w 0x1ffa02cc03508fe 0x137c53680590562 0x1ef440f81e307f2 0x10ec44e8b9b111e)) (q (w 0x2d3c237841b006a 0xb64011889f0306 0xd6106807908fe 0xcb402cc23f10d5) (w 0x71205ec3290eaa 0xb640c18b4f094a 0x34417941c588fe 0x223c09a84d702d2)))) (q (q (q (w 0x21dc1e283d1038a 0x12cc58984ad0b3a 0x34601a8895094a 0x7161a483d116a9) (w 0x118c4f5805b0f05 0x5cc0e28343093a 0x4d42848b010aa2 0x78e132807880b7)) (q (w 0x223c16c847f093a 0xd444a80d100b6 0x7d408181e2841b 0x2254068805b111e) (w 0x71423f803505b2 0x22545808551041a 0x15ca068c0d1006a 0x137c49f851b0f6a))) (q (q (w 0xb6423f889501a2 0x1d5419540d1806a 0x5dc44841c59862 0x22543a189b9103e) (w 0x3fc4e589de83c7 0x1f14435420d8206 0x5dc3f0881f062e 0x1eac0e142b182f6)) (q (w 0x4c21d83290bd6 0x266401d846b0622 0x30bc1c982410046 0x207c0ba87e115ea) (w 0xcfc15888910a36 0x22543ff81e3067a 0xc4460741c385b2 0x30bc371832d0652))))) (q (q (q (q (w 0x11ac4f3886a83c7 0x224401e8c090563 0x70c0f187e102f2 0x1c9c16282b0807b) (w 0xf440f81c31656 0x1f4c2aa8250807b 0xd4c2cc832d07c2 0x157c12b8897181e)) (q (w 0x100c03c81a30b9a 0x2ad4230845707ce 0x222c44e83ef0046 0x154413d8ae10472) (w 0x5dc448864d15ea 0x1ffc01e8895103e 0x1d7c607402383c6 0xf418b8b2b0656))) (q (q (w 0x46c3d840238046 0x1a245dc8665051e 0x1b8a08dc3170a9e 0x22420e1c7ff1376) (w 0xf40e1817b0236 0x46e59580230fc2 0x2c042a789530d11 0x5ec0e141e3862e)) (q (w 0x2cac08d81e31122 0x8c3f0803d112a 0x11ac3ea886a8237 0x5d43ff8c091376) (w 0x8c3f0811b103e 0x16642e94023807a 0x8c44f82d90e56 0x166444b85eb1132)))) (q (q (q (w 0x12d444e843b07ca 0x154423f87ff07de 0x207c16c88450c2e 0x46e39d832c807b) (w 0x1ffc0bc87e10dc6 0x2ea0e1c89102ee 0x1b8c60780770392 0x5e43f0811b0582)) (q (w 0xf444881770ffe 0xdf41c84077903e 0xcb4195889d1082 0x8c44f82d9128a) (w 0x1f8407980b9111e 0x22440bb87ff02f2 0x47c14883288173 0x91460780b30dc6))) (q (q (w 0x1034104847f0172 0x5e43ff87e100ee 0xb6401e889102ee 0x70a01ec81f0046) (w 0x2a1c40f80b9048a 0x10941ab4077912a 0x10ec2d586310f7a 0xbc444784ef0882)) (q (w 0x214c19582a714da 0xb64444883f065a 0x115c2248023113e 0x153c11c889d08fe) (w 0x5dc448889515b6 0x1cec40f80770ffe 0x1ffc4c1889080ef 0x1dc3f0817502f2)))))) (q (q (q (q (q (w 0xf601e881f112a 0x8c44882170a49 0x261a03bc81f007a 0x47a05cc9450166) (w 0x2ce12280b30dc6 0x117431880c904b5 0xdfc2e281290aba 0xcb419582f11082)) (q (w 0x1d4405c889d0166 0x119c21d81830f7a 0xb646378b130692 0xcbc447803709be) (w 0x1ba4011889f112a 0x284085817d0da2 0x47405f40378a72 0xf54422873b065a))) (q (q (w 0x207c01e8037079a 0x163400d403780ee 0x3440018ad30e76 0x14141ea884500de) (w 0xf401188950686 0x226200dc03700ee 0x223c09489a702be 0x2af4232888b110e)) (q (w 0x105c12084130eea 0x22541f58ab70b1a 0xf426f8023113e 0xcac178801b00ee) (w 0x3641ab40a1903e 0xf9422087bd0b46 0x17140b6839d0876 0x20fc29487af07de)))) (q (q (q (w 0x227c16c88951112 0x1dc01e84df0046 0xcac17882a70036 0x28416681c1113a) (w 0x2ce196803715b2 0x2af428184170075 0x2e403780b28173 0x2b640508a47059a)) (q (w 0xf40118895065a 0x1cec00d803700ee 0xe1c079803e8037 0x12d41648553145e) (w 0x2e344354037851a 0xfc51786e31406 0x3cc44a893f03b6 0x2f7c0a3832500c2))) (q (q (w 0x6c3f081750ffe 0xf4011807702e6 0x28c44b403f903e 0x11fc44583e3024e) (w 0x223c01f8553004e 0x1e45ef8121028e 0x227c16c80f702e6 0x1f840ba87ff0046)) (q (w 0x207c01e80770036 0x3bc0798996804f 0x1f840ba87ff004e 0x225a00dc81f0036) (w 0x76423540278bd6 0x2f7c17b886a807b 0x21aa030c01b007f 0x92c118406f8156))))) (q (q (q (q (w 0x2863d185d280ef 0xcb4189806b0331 0xb6421d87ab0656 0x6c44a84831596) (w 0x1ef41ab406b981e 0xdb421d844101b2 0x222441f84df0b3a 0x8c44f82d9112a)) (q (w 0x22740e0847f0036 0x1ac405183b88167 0x1eac3c68023113e 0xfbc23f80a38f7a) (w 0x25e413f40b98aa2 0x22642e783df154e 0x13ac27483b90bd6 0x1e343d587bd0172))) (q (q (w 0x11fc444883f1126 0x225400d805b111e 0x22740e08023113e 0x10ec030855107de) (w 0xa9c2c688870166 0xcb41788755060e 0x6c3f082d90656 0x266c02c87548167)) (q (w 0x18403580b30036 0x33c02c846a8173 0x2e425884ab0b3a 0x6c44a806b0166) (w 0x764564405980c2 0x2ce23a876c80d7 0x164035806f08d5 0xc04f406b8036)))) (q (q (q (w 0x1d540b185c5047e 0x1424207899b05e2 0x154c44e84df0b3a 0x225403589f30a9e) (w 0x6c011889f05b2 0x28a035c05900c2 0xa9c001839d0876 0xcac178832d0b8a)) (q (w 0x167428483ef081e 0x22542a7855309be 0x6c011889f05b2 0x1ac02c889d00c2) (w 0xcac2c6875480b3 0x16603580590036 0x8345e482d90141 0x71419682a7113a))) (q (q (w 0x22440bd87e1181e 0x6c03087ff00b2 0x6c187832a80b3 0xe74290406b80b2) (w 0x154c2ce850908fa 0x227c16c88950a9e 0x227415380610046 0x6c18783290586)) (q (w 0x1f82037c0d100b2 0x1bc448817b0e76 0x150c03087ff00d6 0x6c3a6828f050a) (w 0x304200dc86b00b2 0x16641f24059826a 0xb6421d889d112e 0xfbc16c80eb00c3)))))))) (q (q (q (q (q (q (w 0x120c5658a0f073a 0xb641f1406b912a 0x17b4445406f912e 0x1e41ce85eb00de) (w 0x1a7c16a888a813f 0x27c44c89eb076a 0x1424447851b113e 0x1e04035855109be)) (q (w 0x225450784831596 0x1b7c04485b68143 0x14d42f9812113d6 0x1d4403c839d00de) (w 0x27c44c82d90306 0x154426f8509111e 0x283c2418acb00d6 0x27cc06880a1110e))) (q (q (w 0xed434f406f912a 0x27c037888b00ce 0x15445f485090716 0x2b2c3c089f300d6) (w 0x19e44a8a0f0906 0x1a8c12d812d0ab9 0xb407386bd0dd2 0x110408981110c62)) (q (w 0x1b0c00d8889107e 0xa9c05e402d8876 0x442016c151005a 0x63c15386c101ce) (w 0xbc417a82f90652 0x11bc20e8429005a 0x20fc44982651612 0x10ec36181510036)))) (q (q (q (w 0x153a016c183169e 0x103c60a406b9826 0x1ae035859d0a32 0x60c39983ff02dd) (w 0x1f8444780a505b2 0x16c254888b00ce 0x2d3c3d4406f912a 0x7d4081818300f2)) (q (w 0x1f4435817305b2 0xb2037c47f00de 0x7d40818079073a 0x1f436f888702e6) (w 0x227403387e105b2 0x99c44f8509111e 0x182016c7ff0a9e 0xa030c39d0bd6))) (q (q (w 0x1ccc0b7806108fa 0x223c1f782d90306 0x153c2ce840f0a12 0xfc0168553112a) (w 0xfe01f806e805b 0x29444c402d805a 0xc03c804b0866 0x153c28a863d0c2a)) (q (w 0xfbc02c888f007e 0xb6444a802d0f6a 0x34413380b2807f 0x225401687b5007e) (w 0xfe2848002805b 0x266c34585e31625 0x146c18b854f0532 0x1860d186428097))))) (q (q (q (q (w 0x162a033c3ef06f5 0x7fc41b406f8242 0x23fa04fc3f70c26 0x22ba050c8370252) (w 0xd5a051c02b0346 0x1b6435d82f90bbe 0xdcc00c835d0e3a 0x1f1409d4019838e)) (q (w 0x19432581d6814b 0x8c153880104aa 0x203418680651656 0x99412a88a68167) (w 0x2a9445440b983ae 0x19401586930f8a 0x2f61538b2a8177 0x2e432484891151))) (q (q (w 0x2ec22186f5017a 0x19418b81a30046 0x146c28880310166 0x2e608682648167) (w 0x2cac38083170149 0x40c13c89aa814b 0x2cc05280ff0a36 0x20340bd87ec814b)) (q (w 0x59c01940bb9206 0x29409882df00a6 0xc5c05980ff1656 0x23c4f5875a80a7) (w 0x9041c58ab500c2 0x14c030c9b904f6 0x29628b851300ca 0x4a43a5810d10c9)))) (q (q (q (w 0x157417886868167 0xf1c268812904aa 0x66c2bb8575105e 0x19401180530342) (w 0x182052c0a5185e 0x19402980a511ee 0x18628b85070a26 0x1fa44148175100d)) (q (w 0x68c05987e2814b 0x5d403280230062 0x2f623e8c148167 0x5d43f689b90166) (w 0x141c052851709be 0x145c05e40b380a6 0x1e44029882f0a0e 0x2e40eb40bd8166))) (q (q (w 0x68c410802b04aa 0x8c05980bd0062 0x141c03080a500ca 0x18c40040b380a6) (w 0xa43fc80310346 0x18405280b302aa 0x186283805309be 0x2ce18887c50c65)) (q (w 0x30b401d8411189d 0x2ffc410802b0166 0xcf40bb882f0346 0x3fc38940b9867e) (w 0x125c4ca80b90206 0x14c0308c2f09be 0x77c19640b982ee 0x2cc6168247016a)))))) (q (q (q (q (w 0x1c4c041817300aa 0x5dc617810301fe 0x192412381ce8107 0x1d1405986f5185a) (w 0x68c5ff88211736 0x27a441480830062 0x8c0bb882f0172 0x14c0308c2f00ca)) (q (w 0xcb415381d68107 0x2cc37b40b9848e 0x22a401582550172 0x30bc03280230346) (w 0x20e02980610106 0x179a059cb8d0659 0x4a43a980df0d66 0x19a05cc42708ba))) (q (q (w 0x163401d899d1792 0x297c61686ff048e 0x19401182f10622 0x4844b486328077) (w 0x142c28680df0076 0x68c40080b9100e 0x20243fc80cb0062 0x8c26f8c2f0106)) (q (w 0x8e029806100ca 0x1fac40481751055 0x184011803b8eca 0x17c524402380a6) (w 0x14e077855b02e6 0x14e02980f31271 0xac029806311e5 0x137c01881a31152)))) (q (q (w 0x8c07b882b0046 0x1e140bc859280a7 0x1843ea864280c3 0xca418a83090622) (w 0x190a033c0530046 0xb0403089e70492 0x14c03382c50592 0x14ca029c02300ca)) (q (w 0xc2033c06513ce 0x134456a806301ee 0x190c3ea8c1f0b26 0x194604806709be) (w 0x12dc01180530a0e 0x14e011867300ce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,995415378846400626),(4,1026919682631073927),(6,37783396492986988307603485),(7,1026919682631073939),(8,657604719695413264),(9,139103925870706),(12,284361177711570094190534982157241524557111771856691234),(13,12214255649),(15,940945655644524568167362011184),(17,1139532211961094177),(19,129204830912566),(20,123709487775768),(21,516155),(22,123707273224246),(23,8117553800061971415155),(24,14362001441),(25,56826155056903920744022155),(26,977381185167450166),(27,1121520017105690768),(28,940939013525403965817992208413),(29,1008892088639684641),(30,6826115061372641706038),(31,8302030246898272804978),(32,53198934853679317580349574),(34,673463562802440916150704545799),(35,13892796561),(36,59485062437019639940397353020015870024),(37,76473708702630277551653021),(40,76473745596112928889045173),(41,9335047882586253582369),(43,792727552393306248),(44,125359426855069),(45,68917073739274659877331096),(46,12550856818),(48,54408008319310177917214753),(49,34760011924705550338056221),(50,183),(51,2072749),(52,66194370657973198062600224),(53,1026944424528699549),(55,698121168188039223),(56,14942313105852063088706),(59,134154512384051),(60,14362787926),(61,76473745596118427252506738),(64,454635022720153215127120197213664087130129),(67,4612231017211399487548),(69,6494042137350181625991),(70,1116995523670302840),(73,14429937839),(75,136904768397426),(77,7896026214897338695823),(79,5030592244735427105547358508138528),(80,9150566931048664883227),(81,139103656788031),(82,8043483061251782426657),(83,1139534962686836850),(84,981886983818403975),(85,11745468573),(86,7140032177226632345236223594078240),(87,12550848575),(88,13651694059682874056754),(89,6715407572583371096198),(93,1031447470171881505),(96,9150287690829002162204),(97,481939041164967978),(98,16980074671),(99,2028471242300489109506482273075206),(101,67707778701016043375304728),(108,309521584144417456451582492706),(109,121510397894811),(112,100953571006987251344818190),(113,1540279456911474758),(114,2329664114094884505091516547099688827202001722914122252317),(116,102816082641050),(117,1892414),(118,1753174),(122,950359589014364275),(125,118208037322776),(126,639039),(128,1135026965348532287),(131,414381199000584218),(135,289710916110973534532136140810),(138,136900942962833),(140,4243165518152533000218),(145,1017933926738837618),(146,12618563858742213533766),(147,4612167953620597448730),(149,1121521666105204940),(155,41210408765554164244613527664933158968),(156,3121214),(157,1425470),(158,8117553796212875042955),(159,120409141239965),(165,12617998490),(169,37783396492987538264776733),(171,3948013103325702045758),(172,9298194954321929101383),(173,1666451723256750181),(174,1013428677240225936),(178,139102986379445),(181,20605488388509700368837798718706532384),(182,68917073748280761432785010),(183,827014676003959742973000204302),(192,2089335797133432116889645822042122),(193,3506238),(195,174),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,14905419600110310195234),(200,92918531571846),(201,95117554827398),(202,99515601338502),(206,4612122917624391122976),(209,2072763),(210,74961665921321318558793817),(213,76473745668182069678473425),(214,9150593984536695742522),(215,788223404620783751),(216,103372308143979643743690822),(217,1117021365884239977),(218,37782879903081534077534237),(219,1925182),(220,74961001559265853015834656),(221,109412398879115155631464527),(222,55012618834602977764950150),(223,1139536065151049873),(232,9298167937122211668057),(233,827014676889565655717609332750),(234,833262149740863630),(235,34088619008050),(240,145657470238023674397888280710453490106374),(245,37783396502000237560561704),(246,1695806),(248,1116991675178483832),(249,9335174024059965218930),(252,75263233144804136408694817),(253,12416393279),(254,9335110971468977643692),(256,1053944578930204810),(258,1892538),(259,1139547610225058000),(263,579422134970316159343226077299),(264,4464575984983681261624),(265,12322906976431257542670),(269,120410953375858),(270,108203325485547936780312655),(272,1139547609688113266),(273,1135030266030686301),(274,109417084888092659004588074),(275,139104664068210),(276,134155586650226),(277,940939013525403961419945697309),(279,32342344752912630836101149),(280,134154512908402),(288,1026944424327389329),(295,1121523865061097589),(297,124258908258418),(299,139102986346610),(300,1116992769656299574),(302,76473745605120128143786153),(303,104576031414278396255363101),(304,9335174026259726737522),(305,8634062628074497925258),(306,517963990832963646),(307,139103322177693),(308,8117553798962392694959),(309,14698274955),(310,102816350888050),(311,842271545871089778),(312,871584747920597216432744775712),(313,22952984643),(314,15100256337),(315,136353871380600),(316,968353093983674401),(317,1139536065151565969),(318,136904298914000),(320,8633927499195157258346),(321,1139540460714762354),(323,981901281160478835),(324,9150593986729276547159),(331,14020088505352482938909),(332,139103926231197),(333,139104933027954),(336,1693419988130136120),(337,75264635318065312367788238),(338,623986463087249792682428973088),(341,16711876777),(345,499769),(346,12322888965331752706062),(347,3800421135786619052046),(348,1135043460908097651),(349,579425459663488706752232800306),(350,12550791307),(351,871585958027008451779867836448),(357,1693419987324829752),(360,16980074653),(361,569521335145023207765188395208),(362,4612167954171158978619),(363,309517956149306867213540851746),(365,1693419988130267224),(366,67707446794695515482570784),(367,10537255051),(369,128657558978707),(371,8412557568608946045081),(372,76473745623115283454853234),(373,1693419988130267192),(374,120410819158130),(379,11745337483),(382,124806650757288),(383,12765664863547799822362),(384,9187451444438664429682),(385,120410684416114),(389,37783396456961492038311998),(396,102814740168732),(397,37783396438947093260394558),(398,202317387923504),(399,9150292205975515480184),(400,1026919682631073959),(403,202317388120144),(407,1026944424796692625),(412,500916249595990120877827675837286534676546),(413,14794739153262386675778),(423,103371644007129452095668311),(424,616562149795901969203138265203),(426,12618090917005437362255),(427,1711436585126035516),(428,111829881547431942942285874),(429,2332724718724998253256490438705158),(431,1630361895557636173),(432,1139544861848600785),(433,4612167947022386987025),(434,12987052816778924843040),(435,202317388120112),(436,8486475169637500305608),(437,1711436585663037500),(439,1139547610225057999),(440,981886983818297482),(443,1022437526366429298),(444,1585320401323032608),(445,1585320401323098192),(447,1711436585662906428),(448,136901815558313),(449,136905641074802),(454,202317119488048),(457,123709555286161),(458,9187505493132019638479),(460,15436898419),(464,262473514573395310948597170186),(468,1053963273782313099),(469,32989308600346),(470,12685000872),(472,188030649040983),(477,1017933926604423282),(478,9298276030116244635762),(479,1504253408134668358),(481,235851083300934),(483,1139513522142937256),(485,4464634531777159290905),(491,16711639221),(494,1504246261309063238),(497,463919145969901630),(498,1855549573910167632),(500,436897547668668448),(501,1121521666642018508),(505,9298140911124588765262),(506,8486340029207381065789),(507,436899746759032864),(513,1139539363686424690),(515,1876175),(522,12765583798203610259485),(527,136904567431383),(528,4612167954170420625456),(529,1540284404713799705),(534,921139219441970303187357958226),(535,916177787583101432530488442964),(536,10335952958),(537,32342566113845914806902846),(538,76473598022165837844799603),(539,8486511163792654278743),(540,8043753311868605218931),(541,3383358),(542,102815746990234),(543,837765748294303802),(544,544999332492329016),(545,3539006),(546,3440702),(547,3407934),(551,3579078221850168524829),(553,139103322202320),(554,3473470),(556,3948017612972844769342),(558,12765561280206010277917),(559,55497419007054343473973257905663180870),(565,819754099772031030),(566,4612122911026113151005),(567,188022394642514),(568,188022394642502),(569,188022327492678),(570,1135044009322422387),(572,1103450635363663932),(573,1067456477458137232),(574,981902930294153331),(577,1026944424528289937),(581,122408203798455938494070850),(585,981897974974726225),(599,1139547610359202005),(604,1540297598853234713),(606,3383355),(608,106394622638973019944091680),(609,68312389450507019835555954),(610,436897547735777312),(611,1121520564580032626),(612,846820508149536170097108516951),(613,517948045967949879),(614,63475173115656505253150776),(616,837768498281513018),(617,6899902034917157068915),(630,1425471),(632,1135041810500395123),(639,134705007009907),(640,4243233078742872473638),(647,1135030815786868892),(654,1139527816330846322),(656,4612231017210124419128),(657,522480785270915134),(659,36573806509514314957979673),(662,12765583798204147130397),(663,1657381842778980369),(664,436899747296043070),(665,1491118),(666,12765628834750780792858),(667,12322888959833724805134),(669,1139547610090455154),(673,134152365400178),(674,9297807598024261525520),(675,9298276030114096889970),(676,1139547610761625714),(677,76472970819352134455795827),(678,37783211994015006775017520),(684,8338874179505261527154),(686,32989308665882),(688,15705358563),(690,1859759),(692,8338910223695174844530),(695,235851150450770),(696,136903225057464),(700,199027308986435),(705,206716307021912),(706,3579078220201102409754),(709,517946946456313882),(710,16711549097),(711,80820614930486),(712,114856586867426518167683150),(713,810742502202245148),(714,76170812682994327136747576),(718,1026944424931295389),(720,963870386151424146),(723,614087779583022854368356139064),(724,13282196222757367775272),(725,544992735422562360),(726,62265435778904875726471230),(727,113259362132049),(728,128108541313192),(729,102816485294234),(736,15906685155),(737,1612355193965133894),(739,68916815462319288170643570),(748,1139547610090717298),(749,136903694655602),(750,4612167956919132602416),(752,7505070978810781986970028349177906),(754,15369388146),(756,130307833036972),(765,120409073991837),(766,14020088509751536082989),(767,579423645831947342402778808346),(768,4560672554389757368184043565542592949011152930),(769,1393961290849588100590910893776247151607078946),(775,123159127916625),(777,4464548962835691454496),(787,297140974714950986839901093940),(794,7896134288640320413777),(795,1121530463204958380),(801,1523886),(802,139104932937909),(804,1396179110363332663),(816,12349464721),(817,981904030141407378),(823,1540284404713701401),(832,8412728729038447386839),(849,14351864145614343323654),(851,9298276025712023183453),(852,14315123789751604543522),(855,3481969),(856,14021182889408789708880),(857,3547451),(858,102266796662930),(860,3547409),(863,1053941280395296874),(866,1026919682631098536),(868,136355885326525),(869,927840490828922958),(875,8265123242997524987979),(878,11745312907),(883,4464548965584470523936),(885,67707889381477186628796509),(886,8633913997743332073614),(888,3449143),(889,8634062595088545005674),(890,3547447),(891,1008905284121591904),(893,3416379),(894,1053962719596781674),(896,14429921343),(897,114857251076358489888112700),(899,37783396411922196894187582),(900,11812544665),(901,1035908187906162790),(902,11342651537),(903,4464548965584940433470),(906,1116972981198831736),(907,1532061),(909,1053922586415644778),(913,130307833077937),(915,12147990681),(916,7600743172038122463310),(917,563008784273375294),(920,15101198425),(921,3514703),(922,3187027),(924,11611119761),(927,1925306),(931,129207382007947),(934,12349513885),(936,3514715),(938,851280396406726710),(944,47153494062834282639663137),(945,4612122917624927993888),(946,702645114417979425),(948,222109000089699),(952,35063091988392191936053318),(955,842269349062525062),(957,3383659),(958,3416427),(959,3481963),(962,810742502202146832),(964,12013617286),(967,1035926881885814886),(969,15100223569),(974,436899747295903776),(975,3449203),(977,544992185666748472),(982,963870386017124486),(984,1139547057247461528),(986,1121521666642018461),(987,111829918476942290041921591),(988,563008782662615088),(989,11585118278274758623261),(994,12617900177),(1001,12483764403),(1002,11745435801),(1010,13356005718149586182223),(1011,207),(1021,684627416971264024),(1026,7261716727097430492021553269260367),(1037,1026919683100868776),(1043,1531967),(1053,12617883793),(1058,15101264077),(1060,122408351372412926619615298),(1064,981864992377716826),(1065,76171477058551796005568664),(1066,1008905283852796000),(1070,74961665885259530552983584),(1076,1135006073687965820),(1078,8634112156672665083962),(1083,1026944424058880157),(1085,12550545547),(1086,14698127495),(1087,1657393389329195085),(1089,123315045737123898500644930),(1094,950361788171845811),(1106,8080376546100734115868),(1118,16711540905),(1125,15369699448),(1126,4612231007314318581822),(1167,856730678146176996341057290266),(1181,1504255607157899334),(1182,196819561537603),(1183,125359158403281),(1186,16711549081),(1188,103371644061172647422779471),(1191,8633733831765856927850),(1201,3481959),(1204,11745312913),(1205,1026940026280878283),(1209,8633783371911648034922),(1211,1135043461982617785),(1212,14020088512500382261301),(1223,13892968602),(1226,14698029195),(1228,9335079445721964552407),(1229,1116996073896181912),(1230,3514721),(1231,3481935),(1232,47153715432770366409023521),(1235,37782879880570134352855066),(1236,1134987379708313724),(1237,1008886590141939808),(1238,837749804301860922),(1239,1135009373028253852),(1240,8412728729038447321295),(1241,1139536065151566031),(1244,1139536065151606984),(1245,16980345005),(1250,1026944424327389391),(1252,7822338331537795268742),(1253,10537279627),(1255,1121530463070650568),(1256,16980418780),(1257,9335065931624279081170),(1258,3449175),(1259,3383639),(1262,136905574064281),(1263,819735405792378934),(1264,123709555335313),(1266,12617900205),(1267,16979976365),(1269,117659959230603),(1271,3416445),(1277,963869287847886934),(1278,14315123807345938333762),(1280,16980418748),(1287,1026944420635943057),(1288,102814740168794),(1292,14020088509751603503133),(1296,3416411),(1304,8486484121853924925523),(1307,927821796849270862),(1311,16711983288),(1312,1896078671618916402),(1313,20771215915288153484462606280588328994),(1317,8634062630277010899082),(1319,9298010295746184970396),(1329,3416435),(1330,13651153631026661179442),(1333,12322906976431257542726),(1338,1666466560019808306),(1339,139104060407925),(1342,62266321312731439733334087),(1351,12550815901),(1353,16711590045),(1355,139104597278907),(1356,1657384043480358991),(1360,1693419988130259000),(1363,1657393389530382384),(1364,3449191),(1366,1121531012490952889),(1370,1026944424662982860),(1374,1026944424931451080),(1377,8412526043962652614802),(1381,1121521666641600657),(1382,120409074057386),(1385,1117016417008984216),(1386,6863008549519725232191),(1387,6863008546769201127487),(1388,1482928),(1389,1121521666642116753),(1390,139103322112205),(1392,123709823754385),(1399,297137346941367964621597106216),(1403,102815948423322),(1404,927821797184815182),(1408,15101296841),(1414,8634067138824709456076),(1416,1630371791766306890),(1423,14698127502),(1426,15369650290),(1427,1121524962492252266),(1428,99517547561103),(1429,16980050077),(1432,9298140877039728304144),(1433,13873608934620693921833),(1435,8634085150470546735193),(1439,12322888965331752706122),(1446,130306826453197),(1447,3514711),(1448,15637872809),(1451,995415378779332754),(1453,1666466560019808338),(1458,1139544861848338604),(1461,102266326302778),(1463,13208332681419566997542),(1469,1008891537675518010),(1474,9150287705671201398812),(1475,1053955570891857998),(1477,9150566928848098377817),(1478,55919534564749182701256838),(1482,111829881506892948957519927),(1483,9298212975316300472413),(1487,1585320401323024416),(1488,96217066496016),(1489,13577366647034503503951),(1493,1657393389329047629),(1494,1139544861848600780),(1499,118761684885575),(1503,1121521663957368967),(1504,1540279456911450119),(1505,139103456174248),(1508,1117015867252736089),(1509,1135026963334570077),(1510,1026924630164873355),(1514,1139547057851531384),(1528,7896134288640320413774),(1532,53199082445646305766228104),(1537,139100570378413),(1540,16980025497),(1541,136901748301977),(1542,927841585306673206),(1546,1026944424528707788),(1548,1711436585058926652),(1549,74961702814823761507975312),(1550,12550774929),(1551,981883686357368922),(1552,9150512885652569923662),(1553,9150422813660022513722),(1555,9150548933144977547322),(1558,54408008319310178454085665),(1560,16711491729),(1561,9298275991627162722397),(1562,9298086840441269624910),(1566,76170370100764090078830625),(1579,14429536280),(1593,12322888959833657188366),(1595,8486484144393913065499),(1597,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48a041c3110ded 0x1da05cc4c301aa 0x90c1d640778c46 0x2f61618ad90652) (w 0x6c44583e91121 0x3260a284d2817f 0x10fa067c6a71215 0x51c4d640d181de)) (q (w 0xa4c4d740d58286 0x4e460c40df8652 0x6844138ad481cf 0x2452085c19f0336) (w 0x7b446a410d836e 0x179412581d68223 0x22345924113912a 0x7b208dc1a10bca))) (q (q (w 0x6840cf811d95aa 0x14a08fc0650336 0x4ec26f8b9f12d2 0x1d64090811f11aa) (w 0x12f417883170aba 0x46c50089d104aa 0xf1c56a88ad112a 0x66c0d0819f00ca)) (q (w 0x68438b8c2c80a7 0x272208fc19f0336 0xd0407980ef10f6 0x232a091c347068a) (w 0x47c3ce847f0932 0x21a42728123101a 0x6840cf819b00a6 0x1d645cf8110823f)))) (q (q (q (w 0x3dc0d241118876 0x1842048c0b06f6 0x44408f87ed0176 0x14c434853909ca) (w 0x1d640d0819f0336 0x1ac408640bb8876 0x66c02988690a82 0x39a086c1a1033e)) (q (w 0x1e3c48a87a30566 0x14c446a85f10bda 0x14c434891d021a 0x1e340d0819f0336) (w 0x4fa086c43b0f7a 0x684616811f860e 0x28fa091c19f0336 0x180418e412d8592))) (q (q (w 0x168c1958883046a 0x20bc1f283070b4a 0x43427c853d0a7e 0x159c091812d123a) (w 0x19444a88c310ae 0x67c0cd805310d2 0x23dc21d878d0342 0x47c417410d8176)) (q (w 0x23dc086811109f2 0x66c02988690176 0x2ee41381a1033e 0x43651f82a70c91) (w 0x1940cf80bb0239 0x290a088c19b0342 0xc2c4bc85a30bfa 0x215c2b3891d0572))))) (q (q (q (q (w 0x17740e587bd1186 0x44446a8a9915aa 0x46c45684bd0f1a 0x21a42e780650176) (w 0x6840cf819b00a6 0x225422186f5021a 0x6840cf8ad5115a 0x19405d811b0336)) (q (w 0x67c56a81d6821b 0x46c12a819b0342 0x2ec4568065112a 0x148208eca3f054e) (w 0x230c42b85670c06 0x67c56a8869112a 0xae448e819b0342 0x2ec08d8053023a))) (q (q (w 0x47e08888d500ca 0xaa432b82d71531 0x233444a88c310ae 0x6840cf8ad510d2) (w 0x1e343d58b330336 0x14c15c88ad097a 0xfec03280bb0236 0x47c24a811111aa)) (q (w 0x2442088c11d123a 0x1eac0888aa10bd6 0x47448e82b9097a 0x22b408d810d122a) (w 0x14e02980650176 0x2ee032810b0275 0x10ec1f2410d8be6 0x10641ff855308fe)))) (q (q (q (w 0x42c1a283410fda 0x240c20f891d00ca 0x44620388d500a6 0x272404280570379) (w 0xb3407880f9022e 0x166408886610486 0x1941a383450682 0x240c20f891d0176)) (q (w 0x67c086878f00a6 0x11c202bc1a10336 0x11144ea855308fe 0x14dc1f7808586a6) (w 0x67c4fd810d0f1e 0x267c46a819b0342 0x14c481810b08aa 0x3c6203805700ca))) (q (q (w 0x42c33082a70225 0x2c9207cc0bb00ca 0x10640b9855101b6 0x240c1a2834101f2) (w 0x1f402b840700a6 0x106404240f181e2 0x240c08583450682 0x101c46a806500a6)) (q (w 0x4343c7805713f6 0x14e0d0819b033e 0xd54456814911ed 0x22544b481210b16) (w 0x11144ea89fb11aa 0x194085840700ae 0x66c0cf810d0f1e 0x1f1417880f10342)))))) (q (q (q (q (q (w 0x6fc029c0bb00a6 0x2161e1818280af 0x290205dc1d11269 0x26b42ab844504aa) (w 0x2992078c71b0e16 0x14c5e640f984aa 0x43614380028217 0xd22088c0530905)) (q (w 0x14c4b5411380a6 0x47602989b28237 0x271208fc0531371 0x14c55a412380a6) (w 0x3e029800e825b 0x4aa004c0530011 0x14c49f412b80a6 0x4ee02981aa8273))) (q (q (w 0xe5209fc053040d 0x14c40d415180a6 0x57e0298ac282ab 0x26c20b1c0530481) (w 0x14c5df416780a6 0x66602987b482fb 0x1b120cdc053141d 0x14c2a5419f80a6)) (q (w 0x6ae02989988343 0x16720dec0531579 0x14c2e341bf80a6 0x70e029827a8383) (w 0x30520e2c05305a5 0x14c19041c980a6 0x7460298434839f 0x2b2a0edc05306dd)))) (q (q (q (w 0x14c17341df80a6 0x7b6029887683c7 0x1ea0fac05315b5 0x14c197407b80a6) (w 0x81e02983ea83ff 0x1420b6c05302d9 0x14c02d405180a6 0x1ae029806a80b7)) (q (w 0x12a02cc05300b1 0x14c340404b80a6 0x82617186d680a7 0x26404780e11356) (w 0x60c399807d012a 0x2344454802b120e 0x150c23c8854841b 0x1f4c37682f10c92))) (q (q (w 0x224456c832d0656 0xac22286f100ca 0x243210bc9071152 0xd8c32486b5014e) (w 0x17d42b288d101a6 0x22a401580651122 0x8ec37887eb0dee 0x111411a823f0486)) (q (w 0x241c454802b042e 0x88c2fa85fe814f 0x314099814911e6 0x3160908065015e) (w 0x314053809d0419 0x2744c7820c813b 0x1ccc10480e0814f 0x26ac05380af0306))))) (q (q (q (q (w 0x1f404a8099011e 0x263c4688065120e 0x27604e8173013a 0xcb4194823f0105) (w 0x20e04e82a71806 0xca411a82f1003d 0x22a200fc2a7065a 0x183a053c02b015e)) (q (w 0x8d412187b90bea 0x20c48680a7065a 0x194483809d054e 0x11fc26f82208107) (w 0x29e2f9886e813b 0x15e2062c5f510dd 0x16041ee85f90bde 0x1154554899f0efe))) (q (q (w 0xcdc1998331088a 0x31445c80e190de 0x82645088c50056 0x31445c80e11189) (w 0x38414a80ae81c3 0x38643785f30412 0x176070805d1111 0x82607081051111)) (q (w 0xcc410480851175 0x826450802b066a 0x1f458f405d80ba 0xf742fc8578841b) (w 0x182c3d0899f0efe 0xcdc19983310ee2 0x43a10bc05d066a 0x15e42df8611038e)))) (q (q (q (w 0x1dfc5318587127a 0xcc43a0873d12c6 0x446083370666 0x9cc463805d066a) (w 0x41446285ef042e 0x384444886f014e 0x31445c8209059e 0x1762958b0c8003)) (q (w 0x22045c23d0115 0x262f5805104ba 0x14607f8103063d 0x14ca053c215033d) (w 0x4b2062c065117a 0x139c24940e195c2 0x13b2087c79d098a 0x6842a741c78126))) (q (q (w 0x82611f8ad48343 0x194194832d0622 0x1c0427682179806 0xd0c1344239838e) (w 0x2d442d8423d89e2 0x1c0433684a70cd6 0x14bc3f142418be6 0xac07e82350486)) (q (w 0xbac3d986af065a 0x22d43128599055e 0x22bc4008065110e 0x13fc11e42478056) (w 0x1c042f982470482 0x3dc0158239116e 0x1c0419484ed038e 0x1c0410b8100838f))))))) (q (q (q (q (q (q (w 0x2bc0e380650c86 0x68c39f41c780ca 0x190c11d82088473 0x17cc051420980ca) (w 0x16344f38ad4847b 0x68c10480650c86 0x300c0fd82cc8483 0x8f20cbc065032e)) (q (w 0x200461382af0422 0x22d40cb8ad50e12 0x190c03c82090482 0xac0e381a3110e) (w 0x68c102419780ca 0x200415782110146 0x309c03c88b5110e 0xac0e381a300ca))) (q (q (w 0x190c0fd8216847b 0x7ec322823c83f7 0x65e0d18239032e 0xd34588839b06b5) (w 0x11fc23784710c0e 0x1dec45480450a9e 0x13f427c86b913ae 0x15343cc878d09be)) (q (w 0x210c2e78aa70842 0x1e40cb88b71156 0x3f41ff8065038e 0x20845b581750056) (w 0x90c10487e30e9a 0xca419682f1046a 0x11601588010c86 0x1e432181371169)))) (q (q (q (w 0x1141538065038e 0x9411941378056 0xb8c21f8ad701aa 0x82456a832b042a) (w 0xf6409b82c3058e 0x404015864301fa 0x17bc022819700ca 0x3cc06a40458c86)) (q (w 0x40402280d1026f 0x65c032802b0c86 0x812022c065015e 0xac21f40af904e) (w 0x3464138643000e 0x28644bb8aad1151 0x1ad4114862301be 0x133c239873d13de))) (q (q (w 0x22c42e7841b05da 0x3f44578353116e 0x26458f8821000e 0x1e401580d10c86) (w 0x40405785610172 0x15640328045104e 0x1c02280af0ac2 0x10fa022c82700ca)) (q (w 0x3f41ec802b05c6 0x11406a88270c86 0xac41380650202 0x2be6138210808b) (w 0x209c32185ef0089 0xa9c05788b4808b 0x7ec10b870100f2 0x190c2f980a30056))))) (q (q (q (q (w 0xae0228065104e 0xac16182c715a9 0x190c02289e7042e 0xb2a015c065104e) (w 0x2dbc42d40458b32 0x23a2051c17f030a 0xac0c140af886e 0x356015844281a3)) (q (w 0x6da07ec02b0989 0xac07541018056 0x60e015843a81d7 0x4620c2c02b0f39) (w 0xac21841198056 0x6de56e81c8832f 0xe0c0b181230831 0x27742a988450ae2))) (q (q (w 0xa72091c4b50592 0xac14f41638056 0x7260158520838f 0x75a0fdc02b0ec5) (w 0xac22041d78056 0x8260158530840b 0x111a108c02b0889 0xac22a42178056)) (q (w 0x8f601584588473 0xce2120c0010915 0x419d42478002 0x1c600080708493) (w 0x1a8a128c00113f9 0x4313425b8002 0x36600080d884bb 0x1402134c02b0e55)))) (q (q (q (w 0xac29142738056 0x9fe01583f684f7 0xd8a142c0011091 0xac37342878056) (w 0xa3e01587b8851b 0x5aa148c02b0b09 0x16520b5c0010056 0xac3d142958056)) (q (w 0x39600080e4853b 0x16aa14fc02b0635 0xac2d642b18056 0xb0e01583e88573) (w 0x1c3a083c02b020d 0xac1f142cb8056 0x30e01580c285a7 0x1a216bc02b0865))) (q (q (w 0xac15240698056 0xade01582b6854b 0x6e216cc02b10b9 0xac1e541b98056) (w 0xaee01582ba85cf 0x302175c02b0e0d 0xac23640c18056 0xbce01585dc85db)) (q (w 0x55a0c0c0010301 0xac30941578056 0x21e015808685f3 0x54a04fc02b013d) (w 0xac07841538056 0x216015808481e3 0x992183c02b0995 0xac16e42658056)))))) (q (q (q (q (q (w 0x676015819c85bb 0x39a031c02b00c5 0xac26640e78056 0x600080188617) (w 0x43a00cc02b017d 0x8ec0c3402b8056 0x43e0498186817f 0x75a11dc777030d)) (q (w 0x11fc23b820500ee 0xc36032875480ef 0x266a086c10d16ad 0x19435a431b80ca) (w 0xc8603287ac863f 0xca192c06510a5 0x2a9c49a400b8016 0xcbe12181868067))) (q (q (w 0x1de204cc099030d 0x7342e885a900e2 0x21a20e6c38d063a 0xcb419482190556) (w 0xa4c336431d8592 0xc761648329063a 0x59e2a781670aa5 0x75c06886090add)) (q (w 0x342198c2af05ce 0x5ec4074333969e 0xabc40143358fde 0x96c354433791ba) (w 0x2e1411182b884b7 0x82451b43398a72 0xdec2d789cb0206 0x1394428433b81fe)))) (q (q (q (w 0x2cc44e581031352 0x1443fa433d81fe 0xce419e833b0932 0x60c3ac817702f6) (w 0x2e402f818c8673 0x2c7c43e871709ba 0x3fc10d8065026a 0x1d9408188a48677)) (q (w 0x5dc19c80ff0676 0x40c07f88a48673 0xc7c2a18186867f 0xc6c311830901fe) (w 0xcfc001825705ce 0x5dc3b28b85106e 0x95e19c80650036 0x594118833b0219))) (q (q (w 0x1ec418f851d044e 0x3fc59582d1062e 0x1ec2086c33904ae 0x8c113cb2b02ca) (w 0x151424c82e68463 0x189417342578fea 0x272c02889a90932 0x3fc11882570206)) (q (w 0x4340bd80650036 0x8c6047818680a3 0x8c54b86491041 0x81441c86f50c46) (w 0x20dc15781c901aa 0x5dc0868051170a 0x1463f380650036 0x61a086c49f0601))))) (q (q (q (q (w 0xacc0eb41c98cc2 0x30b2102c2550b16 0x30c44108c1d07ae 0x1344099843c84af) (w 0x95c5498739033e 0x95e0288c3102ee 0x41c20d820504a5 0x61a083c0650036)) (q (w 0xcf418b82b38f8a 0x48409a8851020e 0x272c0aa82fd032e 0x5ec54980ff0e72) (w 0x14412b8c310206 0x9141188040820f 0x2f42c9883b043e 0x5dc0288c310206))) (q (q (w 0xb7c13c4041820e 0x2f65d0818680a3 0x1043b280ff00a2 0x32c3b2404182f6) (w 0x10602080fb0a72 0x20a014c0291011 0x104028c1870bde 0x70c0d580e08197)) (q (w 0x1f8c0ba882081f7 0x6ae157829c820f 0x70e3fb81751071 0x5d641b81750fe9) (w 0x1afc1968235050d 0x172c3d882cd10d2 0x28dc0ca81910022 0xf14081818d0312)))) (q (q (q (w 0x128c09681ed079e 0x1ac07f80650942 0x11f20f6c0ab05ee 0x154c01f81bf0a12) (w 0xfe03581ed0a9e 0xd440ba81530181 0x41c0b680230386 0xa40c38093007e)) (q (w 0x153c26f85530082 0x1ae0c385f50196 0xc052800d0181 0x6dc2a881c300a6) (w 0x128c0ba8093020e 0xa4032801b007e 0x61c03585f50082 0x81403b400d8196))) (q (q (w 0x24c08381730242 0xfc2518175055e 0x19400d80410052 0x14e065806b030e) (w 0x1de23f8a7705cd 0x14c03b822d0649 0x5d40068139079e 0xfc03584a3025a)) (q (w 0x10401480650036 0x360c380930196 0x3ec52782151719 0x1f14121808f0222) (w 0x24c00681030cc2 0x3603280cb030e 0x27841c985f30389 0x90c19284a303ea)))))))) (q (q (q (q (q (q (q (w 0x3842a740418222 0x1ae060883880a7 0x296187831310d1 0x61a060c115030d) (w 0x1f540c340838106 0x386142818e8197 0x41e0c6818b0a8d 0x32088c0bf0655)) (q (w 0x16c2a7400d81ee 0x134c0c3405b8a12 0x89c0ca8106822b 0xabc18380b90006) (w 0x6344d689df0e2a 0x5c41218232820f 0x30c40cb8187039e 0x315c3f381071526))) (q (q (w 0x272c0c4810501ee 0x41639c810301fe 0x63c29f820b06ad 0x364038832706ce) (w 0xc9a038c62f10fe 0x1c420282cb0cea 0x1eac15682a905b6 0x60c15889ef0f1a)) (q (w 0x1bca038c487042e 0x3bc4b940d990fa 0x844a7410781e6 0x5a426f82088043) (w 0x4bc02388d9019a 0x41c0068539166e 0x860108172819b 0x1afc1bd8283172d)))) (q (q (q (w 0x91419183ef0e46 0x7405a80b703b2 0x84098871b0112 0x23ec13280d1133a) (w 0x2cdc01880cd01b2 0x4e60838539001a 0x24405b801d0211 0xdec10483ef11b2)) (q (w 0x36409c8b2b172e 0x267429c8b37019a 0x34032810701a2 0xfbc1f688d88123) (w 0x2cac5cb837b0412 0xd2c4ce8539166e 0xc40688b4f0cde 0x1d406c83b5001a))) (q (q (w 0x244036871b0112 0x2044c1071022 0x2e5c126857d0412 0x89c45882b1125e) (w 0x58c0b08133125a 0xa9c0108b2703ae 0x36447d841d0112 0x14e459b891310be)) (q (w 0x35437a821713de 0x3445a784230cde 0x19444c800d0062 0x24403981071022) (w 0x92c198830a8003 0xa9c59381d7125a 0x2e5a010c0651132 0x2cac10484df09ae))))) (q (q (q (q (w 0x11c46c83b30042 0x1d40398001025e 0x108c20d809100da 0x204459b80d1169e) (w 0x340188539020e 0x17c1d8813c8003 0x2e5c58f887d0e36 0xc4204837b09be)) (q (w 0x34068899d169e 0x5ec40880ef1656 0xdfa010c0010fe2 0xa0417881dd049e) (w 0x14f449689450652 0x24bc010847f090e 0x5ec40880311656 0x1fc4006821713de))) (q (q (w 0x18c407040218002 0x279c23d868c808f 0xdec26f8047125e 0x188c20485a30b4a) (w 0xa8415882030626 0xb0449686bf090e 0x8415382c9058a 0x60c408899d0f56)) (q (w 0x43f8817b01a2 0x34018891310be 0x863f388d88003 0x1bf447d84e70412) (w 0x5e43f881771022 0x1c6a023c0011066 0x304496405f81de 0x1fc44088047090e)))) (q (q (q (w 0x4419817902ee 0x9fc000c00d0062 0x1c6a023c8fb09ce 0x1b607980ef10f6) (w 0x244c02183fb0741 0x14b4148844b00be 0xdd40688751082a 0x4a40798001008e)) (q (w 0x1bf447d806d1162 0x139c0c281071066 0x1bf447d81071066 0xff401040438002) (w 0x10c3f8800101fa 0xaac14986be8043 0xca410c83290cda 0x23aa021c2c9128a))) (q (q (w 0x10c496848701ee 0x61a010c02108fe 0xb0c46c40438dba 0x1b604980b880bf) (w 0xe3c0e3857f1275 0x51c20d84db0c22 0x3fc38d40738752 0x22c412a80730206)) (q (w 0x298c06887330126 0x137c06a86f5042e 0x1b41fd800104fe 0x17d42b2892311b2) (w 0x2cdc03288990be6 0xb0a036c0210a72 0x1f9c46c806d0002 0x42fa805e80db)))))) (q (q (q (q (q (w 0xe044f286be80bf 0x20cc49783170c8a 0x23641fd8047033a 0x126449688fb0002) (w 0x1b402f80211022 0x4c400540218bea 0x840c3400b8216 0x5400b82728043)) (q (w 0x13402780c2802b 0x11e0558186802f 0x2ba026c1ef030d 0x994264404f86a6) (w 0x241a02fc21113aa 0x98419540218042 0xbc4037406d862a 0x7dc0a680e880df))) (q (q (w 0x101407e40738e2a 0x3445a7894880eb 0x2460d682dc8113 0x5aa049c35b0109) (w 0x166403840af890e 0x24b41fd82d680e3 0x2de46e88ff124e 0x2262061c23d11b9)) (q (w 0x222c443881f036a 0x2e7c1b288dc819b 0x3862c1891a81b3 0xde2074cbb714d5) (w 0x2a62083c3f109ea 0x114a085c56b0ada 0x4be28381d106c2 0x1e342478495048d)))) (q (q (q (w 0x79c2eb85ba8263 0x4f60d9838c8273 0xa320a3c2410ed1 0x4c60c182c30262) (w 0x1afc60f81570d95 0x5861fd88a2829b 0xda44e7841b16b5 0x2eb45a6868482d3)) (q (w 0x183430886230836 0x153c1c981bc82d7 0x2364115882482db 0x5d639488dc82e3) (w 0x1834480862511fd 0x288437d817082f3 0x5442a8417193de 0x6f20a8c167037a))) (q (q (w 0x5b60b681f50962 0x5ee2a88b010831 0x1e3a000c001120d 0x1c9c055818b8faa) (w 0x63e3ea86ca831b 0xc203ac49500e9 0x972038c00d00e2 0x5d4022419585ea)) (q (w 0x11646b88dd066e 0x22bc45383551145 0x22d20dac333035b 0x6ae45788010356) (w 0x5c6467817111bd 0x9fa0dfc28b0599 0x9540e341c389be 0x176406e831e838b))))) (q (q (q (q (w 0x3bc38a40dd8a76 0x6e607b81b8838f 0x2e7c1a9810b08bd 0x73e242848107f6) (w 0x26543a3860f0385 0x74624382c28387 0x21420ebcc2305b9 0x3fc1fe89a9033a)) (q (w 0x7661f98bcb067a 0x71e5e48487038d 0x3641f981d1019d 0x9545ca8178819f) (w 0x149c07b87fa82f3 0x9dc081870b146e 0x7763f3818704d6 0x83c0f3c1210409))) (q (q (w 0x77404885f704d6 0x7763f3810105c6 0x1220ebc0f703ad 0x166427184e100ea) (w 0x234c46788dd0aae 0x1261088aa911ae 0x1c2c38a852718ad 0x1b7203ac10301fe)) (q (w 0x6e4024807503ce 0x8423481d7030e 0x121c04485e08093 0x3b404880b704aa) (w 0x8443cf81dd0092 0x61a024c1010fce 0x5c063407584d6 0x6141db8205080a)))) (q (q (q (w 0xa8c23f812b01fa 0x183430886230836 0x9540e285570352 0x228c46b88d3108e) (w 0x8443cf80d50dea 0x165c134842c802f 0x194415186690836 0x9ec074842e8113)) (q (w 0x1cd43d280890c46 0x5a41b682510492 0x2e7c23f845106be 0x22ac43682dd02c2) (w 0x1e7c068899d0e66 0x11a410b877d0422 0x155c53a82a28113 0x9ac078870b0836))) (q (q (w 0x532048c10301fe 0x19144f384390696 0xbdc0ec40c7895e 0xaac04880c71796) (w 0xb0c1fd8b9f08fe 0x8443cf80d1133a 0x22412a81870206 0x4040108049002e)) (q (w 0x1bc10740178fce 0x9ac4f38b6505c6 0x18b40f4825a80df 0x1bc46f82250272) (w 0x183430886230856 0x69c0d485e1030e 0x211c12a81c50aae 0x1bd445188d711a6))))))) (q (q (q (q (q (q (w 0x1df4108879f01aa 0x24a044c0ed042e 0x12141df839b002a 0xd4c59f82b5173e) (w 0x1ccc45588af05ba 0x2aa405180d1133a 0x14dc0e640158422 0xcb40b9823500fa)) (q (w 0x192410282a70242 0x42c5cf8451090a 0x267439982c307f6 0x1e3406a86f501a2) (w 0x3b404480150306 0x840248651002e 0x40404181010fce 0xb14113401581d6))) (q (q (w 0x30240c740179656 0x246604818a8093 0x15245e181f30b19 0x1302049c0dd0b82) (w 0xddc07b8b0d09be 0x2372063c0b90436 0x2be46b88d3015e 0xb640f880cb1791)) (q (w 0x4c33980af03a2 0x3b406c84df1376 0x31c07580d1133a 0x2be03280d1133a) (w 0xc7c057806d05d1 0x40400987e705c6 0x1c3461040af802a 0x2094227802b0c1e)))) (q (q (q (w 0x228c46786cb002e 0x8bc5c2402b9376 0x3dc3d88b8b04e2 0x84001802b0586) (w 0x3a6068899d0026 0x70400b83fb013d 0x36426f89bb0056 0x3444ce80e901da)) (q (w 0x1b431b40178026 0x37414d80930b12 0x1f9c05780168057 0x20c00a81010056) (w 0xa5c41240178202 0x183a036c8df186a 0x3b451b82f9132a 0x2e1c036833b10fa))) (q (q (w 0xb8c45188dd11be 0x267406340938fce 0x2bbc092409f81a2 0xbcc08381350396) (w 0x120405d8c331746 0x26745a780fd05f2 0x137c0c1878d01a2 0x27c07680d907f6)) (q (w 0x60c4ce87bd0126 0x1f9c010806501a2 0x24e00a8101002e 0x1b458f887d15f1) (w 0x1ef445188df170e 0xddc02e406d8306 0x43419d80b90436 0x8b40c3405d80ca))))) (q (q (q (q (w 0x2c7c43e8109128a 0x11fc2ed409f80ca 0xb241fd89af01fa 0x2bc1fd82a4815f) (w 0x174171806d013e 0x5c00a87e70126 0x414307405d8202 0x237c4678171033a)) (q (w 0x2b2049c2171146 0x2e7c111810501ee 0x3b404980d1133a 0x2b6068899d019e) (w 0x121424084010329 0x674381859101da 0x233c1f9809303f6 0x60c3de88a311be))) (q (q (w 0x2c08181d88127 0x9fc23f82ab01ee 0x2a4c082860f01fa 0x26745e58b9e8017) (w 0xbcc05240af81a2 0x8d416483291862 0xbcc18e40a5928a 0x29430780fd08fe)) (q (w 0xafa052c945046a 0x2c07680a507f6 0x3444ce8093015e 0x2e05686510042) (w 0x2a049c23f030d 0x40400a87e700ba 0x2e0808083002e 0x9fa00ac1711145)))) (q (q (q (w 0x2200bc2c3013a 0x4c40fe889d02fa 0x3fc44b839913be 0x1942da88930bd6) (w 0x9fc26f89bb0ce6 0x3b40e780268013 0x1ccc4ce878d0012 0x6406881830386)) (q (w 0x224460685b51116 0x12fc032800b0fce 0x59401e832a8013 0x113c40f8b2b062e) (w 0x2426f888f1376 0x2244606888704fe 0x26032800b0fce 0x207c43e858f13bd))) (q (q (w 0x224400c82ed0386 0x223a013c0651116 0x9e44f8027033a 0x1944488c0d0012) (w 0x2272004c7e70016 0x19cc44980170262 0x9c03288971122 0x224460680090bd6)) (q (w 0x19400587e71116 0x96400c40098b6a 0x31423540179122 0x137c4dd80170c8a) (w 0x1944488c0d04fe 0x5e3f3800b0012 0xcac18682c704b1 0xbcc00c8235065a)))))) (q (q (q (q (q (w 0x33403288911116 0x1f9c00480211122 0x1940058017113e 0x1f6c11587e88013) (w 0x279c048400b8fee 0x7c200cc187002f 0x1f5402486bf043a 0x3b40c3801713ce)) (q (w 0x8445548c0901ee 0x11f408f40278fce 0x6da01ec1b7025e 0x14d4491405d8342) (w 0xf601e805c813b 0x137c031823d1065 0x11fc613854f04ce 0x114402842708de))) (q (q (w 0x4bc013803d01da 0x60c3d580d1169e 0x9e3f382111552 0x17dc00b83530091) (w 0x274c25d841b01c6 0x2c044dd80ed08fe 0x158428380b90a9e 0x100c03280d1169e)) (q (w 0x1f40f280b2807b 0x2f5410983ab047e 0x237447f80a1125a 0xfbc0d583cf00ee) (w 0x40c178847f025a 0xc6c2a785510052 0x14e400180f70bee 0x4c03280d10e66)))) (q (q (q (w 0x1f9c013803d0532 0x18e1ff82d680bb 0x12435f8785183e 0x61c4f387d5002e) (w 0x6aa02bc057002f 0x12e44084077984e 0x20422e40a1925a 0x202c3fc88070fb2)) (q (w 0x23fc04087f4814b 0x29425c84731236 0x272040c3530142 0xb4a04ec8f918ee) (w 0x274040839308fe 0x44c1b68b0109be 0x2b4c02280a300ee 0x174076805780ae))) (q (q (w 0x100c0098299007a 0x1eac55487e7004e 0x8443998b4f0ea2 0x2408080d10306) (w 0x153c1a8807a80bb 0x1ee13e84a301f6 0xde25a80370a9d 0x5aa040c1210231)) (q (w 0x11fc02f409d84aa 0xe1409d40a58a9e 0x29428b811f0bd2 0xaec311818713ce) (w 0x2d3c07681ad04aa 0x76c03d802b025e 0x29608080d1027e 0x1f6202ec00900ba))))) (q (q (q (q (w 0xd4c2cc852f0972 0x2be31287b6815b 0xac2059c0f70081 0x1664157838d0f26) (w 0x23fa05dc1830f1a 0xe645a89350072 0x249c51880f91251 0x87438a40c7915e)) (q (w 0x3cc51b871b0e16 0x844554818704d6 0xffc13440cd81de 0x1c6c38a859901b3) (w 0x3cc00889a9146e 0x376077818704d6 0x9ac07986530b4d 0xffc0c3801f04d2))) (q (q (w 0xfd43f785cf06d6 0x249c46b89231252 0x3bc0ff805901ba 0x1f9c0c187bd0f1a) (w 0x28dc06c871a81c7 0x40c2cc80111352 0x61c13580b304ee 0x1fd2008c7e701fe)) (q (w 0x2b60568935050e 0x1641928235065e 0x3b402283530142 0x1e340688b4f0022) (w 0x38c3f381830f56 0x21c02d83f48023 0xc7c1d8830a80b3 0x2e417180ed18f6)))) (q (q (q (w 0x24a440782af00b2 0x38c00889271246 0x1f9c0688b4f0ac2 0x15405a401180ca) (w 0x90c0778117029e 0x19844b4808f0336 0x24bc05788fa80ab 0x22d202cc8b1125a)) (q (w 0x2242ab821d02f2 0x170a02cc0ed00b2 0xffc1a983e5028e 0x6cc3f888d91756) (w 0x1e34489892d125e 0x228c06c87e2810f 0xffc0ab40af916e 0x1fdc46f81591202))) (q (q (w 0xfbc398829c816b 0x2d42e78269003e 0x60c3de878d0b32 0x23fc03187f4803f) (w 0x154043801f11ba 0x3b41088aa90306 0x2aa402c818701ee 0x3dc00882110f3e)) (q (w 0x6340c3401f8fce 0x248c494822b1062 0x1d4400f88af11f2 0x1ef406a86b301a2) (w 0x57200fc0110306 0xe4157829508fe 0x2cc01f850f00d6 0x3443a885390052))))))))) (q (q (q (q (q (q (q (w 0x60c3de80d50d66 0x3b402c80c68073 0x1e7c55481870072 0x7c00887e70422) (w 0x4f405d80328073 0x1e3401f8325046a 0x14e400f80290306 0xc2a883ef00a6)) (q (w 0x61c3f380110072 0x169411b81ea8067 0xf9417387e5051e 0x235c49189290fde) (w 0xfbc019892711f2 0x153c029855108fe 0x60c29c80290006 0x443f382170efa))) (q (q (w 0x6fa014c039003e 0x19843e2808f0dda 0x1f4c2a1403380ca 0x8d4195832d0d92) (w 0x1e34019817b015a 0xd4c0508ad30072 0x60c3d587e7008a 0x2d3c01480ed003e)) (q (w 0x782019c18701a2 0x13ac2de8bc1069a 0xe5c2e784b908de 0x24a44078c7b05aa) (w 0x243c49388f91246 0x1dc02280a30066 0x4400f802901da 0x1eac0688b4f0fce)))) (q (q (q (w 0x1df41088aa90306 0x24008c101042e 0x23c1b8401f80ba 0xd442a7402983be) (w 0x19c2019c4a304fa 0xe625a82c901be 0xe25180030a9d 0xfe0b384b102a1)) (q (w 0x2362022c06500b5 0x46c01740538112 0xbe2a785510956 0x6f42828475040d) (w 0x5b401f8033005e 0x36c04d8172805f 0x8a406f86650a9e 0x17dc171831f0ab2))) (q (q (w 0x1562b080650172 0xdc01f8045005e 0x27aa017c10102da 0x61c03280290082) (w 0x30c428785b10072 0xf72014c02f03be 0xe5c3f2857b07fe 0x228c45880af0fc6)) (q (w 0x53201cc8b7114e 0x2a4c0cc80ab07de 0x1eec47d403f917a 0x392020c92f1066) (w 0x160441485cf0b36 0x155c1ac80b50272 0x69c1a9803f0082 0x56c029818702fe))))) (q (q (q (q (w 0xcc12a81c501da 0x1ef406a86b30dea 0x8443cf8aa90306 0xbc3f380290072) (w 0x34439982170efa 0x29f401f40338202 0xfe54988bd0156 0x1fc101818102c5)) (q (w 0x1fc402086bf056e 0x2a419040419226 0x1f4639404582e6 0xa9c020800b008a) (w 0x542d88097135e 0x61c45e803f0a1e 0xe4019800301da 0x1d443998029006e))) (q (q (w 0x35435986f501a2 0x85c3be81830f7a 0xe3f3802f0202 0x2a4c05588bd0f1d) (w 0x24a41158831030e 0xc45788f91246 0x1acc0688751005e 0x4040c187bd01aa)) (q (w 0x2402e801f0007 0x5604a81868017 0x61a00fc15f030d 0x2e340c340298dda) (w 0xce0d78186805f 0x61a01bc1d5030d 0x263c0c340399652 0x1060468186807f)))) (q (q (q (w 0x61a022c2bd030d 0x22c0c340598192 0x176039818680b7 0x61a024c049030d) (w 0x2440c3406380de 0xc6006803080d7 0x89a00cc0190669 0xee01d806f8a22)) (q (w 0x3bc039c0f30e15 0x1bc418407f932a 0xa7a037c80f02ee 0x26ac51b8715038e) (w 0x3407780f31352 0x26a2043c9950062 0x226077885105d6 0x314365804903f1))) (q (q (w 0x5cc09b88008093 0xad41a9807d0cde 0x272045c8a91146 0x1bc03b80230aae) (w 0x8443cf800d019a 0x22c45740238062 0xdc07982cc80df 0xcbc11881c9005e)) (q (w 0x1664035402f80ca 0x32c0f881a507ca 0x4c017803b0c1e 0x19c10081830046) (w 0x1f9c0418021001a 0x8e00480750202 0xa4166808700fd 0xcbc11881c915b2)))))) (q (q (q (q (q (w 0x1d9201bc0650fce 0x1ccc06e8537041a 0xcd201dc03101a2 0xdc307803b00e6) (w 0x20c01182e300da 0x2403a81010fce 0x1d9407987608047 0x954058878e806f)) (q (w 0x1914015806700c6 0x1f9c108879f018a 0x854012805a8077 0x50c09a8a4f1342) (w 0x3040cb82b30392 0x27c01b406380ea 0x1bc01d806305c6 0x84406889d50e66))) (q (q (w 0xc400680750046 0x243f380830042 0x67c01740238202 0x8c40e483110052) (w 0x14a01dc0670566 0x14e1088aa9043a 0x4c00b82270ec9 0xb2c26f801900a6)) (q (w 0x3405b803b0c1e 0x1f9c04180210062 0x5e08080090046 0x5cc09082050369) (w 0x1241fd81d300fa 0x3403380170056 0x8c06887330106 0x40400487e70062)))) (q (q (q (w 0xa4053802e802f 0x8c415981c915b2 0x1c447c4019865e 0x2d430782eb109e) (w 0x2dc24380e10032 0x60c3d580830042 0x5c01887e70046 0x5f2017c0090202)) (q (w 0x27ac084814f0e72 0x3040cb81c901a6 0x2a9a01dc00d00ca 0x1ac2024c945046a) (w 0x2d43078049187a 0x20c010802f0076 0x8c0c187bd0f1a 0x2401881010fce))) (q (q (w 0xae200bc0eb002e 0x6c00440219792 0x15a004c065002e 0x4c201803d0096) (w 0x60c3d587e7004e 0x3443a88b4f0e66 0x19408082111552 0x2c018800d0012)) (q (w 0x2c00880088017 0x3ac052400b81d6 0xa006c0090016 0x2c004800d01d6) (w 0x223c12f888a8007 0x54c44f812f023a 0x207c01a854f09be 0x2e0328899005a))))) (q (q (q (q (w 0x5bc196807d0051 0x11ac1ff888f0126 0x19c3f0888b007a 0x4c39980190fce) (w 0x227406887510016 0x240018065110e 0x9d460c400b8202 0x2c44f82fb04d2)) (q (w 0xb440f88870b32 0x226444e88970012 0x19408081830f7a 0xb5c447400b8006) (w 0x1ec09783ef00f2 0x76c015813f1116 0x226400588970012 0x3600180650202))) (q (q (w 0xd42a784df01cd 0x269a008c065005a 0x154447812909de 0xbec00881231116) (w 0x227c016881f110e 0xc0808899001a 0x1f9c004800b00ca 0x137c040400381d6)) (q (w 0x198c5ab82208013 0x233c0ba834e8017 0x25241a98c7a801b 0x203a006c00d0362) (w 0x46401880706aa 0xa005c00b0bb1 0x17ec0014013859e 0x45407a8a4a802f)))) (q (q (q (w 0x6600185b305de 0xa00dc26f0005 0x51400140238292 0xa61728002804f) (w 0xa015c2e10005 0x504001402d8266 0xc61778002805f 0xa01ac04d0005)) (q (w 0x9b4001403b860a 0x1265088002807b 0xa025caf70005 0x131c001404d951e) (w 0x1560a5800280a7 0xa009c01316f5 0x307400140579816 0x19e18c800280c7))) (q (q (w 0xa035c7170005 0xf5c001406d83c6 0x106020800280df 0xa038cacd0005) (w 0x43c00140738476 0x116022800280ef 0xa02cc0590005 0x174001407b8346)) (q (w 0x17640288ce8007 0x1f9c52580d7041d 0x1dc08080590046 0x1e403d80ce80ff) (w 0x1dc040c1830eb2 0x23cc1aa88d0810f 0x2754043808b920a 0x1fc03c87e70422))))))) (q (q (q (q (q (q (w 0x17c03c408780ee 0x30a046c0770fce 0xa24243853d084e 0x1f9c0008079011a) (w 0x1fc03b8101010e 0x1f9c10889d50116 0x21e03b807900fe 0x121c5e480f30005)) (q (w 0xef4181806900ee 0x1dc03c83bb00f6 0x21c01181010ac2 0x182001c1010106) (w 0x26ac0c88193002e 0xb8c04c80390312 0xfc0cb8173002f 0x8c080800300ea))) (q (q (w 0xe607780728007 0x1dc3f380030101 0x1d92040c1010106 0x6c026860f0112) (w 0x5cc02180410132 0x1dc03c803f032e 0x20403d8003010e 0x1240938a36809b)) (q (w 0xbc013812100ce 0x19c079802080cf 0x1dc0688751123e 0x401682230242) (w 0xc02687e70202 0x26aa001c08100f6 0x3bc07980130086 0xd4c5a784b91012)))) (q (q (q (w 0x242c3f388d101a2 0x1dc03c8003120a 0x98c039400380ca 0x404011801900b2) (w 0x8c0b940138fce 0xc0c03980708033 0x6400a8a4b0036 0x1f9c08080230026)) (q (w 0x1a40278bf08027 0x292c20d8079010a 0x404009800501e6 0x14401180770fce) (w 0x4e244805e800b 0x4400ac0390061 0x3445a780590f12 0x1e400287e70026))) (q (q (w 0x11400d401980ee 0x8603b80ef0ad2 0x42401e80d704a5 0x158403b80190042) (w 0x4200cc0050202 0x65c30740118026 0x3cc008800b057e 0x643ac8b4f000e)) (q (w 0x4042b0818301a2 0x1dc03c80030fce 0x1bac17f4007800a 0x9c01681210092) (w 0x3cc0084013805e 0x1d440098b4f0033 0x1400387e701a2 0x18d2010c07700f2))))) (q (q (q (q (w 0x6c13f818501e6 0x8400585690446 0x1dc00181010ac2 0xbc013802d000a) (w 0x212002c7e7000e 0x23441a988f3084e 0x140284007920a 0x5cc0808016800b)) (q (w 0x8c03a803f032e 0x2fc030400b800a 0x251403780c500ae 0x1e400381970022) (w 0x1f9c03b80d1169e 0x4400c80128023 0x1c0688b4f0ea2 0x1e3f3807700f2))) (q (q (w 0xec02980c50381 0x1dc08080550ac2 0xc002800b000e 0x9402d8c2c8023) (w 0xa400d803301e6 0x4042b080530ad2 0x2c0038077006e 0x9c0168003000a)) (q (w 0x2001c011005e 0x24344688101024e 0xb4001882b11e6 0x2c3f380110242) (w 0x6032800500f6 0x11c036872702a9 0x7c19540038196 0x3140cf40058056)))) (q (q (q (w 0x32003c03500de 0x1064020850f0006 0x1ec03b819702e6 0x153c0048553108a) (w 0xc23f846e8007 0x1e43f3805d084e 0x8e44b180d1169e 0x1fc00080770202)) (q (w 0x28dc15b870a8007 0xb8c03e8099017a 0x404011807502e6 0x2603b80790fce) (w 0x52005c0770b41 0x143c04c8c1b0036 0x1ec022817300d6 0xada006c19700ee))) (q (q (w 0x2f451b870b00fa 0x3bc079804302e6 0xc00680008023 0xb5a001c7e70012) (w 0x28dc385853504ea 0x407980490e36 0x9c090807700f2 0x74190400d805e)) (q (w 0x8c4031832f17f2 0x1dc03d850f1836 0x40688751001a 0xb43f381010012) (w 0x3a000c003004e 0x314003800b0096 0x1f9c000801100de 0x21a2001c07700f2)))))) (q (w 0x1e3c35f86cb0376 0xec0884007983e 0x142b44007800e 0x1f9c11c877f000e) (w 0x1dc03d806f018a 0x4042b08023005e 0x3ac03280030002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h56 h59 h61 h75 h79 h80 h95 h96 h97 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3924,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1074,(R u56 Z2025 56),(R u56 (R Z2883 u55 55) 56)⟩,⟨⟨Z307,(R Z4031 u23 23),Z307,Z307⟩,(R u18 Z1303 18),Z2224,Z3220⟩,⟨⟨(R u79 (R u75 Z555 75) 79),Z4132,(R u79 (R u75 Z555 75) 79),(R u79 (R u75 Z555 75) 79)⟩,(R Z1521 u32 32),Z2354,Z3596⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R (R Z2615 u55 55) u59 59),Z3808⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3945,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u82 Z1120 82),Z2068,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z353,Z4051,Z353,Z353⟩,(R u75 Z1370 75),Z2254,(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,(R (R (R Z1574 u15 15) u23 23) u32 32),Z2376,Z3652⟩,⟨(R u82 Z914 82),Z1875,Z2656,Z3839⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3984,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1214,Z2109,Z2998⟩,⟨⟨Z406,Z4087,Z406,Z406⟩,(R u96 Z1432 96),Z2281,Z3418⟩,⟨(R u79 Z656 79),(R u98 Z1737 98),Z2453,Z3721⟩,⟨Z970,(R u34 Z1922 34),(R u119 Z2727 119),Z3875⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4008,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1265,(R u98 Z2157 98),Z3111⟩,⟨⟨Z471,Z4114,Z471,Z471⟩,Z1479,Z2330,Z3515⟩,⟨Z706,Z1777,(R Z2537 u97 97),Z3762⟩,⟨(R u82 Z1011 82),(R Z1983 u55 55),Z2778,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3931,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),(R u56 Z2031 56),Z2922⟩,⟨⟨(R u79 Z331 79),Z4036,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1323 82),Z2230,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u75 Z562 75),Z4138,(R u75 Z562 75),(R u75 Z562 75)⟩,(R u96 Z1530 96),Z2359,Z3611⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R u119 Z2621 119),Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u119 Z1159 119),Z2077,Z2969⟩,⟨⟨Z377,Z4056,Z377,Z377⟩,Z1398,Z2259,Z3327⟩,⟨⟨Z628,Z4157,Z628,Z628⟩,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2380,Z3671⟩,⟨Z937,Z1887,Z2671,Z3854⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3994,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1231 u120 120),Z2117,Z3013⟩,⟨⟨(R u1 Z426 1),Z4097,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1439 96),(R Z2300 u61 61),Z3437⟩,⟨(R u79 Z660 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2460,Z3733⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),Z2745,Z3879⟩⟩,⟨⟨⟨Z261,Z4016,Z261,Z261⟩,Z1274,Z2170,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z491,Z4118,Z491,Z491⟩,(R (R Z1495 u95 95) u125 125),Z2335,Z3553⟩,⟨(R Z719 u80 80),(R Z1795 u97 97),(R u34 (R u18 Z2551 18) 34),Z3769⟩,⟨Z1043,(R u119 Z1994 119),(R Z2802 u120 120),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3935,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1095 18),Z2044,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u79 Z335 79),Z4041,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1331 82),Z2236,(R u63 Z3236 63)⟩,⟨⟨(R Z588 u11 11),Z4142,(R Z588 u11 11),(R Z588 u11 11)⟩,(R u96 Z1539 96),Z2365,Z3633⟩,⟨(R u82 Z901 82),Z1854,(R u119 Z2632 119),Z3828⟩⟩,⟨⟨⟨Z159,Z3955,Z159,Z159⟩,(R u119 Z1171 119),Z2088,Z2978⟩,⟨⟨Z383,Z4060,Z383,Z383⟩,Z1410,Z2266,Z3337⟩,⟨⟨(R u79 Z646 79),Z4165,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u34 (R u1 Z1663 1) 34),(R u63 Z2390 63),Z3684⟩,⟨Z952,Z1898,(R Z2696 u120 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3998,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1242,(R u34 Z2128 34),Z3071⟩,⟨⟨(R u65 Z441 65),Z4105,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1449,Z2311,Z3469⟩,⟨Z671,Z1754,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3739⟩,⟨Z995,(R u98 Z1944 98),(R u56 Z2756 56),Z3883⟩⟩,⟨⟨⟨Z282,(R Z4022 u23 23),Z282,Z282⟩,Z1285,(R (R Z2195 u11 11) u59 59),(R Z3123 u128 128)⟩,⟨⟨(R u75 Z542 75),Z4123,(R u75 Z542 75),(R u75 Z542 75)⟩,Z1500,Z2341,Z3575⟩,⟨(R u79 (R u75 Z761 75) 79),(R u34 Z1801 34),(R u98 (R u82 Z2577 82) 98),Z3786⟩,⟨Z1052,Z2013,(R u127 (R u119 Z2849 119) 127),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3941,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1113 82),(R Z2060 u120 120),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u79 Z343 79),Z4045,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1346,Z2242,(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨(R u75 Z601 75),Z4148,(R u75 Z601 75),(R u75 Z601 75)⟩,Z1545,Z2370,Z3641⟩,⟨(R u82 Z907 82),Z1867,(R u56 Z2652 56),Z3832⟩⟩,⟨⟨⟨Z185,Z3960,Z185,Z185⟩,(R u56 Z1201 56),Z2096,Z2992⟩,⟨⟨Z402,Z4079,Z402,Z402⟩,Z1424,Z2271,Z3399⟩,⟨Z651,(R u34 Z1720 34),Z2435,Z3706⟩,⟨Z964,(R u34 Z1906 34),(R (R Z2721 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4004,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1256,(R u98 Z2148 98),(R Z3092 u59 59)⟩,⟨⟨(R u65 Z449 65),Z4109,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1464,(R (R Z2325 u111 111) u125 125),Z3493⟩,⟨Z693,Z1766,Z2511,Z3758⟩,⟨(R u82 Z1007 82),Z1958,(R u56 Z2767 56),Z3895⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4026 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1293 18),(R u75 Z2205 75),(R Z3198 u61 61)⟩,⟨⟨(R u75 Z547 75),Z4127,(R u75 Z547 75),(R u75 Z547 75)⟩,Z1509,Z2345,Z3589⟩,⟨Z792,Z1824,Z2594,Z3799⟩,⟨Z1064,(R u56 Z2017 56),(R u56 Z2871 56),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3928,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1076,(R u56 Z2027 56),(R u56 (R Z2884 u55 55) 56)⟩,⟨⟨(R u79 Z328 79),(R Z4032 u23 23),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1306 18),Z2226,Z3222⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z4134,(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,(R u96 Z1527 96),Z2356,Z3601⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R (R Z2616 u55 55) u59 59),Z3809⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3947,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),Z2070,Z2965⟩,⟨⟨Z354,Z4053,Z354,Z354⟩,(R u75 Z1375 75),Z2255,Z3317⟩,⟨⟨Z624,Z4153,Z624,Z624⟩,(R u96 Z1643 96),Z2377,Z3658⟩,⟨(R u82 (R Z916 u66 66) 82),Z1877,(R u56 Z2664 56),Z3842⟩⟩,⟨⟨⟨Z194,Z3985,Z194,Z194⟩,(R u96 Z1216 96),(R Z2112 u97 97),Z3003⟩,⟨⟨(R u1 Z415 1),Z4088,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u96 Z1433 96),Z2285,Z3432⟩,⟨(R u79 Z657 79),(R u98 Z1739 98),Z2456,Z3722⟩,⟨(R u18 Z971 18),Z1929,(R u119 Z2729 119),Z3876⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4011,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1267,(R u98 Z2158 98),Z3112⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,Z1481,Z2331,Z3517⟩,⟨Z707,Z1779,(R Z2538 u97 97),Z3763⟩,⟨Z1021,(R Z1984 u55 55),Z2787,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3932,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1087 18),Z2039,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z332,Z4038,Z332,Z332⟩,(R u82 Z1325 82),Z2231,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z565,Z4139,Z565,Z565⟩,Z1535,Z2361,Z3613⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1840 98),Z2623,Z3823⟩⟩,⟨⟨⟨Z141,Z3952,Z141,Z141⟩,(R u119 Z1162 119),Z2080,Z2971⟩,⟨⟨Z378,Z4057,Z378,Z378⟩,Z1402,Z2261,Z3328⟩,⟨⟨Z637,Z4159,Z637,Z637⟩,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2381,Z3680⟩,⟨(R Z938 u23 23),Z1888,Z2681,Z3858⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3995,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,(R u34 Z2119 34),Z3015⟩,⟨⟨(R Z429 u11 11),Z4101,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1440,(R Z2302 u61 61),Z3439⟩,⟨Z663,Z1746,Z2472,Z3735⟩,⟨(R u18 Z983 18),(R u98 Z1938 98),(R Z2751 u125 125),Z3880⟩⟩,⟨⟨⟨Z262,(R Z4017 u23 23),Z262,Z262⟩,Z1277,Z2172,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4119,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1496 u95 95) u125 125),Z2337,Z3560⟩,⟨(R Z720 u80 80),(R Z1796 u97 97),(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨(R Z1044 u23 23),(R u119 Z2000 119),(R u127 (R u119 Z2843 119) 127),Z3909⟩⟩⟩,⟨⟨⟨⟨Z88,Z3937,Z88,Z88⟩,(R u82 Z1103 82),Z2046,Z2946⟩,⟨⟨Z336,Z4042,Z336,Z336⟩,(R u82 Z1332 82),Z2239,(R u63 Z3246 63)⟩,⟨⟨(R Z590 u11 11),Z4143,(R Z590 u11 11),(R Z590 u11 11)⟩,(R u96 Z1540 96),Z2367,Z3635⟩,⟨(R u82 Z902 82),Z1855,(R u119 Z2633 119),Z3829⟩⟩,⟨⟨⟨Z172,Z3956,Z172,Z172⟩,(R Z1176 u95 95),Z2089,Z2989⟩,⟨⟨Z398,Z4062,Z398,Z398⟩,Z1414,Z2267,Z3339⟩,⟨⟨(R u79 Z647 79),Z4166,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u34 (R u1 Z1666 1) 34),(R u63 Z2394 63),Z3686⟩,⟨Z960,(R Z1901 u97 97),(R Z2699 u120 120),Z3862⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3999,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1247,(R u34 Z2131 34),Z3085⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4106,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1453,Z2320,Z3488⟩,⟨Z674,Z1763,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3741⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),(R u56 Z2757 56),Z3884⟩⟩,⟨⟨⟨Z287,(R Z4023 u23 23),Z287,Z287⟩,Z1286,(R (R Z2196 u11 11) u59 59),Z3177⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z4124,(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,Z1506,Z2342,Z3578⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 Z1802 34),(R u98 (R u82 Z2583 82) 98),Z3787⟩,⟨Z1057,(R u56 Z2014 56),(R u127 (R u119 Z2850 119) 127),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3942,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1114 82),Z2064,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u79 Z344 79),Z4047,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1364 u11 11) u59 59),Z2247,(R u63 Z3267 63)⟩,⟨⟨Z607,Z4149,Z607,Z607⟩,Z1546,Z2371,Z3642⟩,⟨(R u82 Z909 82),Z1868,(R u56 Z2653 56),Z3833⟩⟩,⟨⟨⟨Z186,(R Z3981 u23 23),Z186,Z186⟩,(R u96 Z1210 96),Z2102,Z2994⟩,⟨⟨(R Z403 u80 80),Z4081,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1425 96),Z2273,Z3410⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),Z2446,Z3716⟩,⟨Z966,(R u34 Z1910 34),(R (R Z2722 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4005,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1259,(R u98 Z2151 98),(R Z3093 u59 59)⟩,⟨⟨(R u65 Z450 65),Z4111,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1470 u61 61),(R (R Z2326 u111 111) u125 125),Z3495⟩,⟨Z694,Z1768,Z2512,Z3759⟩,⟨(R u82 Z1008 82),Z1959,(R u56 Z2768 56),Z3896⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4027 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1297 18),(R u75 Z2211 75),(R Z3199 u61 61)⟩,⟨⟨(R u75 Z548 75),Z4128,(R u75 Z548 75),(R u75 Z548 75)⟩,Z1510,Z2348,Z3591⟩,⟨Z795,(R u98 Z1826 98),Z2597,Z3801⟩,⟨Z1069,(R u56 Z2019 56),(R u56 Z2872 56),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3929,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),(R u56 Z2028 56),Z2912⟩,⟨⟨Z329,(R Z4033 u23 23),Z329,Z329⟩,(R u82 Z1316 82),Z2228,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z4135,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,(R u96 Z1528 96),Z2357,Z3604⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R (R Z2619 u55 55) u59 59),Z3810⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3949,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1156,Z2074,Z2966⟩,⟨⟨Z356,Z4054,Z356,Z356⟩,(R (R Z1389 u95 95) u123 123),Z2256,Z3318⟩,⟨⟨Z625,Z4155,Z625,Z625⟩,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2378,Z3661⟩,⟨Z917,Z1880,(R u56 Z2665 56),Z3847⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3986,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u96 Z1222 96),(R Z2114 u97 97),Z3004⟩,⟨⟨(R u1 Z423 1),Z4091,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u96 Z1437 96),(R Z2297 u61 61),Z3433⟩,⟨(R u79 Z658 79),(R u98 Z1740 98),Z2458,Z3724⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R u119 Z2738 119),Z3877⟩⟩,⟨⟨⟨Z249,Z4012,Z249,Z249⟩,Z1268,(R u98 Z2160 98),Z3113⟩,⟨⟨(R Z483 u2 2),Z4116,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1490,Z2332,Z3521⟩,⟨Z716,Z1780,(R Z2539 u97 97),Z3764⟩,⟨Z1023,(R u119 Z1987 119),Z2788,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3933,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1089 18),Z2041,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z333,Z4039,Z333,Z333⟩,(R u82 Z1328 82),Z2233,(R Z3229 u128 128)⟩,⟨⟨Z584,Z4140,Z584,Z584⟩,Z1536,Z2363,Z3620⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),(R u119 Z2626 119),Z3826⟩⟩,⟨⟨⟨Z146,Z3953,Z146,Z146⟩,(R u119 Z1165 119),Z2083,Z2972⟩,⟨⟨Z379,Z4058,Z379,Z379⟩,Z1403,Z2262,Z3333⟩,⟨⟨Z638,Z4160,Z638,Z638⟩,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u63 Z2385 63),Z3682⟩,⟨Z948,Z1892,Z2682,Z3859⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3996,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,(R u34 Z2122 34),Z3016⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4103,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1444,Z2307,Z3452⟩,⟨Z664,Z1751,(R (R Z2482 u111 111) u128 128),Z3737⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),Z2753,Z3881⟩⟩,⟨⟨⟨Z275,(R Z4018 u23 23),Z275,Z275⟩,Z1280,(R Z2191 u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4121,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1497 u95 95) u125 125),Z2338,Z3572⟩,⟨(R Z721 u80 80),Z1799,(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨(R Z1046 u23 23),(R Z2006 u111 111),(R u127 (R u119 Z2846 119) 127),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3938,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1107 82),Z2052,Z2947⟩,⟨⟨(R u79 Z340 79),Z4043,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1341,Z2240,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u75 Z595 75),Z4144,(R u75 Z595 75),(R u75 Z595 75)⟩,(R u96 Z1541 96),Z2368,Z3637⟩,⟨(R u82 Z903 82),Z1860,(R Z2644 u123 123),Z3830⟩⟩,⟨⟨⟨Z173,Z3958,Z173,Z173⟩,Z1182,Z2091,Z2990⟩,⟨⟨(R Z400 u80 80),Z4063,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1416 u32 32),Z2268,Z3341⟩,⟨⟨(R u79 Z648 79),Z4167,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u34 (R u1 Z1668 1) 34),(R u63 Z2396 63),Z3697⟩,⟨Z961,(R Z1903 u97 97),Z2700,Z3863⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4000,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1248,(R u34 Z2134 34),Z3086⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4107,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1455,(R (R Z2323 u111 111) u125 125),Z3489⟩,⟨Z675,Z1764,Z2488,Z3745⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),Z2761,Z3885⟩⟩,⟨⟨⟨Z288,(R Z4024 u23 23),Z288,Z288⟩,Z1288,Z2198,Z3194⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z4125,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,Z1507,Z2343,Z3579⟩,⟨Z788,(R u34 Z1810 34),(R u98 (R u82 Z2586 82) 98),Z3789⟩,⟨Z1058,Z2015,(R u127 (R u119 Z2852 119) 127),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R Z3943 u23 23),(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u82 Z1115 82),Z2065,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u79 Z346 79),Z4048,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1366 u11 11) u59 59),Z2250,(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨Z611,Z4150,Z611,Z611⟩,Z1551,Z2374,Z3644⟩,⟨(R u82 Z910 82),Z1872,(R u56 Z2654 56),Z3835⟩⟩,⟨⟨⟨Z187,(R Z3982 u23 23),Z187,Z187⟩,Z1211,Z2103,Z2995⟩,⟨⟨(R Z404 u80 80),Z4083,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1426 96),Z2275,Z3412⟩,⟨Z653,(R u98 Z1735 98),Z2448,Z3718⟩,⟨Z967,(R u34 Z1911 34),(R (R Z2724 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4006,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1260,(R u98 Z2152 98),(R Z3094 u59 59)⟩,⟨⟨(R u65 Z452 65),Z4112,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1471 u61 61),(R (R Z2328 u111 111) u125 125),Z3496⟩,⟨Z695,Z1769,Z2513,Z3760⟩,⟨(R u82 Z1009 82),(R Z1979 u55 55),(R u56 Z2769 56),Z3899⟩⟩,⟨⟨⟨Z300,(R Z4028 u23 23),Z300,Z300⟩,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),(R Z3200 u61 61)⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z4130,(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,Z1519,Z2349,Z3593⟩,⟨(R (R Z802 u15 15) u32 32),(R u98 Z1827 98),Z2604,Z3803⟩,⟨Z1070,Z2020,(R u56 (R Z2880 u55 55) 56),(R Z3922 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1081 18),(R u56 Z2030 56),Z2920⟩,⟨⟨Z330,Z4034,Z330,Z330⟩,(R u82 Z1319 82),Z2229,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u75 Z558 75),Z4136,(R u75 Z558 75),(R u75 Z558 75)⟩,(R u96 Z1529 96),Z2358,Z3608⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1838 98),(R (R Z2620 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3950,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1158,Z2076,Z2968⟩,⟨⟨Z361,Z4055,Z361,Z361⟩,Z1394,Z2257,Z3325⟩,⟨⟨Z627,Z4156,Z627,Z627⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2379,Z3665⟩,⟨Z926,Z1886,(R u56 Z2666 56),Z3848⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3993,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1225 96),(R Z2115 u97 97),Z3012⟩,⟨⟨(R u1 Z424 1),Z4093,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1438 96),(R Z2299 u61 61),Z3436⟩,⟨(R u79 Z659 79),(R u98 Z1742 98),Z2459,Z3726⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),(R u119 Z2739 119),Z3878⟩⟩,⟨⟨⟨Z255,Z4014,Z255,Z255⟩,Z1273,(R u98 Z2161 98),Z3117⟩,⟨⟨(R Z484 u2 2),Z4117,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1494 u95 95),Z2333,Z3524⟩,⟨(R Z718 u80 80),Z1789,Z2541,Z3765⟩,⟨Z1032,(R u119 Z1990 119),Z2789,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1094 18),Z2042,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u79 Z334 79),Z4040,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1329 82),Z2235,(R u63 Z3235 63)⟩,⟨⟨(R Z587 u11 11),Z4141,(R Z587 u11 11),(R Z587 u11 11)⟩,(R u96 Z1538 96),Z2364,Z3632⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,(R u119 Z2627 119),Z3827⟩⟩,⟨⟨⟨Z158,Z3954,Z158,Z158⟩,(R u119 Z1168 119),Z2086,Z2977⟩,⟨⟨Z382,Z4059,Z382,Z382⟩,Z1404,Z2265,Z3335⟩,⟨⟨(R u79 Z645 79),Z4161,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u63 Z2388 63),Z3683⟩,⟨Z949,Z1893,Z2693,Z3860⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3997,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1239,(R u34 Z2125 34),Z3017⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1447,Z2309,Z3458⟩,⟨Z669,Z1752,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3738⟩,⟨(R u18 Z986 18),(R u98 Z1943 98),(R u56 Z2755 56),Z3882⟩⟩,⟨⟨⟨Z281,(R Z4020 u23 23),Z281,Z281⟩,Z1282,(R (R Z2193 u11 11) u59 59),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z4122,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,(R (R Z1499 u95 95) u125 125),Z2339,Z3574⟩,⟨(R Z723 u80 80),(R u34 Z1800 34),(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨Z1051,Z2011,(R u127 (R u119 Z2847 119) 127),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3939,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),Z2055,Z2948⟩,⟨⟨(R u79 Z341 79),Z4044,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1342,Z2241,(R u63 Z3265 63)⟩,⟨⟨(R u75 Z599 75),Z4147,(R u75 Z599 75),(R u75 Z599 75)⟩,(R u96 Z1542 96),Z2369,Z3639⟩,⟨(R u82 Z906 82),Z1866,Z2647,Z3831⟩⟩,⟨⟨⟨Z184,Z3959,Z184,Z184⟩,(R u56 Z1198 56),Z2093,Z2991⟩,⟨⟨(R Z401 u80 80),Z4064,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1421 96),Z2269,Z3395⟩,⟨Z650,(R u34 (R u1 Z1669 1) 34),(R u63 Z2399 63),Z3703⟩,⟨Z963,Z1905,Z2710,Z3864⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4002,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1251,(R u98 Z2145 98),Z3091⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4108,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1459,(R Z2324 u111 111),Z3491⟩,⟨Z692,Z1765,Z2499,Z3756⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z2762,Z3886⟩⟩,⟨⟨⟨Z289,(R Z4025 u23 23),Z289,Z289⟩,(R u18 Z1290 18),(R u75 Z2200 75),Z3197⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z4126,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,Z1508,Z2344,Z3582⟩,⟨Z790,(R u34 Z1813 34),(R u98 (R u82 Z2587 82) 98),Z3791⟩,⟨Z1063,Z2016,(R (R u119 Z2855 119) u120 120),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1119 82),Z2067,(R Z2963 u125 125)⟩,⟨⟨Z349,Z4049,Z349,Z349⟩,(R (R Z1367 u11 11) u59 59),Z2252,(R u63 Z3270 63)⟩,⟨⟨(R Z617 u80 80),Z4151,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u63 Z1566 63),Z2375,Z3651⟩,⟨(R u82 Z912 82),Z1874,Z2655,Z3837⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3983,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1213 96),Z2106,Z2997⟩,⟨⟨(R Z405 u80 80),Z4085,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1427 96),Z2276,Z3417⟩,⟨Z654,(R u98 Z1736 98),Z2450,Z3719⟩,⟨Z969,(R u34 Z1916 34),(R (R Z2726 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4007,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1262,(R u98 Z2154 98),(R Z3096 u59 59)⟩,⟨⟨Z460,Z4113,Z460,Z460⟩,Z1478,Z2329,Z3501⟩,⟨Z705,Z1770,Z2525,Z3761⟩,⟨(R u82 Z1010 82),(R Z1982 u55 55),Z2773,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z304,(R Z4029 u23 23),Z304,Z304⟩,(R u18 Z1302 18),Z2223,(R Z3201 u61 61)⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z4131,(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,Z1520,Z2351,Z3595⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2610,Z3806⟩,⟨Z1072,(R u56 Z2021 56),(R u56 (R Z2881 u55 55) 56),Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
