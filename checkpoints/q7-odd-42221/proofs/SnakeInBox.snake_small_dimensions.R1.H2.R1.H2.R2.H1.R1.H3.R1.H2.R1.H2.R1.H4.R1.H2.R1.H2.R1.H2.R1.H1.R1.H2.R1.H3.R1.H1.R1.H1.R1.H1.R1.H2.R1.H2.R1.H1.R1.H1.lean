import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2455115 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88521357631641) (lf 680003) (lf 130307497681093)) (node (node (lf 112711552868493) (lf 10469531676) (lf 112711552868493) (lf 112711552868493)) (lf 10920688686960707141640) (lf 876623) (lf 13577380161132323242064)) (node (node (lf 83418980732527781374738436) (lf 109963377180726) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 26941055115281) (lf 12544182333624451366932) (lf 3227927)) (node (node (lf 119309428007049) (lf 15301640271) (lf 119309428007049) (lf 119309428007049)) (lf 11585104751532957909034) (lf 1810525) (lf 3408201))) (node (node (node (lf 1409392645) (lf 12483354682) (lf 1409392645) (lf 1409392645)) (lf 2885984291) (lf 97926681115943859833552900) (lf 1071983720075411622)) (node (node (lf 1433759) (lf 105564391079976) (lf 1433759) (lf 1433759)) (lf 32438613270563) (lf 5167947789) (lf 3080320)) (node (node (lf 7822230220957683957892) (lf 116560715481146) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 797232803100295312) (lf 990910679573102740) (lf 3227941)) (node (node (lf 120409073868947) (lf 17047404630) (lf 120409073868947) (lf 120409073868947)) (lf 12953428125) (lf 8265136760400524181660) (lf 3424597))) (node (node (node (lf 1122439) (lf 15301640199) (lf 1122439) (lf 1122439)) (lf 55528894308389) (lf 98531217785703672605851654) (lf 62129722662989)) (node (node (lf 14026940553) (lf 105564659515436) (lf 14026940553) (lf 14026940553)) (lf 11068262641749675245580) (lf 1712335) (lf 3162371)) (node (node (lf 118209782161559) (lf 126456722931776) (lf 118209782161559) (lf 118209782161559)) (lf 12416622741) (lf 48934106603593) (lf 3309873)) (node (lf 10537361557) (lf 140200686117051) (lf 123710025179345) (lf 3391845))) (node (node (node (lf 92919001325701) (lf 13087473688) (lf 92919001325701) (lf 92919001325701)) (lf 88859811120685952352403462) (lf 114912455614661) (lf 62129856897071)) (node (node (lf 15944596496403) (lf 12080144436) (lf 15944596496403) (lf 15944596496403)) (lf 11879702695) (lf 5839167571) (lf 3547567)) (node (node (lf 10330573015638421454868) (lf 917571) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106115288719541) (lf 123709622493385) (lf 3277119)) (node (lf 10671579287) (lf 70922862583841) (lf 15504023779) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 10201653272) (lf 1597573) (lf 1597573)) (lf 123708011454623) (lf 1728707) (lf 129757741859012)) (node (node (lf 253969) (lf 13892812828) (lf 253969) (lf 253969)) (lf 1333091880732491784) (lf 1794253) (lf 13577380161132323012656)) (node (node (lf 117108525670547) (lf 117659958689846) (lf 117108525670547) (lf 117108525670547)) (lf 62125695672337) (lf 119311307530437) (lf 3473689)) (node (node (lf 7969822186296669536392) (lf 2080847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819325099) (lf 123709890978005) (lf 3162443))) (node (node (node (lf 78582687194285503361908741) (lf 1597575) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15235080355) (lf 125908377215173) (lf 7181459499)) (node (node (lf 3288473613) (lf 11274936360) (lf 3288473613) (lf 3288473613)) (lf 102815948431523) (lf 14832771277) (lf 8255266875)) (node (node (lf 30238650343447) (lf 126456320278586) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 12617996333166656897046) (lf 3326247)) (node (node (lf 1286173) (lf 2080992) (lf 1286173) (lf 1286173)) (lf 1482909) (lf 123710025195735) (lf 3359063))) (node (node (node (lf 1122313) (lf 917511) (lf 1122313) (lf 1122313)) (lf 55528357404677) (lf 8486466157489704943750) (lf 13429720636300764741676)) (node (node (lf 7674638256168252833928) (lf 11543371820) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062946280693907596) (lf 1712209) (lf 3252619)) (node (node (lf 6715326495144419672198) (lf 647235) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396149973036711958) (lf 48934106505241) (lf 3473717)) (node (lf 2214846487) (lf 140200686117039) (lf 1013431976714764496) (lf 3539301))) (node (node (node (lf 110511187435657) (lf 117657945423896) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 119311039013061) (lf 140203773485287)) (node (node (lf 46731190509587) (lf 13893009460) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 5839151123) (lf 3326217)) (node (node (lf 88520954929301) (lf 13422420040) (lf 88520954929301) (lf 88520954929301)) (lf 106115288719513) (lf 977398781112287384) (lf 3440961)) (node (lf 14966579351) (lf 11806492703664705503264) (lf 15504007331) (lf 3539313)))) (node (node (node (node (lf 1597587) (lf 11275395112) (lf 1597587) (lf 1597587)) (lf 123708011454621) (lf 55530505183301) (lf 1612349146651181126)) (node (node (lf 647199) (lf 125354795368476) (lf 647199) (lf 647199)) (lf 101166882300070) (lf 1925339) (lf 1007667)) (node (node (lf 117108525703317) (lf 12214730806) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446929) (lf 117112149942421) (lf 3244315)) (node (node (lf 32437539397651) (lf 125358553464916) (lf 32437539397651) (lf 32437539397651)) (lf 12953542829) (lf 123709890928845) (lf 3342667))) (node (node (node (lf 13221601413) (lf 1105999) (lf 13221601413) (lf 13221601413)) (lf 55528088969251) (lf 117111747289221) (lf 15906726059)) (node (node (lf 3288604689) (lf 15033761832) (lf 3288604689) (lf 3288604689)) (lf 837765199746654370) (lf 13758931085) (lf 140203773386943)) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 122609976631495) (lf 3457321)) (node (node (lf 51129505521685) (lf 15435956326) (lf 51129505521685) (lf 51129505521685)) (lf 35738356244535) (lf 140202833862815) (lf 3473755))) (node (node (node (lf 22541666230281) (lf 85772107743256) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 40136939708425) (lf 15906676941)) (node (node (lf 1812127763) (lf 15033794604) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 12396716465226540220432) (lf 3326211)) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (lf 105015777091735) (lf 5973385241) (lf 3408183)) (node (lf 4228112411) (lf 140200551866551) (lf 1013431976446263456) (lf 3539303))) (node (node (node (lf 7379454313395251101828) (lf 10201464856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127005875298467) (lf 936859236700815496) (lf 1076488969238724782)) (node (node (lf 46731190542357) (lf 125356405981236) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 14698602707) (lf 3211535)) (node (node (lf 88520954929289) (lf 125357748158536) (lf 88520954929289) (lf 88520954929289)) (lf 101716973658265) (lf 104576584825608357357961242) (lf 3178821)) (node (lf 35736342749213) (lf 12953575601) (lf 59930162520101) (lf 3408249)))) (node (node (node (node (lf 872488965) (lf 12080701492) (lf 872488965) (lf 872488965)) (lf 123708011454609) (lf 55531042086981) (lf 131407143526599)) (node (node (lf 1302673) (lf 94569274638376) (lf 1302673) (lf 1302673)) (lf 101166882300040) (lf 6241787981) (lf 1666398938913718322)) (node (node (lf 117108525670533) (lf 13087752250) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783081) (lf 990910679573217476) (lf 3178785)) (node (node (lf 10404369013426501148690) (lf 15034138710) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1532085) (lf 15101304989) (lf 3244369))) (node (node (node (lf 73735) (lf 14362001415) (lf 73735) (lf 73735)) (lf 29140078370853) (lf 8412670172895966150788) (lf 1941613)) (node (node (lf 9731940489) (lf 17047027752) (lf 9731940489) (lf 9731940489)) (lf 1417261) (lf 663631) (lf 140203706269886)) (node (node (lf 100615582834835) (lf 116561118134336) (lf 100615582834835) (lf 100615582834835)) (lf 169328347856916) (lf 972895731106496662) (lf 3457325)) (node (lf 10478164982626875818004) (lf 35738356211743) (lf 8265145767599913156766) (lf 3318163))) (node (node (node (lf 79791760605864921497911300) (lf 100065759117336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628540137507) (lf 12101460473106039095364) (lf 1067481769849749676)) (node (node (lf 14161207443) (lf 17047060524) (lf 14161207443) (lf 14161207443)) (lf 4228243495) (lf 123709085524113) (lf 3449251)) (node (node (lf 18143619751945) (lf 15301640259) (lf 18143619751945) (lf 18143619751945)) (lf 104465954168982) (lf 119311441764505) (lf 3359035)) (node (lf 10805829787) (lf 140200551833759) (lf 7181475939) (lf 3244399))) (node (node (node (lf 42334217805837) (lf 98966515908636) (lf 42334217805837) (lf 42334217805837)) (lf 8486322024707295297670) (lf 647245) (lf 70926084202577)) (node (node (lf 29139004465157) (lf 102266795671606) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622121) (lf 1744981) (lf 3326223)) (node (node (lf 88520954912905) (lf 14227767375) (lf 88520954912905) (lf 88520954912905)) (lf 833265998702641304) (lf 14967070931) (lf 3211591)) (node (lf 35736342732817) (lf 12953460897) (lf 13134568224772871192612) (lf 3506553))))) (node (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (lf 123705863954589) (lf 811075) (lf 129757741859012)) (node (node (lf 918828891648401540) (lf 13087506460) (lf 918828891648401540) (lf 918828891648401540)) (lf 1333091880732508196) (lf 876635) (lf 13577380161132323242032)) (node (node (lf 86321931657363) (lf 12214460470) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672361) (lf 12544200348022960848916) (lf 3277079)) (node (node (lf 6789122479188201341064) (lf 15435874383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11585104751532957909018) (lf 51133398294557) (lf 3424585))) (node (node (node (lf 2483200005) (lf 12885426183) (lf 2483200005) (lf 2483200005)) (lf 6644080675) (lf 117111747322053) (lf 1925227)) (node (node (lf 927837191354318982) (lf 11274838056) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827831877675) (lf 7315628109) (lf 25233981528)) (node (node (lf 1237015) (lf 117660227125306) (lf 1237015) (lf 1237015)) (lf 864788446912544912) (lf 1761367) (lf 3211559)) (node (node (lf 837756402579759250) (lf 15302656100) (lf 837756402579759250) (lf 837756402579759250)) (lf 1581229) (lf 1826911) (lf 3473749))) (node (node (node (lf 1237127) (lf 15301927012) (lf 1237127) (lf 1237127)) (lf 55528088969221) (lf 127008023060679) (lf 62129722662957)) (node (node (lf 11879587985) (lf 11543273516) (lf 11879587985) (lf 11879587985)) (lf 11068532859376786292772) (lf 1695943) (lf 3187075)) (node (node (lf 100615985488019) (lf 12885819456) (lf 100615985488019) (lf 100615985488019)) (lf 12349513876) (lf 5973401685) (lf 3375413)) (node (lf 10805813397) (lf 106115691372719) (lf 123710025113761) (lf 3424613))) (node (node (node (lf 110511187370117) (lf 109961363914776) (lf 110511187370117) (lf 110511187370117)) (lf 96218610196643) (lf 119310502125765) (lf 61030076833839)) (node (node (lf 29138736029715) (lf 13087703092) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 6107603027) (lf 3178761)) (node (node (lf 10330573011789929414664) (lf 1597552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 101717107974313) (lf 123709622493337) (lf 3350935)) (node (lf 12819095707) (lf 1441187619047604256) (lf 15772459235) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 10469212167) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 1859779) (lf 15839568068)) (node (node (lf 385041) (lf 116558702215196) (lf 385041) (lf 385041)) (lf 97318121824393) (lf 1925325) (lf 13577380161132188794928)) (node (node (lf 117110136283283) (lf 15033876534) (lf 117110136283283) (lf 117110136283283)) (lf 35737416572945) (lf 119311307530389) (lf 3490073)) (node (node (lf 7969822190145161576584) (lf 2080975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819325083) (lf 15101305051) (lf 3195211))) (node (node (node (lf 10000343173) (lf 13422362631) (lf 10000343173) (lf 10000343173)) (lf 124256223805603) (lf 117111478853765) (lf 109412288176133265261609002)) (node (node (lf 2214731785) (lf 13892911144) (lf 2214731785) (lf 2214731785)) (lf 129204227498147) (lf 15906513101) (lf 8255135803)) (node (node (lf 47830836387863) (lf 12483166266) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 12617969311018801217558) (lf 3375401)) (node (node (lf 18143888236565) (lf 126459138850916) (lf 18143888236565) (lf 18143888236565)) (lf 1417373) (lf 140202833862875) (lf 3408215))) (node (node (node (lf 22541666164741) (lf 1106032) (lf 22541666164741) (lf 22541666164741)) (lf 55528894275589) (lf 1646665) (lf 15906726117)) (node (node (lf 1204243) (lf 13892943916) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 62127843418185) (lf 3260675)) (node (node (lf 7895918115861830975622) (lf 1597519) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396146124410372118) (lf 5973401625) (lf 3506485)) (node (lf 4228128799) (lf 140200686117023) (lf 8302034753247350751392) (lf 3359079))) (node (node (node (lf 110512261177481) (lf 15033630744) (lf 110512261177481) (lf 110512261177481)) (lf 127005338443943) (lf 114912455598217) (lf 131407411994799)) (node (node (lf 46732801122323) (lf 116560312827956) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 14430150867) (lf 3178765)) (node (node (lf 84122774184073) (lf 116561655005256) (lf 84122774184073) (lf 84122774184073)) (lf 101717107875993) (lf 1794139) (lf 3473729)) (node (lf 14966841503) (lf 11806492703664705503264) (lf 15772442787) (lf 3359091)))) (node (node (node (node (lf 1597603) (lf 11543085063) (lf 1597603) (lf 1597603)) (lf 106113677861009) (lf 55531042054213) (lf 1612349146651181094)) (node (node (lf 647215) (lf 126454307012636) (lf 647215) (lf 647215)) (lf 96768366002312) (lf 1053962173398220994) (lf 811091)) (node (node (lf 99516071190661) (lf 17047142454) (lf 99516071190661) (lf 99516071190661)) (lf 91882494582086001678942224) (lf 121510599237829) (lf 3391773)) (node (node (lf 50031738724379) (lf 126458065109076) (lf 50031738724379) (lf 50031738724379)) (lf 12953542813) (lf 15101305045) (lf 3440973))) (node (node (node (lf 13221666949) (lf 1695879) (lf 13221666949) (lf 13221666949)) (lf 29140078338083) (lf 125908377182341) (lf 16040943843)) (node (node (lf 5436088337) (lf 125355600674856) (lf 5436088337) (lf 5436088337)) (lf 1053937981860438178) (lf 15906611405) (lf 17114710238)) (node (node (lf 84022336846697872777953286) (lf 109964048269376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959840787) (lf 122609976533143) (lf 3522857)) (node (node (lf 51129505521677) (lf 17047535718) (lf 51129505521677) (lf 51129505521677)) (lf 35738356244527) (lf 140202699612375) (lf 3244381))) (node (node (node (lf 40134926082057) (lf 92369177608216) (lf 40134926082057) (lf 40134926082057)) (lf 30239321546787) (lf 44535120453641) (lf 15906676909)) (node (node (lf 10134659219) (lf 125355869110316) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 123709085556937) (lf 3350935)) (node (node (lf 13745439023113) (lf 14362894422) (lf 13745439023113) (lf 13745439023113)) (lf 105015642742935) (lf 5973286937) (lf 3473719)) (node (lf 4228112407) (lf 140200551866543) (lf 1013430876934635680) (lf 3441003))) (node (node (node (lf 1155085) (lf 17046896664) (lf 1155085) (lf 1155085)) (lf 127005875364007) (lf 972888033719779464) (lf 1144045712696787118)) (node (node (lf 29138736029701) (lf 126455917625396) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 14430134419) (lf 3244303)) (node (node (lf 119307817394327) (lf 126457259802696) (lf 119307817394327) (lf 119307817394327)) (lf 106115288604825) (lf 14967087323) (lf 3195205)) (node (lf 35736342749209) (lf 12953575585) (lf 59930162274341) (lf 3424633)))) (node (node (node (node (lf 1409359877) (lf 12214255623) (lf 1409359877) (lf 1409359877)) (lf 7084274890716363292816) (lf 55531042021381) (lf 130857387704518)) (node (node (lf 1433745) (lf 98967321215016) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 7315529805) (lf 1859795)) (node (node (lf 117110136348821) (lf 109963645616186) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 990910679573217428) (lf 3244321)) (node (node (lf 87421711769747) (lf 125358687682646) (lf 87421711769747) (lf 87421711769747)) (lf 1532077) (lf 14832804045) (lf 3342673))) (node (node (node (lf 188423) (lf 14362402902) (lf 188423) (lf 188423)) (lf 24741763391493) (lf 1630279) (lf 62129722712165)) (node (node (lf 10805715085) (lf 98967589650476) (lf 10805715085) (lf 10805715085)) (lf 59926403964965) (lf 647239) (lf 140203706269886)) (node (node (lf 118207768879251) (lf 117660629778496) (lf 118207768879251) (lf 118207768879251)) (lf 1387137825643986964) (lf 999917878962077846) (lf 3522861)) (node (lf 10478164980977407000588) (lf 34638576148527) (lf 9371950412022486253726) (lf 3342687))) (node (node (node (lf 84122371432581) (lf 102264782405656) (lf 84122371432581) (lf 84122371432581)) (lf 56628540203047) (lf 12101460469257547055112) (lf 1957999)) (node (node (lf 14161240211) (lf 100067638165556) (lf 14161240211) (lf 14161240211)) (lf 7449468967) (lf 1008921229322191048) (lf 3482023)) (node (node (lf 48930482233365) (lf 15302418532) (lf 48930482233365) (lf 48930482233365)) (lf 101167352037526) (lf 123709622509769) (lf 3440955)) (node (lf 10805829783) (lf 7084410014100092207262) (lf 6778806307) (lf 3285391))) (node (node (node (lf 9887797112474236461060) (lf 100066027552796) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1384489) (lf 745549) (lf 70926084202545)) (node (node (lf 46731190509573) (lf 105565330604086) (lf 46731190509573) (lf 46731190509573)) (lf 62125695688745) (lf 46734814781461) (lf 3440913)) (node (node (lf 101715631349909) (lf 14228774996) (lf 101715631349909) (lf 101715631349909)) (lf 864792845361676440) (lf 14967070875) (lf 3227975)) (node (lf 35736342700049) (lf 869299194036617376) (lf 1603336999258325028) (lf 3539321))))) (node (node (node (node (node (lf 1204357) (lf 3342721) (lf 1204357) (lf 1204357)) (lf 106113677910169) (lf 1614019) (lf 15839568098)) (node (node (lf 918828892453732493) (lf 109961632350236) (lf 918828892453732493) (lf 918828892453732493)) (lf 1333088032240467976) (lf 12175328519692063703106) (lf 13577312605488510795824)) (node (node (lf 99516071190675) (lf 13893025846) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605713) (lf 12544200349672429617172) (lf 3375385)) (node (node (lf 7969714099905612644488) (lf 917583) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11585104751532957843482) (lf 51132995575837) (lf 3457353))) (node (node (node (lf 4630683653) (lf 12886007872) (lf 4630683653) (lf 4630683653)) (lf 2886000675) (lf 125907840344261) (lf 7449976939)) (node (node (lf 1187857) (lf 13087604776) (lf 1187857) (lf 1187857)) (lf 10994736874783114616866) (lf 100344827939109294114897932) (lf 3080280)) (node (node (lf 30238247673875) (lf 15033909306) (lf 30238247673875) (lf 30238247673875)) (lf 3691421747) (lf 48934106488855) (lf 3227943)) (node (node (lf 981871590655615122) (lf 15436873830) (lf 981871590655615122) (lf 981871590655615122)) (lf 1581213) (lf 52232909938719) (lf 3490133))) (node (node (node (lf 1368199) (lf 15435874311) (lf 1368199) (lf 1368199)) (lf 29140078338053) (lf 7896134315035445444742) (lf 62129722466349)) (node (node (lf 14027071633) (lf 13087637548) (lf 14027071633) (lf 14027071633)) (lf 11068532857727317475340) (lf 1827023) (lf 3195139)) (node (node (lf 118209782145171) (lf 17047224384) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 48934106603545) (lf 3391797)) (node (lf 8117288054694580748428) (lf 106115691372703) (lf 123709890961617) (lf 3457381))) (node (node (node (lf 110512261111941) (lf 10201194520) (lf 110512261111941) (lf 110512261111941)) (lf 100616656707747) (lf 110514274869385) (lf 13503521126143666798638)) (node (node (lf 46730922074131) (lf 109963242962996) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 5704933395) (lf 3211529)) (node (node (lf 10330573015638421454856) (lf 2080835) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 101717107974297) (lf 119311307448473) (lf 3375425)) (node (lf 14966579355) (lf 1441222253865320496) (lf 15369789603) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 10470088732) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 1613893) (lf 1892455)) (node (node (lf 647185) (lf 117658213859356) (lf 647185) (lf 647185)) (lf 101716168335497) (lf 1794243) (lf 1007715)) (node (node (lf 86321931657349) (lf 125356540198966) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446953) (lf 121510330785989) (lf 3522841)) (node (node (lf 7969822190145161560200) (lf 117661971955796) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104466155389082) (lf 14832853205) (lf 3244363))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 13221568645) (lf 13221568645)) (lf 24741763391523) (lf 125907571875973) (lf 16040960235)) (node (node (lf 3288473609) (lf 116559507521576) (lf 3288473609) (lf 3288473609)) (lf 102816082649251) (lf 14832738501) (lf 1941725)) (node (node (lf 47832447000599) (lf 17047175226) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 12617996333166656798742) (lf 3408169)) (node (node (lf 51129505521691) (lf 15301738596) (lf 51129505521691) (lf 51129505521691)) (lf 864793395117523100) (lf 140202833862871) (lf 3490135))) (node (node (node (lf 40133852209157) (lf 2080775) (lf 40133852209157) (lf 40133852209157)) (lf 88255274378863047984037892) (lf 44535120453701) (lf 130307900350637)) (node (node (lf 1543675923) (lf 116559775957036) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 62127843385361) (lf 3285391)) (node (node (lf 7896026205551489900678) (lf 14227767363) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1396149973036613654) (lf 5973385289) (lf 3522869)) (node (lf 6375612447) (lf 105015911309487) (lf 1013431976714764448) (lf 3408231))) (node (node (node (lf 110512261243017) (lf 125354526933016) (lf 110512261243017) (lf 110512261243017)) (lf 127005875314855) (lf 972891882211819716) (lf 140203773485231)) (node (node (lf 15944596496389) (lf 117659824472116) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 14698586323) (lf 3244301)) (node (node (lf 101715094462613) (lf 117661166649416) (lf 101715094462613) (lf 101715094462613)) (lf 106115288703145) (lf 6376104027) (lf 3522881)) (node (lf 1318945) (lf 1441222253865205792) (lf 8634112179769926238370) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 11543830572) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863905425) (lf 46734143692805) (lf 1612345298024710182)) (node (node (lf 9961593105864873607174) (lf 10469900316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101166412513416) (lf 1679437) (lf 811059)) (node (node (lf 117108257235077) (lf 105565599039546) (lf 117108257235077) (lf 117108257235077)) (lf 97318524526761) (lf 121510599237781) (lf 3490077)) (node (node (lf 50031738740763) (lf 14227996756) (lf 50031738740763) (lf 50031738740763)) (lf 1581243) (lf 123709890928797) (lf 3178833))) (node (node (node (lf 882786900221427845) (lf 14227767303) (lf 882786900221427845) (lf 882786900221427845)) (lf 55528357404707) (lf 7822338331541218279556) (lf 16040943787)) (node (node (lf 5436219409) (lf 126455112319016) (lf 5436219409) (lf 5436219409)) (lf 1053944579064430763) (lf 14832738445) (lf 17114710206)) (node (node (lf 84023517438318590189256710) (lf 12885549120) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482805) (lf 999917878962176198) (lf 3309867)) (node (node (lf 51129237020685) (lf 2080880) (lf 51129237020685) (lf 51129237020685)) (lf 35738356244511) (lf 140202699612319) (lf 3277149))) (node (node (node (lf 79790579942186610048679940) (lf 94568200896536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 30239724216359) (lf 44535120437257) (lf 130307497500845)) (node (node (lf 10403094675) (lf 126455380754476) (lf 10403094675) (lf 10403094675)) (lf 3154468903) (lf 114912724066449) (lf 3391749)) (node (node (lf 48929945346069) (lf 1835075) (lf 48929945346069) (lf 48929945346069)) (lf 855785096552431766) (lf 123709622509781) (lf 3506487)) (node (lf 6375596055) (lf 140200551866527) (lf 1859683) (lf 3244397))) (node (node (node (lf 24740957921293) (lf 92369446043676) (lf 24740957921293) (lf 24740957921293)) (lf 6715398561535624495238) (lf 972891882211819656) (lf 62129856946257)) (node (node (lf 46730922074117) (lf 12080513076) (lf 46730922074117) (lf 46730922074117)) (lf 26941189365801) (lf 14698569875) (lf 3260687)) (node (node (lf 101715094462601) (lf 13422690376) (lf 101715094462601) (lf 101715094462601)) (lf 864792845495992488) (lf 14832853203) (lf 3227973)) (node (lf 18143888220177) (lf 12953526449) (lf 1603340847750594628) (lf 3449251)))) (node (node (node (node (lf 2483101701) (lf 12214919222) (lf 2483101701) (lf 2483101701)) (lf 1335331) (lf 97926090784102505085681668) (lf 130857387704486)) (node (node (lf 1302663) (lf 100066832859176) (lf 1302663) (lf 1302663)) (lf 32438747504683) (lf 6241755205) (lf 1851602)) (node (node (lf 117110136283269) (lf 12482895930) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 972894631594852500) (lf 3277089)) (node (node (lf 120407194837147) (lf 126458199326806) (lf 120407194837147) (lf 120407194837147)) (lf 1532061) (lf 121510330736797) (lf 3375445))) (node (node (node (lf 319495) (lf 1835015) (lf 319495) (lf 319495)) (lf 55528357437477) (lf 56630687899719) (lf 62129722712109)) (node (node (lf 10805715081) (lf 100067101294636) (lf 10805715081) (lf 10805715081)) (lf 59926672416805) (lf 778319) (lf 8657969217)) (node (node (lf 100615985504407) (lf 15033958464) (lf 100615985504407) (lf 100615985504407)) (lf 1387137825643986964) (lf 999917328870719638) (lf 3178801)) (node (lf 10478164982626875768844) (lf 34638576148511) (lf 123710025212121) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 105563317338136) (lf 92918464454789) (lf 92918464454789)) (lf 88858040197222780681601030) (lf 12101460473106039095304) (lf 62129856929895)) (node (node (lf 945840594210685075) (lf 102266661453876) (lf 945840594210685075) (lf 945840594210685075)) (lf 7449600047) (lf 941365585509941392) (lf 3514795)) (node (node (lf 48930482233353) (lf 15435874371) (lf 48930482233353) (lf 48930482233353)) (lf 855785096552431766) (lf 123709622509721) (lf 3522875)) (node (lf 12819112095) (lf 9371810785588751483038) (lf 7181492323) (lf 3309935))) (node (node (node (lf 9887797121270329483268) (lf 102265050841116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786663461) (lf 876621) (lf 70926084186161)) (node (node (lf 46732801187861) (lf 12214362166) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446959) (lf 12544200349672429731908) (lf 3178773)) (node (node (lf 119307817394325) (lf 14362001487) (lf 119307817394325) (lf 119307817394325)) (lf 1531963) (lf 14698569883) (lf 3342663)) (node (lf 10625473221738958618640) (lf 565315) (lf 13134568224772871192612) (lf 3187075))))) (node (node (node (node (node (lf 1335429) (lf 10200743943) (lf 1335429) (lf 1335429)) (lf 123705863954585) (lf 1630403) (lf 15369781444)) (node (node (lf 918828892453707908) (lf 10469629980) (lf 918828892453707908) (lf 918828892453707908)) (lf 1333091880732508168) (lf 1679555) (lf 111225898279995991998988336)) (node (node (lf 117108257235091) (lf 116560447045686) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446957) (lf 121510599237843) (lf 3408153)) (node (node (lf 7969822190145161576596) (lf 1695856) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11585104749883086422042) (lf 1567303803656044572) (lf 3490121))) (node (node (node (lf 4630814725) (lf 1105987) (lf 4630814725) (lf 4630814725)) (lf 11476983971) (lf 112713432342661) (lf 7449960547)) (node (node (lf 1140957193) (lf 109962437656616) (lf 1140957193) (lf 1140957193)) (lf 10994736881380318601250) (lf 14027432133) (lf 25233981528)) (node (node (lf 47830433718291) (lf 125356808634426) (lf 47830433718291) (lf 47830433718291)) (lf 3959857203) (lf 12617996333166656897094) (lf 3309863)) (node (node (lf 981886983952621714) (lf 1835120) (lf 981886983952621714) (lf 981886983952621714)) (lf 1482925) (lf 1576312102422429726) (lf 3539285))) (node (node (node (lf 1630343) (lf 15436144742) (lf 1630343) (lf 1630343)) (lf 55528894341157) (lf 8486430125394151096454) (lf 59930162339885)) (node (node (lf 14027202705) (lf 109962706092076) (lf 14027202705) (lf 14027202705)) (lf 11068532859376786243596) (lf 1958095) (lf 3227907)) (node (node (lf 118209782210711) (lf 13423370312) (lf 118209782210711) (lf 118209782210711)) (lf 1396149973036711974) (lf 5973401673) (lf 3424565)) (node (lf 1302559) (lf 140200686117047) (lf 123709890896033) (lf 3506533))) (node (node (node (lf 92919001391241) (lf 116558433779736) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774371) (lf 114912455614601) (lf 13503516619794991923246)) (node (node (lf 29139004465171) (lf 12080242740) (lf 29139004465171) (lf 29139004465171)) (lf 11745452199) (lf 6107619411) (lf 3227913)) (node (node (lf 10330573015638421438472) (lf 2080963) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106115288719529) (lf 123709622395033) (lf 3408193)) (node (lf 12819095703) (lf 1441222253865320480) (lf 15772475619) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 11274616839) (lf 1335443) (lf 1335443)) (lf 123705863938193) (lf 46734412161093) (lf 61029808365607)) (node (node (lf 385055) (lf 15033663516) (lf 385055) (lf 385055)) (lf 828759099802173576) (lf 1925315) (lf 1007699)) (node (node (lf 99516339658901) (lf 126456051843126) (lf 99516339658901) (lf 99516339658901)) (lf 62125695639569) (lf 121510330785941) (lf 3195163)) (node (node (lf 1269787) (lf 15034122324) (lf 1269787) (lf 1269787)) (lf 12953542837) (lf 121510733455517) (lf 3260747))) (node (node (node (lf 10000375941) (lf 647175) (lf 10000375941) (lf 10000375941)) (lf 29139809902627) (lf 125908377247941) (lf 15906726115)) (node (node (lf 5435957257) (lf 117659019165736) (lf 5435957257) (lf 5435957257)) (lf 129205167022243) (lf 15906480325) (lf 1933532)) (node (node (lf 47832446984211) (lf 12885450816) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 12617996332616565440534) (lf 3424553)) (node (node (lf 18143888187405) (lf 17047519332) (lf 18143888187405) (lf 18143888187405)) (lf 1564735) (lf 123710025162911) (lf 3539287))) (node (node (node (lf 40134925950981) (lf 2080903) (lf 40134925950981) (lf 40134925950981)) (lf 88255274414894044026257412) (lf 48933166964805) (lf 15906726061)) (node (node (lf 5570207763) (lf 117659287601196) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 12396576851988690042896) (lf 3293443)) (node (node (lf 7896026205551422750854) (lf 14228676692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015777091751) (lf 48933972287513) (lf 3359031)) (node (lf 2080595991) (lf 105015911309471) (lf 1013431976714698912) (lf 3457383))) (node (node (node (lf 6198790635083801870468) (lf 126454038577176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 100617059360931) (lf 7969930299079227113608) (lf 140203773452463)) (node (node (lf 29139004497941) (lf 15033860148) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 14295916691) (lf 3162383)) (node (node (lf 119307280507029) (lf 15034024008) (lf 119307280507029) (lf 119307280507029)) (lf 106115288703129) (lf 6241869851) (lf 3547567)) (node (lf 18144022470681) (lf 12953575609) (lf 1876069) (lf 3375481)))) (node (node (node (node (lf 1089541) (lf 12080021511) (lf 1089541) (lf 1089541)) (lf 123708011454617) (lf 55530236715013) (lf 1612349146650951718)) (node (node (lf 1187975) (lf 17046929436) (lf 1187975) (lf 1187975)) (lf 828759099802173576) (lf 5436448837) (lf 679987)) (node (node (lf 117110136316053) (lf 12482797626) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783085) (lf 121510330671253) (lf 3522845)) (node (node (lf 10404368998033204142098) (lf 17047388244) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550840493) (lf 15101305037) (lf 3211601))) (node (node (node (lf 1105927) (lf 14228185172) (lf 1105927) (lf 1105927)) (lf 55528894275619) (lf 8412634141899923931268) (lf 1071986469458690218)) (node (node (lf 82209907429036952849055752) (lf 11275206696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1053944579064422562) (lf 15906480269) (lf 17114579134)) (node (node (lf 84023517546408279781031942) (lf 13893107776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 169328347856932) (lf 999917878962176150) (lf 3440941)) (node (lf 10477894764999764770828) (lf 35738356211759) (lf 140202699579551) (lf 3211615))) (node (node (node (lf 79791760533807327459983364) (lf 98966247473176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56628540153895) (lf 48933703852041) (lf 15906480301)) (node (node (lf 14161191059) (lf 11543642156) (lf 14161191059) (lf 14161191059)) (lf 4228243499) (lf 123709085556881) (lf 3416479)) (node (node (lf 48929945346057) (lf 1835203) (lf 48929945346057) (lf 48929945346057)) (lf 104465954168998) (lf 119311441764553) (lf 3522871)) (node (lf 6375858207) (lf 140200551833775) (lf 6913040483) (lf 3211631))) (node (node (node (lf 24740957888517) (lf 94568469331996) (lf 24740957888517) (lf 24740957888517)) (lf 8486285992611741450374) (lf 972891882211803272) (lf 62129856946225)) (node (node (lf 46732801155093) (lf 17047126068) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622125) (lf 8043744303020015894674) (lf 3293455)) (node (node (lf 119307280507017) (lf 17047289928) (lf 119307280507017) (lf 119307280507017)) (lf 864792845495992472) (lf 14832853147) (lf 3342661)) (node (lf 35736342732825) (lf 12953526433) (lf 1603340847750594596) (lf 3473785)))) (node (node (node (node (lf 4630585349) (lf 12482723847) (lf 4630585349) (lf 4630585349)) (lf 2617548835) (lf 97926681079912863791333380) (lf 127008761233574)) (node (node (lf 1433735) (lf 102265856147496) (lf 1433735) (lf 1433735)) (lf 58827026571307) (lf 7315497029) (lf 25233981528)) (node (node (lf 6641530511650192507012) (lf 13893058618) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751733905) (lf 990909030104334484) (lf 3178789)) (node (node (lf 120409073885339) (lf 14362214486) (lf 120409073885339) (lf 120409073885339)) (lf 1581237) (lf 14832803997) (lf 3391829))) (node (node (node (lf 581639) (lf 1835143) (lf 581639) (lf 581639)) (lf 29139809902597) (lf 98530627489893313900199942) (lf 59930565189677)) (node (node (lf 11879456905) (lf 102266124582956) (lf 11879456905) (lf 11879456905)) (lf 59926403915789) (lf 909391) (lf 211114890494016)) (node (node (lf 118208171548823) (lf 125357211287616) (lf 118208171548823) (lf 118208171548823)) (lf 169328347742228) (lf 1777753) (lf 3244337)) (node (lf 10805813403) (lf 11732412989545260630046) (lf 123710025212113) (lf 3375461))) (node (node (node (lf 110510650499205) (lf 10201096216) (lf 110510650499205) (lf 110510650499205)) (lf 88859811084653856798556166) (lf 12101460473106039078920) (lf 62129856929839)) (node (node (lf 1220629) (lf 105565196386356) (lf 1220629) (lf 1220629)) (lf 11879702699) (lf 1728595) (lf 3522821)) (node (node (lf 10330320810210796666888) (lf 15436636262) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465886920854) (lf 119311441666201) (lf 3244351)) (node (lf 14966595743) (lf 1581121) (lf 6913024035) (lf 3342703))) (node (node (node (lf 86321394720901) (lf 105563585773596) (lf 86321394720901) (lf 86321394720901)) (lf 26940786647049) (lf 745551) (lf 62129722499121)) (node (node (lf 46732801122309) (lf 13087719478) (lf 46732801122309) (lf 46732801122309)) (lf 35737416605737) (lf 12544200349672429731860) (lf 3211543)) (node (node (lf 119307280490633) (lf 1835087) (lf 119307280490633) (lf 119307280490633)) (lf 11584834533905444192282) (lf 999920078253867162) (lf 3375433)) (node (lf 10625612834976808763408) (lf 581699) (lf 1603340847750348836) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14624dbc30707c9 0x10a44b749b98852 0x26644c785470a32 0x151c4b749bb8a7e) (w 0x198430949bd9332 0x80c05149bf84b6 0x20043a249c1841e 0x1fc24e2c7f11387)) (q (w 0x1b643a349c79002 0x1d1e2c986ae8db3 0x121436387ed0f19 0x26c1ed49c98002) (w 0x165c24949cb8132 0x20043cf49cd8b16 0xf1c1e883ac939f 0x274e091834893a3))) (q (q (w 0xce24eac6e10ed9 0x13c429e49d7864a 0x276e3f387c493b3 0x277e2fb89dd8e92) (w 0x4363c6c90d8d 0x1b143ff86f08d93 0x1da24f0c001012a 0x27963f989e38fea)) (q (w 0x200c3a749e787ce 0x1f2a4f5c76513d3 0x13d434e49ed9006 0x27c64f487ee93df) (w 0x1e924f9c3270671 0x90419b47a58dba 0x27de206850093eb 0x1a944fcc6e10ff5)))) (q (q (q (w 0x86405149fb8e9a 0x91c19b49fd8412 0x280611c833693ff 0x1b4e04a86d30df1) (w 0x1be630986950695 0x16437787fd0dc5 0x1fac34c4a03812a 0x1fae10a80a28d33)) (q (w 0x146a502c54312d9 0x1d2a503c10709de 0x20043834a098f4a 0x13ac29a47078e8a) (w 0x282e370874c8e8b 0x184a506c54b12d9 0x13243424a0f84ae 0x284e27585369423))) (q (q (w 0x1fba50ac1f707d9 0x178430e4a1793da 0x286e3fa87f29433 0x14e23abc6e10ead) (w 0x164c28d4a1d89d6 0x1a6c2848606943f 0xd6c0f3814a9443 0x1ffc3c54a2386ae)) (q (w 0x289604a84850de2 0x1d3e3a788030e09 0x692513c8030fc1 0x17ac34e4a2983ca) (w 0x28b62f286069457 0x2282517c3710529 0x174a518c36f06e2 0x85c0c54a33842e))))) (q (q (q (q (w 0x208400a4a358ace 0x1fd43e149199232 0xb1c2fc87370f87 0x3722fcc5d70c86) (w 0x41c00a4a3789de 0x20dc4bd80a29473 0x28f62a186a29477 0x253c00a4a3f8d7a)) (q (w 0xdc41b988de929f 0x290e4e787f09483 0x10943044a458a02 0x15940838188884b) (w 0x29264e18766948f 0x187a387c7ff0e1d 0x27e43504a4b8886 0x27941f5476d8eda))) (q (q (w 0x27e635e86a107d7 0x150c526c4e10a01 0x179451c851c949f 0x85c0c24a398d36) (w 0x11cc253843894a3 0x13b428d4a5388ea 0x295e40087c094ab 0x1f0252cc3190145)) (q (w 0x1f9c39c49c7938e 0x1c5e37087168e73 0xd5252dc6db0e91 0x7740514a5d8786) (w 0xd52171c2e314bf 0x9a452e4a6184ca 0x1f143f387a294bb 0x29964ee85fa94c7)))) (q (q (q (w 0x299e202840708e5 0xf1c35a4a69802a 0x29b62eb85fa94d7 0xcea537c3250675) (w 0x9941ad4a719416 0x29d6214860694e7 0xfb253bc76d07d9 0x110c29c4a7993ca)) (q (w 0x29f61d883e294f7 0x1a8453fc6db0fed 0x194c35747c58f8a 0x2a0e13682949503) (w 0x2a1625784ad0d5d 0x86a543c3d906b1 0x2a262e485d303be 0x2a2e31c85810d5d))) (q (q (w 0x2a361f68a49067d 0x29ba389c8010e25 0x180a547c6a1138a 0x27143504a918bc2) (w 0x2a562d6853a9527 0x28a54bca090a01 0x289c3e54a9984d2 0xf241e580a28f97)) (q (w 0x2a6e35e89a6944f 0x174a54ec7c514d9 0xebc1f44a9f89a6 0x2a8634d851a87d3) (w 0x2a8e2b281110309 0x2a9613483cd06a9 0xd62553c3d106b1 0x8340c243cf879e)))))) (q (q (q (q (q (w 0x167c275851a9553 0x1ada556c1111557 0x9441154aaf8b5a 0xf4c1ea80a29563) (w 0x2ad653c86a29567 0xe0a36ec6dd0e29 0x121238ac32d0762 0x1794302478b8f16)) (q (w 0x2ae62148602956f 0x1e8255dc4df0a6d 0xb9414b47a18fea 0x277419b4abd85de) (w 0x1a3434885fb157f 0xce434b85009583 0x116c05784589587 0x2b1e2708528958b))) (q (q (w 0x189e31286270be9 0x1b12564c1e30345 0x175c2fb4acb8ffe 0x2b3e1938336959b) (w 0x1212568c14114f5 0x2212361c6c30f12 0x1ada3c4c88b0a9a 0x164c3c44ad3878e)) (q (w 0x8642e885cd09b2 0x1adc17883cb0146 0x225435e887f0d66 0x14fc444880d0b5a) (w 0xf2435a4789911e 0x124c051862d15ab 0x174c35784d309b2 0x1af443f82170b26)))) (q (q (q (w 0x2224441880d112a 0x22142a588510a7e 0x16ac2a1888b0a8e 0x1e24446888f0b62) (w 0x225256bc6a50d42 0x2b6e43f8ad98d7a 0x2b5c2c985cd042e 0x150c44788511116)) (q (w 0x1a843c4888d0a96 0x1e2644b86a50a7e 0x2b5e031842b08e5 0x180a56ec1150a39) (w 0x13b428c4adf8bc6 0x2b8e0f683e695c3 0x29d2572c13d0145 0x13c429a4ae78bc2))) (q (q (w 0x192c3024ae98b52 0x181a576c5e115d7 0x13ac34e4aef8866 0x2bce2f0860695e3) (w 0x1bf257ac4ed0a3d 0x408086c10ffa 0x1bd43ed87608203 0xfea37ec095077e)) (q (w 0x2bde109831f06e6 0x1ea22bbc5770349 0x3dc19f47a99006 0x2bd62c68af495f3) (w 0xa1257dc9c5066d 0x95c1414afd84ae 0x2c064e2833895ff 0x292a581c257068d))))) (q (q (q (q (w 0x154c3534a4b8bc2 0x2c1e0a0835a960b 0x10d23f5c2070fd5 0x181430384af005a) (w 0x1812584caef052a 0xc9c5004b0b8bc2 0x2c3e2168606961b 0x27362f189cd0d5d)) (q (w 0x1fe4385c7bd0e15 0x2c4e35381611623 0x154c5828b1102c5 0x89c15b4b1180a6) (w 0xeec1a342b785ce 0x94430a4b1584aa 0x1214366878e962f 0x1e3e11d82888d9b))) (q (q (w 0x1a9a58cc42f0c11 0x9941ab4b019602 0x2c762b38a9e9637 0x26d20b8c171051d) (w 0x2c864a28b1f8d7a 0x2512591c54d0d49 0x3dc2804b258762 0x5041b58358964f)) (q (w 0x2cae1d783569653 0x1402596c14106b1 0x17fa597c5fb0d26 0x175c2fa4b318826) (w 0x2cd652b872c9667 0x1c2639887e70e11 0x1f063cf87c1165d 0xf9a597c6bd0d4d)))) (q (q (q (w 0x1e342424b3783ee 0x2ce63f886a48f1b 0x1cba36bc7c10dae 0x12c430447c193c6) (w 0x1cbe3fa872e93c7 0x13fa3e0c7c10511 0x138459dc6a51486 0x2cfe1368356967b)) (q (w 0x1a9216fc2df0569 0x1af455a4b4193e2 0x1b6e36d87309687 0x69a53fca7f0e61) (w 0x27ec19c41a783ca 0x2d16206845a83cb 0xcf25a3cafb0d49 0x175c3084b4993ba))) (q (q (w 0x1bc637880949697 0x1c325a1c3071685 0xc5c05146e18dc2 0x10f430a4317863a) (w 0x2d3609683488e1b 0x1cc25a7c2651445 0x1a5c27f473194b6 0x2cce2098b3294b7)) (q (w 0x27825a8c24114dd 0x13fa5a9c129024a 0x27ac5a64b558d1e 0x2d5e1d8832d07c6) (w 0x17d25acc06d08e5 0x1504209850114c6 0x3dc0b34b5b89c2 0x2d7e1d7835e96bb))))))) (q (q (q (q (q (q (w 0x297a5b0c9e70d45 0x297e1ad835905da 0x2d8e2ca85610a41 0x146a5b2c58d0afd) (w 0x146a5b3c4eb0aae 0xc941a54b698b3e 0x59c383833896d7 0x2bfc59a85f696db)) (q (w 0x9041444b358bae 0x12163c8848496df 0x1e7c07e8a5b1601 0x1e4635187f11002) (w 0x2dc619c8a0909fd 0x29725b9c9ed0e55 0x17a434e4a5d86ce 0x290e52184fc96eb))) (q (q (w 0x1f8a373c7ed0dcd 0x1a243f9c7f30fea 0x1adc1d7834696ef 0x1dd63f6877496f3) (w 0x2dee3fe86c10001 0xaca5bec2a90455 0x20840514b7f8c6a 0x2e0e03282949703)) (q (w 0x2e16135866f0c39 0x3225c3c4e10a55 0x1ea43f74b8980ce 0x2e3651386b69717) (w 0x17425c7c1410315 0xf640514b9189b2 0xc7c52c4b9387ae 0x2e561928a0094b3)))) (q (q (q (w 0x2e5e12382391165 0x2e325ccc3af1605 0x2e362d685d109b2 0x2e6e1e283c30145) (w 0x2e7625684a908d9 0x2e7e2ba85730a69 0x60a5d0c26906ad 0x4f454c4ba38272)) (q (w 0x14da54cc35906ae 0x13ec2fd4ba58276 0x290c35144fb8d26 0x1a8a5d3c4e10a86) (w 0x9045a34ba993e2 0x156c5c64bab864a 0x10e62028438971b 0x2c0a5d6c5431331))) (q (q (w 0x9044694baf864a 0x2ece2a8886a9763 0x14ea37ac7db0de9 0x2e344914bb58886) (w 0x10451a4b8d9042 0x13042e84bb78086 0x16bc29d4bb9898a 0x19a435a4bbb827e)) (q (w 0x1bbc3fe8718977b 0x2f062a6896e977f 0x2525e1c0df0309 0x18b435a4bbf977e) (w 0x2f1e12089ac978b 0x2f26429824110d9 0x2e025e5c06d0319 0x1141aa4b81923e))))) (q (q (q (q (w 0x2f3e0518bcd8086 0x60a5e8c1410a75 0x10c00180410242 0x4e40904bd38016) (w 0x2f5e019812097ab 0x2f66021804506bd 0x1d343cf8a5b0671 0x1fec3f8876f1002)) (q (w 0x1e7e2b986b68e9b 0x21a20a3c14706b1 0x21a52dc5430aa2 0x2e240c684b5005e) (w 0x1b1c3884bdb80ce 0x8aa363c1970002 0x103427e42ab8556 0x48c128834a97bb))) (q (q (w 0x1a66401869897bf 0x2f862fb86950675 0x93436087fd0e3d 0x1a542fb46c18002) (w 0x2f962f2822a97c7 0x1d62171c0c305c5 0x1dbc3ae47599006 0x1fdc4ed85fe8ebb)) (q (w 0x2f9e09185389007 0x25f4c05d051d 0x8fc36446c58d8a 0x1bfa5f5c32b0652) (w 0x252565c0011596 0x2fb638186f58dea 0x14a25acc44316b1 0x186a5f7c4e1025a)))) (q (q (q (w 0x16b42e64bf18886 0x2fd61e383fa97e7 0x28a5fbc5d70c25 0xbac5bf4bf989b2) (w 0x111e203844696ff 0x1122222c4070889 0x13142dc4449880e 0x16ee26285ba8b73)) (q (w 0x19ca2f6c40b0bd9 0x101421b4673898e 0x13de20484f6886f 0x9e25fdcbad131d) (w 0x11413a4279808a 0x19c6263867084eb 0x53213bc04504ed 0x10c0a4414d8086))) (q (q (w 0x53e021814e8293 0x136a0a5c0430295 0x130426e44db8982 0x1be020806e8983) (w 0x10d2038c04100e1 0xf4435d4435880a 0x4d601d813489bb 0x134209bc03b026d)) (q (w 0x12e426744d18972 0x10fe01f843e899f 0x152220c03f0881 0xe402b40558072) (w 0x16601c805880af 0x108220ec3fd0839 0x12f42d3442187fa 0x199e25f86668b4f)))))) (q (q (q (q (q (w 0x199220fc3fd083d 0xf412f4665897e 0x4ce01d813284bf 0x98212ec03d04b9) (w 0x1b45174261807a 0x2b5e2b28ad6945f 0x27325b2c4ed16c9 0x15445ae49cd8816)) (q (w 0x2fbe2a28bee96bb 0x26ea501c0391405 0x299c52949bb975a 0x28e62058a3894a7) (w 0x2c22533c5431679 0xec5a94b098012 0x2a661b58a98967b 0x2368c6d10001))) (q (q (w 0x1b3c00046cb8d96 0x1b3e36a80288003 0x252014c6df0051 0x1bbc04a46d58de6) (w 0x25637b80948dbf 0x129205bc6fb016d 0x1ec42b844a58f26 0x18ae3e9862a8ae3)) (q (w 0x1f3a377c7e70f09 0x1f9c3f246f38fce 0x1bee3de87868def 0x1b3a3c2c7bd0f59) (w 0x1fd43c146cf9002 0x1cee3b7873a8f07 0xa2399c76f0e65 0x1ff436f40298ede)))) (q (q (q (w 0x1dbe3ff87728dbf 0x1e2a362c7ff0d89 0x1fb43bd47738ffe 0x1c063f687008ef7) (w 0x1c92390c7ed0e41 0x1f6c36547258fda 0x63dc80008d97 0x1ba204ac7b90129)) (q (w 0x1d8c39446e98ec6 0x1b463b186d08e53 0x52205c40b0029 0x121c00a4405880a) (w 0x10262048014890f 0x52247c48f0029 0x123400a4407880e 0x1d8e4a58014891b))) (q (q (w 0x523c3c9470029 0x229400a478b918a 0x1eb64b380148f27 0x523d8c95b0029) (w 0x257c00a47b99106 0x1f3e4a980148f7b 0x523e9c8e30029 0x23fc00a47db9262)) (q (w 0x1f9e43080148fcb 0x523f6c9570029 0x44249401592c6 0x2600484928023) (w 0x124a009c0130925 0xffc21f44939052 0x11061ff8440887f 0x110221fc4bb087d))))) (q (q (q (q (w 0x130c22344418976 0x11162618444888f 0x101a224c4c30891 0x20c43b14407808e) (w 0x124e41984928987 0x1e2a3b1c82d0f0d 0x20443c94787902a 0x1e4e42787ac8f17)) (q (w 0x1ee23d6c8430f61 0x211c3de47b1901a 0x1ef641d87ce8f73 0x1f4a3e7c837129d) (w 0x20943ed47d39032 0x1f9640e87e48fb7 0x1fb23f3c8090fcd 0x212c00a47ed907e))) (q (q (w 0x1fd648f8b8c802b 0x1f3a3fec4050a3d 0x68424647ff8022 0x200619283468343) (w 0x2242406c3250691 0x1a62414c8750482 0x12bc28f48338bb2 0xcac36448378966)) (q (w 0xf441c648618652 0x22962f1869c9107 0x2316435855312dd 0x238e2a3855310d1) (w 0x238e4718a0d10c5 0x23fe439855312ed 0xce4498c9c30ea1 0x21aa4a3c325101a)))) (q (q (q (w 0x1ef24a5c9990a96 0x2f3a4a7c7e70a96 0x2f0a4a9c31b062a 0x282c40683390246) (w 0xc943f787fb13d2 0x19a42f3863692af 0x614146818692b7 0xa36128834b0246)) (q (w 0x25544bf883d13c1 0x258e4d1823712bf 0xa224b3c6690c35 0x2641904a0d847a) (w 0x1814257843496a7 0x8b41424b8d8c0e 0xc0c3454bad84a6 0x2f3e11e8b349787))) (q (q (w 0x1ada5fec2531679 0x9545fe4bff8b46 0x13c11d86ce97fb 0x13e07d8077082a) (w 0x1ec220ac0130ffd 0x2462367c0130022 0xd1a3ffc0130022 0xbfc1f24c0197fa)) (q (w 0x4400987869807 0x439a82a4980b 0x13cc0098408854b 0x14ec29b804709e2) (w 0x30263218b30980f 0x2802605c0f70671 0x243ed4c0d9386 0x1f4a607c0130022)))))))) (q (q (q (q (q (q (q (w 0x304600980110012 0x3012609c4e509fd 0x1d41634c058012 0x12c1424c158602) (w 0x30660298288982f 0x1a2a60dc6390d5d 0x243ff4c1d8992 0x307e2eb86148fff)) (q (w 0x308636a877b0881 0x1a0a611c43b08b1 0x18b43024c258cb6 0x292c30d82ef0ce6) (w 0x9da613c4430bc2 0x1ea43824c2985da 0x2400887e48e0b 0x223a482c9050026))) (q (q (w 0x34c0a54c2b83ee 0xd5c1ad81e7185b 0x30c63168670985f 0x3042619c23d0bed) (w 0x194432588e991d2 0x30d63e485fa9823 0x1d223c0ca570f01 0x8e460c4c378de6)) (q (w 0xec01c81629873 0x30f61d588949877 0x1b3a5d8c2391761 0x24dc60746cf8012) (w 0xa8c36186ea981f 0x30fe16382c300f6 0x1e9419d8697164d 0x17ec3e487c71416)))) (q (q (q (w 0xebc32d86b49883 0x2420a4c438d06 0x1754128861c882b 0x17da622c5f70506) (w 0x48c0b04c478baa 0x18ec2ec85f69893 0x4c008878a8c77 0x1dca455c8ab0012)) (q (w 0x312e31d85ff0832 0x27ca626cacb026d 0x15b427f4c4f81ee 0xecc1f24c5189c6) (w 0xed41f342f985f2 0xff42804c5383e6 0x1b143914c558802 0x1b343da858698af))) (q (q (w 0x13fc24e85008d9b 0x12c013828898b3 0x4dc1d88c0098b7 0x300634b84e109ca) (w 0x3176204840b0d39 0xc341f5c3eb0d4d 0x318632989ac98bf 0x1544631c30d1569)) (q (w 0x1ed417c86f498cb 0xea443b47b58b0e 0x1a2c3218c67874e 0x1e543b8841f099e) (w 0x183c15d868298d3 0x93c1998699070e 0xa1c10f86c504c2 0x31a402984131832))))) (q (q (q (q (w 0x254378871f0e4e 0xcd41d883b30dbe 0xc3462d81f70eb2 0x1ed4355856f07ca) (w 0xc3462a84ff0a02 0x3004588460f83ee 0x1b7c37a8c690e06 0x1fdc37b87ef13d2)) (q (w 0x31940fb86e11876 0x1a9c3fd873318b6 0x141417c830d0aa2 0x7dc30784e30f6a) (w 0x27543f78c5518ca 0x30ec3fb86f70e66 0x154435387fb0dc2 0xecc5f68c008c1f))) (q (q (w 0x5840b38c5f0096 0x1b8461d87ef13d2 0x1ed62a886a70ff6 0x1b1411082250505) (w 0x4dc1c381630096 0x1bd43878703032e 0x30ec1d883b30de2 0x125c282422583ee)) (q (w 0x8941f244998932 0x1a3c27084e50f6a 0x183c23d8c590d2e 0x1fbc3ac830d18aa) (w 0x1fec370873313aa 0x317a112c5510d4e 0x1a2223dc3b503e6 0x894307c4b9097e)))) (q (q (q (w 0x1a9c3fb86f708f6 0x21fa112c551061a 0x5923dac39f0752 0x1e325f6c03b0072) (w 0x1b1436486f10cbe 0xa0c00e82868cbf 0x300662c86cc803b 0x59a62fcc5109fe)) (q (w 0x17da632c05103f6 0x9045f04c698462 0x2f8631c8653124e 0x31ae181830d1181) (w 0x1fec3708c650449 0x154435387f1139e 0x8b415082c2844b 0x1ad45c980a50cbe))) (q (q (w 0x23ec0958c5b0b06 0x2b1c5278a67024e 0x168c2d6893b17de 0x1ed449e88c10b9e) (w 0x89449b8825128a 0x12e4264865b0932 0x18e4635868b0d06 0x1ea4357839f074e)) (q (w 0x1bdc399873b0fde 0x1fec3708c3b0fee 0x1a9c3f889cf18aa 0xebc35a42258aa2) (w 0x195c32788e88933 0x16ac1d78c031176 0x132432d85cf0d6a 0x313c345868311de)))))) (q (q (q (q (q (w 0x23b249bc639061a 0x23bc46d85ad17de 0x196c2e78a6b0b46 0xc0c34586830992) (w 0x24dc46f83a31176 0x1abc62788ef0c72 0x894627893791ee 0x282c4ea87ef0f52)) (q (w 0x1a9c3fb86f70ff6 0x8b436242258aa2 0x7ec0ac86f10512 0x221c23d82f9156a) (w 0x319c635880b1102 0xe7c1d383a90f6a 0x1a9c3fd873313aa 0x3c407280f5126e))) (q (q (w 0x1fbc3d4822501ee 0x1bdc3fd8a0b13aa 0x8962a886a70fee 0x235a23dc3a91129) (w 0x11ec0fb83ed05fe 0x1fec4ea8943074e 0x11ee1cf85510d4e 0x1fec5058c4f11e9)) (q (w 0x89423d85510d4e 0x11ee2ad8bf2844b 0x4c00480110029 0x261e3288937930e) (w 0x59a62dc657126d 0x2ad2636c05103ea 0x2454635887d03ee 0x31be1cf83a70752)))) (q (q (q (w 0x10345f089cd0c11 0x2c9c49388bf124a 0x2be434b82410472 0x31bc46e80f71602) (w 0x1fc450589cf14ae 0x247c2a886a70ff6 0x21a2112c2251256 0x6bc0d98aaf14ce)) (q (w 0x300c1f682c7075e 0xbfc43589d50e76 0x6cc3fd86a08367 0x21544288639047a) (w 0xe9c1d486af10ba 0x2fcc52d41b3873e 0xcda4e6c53f1766 0x6cc42b83271792))) (q (q (w 0x126460141b38bde 0x215c32d839f10ba 0x21541818b0d0d06 0x1abc43886390ca6) (w 0x282c37b81b310da 0x1a9c3fd87f713aa 0x89442d8873139a 0x8964bd84148367)) (q (w 0x5761f6815d0d4d 0x1b6c3b387f116de 0xc3456787491386 0x16b44c644158482) (w 0x2d0c29f854b0b9a 0x233444581f7131e 0xe7c1d383a91272 0x1fc40ae82888933))))) (q (q (q (q (w 0x1d244e186db0ece 0x194c4668b0d0472 0xc3420a89910d5e 0x263c557898c82bb) (w 0x2c04483854b078e 0x222c11c80ef151e 0x24e41d183a5119a 0x1264475832702ba)) (q (w 0x24844338995132e 0xf1c1ab415d8366 0x312c32087728367 0xef41a444158c76) (w 0x18ee13082868933 0x1906144821f050d 0x18224bdc1f307cd 0x7ec36a49cd8bca))) (q (q (w 0x93e38f824e9767 0x1c7e1a38bfd0691 0x2f2611682530505 0x18423c7c04b0f1d) (w 0x7dc5a14be18cba 0xea444c88751897 0x282c627889b074e 0x31be2a886a70ff6)) (q (w 0x214c1cf8c4f1135 0x282c63788a1115a 0x214c2a886a70ff6 0x2282637c8b7115a) (w 0x13c434e4c71873e 0x31d6183889898e7 0x227a63bc9e507c9 0x27da0aec15d18de)))) (q (q (q (w 0x31545124c6f81be 0x176c6344c799876 0x12e425f868098d3 0x31f61e3835898f7) (w 0x1a0a63fc55312d5 0x7ec1f64c8185e6 0x25845124c838616 0x25945124c859092)) (q (w 0xcb45814c87909a 0x202c4408a249913 0x1e342ed86c89917 0x93e5bd824e991b) (w 0x1262647c6930c29 0x2c5224cc32d0252 0x17642fa4b15865a 0xb6c16982829923))) (q (q (w 0x32563bb841e9927 0x30ca64bc4c90ba5 0x13942804c998bb2 0x25bc22189989937) (w 0xef41dd86d4993b 0x28561868a14993f 0x29ea526c5451499 0x1842650c14509e6)) (q (w 0x19b435a4ca38cb6 0x329e34d851c994b 0x158c654c5ad0e89 0x10a465386069957) (w 0xcbc19886c4995b 0xc0c3218b34865f 0x2e6c1fd4caf847a 0x32c61b4821700d2))))))) (q (q (q (q (q (q (w 0x32ce095812713c1 0x16963c685a50da9 0x2872157c2af0455 0x13a44e44cb58282) (w 0xd941ad44e789ce 0x326631f8c98996f 0xd5c1ac827315c9 0xce2572c3691736)) (q (w 0x3b40b34cb981de 0x16ac2e64cbb8096 0x164458e45898b12 0x174c2d88bf8997b) (w 0x32c451a4bf98b9a 0x10da658c3690282 0x330628d8cbf8066 0x2c0c30b86f30ea5))) (q (q (w 0x2a4c19c4cc384ae 0x331e0ed8148998b 0x2caa620c2411881 0x2a5c19d4b2b84a2) (w 0x90462086950d26 0x3326206846e9883 0x1bbc308867508b1 0x29343ce87a313da)) (q (w 0x175c2a7843d16b6 0x89c1594ccb8826 0xcee125833a999b 0x10fa666c2e71999) (w 0x1ad2667c6c50ef2 0xce2668c2ed05de 0x1c0c09a4a099412 0xd2c1a386cb03a6)))) (q (q (q (w 0x334e32586ae826b 0x187a3e0c7c107d9 0x19443ff4cd58bc2 0x1a7266bc91f0c96) (w 0x328c3594cd98bc2 0x336e31686ae9947 0xf8a66ec5931249 0xd8c5a74cdf8ed2)) (q (w 0x338e2f2869c99c3 0x3396294870502c1 0x2462673c43d1245 0x2462674c10b023a) (w 0x3102675c115020e 0x1ccc60c4c4181ee 0x1cc460c4ced8f92 0x17d453184fc99df))) (q (q (w 0x33ce17f8bce99e3 0x19c267ac0f7128d 0x16ac35b86b305e2 0x33e64e787aa99ef) (w 0x33e42934cfb89fe 0x19c267cc4e109fe 0x1f2c3084cfd8792 0x27d619289f48f97)) (q (w 0x1a2267fc6430d05 0x90456647cb8f96 0x340e2158adc9a03 0x1a72682c58d0a35) (w 0x1a4c3084d078bce 0x342e091853a9a13 0x33262fd80491991 0x62a686c4eb0a31))))) (q (q (q (q (w 0x13842934d0f8246 0x344e3298b0a9a23 0x34560c680d3029d 0x1ee36f86eb00f5) (w 0x14d40f480d30291 0x2abc49646eb8a72 0x2a1466b84369a2f 0x146c2d480330d5e)) (q (w 0x13ac2c985cd0a32 0x34662f28b8c99af 0xfa268dc27106bd 0x10342fa43e983da) (w 0x347e08b83429a3b 0x4ca690c43d08b9 0x13ac4dc4d23819a 0x349e01582949a4b))) (q (q (w 0x2fae19f8beb0671 0x11ba694c2410505 0x104c6204d2b818a 0x34b65f183369883) (w 0x1b1443080e30671 0x328a697c6f10daa 0x48c1ad4ca38b46 0x34ce37987a29a63)) (q (w 0x95c57e84510c29 0x1e063c084589a6b 0x91c45f4d378bea 0x34ee08885209a73) (w 0x58c07280f50d89 0x34f621e8b8681eb 0x1ada69fc6970a55 0x14ec279814903ce)))) (q (q (q (w 0x18526a0c5ad0a6a 0x103428c4d438d2a 0x95412989e09a8b 0x1ede3db85a69a8f) (w 0x185a6a4c21f066d 0x10f45918d4b942e 0x353e09e8a869a9b 0x2b346a8c9c70d49)) (q (w 0x95c34a86129aa7 0x6742bf4d559606 0x1e7c67e86b2833b 0x2bc34545738ae6) (w 0x1af4495479f815a 0x355e12085fe99fb 0x3f46acc413149d 0x35761238b469ab7))) (q (q (w 0x92c58080e70d89 0x17d42ff86950446 0x19fc35387f114ae 0x91c1894d5f8d7a) (w 0x35862ff8d570627 0x39c6b1c2370d91 0x1f245058339066e 0x10dc00b88611ac2)) (q (w 0x357c26884950936 0x1bc436a873d0f2a 0x103422585ef0dbe 0x90418944d1816a) (w 0x24b455789228627 0x74c0eb86930a52 0x295c1f385f5075e 0x1fec3f887a913aa)))))) (q (q (q (q (q (w 0x1af433f86a70fde 0x247426881f11256 0x1034492881f122e 0x39c07c86c889a3) (w 0x19fe34a85db0672 0x1b1439ec0e70671 0x357e11b824b10c2 0x13446b0c2fd1255)) (q (w 0x1a0c16e866689a3 0x248c2a384d107ca 0x158c28d852109d6 0x17642eb89250b26) (w 0x1f643fb86f713aa 0x24ac19b85f101be 0x216c48b881f0cfe 0xce407e892101de))) (q (q (w 0x1a5435087fb1416 0x1ffc13382aa89a3 0x208427784ed14d2 0x337428d4d65923e) (w 0x11dc211842b1aca 0x134448d856500da 0x248442d889f117e 0x3f40778241048e)) (q (w 0x282c19c833701be 0x1a542ea86a10ff6 0x33f426485d71252 0x1a2c169866689a3) (w 0xcdc3ec85f10d02 0x1fdc50586f70cfe 0x245c35e86a10ff6 0x175c2ec8695103e)))) (q (q (q (w 0x2bec35044d189a2 0x24aa2f8c6950482 0x286c35044d189a2 0x104c2a685008cff) (w 0x137c275892101fa 0x345e1d78d1699bb 0x3596136836b06ad 0x17d26b3c32511f2)) (q (w 0x14842068d699836 0x164c6b3833901be 0x248c6ad89210ac6 0x295c1f283af1a2e) (w 0x1fc44ea8a0b139e 0x7dc42d86a10ff6 0x227c67e84d114ee 0x1b5268bc9250482))) (q (q (w 0x7c40fc8b810596 0xa3c1f3813d00ce 0x359c1b583af06b6 0x23e4136881f123a) (w 0x48c5af4d5b864a 0x7dc2a98b1307ce 0x23e41368d5b10b6 0x245c19c832510c2)) (q (w 0x1fec50589d5103e 0xc444954b5f8d42 0x23e41dc86d51ab7 0x216c40f891d1aca) (w 0x24a444f82d1075e 0x7e46b086f09acb 0x1b146b283e703e2 0x2d7c07380ef0d92))))) (q (q (q (q (w 0xbcc35087fb13aa 0x24744948cfd1a2e 0x8dc48d881f122e 0x2d7e120889f0496) (w 0xb4e16982cf0c25 0x1b5436488610e79 0xf9c0f881f905a6 0x1fec4f689d51416)) (q (w 0x248a68bc6a10fde 0x2c8c2a389211956 0x16b429a4d618d4a 0x2b0a6b2c55d19ba) (w 0x1fec3f88a0b139e 0x2c8c07e84130a9a 0x2d4056845e9587 0x19de2fa86770626))) (q (q (w 0x6dc0de856f0331 0x22604481f90152 0x6dc0de856f0f19 0xc4c03e81f10cba) (w 0x19dc20880890de2 0x1cfc393825d0c26 0x436286ed0e22 0xce4192832b10c2)) (q (w 0x92c11b82470482 0xb4c52b89c30e26 0x18546558ce680fb 0xee4496825d124a) (w 0x1bc418986bd1a2e 0x90440f8917123a 0x2b0c490824b046e 0x1a943f789ed05a6)))) (q (q (q (w 0x156428e40a989a2 0x103421e892319ba 0x2d4056845f08ba 0x216c3a087270152) (w 0x39c07780010d8a 0x27b437d807d01be 0x247435287ef0ff2 0x8dc268881f122e)) (q (w 0x273c56189210496 0x216c655892c80fb 0x154c49189250153 0x1f43f840b58a8e) (w 0x2b0c49080b50d4a 0x7e41db86d480fb 0x2d655a83e503e2 0x2d419c80e70d91))) (q (q (w 0x1c9436a40b5864a 0x185416e825d0333 0x32d4491843d0c22 0x216c2b180b511f2) (w 0xf940f881f703f2 0x27b44ea8a0b156a 0x247435287ef0ff6 0x2d6492881f122e)) (q (w 0x151c2a980a91245 0x1f44928cfd016a 0x18342238ac31242 0x90411b824b16be) (w 0x1f648d84d11042 0x276c2fb86390e8d 0x16b449640a98e92 0xc9447c81410a6e))))))))) (q (q (q (q (q (q (q (q (w 0x1f426880a9066e 0x154c42d853f124a 0x24842a3892309d6 0x1a9a05ac91b0a9a) (w 0x164c29041b799fa 0x248442d83138ac6 0x37c07e80ef081a 0x295c19f84118bf6)) (q (w 0x6dc3fd87f11416 0x1f42688925016a 0x1034532833e80fb 0x2d628d851901be) (w 0x103418946778b26 0x1a843f88a570bf6 0x3bc42d892519fa 0xc4e268833f01be))) (q (q (w 0x9b414b82e30319 0xc946b388f906d6 0x622376c91f1042 0x62a389c18d03b6) (w 0x1bf239fc36b027a 0x2a44924741815a 0xfb2054c4d10626 0x1b2436a81f91ab6)) (q (w 0xee41db833901ce 0x207c48b891d064a 0x1fac675818c8627 0x247c410826904ca) (w 0x1fac39f478d86d6 0x1e34147831512a6 0xebc18988f906d6 0x158467e891f1042)))) (q (q (q (w 0x345c1f2431380da 0x1e3635087fb13aa 0x16469781d302bd 0x1b1438886e50112) (w 0xfb4195886105a6 0x216c07781f70672 0x1b8438b878d0626 0x1fec4f689d51416)) (q (w 0x249467e86a10fde 0x134440f8917123a 0x92c11b807d0896 0x91c45f8241113e) (w 0x1fe435040898152 0x48c024815f0e16 0x23e4136835f0526 0xbcc1d780ef064a))) (q (q (w 0x33f40fb83e707da 0x90444f80891252 0x3bc67e8cc50152 0x1a8a4a9ccfd0eda) (w 0x2a0a532c7691436 0x33f45494a8386d6 0xc4c57189569587 0x33f435087fb13aa)) (q (w 0x91c45f8ac30aca 0x216c0368a8311f2 0x224494807d12a6 0x8dc1258241113e) (w 0x2f52044c9250152 0xdac136835b1a4e 0x331419286ed11f2 0xcd4492856719fa))))) (q (q (q (q (w 0x22449080fd0352 0xd7a054c07d00da 0xebc370826d1892 0xc941f387fb11f2) (w 0x33f45808a650d46 0x2a442d81f70aa2 0x2a6044892101fa 0x23e40a08a951259)) (q (w 0x216c2218cfd151e 0x150c2a889251246 0x270c3f881b70a7e 0x2a444f8241067e) (w 0x22449080fd00fa 0x248c594885a8153 0x2fe20dbc5430aa2 0x24b454c809b042a))) (q (q (w 0xebc48f88210ace 0xfb405680588627 0xc4c42d81f702ce 0x1b940db87910b02) (w 0x1e3447c86c5075e 0x92c192832b113e 0xcfc19c8241046e 0x1fec4ea8a0b0dc2)) (q (w 0x207c48b891d0d42 0x3f403e844b09a2 0x24840548929124a 0x24b202cccfd0112) (w 0x1fc435285430fea 0x90407e833f1386 0x1f602c8915042e 0x18b447c8a6b1259)))) (q (q (q (w 0x24ac3a387ff195e 0x19dc1d184ed117e 0x175c03e8921197a 0x245410b8241123e) (w 0x63203ec56700b2 0xda45728bf5017e 0xcfc4fa80df11f2 0x85c120891f1042)) (q (w 0x190c1d188be8113 0x2b52054c059122a 0x164c5fc81b78cde 0x2d1c3fa85431242) (w 0x276c05485f70d2a 0x208449680890e92 0x245410b8241123e 0x1f4494856700b2))) (q (q (w 0x271c2fb407d9256 0x2dec3b8841c8113 0x1f603e89248153 0x18541b482510365) (w 0x248c69a843d11f2 0x273c52b8d6514da 0x1fec3f889ed0e66 0x24544928d610fde)) (q (w 0x175c48d824100b2 0x1f4410860d088e 0x104c2a686d68627 0x1bb612080fd09a3) (w 0xc4e44f83131259 0xa0c3c6ca7f0d49 0x248c179854712a7 0x84c128814107f6)))))) (q (q (q (q (q (w 0x2084572835706b2 0x255e1e38369123e 0x248c492821719ad 0x23e45d5853f0a8e) (w 0xc4c494892d12ae 0x24841208059122a 0x227c03e891b0dda 0x47c0698a7a80fb)) (q (w 0x14642eb842b1252 0x164c27586770a36 0x152c48d89211246 0xcd429f85530aa2) (w 0x1f442d89250352 0xcfa189c89f0482 0x1a94376c7fb1416 0x216c077831312af))) (q (q (w 0x1f644f824100fa 0xcdc19f86950821 0x282c1d188bf048e 0x24543f88a570ff6) (w 0x151c491431380b2 0x14fc5fc8bf31236 0x1046410891f13fa 0x1a9449681b70d5a)) (q (w 0x150c3fa891a951f 0x24b43a389210a9a 0x15443a389208feb 0x2a3c3fa821710b6) (w 0x34e433b4a8f8d4a 0x248449184eb0746 0x1a9429f85510a96 0x2a5602c89150626)))) (q (q (q (w 0x7ac2dd83c90821 0x19dc2e684eb09da 0x251a33bc53f0b26 0x62c47c8ac38246) (w 0x246c491806d1962 0x248407e854d0a86 0x22fc1d782470cee 0xdcc10b83a307f6)) (q (w 0x24a42eb8a9510b6 0x1f448f8821151e 0x245418986a50a7e 0x18b43ff467780b2) (w 0x16c42cb858b0d72 0x24b43fa8411144e 0xc7c18c89fd0146 0x208418986a50cee))) (q (q (w 0x1f402c8915123e 0x1f6145835480b3 0xa2e0a085591439 0xd72189c139148d) (w 0x2e6c051835d827a 0x10461b9831f0632 0x357233bc5d91919 0x16449247f5864a)) (q (w 0x1a5404486a480b3 0x140434985f48113 0x2a3e07e8a669043 0x131626384c50d65) (w 0x44004849318b9 0x2a561928b46898f 0x47a56ac2391139 0x15fa5afc0110012))))) (q (q (q (q (w 0x131a5eac4f501aa 0x15740a444c78026 0x1ef42d6853d0a6a 0x440098409080e) (w 0x10c4ec41498926 0x276624687bd080e 0x8aa4f1c4b713c5 0xf92624c2e905da)) (q (w 0x22243674c8d861a 0x3f407788668d9f 0xa4405f82949113 0x31062a78c409963) (w 0x62a65ac02d0871 0x62a65ec1870056 0x9c41ad4cd780e2 0x339e2d586b699bb))) (q (q (w 0x148250fc555143d 0x1ada675c1110aca 0x28c51383fb03be 0x104022829699fb) (w 0x146408584049a2f 0x106c5014d358a36 0x24e418388cc9a73 0x24ec18388ce9ab7)) (q (w 0x359632d86869ac3 0xa626b3c4910b41 0x1ac5cd4d6b80ca 0x345e68b8357052e) (w 0x11c26b6c26d06b5 0x14aa6b7c065085a 0x17414c4c8f991e 0x1a726b9c31b1ae3)))) (q (q (q (w 0xf5c1ab4d758c66 0x32c41914d7784d2 0x1141ad4d798522 0x12b421b4d7b8086) (w 0x1842256c51d0a36 0x1efc69b89ed0cf2 0x34de20985d71666 0x1ad435981eb0b71)) (q (w 0x91c5a48acc9afb 0x1e143e34b498c86 0x30b60f48c2c9aff 0x359a6c0c4f70d39) (w 0xeac4604d678916 0x237c43f833d048e 0x1abc1d485a09b07 0x19c424584910c5a))) (q (q (w 0x168635b86b305e2 0xd5a6c2c3d10d69 0x1c326c3c35b03ce 0x51429e4d898bae) (w 0x3c5a74d8b89e6 0x17a4133861c969f 0xb842f082789b1b 0x349c01982990c0e)) (q (w 0x35c2170c0070056 0x190c5664d27863e 0xe8c45d4d71848e 0x9a41e683569b1f) (w 0x2e6c0a380a29b23 0x11160238444828f 0x181a511cd7b1445 0x27de2ea869313ee))))))) (q (q (q (q (q (q (w 0x2b7a6c7c6431b1d 0x9b468b4adf8852 0xc7c18c81469a2f 0x104c28041479a2e) (w 0x364e18f8be89a2f 0x14aa6cac26d19a9 0x34263d489ed1a12 0x1a1e05980b10d0d)) (q (w 0x13026cbc43d1a11 0x443c94d99894e 0x169a6cdc98b0026 0x53c0c545a78f76) (w 0x367604c80670f77 0x251a6cfc3b107cd 0x10a428e4da18762 0x3696389814e9b47))) (q (q (w 0x14026d3c1130685 0x150420986151a66 0x34ce2eb84e1087a 0x2f82384c7090501) (w 0x1b443be8485087e 0x366a5f0c4e309ca 0x111a6cdc98b0012 0x11c2244447808e)) (q (w 0x1ffe48f87fe8893 0x259a465c8cb1809 0x318446b491f8bce 0x261e325898692cf) (w 0x235c602c64f18b5 0x31862a18ac698b7 0x2fa2212c5e10849 0xc9c65c4be98636)))) (q (q (q (w 0x2d3e0068b4e9973 0x2c22568c55f15a1 0x35ec52f4b099706 0x2e0e4438c8a94bf) (w 0x321a642c9851909 0x10042734c879312 0x322e0078ce089cf 0x2a2670c0071a31)) (q (w 0xd9c0a340a987fa 0x2ee65dc8bf8828f 0x32ca2d2c4bd0b49 0xf46a34bf98076) (w 0x15ce24885729967 0x33f26a3c7b51b05 0x12fc32f4cfd898a 0x317e25e8c5e8cbf))) (q (q (w 0x287a157c5eb055d 0x346454a1f89d6 0x317e62a8c5e9917 0x360e1b980670305) (w 0x15fa6d4c58d0d5d 0x18c41c6419f833e 0x2d4461b86149b57 0xd7a6d6c5d704ae)) (q (w 0x17a45be4daf99a2 0x36c61d786b696fb 0x137266fc72f19bd 0x1d3c1a44db38b46) (w 0x2efe5df81fc8e9f 0x36d62d6855d0b99 0x30ca6dbc36906b1 0x1b226dcc5d71aa2))))) (q (q (q (q (w 0xf726ddc23f045e 0x361c1ab822b05d2 0x1bd438181369b7b 0x2e962798ba49b7f) (w 0x1fea6e0c0950fb9 0x15344104a7194e2 0x276c5664dc38826 0x371e25385209b8b)) (q (w 0x37265828a7f1831 0x2182072c0e51825 0x19540094c1381f2 0xc344d34dcb8c9a) (w 0x195458c4dcd9162 0x23d4186889a9633 0x374630e84489b9f 0x23d26e9c9e51919))) (q (q (w 0x29b25e3c8b7178e 0xc9457d4dd5938e 0x99c5be4afb8d42 0x375e3cb84ce96fb) (w 0x3fc0758acb1a45 0x376634a83469597 0x5826edca571a01 0x5b41ab47078e0e)) (q (w 0x275a0b6c2711a36 0x74c0b04a499492 0x361c6c880a29a37 0x377e19283369bbb) (w 0x35c46f0c247157d 0x34026f2c3251bc7 0xd2a6f3c241157e 0x2d5a092c331024a)))) (q (q (q (w 0x37143a44b5783ee 0x7dc2a58ab49b8b 0x1f163e28acc9bd3 0x32e26f5c0cd0695) (w 0x9041424ded93f6 0x104c40186a49bdf 0x95c1a64df18a9a 0x15c37386d4869b)) (q (w 0x37d611c833e9be7 0xd0a6fbc13906b5 0x13144c54df986ca 0x9d61138274898b) (w 0x9824c5c6e700ad 0x304c19f41998332 0x37ee5058b0c9827 0x149a4f0c21f13c1))) (q (q (w 0x4b467a4dfd887a 0x38c07986d099eb 0x3806368877c9bff 0x1a22701c22106fd) (w 0x3f44f94e05815e 0x38261d883e49c0f 0x1b3a705c6bd060e 0x38362cf858d0b36)) (q (w 0x383e4cd8653119d 0x2652708c4290a41 0x31064d689751882 0x47a709c5571371) (w 0xa5a70ac00b0006 0x32fa70bc0c1018e 0x32fe28c851b150a 0x386628c80330a35)))))) (q (q (q (q (q (w 0x17f62fe840d0a41 0x11da218c4310a41 0x17e02f842709aa 0x27024efc9df066d) (w 0x131405149c1898a 0x27f626289fc8147 0x297a3f5c4c50fd5 0x131454c4a5f898a)) (q (w 0x289e2628a269533 0x2e4a559c4c51565 0x13141714b93898a 0x2e6e2628b9a85c7) (w 0x301a009c4c50025 0x131418b4c07898a 0x462628010862f 0x2b92004c4c50011))) (q (q (w 0x13142634ae5898a 0x5262628148898f 0x10425afc4c516bd 0x13146e54411898a) (w 0x29662628a589b97 0x37720a3c4c5028d 0x13ac70944c5898a 0x384e300869c9bbb)) (q (w 0x192c3054e1b8a3e 0x1a6c28686089c3b 0x2e5c5d888989c3f 0x38861d188d09763) (w 0x2334711c3ab1115 0x26a42cc88969c4b 0x263c2cc888a9c4f 0x10c02385389c53)))) (q (q (q (w 0x38b635e8b009c57 0x38be276858d1371 0x1482718c0130ec5 0x2a6c5804e338856) (w 0x38de069811e9c6b 0x34962ad85931a49 0x173406981c3023d 0x164c50f85371c32)) (q (w 0x38e62d684eb0aaa 0x1aba71dc9c70bf5 0x38fe2cd8e3d8ca2 0x4400980090f71) (w 0x4400984049c83 0x10bc722c4931c87 0x4c3f64e478866 0x1ef2724c0110012))) (q (q (w 0x392e00480110026 0x350271ec5971c79 0x158454f4d418886 0x14fc5b84e4d8b22) (w 0x371e6e385d29c9f 0x28a728c5b31b15 0x103457a4e5384d2 0x395e31c85f49cab)) (q (w 0x392272cc3d106bd 0xeac4684e5b8b36 0x19a42f386209cbb 0x196425585ce9cbf) (w 0x18724e0c3ab1382 0x2c02730c6690bce 0x52731c0f70aa2 0x2c001800d0d7a))))) (q (q (q (q (w 0x31fe2a88c7e9ccb 0x26c26a0c55b1a81 0x16545f94e678d7a 0x10d2734c5550422) (w 0x1a40514e6b805a 0x9cc09e80a29cdb 0x35ec5c9835706b2 0x16e02d818c9cdf)) (q (w 0xebc32d85a30d71 0x39ce4528e469ce3 0xa5203fc07f0069 0x2e4c54c4e7584ca) (w 0x9c430f4e779af6 0x39ee32986089cf3 0x34ea73ec7eb1721 0xdac73b4d3b8b3e))) (q (q (w 0xdac73fccb11cef 0x23443278e489d03 0x52600481489d07 0x162c2cb8669098d) (w 0x1eb2742c5ad0d66 0x3a1e00480110026 0xf92744c20b0145 0x3a361db8e8b85fa)) (q (w 0x63409f80670145 0x443f34e8f830e 0x2ab62ac8aac9d23 0x28a749c5b30d65) (w 0x1822102c213040a 0x5046db4e958866 0x1e41634db7878e 0x16dc0514e978c8a)))) (q (q (q (w 0x3a6e13684109d33 0x2c0256ec43315b9 0xf40cc4e9d963e 0x28c02f80088333) (w 0x9cc13885b70812 0x2ed448f84f1008a 0x110c5688ca11496 0x16045ee405f8282)) (q (w 0x165c0048c068b6f 0x13c402387eb1b6a 0x19a42d685370a76 0x1a9a568c5ad0d66) (w 0x301e35e8bdd9ba6 0x374e00480131d21 0x1ada02fc55f00bd 0x3a6657b8e919d32))) (q (q (w 0x3a7e22d8ac500a9 0x2abc1788e7d1725 0x157429d80470d66 0x14ec22385ad0282) (w 0x317273ec5ad0aba 0x39e2750c10b023a 0xf341af4e798bd2 0x4343de43cd84e6)) (q (w 0x4143e74ea38206 0x4c008840a9d4b 0x341c34e84930012 0x3a9e2c6859b0a0e) (w 0xcda754c2ff12a5 0x2e1c41c4c139826 0x3082755c03b007e 0x39c5804c218976)))))))) (q (q (q (q (q (q (q (w 0x36ec6094ead8656 0x7c40fc86d49d5f 0x3ace08687d29d63 0x318275ac059124d) (w 0xbfc1f64eb78246 0x39b60208e6c9d73 0x3aee01d803f0a59 0x2efa75ec43d1109)) (q (w 0x30a465b4ebf8156 0x2f3472983549853 0x394e53283e4979b 0x3184760cb8b0d45) (w 0x3a261008e889d87 0x82e033820b0305 0x1b223fec4090ff9 0x8040514ec5848a))) (q (q (w 0x184086820b0306 0x1b14391825c821b 0xc54134828e8403 0x26d46b888d89d8f) (w 0xc5418d80a29d93 0x3342954ecb851e 0xc2c36a4ecd89d2 0x3b3e4f989148617)) (q (w 0x6240c380bd14bd 0xcac39e4ed18282 0x15f427b473d9d5e 0x3abe14d822a8afb) (w 0x149a769c39b1175 0x178c31b4ed589be 0x2dce5b986169daf 0x277e348868d13bd)))) (q (q (q (w 0x4e40c580c514bd 0x11d4239842d14d2 0x3b66036836b1cea 0x3b6e296843d12d5) (w 0x6225b4c11116d1 0x10a42394edd8082 0x4543ed4edf80da 0x291c08a84069dc3)) (q (w 0x3b6e5638eda948f 0x3b8e08281390311 0xcfa377c6ef0fed 0x95c7544ee5848e) (w 0x3b9e2098a6c9d53 0x375659184131ba9 0x3ba64698413118d 0x2efa775c41b0bf5))) (q (q (w 0x38042204eed8166 0x3bbe4ea8c029c03 0x275a778cc0318cd 0x163472d4ef381fa) (w 0x3bd600e80569cb7 0x3baa777ceef0ff5 0x29241f34eeb8486 0x3bde12b8bf69493)) (q (w 0x185c37c843b1a15 0xeac45d4d0b84ae 0x4fc29d4ef98752 0x3b860838ee09df7) (w 0x326a77ec3a910f5 0x3fc19d4c9b81d6 0x3fc20d8a970677 0x2bae2f18aea952f))))) (q (q (q (q (w 0x1bc436a8d5f1825 0x33066608d0c9abf 0x347a4f3c9e70f11 0x13b46824eff86e2) (w 0x3c0e08283429e03 0x357a782c2670525 0x1cf41854f0783e2 0xc2e4ea8a0b07da)) (q (w 0x200405882cf13c1 0x326a058c3e507ce 0x28e24f0c0eb1412 0x44c3c94a09822a) (w 0x3340584c9b820a 0x217a058c023101a 0x10041fe894d164e 0x2c9e2f186048803))) (q (q (w 0x303a3cdc6e90f35 0xb643094f098cae 0x6600c807a9e17 0x14da03dcc0116a9) (w 0x36fa5aac4f3028a 0x7ec3784c018076 0xe641d388be9b7f 0x13842a184fe9e1b)) (q (w 0x3c462eb8c329e1f 0x2e1a789c0d50719 0x15046fe4f159716 0x100c3084f1789c2) (w 0x153434f43ff87fe 0x3c6e2ae8bd09e33 0x25b258bc43b162d 0x13f278ec44717a2)))) (q (q (q (w 0x2e4278fc5850832 0x40c7594b918ace 0x33fe1838cfe9d67 0x372790c0670319) (w 0x30d206ec1430336 0x1dc124804d0052 0x13654284388053 0xa1a0a1c3330d31)) (q (w 0xfc01c803d16e6 0xcce01388608337 0x17d2430c053050d 0x31121fec3fd0806) (w 0x8f467f86430cb6 0x1cbc3b38a57061a 0x1cbe3b586f70ed2 0x2eca31dc6410c75))) (q (q (w 0x247184b7383e6 0x19444654bb38022 0xc4417e8f06986b 0x275450583e507ce) (w 0x3c1e1928c0a9c63 0x17b26dfc1f31b7d 0xe475f45ed8c5e 0x3c8e2a886a29d7f)) (q (w 0x2ad203dc68f00f5 0x48c5c34f2583f6 0x7dc07881609e4f 0x3cae0fb8b609e53) (w 0x3cb618881f907d9 0x1a0c344849b099d 0x203c18682868937 0xce2797c039007a)))))) (q (q (q (q (q (w 0x3ae0758f318656 0x140a769c3991da5 0x19c1474f338d26 0x9d617382749e6b) (w 0x396a173c5ef12cd 0x43c7594e5b8b26 0x2eee2ae8bba9d67 0x360a58cc5e51631)) (q (w 0xdc46d34d838426 0x3b8e1b28ee29e6f 0x3082681c5651a05 0x8545c84c21807e) (w 0x2d662af8b589723 0x371a02ec05d00fd 0x34765407f8b22 0x436001810c9b8f))) (q (q (w 0x13124f0c32b13c1 0x1af463144c59af6 0x100e201867698c7 0x3bb200cc0a70031) (w 0x157456846778972 0xa620b802895a3 0x1a8220bc5991381 0xe400c49c18d7a)) (q (w 0xa607680288033 0x21da076c4e117c1 0x1a2a5f0c39d0736 0x4c62e4ecb8cee) (w 0x36c2be4eed8012 0x3ce62ad84468afb 0xd623a7c74f1e51 0xd8c6b64f3b86c6)))) (q (q (q (w 0x3cf61b18b3e9adb 0xfb279fc9b718cd 0x31d60fb8a1518ea 0x3460e780d11801) (w 0x1f7a0e7c26d06bd 0xf430a47298e52 0x2cac14147df807e 0x47408587e69657)) (q (w 0x1b403084ac9803 0x3d0e1cd885a9e83 0x2eba02dc11500b5 0x4542904f459262) (w 0x4547194f478866 0x29d45048cac9c67 0x36f27a4c4291413 0x52154c22b0552))) (q (q (w 0x10127a5c11d0216 0x3d3628c8e190212 0x2d327a7ce191a69 0xbfc3e04d3f9a7e) (w 0x3d367a6851a8f83 0x29260fb80ef1491 0x34fa7a8c0ef128d 0x34fe09689e90f52)) (q (w 0x18427a9c0c10981 0x8f43e04f558bba 0x3d5e05c81c48f83 0x337e17f8cdf1419) (w 0xd0a7acc241159d 0x14c66f4c2f985e 0x3d6e06f89d699bf 0x3d3a7aec307116d))))) (q (q (q (q (w 0x32b27afc69b0bd2 0x11b4060806f0056 0x3912037c42908e6 0x391670c85190846) (w 0x2c027b0c3651659 0x273c7b1c5010d2e 0x153420986a10fe2 0x38ee34a8e3a9ecb)) (q (w 0x3d9e00580030fcd 0xaf659982bd1dcd 0xcfa7b4c3a711ad 0x128c27e4f6b81fa) (w 0x110c47644a38bea 0x151c34f4f6d91e6 0x3dc663b86a09edf 0x3dce07f8245067d))) (q (q (w 0x13fa7bac25d0c25 0x8aa0d6c1ad0356 0xaf469c4f7784c6 0x100c2fd42bd815a) (w 0xcce1998af88bf7 0x289269cc6351999 0x13727bcc9511072 0x15ec5144f7b8cb6)) (q (w 0x3b067608d109453 0x3b0c05181231b5d 0x36be35b85a30b62 0x3df625d8d1112f9) (w 0x1514383c12d0e0d 0x3de27bfc0f71e0e 0x74c6724f7992fa 0x72c68d4f818396)))) (q (q (q (w 0x220c2be869c9a37 0x3e027c1c6350c66 0xdec5534f8583ae 0x1c1461d4f87839e) (w 0x1c162a285231d56 0x34ca61dc4bd1ef9 0x318c4584d3384a2 0x248c55789249f13)) (q (w 0x23ba7c5c3af0732 0xebc7c588ed155e 0x3e36557890a9f17 0x1a9a7c7c23d0505) (w 0x58438587f91536 0xd8c091834301be 0x269a79dcaaf1e76 0x3e227c8c3af155e))) (q (q (w 0xebc7c68aaf1e76 0x3e2627184fe9e77 0x3e4479d83a91855 0x23bc1d78aaf0762) (w 0x3cee7c583af155e 0x7dc55a83a71ac1 0x267c35e83a9111a 0x15441ef8f3b11da)) (q (w 0x8a40078d809e77 0xc4455a4d8184ee 0x13da7c5c6bd03f6 0x3c114869d0af2) (w 0x3ca27c8c2771f1b 0x2fbc43e87af0dc2 0x3e4e2a283b1025a 0x7dc1d38b431179))))))) (q (q (q (q (q (q (w 0xe647c9887b1222 0x15141d786b70b46 0xbac3384f938752 0xec449246358c6a) (w 0x8b44a94f959216 0x8ec3844f9784a2 0x3e5c3628cbb0096 0x235c45b83b30de2)) (q (w 0x25844c288951256 0x22dc0fb82ff04a2 0x28c052889511ae 0xd641af836305de) (w 0xec09181d3024e 0xe9c35b83990b62 0x1e22384c3af0d6a 0x1ea467287ef01e2))) (q (q (w 0x1c247618ac707c2 0x151427086b70b46 0x3e42384c3af17b2 0x2b1e1ac835f06c6) (w 0x2242384c709134d 0x21d471e83071f1e 0x2ef463a84c718ce 0xd7c563836304a2)) (q (w 0xe9c761812306b2 0x1adc6d785a30136 0x151429184f919ce 0x1ccc4ea86bd17b2) (w 0x2342563ca3f0ff6 0x2ad41838c75874e 0x1c2435e8ac71856 0x15141d78f930752)))) (q (q (q (w 0x1fdc37b8cfe8e13 0x23c447a8a3f0d7a 0x196c3578ef91822 0x2b1e35a8ce70b32) (w 0x114400f8c631405 0x273c1688167149e 0x1fc47608de90dc2 0x28fc35e8f8b0ff6)) (q (w 0x15140788f8103ee 0x2b1c43c88f509c2 0x239c1d786b70b46 0x1c244778f3b0e12) (w 0x1f8c67f47099e76 0x346c3a08b5c9407 0x1fec19382d10dc2 0x2abc07b8e348e83))) (q (q (w 0x242c3848325075e 0xfb2563c3af155e 0x1a8c5808a650e82 0x1c2454d874181ee) (w 0xebc557897f107a 0x267a563cac7068a 0xc945808b5d8d7a 0x2d743a04daf81ee)) (q (w 0x25f441c87091b5e 0xe744924ac7958e 0x30ac580832716bb 0x2b1c1f0870901ee) (w 0xe744914daf8aa2 0x2abc4468b01064e 0x2b1c0fb83e11b5e 0x1c2407b83af0aa2))))) (q (q (q (q (w 0x15f46ba8670958f 0x9a41cd8d391106 0x3e1c5538e5906f6 0x11c42e084728afb) (w 0x12ec25e8ec088e3 0x3dc38285450e82 0x2245a34d399efe 0x15f271ac2471b5f)) (q (w 0x25d22bec52309f2 0x10ec228840d08e2 0x1e940248d11149a 0x1d0c3a58b6d0f52) (w 0x15f44958c4f064e 0x168c67281231536 0x1af448886b70d6a 0xf7c0a88f7f1a72))) (q (q (w 0x1c2407b8335075e 0x11c6563854509c2 0xc9c43d839d11f1 0x2b1c2a28b01064a) (w 0xf840fb870901ee 0x184c449457d88e2 0x24a25b6c1f7073a 0xdec1368b6d0c26)) (q (w 0x3b0c091835906be 0x161c16e82d90ada 0xccc3af87b3077e 0x273c2008f6318b2) (w 0x1fc43a689ed1416 0x1a5419387ef0ff6 0x15f41a28b010d46 0x3e1423881f707c2)))) (q (q (q (w 0x2b1c27085450e0a 0xebc27c83df02a2 0xcce38480f7066a 0x100654286511521) (w 0x86c238c0bd08ed 0x1abc2cc83ac8a8b 0x165c32b86ae8adb 0x3c42a88e9c8afb)) (q (w 0x225c1cc88f7064a 0x244c1d8892d073a 0x29c06845878666 0x1c5c79481b9037a) (w 0x34607881f70dc2 0x15441998b431369 0x7dc1d388d90373 0x1c1619983a9112e))) (q (q (w 0x3c437080d102cd 0x6e41f08b0081a3 0xeac49688d9064e 0x154407b8897073a) (w 0x2c7c3a041b98666 0x262442681b903ee 0x1c1447b8587068a 0x225a0dcc3330aa2)) (q (w 0xd8c40843338752 0x299460143e19af6 0x1c161e883568b0f 0x1412384c5b50d6d) (w 0x1d062098dc31516 0x6e444a86bd1e7d 0xea43c487fb13aa 0x1ece32584c68ebf)))))) (q (q (q (q (q (w 0x26b2532c1dd07b5 0x12ac2604ac7930e 0x34e62e789cb16db 0xc1c2a886bd1ca5) (w 0x6e477c88f51af7 0x34e23afc75f10f2 0x34e655785ad08f6 0x23e274ec3251601)) (q (w 0xf6a77cc325064e 0x3cfe3598f3b85e2 0x2abc2d68d3903ba 0x244467a899e9a73) (w 0xe743578d3919eb 0x27143c44f7f8b32 0x269a7c0c87b1e0e 0x1d7c1ef81b91efe))) (q (q (w 0x1af47914f7f912a 0x3e1e1238b309f0b 0x3e123d9ce3d0f65 0x302c7c2c9c30fe2) (w 0x3dfc7c0839d1df2 0x313c4954f7f8ebe 0x19c42f08c729f03 0x18b455783d7130e)) (q (w 0x166435785ad0d66 0x3e4442584169f23 0x16b41eb86b30c5a 0x105e2cc86af155e) (w 0x1ee35486ab00f5 0xe0c314856f0d99 0x316403d86990702 0xc9c2a88f0f09c2)))) (q (q (q (w 0x25844c2892b133e 0x1d641ce80f7082e 0x3e043a1874b0f4a 0xe747bf875f0372) (w 0x6e46bd88be80f7 0x15be7c28c4e882f 0xe741d5807b082e 0x105e44a807b8ebe)) (q (w 0xc1c314cbe110f9 0x1af45808e53064e 0x105c07b81b90aa2 0x269c03dc75f00f6) (w 0x105c2b78924882f 0x223c03d875f073a 0x3a74485407b80f6 0x14f4091874e882f))) (q (q (w 0x15be0dc84df0d2e 0x6e41f389e51e45 0x15bc79c85368d9b 0xe2c2bf456f89be) (w 0x35ee2c584f10ebf 0x23d426f832516e1 0x1abc1cc85810d3a 0x23d25b8c62d0c66)) (q (w 0xe644d688d71aba 0x23d26aece3d0afa 0x5246ae8399064a 0x148c1ea8b711af6) (w 0x244455785ad0d66 0x1abc2c08b3a96e3 0x3c4338856f0c5a 0x16b435982f10aa2))))) (q (q (q (q (w 0x1aba2b7c911155e 0x162c49b4b3b9a72 0x15bc3348b3b0b2e 0xbc45b883db03ce) (w 0xf7c2d68aaf0d66 0x15be2a8807b01e2 0x2cee35289e507c5 0x24aa15ec12b0579)) (q (w 0x1d3c1968b718732 0x33d44cf88f5025a 0x6e42a8856f1222 0x1af45b0456f80f6) (w 0x2d860dc874f8aa2 0x15be03d856f03ee 0x2cca67ac2f707c5 0xbdc7b44d39938e))) (q (q (w 0x275406888f507c6 0x7dc0dc87fb0e9a 0x1604352898501e2 0x1ec338862d0d5e) (w 0x1acc2918551068a 0x34655783d70b5a 0x22dc1368363051d 0xb8c05e897519be)) (q (w 0x173c4e888d70ab6 0x15f426b89ad0b92 0x16b40dc8e3d0b2e 0x1d36557884b1726) (w 0x68c6c5861918e5 0x24dc2c584f10afe 0xf4406886690e9a 0x16b455786b307b2)))) (q (q (q (w 0x34603d81f70352 0x59c52682d30579 0x273c52b83e31e52 0x1fc44f689d50dc2) (w 0x18e46dc87ef0ff6 0x1abc46b85d70d4a 0x38f42cb857d135a 0x1ec07881f70372)) (q (w 0xaf64d889850aa2 0x29464289d519e9 0x2e4c2c185850ff6 0x235c35a8a670d4a) (w 0x301409586230c5a 0x168c2d58ce5126e 0x154407881f70372 0x30c2095c4e11096))) (q (q (w 0x4ac35b86b307ae 0xf8e2c08a668257 0x3c415e812b0d5e 0x4ae068899f00f6) (w 0xaf645b82ff1675 0x73e0e78d6d13a1 0x2f617180bd052d 0x1adc2e78b9306a2)) (q (w 0x73c0918ce50b46 0x235c25582bd04da 0x6e42cb857d0d5e 0x1ec07881f70352) (w 0x267c270884b0aa2 0xd462b7812b01a2 0x18666738bbd126d 0x235c0e7c1cf0579)))))))))) (q (q (q (q (q (q (w 0x16ac6728c050246 0x52c0e742bd8b46 0x19642f0869d09ea 0x6a40dc815111ae) (w 0xf642a8807b03ee 0x27ec62741cf926e 0x18b40e783a711ea 0x6e435782bd0d66)) (q (w 0x154407881f70352 0x3444cf84e100f6 0xd4430c83d11256 0x33e20e7c56f0256) (w 0x247c359843b0b46 0x16042c589370cd2 0x267c0958351039e 0x1ec078855101a2))) (q (q (w 0x7dc0dc874f0ade 0x7dc5b089a700f6 0x35c1a1407b80f6 0x1a92068c69d09ee) (w 0xc9c71640d7942e 0xf645c98b811096 0x16ea095c3d107ae 0x27dc30a41cf8af2)) (q (w 0x1b340fb8332857b 0x295c3a0435180f6 0x15be35287f1139e 0xd4603d8b1f06a1) (w 0x225c193839d1259 0x15440dc8f2b1602 0x1ec1a888f701ee 0x14da03dc07b163e)))) (q (q (q (w 0x8aa0dcc4f10b66 0x372c304435184ce 0x1a944f88b4c8c33 0x9a41eb835e8d9b) (w 0x6762da819c8e83 0x275a2dac24b1ac5 0x155465447078e0e 0x1d3e10f86c08e9b)) (q (w 0x86a4fbc2471bbd 0x3bc4eb4a17818a 0x2cee2aa8bf2949b 0x2d925b0c2210d91) (w 0x1cc0de4c858b66 0x19345934ca98b02 0x7140d385cc99bf 0x33961d98e8a838b))) (q (q (w 0x2cec2e481db142d 0x15542d684eb0a6e 0xcb41d88b4c942f 0x35763cc84ce99eb) (w 0x19924bdc3b912f5 0x3622332c4bf1b82 0x26a26b1c54701ae 0x318c4604d7b842a)) (q (w 0x76c0a54d8b91ae 0x13b42c7857e9b83 0x372e1b183428b1f 0xad2716c2ff1eb9) (w 0xf5c1a7822b0c62 0x394e1d88c88869f 0x24fc460823d1141 0x10403087fc9d17))))) (q (q (q (q (w 0x3b760218edc9d3b 0x360a6d2cda50311 0xbe002802f029e 0x371a791cb8b0d49) (w 0x154c5a34dc784ca 0x3ce61818f8e9e53 0x14a429381311841 0x3dfe2c985189ebb)) (q (w 0x1a92531ca631ab1 0x15546864f818a8e 0x122424886589f0b 0x3e462a986a49f1f) (w 0xac61c482e90561 0x30e64608c6b1871 0x192c32884ed16bd 0x15843a389b90a42))) (q (q (w 0x25125afc4290b26 0x2bd40e08b650b56 0x19443298c0f075a 0x24f419a87470c96) (w 0x3e5e19389fe9f27 0x19da7aac65d1ea9 0x3e66341868b0cc2 0x3e6e18882fd177d)) (q (w 0xd1c1c082511d5d 0x1d76196875d0eae 0x73a7cec1cb1d7d 0x253a0e7c5c903be) (w 0x148427584ef0856 0x17f20efc53f0a36 0xcfc19b80df0d2a 0x3e7e15a822a8bfb)))) (q (q (q (w 0x36927d0c7750f31 0x39c42964fa3805a 0x4b43d48d3f1a12 0x14407a87789a13) (w 0x9540eb8c210882 0xd2c5a6825304ae 0x2fbc3fd86e113d2 0x13843f787a90a56)) (q (w 0x193c78440f5825a 0x94e1cd88c083af 0x31ac220c2390505 0xc3c1434c219182) (w 0x24541ce887e9a7f 0xcfc19380ef1ce3 0x8c6974f09866e 0xb1c25085fe9f4b))) (q (q (w 0x3c0426344a18c8e 0x101420485189f4f 0x124c00980090022 0x36860968da09f53) (w 0x1af435089c513e5 0x23dc4968945138b 0x81c0d14fab936a 0x16245b28bd5023e)) (q (w 0xeac1d18fab0b56 0x1d1c32c83a70736 0x3864248848901be 0x164c2b084ed1372) (w 0x3ebe1838a769f5b 0x251435e8fb183ee 0x25127d9c9b5073e 0x3ede35e8fb5873e)))))) (w 0x21cc08d8fb3112d 0xfb3822e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,89070240825456),(12,23576857594766550171230217),(14,1333091880732508165),(20,30528992835895347489480709),(23,4340913555048982131126227610738821),(38,125358554259588),(39,126033652970105136648265733),(42,9740061028098951421956),(43,9740205143287027277828),(44,837725059920863261),(45,65289853400915678338359429),(46,7231884871552765927557),(47,77077544427637189358575769),(55,69218973125754597615665304),(56,900812294115631236),(61,5704785945),(62,57430765657770060844023945),(63,8302007727800557240468),(68,486444290999214116),(74,14942214005766452543494),(81,95668115996806),(84,207996898847158477818741964804),(88,29233489536361363785940015700163464015294094286854),(90,544758907139085297784979890212),(91,126940162754778232313184264),(94,57732997049617275503648902),(104,8338910223697456857269),(107,2941016),(110,7748456757111532191891),(114,12544200349672429264915),(117,169330495365139),(118,32702359267595289713600295000233718136685224574980),(122,513160432589508944064844662421438112931846),(128,1703885825068828578298268649308164),(134,55617007930405251917725829),(146,1396146123604959251),(149,631407152995587436448556949524),(153,10256632915856673923090),(154,421964425521693604898524719820097372340228),(155,10256777044239291965458),(161,15237560097920202006547),(163,69823399088026170202333318),(164,631420150498008126055739801686),(165,963857191877664914),(166,963870386419859607),(167,963870386419851410),(174,66498742336053757865033856),(182,8523251546599267180693),(184,55617081717386495095152791),(204,252563344060155608334577418256),(205,495452587081146375),(206,9408830389920510238877),(207,8191345281055680061597),(208,8080516166485946712196),(211,1004422576154566802),(214,102761941677051503249170459),(217,1148524020201087142),(219,140203236270255),(220,1148538315999994006),(226,37389000051370708278507289479048478860),(231,628941550151866790153452912801),(235,1067472971340554304),(239,66498779297092600622907481),(242,48382068801556),(256,1338772745269375909803418336673796),(258,869290396399902854),(261,55616823408919120069165201),(274,1053962173800874068),(295,2028404384168011847711556643110916),(297,105565666148396),(302,10846928735012546469922),(303,10847144907794660253730),(304,10847144912193109418018),(314,100067035119783),(315,1035923583082487970),(316,1035927981531652258),(325,968391031162069145),(326,6288081818312266927601168893272114),(338,2150098839976533167854894152990724),(340,628941851350159893449955131555),(341,1058470168857198755),(343,129205166981283),(344,105014904578210),(347,128655344099495),(350,7261944506548815668940252935143444),(361,1612345298024538159),(367,1053944579265757355),(368,8449437548157311557765),(369,105015240040582),(371,130307496738860),(380,11806492703664504168489),(389,4828285573015055189520772096381924221338755078),(393,64382716314359581811826824),(395,869292046472691846),(407,14499438109751106387972),(409,17047134236),(413,11363649259700249575429),(422,11437445230550092947478),(423,5172601300821153530590804481245347),(424,1040455770146414755),(430,7010591510957521100953),(486,1040434330542137494),(487,842274297670262934),(496,100617461751848),(497,121501874036756),(500,11806776483222217302064),(501,4722762835375142862880),(510,195720318328899),(511,196819964190787),(512,15504023757),(513,250093812170447533423001124868),(514,887298196832829572),(515,109412279795844),(516,950348591616016516),(517,1022406185653944452),(520,58337423101966889293914246),(522,7971868421698958719153862389284900),(523,8264961070528710746132),(526,11953868503918762827780),(527,11953940561512800755716),(528,11953940565911115702276),(530,1062976521022054601),(536,8117540287063461625989),(538,954875284611965060),(539,1026932878649892996),(540,1026937276964839556),(543,179226167279687),(544,10920711208807604494374),(546,14362935495),(547,15436677319),(548,15436792007),(568,7969930299079092609169),(573,9408852908468738793632),(578,15053020595190753755202),(579,923326993851793540),(582,986377388634980484),(583,1058434982672908420),(585,128657491853447),(588,1396148323769114649),(589,911225423405762961281940586512),(592,107605466447052119063502884),(593,7221379648655701632983488552083524),(594,126941195970631135958433804),(598,68916741670855888258367620),(608,114912656949392),(609,89070240825423),(610,6899911046515465175184),(611,15705260236),(615,1513254010118275088),(616,454910296507842580),(621,123159329734856),(622,1148548761762881719),(627,262469585527588075253608267780),(635,981902380739747986),(637,13134536690778379681813),(674,4381515518200857953858624232325272),(694,8707876618272666714284),(695,454911946580893716),(696,128150638308093626264731674),(697,1148544363649523905),(699,995382389537726610),(702,15101173933),(707,4722762835375142838313),(708,9408852907919050186912),(711,999919528094965914),(720,9408875428666368753845),(722,8032096675049588280127517135863814),(723,224306748145694),(730,119989614136321549866778630),(731,12544781373947945590866),(732,1008928926708973726),(733,1144036915530088606),(758,1067479570826682530),(760,576516284284837929),(764,279805582444899592883740639244),(765,59152694558651509091994531376534700036),(766,7221300456463084496745107489726500),(775,1657395039200469040),(780,8449626719134682554531),(787,1603342497420714052),(788,85765799641116),(789,126941712560545388294848554),(794,16040902827),(797,732949363068065809792615391240),(800,1333091880732483592),(815,153826074712310752356334116195437035700228),(818,33854018603800831694340102),(819,1648378493627318318),(824,131407344877742),(825,139654017663150),(827,24482445096286304323436550),(831,3448960),(835,111225898279995991998603281),(844,1860053722890649650),(864,2028404381750012634529708617285636),(865,14352044320389790793794),(866,14499438098204019703812),(867,1825580282690812405835944039596036),(868,14647012050793696116740),(869,14794586003383372529668),(870,3247018804229014175769),(871,1053962173263609884),(872,15089733908562725355524),(873,15089787958356128956422),(874,14610172612439680614406),(875,3726638666390345908244),(876,3449141),(877,3481897),(878,3514653),(879,14351918195407746891782),(880,3547417),(883,3252489),(884,3350793),(885,65289927305006456155340949),(886,207261498900500),(887,3088713),(888,14462598659850004201478),(889,3481959),(890,14794640053176776130566),(891,3481969),(892,108210298332287598609088534),(893,3514697),(894,193137688850243785514731831302),(896,3252503),(898,1148520721666203814),(899,26599578012717786016718868),(900,140202430939295),(901,3514649),(902,13208332681419566948390),(903,3219739),(905,7969822189595405746312),(906,11585104753182225391642),(907,3547421),(911,51509167028041400470556865141441429508),(912,3252517),(914,3252519),(916,3006759),(919,794827325410172326477314760745),(920,2531625),(921,3547433),(924,3481901),(925,3547437),(926,119997251088368065889673222),(927,65288746528717261757423752),(928,1148518522038853782),(930,999917878962200774),(931,15839535317),(934,1148541614467752134),(935,2028404381750012643538557139468292),(939,3547447),(940,3383611),(942,130874558635758738511192119),(943,8191345281055680094395),(945,900808995714924616),(950,2629760),(951,3219781),(953,14499618272979467206722),(954,3252549),(957,3252551),(960,13171371629381193089092),(961,3449161),(962,3514711),(963,774708206148550700),(964,25234210844),(965,756693807639068712),(966,2433112),(967,10920688689159931633669),(968,4722780862419579609117),(969,139648849559684),(973,2760969),(975,13577380161132188278793),(976,3449173),(978,3514709),(980,3383639),(982,1026909785281298532),(984,729668911339962396),(985,130307497664730),(986,12147228700),(987,215510655123486),(988,1035916984536039526),(989,4381530368342877992108847482945672),(990,963859390498111574),(992,38689352762729740462456840),(993,3449189),(994,576520132844363812),(997,316946806270209084507520811056),(999,954852191243370580),(1001,810737003167514676),(1005,864780198695960640),(1007,196819494387719),(1010,819744202422255670),(1011,729666712316706840),(1013,1013405584475758726),(1014,123156175143044),(1017,3088753),(1018,454911944567463981),(1022,66498779121444518171295876),(1023,1053962173263855674),(1024,1396149973036736550),(1025,1697916439925129252),(1030,1396149973036736534),(1040,881516070650809631075870474260),(1044,8412471988114417819676),(1049,15237560102869279588402),(1051,1067470223769706644),(1072,10920801280799883444249),(1089,1148520721598988442),(1092,954846687443263509),(1106,15772459218),(1109,1053962173263708200),(1122,123158725328985),(1125,1053962173263740972),(1137,117661167190105),(1140,1053962173263806516),(1151,139651399745625),(1154,1053962173263822902),(1164,837758600931737658),(1167,140203505017030),(1176,2548021),(1179,128657491853424),(1187,279253417023684628),(1189,123159664853081),(1191,7895936130260004798553),(1193,396343158239445028),(1195,48382068686868),(1197,1148547663124029610),(1199,67701543152012896275398660),(1201,4624944002790145084021426039685124),(1203,130299644903468),(1213,11806492703664235601945),(1219,130307497607280),(1221,14647039066893768007684),(1243,11806492730053186011181),(1244,8449599696438547857609),(1245,8449617713036147703897),(1246,123159665246297),(1247,13208377720165357772847),(1248,25233858625),(1249,3416373),(1250,508942495980625940),(1251,3088741),(1252,2150158270771006118228631549427716),(1253,864796144299327633),(1254,129757741613219),(1255,3416405),(1256,9408699765738094035100),(1257,1396198901773951026),(1258,3547457),(1259,169328482099220),(1260,8191340746115675881558),(1261,3481957),(1262,2924853),(1263,554002134572900388),(1264,396363501016621075),(1265,125909249663117),(1266,3088705),(1267,5755960647487972442140),(1268,3383607),(1269,2629943),(1270,3383655),(1271,15168397459),(1272,3088695),(1273,169328750534676),(1274,1387164214258737193),(1275,1387164214258737197),(1276,508942496181911584),(1277,2531416),(1278,1013416030708703366),(1279,1387164214124494893),(1280,1387137825644060713),(1281,126941933934986170800283693),(1282,963880277393449032),(1283,990910679572750483),(1284,69218973125754597481324678),(1285,3547445),(1286,10920927381589718278152),(1287,13208364209366475661353),(1288,13577744952702140252208),(1289,999917878962200726),(1290,96718788444595698394177561),(1291,631417430230433046552592482456),(1292,130857387729062),(1293,3449209),(1294,972895731307823254),(1295,123709488275604),(1296,125908645748947),(1297,7896035226495579521170),(1298,2150158270771006118235229424582662),(1299,1148524020670529670),(1300,122606016749714),(1301,15772303523),(1302,15369535651),(1303,905323042246541465),(1304,833265447134036008),(1305,8302025743848535761049),(1306,68009493813736415738118280),(1307,959351393092796563),(1308,567045152502920110435027959940),(1309,954858789118541908),(1310,206716776669269),(1311,1693415588137443393),(1312,833258850064269364),(1313,13909259411126936551492),(1314,13909241395078958186516),(1315,4320650957624447180485462869581960),(1316,38688024583651132856049689),(1317,1040457422434017446),(1318,1387138925356883993),(1319,1531271707766587412),(1320,68010047216041584393093256),(1321,68916741666347340694356100),(1322,990912329042010260),(1323,3416421),(1324,869292046204256390),(1325,117657945448533),(1326,869295345141883030),(1327,828762947555868816),(1328,7010591510957722460310),(1329,13171430180025444933652),(1330,7084410014100092207265),(1331,50583374045204),(1332,65289410579971019784634500),(1333,140203706032311),(1334,1603338098971279396),(1335,1387138925356941332),(1336,1697886199932551188),(1337,828762948092846230),(1338,125909249728713),(1339,70373106647072),(1340,1697927432625324064),(1341,8523368657784919367830),(1342,11806208973589176516640),(1343,3088681),(1344,15369732269),(1345,1040432130579177608),(1346,1679557),(1347,1148519072331456662),(1348,557139516568430222437820596368),(1349,893021),(1350,38688024543114886778191892),(1351,414379000178581533),(1352,129757876101316),(1353,2531456),(1354,48382203043876),(1355,30528623955077411402825733),(1356,7010586999660439797894),(1357,15033442369),(1358,576517383930806308),(1359,8302025743848334500000),(1360,1022438076189417620),(1361,64382716206258897103798408),(1362,6899911046515867852950),(1363,1148520721666203798),(1364,68010047053911997807755400),(1365,972895731307487380),(1366,118211795460249),(1367,140202833797310),(1368,124256223780903),(1369,1148522920890466438),(1370,576509135177515040),(1371,15839568035),(1372,1062975421309165769),(1373,999917878961684563),(1374,1076461477756739720),(1375,196266382737444),(1376,553998284067610660),(1377,680077632284827668),(1378,12101460469257547055121),(1379,130306758541412),(1380,860289793879400594),(1381,14124386227962115924295612256487645190),(1382,1603340847884836900),(1383,169328750534692),(1384,77077544409622789036908694),(1385,140202632290487),(1386,6715371477258046119973),(1387,959377234837315717),(1388,85770564542492),(1389,105563586306076),(1390,8449581680390569140357),(1391,1062978720045375689),(1392,990912329042010308),(1393,1441240400035061822),(1394,8523265057397478129798),(1395,127008962683081),(1396,1013430327178879174),(1397,1925349),(1398,15772475621),(1399,125909249728645),(1400,15168364757),(1401,15504023748),(1402,120410819035284),(1403,869299193029795985),(1404,1387155418031357977),(1405,70372435599396),(1406,10920936392636995239944),(1407,10920936392637465042980),(1408,576509134372225044),(1409,11437445230550093021225),(1410,206716776554521),(1411,968375087236694169),(1412,8449626700441172885637),(1413,15839584485),(1414,1387141124380270633),(1415,125909249630341),(1416,4722695268184109531156),(1417,4722762817230717763604),(1418,1396148323769245737),(1419,1612398079213625442),(1420,1031441426414936227),(1421,855785096552456355),(1422,8302025737800751775897),(1423,17046708289),(1424,17047224449),(1425,25233629257),(1426,1144019862696714295),(1427,15839617253),(1428,968378385771602073),(1429,89467299877495053689888804),(1430,968378385838825625),(1431,206715770044481),(1432,13134568224771998818340),(1433,13134568225872584286281),(1434,32644797613767974040444964),(1435,11806492703664705347609),(1436,3407960),(1437,9408852908468738891936),(1438,1582191373794443236556237485244420),(1439,1040435979876753577),(1440,2547800),(1441,508955140766933024),(1442,12101951369863468990472),(1443,48382068801572),(1444,34155954888285161131450388),(1445,1612349146651205702),(1446,11437373172956055093273),(1447,7896035226495780937880),(1448,11363649243207575085076),(1449,797232803100295327),(1450,999917878961954963),(1451,26296534919090384597655577),(1452,8523364146487770816665),(1453,32644723813298474989461524),(1454,15033671738),(1455,69219305167147923179536536),(1456,119988322760644801400455172),(1457,8301994210404001357972),(1458,122060489269402),(1459,990910129817329812),(1460,972894631594533017),(1461,1396146124611698710),(1462,130306155282576),(1463,10920927384338698674184),(1464,12147621946),(1465,119686534126683053747281926),(1466,15503868067),(1467,13909421554459094941744),(1468,11438129865654383558694),(1469,14351864145614343290884),(1470,1040434329870999715),(1471,131403183644834),(1472,837765198806908986),(1473,386269332112014665571836854288),(1474,1148544913740521641),(1475,12617969311019002544150),(1476,62870636635070971071570060),(1477,3088727),(1478,1031448573710499972),(1479,65289927187904618030112904),(1480,1013431975439179921),(1481,1148522920622030982),(1482,1387138925357015081),(1483,1026913077574344741),(1484,11437841569857289994281),(1485,869299743725060230),(1486,995414278663643334),(1487,995415928669397190),(1488,855785096552505513),(1489,55617339931263982684496008),(1490,999917878961709203),(1491,576511335677468740),(1492,20871905368),(1493,454911944567463977),(1494,10920720214357323309064),(1495,11437445230550093045801),(1496,1026915284315185189),(1497,1053962173263970376),(1498,8523395679932774949014),(1499,8301940162809621061767),(1500,631417430230437543553942159494),(1501,1013428126947205273),(1502,140203505017022),(1503,193132549993065123368197554182),(1504,123158724812885),(1505,111225898279994890608025641),(1506,140203639267518),(1507,1026919682362179621),(1508,10920720216006859235363),(1509,65289410679062857581273236),(1510,57430765657765662059315344),(1511,32644797613767974040477737),(1512,8191327264457341984921),(1513,64079857652130375701569671),(1514,999920078253367443),(1515,7822306795345958576274),(1516,12752183431),(1517,300845505733192607123278528083850012336273),(1518,4722875438010412285993),(1519,1396207703839662130),(1520,12549718044),(1521,1603340847750209572),(1522,125905491247267),(1523,972895731106496535),(1524,6789181034780523896965),(1525,119997251088368065889599494),(1526,1261056276323049479),(1527,12617996332616766644249),(1528,1071983720075550921),(1529,9408852908468806017184),(1530,9408708773487305949344),(1531,1612349146651205670),(1532,1764762774112797123438590556241924),(1533,123159665344601),(1534,1582191373794258791633498526580740),(1535,17114316895),(1536,7859128216003466666008),(1537,11806492703664705478697),(1538,130306759041136),(1539,508955140767072297),(1540,107598567364772951415431204),(1541,1387155418031472665),(1542,1878030185027444777),(1543,1053962173263904832),(1544,1067479020399394868),(1545,119997251088368065554128902),(1546,90673421170501635002310673),(1547,10920657160113913798661),(1548,10920801280799883427865),(1549,1802349),(1550,13577744960948678787120),(1551,1612345298226036774),(1552,732918538042475528242575253542),(1553,12101960377063193518148),(1554,13577880068937499902000),(1555,1144041314314805449),(1556,569510151031485099876788936854),(1557,1008892082800304153),(1558,1004420374849577109),(1559,7896035226496586268824),(1560,131407546204334),(1561,13134568224772871004201),(1562,8744810659159844683820),(1563,2941237),(1564,6004068663643959567901621242634265),(1565,1540348726211158095),(1566,11610751004),(1567,27404360062709763976092039114932252269254893764612),(1568,68916594038302617490497561),(1569,111230583820546357902958640),(1570,7221270751342860765324739762004004),(1571,1603406269162233892),(1572,124257633165475),(1573,4169360513162715308057),(1574,1744450650320982405170890815881220),(1575,1387155418434150425),(1576,12544213862120780636180),(1577,11806492703664504037401),(1578,1531272257522393108),(1579,10883876259756947587076),(1580,12544182333624451440660),(1581,130306758541356),(1582,89070240841860),(1583,841831266753556112111304933396),(1584,1540282755446382614),(1585,508955140766900256),(1586,84628054292737532555853841),(1587,12147064860),(1588,1603340847750127651),(1589,864785694038827049),(1590,84628054184644544429195281),(1591,12544673261168609632338),(1592,99517077127208),(1593,15168397527),(1594,15033868332),(1595,1697927432625438768),(1596,31060032041904160473561125012703293039438213578768),(1597,1657395039200706639),(1598,1148524020201087126),(1599,116561655046169),(1600,13577600845760602947692),(1601,11806492703663296028689),(1602,1148538315932868762),(1603,76770700660638330011238416),(1604,11437445230550361497641),(1605,7896030721796641939608),(1606,11806492730053186011177),(1607,886468435086334971407040299030),(1608,1603340848153272388),(1609,1333126515751460900),(1610,15052993565896005427204),(1611,1013430876934242385),(1612,1603340297994346537),(1613,1144013822027309205),(1614,1040454672580264008),(1615,119686534117683002794442758),(1616,8523368657784315240595),(1617,13209017231312444710982),(1618,140203504681135),(1619,1022435876964696212),(1620,10478746006902391676948),(1621,9408852905719825481881),(1622,1031443076219478164),(1623,4169428086949006385193),(1624,101166412513425),(1625,1582191373794258791636246970105860),(1626,1026937276964839561),(1627,824258248752439446),(1628,1387141124380139545),(1629,84628054184646193965113349),(1630,7969822190145161576581),(1631,8412706208291128754376),(1632,564567156804174040833103331528),(1633,33249260383967548939845673),(1634,70372301357076),(1635,819743653069250706),(1636,7221072671868525058050584337481737),(1637,279805582444985181619504750612),(1638,128654404575399),(1639,212947450041573385342862540804),(1640,17114194087),(1641,15772459228),(1642,127008962560166),(1643,4381495706021261492624337459609732),(1644,15504023762),(1645,16040943836),(1646,1040432681274597526),(1647,15772459181),(1648,125908310098083),(1649,15369650339),(1650,11806492730053185986607),(1651,140202833830078),(1652,7859150744447635071034),(1653,8117526769666905841817),(1654,13171304057792448725017),(1655,11400416626716331769881),(1656,267425577478563626761878913092),(1657,32644797613773472068378665),(1658,11437373174605591011353),(1659,1148546563276808411),(1660,28413151358217949832331284),(1661,12654880814114687041556),(1662,77076142272404161911980166),(1663,111225898279995991529103405),(1664,13134568225872584024105),(1665,959382182840967301),(1666,986407079945846932),(1667,15772475602),(1668,1022615545271150183461394243609),(1669,7261870228035007897929715076751401),(1670,990910679707459780),(1671,7969822190145161461783),(1672,12617996333166656921670),(1673,15504023725),(1674,4381530368342877992108847482986632),(1675,102762421305909871135760404),(1676,1031440876323496068),(1677,10330573032681254363156),(1678,1603389776487817314),(1679,117110337872025),(1680,99135717634043377827258376),(1681,10256632915856673923093),(1682,1031448024156119241),(1683,869295894494847109),(1684,10920927384338698674214),(1685,65289410742128095838478472),(1686,13135468948546837192740),(1687,419240837358325359305714266051415610802180),(1688,101167352037399),(1689,50476453453101349036695572),(1690,544758907139085341769740632196),(1691,2616710645964741594417441083564102),(1692,13909331476968385454153),(1693,972894630655008921),(1694,103366958002694580274274326),(1695,10920981420936486068232),(1696,77077544409622790849085592),(1697,1612345296145506342),(1698,990910679573217349),(1699,93094372114949501012377620),(1700,1387137825644011555),(1701,1697917539570991142),(1702,4058747614812181176358),(1703,1148519072331456665),(1704,2924632),(1705,486445391383560228),(1706,108210298332287599078989865),(1707,13134568224770857803817),(1708,12544240881519320178708),(1709,7822284272946888998961),(1710,1783469987760504848),(1711,51177326554227825285614408649511403526),(1712,7896071249241727221809),(1713,463926292795432998),(1714,111229993524735999197446192),(1715,1058469072567173276),(1716,1603402420401750084),(1717,905324691983769733),(1718,1040432131384615062),(1719,8449545644995675234437),(1720,13134590743870720876589),(1721,828757450534559877),(1722,16040943826),(1723,1148519072331587753),(1724,7084378482304959717542),(1725,139648782508177),(1726,1148548761897353430),(1727,2924887),(1728,69521278372144195078258855),(1729,7121204404911619604625),(1730,140203705983159),(1731,101167352037535),(1732,13208332683068834390054),(1733,7084324391821840293920),(1734,130857387237539),(1735,7121253922514536276020),(1736,842274297670394025),(1737,7121271967703196901509),(1738,1040457421293019305),(1739,124825649622825824359620630),(1740,114912388489360),(1741,139653681987788),(1742,4381530368342878032642343640907921),(1743,11806492703664504234016),(1744,26296534919090384933167124),(1745,8449581680390569533588),(1746,534854781291855219797137703048),(1747,101167217713285),(1748,15839486165),(1749,1067482317055287450),(1750,31133566412661804620914708),(1751,486444290999230500),(1752,17114579007),(1753,1148548759414038623),(1754,9408852908468738457753),(1755,1148536115432972441),(1756,3984960646214125461545),(1757,119988322805682997972582406),(1758,628941851350168901199636775075),(1759,118477608307068424572575750),(1760,963858841145106578),(1761,107606942218116409842016276),(1762,1391671665398423588),(1763,55617339989819574940057736),(1764,4722695272033474084889),(1765,100617462030484),(1766,123156577132593),(1767,810740296265924657),(1768,1071980970491044006),(1769,1053962173263577112),(1770,463926292661215268),(1771,1765455589251022864),(1772,1396170314471628838),(1773,15385071002865149321257),(1774,1031445275377049801),(1775,169328482099236),(1776,1607840595865649197),(1777,4169428086948872208429),(1778,4169428086949006450733),(1779,3984960646211776692265),(1780,4722758331774575812633),(1781,11437229051169768382483),(1782,396349206358630425),(1783,10920927384338228887560),(1784,486444290798067748),(1785,1582206226354241226135316910358532),(1786,1387137825308483604),(1787,828762947891437715),(1788,100617461899412),(1789,1950091077801582633),(1790,103366958029716727928602697),(1791,123615100264523036400721926),(1792,252561531298705554139634515972),(1793,94902964501753398487703578),(1794,111225898279995987971940361),(1795,1387155418434150429),(1796,11806492703664504234032),(1797,11806425149670093676589),(1798,128657693253660),(1799,1067470766142570540),(1800,8449599696438547783828),(1801,130307497541829),(1802,810733705035423879),(1803,941353488532947089),(1804,990910679573217413),(1805,8744788136213570273428),(1806,15772459204),(1807,1062975420973621459),(1808,15033966636),(1809,116559843065884),(1810,116553870049308),(1811,17047461916),(1812,121510262636572),(1813,118761685926023),(1814,92363339210797),(1815,1031444725688344777),(1816,589390329447160350049594431177418810302470),(1817,8117540287063193231493),(1818,486444290999230509),(1819,6641530511650326749316),(1820,9408852905719825334424),(1821,1697912589419700260),(1822,15369773261),(1823,15369674957),(1824,1053968771273293926),(1825,8634058123378244501636),(1826,70730277996751719241498825),(1827,1053968221517553861),(1828,128657894621388),(1829,1053962173935091798),(1830,1013427027905683616),(1831,65587620297854247145717780),(1832,9408825884121054503059),(1833,11437445232199628939305),(1834,120410818641989),(1835,1603411766250586180),(1836,1148520721598955670),(1837,15705284821),(1838,15033671724),(1839,1148547113099509926),(1840,140203505016998),(1841,576507485104783385),(1842,9060753473),(1843,126452495073345),(1844,9408852905719825440925),(1845,954875284611965065),(1846,905319193217540233),(1847,9408879910273145839760),(1848,105557411708956),(1849,1031444175731179717),(1850,828762948092846216),(1851,1148518521636069520),(1852,127006882062499),(1853,125909249589421),(1854,77077507516134642221785238),(1855,9408668240539964194969),(1856,1148518521636176025),(1857,1067476271620522028),(1858,1148544913673789655),(1859,1053967671761666148),(1860,783714856385847430),(1861,8412580083309285474341),(1862,11806492730053185953839),(1863,4381532844222661455497714086346886),(1864,9408807855977038741638),(1865,140203706245335),(1866,1062975421309165701),(1867,90673605782061409068417053),(1868,631414406919647218566635397254),(1869,69822587350213336656715910),(1870,544757998821190964135203061897),(1871,6653284008937552151285808593305604),(1872,959366237305086086),(1873,7895936133009253769302),(1874,64079746890597291390959700),(1875,127008425844949),(1876,31133086774797889498849316),(1877,1540348726211158023),(1878,576509134372053011),(1879,124255955345451),(1880,119686534126683053747314694),(1881,729669461565677620),(1882,1026922973514604573),(1883,1540314091997552725),(1884,11806492703663564595232),(1885,1540282755513507847),(1886,7379400247656378327068),(1887,23575750731575332442406921),(1888,4722789869618968830022),(1889,4722789869618968829974),(1890,982944340424173133790978392070),(1891,6789226074075802443912),(1892,13135225789351465885749),(1893,500916914047733671641985367563558531039238),(1894,12617969311017995509779),(1895,11364059142792415715348),(1896,7969961814929762885780),(1897,12549783596),(1898,12618523257621661278278),(1899,1071986469458714794),(1900,567041827403446286853348728966),(1901,846815067318801235305653002262),(1902,972878684850651271),(1903,69218973125754597615673497),(1904,7859177755599434850368),(1905,7969817698090406273160),(1906,1387164214124453908),(1907,13134545706773861965860),(1908,8412616112100734443564),(1909,13134536697925339521029),(1910,1053962173263528070),(1911,13909421528067594362921),(1912,96720743867021507426590748),(1913,1387155418165714973),(1914,6004246896784072951436411433779209),(1915,13208364209366676987945),(1916,102266795630643),(1917,8191327264457341788313),(1918,100067705274396),(1919,117110136447129),(1920,120411020501140),(1921,101167217713299),(1922,1040428282288562312),(1923,1387155418165714969),(1924,11364059075721468084249),(1925,13208364209366475726895),(1926,12147179564),(1927,1531274456680013844),(1928,13134568225872583958569),(1929,855786744947318931),(1930,13909241396178671157270),(1931,12618036868861838139465),(1932,206716776652873),(1933,8302034750497363517593),(1934,569519521424157798756376035400),(1935,102762421305909871135793181),(1936,65288783422205408773832849),(1937,2809944),(1938,4722762835374203150353),(1939,12618253038345417039942),(1940,328791913211920409),(1941,4722762835375142707225),(1942,11806492730053185740817),(1943,1333157856262234119),(1944,169328347611155),(1945,12544231877068844466196),(1946,6789194545579406074001),(1947,99517144965253),(1948,10920981453922304860198),(1949,8818408463377465000094),(1950,1040435979809628329),(1951,77077212219597481227763870),(1952,564565947767651419570452988041),(1953,95117956825112),(1954,11400551742402673942569),(1955,8449599696438547390597),(1956,8449581680389965160582),(1957,959366237305086064),(1958,66498890031626627358892166),(1959,66498890031626628634001542),(1960,2287643992258494275606),(1961,114912656949385),(1962,1612350796187099206),(1963,66496823744058005491163273),(1964,1387164214527172649),(1965,169334790348853),(1966,56826565858344053000806811550511120400),(1967,69823841895464978548695174),(1968,968378385771700377),(1969,102763417430089850511859732),(1970,4722821393166153195540),(1971,89070643503128),(1972,12147621932),(1973,1387155418031357981),(1974,7416487432919978786868),(1975,206716776669257),(1976,70373106761776),(1977,1387155418031431685),(1978,7261830580099658325438696501084194),(1979,1017909734463053987),(1980,529870376669163829950157144080),(1981,1148539963321016431),(1982,12618536768420543373391),(1983,1013428677710069956),(1984,25233645641),(1985,77077839602563417458041015),(1986,1013430876867567812),(1987,107598382897332214319980589),(1988,12544200351321898524692),(1989,508955140766769169),(1990,1004420378876240035),(1991,130307430506668),(1992,25233530905),(1993,69218862368724013084573749),(1994,1008908583326720063),(1995,1387164214527172653),(1996,500916914047733688264789174241004521455622),(1997,2292105423505619775521153540620294),(1998,23576377979422282990419977),(1999,70730499213542323184255139),(2000,2761029),(2001,4381530372271960791909129826484357),(2002,3434420939639401343433318109454383192194809862),(2003,1053961074356355220),(2004,8634067138275356352716),(2005,1144019870952095764),(2006,1013430326977437845),(2007,576522879072837664),(2008,4722875425364686118937),(2009,1144031415488389165),(2010,17047134272),(2011,139650124488817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2455115,get4 s2455115 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2455115 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ecc7dcc3a711b1 0x4b45a788bc9f67 0x1af46c588991626 0x215446781f70a96) (w 0x23046338c5b0f0e 0x134c5444b13874e 0x18c415a8fa90136 0x39126c5c5930ac2)) (q (w 0x2a227ddc69b0bd6 0x2a1454f84d308e2 0x7ac2e1854488e3 0x334435a86b31772) (w 0x2a2600685610b26 0x36e24e3c9c70be9 0x21744a0893f0a96 0x1a727dec93b1142))) (q (q (w 0x3ea43168a890a22 0x1d1c7dd822b08e2 0x3172238c5610b26 0x7dc3f28c6307c2) (w 0x1ef41838b570a96 0x33a460087b10fb6 0x2c4c6c58471002a 0xe9c1cc8341142e)) (q (w 0x42c7d98747073e 0x164c08b811b023a 0x4aa08dcfad01be 0x2e4c0068819129e) (w 0x13647d4862d0d6a 0x46408485d31c9a 0x4ae06f85610386 0x27445538c2d0d6d)))) (q (q (q (w 0x1512238c12b075a 0x3ea45428a9f09a6 0x1adc35a85b10c5a 0x15163a385930ac2) (w 0x14447d4862f0d39 0x170c23b47e58846 0x13642e44a178ac2 0xac5dc80a3142e)) (q (w 0x1464277811f0006 0x15141ea83d30fca 0xe742c987470ac2 0x23d46d789ac8fcb) (w 0x26746f28908942f 0x2a264cd88ed133e 0x27c668822b091d 0x123e318862f07b6))) (q (q (w 0x1af435387f30d15 0x91c50b4b13860e 0x152c58988f5135a 0x192c2478bbd1512) (w 0x393426485b11f52 0x46408485d30b9a 0x11c43f283ad0386 0x164c3a386390ac2)) (q (w 0x2702084c2b91c72 0x275c08cc9c30fe2 0x215c438847110b2 0x164c3a380df0212) (w 0x3ea2084c2b91c72 0x24fc71e84291c3a 0x237c42e854b1c6a 0x1d1c31c81091276))))) (q (q (q (q (w 0x4262b08e390b26 0x3ea20ebc1d71181 0x123e2c9857d0c9e 0x11c458083251179) (w 0x233c45d854b0d7a 0x42462d81d710aa 0x1d1c247859301be 0x1512084ce390ac2)) (q (w 0x164c1bb812b13a2 0x38e42b08747091e 0x277468041098212 0xdde7dd822a8257) (w 0x10a45af839d1f25 0x18e42a58e35127e 0x237c71c893b0e8e 0x123c08488c110ba))) (q (q (w 0x3ea2084c5610e8e 0xfbc72686b50c5a 0x1d1c084856107ee 0x2f143a344718b26) (w 0x11bc0db84488a8b 0x47c001802b19fa 0x14641fc821909de 0x15845428a9f09a6)) (q (w 0xae1d28e390b26 0xf241f98e151771 0x11c40158fa90a8a 0x164c2b08109074a) (w 0x2edc51386b48057 0x85c2c985d309b2 0xfbc35a41098ac2 0x39347d4862d0212)))) (q (q (q (w 0x164c2b08747042e 0x379472f88468213 0x11442188191ba2 0x2acc40e884b102a) (w 0x13645148883178a 0x18bc6da85d30b9a 0x27e2238c62d0c62 0x20944258815060e)) (q (w 0x8545e283af1566 0x11c6325847103da 0x2a7c269817908ed 0xeb42388fa9150a) (w 0xac0888a070212 0x164c2b08747091e 0x146468681ce8057 0x15845428a9f09a6))) (q (q (w 0x1af454641098b26 0x16ea0bcc307048e 0x28a46d581eb15e2 0x7dc2e68873140e) (w 0xe7444b817903da 0x192c46c89af1f56 0x4247d4862f0c9e 0x26d406f85930e8e)) (q (w 0x46c015894511ee 0x3ea20bcc5611f5a 0x22e20e7c64b0ca2 0x8ac12882671e72) (w 0x152c4398e330f26 0x26844d788d90d4a 0x103428c8d0d09de 0x1fc46b889b30bfe)))))) (q (q (q (q (q (w 0x1d244e186db13b6 0xc9c4d78247067a 0x2364317864b0c62 0xe541d18fa9125a) (w 0x5e43a381090c72 0x46c01589b511ee 0x164c2b080df1f5a 0x1f243998f388057)) (q (w 0x94413385ff1172 0x26bc47b82470456 0x2b0434c410991b2 0x26cc2eb8d710f7e) (w 0x91c49683270212 0xf7c7da88f7072a 0x46e46c89af081a 0xa9c33082d517ed))) (q (q (w 0xcac01080010e6a 0xb0c4ff8f971dca 0x1f244f68a0b0e76 0xc1c6b885f90f7e) (w 0x4244d94021848e 0x259442688f70042 0x8646c821d135e 0x4267db88030d41)) (q (w 0x8f411582671171 0x271c35041098212 0x4244d985d71f6e 0x251401088d9135e) (w 0x193c31884df0236 0x10ac27787930c72 0x108c7d38623136a 0x146c290840d0852)))) (q (q (q (w 0x158401585931542 0xd4446a40218e8e 0x91c5d885d70f0e 0x2ee2084c5ff0bea) (w 0x46e49f83c907e6 0x210c4698ac7136e 0x5e61d786390212 0x8ac44d826711e5)) (q (w 0x17fc2fa823d0bae 0x5e43e988bb11e2 0x1fec3f889d514ae 0x46a0bcc6390d42) (w 0x46e4218ac70d7a 0x20540c281df1c69 0xa9e021800d1032 0x2acc51381c50759))) (q (q (w 0x13642358083054e 0x10ac28d84ef0ba6 0xa9e2b085210846 0x8343f583d30759) (w 0x209471a854b10ba 0xfcc49d81d711be 0x18e450f86bd054e 0x1484214811b091e)) (q (w 0xa9e2b085931e02 0xc944958d851221 0x1f2450583371f2e 0x23d462d8109048e) (w 0x2a840bc811b054e 0x10ac206851b09de 0x10a4780848f0c72 0x18c42b085930a42))))) (q (q (q (q (w 0x3e9c3a3862d0d6a 0x15842c985210846 0x1ec462587e68213 0x77c00a87870fb6) (w 0x2a841a1834f06ca 0x1484215851b09de 0x8ac3fe411b8ac2 0x46c1ed809f05da)) (q (w 0x4241cf83990752 0x123c21584ef1542 0x1acc2d886311e02 0x3e9c3a3862d0d6a) (w 0x158428d85210846 0x94440041098b26 0xac08480208237 0xae0968f508043))) (q (q (w 0x42621584231c85 0x331a0bccef9066d 0x2ee2153c16901a6 0xd3e35b8ca50b7e) (w 0x2ee21a8cd750d69 0x42c1a1446b93fa 0x123e31c860488e3 0x12b428e80051f45)) (q (w 0x151665e8cd6895b 0x4ee279813b0a71 0x15f65e08a7b1349 0xc601884b10871) (w 0x27220d3c57b034d 0x26a22bdc22d0476 0x13c429a8ae90b66 0x29cc52381888bf3)))) (q (q (q (w 0x15641b581410516 0x1b414a473580da 0x1ff62a18ec08fcb 0x2d8a401c0e31e61) (w 0xebc40649c78852 0x16742118cea93f3 0x1f664c587d88b3b 0x38024c5c43d1a11)) (q (w 0x285e2948527024e 0x26944ce8d2512e5 0x2352514c54b0aa6 0x1abc32989b11686) (w 0x28a40fb89a50b26 0x3e92523c07b1326 0x2b3c4e283b30466 0x2d0c0f9839d1252))) (q (q (w 0x282c1d588d5136e 0x3e2c35187fb13aa 0x257442289b10d7a 0xb6475f41f39306) (w 0xf9414182890396 0x10224c1c73313aa 0x186634d84ef0c32 0xfb474681cb0de1)) (q (w 0x9144ea86c507ca 0x1a8457d87fb0466 0x167c6754a898d7a 0xe9c4794a9f8852) (w 0x4e41058e769583 0x3cd473b4ae986d6 0x2d7e1b5826516af 0x3c09c8c2906b1))))))) (q (q (q (q (q (q (w 0x10342ff4b6386ca 0x144430c4bb78c72 0x20dc21b451189da 0x33dc72046198a3e) (w 0x38f4357864b178b 0x30a64d989a50b26 0x21bc616c3651a3d 0x26742a389b11896)) (q (w 0x25cc1d3874d11aa 0x26944a08021088e 0x32f64d983a91126 0xd5c6738cd11b01) (w 0xbfc4ea83e5075e 0xe9c35188d50ff6 0xd944d289b3116a 0x150c4a0807b10de))) (q (q (w 0x331e65e8993133a 0x39dc3dc82651961 0xd944d98cc71e6e 0x32f44c9807b10de) (w 0x4145d147b99282 0x1fac03387b91747 0x211c6638d771cee 0x21bc1b289b3134a)) (q (w 0x250465e899300f6 0x331e0a08e7c8f73 0x136089804d08dd 0x26946638e670f71) (w 0x264c03d886f1366 0x1ee61cf8941197a 0x1eee04c80bf0f75 0x3902531ca631811)))) (q (q (q (w 0x289c2b984a9069e 0x85c5c88db50ba2 0x5821a7c5ad108e 0x39020f7c12903de) (w 0xc0c3c745738c96 0x28fc4f28e0a8f1f 0x382c56088d4997b 0xcd44e087fb13aa)) (q (w 0xe7c4a087b9121e 0x1ee61cc89291362 0x282621485651411 0x146a560c327070d) (w 0xa4266bc4eb0ab2 0x18414c4ce984ca 0xc9c1238f2899d7 0x34965138e909a13))) (q (q (w 0xcfa5c7c55f171d 0x35d607f8f63004e 0x3b7a6c0c23915f5 0x5cc52e4d8b8aca) (w 0x9c19e4173840a 0x2bd219ec421004a 0x19c73b44219a3a 0x144c28b818c9a3b)) (q (w 0x91c3218be29b57 0x1241474be393fe 0x313c1ca89289bcb 0x1ee447987fb1416) (w 0x1a94437807b1282 0x38064c9886f0aa2 0x8471c88e30d49 0x1fc43dc89a51366))))) (q (q (q (q (w 0xe944498cb91386 0x38043dc88f310de 0x224a70ac3951252 0x21bc65c8e398756) (w 0x390e46a87b911e6 0x2354721839b1251 0x1fc45058a5717c6 0x23cc4d589c10ff6)) (q (w 0x224a721c9b10f72 0x390c5238a2903e6 0x38043dc88f310de 0x23520f9ce151282) (w 0x3f471c486f8746 0x23cc3a38993138a 0x26c44d288d50f72 0x193c32b8bc49453))) (q (q (w 0x26cc4d288d51452 0x291e2488cf69453 0x23cc4d58a931f2d 0x38f42b94bc58f72) (w 0x1af44d98a47178a 0x24a451489a51362 0xf7c2b689a48ae7 0x24a451482b90f72)) (q (w 0xe74449456d8ae6 0x1ee44798b0101fa 0x16b45c88ab28ae7 0x150c4b9899d155e) (w 0x26940f988470a9a 0x168c0998ec29453 0x1b2c4ce86b70e06 0x35d466383d10396)))) (q (q (q (w 0x282c4e7890f136e 0xc94194832b13aa 0x1a8c2b987fb0fe2 0x26c435e8a291686) (w 0x26cc2b6895d108a 0x23cc4c981f302a2 0x2c4a2b9c9a50f72 0x26945a181ed192e)) (q (w 0x32ac4ce85471362 0x158c010844712e6 0x1d1c31c859303e6 0x15ce4d98573134a) (w 0x3ab47588ec51825 0x282c52b8be28e07 0x2352422c7fb0fe2 0x15b62b685730736))) (q (q (w 0x199a218c1150861 0xe544a045738e52 0x15040f247298ada 0x23cc3948929064e) (w 0xe9409047298f72 0x634069803311ab 0xdcc0368a3508e6 0x15b44a082170f72)) (q (w 0x24a64d281f30ace 0x8e419f854313f5 0x1ca44b98929116a 0x23cc291844909f2) (w 0x30a44c947298f72 0x30468747298e52 0x243c1d78a27128e 0x16b46638aaf0ba2)))))) (q (q (q (q (q (w 0x1ee447988471366 0x15742b68941042e 0x2aba45ac1f3134a 0x26744d988b507de) (w 0x26942b689410e52 0xd3c6f889728e53 0x25044d886431366 0x1ee447982470ada)) (q (w 0x26ac0f989a50aba 0x36d44d9434f8e52 0x15b44a082170b26 0xd3c4c981f3134a) (w 0x25cc2a38dae869f 0x26944d886430042 0x1ee447989ab048e 0xf246528e40916b))) (q (q (w 0x211c58e846b148e 0x26cc2b68941042e 0xf8c4d281f30ace 0x91c4d88a6312e6) (w 0x264c3dc88f31356 0xd3c4ce8729116a 0x287c45a899c83e7 0x7cc06f89a51852)) (q (w 0x15b41d28940869f 0xd3c4c980fd1126 0x21bc3dc88f303e6 0x213a0f9c56d1282) (w 0x1140218b811cb2 0x207404f809d012e 0x15b62d68f1a869f 0x2c3c983c717b1)))) (q (q (q (w 0x2074394c00d0006 0x211e73287da8f73 0x34001800b0f72 0x192c52384928f73) (w 0x2c341d5878690df 0x224e3d887fb1416 0x210c6ca8e3d10dd 0xeac5678815048e)) (q (w 0x3bc3fd87b11416 0x3d9c1938b010d46 0x20441f0836b1032 0x1d1c3dc834f103a) (w 0x20ec010882d0a8e 0x2c3c980470e9a 0x2cda1f0c00d0006 0xea41af87b1075e))) (q (q (w 0x1140218f6706f6 0x1fec4ea827b103a 0x151c3ed83e10d4e 0x1d3441d8021105a) (w 0xc0058793107e 0x21be3dc8047001a 0x280442186530f0d 0x32dc40c83271eb2)) (q (w 0x1a9c3fd8a0b10de 0x20b441d854707c2 0x10c010874d0e8e 0xd3c40e8047008a) (w 0x2c3c9883f0f72 0x224a1f0c00d0006 0x2c58086a301fa 0x1d36193800d0006))))) (q (q (q (q (w 0x1d342a1856d1075 0x32dc1b588191022 0xf843e7807b1012 0x11c0228043107e) (w 0x1f6c3dc834f103a 0x34001800b0f26 0x2074022804306b6 0x1fb21a7c81d0e52)) (q (w 0xf86006800b0006 0x15b608b83711db9 0x20ea394c02107c1 0x1ca44168547143a) (w 0x1ca629f80470086 0x20fc29d85ad109d 0x1ca43e785431076 0x3400180430016))) (q (q (w 0x3312394c53f008e 0x10c50e474d864a 0x15dc52a47b9808e 0x14c57e4577834a) (w 0x138429e883a903b 0x14f6023804309be 0xbcc4088371051d 0x24641d88e091806)) (q (w 0x2c1d38399102a 0x114020800d0006 0x1ca435187fb13aa 0x20b603d8809069e) (w 0x20b4437c39f1049 0x13ac2aa8e2a905b 0x2744168a3b07c2 0x2e02449c097013e)))) (q (q (q (w 0x27c04e8cf50732 0x27a4449883b012e 0x1ca443786a30fde 0x2c2bb4893869e) (w 0xe5c3c34577813a 0x10c0c281ed1d72 0x1a8c3fd89d50082 0x15b4408872910de)) (q (w 0x3400183e10ac6 0x224c40481170016 0x27c04e882d1476 0x367c48c4397812e) (w 0x45c0c281ed072e 0x275444988090ac6 0x28ec43786a30ff6 0xc021800b105a))) (q (q (w 0x27404b8041001a 0xf84394834f013e 0x85c6cf87da872f 0x158c06f818503da) (w 0x2c65c88091602 0x10400680030086 0x282c4ea832507c2 0xe5c40c86a30ff6)) (q (w 0x2aa22b6c34f0e52 0x20a416c0410086 0x1fc2c481c50742 0x33d441287930422) (w 0x1ee441d882d1ece 0x1a8c3f789e9012e 0x1ec42ca834f0e52 0x2c00689190ada)))))))) (q (q (q (q (q (q (q (w 0x209203fc3e10006 0x3d9c41d8cf5074a 0x27a41f085630aaa 0xd3c39486a30fde) (w 0x2c006856d0f62 0x37c4f940838006 0x1fec505808300fe 0x1ca41cb88190d46)) (q (w 0x34001800b1232 0x1fec5058f5a80ff 0x1ca41cb88190d46 0xe8c3c34083869e) (w 0x60c1b98811161a 0x1040218f071012 0x206435187fb1416 0x24641a78729072e))) (q (q (w 0x2c001807f0f9e 0x20c1f08211001a 0x7160e483e68107 0x27cc108c0b1101a) (w 0x20c401b83b1159e 0x27543f789e9104e 0x206435187fb1416 0x24641a78729072e)) (q (w 0xde00680030016 0x20940418ef30f61 0x2c03f87cf006e 0x1fec505800d0006) (w 0x1ca41cb88190d46 0x158c5284037869e 0x3f40778a3b1012 0x27404b80410086)))) (q (q (q (w 0x1ec203fc0df013e 0x2c580807f0726 0xc941f0800d0006 0xd3c39483971032) (w 0xda041c825006e 0xe6c5bf4393873a 0xebc2bb838d0d6a 0x6144ea81ed07ce)) (q (w 0x20242b180410086 0x282c7798a3b01de 0x25c04f809d0ff6 0x2c0406f86a30f26) (w 0xc005800d0f62 0x206439483250106 0xf8401b834f072e 0x10673280378726))) (q (q (w 0x211a041c2391529 0xc0058037074a 0x8e45a34097801a 0x14fc519894e813f) (w 0x1ecc25588431c6a 0x18e45578ce70926 0x341d188150d5e 0x206441f80030016)) (q (w 0x212c35e8825073e 0x14fc71a4393806e 0x12ac42185d3072f 0x206441f84930f66) (w 0x20543578639073e 0x20941c983f30746 0xe8601b884b0d7a 0x2d940158bd31011))))) (q (q (q (q (w 0x1ec41a785ab13b2 0xc005800d012e 0xfbc1f983a11032 0xe540d18393075e) (w 0x20fc04b809d0016 0x212c35e8825073e 0x124a04ec84f006e 0x2743f6858b0b2e)) (q (w 0x27600680030016 0x16b429e8e4f0a75 0xc9403f8a8f1076 0x10c3c9839f1032) (w 0x25c3d8834f008e 0x20fc2c987cf0b02 0x211c006800b0006 0xc005800d006e))) (q (q (w 0x27746b840378d5e 0x20546f188428087 0x7cc01b864f0c96 0xc9442587931cbe) (w 0x104412839f1032 0xd3c0238045013a 0xe001800b001a 0xc944ff82471b89)) (q (w 0x3630684468017 0x7ca01bc60d0891 0x179c0f940418bc2 0x11e30d81f2808b) (w 0x7ca03fc61f03e5 0x18840f940978c3a 0x9e63068278813b 0x9da1a7c60d0ce1)))) (q (q (q (w 0x9b40f942778c1a 0xe4e2f481f284db 0x7ca1d0c66b03e5 0x19bc0f943e18cd2) (w 0x110e22181f2888f 0x7ca138c27103e5 0x9ac0f9426784ce 0x9ce13981f284d7)) (q (w 0x7ca224ca7b03e5 0x292c0f9449395da 0x15b657381f28a7b 0x7ca2bbcb0b03e5) (w 0x2a440f9458996ea 0x179e5c281f28bc3 0x7ca2f4c91f03e5 0x31140f9461b92b6))) (q (q (w 0x109621281f28c3b 0x7ca30fcc9d03e5 0x2b940f946219942 0x19ae54181f28cd3) (w 0x1682337cbf103e5 0x6dc0f945a18c1a 0x19c666a81f2836f 0x7ca394cb7d03e5)) (q (w 0x2ed40f94147828e 0x5b60b681f28f67 0x7ca3dccb5903e5 0x2bcc0f948099cf2) (w 0x205666c81f29023 0x7ca40cce5f03e5 0x2ef40f948259cc2 0x20b656881f2904f)))))) (q (q (q (q (q (w 0x7ca418ce8503e5 0x2cfc0f9483b9a82 0x210e50c81f2907f 0x7ca02fc05f03e5) (w 0x3a6c0f948479cde 0x213e68381f29097 0x7ca437ccdd03e5 0x309c0f943cd879a)) (q (w 0x22d668981f29127 0x7ca479cea703e5 0x183478e490f9e0a 0x247e6ca81f29233) (w 0x7ca494cf3d03e5 0x18342f649419ada 0x253e6c681f28bdb 0x7ca397c72f03e5))) (q (q (w 0x10040f9495b9ebe 0x10063068c3083e7 0x18d24aec60d1f79 0x18345b146358c1a) (w 0x18363068cc692e7 0x15443f68f7f0f9d 0x1f9c20284090a7e 0xc62e47e78006)) (q (w 0x26760018eec9327 0x31324d2c5570a69 0xbdc1f249ab8076 0x2c046298fa50766) (w 0x282c19b823313aa 0x26c619386a30ff6 0x26ce19382391e51 0xc164d883051e49)))) (q (q (q (w 0x3e124d8c5510d49 0x2e4451349d98b26 0x277600185ad155e 0x28a50cc23d1be1) (w 0xc51c40a38006 0x27f600189fc9453 0x2a623f5c0030fd5 0xc5134a338006)) (q (w 0x28e60018ab2944f 0xb8a51dc0031725 0xc5cd42e38006 0x121e0018486948f) (w 0x29a2204c0030811 0xc2464a4b8006 0x102e001840a891b 0xc5a202c0030809))) (q (q (w 0xc0d043178006 0x19a600186688343 0x33f2528c0031771 0xc69a4a698006) (w 0x1046001841094f7 0x51a52cc00314b1 0xc75041478006 0x2a460018e989507)) (q (w 0x81254cc0031d1d 0xc42542058006 0x2aa60018ed89097 0x3d22559c0031e9d) (w 0xc4ad4ad18006 0x2b960018f4c92b7 0x11aa05ec0030179 0xc744446b8006))))) (q (q (q (q (w 0x426001810895cf 0x2822288c0030a21 0xc6924a098006 0xe001817295db) (w 0x2e220b9c2470f89 0xab47bb47c5863e 0x2b4312866495e7 0x276c57f8def1a02)) (q (w 0x17bc5e388490db6 0xc941a581d3066a 0x27b477b82dd04ae 0x2bf645b89e9175e) (w 0x37bc16880ad1be5 0xd2c5d781d315fe 0x1d22585c257064a 0x22dc4fa874315fa))) (q (q (w 0x1ea44f68c8e95fb 0x2cfe5058f96963b 0x10f45c38d7f1665 0x2d8e08b8cd696b3) (w 0x282c185873d1d61 0x2dd6606872c8617 0x2df64858f95175d 0x271407e83ab111d)) (q (w 0x2dfe4c7839b124a 0x3c2a058c1c50161 0x1bf434a81c58cc2 0x3bcc0fc89c5198a) (w 0x282c3f789ed01fa 0xc1c1f689b70396 0x2e0635087fb13aa 0x25fc5c0839d111d)))) (q (q (q (w 0x39da5c2c83d131e 0x8cc458895f014a 0x2b3c58683b301fe 0x2e144928f95138a) (w 0x26dc07583ed0396 0x21ac5bf88d1060e 0x27544c789a900f6 0x2dfe35087fb1416)) (q (w 0x4345c2c13d0145 0x242c7ca82109723 0x27a441e895512fe 0x8463fd89d50fde) (w 0xdac5c9c26d0fc9 0xfb411c89829737 0xdac41f4bb593aa 0x2ee41ce8f949773))) (q (q (w 0x25fc0d48bb51162 0x26dc18383af10d6 0x2ee44584bbd93aa 0x3f47798df51216) (w 0x1ec4358bbd111e 0x27544db83af1416 0x1fb25dec6a10ff6 0x14f409d842d04ce)) (q (w 0x150c5fd861f0f72 0x2f164b7898f0a7e 0x110208dc3af0235 0x1e5c24d44418606) (w 0xe5456789248f2f 0x94404e4bc79416 0x35c402283e10c3e 0x334c4d18e210882))))))) (q (q (q (q (q (q (w 0x1a42374bd39ace 0x2f660db861f15da 0x19ee57f867b1ded 0x1ecc34d86b10139) (w 0x203412881230afa 0x2f0429f83af068e 0xfd40c6457d864a 0xc421380c90242)) (q (w 0x16cc72484d517b2 0x4ec034857d0d6e 0x6dc30f820515da 0x1f4419a85ef0cf6) (w 0x2fec5e0853f0d42 0x1b6c5e9874313d2 0x223c07e8a6f0e92 0x1fec352854d0a86))) (q (q (w 0xc64c78bc70f92 0x110412882570a79 0xc44d183a311a2 0x3f453787490db6) (w 0x2fec48583a5111e 0x2f1c3fd86a51782 0x2fec6db898f10d6 0x26a45e387fb0d4a)) (q (w 0x8e4710403190d6 0xfea018c9a70062 0x9a40b844d5948e 0x5c61b9820514ba) (w 0xfec2bec3c71351 0x289a33dc37302e2 0xebc1a382511e6a 0x2af435a46b186e6)))) (q (q (q (w 0x814591896f00da 0x1fc44d486b107f6 0x3bcc3a189c313d2 0x2494193867b1216) (w 0x263c1d28395111e 0x27ec779467b86e6 0xe945fd888f14bb 0xc7c4c789a915da)) (q (w 0x26a218cc67b0632 0xc64485813d150e 0x22c41b9867b14b2 0x2492018c86b0062) (w 0x19ee1938319872a 0x2f1e4e187f11361 0xc44c7867b1816 0x2f4e4e089a68063))) (q (q (w 0x1bb601886ed127a 0x14fc0dc814116f9 0x103454285051c92 0x2664302860b0082) (w 0x1d2c4f487a51e1e 0x359c2c089f30e86 0x194c1d586af124a 0x8e44d188d10736)) (q (w 0x1ec43586ed0482 0x263c018893d1352 0x270c3f88bd28373 0xeac4688a010c17) (w 0x3f4447893d064e 0x3f44478b5d131e 0x6e6018898f0372 0x2ef454d8b7f134d))))) (q (q (q (q (w 0xeac46889a71536 0x223c018893d131e 0x2492376c98f01fa 0x269c1cd8b5d938a) (w 0x17e45ce800896fb 0x2f1430f806d14a6 0x15342a18bfb1782 0x359c5c087910a7e)) (q (w 0x21ac41e897f111e 0x2a6c4d3898f00f6 0x2d725bfc581127a 0x2df44688b7f073a) (w 0x2d7649e89a70d5e 0x242c49283d11651 0xce25bec325064e 0x1ec4358b7d0c16))) (q (q (w 0x9b2305c98f1352 0x1c146c88d850802 0x105c193836b124a 0x182c5fd8a9b1602) (w 0x6e445886ed16ba 0x24f403d886b1352 0x1a0a018c98f0062 0x23440dcc65b060e)) (q (w 0x242c4d4839b1b0a 0x282c4e2892513ae 0x1a843fb86f70ff6 0x26da20bca9b134e) (w 0x1082305c3071886 0x195c4d18e830bae 0x26a430588d10ca6 0x1fec4ea841701be)))) (q (q (q (w 0x1fdc37b87f114ae 0x18e454d89a70d42 0x1bc416b82c0882f 0x3e40fc81af0d8a) (w 0xca4195839d111e 0x2b3c19f8337124a 0x282c41e895512fe 0x365a0d7c1cb0e76)) (q (w 0x2a9c4cc89bd0246 0x1bf41b58b290cc2 0xebc41e897f1216 0x2a22160c92512de) (w 0xb5e18389d701ce 0xecc210c0e712bd 0x282416b82c113e6 0x25fc0fb81f910d6))) (q (q (w 0xb060e5883d12aa 0x25544bf8d2f177d 0x26f469042d7907a 0x2a7c556896f1332) (w 0x7ec05580b310d6 0xe7449283b305ae 0x91411982c1111e 0x268c1f681cb035e)) (q (w 0x1fbc5f18307136e 0x295c3fd8a0b13aa 0x1a843fc86fb0fe2 0x258a0d7ca9b134e) (w 0x7c41f342c18766 0x380c4af42d7876a 0xf941f382fd0356 0x8c79687ef0eb2)))))) (q (q (q (q (q (w 0x1bb63fd89d505ae 0x196c10f82230c25 0xecc35a895f12c7 0x8c07386ed075e) (w 0xc9c4f98acf1352 0x282c3f789ed124a 0x1a843fd89d51e5a 0x26a2376c9a71536)) (q (w 0x1bb41cd88d1035e 0x1bb62cf86ae835f 0x2494183839b11a1 0x6bc0f882d707da) (w 0x275420b86ed111e 0x2a6c4d386a10ff6 0x105e41389a8835f 0x396c3b689b7075e))) (q (q (w 0x269c1cd86af11a2 0x182c4d446ed9536 0x1fec3fb89d50dee 0x18e41cd88d117a6) (w 0x1bb654d89a70dda 0x14fc5058a570bf9 0x38d42fec7fb0fe2 0x269c5e98643048e)) (q (w 0x1bb60d786ec9513 0x3cb416b82c1066d 0x282c71880e701f2 0x2f4c3fd89c513aa) (w 0x20f44aa897f1346 0xb061938a9b134e 0xecc12282330841 0x26dc16b833713e6)))) (q (q (q (w 0xc9c4ea8a0b1e5a 0x10843fd8bd28843 0x249416088b511a2 0x6bc54d89a70dda) (w 0x234431c81b88583 0x6e645a85771086 0x6e44d18a891cb9 0xcdc4f9821104da)) (q (w 0x2a6c4d38925064e 0x1fdc37b87fb1416 0xb04447859f17a6 0xb04447839d035e) (w 0xb4c1f241af8062 0x282c16b8d5f0766 0x1fbc3fd89ed13aa 0x3b920dcc5d70d42))) (q (q (w 0x6c4af42119526 0x72c194832b0156 0x110419f828905b2 0x8e44db8eb91402) (w 0x223c17c830a8583 0x25fc1cd83ab124a 0x72c4ea883d12aa 0xb044688c8d07da)) (q (w 0x1fec4ea8a0b0e66 0x269c54d8dcd17a6 0xa2a0d7c1af1162 0x24f2145c735001a) (w 0x2732160c1af0746 0xf1453042d38ca2 0xa6454a8a591216 0x121c16989a3048e))))) (q (q (q (q (w 0x5bc083817f022a 0x234428c851f0a7e 0x8140c5417f86e6 0x26f44a7806d157a) (w 0xdcc71a800b0a7e 0xdcc539890b0c86 0x2e40608b888617 0xf0c5238299040a)) (q (w 0xdcc1328b1b0822 0x253c35b86728173 0x2c05081e703d2 0xc2c05c890b029e) (w 0xb4c4d189a70c86 0x2b4c4d442d38916 0xc2e0c1813d0b72 0x268a1e2c3730006))) (q (q (w 0x2a54123803513c6 0x18429f83c51216 0xb4c2438431022a 0x5fc34d84ef09d6) (w 0x268a0bfc93d11a2 0x282c19289ff1c3a 0x253a169c6a50ff6 0x190c00589a907c2)) (q (w 0x2b4471989a30fda 0x13bc169853f137a 0x14fc16943c589d6 0xf161e285190843) (w 0x1fb453087c5148d 0x4440b784db010e 0x15940be8107022a 0x5f61b985190a3e)))) (q (q (q (w 0x1fb43e28a471635 0xc2a2dcc373010e 0xa3a185c37300c2 0x29cc13281770822) (w 0x142c001830b0fda 0x5de27584ef06e6 0x1fb42dc816914e5 0x5dc2908d3b022a)) (q (w 0x5f4277837309b6 0x38cc05c87ec82d3 0x5f427781690aca 0x39244d383c51216) (w 0x2e649e88d102fe 0x81410983c31465 0x19c5238a3282d3 0x143c0b4818d02ef))) (q (q (w 0x1fb20b4c3730a0e 0x147408381151456 0x60a0b4c1691cb6 0xfec52c813d00fa) (w 0x5a428a80030afa 0x190c4d3400386e6 0x1f656f89a30016 0x2c4d141699cb6)) (q (w 0x269a0bfc6390c96 0x276c70e89a31ae2 0x147406f89d70e92 0x5fc0b489bd09d6) (w 0xc485842105a6 0xc2e72d84171cb6 0x84c3dc84db17b5 0xf845138d7d063e))))))))) (q (q (q (q (q (q (q (q (w 0x10842cd83731352 0x396c2cf80031216 0x268a18fc8d10616 0x2f9c4a343c395be) (w 0x26f4275851d01be 0x5fc169807d001a 0x108418583af063e 0x2e472d80031216)) (q (w 0x26a2001c8d1127a 0xfcc6d58067144e 0x2c9c256407d86e6 0x1f44d48ca51522) (w 0x5fc1a2893d06e6 0x1434289851711a2 0x23440bf81690006 0x1f6468817f0d5e))) (q (q (w 0x1abc3168a6b1351 0x32944d440b9927a 0x3d046d5820507e6 0x1434289851706e6) (w 0x5a428688a482d3 0x242a05cc93d0172 0x1f600180b900fa 0x91c3218de10bfd)) (q (w 0x124c4d140b9864a 0x5a64d3840d0172 0x212c169c26d0521 0x234403e81691216) (w 0x1f6001893d06e6 0x212c33482131711 0x116433c89a682d3 0x1fc421e869f0c22)))) (q (q (q (w 0x26644de89ed0df6 0xa2c3df87c714ae 0x10340b485d714da 0x2e44d3416992de) (w 0x268c12381691216 0x391c08484b1094e 0xc206807d1c92 0x1afa001c8d1127a)) (q (w 0x74c369807d900a 0x1fc4581834b0d42 0x28043a189c313d2 0x1104141830105ea) (w 0x20f44bf825716ea 0xb044688239035e 0x18b404b40b9864a 0xe4c1154169808a))) (q (q (w 0x392450384310fda 0xb0c14d81691cb6 0x62a185c8d10c72 0xfbc6be86b30a66) (w 0x396c20b83e11032 0x6dc102830b0d5e 0x9444d4853f0092 0xc0c22086a50512)) (q (w 0x1d2439c86db0472 0x234445889c30fe2 0x22c405c893d134e 0xc40d782c10006) (w 0x22c448583251402 0x234401881af0006 0x2c3418c40b98582 0x9440d989a88617))))) (q (q (q (q (w 0xc2c3a486db0882 0xda400188b111a2 0x8a41ab4003927a 0x2e400189a68367) (w 0xe16081af0062 0xd4405cce5b1c89 0x26a429f894b09d6 0x1fc460c86a512de)) (q (w 0xc2c3a489c30db6 0x15f411c886b0606 0x268a185c9a7127a 0x3bc56f83390086) (w 0xe94535888f0c5a 0x2e40a389a90cf6 0x13ac435853f118a 0xc62021c9a70d4a))) (q (q (w 0xe9444743199972 0x1fec5058319063f 0xce2021c86b0086 0x3bc49e83198cf6) (w 0xe9444789fb10d6 0xc2c45880431296 0x17a2021c8d1127a 0x5fc1e1430b8c3e)) (q (w 0x13ac05c830b1ae2 0x23144a585530a96 0x1fc4352886b0a7e 0x275c3a489c313b6) (w 0x21ac1d2888f01de 0x242c49e89a71352 0xb0446880030086 0x3062001c031035e)))) (q (q (q (w 0x21ac4b788c50f1a 0x1fec5058df48087 0x2bd435280df02ff 0x16344dc84290a7e) (w 0x1964357430b89da 0x1224021830b06a3 0xc0c11c858d0922 0x2b2435b404391a2)) (q (w 0x281c185c5b3190a 0xc9c5a3853f1376 0x26a41ca83a5124a 0x122449e804306a2) (w 0x8e4276858d0922 0x3512021c9a711a2 0xd466d785ff0a7e 0x37c3fd8a0b0631))) (q (q (w 0x10a429f8af50d4a 0xc66276858d1372 0x5f21e1c67b1279 0x384c57a417d9c26) (w 0x1fec505833901be 0x16340be88c50d4a 0x124432c831909da 0x3bc18f417d8912)) (q (w 0x1a943fd8a0b13ae 0x196418c886b118a 0x28a18fc4890922 0x1f141e2ca270e12) (w 0xe940db8087040a 0x816244893d1352 0x116476684cb1391 0x2664102843d1eaa)))))) (q (q (q (q (q (w 0x2bd466b840d0866 0x282c37d89d701be 0x91411987a913da 0x2d1c3f787fb0ff2) (w 0x20f44aa897f0d4a 0x136c4b7858d0ad6 0x196418c83c3063e 0x22c446889a70912)) (q (w 0x81649e80430922 0x281c4d483950615 0x81429f89bb16d2 0xf0c0be890b063e) (w 0x124432c84ed0b1a 0x10c458893d0912 0x3c02021c58d0d5e 0xa0bec0df0a7e))) (q (q (w 0xc40d782c10086 0xc1cf88ee8007 0x10e625888e8063 0x6be00183a911dd) (w 0x8163b48a1b17a5 0xc1c0d78c2b07da 0xc449e86bd10d6 0xc4778c75134e)) (q (w 0x269c1028e0a8583 0xe64492890b040b 0xc449e83a711a2 0x39fa018c00311de) (w 0x26a4018830b84ca 0xdc47818f370fda 0xc600188ef0582 0xb0635e830707d5)))) (q (q (q (w 0x382a18cc9e51381 0xe0a18fc6bd0eda 0x24921e1c6ab0326 0xc47782050732) (w 0x1db46158eb8840b 0x2a6c0d780311162 0x1ccc5958c0287d7 0xbfc35087fb13aa)) (q (w 0x1ea475b8cb68823 0x1a944a987ef04a2 0x2a6c20844178a86 0xd9401888b1047a) (w 0xc47783eb10d6 0x264a1f5c2051216 0x291435244119b4e 0x2a6c7778bd28843))) (q (q (w 0xc44588b2d075e 0x21ac00188ef06ca 0x15e42d0443180f6 0xd946d344ad89ee) (w 0x12b41d7816c8963 0xd0c34e8a9b0b0e 0xc445887ed0bca 0x12c42188bfb06ca)) (q (w 0x268c4c7807b10d6 0x3c0c00188ef07d6 0x21ac00188ef06ca 0x242a218c98f00f6) (w 0x396a102c431040a 0x3e545ee4431914a 0xd0c2b68365137a 0x23bc08b80311162))))) (q (q (q (q (w 0x269c54d8af10006 0x382c4d344ad8082 0xcb458189e90eca 0xd0c1b2890b1f2a) (w 0x249401888b1095a 0x81400188ef022e 0x10c2018c3eb1346 0x23144a58ddd09d6)) (q (w 0x21ac0d789a70086 0x8141f589a30062 0x26a400188ef0732 0xc600188ef18ea) (w 0xf92021c4430275 0xe7c49e413b93aa 0xe00188ef0062 0x3022018cced1661))) (q (q (w 0x4f42a241af847a 0x32b4510851e840b 0x1cc419f43eb8852 0x61c02480df0502) (w 0x84c79042818316 0x12b613387e48863 0x125c20e8fa1099d 0xade15b82c8892f)) (q (w 0xd22164c139154d 0x1fec4f489d50162 0x1a8457d8cc50fde 0xdac16440b1864a) (w 0x136e22186ea899f 0xc5618d83150145 0x34c1af8b170a71 0x10a42b28a2886bf)))) (q (q (q (w 0x14366ad89948a0f 0x143e25d84bf0c21 0x1af4289cb770d41 0x145625f84b9061a) (w 0x261228bc5471bf9 0x31f44c445158a2a 0x33a467584c30272 0x2a1c4c4453386e6)) (q (w 0xdcc2998a59027a 0x25a47c0897c8a67 0x634513806d155e 0x85c19c80df0862) (w 0x1a9400189890a7e 0xdcc2998903064a 0x27b43f787d11416 0x844bc44318a1e))) (q (q (w 0x26c4299c9690006 0x164c59d45399f22 0x3e044bc897d0a8b 0x10c4432457d9646) (w 0x143c4f687ef0a72 0x2c341ca891c8863 0x10c445483a31192 0x10c628787d11416)) (q (w 0x1fbc21889c11269 0x10c64c2850f13da 0xf1c35b85b114b1 0x12451a89688b43) (w 0x14bc144857d0246 0x1ea436d87f112fa 0x1d0c3a489c30c1a 0xc5c4648a010472))))))) (q (q (q (q (q (q (w 0xbcc2d088a91a9e 0x12f425d836917ea 0x262421886930d2a 0x14fc140457d842e) (w 0x232404182570472 0xbcc52c83171152 0x24c4358428187f6 0x29646c180df0672)) (q (w 0xebc5138cc31152 0x1a5425f84bb0502 0x2a62140c9890862 0x25f429f89d701be) (w 0x1e143f7852f0d4a 0x1d443aa89e91386 0xf24661880d1152 0x12f425f84bb075e))) (q (q (w 0x262421886930d2a 0x1102140c2810246 0x95c500852f8e62 0x296418b88a91192) (w 0x10c434a828107f6 0x16c41e586b68503 0x240c10b89890502 0xe8c46442818afa)) (q (w 0x1f443998441062f 0xdcc45482570c2e 0x12ec2be89030502 0x238c22c4281897e) (w 0x39a44e3833d12d2 0x37fc4bc88870eee 0x275c60580df01de 0x252423c882f0972)))) (q (q (q (w 0x175c4c085df0d2a 0x1fec50589890862 0x219429c87f90df6 0x8022bec4bb0502) (w 0x280419b8803048a 0xc5c4a48093105e 0x27b450586170afa 0x219429c87ef0ff6)) (q (w 0x1a5425f84bb0502 0x1922140c4310bbe 0x8c12687210faa 0x120423c83370672) (w 0x1bdc3448681060e 0x1a843fd87f71416 0xa0449a85150d7a 0x177c34a84bf0972))) (q (q (w 0x3e02126c4310bae 0x2612140c5171716 0x143a126c003049a 0x27b429383178d26) (w 0x2abc00144318f52 0x247228ac3af0a1f 0x3bda293c395189e 0x1a9229cc9f5186e)) (q (w 0x154c029845d0dde 0x14dc2d6898888bb 0x2aba2bec4eb0282 0x14dc091880d075e) (w 0x15f448189890b5a 0xc4be897909d6 0x1a9429f85470a9a 0x1dfc37d89e90ff2))))) (q (q (q (q (w 0x12e425d845d10ca 0x24d410b85448afb 0x15164be89850d7a 0xcda2d0c6a11312) (w 0xd2c4c2860f04fa 0x5044818545064a 0x13ac2d685370246 0x282c3f789e912fa)) (q (w 0x16843fb86f70ff6 0x153400189791312 0x1174432853f0a8e 0x146213ec4b90976) (w 0x27642c9897d1daa 0x151625e84bb0ac6 0x1fbc3d4840d0006 0x203448145a18d4a))) (q (q (w 0xbc441681230282 0x16b455786b3075e 0x30ec001824d1312 0x27a43d485a112f2) (w 0x9f435284590fde 0x12e422e88650afa 0x17844c0427d8976 0x153422c840d0826)) (q (w 0x25f222ec4bb0972 0x17cc50f84590a8e 0x24744e28acf01be 0x25e42bb89810736) (w 0x18e418388c908ba 0x1bec37b8c7b0c1e 0x1fec3fc87f71416 0x12ec25c86bd0d42)))) (q (q (q (w 0x11764c28003049a 0x15122bec7470005 0x32e422c8865081a 0x1f8c3d48a0b0f06) (w 0x12ec25c87e10fd2 0xe5448e83a5110e 0x27f459d897d0a8e 0x117449a824d036e)) (q (w 0x15164c480030b26 0x281c5348bf51b39 0x27f459d83730ac6 0x16846f688648b43) (w 0x151c2a2868505e6 0xe5459d891d12fa 0x164c0db888713fa 0x15f431c8989074a))) (q (q (w 0x22a412684bf0972 0x24d44c2800304fa 0x1034408454588ba 0x1bec22c84131302) (w 0x12e425d89b10ff2 0x9342a289790a9a 0x190c2bb89808b43 0x20c46da45b98c72)) (q (w 0x17ce50589d68bc3 0x30ec48f87af1206 0x221c07e85e1088a 0x85c2a6844b074a) (w 0x9f445485a110ca 0xc4c4854512f2 0x9f622e8935049a 0x26047c384130f01)))))) (q (q (q (q (q (w 0xe8c46485b904fa 0x24d42a289790a9a 0x12ec25c898508ba 0x37c67c427d849a) (w 0x11ac0c6897d0b02 0xdcc2b3806d13ba 0x25e44c484bd0976 0x20ea22ec9fd0042)) (q (w 0x1fbc3d48f7d028e 0x6dc22e88651362 0x25e44c4824d097a 0x51e13e89690042) (w 0x17a45298427098d 0x93422187b90bf2 0x219403685671312 0x844bc893500f6))) (q (q (w 0x2612213c27d12d2 0x25f4760845d8d7a 0x12ec0a38935084e 0x25a40108979097a) (w 0x2774213414784fa 0x15442a1886512fa 0x26240108979028e 0x1fa0a3c27d12d2)) (q (w 0x2024261407f8886 0x287470c84db01a6 0x164c22184eb143e 0x15442a5897912fa) (w 0xa213c53f10ca 0x282c2934147828e 0x1ec68889350f5e 0x1584432897d12f2)))) (q (q (q (w 0x12ec29f85670ab6 0x136e13e8969097a 0x4c00880090985 0x38f4235858b0a4f) (w 0xc4c481b70926 0x11ac22e893488d7 0x9f44b4800309b6 0x522235c24d028e)) (q (w 0x110c02f8bbb0bd2 0x221c3c8854312fa 0x29442c0858b0b32 0x25e403d88650fd6) (w 0x25a471e85e70042 0x136c235804104fa 0xc4c48147049a 0x19442124021926a))) (q (q (w 0x5262c5800280bf 0x17c0a484930a4d 0x93413e8969028e 0x25f45f98988884b) (w 0x2c042138543042e 0x136c193888701fa 0xc1ca891d074a 0x9f44b4846b084a)) (q (w 0x25e2010c021049a 0x9340a380210ada 0x17da010c27d12d2 0x90435786390be2) (w 0x51e35087f114ae 0x1a22212c5930005 0x1bdc4c28427861a 0x12fc25c86a10fee))))) (q (q (q (q (w 0x14ca010c0211152 0x3c8c61d446b84fa 0x11ee528847b0a7e 0x162c29384430bd1) (w 0x16644438a8f12fa 0x27f423d85810b2e 0xc2358989036e 0x11ae126827d12d2)) (q (w 0xa23dc5610005 0x16f400144db8ac6 0x15162cc80028a67 0xa107c20f0005) (w 0x1654001420d841a 0x134e26980028ac3 0xa2b1c5970005 0x16b4001458b8b22))) (q (q (w 0x164e2d580028b23 0xa2cac5b10005 0x16fc00145978b5e 0x136626c80028b33) (w 0xa2d0c5c30005 0x171400144d789ae 0x16b62e380028b57 0xa2d7c5c10005)) (q (w 0x156c00145678ace 0x15762ae80028ab7 0xa2aac5550005 0x16a40014217842e) (w 0x82610480028b53 0xa103c2070005 0x86400142038406 0x85610a80028433)))) (q (q (q (w 0xa2d8c5d30005 0x173400145b98b92 0x16fe2e780028b7b 0xa2e0c5cb0005) (w 0x109471440038ba2 0x17162b28e328b87 0x10a109c2130f89 0x11ec05c40438abe)) (q (w 0x171e3218e348173 0x262a100c03d0401 0x85c2d845498a92 0x164435945c98ace) (w 0x11ac1cf88e68b97 0x17365a1898488d7 0x152c235893503ee 0x2e0c57888c912fa))) (q (q (w 0x10941d4895b074e 0x24c048808d10ca 0x11ec240847f08f2 0xebc39783e48b9f) (w 0x209c45489851c5a 0xe9c08488c91dfe 0x3c044c084250a42 0x11ec2e781170ada)) (q (w 0x2624235893508ba 0x12f425d87fc8b9f 0x33fc1d388c88ba3 0x286c4e045d3897e) (w 0x17c4c085d30fc6 0x13c42f48527130a 0x2342e88f790886 0x11fc23c80930122)))))))) (q (q (q (q (q (q (w 0x11ac49a845d0902 0x11cc25380088a4f 0x5d420585b308ea 0x110c22480430a6a) (w 0x16241a185d11ef2 0x244046884f0d3a 0x120423f84790126 0x24d403d886508ba)) (q (w 0x173c4bc852708d6 0xc3428941759312 0x1fc13389851152 0x24d422e84bf0972) (w 0x25f2205c39308d6 0x44c261840b0ba2 0x1ec432845d020a 0x11ac49a85cf12f2))) (q (q (w 0x102c2b381748817 0x173c4bc807b10ca 0x2f420bac46b126a 0x84473440b8b22) (w 0x11ac49a845d02ea 0x1af41868dc88043 0x7dc2a985cc82eb 0xe7c49a83a71192)) (q (w 0x9f447383a91706 0x11e423f802112d2 0x120404680930122 0x25f42a3852c8893) (w 0x9b44a08b070246 0x239c1b284bd0976 0x2cb47bc445d84fa 0x300c35383af0a8e)))) (q (q (q (w 0x240c1b2845d1152 0x1ea44ea8a1b1c12 0x183c3f087e90fc6 0x24c048808d0d7a) (w 0x239c240847f08f2 0xe9c464830704fa 0xe6448e839f126a 0x844b4827d11ce)) (q (w 0x864c2844910ca 0x1ea44f683171bf9 0x1fbc7c0408d897a 0x25f42a3808d0123) (w 0x1af43e5408d8042 0x3bfc2eb89851c5a 0x384449a88c91302 0x109408b839f074e))) (q (q (w 0x150c2a5897910ca 0x12fc25d84b90a7e 0x24e010824d11ce 0x9f625e84bb0861) (w 0x24c13e87ef0d49 0x844be808d12d2 0x24e09d87e8811b 0xe9c46483070d12)) (q (w 0x26242c886b7075e 0x239c25f84b90d7a 0x11ac49a808d049a 0x16e2010c9850042) (w 0x2692046c5bd018a 0x10455c40c58886 0x9362758cc08277 0x28c73684d908e9))))) (q (q (q (q (w 0x14d213ec55f0b2e 0x86400143178ab6 0x4fc52c443189b2 0x1b410b818b07f6) (w 0x82405144498ab6 0x1a943ae87fa88bb 0x215403d88c088d7 0x11fe2bc869c88f3)) (q (w 0x120635e8c77147d 0x37d225cc4d908dd 0x12ee181823919de 0x2d4a25ec59b0a3d) (w 0x302c42844bf8142 0x153421044c39116 0x1a5c19389211236 0x149e0f685b08a27))) (q (q (w 0x26c22afc26d1085 0x1bf22bcc0f714e2 0x8459e45b38042 0x173e01086d48b9b) (w 0x1b7a2e8c02117f9 0x8404a45d38042 0x178601086f0812b 0x1b4a2f8c0210de9)) (q (w 0x8424245f98042 0x18360108772890b 0x31e2307c0210d85 0x8461f461f8042) (w 0x105601084148c93 0x1c7a334c0211449 0x8464f46738042 0x19ee0108bf88cf3)))) (q (q (q (w 0x34ba273c02109cd 0x8465946bf8042 0x3b601080ec8d87 0x3ac2369c021177d) (w 0x8420146d58042 0x6601080188807 0x2dca36fc0211abd 0x846df46ed8042)) (q (w 0x1bc60108e308ddf 0x27222fdc0210bf5 0x842bd46f58042 0x1bf60108f9c8af7) (w 0x662384c0211f35 0x8418241998042 0x1c0e0108702860b 0x2c2a38fc0211305))) (q (q (w 0x845c047218042 0x1cc60108bb48e5f 0x2c20dcc0210371 0x94c76740218042) (w 0x196c02340b19bea 0x1d1e36485ce84a7 0x10943a8ccd3098d 0x1af41f6475d9c7e)) (q (w 0x3bf446d4773861a 0x31627580c48eff 0x26822ddc1e90b75 0xd6459681231a7a) (w 0x12ee07784ba8f03 0x62c0348a471659 0x1e0e0a08369042e 0x9f2102c0990409)))))) (q (q (q (w 0x14f4221853b04e6 0x222a13ec5670282 0x152c4c6453d8752 0x19240ca83828f5f) (w 0xa7400c80a7076a 0xb1c6ab84a1003e 0x1ce44ed8b6f0586 0x1d0c3a487590db6)) (q (w 0x9044ef8f59064e 0x29e2c982248033 0xc042e641958d66 0x21845d6823b05ea) (w 0xbd612b8053103a 0x1045178b091719 0x82410c80a28603 0x1acc1eb834e8c93))) (q (q (w 0x164429a47c58d6e 0x1f562ca86b68f97 0x14fc63147e187b2 0x1fa62df85b903da) (w 0x33fc4cb865b0b95 0xfb44c6876b0dee 0x1fae35e81f71bd2 0x1e7c00f8455092d)) (w 0xc0c14485ff0d16 0x1ccc52b8643047a 0x19fc3fd87f10fc6 0x7ed8d42))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048942596),(1,122060287901856),(4,128657491853445),(5,3984960646211910934573),(6,13423403111),(8,128657491853459),(9,128657491853475),(10,89070240825456),(12,17946626629894065510107665866214940700),(14,1333091880732508165),(16,38688061490653927582375942),(20,30528992835895347489480709),(21,3210012722242485723161),(23,4340913555048982131126227610738821),(24,267425576998862690459324809241),(27,14362927207),(32,15369789542),(33,968384431072108646),(34,15772442726),(35,130857051930726),(38,37887379405293939354674200972111290504),(39,126033652970105136648265733),(42,9740061028098951421956),(43,9740205143287027277828),(44,837725059920863261),(45,65289853400915678338359429),(46,7231884871552765927557),(47,125907840344166),(55,69218973125754597615665304),(56,900812294115631236),(61,5704785945),(62,224309030027328),(63,1017931726775959654),(65,396347007335505961),(68,486444290999214116),(70,122060556402833),(72,27649564745),(73,1661898635606474800),(74,1823983139865886726),(75,130857051668582),(78,1071980969417031782),(79,396345907622551593),(81,11678236816),(83,9408893442514451267668),(84,207996898847158477818741964804),(88,11364059075721468125204),(90,544758907139085297784979890212),(91,126940162754778232313184264),(92,1053962173868032201),(94,7047484991408358826129),(98,999917329072070758),(104,8338910223697456857269),(107,2941016),(110,7748456757111532191891),(114,12544200349672429264915),(117,169330495365139),(118,3991987215282628138867223436965723551951798276),(122,513160432589508944064844662421438112931846),(128,1703885825068828578298268649308164),(132,1053962173867958469),(134,55617007930405251917725829),(140,20737564737),(141,1396220899052937269),(146,1396146123604959251),(149,11400574282943886172201),(153,10256632915856673923090),(154,421964425521693604898524719820097372340228),(155,10256777044239291965458),(157,1062975420436652134),(161,15237560097920202006547),(163,990862293544116265),(164,1810651),(165,963857191877664914),(166,963870386419859607),(167,963870386419851410),(174,66498742336053757865033856),(180,130307899834470),(182,7010586996361904955494),(184,7121267467952061685913),(185,4722852928261028487213),(186,4169292959168036372505),(187,869295344739098761),(188,1387210952025743396),(190,120410818158613),(191,1697886199597047828),(202,9408911462960274702420),(204,30829600855720030204313616),(205,495452587081146375),(206,9408830389920510238877),(207,8191345281055680061597),(208,986391133604241540),(211,122608030015634),(214,102761941677051503249170459),(215,107598567364772951415431209),(217,1022421581367271587),(219,140200685985894),(220,21269737270831667698527507541634711558),(226,13208377720165357838383),(231,8744788136213905866965),(235,1067472971339661356),(239,66498779297092600622907481),(242,48382068801556),(247,84628054247696038992486420),(249,15369609318),(256,163424407381515613989675089924),(257,10805829789),(258,534850550051491080441796223129),(259,10805829785),(260,12953329823),(261,55616823408919120069165201),(262,10805813401),(263,10805813393),(264,576516281197764628),(265,7674714822310257369228),(266,10805780625),(267,12953329817),(268,12953329809),(274,1053962173800874068),(294,68916889258322026468835528),(295,2028404384168011847711556643110916),(297,124258102403174),(302,10846928735012546469922),(303,10847144907794660253730),(304,10847144912193109418018),(307,92919941062758),(309,96218610196582),(310,100616656707686),(312,100616522457190),(313,100617059360870),(314,100067035119783),(315,783718705347706983),(316,819750800901554279),(318,8449577170192060063846),(320,463922444504809545),(325,7933059319032393703527),(326,6288081818312266927601168893272114),(338,2150098839976533167854894152990724),(339,100066363891861),(340,628941851350159893449955131555),(341,1058470168857198755),(343,129205166981283),(344,105014904578210),(347,71335257271255916703178892),(350,7261944506548815668940252935143444),(352,4169360513163856289824),(356,9408681751889541537939),(361,828762948562657382),(363,11806492703664504037405),(367,1053944579265757355),(368,8449437548157311557765),(369,12819243169),(371,130307496738860),(378,6003848280394318659732448968122391),(380,11806492703664504168489),(384,567040617850360804827601248358),(386,2596366326664002407306112127934470),(389,9408668240539964170393),(393,64382716314359581811826824),(394,97318390276254),(395,999917328870744262),(396,21542871105),(399,508942495980642349),(407,14499438109751106387972),(409,17047134236),(413,11363649259700249575429),(414,802278236434763903477767118898),(422,11437445230550092947478),(423,131407344418919),(424,881479806750528351035208409124),(430,7010591510957521100953),(431,59487334344227066582087213457039220834),(443,544759511712689135321120817315),(457,15235047526),(459,977340499545727021),(464,131407411535974),(481,11584965139944509423645),(482,1148538314456154256),(486,842273747377504358),(487,842274297670262934),(496,140203773485158),(497,121501874036756),(500,11806776483222217302064),(501,1031445275242733716),(510,195720318328899),(511,196819964190787),(512,131407545745511),(513,30529029805961730265759748),(514,108312768168068),(515,109412279795844),(516,116009349562500),(517,9408812373322172391577),(520,828761848111374482),(522,973128469445673671771711619108),(523,3712129138007357975247183843500068),(526,11953868503918762827780),(527,11953940561512800755716),(528,396363501956268052),(530,1810645),(531,111225898279995990119817257),(536,999917878022512785),(538,954875284611965060),(539,1026932878649892996),(540,1026937276964839556),(543,179226167279687),(544,10920981427534025793574),(545,118210990497894),(546,14362935495),(547,140203772993638),(548,64987179264703143416766617),(558,106114550341776),(565,68310322996282114896781367),(568,117110337872019),(572,864785696656367660),(573,14564368585),(575,15168430299),(576,4169356020559546662960),(578,1837526928123854914),(579,112710814679172),(582,120407396073604),(583,15369781357),(585,15772459110),(587,3099417835540070924292),(588,1396148323769114649),(589,911225423405762961281940586512),(592,107605466447052119063502884),(593,7221379648655701632983488552083524),(594,126941195970631135958433804),(598,7416419872882348466278),(600,100617461899397),(604,7969898772232433442952),(605,34154847867463557793947673),(606,959382183109755028),(607,97318323159199),(608,114912656949392),(609,93095110232458807612948508),(610,6899911046515465175184),(611,15705260236),(615,9408681751338846199955),(616,454910296507842580),(617,14027432137),(618,7121271975400449507472),(619,14027432081),(620,14027399313),(621,14564368537),(622,1148548761762881719),(627,32039744327097051387052036),(635,981902380739747986),(637,13134536690778379681813),(643,8449631219985866236036),(646,954868685662224433),(647,17114521790),(648,8449568168489692340356),(649,64080447974911747723517972),(650,17114521663),(651,12618036868861838114889),(659,120960776273953),(663,11400596773450474135590),(665,14967087321),(668,4058747622506749141033),(670,116560379936796),(674,1810589),(676,124830999178606649434103833),(682,14564384981),(685,14564384969),(686,14564384921),(687,1071982617677865062),(688,14832803997),(689,1810637),(691,14564270233),(694,125908377215078),(695,454911946580893716),(696,128150638308093626264731674),(697,1328622920084013102),(699,15839567974),(700,382835108740366361),(701,2150158270166174178968100162125830),(702,1933525),(707,4722762835375142838313),(708,14094196838),(709,14832804045),(711,999919528094965914),(712,17114587351),(713,17114587355),(714,17114587295),(715,14967038111),(716,14967087313),(718,959379434061930649),(720,14966988961),(722,8032096675049588280127517135863814),(723,224306748145694),(724,14967070935),(725,14832836817),(726,14832771233),(727,14967054545),(728,120960776274080),(729,19042721724462630468452358),(730,119989614136321549866778630),(731,12544781373947945590866),(732,122060556402896),(733,1144036915530088599),(734,122060556402848),(735,122060556337312),(736,999920078052524192),(737,14831747100),(738,990909029500002437),(739,508962289136082989),(740,990906280721260697),(741,17114710231),(742,163424709612943488351884935172),(743,1783450743219552262),(744,163424709428498565612926271492),(745,1751925545827958790),(752,1765436344710070278),(755,1148542161538850918),(756,140203504746598),(758,1067478471247413351),(760,1805968741356404742),(761,238047958835220),(764,1841997538375368710),(765,7220787909991565470433678442151940),(766,933473288400054951569883832356),(773,911220592388025053133561929773),(774,1769972933713297474),(775,1751958535203815490),(780,586852495510515058780119662724),(781,1148547663123529830),(782,7221270751338322839261009448083492),(783,3791507817615253964057754444230164371015368720),(784,7969961824275611672678),(787,1603342497420714052),(788,85765799641116),(789,126941712560545388294848554),(794,16040419431),(797,732949363068065809792615391240),(800,1333091880732483592),(804,12953436321),(815,153826074712310752356334116195437035700228),(818,33854018603800831694340102),(819,1648378493627318318),(820,262470491963644309505084358662),(821,824251650810118246),(823,1071980970558169190),(824,125907370295398),(825,6287710403957583072697317876432900),(827,24482445096286304323436550),(828,14610105065593773359110),(829,215421515808933400127878594564),(831,3448960),(835,111225898279995991998603281),(844,1860053722890649650),(856,6288178384889771620732314598170674),(863,51176616607988650182734148460234194948),(864,2028404381750012634529708617285636),(865,163424709428498568361369796612),(866,14499438098204019703812),(867,1825580282690812405835944039596036),(868,14647012050793696116740),(869,14794586003383372529668),(870,3247018804229014175769),(871,1053962173263609884),(872,15089733908562725355524),(873,13903864545800483934175238),(874,14610114065644726231046),(875,3726638666390345908244),(876,3449141),(877,3481897),(878,3514653),(879,6247232241761881723086555094056966),(880,3547417),(883,3252489),(884,3350793),(885,65289927305006456155340949),(886,14610114065644726198278),(887,14462540113055049785350),(888,71947061700092815725437019693559029766),(889,3481959),(890,262470491963644302907209203716),(891,3481969),(892,108210298332287598609088534),(893,3514697),(894,2324496937014083649545),(896,3252503),(897,3434488999768426237905934545489175950787846150),(898,1148520721666203814),(899,26599578012717786016718868),(900,279794095730994234357083996166),(901,3514649),(902,13208332681419566948390),(903,3219739),(905,7969822189595405746312),(906,11585104753182225391642),(907,3547421),(911,8782600290678045991755712334888984),(912,3457018417210540125459527992799029747859374084),(914,3252519),(916,842268249416818790),(919,2596428234849268404539723096498182),(920,8782600290678230490726595161194520),(921,3547433),(922,7933059328928938008729),(924,3481901),(925,3547437),(926,119997251088368065889673222),(927,65288746528717261757423752),(928,1148518522038853782),(930,999917878962200774),(931,163421989087109479419942584324),(934,70372435599380),(935,2028404381750012643538557139468292),(936,125908847116492),(939,3547447),(940,3383611),(942,15369715925),(943,8191345281055680094395),(945,900808995714924616),(950,2629760),(951,3219781),(953,1441214007527940128),(954,3252549),(957,3252551),(959,100059182432284),(960,56829649022317313359269650183953752137),(961,7969961824276283056281),(962,3514711),(963,774708206148550700),(964,25234210844),(965,756693807639068712),(966,2433112),(967,10920981423135710715909),(968,4722780862419579609117),(969,139648849559684),(971,970656216698018131510496198672),(973,2760969),(975,13577380161132188278793),(976,3449173),(978,3514709),(980,3383639),(982,1026909785281298532),(983,963886874463207449),(984,729668911339962396),(985,8191327264457543041126),(986,12147228700),(987,215510655123486),(988,7933005282983690838118),(989,4381530368342878068671140659871889),(990,963859390498111574),(992,38689352762729740462456840),(993,3449189),(994,1148546562739593319),(997,1148536666665402566),(999,954852191243370580),(1001,810737003167514676),(1002,17114316959),(1004,13540234422471194910724),(1005,864780198695960640),(1007,196819494387719),(1008,17114259615),(1010,905324691513983129),(1011,729666712316706905),(1012,8191345275001855549481),(1013,4300150640951508916853081418997785),(1014,4722875445158512795689),(1017,3088753),(1018,454911944567463981),(1022,576512435189096518),(1023,1053962173263855674),(1024,1396149973036736550),(1025,169328347652115),(1030,1396149973036736534),(1032,15369535590),(1034,15369650278),(1036,1148547110884655206),(1040,881516070650809631075870474260),(1042,140203504484454),(1043,140203504681062),(1044,8412471988114417819676),(1049,15237560102869279588402),(1051,1067470223769706644),(1055,855785096552456294),(1057,130857252995174),(1058,1697919188704075821),(1059,9408668240538890272870),(1063,15772303462),(1072,10920801280799883444249),(1079,828762947690086502),(1089,1148520721598988442),(1092,954846687443263509),(1097,1144040213863538790),(1106,15772459218),(1109,1053962173263708200),(1114,15369347174),(1125,1053962173263740972),(1130,7822288780946979307652),(1137,117661167190105),(1140,1053962173263806516),(1145,121510599237734),(1151,139651399745625),(1154,1053962173263822902),(1159,792726454089613414),(1164,549710666816489904365827178568),(1167,1031433178601300070),(1172,855784546662424678),(1179,128657491853424),(1184,824258248953741414),(1187,279253417023684628),(1191,130853226438758),(1193,396343158239445028),(1195,48382068686868),(1198,4624919286004033131535120814571565),(1201,1612420065150672931),(1203,130299644903468),(1209,6752323574879495544935),(1213,11806492703664235601945),(1219,130307497607280),(1225,10872832132),(1230,128657491853458),(1237,212945636025510547506212257796),(1240,25233629209),(1241,2693490376279687766041),(1243,11806492730053186011181),(1244,8449599696438547857609),(1247,13208377720165357772847),(1248,25233858625),(1249,3416373),(1250,508942495980625940),(1253,864796144299327633),(1254,129757741613219),(1255,3416405),(1256,9408699765738094035100),(1257,1396198901773951026),(1258,3547457),(1259,169328482099220),(1261,3481957),(1264,396363501016621075),(1266,3088705),(1267,5755960647487972442140),(1268,3383607),(1269,2629943),(1270,3383655),(1271,15168397459),(1272,3088695),(1273,169328750534676),(1274,1387164214258737193),(1275,1387164214258737197),(1276,1396220891536728086),(1277,2531416),(1279,1387164214124494893),(1280,1387137825644060713),(1281,126941933934986170800283693),(1282,963880277393449032),(1283,990910679572750483),(1284,125908377215129),(1285,3547445),(1286,10920927381589718278152),(1287,13208364209366475661353),(1288,13577744952702140252208),(1289,999917878962200726),(1290,96718788444595698394177561),(1291,3813566279774654318039936206666412908846563332),(1292,3984951630217771065385),(1293,3449209),(1294,972895731307823254),(1297,7896035226495579521170),(1299,140200686117008),(1301,15772303523),(1302,15369535651),(1303,905323042246541465),(1304,833265447134036008),(1305,855784545856987280),(1307,959351393092796563),(1308,140200551866512),(1309,140200551833744),(1310,206716776669269),(1311,1693415588137443393),(1312,833258850064269364),(1313,13909259411126936551492),(1315,106115691372688),(1316,38688024583651132856049689),(1317,7969898752437868626052),(1318,1387138925356883993),(1319,1531271707766587412),(1322,990912329042010260),(1323,3416421),(1324,106114751733918),(1325,117657945448533),(1326,396363500144205853),(1327,828762947555868816),(1329,279804977465557526442846486548),(1330,7084410014100092207265),(1331,50583374045204),(1333,140203706032311),(1334,1603338098971279396),(1335,1387138925356941332),(1337,828762948092846230),(1338,125909249728713),(1339,70373106647072),(1340,1697927432625324064),(1341,66498890031626628634001540),(1342,11806208973589176516640),(1343,3088681),(1344,15369732269),(1345,117110136389781),(1346,1679557),(1349,893021),(1350,38688024543114886778191892),(1351,414379000178581533),(1353,2531456),(1354,48382203043876),(1355,30528623955077411402825733),(1356,534855083523274103454310801556),(1358,576517383930806308),(1360,1022438076189417620),(1361,64382716206258897103798408),(1362,6899911046515867852950),(1363,1148520721666203798),(1364,69218973071709751813152921),(1365,972895731307487380),(1366,118211795460249),(1368,124256223780903),(1369,8117540287063797440674),(1370,576509135177515040),(1371,15839568035),(1373,999917878961684563),(1375,196266382737444),(1376,11585104749883287748634),(1377,680077632284827668),(1378,12101460469257547055121),(1379,130306758541412),(1380,860289793879400594),(1381,14124386227962115924295612256487645190),(1382,1603340847884836900),(1383,169328750534692),(1385,140202632290487),(1386,6715371477258046119973),(1387,959377234837315717),(1388,85770564542492),(1389,105563586306076),(1390,8449581680390569140357),(1392,990912329042010308),(1393,1441240400035061822),(1394,8117540287063797285021),(1395,95668317429913),(1396,77075773269958246540673171),(1397,1925349),(1398,1148536115432898704),(1399,125909249728645),(1400,15168364757),(1401,1017916331868364963),(1402,120410819035284),(1403,869299193029795985),(1404,1387155418031357977),(1405,70372435599396),(1406,6198610468556302114869),(1407,10920936392637465042980),(1408,576509134372225044),(1409,11437445230550093021225),(1410,206716776554521),(1411,968375087236694169),(1414,1387141124380270633),(1415,125909249630341),(1416,4722695268184109531156),(1417,4169450597801995542573),(1418,1396148323769245737),(1420,1031441426414936227),(1421,855785096552456355),(1422,124825391300854247118389270),(1423,17046708289),(1424,17047224449),(1425,25233629257),(1426,1144019862696714295),(1427,15839617253),(1428,968378385771602073),(1430,968378385838825625),(1431,206715770044481),(1433,13134568225872584286281),(1434,32644797613767974040444964),(1435,11806492703664705347609),(1436,3407960),(1439,1950114167948484653),(1440,2547800),(1441,508955140766933024),(1442,12101951369863468990472),(1443,48382068801572),(1444,34155954888285161131450388),(1445,1612349146651205702),(1446,11437373172956055093273),(1447,7896035226495780937880),(1448,11363649243207575085076),(1450,999917878961954963),(1451,77075810226507235177316505),(1452,267426182052135883570458206230),(1453,32644723813298474989461524),(1455,9408663733092046102681),(1456,119988322760644801400455172),(1457,990910129817165977),(1458,122060489269402),(1459,990910129817329812),(1461,1396146124611698710),(1462,130306155282576),(1463,10920927384338698674184),(1464,12147621946),(1468,11438129865654383558694),(1469,14351864145614343290884),(1474,824254399589310608),(1475,12617969311019002544150),(1478,1031448573710499972),(1479,64987179224166896868991112),(1480,455617249233495442757501714565),(1481,7416419880579332513894),(1482,1387138925357015081),(1483,1026913077574344741),(1484,11437841569857289994281),(1485,905324141758062694),(1486,995414278663643334),(1487,995415928669397190),(1488,855785096552505513),(1489,55617340025843423485517960),(1490,999917878961709203),(1491,576511335677468740),(1492,20871905368),(1493,454911944567463977),(1495,11437445230550093045801),(1496,1026915284315185189),(1497,1053962173263970376),(1499,1603411772693061668),(1500,855784545856987238),(1505,111225898279994890608025641),(1507,20737335321),(1508,10920720216006859235363),(1509,65289410679062857581273236),(1510,57430765657765662059315344),(1511,32644797613767974040477737),(1512,8191327264457341984921),(1514,999920078253367443),(1515,7822306795345958576274),(1518,4722875438010412285993),(1519,1396207703839662130),(1520,12549718044),(1521,13135468951295616262189),(1522,125905491247267),(1524,6789181034780523896965),(1525,119997251088368065889599494),(1526,1261056276323049479),(1527,12617996332616766644249),(1531,1612349146651205670),(1535,17114316895),(1536,7859128216003466666008),(1537,11806492703664705478697),(1538,130306759041136),(1539,508955140767072297),(1541,1387155418031472665),(1543,1053962173263904832),(1544,1067479020399394868),(1546,90673421170501635002310673),(1547,10920657160113913798661),(1549,1802349),(1550,13577744960948678787120),(1551,1612345298226036774),(1552,732918538042475528242575253542),(1553,12101960377063193518148),(1554,13577880068937499902000),(1558,117110270763161),(1559,7896035226496586268824),(1561,13134568224772871004201),(1562,8744810659159844683820),(1563,2941237),(1564,6004068663643959567901621242634265),(1566,11610751004),(1568,68916594038302617490497561),(1569,111230583820546357902958640),(1571,1603406269162233892),(1572,124257633165475),(1573,4169360513162715308057),(1575,1387155418434150425),(1576,12544213862120780636180),(1577,11806492703664504037401),(1578,1531272257522393108),(1579,10883876259756947587076),(1580,12544182333624451440660),(1581,130306758541356),(1583,841831266753556112111304933396),(1584,1540282755446382614),(1585,508955140766900256),(1586,84628054292737532555853841),(1587,12147064860),(1588,1603340847750127651),(1589,864785694038827049),(1590,84628054184644544429195281),(1591,12544673261168609632338),(1592,99517077127208),(1593,15168397527),(1598,1148524020201087126),(1599,116561655046169),(1600,13577600845760602947692),(1601,11806492703663296028689),(1603,76770700660638330011238416),(1604,11437445230550361497641),(1605,7896030721796641939608),(1606,11806492730053186011177),(1608,1603340848153272388),(1609,1333126515751460900),(1610,15052993565896005427204),(1612,1603340297994346537),(1613,1144013822027309205),(1617,13209017231312444710982),(1618,140203504681135),(1619,1022435876964696212),(1620,10478746006902391676948),(1623,4169428086949006385193),(1624,101166412513425),(1626,1026937276964839561),(1627,824258248752439446),(1628,1387141124380139545),(1629,84628054184646193965113349),(1630,34155364520423806061699117),(1631,8412706208291128754376),(1633,33249260383967548939845673),(1634,70372301357076),(1636,7221072671868525058050584337481737),(1637,279805582444985181619504750612),(1638,128654404575399),(1639,212947450041573385342862540804),(1640,17114194087),(1641,15772459228),(1643,990910129816936596),(1645,16040943836),(1647,15772459181),(1648,125908310098083),(1649,15369650339),(1650,11806492730053185986607),(1656,267425577478563626761878913092),(1657,32644797613773472068378665),(1658,11437373174605591011353),(1661,12654880814114687041556),(1663,111225898279995991529103405),(1664,13134568225872584024105),(1665,959382182840967301),(1666,986407079945846932),(1668,3726571098101277630489),(1669,7261870228035007897929715076751401),(1670,990910679707459780),(1672,12617996333166656921670),(1674,4381530368342877992108847482986632),(1675,102762421305909871135760404),(1676,1031440876323496068),(1677,10330573032681254363156),(1678,1148518521636069513),(1679,117110337872025),(1681,10256632915856673923093),(1683,869295894494847109),(1684,10920927384338698674214),(1685,65289410742128095838478472),(1686,13135468948546837192740),(1688,101167352037399),(1689,50476453453101349036695572),(1691,2616710645964741594417441083564102),(1692,13909331476968385454153),(1693,972894630655008921),(1695,10920981420936486068232),(1697,1612345296145506342),(1698,990910679573217349),(1699,93094372114949501012377620),(1700,1387137825644011555),(1701,1697917539570991142),(1702,4058747614812181176358),(1703,1148519072331456665),(1704,2924632),(1705,486445391383560228),(1706,108210298332287599078989865),(1707,13134568224770857803817),(1708,12544240881519320178708),(1710,1783469987760504848),(1712,7896071249241727221809),(1713,463926292795432998),(1714,111229993524735999197446192),(1716,1603402420401750084),(1717,905324691983769733),(1719,8449545644995675234437),(1721,828757450534559877),(1722,102770058438102021453553669),(1723,1148519072331587753),(1724,7084378482304959717542),(1725,139648782508177),(1728,576490992430325801),(1729,7121204404911619604625),(1730,140203705983159),(1731,101167352037535),(1732,13208332683068834390054),(1733,8449568162993812086937),(1735,7121253922514536276020),(1736,842274297670394025),(1737,7121271967703196901509),(1740,114912388489360),(1741,139653681987788),(1742,4381530368342878032642343640907921),(1744,26296534919090384933167124),(1745,8449581680390569533588),(1746,534854781291855219797137703048),(1747,101167217713285),(1748,15839486165),(1750,31133566412661804620914708),(1751,486444290999230500),(1752,17114579007),(1753,1148548759414038623),(1756,3984960646214125461545),(1757,119988322805682997972582406),(1758,628941851350168901199636775075),(1760,963858841145106578),(1761,107606942218116409842016276),(1763,55617339989819574940057736),(1765,100617462030484),(1767,810740296265924657),(1768,1071980970491044006),(1769,1053962173263577112),(1770,463926292661215268),(1771,1765455589251022864),(1772,1396170314471628838),(1773,15385071002865149321257),(1774,1031445275377049801),(1775,169328482099236),(1777,4169428086948872208429),(1778,828759099802173449),(1779,3984960646211776692265),(1780,4722758331774575812633),(1781,11437229051169768382483),(1784,486444290798067748),(1786,1387137825308483604),(1787,828762947891437715),(1788,100617461899412),(1789,1950091077801582633),(1790,103366958029716727928602697),(1791,123615100264523036400721926),(1794,111225898279995987971940361),(1795,1387155418434150429),(1796,11806492703664504234032),(1797,11806425149670093676589),(1798,128657693253660),(1799,1067470766142570540),(1800,8449599696438547783828),(1801,130307497541829),(1803,941353488532947089),(1804,990910679573217413),(1805,8744788136213570273428),(1806,15772459204),(1807,1062975420973621459),(1809,116559843065884),(1810,116553870049308),(1811,17047461916),(1814,92363339210797),(1815,1031444725688344777),(1819,6641530511650326749316),(1821,1697912589419700260),(1823,15369674957),(1827,1053968221517553861),(1829,1053962173935091798),(1832,9408825884121054503059),(1833,11437445232199628939305),(1834,120410818641989),(1835,1603411766250586180),(1836,1148520721598955670),(1841,576507485104783385),(1845,954875284611965065),(1846,905319193217540233),(1848,105557411708956),(1849,1031444175731179717),(1850,828762948092846216),(1851,1148518521636069520),(1853,125909249589421),(1855,9408668240539964194969),(1856,1148518521636176025),(1859,1053967671761666148),(1861,8412580083309285474341),(1862,11806492730053185953839),(1865,140203706245335),(1866,1062975421309165701),(1867,90673605782061409068417053),(1870,544757998821190964135203061897),(1871,6653284008937552151285808593305604),(1873,7895936133009253769302),(1874,64079746890597291390959700),(1876,31133086774797889498849316),(1877,1540348726211158023),(1878,576509134372053011),(1879,124255955345451),(1881,729669461565677620),(1882,1026922973514604573),(1883,1540314091997552725),(1884,11806492703663564595232),(1885,1540282755513507847),(1886,7379400247656378327068),(1889,4722789869618968829974),(1891,6789226074075802443912),(1892,13135225789351465885749),(1893,500916914047733671641985367563558531039238),(1894,12617969311017995509779),(1896,7969961814929762885780),(1897,12549783596),(1899,1071986469458714794),(1901,846815067318801235305653002262),(1904,7859177755599434850368),(1905,7969817698090406273160),(1906,1387164214124453908),(1907,13134545706773861965860),(1908,8412616112100734443564),(1909,13134536697925339521029),(1911,13909421528067594362921),(1912,96720743867021507426590748),(1913,1387155418165714973),(1914,6004246896784072951436411433779209),(1915,13208364209366676987945),(1916,102266795630643),(1917,8191327264457341788313),(1919,117110136447129),(1920,120411020501140),(1921,101167217713299),(1924,11364059075721468084249),(1926,12147179564),(1927,1531274456680013844),(1928,13134568225872583958569),(1929,855786744947318931),(1930,13909241396178671157270),(1931,12618036868861838139465),(1932,206716776652873),(1935,102762421305909871135793181),(1939,12618253038345417039942),(1941,4722762835375142707225),(1942,11806492730053185740817),(1943,1333157856262234119),(1945,12544231877068844466196),(1947,99517144965253),(1948,10920981453922304860198),(1949,8818408463377465000094),(1951,77077212219597481227763870),(1953,95117956825112),(1954,11400551742402673942569),(1955,8449599696438547390597),(1957,959366237305086064),(1961,114912656949385),(1962,1612350796187099206),(1963,66496823744058005491163273),(1964,1387164214527172649),(1965,169334790348853),(1966,56826565858344053000806811550511120400),(1968,968378385771700377),(1969,102763417430089850511859732),(1970,4722821393166153195540),(1972,12147621932),(1973,1387155418031357981),(1974,7416487432919978786868),(1975,206716776669257),(1976,70373106761776),(1977,1387155418031431685),(1978,7261830580099658325438696501084194),(1981,1148539963321016431),(1984,25233645641),(1985,77077839602563417458041015),(1988,12544200351321898524692),(1989,508955140766769169),(1990,1004420378876240035),(1991,130307430506668),(1992,25233530905),(1995,1387164214527172653),(1996,500916914047733688264789174241004521455622),(1999,70730499213542323184255139),(2003,1053961074356355220),(2004,8634067138275356352716),(2007,576522879072837664),(2008,4722875425364686118937),(2010,17047134272),(2012,17047134252),(2013,68614657812426118185689251)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2455115 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6460c881930de9 0xe9c46687eb0a79 0x307c1288cb08a7b 0x1a2c1248497089a) (w 0x295c37b8acd0bea 0x1fbc3f887f713da 0x1fae2eb80a50c86 0x1434402c6bd1ee1)) (q (w 0xe9c1d7839f1272 0x1fac3504809932a 0xec448389291cee 0x14f443383711ee2) (w 0x24e428686bd132e 0x26544c883a7119a 0x14f61cf8809115a 0x1da43f18c431805))) (q (q (w 0x24e435e867f132e 0x190c29e8303073e 0x26544c883a7119a 0x14f41cc89208a7b) (w 0x20262b186ae8a7b 0x20762de84a90005 0x1ccc52b8cc90511 0x892416c7fb0fe2)) (q (w 0x1f3a417c1490ac6 0x2c3c3f28f0304ce 0x300a418c04106e2 0x20ee1d88e5313d6) (w 0x1a0c41ec6390aed 0x31cc2f482249097 0x52427b45e98886 0x136410a8ee30b62)))) (q (q (q (w 0x219c1b2884700d2 0x1a742f4898d0a96 0x14fc29e805f0082 0xe641038f3a90cb) (w 0xe7c2de86b70d66 0x86a435c1490b26 0x57435b808d03ba 0xe640a4859310d6)) (q (w 0x21942498225073e 0x265c29f853d00be 0x652432c27b0d4e 0x1a0c32d89970926) (w 0x17c43287f70dee 0xe9c46683030a7a 0x65629e883d132a 0x1af441ec39f1271))) (q (q (w 0x14346f44865932a 0x17a44c6839f1272 0x20c4433888b074e 0x15dc0208607095e) (w 0x14f44328195115a 0x9c47524195932e 0x17a62588b071da2 0x894418c6511011)) (q (w 0x164443586b307c2 0x219629e855d132e 0x157443283650bd1 0x206411382b08bd3) (w 0x2196325861b104e 0x196c1d780930d05 0x8942c986b30d6e 0x20bc35786390ca2))))) (q (q (q (q (w 0xe7c49c850d0d7a 0x265429e83a710ca 0x6542f48445132e 0x154c625883c8127) (w 0x6544b5809310ce 0x26541d388cd1116 0x65610780a28127 0x1aca049c3a90125)) (q (w 0x1dac2c886f7184a 0x7dc2a583ed131a 0x265c35e88cd1896 0xe7c2868939132a) (w 0x20ec48345e9874e 0x219c1b88365115a 0xe6444589210bd2 0x24c1d388cd0752))) (q (q (w 0x26541cf89390d7a 0x1abc593882e907b 0x20f431c853d10cb 0x1acc1eb8400907b) (w 0x1944112847f0d6e 0x1f3c2f28ab70c96 0x241c4cb89730962 0xe9c46688ad1076)) (q (w 0xe7c49c86bd0126 0x14f41cc8921132a 0xba40b58bcc9077 0xad4147809b0142) (w 0x10d470e42df85be 0x28bc5f282df0916 0x372c25887cf04ca 0x14ea16fcf030732)))) (q (q (q (w 0x342a3898d0b22 0x48c29f8a2f12d6 0xd1c1a486a704a2 0x1da44cb89e91436) (w 0x382419683b10eca 0x248441d82df120e 0x1434049853d0732 0xe7c49c86bd074e)) (q (w 0x2192049c83d132a 0xea444585e90c72 0x24e04988670a7a 0x18e4329860b1199) (w 0x388a16fc6bd0d5e 0x233441a894d0372 0x1fec5058acf048e 0x24844ca86bd0d42))) (q (q (w 0x388a174c09311d6 0x233417486bd1e5a 0x282c56789d5048e 0x23ac35e86a10ff6) (w 0xba64ca89210126 0x1d1a16fc5c305bd 0x14f64db82330766 0x178436289630d69)) (q (w 0x20d44a683af0766 0x1b545b0837e8bd3 0xf941f382fd0356 0x3cb42f441ab8046) (w 0xb7c07382d70356 0x265c01182e91322 0x275450586f7159e 0x1fec3fb875913da)))))) (q (q (q (q (q (w 0x1af43508cc50fde 0xc9c41a894d132a 0xb7e04988eb1242 0x16fa174c3b10041) (w 0x1b222f4c6b714ca 0xb3411086ed0046 0xf9c56789f31006 0x2754505838107ca)) (q (w 0xc9c3f787fb0eb2 0x173c1888a768c17 0x1d1e35e85b50dda 0xc1c182815b07d9) (w 0x32e4712815b8d7a 0x1fec4ea8a0b13e6 0x23ac41a894d1382 0x265241dc9950126))) (q (q (w 0x2534010483d9382 0x2d5a432c6bd106a 0x2194483826d06d6 0x1fec4ea83e505e6) (w 0x20f64ca86bd107a 0x241a432cb3f0ff5 0x20f41d783b11772 0x24c475883b10ce)) (q (w 0x173c39e8e249077 0x24c4758835129a 0x20f47968e24907b 0xed41938a0105f2) (w 0x282c18689d507ca 0x265435e86a10ff6 0x24c475883b115a 0xb7e49082df132e)))) (q (q (q (w 0x276c2ff84970d15 0x13ac65f44978dee 0x3c0a41dc9a1084a 0x9419f483d86e2) (w 0x3740514025804e 0x9e09c81030416 0xe9c46c831f1369 0x24b4489839f128a)) (q (w 0x1b473a40dd8732 0x374258879319c2 0x37641e83711dfe 0x100a18fcd1f132d) (w 0x21ae2fa80fb01d2 0x3c62443c2350de9 0x3ed477f8997163e 0x160c2c28484911f))) (q (q (w 0x8c07484fd0da2 0x17fc64886930bb6 0x104c2fa8dc30bb7 0x190c4da48a98a9a) (w 0xea446c88971152 0x1fc44e78a57074e 0x26bc4b2884d111e 0x223e77f899701ba)) (q (w 0x18fe323863f110d 0x139427d80fb1f72 0x2a2c27e850509c6 0x3bfc4cb8965109a) (w 0x225c6a880dd135e 0xe7c59048878752 0x23163f8869f1163 0x176c41048c994ae))))) (q (q (q (q (w 0x259442688c90bea 0x3744d78eff132e 0x297a199c333110e 0x159c4bb45db9af6) (w 0x176a464c88f110f 0x1bd22edcb8f0282 0x3e2427f821d09ca 0x259442680df1936)) (q (w 0x244c1d78a3291a3 0xe9c46c8e0b0582 0x85c4a28399125a 0xdc40c681ed1af6) (w 0x1fec4ea806d136a 0x223c4bb88c90d3e 0x268407687b88583 0x3c3c27f821d0bb2))) (q (q (w 0xb0406f8c9b11a2 0x213434f87ef13da 0x26bc20d841912ca 0x26d477f899701ba) (w 0x223c4bb8333081a 0x1a2c264847681bb 0x25141d388d9060e 0x1bdc06e8a8b073e)) (q (w 0x26d4458869f0fee 0x1b4199840d1192 0x231206ec88f12ee 0x29da06ec0dd139e) (w 0x279470440ed83da 0xc1c2ed89130d42 0x24b41d388d9136a 0x26841cf8399128a)))) (q (q (q (w 0x37477f89970a86 0xdc4447897700da 0x19d433240dd9162 0x11640ea82db0c4e) (w 0x36243088b33158a 0x295c37d8f17170e 0x1fc43fc87a913da 0x10f42eb84130fde)) (q (w 0xcce4e089b48583 0xec459b87691436 0x244c06e8b1f10e6 0xea444b8399125a) (w 0x13ac4d04627928a 0x189e1cf86268ccb 0x7dc53b82f30521 0x9941b183a9112e))) (q (q (w 0x265c08e810b1326 0x3ed406e887300f6 0x3763138dcb0c4e 0x2acc28f847b086d) (w 0xa46002800f0216 0x40206ec8b101b9 0x247c381843d1d9a 0x21344d084450a8e)) (q (w 0x25dc06e88f712ca 0x9141198a09165a 0x2b3c1d783b310e6 0x275450583e502b6) (w 0x29dc3f787fb0f52 0x259442689c50d42 0x37447b86bd09f2 0x87c386415b860e))))))) (q (q (q (q (q (q (w 0x25dc2f086c50446 0xa2c50483b31342 0x3cb407388730356 0x8c44b8cb905ae) (w 0x236445a8acf0756 0x213419389c502b6 0x1fbc4f6875912ca 0x1a843fd8a0b13aa)) (q (w 0x56e06e88f70d7a 0x151c21e80491689 0x136c4d0818d0a42 0x21cc50489770516) (w 0x37c1ce889701de 0x6ae21280dd11ee 0x1b2c3b081c5077d 0x1a54194832b048a))) (q (q (w 0x25944268339067e 0x72c0f6883f0356 0xc1c4db8a77075e 0x56c496839b11b2) (w 0x27b44ea8a0b0df6 0x1a843f787fb0ff2 0x37447b89b50d7a 0xc546bc415b868a)) (q (w 0x157c1698d8705ca 0x3dc53741ab84da 0x88e1d78bae838b 0x305a169c0511a7d) (w 0x3ccc77542438486 0x1a121dfc0fb0836 0x47424346278cce 0x29e43c446758216)))) (q (q (q (w 0x1d861d488f48d97 0x1ee6151829d0cd1 0x20fe03685650319 0x223e1cc839f1229) (w 0x14a2458c5651371 0x2f2a462c4e9025e 0x109450348c98ace 0x2ea45a648d189b6)) (q (w 0x316a473c3250a96 0x1b52477cac713ee 0x81c0d149038d92 0x21c426d88d10b7a) (w 0x316c67a859316ca 0x10941cd86af1256 0x1a92485c8d70756 0x242c4ca891d8a86))) (q (q (w 0x1fc43a189e9136a 0x774051490b9386 0x1a9429f808d0b7a 0x26b2492c9b50b22) (w 0x103430886030bae 0x14dc21d84df0a06 0x18cc438855d0a76 0x316c03d80fd07c2)) (q (w 0x5244ca8789126e 0x160421285450ac6 0xbc44068123124a 0x143c35983af0cb6) (w 0x27b44f489b50b22 0x1fc43a587a50e86 0x140e485899f1386 0x2daa485c54d1329))))) (q (q (q (q (w 0x1fc3d982510246 0xe4c133807e924b 0x24a635b89b480ff 0x2952498ca4d1879) (w 0x1abc4f988ef01be 0x136c1cd84251256 0xf7c79f8928926b 0x3bcc61e493d936a)) (q (w 0x24c44388935132a 0x21c2281c50311ae 0x67449e493189b6 0x24dc1d6859309da) (w 0xd1471f842519a6 0x140c15c833507be 0x26449e419d936a 0x16fc2de85670982))) (q (q (w 0x1abc47786510b26 0x21c444a820d0a8a 0x6744ca807b1de6 0x282c1be8345136a) (w 0x16f429f86a50ff6 0xf7c1be83ad041a 0x164c28182b9066a 0x143a0cec149136a)) (q (w 0x2344cf88ef9472 0x1fc4352853f0a86 0xe7444a8ef31386 0x1ec438819d1256) (w 0x6760a489b50b26 0x24d64da85931251 0x24d41e8819d1221 0x13042dc419d936a)))) (q (q (q (w 0x1ada458c4db1162 0x26541c5cb650716 0x6764da8593033a 0x2bd42df84291b31) (w 0x164c2c781c1037e 0x159c26041bf8292 0x8342df81c18b7a 0x6fc4ca807b10e2)) (q (w 0x6fe0a485930912 0x22dc48f8c730889 0x1acc2008041013e 0x14fc2df89cb09b2) (w 0x26c046820f126a 0x24ac1d68327037e 0x2a0435788d7033a 0xf7c19a85930292))) (q (q (w 0x3d14488419d936a 0xcd446b89d11bea 0x2c9c49b41bf875e 0x6744c386af0ac6) (w 0x9440df8824833b 0x1d2436d82470506 0x235c71689ad1dca 0x11cc4ba41bf916e)) (q (w 0xdc5368f81081a 0x26b42878827133e 0x24ac60d80188b1f 0x6fc0d48545073a) (w 0x2dbc29f80490b1e 0x258445b8e2d0d4a 0x276c36d8247136a 0x3b944e187f10e92)))))) (q (q (q (q (q (w 0x660ce89ad11ae 0x21c469d8bb70d5d 0x6fe2a1854b132a 0x1acc0ee866d0145) (w 0x163e2c885bd011a 0x28ec4388b4d1221 0x83e1d7820f041a 0x2654412c543168d)) (q (w 0x21c4091806d1546 0x13044888da1128e 0x25261d783271476 0x252426c8f8112e9) (w 0x163c4cf820f0b62 0xc9c2a2848b136a 0x252629f8b46841f 0x143c4cf81bf0d49))) (q (q (w 0x24ac1938949041e 0x91c4da8545073a 0x1d244ed874313d2 0x235c77289c30fe2) (w 0x6600c819d135a 0x18e42a1857d1329 0x209c4cf8acd0d4a 0x16c20dfc9ad0a1e)) (q (w 0x854212820f89b2 0x151c438899512ea 0xae488802b0a86 0x196c1f0843b1695) (w 0x267c2c886b30a76 0x25240918b470056 0x28e44888325128e 0xeb40df83af13a2)))) (q (q (q (w 0x276c3f88019112a 0x1d0c3a489c313da 0xcd446b82471dca 0x6744d689b507be) (w 0x6fe13680968033 0x252e10a84d90005 0x16444a58a3b0a1d 0x21c44cf897512ab)) (q (w 0x265403d85430a9a 0x1fc4352853f0afa 0x24ac48889f31386 0xae4602839b0a06) (w 0x664da84910032 0x140e2b18149126d 0x135c43882150b61 0x164c4cf89370a96))) (q (q (w 0x256e29f808d0b22 0xeb451c82ad0719 0x16742438c05034a 0x25d450385c50afa) (w 0x152c2a3899510e2 0x28c4cf89370a86 0x14fc2ca85910b26 0x25d2156c50312b6)) (q (w 0x12ac269857d1216 0x3a4c17880a2890f 0x21c44cf82070a1e 0x16764da807b0a86) (w 0x70c0ec839b0345 0x3c045b2865917aa 0x24dc2ce89951b52 0xab42de85b9090e))))) (q (q (q (q (w 0x26d41ef853f12b6 0xbc453241c38a06 0x1adc0ecca3b1472 0xe6c46b42ad8d66) (w 0x27ec4f98ee51256 0x26b419a80190386 0xc9c4a44019833a 0xe7446b892b048e)) (q (w 0x70e0ce89ad0756 0x3f407789311329 0x70e00c81c3112a 0x28e4192802b168d) (w 0x361435a8911075e 0x91c1d689370c5a 0x267c62d8c05150a 0x3c0466b857d0a42))) (q (q (w 0x3bc4ca8871084a 0xf7c19a889501fa 0x37c0ce89ad136a 0x1482015c1c30032) (w 0x121e4d6857d176e 0x16f42c88825133d 0x265403d8871041a 0x3e5c3a489db090e)) (q (w 0x235c4958247064e 0xac1d58545073a 0x26d400c80df0386 0x28a00cc19d135a) (w 0x854051402b89b2 0x316c1e88934833b 0x121e15c83ac8387 0x1acc04681d90b79)))) (q (q (q (w 0x10220ecc55d0a1e 0xdc335459d89de 0x1cd603687351b16 0x242e10a82070145) (w 0x24c62aa84eb0f95 0x47a49ac53f1b5d 0x3312032c06500da 0xda40a7411f81be)) (q (w 0x6340c28a0719ae 0x14846cc80990182 0x25261cf88f4926f 0xa3c0b8806709a9) (w 0x3f4531417186d6 0x256e02c887c89ab 0x10f458e87ef0d3d 0x2bdc051495f8a8e))) (q (q (w 0xd724b1c13d06a6 0xdac0b88a5907e2 0x5c4134896282e3 0x1b42b3818a82e3) (w 0x17e40c985a692c7 0x75434686610706 0x2c746fe870d0c2e 0x10f43ac87a913da)) (q (w 0xd641f882988b4f 0x5c60b8836b02ee 0x5de08381150f79 0x2d22330c4db0319) (w 0x3b2447b4969864e 0x25e613480a292df 0x6324bec2150305 0x25ac08a8713033a)))))))) (q (q (q (q (q (q (q (w 0x24620cec53f0a86 0x14fc0ce896d0b22 0x246a0cec06106d6 0x43455388851c0e) (w 0xdac14a410d86d6 0x35cc5f188c69233 0x19824bfc97512e2 0x25fc21980350176)) (q (w 0x295c3fd8a0b022a 0x1af4472869f0fe2 0x6746e58e7712ea 0x9a41328763022a) (w 0x5c4499836b1232 0x2ee4bb8d1d12ee 0x43409e8d730145 0x1fec505897706d6))) (q (q (w 0x5c449986bd0d42 0x4364ba80bb12d6 0x3e620cec1131b95 0xfb40e585451836) (w 0xc1c39789b7110a 0x1fec4ea882b02a2 0x1af435087f70dee 0x3b1c086466192d6)) (q (w 0x23944bb8d1d06d6 0x1984463410d833a 0x25d40ce88e5021a 0x2ee05d81711266) (w 0x347405d8e750ec5 0x221205dc36b12ee 0x43606f80fd15d2 0x246c08689c512e9)))) (q (q (q (w 0x23941b589770592 0x4360b88933107a 0x25ac08384db0311 0x2ec09c836b021a) (w 0x19c73b89768177 0x1af400c40bb8176 0x27cc4ad8926821b 0x60a330c0df0206)) (q (w 0xdac1ac83af15c6 0x35d436047638272 0xcfc19c854d0652 0x17bc40f89171242) (w 0x37c083866113e6 0x275450589cf0ec6 0x43435087fb0fe2 0x32c1b5827b0592))) (q (q (w 0x1b02330c2b900ce 0xce46ba8f650652 0x265c44b87639ed6 0x40c29f8a0b139e) (w 0x1fec3f880df020e 0x35ec35081830316 0x198458f884d12ca 0x32c1b5827b0572)) (q (w 0x26d2330c0670272 0x40c4cb88970e5e 0x21346bd8183020e 0x1c0a40fcb1f11b2) (w 0xf9c1f2844f05ee 0x185448b88bf10fa 0x27b44ea8a0b0fbe 0x1a5419483270a26))))) (q (q (q (q (w 0x1a8466287ef0ff6 0x37c0838103021a 0xd64128897d075e 0x198440f82c91bee) (w 0x4e405d836b00ce 0x26dc1d7878085ef 0x56c4cb854d0032 0x2ec1b58f97135e)) (q (w 0x282c4ea87ef0f52 0x39dc58f86a10ff6 0xf3c051415b85ee 0x56c49683cf954a) (w 0xbdc73b813906d6 0x225c2a6876282b7 0x37c0838103132e 0x25944268b1f0196))) (q (q (w 0x36242ef86c08207 0xb2c1ee45138e1a 0x87c1aa820103c6 0x28dc4d0851304a2) (w 0x3f407c89970516 0x5c41b5834504f6 0x259442681390196 0x13cc13480268517)) (q (w 0x402013c36b160e 0x144c10f86c10582 0x225c01389a10a8e 0x27cc567828b0046) (w 0x56c08183cf125a 0x1fc44f68a0b139e 0x259435087ef0ff6 0xbdc73b8b1f109a)))) (q (q (q (w 0x54413d80cb0272 0x3312013c0bb06d6 0x4343504103821a 0x28c7638d6082b7) (w 0x6340f6821514ee 0x136c00c817106d6 0x196c6c2428b9a3a 0x27b43f7815a85ef)) (q (w 0x1c1412882f70c26 0xdac34a83271246 0x1c4c086828a82b7 0x263468e836b09b6) (w 0x56c08180df01fa 0x56e2ae840a8207 0x24ec081c00d0206 0x67447689a102e2))) (q (q (w 0x35ac0638d6e8517 0xe74446828b05ef 0x2ee458d80370f7a 0xdac1e884cf1cee) (w 0x40c44643cf9342 0x24ec0bb843300ba 0x111448f89a102e2 0x26da081c19d11da)) (q (w 0x1af429e8b430396 0x20e418d8019119e 0x275414c80a512a2 0x1a944f08b470ff6) (w 0x5c0b8893b06d6 0xf3c491832700c2 0x14fc4c6819d11da 0x3a8c02e818d081a)))))) (q (q (q (q (q (w 0x40c145888d15ce 0x111448f836b0136 0xdac5c8405d80c2 0x268402e8e768207) (w 0x20f401388ec80bb 0x5c449d805d0f7a 0xdac1858445123e 0x159c554405d9342)) (q (w 0x5de036866b006e 0x159c239405d80ba 0xdac5c9806d006e 0x39dc033866a833b) (w 0x844476428b9342 0x2632108c0df0226 0x14fc26d869f1a72 0x1af41088215031a))) (q (q (w 0xdac73a42118c86 0xf3e4d08e7700ce 0x9c0c1810511d9 0x8443de82150272) (w 0x25b40b8893b06d6 0x266c467899f00ce 0x1741e789a11cee 0xc6c14c40278516)) (q (w 0x67473b8067004e 0x378a013c9a106d6 0x3c0c208419d864e 0x29da108c24711da) (w 0x6e418881b903f2 0x20e41d388ed0d7a 0x266c0b8893b12a2 0xe6c136892300ba)))) (q (q (q (w 0x40a0dcc8cf133e 0x3b1c0dc888d1ae6 0x233c4d08d1d06d6 0xc5451d835c8207) (w 0x1014081828f17d2 0x9c4d0836b1a3a 0x20415b4103919e 0x10e2040c48b095e)) (q (w 0x20400284370626 0x37dc73b80670636 0xdac46781030592 0x206013805d1342) (w 0xdac10886bd1539 0x1744cd81711276 0x9c1368081081a 0x26841b58e7f133e))) (q (q (w 0x9e1b589a10616 0x17643c8eb30415 0x62a040cb29004d 0x6e60338103842a) (w 0x258c0f5800d17a1 0x9b40dc8a5f0146 0xdac2ae8b0704d2 0x9e04080270282)) (q (w 0x2061bf86910709 0x1a341c14211859a 0x10cc01a428b8d2a 0x10f478a8f18806b) (w 0x148c22288e5123e 0xbdc4bc8294856f 0x19ac73a80370fa6 0x148c1b582b700da))))) (q (q (q (q (w 0x4f409c8123004e 0x1f4c1328e16856f 0xdac2b28ad708ea 0x3a0447b42cd80ce) (w 0x27b46a185a68617 0x23d421e8b2f0fde 0x136c47288eb09c2 0x1741d789630a7e)) (q (w 0x237405282150372 0x4e42678e7706b2 0x944132826d0fa6 0x9c1b588f70616) (w 0x39dc47b405d902e 0xaf2189c0990617 0x1fbc3f889ed139e 0x37c475843d165e))) (q (q (w 0x60c29f84db11ca 0x28c10a81b905ee 0xa5412882690626 0x19ac291803706d6) (w 0x23d4013805d00c2 0x314430687b6857b 0x150c15b431398b2 0xaf447a80270d7a)) (q (w 0x243268084856f 0x387c2c58561042a 0x3d1c0c6803509da 0x23ac26d811515ba) (w 0xdac02e8061056e 0x63410a830a806b 0x35da02ec4db06d6 0x61a042c8f706d6)))) (q (q (q (w 0x214051813d040e 0x136c1b5805d00ce 0x216033830a80bb 0xdac0dc8a5f0315) (w 0x239215bc08509b6 0x1f8c50d8f6f0fca 0x23d432d86bd19fe 0x23c40138393012e)) (q (w 0x371c45d8265006a 0x41c3e982b7027a 0x2141b5805d022a 0x1af43f58b2e857b) (w 0xbcc47288f50a8e 0x13e44788297059a 0x4f46e388bb04ca 0x45408387d3056e))) (q (q (w 0xc2c042836b00ba 0x9c29182bd006e 0x136423b405d806a 0x103420988e50ace) (w 0x196c0df408580ce 0x17d467f85d50bae 0x1fc43fb8a570dee 0x190c2a186bd0d3e)) (q (w 0x174475830b010a 0x22ec013803511e2 0x35cc3e9408591ea 0xdac04c8dc70272) (w 0x1af447a41bf80ce 0x273c3f88f6f052f 0x6fc0c180df1a2e 0xdac29f856711ca))))))) (q (q (q (q (q (q (w 0x9c47584e111e2 0x854033803500ba 0x6e201ac30b010a 0xc2c0428035037e) (w 0x257c05d403586d6 0x17601380190d7a 0x26ba042c76d07cd 0x265c2108413171a)) (q (w 0x14fc06f81130a16 0x1a6c4bb82050686 0x4f404c8a5f09be 0x26d20dfc3651a9e) (w 0x1fec3998287061a 0x119c00142b78d4a 0xadc2a189a117a2 0x62c08b8049132e))) (q (q (w 0x22e40df8567030e 0x297c1ac825103d6 0x353c09e80991b0e 0x150c15b41bf86ca) (w 0x14dc0c589a10092 0x177418942b78ace 0x1c3421e84e11a22 0x37c3d489ed139e)) (q (w 0x60c3f787f11342 0x1c42a68b230aba 0x1c15b8977040a 0x71c04c80a104ee) (w 0x77445c8965027a 0xd0a038c25103d6 0x4f4038886f1936 0x32dc1b28d4f037e)))) (q (q (q (w 0xd9409e8359027a 0x1c61b28d4f063e 0x5bc1ad8d3310dd 0x369c1a1879301be) (w 0x15744d083651e06 0x37c1a1413d910e 0x273c1b28a4f0307 0x71e1cc83dc837f)) (q (w 0x26847b08b0705da 0x104c35287f1037e 0x7761b283df0a9a 0x2c1c2ed82ed1cd9) (w 0x40a0f5c3651ec2 0xd4c17680a31cda 0x62c21d8f268207 0x28c73682150972))) (q (q (w 0x9de60389b4840b 0xade21d8d31170d 0x11ca13bc3af04ed 0xd5c137879300c6) (w 0x48c09c8b870876 0x9dc1ac854306ca 0x1ea40df840d040a 0x150c35287ef0fe2)) (q (w 0x7744bb81eb1342 0x1c445c813d06ca 0xb5c32e8c8680c7 0x1af43418f2d05f2) (w 0x24b446c89b505fe 0x18241cc83a70c72 0x160c20689d50dee 0x10843fd87f7093a))))) (q (q (q (q (w 0xd0c06f86a514ce 0x36f209ec4e10a86 0x9c40b68be50712 0x6fe2f283650686) (w 0x26847b08c49038d 0x179444b81bf027a 0x3c0c1a18793021e 0xf7c03189af0962)) (q (w 0xc7c45c807106ca 0x5242df406386ca 0x192c008410f8b26 0xbfc7b4413d8ca2) (w 0x34ac02d41bf861a 0x3e7a02dc5650856 0x338a0e3c3931032 0x38dc28d41dd89d6))) (q (q (w 0x8641fd41eb9c32 0x9bc22e83fa84df 0x13ac6e0835884df 0x15842de427789de) (w 0x13da15ec20d09b6 0x89c40c8531084a 0x1acc158800f0b12 0x124441383e10c36)) (q (w 0x109465f42278d5a 0xb362c68ae08563 0xbb62c684ed197d 0x89c0a485631195) (w 0x192c61a430b8d5e 0xc7e12b8b6a862b 0x1a921a9c59f15c9 0x1884467835d8a96)))) (q (q (q (w 0x270c3f88f91118e 0x22ec43b88bf1972 0xacc44188d886ff 0x35442a837f079a) (w 0x1e1c427810701a6 0xd4c28d8ab31c32 0x40a06ac4250b12 0x231c5968b0700e2)) (q (w 0x150c2a688cf004e 0x11e41b288c10a7e 0x3c0c73a8786820f 0x236473b8f3700ce) (w 0x1fa21bfc47906ca 0x6fc23f86bd183a 0x179431c831512ce 0x3ba420986f7139a))) (q (q (w 0x10842c087f7081a 0x15342708a670d4a 0x1e1c1a180df118e 0x56a0dfcda71e06) (w 0x233c0a0886f001a 0x369c7818787037e 0xdfc44c847906ca 0x6fe45d88c111b2)) (q (w 0x233c0838bff1d85 0xd941ac81231ec2 0x1af446b410788f2 0x230446c810706ff) (w 0x1e1c51588ca820f 0x16c408984f70ac6 0x242c26c818d021e 0x28ec5838df70ace)))))) (q (q (q (q (q (w 0x353c08383d71cda 0x11e41b284f911b2 0x40e2b38102870b 0x23646a78107070a) (w 0x22ec23c8365037e 0x6fe61688ba820f 0xd8c1ab83af0109 0x215463381f704ca)) (q (w 0x42c08e899306fe 0x16a45b243859b96 0x1a740d98fbb1592 0x152c21288cf09d6) (w 0x318c46b41b38a7e 0x4744c981b30713 0x7dc23883430732 0x226442a83a910ee))) (q (q (w 0xe220d9c8cd070a 0x226442a838983ee 0x23040df838518ce 0xe1645d8107119a) (w 0x233c27583410a35 0xe1429f854b084a 0x23340df81b310aa 0x6ce46088bb020e)) (q (w 0x1f2a0dfc55501a9 0x6fe0df800d0aaa 0x8a451183410c31 0x8a600780070bca) (w 0x2a0c2f686010a3d 0x1a74212857d0452 0x6fe0df81510453 0x6fe0df8c2d10a9)))) (q (q (q (w 0x1fc42be8a571cad 0x103461688551f22 0x2a0c47988d30a3e 0x6fc2c480d5102a) (w 0x2364463869d0baa 0x22ec08388cd0366 0x45c5a78a8281ab 0x13ac0dfc3630686)) (q (w 0xea41c48876870b 0x30b442a88991182 0x13ac4678547070a 0x22ec08388cd01aa) (w 0xc5206ac1b3118e 0x23642be86b70b26 0xbf446b4107875e 0x1c3c0fd85e10367))) (q (q (w 0xf9404086ab032e 0x1b04110860b07ce 0x27545058c53159e 0x3bc07980e30eb2) (w 0x1a8c58087ef0ff6 0x22fc19388c31026 0x233c6ee88c68443 0x41c110854b0aa6)) (q (w 0x109406a88c111a6 0x13ac08f851a820f 0xc9c29f854b119e 0x47e21280d5117e) (w 0x7ec35f86c70421 0x182c35583e707ca 0x2c0407180f31e56 0x282c3f78759064e))))) (q (q (q (q (w 0x1a8c3fd89d518a6 0x1adc2c98c5a83f7 0xecc46c87470afa 0x2b3c11b81fb075e) (w 0x38c4ea8a0b18a6 0x47c3518b010ff6 0x23044618813020e 0xdfc06a88bf064e)) (q (w 0x3d5c73b41079182 0xaf410681a7031a 0x10941b583ad0222 0x215446c88d109b6) (w 0x1b7a08fc0d5066a 0x1d3c28941a78766 0x2264083811e8423 0x3ac07f8210820f))) (q (q (w 0x1fec4f68a0b13e6 0x247c7c08b470fde 0x230c40988c7088a 0x148c06a88bf064e) (w 0x226423c80270a86 0x5dc4698107119a 0x11e4013852311a6 0x47e08388cd1132)) (q (w 0x1aa424284190945 0x175c36886990d56 0x273c52b8b9b01d6 0x1fec3f882371416) (w 0x204c3528b470fde 0xc9c2708a971186 0x11e4013854301aa 0x3b0c0e681fc8423)))) (q (q (q (w 0xbcc09186bd156a 0xa3c052820b11ae 0x1c6c1368e771a3a 0x3f42da82c110ee) (w 0x27843528b4701be 0x8444638ee90842 0x150c270811f0bde 0x1ec46c836b004e)) (q (w 0xc9c08388cd08f2 0x3544618813117e 0x2362083c8991182 0x736136811f8e0a) (w 0x94408f420b86d6 0xdac083820b1ac6 0x184a105c899004e 0x3b0c4f685a31ef6))) (q (q (w 0x1a8446687ef0a86 0x1e1c46b805b0d7a 0x2a9c58d82510246 0xb241e887051cee) (w 0x1b41b581071182 0xdc2eb820b118e 0x236444c80270a46 0x22641b58107039a)) (q (w 0x9b465884c480b7 0xdac08f41cd86d6 0x17208fc899020e 0x2a9c3c3812305ee) (w 0x35446082c91cee 0x234c0e6803706d6 0x9c291810700b6 0x226408f826504a2))))))))) (q (q (q (q (q (q (q (q (w 0xd3c26e405b91b2 0x11140a5891f03d2 0x29d45798e5909d6 0x179413282af0d3a) (w 0x1d04200405d801e 0x168c29584dd0246 0x1fbc21e82810f52 0x10cc351891f0c12)) (q (w 0x233c46388e3088a 0x13bc2758a750f0e 0x235c35e869b09be 0x233446c805d1182) (w 0x2264083805b08f2 0x8041948d48823f 0xd3c30982cb1006 0x1e1c00b8d850cb6))) (q (q (w 0x17442a83451186 0x27b434e85d5114a 0x1a843fd8a0b0fde 0x16c23c88cd102a) (w 0x35444c810711b2 0x7a646b88c10d7a 0x68473984bd1195 0x16002838d1e26)) (q (w 0xce40d0c0ef17c1 0x8062a585290d2e 0x233c10082eb1b65 0xacc72c8123028a) (w 0x282c0f48005199a 0x1a843f787fb0f52 0x215406a811f114a 0x230446b86bd07a2)))) (q (q (q (w 0x11e446688d900ba 0x1644c810700b6 0x231a02ec2db04b9 0x233c27585530172) (w 0x11e446688550a96 0x17430a411f80b6 0xebc378405d8c22 0x1e1c572835f10ee)) (q (w 0x27b470c81df0baa 0x1fec34e884f1456 0x235c35e89c10fde 0x230406a88c31026) (w 0x231c29f800511a6 0x11e446684eb0aa6 0x16c42a854b119e 0x7ac29b411f823e))) (q (q (w 0x109408f85a9033e 0x14fc2a588cf09d6 0x215408380d5066a 0x47e02d8479119a) (w 0x6cc55a81f717c1 0x1af40e1857c828b 0x2b433d419f963e 0x2ad4194824b1356)) (q (w 0xcfc0b081671a36 0x7dc7568f2b1602 0x282c461887701de 0x2b635187fb0dc2) (w 0x2b20b3c5551a19 0xd140cf8145073a 0x47c23c88cd020e 0x35400288d31182))))) (q (q (q (q (w 0x9b2002c05b10aa 0x16ca02dc25117ee 0x32340e580ab05b2 0x31ac5b78d290ee6) (w 0x282c3998f5911ae 0x204c35087fb13aa 0x1446080d5068a 0x1ba44018056815b)) (q (w 0x107c3b8877716f6 0x1a24117849f08aa 0xb6416e82830d06 0x5640fe4107804a) (w 0x174c39e8beb0e32 0x1ccc50581070b9e 0x32340e587f70dee 0x1fec4ea87730156))) (q (q (w 0x39c37e41079382 0x27142e78dbb02b2 0x72c50582f9159e 0x27543b980ab191a) (w 0x35400289c10ff6 0x47e40988c31182 0x2334467856119ad 0x21dc06f80eb1d9a)) (q (w 0x204c39e8beb1b76 0x282c3f787a91186 0x14ac46741458ff6 0x10434e8af109be) (w 0x233407e8f62833f 0x1b1437f8133033e 0x51438d81fd1d5a 0x234c22b84530c2e)))) (q (q (q (w 0x273c3f789ed0f52 0x230c05681070fe2 0x1bdc16e8689003a 0xb64141822f0fee) (w 0xd14409811f0b66 0x32343b980ab0396 0x1fec3998c6b13aa 0x35400288c11382)) (q (w 0x329c304410790aa 0x233406f85650852 0x1b1419580eb0672 0x41c46380570dca) (w 0x2b446988c310aa 0xa0c117801d1416 0x1a0c31c873305b2 0x204c08f85b305ba))) (q (q (w 0x1dcc05581cb068a 0x31ac3fd89d5191a 0x144e087f70dee 0x1e5a056c0d51182) (w 0x2b440180530d8a 0xb74141801d045e 0x204c08f85b305b2 0x282c63583451186)) (q (w 0x72c3fb86f70e66 0x27543b980ab191a 0x35446089c10ff6 0x151435740ad800a) (w 0x1a2c43b8639020f 0x1fdc37b80b303f2 0x27043fd89d50ee6 0x173c39e86d28167)))))) (q (q (q (q (q (w 0x282c46188130166 0xa1c16c87730396 0x31ac05689d5191a 0x23044e087fb0e66) (w 0x1afa059c0d5000a 0x8fc059811f9906 0xa1c144864105b2 0x1dcc64681cb015a)) (q (w 0x275463588c31026 0x27043fd87331416 0x235c06a88c1000a 0x792002c8c106fe) (w 0x147c28c80df0a7e 0x2ec41b38c7c815b 0x2ce26d89350296 0x16c41fb821704ed))) (q (q (w 0xc9c05684ef0166 0x18e42558395117e 0x15f4287859511a6 0x162c5698a851c7e) (w 0x2ce4668005078e 0x164c18a862d0cb1 0x145698a6b0afa 0x2ce46c88cd0166)) (q (w 0x1206ac3c711b1 0x2cc45d8133873e 0x5161ca88be8167 0x31f20cfc3950009) (w 0x143c4678c610246 0x1456985a30166 0xce43a187a911b2 0x22ec0cf88bf064e)))) (q (q (q (w 0xe94002419f8266 0x21dc07e819e8367 0x2cc09988bb0366 0x63206ac00501aa) (w 0x26c034820518de 0x2e3a099c4e10ace 0x26c4059419f9cda 0x1406a836910aa)) (q (w 0x282c62781448367 0x22ec1b488550ff6 0x2cc00280d506c2 0x35c50740058366) (w 0x258c5ef82948167 0xcc46f540d580da 0x6c011828481af 0x2dac16c825e828b))) (q (q (w 0xc940968b4d0a92 0x1d3445d41b393d2 0x16a404688b08387 0x13ac217857d062a) (w 0x13ac2128cbf1a1a 0x151c2a988cf10aa 0x1fea0efc44b0a7e 0x77c0f2c6a50be6)) (q (w 0x45c45d8005117a 0x11a0f4ccd701be 0xbb454288cb0c5a 0x70a0feccbf0d36) (w 0x1445e80df022e 0x14840fe857c8387 0x199a100c4db0386 0x8162fa8c910bae))))) (q (q (q (q (w 0x70c105c4db0a41 0x8020e1c8d70d7a 0x17bc22581e9088a 0x35a2100c8d70d7a) (w 0x1af435087f114ae 0x10340e1421191ae 0x70e10085d70422 0x175c0fe8509109d)) (q (w 0x103454285f50cb2 0x295c4eb80df0416 0x1a943fd87f11416 0xe7c35788bb0c72) (w 0x22f42f781c31182 0x7a422281df000a 0x94c34041c38896 0x146a0f4c6390c02))) (q (q (w 0xc5435741fd89b6 0x70e0e188d309da 0x37c08b81e51175 0x7f2100c005117a) (w 0x70e0ef82010386 0xba20fec9370b61 0x382445e42018d7a 0x2152105c37f000a)) (q (w 0xec46338b371dfe 0x226435e8005117a 0x22ea108c20b061a 0x230c409821105d2) (w 0x235c35e8005117a 0x258c0dc8b6c8423 0x6a41d683710d5e 0x3b0c09181c90e12)))) (q (q (q (w 0x168c2c888cf0a86 0xf9c0f685b10b7a 0x22f41d8837d1026 0xc3444c86bd000a) (w 0x11e403d820b11ae 0x6e61ef8211119a 0x19441478f53021d 0x18e445488d3062a)) (q (w 0x94463383710d5e 0x295c01083471176 0x1fbc3f889e9139e 0x159c0f686a3118e) (w 0x11e40dc83e70a7e 0xc3444c8211119a 0x230c40988d70d7a 0x22f41d8832d07be))) (q (q (w 0x236410582f3000a 0xe0410f82a48373 0x1a3c27280fb09f6 0xd1c27e8505059e) (w 0x27a43ac89cf14ae 0x3ba435287ef0fe2 0xcb4461881311a6 0x231c2a68005117a)) (q (w 0x3874735828e8423 0x394c128889906e2 0x2c8c3f789e9068e 0x844325830b075a) (w 0x22f41d8832d118e 0x188c43b82f3000a 0xdf446c83df08f2 0x274c4b14211919a))))))) (q (q (q (q (q (q (w 0x7b445d837113d2 0xf9c01088990fde 0x204c35e830d1382 0x22f41d8832d1186) (w 0x84446b820b000a 0x151446588cd08f2 0x16040a48563084a 0x1db410583df0372)) (q (w 0x11ec4dc41b986fe 0x12442c684ed0cb2 0xee436f420b8912 0x27543788f2d1d1a) (w 0x1fec76982119416 0x82c18a88d31382 0x1445e88c31026 0x22fc1ce887706fe))) (q (q (w 0x22fa105c8d70372 0xc52110c1b91da6 0x215446981c30b1a 0x282c1108a4d0422) (w 0x231c0ef86a70ff6 0x22f446188130416 0xe7443b837f000a 0x15f446b81b9117e)) (q (w 0x88608b85208417 0x2f82105c20b1199 0xa1a129ced31de6 0xee41a4425d9dea) (w 0x96c1db8dd884ef 0x96e4f689e9137e 0x22fc00282531179 0xdfc549820b0372)))) (q (q (q (w 0x82e4a58a388373 0x23ba129c47b1c5d 0x155428d42a589b2 0x10940e142af89d6) (w 0x282c4eb80ef10aa 0xe9443b86a50ff6 0x1445e81b91182 0xc520e1c8c703be)) (q (w 0xaa0efc57d04a6 0x19242de85b10b2a 0x1484032846e8567 0x2e408484d309de) (w 0x226401b8ca50cb2 0x6dc1e48de70a1e 0x15f431c8f8f0566 0x234c1d2847b084a))) (q (q (w 0xc9446c81c303be 0x230400288bd066a 0xe7c46040658372 0x47428e41c38372) (w 0x70c45d41df8856 0x85c0c6406580ca 0x10c451342bd8ace 0xb262ad85910a1e)) (q (w 0x2302165c1b91182 0x21da167c1b9074a 0x231c2a682cf14ba 0x22ec03288cd0596) (w 0x236400288bd0386 0x70c52e88ba8597 0x23342a18005117a 0xe9443b400580ca))))) (q (q (q (q (w 0x230416588cf000a 0x133434540058372 0x6e612385fe80cb 0x14aa0e1c5551555) (w 0x116c265815309ce 0x125460742cb88b2 0x103419e8e1d15ea 0x74436342cf927e)) (q (w 0xa8c3548ac10702 0x25120e8c3270906 0x10f448f88fb0366 0x111416781d10596) (w 0x1ddc39181c31276 0x200c06f8dff0d8a 0x1ea450586fb0672 0x1fe411982450eb2))) (q (q (w 0x1a945a387ef0ff6 0x3424450893f1286 0x112c0d485531366 0x2454193892f1046) (w 0xe941d488df073a 0x190c0dc41c3800a 0xb3e3f88f808597 0x192c2be42db9386)) (q (w 0xb6c7cb893f1c8e 0x14847808aad1276 0x217426d859f0222 0xe9448a88df0386) (w 0x70e002839d0752 0x24e216dc5a30b7d 0xc9c04f42eb874a 0x70e0e182ea85db)))) (q (q (q (w 0xbde7cb83eb127d 0x152c1a884eb1275 0x1d244a189db0b8e 0x37c0888d4710ba) (w 0x2454193859f0352 0x91c2be8639073a 0xc2e1d283a911be 0x6e43e48a0b05ed)) (q (w 0x167c1858521081a 0xea446f839d122a 0x15f431c847b074a 0x24fc12981ce85ef) (w 0xe942cf857d05ee 0xbac1d2893308f6 0x1a820e1c0050386 0x190c12385c70bfa))) (q (q (w 0x303c2768e1a839f 0x384a175c64b0ca2 0x192c3288c0f09da 0x47451687da85ef) (w 0x1ab417b82eb0216 0x237c19280ac8217 0x13b435682f70216 0x15f43258651181e)) (q (w 0x42e1018194815b 0x282c567839b1229 0x2c9c60741958ff6 0x194c35781490ac6) (w 0xafc0c881ba85d7 0x2ccc12482350c8e 0x1e8c38b89db1dce 0x104c2a685050f4e)))))) (q (q (q (q (q (w 0x138c2c184fc8377 0xbde2aa8744857f 0xc2e36481310b9d 0x3ad218ac96f135d) (w 0x3e5c00243319972 0x282c3da83a310f2 0x22441ef87890ff6 0xd7e1d18004867b)) (q (w 0x378c002437f8c86 0x1dec2e743898746 0x82e10586b68727 0x1d921d6ca3b06ad) (w 0x121e6ce8d04b6 0x165452c43cf8736 0xe461c8800487bb 0x23ac205c07b10ad))) (q (q (w 0x10ae64488dc8823 0x283c37c85df0b99 0x10de12b89e913da 0x3c5a21cc4c90b7d) (w 0x10f43d489ed1946 0x115e51c86ba88ab 0x16e21d0c3a10139 0x16443a2845988c2)) (q (w 0xd4a22ec4251a1a 0x16a40f580b91456 0x10942758535143a 0x239422e88f683d7) (w 0x15442a988ed11d6 0x1a821a9c53f0a96 0x11ec20844678fde 0x85c1fd44118ace)))) (q (q (q (w 0x9bc1ee86b688e3 0xf761b9847084df 0x23a408784d90789 0x2f5a238c64907c2) (w 0x62c25c82bd01a6 0x159c10b80a31cda 0x11e61d184be88e7 0xfd410b84731192)) (q (w 0x11c4787803701be 0x10942b1854511d6 0x23b417282b30b02 0x23c2241c5670592) (w 0x236c44d8ef70c12 0x27b41ef83691482 0x11ca242c6a50fde 0x103424283fb0796))) (q (q (w 0x1a943f889cf09fa 0x138401b862d0c66 0x23ac23888e90a86 0x10942b185450292) (w 0x23b432d82b30b02 0x11c610b85670592 0x37c2108c59083d 0x12436881850eee)) (q (w 0xd2c1438123025e 0x8b44f48733139e 0x1fbc3fd87f10476 0x150c27086a512a6) (w 0x238440b88eb195e 0x95c16488ed0896 0x141818567036e 0xf7444d88f50746))))) (q (q (q (q (w 0x236c1ca88dd065a 0x11c417883fb06d2 0x164c4744185842e 0x10942d885bd09a6) (w 0x85c238866d030a 0x273c24141858ace 0x23ac2a186a50fe2 0x61417282b3084a)) (q (w 0x6162b382c911da 0x8b62b185450d9d 0x8ee434807b1319 0x101a238c07b10d9) (w 0x4600980090022 0x13bc27684b31339 0x26e2203cda31c22 0x1c740ff447389da))) (q (q (w 0xa7c31541ff8be2 0xd446d429f8cc6 0x7662c881d88907 0x242242c2970d4d) (w 0x2eac45740918a92 0x122e4cd88ed1212 0x1d6440082d50101 0x12040c3bb13d2)) (q (w 0xe9c002449d9e86 0x1af433f8a02893f 0x5242b18dd28947 0x131602d828e897b) (w 0x26da267c26d1961 0x3bbc4e044e38d7a 0x23415644e58d7a 0x3b2273c8730b7a)))) (q (q (q (w 0x12ac00285b1060e 0x139c2c98dd30cae 0x217443988710d7a 0x171c00240ed897a) (w 0x21c4328865710da 0x1ae42648d6489cf 0x138c0f683af0b7e 0x1fec4ea83071686)) (q (w 0x1af435187f70dee 0x1bc416b81a689f7 0x21b4428885b1e5a 0x1432983ab0736) (w 0x139c6e9859309f6 0x1a8c3fd89d51416 0x1abc31c80ed0a7e 0x1af4403885f097a))) (q (q (w 0x3b642e887310e2 0x209c29f858f14b5 0x73c0b985c710ce 0x18e4327886d000a) (w 0x21c435e86af19a6 0x69e076885d10e6 0xf8439789c50939 0x1e4452d85910d66)) (q (w 0x109442888671112 0x3b40d385810a8a 0x201c42e86bd10e6 0xb2443940ed90e2) (w 0x69c5918862834f 0x1e943f88f0f10d2 0xc9c19c874b1386 0x219c2c0839510b6)))))))) (q (q (q (q (w 0x214407684251112 0xc2403241a78a8a 0x11cc52d886680cb 0x2341f984c10a1e) (w 0x1a9429f85bd0b72 0x19443258dd30b26 0x73e0d380ed10e6 0xacc2de859111c5)) (q (w 0x171c0db853f0c92 0xace1d180050712 0x20421e825f16f1 0x63c37287231d3e) (w 0x21a443188e3081a 0xfac57a8b650d8a 0x37c44480e7055e 0x2c3442c82450466))) (q (q (w 0x1bec5698acf0672 0x1fe42c989e91416 0x73c6e987ef0ff6 0xacc43686510c96) (w 0x216c002832710e6 0xe941ca83a310a2 0x3b4438880710be 0x3b60d386af034e)) (q (w 0x15fc2de82090345 0x63e2d484f116aa 0x16f20d3c59315a5 0x3b442b41cf8b52) (w 0x2012104c3a701db 0xe7c42e82b3860e 0x21c4104800501da 0x372c6718c008737)))) (q (q (q (w 0x322c6004473870a 0x1964542883702ce 0xe1434e862f08e6 0x3b410484250afa) (w 0x12761d7839a88e7 0xe6442d83b10735 0x12f6076839f10ba 0xd8c69183e302b9)) (q (w 0x7b436a83590e02 0x296c7618ab50246 0x21a435e880710ce 0x1fb4436415d90b2) (w 0x13e4239875d10a6 0xe6c1da83b302ba 0xc1c35e83a910a2 0x143c35b85930b46))) (w 0x21741cc885b093a 0x21c41048005073e 0x3b425e885910e6 0x1db)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14942159955973048942596),(1,122060287901856),(2,1409068),(4,128657491853445),(5,3984960646211910934573),(6,13423403111),(8,128657491853511),(9,128657491853475),(10,89070240825456),(12,7516725301),(14,1333091880732508165),(16,38688061490653927582375942),(18,169329421623301),(19,100616656592982),(20,30528992835895347489480709),(21,114912455409822),(23,4340913555048982131126227610738821),(24,267425576998862690459324809241),(26,6752319071829623316532),(27,14362927207),(32,15369789542),(33,968384431072108646),(34,15772442726),(35,130857051930726),(38,37887379405293939354674200972111290504),(39,126033652970105136648265733),(42,9740061028098951421956),(43,9740205143287027277828),(44,837725059920863261),(45,13208693008427788386405),(46,886453927976544622506294968354),(47,125907840344166),(49,9371770247693338878017),(50,111225898279994890138263569),(55,69218973125754597615665304),(56,6752323574879898247233),(61,5704785945),(62,224309030027328),(63,968384432145981542),(64,15237276347502231412762),(65,396347007335505961),(66,70373106761760),(68,486444290999214116),(70,122060556402833),(72,9408303396187145691161),(73,14228562004),(74,1823983139865886726),(75,130857051668582),(78,1071980969417031782),(79,396345907622551593),(81,11678236816),(83,9408893442514451267668),(84,207996898847158477818741964804),(86,1031441425541627959),(88,11364059075721468125204),(89,4058747620859696308265),(90,544758907139085297784979890212),(91,126940162754778232313184264),(92,1053962173868032201),(93,7379521881134630494280),(94,7047484991408358826129),(98,999917329072070758),(104,8338910223697456857269),(106,767583579668534420986824941618),(107,1396146123604926483),(110,17047134377),(114,12544200349672429264915),(117,169330495365139),(118,1245208),(122,513160432589508944064844662421438112931846),(128,1703885825068828578298268649308164),(129,60755569920634221036290201),(131,1933469),(132,1053962173867958469),(133,11678261405),(134,8657575989),(135,140202431086752),(140,20737564737),(141,1396220899052937269),(143,29233467235614171393011071789821443240975224848388),(146,1396146123604959251),(149,11400574282943886172201),(153,465562774214884617573800294764203907670101),(154,421964425521693604898524719820097372340228),(155,10256777044239291965458),(157,1062975420436652134),(158,130307497607315),(161,15237560097920202006547),(162,1333088032240345093),(163,990862293544116265),(164,1810651),(165,963857191877664914),(166,963870386419859607),(167,963870386419851410),(173,1148536115768516761),(179,120960709206212),(180,130307899834470),(182,7010586996361904955494),(184,106115154387097),(185,4722852928261028487213),(186,4169292959168036372505),(187,8449572666592432824473),(188,1387210952025743396),(190,120410818158613),(191,1697886199597047828),(193,12349513749),(194,77077839449429483107590196),(199,544759813944153041780696604828),(200,2150123604822501335320604474130436),(202,13909709817817508257828),(204,30829600855720030204313616),(205,495452587081146375),(206,4169428086949274886189),(207,532374972204375226847826526361),(208,842202270329413653),(211,140202430963895),(213,8449473578054781837414),(214,102761941677051503249170459),(215,107598567364772951415431209),(217,68627358942195472395356600242796773401),(219,140200685985894),(220,13134568224770857803821),(221,1182079708640664092088310837836760895400869894),(223,963887430528049321),(224,67103500497368834444042384),(225,94568536768576),(226,11363577185613537116185),(227,631409268726587380666958372966),(230,842273746974875750),(231,990912329042026656),(232,427412432615927460145371988204940930629636),(235,1067472971339661356),(236,1148538865688510617),(238,125908511531171),(239,7969952822025367494789),(242,48382203043860),(244,7464513586940744957133102812807248),(245,65289927318518905378865304),(247,84628054247696038992486420),(249,15369609318),(253,21269432948031507831359160990711357446),(254,544758907139040312370402631828),(255,19344510362924130062434310),(256,34154589667097418909786118),(257,10805829789),(258,110629847076477989730943022),(259,10805829785),(261,9408839395469893787801),(262,10805813401),(263,990910678767501457),(264,71947061700092815725437015845268332550),(265,7674714822310257369228),(266,10805780625),(267,12953329817),(268,12953329809),(272,8117540287062857916569),(273,11437841569857290018857),(274,1053962173800874068),(275,1148547112428208230),(276,529902719862570568161325940839),(278,128657693294620),(285,963886878691082305),(289,10920927377740957687813),(294,68916889258322026468835528),(295,2028404384168011847711556643110916),(297,125908779966665),(301,15237519568271193858095),(302,732940295017587030204640067600),(303,10847144907794660253730),(304,10847144912193109418018),(307,92919941062758),(309,96218610196582),(310,100616656707686),(311,9408708776785907925161),(312,100616522457190),(313,100617059360870),(314,100067035119783),(315,11437274089915626545174),(316,819750800901554279),(318,8449577170192060063846),(320,463922444504809545),(325,1414184712981143578),(326,6288081818312266927601168893272114),(328,68916889244808478203486355),(331,98964704075828),(335,1039906509222196338817910562861),(338,1148536116506861755),(339,100066363891861),(340,628941851350159893449955131555),(341,1058470168857198755),(342,1148539963656380560),(343,120960709206164),(344,1026939476592181448),(345,62126769553453),(347,846811137719952004954737795157),(350,7416460413524660879496),(351,12544195846072802246685),(352,933437923187670471466187038726),(356,140202162593985),(357,13134590742768994656301),(358,120411020501188),(359,27918000201),(361,10920981420936486133777),(363,11806492703664504037405),(365,120960239009887),(367,116560715481153),(368,8449437548157311557765),(369,12819243169),(371,130307496738860),(372,38688061490652278314934278),(373,125906967699520),(374,396349206358761513),(378,6003848280394318659732448968122391),(379,122060220833990),(380,11806492703664504168489),(384,567040617850360804827601248358),(386,2596366326664002407306112127934470),(389,14456693229382109350876470473903882244),(393,6896281737245131670415812564598804),(394,13135225820142959427687),(395,999917328870744262),(396,21542871105),(399,11437445226701668032534),(407,14499438109751106387972),(408,11364221272378262659097),(409,25235013697),(413,11363649259700249575429),(414,1026926828382019612),(422,11437445230550092947478),(423,131407344418919),(424,881479806750528351035208409124),(425,98962019614745),(430,25233645593),(431,1581100),(443,544759511712689135321120817315),(447,106110456275045),(450,959382731389051049),(452,7120952175841407049778),(453,1148539965468745915),(456,12953542700),(457,1472702368930988038),(459,977340499545727021),(464,8670987637022671552614),(470,1148519072331514000),(479,881516070392514679995069865989),(481,11584965139944509423645),(482,1148538314456154256),(486,4722875446256749436975),(487,1531948),(494,869299193499689113),(496,140203773485158),(500,11806776483222217302064),(501,1031445275242733716),(510,195720318328899),(511,196819964190787),(512,131407545745511),(513,30529029805961730265759748),(514,108312768168068),(515,71637488919836350890975380),(516,116009349562500),(517,810731501515186228),(520,977391632138117172),(522,973128469445673671771711619108),(523,3712129138007357975247183843500068),(526,11953868503918762827780),(527,11953940561512800755716),(528,396363501956268052),(530,1810645),(531,111225898279995990119817257),(533,767579046048839622079690473513),(536,999917878022512785),(538,954875284611965060),(539,68623626602488281020566687927792435204),(540,122060555944017),(543,179226167279687),(544,10920981427534025793574),(545,118210990497894),(546,14362935495),(547,140203772993638),(548,64987179264703143416766617),(554,124830999178612697687826505),(555,1148548761762881680),(556,8191345279405808738501),(558,1148536666665427145),(563,3375232),(565,68310322996282114896781367),(568,1026904284635766849),(572,106114751725727),(573,14564368585),(575,15168430299),(576,4169356020559546662960),(577,6641589058989466239028),(578,1693452421843918900),(579,864793395117391917),(581,68916667744251510149283926),(582,120407396073604),(583,15369781357),(585,15772459110),(587,578501293705707657331304016151721782935556),(588,1396148323769114649),(589,911225423405762961281940586512),(591,1482796),(592,107605466447052119063502884),(593,508967237810921517),(594,126941195970631135958433804),(598,7416419872882348466278),(600,100617461899397),(604,7969898772232433442952),(605,34154847867463557793947673),(607,97318323159199),(608,114912656949392),(609,93095110232458807612948508),(610,886420685468335607199782781029),(611,15705260236),(615,828762948092698726),(616,454910296507842580),(617,14027432137),(618,2292162375397847256624197068423197),(619,14027432081),(620,14027399313),(621,14564368537),(622,1148548761762881719),(625,1441214007528112173),(626,508942496181887017),(635,981902380739747986),(637,631416523535608910687379136557),(641,15705284720),(643,8449631219985866236036),(646,954868685662224433),(647,17114521790),(648,8449568168489692340356),(650,17114521663),(651,12618036868861838114889),(659,120960776273953),(663,11400596773450474135590),(665,14967087321),(668,4058747622506749141033),(674,1810589),(676,124830999178606649434103833),(682,14564384981),(685,14564384969),(686,14564384921),(687,1071982617677865062),(688,14832803997),(689,1810637),(691,14564270233),(694,125908377215078),(695,454911946580893716),(696,128150638308093626264731674),(697,1328622920084013102),(699,15839567974),(700,382835108740366361),(701,2150158270166174178968100162125830),(702,1933525),(707,4722762835375142838313),(708,14094196838),(709,14832804045),(712,17114587351),(713,17114587355),(714,17114587295),(715,14967038111),(716,14967087313),(718,117112149655684),(720,14966988961),(722,8032096675049588280127517135863814),(724,14967070935),(725,14832836817),(726,14832771233),(727,14967054545),(728,120960776274080),(730,119989614136321549866778630),(731,12544781373947945590866),(732,122060556402896),(733,1144036915530088599),(734,122060556402848),(735,122060556337312),(736,999920078052524192),(737,14831747100),(738,990909029500002437),(739,508962289136082989),(740,990906280721260697),(741,17114710231),(742,163424709612943488351884935172),(743,1783450743219552262),(744,163424709428498565612926271492),(745,1751925545827958790),(755,1148542161538850918),(756,631416523536036798838045327534),(758,1067478471247413351),(764,1841997538375368710),(765,7220787909991565470433678442151940),(774,1769972933713297474),(775,1751958535203815490),(782,7221270751338322839261009448083492),(783,3791507817615253964057754444230164371015368720),(787,7464832940408710992644651044175918),(788,85765799641116),(794,16040419431),(797,732949363068065809792615391240),(799,2211032737889233837254991509766148),(804,12953436321),(815,153826074712310752356334116195437035700228),(818,139652272644182),(819,1648378493627318318),(820,262470491963644309505084358662),(823,1071980970558169190),(824,125907370295398),(825,6287710403957583072697317876432900),(826,959379432719794325),(827,24482445096286304323436550),(828,14610105065593773359110),(829,215421515808933400127878594564),(831,3448960),(835,111225898279995991998603281),(844,1860053722890649650),(856,6288178384889771620732314598170674),(863,51176616607988650182734148460234194948),(864,2028404381750012634529708617285636),(865,163424709428498568361369796612),(866,14499438098204019703812),(868,14647012050793696116740),(869,5755960647487032918044),(870,3247018804229014175769),(871,1053962173263609884),(872,15089733908562725355524),(873,13903864545800483934175238),(874,14610114065644726231046),(875,3726638666390345908244),(876,3449141),(877,3481897),(878,3514653),(880,3547417),(883,3252489),(885,65289927305006456155340949),(886,14610114065644726198278),(887,14462540113055049785350),(888,71947061700092815725437019693559029766),(889,3481959),(890,262470491963644302907209203716),(891,3481969),(892,108210298332287598609088534),(893,3514697),(899,26599578012717786016718868),(901,3514649),(902,13208332681419566948390),(906,11585104753182225391642),(911,8782600290678045991755712334888984),(912,3457018417210540125459527992799029747859374084),(914,3252519),(916,842268249416818790),(919,2596428234849268404539723096498182),(920,8782600290678230490726595161194520),(921,3547433),(922,8449568162992805453977),(924,3481901),(925,3547437),(926,119997251088368065889673222),(927,65288746528717261757423752),(931,153824412690510952114422457537849150554118),(934,70372435599380),(936,125908847116492),(939,3547447),(940,3383611),(942,15369715925),(943,8191345281055680094395),(944,10537009204),(950,2629760),(951,3219781),(953,1441214007527940128),(954,3252549),(959,100059182432284),(961,7969961824276283056281),(962,3514711),(964,25234210844),(965,756693807639068712),(966,2433112),(967,10920981423135710715909),(969,139648849559684),(973,2760969),(975,13577380161132188278793),(976,3449173),(978,3514709),(980,3383639),(982,1026909785281298532),(983,963886874463207449),(984,729668911339962396),(985,8191327264457543041126),(986,12147228700),(988,1825605051164074658084741137432582),(989,4381530368342878068671140659871889),(992,38689352762729740462456840),(993,3449189),(994,1148546562739593319),(999,954852191243370580),(1002,17114316959),(1004,13540234422471194910724),(1005,864780198695960640),(1008,17114259615),(1010,905324691513983129),(1011,729666712316706905),(1014,4722875445158512795689),(1017,3088753),(1018,454911944567463981),(1022,576512435189096518),(1023,1053962173263855674),(1024,1396149973036736550),(1025,169328347652115),(1028,1933517),(1030,1396149973036736534),(1032,15369535590),(1034,15369650278),(1038,122060287877280),(1040,881516070650809631075870474260),(1042,391859900382593060),(1044,8412471988114417819676),(1046,62644250816882361441922880426691862564),(1047,128657693245524),(1048,1876173),(1049,15237560102869279588402),(1051,1067470223769706644),(1053,9371972928921044320342),(1054,99517144965267),(1055,64382716314351885700243604),(1057,130857252995174),(1058,1697919188704075821),(1059,9408668240538890272870),(1061,111229624589854525140811824),(1072,10920801280799883444249),(1074,1697912588815736877),(1077,59152836562757042627502148659313811462),(1079,828762947690086502),(1095,12147228730),(1097,1144040213863538790),(1106,15772459218),(1108,7221379650771432484256134839115782),(1109,1053962173263708200),(1114,15369347174),(1122,12617996333166656675859),(1124,7416419872882147139732),(1128,14295441555),(1130,7822288780946979307652),(1137,117661167190105),(1139,4722758330125778329625),(1140,1053962173263806516),(1151,139651399745625),(1153,1338799979950018800216235059494916),(1154,1053962173263822902),(1157,11678261401),(1159,792726454089613414),(1166,25233645653),(1167,1031433178601300070),(1170,6288106593133127773744091674107957),(1172,14899724400),(1176,140202162692294),(1182,8191192138323894075457),(1184,824258248953741414),(1187,279253417023684628),(1188,12952928308),(1189,999917878022185105),(1191,130853226438758),(1193,396343158239445028),(1194,9408812373322373718169),(1195,48382068686868),(1197,837755299376349237),(1198,4624919286004033131535120814571565),(1201,7416419872882147139734),(1204,34155954888288459867660308),(1209,6752323574879495544935),(1213,11806492703664235601945),(1219,130307497607280),(1225,10872832132),(1240,25233629209),(1247,13208377720165357772847),(1248,25233858625),(1249,3416373),(1250,508942495980625940),(1253,864796144299327633),(1255,3416405),(1258,3547457),(1259,169328482099220),(1261,3481957),(1267,5755960647487972442140),(1268,3383607),(1270,3383655),(1271,15168397459),(1272,3088695),(1273,169328750534676),(1274,1387164214258737193),(1275,1387164214258737197),(1276,1396220891536728086),(1277,2531416),(1279,1387164214124494893),(1280,1387137825644060713),(1282,963880277393449032),(1285,3547445),(1286,10920927381589718278152),(1287,13208364209366475661353),(1288,13577744952702140252208),(1289,999917878962200726),(1290,96718788444595698394177561),(1291,3813566279774654318039936206666412908846563332),(1292,3984951630217771065385),(1293,3449209),(1294,972895731307823254),(1297,7896035226495579521170),(1299,140200686117008),(1301,15772303523),(1304,833265447134036008),(1305,855784545856987280),(1309,140200551833744),(1310,206716776669269),(1311,1693415588137443393),(1312,833258850064269364),(1313,13909259411126936551492),(1315,106115691372688),(1316,38688024583651132856049689),(1317,7969898752437868626052),(1319,1531271707766587412),(1323,3416421),(1324,106114751733918),(1326,396363500144205853),(1329,279804977465557526442846486548),(1330,7084410014100092207265),(1331,50583374045204),(1334,1603338098971279396),(1337,828762948092846230),(1339,70373106647072),(1341,66498890031626628634001540),(1342,11806208973589176516640),(1343,3088681),(1345,117110136389781),(1346,1679557),(1350,38688024543114886778191892),(1351,414379000178581533),(1353,2531456),(1354,48382203043876),(1356,534855083523274103454310801556),(1360,1022438076189417620),(1364,69218973071709751813152921),(1368,124256223780903),(1369,8117540287063797440674),(1370,576509135177515040),(1371,15839568035),(1373,999917878961684563),(1375,196266382737444),(1377,680077632284827668),(1379,130306758541412),(1380,860289793879400594),(1381,14124386227962115924295612256487645190),(1382,1603340847884836900),(1383,169328750534692),(1386,6715371477258046119973),(1387,959377234837315717),(1388,85770564542492),(1389,105563586306076),(1397,1925349),(1398,1148536115432898704),(1399,125909249728645),(1404,1387155418031357977),(1405,70372435599396),(1406,6198610468556302114869),(1407,10920936392637465042980),(1408,576509134372225044),(1409,11437445230550093021225),(1410,206716776554521),(1411,968375087236694169),(1414,1387141124380270633),(1415,125909249630341),(1416,4722695268184109531156),(1417,4169450597801995542573),(1418,1396148323769245737),(1420,1031441426414936227),(1421,855785096552456355),(1423,17046708289),(1424,17047224449),(1425,25233629257),(1426,1144019862696714295),(1431,206715770044481),(1433,13134568225872584286281),(1434,32644797613767974040444964),(1436,3407960),(1440,2547800),(1441,508955140766933024),(1443,48382068801572),(1445,1612349146651205702),(1446,11437373172956055093273),(1447,7896035226495780937880),(1448,11363649243207575085076),(1452,267426182052135883570458206230),(1453,32644723813298474989461524),(1455,9408663733092046102681),(1457,990910129817165977),(1458,122060489269402),(1459,990910129817329812),(1461,1396146124611698710),(1463,10920927384338698674184),(1464,12147621946),(1469,14351864145614343290884),(1474,824254399589310608),(1475,12617969311019002544150),(1478,1031448573710499972),(1482,1387138925357015081),(1483,1026913077574344741),(1484,11437841569857289994281),(1485,905324141758062694),(1486,995414278663643334),(1487,995415928669397190),(1488,855785096552505513),(1489,55617340025843423485517960),(1490,999917878961709203),(1491,576511335677468740),(1493,454911944567463977),(1497,1053962173263970376),(1500,855784545856987238),(1505,111225898279994890608025641),(1507,20737335321),(1508,10920720216006859235363),(1511,32644797613767974040477737),(1518,4722875438010412285993),(1520,12549718044),(1521,13135468951295616262189),(1522,125905491247267),(1526,1261056276323049479),(1527,12617996332616766644249),(1537,11806492703664705478697),(1541,1387155418031472665),(1543,1053962173263904832),(1544,1067479020399394868),(1546,90673421170501635002310673),(1550,13577744960948678787120),(1552,732918538042475528242575253542),(1553,12101960377063193518148),(1558,117110270763161),(1559,7896035226496586268824),(1561,13134568224772871004201),(1563,2941237),(1564,6004068663643959567901621242634265),(1568,68916594038302617490497561),(1571,1603406269162233892),(1573,4169360513162715308057),(1575,1387155418434150425),(1577,11806492703664504037401),(1578,1531272257522393108),(1579,10883876259756947587076),(1580,12544182333624451440660),(1581,130306758541356),(1583,841831266753556112111304933396),(1584,1540282755446382614),(1585,508955140766900256),(1586,84628054292737532555853841),(1587,12147064860),(1588,1603340847750127651),(1589,864785694038827049),(1590,84628054184644544429195281),(1592,99517077127208),(1599,116561655046169),(1600,13577600845760602947692),(1601,11806492703663296028689),(1605,7896030721796641939608),(1606,11806492730053186011177),(1609,1333126515751460900),(1610,15052993565896005427204),(1612,1603340297994346537),(1618,140203504681135),(1620,10478746006902391676948),(1623,4169428086949006385193),(1626,1026937276964839561),(1628,1387141124380139545),(1629,84628054184646193965113349),(1630,34155364520423806061699117),(1633,33249260383967548939845673),(1634,70372301357076),(1637,279805582444985181619504750612),(1639,212947450041573385342862540804),(1640,17114194087),(1641,15772459228),(1645,16040943836),(1647,15772459181),(1648,125908310098083),(1649,15369650339),(1650,11806492730053185986607),(1656,267425577478563626761878913092),(1657,32644797613773472068378665),(1658,11437373174605591011353),(1661,12654880814114687041556),(1663,111225898279995991529103405),(1664,13134568225872584024105),(1665,959382182840967301),(1666,986407079945846932),(1668,3726571098101277630489),(1669,7261870228035007897929715076751401),(1672,12617996333166656921670),(1674,4381530368342877992108847482986632),(1675,102762421305909871135760404),(1676,1031440876323496068),(1677,10330573032681254363156),(1678,1148518521636069513),(1679,117110337872025),(1683,869295894494847109),(1684,10920927384338698674214),(1686,13135468948546837192740),(1691,2616710645964741594417441083564102),(1698,990910679573217349),(1701,1697917539570991142),(1702,4058747614812181176358),(1705,486445391383560228),(1706,108210298332287599078989865),(1707,13134568224770857803817),(1708,12544240881519320178708),(1710,1783469987760504848),(1722,102770058438102021453553669),(1723,1148519072331587753),(1728,576490992430325801),(1729,7121204404911619604625),(1730,140203705983159),(1735,7121253922514536276020),(1736,842274297670394025),(1737,7121271967703196901509),(1741,139653681987788),(1742,4381530368342878032642343640907921),(1745,8449581680390569533588),(1746,534854781291855219797137703048),(1747,101167217713285),(1750,31133566412661804620914708),(1751,486444290999230500),(1752,17114579007),(1756,3984960646214125461545),(1757,119988322805682997972582406),(1761,107606942218116409842016276),(1765,100617462030484),(1767,810740296265924657),(1768,1071980970491044006),(1770,463926292661215268),(1771,1765455589251022864),(1773,15385071002865149321257),(1774,1031445275377049801),(1775,169328482099236),(1777,4169428086948872208429),(1778,828759099802173449),(1779,3984960646211776692265),(1780,4722758331774575812633),(1784,486444290798067748),(1786,1387137825308483604),(1788,100617461899412),(1789,1950091077801582633),(1794,111225898279995987971940361),(1796,11806492703664504234032),(1797,11806425149670093676589),(1798,128657693253660),(1799,1067470766142570540),(1804,990910679573217413),(1806,15772459204),(1811,17047461916),(1814,92363339210797),(1821,1697912589419700260),(1823,15369674957),(1827,1053968221517553861),(1829,1053962173935091798),(1832,9408825884121054503059),(1833,11437445232199628939305),(1834,120410818641989),(1836,1148520721598955670),(1841,576507485104783385),(1846,905319193217540233),(1848,105557411708956),(1849,1031444175731179717),(1850,828762948092846216),(1851,1148518521636069520),(1853,125909249589421),(1859,1053967671761666148),(1861,8412580083309285474341),(1862,11806492730053185953839),(1865,140203706245335),(1866,1062975421309165701),(1867,90673605782061409068417053),(1870,544757998821190964135203061897),(1876,31133086774797889498849316),(1877,1540348726211158023),(1879,124255955345451),(1883,1540314091997552725),(1884,11806492703663564595232),(1885,1540282755513507847),(1886,7379400247656378327068),(1889,4722789869618968829974),(1891,6789226074075802443912),(1893,500916914047733671641985367563558531039238),(1896,7969961814929762885780),(1899,1071986469458714794),(1901,846815067318801235305653002262),(1904,7859177755599434850368),(1906,1387164214124453908),(1912,96720743867021507426590748),(1913,1387155418165714973),(1915,13208364209366676987945),(1916,102266795630643),(1917,8191327264457341788313),(1919,117110136447129),(1920,120411020501140),(1921,101167217713299),(1924,11364059075721468084249),(1926,12147179564),(1927,1531274456680013844),(1928,13134568225872583958569),(1935,102762421305909871135793181),(1941,4722762835375142707225),(1942,11806492730053185740817),(1943,1333157856262234119),(1947,99517144965253),(1948,10920981453922304860198),(1955,8449599696438547390597),(1957,959366237305086064),(1962,1612350796187099206),(1964,1387164214527172649),(1965,169334790348853),(1966,56826565858344053000806811550511120400),(1968,968378385771700377),(1973,1387155418031357981),(1974,7416487432919978786868),(1976,70373106761776),(1977,1387155418031431685),(1978,7261830580099658325438696501084194),(1984,25233645641),(1985,77077839602563417458041015),(1988,12544200351321898524692),(1989,508955140766769169),(1990,1004420378876240035),(1991,130307430506668),(1992,25233530905),(1995,1387164214527172653),(1996,500916914047733688264789174241004521455622),(2003,1053961074356355220),(2004,8634067138275356352716),(2007,576522879072837664),(2008,4722875425364686118937),(2010,17047134272),(2013,68614657812426118185689251)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2455115 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c320aec6431785 0xc0c00242099526 0x51406b81008737 0x218400e8cce81af) (w 0x8c40ab828487c7 0x1de419786c50696 0x90c092803f087e 0x8c6181835e82af)) (q (w 0x26c44c88931135d 0x8c41f186db0fee 0x4941a5812d1336 0x1a54420895904ae) (w 0x266a121c43b0bbe 0x26444d7854b1262 0x27a43f789b10d4a 0x266a121c43b0486))) (q (q (w 0x1d5c287834b025a 0x330c4d787d1075e 0x95c34a82430c2e 0x27b43f7835c8487) (w 0xe7c4eb88f0865f 0xcbc4cd82af01be 0x1fbc4d88991084a 0x283c3e889ed1416)) (q (w 0x24e2121c93f0486 0x24ec4a2893308ba 0x15442a9853f0746 0x2cc197835d800a) (w 0x90c2eb8ef7195e 0xb4c00e84368487 0x27b412d873307fe 0xc3412b87ef0ff6)))) (q (q (q (w 0x11ce22e899a84b7 0x90e121825b1381 0x3b44f68ef7135a 0x8f424f835284b7) (w 0x103406f8a6d16a2 0x267c2128167055e 0x152c4d687bf0e86 0x1fbc07682430d4a)) (q (w 0x5546d6449d84b6 0x2534475815716d6 0x1f443ab849d0126 0x154c2a589ad1dee) (w 0x1cac3f789b10d4a 0x3b412b824304b6 0x267c6ee897482ab 0x15444ca8157884a))) (q (q (w 0xb244da42438aa6 0x26544cf807b1286 0xbd4173425b81da 0x27b42ea86f90c0a) (w 0x26c43f780b313d2 0x95c4ca897512c2 0x96c3c6815501da 0x90e07681550486)) (q (w 0x13ac2aa86eb055d 0x112c0068425133e 0x5541a2824302ae 0x141d180ac82af) (w 0x95c4308303061a 0x25b449889768487 0x94c3ae425b801a 0x90e121825b05cf))))) (q (q (q (q (w 0x10fc09482fb0725 0x1be42ef803f07c6 0x4941ff8a0f0c2e 0x95c16989e913da) (w 0x2e3400b8436824b 0x112c43085d505f6 0x27b409283ff141e 0x55412186a50fde)) (q (w 0x3b412b878d05a6 0x24c447f412982ae 0x90e2128ddd001a 0x238c1298e3f0ea1) (w 0x24e2121c4250486 0x26344cb82c91382 0x55c0aa824318fe 0x55607681290aa2))) (q (q (w 0x1fbc3fd87330249 0x55c094855302aa 0x2d0437c412581da 0x95c096854b065e) (w 0x32092c0ed024a 0x15642758a1d1b46 0xe8c50080048253 0x194c1cd868282ab)) (q (w 0xe8c4a141578c72 0x96e4f484668487 0x119a169c6e70b9d 0x96c6aa82f593da) (w 0x5160a28720865f 0x22421c9c09311d5 0xe6e2c08545151e 0xf8e21e8d4b1f01)))) (q (q (q (w 0x1221bc8ed11ca 0x1a9412187fb1bf6 0x90e00c89950a86 0x16f42c98539158d) (w 0x26d412184250afa 0x85c2b383951256 0x641f1894312ea 0x2dc2121c12504ae)) (q (w 0x1a943f789e91ca6 0x33cc62d44678a86 0x3c043578639158e 0x265426d8425022e) (w 0x23d44a4894308ce 0x90e092899f0486 0x2d4217ac2f51ded 0x282c3ab8733028a))) (q (q (w 0x95c77b82410fa2 0x1a6c6818506828b 0x2dac292861688cf 0x97224ec9e913da) (w 0xa1c057845305a6 0xfc1db830d0d12 0x12f61878e0485a7 0x139e00283a31275)) (q (w 0x1a8a118c2310485 0x24e446f8543032a 0x8c449f80ad074e 0xc0c13f800509ce) (w 0x65617a8243061a 0x9fe36d87f70d41 0x114c12e879b0935 0x1bdc30b84bd0d12)))))) (q (q (q (q (q (w 0x1a843f787f713da 0x4940a88257032a 0x237a0cac27f0486 0x173c6dd83a3074e) (w 0x1be401f81d3025e 0x1fbc4f683ff0c2e 0xc3c142832f04b6 0xc34273800505f6)) (q (w 0x95c0ca82870606 0xfe350824304fe 0x5140cac2eb127d 0x208c1d388df028b) (w 0x1af409281510462 0x90c1818005007e 0x8c61f184e683a7 0x1af412b830303a6))) (q (q (w 0x1e320e9c243007e 0x95c220872b093a 0xbae7818124850b 0x27b430b85250df1) (w 0x95c395878d13d2 0x62c069818c85eb 0x11041af893285f7 0x95c2b3843707c6)) (q (w 0x90c01f86bd024a 0x8c40a2430f85ea 0x85c46f8c210882 0xa1c024830f05f6) (w 0x54412b82eb05ea 0x74c0cd86bd024a 0x23b20a2c03f0486 0x283c34a839f02aa)))) (q (q (q (w 0x1cac39689ed1386 0x90c01f86bd1276 0x177c4f481348463 0x1a9405987ef0d2a) (w 0x7402482fb0a7e 0x24ec10b8231050e 0x95c065814512a2 0xfc35e812502a2)) (q (w 0x4d60e9819b0486 0x139c220839f11d9 0xfc35e893b04ae 0xc3a0a2c2310486) (w 0x11e41fd4231873e 0x8c40c5814f03ce 0x4d4092827b068a 0x51417a82870092))) (q (q (w 0x1f52118c1d304ae 0x24ca175c14f03ce 0x136c2b389391a9a 0x8c44a282eb0316) (w 0x51417a82870092 0x1af40928257068a 0x4d401f824303a6 0x160c2bd824e828b)) (q (w 0x4bc53380b118b2 0x273c6d2834b01be 0x1fc42b389e91416 0x177c2ee87ef0ff6) (w 0x1a9449986950bae 0x13842a183e30166 0x24bc09a819b068a 0x74141820d10fe))))) (q (q (q (q (w 0x24ec17a82870092 0x1af40928145042e 0x74c12b8243007e 0x24fc29c88de8463) (w 0x136c6d280ad022e 0xa1c02482311272 0x51410b893b05ea 0x49412b8345026a)) (q (w 0xfc12181d30d7a 0x107c15f87b4826b 0x2bc34286450af6 0x1b44372877704ba) (w 0x1bdc1a5812f0d8a 0x1fc43fb89e9139e 0x1a9434a85dd0fde 0x24e42a183e30166))) (q (q (w 0x3a2c79c8bc9015a 0x24bc1ba83a7000a 0x4940a8827b068a 0xfc121819b0d7a) (w 0x741418287026a 0x7612b81d305ea 0x23dc21b81850d69 0x90c1f7835f050a)) (q (w 0x49409a801d06de 0x14bc002401d84ae 0xc94059c3a302aa 0x7449d836f11da) (w 0x90c01f86bd026a 0x251200ec12504ae 0x27b468585910166 0x95c39589e9007f)))) (q (q (q (w 0xc94092801d0aba 0xc940598194826b 0x95c09a8441000a 0x1f3433e8dda828b) (w 0x95c0a28ef71a52 0xfc3f74135826a 0x95c09a825b0d42 0xc94092801d0aba)) (q (w 0x1bdc1698616807f 0x1fbc3fb83b913da 0x1af44e0832f04fe 0x4940a88257007e) (w 0x265209ac9b5007f 0x24c416489751646 0x1bcc3f786170876 0x2c0a0a2c75313d2))) (q (q (w 0x95c2c881451b62 0x4d401f8325003a 0x2c0a09ac03f1286 0x6409a41458a2a) (w 0x143c47b403f807e 0x7414b832f075e 0xf042154135807e 0x7447b850f075e)) (q (w 0x55601f813511be 0xe4c2a682c911c9 0x1a9421d88f71262 0x27a437987ef0c2e) (w 0x4d446f81550ea6 0xfe01f801d04ae 0x2c841974135873e 0xfa09ac135164a))))))) (q (q (q (q (q (q (w 0x4d609a892d0732 0x14ec00682a51255 0x5562c8834d0246 0xf6c1058b2312e9) (w 0x24c429d8093027e 0x1bcc3f786170876 0x1af40aa875313d2 0xfc12b834507be)) (q (w 0x242c00183af065e 0x164428786b305e2 0x49400e855d026a 0x1364302897082ab) (w 0x131c2a680a30c5a 0x14ec5cf8093027e 0x1a942ea843b1262 0x1bcc3f78a0f0c2e))) (q (q (w 0xfc12b875313d2 0x242c2de80030952 0x164428786b305e2 0x49400e855d026a) (w 0xb24301893e807f 0x100434d800d08c2 0xd3409185370a76 0x242c0018155007e)) (q (w 0x143c35983af05e2 0x4d42c881250aba 0xfc5cc413f803a 0x4d409f832d0a1e) (w 0xa9448a403f803a 0x14ec00681550592 0xd3448581230006 0x143c35983af05e2)))) (q (q (q (w 0x1f443ab8145065a 0x4d42c8803f1dee 0x76092801d0aba 0xaec3228191070d) (w 0x4961a98856807f 0x4d647d80271141 0x1b403f8ad71495 0x1d8209fc0430886)) (q (w 0xe944a141458032 0x644a14145828a 0x338c7a5415591ea 0x2d3a0c2c3851b96) (w 0x20dc2578f4b02ce 0x1a7431781850cb2 0x23d421286af070a 0x6160a889430032))) (q (q (w 0x24f20cac5550a6d 0x164c5b2892903c6 0x66e21286af130e 0x1d54385818302c1) (w 0x23d42a58cf5025a 0x51444a81f70032 0x13ac22e82b083a7 0x66c0e9899f0aaa)) (q (w 0x24ac0c28911136a 0x347c47a41859286 0xaaa0cdc9430032 0xe9c0c241d38bd6) (w 0x6447a819b10e2 0x258c26041859286 0xab4051800303ce 0x1acc4e5856305e2))))) (q (q (q (q (w 0x15742c8850f03b2 0xa620cdc99f004e 0x53c6ce80a10646 0x159c036896305f6) (w 0x31842d1893c8417 0x48c1a487550f0a 0x24ac48883b1065a 0x5413187e48463)) (q (w 0x8c40c48113020a 0x159c105890b040e 0x6447a83a700da 0x1ec438819b0a46) (w 0x6144ca8943136a 0x26b40c1856e8417 0x1aa4235418392ea 0x5406f85e50626))) (q (q (w 0xc041408f370686 0xd241a3813104a2 0x1fbc3f889e9139e 0x150c03d887112c2) (w 0xec4196899509c2 0x60c352801911ea 0x244410589751e06 0x66c2a1801911ea)) (q (w 0x1ec438892b136a 0x60e0c289951286 0x43c28184f71455 0x29cc0b780c70b62) (w 0x3cdc4c98dcb16be 0x2e8c6bb890b1cee 0x35dc73b890b00ce 0x26d40cd85230306)))) (q (q (q (w 0x6144ca807b10e2 0x60e4a1801911ea 0x267c2a58b4119e9 0x1ec4ca8425055e) (w 0xd8c1a088711222 0x23d4495818306e2 0x32e20c1c9430032 0x35dc1374185978e)) (q (w 0x66e4da8367078e 0x267a105c9110306 0x2c8c4ba82c9123a 0x23d477989c30fe2) (w 0x82c0a28895073e 0x267a105c9950306 0xbc41a742318592 0xf2413c8d928487))) (q (q (w 0x82c4da424f944e 0x96e2ae85bc8417 0x154c2a5823112e9 0x14544a342318306) (w 0x13ac2c881950246 0x60c1ef807c832b 0x1f41dd85f880fb 0x267c5a6870703ea)) (q (w 0x26d41188b01032a 0x27a410588490932 0x51444a83390e86 0x16f203ec92b065a) (w 0x136c52c8595084a 0x1ac41ee4195842e 0xce43a189e9032a 0x60c03e8871136a)))))) (q (q (q (q (q (w 0x1f6495832d0416 0x85c26d842503f9 0x21c41b98217107e 0x225403e80df01de) (w 0x25241058183028a 0x66c488407d8306 0x250a03ec18300fa 0x23d20a2c07d072a)) (q (w 0x1f40a280190732 0x516260800280fb 0x1ec0c1c39f1285 0x11fc3e24195932a) (w 0x179455b8ac70c96 0x12c44da8973002a 0x1f40ca8871135a 0x267c2e589b48337))) (q (q (w 0x27a43f786a50a86 0x196c1cc892b1ca6 0x244403e88b7003a 0x26541cf89430336) (w 0x244432d801c8337 0x1f445b89550b96 0xd941d641fd8ace 0x20b4488825109b2)) (q (w 0x150c3528ea912a6 0x159c0fe899f006e 0x38b411e8dd512ea 0x26544da83a7000a) (w 0x1f445b819510e2 0x60e0c1819b0bae 0x244458a8c151eb9 0x105c4f487a90e76)))) (q (q (q (w 0x168c6f887ef0ff6 0x2b1c359823d0d4a 0x38b445b84910c5a 0x150c270863900fa) (w 0x16c40f68a7c8337 0x25d43fd856713aa 0x196450c86a50956 0x1471688b7135a)) (q (w 0x17a20fec63900fa 0x28404c82070382 0x261c3288593127a 0x150c495891103fa) (w 0x2864a181d9133e 0x27bc00a827117c9 0x5602089870962 0x8f425582db082d))) (q (q (w 0xad400a89ad0cb2 0xd94423809b042a 0x7644cf819b0142 0x1d8444a88b70d5a) (w 0x38b41cc892b066a 0x250c03e83a7000a 0x89c2814015873e 0x26d41d380150d5e)) (q (w 0x60c0ca8871132a 0x28618e8004802b 0x120c1c31b0009 0x195c00241958ca6) (w 0x70632a80048337 0xc8a0fec2b90569 0xae4190420b8572 0x8c61d58004844f))))) (q (q (q (q (w 0x1212ec2b90cb1 0x193c00242638c9a 0x21e15c808684df 0x1213fc2b918d5) (w 0x22d400242859632 0xa6666f8004852f 0x12152c2a90009 0xae461c41d383a6)) (q (w 0xaae73d80048553 0x12158c7290009 0xae428642b58a22 0xb4e15c84be8577) (w 0x1216dc2b90629 0xae40e340059d8e 0x70e15c81c2838f 0x146215cc2b91f1d))) (q (q (w 0x24fa175c4af0966 0x372a17ac99108e2 0xc061c285891506 0x1c8c14f865d1ee9) (w 0x1bd434886951022 0x275c05882330d8a 0x3ac19f80250672 0x1fec50d89ed1416)) (q (w 0x1614352840d0fde 0x138453385430842 0x65431c892f1046 0x1abc3288c0f0ad6) (w 0x9635e887f19a6 0x164c278875f0a1d 0x24e407e80248163 0x21fc058893b0716)))) (q (q (q (w 0x19446078593073a 0x1af44a28cd30d5e 0x25142c986b6804b 0x2d0458140b18d7a) (w 0x1b3442e883d1142 0xbc4749893b0a86 0x36c0f1881507b6 0xd1405883af1592)) (q (w 0x25141d48915065a 0x11a430340db8d7a 0xab408785bd0982 0x122406d857f0d36) (w 0x1af44a285930292 0x2c605883451396 0x232420685ad08dd 0x24cc27e856700da))) (q (q (w 0x29043f882c1139e 0x299c54786a501be 0xdc2a184e11046 0x22da06dc5810a46) (w 0x5ec2d841e380fa 0x218c03d896a82f7 0xab60138908853f 0x25da13bc13104ed)) (q (w 0xe54496430f9f22 0x58218dccb9062b 0x19ca070c12701c2 0xbc44854127865a) (w 0xc8624f8878863b 0x2b32191c39110f9 0x91c43c432f86fe 0x295c1978323071e)))))))) (q (q (q (q (q (q (q (w 0xcf443e87890fe2 0x1ed2191c8951122 0x143c446432f87be 0x117c0528054867b) (w 0x1bd426484c1081e 0x2dec371856b021e 0x93c270833c80ab 0x103421a84fd000e)) (q (w 0x1b3c6698e1d0b02 0x354442854d00aa 0xd1444b82171062 0x1bec3f889cf13d2) (w 0x3ac0e88c0b0ff2 0x3dcc19b82331102 0xdcc40587ef0eb2 0x282c2618b0d10ea))) (q (q (w 0xc8c1af87890ff6 0x21f41978879064e 0x21d202ac4f9072a 0x282c2618b0d02e2) (w 0xc9c27c87890ff6 0x35402a887a81ab 0x21f4197887906be 0x31844464055872a)) (q (w 0x3d840818b0683a3 0x1c61b2802700e2 0x177c2ee8acb0625 0xa0422a8b8703aa) (w 0x220440588851d7a 0x1fc44e787ef0f52 0x13842a188970f12 0x1ec428887b004e)))) (q (q (q (w 0x28a081c05510fe 0x242c39f824f8266 0x225444885c7000a 0x40c2b3806d1552) (w 0x9c2918543006e 0x21ec03d885106d6 0x1fc44e787ef0f52 0x40e02a887f0f12)) (q (w 0x273c3f787a9049d 0x168c75b424f8fe2 0x28ec66886b706aa 0x1fbc3d48133049e) (w 0x150c3f087f1139e 0x7b463188948267 0xc8e26985b0849f 0x1adc2c9822d0d9e))) (q (q (w 0x16c21a0c3d7194a 0x39b426c84b90b6e 0x138412783410146 0x255444680370a86) (w 0x1f8403d88510ace 0x93e02a887f112e 0x1a542ef8acb0671 0xa0422a8b8703aa)) (q (w 0x56c44684e11d7a 0x93c442800d0a9a 0x2204405810310ea 0x225c43d807b10a2) (w 0x1fec50587ef0f52 0x21fc3c487f1139e 0xca45a3410380aa 0xd945d14341845e))))) (q (q (q (q (w 0x168c3d48eda869b 0x2cbc00187ef0266 0x2254063812302de 0x264c5af8a731bf2) (w 0x150c4858067069a 0x3cdc0138d771cee 0x1ec428836509f2 0x4ce43d805510fe)) (q (w 0x17746fc80df18bd 0x2234270828108aa 0x2214006854d02b6 0x1fbc3f889cf049e) (w 0x21e409988750f12 0x1ec428887b0206 0x40e02a887f112e 0xe6443c8083079d))) (q (q (w 0x196c2e5888d0a86 0x21d4729801d10fa 0x40c3c487ef13d2 0x20e02a887f112e) (w 0x96443e83b11001 0x220440586c1079e 0x17bc3c487ef13d2 0x2e9c1d7833c8267)) (q (w 0x225420686bd09c6 0x16040a4822d1c3a 0x275c07f813313aa 0x1fec50580eb1bbe) (w 0x225c041827b0f12 0x93e02a887f0206 0x150c12cc59309f5 0x225444686cf0c72)))) (q (q (q (w 0x93c0ec8cd30d5e 0x1ec42888310266 0x3ac041827b112e 0x282c4eb80ff1bbe) (w 0x21fc08187890ff6 0x1af403e40ff80aa 0x202c1e7887d05d2 0x22444ff80831102)) (q (w 0x1fec505832501fe 0x15443f81030f12 0xc440e486d28107 0xcb4704834913ce) (w 0x1fbc4f4880b0762 0x1af43c487fb13aa 0x4ce1cc887c81ff 0x225435e83cd01fe))) (q (q (w 0x40c03d808310f2 0x74202ac05510fe 0x1adc05285a315da 0x202c1a483af0cf2) (w 0x1e243f787a913d2 0x20ca041c055036e 0x60c14741038d52 0x9b41b58e771a3a)) (q (w 0x65c35583808307 0x97c047808105aa 0x27a419383b1068e 0x60c43d40818eb2) (w 0x438887270102 0x3ac43a82370b6a 0x282c7ac833b159e 0x225c3c487ef0ff6)))))) (q (q (q (q (q (w 0x21fc243807b10a2 0xcd402a88811016 0x1e22000c87d064e 0x21f4000835f10ca) (w 0x131c6c183c48003 0x1b2404181f30246 0x8cc06f81b70926 0x3ac7b9889710ea)) (q (w 0x2e5419b84c30672 0x3543fd887b1416 0x2204405835f0f12 0x21f4193805509f2) (w 0xa5a040c0011122 0x44488081090e 0x3bc2000c055066a 0x5b444a83af0d7a))) (q (q (w 0x37e46d38f030f62 0x1e243fd89d50f6a 0x1ec428805506ca 0x20600088790f6a) (w 0x150c3d882b7038d 0x9b40138f370272 0x26c04088751282 0x319c02a8365108e)) (q (w 0x1ed444b807b10a2 0x1fbc3d4800110f2 0x382c44a40818f12 0x1fec4ea808110f6) (w 0x1ed4633887d0f12 0x21fa000c00110f2 0x20e0008081872a 0x21e44fb83cf0001)))) (q (q (q (w 0x1fec50580010732 0x196c22b408f8f12 0x173c34380a50b26 0x1b3c74683b907da) (w 0x192c35e84e3060e 0x1b2431c88950ca2 0x3dcc44b82330aee 0x224414b833701d6)) (q (w 0xe6443c8325011e 0x154440880b0106 0x1fec50589d50002 0x20e3c487f70dee) (w 0xf3a047c3990001 0x73443a830d0e62 0x23c43c87890ff6 0x225435e807b10a2))) (q (q (w 0x154041887b0002 0x292a000c0010102 0x10e036807f0086 0x15635e83191c11) (w 0x21ec00083011115 0xe64183887d00aa 0x20644a887f18ce 0xd5c1388a830685)) (q (w 0x382c601887b075e 0x2754000888b0d7a 0xe6443e87890ff6 0x20443a887f112a) (w 0x1074102408198ce 0x199c448847d0c4a 0x12c442849b0ada 0x1f743ca863b00a6))))) (q (q (q (q (w 0x2542e9876f0e4a 0x214464186ef0dda 0xbe443d83b506ca 0x202c3b98e0907ca) (w 0x1ccc4ea80011116 0x1bdc3f88a570ff6 0xc3435e87890fee 0x23e2e182ae8107)) (q (w 0x20c43d836310e9 0x1e243fd89d51c16 0x21fc44a8c670266 0x1f840a540818102) (w 0x19c2041ce591772 0x27dc448856d088a 0x4445808310f6 0x275427183af1416))) (q (q (w 0x20443c87890ff6 0x13ac2c4408390fe 0x444582b10106 0x225c44a8267001e) (w 0x7ec1d986be801f 0x21442a98c531f16 0x2214174887b004e 0x2204405852300fe)) (q (w 0x8c35e821d13aa 0x1fec5058acf13e6 0xecc3a340838f12 0x200c04acc5303f6) (w 0x21ec5f1818310a2 0x151c33882e91122 0x22044058885088a 0x8743f88a5713aa)))) (q (q (q (w 0x282c56786bd04ce 0x20c44687890ff6 0x200c2a5809481ab 0xba443d8b9b10a2) (w 0x223406a856d1122 0x3c43e8acf0106 0x202c44a86bd112e 0x2754000888b1102)) (q (w 0x21e43c487fb1416 0x3e10e887f0102 0x16240e984ed0d9d 0x1af4174887b04e2) (w 0x2c3414288811016 0x44458f591122 0x22543c487fb1416 0xcac0ac81008107))) (q (q (w 0x280475c82890036 0xc341e782391bea 0x20c43e88950d7a 0x202c10e800f10ea) (w 0x282c4ea80011102 0x21e43c487fb0e66 0x3a52007c87f0102 0x40406587b1032a)) (q (w 0x444588811016 0x9ec414823f045e 0x20e4f986288037 0x1e243fd8a0b0036) (w 0x9ec4148041001e 0x21ea007c08110f2 0x319409185d106b6 0x1fec37088811622))))))) (q (q (q (q (q (q (w 0x6e12885530f12 0x1dcc6dd82d90dd9 0xa1c00d80e3191a 0x3c0a8805306f6) (w 0x1ccc4ea88811016 0x221411f87890ff6 0x222c44a830d0ada 0x21e413d88290002)) (q (w 0x225435e887f0102 0x33943a3400f90fe 0x60c076880318a6 0x202c1e7887d112e) (w 0x1fec50589d51102 0x224435e88750f12 0x21fc0408879052e 0x21f2007c895001e))) (q (q (w 0x225435e83cf05d2 0x21e400dc8811016 0x3c43d887f0102 0x3c5678628801f) (w 0x21e43c487fb1416 0x13b43ae400f8102 0x256000888b102a 0x2544488be31129)) (q (w 0x1fc452b87fb1416 0x20400788790f12 0x13240878896801f 0x192c328868b0d9e) (w 0x15f444540818c72 0x1b2c0f680010102 0x1fdc37b86bd060e 0x20644a887f0f12)))) (q (q (q (w 0x344988c2d0451 0xf3404880fe812b 0x24c4446809510f6 0x94c43e8885001a) (w 0x192c367839909da 0x2b64445857d1c7e 0x3c000889510fe 0x6c43f4091912e)) (q (w 0x6e04888790102 0x87c3868e511119 0x1ec42ea80cb0d82 0x22947238ce30d3a) (w 0x22142f788811016 0x44458433001a 0x1b3c13281d2812b 0x10cc04a84ed0b3a))) (q (q (w 0x9ec000888b085e 0x178c706851e812b 0x444582ab0d36 0x10a404a40cb8102) (w 0x2b3c01188970196 0x3c000888b13e6 0x27b404888790102 0x1e243fd8a0b0fde)) (q (w 0x204314801b10f6 0x24604083ce8037 0x8fc06b8c830b99 0x8418f83b7045e) (w 0x2564eb8ddf04ae 0x47a065c1410251 0x8fc11782f918a6 0x151c29540d5959e))))) (q (q (q (q (w 0x101a06bc8851d7a 0x119c2b2860904c6 0x33c44680d70852 0x214408080cb019a) (w 0x2b3c117823f01aa 0x21ec048887d13e6 0x3c440880b012a 0x20456c80011116)) (q (w 0x27543f787a913d2 0x1e243fd87331416 0xc8443f801b10ea 0xad434e401b8102) (w 0x246000888b1d2a 0x1e243fd8a0b0105 0x2442f28a8310f2 0x37c04080011116))) (q (q (w 0x6e04081950036 0x1fec50580df0105 0x395436740818f12 0x18e40cd826f0bea) (w 0x175c000888b0afa 0x295c00d8891001e 0x21e404087890fe2 0x1174006408198ce)) (q (w 0x2252041c9310aaa 0x20400d88910c86 0x152477f88508123 0x21e443a81bf10f6) (w 0x295c04881731e22 0x24c444680810fe2 0x4445844b001a 0x3c56d87890fde)))) (q (q (q (w 0x214204ac01b1122 0x21f408b887b19ea 0x11ec1cc8521037e 0x221443c8875081a) (w 0x22340b98f110bea 0x170c0418091012a 0x1fbc3f889e914ae 0x44458adb0f12)) (q (w 0x224400785d710fe 0x3e44b80810036 0x1fe437d8c2303d1 0x6e20687f70dee) (w 0x21444018c570365 0x23c780888d09b6 0xce4122823301be 0xc9c442887b02f2))) (q (q (w 0x21f412981a7161a 0xe5466986cf10f2 0x225c2e18e3f073e 0x282c3f788811016) (w 0x444587890ff6 0x3a000c00f06be 0x1fec5058be306be 0x22543c487f114ae)) (q (w 0x3a000c0011122 0x60008879065e 0xf7c1b98a311135 0x2067ac8058801f) (w 0x16444f836d11b9 0x31a42b982608107 0x295c79c8c931932 0x8f43fd87f10e66)))))) (q (q (q (q (q (w 0x1af43f6408f8c86 0x2564da849f0123 0x32e06e88b909f2 0x1e7c333841b0fb1) (w 0x1ec32184a30bfe 0x9544da8c99047a 0x1bdc1418aff0512 0x1fc43fb873314ae)) (q (w 0x244c22586a10ff6 0x265c03d887300c6 0x22e417f823d0196 0x3364d78b1f01ba) (w 0x27541868e091e19 0x26d419986bd0ff6 0x37445c80631226 0x32c4cb807b10e6))) (q (q (w 0x32e7da80cd135e 0x37445c8095135d 0x3361d48000812b 0x26d418686bd1c11) (w 0x153435287fb13aa 0x22e40658977012a 0x24b406e80631226 0x8f424f40958732)) (q (w 0x25443989b502ea 0x25dc06e88b9135e 0x131a04acfb50196 0x194432588ff04a6) (w 0x40fb857d1686 0x251403d89970752 0x26d404a849f073e 0x37744d0409590e6)))) (q (q (q (w 0x2c9427289b48197 0x22e41cc849f125a 0xe7c4a280631226 0x2031c09501ba) (w 0x6542be40958462 0xc0c11c8e96819f 0x24b422083ce81ab 0x1dcc36a82f905b2)) (q (w 0x1cf439989d5191a 0x1fec5058965109a 0x35e03188f70d42 0x282c1af8b0d0629) (w 0x18c47b86a10ff6 0x37406b894481bb 0xe944a240d7936a 0x1c7c3fd40dd8002))) (q (q (w 0x24b2071c9c114ee 0x18c47b839d0412 0x35e06b8001012a 0x13ac31c8351135d) (w 0x2684212857d1bba 0x1a944d8854b132e 0x26d425d89770472 0x270c3f8874913b6)) (q (w 0x18c47b80ef1bea 0x25dc3c189a081ff 0x40629f854d0a86 0x378c36d89db0c39) (w 0x366c19387490c5a 0xae4255892d0102 0x10942be85b1072a 0x171c29f8101132e))))) (q (q (q (q (w 0xc0c11c89af0c86 0x43e03188f7042e 0x270c4bb82cf1341 0x4c5868253031e) (w 0x19443258793125a 0x15f44688f47072a 0x4e03188f7084a 0x3f408089fb1be9)) (q (w 0x4a080c06311ee 0x43c080899709b6 0x251407f88730352 0x372009c9b5163e) (w 0x25141af8013163e 0x152c1ae4013963e 0x244c00980d681bb 0x35e1ca8b208027))) (q (q (w 0x22e40b889b110e5 0xc3a07fc9130026 0x192c3288d9b04a6 0xd442a586648203) (w 0x4044d782470b8e 0x265c212857d0c72 0x270c4ed87f101fe 0x21cc0f18cb90e92)) (q (w 0xe940b8800106be 0x18c47b8b1f128a 0x24b400988b91226 0x19c5c240d781ae) (w 0x3fe485818d030e 0x406013852302ed 0x8c2087c5610001 0x26bc03188f7048e)))) (q (q (q (w 0xb4433d8136823f 0x3cac53b81611a36 0xc6c4a281f71f16 0x4c0f180d701de) (w 0x23dc40186c50dfe 0x2544b2884d00c6 0x35c35087fb0dc2 0x26bc1258247046e)) (q (w 0x2512094c06311ee 0x175c02e413386be 0x268421f81eb0886 0x154c2a588ff132e) (w 0x1c8c094853f0aa2 0x200c36886c50efa 0x8dc0a88965109a 0x1a843f789ed0496))) (q (q (w 0x26bc03188f70026 0x47c000405d81ae 0xc9c1e7892c823f 0x1fc452b833717c6) (w 0x18c47b80d70d42 0x2094c01303c6 0x52e07e8137873a 0x18c47b82470251)) (q (w 0x4a20b6c3cf02b3 0x3a7202ec9af00ba 0x2a841348005054a 0x109426d88d101fe) (w 0x252002c36b02e2 0x37c002899701fa 0x21cc0b6892d13e6 0x22e4489815900ba))))))))) (q (q (q (q (q (q (q (q (w 0x18c47b89af0026 0x2d1a002c0d71526 0x419482310466 0x75418980fd1596) (w 0x10f41408b871eaa 0x1ea40a88965109a 0x1fc44e787ef13da 0x18c47b80d70d42)) (q (w 0x22e4013854309c2 0x25da02ec9130026 0x22e4002805d0202 0x149a02ec9130026) (w 0x151c5898b430992 0x15f44bb8639032a 0x265c212873509b6 0x2514002802700ba))) (q (q (w 0x244c00988b902e2 0xdac0b881aa80bb 0x40402e81e28203 0x244c00988b9000a) (w 0x24b40fb813680bb 0x15f40ca83051686 0x2594426807b132e 0x24b2094c06311ee)) (q (w 0xe941ca80011972 0x282c094894502b3 0x23dc47f86a10ff6 0x78c00280d700c6) (w 0x5b6009805d10e6 0x21cc031815911ed 0x1094065415980ba 0x1ec09489970a96)))) (q (q (q (w 0x1fec5058159128a 0x78c00280d70d42 0x5b4009805d10e6 0x4e7798000800b) (w 0x18c47b805d874a 0x2bac6cd40cb800a 0x1abc06bc1490ac6 0x19c03684c08253)) (q (w 0x85c1b985b105f6 0xee47cc4159928a 0xc1c397802114ee 0x5b635087f70dee) (w 0x282c0b6805d1289 0x259442686a10ff6 0x176002806311ee 0x5641b988d50579))) (q (q (w 0x5660368063128a 0x150c496814b1601 0x56402189a1197a 0x23dc1928811086a) (w 0x174328800500c6 0x4a431c8195132e 0x54413d81e301ae 0x10c2b38b8c8087)) (q (w 0x6544cb805d0082 0x9ec0f181290c72 0x382c4a2404382a2 0x141ce892d074a) (w 0x1fec4ea8a0b0026 0x2c3c4bb854d0d46 0x23dc02e80410086 0x78c0a8800500c6))))) (q (q (q (q (w 0x4a40ca863904f6 0xb840ac4013932e 0x25dc0368567057a 0x3bcc4e187f11646) (w 0x25141b983a50002 0xd144cb8013163e 0x35c002806311ee 0x2682009c1290ca2)) (q (w 0x1a942de85470b52 0x270c4a287f1042e 0x37c66289d7163e 0x136c1298f0112ee) (w 0x192c3288d9b0026 0x23dc19280d70252 0x20ea009c00500c6 0x10e4bb86a50a8e))) (q (q (w 0x25202ec9ff06bd 0x251458f89f70422 0x10c3fd8a0b00ba 0x23dc1928965109a) (w 0x10e4d7800500c6 0x282c10889f717c1 0x270417487fb125a 0x2594426805d963e)) (q (w 0x35e002806311ee 0x16f40c5813f0b75 0xdcc1af83890572 0x35c4a2857d042e) (w 0x109426d804300da 0x1403188f7064a 0x1122021c013135e 0x258c4d0812313f2)))) (q (q (q (w 0x2c8c35289770a86 0x1d0c4e189e90fe2 0x251410b83730196 0x265c002806311ee) (w 0x2594426805d0086 0x26bc002806311ee 0x4e13d81e30026 0x26d2021cb1f05d1)) (q (w 0x4ec02ec2570882 0x32e002806311ee 0x32c32586511b35 0x1b6c2b28429059a) (w 0x140678b950e92 0x4c45c806311ee 0x85c0e78e468197 0x15f44a281670c96))) (q (q (w 0x151c58f84251342 0x25dc04f86a10a7e 0x2e544e187f10196 0x18c47b8325019e) (w 0x32e00988b9000a 0x1a84067cb1f0265 0x23dc4fa89c30fe2 0x32c4d7800500c6)) (q (w 0x110206bc0131172 0x4544da859d1562 0x10346cd85210c62 0x6e4255869b09da) (w 0x85c31c85b106a2 0x14fc12084250afa 0x1d244ed86db1756 0x1fc43508b1f128a)))))) (q (q (q (q (q (w 0x26bc06b89f51386 0x1400988b90196 0x2842065c06311ee 0x12404e846f0cb6) (w 0x11042068b6f04a2 0x26d432181b90606 0x366c3908443008a 0x389c0a48563077e)) (q (w 0x544002884d0b02 0x1e943a189e90472 0x1bdc4ed86db0e96 0x2c8c4bb85670e92) (w 0x4c45c89c30fe2 0x32c4cb806311ee 0x9442ea83a08093 0x17dc22180a31b36))) (q (q (w 0x134c26c86430882 0x26d416d85970b52 0x85c02485bd0b62 0x150c58f89a1128a) (w 0x17bc5d586a10ace 0x25dc3a489db0db6 0xcdc4e187f11646 0x22e411c8005064a)) (q (w 0x265c03188f70026 0x17444940498196 0x1b6c5a385431342 0x1fc459189770e92) (w 0x1419283371386 0x23dc00988b90472 0x4e065899700c6 0x4e0098049135d)))) (q (q (q (w 0x2512024c149039d 0xf3c1af892d0086 0x18c47b8965109a 0x1afa009c013000a) (w 0x239c7c583b9076e 0x447f89a10386 0x37c07783eb055e 0xcdc4eb80230466)) (q (w 0x141928965109a 0x23dc0098873136a 0x2a4c4cb842500c6 0x24b41d88a488087) (w 0x41af83cf128a 0x23dc00280430462 0x26bc009887300c6 0x18c47b83251cc6))) (q (q (w 0x10e0098873000a 0x24b41d281850001 0x23dc58f8945072a 0x4c439804300c6) (w 0x270c47f8b3880bb 0x3bc6cd89d704a6 0x15f4000864b0ca2 0xd7c02e89970386)) (q (w 0x26bc0218b1f128a 0x21cc002806311ee 0x13ac1a840438026 0x152c3a489a113b6) (w 0xc9421285c713fe 0x23dc1238997000a 0x26d4021864300c6 0x47a02ec01310e6))))) (q (q (q (q (w 0x17bc009887301de 0x32e021806311ee 0xcda02ec05d019d 0x141928cc50196) (w 0x17435087fb1416 0x4ca02ec06311ee 0x1742bc824700f6 0x14192801310e6)) (q (w 0x16021806311ee 0x3672009c1110001 0x2021c06705f6 0xbec3dd405d841a) (w 0x32e07e8ee480c7 0x1e2a067c6bd03c5 0xd0c082816f10de 0x18fc24f40d78962))) (q (q (w 0x3ec07485850bf6 0x356445484fd057e 0x138440788a30826 0x25cc68c878a8223) (w 0x44445984b101ae 0x1a943f889cf14ae 0x22b429f8567114e 0x157445740d789b6)) (q (w 0x1e2a06bc0cd01ae 0x1adc1ab81051f1a 0xebc1b28df90962 0x1af470583e5113a) (w 0x1fec4ea81e31c5a 0x148c03d88530d4a 0x13e463880050a86 0x44624f8399113e)))) (q (q (q (w 0x56c038800d10dd 0x3b4408981050f16 0x22bc1b280d70282 0x227470581e2801b) (w 0x1a843fd89d5001a 0x127c1cc889f019e 0x14088807b10a6 0x1174002400d98e2)) (q (w 0x2d8c4298553114e 0x34456853f084a 0x1af41d78f7080e3 0x18b40f18e2d0d6a) (w 0x148408480050afa 0x229c42981171e02 0x1c445785470a96 0x14fc00688ad084a))) (q (q (w 0x286c5974071893e 0x1c40f18e0b0ed2 0x30b442940cf893e 0x33c44e81e31896) (w 0x22b40668071093e 0x8d4364400d801a 0x341cc889e80e3 0x12ac12e400d98e2)) (q (w 0x35e0e08224819f 0x42617f827f1285 0x4460a485631c95 0x24fa089c23b1275) (w 0x24bc411888f0376 0x47e14f8932822b 0x4a60a48563181d 0x68a099ca8f11d1))))))) (q (q (q (q (q (q (w 0x4fe1d483990522 0x8b441781330221 0x36ba099c5810292 0x3ea20a5c2470a96) (w 0x2eca0acc42509b6 0x20920adc2250a9a 0x241c4848ef915aa 0x153404f416d91b6)) (q (w 0x241c480889d1df2 0x8f46ea416f91b6 0x5de4fd833082e7 0x5e6485855d1531) (w 0x76c15382af0299 0x60e133822a829b 0xb1415082a30de9 0x13f407d80e9036a))) (q (q (w 0x1cec3d28a4f1e3e 0x15342ff87c90f8e 0x1c207dc4e10826 0x1a642fb802909d2) (w 0x1c65e38af88053 0x61e07880ef11d5 0x63e47589d7120d 0x23920cbc5510f5d)) (q (w 0x2be20d3c8f11b86 0x22b20d5c1a7172e 0x295c0d588eb1bea 0x1fec3f88a0b139e) (w 0x6ae63f81870d4a 0x8920d9c5a904b5 0x6d62dc84d31f52 0x25a0dbc3e10b95)))) (q (q (q (w 0x164400241b984e6 0x6fe0a888e30377 0x6fc28c84a70b71 0x31fc275853f0b16) (w 0x14da0dfc15111c6 0x1f9c06981c18376 0x13ac70c82af03ba 0x14fc0df8425049a)) (q (w 0x34e63f815111c6 0x15f4328864b02b1 0x70e00a8154837f 0x1ee20e3c1390f59) (w 0x73616382c300f2 0x7320e7c2750c6d 0x8540c641cd982a 0x120e8c56700d2))) (q (q (w 0x136c68241d387a2 0xb244cd41d589da 0x23c20ecc9710a86 0x26b435e8d810732) (w 0x7761d884e483b7 0x76e4d681db124e 0x6da0f4c39f127d 0x27a44d7850f0446)) (q (w 0x3bcc1cd87431336 0x52400089911d0e 0x23c42a284250ac6 0x2c8c0ec893e83f7) (w 0x1d343f886bd0d4a 0x23c477980fd1386 0x81604f823083b3 0xbc408585bd0a7e))))) (q (q (q (q (w 0xc9428785cb0b22 0x76400081fb11e2 0x812085c9ad1322 0x4085899b0a86) (w 0x23c419289ad03b2 0x173a085c0051322 0xf3c16f41d985b2 0x1af442286a083f7)) (q (w 0x7ec4c88393040b 0x15da104c3df0386 0xa4a00dc8110036 0x2e3401686391902) (w 0x1bdc02088110aee 0x1af42a986a70fee 0x4040e1865b10ce 0x25ac1ef855f04da))) (q (q (w 0x8cc35f402d8412 0x2d1c746897b01e6 0xe4c0498325031e 0x2754483894d106a) (w 0x1af435387fb1416 0xb410484cd052e 0x1a9c00d896b0aa6 0x25ac2a982090d7a)) (q (w 0x89200dc3df0386 0x15744188049036e 0x179c00d88671216 0x6e00282090082) (w 0x1a0a016c2970411 0x1bdc01682bb091e 0x11c353865b0fee 0x6c4c684450a8e)))) (q (q (q (w 0x8240e186bd0082 0x76200dc96b07be 0xa0c79681f10e7a 0x282c39987311806) (w 0x29dc0ba87fb13aa 0xc3435e82390d42 0x253441a8393005b 0xf7c0e1896b03f6)) (q (w 0x89200dc01b115a 0x99c3e7805f13de 0x6c1048041161e 0x1702023c00507c2) (w 0x1184487820b0186 0x181c158846308ca 0x11fc27a85750f9e 0x179c1ef82df0d3a))) (q (q (w 0x19c400d8041161e 0x11e0028209008e 0x126104805f0035 0x1f3a049c4930411) (w 0x894023894f13de 0x10458780490126 0x241a00dc2090036 0x137404b86bb0236)) (q (w 0x11c32d884a808f 0x27a418686bd08fe 0x27043fb86f70fde 0x824020801b115a) (w 0x2c3414b4047800a 0x27043fd8a0b0412 0x35a024c01b115a 0x662049c5770532)))))) (q (q (q (q (q (w 0xca40e582d90156 0x138c75c8d810512 0x24c11c8a010882 0x1ccc0248921008e) (w 0x27043fd89d51416 0x1af400d88ad061a 0xe4c1ef81c30412 0x270c7ad828c8037)) (q (w 0xc943b2876713d2 0x12617f8730808f 0x143c35b8f83014d 0x24e1e888311b0a) (w 0x4dc053c0e71205 0x29dc57d80230466 0xaec35e83cd0e9a 0x24c1e781c3120e))) (q (q (w 0x8244a6883507be 0xe4c00282df0036 0x8cc1db80a68037 0x2dac40d40238046) (w 0x3b201ec03b007a 0x15f2049c01b00f6 0x166c35740a784de 0x29e05384c70336)) (q (w 0x57a055c1f70129 0xec01c8bed02fa 0x8c41e7895a8073 0xe417e874718a6) (w 0x200c69683fd14ee 0x275450586e114ae 0x18e435087fb0fe2 0x163435780190d7a)))) (q (q (q (w 0xf3c19840398156 0x1fec50582310002 0x1af40ca86a30077 0x163407686af0032) (w 0x117470740ab814e 0x2ac29f854b01a6 0x3b435780050072 0x54401cc0a70b1a)) (q (w 0x62053c07b0036 0x29a055c0a7060e 0x3bc0558a8d048e 0x34a055c10d03ee) (w 0x30e29f854b08e6 0x140618b431359 0x2ac0fb807b0036 0x35e35e89ac8157))) (q (q (w 0x6a055c0ab014d 0xc14002807b0186 0x35c4ac8841014e 0x30c1ce89268187) (w 0x62055c0ab0002 0x2ae05380ab040a 0x1ec00d82e701a5 0x164c00240c38156)) (q (w 0x30c5a180a681cf 0x131c31c825881e7 0x2ac71f810719a6 0x1ec00d85610186) (w 0x7dc00080a7000a 0x111200cc01901e6 0x29e013891f0a46 0x2ae47880ef03c9))))) (q (q (q (q (w 0x9bc24f819b11d1 0x3ce00a88f48187 0x3b5a080c4db0441 0x152c4fd41078c96) (w 0x1094099410d8662 0x1abc2b184c68237 0x237c0a5893a8267 0x23b46f4813682bf)) (q (w 0x81435e805511ba 0x190c076815f060e 0x5f633a883682eb 0x372a0c7c01b1271) (w 0x167453d411d823a 0x6de2b3894a8333 0x39d20ecc5670f05 0x10458741e586c6))) (q (q (w 0x82662081e283f7 0x2bf2105c54116b1 0x13bc148420d80fa 0x3fe1b580fe8423) (w 0xba10ac5431d85 0x64154402f82e2 0x87e1b98448843b 0x1b32110c6bd084d)) (q (w 0x6478442238a96 0x7ae23d81ea8453 0x15ba024c0190091 0x3154189422d8a9a) (w 0x8c675d8a16845f 0x284a01fc63d007d 0xf1c002423b8aae 0x93e22380048497)))) (q (q (q (w 0x12129c3d90009 0xf24002425587ae 0x96e1e5800484b3 0x1212fc3d50009) (w 0x19b4002426187a6 0x9fe1f0800484c7 0x12140c5950009 0x1ad400242838d72)) (q (w 0xa1e35b8004850b 0x2002c6b30009 0x1514000428d874a 0x610180008523) (w 0x6920d1c1a90345 0x6a404341a58352 0x4860d48120810f 0x121a101c1a90435))) (q (q (w 0x196c00241a98352 0x23400080a28437 0x190c10540018b7a 0x82c0a9845a8417) (w 0x104c2a7843d1996 0x190c59987c70df6 0x14121828682a7 0x90e2d182868417)) (q (w 0x13640644293875e 0xa7e32d82848533 0x25409b8f971229 0x355c20682cc8547) (w 0x932152c63903ae 0x1482126c4eb05d6 0xa12009c013021e 0xaa632d82a783a6)))))))) (q (q (q (q (w 0x82a0d2c1a50719 0x2afc6ab42ab81ce 0xa6c1bb42b18482 0x13b40eb81090586) (w 0x17143ed82710b12 0x15f421288d10c72 0x150c2a3818f1266 0x1ce43f886a50a7e)) (q (w 0x9c619f87491386 0x90411c8297127d 0x63a138c2710537 0x1ecc27589331646) (w 0x1a940dd853f0a6e 0xa6c19f89c30fe2 0x9c6138893b0282 0xa1c3d983af1585))) (q (q (w 0x2c8c49d89330376 0x275c4e187f10a86 0x3abc161429b8a7e 0x3b845cb83510d36) (w 0x103408482510a42 0x24fc6ab82a51e72 0x10942be8639015a 0x1a9429f829b031e)) (q (w 0x1b6c39c89db0fe2 0x23ec4eb87491386 0x6fa056c27b04e2 0x1aba0dfc4db1e02) (w 0xa12138c42503ae 0x23ec60781d30c5a 0xc942be8a85122a 0x9c432182b1064e)))) (q (q (q (w 0x148420681bf127e 0x2b406f8f01084a 0x8e404a41bf89b6 0xcdc1938e7084e3) (w 0x9c435087fb1416 0x16f40dd893a8537 0x252152c53f0a86 0x2454012893f0b8e)) (q (w 0xa6c1528b47064e 0x3f402e829104e2 0x250c05681bf031e 0x24ec22181ea804b) (w 0x34c2a8854b031e 0x217419a82411b5e 0x110c03740ad804a 0x15442a5818f1276))) (q (q (w 0x1be42e853f01a6 0x1b442808c591929 0x2be4605823f0d2e 0x63a0dfc80301ee) (w 0x208c22581bf0ada 0x282c1a0885d125e 0x1a943f889cf0ff6 0x18e4056893f00de)) (w 0xdfc27b004a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,999920078052245532),(1,122060287901856),(2,1949918),(4,128657491853445),(5,3984960646211910934573),(6,12148080680),(7,869296443176157224),(8,128657491853511),(9,972894630654976028),(10,14228562032),(12,4362510361),(13,14227767361),(14,60480052191273),(16,38688061490653927582375942),(17,89845346122521501250102351845067845705734),(18,7084238831126843924521),(19,100616656592982),(20,2531979736699030745747221341873534789745795189473496211462),(21,114912455409822),(22,279796514209966889955158728710),(23,529896673720650313291829190789),(24,267425576998862690459324809241),(26,6752319071829623316532),(27,14362927207),(28,959350287876137004),(29,1697982407401373721),(30,170436516552711),(31,28683330131901822056250829363964364395490173829124),(32,15369789542),(33,534854781291855228594036088977),(34,15772442726),(35,794822793451225012483469533237),(36,130870942632529593664610332),(38,37887379405293939354674200972111290504),(39,126033652970105136648265733),(42,508942495980642352),(43,9740205143287027277828),(44,837725059920863261),(45,13208693008427788386405),(46,10805780508),(47,125907840344166),(49,4381530368342878068671140659863688),(50,111225898279994890138263569),(55,69218087479350131847536704),(56,46732801245209),(61,5704785945),(62,1384560),(63,968384432145981542),(64,11364032074464669016093),(65,58337533818422737926160413),(66,70373106761760),(67,918811848412078109),(68,486444290999214116),(70,122060556402833),(71,933440945871217447602598813737),(72,4169419070404573896745),(73,14228324417),(74,360476),(75,130857051668582),(78,1071980969417031782),(79,396345907622551593),(80,106114751537196),(81,11678236816),(83,8449509606301105332326),(84,207996898847158477818741964804),(85,68915412996308743336730649),(86,58032424297644813273440297),(88,4645214075008741869164405338054711),(89,7120952148350193704998),(90,544758907139085297784979890212),(91,126940162754778232313184264),(92,1053962173868032201),(93,7379521881134630494280),(94,7047484991408358826129),(97,130306758049836),(98,999917329072070758),(101,11363649259700249534493),(102,1482780),(103,1067481769849790509),(104,8338910223697456857269),(105,13422501913),(106,90673605782064157847527453),(107,125352983429185),(109,36723818024672180601232050975320571933),(110,48932562763801),(112,84628054391811776824156179),(113,316946804609754388555121262616),(114,12544200349672429264915),(115,1827035),(117,169330495365139),(118,1245208),(121,14227996724),(122,513160432589508944064844662421438112931846),(125,1204377729752469441469861265517695359089090566),(127,7969817694243189366932),(128,990909029164687513),(129,15237492545575058890802),(131,130857656164522),(132,105556404969513),(133,8412670159695315918889),(134,8412553014974559264793),(135,14832803868),(136,128657693261910),(137,963886881375977558),(138,2542546319566219913970176979208757548199157780),(140,20737564737),(141,1053963823202533556),(142,959367338091946117),(143,954873085051469896),(144,7822230217109191819293),(146,98966247776308),(147,6287710403957730669167905689698308),(148,128657693081664),(149,11400574282943886172201),(153,15839609050),(154,7084238822330750910504),(155,1531932),(157,1062975420436652134),(158,130307497607315),(159,564567156693471053442960310427),(161,15237560097920202006547),(162,8191327258410162061456),(163,990862293544116265),(164,1810651),(165,3984951631315940515865),(166,8117526759219196526743),(167,963870386419851410),(169,279805582444985181619504914457),(170,12886376560),(171,111229920192631513396658217),(172,1053962173867983001),(173,8634058127776761315417),(174,111225898279991042317328425),(175,529896371894798570682038198297),(179,120960709206212),(180,130307899834470),(182,529902416745590882522540458029),(183,524947029810990517535419842605),(184,106115154387097),(185,3800484189480675549225),(186,529896371894996735665195376685),(187,8412553015524315078681),(188,7932928709695397634196),(189,8117540284313340420245),(190,8744716073121437098146),(191,1697886199597047828),(193,1017906985616826470),(194,382838407476518937),(195,954862078995406869),(199,14228652116),(200,2150123604822501335320604474130436),(202,15906676780),(203,117661971980313),(204,8117540287061851127940),(205,15906480172),(206,4169428086949274886189),(207,532374972204375226847826526361),(208,842202270329413653),(209,837756402512576541),(210,65893467774011899062140957),(211,7221379687042859955882811900461076),(212,864793395116482589),(213,4624914336662170423158638742052889),(214,102761941677051503249170459),(215,107598567364772951415431209),(217,990912328974467225),(218,70730351792736313047326804),(219,122059280818321),(220,1071980968410472550),(221,1827031),(223,71636271268031617684643881),(224,118761685926038),(225,14228652144),(226,11363577185613537116185),(227,68915523956032103062208612),(230,3345258796717257054352151905045356696500936710),(231,71939794188743396264575143),(232,905324690440093841),(233,12819325111),(234,120410818683028),(235,1067472971339661356),(236,968384433756758169),(237,8412165693312111845417),(238,4169256927073422123049),(239,7969952822025367494789),(241,917544),(242,824258248953847944),(244,125356473090112),(247,84628054247696038992486420),(249,15369609318),(253,125907571351654),(254,1053944579064422445),(255,19344510362924130062434310),(256,34154589667097418909786118),(257,7084274890716094791709),(258,508962287592579117),(259,10805829785),(260,8412670170691237486617),(261,15705292903),(262,504459789892771893),(263,990910678767501457),(264,8412706206641257095315),(265,7674714822310257369228),(266,576512435189096470),(267,12953329817),(268,12953329809),(269,1818735),(270,732918535865579577511902519321),(271,7933005281335832813721),(272,13577312605486631624745),(273,391847256133091353),(274,1053962173800874068),(275,797232802831663149),(276,1387214241903443993),(278,55531042054164),(279,841831266753556112111304949780),(280,465523227511554482182609400227833607036932),(285,999917329072070806),(289,1556575),(293,12953575607),(294,71637267518375069864337608),(295,16040452198),(297,12819292319),(298,12819292335),(300,12953575599),(301,12953575583),(302,1067481769849749549),(303,12819325087),(304,12819325103),(305,16040943791),(307,92919941062758),(309,96218610196582),(310,100616656707686),(311,15906725932),(313,100617059360870),(314,100067035119783),(315,11437373174605322534943),(316,819750800901554279),(318,8449577170192060063846),(319,16040943718),(320,1826975),(321,15973728446),(322,1949886),(323,1818814),(325,1414184712981143578),(326,1581084),(328,1810460),(329,778303),(331,15368765484),(332,7416383839136319111304),(335,1556591),(337,11364059096063171534876),(338,8117432171527561453632),(339,15973441719),(340,12550856815),(341,15705268327),(342,963863239258193974),(343,120960709206164),(345,62126769553453),(348,130307430506541),(351,12544195846072802246685),(352,933437923187670471466187038726),(357,13134590742768994656301),(361,97318054649901),(363,11806492703664504037405),(369,12819243169),(374,396349206358761513),(378,1026937276159164516),(379,122060220833990),(381,7969822190145161552008),(389,14456693229382109350876470473903882244),(395,999917328870744262),(398,131404458631321),(401,990910679036272800),(423,131407344418919),(425,98962019614745),(431,1581100),(450,959382731389051049),(452,7120952175841407049778),(457,14227767348),(459,977340499545727021),(481,11584965139944509423645),(487,1531948),(500,11806776483222217302064),(510,195720318328899),(512,131407545745511),(513,30529029805961730265759748),(514,108312768168068),(516,116009349562500),(517,810731501515186228),(520,977391632138117172),(522,973128469445673671771711619108),(526,11953868503918762827780),(527,11953940561512800755716),(528,396363501956268052),(530,1810645),(536,999917878022512785),(538,954875284611965060),(540,122060555944017),(545,118210990497894),(556,8191345279405808738501),(573,14564368585),(575,15168430299),(576,4169356020559546662960),(577,6641589058989466239028),(578,1693452421843918900),(581,68916667744251510149283926),(582,120407396073604),(587,578501293705707657331304016151721782935556),(589,911225423405762961281940586512),(591,1482796),(592,107605466447052119063502884),(593,508967237810921517),(594,126941195970631135958433804),(598,7416419872882348466278),(600,100617461899397),(604,7969898772232433442952),(605,34154847867463557793947673),(608,114912656949392),(610,886420685468335607199782781029),(611,15705260236),(615,828762948092698726),(616,454910296507842580),(617,14027432137),(618,2292162375397847256624197068423197),(619,14027432081),(620,14027399313),(621,14564368537),(625,1441214007528112173),(626,508942496181887017),(635,981902380739747986),(651,12618036868861838114889),(665,14967087321),(682,14564384981),(685,14564384969),(686,14564384921),(689,1810637),(691,14564270233),(696,128150638308093626264731674),(699,15839567974),(700,382835108740366361),(702,1933525),(707,4722762835375142838313),(708,14094196838),(709,14832804045),(716,14967087313),(718,117112149655684),(720,14966988961),(722,8032096675049588280127517135863814),(724,14967070935),(725,14832836817),(727,14967054545),(728,120960776274080),(732,122060556402896),(734,122060556402848),(735,122060556337312),(736,999920078052524192),(738,990909029500002437),(739,508962289136082989),(740,990906280721260697),(758,1067478471247413351),(774,1769972933713297474),(775,1751958535203815490),(783,3791507817615253964057754444230164371015368720),(787,7464832940408710992644651044175918),(794,16040419431),(804,12953436321),(815,153826074712310752356334116195437035700228),(820,262470491963644309505084358662),(823,1071980970558169190),(825,6287710403957583072697317876432900),(827,24482445096286304323436550),(828,14610105065593773359110),(831,3448960),(865,163424709428498568361369796612),(866,14499438098204019703812),(875,3726638666390345908244),(876,3449141),(878,3514653),(880,3547417),(888,71947061700092815725437019693559029766),(890,262470491963644302907209203716),(891,3481969),(906,11585104753182225391642),(921,3547433),(925,3547437),(926,119997251088368065889673222),(934,70372435599380),(940,3383611),(950,2629760),(953,1441214007527940128),(954,3252549),(959,100059182432284),(967,10920981423135710715909),(976,3449173),(978,3514709),(980,3383639),(992,38689352762729740462456840),(993,3449189),(1005,864780198695960640),(1014,4722875445158512795689),(1017,3088753),(1018,454911944567463981),(1022,576512435189096518),(1023,1053962173263855674),(1024,1396149973036736550),(1028,1933517),(1030,1396149973036736534),(1032,15369535590),(1034,15369650278),(1038,122060287877280),(1040,881516070650809631075870474260),(1057,130857252995174),(1077,59152836562757042627502148659313811462),(1079,828762947690086502),(1095,12147228730),(1108,7221379650771432484256134839115782),(1109,1053962173263708200),(1122,12617996333166656675859),(1124,7416419872882147139732),(1128,14295441555),(1140,1053962173263806516),(1154,1053962173263822902),(1157,11678261401),(1166,25233645653),(1170,6288106593133127773744091674107957),(1184,824258248953741414),(1187,279253417023684628),(1195,48382068686868),(1198,4624919286004033131535120814571565),(1201,7416419872882147139734),(1204,34155954888288459867660308),(1240,25233629209),(1247,13208377720165357772847),(1248,25233858625),(1249,3416373),(1250,508942495980625940),(1253,864796144299327633),(1255,3416405),(1258,3547457),(1259,169328482099220),(1261,3481957),(1268,3383607),(1270,3383655),(1271,15168397459),(1272,3088695),(1279,1387164214124494893),(1280,1387137825644060713),(1282,963880277393449032),(1285,3547445),(1286,10920927381589718278152),(1290,96718788444595698394177561),(1293,3449209),(1297,7896035226495579521170),(1305,855784545856987280),(1310,206716776669269),(1311,1693415588137443393),(1312,833258850064269364),(1313,13909259411126936551492),(1315,106115691372688),(1319,1531271707766587412),(1323,3416421),(1324,106114751733918),(1326,396363500144205853),(1329,279804977465557526442846486548),(1330,7084410014100092207265),(1331,50583374045204),(1334,1603338098971279396),(1337,828762948092846230),(1339,70373106647072),(1343,3088681),(1345,117110136389781),(1346,1679557),(1351,414379000178581533),(1354,48382203043876),(1369,8117540287063797440674),(1370,576509135177515040),(1373,999917878961684563),(1383,169328750534692),(1399,125909249728645),(1404,1387155418031357977),(1405,70372435599396),(1410,206716776554521),(1414,1387141124380270633),(1415,125909249630341),(1417,4169450597801995542573),(1418,1396148323769245737),(1421,855785096552456355),(1425,25233629257),(1431,206715770044481),(1434,32644797613767974040444964),(1441,508955140766933024),(1443,48382068801572),(1445,1612349146651205702),(1446,11437373172956055093273),(1453,32644723813298474989461524),(1457,990910129817165977),(1458,122060489269402),(1459,990910129817329812),(1483,1026913077574344741),(1485,905324141758062694),(1486,995414278663643334),(1488,855785096552505513),(1490,999917878961709203),(1493,454911944567463977),(1497,1053962173263970376),(1500,855784545856987238),(1508,10920720216006859235363),(1511,32644797613767974040477737),(1518,4722875438010412285993),(1527,12617996332616766644249),(1537,11806492703664705478697),(1543,1053962173263904832),(1544,1067479020399394868),(1546,90673421170501635002310673),(1550,13577744960948678787120),(1559,7896035226496586268824),(1561,13134568224772871004201),(1563,2941237),(1571,1603406269162233892),(1575,1387155418434150425),(1578,1531272257522393108),(1580,12544182333624451440660),(1584,1540282755446382614),(1588,1603340847750127651),(1590,84628054184644544429195281),(1605,7896030721796641939608),(1612,1603340297994346537),(1620,10478746006902391676948),(1623,4169428086949006385193),(1626,1026937276964839561),(1628,1387141124380139545),(1629,84628054184646193965113349),(1645,16040943836),(1648,125908310098083),(1649,15369650339),(1656,267425577478563626761878913092),(1661,12654880814114687041556),(1663,111225898279995991529103405),(1664,13134568225872584024105),(1668,3726571098101277630489),(1672,12617996333166656921670),(1674,4381530368342877992108847482986632),(1675,102762421305909871135760404),(1679,117110337872025),(1683,869295894494847109),(1686,13135468948546837192740),(1691,2616710645964741594417441083564102),(1698,990910679573217349),(1705,486445391383560228),(1708,12544240881519320178708),(1710,1783469987760504848),(1722,102770058438102021453553669),(1729,7121204404911619604625),(1735,7121253922514536276020),(1736,842274297670394025),(1742,4381530368342878032642343640907921),(1746,534854781291855219797137703048),(1751,486444290999230500),(1756,3984960646214125461545),(1767,810740296265924657),(1768,1071980970491044006),(1770,463926292661215268),(1771,1765455589251022864),(1777,4169428086948872208429),(1778,828759099802173449),(1779,3984960646211776692265),(1784,486444290798067748),(1786,1387137825308483604),(1788,100617461899412),(1797,11806425149670093676589),(1814,92363339210797),(1821,1697912589419700260),(1827,1053968221517553861),(1829,1053962173935091798),(1846,905319193217540233),(1849,1031444175731179717),(1859,1053967671761666148),(1862,11806492730053185953839),(1866,1062975421309165701),(1877,1540348726211158023),(1884,11806492703663564595232),(1893,500916914047733671641985367563558531039238),(1904,7859177755599434850368),(1913,1387155418165714973),(1916,102266795630643),(1917,8191327264457341788313),(1919,117110136447129),(1927,1531274456680013844),(1935,102762421305909871135793181),(1942,11806492730053185740817),(1943,1333157856262234119),(1947,99517144965253),(1966,56826565858344053000806811550511120400),(1968,968378385771700377),(1973,1387155418031357981),(1974,7416487432919978786868),(1977,1387155418031431685),(1988,12544200351321898524692),(1992,25233530905),(1995,1387164214527172653),(2003,1053961074356355220),(2007,576522879072837664),(2008,4722875425364686118937),(2013,68614657812426118185689251)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2455115 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9442e821d1285 0x1ccc0ca81eb9266 0x24fc03786a50ff6 0x9ec0128639015a) (w 0xf3c48a40ad837e 0x282c57c8c4f0472 0x21740c786a50ff6 0x6fe13d802500de)) (q (w 0x1f6c2ce89ef1ce5 0x48c47d886f0c12 0x684020816313ae 0x2520b1c0411d2a) (w 0x7ac0b189151972 0x1fec50586e10e66 0x4ec49980530d4a 0xdec42e806f037e))) (q (q (w 0x2b413d8335004a 0x15f4038818e80df 0x2b4037893f0482 0x702012c02510ba) (w 0xa52037c4eb0aaa 0x9941b58a7302d6 0x32d423a40719dc2 0x92c14340ad88da)) (q (w 0x1e840d383928277 0x18414741638f86 0x96c12c80a280c3 0x686196822282d7) (w 0x120d3c1bb05ed 0x290c35241bf8376 0x76c49f41c189c2 0x1ec00d41db921a)))) (q (q (q (w 0x9601288a083d7 0x87636c87c31a59 0xa056cb9d0159 0x23446d242398376) (w 0x11ec1b8811700da 0xf9418381e2847f 0x9c62aa824c84cb 0xa3e2798b0f0811)) (q (w 0x168c2c08cfb18c1 0x7440db85b101be 0xfea14ac4e10ace 0x93c113429b8496) (w 0x2832158c28507f6 0xad60298f9114fe 0x296215bc1bb050d 0x1aac1c142bb8502))) (q (q (w 0x66215ec6f50322 0x13ac2ab81df1f76 0x15741408efa8333 0xb16125828483bf) (w 0xd5a11cc55d0471 0x74c1ac42c984aa 0x22cc6fc81da859b 0x127c1ef81171dfe)) (q (w 0x286c2a586a6859f 0x7dc24f8eb90ed2 0x21b445980d7019a 0x78409f42d1859e) (w 0x3eec2d48b650476 0x146454184230d3a 0x266c2758b670aae 0x286c582897105a2))))) (q (q (q (q (w 0x127c4598eb90ed2 0x21b40fb842501ae 0x170209fc0cd059e 0x119423081e5029a) (w 0x69c0dd81671506 0x152c4cd82af00de 0x21b4212853f01a6 0x127a09fc13f059e)) (q (w 0xb3c43681f71686 0x4fe4d6813f019a 0xebc1ac8b1b038d 0x127c13d8f3704ca) (w 0x4fc17a836501ae 0x168c10a41c787be 0xebc1ac82870246 0x27540e388b30b0e))) (q (q (w 0x127c2a18a3d0ff6 0xbd41b2801b01ae 0x300a00dc3df027e 0x3d8445983af0eda) (w 0x127c00d899b004e 0xf7c09f82f501ae 0xec43b682648037 0xf7c00d890d03b6)) (q (w 0x249a00dc0d7093e 0xd2a00dc01b0732 0x152c09686a513e2 0x6e00d81e8827f) (w 0x25c20e3c0e70275 0x14fc2a682170646 0x1fc40c286a510da 0x6c4788ef31386)))) (q (q (q (w 0x48c4b141e18ac6 0x87c1d7894706e6 0x764486810b1166 0x3c3c4cd8b2312e2) (w 0x1d2c4e187a50fe2 0x6c47882170672 0x61443641d99322 0x160419380fd03b2)) (q (w 0xe543578927051a 0x15f44c8801b11e2 0x52410b81b283cb 0x18bc6e8809c83d3) (w 0x94412b81bb0cb6 0xc0c05986851d0e 0x26b415c84c90956 0x18e410b85b10b7a))) (q (q (w 0x2d1c29f81e50d5a 0x1d2437b8b97064e 0x23c41ca8927161a 0x2761af88b30036) (w 0xc0c342865b0589 0x85c2d889ad0992 0x14fc0f286ad0c72 0x1bdc5cb8327168e)) (q (w 0xe544938b0d0e92 0xd7c459801b11e2 0x69a04ec09d121a 0x266c12b82158886) (w 0x2a54069854b0166 0xd7c5cb83250216 0x6c478809d10da 0x266a059c9ad1166)))))) (q (q (q (q (q (w 0x27c2a5813b0376 0x24341ca8927064e 0x274436835f0166 0x27600d88b311e2) (w 0x316426587a10949 0x2ce2c28079081e 0x42e2ad81bb1249 0x107c17d80170241)) (q (w 0x293c03688c90ace 0x2c8c3b8899b12e2 0x1e943f8860f037e 0x160c2c286230c5a) (w 0x764743874b1386 0x13e407e81e11de6 0xd7c15c828d12b2 0xe54493832703ca))) (q (q (w 0x85c1b9801b11e2 0x5e04e8171121a 0x367452c816b07f5 0x23442de81bb0502) (w 0x85c00b899109b6 0x1ab404e817106e6 0x614478401783ca 0xe54493828d0036)) (q (w 0x2aa04ec01710da 0x2e2055c01b01a6 0x266c27581bf0c5a 0x6c47880ab021a) (w 0x4344cd40ab8572 0x2ac486813b0376 0x5c436809d1322 0xa341af801b11e2)))) (q (q (q (w 0x249a00bc1e5072a 0x5c49f89c5079e 0x6c47880fd135a 0xd3c5dc409d812a) (w 0x16f410381a28157 0x13b4073857f021b 0xf3c137819b1d0e 0x109426d88d10afa)) (q (w 0x64436809d1322 0x5c49f801b11e2 0x5ec290409d812a 0x1e620bdc4af0956) (w 0x1bdc0fc849b0e7a 0x29dc32d8a0b0092 0xb415387fb0fee 0x256442081db1382))) (q (q (w 0x2744d6830711e2 0x5c49f801b01ae 0x1d340118afa805b 0x11a010ca770042) (w 0xebc13084e31216 0x9fc0228285012e 0x256442080208047 0x2744d6830711e2)) (q (w 0x5c49f801b01ae 0x4e40d24021826e 0xb3404c863501ce 0xdac5198bb9050e) (w 0x8448681d3054e 0x21b401688b3026e 0x24fc00d88f10032 0x21041004021802e))))) (q (q (q (q (w 0x6c4d688f112b2 0x844938017127e 0xfc3558668805b 0x132c26686770c7a) (w 0x2324344868312e2 0x8cc142836b0cb6 0xecc1da88b3048a 0x138c5008acf075e)) (q (w 0x1d644ea8a0b0dee 0x1fbc3fd87f701be 0x29dc35089c503da 0x6443689591082) (w 0x35c04e89ad060e 0x23c40108927064e 0x24fc016890d0036 0x7413f4017802e))) (q (q (w 0x504037401b8cb6 0xb6127890a8043 0x92c1b38ba10c91 0x11e1d7829e807f) (w 0x126178825f0145 0x38a04cc24f0145 0x2d1a04ec6bd061a 0x104c2a68b231c76)) (q (w 0x196c11040d78482 0x6ec00181bf0992 0xa942e3801681c7 0x33446f805d0522) (w 0x16c420888e48273 0x1f8c0ae84c91be2 0x4e410286bd0cfe 0x17427c81c30c86)))) (q (q (q (w 0xa440668017047a 0x237c50582a28283 0x10342ff809d0f92 0x63c32184db0026) (w 0x544066814102aa 0x4e00b8095047a 0x78c06682051135 0x5c04a80131142)) (q (w 0x354c63482308027 0x5060448578813b 0xa1c2ad82f10001 0xad40dd81bf1266) (w 0x4244a1864302be 0x4c42e8291019a 0xad2000c017012a 0x2440aa415d85fe))) (q (q (w 0x3b4066807b002e 0x60008013012a 0x64048c00d1135 0x4c00088a110a6) (w 0xc129802a8003 0x375448588fb1266 0x196c13f8263003a 0x6ec2ae81bf050e)) (q (w 0x4a40c78a8f1276 0x4e1208581084a 0x6fc2de831d050d 0x9044ab402b8376) (w 0x150c015893a8347 0x134449981a30ace 0x696009824101fa 0x35460a8d5d0d09))))))) (q (q (q (q (q (q (w 0xaa439e85470212 0x23ec505893b03ae 0x1f2427584ed00b2 0x340405a8327064a) (w 0x1f8c39b85d71bce 0x18e410e80251b5e 0x6940c784db0afa 0x90449788230026)) (q (w 0x68a009c94311be 0x4ac01240b58aa2 0x63c2be86390452 0x4c07680ef016a) (w 0x6fa009c8df0482 0x23ec2c580110036 0x7540108b63034e 0x48c55d4011822e))) (q (q (w 0x1b844e7816109fe 0x80a00dc7fb0fe2 0x189a010c5bd011a 0x1f5c02b808b015e) (w 0x3a47c4408b8dca 0x22c20a86c50b06 0x32642ff8c69003e 0x273c52b86f70512)) (q (w 0x1fec3f887f70e66 0x150c3528df11b72 0x67a00fc643047a 0x24cc47d836504a6) (w 0x9fc4858173166a 0xac143812905e2 0x24ec0dd855d037e 0x24bc4118151003e)))) (q (q (q (w 0x127c3218109047a 0x375c342408b9286 0x1bdc0478c6d082a 0x1fdc07a86e114ae) (w 0x26c42c187fb0fe2 0x2246dc803114ce 0x3c436b84190c86 0x82044c551047a)) (q (w 0x9fc29d812903ce 0x6fc221855b050e 0x24cc044893b0376 0x3b42a880311b72) (w 0x8f449788230116 0x250c24f86430212 0x1b1435581428043 0x644372828b0c1a))) (q (q (w 0x1e4150854700ae 0xa2435283af00ee 0xa1460a82c70586 0x1d6439d87330fe2) (w 0x1f2452b86230c5a 0x137c2ff8fa70f7e 0x24ec28d840d150a 0x4426d81170202)) (q (w 0x8f4497882302a2 0x250c24f86430212 0x63c44784250afa 0x1dd42d240118042) (w 0xa74349841d0462 0x32642ff84a118d2 0x3054161878f1866 0x1ea439d873314ae))))) (q (q (q (q (w 0x1a943f787fb0fe2 0x24ec4ae854b056a 0x190c11e892f1046 0x11641264031802e) (w 0x6ec0d3855502ce 0x223c00880ed0062 0x840c7857d084a 0x4c4a1849f0212)) (q (w 0x28a008c0170002 0xa1c0db824f04a6 0x35c4b64013800a 0x9047b5402191da) (w 0x7040d887728063 0xc447284131a2e 0x1fc44ea8a0b139e 0x150c27089c10ff6))) (q (q (w 0x860c780210386 0x270c3f889c10385 0x16c2018c18f0062 0x7b42b38057815a) (w 0x1ff4264843b0ee6 0xa1c32d85a30442 0x275437b83af050a 0x1af43fd87f70902)) (q (w 0x23b40798a3f1b9e 0x5c00080210062 0x1a82010c011031e 0xbc448580e30fe6) (w 0x3cc0df82870d7a 0x840dd855d0062 0x8600b80110002 0x732018c4d304b9)))) (q (q (q (w 0x1f244f4873b04ee 0x1de19682ff0f7e 0x300c03cc3af0509 0x128c33f865b0ed2) (w 0x5435e8017093e 0x1ec07680210022 0x86a010c011031e 0x18e4061868301ce)) (q (w 0x1bdc212857d028e 0x1af44e087ed0fee 0x840aa84f9061a 0x30a044c0170022) (w 0x13e435e857d0fda 0x22e08b81d5066a 0x1efc03b87590785 0xec4196823d0bfe))) (q (q (w 0x18e4061899f081a 0x21245b181011256 0x10941cc857d12c2 0x22c08b81d5066a) (w 0x400880210112 0x37e44884077802e 0x22408b808b00ee 0x1de0108011002e)) (q (w 0x23d44ea86bd1429 0x641a984850ff6 0x125c3b5401981da 0xfb402880530096) (w 0x190c17f823d0f82 0x127c00c404b8d7a 0x14603b80110002 0x12842ff8c690151)))))) (q (q (q (q (q (w 0x1cec52b8cbb01c2 0x1a943fd87f10dc2 0x7dc4cf815d0a96 0x14e42482ff047a) (w 0x155412681990d39 0x18e415c805309d6 0x7dc02584250afa 0x14400b84f901da)) (q (w 0x4401080770032 0xf3c44f40118002 0x3444d80fd138a 0x39c455401983c6) (w 0x15f4137819b050e 0x1bc400c83af031e 0x3444d86a10ff6 0x228c00081e30d7a))) (q (q (w 0x5c00888a1101e 0x228410280908003 0x400b801103c6 0x4613482c88003) (w 0x127c46f854314b9 0x184461b8ef28033 0x6dc05181df0876 0x9fc2eb822d1266)) (q (w 0xac32d82f10252 0x6ec2ae81bf050e 0x3f400b80191276 0x6624f88df012a) (w 0x75c13782ab1735 0x160420989330d5e 0x13842a18a8f0842 0x3f400c88fb026a)))) (q (q (q (w 0x5c000827b012a 0x1a9200cc49f11be 0x6442e85510076 0x6624f88df031e) (w 0x109426d88d10219 0x217406e81768043 0x75c0738b650042 0x6404a857d079e)) (q (w 0x4e400cc49f11be 0x22a201dc00100fa 0x2c8c3f889cf14ae 0x24ec623810a8097) (w 0x1d242a189e913b6 0x32c3fa800b0e86 0x79c4b1400b848e 0xa1c1788a6507b6))) (q (q (w 0x132028c1bb037e 0x48c4b181890b42 0x168c68885290876 0x136270806d0ace) (w 0x4a406d827f0009 0x974316800480a7 0x14c35785b90956 0x1a943f787a9009a)) (q (w 0xe64028893b0a86 0x159c00588df1482 0x190c01d804b1266 0x5c497882300fa) (w 0x23ec0c780010032 0x1466d820a8017 0x237c026801300a6 0x1fec3d48a0b0196))))) (q (q (q (q (w 0x12c35289330fde 0x150c01d807d0c86 0x208c005836b004e 0x400c8017125e) (w 0x124143400b831e 0x51201dc1bb037e 0x158c1788a651396 0x157401581bf050e)) (q (w 0x91c26a40498376 0xb0469b869e80a7 0xa1a03bc54d087a 0x27a44068089875e) (w 0x22e19289ff0e86 0x5c00080191482 0x2c03781230376 0x6ec04588de811f))) (q (q (w 0x22e49d806f0246 0x23c0458d1f0015 0x23ec00580191276 0x1fd446f408b802e) (w 0x22c2a380171dfe 0x2c00c80011266 0x99c0b4408f91f6 0x5ec12e87db1bc6)) (q (w 0x15f4468807d0b8a 0x23ec19284db084a 0x290400c800b011e 0x12b2048c0170002) (w 0x1f42e287db1bc6 0x23ec192842511a2 0x2a411f88de8153 0x23c04585230122)))) (q (q (q (w 0x2c0008019002e 0x26c12a8a328117 0x136c045807101fe 0x332005c0010016) (w 0x237a038c22d01e2 0x295c038807d0596 0x1c62098f910fe2 0x100c0fa89bf0c3d)) (q (w 0x3e2400d862304fe 0x208c2c0812901ca 0x1fc44e787ef13da 0x26c43fd86e103de) (w 0x6e0dd80f10aa2 0x6c1cc8a650b79 0x156c0df828705e2 0x16fa00dc8fb0376))) (q (q (w 0x7b431186af0062 0x5842d1822f0b02 0x4b42708bef14ce 0x1c4499801b1276) (w 0x7bc3f787a90002 0x106c20c87fb0dc2 0x190c2a88a571042 0x26c43f889cf0032)) (q (w 0x2c42e80f111f6 0x91c0e2401b802e 0x237c00d80cc8063 0x26c43fd8a0b0062) (w 0x400b818f00fa 0x23ec005885d0032 0x1554062824c8037 0x237c0ba819d0376)))))))) (q (q (q (q (q (q (q (w 0x4dc066807d122a 0x6400080170afa 0x6c087800b11f6 0xc240fa80b68063) (w 0x19e4228844d00ea 0x1a3c34980290bea 0x1ea409685290a5a 0xebc1218029865a)) (q (w 0x223c52b832d0446 0x24ec3f787f11436 0x34c1388f9102be 0x6449788231266) (w 0xc447d800b10ba 0x6c2be8639084a 0xc600b800100fa 0x2acc318862f0455))) (q (q (w 0x168c29484df0172 0x4b42a5847b084a 0x1c642e88fb1276 0xa0c03ac62d0369) (w 0xebc12887a900e2 0x1a94111813f0fde 0x24ec447854b065a 0x13e447d885d02be)) (q (w 0x11ec2be8639084a 0x69c22c816680e3 0xc423d80710376 0x5c212857d0572) (w 0x6e00d800b0032 0x190c46f82470281 0x63c2a8807d019a 0x217400c8001002e)))) (q (q (q (w 0x85449940318016 0x237c684819d02be 0x33403e8639122a 0x400b857d026e) (w 0xc4005885d0032 0x103403584b88063 0x175c0a98cf11266 0x28c091843b1282)) (q (w 0xa042998c611a22 0x138432185510b46 0x1c62c083630022 0x1a741ad80d91445) (w 0x1432d863300b6 0x1e743d489ed00e2 0xd8c2c081291e1e 0x217403e864302be))) (q (q (w 0x9b4617405b9276 0x133a038c36302a6 0x17b4068408b86c6 0x322c14080a30116) (w 0x16fa045c3630022 0x9b426c808f817a 0x1412984010146 0x1c4499808b050e)) (q (w 0x4402d86af0572 0x3c40af893b06c6 0x63c03e864310ba 0x64005801b0062) (w 0x1312008c0170002 0xc3ce82e313da 0x156c03584d909fe 0x45434e893309be))))) (q (q (q (q (w 0x4a4311827f0c66 0x196c07885510b02 0x6fc17882530146 0x24540c288df06c6) (w 0x440dd828703a6 0x2c018818f10ba 0x6c00080170032 0x9b4255808e80b7)) (q (w 0x1abc316840104ba 0x61446f836300b6 0x74c12989150146 0x6ec0df828705e2) (w 0x64000818f0022 0xc400d800b10ba 0x5f410887da8023 0x57c08e83851916))) (q (q (w 0x5c31c842510ba 0x6fc03a824c8063 0xae401881bb0aaa 0x4427c84250afa) (w 0x6c00580190002 0x159c68a89628017 0x3bcc04a401180da 0x1af435087fb1416)) (q (w 0x6e07385be8033 0x3f44e283cf11f1 0x23b200cc019012a 0x1aac38a4031893e) (w 0x40c0428669035a 0x237419683b105ae 0x23847468f2d079e 0x3c7c3fd89d50eb2)))) (q (q (q (w 0x3aac27087f1139e 0x1af434f87ef0f52 0x403e80310a86 0x127c005818f002e) (w 0x63c03e8019012a 0x236a018c0010016 0x1f400c8031093e 0x66000800b031e)) (q (w 0x1fec40d88fd0de1 0x1af407e86a10e9a 0x1261e780488063 0xdc421d8b4b1ed9) (w 0xec051805103be 0x1fbc4f68049036e 0xa1c178865b0a46 0xc44e081bb037e))) (q (q (w 0xa1c01583af0522 0x3b400c81bb0aba 0x2c00b818f00f6 0xa9a00cc00100fa) (w 0x188c6c881d30156 0x315411b86f500b2 0x3f47b58583138a 0x35d404a8a8f1e3e)) (q (w 0x282c4e78eab01d6 0x1fbc3fd87f10f52 0x13842a180350d3e 0xdac013849f0a46) (w 0x3b400b86bd0032 0x1f4005818f00f6 0x3c7c43540198002 0x273c52b8d59057e)))))) (q (q (q (q (q (w 0x9e2a0841309c2 0xc647683991245 0x196c18380790901 0x27043fb86f719fe) (w 0x275470580310d7a 0x1f410289c10ff6 0x1dfc0138900806b 0x250428b80ba8077)) (q (w 0x142d18c610246 0xa0a01dc4e10076 0x1342b3800307d2 0x196c24183710076) (w 0x3aac3458cff0992 0x1fdc3d489d50dee 0x1a7c3f787fb0fe2 0x3b401a82ad0a86))) (q (q (w 0xc1c321818f00f6 0x6400582050d7a 0xd6000807d002e 0x6ec14383af0565) (w 0x403e8019006a 0x845b240198016 0x33fa010c15901ce 0x275437b83e5008e)) (q (w 0x49424287fb0fee 0x81446e80550906 0x25409b80cd060e 0x8201ac07d0d7a) (w 0x15f40cd826f079e 0x275404483e68043 0x7dc07384850ff6 0x3b401c84c706a6)))) (q (q (q (w 0x127c137819b0042 0x30742d840218afa 0x3ebc3fb81ed0dee 0x136c18386bd1382) (w 0x3b201cc07d084a 0xd401080391f62 0x15f403e86390d7a 0x5c000800b0032)) (q (w 0x2e05f80628003 0x6ec037814d0b79 0x5ac15840198aaa 0xd626c85c88043) (w 0xa1201cc0e711d1 0x10c4069403b84fe 0x156c21840478a7e 0x17dc349809c8093))) (q (q (w 0xc0c321878f056a 0x1ccc3f787a9047a 0x1a943f88a570ff6 0xdcc021404d8a96) (w 0x21a447683970087 0x83c06940518432 0x16446e40558a7e 0xbc25a808680b3)) (q (w 0x16e10c82130b7e 0x7fa031cde502c9 0x1cc2c081bd0392 0x39b426c80c90b62) (w 0x1b7429f896d162a 0x2d1c268894713d2 0x90407e87430e96 0x22bc41c88ed0102))))) (q (q (q (q (w 0x1641968151014a 0x16c407c8ca880db 0x39b426c86c30192 0x25ac097813103fe) (w 0x151c1a48347162a 0x2eac4f486dd0a7e 0x253404087430e96 0x22b41c9898d106a)) (q (w 0x1be1968151014a 0x25ac1208547168d 0x1c64568393131a 0x1ce4958caf113d) (w 0x3e657819d001d 0x1cc007820d01e5 0x1ce1f78000801f 0x203ac281050d))) (q (q (w 0x158c08d407986be 0x3240c085b08103 0x1abc26384b709ae 0xec12780810146) (w 0xa0410b8079001e 0xe541b783f501ce 0x5c0008073050a 0x5ec316825c801f)) (q (w 0x21626d857d084a 0x214007839502d9 0xdbc0398079050a 0x3e03982870002) (w 0xadc007839f06f1 0x3ca007c00100e6 0x2b40d586430412 0x92c15b8017006e)))) (q (q (q (w 0x4ec2cc853300f2 0xec04040738002 0x412582b700e6 0x1344764073884a) (w 0x226c470808591ea 0x1a943fd8a0b1f2e 0x226a044c017032e 0x3e5c042c3fd010a)) (q (w 0x1fec3f88a0b14ae 0x12ac2d8853f0d4a 0x15f431c862d04ba 0xfdc02c80730112) (w 0x168c03c828d072a 0xb141b082b701da 0x3c12583690276 0x23b2007c001002e))) (q (q (w 0x171c045c8db0342 0x2464b4827e811f 0x2567cb814b1245 0x282c04a808b11b9) (w 0x190c0cb86a50ff6 0x1d452c408b80fa 0x3184081822e80eb 0xcb41de812d09c2)) (q (w 0x23b41c987a9139e 0x171c3f787f111b6 0x61c04581970d4a 0x3b41b3836d00fa) (w 0xa34041807906e6 0xe5400b800f04f6 0x25600083ef056e 0x14fc26384ab0b61))))))) (q (q (q (q (q (q (w 0x26e0ce85c70076 0x23942fa847b1a89 0x14a401484df0d26 0x4b440b88e10c86) (w 0x18b406740298f52 0xa42d182830b7e 0x1fbc3f88a1b14ae 0x49447686a50342)) (q (w 0x109415c809b11b6 0x20c15b80950afa 0xa341ca83ef07ee 0xdcc1b380ed00f2) (w 0x3c13d807d06da 0x23d2007c001002e 0x226c4708817003e 0x159c3fa848b00e2))) (q (q (w 0x5b4196800b0a7e 0x1641798219001e 0x3b400080a1002e 0x410c80ed0472) (w 0x6842454029818e 0x7a03cc19702da 0x238440b88f50606 0x1604037806d151e)) (q (w 0x7e0b680ed00b2 0x1b65a380d71409 0x23d46c7804b11c9 0x1c403688e1102e) (w 0xf7c11e801f006a 0xd7c0b6832d01da 0xe541cf828d00b2 0x22bc2a185c6803f)))) (q (q (q (w 0x7c0f1889b115a 0x62a00fc39f06be 0x23442d8814f0182 0x3b400f84db084a) (w 0x251c00e889a803f 0x131c09180df04fe 0x10940c5818d02de 0x2074015865b0182)) (q (w 0x15740df81b70006 0x3b400f81e90376 0xe1cf839506be 0x122c0d0814b11b5) (w 0x15f4212863900aa 0x49a00ec01700f2 0x238446d88f50f1e 0x282c3998cb91136))) (q (q (w 0x1a943f787fb13d2 0xc00e81bb008e 0x9641f983f1014a 0xebc125825b02d6) (w 0xa3402c835f001e 0x5c0008395073e 0xcb41c4820c8007 0xe541cf828d00b2)) (q (w 0x23d46c78bce803b 0x5b4010801d1136 0xe54146835f0052 0xbcc1cf8017056e) (w 0xc076821707f6 0xa1200ec001001e 0x136c00580a305ca 0x85c1fd82d3003a))))) (q (q (q (q (w 0xadc1af800f01da 0x222005c0010006 0xa3402c835f0486 0x5c00182b7072a) (w 0x760058001073e 0xadc04d814b133d 0x90c026401f8c72 0x226c47088f511da)) (q (w 0xc15b835f002e 0x86000800b073e 0x674014c24f0509 0x52c00f899f0c92) (w 0x109431c82b90042 0xd7c005801d0afa 0xe541cf828d00b2 0x400182b7002e))) (q (q (w 0x136c21285b08017 0x15c2278974803b 0xdc1c48b4b14da 0x276c2d880810076) (w 0x1d0c3a4853f13da 0xc15b8f97168e 0xb9405180c70cb6 0xa6c09d8281058a)) (q (w 0xd7c123800f0016 0xe7c1468059064e 0x7e00b8001072a 0x48c03b829511c9) (w 0x14cc474818b0076 0x150c47a88170ac6 0x15c2010c2b711da 0x276c2c186ab0326)))) (q (q (q (w 0xd447281af01f6 0xe4c11e84e10042 0x205c47a8d8f11da 0xd7c00f889b11c2) (w 0xe541cf828d00b2 0x71c00182b7002e 0x28c05f80c70b46 0x4ec14082c505ca)) (q (w 0x2c00082170536 0x28c063801d001e 0x3c10b829b05ca 0x2c09d8281058a) (w 0x32e4042401d8002 0x1fec3f88a0b14ae 0x28c02a86390d4a 0xbbc039857d0c92))) (q (q (w 0x7407683570112 0x4ec16285a30502 0x16400182b70016 0xe7c1af828d072a) (w 0xe0078001002e 0x1fd448380531201 0x10c00880510a7e 0x2e321821702e2)) (q (w 0x207406f8091098d 0x6ec2ae8179037e 0xd7c03e800b03d2 0xe7c1468059042e) (w 0x5ac12d80ed072a 0x14cc02d400b84b2 0x5c410b80430b56 0x9242ec82bc803b)))))) (q (q (q (q (q (w 0x298c5ad875b046a 0x21c06f849502c6 0x324091802f1b06 0x168c2d788c518c2) (w 0x236c19688e100ce 0x5c410b80430a7e 0x205c47280270f56 0x7e00b83930c86)) (q (w 0x135c13f825d0d5d 0x7400f805b000a 0x4402888e500ee 0x1f410b835f0c86) (w 0x5c41ca828d00b2 0x5ac12d83af01da 0xe4c1cf881707e2 0x5c00780030016))) (q (q (w 0x9e413f401d8002 0x484474800700c2 0x2e940bc81bf103a 0x740f481bb0aba) (w 0xe7c12c83f10016 0x3b410b8171051a 0x5c000800f0006 0x2e03a83fa800f)) (q (w 0x3b40078217000e 0x1302003c0010006 0xa040dd80110086 0x10942d884ab0b7a) (w 0x85c00384db0afa 0x3c00080ed02e2 0x12447240078006 0x238440b83930096)))) (q (q (q (w 0x22c0dd80470b8e 0xa341cf83af02d6 0x1f41af8643072a 0xaec14d40118016) (w 0x4400b401d8276 0x3c001801d000e 0x15404740118002 0xd7c03e83af02d6)) (q (w 0x5c1ca828d00b2 0xc00e8019073e 0x1c0a88425001e 0x400580010022) (w 0x18a005c003001e 0x4fc3fd82510dc2 0x23b419686a5025a 0xa40ce88db024a))) (q (q (w 0xfc1f983f9056e 0x54400581ed0c92 0x1c1af839500b2 0xc03e839f051a) (w 0x600b8001001e 0x25a001c78f0ce5 0xc2a003c04504fe 0x13042df400b825e)) (q (w 0x462f18000801f 0x200bc6050001 0x10b400040198ca2 0x7e3258000803b) (w 0x2010caef0001 0x338400040279822 0xae72380008053 0x2017c6070001))))) (q (q (q (q (w 0x15dc00040359022 0xfe0f98000806f 0x2020c0410001 0x17c00040439086) (w 0x11e5878000808b 0x2024c27d0001 0x338c000404b902a 0x14609e8000809b)) (q (w 0x2029c1fb0001 0x6540004055852e 0x1660ab800080af 0x202dc0b10001) (w 0x41c000405f814e 0x6147800080c3 0x13b44f7804d0809 0xdc01a801f0056))) (q (q (w 0x131a010c0410042 0x10a015c019003e 0x12a021c24f04d6 0x418b404d89e2) (w 0x602081bb0886 0x262031c40b11bd 0x6ec33781df036e 0x19e02088ed1eda)) (q (w 0x9fc13781cf000d 0x1fc000406d8082 0x2d341498bee8003 0x131a037c9e90f52) (w 0x1c6143803b01ce 0x11c043806b0531 0x123427a804a808f 0x7c26383ef1a4e)))) (q (q (q (w 0x29640238029002e 0x1924038825b02d6 0x840208043007e 0xa014c28d06be) (w 0x1fbc3fd89e90e66 0x52400d40039362 0x86426c80370056 0x6e022807102d6)) (q (w 0x1c01fc1e9098d 0x294005825111da 0xebc0b58349068e 0xcb440b88e100e2) (w 0x2374014889b162a 0x11600c88088017 0x13c0768bc90015 0x1fc400189e90e66))) (q (q (w 0x2c8c19687ef0ff6 0x226c47288dd0606 0x8447580f311c2 0xebc014828d06be) (w 0x114038816b014a 0x6fc13f84c68007 0x151c076898d03d2 0x26544b5809f0976)) (q (w 0xa40228021115a 0x2e1af828d1df2 0x150c003803f12d9 0x26c4352825110c6) (w 0x27a43f888011646 0x2c77987431386 0x1c41d7828d0006 0x6c1ca816f008a))))))))) (q (q (q (q (q (q (w 0xe010835f0052 0x1ea414385a31eb9 0x2e1d783b703f2 0x28fc2408ab50fde) (w 0x1af418384e10a86 0x840c788df0062 0x1bc089401b80aa 0x16f2014c18f01da)) (q (w 0x8c0888e4b01ce 0x242c0e180451276 0x4dc77987430052 0x841928055031e) (w 0xa42b3891d0086 0x3bcc3a189c30fe2 0x70c0c7801b064a 0x112c09b837d0042))) (q (q (w 0xebc038401b8002 0x23ec48483070902 0x63c02280010036 0x602a80210386) (w 0x52407384391625 0x2394013890b0a9a 0x6e31c88df00c6 0x242c0a481b312d9)) (q (w 0x24cc08f8bb3147e 0x70c0c780451646 0x7c432f86828047 0x15342b580b300ca) (w 0xca435e830707da 0x23ec48089050d2e 0xce40758f7311fa 0x282c37b803d1de6)))) (q (q (q (w 0x1fec3fb89e913aa 0x6c07e80230fde 0x400b8639003e 0x70c0c780450082) (w 0x4dc02180550042 0x130423480348003 0x131c0a485bf0b7a 0x2994140800504fe)) (q (w 0x403883db1396 0x1202000c0450086 0x1fbc27085430016 0x1af44e0806714ee) (w 0x226c46f80630606 0x112c010818f11b6 0x6e07e874c8017 0x6c44e81191be9))) (q (q (w 0x6e07e80250d7a 0x2e010818f0016 0xebc143803b0071 0x239435e854d17ba) (w 0x840c7889b11be 0x4dc005801b0047 0x70c0c78045079e 0x19a00dc0010042)) (q (w 0x237c031830d0902 0x840e1818f1136 0x1abc0a48132804f 0x16f2014c05700da) (w 0x24c073856700ba 0x1abc00f8025098e 0x70c013800b0522 0xa40228071075e))))) (q (q (q (q (w 0x2e01080030002 0x9e44d84e511bd 0x24c073805d0b7d 0x1abc00f8025098e) (w 0x6a402280210522 0xa400584c1004e 0x6c03883af1396 0x11400181c30002)) (q (w 0x1040c140018042 0x2e4f780508007 0xa1c4e58a65001d 0x14c004814901ce) (w 0x7f4001800b080a 0x6400f80430732 0x10402a8037006a 0x162001c001073e))) (q (q (w 0x1a8432d87f70dee 0x39c02d86af000a 0x182004c3990292 0x1e13f800704ea) (w 0x23ec4508009181d 0xb40024009808a 0x160a480e70b7a 0x14fc00683af17b9)) (q (w 0x1af40738005050e 0x1ffa005c021002a 0x2c455890503ba 0x1c004807b01da) (w 0xc24f80450732 0x400a839f031e 0x93c0dc40018042 0x2e6c02f40038082)))) (q (q (q (w 0x26202802e800f 0x12c01b84f500a1 0x1ffc0c282248017 0x71c1ca804511d2) (w 0x84146824b0076 0xd2006c00101da 0x12c26f8421081a 0x63c46f855101ee)) (q (w 0x8404980ed001a 0x9cc1728096801b 0x10452383fb044e 0x11dc0198120801f) (w 0x3c03484d903a2 0xd7c00582170ace 0x3e1b480070042 0xb1413f81c711d1))) (q (q (w 0x5fc5914015808a 0x6607e891b113e 0x22ac3ff815b05d9 0x54162827f038e) (w 0xe54007835f008a 0x340038021051a 0x7423b400f8002 0x39b4051800909b2)) (q (w 0x4c27b82810b12 0x159c0248003000a 0x3401080410016 0x3b2c55a40038002) (w 0x18e460183b3076a 0x1bdc09b86af11ba 0x1af43fd87f713aa 0x153414880f3165e)))))) (q (q (q (q (w 0x237c44d88e505fe 0x3b2a004c18f102e 0x3cbc34182dd0396 0x275439986f709c6) (w 0x29dc35087fb0fee 0x18e40128e2d0d7a 0x240e182910d5e 0x3400381510042)) (q (w 0xc02a800f0002 0x3cc02280228013 0x74c038400b8042 0x70c4e280450032) (w 0x2400580fd004a 0x3c0c780550006 0x4010800d000e 0x1082003c0cd0007))) (q (q (w 0x63c076855101e2 0x1427b40098042 0x159c0248df9020a 0x1c017840d0012) (w 0x137c1cf80210082 0x1600080030096 0x15a42dc808d0981 0x1abc015804d08fe)) (q (w 0x1040108005008a 0x9fc0df8112800f 0x1c2c0812914ce 0x63c07681eb01e2) (w 0xc01080cd073e 0x11421a802e800f 0xc00280070962 0x600080210082)))) (w 0xaaa001c011098d 0x5a000c0010922 0x114000802b0006 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h48 h52 h58 h59 h60 h63 h82 h89 h94 h116 h120 h122 h123 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455115 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z785,(R u37 (R u1 Z1677 1) 37),Z2573⟩,⟨⟨Z289,Z3966,Z289,Z289⟩,(R Z991 u28 28),(R u37 Z1880 37),(R Z2880 u52 52)⟩,⟨⟨Z462,Z4038,Z462,Z462⟩,Z1194,(R Z2141 u58 58),Z3425⟩,⟨⟨Z592,Z4120,Z592,Z592⟩,(R Z1469 u30 30),Z2329,Z3653⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3908,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z817 1),Z1737,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z330 71),Z3984,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1028,(R u37 Z1912 37),(R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60)⟩,⟨⟨Z491,Z4056,Z491,Z491⟩,(R Z1231 u120 120),(R Z2169 u122 122),Z3491⟩,⟨⟨Z644,(R Z4146 u63 63),Z644,Z644⟩,(R u94 Z1540 94),Z2377,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3927,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z879,Z1788,Z2765⟩,⟨⟨(R u71 Z367 71),Z4002,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1097 u30 30),(R u101 (R u71 Z1988 71) 101),Z3317⟩,⟨⟨Z529,Z4074,Z529,Z529⟩,(R u94 Z1326 94),Z2225,Z3550⟩,⟨(R u94 Z684 94),Z1583,Z2466,Z3776⟩⟩,⟨⟨⟨Z181,Z3947,Z181,Z181⟩,Z943,Z1845,Z2813⟩,⟨⟨Z441,Z4020,Z441,Z441⟩,(R u71 Z1161 71),(R u57 Z2067 57),Z3339⟩,⟨⟨(R Z569 u28 28),(R Z4095 u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1421,Z2260,Z3610⟩,⟨(R u71 Z742 71),Z1616,(R u121 Z2516 121),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,Z794,(R u101 (R u65 Z1703 65) 101),(R (R Z2592 u82 82) u122 122)⟩,⟨⟨(R u7 Z304 7),Z3970,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z996 u28 28) u52 52),(R u101 Z1891 101),(R Z2884 u52 52)⟩,⟨⟨Z473,Z4042,Z473,Z473⟩,Z1198,Z2145,Z3436⟩,⟨⟨Z596,(R Z4130 u63 63),Z596,Z596⟩,(R u94 Z1475 94),Z2356,Z3661⟩⟩,⟨⟨⟨Z61,Z3914,Z61,Z61⟩,(R u65 Z853 65),Z1752,(R u37 Z2719 37)⟩,⟨⟨(R u7 Z337 7),Z3988,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1054,(R u101 Z1933 101),(R u57 Z3123 57)⟩,⟨⟨Z499,Z4060,Z499,Z499⟩,(R u57 Z1244 57),(R Z2193 u59 59),Z3506⟩,⟨⟨Z652,(R (R Z4152 u48 48) u63 63),Z652,Z652⟩,(R u126 (R u94 Z1545 94) 126),Z2409,Z3716⟩⟩,⟨⟨⟨Z141,(R Z3931 u120 120),Z141,Z141⟩,Z883,Z1817,(R Z2778 u62 62)⟩,⟨⟨Z386,Z4006,Z386,Z386⟩,(R Z1125 u82 82),Z2011,Z3322⟩,⟨⟨Z540,Z4081,Z540,Z540⟩,(R (R Z1364 u28 28) u59 59),Z2232,Z3568⟩,⟨(R u7 Z710 7),Z1588,(R Z2482 u128 128),Z3783⟩⟩,⟨⟨⟨Z185,Z3952,Z185,Z185⟩,Z948,Z1855,Z2843⟩,⟨⟨Z447,Z4024,Z447,Z447⟩,(R u71 Z1169 71),(R u57 Z2080 57),Z3359⟩,⟨⟨Z573,Z4103,Z573,Z573⟩,Z1426,(R Z2273 u124 124),Z3616⟩,⟨(R u71 Z749 71),(R Z1630 u30 30),(R u121 Z2529 121),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,Z800,Z1724,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 Z315 7),Z3974,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1018 u82 82) u116 116),(R u101 Z1901 101),(R u57 Z2925 57)⟩,⟨⟨Z479,(R Z4046 u120 120),Z479,Z479⟩,Z1202,Z2152,Z3445⟩,⟨⟨Z605,Z4134,Z605,Z605⟩,(R u94 Z1528 94),Z2366,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3919,(R u65 Z68 65),(R u65 Z68 65)⟩,Z868,Z1756,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z342 7),(R Z3992 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1070 u69 69),(R u101 Z1938 101),Z3257⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,(R u57 Z1251 57),Z2207,Z3512⟩,⟨⟨Z665,(R Z4158 u120 120),Z665,Z665⟩,Z1554,Z2418,Z3738⟩⟩,⟨⟨⟨Z158,Z3939,Z158,Z158⟩,Z917,Z1822,(R u126 Z2796 126)⟩,⟨⟨(R u1 Z398 1),(R Z4010 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1137 7),(R Z2035 u48 48),Z3327⟩,⟨⟨Z546,Z4087,Z546,Z546⟩,Z1373,(R u60 Z2239 60),Z3574⟩,⟨(R u7 Z719 7),Z1592,(R Z2486 u128 128),Z3792⟩⟩,⟨⟨⟨Z190,(R Z3956 u120 120),Z190,Z190⟩,Z958,(R Z1867 u116 116),(R Z2855 u120 120)⟩,⟨⟨Z453,Z4028,Z453,Z453⟩,(R u71 Z1175 71),(R u121 Z2102 121),Z3384⟩,⟨⟨Z577,Z4108,Z577,Z577⟩,Z1434,Z2299,Z3632⟩,⟨Z761,(R u94 Z1634 94),Z2548,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3904,(R u1 Z36 1),(R u1 Z36 1)⟩,Z804,Z1729,Z2632⟩,⟨⟨(R u71 Z320 71),Z3980,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1022 u82 82) u116 116),(R u37 Z1907 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z484,Z4052,Z484,Z484⟩,Z1213,(R Z2164 u122 122),Z3469⟩,⟨⟨(R Z625 u5 5),(R Z4140 u48 48),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u126 (R u94 Z1533 94) 126),(R u126 Z2371 126),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3923,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z875,Z1763,Z2753⟩,⟨⟨(R u71 Z361 71),(R Z3998 u63 63),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1076,(R u37 (R u7 Z1962 7) 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z522,Z4070,Z522,Z522⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2220 u123 123),Z3531⟩,⟨(R Z675 u30 30),Z1559,Z2430,Z3756⟩⟩,⟨⟨⟨Z164,Z3943,Z164,Z164⟩,Z932,(R Z1839 u52 52),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z428 65),(R Z4016 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1146 7),Z2055,Z3333⟩,⟨⟨Z557,Z4091,Z557,Z557⟩,(R (R Z1390 u89 89) u123 123),Z2253,Z3589⟩,⟨(R u71 Z733 71),Z1598,(R u57 Z2493 57),Z3821⟩⟩,⟨⟨⟨Z267,Z3962,Z267,Z267⟩,Z969,(R u37 Z1873 37),Z2867⟩,⟨⟨Z457,Z4034,Z457,Z457⟩,Z1187,Z2117,Z3390⟩,⟨⟨Z583,Z4114,Z583,Z583⟩,(R Z1444 u124 124),(R u101 Z2313 101),Z3644⟩,⟨Z772,(R u94 Z1646 94),(R Z2564 u52 52),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,Z788,(R u37 (R u1 Z1678 1) 37),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R Z296 u69 69),Z3967,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z992 u28 28) u52 52),(R u37 Z1885 37),(R Z2881 u52 52)⟩,⟨⟨Z467,Z4039,Z467,Z467⟩,Z1195,(R Z2142 u58 58),Z3427⟩,⟨⟨Z593,Z4122,Z593,Z593⟩,(R Z1470 u30 30),Z2336,Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3909,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z821 1),Z1749,Z2700⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3985,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1032,(R u37 Z1913 37),(R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60)⟩,⟨⟨Z493,Z4057,Z493,Z493⟩,(R Z1232 u120 120),Z2170,Z3500⟩,⟨⟨(R Z646 u69 69),(R Z4147 u48 48),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u126 (R u94 Z1541 94) 126),Z2382,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3928,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z880,Z1799,Z2766⟩,⟨⟨(R u71 Z368 71),Z4003,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1098 u30 30),(R u101 (R u71 Z1997 71) 101),Z3318⟩,⟨⟨Z531,(R Z4075 u120 120),Z531,Z531⟩,(R (R (R Z1338 u82 82) u89 89) u122 122),(R u60 Z2226 60),Z3563⟩,⟨(R u94 Z690 94),Z1584,Z2470,Z3778⟩⟩,⟨⟨⟨Z182,Z3948,Z182,Z182⟩,Z944,Z1846,Z2819⟩,⟨⟨Z443,Z4021,Z443,Z443⟩,(R u71 Z1163 71),(R u57 Z2070 57),Z3351⟩,⟨⟨(R Z570 u28 28),(R Z4096 u120 120),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1422,Z2262,Z3613⟩,⟨(R u71 Z745 71),(R (R Z1627 u28 28) u30 30),(R u121 Z2519 121),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨⟨(R u7 Z305 7),Z3971,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1002,(R u101 Z1892 101),(R Z2885 u52 52)⟩,⟨⟨Z476,(R Z4043 u48 48),Z476,Z476⟩,Z1199,Z2147,Z3437⟩,⟨⟨Z597,(R Z4131 u63 63),Z597,Z597⟩,(R u94 Z1476 94),(R u126 Z2358 126),Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3915,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z859 u82 82) u89 89),Z1753,Z2722⟩,⟨⟨(R u7 Z339 7),Z3989,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1056,(R u101 Z1934 101),(R u57 Z3124 57)⟩,⟨⟨Z500,(R Z4061 u120 120),Z500,Z500⟩,(R u57 Z1245 57),(R Z2194 u59 59),Z3508⟩,⟨⟨Z653,Z4153,Z653,Z653⟩,(R u126 (R u94 Z1546 94) 126),Z2411,Z3718⟩⟩,⟨⟨⟨Z155,(R Z3932 u120 120),Z155,Z155⟩,Z884,Z1818,(R u126 Z2784 126)⟩,⟨⟨Z387,Z4007,Z387,Z387⟩,Z1129,Z2023,Z3323⟩,⟨⟨Z541,Z4083,Z541,Z541⟩,(R (R Z1365 u28 28) u59 59),(R u60 Z2233 60),Z3569⟩,⟨(R u7 Z713 7),Z1589,Z2483,Z3784⟩⟩,⟨⟨⟨Z186,(R Z3953 u48 48),Z186,Z186⟩,Z950,Z1857,Z2845⟩,⟨⟨Z450,Z4025,Z450,Z450⟩,(R u71 Z1171 71),(R u121 Z2093 121),Z3372⟩,⟨⟨Z574,Z4105,Z574,Z574⟩,Z1428,Z2276,Z3617⟩,⟨(R u71 Z751 71),(R Z1631 u28 28),(R u121 Z2532 121),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3901,(R u65 Z33 65),(R u65 Z33 65)⟩,Z801,Z1726,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 Z316 7),Z3975,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1019 u82 82) u116 116),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57)⟩,⟨⟨Z480,(R Z4049 u63 63),Z480,Z480⟩,Z1205,Z2154,Z3452⟩,⟨⟨Z609,Z4135,Z609,Z609⟩,(R u94 Z1529 94),(R u126 Z2367 126),Z3674⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3920,(R u65 Z70 65),(R u65 Z70 65)⟩,Z869,Z1758,(R u101 Z2738 101)⟩,⟨⟨(R u7 Z343 7),Z3993,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1072 u69 69),(R u101 Z1939 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z514,Z4067,Z514,Z514⟩,(R u57 Z1254 57),Z2214,Z3515⟩,⟨⟨Z667,(R Z4161 u63 63),Z667,Z667⟩,Z1555,Z2420,Z3745⟩⟩,⟨⟨⟨Z161,Z3940,Z161,Z161⟩,Z919,Z1825,(R u126 Z2797 126)⟩,⟨⟨(R u65 Z415 65),Z4011,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1139 7),Z2048,Z3328⟩,⟨⟨Z548,Z4088,Z548,Z548⟩,Z1384,(R u60 Z2243 60),Z3577⟩,⟨(R u7 Z722 7),Z1594,(R Z2487 u128 128),Z3805⟩⟩,⟨⟨⟨Z247,(R Z3959 u63 63),Z247,Z247⟩,Z961,(R Z1868 u116 116),(R Z2856 u120 120)⟩,⟨⟨Z454,Z4029,Z454,Z454⟩,Z1182,(R u121 Z2106 121),Z3385⟩,⟨⟨Z579,Z4109,Z579,Z579⟩,Z1437,(R u101 Z2304 101),Z3633⟩,⟨Z764,(R u94 Z1635 94),Z2560,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3905,(R u1 Z37 1),(R u1 Z37 1)⟩,Z805,Z1732,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u71 Z321 71),Z3981,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1023,(R u37 Z1908 37),(R u121 Z2942 121)⟩,⟨⟨Z485,Z4053,Z485,Z485⟩,Z1220,(R Z2166 u122 122),Z3471⟩,⟨⟨Z626,Z4141,Z626,Z626⟩,(R u126 (R u94 Z1535 94) 126),(R u126 Z2372 126),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3924,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z876,Z1765,Z2754⟩,⟨⟨(R u71 Z362 71),Z3999,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1083,(R u37 (R u7 Z1971 7) 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z523,Z4071,Z523,Z523⟩,(R (R Z1312 u28 28) u58 58),(R Z2221 u123 123),Z3534⟩,⟨(R Z677 u30 30),Z1564,Z2434,Z3757⟩⟩,⟨⟨⟨Z178,Z3944,Z178,Z178⟩,Z935,(R Z1842 u52 52),Z2806⟩,⟨⟨(R u65 Z431 65),Z4017,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1148 7),(R Z2058 u120 120),Z3335⟩,⟨⟨Z559,Z4092,Z559,Z559⟩,(R (R Z1391 u89 89) u123 123),Z2254,Z3593⟩,⟨(R u71 Z736 71),Z1600,(R u57 Z2497 57),Z3823⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3963,(R Z269 u5 5),(R Z269 u5 5)⟩,Z970,(R u37 Z1875 37),Z2868⟩,⟨⟨Z458,Z4035,Z458,Z458⟩,Z1189,Z2126,Z3394⟩,⟨⟨Z584,Z4115,Z584,Z584⟩,(R Z1446 u124 124),(R u101 Z2317 101),Z3645⟩,⟨Z775,(R Z1657 u128 128),(R (R Z2565 u52 52) u58 58),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3892,(R u65 Z21 65),(R u65 Z21 65)⟩,Z790,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2589 u82 82) u116 116) u122 122)⟩,⟨⟨(R Z297 u69 69),Z3968,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z994 u28 28) u52 52),(R u37 (R Z1888 u5 5) 37),(R Z2882 u52 52)⟩,⟨⟨Z469,Z4040,Z469,Z469⟩,Z1196,(R Z2143 u58 58),Z3432⟩,⟨⟨Z594,(R Z4124 u120 120),Z594,Z594⟩,(R Z1471 u30 30),Z2347,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3910,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z823 1),Z1750,(R u37 Z2703 37)⟩,⟨⟨Z334,Z3986,Z334,Z334⟩,(R Z1046 u5 5),Z1931,(R u60 (R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59) 60)⟩,⟨⟨Z496,(R Z4058 u48 48),Z496,Z496⟩,(R u57 Z1239 57),Z2179,Z3501⟩,⟨⟨(R Z647 u69 69),(R Z4148 u48 48),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u126 (R u94 Z1542 94) 126),Z2395,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3929,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z881,Z1813,Z2769⟩,⟨⟨(R u71 Z369 71),Z4004,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1101 u30 30),(R u101 (R u71 Z1999 71) 101),Z3319⟩,⟨⟨Z535,(R Z4078 u63 63),Z535,Z535⟩,Z1341,Z2227,Z3564⟩,⟨Z700,Z1585,Z2472,Z3780⟩⟩,⟨⟨⟨Z183,Z3949,Z183,Z183⟩,Z945,Z1848,(R Z2830 u63 63)⟩,⟨⟨Z444,Z4022,Z444,Z444⟩,(R u71 Z1165 71),(R u57 Z2074 57),Z3352⟩,⟨⟨(R Z571 u28 28),(R Z4101 u63 63),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1423,Z2264,Z3614⟩,⟨(R u71 Z746 71),(R (R Z1628 u28 28) u30 30),(R u121 Z2523 121),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3898,(R u65 Z26 65),(R u65 Z26 65)⟩,Z797,Z1712,Z2594⟩,⟨⟨(R u7 Z306 7),Z3972,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1004,(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨Z477,Z4044,Z477,Z477⟩,Z1200,Z2148,Z3439⟩,⟨⟨Z598,Z4132,Z598,Z598⟩,(R (R Z1499 u89 89) u125 125),(R u126 Z2361 126),Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3916,(R u65 Z65 65),(R u65 Z65 65)⟩,Z865,Z1754,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z340 7),Z3990,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1060,(R u101 Z1936 101),(R u126 (R u94 Z3204 94) 126)⟩,⟨⟨Z503,(R Z4064 u63 63),Z503,Z503⟩,(R u57 Z1248 57),(R Z2195 u59 59),Z3509⟩,⟨⟨Z656,(R Z4154 u120 120),Z656,Z656⟩,(R u94 Z1547 94),Z2414,Z3722⟩⟩,⟨⟨⟨Z156,(R Z3937 u63 63),Z156,Z156⟩,Z887,Z1819,Z2786⟩,⟨⟨(R u1 Z389 1),Z4008,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1132 7),Z2030,Z3324⟩,⟨⟨Z544,Z4085,Z544,Z544⟩,(R (R Z1366 u28 28) u59 59),(R u60 Z2237 60),Z3570⟩,⟨(R u7 Z714 7),Z1590,(R Z2484 u128 128),Z3786⟩⟩,⟨⟨⟨Z187,Z3954,Z187,Z187⟩,Z952,(R Z1865 u116 116),Z2847⟩,⟨⟨Z451,Z4026,Z451,Z451⟩,(R u71 Z1172 71),(R u121 Z2096 121),Z3375⟩,⟨⟨Z575,Z4106,Z575,Z575⟩,Z1431,(R u37 Z2278 37),Z3619⟩,⟨Z758,(R (R Z1632 u28 28) u30 30),Z2537,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z802,Z1727,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3976 u120 120),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1020 u82 82) u116 116),Z1905,(R u57 Z2927 57)⟩,⟨⟨Z481,Z4050,Z481,Z481⟩,Z1209,Z2156,Z3456⟩,⟨⟨Z615,(R Z4136 u120 120),Z615,Z615⟩,(R u126 (R u94 Z1530 94) 126),Z2368,Z3689⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3921,(R Z87 u82 82),(R Z87 u82 82)⟩,Z871,Z1760,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z344 7),Z3994,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1073 u69 69),(R u101 Z1940 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z515,Z4068,Z515,Z515⟩,Z1288,(R Z2217 u123 123),Z3524⟩,⟨⟨Z670,(R (R Z4164 u63 63) u120 120),Z670,Z670⟩,Z1556,Z2424,Z3746⟩⟩,⟨⟨⟨Z162,Z3941,Z162,Z162⟩,Z922,Z1831,Z2798⟩,⟨⟨(R u65 Z418 65),Z4012,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1141 7),Z2050,Z3330⟩,⟨⟨Z550,(R Z4089 u48 48),Z550,Z550⟩,(R Z1388 u89 89),Z2250,Z3578⟩,⟨(R u7 Z723 7),Z1595,Z2488,Z3813⟩⟩,⟨⟨⟨Z261,Z3960,Z261,Z261⟩,Z964,(R Z1869 u116 116),Z2862⟩,⟨⟨Z455,(R Z4030 u120 120),Z455,Z455⟩,Z1183,(R u121 Z2109 121),Z3386⟩,⟨⟨Z580,(R Z4110 u120 120),Z580,Z580⟩,(R Z1442 u124 124),(R u101 Z2307 101),Z3635⟩,⟨Z769,(R u94 Z1643 94),(R (R Z2562 u52 52) u58 58),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3906,(R u1 Z38 1),(R u1 Z38 1)⟩,Z811,Z1734,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u71 Z327 71),Z3982,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1025,(R u37 Z1910 37),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z486,Z4054,Z486,Z486⟩,Z1222,(R Z2167 u122 122),Z3472⟩,⟨⟨Z629,Z4142,Z629,Z629⟩,(R u126 (R u94 Z1536 94) 126),Z2373,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3925 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z877,Z1773,Z2757⟩,⟨⟨(R u71 Z365 71),Z4000,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1089,(R u37 (R u7 Z1973 7) 37),(R u60 Z3282 60)⟩,⟨⟨Z525,(R Z4072 u48 48),Z525,Z525⟩,(R (R Z1313 u30 30) u58 58),(R Z2222 u123 123),Z3545⟩,⟨(R Z678 u30 30),Z1565,Z2462,Z3763⟩⟩,⟨⟨⟨Z179,Z3945,Z179,Z179⟩,Z938,(R Z1843 u52 52),Z2807⟩,⟨⟨(R Z436 u89 89),Z4018,(R Z436 u89 89),(R Z436 u89 89)⟩,(R u7 Z1149 7),(R Z2060 u120 120),Z3337⟩,⟨⟨Z564,Z4093,Z564,Z564⟩,(R Z1392 u123 123),Z2256,Z3596⟩,⟨(R u71 Z739 71),Z1603,(R u57 Z2499 57),Z3824⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3964,(R Z270 u5 5),(R Z270 u5 5)⟩,Z971,(R u37 Z1876 37),Z2874⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,Z1191,(R Z2138 u58 58),Z3412⟩,⟨⟨Z585,Z4116,Z585,Z585⟩,Z1447,(R u101 Z2320 101),Z3651⟩,⟨(R Z780 u48 48),(R u37 (R u1 Z1666 1) 37),(R Z2566 u58 58),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,Z791,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2591 u82 82) u116 116) u122 122)⟩,⟨⟨(R Z298 u69 69),Z3969,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z995 u28 28) u52 52),(R u101 Z1890 101),Z2883⟩,⟨⟨Z470,Z4041,Z470,Z470⟩,Z1197,Z2144,Z3433⟩,⟨⟨Z595,(R Z4125 u120 120),Z595,Z595⟩,(R Z1472 u30 30),(R (R Z2353 u48 48) u62 62),Z3658⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3913,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z849 65),Z1751,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z335 7),Z3987,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1049 u5 5),(R u101 Z1932 101),(R u60 (R (R (R Z3078 u28 28) u52 52) u58 58) 60)⟩,⟨⟨Z497,Z4059,Z497,Z497⟩,(R u57 Z1242 57),(R Z2191 u59 59),Z3505⟩,⟨⟨(R Z651 u69 69),(R (R Z4149 u48 48) u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u126 (R u94 Z1544 94) 126),(R (R Z2406 u48 48) u63 63),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3930,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z882,Z1814,Z2772⟩,⟨⟨(R u71 Z370 71),Z4005,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1102 u30 30),(R u101 (R u71 Z2000 71) 101),Z3321⟩,⟨⟨Z538,Z4080,Z538,Z538⟩,(R (R Z1363 u28 28) u59 59),(R u60 Z2231 60),Z3566⟩,⟨Z705,Z1586,Z2476,Z3782⟩⟩,⟨⟨⟨Z184,Z3951,Z184,Z184⟩,Z947,Z1851,(R Z2832 u63 63)⟩,⟨⟨Z446,Z4023,Z446,Z446⟩,(R u71 Z1167 71),(R u57 Z2076 57),Z3353⟩,⟨⟨(R Z572 u28 28),(R Z4102 u63 63),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1425,Z2267,Z3615⟩,⟨(R u71 Z748 71),(R (R Z1629 u28 28) u30 30),(R u121 Z2525 121),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,Z799,Z1723,Z2607⟩,⟨⟨(R u7 Z314 7),(R Z3973 u48 48),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1017 u82 82),(R u101 Z1899 101),(R u57 Z2924 57)⟩,⟨⟨Z478,Z4045,Z478,Z478⟩,Z1201,Z2150,Z3443⟩,⟨⟨Z599,(R Z4133 u48 48),Z599,Z599⟩,(R u94 Z1527 94),Z2362,Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3917,(R u65 Z66 65),(R u65 Z66 65)⟩,Z866,Z1755,(R u101 Z2732 101)⟩,⟨⟨(R u7 Z341 7),Z3991,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1067,(R u101 Z1937 101),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z509,Z4065,Z509,Z509⟩,(R u57 Z1250 57),(R Z2196 u59 59),Z3510⟩,⟨⟨Z663,(R Z4157 u63 63),Z663,Z663⟩,Z1553,Z2415,Z3724⟩⟩,⟨⟨⟨Z157,(R Z3938 u63 63),Z157,Z157⟩,Z889,Z1820,(R u126 Z2788 126)⟩,⟨⟨(R u1 Z396 1),Z4009,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1135 7),(R Z2033 u48 48),Z3325⟩,⟨⟨Z545,Z4086,Z545,Z545⟩,Z1372,Z2238,Z3572⟩,⟨(R u7 Z716 7),Z1591,(R Z2485 u128 128),Z3789⟩⟩,⟨⟨⟨Z188,Z3955,Z188,Z188⟩,Z954,Z1866,Z2850⟩,⟨⟨Z452,(R Z4027 u48 48),Z452,Z452⟩,(R u71 Z1174 71),(R u121 Z2100 121),Z3382⟩,⟨⟨Z576,(R Z4107 u48 48),Z576,Z576⟩,Z1432,(R u37 Z2285 37),Z3620⟩,⟨Z759,(R u94 Z1633 94),Z2541,Z3858⟩⟩⟩,⟨⟨⟨⟨Z35,Z3903,Z35,Z35⟩,Z803,Z1728,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z319 71),(R Z3979 u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1021 u116 116),(R u37 Z1906 37),(R u57 Z2928 57)⟩,⟨⟨Z482,Z4051,Z482,Z482⟩,Z1210,Z2161,Z3458⟩,⟨⟨(R Z621 u5 5),(R Z4139 u63 63),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1531 94),(R u126 Z2369 126),Z3690⟩⟩,⟨⟨⟨Z88,Z3922,Z88,Z88⟩,Z873,Z1761,(R Z2748 u125 125)⟩,⟨⟨Z360,(R Z3995 u120 120),Z360,Z360⟩,(R Z1075 u69 69),(R u101 Z1941 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z519,Z4069,Z519,Z519⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2219 u123 123),Z3530⟩,⟨(R Z673 u30 30),Z1558,Z2427,Z3752⟩⟩,⟨⟨⟨Z163,Z3942,Z163,Z163⟩,Z926,Z1836,(R u126 Z2799 126)⟩,⟨⟨(R u65 Z422 65),(R Z4013 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1143 7),Z2052,Z3331⟩,⟨⟨Z555,(R Z4090 u48 48),Z555,Z555⟩,(R (R Z1389 u89 89) u123 123),Z2251,Z3579⟩,⟨(R u7 Z725 7),Z1597,(R u57 Z2490 57),Z3820⟩⟩,⟨⟨⟨Z264,Z3961,Z264,Z264⟩,Z966,(R Z1870 u116 116),Z2863⟩,⟨⟨Z456,(R Z4033 u63 63),Z456,Z456⟩,Z1184,Z2112,Z3388⟩,⟨⟨Z581,(R Z4113 u63 63),Z581,Z581⟩,(R Z1443 u124 124),(R u101 Z2311 101),Z3641⟩,⟨Z770,(R u94 Z1644 94),(R (R Z2563 u52 52) u58 58),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3907,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z814 1),Z1735,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u71 Z328 71),Z3983,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1027,(R u37 Z1911 37),(R u60 (R (R (R Z3073 u52 52) u58 58) u59 59) 60)⟩,⟨⟨Z487,Z4055,Z487,Z487⟩,Z1225,(R Z2168 u122 122),Z3488⟩,⟨⟨Z635,(R Z4143 u120 120),Z635,Z635⟩,(R u126 (R u94 Z1539 94) 126),(R u126 Z2374 126),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3926 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z878,Z1787,Z2760⟩,⟨⟨(R u71 Z366 71),Z4001,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1095,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3288 u48 48) u62 62) u63 63)⟩,⟨⟨Z526,Z4073,Z526,Z526⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2223,Z3547⟩,⟨(R u94 Z681 94),(R Z1579 u63 63),Z2463,Z3775⟩⟩,⟨⟨⟨Z180,Z3946,Z180,Z180⟩,Z940,(R Z1844 u52 52),Z2810⟩,⟨⟨Z440,Z4019,Z440,Z440⟩,(R u71 Z1158 71),Z2064,Z3338⟩,⟨⟨(R Z567 u28 28),Z4094,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1393 u89 89) u123 123),Z2258,Z3609⟩,⟨(R u71 Z740 71),Z1606,(R u57 Z2503 57),Z3825⟩⟩,⟨⟨⟨Z284,Z3965,Z284,Z284⟩,Z982,(R u37 Z1879 37),Z2875⟩,⟨⟨Z460,Z4037,Z460,Z460⟩,Z1193,(R Z2140 u58 58),Z3424⟩,⟨⟨Z587,(R Z4118 u48 48),Z587,Z587⟩,(R Z1468 u30 30),(R Z2325 u125 125),Z3652⟩,⟨(R Z783 u48 48),(R u37 (R u1 Z1672 1) 37),(R (R Z2567 u52 52) u58 58),Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
