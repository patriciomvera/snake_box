import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2481618 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 630851) (lf 3424565) (lf 9518817198302440767492)) (node (lf 29139004465157) (lf 1810525) (lf 3506535) (lf 29139004465157)) (node (lf 106113677893777) (lf 1612353545167495266) (lf 10469629980) (lf 106113677893777)) (node (lf 103366241058964) (lf 3113082) (lf 136353669906516) (lf 103366241058964))) (node (node (lf 581639) (lf 778319) (lf 3211591) (lf 581639)) (node (lf 954848893111279748) (lf 121510330736797) (lf 3473785) (lf 954848893111279748)) (node (lf 3557072901) (lf 15906717900) (lf 125356405981236) (lf 3557072901)) (node (lf 175926223028256) (lf 141304358772929) (lf 139654620758136) (lf 175926223028256))) (node (node (lf 385041) (lf 1794261) (lf 3211601) (lf 385041)) (node (lf 121508719763613) (lf 1843297) (lf 3473791) (lf 121508719763613)) (node (lf 19864518664) (lf 3014766) (lf 14227767363) (lf 19864518664)) (node (lf 55531042021381) (lf 3514795) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 11879587985) (lf 123709622493385) (lf 3375457) (lf 11879587985)) (node (lf 18143888220177) (lf 9445746396616225063072) (lf 98966247473176) (lf 18143888220177)) (node (lf 16040452267) (lf 2039929) (lf 14227767375) (lf 16040452267)) (node (lf 15436726471) (lf 3522841) (lf 15436726471) (lf 15436726471)))) (node (node (node (lf 872488965) (lf 1925325) (lf 3277119) (lf 872488965)) (node (lf 83418980732527781374738436) (lf 6241869853) (lf 3375473) (lf 83418980732527781374738436)) (node (lf 123708011454617) (lf 136904835916005) (lf 125354795368476) (lf 123708011454617)) (node (lf 12953559221) (lf 2089087) (lf 15435874390) (lf 12953559221))) (node (node (lf 4899020805) (lf 1827023) (lf 3408201) (lf 4899020805)) (node (lf 18143619751945) (lf 53332690034775) (lf 3219847) (lf 18143619751945)) (node (lf 6778429477) (lf 8523735147) (lf 12885450816) (lf 6778429477)) (node (lf 140750441906352) (lf 141303889002688) (lf 140750441906352) (lf 140750441906352))) (node (node (lf 9961593105864873607174) (lf 186923151433796) (lf 3473749) (lf 9961593105864873607174)) (node (lf 6375858207) (lf 1585320401457348688) (lf 10469212167) (lf 6375858207)) (node (lf 11745452195) (lf 1007735) (lf 15435874371) (lf 11745452195)) (node (lf 125908377215173) (lf 3178765) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 15944596496403) (lf 119311307448473) (lf 3490145) (lf 15944596496403)) (node (lf 53330676293661) (lf 7181492323) (lf 10201194520) (lf 53330676293661)) (node (lf 3557187603) (lf 25233924214) (lf 15301640271) (lf 3557187603)) (node (lf 44535120437257) (lf 3408169) (lf 44535120437257) (lf 44535120437257)))) (node (node (node (lf 2483134469) (lf 6241787981) (lf 3408193) (lf 2483134469)) (node (lf 99516071190661) (lf 6510321693) (lf 3482023) (lf 99516071190661)) (node (lf 11476967587) (lf 128108541542600) (lf 105565196386356) (lf 11476967587)) (node (lf 105565801316508) (lf 14093884496544902529118) (lf 126458870415456) (lf 105565801316508))) (node (node (lf 79791760533807327459983364) (lf 5436448841) (lf 3539273) (lf 79791760533807327459983364)) (node (lf 1261025489527668744) (lf 69825498701855) (lf 3441021) (lf 1261025489527668744)) (node (lf 1433763) (lf 69826438324327) (lf 116561118134336) (lf 1433763)) (node (lf 581699) (lf 3227907) (lf 581699) (lf 581699))) (node (node (lf 113261375897744) (lf 1531274456545656852) (lf 3408215) (lf 113261375897744)) (node (lf 1302683) (lf 123710025179297) (lf 14227767303) (lf 1302683)) (node (lf 20133003276) (lf 1007667) (lf 13893173320) (lf 20133003276)) (node (lf 125908377182341) (lf 3244303) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 46731190509587) (lf 136904298930329) (lf 3391845) (lf 46731190509587)) (node (lf 53330676293649) (lf 1603336999258325028) (lf 125354526933016) (lf 53330676293649)) (node (lf 1387137825643986964) (lf 17181909224) (lf 16643981391) (lf 1387137825643986964)) (node (lf 1477224663142137864) (lf 3522857) (lf 1477224663142137864) (lf 1477224663142137864)))) (node (node (node (lf 13221568645) (lf 13758931085) (lf 3522881) (lf 13221568645)) (node (lf 117108525670533) (lf 105180088500219139439820828) (lf 3375481) (lf 117108525670533)) (node (lf 6778298403) (lf 15906726059) (lf 13893009460) (lf 6778298403)) (node (lf 1432213954964602910) (lf 17181958366) (lf 136354743648356) (lf 1432213954964602910))) (node (node (lf 83572548509828) (lf 5436416017) (lf 3260747) (lf 83572548509828)) (node (lf 14698127515) (lf 140202833862875) (lf 3359103) (lf 14698127515)) (node (lf 19864518664) (lf 140203773452463) (lf 126456722931776) (lf 19864518664)) (node (lf 55530505183301) (lf 3326211) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 2214731785) (lf 1540295950055694406) (lf 3539287) (lf 2214731785)) (node (lf 35736342749213) (lf 8302034753247350751392) (lf 15435874311) (lf 35736342749213)) (node (lf 7449600047) (lf 8121147479) (lf 125357748158536) (lf 7449600047)) (node (lf 98530627489893313900199942) (lf 3375385) (lf 98530627489893313900199942) (lf 98530627489893313900199942))) (node (node (lf 46731190542357) (lf 14967087323) (lf 3539301) (lf 46731190542357)) (node (lf 123705863954585) (lf 129757943210148) (lf 98966515908636) (lf 123705863954585)) (node (lf 103366241058964) (lf 1040507) (lf 14227783764) (lf 103366241058964)) (node (lf 7969930299079227113608) (lf 3457325) (lf 7969930299079227113608) (lf 7969930299079227113608))))) (node (node (node (node (lf 1335429) (lf 745551) (lf 3473717) (lf 1335429)) (node (lf 46731190509573) (lf 6510321755) (lf 3539303) (lf 46731190509573)) (node (lf 123708011454621) (lf 1612353544697692230) (lf 116558702215196) (lf 123708011454621)) (node (lf 1540266) (lf 25502367836) (lf 139652204838996) (lf 1540266))) (node (node (lf 1122313) (lf 909391) (lf 3227975) (lf 1122313)) (node (lf 1302681) (lf 1008927827197264028) (lf 3506553) (lf 1302681)) (node (lf 6778429477) (lf 15906668748) (lf 126455917625396) (lf 6778429477)) (node (lf 21475368992) (lf 141303956119745) (lf 21475368992) (lf 21475368992))) (node (node (lf 647185) (lf 1786068) (lf 3244369) (lf 647185)) (node (lf 8117414157133615890572) (lf 53332690051153) (lf 3506559) (lf 8117414157133615890572)) (node (lf 1400875) (lf 24696963152) (lf 704579) (lf 1400875)) (node (lf 97926090784102505085681668) (lf 3547567) (lf 97926090784102505085681668) (lf 97926090784102505085681668))) (node (node (lf 14027071633) (lf 136904298930389) (lf 3408225) (lf 14027071633)) (node (lf 35736342732825) (lf 6913040483) (lf 105563317338136) (lf 35736342732825)) (node (lf 1958063) (lf 25233924214) (lf 704591) (lf 1958063)) (node (lf 1646665) (lf 3178785) (lf 1646665) (lf 1646665)))) (node (node (node (lf 1409359877) (lf 1925339) (lf 3309887) (lf 1409359877)) (node (lf 86321931657349) (lf 6510321749) (lf 3408241) (lf 86321931657349)) (node (lf 8265006124671624773776) (lf 128108608659657) (lf 126454307012636) (lf 8265006124671624773776)) (node (lf 12953559197) (lf 69826975227967) (lf 16643981398) (lf 12953559197))) (node (node (lf 1677860873) (lf 1958095) (lf 3424585) (lf 1677860873)) (node (lf 153933775577108) (lf 69825498701915) (lf 3375485) (lf 153933775577108)) (node (lf 125906229436579) (lf 8523735143) (lf 109964048269376) (lf 125906229436579)) (node (lf 140750441906336) (lf 3162371) (lf 140750441906336) (lf 140750441906336))) (node (node (lf 1302673) (lf 1531274456545656852) (lf 3490133) (lf 1302673)) (node (lf 10805829787) (lf 1585320401457348640) (lf 12080021511) (lf 10805829787)) (node (lf 15771984035) (lf 974947) (lf 16643981379) (lf 15771984035)) (node (lf 117111478853765) (lf 3326221) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 29138736029715) (lf 136903762026649) (lf 3514795) (lf 29138736029715)) (node (lf 35736342700049) (lf 1876069) (lf 116558433779736) (lf 35736342700049)) (node (lf 1482805) (lf 3080313) (lf 15302516836) (lf 1482805)) (node (lf 1477224663142154308) (lf 3424553) (lf 1477224663142154308) (lf 1477224663142154308)))) (node (node (node (lf 4630683653) (lf 6241755149) (lf 3440961) (lf 4630683653)) (node (lf 117108257235077) (lf 6241820749) (lf 3506545) (lf 117108257235077)) (node (lf 1400995) (lf 136355080093896) (lf 12080144436) (lf 1400995)) (node (lf 69823350956079) (lf 14093884496544902529086) (lf 136354475212896) (lf 69823350956079))) (node (node (lf 84122371432581) (lf 6510223437) (lf 3162443) (lf 84122371432581)) (node (lf 14563877013) (lf 69825364451415) (lf 3473789) (lf 14563877013)) (node (lf 1892515) (lf 69826438291503) (lf 12885606464) (lf 1892515)) (node (lf 811075) (lf 3252619) (lf 811075) (lf 811075))) (node (node (lf 1187857) (lf 14564368581) (lf 3424599) (lf 1187857)) (node (lf 14966579355) (lf 141302345474257) (lf 704519) (lf 14966579355)) (node (lf 20132954124) (lf 811059) (lf 116561655005256) (lf 20132954124)) (node (lf 954875284611965060) (lf 3260687) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 46732801122323) (lf 136903761928345) (lf 3424613) (lf 46732801122323)) (node (lf 87045020344130017658339344) (lf 195719848296484) (lf 126454038577176) (lf 87045020344130017658339344)) (node (lf 1387137825643986964) (lf 17181909208) (lf 16644694136) (lf 1387137825643986964)) (node (lf 119310502125765) (lf 3195179) (lf 119310502125765) (lf 119310502125765)))) (node (node (node (lf 11074183301) (lf 15906611405) (lf 3547567) (lf 11074183301)) (node (lf 117110136348821) (lf 121510733455517) (lf 3408249) (lf 117110136348821)) (node (lf 434213) (lf 16040943787) (lf 116560312827956) (lf 434213)) (node (lf 1581121) (lf 17114710238) (lf 139653278580836) (lf 1581121))) (node (node (lf 109960827576452) (lf 6510223377) (lf 3293515) (lf 109960827576452)) (node (lf 119857371906203) (lf 140202833862815) (lf 3383707) (lf 119857371906203)) (node (lf 2424868) (lf 1076488969238724782) (lf 136352327729216) (lf 2424868)) (node (lf 55531042054213) (lf 3350935) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 5436088337) (lf 188024407965783) (lf 3277149) (lf 5436088337)) (node (lf 35736342749209) (lf 9445746397716005191840) (lf 16643981319) (lf 35736342749209)) (node (lf 1450159) (lf 8523800679) (lf 126457259802696) (lf 1450159)) (node (lf 98531217785703672605851654) (lf 3408153) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 29138736029701) (lf 1810651) (lf 3359079) (lf 29138736029701)) (node (lf 88521223381137) (lf 127558718357668) (lf 105563585773596) (lf 88521223381137)) (node (lf 12617949348) (lf 1007723) (lf 123159530176596) (lf 12617949348)) (node (lf 8560262138234951729288) (lf 3522861) (lf 8560262138234951729288) (lf 8560262138234951729288))))) (node (node (node (node (lf 1327236) (lf 876623) (lf 3506485) (lf 1327236)) (node (lf 46732801187861) (lf 53332555816989) (lf 3285391) (lf 46732801187861)) (node (lf 106113677861009) (lf 1612353545167495238) (lf 10469687324) (lf 106113677861009)) (node (lf 1540250) (lf 25502367836) (lf 15033172054) (lf 1540250))) (node (node (lf 1677795333) (lf 1712335) (lf 3342663) (lf 1677795333)) (node (lf 1294488) (lf 995415378645057692) (lf 3539321) (lf 1294488)) (node (lf 6778298373) (lf 1957999) (lf 136351522422836) (lf 6778298373)) (node (lf 141300197728417) (lf 141304291852480) (lf 141300197728417) (lf 141300197728417))) (node (node (lf 647199) (lf 1744981) (lf 3391829) (lf 647199)) (node (lf 4228128799) (lf 53332690051105) (lf 3539327) (lf 4228128799)) (node (lf 7181000739) (lf 24696963152) (lf 15033172035) (lf 7181000739)) (node (lf 97926681079912863791333380) (lf 3383707) (lf 97926681079912863791333380) (lf 97926681079912863791333380))) (node (node (lf 3422724115) (lf 123709622493337) (lf 3440993) (lf 3422724115)) (node (lf 53328528777241) (lf 7181475939) (lf 10201096216) (lf 53328528777241)) (node (lf 11879694480) (lf 25233924214) (lf 1695830) (lf 11879694480)) (node (lf 44535120453701) (lf 3277089) (lf 44535120453701) (lf 44535120453701)))) (node (node (node (lf 2483101701) (lf 128657491869900) (lf 3350935) (lf 2483101701)) (node (lf 99516339658901) (lf 53332555767837) (lf 3441009) (lf 99516339658901)) (node (lf 1335331) (lf 136904835915977) (lf 136349911810076) (lf 1335331)) (node (lf 12685058205) (lf 69826975096895) (lf 17046683734) (lf 12685058205))) (node (node (lf 4899086345) (lf 1712209) (lf 3457353) (lf 4899086345)) (node (lf 153933305774088) (lf 69825498701911) (lf 3391869) (lf 153933305774088)) (node (lf 125906229436549) (lf 7449927727) (lf 12885549120) (lf 125906229436549)) (node (lf 140750441808032) (lf 3187075) (lf 140750441808032) (lf 140750441808032))) (node (node (lf 1433745) (lf 186923151433748) (lf 3539285) (lf 1433745)) (node (lf 1319071) (lf 1585320401457250336) (lf 12885426183) (lf 1319071)) (node (lf 128654538793122) (lf 974899) (lf 17046683715) (lf 128654538793122)) (node (lf 125907571875973) (lf 3162383) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 46730922074131) (lf 136904298930377) (lf 3539297) (lf 46730922074131)) (node (lf 53328528744465) (lf 195719848542276) (lf 10201251864) (lf 53328528744465)) (node (lf 169328347856932) (lf 141303956185305) (lf 15435874383) (lf 169328347856932)) (node (lf 1477220814650114056) (lf 3457321) (lf 1477220814650114056) (lf 1477220814650114056)))) (node (node (node (lf 4630814725) (lf 15906513101) (lf 3473729) (lf 4630814725)) (node (lf 117110136316053) (lf 6241820701) (lf 3539313) (lf 117110136316053)) (node (lf 1351717) (lf 1925227) (lf 109963242962996) (lf 1351717)) (node (lf 69823350956063) (lf 14093884496544902398014) (lf 139653010145376) (lf 69823350956063))) (node (node (lf 110511187370117) (lf 6510223433) (lf 3195211) (lf 110511187370117)) (node (lf 10805780617) (lf 69825364418591) (lf 3506557) (lf 10805780617)) (node (lf 1892527) (lf 110621361574202983892762670) (lf 123158187999296) (lf 1892527)) (node (lf 1613893) (lf 3285391) (lf 1613893) (lf 1613893))) (node (node (lf 1140957193) (lf 14295802005) (lf 3473751) (lf 1140957193)) (node (lf 1826975) (lf 141302345474209) (lf 15033171975) (lf 1826975)) (node (lf 1433647) (lf 8523817079) (lf 13422477384) (lf 1433647)) (node (lf 1630279) (lf 3326223) (lf 1630279) (lf 1630279))) (node (node (lf 15944596496389) (lf 1008925627771322520) (lf 3457381) (lf 15944596496389)) (node (lf 87046200935750735069642768) (lf 130307766132933) (lf 136349643374616) (lf 87046200935750735069642768)) (node (lf 169328347742228) (lf 16712007896) (lf 17046683727) (lf 169328347742228)) (node (lf 128106595131529) (lf 3391789) (lf 128106595131529) (lf 128106595131529)))) (node (node (node (lf 13221798021) (lf 663631) (lf 3178821) (lf 13221798021)) (node (lf 117110136283269) (lf 123709890928845) (lf 3424633) (lf 117110136283269)) (node (lf 303109) (lf 130857723322538) (lf 12080300084) (lf 303109)) (node (lf 21475369022) (lf 141304358969569) (lf 136354877866086) (lf 21475369022))) (node (node (lf 1155085) (lf 101553310987325458780586000) (lf 3342667) (lf 1155085)) (node (lf 1286173) (lf 1008928926708908190) (lf 3408255) (lf 1286173)) (node (lf 19864518664) (lf 1144045712696787118) (lf 139650862661696) (lf 19864518664)) (node (lf 46734143692805) (lf 3449251) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 11879456905) (lf 188024407908422) (lf 3211615) (lf 11879456905)) (node (lf 53328528793625) (lf 9445746397716005126304) (lf 17046683655) (lf 53328528793625)) (node (lf 16040468655) (lf 8523800663) (lf 136352864600136) (lf 16040468655)) (node (lf 98531217821735768159698950) (lf 3424537) (lf 98531217821735768159698950) (lf 98531217821735768159698950))) (node (node (lf 46730922074117) (lf 14967070875) (lf 3408231) (lf 46730922074117)) (node (lf 106113677893785) (lf 1892455) (lf 10469531676) (lf 106113677893785)) (node (lf 12617949332) (lf 1007707) (lf 125358553464916) (lf 12617949332)) (node (lf 8560262142083443753096) (lf 3375413) (lf 8560262142083443753096) (lf 8560262142083443753096))))) (node (node (node (node (lf 1089541) (lf 12175328519692063703106) (lf 3522869) (lf 1089541)) (node (lf 46732801122309) (lf 6241869909) (lf 3309935) (lf 46732801122309)) (node (lf 123705863905425) (lf 130857454854342) (lf 123155772080156) (lf 123705863905425)) (node (lf 1392794) (lf 3113052) (lf 15301640278) (lf 1392794))) (node (node (lf 40133852209157) (lf 1695943) (lf 3375433) (lf 40133852209157)) (node (lf 1253401) (lf 1826911) (lf 3187075) (lf 1253401)) (node (lf 3557072901) (lf 7449960551) (lf 139650057355316) (lf 3557072901)) (node (lf 106115489988768) (lf 141304291655872) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 647215) (lf 51132995510293) (lf 3424597) (lf 647215)) (node (lf 6375612447) (lf 53332555735073) (lf 10200743943) (lf 6375612447)) (node (lf 1342130966160039970) (lf 3014736) (lf 15301640259) (lf 1342130966160039970)) (node (lf 97926681115943859833552900) (lf 3227913) (lf 97926681115943859833552900) (lf 97926681115943859833552900))) (node (node (lf 1220629) (lf 136903762026697) (lf 3473761) (lf 1220629)) (node (lf 35736342732817) (lf 6778806307) (lf 109961363914776) (lf 35736342732817)) (node (lf 3557187619) (lf 25233924214) (lf 15033172047) (lf 3557187619)) (node (lf 44535120453641) (lf 3375401) (lf 44535120453641) (lf 44535120453641)))) (node (node (node (lf 4630585349) (lf 5436448837) (lf 3375425) (lf 4630585349)) (node (lf 117108525703317) (lf 6510321741) (lf 3457393) (lf 117108525703317)) (node (lf 1351843) (lf 136904835899593) (lf 139648446742556) (lf 1351843)) (node (lf 106115557138589) (lf 69826438225983) (lf 125359358771296) (lf 106115557138589))) (node (node (lf 4899151881) (lf 53331750395977) (lf 3490121) (lf 4899151881)) (node (lf 153933775577096) (lf 53332690001951) (lf 3416479) (lf 153933775577096)) (node (lf 125355399856260) (lf 8523735087) (lf 13893107776) (lf 125355399856260)) (node (lf 565315) (lf 3195139) (lf 565315) (lf 565315))) (node (node (lf 1433759) (lf 186922681532436) (lf 3359063) (lf 1433759)) (node (lf 14966595743) (lf 1585320401323032608) (lf 13422362631) (lf 14966595743)) (node (lf 20133003300) (lf 1007715) (lf 13422420040) (lf 20133003300)) (node (lf 125908377247941) (lf 3211535) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 29139004465171) (lf 123709622395033) (lf 3375461) (lf 29139004465171)) (node (lf 53330676293657) (lf 195719848542244) (lf 123155503644696) (lf 53330676293657)) (node (lf 169328347856916) (lf 140754200363224) (lf 15436734566) (lf 169328347856916)) (node (lf 1477224663142154248) (lf 3506473) (lf 1477224663142154248) (lf 1477224663142154248)))) (node (node (node (lf 11074084997) (lf 15906480325) (lf 3506497) (lf 11074084997)) (node (lf 99516339626117) (lf 6241755165) (lf 3252619) (lf 99516339626117)) (node (lf 3557072931) (lf 16040960235) (lf 12080242740) (lf 3557072931)) (node (lf 1432179870104141854) (lf 17181958382) (lf 126459138850916) (lf 1432179870104141854))) (node (node (lf 110511187435657) (lf 53331750363153) (lf 3244363) (lf 110511187435657)) (node (lf 972865490711117960) (lf 105785658228184424664121374) (lf 3539325) (lf 972865490711117960)) (node (lf 15436464290) (lf 140203773485287) (lf 125357211287616) (lf 15436464290)) (node (lf 46734412161093) (lf 3293443) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 2214731789) (lf 990910679573102740) (lf 3490135) (lf 2214731789)) (node (lf 1318945) (lf 141302345375905) (lf 15301640199) (lf 1318945)) (node (lf 4228243499) (lf 8121147495) (lf 123158724870216) (lf 4228243499)) (node (lf 56630687899719) (lf 3178773) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 29139004497941) (lf 6376104027) (lf 3506533) (lf 29139004497941)) (node (lf 106113677910173) (lf 129757943210180) (lf 139648178307096) (lf 106113677910173)) (node (lf 103915996881045) (lf 140754200363224) (lf 17047347326) (lf 103915996881045)) (node (lf 8560262142083443769540) (lf 3440941) (lf 8560262142083443769540) (lf 8560262142083443769540)))) (node (node (node (lf 73735) (lf 647239) (lf 3227973) (lf 73735)) (node (lf 810733705035423876) (lf 123709890928797) (lf 3449251) (lf 810733705035423876)) (node (lf 827429) (lf 15906717924) (lf 123157382692916) (lf 827429)) (node (lf 175926223028256) (lf 141304358969537) (lf 139653412798566) (lf 175926223028256))) (node (node (lf 9887797112474236461060) (lf 123709085524113) (lf 3178833) (lf 9887797112474236461060)) (node (lf 103914386186389) (lf 1144036915530023070) (lf 3441023) (lf 103914386186389)) (node (lf 2424840) (lf 24696963152) (lf 13422362691) (lf 2424840)) (node (lf 55531042086981) (lf 3482023) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 14026940553) (lf 1540295950055694406) (lf 3318163) (lf 14026940553)) (node (lf 53330676293663) (lf 9445746397715736690848) (lf 85772107743256) (lf 53330676293663)) (node (lf 1433771) (lf 7986798679) (lf 139651399532616) (lf 1433771)) (node (lf 13826064583) (lf 3490073) (lf 13826064583) (lf 13826064583))) (node (node (lf 46732801155093) (lf 1794203) (lf 3457383) (lf 46732801155093)) (node (lf 123705863938201) (lf 13208400242012121219142) (lf 109961632350236) (lf 123705863938201)) (node (lf 12148048020) (lf 25502367836) (lf 126458065109076) (lf 12148048020)) (node (lf 647245) (lf 3391797) (lf 647245) (lf 647245))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa1614282a90595 0x126c2d1c4af07fd 0x12b4257849a8b4b 0xe042d4c3650b4f) (w 0x16b61de84008b57 0x10da152c20b0549 0x410383b1092e 0x6022d8c1bf0b5f)) (q (w 0x12bc22245b380ce 0x16de1e184188b6b 0x100c2dcc49108e9 0x41d983b08b77) (w 0xece24f84128763 0x12ec23d45bd893a 0x170613583728b7f 0x10442e1c4af0959))) (q (q (w 0x3bc0cf83830b8b 0xf061e0844a8b8f 0x93a2e4c5ad0961 0xf0c25245cb836a) (w 0x173e08d816c8b9b 0xf522e8c2910595 0x10941ddc0490776 0x10960c6818087ab)) (q (w 0x1422e9c09b0301 0xa541c14107820e 0x175e1e084048bab 0x17661ff84af07b5) (w 0x103a203c3c3080d 0x127c22945db8976 0x122efc4bf0bbb 0x178e09585e1825a)))) (q (q (q (w 0xb2a2f2c0e30345 0xcac1a045e7855a 0xf14227825a8bd3 0xc042df8498878b) (w 0x17b624f849c8bd7 0x96a2f7c01b0009 0x12e22f8c3bd08a6 0x178c0bd45f38976)) (q (w 0x17de2f1817e8beb 0x3a416545f9812a 0x176c25c45fb851a 0x12222edc3930973) (w 0xd041c885fd8be6 0x18062e1848a8bff 0x12b4301c4af08c5 0xdd2302c2cb095b))) (q (q (w 0x11ac234460784d6 0x18262e281a288d3 0xbea305c30906e1 0x82c151460d84a6) (w 0xf3c25484348c1f 0xc9c308c049040e 0x12ec2444613865a 0x185e08785ee8c2b)) (q (w 0x186e0bd861982fa 0x60230ec0d30175 0xc241b7461f8bc6 0x176e2ed819c8c43) (w 0x1602311c2730b15 0x18962bd8583073a 0x1602239c49f08e5 0x126a313c27304d2))))) (q (q (q (q (w 0x12a41f946298b6a 0x18ae2d1841087e7 0x1112316c30f06e9 0x18be16786038c06) (w 0x18c6200849f07ed 0xd921fac4af07e9 0x119220cc4190b9a 0x12bc23845cd877a)) (q (w 0xbcc319c48b08e3 0x72417d4635868e 0x54c1fa848a8c6f 0xfe624883f88c73) (w 0xefc201463b8966 0x18fe23584b48c7b 0x112623a84910891 0xe02320c4910965))) (q (q (w 0x42a31dc1530c76 0x10640d1410b85ae 0x190e1bc83808833 0x12822dec5bd0345) (w 0x11d41b28645877e 0x68c31581748c8f 0x192e31581a28c93 0x93a326c27306ed)) (q (w 0x185423d464f8bae 0x185617182f088f7 0x81a328c2ad0729 0x18cc1a34435886a) (w 0x1956195833e8ca7 0xe0a32bc1c905ed 0x334085465986a2 0x196e24f84468217)))) (q (q (q (w 0x197e128865d8962 0x198629281230b31 0xd4417885bb02d9 0x1fc1274663869e) (w 0x199e24f84b08ccb 0x19a60c2827d0735 0x1412335c2e305dd 0x10cc103466d86b2)) (q (w 0x57402843ad875a 0xd541b2443380c2 0x19c605180508cdf 0x1414339c35906cd) (w 0x19de18586368ceb 0x2241d584a707ad 0x18402840898002 0xf4c242840887af))) (q (q (w 0x1216024819907a7 0x113a33cc18902f5 0x1fc0ba444f8976 0x3bc30483808977) (w 0x90406880ba8cf7 0xd3c1c0467d830e 0x16940b7467f85de 0x1a0611a81ee8b4b)) (q (w 0xbba07cc0f9020d 0x1a0e1c28107869e 0xef41df84b108ea 0xf721dec4010806) (w 0x73417d46858766 0xf7e23583de839b 0xed610383b50871 0x4740a0443988b6)))))) (q (q (q (q (q (w 0x116e2d2836a823b 0xdca2d2c5a506cd 0xbc058468784e2 0x1a2e187836e8d13) (w 0x93a346c1bb0495 0xa34346468f8376 0x1a4e01181408d23 0xdd234ac1bb05e5)) (q (w 0xb8c176469784e6 0x1a6e23883e88d33 0xb3a21bc437040d 0xecc1f5469d846a) (w 0x16f62de836a8767 0x5021f5c49f07d5 0x18a4126469f8766 0x1a8e1ac83690d43))) (q (q (w 0xf32352c0e90b79 0x1a9e024843f094e 0xdca1dfc3bf07d9 0x19141f646a984e6) (w 0xdbe186836e8c8b 0x5f2355c09b02f9 0x176405846ad812a 0xf3e1e780488d5f)) (q (w 0xf721e1c3c307c1 0x190423a43dd893e 0x11d6300834687c3 0x197412646418702) (w 0xfb2359c3850d63 0x113c1f343ed8c7a 0x1ad6222824c8c7b 0x93234cc1bb0d31)))) (q (q (q (w 0xf8417746b78516 0xe161a88353070a 0xe0a35cc18f02f1 0x7ba32ec6b70cba) (w 0x98412b46bb846e 0x17640b746bd853e 0x5340c345d98162 0x2bc34281a28d7f)) (q (w 0x1b0e09181408d83 0x81a362c3a706e5 0xa441c1443d887a 0x1b26042824c8d8f) (w 0xd9c24d84af088a 0x175e2eb824c8d97 0x173422946cd82de 0x964227842688a7))) (q (q (w 0x75c367c1eb0b9b 0x18a631482488da3 0x9221e3c497078d 0x127c2464445888a) (w 0x125c20f449d893a 0x129c1d58000883f 0x1b4e1bc83948757 0x53236ac2a904b1)) (q (w 0x16a432c46d78636 0x199c1c146d9869a 0x16940b783490802 0x112c12646678db2) (w 0x16a41c146db88d6 0x1b7e1bc83550dbb 0xe0a370c3590b09 0x126c25883670692))))) (q (q (q (q (w 0xffc20084af093e 0xd1a1ffc6d90b9e 0x126c1b54401846a 0x111625784448db3) (w 0x112e225863f070d 0x12c424f84470491 0xa041ff4447870e 0xa9610482a48c7f)) (q (w 0x16322d4c5a9070d 0xfb409d46e386b2 0x18a631483668dcb 0xe0a1e9c3d30091) (w 0x89416f46e786f2 0xcdc1cb42258452 0xf3425383e28dd3 0x3ce02480f30dd7))) (q (q (w 0x922375c6eb0091 0xacc30846ed8376 0x2ec0c242b3856a 0x1bbe1ab8364856b) (w 0x1ad2378c5d702e1 0x21433344af895e 0x1ad62e481748ccf 0x199a379c3db0155)) (q (w 0xae41cc4667852a 0x1bde1a982ee8deb 0xe6a37cc28b0db9 0x6ec0f646fb854e) (w 0xebe1d780008dfb 0xec20cbc3d3032d 0xf4e0b481670242 0xcac37fc2e30601)))) (q (q (q (w 0x1c0e11f80508e03 0x1b5a382c22d0689 0x8a415e46d782c2 0xafe11482be857b) (w 0xcea19ec22b0679 0x8ac219433b8456 0x8f610e823c8867 0x76a0ecc02103b1)) (q (w 0x840ee41db8042 0xc600f803083bb 0x71a0e1c1af0385 0x88415b41c7835e) (w 0xcd61118334856f 0x42a0e2c1af0389 0xd7c368406380c6 0xee61dc80008217))) (q (q (w 0x122000c3b70001 0xf3402443b787a2 0x81e21d82068093 0x11fa1e6c4910859) (w 0x124424743d18922 0x10be235842e885b 0x10aa21dc46b08ad 0x106c1fd442b893e)) (q (w 0xfc620d83f087f7 0xeba024c4a70091 0x12a421a43af8952 0x108e24b84228837) (w 0x81a000c45f0001 0x10341e5420788be 0xee620683b88797 0x76a0ecc1b103b1))))))) (q (q (q (q (q (q (w 0x6c40ee41db8362 0x76610f81d883bb 0x7720edc21f03b5 0x89c0ef41dd843e) (w 0x78611381e083bf 0xa2414b837b086d 0xec2206c3870702 0xc7221ac16702d2)) (q (w 0xcdc1834457866e 0x11ae08f814088bf 0x2c20b2c04b02c9 0x85c0e9447f8d0a) (w 0x85e18482fb05f2 0x772247c11f0cd5 0x12320eec21f07aa 0x12461a383d587d6))) (q (q (w 0x1a0224bc2a70731 0x4542d9449f805e 0x12a603f816e894f 0x16ce20885a30b9d) (w 0x502368c0970009 0x3b40584707805e 0xac430847098056 0x10ac246470b8556)) (q (w 0xedc21181da8e1b 0xd6c19583928e1f 0x19461ae86508e23 0x8be11b822f0e15) (w 0x12e60ce84b90e21 0x18d20aec15d0675 0x177c12c4635846a 0x58c19e45df8722)))) (q (q (q (w 0xc2417c433d860e 0x1e4146824c8e23 0x1c5623484928e27 0x4da319c6330681) (w 0x113c1ec4717821e 0x3bc07185068e33 0x1c7608f82ee8e37 0x4fa28cc5190419)) (q (w 0x11c4214471f87e2 0x64c0ca83b68e43 0x1c9608d86488e47 0x1c9e0ea8325060d) (w 0x2b2394c11b0e0d 0xf04332472b803e 0x14be297820c8e5b 0x1cb6178872d08ed))) (q (q (w 0xd02397c325072d 0xd742c547318bfa 0x17fe19585fe8e67 0xe4239ac2e505dd) (w 0xdd239bc32b06b6 0x9b43454739861a 0x1cf613687388e77 0x1cd417981bf0835)) (q (w 0x88c11083908e6b 0x31406383948e7f 0x1d06017813e818f 0x1d0e10e82210599) (w 0x92e108820f0495 0x1d1610e82230689 0x5023a3c01f015d 0x3409f47498152))))) (q (q (q (q (w 0x3ac058474b8276 0x464177474d8056 0x1d3e21a84368233 0x2c23a8c35904b5) (w 0x67a070c02b01c2 0x1a9c11e475381de 0x1d56015813e8d4f 0x1d5e01281250281)) (q (w 0x4723acc0eb076d 0x113c12e411d804a 0x151c26b86108eb7 0x19c2e5475d8ad2) (w 0x46617381188ebf 0xb223b0c1af0491 0x123b1c21d0442 0xa4c1bf47658256))) (q (q (w 0x1da636885068ecf 0x7b214cc4390531 0x3ac0d14439805e 0x13742a686108ed7) (w 0x36c0ac86108edb 0x6741bd837d0526 0x1dac1c083870346 0xfce1f983ce8edf)) (q (w 0x18423b8c1930339 0xec23b9c4c909fa 0x16c2173c43705ce 0xb9438e45b18232) (w 0x1dbe3b783408eeb 0xe0a3bbc2950dbd 0xa2c2e347798c12 0x145418685228b8f)))) (q (q (q (w 0x1df61cf81aa8ef7 0xdc23bfc0670d6d 0xab412d4781873e 0x184a3c2c35d0f07) (w 0xd1c1a0823b0466 0x1e1e1ce873a8c27 0x149a3c4c6d10a15 0x196c126878500fe)) (q (w 0xdfc25584b1089e 0xe8c39d478b8516 0xc3c13683748e77 0x1e407186888f1b) (w 0x1e460c7817c8f1f 0xe0c258865b0dd9 0xe423cac28b0f27 0x113c2f982590e4e))) (q (q (w 0x17240b6472786ba 0x180419f45c98702 0xab41c847978702 0x12cc1c0479986ba) (w 0x1e7638e879b8b72 0x10b420884b10edd 0x12ec20185a30b5a 0x18041a0476f8246)) (q (w 0xcfa3d0c6430f3f 0xe1a3d1c3910bfa 0x4d433846098c12 0x9403a80b08ce3) (w 0xb8415d8702804b 0xf0c055407585b6 0x1cb2226c24d089a 0x108c21b47038246)))))) (q (q (q (q (q (w 0x193c0b841d983b2 0x193e091870306a6 0x972381c75b07b1 0x104c2f2472d83ae) (w 0x19923c7c78f07ba 0x18cc17647a58b6a 0x57c089814c8f4f 0x68c006847e8f53)) (q (w 0xbca006c07b0c92 0x1a360dd868d0892 0xe023d5c163072d 0x37c0cf47ad8b8a) (w 0x60c0c580ba8f5f 0x1a7c0d147b1830e 0xece1d9813e8d3f 0x1c561678715068d))) (q (q (w 0x2aa3d9c43b0901 0x1c6405547b581ca 0x3a438a47b784b6 0x1eee13183728f73) (w 0x193a226c0e30899 0xfc4383464f80fe 0xfb61f687068f7b 0x1f0608d87bf8976)) (q (w 0x11423e1c4490491 0x9343e2c2590b6a 0x120421d82588f8f 0x11ec17f448185fe) (w 0x1f2611a834488f7 0x19aa0e9c01d03a5 0x16fc17f47cb8246 0x1f3e0ab84848f9b)))) (q (q (q (w 0x7aa3e8c08d02f9 0xab438581dd0372 0x77630182488373 0x12602483c9007d) (w 0x1c440e9c1d305ed 0x180e08d81408793 0x1f4e23685b70345 0x5fa3eac2350599)) (q (w 0xd3c36e47d7812a 0x114c12c47d98696 0xdfc25682c888a7 0x1f760eb81ee8fb7) (w 0xe0a3efc2350ca9 0x17cc36944ad895a 0x181630283828fc3 0x5ba32ec28b0cb9))) (q (q (w 0x18423f1c17507a6 0xdd23f2c32f0652 0xdec1c047e784ce 0x64c0ca86108fd3) (w 0x1fb6091813a8fd7 0x48c17986630f35 0x1fc60dd864e8fdf 0x1fc32c85d70951)) (q (w 0xe1a2ebc07f0d62 0x1bdc0b646b188ea 0x1b0c1f485a308e2 0x1ac0b746c38246) (w 0xf3c1db83af086a 0x5b403d84348def 0x1abc0ba47f382ea 0x1842357c07701c6))))) (q (q (q (q (w 0xb22154c2af0552 0x170c22847f588a6 0x1fe61cf83728fef 0x17023fdc023016d) (w 0x6ec36747fd873e 0x200607881a28fff 0x1952401c30906e9 0x1e52402c37f0c02)) (q (w 0x198e09181bb0cc6 0xa0c403c37d0705 0x202e1ce86869013 0xdf436a87f70705) (w 0xbb439081ea8dab 0x1fde2e183e88e43 0x1c361a3870d03e1 0xe4a406c2870c21))) (q (q (w 0xf0c26247318e62 0xa2c165480f815e 0x204e227825e9023 0x97a40ac45d056d) (w 0xf84321481783ae 0x206e07781a29033 0x14240ec00f038d 0x5ba40fc10101ee)) (q (w 0xd341b3482180de 0x104c2d185ed02de 0xa3436548238822 0xce619c83968d97) (w 0xda22d3c5a70c85 0xe02322c13b0c8a 0x209e0b6882586a2 0xb9a403c289100d)))) (q (q (q (w 0x8d416442e585ca 0x20a6095817a85cf 0x177a065c0cb07ad 0xd741568481069e) (w 0xacc1ca43d783ae 0x12ac11882390be6 0xca419783810c82 0x12061bc835d0e62)) (q (w 0xb22398c01d0009 0xde4363482b83ba 0x20b614886048d8f 0x20be042807709d5) (w 0x2c2418c2950499 0x292013c07b004e 0x16fc37f483381a2 0xd6c19584ab0dff))) (q (q (w 0xd6c380483586fe 0x20d61bc88348e03 0x118241bc2a704b5 0x20643354839878a) (w 0x20ee14a86b29033 0x112c126483d80f2 0x210603c883f852a 0xdfa421c18d02f9)) (q (w 0x211614583790962 0xd6c0c983330725 0x211e300837e8667 0xcac1a086ff0911) (w 0x1ecc12e46ff86b6 0x21261af834f0606 0x19c425c11502fd 0x213e4198186909b)))))))) (q (q (q (q (q (q (q (w 0x1c5607282910e29 0xcfa3dcc2910f71 0x1114245447b88f6 0x214611a828b067e) (w 0x11da38ac2350e29 0xde41c848538876 0x215e156825890ab 0x8de11b80f1059d)) (q (w 0xa3431780790d21 0xcac1eb462f81ca 0x61242dc51d10b3 0x94c17b485d9066) (w 0x82418b83c890bf 0xbea1e4c307067a 0x1f943d145cb8b96 0x21861bc828f0506))) (q (q (w 0xca419780ed0371 0x10b4234833f059e 0x12cc25a82b10856 0xde41bf87db0962) (w 0xaac0ec41b9846a 0x16c1a141d9855a 0xd0e0eb875a8557 0x3460c380d10f61)) (q (w 0x1452431c28b0bad 0x1a14055486590b6 0x1c36011870c8d0b 0x222433c23503d5) (w 0x111421440898016 0x21ae1f8813a90d3 0x4da226c2950899 0x14043b9486d8226)))) (q (q (q (w 0x1db62ba876c8ee7 0x1d6a0ecc22103b1 0x884385486f86be 0x177e1ae85de8e17) (w 0xaca03ac22500e9 0xd6c2ff42258442 0xaa611082a88567 0x8ba2ffc2230fc9)) (q (w 0x1d14309422f8442 0xc7c10483228c27 0x12ac2278784863f 0xc8e14583790706) (w 0x762314c3590c51 0x47c31a41d98362 0x113603c844c8c6b 0x1b323f2c319030d))) (q (q (w 0x12438c28d010a 0x1bac07a4873821e 0x48408b83b08dd7 0x21de1d187ba90eb) (w 0x12421c08d1085 0x21ee04888798266 0x103a43ec28f070d 0x60a3f0c7530fc2)) (q (w 0x2e40c243198632 0x22061f8814090ff 0xe561ca81590721 0x18d2441c11f0c75) (w 0x1a841b548858376 0x221e036824c8d43 0x183a040c0810869 0x19640b7460f8412))))) (q (q (q (q (w 0x1aea444c5a30b86 0xe7429a46bb805a 0xd241c0488b8a7a 0x223e13981de911b) (w 0x14ac29e88590a71 0x8d432048918a6a 0x7e418681e09127 0x454177489583fa)) (q (w 0x22662d3866e912f 0xeba435c86b0949 0x1fba3b0c76100e6 0x11cc177489b8376) (w 0x147244ec4b106a6 0xf541a0489f86ba 0x176e1bc85da9143 0x16b42dc84b10cfd))) (q (q (w 0x70417948a38806 0x48c29148a5824a 0x21c21a48a78b2e 0x190a454c16d02ea) (w 0x22b60ce88ab8b8a 0x77a457c28b0c11 0x1f9c0ef48b184da 0x194e11a86529167)) (q (w 0xc1a45ac26b016d 0x1245bc22b044e 0x46c0a748b9813a 0x22f607184189177) (w 0xde445fc39b0aed 0x2ba460c2290456 0xd642b248c38786 0x23162e183808acb)))) (q (q (q (w 0x1912463c08d0f21 0x15941b448c98236 0x232e14886de8acb 0xe6a466c5c30c85) (w 0x1092467c2290456 0x46c09d44258136 0x234e08d817491a3 0x12ea46ac71f0949)) (q (w 0xc2445b43d387a6 0x235e19587a0916f 0x67246cc71f0929 0x25c43945b38b66) (w 0xc3438b409782f6 0x236e087812e8e2f 0x154246ec17d0036 0xbcc186813d03d2))) (q (q (w 0x12c41f88473060e 0x23041c08641096e 0x15ac08f82270456 0x233c2bb4227916e) (w 0x89e113856f0dfe 0x228c413889d02d9 0x15ba2bbc1230aa3 0x89c2b588b711ae)) (q (w 0xa440748608844f 0x15be1e284aa8ad7 0x1f52413c7a90305 0x227607787d38fa6) (w 0x8a41158227117d 0x12942db819c844f 0x5d2115c36b0453 0x2f405d40818102)))))) (q (q (q (q (q (w 0x22de02c813e8177 0x69a45fc0a710b9 0x23041c048cf81fa 0x15cc2b2849b0b86) (w 0xa5c1c34227844e 0x6c2f188da8acb 0x23061ab85aa8ae7 0x8d414583791009)) (q (w 0x219e0eb8866900b 0x99c46dc1c904ad 0x23861ae858491bf 0xf2234dc69b0e0d) (w 0x238e2c383c98612 0x23961ae835b0b11 0x142473c1b504ad 0x89c07c4051844e))) (q (q (w 0x836113820c81f3 0x207a338c2270ce1 0x89c065481f844e 0x89e1af85848197) (w 0x2ba474c02f0d81 0x95a1efc40507be 0xd7c2c648eb8502 0xd7c29948ed8b3e)) (q (w 0xbc07786c091df 0xe8c1cf859491e3 0x23ae0da88ea91e7 0x4da445c8f31115) (w 0xd7c2c548f58f56 0x72c12b48f78b3a 0x23e61ac85328397 0x832451c8a302d9)))) (q (q (q (w 0xd642c441cf839e 0x13b247bc8f706ae 0x23f627b88fb86ba 0x1682472c8e511d9) (w 0x10b43e447338e66 0xd34372816c91db 0x23fe3cf8380869b 0x2da480c2bd0735)) (q (w 0xdc02840fb81f6 0x3ee01b80fa9207 0x13ca482c033016d 0xd32483c4ed06be) (w 0x23842ca434d8236 0x242639787c891c3 0x1e5a485c8010c21 0x227c293490d864a))) (q (q (w 0xd74282489f869a 0xd742bc490f8a1e 0xa8428c49118b06 0xe34302429b8536) (w 0x3bc1a4828b0b8e 0x1c8c15886d2871b 0x21c1d783b1079e 0x5b40ba806502ce)) (q (w 0x12dc20384ab0be6 0x1961bc828b0706 0x228a014c0290869 0xec608d879d06a6) (w 0x14662d684b10c85 0x3c41db843502da 0x1dc40ce81a3032a 0xde400387ad0236))))) (q (q (q (q (w 0x152c2b88133000a 0x14ec2d0852509b6 0x198c47145c78b26 0x15f2302c5550af2) (w 0x181419183b10792 0x9ac447827306f2 0xf161e2840e8763 0xf24302c8850a41)) (q (w 0x9cc1d8851b0a2a 0x163a1d8c26b111e 0x15ec2ab83c91136 0x223c13983b10a3e) (w 0x22142cd43b184d6 0x16542c1855f0792 0x9ac44782730762 0xab407487d28763))) (q (q (w 0xde441d46638a06 0xec61d885c68da7 0xc8c2c383790f29 0x9cc447826b0792) (w 0x1f4e21683468b8f 0x9ac2e386630af1 0x118c2e186e68b8f 0xab4074828d0596)) (q (w 0x171c2aa855309fe 0x1a722e3c26b04e6 0x3a414681bb03ba 0x157c2c1850f0b36) (w 0x223c13583c90b8e 0xa543c941dd84e6 0x141c2c785c786f2 0x7742ca85570af6)))) (q (q (q (w 0x223c13583c91086 0x8d441541dd84e6 0x14dc156828d0376 0x14d4298852b09f6) (w 0xf240ee853d0a66 0x210c135888f04e6 0x198e048800483bb 0xab407483791059)) (q (w 0x1e4e42183b08d3b 0x162c15688390ba1 0x1e4c28680e90b42 0xec40ee85930a76) (w 0xec61bc86f883bb 0x12943c9c3f111a1 0x20e62d383669057 0xa0c1478029086d))) (q (q (w 0x1fa408d85cf0282 0x15342ba855f07fe 0xfc42e1883909ba 0xd9c252849b080e) (w 0xa441c85268053 0x2040b6402983ba 0x8412e84d28103 0x228e08d88a89137)) (q (w 0x1eba387c21f0e1d 0xa2c1c347af832a 0x9a441c85831153 0xd9c24d85c30052) (w 0x113c3a8402983ba 0x20e42ca48e38932 0x5a403785a49227 0x20643a808080df))))))) (q (q (q (q (q (q (w 0x169606c80e7076d 0x1bc04089158832 0xa448949178a0e 0xb409f402983ba) (w 0xa3614686c8805b 0x113c364c7830a65 0xa2489c3670932 0x1fa43b940299086)) (q (w 0x1b7c148828f0506 0x1dc409a805100a6 0x16dc2e180a30f5e 0x77401484a50936) (w 0x68a3b9c1dd0cde 0x246e287891981d2 0x163433984a50b6e 0xa40ee8773123b))) (q (q (w 0x36407383ba8053 0x201c3f481a3087a 0x19bc2d385948777 0xa60ee80290b2a) (w 0xa429a86c90a79 0x17da014c499089e 0xa41b145a78166 0x8412f402983ba)) (q (w 0x1a96352850483bb 0x1baa364c1d709fd 0x6540a0805980b2 0x67408d81a30ee2) (w 0x2043b889148ee7 0xdaa037c50700de 0x2f43b948e391c6 0x1dce26a8567014e)))) (q (q (q (w 0x19bc25283f10b6e 0x12942db840700de 0x159c2a284d50cde 0x9a440b852a80df) (w 0x1fa448549158a62 0x126c2e188a8923f 0x15e2491c3671243 0xd9c24c844f0f06)) (q (w 0xa0c147891e924b 0x150a493c6e7123f 0x249a494c1b110ae 0x113c494849b0b86) (w 0x16dc3d787710932 0x153a493c367094a 0x88c2b6856307ae 0x248c4928269124e))) (q (q (w 0xab40ee43d78052 0x126422783d709a6 0x1cb42af43d786ce 0x167c2c6858304d2) (w 0x113c014892307ae 0x16521ebc3670932 0x12941f885b70ee6 0x101c199891706ce)) (q (w 0xd9c24c84a50be6 0x159c2a284d506f2 0xf5c28f85950b22 0x16c07943d78052) (w 0xe5416582c9018e 0x1dcc14589148ee7 0x14b40538533055a 0x11a41bc8539099a))))) (q (q (q (q (w 0x1264251844f0be6 0x14f429a88cb06ce 0x21b21ebc02907ae 0x1dce0c1815f82be) (w 0xab4436c45104b5 0x162c13585789197 0x14341358502922b 0x4843b086b6922f)) (q (w 0x8dc03283cf022e 0x196c23483330f5e 0x12c425a85f30b6e 0x1574032c4ab096e) (w 0xc8c14586230dce 0x152c26d859d06f2 0x19437347618ae2 0x15542c483790516))) (q (q (w 0xc8c26985630a86 0x4ea032c76104e6 0x46c12f863d8c7a 0x16742c581d7055a) (w 0x964462845084bf 0x15723b0c2ad06f2 0x1d8212fc62704be 0x24542bf855303ae)) (q (w 0x194313825f04d6 0x46c31e825c80cb 0x21c41a8865c84bf 0x75c12f463d810a) (w 0x9cc2c6855f04bf 0xa403285a10b3e 0x9cc432406587ae 0x19429285270a46)))) (q (q (q (w 0x1612032c3d70052 0x1644139855704be 0xa4032851f0b26 0x2244299406587ae) (w 0x19412fc53b04e6 0x162a032c02907ae 0x247a1ebc3230762 0xde419986df0f5e)) (q (w 0x134c2b185430b12 0x126c2f985b70b86 0xa43378499094a 0x3c42de465d8b16) (w 0xcc414782830c22 0x15fc2b088550dbe 0xa0c35d86108ec3 0x1b7c0eb8331051e))) (q (q (w 0x142c28084ff10aa 0x5f40c68919055a 0x1ebc3b08269012a 0x10bc49481dd0ee2) (w 0x128c22785f30b6e 0xab43378499094a 0x3a422985d08ec3 0x5f40c6891708a7)) (q (w 0x16042ae809503ae 0xab43b0859d0c4e 0x19401483d70cba 0x197604685f687af) (w 0x8bc17483310601 0x141407485d1059e 0x17cc23483330cba 0x12ac25a85870b7e)))))) (q (q (q (q (q (w 0xde414586e70f2a 0x134c2a185890aaa 0x140a117c32304e6 0xab40eb884308a6) (w 0x8bc48a85530afe 0xf5c1b0827304d6 0xeea117c0650052 0xeee28386e7052e)) (q (w 0x170c1bc83331086 0x129424d85f30b6e 0x1942c9836b0932 0x15142b380290b22) (w 0xbc21ebc22f09aa 0x114e17181bb0f86 0x11422e8c5e30b1d 0x19760eb825d119a))) (q (q (w 0x16442c282730aae 0x8be11783d70052 0x97c11789130a69 0x1dca117c029045e) (w 0x16dc032891b031a 0x14f42ca836b094a 0x97e014822f0b42 0x45422985e30b35)) (q (w 0xa2c059859f02fe 0x9cc135855f0b06 0x194117859504be 0x208c0ce40298052) (w 0x8be0eb81ec80cb 0x5fa12fc09102fd 0xcc00243d78cc6 0x5a400f808888a7)))) (q (q (q (w 0x173c0a0817502ce 0xcc448540898236 0x16dc19988550f5e 0x129414782830be6) (w 0xab433986df0932 0x198430a433386f2 0xa0c48546158b32 0x1ebc3b886e7051e)) (q (w 0x101c1f880888cc3 0x21541988661096e 0xab426d854b0ae2 0x205c2ae46638a4a) (w 0x95c0da86150392 0x170c21d86e70502 0xab425e84c308e2 0x168c1f580888c2b))) (q (q (w 0x152c33184110826 0x19c39246638a4a 0x114c05b47618a4a 0xec61d8892488a7) (w 0x1e562c083230b15 0x22428e43b18762 0xfc42038245014e 0x113c49480bd094a)) (q (w 0x113c3c186ef0932 0xcca044c6ef0932 0x12942db89190a02 0x1a9415681dd0dde) (w 0x1bbc24c844f1252 0xcca044c0890667 0x2261d880891086 0x91405386150cc5))))) (q (q (q (q (w 0x1cda199c58b017a 0x143436384ab0be6 0xde42c582ad0666 0x210c34e850c8667) (w 0xa4044858b0666 0x3a43b043338762 0x25404780890a1a 0x14ea044c3b10666)) (q (w 0x22604483339226 0x68a1d8c2911111 0x20822d2c7710b4a 0x1694040c08102d2) (w 0x198e14a86a28c2b 0x22604488390b25 0x1472351c44f0f05 0x12941b246a58ce6))) (q (q (w 0x1c8c21a85ce8ec3 0x68c46580f10b46 0x136c2a58571033a 0xab400383c50b16) (w 0x2242ce88790b16 0x1852003c8390a4a 0x90a1e2c5b7080e 0x53433e427f84fe)) (q (w 0x1400e82570c1e 0x5fc42181350266 0x16740038795012a 0xccc04480291072) (w 0x164c037851e800f 0xeea037c0070a6a 0x16dc2e188430ee2 0x15142b384a50936)))) (q (q (q (w 0x164c037836509aa 0x13fa003c0070a6a 0x18d2037c50b10b2 0x8d42a94089836a) (w 0xeee426883a8667 0x1a307c2e30f39 0x1262003c0290d8a 0x109a30ac3631026)) (q (w 0xf3425046358eb6 0x23242d043cd83da 0x9723c1c0070eb7 0x7e42af479583aa) (w 0xb3c0ea81e5045a 0x6d405b80d704ba 0x8c46a83668f3b 0x1adc31480670f3a))) (q (q (w 0x16d4234858d0516 0x126424d84a3089e 0x16842ca802906ce 0xa42c186c5000e) (w 0x1aec1544629800e 0x18a41d385c08d6f 0x18a600385270f06 0x8d40d187d30829)) (q (w 0x210c48e478381d2 0x1b142d0479d8b2a 0x14f401486290f3a 0x7041784007800e) (w 0xbc602d86ea8053 0x18a609f874b0061 0x1a5a014c1250051 0x1cc1264125861a))))))))) (q (q (q (q (q (q (q (q (w 0x1ebe43481ea8f3b 0xb9a3e1c30f0cad 0x194c34a42e7855a 0x1be03785048ca7) (w 0x76a410c2950a0d 0x19da210c25d0842 0x4b40bc48238bc6 0x213641480050122)) (q (w 0x6bc2a0866509c9 0x21d421a816c8ccb 0x10d43f4843690ab 0x168c08d84ba90b3) (w 0xf4c25448698822 0x70e20f81c287a7 0x13b2438c0ef0e49 0x1c27788918646))) (q (q (w 0x2032465c8631193 0x12c437387670fd2 0x12ec32485ad01d6 0x1d3a406c37900fe) (w 0x168c444816f050e 0x101c3b586f68e9f 0x48432184b70b6e 0x159c08bc80d022e)) (q (w 0x232c46484d50a8a 0x1bde45681950326 0x20362e187e90e9d 0x1daa464c8ab0ea5) (w 0xde43f987230f5a 0x150426885191197 0x13ac2bd88c90ac2 0x146600386f70236)))) (q (q (q (w 0x12f41bc86510a65 0x194603f828b095e 0x65a37bc7990a65 0xf6c38484cd0a5a) (w 0x65e271807f095e 0x204237bc1590ded 0x65a384c2b1018a 0x1fc25784bd0dee)) (q (w 0xde4328870909c6 0x14d414584af08c6 0x14c400384e300fe 0xab428e41978a32) (w 0xc6618c88268a33 0x282328c0090091 0x8d431746f7817a 0x1c2608787688c5f))) (q (q (w 0x204612e87190159 0x209e0c6809702f9 0x5f2448c0071121 0x16dc40d45ef8bde) (w 0xde41c184b71193 0xe240cd88910516 0x1b4641486d09123 0x1de2485c4690e85)) (q (w 0x634283871b052a 0x1c27783790c36 0x9140cb88910a3e 0x2823bcc3890336) (w 0x7c1f94891904e 0x46409e814f028e 0x22520a3c11f0eea 0x17840978311003a))))) (q (q (q (q (w 0x2dc16b80f9026a 0x12dc1f8813d0046 0xdd4343810f022a 0x1ecc182401d84e2) (w 0xfce0eb825d05af 0x14409a865d0a45 0x197601a80330a2a 0xad63d4820b0569)) (q (w 0xe0a343c6d309f1 0x21ec0bf46d3850e 0x17541f082f28eeb 0x1ece2c385050376) (w 0x1e6e0dd879b05e5 0x19c046883b0a15 0x162c39e855490f7 0x16743c6855a9227))) (q (q (w 0x247613888029237 0xdd248fc5e30ee9 0x5c05b49258622 0x4d409980f9025e) (w 0x13cc37f84f0924f 0x24b646b84f29257 0x24b41bc88d710f5 0x246e46b891a90f7)) (q (w 0x1de41bc801d0701 0x178c43d892b02fe 0x175200ec87b02fe 0x21ee1bc83c5096e) (w 0x19c08d86e502e9 0x46c44084b68dcb 0x2dc01188818c86 0x21ec28580ff0dca)))) (q (q (q (w 0x15b42a4852304e2 0x1de446b84f309b2 0x654375401d803a 0x24ae3b8819d0346) (w 0x17942e2c5c50ba9 0x24c60c685f4925f 0x5ec0be810f0f11 0x24ce285818d0f13)) (q (w 0x203449ac3e9027d 0x1efc2eb81210526 0x1e342ad802f0f7f 0x148c03f876f0b2e) (w 0x15241bc892f1266 0x1de446b84d90ada 0x6f4406401d803a 0x175c149807f0f4a))) (q (q (w 0x1cfc2fe8744837b 0xac01786a68bfb 0x64c0ca81168d4f 0x1044090874e822f) (w 0x11fa324c1a30c92 0x11fe075876b0056 0x12dc1f883bb0275 0x249a1ddc4df0baa)) (q (w 0x1dd448e861b02ee 0xeee41383bb04e2 0x2dc033808b0d0d 0x3e428e80050cba) (w 0xeec27082710146 0x743bc81350266 0xa1c3f543bb86f2 0x10442e183830fd2)))))) (q (q (q (q (q (w 0x197643d83791256 0x10441f488b70345 0xb0432e88cd0d0f 0x1a1c375474f89ca) (w 0xa4c3b386090b86 0xb04272887b0e9e 0x1a1e0ca819306f2 0x1d3e0d787ef0a8d)) (q (w 0x197437582930c11 0x144029874f10f6 0x4d4343891d0146 0xeec0ca81930582) (w 0x5b2029c01d0ef2 0xeee2d185c310b2 0x1d2c09f86ed0061 0x12dc25883f10cb6))) (q (q (w 0x1754264403186fe 0x2dc1f4808b0b86 0x14407c8033027e 0x28c09a8133000a) (w 0x14c00f84c704e2 0x22b41bc801d0ef2 0x1a9a00ec3790bfa 0x4fc00f80a90496)) (q (w 0xfc40ca81930c82 0x16dc0d184b10cb6 0x14e1bc8381096e 0x200c3c688b10791) (w 0x1de416080528117 0xbb200ec8ad003a 0x72054c1af0366 0x172a00ec3790bfa)))) (q (q (q (w 0xfac09f424b822a 0xfac08f813a8b97 0x36c3ac465d8826 0x88c11085de8d0f) (w 0x672353c563043e 0x9b41b746ed8766 0xa541e3803086df 0x65402d82f10e46)) (q (w 0x12dc2db819d0346 0x1e843218641065e 0x16642b884db06f2 0x20e400e87790582) (w 0x13d448f859c8063 0x1623a5c01d0a4a 0x1d6609f8059803e 0x20e43a547a5818e))) (q (q (w 0x14a018c8d70062 0x1de416088ad0ae2 0xc60188839003a 0xeea029c11f0c89) (w 0x21c039843710ea 0x1b9c3b38649050e 0x68c20885c30fd2 0x46c31d43bb86f2)) (q (w 0x21ec1dd86eb00ae 0xb042a584db0ae2 0x64c1bc801d0ef2 0x17543ac4649832a) (w 0x16dc1f885c30346 0xd94252849b0bfa 0xde43bc82c10c92 0x45a2fec1950326))))) (q (q (q (q (w 0x45e2a584db0ae2 0x17f600e85fd1132 0x10dc1dd83d30f49 0xd94143854b09b6) (w 0x17b42ea86e70ece 0x17cc2d185c307d6 0x104c1118329065e 0x6742ed840f0822)) (q (w 0xde400e87790582 0x93a018c0310bfa 0x39c0d143bb802a 0xf4e00f813e81cf) (w 0x1cc2edc16902dd 0x17f61a6836480e7 0x1c3a324c34d0d95 0xd7c40b40218042))) (q (q (w 0xd0e1af83428d97 0x1942172c1b305c9 0xd7c1f9405580aa 0xbc610e82f087e7) (w 0x1b52328c3591179 0x7c02a46d58506 0x1c3e47d803080ab 0xf243ba81150f65)) (q (w 0x78c1a4824503be 0x3a448988e08e97 0x1d642e281a08eb3 0x210c47283490e96) (w 0xe9a2e2c843121e 0x1e823a5c60b123a 0xd741c485c50716 0x227c387803106aa)))) (q (q (q (w 0xe2439980310712 0x24ca1c5c03106aa 0xc41ad8349125e 0x17bc0bd45c58716) (w 0x4cc497890f031a 0xe2c01883890692 0xe24018889f0b8a 0xe2e44f801c8063)) (q (w 0x5022e2c8270a09 0x4b40bf405980b2 0x63435541418122 0x1aae04e88788bdf) (w 0x23f40f2822504b1 0x5fc08a82f309da 0x12c422784730d56 0xcbc11882390956))) (q (q (w 0x1e8432083810652 0x98c273880309e2 0x131c1bc83890e7a 0x224c27341e589ca) (w 0x79436284ef04ce 0x13cc1bc83890336 0x235c01884eb09ea 0xbcc0f4813c83cb)) (q (w 0x12c408a83f108e6 0xe042a98775096e 0x15f42bf873d0c82 0xc7c18e41e986f2) (w 0xa740028111041a 0x225412b80350482 0x12c423982f3036a 0x19041c08325045a))))))) (q (q (q (q (q (q (w 0x9c41bc89250f42 0x249c04a817f022a 0xc76138809502fe 0x5fc18e89270b2d) (w 0x7a613881e9012a 0x254132892702fd 0xc40f485810b3a 0x15fa0f4c1e511ae)) (q (w 0x160218ec74b0bf2 0x66c0f4831d0bf2 0x79446b80310712 0x1ccc48a837283d3) (w 0x7a400383a706ba 0x79401883890336 0x13041e8870083cb 0xc761bc889283d3))) (q (q (w 0x98c277826709ce 0xc7e1a6801d09d6 0x1382355c0cd0149 0x1fdc321431f863e) (w 0x24b2387c7ed0e03 0xc7c38784f11006 0x8c402a431f89c2 0x46c32088810c76)) (q (w 0x79418f405586f2 0x9c444f8006863f 0x794018851a8e7b 0x247446b857e8e97) (w 0x66c003870f0afa 0x1d2c1a6801d0712 0xe3c2b7474b863e 0x132c3d083810902)))) (q (q (q (w 0x14741bc85170a26 0x181c37f877b113e 0xe2444f438f8712 0xe3e1c785208903) (w 0x1442b7c0931209 0x4cc09a800501f2 0x1c3c1c747598146 0x66c3ac80068eeb)) (q (w 0x1d2a3acc34d0712 0x1dd60f2831f0eea 0x1dd446b87590b2d 0xe3c1c4819b0e7a) (w 0xe3e0f2831f0e96 0xe523a5c06711cd 0x12241a047598be6 0x75c182832b0b7e))) (q (q (w 0xcac3c685150a3a 0xe240cd8481000e 0x1dd448e85228eeb 0x66c1c48481000e) (w 0xc0c1a9816c8903 0xf9c1f485bf0b46 0x1dd61a6811b0276 0x1dcc0c880bd00a9)) (q (w 0x15b40cd81950326 0x1e3448e855b115a 0xd341c4819b000e 0x79418f88d70902) (w 0xc42c0431f871e 0xf1402c81a2871f 0x64c0ca85b707e2 0x120625b864280b3))))) (q (q (q (q (w 0x15c426d854b00b2 0xe240cd80070582 0x79429284f5069a 0x95a02cc8ad063e) (w 0x72a3bcc1d10126 0x46c02c40938126 0x16618f81e50a4a 0x24420f2c7790009)) (q (w 0x1c1a3bcc3890062 0x742a987018e02 0x15f434d82ee8f43 0x1e841a580310aa6) (w 0xc408f857c8d37 0x2ba34dc0590d36 0x9dc12c43d987b2 0x1e9615687e08f43))) (q (q (w 0x95a3d9c8ab0bc9 0x26c14f817f0e62 0x16408f87008fc3 0x1ecc3f084fe8e03) (w 0x17bc27f47e184c6 0x4cc3f085570d3a 0x145434d80590aaa 0x1a7637f87010ab6)) (q (w 0x2760bd809d10e5 0xd761ae881307b1 0x14221d9c3b30bc9 0x16401783b30bde) (w 0x1a74290869b0ab2 0x27604e817c87b3 0x77234dc70f07b1 0x1520eec7470e32)))) (q (q (q (w 0x1a7601785690d5e 0xf7421a84130b49 0x64c08d869c8b4b 0x15644568059032a) (w 0x1d1e156889c8d3b 0xf661ec869b0d39 0x242a34dc34d0f49 0x1cfc2b384c301de)) (q (w 0xbc1ef469d86f2 0x75c1ae43df81de 0xe2c28d435d855a 0x22c46b87888717) (w 0xc428d8503031a 0x23a42a9408b8712 0x22c0718779003a 0x1de601788808117))) (q (q (w 0x176405881210b49 0x2c607180770d5e 0x1fcc43a806b0fc5 0x101c3b587230243) (w 0x1de42a945a58b6e 0x164045834d003a 0x634283408b87b2 0x155c28f878f0c36)) (q (w 0x15ea1c6c01d071a 0xe361c6855311e2 0x176628f89310a0d 0xe36045838d00b1) (w 0x22c1c6834d032d 0x24ca045c3890336 0xfac20985e511ae 0xbc48d4197827e)))))) (q (q (q (q (q (w 0x98c4018059032e 0xd0e1a183e6832f 0x200c291813f0a3a 0x65c28a8263005e) (w 0x65e04583d900b2 0x104439185a30101 0x142c03b85e508fe 0x235c2b6854909b2)) (q (w 0x156c2b68054871b 0x64c1c680bd11ae 0xe364568059032a 0xe321f3c1d70ee9) (w 0x22c1ec82631006 0x1b1c27f4197832e 0x104401785c30aae 0xe3638d81a30d82))) (q (q (w 0x148c077802f06b9 0x17bc2ec85150a3a 0xe321aec38d017a 0x203c3cc447f817a) (w 0x17bc28a851d005e 0x11fc2ec80ef071a 0xc24183832506f2 0xbfa1aec1df06ba)) (q (w 0x169424042ff85d2 0x1a7426a8545071b 0x46c465447f869a 0x15542a184d307be) (w 0x176631588ca87bf 0x1e64198811b0cc2 0x156c2d284b7098a 0xab40ee87470a7e)))) (q (q (q (w 0xde423f80ef07be 0x24a2198c34d0d3a 0x131426185a50876 0xf7c15681dd0f32) (w 0x1a741bc847f01de 0xc241838325069a 0x16420eec33103be 0x1d4a198c3790972)) (q (w 0xcc61bc83310f5a 0x13542a281210d0d 0x101c3a98771033e 0xc941c984c50b6e) (w 0x7741988309060e 0xde41ae834d0d3a 0x22c1ec805903be 0x9040e7408b832e))) (q (q (w 0x15743808598832f 0x1fcc343419f8116 0x12dc2db84070346 0x7760c986430252) (w 0x1fac38f84b70fd1 0x19c35982870526 0x16401783790a96 0x16042b8855d09b6)) (q (w 0x63430f43318116 0xe4e14386b286bb 0x23a4075833106b9 0x16040cf878f0a1a) (w 0xcc6045855d00b2 0x16419881170a49 0xeca08bc08b0b02 0x157402c8331805e))))) (q (q (q (q (w 0x178c2e943d98116 0xf6428643df831a 0x67e045819f07be 0x15c42a580b100a9) (w 0x14942ae802f09b6 0x64c0ca80590116 0x1564568117033e 0x140a045c7b300b1)) (q (w 0x22c1c5818d0062 0x1ce428540b18712 0x63404585090dfe 0x1543c6805504da) (w 0x6740ca81468117 0x145c02c876b0ee2 0x12dc1f883fb0b6e 0x14841c084b108e6))) (q (q (w 0x43c31b411786f2 0xc3c35e8099000a 0x66c0c841478392 0x22c08b8147033f) (w 0x672045c0550162 0x2c624085b70b4a 0x15042b084d100b2 0x76045834d003a)) (q (w 0x1c3c26b85690161 0x77445640b18e9e 0x22c0588058822f 0x1408886368163) (w 0x1af404c80bf030e 0x67a04cc1c9061e 0x74045809902d6 0x19ea00ec0550162)))) (q (q (q (w 0x22e018857b06f2 0x99c1c4819b0d89 0x7402a80590116 0x22e1338372803b) (w 0x26636380770d69 0x61a058c2670c59 0x13c05240bf8f52 0x7445f8058828f)) (q (w 0xe400b8636803b 0x7240fd81f700be 0x17e18788b30073 0x5ec1ba81470e2d) (w 0x99c1878038833f 0x1dac010825c8073 0x12ac25b844f0b6e 0x6540c9860f0c86))) (q (q (w 0x1641bc805503c6 0xe2400e87330b16 0x64e00e8599115a 0xe3a0cac3bb0975) (w 0x63406141dd803a 0x38c286809b053e 0x220c0d1803d01ae 0x16dc0ee837900b2)) (q (w 0x166400e8643096e 0x45c29241fb803a 0x136c2b8859903f6 0x45e00e80590a96) (w 0x178c33b85e90b39 0x38c0d18415085a 0x1640fdc3df0a1a 0x7408b805503ba)))))))) (q (q (q (q (q (q (q (w 0x152c1c68058822f 0x22b400e857109b6 0xe2c08b85248717 0x7ec0c94117803a) (w 0x16400e805503ba 0x68c08d85d880ab 0x3bc2b884db0a96 0x45c2c985250d36)) (q (w 0x742c58059003a 0x1f3424c401d80aa 0x1660c6850480ab 0xde400e83550b55) (w 0x64e0428174822f 0xbe20fdc2870491 0x52c0c141d383a6 0xbe608a86448297))) (q (q (w 0x1b4a1c5c3790e7d 0xa4c1c3438d86fa 0xa5403c84ae871f 0xf6608980048777) (w 0x14341ce88370731 0x21740c6850f0a0e 0x170c457888d0b8a 0x68c2078411089e)) (q (w 0x113401880a70b7a 0x11fe18d87a88877 0x5440a78011007d 0xfe0ac879e8023) (w 0x441fa848b0681 0x55c0ac843d0796 0x54623f81868023 0x14341ce8833072e)))) (q (q (q (w 0x22fc0c6850f0e36 0x10ec0718031014e 0x150c26986108797 0x38c02c88be8903) (w 0xadc47140598876 0x13f420d845d056f 0x1fa41c788bf031a 0xd9c24d85c3071a)) (q (w 0x38c018805906b2 0xf2c21d80ef01b6 0xe6c334861c80b3 0x10ee13e861c8797) (w 0x61225cc1850732 0x13160c684c384fe 0x16962b183590c29 0xa5441d83490f8d))) (q (q (w 0x158c262850100f2 0x164110821f048a 0x87c12c856280b3 0x12062b184808a03) (w 0x340d1880d0821 0xa4c03f80eb001b 0x3143db45c58bae 0xa4c03f800c8ba7)) (q (w 0xc4242400d8bae 0xe7437a82428bb3 0x183e02c8525048a 0x238a30ac0590a39) (w 0x106c22e82b70192 0x170c1c687e9071e 0xc430a86730936 0x16428985170582))))) (q (q (q (q (w 0x9fc0c342b78c1e 0x183e017893488bb 0x161c3c38555037a 0x162c26985630ede) (w 0x174a30ac2b70a86 0x1fa400845d38192 0x15c42e285d9007e 0xa4c143854b09b6)) (q (w 0x18542e985d7052a 0x4615b834d00fe 0x1caa01fc5c50bb1 0x102a2e2c89b0e32) (w 0x59c0cc80150002 0x1cc25d84a9049e 0x116422884070b6a 0x174c018803f0a02))) (q (q (w 0x61a6807f0b8a 0xd340d887c50cc9 0xcec18d884e807f 0x6f443644a9814e) (w 0xfc1a6807f0b8a 0x15620dec0a7048a 0xe740de876f0c16 0xfc1a6807f0b8a)) (q (w 0x1d20dec0a7048a 0x35c25481bd04da 0x40238155001a 0xe5c15385c5007e) (w 0xa04008839d0732 0x91405386150bae 0x615b807f069a 0x126a006c2210a01)))) (q (q (q (w 0x461b38351118a 0x1fc1a6800108b6 0x18c425d4001856e 0x1f3a01fc11b1176) (w 0x1c9401f80db01d6 0x182201fc07f0062 0x556145807581de 0x16400081bd8a3e)) (q (w 0x13542b3803e856f 0x600082b710c6 0xade069827d0579 0x149c2ba84dd007d) (w 0x6018800100b2 0xfe18d81610675 0x1bea02cc36f0a29 0xd141668161864a))) (q (q (w 0xdbe11d82ce8637 0x19d222dc18d0a19 0x422d818d0452 0x51c09b445b917e) (w 0x131612284c48953 0x9b427f802f0dd9 0x1314000839d06e6 0x141c38d88ae8b8b)) (q (w 0x116e22d84c50b8a 0x2032262c0010339 0x10442d185b5032a 0x6562eb8293098a) (w 0x1fc2b8854b09b6 0x1a9400082288b8b 0x1942e242298a4a 0x196000822900fe)))))) (q (q (q (q (q (w 0xd1c123874d0479 0x1484171838705da 0x11043a085150f0e 0xe341c787e90836) (w 0x170c1ee83eb085a 0x1044209841508e2 0x144c28b82c1098a 0xfac3a080588453)) (q (w 0x8a4291819d0826 0x131202cc39d0002 0x19402c822990d2 0x13540ca405988b6) (w 0x218c03f85450ace 0x16622d8059037a 0x1492032c0010455 0x4a434a41958d4a))) (q (q (w 0x1420dec5570b1e 0x113402c422b8672 0x91e03c883080b3 0x172a226c42703d9) (w 0x6340cf445b805e 0x143c22d855f04da 0x104420985b5048e 0x168400080a7033a)) (q (w 0x149a000c0590062 0x16401880010452 0x40aa85948003 0x603280590062) (w 0x215202cc39d0f75 0xa3c21b816f00d6 0x1fa41c0838706a2 0x556108829880cb)))) (q (q (q (w 0x170c0b7807b00c9 0x10441a8837d0b46 0xe02032c81b0cf6 0xc8203dc43706fa) (w 0xe7415e416f8436 0x182c47a419f8736 0x8a608f85368423 0x13da190c4490d1d)) (q (w 0x112600e85830002 0xbfa22dc30f0d2d 0xa3c21b42ff864e 0xe5a262c7e9070e) (w 0x1dca26ac183007e 0x112c38945c585fa 0xdec1bf45d3852a 0xa4442184fa8bb3))) (q (q (w 0x202c29a4615870e 0x185632186150a7a 0x14f414a865f0dcd 0x19c29b81bb1016) (w 0x185230ec08d09f6 0x1a4430fc65b0962 0x23427d861d0a6a 0x92230ec53700ce)) (q (w 0x6ec29a828b0c3e 0x212c3cd461f8a56 0x187c405853d06f2 0x187629b852b0c3a) (w 0x185425884730e39 0x1874092853905c6 0x187e22d861d8a6e 0xa2c315c2350d61))))) (q (q (q (q (w 0x14d430f852b0c63 0x14f446b85388c3f 0x187430f880b123a 0x187e315852a8c3b) (w 0xa443358539024a 0x17bc0bf84fb022a 0x14dc30a84b108e6 0x14c404a85350bf2)) (q (w 0x249c29c46158c3a 0x17e408a85371032 0x14c4135809502fe 0x1854405853d0c3a) (w 0x18760c684fa8c2b 0x8d444546458ba6 0x197e1a083470656 0x67a330c32d0609))) (q (q (w 0x19a6192839b04fa 0x28c0af8301030e 0x1a4621d81868d0f 0x1a6e1a683590a39) (w 0x201c2b280e70c21 0xa441c3469d8fd2 0xe3c1c684368d4b 0x440b646af8fd2)) (q (w 0xd9425284070023 0x176a35ec11b069a 0x46c00845db80d6 0x462528407069a) (w 0x1b0635e85ef0a21 0x1be2362c9310a6d 0x16c429b46d391f2 0x924033807d06ba)))) (q (q (q (w 0x16d423884af110e 0xdec1be83670936 0x14a427186d30692 0x1af428884cd0a5a) (w 0xd7636085310516 0xd8c24d84710e39 0x5e22d8c7d90692 0xdfc2588473112e)) (q (w 0xd74046818d0b62 0xa2c3ec86bd0a22 0x144436286c10a62 0x1e4c25b41798d7a) (w 0x16c61bc835d8702 0x23dc1b246c18a7a 0xd8425885ed0d8b 0x2234323867e8da7))) (q (q (w 0x191e2cb86d3023e 0x170c238811f0cfd 0x1b9c3ac84aa8cff 0xb1c0aa46d386f2) (w 0x16ac1c3834706fa 0x10b424d85c30fd2 0x7c20aac3650942 0xe7c1cc45ab8046)) (q (w 0x4ec08d85228ddb 0xd341b284a507e2 0x117237ac59d0a46 0x1bee0bf809502be) (w 0x1c0600084f30bc6 0xbcc0da86931129 0x156c13986fb022a 0x8b411a83f108e6))))))) (q (q (q (q (q (q (w 0xe1c35884b70962 0x13cc38085970516 0x142a179c5390002 0x14e22b5c5ef0ad6) (w 0x15ae2b586fb8312 0x1c062cf801d0a71 0x15ac2bf818905e5 0x13cc00086fa85e7)) (q (w 0x15ae179859104e2 0xe8c2cf80310a71 0x15ac1b946fb873a 0x15ae17985910df6) (w 0x15fc43b80590e01 0xd8417985910ad6 0x19fc36c40598c36 0xbcc2f1859685e7))) (q (q (w 0x1b66046856b82fe 0x167237dc67f0935 0x13ca362c0590d8a 0x17bc28580950bca) (w 0x1b1425285b70a72 0x1642ce86470bee 0x934033856a8d8b 0x15fc28582950896)) (q (w 0x1b6402c859d0d8a 0x427980590b3a 0x16629c86c50afe 0x16602c81890ee5) (w 0xdcc1b882730621 0xc8619086948897 0xaf22b5c1550345 0x62c46742bd8582)))) (q (q (q (w 0x1b6644486f28d8b 0x19f2379c0590a46 0x1b62387c08f02be 0x62c28580e50522) (w 0x1364032853910ba 0x13cc033856d0a92 0x1b6602c85230e1e 0x1b321c9c37d0725)) (q (w 0x1b36359828b06a2 0x1c3e14580590a46 0x15fc14580670d99 0x1b3636c80590a46) (w 0x5d236cc8550d5d 0x21e043824f002a 0xd84127c0590de9 0xd8c3e984a08deb))) (q (q (w 0x229c2a84717846a 0x154617580590a46 0x165a38cc28b0d61 0x156c13986c30c5a) (w 0x16429180230c62 0x1822361c6f50b3a 0x1c7613980b701ae 0x1c74391c62b0ab5)) (q (w 0x1b0c37a859d0d9a 0x148a361c5390516 0x1c8a38ec0590b9e 0x4c402847258516) (w 0x2dc01a80a3000a 0x1c3a07dc0fd01f6 0x9cc07d850b010a 0x16429186cd0e4a))))) (q (q (q (q (w 0x3ee37a859d0d86 0x167c35184ab0c85 0x164291834d0ffa 0x167407d857f0b12) (w 0x1fbc2cb46a38dea 0x1b0e02c8523061e 0x105c21684690635 0x8d406b81a3082a)) (q (w 0xc6c38680b68637 0x181c361855b046a 0x1b341358257036a 0x3ec2bf86f50b3a) (w 0xb0435180070a72 0x3ee02c8523069a 0x152426c80650a71 0x148c07d84f30ada))) (q (q (w 0x224c2ad406580b2 0x15fc0f083790072 0x1941cf859f10c6 0x16429186f50b3a) (w 0x15442cb80fb09e6 0x3b406e85fe80cb 0xb9c3ea828f0506 0x1e6425a8469055a)) (q (w 0xc6e1bc84ab0be6 0x190a20bc5510b2d 0x156c26a859f0636 0x152426c825704ce) (w 0x15fc366858900ca 0x13cc02c852310c6 0x135637a859d01f6 0x148c0e885770b2d)))) (q (q (q (w 0x5240c145ff80b2 0x207c26a85ff000a 0x218c2bf818b0186 0x3ec27980590a46) (w 0x52c10646a38d9a 0x52e26a887f0432 0x13540a585ff0009 0x218c2bf818b0d46)) (q (w 0x3ec27980590a46 0x1dc07286f28297 0x148c0a5850b0522 0x52e07d84f300b2) (w 0x165c01c89090ab5 0x167c20a8551085a 0x52c29c801d1036 0x218c2bf81e100ca))) (q (q (w 0x3ec27980590a46 0x105a032c6f50b3a 0x3ee1338377061e 0x164291863f00c9) (w 0xe5c1a8890c8297 0xc6c203859f0e3a 0x152426c8387096e 0x8d42c480650502)) (q (w 0x52c2ce80fb0ab6 0x16429188630afe 0x12d423b868281f7 0xa042f385888433) (w 0x162218dc59f00ca 0x194140855b05ce 0x215c369802086ef 0xddc0f18589055a)))))) (q (q (q (q (q (w 0x11a418d80ed01ba 0x1b9c25584b5089e 0x52c2ce839f0b3e 0xa0402c8523069a) (w 0x1d2010c0fb00ca 0x8429c80650502 0xa0413987228043 0x13cc37a859d00ca)) (q (w 0xc3c39140218042 0x15442cb802106ea 0x19414086f50b3a 0x19643b857e8043) (w 0x14e400087bb0afd 0x843dd859081f7 0x164291807f0afe 0xe74380414b89e6))) (q (q (w 0xd8401085910746 0xc6c07d84f28637 0x1efa07dc0210b22 0x52c2b6854909b2) (w 0x148c279802f0636 0x1644032855b00b2 0x105a032c0fb0042 0x164407d80650e76)) (q (w 0x4429140658042 0xd9c032859d00b2 0x148c032859d069a 0x1d2c0f8401180b2) (w 0x9c418d837280cb 0x842c880110b3a 0x148c333857e81f7 0x9940f2414b80b2)))) (q (q (q (w 0x79600880210b22 0x442ce831b0b81 0x164291828107fe 0xfc1e583a486ef) (w 0x52421d80f905b6 0x191c0f28183030a 0x842c882650336 0x3e61b083770022)) (q (w 0x167a0a4c43b0309 0x167400e831b0972 0x79207cc0f903cb 0x64428580f90296) (w 0xbc207cc19b00b2 0xd041a380c502b2 0x16dc216819d0346 0xd341b284a50942))) (q (q (w 0x16429180a709b2 0x8400880f9017a 0x1cc36c40f981f6 0x170c2b6854909b2) (w 0x15fc2528407010e 0x16741b3849b0b6a 0x842c8826504e2 0x164291834d0022)) (q (w 0x164408481aa80b3 0x3e429c831b0042 0xe5c15f40738022 0xb8416f827902ba) (w 0x1644008810900b2 0x3e429c831b0042 0x62c15280d5035a 0x16408482e105be))))) (q (q (q (q (w 0x3e429c831b048a 0x1cc00880210b22 0xa5411686b08023 0x3e429c818b0a16) (w 0x46127801100e6 0x15fc37a88770b39 0x14e401085910022 0xa0446d401181f2)) (q (w 0x166143824c8043 0xc4a039c60b0021 0xbf40f0408785fa 0x3ee183801081f3) (w 0x4da0a5c2fd0675 0xc2c008413785fa 0x786186801082bb 0xc420f2c3090021))) (q (q (w 0xcdc008424f85fa 0x4ce099801084f3 0x4209ac1350021 0x19dc00842a58c42) (w 0xb6e22f8010857f 0x4216fc4570021 0x19c400842f18e22 0xc263938010860f)) (q (w 0x42185c8030021 0x85c008430d867a 0xc4619c8010842f 0x420afc2fd02bd) (w 0x1ba4008431390f2 0xcde17e89068637 0x4219cc2fd11ed 0xbf4037433b8792)))) (q (q (q (w 0xcf6411801080df 0x1a1a115c22b0021 0xbf4254437785fa 0x460928010874b) (w 0x112a01fc2fd007d 0xd44359412585fa 0xbf614a80850de2 0xc321e4c0770f69)) (q (w 0x31c16543cb86da 0x79417d40c78562 0x33403080508563 0x1860d481ab02b6) (w 0x1a62057c703015d 0x75c1af825d10a6 0x56e3848790819b 0x165220bc4bb09dd))) (q (q (w 0x190c00085350f02 0x78420b85ad0962 0x1f2c09482eb037a 0xfb446941bd89de) (w 0x19ba1f6c0770236 0x1af42c9444b9056 0x117e370805288af 0x1a5223bc20b0485)) (q (w 0x104c0d144a9823e 0xbc2f785cb0e36 0x29c07c80390aae 0x135618587f90a6a) (w 0xc2c26cc8d70b29 0x5940d644d589aa 0x84409886ab014a 0x2ba108c4d9073e)))))))))) (q (q (q (w 0x2be29a85ef0e36 0x89c053802f0422 0x1614133855703ae 0x178c306421189aa) (w 0x844279c1e509b3 0x19fc1f4421189aa 0x62429a44d58e0e 0x5fc08a84d48a17)) (q (w 0x4cc108858f1172 0x155a291c2670aae 0x163c08f81e109aa 0x148e29183750422) (w 0xbb420687570385 0xa5c23885c307d6 0x179430484110826 0x93c283871b03c6))) (w 0x15142b383750bde 0x1fe429a82e3048a 0x70e108858f0a46 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5704785945),(3,1144037463540572278),(6,22952198223),(8,136902687793254),(14,8523808833),(16,8449581680389965119581),(18,1261025489796145157),(19,10330505473189352775685),(20,1603336999258464261),(22,19864821777),(24,8523522113),(28,9187509990133503410328),(31,16040419431),(36,1582216129874555527191914881269764),(40,11678236816),(41,8121139301),(42,13909376516813084180550),(44,186923084324884),(47,9187509991783576182936),(48,17181450428),(49,1157540016085541020),(50,812155164661241015486954774536),(55,7379400260851591815196),(57,140754200338534),(58,53332488495129),(61,14611532732515717054530),(64,14648101939498054819846),(67,136355079848039),(68,108308674125897),(69,140754200207561),(73,8117540287063193231493),(75,103366241001621),(76,4685909873025555341337),(78,14295728309),(84,23891583043),(87,37222704510646905579894480776928108552),(88,136904567333065),(93,119857371897885),(95,1917082),(99,945892580172179116144766713887),(101,97318457319579),(102,463926292795531337),(104,14631313578),(112,1261023840260227089),(115,175926222757905),(121,1582186419313723367543556622385158),(124,1630311),(125,130857454583910),(131,195721324961828),(133,3800452665383265574980),(139,1040449),(140,23891583011),(142,19864428549),(144,14648101939498054787078),(146,1153058409106579559),(153,1335398),(154,1433702),(155,11678269543),(160,125906229338245),(163,1433752),(164,14966816924),(165,131407344418919),(168,1958042),(170,36574359853289182071103516),(173,67706967156873938470699036),(174,128108474212454),(175,1400935),(176,17113669727),(178,11879694495),(183,15906717917),(188,864777448238882880),(201,1387155418031357981),(202,206724830494772),(203,128658230124741),(207,9482775008696860360862),(220,21103563488958319734055880458787561478),(222,881488571868287714091321696309),(225,631424683932929190516205813785),(226,11953940561512800755716),(227,11953940565911115702276),(229,8117540287063193190533),(230,1044961021121560709),(231,1053968221517553861),(233,8707908163812768448712),(236,38387305919409498479984711),(237,179227241021511),(238,116556756353089),(239,1638599),(240,136904835670118),(242,136904835899494),(244,210565000388709),(253,186923084324932),(259,14942340130748496445506),(262,15705260236),(264,75264081888719851766939673),(267,75264081834669508272357478),(268,235302267093028),(274,2576128491667288936085706539925510),(275,123153289109600),(276,125357210992677),(277,1153061702943768678),(279,12101528030948740333576),(283,12986944727637813633041),(286,12396644407632368042000),(291,186922681212953),(293,12544830931135830990868),(295,128108407095399),(303,99516809420933),(316,140203773485158),(319,1736859),(322,12986944727088997072925),(326,1531277205324603421),(332,2150173130585465956269840052797468),(333,8634071639123788275764),(338,1153058409174204518),(340,2150175607069896720337866078683142),(341,202317521756177),(344,1121522214451314790),(345,69827176489054),(346,103365569921180),(347,15034212507),(350,122610177523809),(351,1031441426146426982),(363,1544799550756937798),(365,1148547113166618726),(367,1148547663123529830),(370,250093812170447533423001124868),(371,12987079838376689066057),(376,1121526064956604518),(377,991333),(380,11073953910),(382,46732801245213),(383,1612353544966168646),(387,10268835942),(388,124830150736484893251584087),(389,136904567357542),(390,1144042963783434342),(392,140754602549350),(393,1081446),(396,1941692),(397,140754603040870),(398,8523620425),(399,1121466134257213464),(400,454910296507842580),(401,69825498636373),(408,40136536727577),(409,954873078675570769),(410,13503584176538450182190),(411,83570870509592),(412,16643973223),(413,76775977055518536274329702),(414,1031441426146566246),(417,163284389650505),(422,974901),(430,999477),(439,1585320401322639377),(443,886442751021203474771893608546),(450,55531511636004),(453,210015244697679),(454,25502113877),(455,25502064717),(457,6107602964),(458,14093884496544902397999),(466,10872881255),(469,14351864145614343290884),(470,14352044320389790793794),(471,14499438098204019703812),(472,1878054374484451348),(473,35736074264584),(474,14794766178158820032578),(475,14610172612439680614406),(476,15089733908562725355524),(477,229253878882329),(478,169881325240356),(479,3481897),(480,3514709),(481,3547417),(482,1072094460293901431350719913990),(483,3252489),(484,1261061225534693401),(485,77682855977754333567041638),(486,1697897196391268360),(487,14462598659850004201478),(488,3481959),(489,2424839),(490,3023145),(491,99516809494681),(492,1400964),(494,3449113),(495,125908377051293),(496,3121509),(499,56630687899701),(501,3449129),(502,40135731421209),(504,3547433),(505,60480052453449),(506,3416365),(508,3481901),(509,3547437),(511,8120926261),(512,24696856649),(515,3547445),(523,93095552936271393954635812),(524,66528372858912),(525,14499618272979467206722),(527,3252549),(528,14463787649738881032264),(529,3252551),(530,117110136406173),(533,3449161),(534,3481969),(535,3514697),(537,131403519107230),(538,14647012061241271173124),(539,14610298737421724516418),(540,1477220814650114073),(541,14966554779),(542,15053020595190753755202),(546,229254349103172),(547,6174711876),(548,1144030863786180673),(549,8523817013),(550,1855523183349235720),(551,3383639),(553,7969723110953359409297),(555,136354475016245),(557,136904567234713),(558,1736874),(559,123153423310944),(564,3514721),(565,19865051144),(568,3416421),(569,3449189),(570,3121232),(571,1925332),(573,4353927053985891090502),(575,1958059),(576,32039855021072293331976208),(578,38084041293688384998473734),(583,23891599461),(584,2433104),(587,17181958239),(590,3088753),(591,1477234008990990361),(595,103366240018453),(596,195719848435785),(598,23690428508),(599,229254349103124),(604,140754602655900),(605,1387155418031357977),(609,1736892),(610,14611532727568720052290),(618,55530236444697),(620,1044961022195703989),(633,9187509992333331832934),(640,188024407965775),(645,1008910232527306816),(652,810717758425391156),(657,75263897371721921282703385),(663,1053962173263904832),(690,25501999133),(693,792318199502496665117510869020),(695,7969952794534355280005),(697,12148056213),(699,827445),(721,3416373),(722,66526762360902),(723,125908645486745),(724,8121139292),(725,1477255999693332548),(726,3449141),(727,2150158270771006118228631549427716),(728,1040437),(729,35738289086514),(730,3416405),(731,3547457),(732,3481957),(733,2924853),(734,8120705056),(735,3383655),(736,140754200207513),(737,3416445),(738,1540199),(739,572012683718107165),(740,67073766473764),(742,1481749154899877958),(743,20669964338),(744,1008905833407086688),(745,53332018438169),(746,208915397255197),(747,50583239565337),(748,25502244956),(749,169328347652115),(750,3449175),(751,4686022494356213784646),(752,125906229436578),(753,15369412773),(754,175926222757913),(755,12987079838376689066016),(756,24697102439),(757,1697921938087534690),(758,3449209),(759,14295670941),(760,231455117262935),(761,3383679),(762,15369470133),(763,15369412756),(764,125908377051289),(765,12986944728738130567197),(766,25233924149),(768,3121521),(769,19864657928),(770,8412525998876501024820),(771,136904768659609),(772,6174548000),(775,27917885465),(776,2150158270771006118235229424582662),(777,111224975870723714548219910),(778,1121501872479477824),(779,1351829),(780,12617949349),(781,1540277),(782,864795044451188764),(783,900825485100679232),(785,977391630326628438),(786,9482581286284998475860),(787,977391630326628436),(788,1333210630068568080),(789,6510313545),(790,136904567357641),(791,3726679198787327729689),(792,6510256201),(793,2924654),(794,180877582327878),(795,1044961021927170212),(796,24763465740),(797,8187576332),(798,53332018634781),(800,999504),(801,3113087),(802,58035413025966927169191961),(804,544988886930464797),(805,20737171488),(806,1153058409375408281),(807,454910296172437529),(808,544983388029952025),(809,454916894383218724),(810,202318663180368),(811,1062977070777934025),(812,25502122035),(813,3449173),(814,2629733),(815,13577961200250574676032),(816,1612353544697462831),(817,544983389372129300),(818,1531340431739609141),(820,9482775008691491135599),(821,195719982784548),(822,85770028113948),(823,25233973369),(825,25233924183),(826,206718655995932),(828,12953493668),(829,67076719386649),(830,14295580828),(831,3416165),(832,1477234008990990344),(834,176473763946516),(836,1261048029985841172),(837,1153058409174204617),(838,3726656680789190934548),(839,1531279404348022804),(840,14966669468),(841,19865346084),(842,1603336998385950756),(843,136904768561305),(845,12080586871),(846,7708107954589266149938156055797766),(847,35736544083976),(848,66526628192276),(850,25502162973),(851,8523825231),(852,140754200109209),(854,117110606307481),(855,1783634365352886338),(856,753744),(858,209460522156052),(859,446468079638844380657880524287791352627206),(860,869294244891959444),(861,1477234008990990353),(862,991285),(863,128654538719386),(864,139650862153781),(866,106114684526745),(867,208915732897821),(868,7379400247656378327068),(869,1540287703718486089),(871,35666780058374570995400772),(872,1031427680908845205),(874,531478088451285062),(875,16040419490),(877,235851418869780),(878,67078330433628),(879,8523817052),(881,139646433435767),(882,1220661),(883,25502408796),(885,1947304454500553425822304321011718),(886,140204444467393),(887,25233924199),(891,954846693886558237),(892,549505682912321621),(893,3088485),(894,12101519022649973981192),(895,8523669605),(898,24697774190),(899,162732620152857),(901,2576128492272046993798200480104454),(902,75321915809860),(905,1531277205324406809),(906,53331213131801),(907,66528373121097),(908,6510256208),(911,3547144),(912,3726683699638176366660),(916,162732620292121),(918,1540295950659674185),(919,17181958255),(920,13221798050),(922,973128469002902271657532473380),(923,1720444884832018526),(926,9372067505061565464729),(928,19864821785),(929,193520556695584),(930,3014735),(932,1333085283125764117),(936,188024609292375),(938,19864428561),(941,1144050653250633781),(942,564532698138107373520033136656),(943,186930198388821),(944,28992020598),(945,193520556802127),(946,125906229436548),(947,208915397255245),(948,8264956585624875040796),(949,175926222725137),(950,628911625031406149845175746576),(955,69827109232669),(957,9187527986383426224180),(958,1148554807130685600),(959,186926976737365),(960,140204444549313),(961,53331213426717),(962,188025011970135),(965,76773430922887974724739097),(968,106115020071060),(969,3547189),(970,188029843980375),(971,8188182608),(972,14093884496544365551703),(973,549494685581254692),(974,1531274456545533971),(976,12618104422306761334854),(977,4686022498755334094928),(979,60479918325828),(980,1917099),(981,17181958319),(982,2629754),(983,3394583759516248621124),(984,119859720831134),(988,53331683188765),(989,140754200305877),(990,238049166655513),(992,46734143561753),(993,1121526064957006025),(995,35666780080896418228256788),(996,202317522280521),(997,195719982784565),(1000,103366241001625),(1002,1585320401457192992),(1003,117110136406169),(1005,549492487162134608),(1006,12101528030949210136584),(1007,1657394488773713993),(1010,15906726042),(1011,136904768659657),(1012,3113067),(1016,454910296507981849),(1018,35666890770370808653676614),(1020,140204444418241),(1021,972865490711117833),(1022,1148554808472903833),(1023,292184378116674760022445072454),(1024,175928370536465),(1026,572013784035139657),(1027,25502113821),(1028,25502163035),(1032,4353823453047620272136),(1034,14462814860124271362078),(1036,69825901404196),(1037,175928370536473),(1038,11953940565911115702281),(1040,1008892084881170517),(1042,3113011),(1043,1482909),(1044,125906699329699),(1045,3088437),(1046,549492487161643037),(1047,954846687443263509),(1050,69825901404252),(1051,188031454593111),(1054,67075913785369),(1055,5704491028),(1056,5704491033),(1057,12147990681),(1058,230905965453397),(1059,24764170332),(1060,67626878033990),(1061,12147916837),(1062,125906699329689),(1063,1392792),(1064,495449291029553220),(1066,119997251088368064345980932),(1069,6641399880319473623092),(1070,1540248),(1071,1062977070777966805),(1072,172883050476401059340594450753020468789254),(1073,53332018634777),(1074,7379508347242648707124),(1075,12101528036447238037572),(1077,3088420),(1079,227056064061510),(1080,436884901539815444),(1081,1351812),(1082,14647012061240331747334),(1086,25502163021),(1090,55531847458889),(1091,1531274456545304595),(1092,229254348840980),(1093,1157562001888378944),(1094,3113079),(1095,136903761911961),(1096,954862637006626948),(1097,8188076105),(1098,9187451440589568508040),(1100,1040505),(1101,22952198151),(1103,17047126135),(1104,2433134),(1105,14648101949944287895558),(1106,195719848435717),(1108,25502163029),(1113,136904768659655),(1114,9187437903399185711240),(1116,117110136389781),(1117,20133093418),(1120,8188272743),(1121,238046415101960),(1122,3416186),(1123,106115020071065),(1124,238050777505817),(1128,2424885),(1129,20669964308),(1130,3088392),(1131,1040487),(1132,3022856),(1133,8449599696438547783828),(1134,125356943515813),(1135,9187509993982599438484),(1137,8120942679),(1141,972894627433259077),(1142,233653603672137),(1143,105561103065152),(1144,53331213426713),(1145,1157562006384918624),(1151,999534),(1152,1148548761897353374),(1153,905319193217540233),(1154,7969714099905478402181),(1156,1657465417474252873),(1163,8006589573652508475420),(1164,175928370536477),(1168,25300836437),(1169,66528373121109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163c0e186ff0b29 0x2720e1c5230422 0x89c01780af0312 0x148c133855703ae) (w 0x15ea04ec1c30b0a 0x5ea057c09d107a 0x2bc283818f02b6 0x2742bd80010a6a)) (q (w 0x6a406581aa815f 0x23cc1888189030a 0x14d405783790b2a 0x2be04e857b0002) (w 0x60c1cb81110dad 0x1654479818902f6 0x2742bd80010a6a 0x163a057c0af0dfe))) (q (q (w 0x142a057c0af0bea 0x2bc04e857b0002 0x4944468376813b 0x11bc23985bf0962) (w 0xb8c40c866b0b2a 0x163c08a809d09de 0x82c35f40af8bc2 0xe6c1cb819f056e)) (q (w 0x19fc2458341064a 0x1784025804d0b1e 0x2742778595060e 0x22d42bd40cb815e) (w 0x14d43cd8307020a 0x5c065801d06f2 0x5dc08a8361000a 0x442ab85e10b1e)))) (q (q (q (w 0x5e04e84ef015e 0xf5a057c18d1041 0x5e04e84ef002e 0x123a057c0af070d) (w 0x163c05784b108e6 0x23441f85068197 0x32c095817f00ce 0x32e00b809d09de)) (q (w 0x15ec04a810f02fd 0x27427780cb0223 0x208412840cb802e 0x4540bf8067011a) (w 0x12c432d84730d2a 0x442ab81bb015e 0x2be065809d09de 0x2bc2c7812b042d))) (q (q (w 0x4400b8003048a 0x44404e84ef0196 0x5e04e84ef002e 0x13bc00b809102f9) (w 0x171400840af813a 0x163c14a868d0aae 0x5f4414850700ce 0x45405780050fa2)) (q (w 0x13bc00b86ad0af6 0x5e00b817b013a 0xe1a04ec3bd02e5 0xf9c2c240af852a) (w 0xc9445088d08197 0x155c06581df01f6 0x196c12584168197 0x190c25b84b1080e))))) (q (q (q (q (w 0x1fc00083711116 0x13bc06582670af6 0x105a065c6bd0b26 0x99c2bd81bd0b76) (w 0x15dc2c741118252 0x50c42740cb8196 0x1c1c1f483f5029e 0x163a092c11b09de)) (q (w 0x4942ab830f0222 0x32e35e85930196 0x164c2bb862d0b1d 0x44409285568223) (w 0xdd2065c6bd0196 0x1eac0a5411183c2 0x52e0eb8848824b 0x4d4099814d08b9))) (q (q (w 0x16140a581e505b6 0x163c1ae81e303be 0x52e12285950aee 0x15ec30383e703c9) (w 0x15dc2c785850296 0x235c185414b8196 0x9ac46b833a82b7 0x52c1c4815b111e)) (q (w 0x15dc2c7845b0aae 0xd3c18140cb8196 0x32e06584568297 0x56e06588c70a3d) (w 0x56c0c482b50305 0x56e065851f0146 0x1ea423f820b1201 0xadc1d4839882e7)))) (q (q (q (w 0x5c0518173030e 0x5ce0ad80cb0a3e 0x5cc2ca8355000d 0x147c00b859302b6) (w 0xfc1cd40078196 0x5260c481490306 0x284000850b0301 0x1c27786370af6)) (q (w 0x32c28f80bd0006 0x17940a485348143 0x226425285950b6e 0x13bc050815d0dde) (w 0x147c00b8593000e 0x164a050c0bd0196 0x32c28f801708be 0x286050858f0293))) (q (q (w 0x12942db80010ad5 0x63c0bd415b86ca 0x159c2c9815b0a6a 0x147c00b85070a8a) (w 0x56e00384ef0196 0x2840ad83570265 0x32c28f80170b26 0x178c179858e8143)) (q (w 0x147c00b85930142 0x23541b540a18196 0x164c00384ef005e 0x155c065851f002e) (w 0x1ae429a40a18142 0x147c00384ef0002 0x10942bd415b8196 0x1da4065851f02b6)))))) (q (q (q (q (q (w 0x284065851f0a0e 0x147c45c817e82b7 0x1a82050c0a10196 0x2842bd8079052a) (w 0x5c2c9800709de 0x1e0ad80cb0a3e 0x32c28f81490ba1 0x223c1854007800e)) (q (w 0xe1404e40178676 0x2863978340813b 0x96a065c471020d 0x46c34f4107844a) (w 0xc3418b82f68293 0x15dc2cd415b81f6 0x36227800c82e7 0x87401785cd03dd))) (q (q (w 0x14020bbc221043e 0x88c10f834d05ae 0x7429641818442 0xe741d181bd8aea) (w 0xb8c23d41c38ae2 0x85e1cf864c8423 0x158c003828b0fe9 0x9ac1388561044b)) (q (w 0x89e110821f043a 0x87c10e82710449 0xe2a112c3730442 0xe7c23085750be6) (w 0x4145852d0ec6 0x92e1b081c3000e 0x9462ba839f0a59 0x12fc3a1838b01de)))) (q (q (q (w 0x1c22785dd08c2 0x15a20e1c3610386 0xd34113830b0aee 0x173424f42278302) (w 0x15843dd80070ac6 0xd340f0854f0fe2 0x89c2748221043e 0x6060c080730ad2)) (q (w 0xdc2136c26d000d 0x70c12c41818302 0x604110821f0ac6 0x6061a6822709d2) (w 0x361b4800d0931 0x1a0e1c261000d 0x40c0034227873a 0x98613180068207))) (q (q (w 0x1a131c3a1000d 0x9c400342b58746 0x996132800684e3 0x1a07fc0ff000d) (w 0xa74003429f853e 0xade15c8006853b 0x1a15cc2bb000d 0xb4c003423f847e)) (q (w 0x9be13780068577 0x1a168c2d1000d 0xb5400341098212 0xb56170800685a7) (w 0x1a16bc2dd000d 0xb041d4400785b2 0x9d6160827485b3 0xe9a151c2c10545))))) (q (q (q (q (w 0x9a404942c18582 0xb761af83688127 0xf2a170c39f00e5 0x87c2d2430d873e) (w 0xd762b883118442 0x1d721bbc3590901 0x8743ff438580e6 0x1b2a1c5c221043e)) (q (w 0x9c41b9439d889e 0x87c10e82108743 0x57432b42118446 0xe9e13083728747) (w 0x89c0de43a986ba 0x340dec571056a 0x11402183770752 0x81410181ff008e))) (q (q (w 0x442006c3a9037a 0x114021848106be 0x81410181ff008e 0x844188857104ce) (w 0xc442b882670222 0xea607c803886ef 0x29c1bb805f0eb9 0x7fc02380450086)) (q (w 0x15c413382050406 0xd243cb405f8622 0x442fc85690422 0x88c10e805f09d2) (w 0xc442b881810a2e 0x88c10e879680bf 0x23ac3fa43778692 0x87413580950d9e)))) (q (q (q (w 0x60428b8221043e 0x158c1bb83110ae2 0x36006805f0a9e 0x153c2b1837702ed) (w 0x3600684e900be 0x15840bb822509d1 0xd2c390405f801a 0x87c10e838b0376)) (q (w 0x8420bbc00d0ac2 0xc3c0f0856906be 0x1d120c0c56306e2 0x15a41088349108e) (w 0x6f4145830f03c2 0x342b083610302 0x435382508423 0x15841a4869709d2))) (q (q (w 0x8761088181001a 0x874125869709d1 0x342b081810422 0xa2c25687628303) (w 0x8461a4800d0ac2 0x158c1af81770709 0x1140218211037a 0x81410181ff008e)) (q (w 0x5de0c0854f06c2 0x114021805f0901 0x81410181ff008e 0x10e0bb81810a9e) (w 0xa2c3b188ed08cd 0x6042a78043037a 0x342b0822306c2 0xac056400d86ba))))))) (q (q (q (q (q (q (w 0x8fc0fc402b8786 0x11615687368087 0x592023c0bd013d 0x43c09b404f809e) (w 0x27e006848480bf 0x10da056c00d076d 0x341e74165801a 0x606006843c82ef)) (q (w 0xed20dec00d0835 0x341d641ff801a 0x81600682068407 0xa62103c00d0e69) (w 0x343084211801a 0x1260068048843b 0x6e210fc00d10c1 0x3437541b9801a))) (q (q (w 0x3ce00680f28443 0xf12111c00d05c9 0x342d74225801a 0x92e006869c847f) (w 0x1312128c00d0d5d 0x340aa4299801a 0x36006807a82ab 0x1a2a03dc32501f5)) (q (w 0x18941d042e584da 0x92a0eec1dd0b02 0x22341a0815502b2 0x126c25085c3085a) (w 0x5920aac1a3018a 0x11cc254424b883e 0xa54188c3870962 0xd76421850e8697)))) (q (q (q (w 0xb4c05b434b8696 0x4f4398802304ae 0x45433f83e9021e 0xd2c2c1809502fe) (w 0xb042af859b04e2 0x20fc28742d38336 0x160c0bf8067011a 0x504002812b0bf2)) (q (w 0xdde0a087648697 0x234a1c2c0b302fd 0x1b8c1b3438b80ee 0x4d609a8050875b) (w 0xc4a1dac037060d 0x9b40ef43b78282 0x8961128760877b 0xaf2179c2f30af9))) (q (q (w 0x2f425c40d381a6 0xf144138502878b 0x17921e2c01d0b06 0xccc3dc43cb8cba) (w 0x13ac1b981dd0c4e 0xf140c685030796 0x776179857d0b02 0x14c433c818911b9)) (q (w 0xfa409d41dd83ba 0xdca199c11f0cfe 0x22421e2c1dd0b4e 0x178c0bf83a50006) (w 0x7741b881e5078a 0x1b443c841dd8b02 0x22640ee43c5831e 0x128421680a08797))))) (q (q (q (q (w 0x7742bc835906c6 0x672050c3cb0b06 0x55625285b702aa 0x75c02a41dd86ca) (w 0x4c0ba405585ba 0x1b6c10c4015802a 0xb76145807f0246 0x8fa1e5c48b0801)) (q (w 0xd3c1768029037e 0xa62ec811906fe 0xf3e01788c30929 0xb2210bc1e1042d) (w 0x187202dc2cb00b6 0x5e427d43d78312 0x16c07982ca82f3 0xb2e15b839881e7))) (q (q (w 0x170c1f3c8a304a1 0x129424d8407081b 0x140a20dc367082f 0xd3c2f544258d4a) (w 0x188c2aa443786c6 0x115e037850e887b 0x9c422fc22706e5 0x11ee0de881488cf)) (q (w 0x18a240c6330cd5 0x1cc404988950182 0x43c05a826b000a 0x5fc16986ad0336) (w 0x18e1a585c1012a 0x18c05b803510e5 0x1704135817f05a6 0xd72031c34b012a)))) (q (q (q (w 0x11cc2588387052a 0xd2c2cd8011091e 0xb4a049c0630b06 0x45432940b58696) (w 0x2d41b98271070a 0x18c2c180930abe 0x10a031c34b0b36 0x10e02889030f2a)) (q (w 0x14e2c6835900a5 0x198a049c0630b42 0x143c2c6817f00ce 0x166c1bb817f011a) (w 0x24e03185a10126 0x5fc08a886b0759 0x16840498583012a 0x21bc226409380c6))) (q (q (w 0x3061568308816b 0xb4e1bd832711fd 0xdc2184c26108bd 0xad41b9434b856a) (w 0xbde0f282f686ef 0x18221c2c2670221 0x4843f4800d051e 0x240c0988004889b)) (q (w 0x19c0104035806a 0x2043f481648043 0x19e2040c565100e 0x1d7c05b41318bc6) (w 0x9bc02680370086 0x10e0a3805e806f 0x59202fc18900c1 0xe6a0a3c37b06fa)))))) (q (q (q (q (q (w 0x3c41b7445f84f2 0xdf414186dc81e3 0x34e13e80d286df 0xd1a13ec2c3067d) (w 0x1af42c0433f8472 0x12b60f08370890b 0x12941f888d10a21 0x12fe288834d06c6)) (q (w 0x21541a8812702d9 0xc02093c2990702 0x92c0e3429982b2 0xe9c281424b835e) (w 0x13a63c2850e898b 0x6060c0810d0771 0xcac28e81e90f31 0xe7c15a852706f2))) (q (q (w 0x1dec187852106e6 0xa20f4c51506ea 0x11c42e188871012 0xd2014c28b0b6a) (w 0xd628a88950146 0xd1c1dcc67f0915 0x6d433487a689df 0x61c277822d006a)) (q (w 0xb8c1b9815f0146 0x7a4288801d0a4e 0x197440d403586c2 0x89c01a84e10a03) (w 0x144400e852706e6 0x148201ac36103d2 0x44428a80350c5a 0x7a642d80358a2a)))) (q (q (q (w 0x141e288801d0a4d 0x141a285c2b5044e 0x141e1b082b508ce 0x2dc18380330625) (w 0xa4427c80fd011e 0x7a428e82ad0fb6 0x8d429382c106f2 0xdcc28388850a36)) (q (w 0x6d43864033806a 0xa0406b8257016e 0xb2611a82c9059a 0x22412b845f0535) (w 0x13e404782c9054e 0x100424984690f72 0xcc1cf8511049e 0x141c44282350a36))) (q (q (w 0xd40f1837306ea 0x19434440338a42 0x11b423283c30856 0x19601782350faa) (w 0x374076889f043d 0xa0411a851900ca 0x221428d81e90372 0xe7c29385130996)) (q (w 0xcc27088f10a22 0xd8428580350a42 0xca044c37300cb 0xf3c48440dd84e2) (w 0x427040ed81de 0x1f7446484308373 0x14740f4c235005e 0x194113830b006a))))) (q (q (q (q (w 0x1f2210fc51106e6 0x7a407d832511b2 0x9840ef851d06da 0x87c1338515005e) (w 0x3b428880010a36 0x87c13082670a2a 0x3b628880010a36 0x24220f4c1e501f5)) (q (w 0x147210fc0ed073e 0x1234215849f03ae 0xa6e07682e1043e 0x12541f8802f08d5) (w 0x87e10f829b0a42 0xa6e076839f072d 0x35415e820b0249 0xa6c06ac39f0dda))) (q (q (w 0x1e04076412581da 0x49610f81250ef6 0x1f403682930445 0x1a3c12481fb05da) (w 0x1b60dd85b508e2 0x8ac026814d109d 0x75c099831b0572 0x10a41cf802f0dfa)) (q (w 0x98428d852100da 0x9b428a851d0996 0xe6407680a7024a 0x13e203ec0ed073e) (w 0x11442da82470316 0xa9c16886cb0efa 0x147403e80730dda 0x984136851b0a2a)))) (q (q (q (w 0x1f6076839f024a 0x1f603e87f901d9 0x1fd2076c23509dd 0x1aec0bb4125892e) (w 0x4920a6c1bd0cc2 0xa2c11a81d706be 0x170428d41258a3a 0x49603e84e1024a)) (q (w 0x7ee28a82730069 0x13840fd812504e1 0xca092c37300fa 0x1cc302420b854a) (w 0x82c13582710a36 0x1f427081fb024a 0x10ac17f814c824b 0x536244848d0b7e))) (q (q (w 0x7ec0928631044d 0xca105c07d09c2 0x82c28d826b0616 0x42a019c07d09c2) (w 0x13e40478257036a 0x42e11a82810522 0x89a10fc42d0801 0x13840fd81250c56)) (q (w 0x5341a3422380fa 0x144c265810b055e 0xa3c1af81d7046a 0x9ac09282270506) (w 0x13840fd820b0a36 0x88c019851d00fa 0x149c1bc878a8067 0x7ec270826d0066)))))))) (q (q (q (q (q (q (q (w 0x145428e82670a36 0xa2c1bf4035806a 0x8d403d87a280fb 0xcc2938379006a) (w 0x42e18b80fa80f7 0x1ea032c30b00c9 0x227c0ef806506da 0xab401a81e310ca)) (q (w 0x19601985270a3a 0x19403980ed0a41 0x149c01a81e310ca 0x170c1bf40658066) (w 0x1ee145849f0852 0xfca076c2b50741 0x149c28e80350656 0x20dc16b41258066))) (q (q (w 0x10a408181f1045a 0x1b414084f908a2 0x146c188883d0376 0x224130851d113e) (w 0x3742708379005e 0x19415a84cb0a42 0xcc293801d0a22 0x494039803506c2)) (q (w 0x742888065056a 0xce1b080330a4e 0xd61ca805b02ed 0xb3202dc2af04b5) (w 0x1002032c2af018a 0xd5c21b406d893a 0x37630a84e28113 0x49627680010af1)))) (q (q (q (w 0x5d420183f902a5 0x54a004c00b0012 0x27a0a6c2010092 0x6740d180df003e) (w 0xdac00e809e82ef 0x37c00f819d0942 0x720ddc8010346 0x168c24d817706d6)) (q (w 0x240a6843502da 0x46c0dd80ad07f2 0x68c06f88011232 0xfe40a74009803e) (w 0x22d4272414d8236 0xd9c11f85410a96 0x1964141828f0516 0x19c005816902ce))) (q (q (w 0x12843f488d302da 0x55c0a684b30806 0x206c0ce811b069a 0x8c00f81a301ae) (w 0x46c004c1390012 0x7e00084f08017 0xde407282ad1059 0x166c00e85368047)) (q (w 0x4e61eb817c81af 0x5360f7881d03d5 0xba438581d90cc1 0x8d411d82330602) (w 0xcc0ca41678656 0x5de13b821082d3 0x7320cac35909d9 0x1f220ddc12d02ba))))) (q (q (q (q (w 0x213a0e6c36b093a 0x138a0ecc397007e 0x170c04041eb822e 0x286050851a8103) (w 0x6ce0d881b30605 0x19e20f7c26d06e5 0x11220f8c1890c32 0xd841d3837304e2)) (q (w 0x7e00f853683f7 0x72e00288b90395 0x206c33d80cb0821 0x7e00f857c8197) (w 0x18e1b0801d00c5 0xe5a038c0710499 0x42a940d581aa 0xa2c223420189ce))) (q (q (w 0xec2111c4eb0417 0x104c004422b80ee 0x5b420185ad077e 0xfc4004423b8236) (w 0x8ec32c84b70b6e 0xc8c2cd40098236 0xa4e08a867884ef 0x4ba034c0690155)) (q (w 0xc1c0d2810f120a 0x2ae1b9817d02fe 0x114a02ec05d0d89 0x4161838133020a) (w 0x1cc186810b05e1 0x170c226412f8616 0x3bc40d84110b46 0xcc27e84c90537)))) (q (q (q (w 0x120a152c4df09f6 0x71a157c6610e3e 0x1f740f6820f002a 0xfa41f785a3085e) (w 0x21d40358810802b 0x2b420f80150e0e 0xabc00080eb01b6 0xad200ac34d005e)) (q (w 0x56a035c07310c6 0x140c075c8b304a6 0xc2c039839f00d6 0xa94113406b83ca) (w 0x56e27d801d0a1e 0x5ac1b084df00d6 0xf5409d406b80e6 0x13fc0f483250f92))) (q (q (w 0x1ac22d8271111e 0x2142035c30b022a 0x223c27f81e9064a 0xd8422d8271122e) (w 0x1ac15881b50616 0x1cc1b0815a8277 0x140c03d84fe82b7 0x75445981f306f2)) (q (w 0xe7c09782b50a1e 0xac409d84df02b6 0x794185807300d6 0x218c26f406b82d6) (w 0x140c1d4845680f7 0x204203dc06b00f6 0x140c282807f0d92 0xbc1a68261025f)))))) (q (q (q (q (q (w 0xd2c187837309fe 0x137c035807b056a 0xd341d3812e80f7 0x4be27f802f073e) (w 0xc3c097839f01a9 0x137c035807b0f02 0xc240b582a480f7 0x74000850f0a06)) (q (w 0xd8426f807b09f6 0x35638c891680f7 0x119c11a836106e6 0x4be03d845b09fe) (w 0x20043308065013d 0x16dc1e88461033a 0xd3422c8455089e 0x1941a6825c80cb))) (q (q (w 0xe7c27d85050d92 0x13fc2338235025e 0x1ac264838908b6 0x1bc076406580f6) (w 0xd8400e84fb08b6 0x1ac032850f00f6 0x1942bb850880cb 0xe84442891680cb)) (q (w 0x1312035c37306c2 0x11c424684a90802 0xbc09e83e907d6 0x78427f806b09be) (w 0xc4a035c11f06e2 0x1be0bd817d0036 0x13a203dc11f09a9 0xa427d8451073e)))) (q (q (q (w 0x140c13685050002 0x1ec27f83850222 0xa603584fd0992 0x221428183d70d59) (w 0x13fc035819b056a 0xcc01484df0022 0xf2c113407b80ca 0x13ec00e850f0cfe)) (q (w 0x137c00884ff00f6 0xa61b0806b0052 0x53c1cd81430d21 0x1bfc2878481064a) (w 0xa4335847907f6 0x18c427f4029823e 0xcc2fc845b0a06 0x1ae014850900ca))) (q (q (w 0xde415982ad0a09 0x100405884fe80f7 0x420a8503085a 0x143c1cf84fb1036) (w 0x142403584df00f6 0x7427d406b8052 0x1ac11382b50a1e 0x1b24437406b86c2)) (q (w 0x1224282834b061e 0x7ec19584fb0682 0x1ac01485090a1e 0x1ec23381d880f7) (w 0x1f74282407b80d6 0x12342158235005e 0xdc418784ff0802 0x1ec014850900d6))))) (q (q (q (q (w 0x4ee0338138825f 0x8d409780d509bd 0xdc41b9830f09fe 0x14241b0806b00f6) (w 0xef419d406b8052 0x1ee113826d04c2 0x35618581e501d5 0x1f425580c10a09)) (q (w 0x143c1bc80d50a06 0xc2c039807b03ca 0x3ae014850900d6 0x44259821f09fd) (w 0x414584df070e 0xe7c27d830b00f6 0x1424035807301d6 0x136428140eb8052))) (q (q (w 0x1ac0f2830b01d6 0x19401980290a12 0x143441586748053 0x105c33a40658052) (w 0xa428684fd0992 0x1ac02f84f880d7 0xd5c49140eb84c6 0x143c07580290a1a)) (q (w 0x4be0cd83d681d7 0x56e01488990a19 0x5843a840eb81d6 0x113c2e183810112) (w 0xd5c1b184990936 0xc428780290a1a 0x22628280eb09f6 0x1a3a01bc04b006d)))) (q (q (q (w 0x11c42da8695094e 0x1ac14984f88097 0x224048831281d7 0x2da048c06b09f2) (w 0x9bc07580910d26 0x424284804b09fe 0x13ec1eb86f9109a 0x13e4018837906aa)) (q (w 0x126c25283f100d6 0x12e014850d0cea 0x62425c88a904c5 0x2462e1806b09f2) (w 0x3d402083350555 0x81406283e5090e 0x6740d1892303fe 0x22341c6838f0fd2))) (q (q (w 0x3ac04884fa81d7 0x13f426f804b0a1e 0x170c25285b70112 0x19d4250842d0936) (w 0x13e2025c0290a1a 0x12bc033806b02fa 0x12c00083d70516 0x19d424d806b09f2)) (q (w 0x12e2044c0290a1a 0x80c21f409184c6 0x1d543a0823d0652 0x1d9c14383470682) (w 0xfc427e83790dbe 0x224250842d094a 0x19d424d85c30096 0x143a0b0c0290a1a))))))) (q (q (q (q (q (q (w 0xf5c04481610122 0x13e4025800109f6 0x13240aa404b80d6 0x143433a804b09fa) (w 0x3d2035c4fb0052 0x484056402d805a 0xd5c0ee40898442 0x48609784f8815b)) (q (w 0xffc08d802102e9 0x842fc84f88043 0x19d4252840704d2 0x12c28180290a1a) (w 0x5861eb88288043 0x4e402588b90a05 0x12e035819b02c2 0x13e4093c5db024d))) (q (q (w 0x132401084df0096 0x170c252840709fa 0x14341b786750936 0x100427f40218052) (w 0x19d4250842d0042 0x112010c0290a1a 0x19b4286404586f2 0x484035404b8052)) (q (w 0x84035809100ca 0x56c28740218096 0x1bec33a40218042 0xa428680210a12) (w 0x1004008855e8043 0x10042af4029891e 0x10b4014859b08b6 0xa625884b308e6)))) (q (q (q (w 0x210c010404b8d4a 0x12e076804b00cb 0x25c035c7910041 0x160a048c021031e) (w 0x11cc123848f070a 0x864258855f0782 0x47c14886a50e2a 0x160a04bc0910b42)) (q (w 0x196c18782470fce 0x1a9438a84b10abe 0x2442d080970b36 0x2c4478855e812f) (w 0x484280859a8243 0x168404b853d0892 0x222c02f4097814e 0xcc42af41218a7a))) (q (q (w 0x2c409083df0042 0xccc2cd81210892 0x25e2d080a7012e 0x13dc02580630c29) (w 0x14c025c5a1012e 0x40c01040538b36 0x25e1e2805280c7 0x25c29e800102a9)) (q (w 0xeb42a684dd09ee 0x25e1ae80210096 0x13da029c13100a5 0x14c29e80930bca) (w 0xeb425285b7012e 0x101c040404b8096 0x149a029c4a50936 0x202049c04b0d7a))))) (q (q (q (q (w 0x171406a40818b46 0x116c2e28016812f 0x160c31e888a8207 0x1122090c04b0a4e) (w 0x25c2d081210206 0x171403940978b42 0x27204bc5a1012e 0x5ca081c295010a)) (q (w 0x25e0258527012e 0x48602585770a4d 0x222c0d287fb0d01 0x31404f41318a7a) (w 0x39c0ce81a302b7 0x16340eb86610262 0x9ac22d830b0abe 0x1dc2c184f70b82))) (q (q (w 0xd3426e8067010a 0x4842cd804b0a4e 0x16fc04985a1012e 0x10ac25b85b70956) (w 0x12dc20388d30962 0x25e0258527070e 0x4fc1a281e70609 0x116c0ac830b0abe)) (q (w 0x4fe44583728263 0x31427b8131013d 0x39c0ce81a30bca 0x104423e83e90916) (w 0x160c130813f0102 0x166c04b8291052a 0xd342a684dd0242 0x24c2d0804b0a4e)))) (q (q (q (w 0x160c318855e8127 0xdcc2e086a904e2 0x23c1358104812f 0xa2c2c1818b0b8a) (w 0x25c4458029070e 0x1712014c0210a7a 0x218c2c180d50316 0x15dc2cd80930042)) (q (w 0x25e025852709ee 0x9842af87c10b05 0x13dc04b813f04da 0x24c02585270052) (w 0x149c1a6875b0a7a 0x31432540298096 0xdf43b685b30b9e 0x8e4118832d06a2))) (q (q (w 0x12dc1a383410702 0x157c1698793092a 0x166c39e845b0616 0x66c35e85770b42) (w 0x25e014804b0a4e 0x84204fc299013d 0x12c40a983870426 0x16b41be837b07f2)) (q (w 0x4860b685c90806 0x22ec06d81570111 0xfec0ce81a30ed6 0xe0425b85b7080e) (w 0x46c14d812106a2 0xa404b84f70002 0x149c2a684dd0126 0xa7c01040298096)))))) (q (q (q (q (q (w 0x22604780208097 0x24e140829104ae 0xdfa04bc1b5106a 0x12c4246839104fa) (w 0xbb423784730be6 0xd6c1bc82e3012e 0x59c1a240978656 0x12ac25985bf085a)) (q (w 0x4c6195835b01b7 0x123405b842b0b55 0x195404780fd0aaa 0xb0c01081b50392) (w 0xdfa0b0c2910126 0x150c1bc816101b6 0xc2c195835b09a6 0x24c0e4855481b7))) (q (q (w 0x10b41bc837f0fbe 0x1cdc25e84c10b86 0xde42c3830b01b6 0x3541c2855881b7) (w 0x17cc234804505ce 0xdfc01484ab096a 0xea06ac02906f2 0x6430381f500ba)) (q (w 0x6604780fd016e 0x24c00c82910041 0xa406d80d50033 0x254055403b8582) (w 0x414033809c80bb 0x25c02e80330246 0xbac16080190052 0x87c25940198076)))) (q (q (q (w 0xec08885528077 0x1142bc403b8c86 0xec32184ab0be6 0x6601480190077) (w 0x642e0803b0051 0x1b04288401986ee 0xa41b0801d0c2a 0xc7401440198032)) (q (w 0x9ac13882730aa6 0xab42f840198032 0x20141ad8555108a 0xdfa01dc0190052) (w 0x8d4145837908ea 0xa401d80170ab2 0xe0a01dc019048a 0xde40eb886f0956))) (q (q (w 0xa41b0801d0a66 0x1c14003404586ee 0x21bc2ef8489054e 0xd8400e853303ae) (w 0xa04014832b06f2 0x11414a802101fe 0x14aa003c3770032 0xa41b0801d06ee)) (q (w 0xdda003c03b000e 0x5c06b403b8076 0x9141b080070076 0x4c415940078032) (w 0x135c2a3837900fa 0x64003845b0022 0xad4354403b8052 0xf9a01dc0070076))))) (q (q (q (q (w 0x35a022c3fd0956 0xd84003803b08b6 0xee13b8586800f 0x17600382710032) (w 0xc8c25988ed0879 0x5c145832b0dce 0x9141b0802900ba 0x64003827104e6)) (q (w 0xc8c4428554800f 0x5c2f48010802f 0xde403e84b3085a 0x7405380dd01da) (w 0x62c030401786c2 0x4a415a81030042 0xcc1b0801d0d82 0x1c0148019002e))) (q (q (w 0x840c5818280bb 0x3ca047c14300c3 0x31c156828d072a 0x74053843d1136) (w 0xebc01a4095869a 0x464156879d018e 0x2a42678555114a 0xd8404a837503c2)) (q (w 0xa2c00b8033069a 0x12ac2f9844f110a 0x11a425884730cb6 0x641bc807d096a) (w 0x1f2c014805d000e 0xde403e84b108e6 0xa400b803300ba 0x7f2003c0070032)))) (q (q (q (w 0x9cc3fc4017876a 0x170c3524019800e 0x17604d8020806b 0x14ea04ac01d0a75) (w 0x192c2e7409782f2 0x276200852a8137 0x22054c0330a49 0x15c31c40ab8516)) (q (w 0x15e06282210556 0x26c0d183510f59 0x2de2d1840c8137 0x10607a80410331) (w 0x7fc14583e50812 0xe1c1c7838d015e 0x68c06280310fd2 0x139405b8411033a))) (q (q (w 0xc9402b40af898e 0x64c45d839702ae 0x12dc0ce840707f6 0x2dc05782270822) (w 0x46c055809b09ea 0x131c01880290d7a 0x494299405789ca 0x31e100852a815f)) (q (w 0x146a06ac1170a6d 0xa206bc07900ee 0x52c1c140db8596 0x15bc18340f38b86) (w 0x161a07fc00501eb 0xa5444441038f0a 0x3d41894085810a 0x17bc01040f58212))))))))) (q (q (q (q (q (q (q (q (w 0x46635a8642820b 0xaf2092c18b0041 0x212c0a741298146 0x107410183ab028a) (w 0x19c041820f038a 0x1c416782850152 0x11a41468249049a 0x12c425a83fb0cb6)) (q (w 0xa2c07486a5096e 0x20e061802080e3 0xee1c4803b0af9 0x42061c3290681) (w 0x6842cc80c90c26 0x118c24585fb0b7a 0x151c25783930822 0x7c2be829109ae))) (q (q (w 0x1552064c53701d2 0xb140bb413184b6 0x10040088552828b 0x19fc065848b09d6) (w 0x284113857d023e 0xbcc2c081170052 0x15f2065c57d0aee 0x209c212411f8aee)) (q (w 0x15f424784730962 0xa4113851b0196 0x160408b811f0142 0x116c2a940a185e6) (w 0x122c40d840109d6 0x146a065c0a10822 0x116c275829b104e 0x84050854109a2)))) (q (q (q (w 0x47e06585c30d4a 0x84421800b0a35 0xfc406585c30d4a 0x12542db881b09d6) (w 0x2e08f85530802 0x2464065c0810821 0x2c2338028823f 0x189401481d9022e)) (q (w 0x1cc1b081170016 0x45c00586250142 0xe5c014400b86c2 0x52e0058484822f) (w 0x6140abc18d0041 0x16042bc827f0ca2 0x146c1db84eb0016 0x2b2050c0a10296))) (q (q (w 0x1604050854109a2 0xd5c20c400b8016 0x52e491800a8143 0x52a0b0c3990051) (w 0xadc014414b8d36 0x234c08d874882cf 0x129420383f10b7a 0x520b6c34d06ce)) (q (w 0x32c2f2401583ae 0x5ce18480288197 0x100c01783bf0c05 0x95c0e188d30aba) (w 0x136c0658021053e 0x2c43881730a96 0x5b4372801d0002 0xd4446283e88197))))) (q (q (q (q (w 0x157408d81210e0e 0xa7c2a582570386 0x74000800b02e6 0x1dc010816d0dca) (w 0x3bc04d40cb8196 0xb7a065c0cb01df 0x74416d82f507b2 0x5dc00a814882ef)) (q (w 0x136c2a5858b03be 0x16640e4855d005e 0x7401480010016 0x15dc2cc819702da) (w 0x32c0b680010016 0xa4000800b0612 0x56077816d003a 0x8ec16383510c81))) (q (q (w 0x1ca004c09b0012 0x89c0ec409b844e 0x541b0831f0052 0xc7c01480090136) (w 0x173a004c01506c2 0x16fc203830106a6 0xc941a08489092a 0x57c0c380b9033e)) (q (w 0x28c1a683730616 0xd8418f80290012 0x9fc05f409b802a 0x2404d826b08ee) (w 0x61c21d839a8137 0xc1c028815f02c6 0x1b5c0c140518146 0xc09b819103d2)))) (q (q (q (w 0x144026845b03be 0x44c33e845c809b 0x5ac0cd804d000a 0x541b0831f0052) (w 0xe1a004c09b0012 0x2c298404d8502 0x26e3fe800680a3 0x1a018c0310015)) (q (w 0x119c00340b9842e 0x1561af8054800f 0xa205fc39f0051 0x89c01440cb84f2) (w 0x44e131802881df 0xa209bc2b90051 0xa8401040298736 0x23604680208293))) (q (q (w 0x8207ec0fd0041 0x3dc01041018202 0x2f605e82a28043 0xbc11a84910279) (w 0xc37b83d681ef 0x1cc0bd817f074a 0xb9429587c10152 0x29c1b086431116)) (q (w 0x23bc3964003848a 0x4f6227852b0a66 0x222a0b1c2e50956 0x58e0b1816d91ae) (w 0x14ac29b80cd0a65 0x4ac0b18002819b 0x33406e8615074a 0x10ac246809c8007)))))) (q (q (q (q (q (w 0x14ac0eb80dd093e 0x4fa001c0030a66 0x14da066c00304da 0xc13686ff0c5a) (w 0x10c0bd4003819a 0x582066c6150087 0x1914001412b854e 0x222a001c0cd01ba)) (q (w 0x33606e862f0b8e 0x44209fc5d301b9 0x334295813f04da 0x186c1eb85370006) (w 0x4461eb861a819b 0x33600180cd0959 0x1e406683210a55 0x37429b82290222))) (q (q (w 0x1cc03d830a80f3 0x55c09f80790006 0x222c17240038c36 0x1f2c103842080f3) (w 0x113c1e085b900b2 0xd341fe84050806 0x1663f8807f0246 0xac246823d068d)) (q (w 0xbbc221847908e6 0x1640b88353086a 0x133432781c1037e 0x1fc403f81230a52) (w 0x14cc001851105ba 0xac00384e28057 0x22a41f087ca80b3 0x1fe02c80030a22)))) (q (q (q (w 0x138c44280110a55 0xae03f80590056 0x138c245845b0139 0x1cc03d84bb016e) (w 0x144429484cd0616 0x16601585370006 0xc2c03988a900f5 0x14dc02c85ad0962)) (q (w 0x82c03d40598056 0xac40da830b00e6 0xac29b8059022a 0x138c431807880b3) (w 0xc28888d708b6 0xae02c802b0a6e 0x1c27180b70c1d 0xc2888529099a))) (q (q (w 0x1ada03cc02b0a56 0x16fc21482ff0cc2 0xd343fa8045016e 0x8d414587af036e) (w 0x133403c853303ae 0x16400185110a52 0x45a001c02b0a56 0xaec345402b864a)) (q (w 0x99c31b861704ae 0xc028830f0392 0x11407c81f6808b 0xc02881c904ce) (w 0x86c05e4045861e 0x18dc30b825704f6 0x72418780450f86 0x166001805104ce))))) (q (q (q (q (w 0x127a03cc0d30051 0x9ac271886f084e 0x99c29581d704c2 0x1fe00180510a66) (w 0x1ca205ec05d0271 0x13cc288809d07aa 0x138c133852b04c2 0x1fc001805104d6)) (q (w 0x99c1dc809c80ff 0x14dc001805104c2 0x1a9405e407f80fe 0x14dc11484d4817b) (w 0x1441c2830b0a56 0x33606e807f0006 0x48e001838500a1 0x4e600180b100a1))) (q (q (w 0x1fc38a816d06e5 0x376066852b01ba 0x14406e805d0bed 0x222a06ec1390006) (w 0x11cc2588373017a 0x37429b848f0dfe 0x1fc0018051019a 0x2f42bb8510817b)) (q (w 0x2240258256819b 0xc94195811681bb 0x4fe05d81868273 0x21f40b1c0450a55) (w 0x16b41df84b10e52 0x14dc27181750806 0x1444033811b019a 0x8cc358416d817a)))) (q (q (q (w 0x5b404480070522 0x58a0b6c00300a2 0x33429b82310466 0xfac39441638d62) (w 0x1c29583f709c6 0xa3c10988df02a6 0x14408d81630502 0x14dc05e85110006)) (q (w 0x18aa0b1c16d019a 0x16429b416d8522 0x18043524059819a 0x138c1b980070cbe) (w 0x2f4288807f07da 0x14ca0b8c0590a56 0x11429587290686 0x33429b80bd0a22))) (q (q (w 0x1440b8808909c6 0x1ef424a40458006 0xc3c04e811b0a56 0x138c05e851105f6) (w 0x5c4044804504aa 0x14430b80cd0a6e 0x18d40a640458006 0x75c36a8165083e)) (q (w 0x116c2958533046a 0xd340018529000e 0x33429b80bd0a22 0x14aa044c31502c6) (w 0x14407c87290072 0x138c06685370006 0xfc404480bd0a22 0x9c11f4039896e))))))) (q (q (q (q (q (q (w 0x3cc2ed81450f42 0xf0c0408259021a 0x1422785bf080e 0x8bc21384310852) (w 0xc541a681b503a2 0x95a013c1d7005e 0x1fc0018051009a 0x9c299409d808a)) (q (w 0xe404e81c90a56 0x14a4266808909c6 0x2f4288800300a2 0x9e0b180cd0a6e) (w 0x14dc001819700a1 0x16430f4039819a 0x904297829d0292 0x14401c82570502))) (q (q (w 0x9c022807f0006 0x14da01cc123004f 0x9c1894045819a 0xc028804503a2) (w 0xe4140861e808b 0x79408582f680b3 0x16412b40898a6e 0xc028804500fe)) (q (w 0x276065811680b3 0xa7429780cd0111 0x90412b802700b2 0x144022807f03be) (w 0x14da001c0390006 0xc30b82b10aee 0x2f42888027008a 0x133404081788007)))) (q (q (q (w 0x14ec1b2849b0a52 0x14ea013c34d0006 0x2b201cc0030d7a 0x1b72022c5130996) (w 0x4005405986f2 0x226092818480ff 0x5f205ec15702f9 0x17400f40cd80ba)) (q (w 0x2360cd80bd011a 0x77205ec6730b0d 0x151c26b858706b2 0xe3c23d40f3848a) (w 0xdec07480d90b86 0x1b7420c849b06fa 0x161c47183590ce6 0xa540cd80d50a8e))) (q (q (w 0x2e04680f30016 0x2cc1ba80c9049d 0x4cc3eb817f00ce 0x1c046819b021e) (w 0x1c2059c00b0b32 0x151c26b87b9046a 0x9040a1813e80e3 0x12dc2be83fb029e)) (q (w 0x97c08a86a500e2 0x1c05180b3000a 0x160058599011a 0x170c0b986a50119) (w 0x7c07181a30822 0x2340cd800509e2 0x161c0058599003a 0x99c07b8558800b))))) (q (q (q (q (w 0xcac05f83728017 0x7e13383850682 0x13c400f82470af9 0x10b420085590032) (w 0x1a9425884b30cb6 0x40a00fc0050a6e 0xde403e84ab089e 0x122c09d84ae80e3)) (q (w 0x78203ec28b0802 0x1f42ac80190086 0x15f403880bf06e2 0x1429b801f025e) (w 0x14dc00f812f019a 0x62429b4019800a 0x93c037801f800a 0xad41b9837104da))) (q (q (w 0x6600285370032 0x10e002805f0a6d 0x1429b86a500d5 0x1be05e859880d7) (w 0x170c03540718032 0x1ae2b980710936 0x7e035801f02f5 0x44c00c88990b31)) (q (w 0x1429b8043003e 0x5400384f0800b 0x6aa00cc0050a42 0x4940d5401f817e) (w 0x1662021c0630226 0x151c26b80190836 0x1ae0028521069a 0x1662038c0ef0b81)))) (q (q (q (w 0x1ac2be807103ba 0x135c29b801509e2 0x14290834d0a8e 0x49400f406b8086) (w 0x1664055802701fa 0x218c20b84f106ce 0x1ac1a6854709ae 0xa200fc0050a42)) (q (w 0x23fc0518325057a 0x1ac120823b06a2 0x14290801509e2 0xdca038c01f0afa) (w 0x26c05f84f10016 0x14290811b00d6 0x1c429b801f0afa 0x2c35e85988017))) (q (q (w 0x14842d880050a42 0x14c2fe400b800a 0x64029c599003f 0x14842a384d70a6e) (w 0x175a00cc00b000a 0x46c17e406b852a 0x148408983a70afa 0x14c00c800b000a)) (q (w 0x14290854709ae 0x4ac3e340198016 0xd34112801c80e3 0x1f4076853680fb) (w 0x14290800b0032 0x15f2046c4d70a8e 0x148415a83a700d6 0x14a055c00b000a)))))) (q (q (q (q (q (w 0x14290800b011a 0x1662029c4d70a8e 0x168c055849b0cde 0x14dc02984f10716) (w 0x14842a384d700fa 0x6600c800b000a 0x6429b84d7023d 0x151c00285210016)) (q (w 0xa44315855880a7 0x1aa203ec0190016 0x22c2be408d817e 0x1f404684f110c6) (w 0x640028521017e 0xffc2cc407d80a6 0xa44002852100fa 0xea002c00b0032))) (q (q (w 0x6400280530136 0x13c401185868077 0x2c00c80050076 0x1b1c25885ed00de) (w 0x160058019000a 0x12005c1db04b1 0xc29d40058666 0x5840b382428033)) (q (w 0xee0a881168047 0xae216802b0681 0x91a029c08f029d 0x2ea037c4050782) (w 0x6b4027803b01b6 0x60a01dc1130212 0xfb42ae407d8312 0x4a40b0408b8152)))) (q (q (q (w 0x23e05f8370811b 0x6ac0d480cf0865 0x2ae092811702c2 0xa203ec15f00f9) (w 0xf22059c2bd08fe 0xad41d340bb87b6 0x32615a81ee817b 0xc1a00cc01d0031)) (q (w 0x113c031851d006e 0x7624d85b50932 0x69c01081010269 0x1417c82be8043) (w 0x33619e8004806f 0xd5401b87410a29 0x2a41b584a507e2 0x44c06d403789c2))) (q (q (w 0x34c3528088819f 0xc9408b80290226 0x170c21680370682 0x2a41b5849b0942) (w 0x1a6c38b85148053 0x24c02c40378152 0x1a6c01b81c904d2 0x3d201bc0050152)) (q (w 0xde01b805984ca 0x1a9408780fd01fd 0x14542e182bf04d2 0x1a6c33987170936) (w 0x22600280a90a3a 0xec04e81cf01b9 0x2241328113019e 0xa60028029006e))))) (q (q (q (q (w 0x132c122815502d1 0xa601480a90a22 0x1201bc30f0009 0xccc0e240898392) (w 0x34e09680048127 0x1206ac1cf0009 0x217c00240d983a6 0x3a60f2800481b7)) (q (w 0x12076c8db0009 0x57400240f3857e 0x3f62fc800481eb 0x1207fc1410009) (w 0xccc125410189b2 0x4261d180048207 0x12058c0b10009 0x1cc002410b8376))) (q (q (w 0x4362fb800480e7 0x1203dc07b0009 0x11842f340058012 0xde414880e50182) (w 0x4cc45c810c8013 0xd424d40298052 0x292060c36b006b 0x4041ba404f809e)) (q (w 0x5429d40e581d2 0xdbc093410d89ea 0x126c2e184a5080e 0xca087c34d06ce) (w 0x47e0018005800a 0x14fc251842f0871 0x6bc0d880cd0cde 0x49e35e80288247)))) (q (q (q (w 0x4a608488930ab9 0x26409481250631 0x26608d8379012a 0x18c01e81250105) (w 0x19c03b863b0096 0xde408d80990232 0xa4093809509ea 0x13940918512807b)) (q (w 0x152c35e803d0a96 0x18c16a403d807a 0x3b410a801b008e 0x3cc0e1820d02de) (w 0xae01584a08037 0x46c08480f70ab9 0x32c03c87e4808f 0xfec1c5805280c7))) (q (q (w 0x18203bc11b080e 0x1dc25b86a50f52 0x14a023c04700c6 0x1ca4029c3e907ea) (w 0x424030c55d0116 0x182031c11b02d6 0x44c04e80630036 0x43408d8047019e)) (q (w 0xa40b5812709ea 0xf341b5401b807a 0x6c4066853f005e 0x1af4289403d835e) (w 0x6c2a584e5007a 0xc3418b80da8037 0xdc4459837501f6 0x6c072811f01d2)))))))) (q (q (q (q (q (q (w 0xa407e85128037 0x3d400b40298036 0x8d42ae808904d2 0xde400d8641045a) (w 0x5e00d889900b2 0x5c04a844b0051 0x28c05980d0802f 0xf600b801b0482)) (q (w 0x27406a803b01b9 0xf413280cf0226 0x23201ec0170036 0x5c00d824105b2) (w 0x12dc4124017807a 0xf608d87930242 0x204023c3e911a1 0x1af426d854b007a))) (q (q (w 0x5e1228029002e 0x6c00b80e90c0d 0x105c08784ea802f 0x1504268851b0037) (w 0x16620f80928053 0x1002030c28b0491 0x6e42884063908e 0x1504268801e80ef)) (q (w 0x5c35e851a803f 0x20e1dd849a80f3 0x8cc0a3805900c1 0xa2c08e834706fe) (w 0xfc42da85c3085a 0xdac252849b0942 0xffc0f1851309c2 0xac1b540618516)))) (q (q (q (w 0x4dc052402b8226 0x184045c11302c2 0xdaa030c89900f2 0xae28a802b00da) (w 0x6c0148863098d 0xd9c24d85b50cca 0x22c015834d002e 0x1da00dc89900c2)) (q (w 0x6c00b80510d7a 0xd8c490801c8037 0x1af434d80170a36 0xcbc083401d8036) (w 0x14741a0833f0186 0x113c2e1842d0ece 0xda424c849b0942 0x144c265851506f2))) (q (q (w 0xd5400e80170a36 0xd241b440298d7a 0x1454145892100c6 0x1af400e80170a36) (w 0x146a00ec0290086 0x7435e80170eee 0xa5434d85a88053 0x10e00b851b0057)) (q (w 0x5c01d8649003d 0x6c00e80290086 0x5c0188510803b 0xa401880388053) (w 0x2a014c01d002e 0x3140b2847b0846 0x6743f4838d071e 0xf8c016400b8832))))) (q (q (q (q (w 0xe341c780c50406 0x16dc0ce85bd0fd2 0x126c2e184a507e2 0x170c005402d86d6) (w 0x129424d844f0b6e 0x1a6c28e83650932 0x144c288814b005a 0x1af400b8051014e)) (q (w 0x2e014801b003a 0x2c00b802b00a1 0x42c189400b803a 0x6c3a080c68037) (w 0x7ac1b384a507e2 0xd5400580170122 0x130a00ec00b00ca 0x3aa014c01707ae))) (q (q (w 0x12842db85c3085a 0x13941b284a50936 0x1440148001032a 0x5c005801d0122) (w 0x17a00ec00b00ca 0x226406080298226 0x21040ca85a88057 0xac00b8051052a)) (q (w 0xc4a00ec00b003a 0x2c00e802b81fe 0x136c05b80468017 0x2a400b85810a96) (w 0x34c189401d8016 0x13d2016c01d0cf2 0xb429d80010056 0x7400b800b0b02)))) (q (q (q (w 0x49402780208003 0x2e000811f0172 0xad400b827506e9 0x47c00ec0e906e2) (w 0x362010c00b0002 0x3ec1868209062e 0x2c010802d911e 0x5c08f837106ea)) (q (w 0x6c005c00101d2 0x1ec31880c68043 0x84074837506e2 0x2c04880510002) (w 0x2e005802b002e 0x5c27580090af1 0x2fc1ba807b0016 0x400880e906e2))) (q (q (w 0x196c38984ec8013 0x4435284b10646 0x1ec00580090002 0x3a41ba8371017e) (w 0x7400040098002 0xdd4004802d0012 0x4074801706e2 0x2400d811e8013)) (q (w 0x3bc03940118002 0x6e00083610032 0x440158783018d 0x24001811f0036) (w 0x600080170016 0x2004c12510b9 0x1a4a005c1250b8a 0x8b425b81f907e2)))))) (q (q (q (q (q (w 0x12c02e80ec8023 0x235c00040178386 0x7601a83668037 0xae00080218672) (w 0x2a4016c22b0175 0x1f4005802b09ea 0x84005402b8002 0x4435840218002)) (q (w 0x224134811b0d4a 0x1602008c0a90522 0x7c405480110c7a 0x3e4015800b0042) (w 0x6c04740118002 0x1ec2008c011006e 0x58408b8137007e 0x6c00081130482))) (q (q (w 0x1bc46940218022 0x146a015c58101ae 0x91c270401f803e 0x1bbc24d85b5010a) (w 0x84005801f0002 0x8401584f4803f 0x7e005801f0152 0x861c7805904a1)) (q (w 0x4400f801b0051 0xa601d800a803f 0x7c00d80110075 0x4600880c90016) (w 0x2a00fc39d0001 0x760008357003a 0x442ae816d0015 0xa9c00f401d803a)))) (q (q (q (w 0x7c0898160803f 0x126428e80110a2a 0x226400e835706d2 0x154276401f8002) (w 0x139c1a98117064a 0x1294203838b0b9e 0x24000835706d2 0x7444c8113003e)) (q (w 0xec05540098022 0x22640148008803f 0x46c0294009803a 0xfb4008855d0e52) (w 0x242ae80a909ea 0x6c089801f0022 0xb40194009803a 0x139a00ec0090016))) (q (q (w 0xa44008801d0c56 0x18f42a9401d8016 0x26c00580330022 0xa443158009003a) (w 0xa54038401d8016 0x139c0358552803f 0x7400380bd0022 0x4600480330016)) (q (w 0x7400383ed09d9 0x4400480330016 0xcc1f6800a8053 0x13aa015c0110012) (w 0xa40eb802b003e 0x2f4417834d0022 0x2c019801d000e 0x4004801b017e))))) (q (q (q (q (w 0xc04b400783e2 0x30429d4009800e 0x2600480070006 0x1c00184bf0a75) (w 0x1c09e400b8222 0x38411e40118002 0x70c0768067068e 0x6f4220801103c6)) (q (w 0xa0414b83c3085a 0x1294250837b06fa 0xd9446085a90932 0x14ec1ab84e30a52) (w 0x1c00580090006 0x20c1b440098002 0x138c005800900a2 0x1c001853b06ae))) (q (q (w 0x43405440038002 0x160038003000a 0xc00282450089 0x131c05640098002) (w 0xc004801509ca 0x160008245000a 0x1fc028805700ed 0x160038003000a)) (q (w 0xd3c04f4009820a 0x38c050400b8002 0x2600080030012 0x131c27282450159) (w 0x2600080030012 0x68c0ce80df0015 0x12bc0098021046e 0x6c14586f9088a)))) (q (w 0x1fc26384e500a2 0x16dc24c85bf0012 0x11a424d85c3094a 0xc1ab83670946) (w 0x8c0070002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,102),(1,1245248),(2,1474712),(3,193),(4,14295433337),(5,886403153830080639171985276934),(6,1783634366762156098),(8,10201538657),(11,959377233695997980),(12,12885942392),(13,127),(17,140751716466784),(18,1261025489796145157),(19,105559626350645),(30,432391748145553436),(32,6450519345508564950321459521355800),(34,6641372858720836919348),(36,188180789725234124029280960516),(37,121510329843740),(38,3113181),(40,14228652116),(45,1540295950257020959),(46,117110136283164),(52,1261025489796145171),(58,53332488495129),(63,14227611673),(64,1878037332054220806),(67,136355079848039),(84,12080578612),(87,116561118691414),(88,16711852233),(90,3800421132488621457416),(115,175926222757905),(119,141303955308640),(120,1585320401322909713),(126,14295670937),(128,127557913190581),(129,3911115113777477492740),(143,16711680180),(152,1540341031643103304),(156,17180778599),(173,4648863258642313510918),(175,1400935),(185,136903492878432),(192,403600492662010000414735384580),(217,196820501061699),(225,119311307448416),(229,8117540287063193460898),(230,66527836250185),(257,1751958535203815490),(258,1824016129241743426),(270,262470491963644309505084358662),(273,954846690396373016),(285,53330676457522),(319,1736859),(340,2150175607069896720337866078683142),(361,876647),(364,141303888740449),(383,1612353544966168646),(411,83570870509592),(412,16643973223),(454,25502113877),(455,25502064717),(473,35736074264584),(483,3252489),(489,2424839),(494,3449113),(504,3547433),(509,3547437),(512,24696856649),(533,3449161),(534,3481969),(551,3383639),(564,3514721),(607,105565196853312),(690,25501999133),(731,3547457),(735,3383655),(737,3416445),(746,208915397255197),(754,175926222757913),(765,12986944728738130567197),(788,1333210630068568080),(813,3449173),(834,176473763946516),(887,25233924199),(959,186926976737365),(969,3547189),(1006,12101528030949210136584),(1012,3113067),(1024,175928370536465),(1028,25502163035),(1037,175928370536473),(1075,12101528036447238037572),(1086,25502163021),(1094,3113079),(1108,25502163029),(1151,999534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0xf8c008801b0081 0x1fa4102840b0406 0x1441c784e5071a 0x16dc0d1819d018a) (w 0x126c2e1807f094a 0x24001835706ce 0x2a008c0070002 0x31400885d501ce)) (q (w 0x16dc2e181a3033a 0x1264252849b0b7e 0x1441ab801b06ce 0xc004807f098e) (w 0x96a004c0070002 0x113c21683470586 0x206c03a840f082a 0x2400183390b16))) (q (q (w 0xb0c098400b8002 0x1d42008347111a 0x105422785c3085a 0xc40d840f0822) (w 0x40a005c00b0162 0x1f7443382ff001e 0x223414184ed03ae 0x170c215887d070e)) (q (w 0x1224245848d0b7e 0x139c11a82450802 0x2400584f50162 0x17ec024400b8002) (w 0x16c0a9824d0026 0xcdc08a82230552 0x8cc196817f015e 0x141a382d30682)))) (q (q (q (w 0x12ac22784c709ca 0x12c432d84b707f6 0x11a407884b3085a 0x14414588a9096a) (w 0x4001800b00fe 0x12c432d877f000e 0x1c00580511152 0x72c14481808017)) (q (w 0x15941c38025064e 0x10b40348341009a 0x104c20a85c307ba 0x70c07185e50822) (w 0xc0058005002e 0x4004854b09b6 0x95c0da80b4801f 0x75c002804b0202))) (q (q (w 0x2c2c58087005e 0x4004800f0aba 0x1574001802f0766 0x68a007c009001e) (w 0x19c02e80e30d0a 0x5cc0018005001e 0x13d2002c00b0036 0x2400d800502e6)) (q (w 0x3bc01140058016 0x24002807f09ea 0xe001801b0016 0x9c2884005814e) (w 0x7343144009800e 0x3410e83c7065a 0x21f43f483f107a6 0x200424d85c31012))))) (q (q (q (w 0x12942db81a301be 0x6cc00080050dde 0x1bbc24c85bf0012 0x23fa002c00106ae) (w 0xb6411d83510272 0x2a400380010a76 0x1600180fd000a 0x1c00180fd023d)) (q (w 0x12fa002c0050013 0x114000400b800e 0xd9425282450f26 0x3f4000800b06ae) (w 0x5640ad400b8006 0x6740d180e70682 0xf404084110916 0x136c00c8005048a))) (q (w 0x2a4004853b0a96 0xc07e80070016 0x60af80008007 0x40c3800304fd) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h22 h28 h30 h44 h52 h56 h58 h62 h64 h84 h89 h91 h92 h93 h95 h105 h107 h123 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u24 := (R u56 (R u22 (R u20 Z1195 20) 22) 56)
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u54 := (R u62 (R u56 (R u22 Z2768 22) 56) 62)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 Z1874 37),Z3566,(R (R u1 Z18 1) u5 5)⟩,⟨Z457,Z2329,Z3791,Z457⟩,⟨Z798,(R (R Z2616 u19 19) u52 52),Z3969,Z798⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R u62 (R (R (R Z3180 u30 30) u54 54) u58 58) 62) u64 64),Z4137,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u7 Z1973 7) 37),Z3644,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z488 u73 73),Z2373,Z3862,(R Z488 u73 73)⟩,⟨(R u20 Z878 20),(R (R (R Z2803 u86 86) u120 120) u126 126),Z4028,(R u20 Z878 20)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z3300,Z4166,(R (R (R Z1630 u24 24) u30 30) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R u121 (R u105 Z2096 105) 121),Z3690,(R u7 Z305 7)⟩,⟨Z694,Z2435,Z3884,Z694⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R u56 (R (R (R Z2881 u24 24) u52 52) u54 54) 56) u64 64),Z4085,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z1732,Z3337,Z1732,Z1732⟩⟩,⟨⟨(R u71 Z368 71),Z2260,Z3758,(R u71 Z368 71)⟩,⟨Z769,Z2487,Z3942,Z769⟩,⟨(R u71 Z1171 71),Z3052,Z4114,(R u71 Z1171 71)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u107 107),Z3439,(R (R (R Z1817 u67 67) u97 97) u107 107),(R (R (R Z1817 u67 67) u97 97) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u101 Z1892 101),Z3610,(R u1 Z36 1)⟩,⟨Z462,(R u62 Z2339 62),Z3826,Z462⟩,⟨Z803,Z2675,Z3974,Z803⟩,⟨(R u93 Z1527 93),Z3211,(R Z4142 u107 107),(R u93 Z1527 93)⟩⟩,⟨⟨(R u20 Z157 20),(R u101 (R u71 Z1999 71) 101),Z3653,(R u20 Z157 20)⟩,⟨Z557,Z2383,Z3868,Z557⟩,⟨(R u22 Z882 22),(R u56 Z2808 56),Z4065,(R u22 Z882 22)⟩,⟨(R (R Z1654 u92 92) u95 95),(R (R Z3316 u120 120) u126 126),(R (R Z1654 u92 92) u95 95),(R (R Z1654 u92 92) u95 95)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3712,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u7 Z725 7),(R (R Z2456 u44 44) u64 64),Z3897,(R u7 Z725 7)⟩,⟨(R u93 Z1060 93),(R u57 Z2919 57),Z4093,(R u93 Z1060 93)⟩,⟨Z1752,Z3372,Z1752,Z1752⟩⟩,⟨⟨Z441,Z2264,Z3762,Z441⟩,⟨Z774,(R u57 Z2499 57),Z3949,Z774⟩,⟨(R u57 Z1245 57),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z4120,(R u57 Z1245 57)⟩,⟨Z1831,Z3509,Z1831,Z1831⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u37 Z1907 37),Z3615,(R u1 Z41 1)⟩,⟨Z480,(R u62 Z2345 62),Z3830,Z480⟩,⟨(R u65 Z843 65),(R (R Z2696 u84 84) u120 120),Z4019,(R u65 Z843 65)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z3232 u64 64),Z4148,(R (R Z1552 u86 86) u126 126)⟩⟩,⟨⟨Z163,(R u56 Z2023 56),Z3660,Z163⟩,⟨(R (R Z572 u28 28) u44 44),Z2392,Z3876,(R (R Z572 u28 28) u44 44)⟩,⟨(R u91 (R u83 Z954 83) 91),Z2817,Z4070,(R u91 (R u83 Z954 83) 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3321,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z2142 u41 41) u58 58),Z3718,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u75 (R u71 Z742 71) 75),Z2468,Z3921,(R u75 (R u71 Z742 71) 75)⟩,⟨(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54),(R u57 Z2925 57),Z4104,(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54)⟩,⟨Z1758,Z3385,Z1758,Z1758⟩⟩,⟨⟨Z447,Z2268,Z3776,Z447⟩,⟨Z778,(R (R Z2565 u52 52) u58 58),Z3954,Z778⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4126,(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z1844 u44 44) u52 52),Z3515,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1938 101),Z3619,(R u65 Z65 65)⟩,⟨Z484,Z2351,Z3858,Z484⟩,⟨(R u20 Z868 20),(R u101 Z2736 101),Z4024,(R u20 Z868 20)⟩,⟨(R (R Z1579 u27 27) u29 29),(R (R (R Z3260 u95 95) u123 123) u125 125),Z4155,(R (R Z1579 u27 27) u29 29)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R u56 Z2030 56),Z3666,(R (R Z188 u67 67) u84 84)⟩,⟨(R u93 Z635 93),Z2411,Z3880,(R u93 Z635 93)⟩,⟨(R (R (R u20 (R Z991 u19 19) 20) u24 24) u28 28),Z2850,Z4074,(R (R (R u20 (R Z991 u19 19) 20) u24 24) u28 28)⟩,⟨Z1724,Z3327,Z1724,Z1724⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z2191 u41 41) u44 44),Z3724,(R u7 Z339 7)⟩,⟨Z761,Z2483,Z3929,Z761⟩,⟨(R u7 Z1149 7),(R u57 Z3002 57),Z4108,(R u7 Z1149 7)⟩,⟨Z1787,Z3432,Z1787,Z1787⟩⟩,⟨⟨Z453,(R u101 Z2304 101),Z3783,Z453⟩,⟨Z791,(R (R Z2589 u113 113) u122 122),Z3962,Z791⟩,⟨(R (R Z1335 u89 89) u92 92),(R u62 (R u57 Z3106 57) 62),(R Z4132 u107 107),(R (R Z1335 u89 89) u92 92)⟩,⟨Z1866,Z3531,Z1866,Z1866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u37 Z1879 37),Z3568,(R u65 Z22 65)⟩,⟨Z458,(R u62 Z2332 62),Z3792,Z458⟩,⟨Z800,(R (R Z2618 u19 19) u52 52),Z3971,Z800⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),Z4139,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨Z141,(R u37 (R u7 Z1974 7) 37),Z3645,Z141⟩,⟨(R u91 (R u75 Z525 75) 91),(R Z2379 u126 126),Z3863,(R u91 (R u75 Z525 75) 91)⟩,⟨(R u20 Z879 20),(R (R (R Z2805 u86 86) u120 120) u126 126),Z4029,(R u20 Z879 20)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z3309,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),Z3691,(R u7 Z306 7)⟩,⟨Z704,Z2437,Z3885,Z704⟩,⟨Z1023,(R (R u56 (R (R Z2883 u24 24) u54 54) 56) u64 64),(R Z4087 u107 107),Z1023⟩,⟨Z1734,Z3339,Z1734,Z1734⟩⟩,⟨⟨(R u71 Z369 71),Z2261,Z3759,(R u71 Z369 71)⟩,⟨Z770,(R u57 Z2490 57),Z3945,Z770⟩,⟨(R u83 (R u71 Z1174 71) 83),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z4116 u107 107),(R u83 (R u71 Z1174 71) 83)⟩,⟨Z1818,Z3469,Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1901 101),Z3611,(R u1 Z37 1)⟩,⟨Z477,(R u62 Z2341 62),Z3827,Z477⟩,⟨Z808,Z2676,Z3975,Z808⟩,⟨(R u93 Z1529 93),Z3229,(R Z4144 u107 107),(R u93 Z1529 93)⟩⟩,⟨⟨(R u20 Z158 20),(R u101 (R u71 Z2000 71) 101),Z3654,(R u20 Z158 20)⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z2385,Z3873,(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨Z899,(R u56 Z2811 56),Z4067,Z899⟩,⟨(R (R Z1655 u92 92) u95 95),Z3317,(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z2139 u41 41) u44 44),Z3713,(R u71 Z320 71)⟩,⟨(R u71 Z733 71),(R (R Z2458 u44 44) u64 64),Z3903,(R u71 Z733 71)⟩,⟨(R u93 Z1067 93),(R u57 Z2920 57),Z4097,(R u93 Z1067 93)⟩,⟨Z1753,Z3380,Z1753,Z1753⟩⟩,⟨⟨Z443,Z2265,Z3763,Z443⟩,⟨Z775,Z2541,Z3951,Z775⟩,⟨Z1288,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4121,Z1288⟩,⟨(R (R Z1839 u44 44) u52 52),Z3510,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1914 37),Z3616,(R u1 Z44 1)⟩,⟨Z481,(R u62 Z2346 62),Z3831,Z481⟩,⟨(R u83 (R u65 Z849 65) 83),(R (R Z2698 u84 84) u120 120),Z4020,(R u83 (R u65 Z849 65) 83)⟩,⟨Z1562,(R Z3233 u64 64),Z4150,Z1562⟩⟩,⟨⟨Z178,(R u56 Z2025 56),Z3661,Z178⟩,⟨(R u75 Z576 75),Z2394,Z3877,(R u75 Z576 75)⟩,⟨(R u91 (R u83 Z958 83) 91),Z2824,(R Z4071 u107 107),(R u91 (R u83 Z958 83) 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3322,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z334,(R u105 Z2145 105),Z3719,Z334⟩,⟨(R u71 Z746 71),Z2475,(R Z3923 u107 107),(R u71 Z746 71)⟩,⟨(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54),(R u57 Z2927 57),Z4105,(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54)⟩,⟨(R Z1760 u97 97),Z3386,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨Z450,Z2269,Z3778,Z450⟩,⟨Z779,(R (R (R Z2567 u52 52) u54 54) u58 58),Z3955,Z779⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4127,(R (R Z1313 u30 30) u58 58)⟩,⟨Z1846,Z3519,Z1846,Z1846⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1939 101),Z3620,(R u65 Z69 65)⟩,⟨Z485,Z2362,Z3859,Z485⟩,⟨(R u22 (R u20 Z875 20) 22),(R u101 Z2742 101),Z4025,(R u22 (R u20 Z875 20) 22)⟩,⟨Z1606,(R (R (R Z3263 u95 95) u123 123) u125 125),Z4157,Z1606⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u56 Z2031 56),Z3668,(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z647 u69 69) u73 73),Z2418,Z3881,(R (R Z647 u69 69) u73 73)⟩,⟨(R (R (R (R u20 (R Z992 u19 19) 20) u24 24) u28 28) u52 52),(R Z2855 u120 120),Z4076,(R (R (R (R u20 (R Z992 u19 19) 20) u24 24) u28 28) u52 52)⟩,⟨Z1726,Z3328,Z1726,Z1726⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z2193 u11 11) u41 41) u44 44),Z3746,(R u7 Z343 7)⟩,⟨Z764,Z2484,Z3933,Z764⟩,⟨(R u83 (R u71 Z1161 71) 83),(R u57 Z3010 57),Z4109,(R u83 (R u71 Z1161 71) 83)⟩,⟨Z1788,Z3433,Z1788,Z1788⟩⟩,⟨⟨Z454,(R u105 (R u101 Z2307 101) 105),Z3784,Z454⟩,⟨Z795,(R (R Z2591 u113 113) u122 122),Z3965,Z795⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R u62 (R u57 Z3110 57) 62),Z4133,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,⟨Z1868,Z3534,Z1868,Z1868⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u37 Z1880 37),Z3569,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨Z459,Z2333,Z3823,Z459⟩,⟨Z801,(R (R Z2619 u19 19) u52 52),(R Z3972 u107 107),Z801⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),(R u62 (R (R (R Z3183 u30 30) u54 54) u58 58) 62),(R Z4140 u107 107),(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u20 Z155 20),(R u101 (R u71 Z1988 71) 101),Z3651,(R u20 Z155 20)⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),(R Z2380 u126 126),Z3864,(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107)⟩,⟨(R u20 Z880 20),Z2806,Z4031,(R u20 Z880 20)⟩,⟨Z1648,(R (R Z3312 u120 120) u126 126),Z1648,Z1648⟩⟩,⟨⟨(R u7 Z315 7),Z2117,Z3708,(R u7 Z315 7)⟩,⟨(R u7 Z713 7),Z2439,Z3886,(R u7 Z713 7)⟩,⟨(R u22 Z1030 22),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z4089,(R u22 Z1030 22)⟩,⟨Z1735,Z3341,Z1735,Z1735⟩⟩,⟨⟨(R u1 Z395 1),Z2262,Z3760,(R u1 Z395 1)⟩,⟨Z771,(R u57 Z2493 57),Z3946,Z771⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),(R Z4117 u107 107),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z1819,Z3472,Z1819,Z1819⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3613,(R u1 Z38 1)⟩,⟨Z478,Z2342,Z3828,Z478⟩,⟨Z811,Z2681,Z3977,Z811⟩,⟨(R u93 Z1532 93),Z3230,(R Z4146 u107 107),(R u93 Z1532 93)⟩⟩,⟨⟨(R u20 Z160 20),Z2011,Z3656,(R u20 Z160 20)⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z2388,Z3874,(R (R (R Z570 u11 11) u28 28) u44 44)⟩,⟨Z910,(R u56 Z2813 56),Z4068,Z910⟩,⟨(R (R Z1657 u92 92) u95 95),Z3318,(R (R Z1657 u92 92) u95 95),(R (R Z1657 u92 92) u95 95)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3715,(R u71 Z321 71)⟩,⟨(R u75 (R u71 Z736 71) 75),(R (R Z2460 u44 44) u64 64),Z3909,(R u75 (R u71 Z736 71) 75)⟩,⟨(R (R Z1072 u69 69) u86 86),(R u57 Z2922 57),Z4101,(R (R Z1072 u69 69) u86 86)⟩,⟨Z1754,Z3382,Z1754,Z1754⟩⟩,⟨⟨Z444,Z2266,Z3764,Z444⟩,⟨Z776,(R (R (R Z2562 u52 52) u54 54) u58 58),(R Z3952 u107 107),Z776⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3095,Z4122,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z1842 u44 44) u52 52),Z3512,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 Z1934 101),Z3617,(R u1 Z45 1)⟩,⟨Z482,(R u62 Z2348 62),Z3832,Z482⟩,⟨Z864,Z2700,Z4022,Z864⟩,⟨Z1563,(R Z3234 u64 64),Z4152,Z1563⟩⟩,⟨⟨Z182,(R u56 Z2028 56),Z3663,Z182⟩,⟨(R u75 Z577 75),Z2401,Z3878,(R u75 Z577 75)⟩,⟨(R u91 (R u83 Z961 83) 91),Z2832,Z4072,(R u91 (R u83 Z961 83) 91)⟩,⟨Z1712,Z3324,Z1712,Z1712⟩⟩,⟨⟨(R u7 Z335 7),(R u105 Z2152 105),Z3721,(R u7 Z335 7)⟩,⟨(R u75 (R u71 Z749 71) 75),Z2477,Z3925,(R u75 (R u71 Z749 71) 75)⟩,⟨Z1129,(R u57 Z3000 57),(R Z4106 u107 107),Z1129⟩,⟨Z1765,Z3390,Z1765,Z1765⟩⟩,⟨⟨Z451,(R Z2271 u107 107),Z3780,Z451⟩,⟨Z780,Z2579,Z3957,Z780⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4130,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z1860,Z3528,Z1860,Z1860⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u37 (R u7 Z1962 7) 37),Z3632,(R u65 Z71 65)⟩,⟨Z486,Z2366,Z3860,Z486⟩,⟨(R u22 (R u20 Z876 20) 22),(R (R Z2748 u113 113) u125 125),(R Z4026 u107 107),(R u22 (R u20 Z876 20) 22)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3296,Z4159,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z247,Z2033,Z3670,Z247⟩,⟨Z652,(R Z2430 u107 107),Z3882,Z652⟩,⟨(R (R (R u20 (R Z993 u19 19) 20) u24 24) u52 52),(R Z2856 u120 120),Z4078,(R (R (R u20 (R Z993 u19 19) 20) u24 24) u52 52)⟩,⟨Z1727,Z3333,Z1727,Z1727⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z2194 u11 11) u41 41) u44 44),Z3752,(R u71 Z366 71)⟩,⟨Z765,Z2485,Z3937,Z765⟩,⟨(R u71 Z1165 71),(R u57 Z3011 57),Z4111,(R u71 Z1165 71)⟩,⟨Z1791,Z3434,Z1791,Z1791⟩⟩,⟨⟨Z455,(R u101 Z2317 101),Z3786,Z455⟩,⟨Z796,Z2594,Z3966,Z796⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R u62 (R u57 Z3111 57) 62),Z4134,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨Z1870,Z3563,Z1870,Z1870⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u37 (R Z1888 u5 5) 37),Z3570,Z35⟩,⟨Z460,(R u62 Z2335 62),Z3824,Z460⟩,⟨Z802,(R (R Z2641 u113 113) u123 123),Z3973,Z802⟩,⟨(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R (R u62 (R (R (R Z3184 u30 30) u54 54) u58 58) 62) u64 64),(R Z4141 u107 107),(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨Z156,(R u101 (R u71 Z1997 71) 101),Z3652,Z156⟩,⟨Z546,Z2382,Z3866,Z546⟩,⟨(R u22 Z881 22),(R u56 Z2807 56),Z4033,(R u22 Z881 22)⟩,⟨(R (R Z1653 u92 92) u95 95),(R (R Z3314 u120 120) u126 126),(R (R Z1653 u92 92) u95 95),(R (R Z1653 u92 92) u95 95)⟩⟩,⟨⟨(R u7 Z316 7),Z2135,Z3710,(R u7 Z316 7)⟩,⟨(R u7 Z714 7),Z2450,Z3895,(R u7 Z714 7)⟩,⟨(R (R Z1049 u5 5) u29 29),(R (R u56 (R (R (R Z2885 u24 24) u52 52) u54 54) 56) u64 64),Z4091,(R (R Z1049 u5 5) u29 29)⟩,⟨Z1737,Z3353,Z1737,Z1737⟩⟩,⟨⟨Z440,Z2263,Z3761,Z440⟩,⟨Z772,(R u57 Z2497 57),Z3948,Z772⟩,⟨(R u57 Z1244 57),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4118,(R u57 Z1244 57)⟩,⟨Z1825,Z3508,Z1825,Z1825⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1906 37),Z3614,(R u1 Z39 1)⟩,⟨Z479,(R u62 Z2343 62),Z3829,Z479⟩,⟨(R u83 (R u65 Z840 65) 83),Z2687,Z3979,(R u83 (R u65 Z840 65) 83)⟩,⟨Z1538,Z3231,Z4147,Z1538⟩⟩,⟨⟨(R u20 Z161 20),Z2022,Z3658,(R u20 Z161 20)⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z2389,Z3875,(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨(R (R Z913 u84 84) u86 86),(R u56 Z2815 56),Z4069,(R (R Z913 u84 84) u86 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3319,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3716,(R u71 Z330 71)⟩,⟨(R u71 Z740 71),(R (R Z2461 u44 44) u64 64),Z3915,(R u71 Z740 71)⟩,⟨(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54),(R u57 Z2923 57),Z4103,(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54)⟩,⟨Z1755,Z3384,Z1755,Z1755⟩⟩,⟨⟨Z446,Z2267,Z3775,Z446⟩,⟨Z777,(R (R (R Z2563 u52 52) u54 54) u58 58),Z3953,Z777⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z3099 u122 122) u123 123),Z4123,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z1843 u44 44) u52 52),Z3514,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1937 101),Z3618,(R u65 Z64 65)⟩,⟨Z483,(R u62 Z2349 62),Z3854,Z483⟩,⟨(R u20 Z866 20),(R u101 Z2729 101),Z4023,(R u20 Z866 20)⟩,⟨(R (R Z1574 u27 27) u29 29),(R (R (R Z3259 u95 95) u123 123) u125 125),Z4153,(R (R Z1574 u27 27) u29 29)⟩⟩,⟨⟨Z185,Z2029,Z3665,Z185⟩,⟨(R Z598 u92 92),Z2406,Z3879,(R Z598 u92 92)⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),Z2843,Z4073,(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨Z1723,Z3325,Z1723,Z1723⟩⟩,⟨⟨(R u7 Z336 7),(R Z2169 u122 122),Z3722,(R u7 Z336 7)⟩,⟨Z758,Z2481,Z3927,Z758⟩,⟨(R u7 Z1143 7),(R u57 Z3001 57),Z4107,(R u7 Z1143 7)⟩,⟨Z1773,Z3412,Z1773,Z1773⟩⟩,⟨⟨Z452,(R u37 Z2278 37),Z3782,Z452⟩,⟨Z787,(R (R Z2588 u113 113) u122 122),Z3959,Z787⟩,⟨Z1331,(R (R Z3103 u92 92) u123 123),Z4131,Z1331⟩,⟨Z1865,Z3530,Z1865,Z1865⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 (R u7 Z1971 7) 37),Z3635,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z487 u73 73),Z2368,Z3861,(R Z487 u73 73)⟩,⟨(R u22 (R u20 Z877 20) 22),(R (R (R Z2801 u86 86) u120 120) u126 126),Z4027,(R u22 (R u20 Z877 20) 22)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3297,Z4161,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R Z269 u5 5),Z2055,Z3689,(R Z269 u5 5)⟩,⟨Z684,(R Z2434 u107 107),Z3883,Z684⟩,⟨(R (R (R (R u20 (R Z995 u19 19) 20) u24 24) u28 28) u52 52),(R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64),Z4079,(R (R (R (R u20 (R Z995 u19 19) 20) u24 24) u28 28) u52 52)⟩,⟨Z1729,Z3335,Z1729,Z1729⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z2195 u11 11) u44 44),Z3756,(R u71 Z367 71)⟩,⟨Z768,Z2486,Z3939,Z768⟩,⟨(R u83 (R u71 Z1167 71) 83),(R u57 Z3013 57),Z4113,(R u83 (R u71 Z1167 71) 83)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u107 107),Z3437,(R (R (R Z1813 u67 67) u97 97) u107 107),(R (R (R Z1813 u67 67) u97 97) u107 107)⟩⟩,⟨⟨Z456,(R u105 (R u101 Z2320 101) 105),Z3789,Z456⟩,⟨Z797,(R Z2615 u52 52),Z3968,Z797⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R u62 (R (R Z3179 u54 54) u58 58) 62) u64 64),Z4135,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨(R u37 Z1873 37),Z3564,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
