import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 141304358887647) (lf 548883) (lf 548883)) (node (lf 128104447385737) (lf 126456320278586) (lf 128104447385737) (lf 128104447385737)) (lf 105015911309487) (lf 6376087631)) (node (node (lf 46732801187861) (lf 3211553) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 1026937276964864197) (lf 135805324288167)) (node (node (lf 120407194837147) (lf 3277179) (lf 120407194837147) (lf 120407194837147)) (lf 135802505322663) (lf 5167996997) (lf 130307900350637)) (node (node (lf 1400997) (lf 16912449553) (lf 1400997) (lf 1400997)) (lf 68723839311931) (lf 118761551708356) (lf 62129655382064))) (node (node (node (lf 92369178460297) (lf 141304291885296) (lf 92369178460297) (lf 92369178460297)) (node (lf 129205167038635) (lf 13422477384) (lf 129205167038635) (lf 129205167038635)) (lf 35738356162593) (lf 122610177917086)) (node (node (lf 47832447000599) (lf 3309867) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 15436726471) (lf 132506789388489)) (node (node (lf 3394471143134332141588) (lf 15301640197) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 3825655849) (lf 5436465223) (lf 1957999)) (node (node (lf 11611218085) (lf 131951596797976) (lf 11611218085) (lf 11611218085)) (lf 106115557187741) (lf 5973401673) (lf 9445818464107210014896))) (node (node (node (lf 647199) (lf 3211529) (lf 647199) (lf 647199)) (node (lf 3984766962290204688420) (lf 14630469718) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 141300197630113) (lf 15772475619)) (node (node (lf 18143619768329) (lf 3227973) (lf 18143619768329) (lf 18143619768329)) (lf 1482805) (lf 128107668906183) (lf 130307900137643)) (node (node (lf 6375858207) (lf 15435874311) (lf 6375858207) (lf 6375858207)) (lf 106115288719513) (lf 14966972615) (lf 110621361578709332567638062)) (node (node (lf 10846928735012546469894) (lf 139649252048936) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 9298023808194401697948) (lf 119311307448473) (lf 1040509))) (node (node (node (lf 1319057) (lf 3178773) (lf 1319057) (lf 1319057)) (node (lf 7449485359) (lf 138553766936676) (lf 7449485359) (lf 7449485359)) (lf 55531042021443) (lf 128108474179749)) (node (node (lf 119309428007061) (lf 3244381) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571348) (lf 8560262142083443769480) (lf 68727060930661)) (node (node (lf 2214846489) (lf 13422362641) (lf 2214846489) (lf 2214846489)) (lf 105016045559979) (lf 132505178579145) (lf 140203773452495)) (node (node (lf 22542605918217) (lf 109963377180726) (lf 22542605918217) (lf 22542605918217)) (lf 69823216705591) (lf 6241869909) (lf 68726725247036)))) (node (node (node (node (lf 303109) (lf 140204310388927) (lf 303109) (lf 303109)) (node (lf 8560081976655523119240) (lf 139650460008506) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866527) (lf 8523604055)) (node (node (lf 117108525703317) (lf 3195173) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605737) (lf 47834058006599) (lf 9076870068535266394310)) (node (node (lf 119857371906203) (lf 139269) (lf 119857371906203) (lf 119857371906203)) (lf 9076653869361651925142) (lf 6241755205) (lf 132507057823949)) (node (node (lf 1466535) (lf 92369177608216) (lf 1466535) (lf 1466535)) (lf 35738221977645) (lf 117112082825364) (lf 132507192074417))) (node (node (node (lf 368669) (lf 3162371) (lf 368669) (lf 368669)) (node (lf 15772115115) (lf 128656283091016) (lf 15772115115) (lf 15772115115)) (lf 292768064398032928) (lf 6376104017)) (node (node (lf 47832447049751) (lf 3260721) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607913) (lf 40136939708425) (lf 1080992019110461640)) (node (node (lf 10805813397) (lf 16912449541) (lf 10805813397) (lf 10805813397)) (lf 4362543157) (lf 6375989323) (lf 62129856929839)) (node (node (lf 15369347237) (lf 100066832859176) (lf 15369347237) (lf 15369347237)) (lf 139100906021045) (lf 48934106505241) (lf 9445818463007429755056))) (node (node (node (lf 1433745) (lf 3178765) (lf 1433745) (lf 1433745)) (node (lf 15906218155) (lf 16107044950) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595480224) (lf 59930162274341)) (node (node (lf 3246879176145877778440) (lf 3211591) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 32989107363876) (lf 128107132035269) (lf 1071986469458690218)) (node (node (lf 12819112095) (lf 17046683655) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 1712209) (lf 132507192090831)) (node (node (lf 12282306727) (lf 109963242962996) (lf 12282306727) (lf 12282306727)) (lf 1564735) (lf 1794139) (lf 1040491))) (node (node (node (lf 1812111379) (lf 3326229) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 138553901154406) (lf 7449600047) (lf 7449600047)) (lf 55531042086981) (lf 1044961022799544484)) (node (node (lf 7969822190145161576596) (lf 3309933) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 12175256455500821782594) (lf 68727060930605)) (node (node (lf 4362346525) (lf 704529) (lf 4362346525) (lf 4362346525)) (lf 103916399583387) (lf 1080978823225868432) (lf 8855513644349823500462)) (node (node (lf 252224121671548936) (lf 125356540198966) (lf 252224121671548936) (lf 252224121671548936)) (lf 96114251527134608856825886) (lf 51133398294605) (lf 17181941948)))) (node (node (node (node (lf 319495) (lf 1153061708850118846) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 119859653066816) (lf 1400875) (lf 1400875)) (lf 9371810785588751548590) (lf 52232909938767)) (node (node (lf 116558702772373) (lf 3162407) (lf 116558702772373) (lf 116558702772373)) (lf 91880723694654925561987088) (lf 56630151012419) (lf 9076870068535266164902)) (node (node (lf 2214830107) (lf 12080021509) (lf 2214830107) (lf 2214830107)) (lf 1515577) (lf 14027432139) (lf 139104127590605)) (node (node (lf 1017911383730471076) (lf 105563317338136) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 68723839311901) (lf 51682952798230) (lf 132507057856721))) (node (node (node (lf 1286289) (lf 3227907) (lf 1286289) (lf 1286289)) (node (lf 3020251173) (lf 14227783764) (lf 3020251173) (lf 3020251173)) (lf 141300197744829) (lf 51683221241936)) (node (node (lf 100615985504407) (lf 3277117) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497287824) (lf 396360752573235268) (lf 1080992018976014504)) (node (node (lf 1302559) (lf 12080021511) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 4058707078566841499718) (lf 69826572574799)) (node (node (lf 125906229469349) (lf 116559507521576) (lf 125906229469349) (lf 125906229469349)) (lf 106115557138589) (lf 5973385241) (lf 1859795))) (node (node (node (lf 1695919) (lf 3293453) (lf 1695919) (lf 1695919)) (node (lf 12684992677) (lf 126458467762266) (lf 12684992677) (lf 12684992677)) (lf 5033730115) (lf 59380406452260)) (node (node (lf 119307280507029) (lf 3162443) (lf 119307280507029) (lf 119307280507029)) (lf 270246767524872212) (lf 128106595131529) (lf 1941613)) (node (node (lf 14966579355) (lf 12080021521) (lf 14966579355) (lf 14966579355)) (lf 833265998702641304) (lf 5436448841) (lf 132507192058031)) (node (node (lf 127005875314855) (lf 125356405981236) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956091) (lf 122610245066907) (lf 876603))) (node (node (node (lf 29138736029715) (lf 3277079) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 139653681234026) (lf 16040468655) (lf 16040468655)) (lf 117111747322053) (lf 61029808136231)) (node (node (lf 1269787) (lf 3285391) (lf 1269787) (lf 1269787)) (lf 30790016876566) (lf 129206509478091) (lf 110016824881924623630434348)) (node (node (lf 106113677910173) (lf 15301640209) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844221082) (lf 51133264076821) (lf 62129856946257)) (node (node (lf 101716705222823) (lf 138550679928886) (lf 101716705222823) (lf 101716705222823)) (lf 106115691405487) (lf 6241820701) (lf 8523735135)))) (node (node (node (node (lf 79790579942186610048679940) (lf 141304359002353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 131954281152576) (lf 102816082665643) (lf 102816082665643)) (lf 9371806279240076607646) (lf 69825364418591)) (node (node (lf 30238247673875) (lf 3326247) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783085) (lf 98531217785703672605851654) (lf 128108608659625)) (node (node (lf 6241394717) (lf 13422362629) (lf 6241394717) (lf 6241394717)) (lf 35737953558569) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 55528894308389) (lf 119856968712216) (lf 55528894308389) (lf 55528894308389)) (lf 95509714830349899919622172) (lf 5973401685) (lf 141303419314385))) (node (node (node (lf 1679517) (lf 3318163) (lf 1679517) (lf 1679517)) (node (lf 7315267629) (lf 128657088397396) (lf 7315267629) (lf 7315267629)) (lf 141300197728441) (lf 50583441113120)) (node (node (lf 12215107735) (lf 3309887) (lf 12215107735) (lf 12215107735)) (lf 1482931) (lf 119310502125765) (lf 495455339819909162)) (node (node (lf 6375612447) (lf 13422362631) (lf 6375612447) (lf 6375612447)) (lf 106115288719541) (lf 16040730831) (lf 61030076833839)) (node (node (lf 30239724216359) (lf 126455112319016) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971885) (lf 729161) (lf 17114783975))) (node (node (node (lf 270353) (lf 3244303) (lf 270353) (lf 270353)) (node (lf 1433647) (lf 139652607492186) (lf 1433647) (lf 1433647)) (lf 46734143692867) (lf 130307497681093)) (node (node (lf 101715631349909) (lf 3178833) (lf 101715631349909) (lf 101715631349909)) (lf 103916265447573) (lf 8560262142083443769540) (lf 62129722712109)) (node (node (lf 8191210140627843104918) (lf 12482723857) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399003) (lf 101553901283135817486237712) (lf 131407411994831)) (node (node (lf 127005875364007) (lf 138550545711156) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956079) (lf 122060489244826) (lf 8389501021))) (node (node (node (lf 46732801122323) (lf 3244315) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 116561924391109) (lf 6912786470)) (node (node (lf 32437673615379) (lf 3162491) (lf 32437673615379) (lf 32437673615379)) (lf 105015777091735) (lf 128656686547147) (lf 132507057873101)) (node (node (lf 864779649745649808) (lf 15704342545) (lf 864779649745649808) (lf 864779649745649808)) (lf 1548349) (lf 48384216432660) (lf 62129789829200)) (node (node (lf 128104447402121) (lf 116560715481146) (lf 128104447402121) (lf 128104447402121)) (lf 106115691372703) (lf 68725718556701) (lf 69826371108926))))) (node (node (node (node (node (lf 1161964988953313284) (lf 141304358887615) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 128104984289417) (lf 128655343566906) (lf 128104984289417) (lf 128104984289417)) (lf 105015911309471) (lf 8523604059)) (node (node (lf 83417800140907063963435012) (lf 3244321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416622121) (lf 1630279) (lf 128108608413863)) (node (node (lf 120409073885339) (lf 3309947) (lf 120409073885339) (lf 120409073885339)) (lf 135801968320663) (lf 5436448837) (lf 139104127639757)) (node (node (lf 1466533) (lf 16912621692) (lf 1466533) (lf 1466533)) (lf 33539064504365) (lf 972894631594852500) (lf 132507192107241))) (node (node (node (lf 109961364504713) (lf 141304291885248) (lf 109961364504713) (lf 109961364504713)) (node (lf 12550791339) (lf 119860189937736) (lf 12550791339) (lf 12550791339)) (lf 35738221944865) (lf 139652943790238)) (node (node (lf 30238650327059) (lf 3178801) (lf 30238650327059) (lf 30238650327059)) (lf 106114751766697) (lf 1646665) (lf 132506789388457)) (node (node (lf 10805813403) (lf 15435874309) (lf 10805813403) (lf 10805813403)) (lf 3825655833) (lf 6376005711) (lf 62129856929895)) (node (node (lf 12148088997) (lf 138548666662936) (lf 12148088997) (lf 12148088997)) (lf 139101174472891) (lf 729175) (lf 8892402629997261095088))) (node (node (node (lf 647215) (lf 3227913) (lf 647215) (lf 647215)) (node (lf 11879686315) (lf 15301640278) (lf 11879686315) (lf 11879686315)) (lf 7121298999747529801888) (lf 1892579)) (node (node (lf 18143619751945) (lf 3293509) (lf 18143619751945) (lf 18143619751945)) (lf 33538930286629) (lf 119310502125705) (lf 131407411962059)) (node (node (lf 3468267126628559306774) (lf 15704342535) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 101717107875993) (lf 16040714439) (lf 110621361574202983892762670)) (node (node (lf 10847144907794660253702) (lf 100067638165556) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 9298023808194401632412) (lf 14564360392) (lf 1024107))) (node (node (node (lf 1450129) (lf 3195157) (lf 1450129) (lf 1450129)) (node (lf 3154468903) (lf 139653278580836) (lf 3154468903) (lf 3154468903)) (lf 46734412161093) (lf 130307497435301)) (node (node (lf 119309428007049) (lf 3277149) (lf 119309428007049) (lf 119309428007049)) (lf 828761849185206420) (lf 8560262142083443753096) (lf 62129722662989)) (node (node (lf 4362346527) (lf 13422960712) (lf 4362346527) (lf 4362346527)) (lf 105016045559963) (lf 941365585509941392) (lf 140203773452463)) (node (node (lf 26940786663433) (lf 116560447045686) (lf 26940786663433) (lf 26940786663433)) (lf 69823216672815) (lf 6241869901) (lf 141304224653501)))) (node (node (node (node (lf 565253) (lf 140204310257855) (lf 565253) (lf 565253)) (node (lf 8560118005452542083208) (lf 109964048269376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833775) (lf 6376054815)) (node (node (lf 117110136316053) (lf 3227941) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672361) (lf 56630151028807) (lf 9076870068535266394278)) (node (node (lf 119859250954395) (lf 1187845) (lf 119859250954395) (lf 119859250954395)) (lf 9076626847213796245654) (lf 7315497029) (lf 132507057823917)) (node (node (lf 1859751) (lf 98966247473176) (lf 1859751) (lf 1859751)) (lf 35738221977629) (lf 118761551593620) (lf 141303419363505))) (node (node (node (lf 630813) (lf 3187075) (lf 630813) (lf 630813)) (node (lf 1053944579064430763) (lf 131954818023496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 292766964886405152) (lf 6376103969)) (node (node (lf 84022336846697872777953286) (lf 3309873) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7084346957107568115856) (lf 48933703852103) (lf 1080992019110461608)) (node (node (lf 12684894365) (lf 17046683653) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 6375989319) (lf 69826572574823)) (node (node (lf 15369412773) (lf 102265856147496) (lf 15369412773) (lf 15369412773)) (lf 139100906021037) (lf 5973401625) (lf 2023651))) (node (node (node (lf 1695889) (lf 3195149) (lf 1695889) (lf 1695889)) (node (lf 11879686309) (lf 16912449622) (lf 11879686309) (lf 11879686309)) (lf 9445602264933327044768) (lf 7248584772)) (node (node (lf 3246879176145877762056) (lf 3227975) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 32989107363860) (lf 114912455598217) (lf 1071986469458493610)) (node (node (lf 14966595743) (lf 10201735192) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 5436465229) (lf 132507192090799)) (node (node (lf 15503532199) (lf 116560312827956) (lf 15503532199) (lf 15503532199)) (lf 35738356244535) (lf 6376104027) (lf 1040475))) (node (node (node (lf 1812127763) (lf 3162391) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 139653412798566) (lf 11879702699) (lf 11879702699)) (lf 97926090784102505085681668) (lf 1062975421309026468)) (node (node (lf 7969822186296669536392) (lf 3342701) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307581975) (lf 12175328513094859710530) (lf 68726792429645)) (node (node (lf 4362346521) (lf 1187926) (lf 4362346521) (lf 4362346521)) (lf 105015911276699) (lf 14698586323) (lf 9372026984762365821102)) (node (node (lf 252227970163589128) (lf 126456051843126) (lf 252227970163589128) (lf 252227970163589128)) (lf 96114251527134608588390430) (lf 51133398294557) (lf 140754468831420)))) (node (node (node (node (lf 581639) (lf 1153061708849987774) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 125357211287616) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751548574) (lf 69825364451415)) (node (node (lf 116560313385109) (lf 3211559) (lf 116560313385109) (lf 116560313385109)) (lf 91882494582086001678942224) (lf 56630687883331) (lf 9076870067985174806694)) (node (node (lf 1946378261) (lf 12214255621) (lf 1946378261) (lf 1946378261)) (lf 35737953558581) (lf 13758980293) (lf 139104127590573)) (node (node (lf 1351717) (lf 109961363914776) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 48384350666774) (lf 132507057856689))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (node (lf 4094009387) (lf 119860995244116) (lf 4094009387) (lf 4094009387)) (lf 141300197744825) (lf 51683221241888)) (node (node (lf 10604445847) (lf 3309885) (lf 10604445847) (lf 10604445847)) (lf 8855301943827363070096) (lf 396356904081195016) (lf 1925227)) (node (node (lf 2214846491) (lf 12214255623) (lf 2214846491) (lf 2214846491)) (lf 4362543145) (lf 14027448523) (lf 69826572574767)) (node (node (lf 125906229502117) (lf 11274993704) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472885) (lf 5973385289) (lf 1859763))) (node (node (node (lf 113261375897744) (lf 3326221) (lf 113261375897744) (lf 113261375897744)) (node (lf 15906218149) (lf 128657491050586) (lf 15906218149) (lf 15906218149)) (lf 5033746499) (lf 59380406452260)) (node (node (lf 119307817394327) (lf 3195211) (lf 119307817394327) (lf 119307817394327)) (lf 101716973740181) (lf 128107668971721) (lf 62129722712165)) (node (node (lf 12819095703) (lf 12080783412) (lf 12819095703) (lf 12819095703)) (lf 864792845495894168) (lf 62127843418185) (lf 140203907735759)) (node (node (lf 12282355879) (lf 126455917625396) (lf 12282355879) (lf 12282355879)) (lf 35738356211759) (lf 122610245001371) (lf 745531))) (node (node (node (lf 46730922074131) (lf 3326231) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 138554572243056) (lf 11745452199) (lf 11745452199)) (lf 125907840344261) (lf 7382818886)) (node (node (lf 17044376608787) (lf 3309935) (lf 17044376608787) (lf 17044376608787)) (lf 279253966913847318) (lf 129207314784459) (lf 110016824868412175078228012)) (node (node (lf 106113677910169) (lf 15302008932) (lf 106113677910169) (lf 106113677910169)) (lf 855787295844155546) (lf 51132995510293) (lf 62129856946225)) (node (node (lf 128104984289447) (lf 139650191573046) (lf 128104984289447) (lf 128104984289447)) (lf 106115691405471) (lf 8389369933) (lf 8523735103)))) (node (node (node (node (lf 79791760533807327459983364) (lf 141304359002305) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361732267) (lf 138551351017536) (lf 129204361732267) (lf 129204361732267)) (lf 1581121) (lf 140202699612367)) (node (node (lf 47830433718291) (lf 3162411) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849709) (lf 127007486189767) (lf 132506789404873)) (node (node (lf 4093878293) (lf 14227767301) (lf 4093878293) (lf 4093878293)) (lf 35737953558553) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 55528894341157) (lf 125354526933016) (lf 55528894341157) (lf 55528894341157)) (lf 95509714816837451367415836) (lf 48934106603593) (lf 141303419314353))) (node (node (node (lf 1679533) (lf 3326211) (lf 1679533) (lf 1679533)) (node (lf 4094009381) (lf 131955623329876) (lf 4094009381) (lf 4094009381)) (lf 106115557105825) (lf 15504023779)) (node (node (lf 1253401) (lf 3350935) (lf 1253401) (lf 1253401)) (lf 12550856883) (lf 128106595147973) (lf 131407546245323)) (node (node (lf 2080595991) (lf 14227767303) (lf 2080595991) (lf 2080595991)) (lf 101717107974313) (lf 13893198023) (lf 69826438291535)) (node (node (lf 56628003282983) (lf 128654135607336) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 5973286937) (lf 17114783927))) (node (node (node (lf 401425) (lf 3260687) (lf 401425) (lf 401425)) (node (lf 3288719403) (lf 126459138850916) (lf 3288719403) (lf 3288719403)) (lf 55530236715075) (lf 125909316706469)) (node (node (lf 119307817394325) (lf 3211601) (lf 119307817394325) (lf 119307817394325)) (lf 101716973625493) (lf 7969930299079227113608) (lf 68726792478821)) (node (node (lf 1318945) (lf 12483436602) (lf 1318945) (lf 1318945)) (lf 4228358203) (lf 114912858317001) (lf 131407411994799)) (node (node (lf 1035927981531660455) (lf 139650057355316) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 69823350956063) (lf 122060489179290) (lf 8389500989))) (node (node (node (lf 29139004497941) (lf 3277083) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 125358017413317) (lf 60480052314150)) (node (node (lf 10404224882845128286226) (lf 3187075) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 135802102669479) (lf 128657491869899) (lf 132507057873069)) (node (node (lf 864779649745617040) (lf 15704662122) (lf 864779649745617040) (lf 864779649745617040)) (lf 35738222026805) (lf 414379549934518292) (lf 62129789829168)) (node (node (lf 97318121808009) (lf 12482953274) (lf 97318121808009) (lf 97318121808009)) (lf 140200686117047) (lf 105181121517887267174711324) (lf 141304358953199))))) (node (node (node (node (node (lf 73733) (lf 141304358756543) (lf 73733) (lf 73733)) (node (lf 6789194545579406164104) (lf 131953878499386) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866551) (lf 6376087583)) (node (node (lf 83418980732527781374738436) (lf 3277089) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695688745) (lf 47833655337027) (lf 135805726941383)) (node (node (lf 120409073901723) (lf 3342715) (lf 120409073901723) (lf 120409073901723)) (lf 7010591510958326464662) (lf 6241787981) (lf 139104127639725)) (node (node (lf 1859749) (lf 17046683665) (lf 1859749) (lf 1859749)) (lf 33539064504349) (lf 118761551708308) (lf 132507192107217))) (node (node (node (lf 109962438246537) (lf 141304291786944) (lf 109962438246537) (lf 109962438246537)) (node (lf 15772016811) (lf 125357748158536) (lf 15772016811) (lf 15772016811)) (lf 292768064666533936) (lf 1144036915530023070)) (node (node (lf 47830836371475) (lf 3211569) (lf 47830836371475) (lf 47830836371475)) (lf 132503030833321) (lf 44535120453701) (lf 128108474212521)) (node (node (lf 10537361557) (lf 15704342533) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 7449747535) (lf 69826572574827)) (node (node (lf 15369314469) (lf 139648178307096) (lf 15369314469) (lf 15369314469)) (lf 103916399665325) (lf 5973401625) (lf 9445818464107209818288))) (node (node (node (lf 9961593105864873607174) (lf 3293449) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11611234469) (lf 15435874390) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545776) (lf 1925347)) (node (node (lf 3246879176145877778452) (lf 3342661) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 31339638464533) (lf 128106595147913) (lf 131407411765419)) (node (node (lf 10805829787) (lf 16107044871) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 16040845519) (lf 132507192090855)) (node (node (lf 10847144912193109417990) (lf 102266661453876) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 9298010295745849426076) (lf 14564360344) (lf 1024091))) (node (node (node (lf 1712273) (lf 3227925) (lf 1712273) (lf 1712273)) (node (lf 4228243495) (lf 128658296356966) (lf 4228243495) (lf 4228243495)) (lf 55530505183301) (lf 1062977070778040516)) (node (node (lf 6789122479188201341064) (lf 3342685) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846776247694688404) (lf 1663051) (lf 62129722662957)) (node (node (lf 35736342732825) (lf 14227767313) (lf 35736342732825) (lf 35736342732825)) (lf 103916399648939) (lf 1080978823360118928) (lf 9372026984762366017742)) (node (node (lf 26940786647049) (lf 12214517814) (lf 26940786647049) (lf 26940786647049)) (lf 69823216672799) (lf 8389369947) (lf 17181941996)))) (node (node (node (node (lf 73735) (lf 140203773386943) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 116561118134336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833759) (lf 8523604047)) (node (node (lf 117110136348821) (lf 3309861) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446957) (lf 56630687899719) (lf 8781695141208057757862)) (node (node (lf 119859250970779) (lf 10200743941) (lf 119859250970779) (lf 119859250970779)) (lf 9076653869361651826838) (lf 7315628109) (lf 139104396091597)) (node (node (lf 1466539) (lf 100065759117336) (lf 1466539) (lf 1466539)) (lf 68723839311925) (lf 52232641372183) (lf 132507191877809))) (node (node (node (lf 630829) (lf 3195139) (lf 630829) (lf 630829)) (node (lf 1417261) (lf 138551887888456) (lf 1417261) (lf 1417261)) (lf 106115691421881) (lf 6376005665)) (node (node (lf 84023517438318590189256710) (lf 3326257) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855234388183685070992) (lf 44535120453641) (lf 1049465172316979368)) (node (node (lf 12684861589) (lf 1187847) (lf 12684861589) (lf 12684861589)) (lf 3825639465) (lf 7449731143) (lf 62129856897103)) (node (node (lf 99517413531813) (lf 105564391079976) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021021) (lf 5973385289) (lf 2023635))) (node (node (node (lf 1433759) (lf 3244301) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 17046683734) (lf 12685025453) (lf 12685025453)) (lf 9445602263833815416992) (lf 7248584740)) (node (node (lf 84122774184073) (lf 3293511) (lf 84122774184073) (lf 84122774184073)) (lf 30789882642452) (lf 128107668906181) (lf 1062978719843958954)) (node (node (lf 10671579287) (lf 11274616849) (lf 10671579287) (lf 10671579287)) (lf 864792845495992488) (lf 5436465225) (lf 140203907735783)) (node (node (lf 100617059377319) (lf 12080300084) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244527) (lf 423388948615217178) (lf 1040443))) (node (node (node (lf 14295127719955) (lf 3211543) (lf 14295127719955) (lf 14295127719955)) (node (lf 11879702695) (lf 131957099724906) (lf 11879702695) (lf 11879702695)) (lf 97926681079912863791333380) (lf 1062977070777794724)) (node (node (lf 7969822190145161576584) (lf 3162479) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34088619008038) (lf 12175328519692063703115) (lf 68726792429613)) (node (node (lf 87045020344130017658339344) (lf 14630469649) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911211163) (lf 14631469267) (lf 9372026984762097385646)) (node (node (lf 252227970163572744) (lf 128655075131446) (lf 252227970163572744) (lf 252227970163572744)) (lf 96114251522628260181950494) (lf 6241820749) (lf 16980476092)))) (node (node (node (node (lf 1122313) (lf 1153061708313116862) (lf 1122313) (lf 1122313)) (node (lf 1342104577880981547) (lf 126456722931776) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9371810785588751483038) (lf 52232909938719)) (node (node (lf 116560313417877) (lf 3227943) (lf 116560313417877) (lf 116560313417877)) (lf 91882494649641645491191824) (lf 56630687948871) (lf 132506789404901)) (node (node (lf 2214830101) (lf 12482723845) (lf 2214830101) (lf 2214830101)) (lf 31339772813337) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 29140078370853) (lf 116558433779736) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 423386749323493398) (lf 141303419347153))) (node (node (node (lf 1679505) (lf 3260675) (lf 1679505) (lf 1679505)) (node (lf 3288703013) (lf 125358553464916) (lf 3288703013) (lf 3288703013)) (lf 141300197744817) (lf 51683221176352)) (node (node (lf 12215058583) (lf 3211583) (lf 12215058583) (lf 12215058583)) (lf 12282405043) (lf 396360752573235208) (lf 7449976939)) (node (node (lf 2214846487) (lf 12482723847) (lf 2214846487) (lf 2214846487)) (lf 4362543129) (lf 14027448519) (lf 69826438324327)) (node (node (lf 1026919682631073957) (lf 119858042454056) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139101174472877) (lf 48933972287513) (lf 1728691))) (node (node (node (lf 1187857) (lf 3162383) (lf 1187857) (lf 1187857)) (node (lf 15906349229) (lf 131956025983066) (lf 15906349229) (lf 15906349229)) (lf 40686628405315) (lf 130307766132963)) (node (node (lf 101715094462601) (lf 3293515) (lf 101715094462601) (lf 101715094462601)) (lf 103915996995733) (lf 128107132035209) (lf 68727060930667)) (node (node (lf 14966579351) (lf 12214255633) (lf 14966579351) (lf 14966579351)) (lf 864792845361676440) (lf 7583965261) (lf 140203907735727)) (node (node (lf 15503581351) (lf 128654940913716) (lf 15503581351) (lf 15503581351)) (lf 35738356211743) (lf 120410684874907) (lf 13946306041454304903226))) (node (node (node (lf 29139004465171) (lf 3162395) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226795) (lf 139654083887216) (lf 12819226795) (lf 12819226795)) (lf 125908377215173) (lf 7382818854)) (node (node (lf 32437673631771) (lf 3342703) (lf 32437673631771) (lf 32437673631771)) (lf 34088551759894) (lf 129207314800843) (lf 132507057873125)) (node (node (lf 106113677893785) (lf 15435874321) (lf 106113677893785) (lf 106113677893785)) (lf 846779546229620890) (lf 50583441154116) (lf 62129856716849)) (node (node (lf 101716168335497) (lf 105565599039546) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117051) (lf 8389369885) (lf 8523604031)))) (node (node (node (node (lf 79791760605864921497911300) (lf 141304358904001) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550774955) (lf 139650862661696) (lf 12550774955) (lf 12550774955)) (lf 35738356260913) (lf 140202699612319)) (node (node (lf 30238650343447) (lf 3195179) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 13826064583) (lf 132506789404841)) (node (node (lf 6241361941) (lf 704517) (lf 6241361941) (lf 6241361941)) (lf 4362543159) (lf 1062963875027697860) (lf 9298226494919463764140)) (node (node (lf 10773132750418941878276) (lf 126454038577176) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 106115557187765) (lf 5973401685) (lf 132506789224625))) (node (node (node (lf 112161730035856) (lf 3350935) (lf 112161730035856) (lf 112161730035856)) (node (lf 7315234853) (lf 138552693194836) (lf 7315234853) (lf 7315234853)) (lf 141300197728433) (lf 15772459235)) (node (node (lf 18143619768341) (lf 3178821) (lf 18143619768341) (lf 18143619768341)) (lf 1499315) (lf 128107132035271) (lf 131407546245291)) (node (node (lf 4228112407) (lf 704519) (lf 4228112407) (lf 4228112407)) (lf 101717107974297) (lf 14966972619) (lf 69826438291503)) (node (node (lf 56628540153895) (lf 131952670539816) (lf 56628540153895) (lf 56628540153895)) (lf 7084401006900703232156) (lf 729113) (lf 16577781943))) (node (node (node (lf 663569) (lf 3293455) (lf 663569) (lf 663569)) (node (lf 3288719399) (lf 128658162139236) (lf 3288719399) (lf 3288719399)) (lf 46734412128323) (lf 130307766132933)) (node (node (lf 101715094446217) (lf 3260753) (lf 101715094446217) (lf 101715094446217)) (lf 103915996881045) (lf 8560226109437932765320) (lf 59930565189709)) (node (node (lf 2214846493) (lf 12885426193) (lf 2214846493) (lf 2214846493)) (lf 4228341787) (lf 132505178595533) (lf 140203773485263)) (node (node (lf 1384489) (lf 102266795671606) (lf 1384489) (lf 1384489)) (lf 34638576148527) (lf 120410617757850) (lf 8389369917))) (node (node (node (lf 46731190542357) (lf 3326235) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 125358554284229) (lf 135805726957799)) (node (node (lf 10404368998033204142098) (lf 3195259) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642841255) (lf 1679437) (lf 139104127639781)) (node (node (lf 864779649611399312) (lf 16107044881) (lf 864779649611399312) (lf 864779649611399312)) (lf 35738222026797) (lf 119311307530389) (lf 508967238280806448)) (node (node (lf 128104984289445) (lf 119859250413626) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117039) (lf 1826911) (lf 141304358953183))))) (node (node (node (node (node (lf 172037) (lf 140204310388959) (lf 172037) (lf 172037)) (node (lf 8560118009301034123428) (lf 138550948364346) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866543) (lf 6376054863)) (node (node (lf 99516339658901) (lf 3178789) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 56629748359235) (lf 135805189808295)) (node (node (lf 102265185861787) (lf 57349) (lf 102265185861787) (lf 102265185861787)) (lf 9076653869361651925158) (lf 7315529805) (lf 139104396091621)) (node (node (lf 1400999) (lf 17046839422) (lf 1400999) (lf 1400999)) (lf 68723570860085) (lf 972894631594852500) (lf 141303419363561))) (node (node (node (lf 368645) (lf 141304157569216) (lf 368645) (lf 368645)) (node (lf 129205167055019) (lf 126457259802696) (lf 129205167055019) (lf 129205167055019)) (lf 292768064666533920) (lf 139652943691934)) (node (node (lf 47832446984211) (lf 3244337) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607917) (lf 48933166964805) (lf 132506789159081)) (node (node (lf 12684861595) (lf 16107044869) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 5302214727) (lf 62129856929871)) (node (node (lf 12148121765) (lf 98967321215016) (lf 12148121765) (lf 12148121765)) (lf 103916399665309) (lf 5973401673) (lf 9445818464106941382832))) (node (node (node (lf 1302673) (lf 3326217) (lf 1302673) (lf 1302673)) (node (lf 12684992683) (lf 15704342614) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595545760) (lf 1876069)) (node (node (lf 3246879172297385738248) (lf 3162439) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 33538661720085) (lf 119311039013061) (lf 1071986469458690250)) (node (node (lf 10805829783) (lf 16912449543) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 8781650092566125297862) (lf 140203907735787)) (node (node (lf 11745435815) (lf 105565196386356) (lf 11745435815) (lf 11745435815)) (lf 9298023808193998979228) (lf 14564262040) (lf 1024059))) (node (node (node (lf 1543675923) (lf 3277077) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 131956831289446) (lf 7449468967) (lf 7449468967)) (lf 55531042054213) (lf 1062977070778040484)) (node (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 58829040083011) (lf 68727060930637)) (node (node (lf 2214830105) (lf 14228267092) (lf 2214830105) (lf 2214830105)) (lf 103916399648923) (lf 1080978823360086160) (lf 9372026984762366017710)) (node (node (lf 252227970163589156) (lf 119858981978166) (lf 252227970163589156) (lf 252227970163589156)) (lf 96111964126363120197550110) (lf 6241869853) (lf 140754468831420)))) (node (node (node (node (lf 188423) (lf 1153061708850118878) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 12885606464) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7084410014100092207262) (lf 8523603999)) (node (node (lf 98966516727957) (lf 3326245) (lf 98966516727957) (lf 98966516727957)) (lf 62126769446953) (lf 47834057990211) (lf 9076843046387410583718)) (node (node (lf 1286173) (lf 11274616837) (lf 1286173) (lf 1286173)) (lf 9076653868811560468630) (lf 3984911095072614334532) (lf 139104396091565)) (node (node (lf 1859755) (lf 102264782405656) (lf 1859755) (lf 1859755)) (lf 68723839311917) (lf 51682952798278) (lf 141303419347177))) (node (node (node (lf 9887797121271134814212) (lf 3219847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288703019) (lf 139651399532616) (lf 3288703019) (lf 3288703019)) (lf 106115691421873) (lf 6241787937)) (node (node (lf 84023517546408279781031942) (lf 3195197) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8855301943827497320592) (lf 44535120437257) (lf 1080992019110232232)) (node (node (lf 846764701413228692) (lf 11274616839) (lf 846764701413228692) (lf 846764701413228692)) (lf 3825639449) (lf 7449862223) (lf 62129856897071)) (node (node (lf 125905692598437) (lf 109962437656616) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138605) (lf 729173) (lf 2023603))) (node (node (node (lf 1695903) (lf 3260685) (lf 1695903) (lf 1695903)) (node (lf 15906250925) (lf 125358956118106) (lf 15906250925) (lf 15906250925)) (lf 4765294659) (lf 6778552356)) (node (node (lf 101715094462613) (lf 3342663) (lf 101715094462613) (lf 101715094462613)) (lf 32988905898004) (lf 119310502109321) (lf 1071985919098699946)) (node (node (lf 12819095707) (lf 11275477032) (lf 12819095707) (lf 12819095707)) (lf 864792845495992472) (lf 7583965263) (lf 132507192058063)) (node (node (lf 127005338443943) (lf 119858847760436) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244511) (lf 122610245066955) (lf 876635))) (node (node (node (lf 1220629) (lf 3227927) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 138554169589866) (lf 12819243183) (lf 12819243183)) (lf 97926681115943859833552900) (lf 1892455)) (node (node (lf 7969822190145161560200) (lf 3211631) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34088619008022) (lf 120410416455883) (lf 110016382146554406048989228)) (node (node (lf 88521357631641) (lf 14630920282) (lf 88521357631641) (lf 88521357631641)) (lf 855787295844221098) (lf 1744981) (lf 1974385)) (node (node (lf 128104447402149) (lf 131953610063926) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405495) (lf 8389369941) (lf 2089087)))) (node (node (node (node (lf 40134926082057) (lf 1148553160883421374) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342130966160048171) (lf 128655746220096) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 9371810785588483047582) (lf 69825364418639)) (node (node (lf 1237015) (lf 3309863) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 98530627489893313900199942) (lf 128108608659657)) (node (node (lf 4093911069) (lf 12885426181) (lf 4093911069) (lf 4093911069)) (lf 3825655861) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 55528357437477) (lf 10201251864) (lf 55528357437477) (lf 55528357437477)) (lf 95507501207548606221221916) (lf 1777753) (lf 141303419347121))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (node (lf 4094042157) (lf 126458065109076) (lf 4094042157) (lf 4094042157)) (lf 141300197744801) (lf 51682952740896)) (node (node (lf 100066162573463) (lf 3277119) (lf 100066162573463) (lf 100066162573463)) (lf 12550840499) (lf 396360752573218824) (lf 7449960523)) (node (node (lf 4228128799) (lf 12885426183) (lf 4228128799) (lf 4228128799)) (lf 3825541145) (lf 14966989007) (lf 61030076833871)) (node (node (lf 1368103) (lf 125355600674856) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 5973385241) (lf 135255098540210))) (node (node (node (lf 139273) (lf 3211535) (lf 139273) (lf 139273)) (node (lf 8707709976289488486564) (lf 138553095848026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1613893) (lf 128108474425541)) (node (node (lf 119309428007063) (lf 3342667) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447589) (lf 128107668906121) (lf 62129722712141)) (node (node (lf 14966841503) (lf 12215001142) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 7583965257) (lf 140203773485287)) (node (node (lf 15503646887) (lf 131953475846196) (lf 15503646887) (lf 15503646887)) (lf 69823350956087) (lf 122060489244874) (lf 2072701))) (node (node (node (lf 46731190509587) (lf 3195163) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452267) (lf 139654889193596) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 60480052314150)) (node (node (lf 32437539397651) (lf 3252619) (lf 32437539397651) (lf 32437539397651)) (lf 105015777091751) (lf 119860593524939) (lf 139104396091627)) (node (node (lf 725166411895472272) (lf 15436226662) (lf 725166411895472272) (lf 725166411895472272)) (lf 855786745484361882) (lf 50583441154068) (lf 62129722499121)) (node (node (lf 128105521160359) (lf 109963645616186) (lf 128105521160359) (lf 128105521160359)) (lf 106115691372719) (lf 68725718556749) (lf 69826438225983)))) (node (node (node (node (lf 110512261243017) (lf 141304224686273) (lf 110512261243017) (lf 110512261243017)) (node (lf 15772000427) (lf 116561655005256) (lf 15772000427) (lf 15772000427)) (lf 35738356260897) (lf 139652943790286)) (node (node (lf 47830836387863) (lf 3244331) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849705) (lf 15436677319) (lf 128108608430249)) (node (node (lf 6241624093) (lf 14630469637) (lf 6241624093) (lf 6241624093)) (lf 31339772715033) (lf 1695823) (lf 9298240007367613317292)) (node (node (lf 10773348923201055662084) (lf 128653061865496) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 106115557187757) (lf 48934106603545) (lf 9445818464107210014928))) (node (node (node (lf 385055) (lf 3178761) (lf 385055) (lf 385055)) (node (lf 7315365933) (lf 139652204838996) (lf 7315365933) (lf 7315365933)) (lf 141300197728417) (lf 1876195)) (node (node (lf 13745439023113) (lf 3195205) (lf 13745439023113) (lf 13745439023113)) (lf 1532083) (lf 114912455614601) (lf 130307900334283)) (node (node (lf 6375596055) (lf 15301640199) (lf 6375596055) (lf 6375596055)) (lf 106115288719529) (lf 16040714443) (lf 110620845065368920025317422)) (node (node (lf 56628540203047) (lf 138549740404776) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401697964) (lf 5973286937) (lf 139654554501302))) (node (node (node (lf 1187977) (lf 3326223) (lf 1187977) (lf 1187977)) (node (lf 4228259887) (lf 131956697071716) (lf 4228259887) (lf 4228259887)) (lf 55530505150531) (lf 130307766132901)) (node (node (lf 119307280490633) (lf 3342673) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163571364) (lf 8560262138234951729288) (lf 59930565189677)) (node (node (lf 35736342749209) (lf 12886089792) (lf 35736342749209) (lf 35736342749209)) (lf 279256166205571098) (lf 132505178595529) (lf 140203773485231)) (node (node (lf 26940786663461) (lf 105565330604086) (lf 26940786663461) (lf 26940786663461)) (lf 34638576148511) (lf 999919527894007962) (lf 68726792364093))) (node (node (node (lf 46732801155093) (lf 3178785) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 125358554316997) (lf 131407277777063)) (node (node (lf 10404369013426501156891) (lf 3219847) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015642742935) (lf 5436448843) (lf 130307900350669)) (node (node (lf 1368229) (lf 16107315312) (lf 1368229) (lf 1368229)) (lf 35738222026781) (lf 119311307415701) (lf 62129789599792)) (node (node (lf 128105521160357) (lf 125356808634426) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117023) (lf 6376087639) (lf 141304358953151))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d4c1888b7b121a025c48e8bfb0b82246454b891106520c5c5f589171226248c5c981d11696245254bcb7b121a2fec2e08919123a2fdc04b8a9712262d345f58b6c952f2d4c18e891706222dec4868a9717f6170448c8bf71772249c40e8bc312552fee48e8bf716a60c4404b8bfb12220ca418b891712262e4c48a8bfd123230065f5892303a22d2e18683fb16952ff65a98bfb17fa24425ffc2bd06112fee1888b7b121a022c5fd4bfd862e244c194891706222dec4868097003e03b415e843706112d7e045858496b7243c190832d0666244c4888917056a2d7c045843105c12d4e004800716b62d4a5fcc6d10cc92f7607680eb025202525adcb7b121a002c0038b5b0b2e15e448d85c1123a24645df8bb917d624ac5fc892696b72dec48680971216002c0038bf70af2246c0458bbf12562d6c075858b17ba00945fdca970b092f7623a8b4896b7002c003857912362dec486833d06922f74489890f124e2d6c5fcc819124624a43e287c70f86247c48a89250ad60adc56f4bf78b4624725eecb7b121a0d1c1a4891717ba243a5fac009000a0cf41a383491226245c48781ed03d20a3c0de89270d2a248a5f9c1b70d252fc62ce8b6497df17fc3194bed836e0bb25f5c00b000a2cd25f4c00b00122f8c5f3c64f12412f960db868a97c718ec23a8be1835619a25eec009000a2f725efc6410d111df6368877c97bb0a3c0f64bd182b603b25bdc09712162474050891317a20cbc19a8911122e2e644958b7b0f9a1f043e587c9122a24a448f89250752040c5edcaa90fd92f4648e80a1122616f404b8bbf12561eec003800517a22eec48b4bbf8012001c5df4bd98ca224825ebc04507ce2f5642d88f1116d2f4e0d886a30ccd2f461fd8b5f16b922be47f88ae979f2d9448d4bcd8fd20de41684bcb8ad61eda5e4c63d0f6d2f1e37e8bc587461fb25e1c7cd0f92245449282b7178319143db4bbf968e1f343e087c91242245449489250dfa0b345d28910977b06c4351863d0dea199a5bac34516e92eee0b580ca9773002c0028ba89757002c0038baa976f0adc1ce82de96b706f45ad4bb5868a0aa4221485f8c761a2a41ec045107a217a5d9c7f9176310a43ba8636975f155c31b4bad8f661b225d5c5ef0af52ea62ab84b6974f17f431b4ba587521fb25d1c3a30fd12e86384803c973f0c8c0654b9d8c1a1fe25cdc4750cc92e163868b8497331eec1fd8b5e972f1cac3394b95891a19e25c9c3ef16e12e460e8868a971f0aec2028370971b1d844074b8b84f2014a5c4c4830ce52e1e1d98b6a970b1c3c01e4b8388ea19a25c0c4710b0121d647d887496ff0adc1b8487791fe21da5bdcb7b07f60fbc4958b7d8f9a24525bdc90b16fa24a43e287c70f82247c48a892b05760ddc3dd8b7b10260c3c1398ae096fb242c5bc89150f9a1f443e9892b124a247c3dd881b1022204c3af8ae096f30aec5bc4b7b85761eec184843906e12de61d1837096ef0ecc3f44b758552112a5b9c3a906e12dc615d830896df0b743354b6d83a2248a5b5c81b0fd12da6389803c96cf1d344084b658016001c2bc4b6387ea2a925b0c2b50f6d2d7e15a833906112d765a7891096b7002400281e896b31c843454b578ad617625aac009000e0b425a9c2cd12212d461da803c969f002400382cc969b0ad419d830a96971f344954b4992422d1e00580090c9d2d162458672968723dc44a4b4190361f9259fc47509c52cf637e87e6967712542c7852f0ce52ce6241858e966f2164465c8f711952cd624684b29667184424a858e96630ce45964b2f8e9a1e9a595c00b000a2caa596c3b308992cae2598521096d2ca61c382c8964f119c3274b258dce1ba40174b2384b60852590c8d111f622f258fc6690cce146c385803c963b19a4333851b08f12c562a18b1496371d8c2a18052963308a43674b178e8a1b3a58ac27d00a52c4e0818105043a088c01e84ef00a52c4628a824900792c3e0db8190961b088c1bb4b0b8a2a1772584c5150fc92c1e3da83670bb12c1636986b8960708741b74b018c7e1eda57fc7531032203a57ec6d30c952bee05480a715452be63698af78e461de257ac06f0aed2bce0c982c895e3064c3354aef80de0b32576c37102ae1762575c3f306e12ba6230864a95cf02841774ae5837a0bb2571c3710f5e2042570c61d0c36014a56fc7b90c821eda56ec8110f561b1a56dc82d00052b6603c857695af06fc54f4ab78006066c55b4ad5875a2aa2569c2bf06e92b4636486cf04aa145401e4acf85da2b2c3264acd84f20642565c1b703260642564c6450d992b1e3af875d00a52b1642b8ac3805e2b06417884a957f1c8c33a4abd9052000a55dc0811573000c55bc02f10522ad647d884895632ac442a4ab3880e088c5574ab191f62362557c2bf06dd2ab628a84f8955712343394aa98e0a1c0c01e4aa789ea186c2eb4aa5856e0e741b84aa3837e2a860018045105a23fc42b4a9f90ae011254ec34301d92a6e0e5868e953307443474a978f6a022c54ac1a305c52a4e04585869523022c1714a8995122a02547c32913bd2a265418a8903622a364ef8a8b866626a2544ca8306420c740d889ac950f165c53d858108ea2a162d185b914412a0e18882df150329fc4ef8329138529fe18b831d138d29f62d18a4294f716bc2d18a3094f3049408380470079) (ReplayFast.packedGroup 6 0x2bf462a897e90571a74414c64b0da625fa0a1c67712ee064c4bd86470b2e24b4485806300be015401a803318ae25fc38c814312ae074410482050d3e0c4419f833b0686258c4af89531296119422d819b12d62b6c630802f109220ac414800300e2164c25480c698c3059403d80c495b724b448580550136000c414882b109200bc03d889587160b2a42bc08f0b1120ce0018893105b23fc416482f82d610aa0a1c64912ee07740c9892d1216018c02f805512d6215c0db8209040a1a7c4b185c708ca116c2ab834b0f021de44af823504c21c9c0e1889111262254415882f106621244168859005e000c02280f382d2029c079860b07aa050a42bc96b0326018c030805f18c2025c050894b10ae0c4418b820f01ca254c34f808b0b85215e4b581930c92165c63080a11296029c0548097125a242c02a82ed0792318c1a4834b12a6257c0cd83d707a6261c3dc8c6518d2108463587790aae153c4b180450b82215c4b3882f08c22b6a635c7210eea2e9c40b4c698ef61e0421587270a06319e0b48ac5958a0112632c379071a1fb44c14c638792018c030805f041e039434f806f12c6170c2ab808b0f02254c1658379083a110c4af4c6192d6165c2c885fd0c12261c630831105e131863dc806300be0814107867f102e0f2417a4c5f86460bc262ec4830b25316e11a8780956b00bc55a889098af19dc4bb869d18ad3166050859298af25ec3238c55984a314e0328063006a00cc3a68b2f0e3a1e8a61fc23b046a10aa41cc0a105e119de4bd867712fe1b4c39181dd0326165c496890b00c6017c02a864b0cea19cc3bc877b036e113c28184a50a4208d41028c530622254c0ce83490676221c444888d1296255c415882f107230fc41488411186000c00e846b00e6031a629c1dd125a242c031805f00aa19d433987790ef606dc2278503094a1484102831118a620bc416884b117e000c017846b00ee0b2c08f857698a70974496805510ae224c45288c9008a0704148849718a30f54626c0a905dd19de4bd86770f923132627c16307aa10a2626c9871032308233bc97b0cee1b4436d87e51305312e031806106520c5c607895e988701ec1654a9180fe15e233bc1930c8e018c02f864b08ae19dc4b1846712ce310c1888205036e19d4188897b00ca018c030803500661c8439a87a5130e1c745488957063a0c5c4af8b2d12a52a4618887bb10220fec17e895f06520cd44a98a91129531160b58636988725ec0c984570cee258c22d8c43188a310433c4c4786f6109a622c735130e1cdc3908597188a255c62386710e6a261c39b8721125a242c02a88150bfa25ac57d8594988f0f246234c4987521fa2623c957125a242c02a82ef15f625aa622c7bb102210146144c438ce63106246896a987f24b4485805501320274551467780ca018c02f86a70f4e082426e8721036e120c33b4c3d8e4230ee0db867498730ca41bd82c8986f064c368864c986b1f244bd4b2f80ca018c40c8b2e98671b4c6024c318c12163a617c5e10ae930b634f86889857304c3254c298fa2256a613c849005d30963e48986984725ec610c7c31305307e104894e983b018c0308311062e306e22183ef12ad30661fa8448982f08340e88956982b1a7c19b894e9827115c26e4abd90562af2608c48d0b1d303e6048956981b01fc2bb4c0b8f8625ea604c3fb0895301e03f82ca980b119c32548d191f623421e0c51308fd0efe1e08037077d2df640f8b7c980707441064b51876e2d42600c5190a2e19925fbc75117eb07543454beb867e0c1a5f4c7110fc92f6658484f6979f00cc01a80650e3a1ea25a9c7e50e221c4c5a94bbf8c7619a25bec7e50e1e1c345a9c03d16570edc3f44a978656005c06549098ea6157c3d3490787f6204a013c097152e245c5a9890f004e0cb4488832112262e64495831117262df214ac3b305c1071624d8688804f2d7448e8bf716a6243c5df8919152e009c4848009000a241c0f481ed17d62cac5dc825d052a228c41588551122011405481c4977f2dec4868a97122e24741a38be8952f2d4c4878333000a00240f481b7012e30044888a97177e244c15a830a977f2dec486890b16a62f3c0128097121e246448e85a706662fc448d8c011222022c54b80e502b6002400281ed051e249c00584b309062fac49181e9036e0bac5df84270d260de43d982e0952f2a5c5a9890f179e246448e85a7180224440048333000a07b41478927001612cc24184b70a922fac491828103d206dc5bd890d177e1a443d28bf517b12f3e5e7891116a6243c600c333169d2f3e5e7891d17d32dec4868b4717e2248448d84750b82022c2c387b503560b8a5f3c69b0d152f3e5a9890f06662dec4868009000a0cf4489891d17e2246c0f481ed037a0a3c49189270d362fa25dfc74d177e24aa5a9c09717ce0c445e789110652245c18b8913172624545a98919123a169c6004be796ba2f3e5bd890d069224745f8891b0116002c0048be7178706c415c82e296a7025c5e18911179e300c18b8913057a2d4a601cbc316b92ff64898bfb862e2d3a5e7c009000e0c441664bc396f624345e185970b822f3a5ecc6d117b12f0e48e8b7b121a0d2400f809701d6022c5b6cbf112352d6e0e3820a96a707241854a97952e246c5a5cbf716c92a5e5a9831116f6243404b8b5b17ee)) (q (ReplayFast.packedGroup 6 0x259c3e287c70f8628cc4fc8a391bee04145634df78bb21ed46fac22906ed37ce37087790ef619342a782351be30a4402288551145231e47d88c69bdf1cac33a4ded83a20c1a6f5c1d7061d37a601c80370e31104e2eb8255024e2c2401e44118c76126c347430d882601342084305861a1ebc1824b918f7a2e426f3c48d0b2937960508594993f190c3de8c9e9bc702842d485929bc305ac0624ddf893a14d42a187a29bbb100c58a4ddb8c0e18dc6ecc5210b1d375e21c8431060d375601c803b0779374e2ab87230daa1de26e8c5990ae9373e17182df025a02426e6c3f901620c226e5c5190ac537261e582ec9b8f06943334dc5880a367a6e1c755080e20426e0c29f0eaa1e9a6dfc5ad196d36f612683bc9b7713e42ed485591f621526dcc12d170936de3ab8d309b6b205c4078db387ea209a476c8fb11d936c60ca8daf87120b226d6c0450156216c47888709b57206c1888cdd1812255a6d4c4a109b5369e202830e9b4b115c69f858e9b471b446d0c28f0f0134fe032805f0906123469f4d9f85760c3a6cec757101d366e14784289a6f0f2469b4d999a7a256a596c06300c20c4418e831712be254c40f8b2c9b2f0c5c1774d95831a1b22609cc130ae9364e3228cf09b230c741774d418f9235026a2c3e11a8a0f2c4c3881b12bd363e3ba84289b1b119c2584d8b92b636263e8897a9b0f1c843bc4d858696110a6c1c1a3176d36063218cec9aff06141724d7d8e4625ea6bdc1990599352e40c874d1a9535e6032805f009635de25084e099cb16846724d7581ce252a6b9c06500c61b4436d87a30e8a25ea6b8c1cb0d1535be00b81e899ef0d1467b4d6d802e12ca6b5c5ff0b46163a59fc06500be2cfa6b4cb3909b5359e2d08d65891a358e2ab84b09ac317fc6884d5f95de161a6aec63b03621a643344d5b835619aa6acc97f1a7734ec4bd4d578d3219926aac2ef15f60bb266ec311189633744a9485990b201126a9c0a11aa312342c94ca38e421d346514d4f8d2a1992598c33506460cbc4af89571662254a6a6c06f012e03926a5c7b9101d35263838c96982f0cdc60b894e9a8f206c4834d4580c601841e483cb0896257a6a1c5ff0b213506322897a981719146054d3f89b6258a69ec22906dd34ee0a18cb09a73115c2ba4d37812e0bba69ac6e10c9534ce4bd8d3184521b22697c1930c9934b636886669a5717f465e4d2984521b32693c7c712b534960de82f09a4725ec3a387a49a431d1c6054d1f8eda1b1a68ec3790885346e3e089869a330e044ad4c0980c6018440d8c089a2f1c8c3394d1587920bb2689c645163134462ab85b90c61343668684289a0301bc6804d0f8792342e685877a9a1b0f24685c7211021342615c87b69a0f0ae45804d058b7a3342681c34d01160d4a680c4570b0d33fe0cc864c99fb115c26d4cfb8332193a67cc6450d8d33de0d8820e99eb1f344ad4cf38c7a33c615e87b699df1b443254b37966e0112676c2bf0f6d33ae03f82cc99d306f433a4ce78b5a33962ab863099c706641644ce18b6e303266fc6410d8d3376031806106220c74596895e9663018c0308b3099b71f044c14cd9856a18ec3db4cd781da252a66ac95b19a71f1c4c14c0f80c601841888323181d33460b58632999f0a3c0f54ccd8906136a665c37b12b533262cf8c0c998f011c0188108998b025c661c59d0b21330604b8590997f00c404a4cbd8142164265dc06500c61d1c37b87a499730a3c3bd4cb788ce15d265ac1850f6d32ce24184dc99631b4c3264cab92f6050c3e18cab130532be0bf820c995b115c2bc4cab8c9a1b44369897f192a3092654c2d1194f0de43f64ca582c218da651caab12ed305e031805f06220c8c60b4ca183ae1a4a64fc1d70d1d32762f08576993705ac5d74c99986a261a64bc8190fcd325640c87e49927050c3264c918e6a19ca647c5ef0aed32362338ba89917155c3bc4c818aae1e0263dc06300be07441024adb8e6a19d2415c7210ce9050e4bd8143129e2b6c41548378cea25da415c143129e20ac0cc8953032625ec41b894b011631ea41bc143129e06644a9819312f631ec2cb896b0286253c64083110332254c0378c8b0142255c19c895f106e2eea62ac4650c95308622d8485096520de0a1894f0332254c640896b12f6165c188806f191602844ab833912be065c32381e5018231542148c21079225ec48580550fae32343198637023e1414017884f106e22c43e8839a991b00d401985fd0c12261c3dd88130fda206438c4c8b8622165c06380c503c205ac4af833905e2255a640c82b12d6050c4a7819912a6064c2cb8c8512960cdc64082df05ce0ad4037895701420bc4644c1e1018d321e0508c6e990b018402f804701160b8c07282b5017120ae0a1894f0332254c415897a990702441724c8192f6050c4a78adb8332254c3e18adb130520ae4b3882b0326165c2e28c830aee01bc1718c811841320e41585ef1306320456d82de9903038456d82e498ff17c42bb4c7d88c215d263dc82b05c931e622b858898ef1b443f64c75837a19e2639cc0512cd31c6037857898df0f2c1774c6d8dba31a6234864a98c7258c62bc4670af1315619b816b085607940654c29925a242c02a807300fa2ae256dc3a9185121260b5895e90570adc614467786f20b7a0a1c67712ee050c4bd86471056) (ReplayFast.packedGroup 6 0xe744e583170592064c10782050d3e1a9c0db8a3714760bc46f782ed0152393a101ce0713c628c41ab820318d61ebc53d8bdb088210f41b88d831c72272c18b8e371c46265405082ef05e234b47324e438e421fdc7214d2d8d4a0aa451d82810f56106c4b2893b0fde1ee42e28a371ce239bc0fd8d2d0ef538de09280949b0731ac3d78bdb087a0aa451d84410502381c4f18a31040629ec1ab8a351b060b844e583171c46265405082ef05e238dc7324e438b2a120c3464e378836259449d87ef10361ee451e8a370dc239bc3bd4e23803e03926c1cc6b0f5e2f6c21e8371024a360c04a4bdb9c0e278c5188a7b17b628d43528e3913960c5c711899501420bc40db820d1c6e38f40ad84429c471a9400f81a5041d2f6e70389e314622f6c4ca80a11cca381c4f18a3117b626540508a7b18d61ebc4b3881d103639d451d8a3d1c8638f437083790fc218ac2c84bdb98d6007c73a8a3f1c4628fc4b3876f0f92208451c83a3088605d45ed4e758f5e1eac4b3881d10361ee43fd8a3b147a28dc3708e2f1cdb1c8c72eca391bff08a47004c6b8406381c4f18a3118d6110421e8dff146a39d451f8e6d132a028472e4e6d9c72272c70389e3062e39b273ace0713c628c41018c6b1bfe28d421e8a7b1c72272c18b82a914761104140841b06ae259448d893b0fde206c51e8e6d132a028417882ef04ca39cc71e816702c20fa445a88b911fe239c425885d164a01143bd85250f0139ce0db86a51c7d39c6737877f0ce6152424184e09cdf393433881410b2939b64e586a5003e039403782cd0326082c735c189030e0dba732ce5d147d37fe5188c6b1cd629ec1548a3b053a0a046ff8a3f1cca06dc6f781cb146d39966ff8a3f0c121f2451c8e65146e190459c868e9cd731ac1548a3b053a0a04518869f146e399670389e31bfe28fc3048e5d0e5637bc17587f89bff259c40d8a3d0dc21dec390881715c23862635ce0713c628c463586a51c72272c7328379087e37fa734caf3041d399670389e318d638e44e586a51462259448d89670886056c53d83171c7a083c1068193035e06dc16482cd05e2046c05080a7132a02140ba8865007a23dc27e884d005e0e4c51e87110fd931ae70389e3146228d46358e6506f20e7421f89cb1bff37fc1648e37032606dc10782f1003e02844ca4e65946a31ac70389e31462110c0ad8a7b1c7a083c10681931cca28fc71181b71bde28dc0e78e67132a317e0508c5e9ccf259c0b9805309361f2451c86410eb21a22732c81d103628ec51e8e638dc21932635ce0713c628c425189651236259c34f86a7146e29ec51d8c6b06f20e741d183a1087e0e7c4e58a3d1bfe00f437082cb059213f432587e103360474017884f109a23c447b8867118211ac000849318b20212635ce0713c628c453d86a714761a7c51b84a312ca246c49d844302b638f46358e61947e2e5c6f7849509262bec72e4c6b8886056c40d8c6b147938f600a801f132a028419180c898d71b8432681930c96259448d8967040a38bc0db872118d619e440b8781092617f42aa863308d617d42f288c1146623dc570884d04e600bc1b7819b056e272a101ce0713c6080c71c89cb0d4a025c05a801f062e0bc40db8e3e8407080c21e8e071c7a02e2101c203147e381c70183a30886051c05c4203946a080c04b8e0713c6207440d8a3b147a1b843268193040e083c0db801f18be265272fc757102d080e04b8e0714621a7c3538a371476397c21e82031cba28fc73087af017205341b84e619c0e206c51e80b90dc205547178721102d397e34f8a370d4e28ec04b8e0713c6106c1ab81dd12ca24ec72f8a3f103628f4370864d03262edc4e5831705e20bbc0db81bf040a007c05b81311c9a37ca72fc0971462397653d8e0c97bf1c843928bdf1471396e0db82f09cb3138426f851708fd395e4008ac69cab1b443364e538f9228e2728ce03147d393e33a8e4d8e5a1cbc725c04517aa0fa2724c3a31c05391e707837095632ac40224e458f6a34f2721c3711c1e110a720c37915e538fe0d2820a9c7b053471dc2bf06e138de1bc843d1c6d38e60d88bb69c6f0b240c98206995f32bc1074e3588ae193a719c72b1c5d38c63e78a389c5f19343bd8675032638b61408e25836e081270cc7c51465383e0a2812302ed382661d83049c0f0cfc7048305036e386451887bd146e383c70c87bd146e0cfc7048305036e1eec51f8a310f560aec4b38a7b1bde19d451d87210e6a0aa43538a391c0218241108e0702b618dc2a487a70f4610fc37c8371024600f2704ce251c320c0c04b833f0f7628fc51887bd146e382451d82a90896051c7168a1f0b4e18246f34e2d8d4e083400f80b29c572aac50f4e299472389e3e18a3c9c4b38643dd8a3f1c12388e7028a3a9c431f0c51c4e099c321eec51f87bd146e1cac19f8a3114f618247044e1f8c961de470ec4570a92136a70dc77b03260a041024e19867e0aec70bc1c9060d38561ce83a10129384e40888130a8a05540294e119056205a707cb95143d383630485909c1711cc3324e098cea16440db80970609381e2258e05903e380e3e08a3c9c030ddc1b7812715a137fe1888317139637f61ce84429bf726c40e78a37036e2e545184df9808a215441f4ba18da21e0238bc6d10d911c2e3858ba08e2b1c5401d8716958f))) (q (q (ReplayFast.packedGroup 6 0x8c20d835703ba259449d884b14760aa451880a105de0bc413281b71bee12b41bc82c90326082434e8bda895b34ac22487af02b6204c06485fd095a1652425c9950836259448d85570ef21dfc36882390fee0a4445288ff109634b47258b2495bb2b840fd8a1f0b7239741d18a3d15ba1b445d38a3b0552112c0ad8a311cc21c843a68bda9cc320543d285fd1bf7152431b4ba783f6287c70389e315c239741d18a3d15ba1b4473089cb062e0de41648193073e259c1d0803d0dc21b545188a35147237ec31e86c70a2619aa56ec1fb143e16e45708967174e28ec154844507420e7c01e87c30f8a28e451987470df213cc56e4ba78aae32043bc82810e42112c40a815b174d398657081fb143e0e7472ec445088e0a04154815b147616e42ab877f0c6e342e39085fd10292b865708d0a9c8b19c4176446f896a12dc227846e9c4309a413382ec95c3381c4f18ae1069626547108e449caf182465e4e4b80f60e541654e4583f6287c570834b132a16fc70389e30622106c1ab89651276155c51880a105de0bc41328df79bee182c3038e4a9bef18dc2ca81610912392a589c11d05952b860fd8a1f15c228fc72b8a3d0746155c5898c770ef12c4e1d18b12975b31dc3c04b138e5628dc3928a390c821c840fd8a1f0b72155c7228b1302b6110c14087810da208a45d64b1392ce18dc2fe86031466175c6fb8b13057e380272bcae11c931f0451f4851805e239c4284ae183f6287c4b3881b147a28c46fd8ae10f561ebc3dc8a371ba639726fdc5570e421de436a8a390eae2f6e5558a3695c307ec50f81dd12ce205c2fe8d110bca28cc570829d1bf62f6a723c5e51465390e22b84b09c7f0a041074e3d81420c541784e2f85d60312563c1b70407025c17841fb83f60d2c4ca83451396381c4f1820303ba106c2518311158e28fc710ca311c3f028430485ab0b212b1e1ab8965123624ec3f7885f146216ac05082f105de099456387b9146e19cc24a84931c3e04dc7254bd597aa011270fc0c9018a00740388841105b20b40014d2b9c8e1122461c8e711852b1e695881290bf1c8440888150f7217f45188a370b56028417886710b29080e70389e303f60d2c4ca8a31014239940fd83111c0e278c1a289cb0696265451880a105de0bc42d58203146a10e41ab8965123624ec40d8a3d10be2b1c3d787b906e228dc07886730926125405085910c162a8c038806c958f16ac65e85fd158e205a42fc81d14761fbc0db86a50836259449d87211c3e39bc42f8a369c270afc5e44df38a9e1dfa5edc27f044e3882101c1fb0622381c4f1834b132a0d5c7098a310b56028417882ef1c3e399413289950142106c0ee89651276207440d87b9147628f451b8df3040604dc5ed4e1f836e1eac70f8a3f0f7e1a7c7214e1f8836259449d87ef103a1ee451d8e6f146d384e0fd8e0713c60d2c4ca8a310b560284732881b1c26395c51e4e1585222b060178ac11149384e69588169a1728ec40e881f1ca12eb65d6836e985700bc235884d118323dc46047f784be09741764203932a16ac20d896512761fbc40d8e6f147a171433986e10906387a0fec22706dd07ee70389e312ce07f43528e3913961fdc4ca831518560a8c0fd87ab04060de41d082c9007a064c23986688407381c4f18a310fee265405081fd1c72272c18a82030d4a0bc40db844702b62f6c71f41fb98560aa451d82a30502381c4f181fd0fee265435282031462259c70981fb17b6056c22383a1007a11cc724866d147e1b446854e138fee265451881fd1c0e278c71c89cb062a028473982f09857381c4f181fd1c72272c3fb8995062a28c43528203088a112c1bc815b1cd22f6e2d58e3c8fef381c4f181fd1c72272c352820312ce007c5ed87ab062e1fdc1518c2b007a11cc6c1c1a50cd131ae1bc836e98570e840ba844697b7080c00f8e0713c607f471c89cb0d4a28c44b38a7b062e1fdc14e82a317b630ac0ba8173007a014c239855b09ba120c2a18811186228fa615c4471c4622fe1bc806f05951fde22284419c82083a0fec203146a31ac5188e0713c607f44ca80a10b560c8c22082a91476360c140841b06ae1dec45f8a3f0b221fdc17748bf8f72385451b468791fe22fa220ce0713c611142258379073a056c70989ca83fb31ac3d787ab146a080c00f844105020aa451d8d8303fa38bc3c085490c9a064c10586871855393e22b864a9c5f28dc4b38e2f0e4239b20feca31040631ac53d8a3508820aa451d8d830502381c4f1841b06ae1a7c0fe8a370f7e2edc4e583170ef638563f7896512761c8440a85fd0b22163c05486711c9a0bb26c1c6d10dc234b672d8a3c98d728d41018e0713c628c46c189950142385414082a914760c8c6358a370d3e34b451f8e4f0f821dec51e86d11cb70e8c3f54e4f8e421c9451c86411cb61a2a635c9950b56381c63589e29c2b381c4f18a311b0626540508203088a112c1bc839d02b6272c18a85ab1c270b241788e3d032638926c1ca350406381c4f18a3108820a04154829d14762f6c53d8c6b146e1a7c6968a3f1cce111c70a8e229a5b204439087570ef61b4c51c4c6b92ca246c49d8e6112ca246c49d881110261c842fe877f0cea19cc2a7849315f616425edc2031462259c04b8e131cc9110600f82031c0e278c518841b06ae259449d844506f2) (ReplayFast.packedGroup 6 0x17b45614f53865a3ce27a8c5e119c13cf62f68f3c9e9f1bc401788ea9e9b155c39287789e9725d44a08ac49e93066468044a7894e12943184d018c9e34041664f4783762a827a2c37b05953d0e25688bc9e83064c61c4f3f8bc63cf62a88630980330042b14f3b851e109279cc383032a0b2279bc8c711793cd614788fe9e671bf43f24f3194da155c5144f2f91a2309a796c46d010621a44624f2b851e0c942124f298a861272793ccbd13dd3c9637e86649e4711d45174f218cce19a4368870708ea29d478fca2f1e3b0a3c6404f1b8b82136278cc6d915853c5e142877e9e2b1ecc1844f1386f20b22788c085106a219a787c98714e23c1450e4f0d8aae12d2785c05d00b218da4b7c96f00a53c26236800380062312783c7cd0fa62962782c7e50fd23c0e1db8aa89e0305b477fc83b11093bf600985270932000c4674efb8bda3be623485749def273c2ff89cc9deb28cc2ff8a309de7291c3ab8a449de33bc41998329134d3bc64d6832d138d3bbe7778321065a270a777c9a7062e26a2482c37b12093bb63e687cb13f93bae77586030c122902775ca4d0bfe2962774c5370a821382773c3cb07021092772c5550a9e2b12771c7c3148d3b8626384cd0f453b7e04683b105c13b7676e89a9066e263276ec3230642262276dc9ed0db627a276cc15102113b5e19b801703d93b562f28a589da7052c0bb4ed18e1600f4767c4770cd53b3613b827b03213b2e0ea86929d9308a456e86c89d8f2b743634ec58d361a22761c7c70f86280a760c5370acd3afe2a084a09d7b1f143e18a5287c30f441f089de9d773acc75cca710db6298a75bc7c913d93ad60a881069d67192c5314eb1995625ca757c6db0c953a5674a8a6d0db6297a756c557002e12d2755c9c114d631d44f94ea98a8a1db4753c04d0c4d188e3228d088c3f188c027861e9d4b1e1c3c786c69d471f1c3e08a089d4305540594e9f8b7216f44c94e9d88e2136a74dc15501713a6615c82e0804b017c0124e979d2e26a418d89889d2f0cc418c898c9d2b1b543708a5c9d27041c2ee4e91933202844f34e8f831a13dc3674e8d8f8a3a2e3e389fc9d13168c2de89969d0f1a2c34984c10d613a162d189cc9d071b1c480871e9d031b2473fc1810cd537ae2b584f316f311ec2c04905864a338a481c3cb06321092480c6c704921b3a47fc16b066210aa47ec3cb06322b9247dc63d08ee13dc36348f7832e1932478c59b1821239e3de8dea91770fbc5bc401b80ae006a00cc0570031007602b801c8037003400d4019801a006200ec00d003900be45d802e800722ec00148ad917622b2447c8bb111d21ce45d8872913322ec44c48479176211a434c8bb10d121f645d887c808b239c02248d591ce2352466c8e7119921164738844909f23c4427483b91e220ea41ac8f11069237647888dc915323c4454483191ee20c2445c8f7111521be47b886e90cb23dc432484391ee210a47cc8ff11f1234e47f88d2913b23fc44e488991fe2222431c8ff10c5217647d885c913723ec44d489191f62242435c8fb10d51f5648087d491f323f43ea485d91f21f5242dc9050fa9214e48187d4808b2174022484f90b60112017c853005d2136426802e9077213c01740039076000a41ac835000520c641880029c9b1cac7264de78b4e379a57dc00f15f52a8e0088aa2974f18f45d34c61864e31825e7c063179d39f63918aaa96cf1ee45b344118d2e10426f5c2bd1bd539de3de8e769bdb1ef46f64dcd868237325b9c2b716e533663de8cd897ef190c5fb4c4b8622312a5dcc5b9177102b600780ac962f190458b429380b60a4a0b6c05902d9021600380848523016c148419d801206720cfc009033d02be00780ae8157003c05541c38022070a0e0c0110381125e00984968933004c24c446d801611b2235c00b08d5006e002801a8033001400c455980ba156200ec0050039020e00380829c730d1471c4dcb80ca372a65dc8191975351e3dd8d468acf01942b3456980ca15a22b1c0650ac515960328564855b018c15642ab80c60aaa158c06305610ace03182b282f701840bd417d80c205f2591c22f164505de0308176855f018c157417980c205e2707c0611c1d39ee28984f89cf316ac65e4e77857637b273ac16b064e109a739c03b078d39c640f8ba29c93007c076484b89ea175a0fdc1fb07ea28fc4b383f107e6014c72481fb07ea212c1f787be9cd313d43664e498f921f2c51c8a33163319043ac84f51631381637b87e697bf13d4363484b97be39244254bdf83f60fd451f8e0517bd399e5f6868a97bf28ec0fd8e6907ea28fc4b383f107e6014c1e48bdf143e155c73387cb0ef21f2451986d1147239be27a86410eb21b1a733c1fb07ea28fc7348a1f0b72399c3908725039628e432086929ccf120c6188a3097bf126c34f8bdf1ccd39a60fd83f5147e38147344e6d89ea151a734ca3703f60fd451f8a3b0e560f24733c7f91ccb18245184e4983f60fd47244e61803e03ba72ec4830d1d381e36085dc9bef0afc69e4d2d8246111a695c7b910212f6e239866c974f1bfc36385130cc92c9637e87ec95c305441b84add8df21bec01e485f8da21dea42ac22106dd07ee57081fb10972e8c51e41fb8f8207ea256c855008907ee0fd8a1f147e2b741a589950b7e0d144e58e0713c60c44570885f12ce)) (q (ReplayFast.packedGroup 6 0x2f46421884c87d71f344e08985129224ac19683eb147e3d4c7f28bd11f393dde2308ab89e4318c409c863897a31f3453b83eb1eee3c843e68a7707d62f4451f8f771f7e2092811c5550a161de27ffc1931f1d3efe4e08a750bfa191c7f28f5314ee261c4c2894912561f447838a710dfa18f4592837916a213f427988510d9a1b1c2ed88e904221c8407886f306be05047c24bd18f9a3ddc5e88f21903e287461c81930e0e0d5c3e887ed14e2375431e866b0cce1a8423c4bd1904a29d44e08a3f1e4226942d7832d130e29342c880970fa229c437e863d164a0de45a8843905922f440c98a2f08e619aa790d02306f23ffa1f5c7cd13820cb453b8f7707d6207c50e837b19c6298c7df90210bfa207c50e837b065a0b2c0378c3903261c1c4c38eeb0bae17642c487ed0a26049c01e82471ebe207c50e89870c7a2b443c38f209f7f1f344e08a771eee0fac40f8a1d1f7e3c1c2b5837b065a26946718a630ade25244958a4d150e0b2c0378fcd205e17045179037010a40d4430503782d204743195035957a4056242858e9f7f0cb41bd8985129224ac2de8d0502d630e41658637084e23fc038850507960f341e781e51f7e03244368a9f1bb602ba7ffcb251ebf1f4453843eb87d61f344e0832d1eee209453b8fff202a3d7a788cfcd1e2140563e689a5138229d4783832d130e40d43f687110e2600f4044902f0b2e405452650358ad60de45a89033859611dc818c06f0b1140562b58987164a1fb453886d10e221c4c01e8089205e16242e084570cba28bc2ab84b1096e39f43c0848303c629ac1768c9f13e53ffe3e689c1065a29dc7ff8f5f94c60664166806f1e0e15ac7af4fff8f9a16f44e0832d14ea29dc7bb8fff202a0de43f182c90596064c037866b0f62162280ac7cd14ea1f4c4e085bd1ffe02ec53b8a590ad6162459287ed1fda1c44791cb570bba14f427c43eb8f9a27041968a751eee209420d898512923c8c0a0835b19c60b241658a6300de405422b8475145e16e42ab84b709623ffc0f281e10a561dfc1348045109e22e443883eb05e21634814c0670159405681085889fff115c23a9015145d3d7e63c8ffe95df064c5774f238f9a2704196894912560d6c67182cb14c601bc7918d11145e11d47af89a5200317042c54f5f9ea60cb42de8c430c6618c40b080c3203a099412f81ea9e471f344e0832d06b6338c5318f5316263c8c3e9856f14ee261c4c2892b20023d7c27e850516a240a43bc4f2393820cb458982cb00de3d4c2de87d30ade26144958a591ebe15ac28485050b123dbc791502f8ad61612816c56b1f8540a61348a77130a25244958b2514e21c9c81485e315862a7c09e8a4d2057168c2c85029934a0f2420d8a770ade261c4c28949125629648008f5f0ad613f428287ed0f021c4c140803d011205d42c284430b2e0d0480d83df13e5409e2868778a04b155c4d750238656301a810c56b1dd5407e23a8586a03b0174772501b9e163fdc31b501981d603b409481789f7f0cac6218fbe9e570dec79550178a6a159280ac5571edd404e1bc82ca9ff33fe42eb50118dea1992807c86501094036335900b83021b32804c1810ccd2f462518557004a170c5e88636a00f155431850058d2a18ec38386669dff18cc318813502da155477f50038b4233962ab8ce5023218da800c50d1ebd154e2a986d70ef13ffe1968ce31eca3ff61bc8c769ff71ef4320856b19e13fe60a885dc9fef05b442788849feb18dc28286329fe714243184ff183b21a4a7f7c1d3060d3fb6092808e9e1b004c0068f0d12713fae4ef881f13dd2c4e1c28b129fd31bf43354c43870a310a7f3c05d00b218e27f2c32d1ef53f8e37688f69fc317047e14fdf8a22158a7eec3811fb705ac2134fd992a6014a7ebcf470ce93f562d18a4c9c8f17bc723413b8c762e6a035c13b00d603f27e9c13d026e03227e8c1410c0e2a7a7e7c86b01553f3603385909f97153431b4fc9910a05b27e3c007000a2dec0634fc589e6158a7e1c4750b013f0603585909f7f3ce45614fbd826e18ca7ddc16d1bb53dde7bb83571d453ee6296858e9f5712b47d58a9e9eef3ddc7dbc7cd13b53d8e3f4856b1ec6104a7dac9d70e56274a7d9c9d50e4a275a7d8c16b13153ebe2d784ad153e3d542bb857508d21184613807710593eb62d784ad153e3d542bb807d00e63eae613845d10593ea609f82ee9f4f1f3453b4fa59eaa33827d1c63d0ccd3e862568f9f953e21644188c271eaa11727ceca630332193c166846908c201e455c4f9b86f639d27ccca1d079627ca7cbc05700b607b27cac26104ce079a7c8c5af1f213e4e2568a9f184e3d54234857a9f2312b442c8a9f184e3d5422e8ad91061117622e85749f1f115c3354f8d80f215e27c5c72b14293e2652f872514b93e1e50b872514313e163bd8779050a3b927c1c645043e1b227c0c37b1eff058c2134f7d8dc615542874f7b870a3de604082ca9eef1f343e889c114ee29c43f487e51e1e0de437e832519c6298a7bac8f30ede1cfa7b9c68b02fe19a27b8c63d0e0219aa7b7c017096d3db631d86950ccd3dae3718f698aaa1de27b3c6fd18693d960cc86529ec70edc5a88b091ec33ad42ee4f5f805e23942fd4f5d810a219442c44138fd21f9420985d89eb714f473d4f598dfa2cf4720866a9eaf1d143444f558be2) (q (ReplayFast.packedGroup 6 0x24b402a8049008e242c025844f23ca01bc2c4856b12de17fc6688fcd206e41428f2c44f0b7a05ac496890b018a032c2c6809b095233442848003800611aa8f0c6d10ee6477e3f68379085535662cb831103ba128c8ef894b068625ac8f08956905f0194031805f105e47944bb8679036e0824339819303021c8432681850da21b243d18d58a3cb0c442cb87b9165e25fc69d86410eae1a2c5c8896b036e255c17683c9213a205a417c483105e25dc3dc8b2f12fe34ec32091e38eae1a22417c05f00ca120c26e84570c8e0c4403180350c96193c36881930286082465d81b712fe19d43b9847f0fda17041bc882f129547866288597125a0154485869f0d4e25dc4bf8b3b1a761acc8f084931aaa0f4c1e58a9f11f2178456c90a4a3c32cec628892d00aa242c33985930cf21cbc17591371f5d477e02a890b23bb01fc0b5918901963e94420801ca3b70b2c8ecc3790fd1475e55b864ca16b42d42bb51d5862e02847258e7905de41fc2c982f1210e19c481151d38a3611ea8e8c5c1011d473e2e080e6a39b144c27b51cb849a0aba8e4c3290595471e19a8fdaa38b049c08351c38b5e15da8e0c129089146fe18b82c8a37b19043de8692a37719043dc8692a3730adc20c51b78c320f6c3fc51b58c1218c28d9c38d0fc12ade2348461156d46c63f691af917e16228d6c6410e8a1a328d4cb3b092613b422a51a7a33e46a48d291a6a357164c2958590a35323dc55c51a79e8e2a7c0f38239158546960dd8f950ce9468e04f8591027203128d0c1e5018d467e0cb8ab89cef0cfc1f78e76a33b0fec8cdc33f0609466605080c4a32f19043ad90cea32b1d5c4085193903220428c8c3930591463e0a680b2a31b0534084518b8d3a2e428c4c38903360b428c3c48d230b17fc2c75183836e025c1874dfb9bf6136a8c0c19922ff0e341644bd597aa0fb230ac09f0c2a16428bec289032e079a8bdcf130fcd45e61e48816a2ef152426e5175836e082a309c6130b2145ce3ec8574a2e32af400c8487096545be143901ca2db1014408516b871a39d28b4c8191025241e3dd8906a2cf17bc2ba51658e921b1a8b1c5d70a8a1b1a8b0c75d0c36205a8afc26f055d457640b87871025456e2028816a2b30c3c1a080b2a2af06dc1875155903a0fec4085153912607028a8c26522a12ad655a81c0a2a30974212514f86760c1a7f4c63d1fd1229e5a188a6a29b05ac682914b8c72148c2ac51498dc230128a3c48d0ab145163bb842aa2870ea41724c7d98fa20c28a0c7f905da19c42c7513f851e44f62ab877ea277101c1b75139891e20cc0e1513787120b2489ac235084944ce03c806ca26317fc31b512f871605a4213512d8e8e209a895c31318dd44a65e88018a24f2134892c88b033d448e2958672a243089c203837698a30c4c628511f832a2ae27bcc38b1ef1185e30b84890b1d311e18983cb188d447600c8c20a23717fc73c51198dc21f8288bc53b0d2544561f2809d05dd444e2328505096144462b58588a21f18e40658557003944361cc910b907622c2884cafb0b21441e22884e8a20b232c24c51038f5a203a880c4950ce53ef63058fbca1ff02a42c850fd907622c41cb50fb8c3a175a87cc3f521ef0e8c1b750f587660b92879c39d06dd43c613882aca1df17f440b4f81879e3e02603c32f180d2e763988b9ca1db16742bb50eb8852045c21250e9850e38843bf50e78a0614142ba50e5a1c6109c08c81150aed438e08f90e1823615da86fcf5521bb02042bb50db8efe108431c50d988c22a8286bc2871c421dea86ac29d04fd434e561813f153d43460cd8daea19f089c36450cd87ae0bb2865c5730599432616686490af5431e09b8ac4a18b055c0a88372a187056c07250c1851e079a85fc1bd03cd42f6395877aa1770a3c481459f8b3e32f285cc0ef01d6051c0bc50b78dee1b1a80bc4df202e138a85acad9033642ce0408f7788d23dda858c53d0bb942be0a58178a15b1bb41c787e0a157066c32650a98e021bfc01e50a7891a378a852c493092a2a82851c3b9077600f2850c3ab075a00f428d87e4a13f01bc2c2509d8bfa163a84dc5a50c0e379284cc7af06e20ddc12383c6a12f0dc41238376a12b04f4726426384c60852849c1b10ccd4246147877ea0ef41dc325416587220594215508f85de41fc1ea84aca11b10141b7508b8a0211aa844c1b10e021bfc16f82e3025a00f27abc6411ead421e0098ac3210142161c382caa1070d1c5db50818a56050454f507f85de0994178507d80e20b2a83dc01f09bd41e63a2868a99c70cb4671507788ae160283ac4771a9d41ce02e8057096e2582838c2a7089141be2df8f6ea0db08c410b506b80fe0312834c0791061410637087788ae301e42b89040a0cf0c9c603506584aa0ef2831c4bb08f541860cc8cb0a0bf115c638505d833207a282dc05d00b61dfa5b4c71116d13e5e7cb819912e1416623184b0a0af004c0078592a0ab00bc46f4f6588d21b8c7b2505386f2111a828c5091571413e2f48574a09b0dec79d504b920a293a824c07f1af53fbe15e8feea08f0a2c3c050458b32163a821c26104ce07aa820c0ab0b2140fe198816b085140f61f58fb6a0771b943bd50398c821bf434b9009a0121b2281ac51308f53f962ec8fed0b1104ee34b813a87d71f1c1f54fbf891a12c27cec6e30dca) (ReplayFast.packedGroup 6 0x2b1c20d834d06f2253c169895b056e29e491ec983248e48f44b352478b46018402f80470bde15dc922c06f1ecd48f6030805f008e022c7b3c0b901cd0b4e1748cd706222b1c20d834d06f2253c030805f07020f2c1778983012e039c1698a798b4612144c3806500be00cc01a8b2f12fe1fb414786d11902258c27084e3090629e438c847f20a22b7a53cc45714f2198c4b38c7105c92b1e24289870096012402382e919ae0d247ec834b12be0c44563838d13062cbc4bf838b07120de462887b9006600d491e87ed0da21c643208f66a47b2cbc4bf837906221ee431d8c771ecf24b448590d7203a1de43c08721083a399a563c06300c2017c8df82cb032601bc1048ac701cd366e1c682ca99af018402f8047247d30c62ce8592890b168c2424a798d2e2cfa242cc3112c612143049014890b3834496890b090a019c4188e0d090a18240338d9a890b182405f8e0d012e29e44bb84850d32253c66b8f670092011c02587c912f648f49228fd905961f041bc8b25130549164ab8097125a242c921894b013620c291ecc3112c629e44bb80bf090a1a544bf86171c1a3d9c4ab923d1b35490e030805f067a03b291ec097125a018402f8055013602944a5885901da1ccc1a087f907b2257a6cdce0d012e29e44bb80bf090a1a644a78cd7125a242c416886d1b35335e030805f19ad366e618896314f225dc05f84850d2a25fc30b8f670d32253c706892d00aa366c04f801710b21ccc14287f904ca07aa6cdc957012e018402f894b015603b409e81350682366c4af4f6794f225dc05f84850d2a25fc7068c3112c624b402a890b0152029c30490150c2e2a846d2c3e30e661fe2242ce0d1862258c4b98485012e018402f84670af235d4037895301ce252c0508957056a1f043e68b271306256c0c99142817f29e44bb80bf0c8230d205fcc3112c629e44bb8e0d012e36947b389730c1202fc242c48512cd2de61a580ec890b0124023804b006a1f2c4b7856b16f102fe04b892d00c2017c02a890b08ce163c2ba857909061214037811d1f9a039c4a580a1017e255c25b87bd0a0a1a3c0db81d1129e467c0f44f6799b63d9c53c89771c1a025c6d28049008e012c332866708ae064c9208fd91aea259c91e8ca980de32a26bac06100be15e4037807f1ae949060d586669b4b018402f8da4a47f02e407646918f561a42815c337002e031a7ebc32d1af535a63de87b6986318242c88a79186235a47eb4cd786220cdc66b4d69812e25dc34f894f0c1225cc032806100be40ac4a580e7247e115c6b4523f80de0124023804b0af2259c0458cfb1fb140ae04b89770c12019402f80a112ae2ce426d87c912f612ec81587f90792239a815c7bd0c821c846504fd78c12019402f8b3909c130c653c897700ca017c34b84e1090630c26d2c31101da305c4a54a79925a019402f8055121618242d18a791822258c6d289671986163c2418493092a34fc27084570d4a1a842bc894f12fe3f3439587f9027a3f5a6d2c66f1af21a8423a897f1a7e2e5a53cc60912e6168c02580470cde018402f80550092242c53c894b247e36940458fd92056025c076858f0926123424a8d3f12c6115c6bc864f0332253c1a1923b15f6255a6d2c06100be33040734a7992e61fbc023804b0c4e48fc91e8da501760124023804b0c961b443e5896f19b600cc01a87ed16ae29e41d48feca47f00d42c7847f1a7d48f62c28049008e012c2b587cb12dd48ee33c848d12c637bc353897e9bfb018c0308dfca4730fbc91c8125154948e619c82e0a46f0aa43d05235875248ce15b836ea32b1ee48ca523185e2029c176813d0cea388485246ef8f8617bc2ba8ad901021bbc3f0522985c60b7c0969228a45f0adc16f922d874a0e9c01e522b857218fc17182df0cce19a4096851b2453095401e5227907a23d2566c6450d76094c5668e00a44b0e84081812e8b5316a460852238c7e19aa910c2b72419487e0918108a43b1fa43f283ad1709486e55483bb0fd148662c4866305c9485e0e7868aa42b1bac62a521390361d8c1fe8810a423255c029520f9436281c6e489f0a41b022c170520b8016002432952098f7a075c345520786520e348d98ad90f860b248b98f790ddf08f455b850b005e23ac3774bf385da1c845f95205811a0422858c56b21622d5a901c59923f9480618982eca3ff15542f691b4a3fb05a42f88632a3f71ed43d691f9860e0c2c0a980b2a3ef04b404751f58e4627528f9ca4913f63cac50751f1934e274c4e189c711fa27128f7cae5148910b61bc83c900c6017c2164e258da21f92216c2c9085a0fec0c9819912ae253c71282eca3db0cd40b591eb994e109a8f4c92d00aa242c3f68c9506f225fc8d3c4270856097c8c8c28d158932ae0cd91908007115c2de816b017615bc49680550092011c485804b0b12160403785c7018a032c251809f0136000c4b785ff0b1e376c68291e70a12179c23588bd118a231c4238499234e0072001c5bd02d6115c2c4806f018a026c05d85810b8e128c2b7892d121632ac4c38609000532ae22b85810b1216f40b5806f018a026c05d85c7094615bc496890b195617f4001cd050a12000c8f3c44f0b1d32ae5ab80bb0b1216040378cab1fda0314050895723cb1eec31150518092011c025856b0b1e17fc4b74cd188ae16f40b58c3f0ade))))) (q (q (q (ReplayFast.packedGroup 6 0x24b402a896b0c12121495792b30c6e4ac405d85c70946156446c927909594ac64b58609063225dc60b873b0e7a1cac4bf87ef08361c8439a897b2536121495792b30c6e18cc02a890b1296163c608867112c615642e086a711b6259c4a792b11ea9451e4968055107a237c8a3858ea56724b402a890b02d2058c2568c270b1e19c424689630d4e253c958c33322f94abe7fa816b1296163c24689630b823bec4b352ad847208fc21552ab8a1a141c31c4319863225aa953c23705254a7621081e69f9718347e54c93823e2b0a18cc319182e1c84323892d00aa242c30485a3192625fc399929d254e05ac19a8d050c6e1dd43b8842b0852047c1ed8ee5255308ec32652a792c612142d186090632305c39087bd10520154485894b0b82259c8fe91ff0b1e120c34486930d3e06dc4a78333051e45f40f592a19586210400d529d8b461ef441484a30b1e120c344869303a21ac2649c4850632305c390841b0fde324c34e869b2542170c18c87bd2549324e03280630f464a6c3688c92982f0c643f7892d00aa0124023890b0096305c1e483d107b60f644ad82bb254e25ac30485a30b221f0431387cb012e260c3e4896f0b1e25ec2ec929d11ce0dbc91a897706f23f64852832900ce0b2a953c96b0f5a18242d18591012e0c3c0db88e7106d4a964148049008e012c3e587b7254715ac4b7506b82d60cd48354e0d8b323832950c2bb056a40f44ad4bb38dca309a18cc95719b62ecc4a7831907ae106c3f792a112fe209414791d908494a864ab8bb3129e336c024804700964a847ec819919fe3ff48df52a18f9a1f244ad897b253f0ea494cc6f70fd9433641187a49b330de41c08d9897674a643908bb312fe255c20d87ef063a25ac30485a30f92163c866897b0ce24a6c34e8976a53b011c0188229020d4a6e03280630f4e1e8c37b8822a533255c1eb8c16a52f1bdc3f24bb383ba255c5d9876f07ae106c3f7831d104a1f043fc89830fca1fa436883790ef218b42134bb3925a015439887330e5625ac18e85a3176621648668b430385305e3fc860912d52ece1eb860f02c62eca60acc15182d4a5608c8426a52701bc165808b12a52b065608292a48f0124023804b0ad6491a948c04b006a15ac27b8d12a51f40c4165528d8eda1b22945c13d0b214a261f78dfca50f018402f8031012a03ba942c31d05e54a0e4968055121646461439190a5031ba4146877a9a330f2468c4b71880a2dc293fc06100be167469f85770b2601bc04b80e6a4fb1eec40984051a4d49ee0c383769a3310942028d18a4f3027c30c8590a4ef0cfc6f64fb98a5e3ee293ac1ab05c949ce2278592a4e3115c3324bf988ae2fe2937c38d180d49b615b8d26a4d7148c2978778a4d31b44602526785720b92932c3a919e9498e00e80caa4c30bb44ab4a998d322a62687cd0f08494936147842aa47b01fc4a54cb39966163a414c8292499434e8a28636981732544c34b2d813a058406448298c7e25cc4148967125a0154485896b0b3a2cec5968963164e3014233848d182208f42ba85790ce619e42c99113023a099c8694b2d809619bc250863f12e620a44b3896b0b3a00d423f806500be136c59680970b2248f431f89731816260c93087e50da21bdc6495261903218244c3525b903e2dda596c7b30f56496c1888b2d24bb062c1854b2d9816260c31f897312ae2cb491ed23d12fd496e31f89731052259c4b5859d1816260c02a890b0316496c36887ed06f249744a983a90766256c4af926121ca109411c92630aea193c2868143109a00bc359888b11d61bc4147819ca4c7496c60589830c7e1b443f683b312be25cc414896712d616741d4895b24c21f9459d87b30f621eac49680550092011c018890b009611840838d550f9a1f4c4ab898712de0c3c40285d8a4c31ecc3d583c907960c3c4ab525d9816260c36887ed06f24974164525f8472109292ec63f12e620a44b3859d125a015448581430c9208f435985750af214340408079109a309c41888d10bc246a292dc63f12e619343228142a4b31b443b992578fda0de421248298c8a20a2925c6d12027404c3f64d41861e07dc1844c1f836e0822414c96b12f6307c92584570c7e25cc6058983090a261c4148cef192920a631f882912e5307e31f924b08ae25cc60f81430c9d307e6a08c0b130618fc4b9864112ee492c22b864b0da21fb41bc87e50c9e064c01a847b0b82252c266806300be32ec40d897f12be0cd40b591e1085619d414781b7183d492e31f87b124954956032805f08ea1372929c4571a45494622b84751ba2259a927c3950591493632189769a8335044c34d219a421e92925c5810c8a3ac2924c11520ab41542ac524591b6156291ec6451a75348e2d785749833169c6084b598bfa3042563c06500c61b4436d8d2294f31d1c4bd490380c6018460c438588960fd41e242d38096012402382e919ae0b4c4af83471fb22b1c4a78311090a261c3dc892d00c6018402f805512162cbc40d897f12060de422483c907ea0bb4177895b036e06e404b80a907060e140738ee500de0b340cc81df12e61dfc31d8b5892070ba466b831100c2017c023924505950b4e563894f090a261c91e8b2f12fe0a3c1748cd708360d34169890312b60ea415b8a78a47b0ba466b8ac7083648f41a652478f8a25ba169c2e919ae) (ReplayFast.packedGroup 6 0x3eb4420816124c5305602584a097cf05fc6e74b2d88fe138a1f5cb2d12c60fac0eb8c1487d72f9c1f54c5386f22e3a1f5c95706460fac1784b779d621602596cc5312fe155c5f38319130e1ee45968c7312be36ac40d8b770ef21c8440883c907f649825bbc04b0092011c18c898710362ddc7ec8dab0da21b4c3f5897b085a4652639c319130e2cb4629897f0aae16ec3dc816b066a18dc2fe8c730da21b4c4bd8757102e0f248f54c7398a625fc2ab816b0b760cd431b85fd0632261c5f387b90ef21c8440b83c924c2314c4bf855702d616ec19a86370bfa0c644c38b2d0f721de4390881707921e041438da1129e18e43238829006600d40e88693090647b48898c930e312cb6629897f0aae16ec18c89870f72260c3708c731846191c2518c531ae61ac44bf89830dc2155c05d8319130e37944ab87790f0209845964de5808e0744059919c965b1acc629897f0dc2155c2dd8be70cde0c641918b2d256a0bc2596c5bb096a14b459692b69ae7314c4bf89830dc2155c2518319130e1ee4414804b0ef21c8424e868898e71de4390895f104e05ac31b85fd101d314e2dd8319130e1ee405d86471052018c02f874d18e6207440c89832572253c34e8c530d122e446b984830c9a064c107834f05724af46f28966a57b414456f52bb987e193295ccc730632261c40e895f066a20644c1874d17ce005c0f4819912a637944b387c70f86256c4bd82b725222b7a6f2c5ef1b7d31ce18c89870e9a128c5f387b90c8e20a40328063006a1e9c3d2869d0da2253c19b80171bca1a4c0c4847b03d231cc887c319130e011c025910f0ad618848814de5802e0cdc2dd8be7090637944ab84b30906119c95c8966a21f0c644c3910f0b014ae618c89870f7220a40f4905103322d844a94de58906005c19b85bb096a37944b5510f95be050a6f2c0a11bca18b40645051a0a225aa5f3cbe7036e20a418c89870f72443c349804b09394ade496805525654ad64968055013a030431b926b2567489c3a14c938f02261c35987b90cde0154485816b051a18dc31c85fd24d6205c3a183c911de324c213510f8632261c5f389630e421d343ab897f12f63fee2ab8c1d8da61de2419c83303812f9e0db8be712ae305660a88290632261c45f897f0b7a1ee468e8c1d057a025c18783c9080a0fec4ad895f1f3605ac2148953051e2d344a74d1d90520c644c388bf12fe1ee4032805f1a392f9e1f5832317cd3476349875712f634ec67e8afc983b120c2c9896a97cf06dc337907f05de2f9c1e48967183a34744b54e578da61dea68ec5b1125a01544858cc32356182c42c8fad1686065c0e14be790520c644c388bf12fe1ee417783c90b7a2f9c032805f12f634ec57e845709b6120c4b590510b0130764148319130e22fc4bf87b90b7a32c44bd8be78eae205c34985fd090637944b548bf8f721d345f343eb814225aa18cccdb009601240238e571fb21fbc45f83eb12b6253c18c895f074631dc67f48bf8f9a256c66d81dd009601240238e571fb222fc4a5832f0632257c323806300c200cc01a83a31836255c88a8c1d1a3a112440f897f221e01bc03f896718ee1fb4788871924761dec7fd9289833608dc164523b8e424a447278588a21f012c02480471cae3f6445f894b065e44542de8319125a015448582cd0596066c63b8f111ff61dec3c08e211dca216408b811f1086443a7fdc92d00aa1fdc6f84f118a9e1cc43bc4d1d8632257c21987e8983b0e8c60d895700c6018422183c915ce25aa60dc06300c20cfc1f78442917f0c644af806300c21f043e6898312b60e8c60e894f069622fc60d4c1d809601240238e571fb21f344ad831912be1f044c183a3183a34744b380551216066467f82c9059a193c11f80811a6f142c88648bf809601240238e571fb20c5c18c895f00c6018402f8d37032606644a78205036e0bb417883c9012e110c45f80e49a3b012c02480471cae3f6468e831712ae4a244b58609182e17044b187cb0f9225bc608897b1ff625da68ecc17251225ac30485c112c640542b780bb25664ad44ab8609009601240238e571fb20c644af87ef00c60184788923b129e0fac0cc895b05920fbc68e4f11809601240238fd9125a242c0c98f11059148ee031805f18f6083c1028977036e48ea95ad2b3009601240238e571fb20c644af806300c2017c69b81930332253c10281b705da0bc41e48097088603941bc92929a6f018c030805f237e0b341bc806f088634dc07252b3a51225ac3048c170b82258c80a856f0176012c02480471cae3f6418c895f125a242c1a58341129e255c0cc91bf1e230b3408d8f10a51312144b54e579cae336a8dcc3392511395e18c895f07661fb472b831912be0ecc8dc8031186e320c15b8cf4a5630ecc3f651b98632257c1d987ef00c601841a3844323724a6e16f819324b731dc32651b98092011c15a91b89caf0c644af83b30fde018c0308049008e395c1a3920d2442110c15a84189caf252c18c895f076631dc92d897f2536395c15c92a49caf0c642b792b11cae25da958c72b0c9a2e5c33a877b0ef23dac227825d046a077c1488557255f11ac461c8c31155395e2de87bd12d6395c4ab529b8632257c1d9927998ee192a18cc319182f168c4b54319863225dc3f7841b182e1c8439a897b0e5625fc94d873d0e76)) (q (ReplayFast.packedGroup 6 0x21be18c89870dc22b1c4bf41e18092011c02585ef0bca4a8c4b340af8f76255a001c1e10632261c5988983000602bc4bf88ad103a257c649864f066a21ba456c9830632261c563864c80072cc44c180af12fe0c644c3892d00aa0124023890b0096000c4af881d158e22b43258c731fb206640cd894f0d4e258c197921508b6392c3e38c2712b62af4481837920f931ce59889830632261c001895f015e25fc40e8bcf9a4e0fae1ce89028007064c05783eb12ee02ec18c8987125a015420d816b179e1ebc3dd896b12ae3a2418d80a1018a30fc037800312a60b8c172835306f20774213842b1852097c1ea88a3184712b424a909a80072f3c59889830632261c3dd8957063625ac0f08c9318e6000c3254bcf815e07845988983192605ac41480550092011c485804b179e1edc9368fd90332066c193838d236617cc2fa8c2299270124023804b0ad625ac4b785ff0bca34125e7c0af12fe0c644c38bcf0e8e0784414804b006a1b443638c7312a613dc414856b1a1131ce0578b3113060cd437586ed02d601544858199071a392c6114c29884e10ac12f82929847109c2158ac304be22941494c0f8e8e20741fa8810979f2cc46114b7796ee25ac246905096630784057897f07d625dc18c89870c8e0124023804b197620643f286d11092258c325845716ee15ac4b5896f0bfe16a2424c319130e32ec40c87e50da2019402f839780961934325814308ae36a20f0c9670b6202bc4bf8319130e0e5c40c83eb12ee2cc465d897b18da019402f8c0f12c62f3c326864b0286115c23084e309b61a9c241894f0cf233fc47b81e112a630a40658b8710912f3e18c8bcf130d303e4b380af12fe0c644c38397180a2f3e3688c94872f0e5c4c148ad8632261c323806500c61e9c3a38bce872f259c2f785b1015e25fc18c898700aa242c1cb86ed0dd62b1c40e895f00fa2b0c46d8cb7229901f603e8576872f16c42f780af00aa242c602864d0c961f84234823b0f8e15dc670807d158620ec46d88b1229a0e5a057c0af0ede22b441380af13061b843258e63181e1f843e383790476256c03080630632261c1fa844307d625dc22b876f0c8e019402f896b182a31cc4a786ab033213744a98963237212346f1895698e716f402a8049008e242c025834518363f648ea8956981f0c644c380af13061b84325845701760124023804b0bde17cc2f2896712de15ac2c0858900de171c2518c7312a6379405983231732255a456c0af13061b8432584570632261c0248047009622b46b9895f181e324c2f785e512ce25bc2b5858900de37962de80bb008e25ac0598b9912ae0284062862b1cf1324e37083191926261a6b9c0af130616f4370864b1cc60c644c3892d00aa242c0b58335187e35cc68291190c7217f4935839124fa255c86b901d0aaa309c09f908e9ae70cd40248047009617bc2f2896712de15ac4374c638c1625aa456c0af13061b843258049008e012c7ec832f1956318c8d985f318e6116c4564c63809601240238fd9015e260c1f58977065e392c3708cff1956192c18c898712be318c639850919271f1c3f0895b06f2240a639c0af13060fac4bb832f1c9632ac370864b00aa242c01788c518e6324c339844f08d531ce05789830dc20fac4bb8cff0b7a0cbc725890b00aa32ac5618841003a00bc4628c271122192c496872f0e5a12b4639816108d60324227809d19a3070433c4c638dc2015448592150aae32045618779114a1cbc14848ad925a01544858327071a41f47258ab8815f0c644c380af066a36ac4af40af87d625dc18c898718c602bc5c3895f02d6334433a8673036e22b436887ed06f20ea4215842712b60a3c1e483cb129e255c3dd82b5229d22b632688ad0c95334663185bd02d64784326864b115a4144437c00312d502be18c89870092011c0258fd9015e21bc36887e51036257c0b591e090df012c02480471fb202bc3908c6307d625dc326864b08ae21bc33c842d12be22b6668896a885b0c644c3881b0fd20de421688110f5a4a3a437c457009601240238fd907d625dc2de8319130e19c4828858900de25ac001895f1036476a057cc630ade0fac4bb85bd125a015448586750ce63dac0578cff0c9a192c3bc877b0336113c2ab854f04ba11ac45e88c511222af425688ad005e07040518c61052102be1f589770b7a3dac33986750632261c496805512161b4437287ed0fca0de440d907d12be05ac86991511cea14ac0a0908710b24294630886f05d602ba649c3eb12ee19d460287790ef6153c12e8c7298c70fac4bb85bd18c61c847b586730cea259c18c898700aa242c64986d10dca1f943f6881b06f2257c0b590d322a247b421590870eee17c431c4c9387d625dc339848312ce02ec032805f180a192c6b9896298c7259c05d806500be324c63189531bca3ac418c89870c8e1dbc1f580bb1052019402f86d10da61f943f6897b10360ea436486c712be256c1e091ed0572060426e83cb1b9e1aac19d89569bcb0fac2de86470ede20a4031805f12c61aa46198c05164e155c233897b0da2064c7b786c9129e061c1044c6392ce16f403f8c63192602ec032805f1bca3ac63258d7388ae35ca6f2c647017620a4032805f0da21b4c4bd86c7078235ce2e284da99270fac60a4c738b7a01fc4968055121633fc326819b1f4a) (ReplayFast.packedGroup 6 0x2bc0f0881b12be20644bf828f0fae015448583d303721094875917d165b442c1cd4a7985d20d5c1888319130e02bc0f0881b12be20644bf87d70c8e019402f82c1069a077453c89671ef22cc45bb8963165a1a7c4bb8bcf19ba192c64984570e462e265c484da979f0c644c380af03c2206c4af8f79103225fc3eb8003129624b4030805f00aa242c36986e30dca324c4268c2700de01e40738097211e1cb44188491892219ca596c06500be00d45964b778b5e02bc18c898703c220644bf800300aa242c2338557096e30147ce801896630c644c380af03c2206c4af83111ef216bc17482c1069a077440c897f0fae000c02a890b1a761acc6498cdd0dc61b945618841003220bc6468962905f0c644c380af03c2206c4af87d71ab220ba53cc319130e02bc0f0881b05d20b041a681dd0622257c40c897f0006252c496805514f20de48df929316ee165c69d85c112d6258c628855721d22cc432484b1096e12246fc801896ef018402f80471ecd29e60f08319130e02bc40c8647006600d43f686d10e3229e4598c1e10632261c057881912fe000c4a585c101c2258c2ab923b0ef129e601980af0632261c0f08819006a191c3f68719105229e43ff8803252233b253cc1e10fda29e43da856b198e0dc253cc6d120ed0786057800312960124023804b130607843b786e1104e29e47ec8b31069633fc4a74b31809601240238a791fb202bc0f0876f104e260c370800312960c644c3864700ca018c030805f00aa242c66a83f508860de43f0864d0bde17cc2fa81930332066c32589671076253c22b8867041e08140db8b3112ae31ec3548c150b82136a598c31705e20b2c033808494f302bc0f0876f104e260c001894b0632261c1a38d2707ea37f2437c5c10b0920de03782e6870b022c2c441e192fe260c05787c712b607843c3878f10521f0c69941e183c20c644c3806500c61b4436d8a790f45078618c8987015e20744af87c712b607844ab87bb0576101464787c30fc236644bd41e18632261c057881d12be000c4a5831d070a1f842f781e10c96259c22b8b30870b0c644c380af103a257c18e87c712b620a41bc838d12a60e144a78c4b12ee1ee43a6868b085b06dc68a8e6a870b000c4a5806300be0d24697820e815f0c644c380af13060e145e78c1712be0c644c3842d129e0ccc001894b009220dc19e8957189625dc3e1897b10de2dda647c82903c21eda625c1bd189619e2639c08b05c9312e0de892d00aa242c62548378f8e256c15b8319130e10b44a78333125a0154024890b0f8625ec41b895710de2ddc4bb81bd0cf2312e918896a96ef20a43dc87570d26203c24185fd0b1e25aa437c1b703b60bb41e49194906f0c644c387bb080a0c1c4089195036e1c8441b442d90de000c4a5834916ee0c744ab87c712b634bc2164b778f8e256c001894b069221bc031806100be19340c98205036e10b44ab82f1012e03b4072859700de022c6478966885b017c0318205036e0c644c387bb18f610144bb882b10210e164c1886f0006252c18c8987125a015402480471216012c7ec8c4b070a257c1c68cff129e19348d98193033617bc2f985f503c2309c017883b0c960b2c4b388c510ce115c03780850b060004033859708d625ac8d58593211e12344ab8977068631ea1c2c319130e012c02480471fb2260c001894b070a0d2c216894e870b018c030803300620e14226442d90de33fa057c42d015e258a0a1ccc312d502be0258049008e02bc7ec8143129e1f943688cfe8287011c05780031296018402f8b7706960d0c4ab8c730286259c05c91ce82870c644c3804b0092011c7ec8c4b028625fc4af87d7125a01540198031121616bc7bc8d0f0fd60de41de91bf05960d5c0cd807919ba2adc36986e3184e15d42f0885c9a1f3de43238033006a1b4438c86b319ba0b2c1bd8c9299bb16bc4968055121601e465d91d70ae932ee2b9864a99273de42d7831900aa242c8c485770bda1784642c85110a531ce18c8987009601240238fd9189601bc8ed4b778632261c0258049008e02bc7ec8c4b16ee01bc0258049008e476c7ec4b778096012402380af1fb2000c4a5806100be388c07780970b2e25ac8d585910bfa182c05c8319130e312c0a1897f0f763024407881312be1c841e48e251ed61dec8979282815f050c4bf8319130e000c4a58b870fca1fa44af86d106f20ea44ad80af129e0d245bb8cdd12ae0ad454a806300be0b740e4820496ef000c4a5834912b6018c02f8b7705ba08140db81c91b92255a5bbc0610006252c1a48e23012e22b46378956915b0ad454a4849869217040458e60815f0c644c38333051e343c85d80ae885b050c4bf8319130e155c3f286d1085a253c67f8953170e36844af442d8632261c32387e906f200cc0a180350fca1c64368897f0aae000c4a58049008e00c4025884912ce22b47ec8c4b0ef21c843258457085a0ef49488b31a5261622456c84912ce1f94368800312960d246978c84909349a43f24397833200644208f550ae9050e1cb89770632261c597869b12c6018c032874d0f4a1b4465d864b180a193422b8967028616043da910e872f19bc1cb85b91092258a1cbc66f0632261c65d806500be22b44b187e50da20e5a563cc1509b522b618c89871976191c3f286d10c96301422b8b7712cd))) (q (q (ReplayFast.packedGroup 6 0x16bc606894b0ade000c4b98d0f0dfa1c1c4bd8cdd12fd343e00189731052199433586a503fe170c9434cdd9ba2115c0018973105233566c1800312e61a9434c89631cfa25da63ccdd108ae206c18c895b000625cc41487d11eb225ea18cc81b0746240a057cc79063202bc4b385ef0fc20de42f7800312e616bc2bb806f24e932fe04b8e0c98f3349c0258049008e3f6418c80af12ce17bc3e087c3130e25ec8d987e112be0de41fa8d3c86331f1c18c43c5870242ea0f0c3c5088502be65f80af03c200c404741e1815e000c4b9804b0092011c3e2896f0ad6162423a85c70b0902be0f0800312e606940258049008e32fc7ec80af12ee07840018973125a018c02f805518f201bc66a820f040a1a8c35281b7039225fc4b189570aae0c5c3bc82cb05e20bb41c3838d21293356188834b12be0e349494c7983c231e41a5895f248e012c0248047197e3f640578977000625cc8d985890b0a115c23a859712c625ac666c48d096218a46084c79815e25dc0f0800312e6018c030805f01de083c2cb85c10d4625ac4b1924712fe12342ab8c79096132fe0f0800312e606c415c8cbf1997022c663c34905c532fe001897303c206c405789771052252c2de9247198e19a43528cbe998f000c4b980af12ee491c4a585bd08ea32fe4b188290f8234244c387bb12ae354c4b54a9b800625cc34c88290096127454d4cbb8362324e1a282de98fb11d46c14ba18f721eda5bbc3d7240107864a780af12ee07844ab8c7503c2255c19081bd115a25aa598c23b046e079a456c483000625cc032805f091a258c23a84db0b8220be41c894a86330afc4ad41e1819e1eec68d40cf800625cc024804700961f0c3e287c712f625bc4ad856b05762f22057c00312e60124023804b0f82261c3dc87c30f8a1f1c4bd896f12b615ac70940038632261c41789570f7620a467880470092012c001894b019e018402f8b3101de165c18c8987015e078440d895f01ca025c4b58d4312de22b47ec8329103225fc4968055121615ac8d5859112ce182c5bb808100f22e8436886e30dca47a4426862b18f92e860258049008e22b47ec80031296033c030805f01de165c4968055121632ec2ba90b50c992dde001894b00c2033c02f8b3101ca25ac18c8987015e078440d895f01de165c04b85910c16011c024804b1a8625bc2b58967235622b47ec8329103225fc4968055121646242bb8faf0bda17c43158629050e2e848f44b318632261c05781e11036257c0258049008e22b47ec8329105e255c3dd80cf0006252c414806100be01bc5bb87b7197e2cc42b580ed12de25ac646c09718f7168c6a14b778576332c1654b318afa32fa456c319130e20bc4ab87bb019e02bc0f0881912fe000c4a58829182e0ad459887e3115a0b8c037808b12ce15e422b846712c625ac5bb924306120c2c69d88031897061c3644b7780ca017c04b80d1199a164a456cb3103c20c644c3882f12ae1eec41482b50f6e000c4a58c17019e02bc40c864700ca018402f8049008e012c01a82dd01ca03bc04b896b1a86164c4b784830ad622b42e1817f08fe137468e86aa966307844178957056a033c94d482f819e0c644c380af03c2206c4af8b3107920f2c4ad882f12a60ea491a82b703020b7a417c319130e02bc0f0881b12be20bc4a7831d05d2033c001894b00c2017c0238199059a01bc05c80e4966320bc4a78319130e02bc0f0881b12be0c7406780031296018402f8049008e012c5988fd903320bbc6a682cc96630c644c380af03c2206c4af831d103225fc417894f051e10941bc8429019e000c4a58c171d321fb4037808b0da2259c6d0862f0aed20be18c8987015e078440d895f063a2cc40db82ed105e256c06781e11896254c1d482b716ee0b7a625c319130e02bc0f0881b12be0f541e98b31036e0c74067881912fe000c4a5892d00c2017c02a890b05e2025c072806f23120b2c1bc838b083a3b945d64b31905e256c067806300be0124023804b040a064c59883c916ee3f640c091bf057e31aa5bbc19314f20782598c05f00c6033c1028193105e256c18c8987015e078440d895f063a000c4a5806105de025c072806f059a254c53cc3a924b520be18c8987015e078440d895f063a033c001894b00c6018402f8d4505da0bbc0db8097040a03940c98c3912a60b7492d40cf8632261c05781e11036257c40c897f0006252c031806100be0124023804b0622033c4ad8a7912ae0f2c17682ef036e025c598894f06923f6461c837b188e064c165915102d20824037806701ce312c4178b7712c5312e0578319130e078440c80031296191c4b380850b82218435488910cde070a598c9570622257c4968055121642ec14781b906f20df41bf8c4f0fda3b946d14a798006252c024804700960cf41a18fd9120a253a067c3110632261c05781e11036257c40c897f0006252c49680550092011c485804b14f2255c3dd833d06860aec2028fd9129e0664147906103ce25ec0db830f012e033c06b896b0b46350c4b7902f12ce330c6bd85930bfa182c03c88170eae25dc8d290a494f30d5c1888319130e02bc0f0881b12be20644bf86470006252c4968055006600d453c895306920ea44a787ed051e1b4438c87810ef6320435985250aaa313c59892b7095a06f441f8bcf803607aa598c319130e) (ReplayFast.packedGroup 6 0xa3c6208d3b165e417c3354c418da207bc6be877a965f0ad417182e5067a0de447f894a817f25ac4b382b5000625cc06789631052019402f804b18820cf419d85c5129e02fc27184e1130e115c24184a103562cbc2ba858f0cce25fc3148da29883259c0018973181706ac0018973105219a482f82e291f7000c4b98829015e17bc36892711ba115360d58dce89670e340f0c3130591033e4b58c0b1306346c47d8d27000625cc032806318821e8c34a8977091a19e42dc8c0b1306033c4af800312e623ec0318d2700ca31043d186a3129e1a544bb833303c2115c24684b1155612cc2a680af0a0e1dbc13381bd03c6255c3dd8d1921de379c8a38163027a10a2620cca311f5302e47d8d27181623ec6938c4124ca1fb2620c00312e623ec024804700963f64620869512ee35344b54ce5837a4802620c00312e623ec69388290cce064c067895f11f60ca46938953994e0b2247dc95311f6033c6208c67904a1f92620c98312a6346a54dc8250fcd254e47d895312f62a6c4bb897f0b72155c0f084571f7e25aa54dc1e1094620a402580350eae1b1c364847909ee15ac631495391f625fc1f589830fda25fc47d89530dae1b642dc800312e6033c4af855703c2115c4148049008e012c1bc8a9b12ee1ee4620894f0d32199c84981931fb246fc4ab81d11cba12c2620c92d00aa242c1479091066610ac39487271653058c6334a9b9cfa25aa4a9c97f0aae254c57b897692a725fc1f58983000625cc0248047009625ac4a986991536253c5948fd891f725fc0f0800312e61b440f7865d12f623ec4a9c4a3009625ac24e89529537128c3dc8ce51536253a4a9c557105239f44bb87b91b0e1a2247dcd21130d0fae36a80ae819f078422b800312e6012c2dc80cf12a636646208983015e1b446f282b907d625fc2ab86d512f612c44b5848d12ee1d5c56f856b11f50fae06789531882260c05786d11b320194031881d0f4a0fac3a38ec29bcb31044c185b903c2115c8b38966988331046ccc987019e254c66dccdb000625cc1d98cf5964a30d2067c0cf130631044c38d211306261c3f683a319e934863688d2703de25fc7a6897a9883000c4b985b903c2115c4148b411a4e1974620897f0e42155c258848303de25ec39189770f721a22620c6d11a4e322c4bf40cf80ca018c05786d11a36033c4bf881d1a41033e05786d10b72078422b84a31052012c01a85570daa25ec25880cf0e421b24363847909ee15ac6318c4112ed318e0c68ade819f02bc06787d91a21033e05786d512f61ba437385570b72078422b877f18c60e542fa91730c72259c08a82cb062e255c3dd80ce98c7155c2dc81e108ae12c4295892d00aa242c6138d9918c612b26ccc483000625cc414828504ba253c33a89770d321ee48f14d5980e20b32687c32922fd07860f0896a984b005c19881ec83c320a4001897303c219940f7897b1a1e25dc2518c251052000c4b986690f7220a4025849d1a8b05fc3474d0f83c2000c4b988290cca349c0f7897f1cfa25ea0f0c96b0946000c4b9882903c21a6434a897f1a1e197c6a2897b1ab2261c24285c303060604364867d25493566414875719a935160c9894f0aae128c4148049008e012c69d8fd9065a05fc24e87c9130e1ee4349872121221de44af86d51306206c8bd4d3b800606ac4b94ce5815e33944c14d0f83c2000c4b98699129e1a544bf896b105200cc01a866b0da207bc4bd871b1652254c672c5571b423d344af8b87130d2ca62ab85a1125a015419687790e421c943948727130e36843dc895f1036204440783c907f617f44ab8ce50c6e2b9c17781351fed07864b5800312e620a44bb8d3b12fe078473e897b0cd607be00189730da21bf468741e19a76128c357897712d616840018973036207bc0ff8b2903c235144c341e1809601240238fd9062e255c194895f00c6018401980311b560fec6b981e0965325ac4bb8d3b12fe012c0248047000625cc25186af03623f6473e897b03fe07bc0c98d4d130e35644ab8d7312b630e4594895f1812260a6b9c7bb057610141834d59809601240238fd900c601848df83791aa6260c594838d12b6257c1fa84429aa7000c59289729a7725ac4bb848d000625cc3518d3b12ae31d44a74d3b9a4e000c4b986a312d625dc4148049008e012c69d8d4d130e354c7ec866b0326060c0c08d59192a260a6accb2912b63c4c8464d53800625cc69388291ab535362d08d458c12304269dc94f000625cc414832d1ab6254a693c00312e61b443838d0f815e260a66ec8250fca336a66ac1810d9131e60d286ae981b012c02480471fb216bc56c856f000625cc0578983105230346e8894b08ae349c4bf8d3b130e31e466e895f0f5a343c37e897b19aa000c4b98829129e0a3c640877b12c61c8439189770d2e3dca687cd0f129e0a3c640877b1a66258a69dc003125a242c8da91ff0c12155c8f38f0899bb02bc4c1804b0092011c7ec85af181a252c693897f1ba2115c63c895f19ba02bc4c1800312e620a44a7828f19021dec4b187211a661bf44bd872312ee1ee45d0869703121a2a699c721000625cc41486650cd61a5c0c089770d9235f2693cdd108ae15bc001897310521c1c33286950d4225dc2e1927e9a3b16bc02a890b051e368464081ed21ce4a8266ecdd108ae012c02480471fb2)) (q (ReplayFast.packedGroup 6 0xc40258049008e02fc7ec89670b5e106c1a68579250e48f2018c95f0096012402380bf1fb2033c4b1800312e620a401980350062253c35280af12ce11d459f92550b820fac33485970906252c69381ef03260cbc4bd871b0f9241444c38589103601bc5e640af800625cc06789630062253c352895f0096012402380bf1fb2018c02f80af13060c644bf814306220c5c6d5820d12ae261c0db81d11bde25da0a1c95f000625cc06789630062253c35280af130616bc0258049008e02fc7ec882900c6017c0a18193041e19a41a584571522252a0a1c04b0092011c05f8fd9000625cc16483790fd22c9440d8c98815f16bc0018973019e258c352804b0092011c05f8fd900c6018402f80af0bde1b440a1844112ae240c4a5834b041e08340c981b7059a01bc1018e229207012c0248047017e3f64001897300fe33ac2bd819308ae19b2220c04b0092011c05f8fd90f8e256c0018973019e258c352806300be0cfc2208c1a828717bc0258049008e02fc7ec85af000625cc06789630d4a0194031805f06220c5c106895703a2305460940318062050c4c188fb815e1b441f589670bde16bc0018973105222b669c866487d7033c4b1800312e620a45cd414392be050c4ad81dd07d62d040f78d8887d702fc81e431980ca018c693881f0f51050e4af8319130e0e8c6a98c34806302fc0ee895f000625cc0188987207a256c3e08983074633d2018c031000625cc06789630096012402380bf1fb20cb434b897703ba257c496806300c2017c02a890b07d6255c1a881bd05e20bb404b83c9027a050c4c1881b063211244ad83791e720f74165806f00ce039c8e7859712ce25ac0408f91214a181c2c74143800625cc06789630d4225fc0258049008e02fc7ec832d0d2e25dc4af803107d6255c0de82f105da04f449680550f8e050a1f5c00312e6033c4b186a112fe012c0248047017e3f64196805512160fec3dd8341129622b44c180af07d61ba472587c70dce25ec4ad884d057623ec21c8d3c91f7000c4b980cf12c6012c0248047017e3f64196869712ee24b4485890310220de4390907d106219cc249896a915b1eec1fd800312e6033c4b186970d420124025881b0fca20440f78768828739346744031800625cc06789630d4225fc0258049008e02fc7ec832d0d2e25dc4af80310286259c23a896b016623ec4568957181625ec1f587c9130630244c34c0b857a000c4b980cf12c61a5c35088290092012c0f7866b030205fc18587bb251923ee0018973019e258c23a869712ee1a844bf872312f607bc6994143800625cc06789630d2e050a417c5ef19c1050e2b7894b0b7a012c0248047017e3f64067896300ca017c25085c5016633f46ba403192ee011c05f806100be00c42428967012a050c0728097017225ac70682bd130e0fec3dd8307036e20ae41590ee890b033c4b1800312e6019402f804b08ea17046d44143817e018402f80310ade02540728097028502fe05f882f129e1214199895e890b23ec04b896b090a305c2c848fb817e20bc4a7832112ae46e44ad8b990f9a261a417c0bf0622033c4b1800312e6018c02f81b10d4a083a242c0bf019e258c00189730c12261c6d58983015e1b4424286a5129e0c846058956890b000c4b98829248102fe242800312e6033c4b186a112fe1a5c4bb8829191e1c8c4bd81ef017e11d46ad40bf92d6323c39080bf12be12140018973019e258c350897f11f61a5c4bb872312f620a40f786c90d4a253c6058957037a334c1a3882e99a7000c4b980cf12c620a40c681ab0a9a19ac2668cd6991f02fc4af8485000625cc067896311f61a5c4bb86a5129e302c6748956981746e419c895b1812334a597c33907f60c1a456c1bd115a19ea47dccdb130d121605f895f182e033c4b1800312e625ac47d8987090a2cbc23a89670b8a0ae41a38c0a965f000c4b98829165e199247dc96b017e257c5c388fb13050f1603782e0817f25ac05f8957000625cc067896310520f146478983015e1f0436889870f7225dc47d86a50d42253c4bf828f037a079c0c9866b08ae11d44b38ca38bde3742647c3c50f5e02fc4ab8c17000625cc4148c8f1946259c68c84570af201bc68d866705ca07bc1d48d8a9a37000c4b981b10cc6253c3f683790752256c3e690bb130e32544bf4d19800625cc41486650cd2349c0f781b112fe25ec4a787c9051e261c62087b912ed328e64783c50f5a02fc4ab8c17000625cc067896308ea2cfc2c485c100de252c5f0c16b23310f161e28ca312cd0f161e28983191e000c4b9882917c202fc4ab8c17078a260c647800312e620a4024803308ae15e415c806f0356199c17281ef0752256c11583cb17da0642647c0bf12ae000c4b980cf12c61a943508697129e25fc4bb828f18821fb41bc83a92176256a1e2c0bf12ae000c4b980cf12c620a405786d111f61a943508697129e25fc4bb828f078a06f40f3895b03260adc64792510cd523ee05786d1019e258c00189731052199447d847512cd02fe60b80bf1947000c4b980cf12c611d44148ca31a7619aa651c00312e6033c4b184751052349c4bf81ab0cd21a9434b894f12ee0a3c6204b2f83de30d205fc0bf130602bc36889670bde000c4b988290aea34ec7c740bf92ce000c4b980cf12c620a405f86a50d421a5c4a7897f12ee) (q (ReplayFast.packedGroup 6 0x3b2e3e28a589d631f043e58a569d1f29cc3e08a749cbb08a41ba4e4b851a40ea712c7ab10121b1a709cb3b1bfb0f2c6fcc31d1aa9379600187470c8a3b1a6d8ca050fa629526d5c00324361f926d4c53b09ed368e08085d89b332b0c416807701ee01b26c6c1a51d99362e3b188169b1305340834d878f92276a6bec1571a7535e634a868a9aeb1f2c4ed4d638b6636326a9c6970d1534fe081837492171a9c4854d3d8646270a69dc14f0bb134e63e789d49a67007c1024d298fa62712693c72f0ef534860ce81c11122221a68ec7d113a9346e3e889c49a3306f40ce4cfd8f8e276267ac38f051a109266ec391252a1f8266dcc2721ae12b266bc4d909ba334e00f85c4995b1f0c4ea4c998ea6203a647ccc1061d31963e689c498831f244ea4c358a663f7a60dc7c113b5305e12182aa982b058c80e4c138396082a606c1d90d15302e0bf90d503693026128836e959b000c2798103159a00f25e6c73519d12e2e2cc85ff0c612cfe50289ff11f626aa563c9ff033226aa55bc153081d2a6e50286e113fd16b623385ad1ac5261e51b89d3142a49bc4ce498393ae47d44e9497f8bae25ee29985110ac925de1e085d692e70734183496b84221b3a4b3c40b0ebe20424b1c27d0ed1257e1898ae692b7128472c495784de08324a7c1531629252e0c98e62925b007c107490b803e0832481c27b00911966163865891f71b8467f4829865641223b3c31515cd1d9636f90aa8d23000c092803c8d1b1a4434646ef8eca01443b34659800e1bba2b8cf0b1dfd1216004919e8883002455b43eb80264292192c0111e8d0c6602c8ff685f31ecc74742d392463d2a101c3251b6107be3849074838b16b479e40cf88a63bf205fc013210102be3218eca80cb191469440638eae46ea030c4512115017e15d908c80ab19648e9405389be14d4271404b838a01260018052808f000c5c54035803607b2019c5af22cd00c651e8a771c1a292a001c031083602fc0678963000625cc41480350d4a1a8434b894f1de225fc4bb828f1882011c4ab81bd03ce064c335845708ea133401940478062000c4b980cf12c600d4350897f0d2e25dc352894f051e012c0248047017e3f6462080551296319447f4055800625cc0678963006a1a5c02a848512cd01560018973019e258c01a896b00aa261c3dd80310d4225fc34b89770d4a253c147804b0092011c05f8fd9188220a402f84cd0cd6064c0c18c3902fe256c20280af061d017e4b5856f000625cc0678963006a168c02a89870f7600c405f86a112fe1a9434b8977129e018402f928700c601bc073809705f2330c2c990ef1a7e1c8422b90910c5215d2031c96b000625cc06789630b461a5c032805f0af2115c56340558062000c4b980cf12c600d4350897f0d2e25dc352894f051e106c62087ef19b900d6018804b0092011c05f8fd90652015401a80310096012402380bf1fb2033c4b1800312e620a40318967167e49541f58597090607bc4bd8c390f9241444ad89870576050e3dd87b6815f025c06b8e0d130e05fc6b9406380c623ec4c1800312e620a4057897f1a4e080c33240af8096012402380bf1fb20154164876f00c600d4018841b0096012402380bf1fb2000c4b9882906f6256c15d81430f6e02bc0d2817f01760d548fd414391f6260c0188379006a106c3dd80b7904a1fa2057c04b0092011c05f8fd9006200d41bd895b057623ec4c1838907160de43b7806300aa106c0018973034a06044a7908d1a3a1b4454d40638062012c0248047017e3f6402a803511f6260c20d800312e620a4031805f0cce1b446938c3912fe0af44ad8f79059233ac1bc83890fd220948468187041234744a74055800625cc06789631052064c334847512ce00c40258049008e02fc7ec8f79000625cc06789631052064c334847512ce115c2d785750096012402380bf1fb2000c4b980cf12c620a40c9866908ea259c2d7845712d615e41638829000625cc0c986690096012402380bf1fb2033c4b1847512ce00c43338d2712fe16bc60385ed006a015448580af187e10ac426828f224902be0258049008e02fc7ec807905d200c4496890b02c618ac2c78571090621b464f882d092625da01ac8fb130600c420d804b0092011c05f8fd9000625cc414806300c2017c4ab8313006a165c05b89671ef202bc05d896b18a2050c22b85791ba201bc2f682030cce1b44693897f05a60b1c18c862b0c5e330c04b80e5069a08240db920108421e0218cc0311bb64a0c21542d38096012402380bf1fb200c41898c511ef224b4031805f00aa242c16483891a3a3d544a78209036e48041e9841f1bb62a7a101c04b0092011c05f8fd9000625cc0c9866312a5050e0258049008e02fc7ec895700620c4c01a8597019e258c05b896712d631447bc800312e620a4496806500be015448586690cca13740c986d11a4e120c1648c0d12fe163c1c485ed1eaa181c3159283153e0f4c21440b78062012c0248047017e3f644ab8313006a165c0678963000625cc414847524aa19a4241819320a240c416640af806202fc4a5804b0092011c7ec8957062600d42cb800312e620a403f8ceb032632b433440358096012402380bf1fb2255c47d8983019e258c001897300ca017c2718b3f08ae259c2d7803512d60b4c05b8d74806b033c6bc89628067) (ReplayFast.packedGroup 6 0xcfc92f52c787de0dc2962c34324bd4b0e7698448a5832d443f552bf8da632e295ec54502ae09f402452b9a1520a240f643f787f20fdc024407380e612123a8c75b0eb201223a7c74f0ea2012295bc88b10994ad63a6881d10294a9615a833b1bd94a8e15a833b24bd4a8636a877aa5370dfc80e5295876205da949c4ad252320fc00e51f58eaa47d2946c20d0416092c15752878eba205a4b9c2b5067625ca941ca2d0f8628a26b7c3371add49fe3e389fa9bbf0aac6ef527d8ec21d8c0245271904e203a64ec5af193949be01285c301d549b613682aca0b3439c82c526987fe2042932cdc323ea2042931c08705c149861d48ba505c2021c5c2525f83a21ef418543af87620ebc01e5251a4a2176292ac56b16ae49462eb810309e600f2923c1870d9d21561d58854a48748f44c8831d131948f619a832313bd48ee4cf8335142d48be3e887cf13f948b60e491faa457064416f9229848e08aa63ec7b118f940fe147903ea443068c16f521d8fd21f9490dc70d21153ca63458f290d1d47d63a98048a3db008426d51eb844a01228f4c3fd0091478e52691e18f92291a8edc3c907962794183833b067a26cc79a8996a3af069c1dc82e4959715ac5208acb233b1f4c4fd514f830e08ac0288ecd229b1a4c34586970939443e3d68ecf8ec62042708c1d703921aba5eccbd907720eec7674bd99db22e0e5b487ec959715ac5208acb17b12b3e1ba814f02112b2e2b58a410f6a2b2c567914d06dd2b3e5678a431706443c3da856b1596453c01e83c9080a0fd44f28a0f1c22064c0d589cd226a07841c68a4a9c2315ac52087b50f6245347084ed98f6a02341724e1186ea064409281b723392b2e5678a431706443c3da87b106f23d9c4e68e11079210141b083f513ca283c0f08acb240138465678a431706443c2b58a410f6a1eb43d88e11075a475a708c70b007a06a41238f6d03220ddc52281b71db23842887c56b0f6a1eb43d8803900763b440c9817f030206ac88789cd06f246fc4f28405061e46341bb4b838ad629045c191d78f8a292a8cec2e5240227328a7c037043a443e1b7837508120422779c3a1073e00f25c1cef314922b3c521910f0ad61ed43d687b1229e43e45078b83032605fc0d281ab13662734147919d0fda0de41d6842511fe07841e4899713ca0ddc18780b10211467636886fd0cbe1dec52387210e461a2c5224b838f6a453c87c8a0f0f5a1ec40c891bb0da21bf45b4919d1706291c1d685570e421c8c1ba836f144229140a7840723ab1a5c02551bb8f6219ac23b91b98fda467e1d683ab0079467636886fd1b422e0c52389b30e46072c522517f8fd21f941d68b68a29f1eb43d88229030208740c38a471d9e0eb43f687e90da2206c5078b830e421c8c522868b0d321a5c4d98f1d14412e0e3d887790ef6155c1478a2113661a945c14ef38ad62f645204ecf8f6200f45b48ece959f15ac5208acf17b31f2c5264acfa2fe292c89a917f1496453c2b587b50f5a1ec45248acf0da21b4c52386c900ca1c843af875d1de62f640248675100606dc1b78377246a06441bc814d139a064c18791bf13c92b3e524914f0f6a45fc52590f9141e15ac520893d123a1eb4567836f06ee48d41bc83ad075603c44e6803d1db2042440b81310e421de43bd8557051a0a1c510901d08e205a42f3812100de01ec2c585c1132d2b3e8a7840513ca0f243da910f0f622b3a8c4cacb05d945fe2b5917b8f8a29028a7c56b1482453611491478f9e291a89ac8192135449616f8d0305c9444e3d687b10ec2205c2a08692a21f444c4f28317221e2732889c3110f6a1eb488989cd065a0ca44d98a0f03920fbc183511386221ed43d69113060e47ec1f7808b141e2a5419989b2a2270c440bf81c9176e26cc1998a0ea21f0c4418e8323141e265c1ce9220a1d3274c51b89b9133a212451350d5847e497a854c23b226942962e0858108e21614348822d1f8627440448457138a042c0838eb50826013c2eb8e7b0c8a2aa410f87ed0d920de41da89c70e4219144a889110f9a276c3a387fb0eae275c3db89d3057a270c327831d11fa0f2c0ce8427111a05a47b588509e070c441718eee8007000c78150a3800648a2850c003245d426e001921ca12b000c915508d80064282845c00321452da60018b68a113000c854508180064222209c00308253d8e0018f629da3000c7684f0580063c12764c0031d9137fe0018dfe9d8f000c763470b80061c2a6eec0031bb938060018e0095bb000c56e4db9800636e25c2c00317092d4e0018b5296a3000c5a84b7d80062df258dc00316352c460018b10963f000c58f402180060082011c00300452c560018b14807b000c01e4ad180062b42554c00315512b560018ad4a0ef0b24166864f0236142c42650758336193411f82c8a0bf1a6c3a7905589361a32828c74d0f7222fc344849b008d2a563da8a949aa3169c6a840f5909a03d442c503b824e0422818c32720f93fde12982e49f4b20447cec903061d3e3e00181b1212619a428d92289ee729d41eb8a189ecf000c9164f59810e0d1c74c4f4b8b4615dc3198fcd022a02f40b6808310c622027a3c631206e415279ec7c513693c4e0018aa90d913bfe00183ad07560d8c01e84f30bb5253e00187bd06161a3c4a7868a95c3055c5704efd87ae1fe2772ceb114ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x198431f830100a2013c1e4861b196a175c08387b5007200dc09381230fda11e426684d10976132434b86a50d42151c3ae822b0322076c17f82f707f603b47618a73137e286c81f89a2a6f717bc51a4db38602014402783c108fe00e40838cb5082a115c2ed854519f24d743f684310fc932d630d85da8d074d7c99b430180a20afc6d98683216215ac1b68cb50c7e1984351869503221edc18081daa6e329745218a5b144a32462468c90a6b7193c75789d51d7706644dd4cb58d0642c41b187ed26b614f403284571b6632d475d535f8f824d7a9b6c34724194d6e6d9868321620d8c65a856b0bae13d422b87ed1d774db475d8a769d73297439a8a5a996b42c4081856b009e4df4277847b099a13443538405007a0fd40bc85851a0648fc7f681a721411a0e6d982bf00a2013c1e48457196a18fc35086610d461a5423c80390a26019475c86830bfa4d6c5d28b7d0fda025420b837906c2064417f82f724de4dcc50e89a51de23f6a9adca7b266e4dfc9a58a2d1832292a99bca7722ce28fa341cdb3196a3ae435084790a26019434a86610c7e0afc22b93370bb61a0c1b6872126b606429b6d34b26bd4d6e0db936d26b64dfa9b6d35514ed3ae6350861b0ea61a0a65acdb3057e014422b847f078211f401c803b0a2e019426684d10d361a9c65a87b126fa3ae42a285d126da06d40c08ba506ea0e74866536d8a8a0afc028937b0fda4db49b8537b857e0f241bc83610322076c17f83ef05ee42bc86680ed174a4cbc9b9c7c9142e275473a899ea65f4dcc4ed4eb99b660f049be845708fe00e401d851708fa1a6c3538cb50f62019499b85db265e0db41b187211d72064c9bd4eb9857e4db40c881b71d7219d49bfc7c114d13ae675c8a76a6fb186c3a9932e996b01942ee85d706c6186c2a28cb4a6f74d2c9bcc64f14c14dde67d89baa6eb26e467d8a5aa6e7270467d8a62996b0afc02887ed219a0fbc9b887bf196a4db29b8d34b26d5433615590cca6df1edc0c883010f7d3ae64e08a631d7233fc4ed536d80a2013c16f82e50122420c19e8416a6d729844df8cfb13b14da653b860914954d9e3048a42a6cb1824522536394ea1824524535b95b619ec514848d148d4d5e533848d14554d569ad8a4ca6971f0498ec7c314e136ce6d982bf009e4d2c31f866126aa42c42b5847508ee0db41b181030f6e064401e86811c224c7412b82a30d5d4d566d9845726aa14f4032935126b94d569a58db308ae4cdc9aa84bb09921a5c9ab84f526bb4d749b0ca7726bf1f24537535d9dc61f049adcca3147d4d5e03286ef8dde151a9aac6610c7e36cc15f84790d06144c03285db0dde0db433f8190a69736cc9a590b106c64d5c27a87ed08ae4d529acc9bd14be33fc4eb5357a69642c41b187ed1b66115c0329355a65a1f0475d53538d0206429a5cdb308ae0f04032934b26a31fb43f283a310494d3e5398a6f196229829a5d34b26594d3616f82e5069202429a5ca7b22ce4d2651a8a3915fa28ea9a3ca4314924d1657e8a46a687267c57e899a9b67186c99b8db2a6834d042cc85a513294d0651885b1132d4cde6e984ef2371374e2ed83630fd92f2e3dc8643179536ce15f93370c7e19846d990b10ad611d423b836d06c6040c5d086af032200f40f982569b674cdc330863f0c36101415f8051009e36cc5c68dd30d4a076c0c8836d0bb6176429f91029ba7198431f83f5080a0afc1e484790d5e00e428980650bb60db41b180b9032206dc0fb81f905be02546e9533f94e64cf65258a2d14d239f4537533b941e28645058a151cfa285a99cc9d3139a275c4ea8e7d1391374e2e180eb2672374c50d89f11496257c4d14dd3a4860bb44f089ef13da374c4f55339995a2762341c6610c7e0afc23c85130a2e176c2a3836d093e1a0c0c853378c364cdc1b185db21620f0299bc61b1b662e3435586a9266a186c15f90b10ad611c41b681030bae00f429f81a1101e095c3d581f303214cd622b83c100ca4cce9968e9526631f0c3258a5c971b1ee45c6532f8bae15ac23f847d0a2e12ec2a3532d94e629bc57e8a60a657275c4ea8afd13a14ca61d6803ca64f040c0968374a64b2a8c1765323807a13cc7635321856e1b2437c8add1a7f3d9c69f531f82a605341bb531d84f2105a98dc14d01714c663508b9aa62f0f741ef8a9ea62b06c41a282e6a62706ec988c7390ce948c6154869d0419450e15b9142966f06f433a852d24620bc41768e21092e04f459b530f8ad642c473d85dca61b15ac3f487e50dfa2da4093812d2162177473d8588a6171d243a58048a6131e943cf826b04861a8c1555263807a0ebc93153078346304a982c63b0d32069458e4bf98ef22fe4258512982d205ac894530391460a42980c8b907d94bfe08a8318982b305421452fd8d261a3431d86b0a5f718ec34c868a9e770ccc79d52f98f8e277297bc3c109b94bd640c921ca3ab18ec8ea52f381620d52978d13f14413ab64df89a31d5a29ca977c40b25db103402452eb820a0122974c38b08554b9e1a08304a3271d548c952e5915630a2971c1cd061d4b860e68304a5bf16240688580a5bb0d0c96a50558d3e415296dc29d04094b667cd899ca5af16dc83550558ec2415296ac40d25a702c418252d1871a109a967c343004a039a966c4010806012254cc63b15314b2e465884ca593) (ReplayFast.packedGroup 6 0x27a418b89d0a89f0aec6b4544d94c629d469a8a76a2d7287453b89db22d62692a25c6a30d4e11eaa24c609148d511e54287c927fd51163228ceca8870afc5d04e6d8c361d74736540d856e5032a20ca4d287f1f04525543d8f86285aa1dc72319713e9e3e38fa6a8731f1c4fc54378f8e509aa1ac3ff009150ce1908ae4a8631eec5b0542f93f21f3451f542d8f9228faa15c2e505be0cf4048542986764f92a13c57513f14e4e15a9392a84b206c5a95423867a0b7aa10c33d27c9507e75193f89cd3087c02486451cd14f6e9ed89fea83b0e1c1c089c6a83727c45348ae5137d50663e389fea82f0ebc170541583a21a4aa09c5a3149550462ba8a34a81f28f46e88a4aa81b3d9c172540b8d8e1b2c3d8836d0bb950265538048a80f15ac2eb85d9206a106499e54058596276aa01c9ff0f8e2982a00ca71145e29d45358e7d149932465378a4b14d232445164d6d945e27045358a4d1ada26929ffca29137629945238d6d133d4ff650487c714ed4c7698e8a769f673ecc4ed53fb8a2611e29fccfa7140d47be4f291ef13654fde1d782e49f8f1f344fd4d6d891a35b2486cfc712193ab67568a2ca7eb29c436a8a74a7e727ec73c898ea7e340f450453ef86f6301a9f6c7c9142d4fae028840ea7d306f45ca53e78c9627a29f2c2b505c54f8e56389c4a7c30c5c16553df93e22764525876713454f764f9831713b54f6e4e28ac70c9d4f6625d849ca7af1f1c50253d5940627fc57e8a04a7a70d2417053d18992145c2b153cf8f9228a45328c19148d4126824899e951f29fc54753cd856a0a529e3d3c727971f349e4c7c914054f1e7af8a08a78b064c10253bd88ae4cca9d5ca290b6628e2240c4c90a2e12029d2c1930c9d0c3601c803b07850c0625d847c83e707cc18693c100924ef41804dd394260e344e8430186020c3498783630fda07cc9e093a4860307cc18693c1009209d413e856b1ba618fc330847508ee1b2473d930f0bae0c0409387ed008e012413a863f03221ebc13e86c9275609bc13e88050ac612743d280af27873b0c99f53c182ae4efe0a78b56a7770a3c5094e959d2a4eec5304dd39ba64ef632293ac9ba70134186856b261e041c20c8039267a11ea186c1f3061a374c31f86611d724ef4024810502ae176c73d84f3045211e436486970d421db29dec2bf04f24ece11181909d73101c20480489ba70c340f9845708fe0f0423e803b00ca374c0ab8049008e101c9d98eb8a77729bc3698a729d73055c02484070446011c2fe8065057e0f249db8ba5277606440c981b50d4e4ee43278eb90ff14eee3d887ed06c617729dcca6314e22bf453a53b780ca4e2a9d9c223057e190c34f8191036a2e949c54dd380ca374c2ed8105274b0124203938aa7331f2452e538ba6964d82186c30d0f62195c23f83c100724dbe7b085d6861b07cc9b784d1099a115c9d286610d2e1a9423986a1273239ec9d6804902ae4eb4024814f0bb229ec9d993b7061a4e549c553b794f60fe441287e527154ece3da93ad009205240a983c925de0ffc0ed8191043e1b1401e9103104e1fb48458379025a47c407392d99de20b2c96c93b300fe4ed64f18ae513614ece4c48ae513194ec64fc8c07131d4eb613e82750d914e6618093ad02ae4af402480470d8e09d40c887b5057a177409387ed27314ebe4e089db065a27045358ae513e54eb62ed81010092011c13a81910f6a175a9d2c1f326de132422b847f0782105401c8049020e09f42ed86c7274a189a9d5cea326c14ea62d78a3ea74b041c2ed804904de09f440287a50fca4cca9b7c47d08f218fc33080390a260c06180841582ae053c2ed43018092011c08382750bba1ed40c841f3860210540f984cd009e15ac85885850833049408341f3809e0c0402881f308320af420a856b274a18fc33093a7275214f42a286c726dd4ea62b5884b0ad6013c02884190c7e4e9c15e936fa162041c01b822b26dd4e9e15e8d68a74b013c180841508f600e408390b0a747068c0c853a1949a29ac5ca8a2e83e710542b5830100a2013c30d8aa70bae42c4277853b0a7e041c01b8125024e048c11587ed03e64cf626685849b67192c4ff41f38ad6115c23d863f0cc216142cb8db326ba1abc0f987af03120af4407840f086a10cc102801527363b0c99e539b94ce28ac59a8a4883e71edc0c887bb0ffe07dc0f9844d081d4d763dc869303121eda6d9c63f0d461a5434187af057a203c40e840e8d071edc0c887bb03b510561808051009e115c6d9863f0cc21a0c27784f50a7e14f423c84cd09a21a5c35286a127364d7420a539f9d86281c3e88a6ea7370f249cd87ed21162d0420782bd245206440db82ff05ee2f749ce92d9157e285c4ea89bb1e56280a96cca01142a4b644e9539d940a28644eb8f9b13414e6e93893999d864e5e5398a6f137e27c4534938f8e4633a29c2ca3b13ae2a444d052718f760fec938538194722b6c51b4683860236cc02780512702106420a86610c7e115c341938f0a8a1b1c9c2847326bb4d749cacb510fd94e4e1d7939186720b7a9c2c2bd08f238449c2538f809e115c2ed8107024e1fb49c6ca7b27174cdc9c4cea3270f1f345035385832200ec1154683809e0c040289381082a36cc31f84570d422df423c80390076041c2ed854514f64c8c34153839452304452353819b66)) (q (ReplayFast.packedGroup 6 0x27b473e89e4a7371d1c40a4b35802a4e6ca7a8a6914962cd451654f5950a1f1c5d489f69f7f27844f285571f7d34b60938d2ca9e70d3407254f193f6279450783cb23dd53be4f08c1113d53efe4f08fbf13d5530e0918106a84f07cca1387ad273e4584a6154ed812e53ae3da87ad29d3074c18754e5946e28c460c8a1ea9c71ed47665427a73e2a9ca719427100e525a8e0c12d2381509e55394270ff6525aa71d39f154e538ca6c94e4a9cf459c4e554e5954e07cc7b08816a9c72a9c0f98f61102150dea1c85ef286d53462f78a30a84f2a9c0f988151ec31d7c0244e93a7f6532c0244bc19cf6512c30d881496f32f045bc8e930f6215ac3f287ed08fe11f41e08379007213342688f61009e0134a6886c7284e20943b683b3087210fc34f809501de40f4a70d3b11389509e7b0804d16f23a4c3d8856b078253443668181030e0844363847f08fa134427e87ed06f20c043da87ad178207cc22b861d29522d042ed86ab1baa472c078949103ba0b041028311069229ec486872129c225644ff89f9140a509c2f894dea9c30d7ca6b94db29ba416ca6f945713d1537e327864b0dca4ade95b819ca9bb28641e589eea9af535c4f154db8af204742ba54d19d2615ac23f8f610f6a1eb43d88bc1278e013401d822b009e07cc22b861d102e1da433f8191032653449ea53bba77626daa68c64f0fa229727b0ce930ad611fc01c83c10f623d8436394cd0d9952ae19d947e9ec32f0422b8f6116f23a4c2b583c108fe00e408385db0bfa11f426884cd0fda0de43f283010f6a1eb45e081f308ae186c5a0880102f23754a5694ab01220b64a3f923ea9571aac53d93470b22025c0738d4127e652ac65e94d0a95b02bc0244e9396f22f04749804f1ff239ec27987ed16a21f944128b791d263fe41e09035099a40bc037804f1cf613cc3f6837909a2422c30e85d9028a05347f690a501da0c4416554a5814e0faa9f9d3f313b93a4ea568b791782529435484cd1d2611c481787e5280e4e5420c8825216253664009496a9af0f2c50654d5941e39e44c854aba48627bc4f489df131a192c0b590d2a94b52b45e081f31cde5294a5586b1280e12eca5486269d2711fc1e080391d25514ea298a34a9a72a44a68c7d1133d52b65e08457295a3d867b093b8a99f27a44f68afd13dd52b65bc94610c3639ec2ee91c50fd94e363b180ae96f32f040f98457273e2de43d8856b08fe11f41e08039099a134436386cd2996533402781810ad61ed43d68a7b271a1aac3b6861d1026176c4138145029a52b404a8091068a03b2a56c0e7295a0d14171538d8ad61d5c9c654cd820e47ac2a285daa9971b1c13b86cca9930c5c197898ca98f1f344ff54c58f9a2812a5fc7cd14012de65e08b79297d529e10d94c496f32f049cf94a729561aa425d84c91cda2de430e94c2a98b071c0c853e193d24f844e854c380921d7ca4b54ada95a530651e89d91522268a5bccbc116f252fe22b94ad27f152f60d08190a977473c075834b02f152e6026876c95372a6c3f054b78ebe086c36454b5854606340d0818904ae10e410254b3832206dca58c67514d252be33a8d958f8e28025bcd39f0bb2175ca5394ab17821aa4266897708e213440f984570b0a501c6ca86910e421b1436181a116f21ebc0c881b7295a19d453454ada95a2a6e3e38a9aa95b1f1c6d94b79829a051431188131fda2de441354ab8d3e40d423d94710bba00e475a54a9a956397e3dc8e5ea94f4e7c5e086b10d56133425d94a508e207cc22b94a92956529c2c28623011a19f4a4954ab8c8239bc8ca861d1002018c3648273009152a69cf8bc10d621aac26694a508e2115c2c28d950cfa1d5c31194a7a7f240f454d89ff27c6194aa52c6411cde0f043668ff923d5528e02481cd060e0c3c1a180b2a943205ca2585d6a93f3a5422b9349265a192c9bd5485835a0b7aa35ca8f2655512e29f8e7a9ec31f349ea4bc1a8d62f04a4c948528961a9c01c85131ec251c2a4ec3d7084d52663d8856b252e0f047525485a8d652142668bc1252e2df43f68787293211c4817908b025a3e0c1de549b93ea0f5c4ee5499878233e25e0d46b08ae2f043d8856b07821b1c3a3938c97832f04a0f54978c8a47ac36454958202524e7c1803ca92305340c3830ea91f175ca3e85dca90b40d4356874519bd2f06a35874703e62a9ca4284c91782207440a87a50c3a305e15080489783521435384c9099a51ac3a38bc10f561b1c36484f3078216146ca87fd0f4a09ac60b4d958bb23e0c3484bc1a8d61d1c5e087b31b292f065e0946aa91b1064172548583e651aca4294710bfa522e542948729131f1c4fb89fb18322802a43ca4b14d2304451654858d3619048ca90351d4951aea3593c6a9071ed43d6830f060e520619e8ea0a8ff0c1c0e98048a8fb054420c547b8926163aa30c5d728c20f02a3cc5b913ed51de5168a6928eb2aac5254edb93d23b6c325547393fe0f445095471a06a175aa37ca0707a2286aa36c19913b151ae64a939ea8d30a843d254678c36519630e8048a8c70ebc9b68e0f0891506e50389bf13e2286c19083cb283551862eb940728bf013c73d545d831e01240c5875510221e6c13f545b806628e2a2cc819273d515e1e58a12a8ab5154395872514c95156533873514d9514e57e8a38a6934d246e89346a8a3) (ReplayFast.packedGroup 6 0x198447581f32a922e94aa38f6d00ca0adc32b869708f2198401c8c83221e4e2a9d9d3b30091443e3dc8ba1104e34ac409910f0ec25192aa3c66111d607ccaa48ba5056e551c35084790072320c98493b6a93b1f2450b949d13d9320e15b839d2106320a984d4f70d4211e428b86610cae23ac0f995510f6e175c403861b0ffa1e94984804904da0642aa8c7ad22ba186c2e88b0d0091553e3a39322aa9b1b1ca65876caa8f23ac0f99549174a551c22b8a7b00ca552e8b387c329f5551e33082b708e63d9caa35549856e144c1e08f670cc2551e1b78b7f281a08743484cfb93fe33ec4d55545aa3202ca753c0511d4d550e0ec8306aa8327bc4d48f2b13bd54fe9ab8a48aa7b15aca47930f1cf654ee0278418aa73285c4f68a6511fa26ea68fd4cb22c6347a59fcb3f138954de52d89b9142a24144e95535942a0f2c4f555339d2628daa68d4d1149554c62f78a729d2717bc53443b987723a4aa97c7d1147154b64d888fd13c550ae3e389f91ba227ea9d8ca0d1ba2283a8a7c0b100913a4e15a942a9acb1f1c6a6c9ab140233a44ee4ccd941e28546a68a0a96f328fc2d78a4d199a3742475c8eb278e453c7378b790d321a544758d650fca1fb4a9683790cae20949ca83b3076e10e428984771d2640f4a8c89c5012a49bc9d8514f96f223ac6b287e50fda54b432b952f0d46453c23b952b8fca54ac3f6552f8fca1fb4a9686610cae1abc3c38ea50d92144c9fd8247211615ac7688127025a17648178597207a27dc50085fd182227eaa96c4730d4254ae5a88824aa5304f454f5527820e176a8b3ca6f22ce28e2a2dd45b14dd324e1d78c92aa4b01bc172552394ea29c453589c1271e27caa90c2bd061d547e3e68a029f333e64504551d8f5a3fe2a8dca070bde27e2a81d503140554660aa814d0bb5545e3e689f8aa2b1f343e08a06aa1b3fe43d694912a1a0c3aa89c0890b09458e27a9162aa230a6412b550fa3d60642a86c1550bb5542e30489faaa13276c1948a1c9f173e2c50c5507856a0cec16f550593f21f1c51e54cd8c521dfa8a7d3fb08f21b1c36694cb00725334027876c9acb23aca0f4b35941a459c50d48eb96f207cc59a87ed192a23ac6b2914f238a378aa81c9f7140227ec73e8a04a9cb2814853c7d114d9378e2ec85dd0c3639ea6b2c8eb166a1f945538d650c3a53626b2c8eb16f22cd43f683790fca3254a1286610cae191c0f984570bb2397c2eb81270a26362401e908b045a091c12681071e2604c40a287210ff61edc15e81891bc61abc0ee90a701762a145408d6514ce28ac5558a489acb416c7df8d6513f6288448e8a45141e27342ab83cb22560b2c25882ed2957019c24584871545359682d8fbf14fe3594164819f111a211400c92d91752289a96cd0570cea2cec0df80449acb27246b289d2a14f008c1a782049bc7133426884750d4a38dc8f880e727624b64a6b94dd180e26344c490bb132123ae5bc8b350fca32543f694250cc207cc22b87ad0f6a15ac53d88eb1bc647147ed85fd0c3620049ec94ad214e11e43578dd5295653942bc94f500de331c9f987d1284d534e5228cbd1339509e5238cbd133d429e1bc8457099a13443528473211629ec85380b923e20d345ee938527e6534ca1350a7a14e53ac04b859129db1f444fd54eba9d60122853ca470b2253b40244fdb902e512c2ed4de38f5a2de4330865703e645846f186c70b9e205a6f1d4e3009123ae5bc8b350ad629ec3da87ad0fda0de464a94250cc2195c32381f308ae013430e914f2396205c3598e5f0e42540c23c86af27f613f46ea86cd0bb6061ca4888eb198e0d2403782050af2005450f8ba9147523ae16087d72486243447589fb1492283c4cb91db1fb523ae4758a2b134227bc9ab8de291d741cc7df88eb143e28dc853899491d715d447594370aae18a465e899291d715e4a6d883b11d6219c65e8fcd0105540e39086b3009a15ac3da87ad0fda0de43eb86610cae191c0f984570d4a11cc84594fd0d9a06442ea81b703b604c453d8ef12a0602c40ac815b02de53fc01e9057045a376ca82897d124e281451d89d71432536c7c883cd084d541677886752a01540e53d835517fe025ca818a31141e27348358996aa073bc448693850b22509c2ba88eb0c5250de3bf82390ef1509e4ca89b11e6a2832475d05b29b615d42f68629005e1de447586f2966b2de40f994270c3a53dc8a78e5f166a1eb43da856b102650dc40b5501942a49344dc54ff936629249268a0ea9cf292c5558a2ca86f01345bc86610cae115c53d8827286e1a9423994fd0322539c0ed54fd8d8a087c2ed94f9820200f2a73d3931b9a539aa1bca7b08ae53ec53d9436966b07cca13861d16f253dc8a78e5f009a198432b845721f6176428994950e421b1459a87af03221a0c0db86a5150a53e4a7dca7314d2292c6b28a2ca9f31f1c4fb8a0113f6123433d4b35a84e18742ec810121f6144c01e81f316f253dc8a7814d028a397c32b84570f6e204c31194f908ea2cd435754b5955627ea59aca85104e2cd4a5a54f988ae4fec04a84cd09a2039c74494e7a9823a24a7c94e7070e459c4fc54f98f8e53828a7c61d009a013c33086571cf6175c3d687b50ad6205c3b486970cfe11e40c8803b229d53de30e804f03e645743d690fb0bb2144c73d8747292953d64f089ef13d6))) (q (q (ReplayFast.packedGroup 6 0xeb4768919727f617747fc8369032206dc313805103b62a142e182fb06062f746b693ff15b64e047b689d2a72f0c0432b86610cfe1a8c9c5935391d607e415f87b729ee4d4c30d87fd27a255429a9c2bf0bae465c73d821d00a21a0a33fc8eb0cfe42ba8cbc5d70bb2144c081803ca0e727b41eb8a168cff23ac0fc8657057e1edc33083010cfa07cc22b8de30f76041433f85d70c361ff49d980490fca071c3578475272e1f0ca2d467f9bc6040c32b82bf0f6e1eec330864708ae144c73d803d00a2147c116821d0d021a0c1b781b703ba1a941bc839f27f653d4540933905e246fc165800f05da067c037813d110e16142cb9073095a0f4c134867514290c0647581f3060239bc8cb8481857e08a4024810506ed0c060fc88eb0cfa1204180869b0d3a11f423d930f007606d415f86430cfe1fb43db836926a519fe0fc848106021a6ca38867f27151b6e327864b0db64cd29dbca5d13aa26ec4f69375833246fa33fc69b206a1ee49be874d27b202bca33430183f223ac0f98301261e041433f90aea49b15042a28692a3c708741b783ab271519fe3dc94a10c364f64024876329590c0624081f911d619f423f847d07820c0401d869f1ff2175c0da867f215d3f6e15f8fdaa15f4d449c54fdb8c864ecc0ea80488cff1ee430d867f0f66510a33fc643276619fca56448183f223ac32b8481261e11dc081803d28864e2c5e6c3ab0fd91a0610e819089031a5c47581f90cae19849fd85dd28860afc3db868127161fb41b4819088f327bc83089a883f315ac3da88eb0cfa07cc22b81f908fe11f424083c1060200e401d84fd099a134404a8479249a1f943f6837907463f6c64a94990d4e1e1c0da8a7b265e3bc48f181052a32176c1bb85fd215e061c78580e72a1a24349b993992a8e20845e6864f0c96536c2bc90570b1e164411e806709262ae28f1c56b012a05e42b58a7b265e31042b587b50f5a4dd49db85470ba20ddc0c391e3012e0c3c07393992a8e518c548819913114ede3da87b12766527c0db939928c62b6c75d4fdb91d615ac0fc83c100ca23ac926935108ae19f43d687b503f211e4475924d0d561fb41d183790ad611fc01c809508fa13341e087b103e651947ed8a7b02f20ddc2e888170e424edc0c8819303fe35cc99594638c9e46fc4f453b78d5606dc0fb8e61270a19d452d8afd14c949362b581f9078223ac03281f9249a15ac33e847d0d4e115ca08955726b64cd6a3689bea49b07e4475856b266911e62b581f908fa23ac34d924d08f24d42926c1f90ad60f04475924d276d511e53089bf261333fc4ec524d83f211e633e856b08fe00ec23e869f036a0c041e088eb03e652a423c4f739ee627ba0fcc1f9099a15ac2e14821942a0f5c4f541f983f220842b5869727f6198447581f300ca11e49c54ee39dc6292a648d531147511e63da87ad0f623f6c23c8e6b22264eca410c8eb0fda15ac34b93fb0d2a19840f9806526a211e63da87ad0f6251941bb81910ba219fc40b41f98ad629ec0fc882127f623ac22b8065249a11e499b87c1192111e62b5882108f2145c9fd86610f6a1eb43d888eb03e653dc984915d103a186caa8524d94f6552a666c7b50f62556a0fcc56b14f623ac3f683a30fca19f441084790072025428b93fb0cc2115c03281f9192a1a8c3c38025199a42bc92680e7012e478e2fe859123c5493653d94471ad94336a7789e4999b00942b58379012a127c3da87b10bb6151c08293b3293e05e40db80b901ce3bc42b58a7b1ada52749ff8ccd15b605ac4ce41f98ad64fec47580650fda0e8c1bc867d08f200e404a87b50f5a1ec40f986af26a23f6ca32817906ee06442e881b703ee07e440b80ef0e424ce433a8a371edb301c4ce482191d611cc8dc865711d607cc23986a11eda4edc3da88211bfe4e2a7b6c7b50f5a3db42e785d100ca0dc4a3283769edb1ed43d688131b6a209c41085db02062c0e01e839f160533665368a17249a26ea410c7b5289617546fa467d91d63db42b58821099a15fc66c903508f651c401d851728c615ac7fc8ba5056e190c3db8ba10b8e19f431380512ac24334ab1c1a3198d433686686b0aac30adc1ce936ca8c70adc35681a30d5a331c2e34cd98cc211dca0648219eda15ac2c2808d03e623ac5d295611042559481a82b70c8601945d0938a9043023415b86570cc211dc34a869919b22e848508f67007a340c410836f16fe090ca31556191d63db42b581f3174a2d7c2c2808d2ace5584289847100461ab47fc95632ad201949be938aaac30adcab05567aac60adc32b866108ee3b447b38b02aac70adcab19566aacb0adcab25569856e068c0248223038e0a7c1b782d90409559e354956588e25582ab1c2b708ee55867b38b030079557e17280e105bd32466488a76aabb1eb42eb555b8092071c9d955598bde28e27edc1050c3a3f6aaaac7c114c155260c08c829edb23ac5d281f32a9201947b6938aaaa301249d98ecd04da1e92a4fc04903a64eca7b6cf6d03e623acaa48457174a527c24082b726fa53dcaa885d72aae064caaa87ab28b9555e3279410aaab01243aa82b7276609b43d295538ffa1edaa08ca7b14c24deca08549f9eda23ac5d281f32a920194a4f4bcd948a26cc5238bcd13c9551e51b89b114722f344f1546586d2088c7ed8cb528c9443e3e18a649edb) (ReplayFast.packedGroup 6 0x1414aa395650dfa1b44abd86a528aa1f24abeca6d191628a2abdc5052a8e2da408195650dfa1b44a2a957b11761f249f68a6d197226eaabdd4550f9226ec4f6957999d22992abbd547278d559628287072a8e169c9e387070c7a19acab287e4aaaf18f43689511834a19aa549c5c1152542060d8863d210219aa9fec59714f62a4c74453af8cbe1bfc85150c7810e0b9a549c56b15252bc63688af0a17b0a443bf4e5d93920c5c4f04b0f93960c5c4f145058a0a2c3c9fe4b598ad602342c44b0f8a0a4e22380c071064919f61968337131519764d5832113b9169e32e81f28a0b551c36886550cbe555c9c586ff21121c040878103275e19f415d95710b4e1a9472e83791de22c3c4c2892b129229ac53b89c1143a276c53a87e11b420a3c79d85050ef610ac10182690e5a431a587c7c114d226fc50d8a73051e42f22d3c1032a2229ac5178a4d0b4e2d6458755719de64b1aa88c7c114d229cc3959510a75f040c15b8f671cbb0dd43608e5c8cfb551c9c590890e021bfcaab865f0cba195433e86a50206043c368956f2ae255dc4c2892b129229dc4e08a1d275e276c4f98a75051e0e340f08da107aa0f4c3bd81950a4a14145625577aae655d63e09368aae355c43e08ce593e233941eb8a1a8cfb040c33e956f9de639743608ad29cbb17743da8e5ca74349442ed87b50d820dd233ec1030da22a04ab78a6b14ee28bc50e89db071a46cc587867d251e17bc51f467d8bfa15ac9d4867c961f49442ed87b50d822c3c9d0556f8da255baab9ce8f0f8229a44f88a1b0e563bf2ab8ca77143a46cc4ed556f8f8229a45168a732ad71cac6455545861e0c1c1a09544aacf0e7c124c24906dd555eaa386f527154b1e15d92c6a9531114224817506a135be6b78a2ca64f040c1e3498795b6261cab387c32ad535be2f78a1e8abb07cc33581ab03e619ac0c986a10d46551c0c081a9057e1574aab881d2952040c993837707922014202840919ca2d5c1a680b924de1f0c6b755578302555c20383f506c63ae41558cb50ea614cc3d2555782fe0afc1bb8103020a52a4ab680490c36555aab6c755054209fa2aec2bf03e615741b783750f321ffc08187b7007a175428e4c998c363262ab5ca2d091a292a6b7cd6f14c9559e3e18a69137e31d44f855578ea620522aec2bf06ea0dbc081840707ea3ae401e82ab0ea615743d2554783e6551caab863d0cd6559c59283ad007a55a62798064aacf094459255658c7a1e1c66a5557aa8e4d4431f9556aab715dc51f5557aa8e07cc3358193174a0604aab89db035205fc3f287ed0f321e1c3cd8379075a46fc01e89f30a3a13bc9669552aaaf1a849e7d499279d554e15f837704fe4baaaa8c7c914c9551eaa3938b0c7a0afc03282292aa213cc27a86c9035200f43b68103275a0c02aa8c0650452064427a86c904f61db2aa5c56b0b1247442c05463873e518a4c3c98714d1551e0f986a32716551c31e8d5b0c7a45948678049020a0c041e48403275d498e1a39262aa8f4e2c35081f30c7a19ac0c0953f8d921c84a8855318f6a0ddaa88c7c128ed433e3a590ce83fb4eb40fe550d8f8228b28b2c4f522c94b9e1f792e6a9ef0cdc4d154f38b02162404585c6a6ef16bc9bb4d6f937627b40de8d6e99cb29a44df8a1b13e233944ec54a984a20f1a2efd2eb0bbd527e517913d14e9527651b8dd1148952663e494489c5738ac51843e187c23e62a46c02529e551b6845955ea0e341c401e54699366291467489e4a85750aca0754658aae287aa29d453148d518e7358680a8b726c40de89e2a8af25a449e891d146228844e68a0f0b66481aa29cdd11471510e0e394bca7ff16e451453d19de60dca9d5c9b1147228d483089caa72f27dc4d78a2713c223f450553858a8a1daa9c1c2b70f6d4e062f789e2a09326ec4ea9049147130267798c0900794df68e2948c9adf28a44dd8d6f133d4dde2dc8a1e9d9f1ee47675353a8ae27fa7f8c7bd1fe14d0e4f99333997a26928f1c29d088607dc13f4f4d8da63d3287cc7c91dfa285a857c9cb033226c26fac9d51472285c835899e98130864a884adb9452299452393ab18212a3654688eb863a0c844d642fb8a6e15143d241f98da654fa0f9c2fb11d607cc0fc830386060192557c7470c3a525a181c5d306030afc6fa41f985f623ac0fc92510442176408285d709ea07cc5578b0704a219146ff8ecd00910bee56d8301060630242fe82fb0d4e4f3c6b64f6da70629926f1c1c704fd35b651785b914d617f433ecc1114990bee18182fb0cfa115c99787c914ba4ddc4ea4c09860623ac15f81f903e6478c8cb4adb91d60c0c85744c983920c1c0ff819086070bec0fc88eb03e6378c082830309921a9c81a937d00921d54268c223038e0a7c13f44c9860623ac0fc82fb060219f40f986ad0992134464a8de302060afca33875504460dbc32b83c7053609fc3d2818b2aa5195e3aa881d28d1134647582bf03f207cca5091970f5608746049352860723ac0fc8de30206041415f82fb060219f40f984570d561aa426684d10606186c024822306de0de49de83ab21f200f40bc8471012a29ec32b867f8f76528a32bd31b2656039c9c29453180e4d0a181c2bf08ae465c10e836f07564cca17dc30103f223ac33e84570cae198415f87b70cfe1a8c350802526a64e5c3f683790756)) (q (ReplayFast.packedGroup 6 0x1f3448a89592a4627dcae389f886071bdc1b287f907920c0a1b2c72106ca57162798d1286cb1bdc1b2885502ae1d2a77fcdbf180a2c9c2f895c486cb1ecc36483650fd916ceae69389125e1a9c28295cf1dfe296c5128a350b66572e6088a429dff1a9cae786b30fae1dbc9bb8b471e161f3477f89f713f2119c6028b27038a572a77fc6f70fca1fb43c38eff1bfd57362829389125e57349b355d186f60ca421255cd8bfa573c3538a852b99573e37b81f30ad62d5c2eb87ed0fca444427987870d2252541d58418ab9b4d9435987d70d4e1dbc5a395c900ae1fc455595c71461572ea6d95c4ab93182451055c788ce2c9c6df8c0529b61434ae2c23d1e9d385e15e8e16ab870f24182550d820a1d2a9c4d50d0f8216e49c4892f0d4e521aae0c5970b01015e02e805712d2123425a550d925e1a9ca8655bf85760fbcadecef32b3d56ee2b58580a9ef1beca7b5389a7124e2aa9fc3a5035a0adc16f474b8c8a45943a54837832620da3a5c0490e96525a9c4d53f271156b600c84b6ab4b1f1c4fb553f8bfa141449786a72a7e1b4437d92550f8256765308a2d180a28f269fc2b71a7e00f2a9fd37f0bfa24bc353959d24a21ec4114953eab3b088432281a1057e3e0c61e8190aaeb19148678048a9ef0e941528221035a095aa37d08b0fd132a63188ac30a42236c6544dff8c8a0afc6ff4ca5805e2b0c46f8ca4a4731cec8804ca5953e15646525013a3ce11aa654ca9f0ab2058c31a492f8a0a32a491c892f0dee5552497d2390a0a1ab4654892f2b3651bcad89069202551be2829555247314143568ca9125e566c2b592390dee07cc3f695b10b0244442e091f6a47314143568ca9125e566c3b7957524721b4456e933d28de26e467f89d2a8df1414356933d207a1b44ab794f72b1251baab7c9c519fe26aaa7bc1032add4cf62b58b59011a4cf291cd37f195224bc0f995750a0a1ab4acd876f28de106c9c487cd0f8224a44c089bf2472276499a832d19fe193c83a82cd0592142c08d910ca4732a4ca7b9238a8df1acc3e08929130226fc50d959d28de276499a95b8a8df26fc50d83331302251c49482c128de2a4c4d18d0502d616f47fa8427023e5692acdc6f909e61584238851cab1f016402d8428a5832d5c94cd111292a1062732c4291ece0adc1e4959e925f32a435985050d5a1dbc4978975124626e452d8a3726fe1f5c37b81f32b6e16bc77d92c113a60664196958e925f39942828ca90d5a56b437b81f32b6e24bc3e689ff20d3467c94c5013a07a27fa497c6f703e656dc83489b10b5e3bec96089a7125e2df44d6492f8b5e2534497890f0dee1f5c359876f23fa0ca483a885111d21bc4325864d088201e480950698dee07ccadb87d70d661dbc834896512364b044e590af2b3656e667f83330592080c327838b0a163d3a960c6f72b6141a637b86b30b5e3becad3906925814ca62908672a5831f5c3b795b125822d1c77889c720ea066483b8cfea0d35674ac885af1df62d1c3e687d7066641a48fe95a507920f5c99455b78dee56aa960c81f25814ca6ad889c513860aec42ad59f10aa4ca2ad8d08b0fd956b628295552b463994ad38e032b5a32a49c487c1143616bc77d95b106420cb44f889d907de0e746fb55b18d661dbcad892392b6b1be4ab455b3966e31d2ad8c92913b24cd4ac7ccff20ea41da91cd58f24720f2457289f0ab5f23642ac55ad9cca141465486ad2b12569c701959d2b222d1c199841b0f8241a44ec85af23fa3becad2946f0df256ae27995a98ac21472ad3cf0b0b5e2592ad2c7cd0ff255ec39d9586ab1f0ebc15b958f1549567e1b8958f86de040caca4e658a0a32a4356958f2aea4d9473286091365477e3e689aa9ccb39941998b7d2b3d39968ef8e64ab372df4506557782d616f495586390a06192a8efc6f72aee016402d8b7d23be2572abbd59d2b22128cabb81970c9e1184304860d0c1e216446584972b35568e3e089beab43156431c559f8c12283aabbd59d2b222d1c3069576ab3b06ec39e8674a8df0f24a378f671bed566e3f88672ab3328f4234940f2b2f14343255239875e0ad41f7923906de5656110803cab270de46fb55918026004433c558f8a0a4d9aac6c4f30a39562e07f9132995332a43e4938b243a1e3c3e68ba51405562622b8cef03e5561e5618b2d1efe2a7aabdd0d511ed55de3078fae9cb711a4375864a8a5305a431c44e98a52441a229c45309d132a6282876f27161f5c3e489791286249452e89d5137633fc0cc832d0da207cc3278ca90a1628e48348a17103e41dc7a98e5b140541de19686f111d2214404082cca0d30664196864f08c233fc101907720d20b32654cca922215596040838b05a1551e88885c11fd9548e4fb85b313f1319e19983351311141663385050b4e548c31e86fd2a8e19ac0d581a527e1548e9e38c670a0a55945be8a7514d629c439195470da22da408188bb2a461a943bc8557145d559663385050b4e2874ab2863d0dfa551c3358a09032606ac61c89daaacb319cabb86a5145e29ac538956514ea1c8c9e395470da2322aabbcc67143a559453a89c1051e29ac53887230ef61b44abb4c678b4e1414abd86fd0c7a19acab28c6703021b34ac2c4f32729560e67489aa98cf1bf4633558187d619ca863c311218e3b72abfc9ef13523cec4ef557ba78e) (q (ReplayFast.packedGroup 6 0x45ac73187c7032628248d1938aa70f164c2498aa305e14dfe4809254a347191411482bf032206dc0e4867513e64f7439082ed079238028c0c6e10bde16bc7318577058e1f828b5ca7514c629dc1a28e63032646022c1cd6d060629d42828a6314ee1b8453589491256261435484a3143a468c4ed9509071a19340cd944d2b1246cc2f785f30bea0b2c51f884d158601bc2b588c10b0611ac2cb85c1089e45ac526858f0cf209947e851a39ada0c0c53a850514c629dc53586a909461aac9bf89a50b7a05ac19a8e63032656245269387147e2cec8d1806f2221468e4a4898503ba032c8cc91a3003a27cc41f9507095a0de4143842aa70f05ac3708335257616f47318193129224ac4c285ef25b6396c2bb8b3b2232341403783790c160b9c66d833b13e54dfe6b6850514c629dc1818a750d521aac1a48fd51cc6064cac48a93147e17bc88c8379265f2bd417352db8bf201f28c0cbb71d4542f6022901d115642f28b8c5a3148935b628283030d5635b474787c114d24da4525872b1bde168c2c89077a0ee1fe2865c5bd133941de1e481b7012e0bac8cd89f09e97071c96d4db9845206426b6c3030a0a1aa43558d6d2aaa4dfc25181dd0f8229cc49489471302286c3958db913b20ca433a81b71ed641d49b495730ff20f241ed83d9287e168c2c89239012e12b4182883f184e0d0c00e903702d2032c4d14db98f8229cc39595891bde4e1c54981b726be36e42fe95730ff20cec1e48ea1060936e692a953f06764da4ab94d6d8a0a555428283030d5635b49bf8e030f8229cc3958f6b143627641948981128e24a47bc9075184e4da4a1f87f9247246dc1ec84ac9adb4dfc3e08a730e5637bc0db803126d2025cab987f90676570a5bfc64503212de612881fc8e1b1f344c7450b931e1f1c4d1436582064d32181cb7f16fa0c0c5bf850b0ad657541bc8db90f1e07cc1b289db2a124a3a1b2cb7f0a1657546dc878f03e615ac1b286a729e5142e1818a1d06ca1a9c51781dd0e1a17f42828a6314d625244958985147e4ea42338b27180a47f40e2823d184e2134421850b13b615e403c807f22e1142e282830314c60d943538a2f147e1c345bf8c050ede1f5c2fe81c5164e08f44958985143a4ea48fe885111d21bc43598d6d278d0d965bf8b7d060614143868b7f0d5a128c4e085fd14c629ac4a48985143a0cccac483650ade15ac2c495d50b0201bc1bc8a4d1faa17044d2816b238e23fc7fa86370196031409e825f03ca078c327867523ce14947a1846a86cb0c0c5bf850b06ca4fc2285c303143a14145bf86ad13820ccc51f8a632b12128c3eb892b130a1dbc6b689db265e066467f8b790a160aec86586b31e9641dc1e4957aa197270419990cb2ac93d2eadb88549adb426c5bfc70d06062dfc3538d6c9d5715aca794b7f860629dc75185050d5a128c18189c114ee1c342fe8a63125626148c08b7f0ade3aac4ed8199065a33fc37586ed0c9e29347ea91e71857493c6154eab856e0e7457086270a7a1514689934a96ff1c342fe8505060629ac51f93a90bde1f0c3198a7116fe276c1968eaa96ff0adc1ce8ae12b9e0e74160841b0bfa4b1c5bf89f307920c840de82f3026a3d2c52651818a0a1ab42518303138229dc38685fd14c629ac49589850ede287419995891fc6576477f89a5152646044ed4eff8b7a34140b585f30bea3bfc31b55d98bfa24ac4c28a3f2752396c2f791fd0c623bfe56188db0ab21494994444d903e1fac226817517092de653189c1033229ac3278461129224ac4c28b788e1b3bfc5be870caba70e8c9e34eff860629dc77f8ea2ab6b17045af550d8aea28fa77fc30314ee1c349a595d32b6a3bca755ca630b5e276c65b8a2f0d4e270467f81990fb60b22671c3ef1bed2de64f98b371d551c36181850514c65434aed870d06f22de44ed950919c60b2c4e0806f2b1244443538a2f0fae24ac4c2876f147e4f1c35995d90bda3bfa5bcd50d0e1a0d961b293c68e1b576ca8683030a0a29ac3868b78abc3064c0f0470daa1a576c1d6919f0e1a07cc1d485050ad62d5caa585d708260da41b181050d5a13bc3c3879b1bc601225bcd19f0e1a55a41d4950916f22872aefcc27158612b446d81632b41576651f8a09143a276c1bd95d8abb75434aeac7e90f1e1fb25bcca63147e559486586a7145e119c5bc50cb93b6298c4e0932f0332432aab2c5af14e2298c63689db0eca252449589852ac9426e5d2878f2135559656c8cb7145e1a9c4e0932f03321184ab28ab8aa1b0c0c2828a6314ee57547518a770f8629c4aed92550df654345ab4681857e1a02aedca7706f2287451f95db0da257762f787e0abb729dc1bc87c314e208a45838a3f0e96019408284f306ee3d9c20189db149a27cc2ce91bf266e17bc32491b2abb3276ca848dbf059228bc0cc86a7138157561818a772baa3a8aaebc46109261152aead5d306064c72ae9c229057e37dc1ba814f2b9f040cae6cadd0e95571e13a8370a7131fa46dcd2970fca2e146dc8127261e4442834c19305a124be194928e860724bc3538303279d16ce3e48a2886cb1bdc0f995b11b561e64ac64303ab9a4e2449785050b660c0ca6386f72ad241a2181c6f703e60c0c2b58b7d0fda1f9488883790f3204b4ac695b1007a0eac63287cd251e0ca44fa43038d661f5c353876f0606) (ReplayFast.packedGroup 6 0x3c2c5a38fe316763d1a079c5d9292a0db4207407b860601ec53a850514c629ac35581dd0d5203cc20d858314e2334451f856b222a4dbc6f48df115fa115c42b4df18ad617042c084572771334653a8a710e46298c3698949125626142d78cb127a24ee43bd8461046a0a4445188a5157a22247aa8ad90339160e079841b00f614145318a6b060629d44a4892b130a160c3eb86a909461aac0ee85c90d6644544ed8e2d0da22aa408780f9147e15ac42d864d03364f44ac485891fda2d5c8588627026240743bc87810e5a37c242dc08910dd03e6326819b0c96211c2348461158600bc44988a51192216c9e882910ef61e04396901d01f244cc05280a3092e33429e8c72f0cea09743bd4b89a6a22e229d0cc43184d46a68d48abca2e30b3432485788ae315c42c84f218e5e1dc47908a9ea22b03cc03d850514c6160c18195cf0d5503ce03d850514c629ac1818a75129226142c186a909461aac0ee8a1d104a445453886d30e4603cc4ed950915fa193433a87790326066c0db85550a9e1dec68b8281050e113c8b8846b117a2934963c891095a31440e05171929224ac4c284a303ba16bc7d791dd134a007c102834313e6314452640f394ea29c43918a630da62524495898505823fcc51f8cb1277231b43bd87791a2e2afc2308287051a153c0ce8887111a22444638abd095a21440e080f3092d445650e8a63129226146d589db2a1256243f286d115522e5c326864b021e28241bd940500de43148888a3ea18b01e42204ff38ad61fa43f283a92116146c28a8855a91e444203dc50500f621549cc4e07846e08d48df4dfb868a068cae1485580f61414181858314b6297c3958dfb1fe62aa438193670ff21f341e489ff10aa040c3da8e0727a13fce28283030b0601ec3e6935113fd37ee41287cd13fe4d445cbcad50fd12e269ca84f3291d211e32684410c9501ee03d95512af601ec4e98b89133a0c0c533858326de1b44554810f1e22211c51b8dfb0ef62e5c12f95d89bf7160c03d830326de55ec5c489d3133a299c3688f11108e28dc554810f0e662e5e4e98f112196248c4a0864d2b12192c0cd911126ca3fb45ab90b10c4e04c480e8ff305a5211e3828aa9065e299c491894112ea1f345008ad502061fa49d088250bfa4b1c4f58da5222a301c675823b1f5901ee28283030d561aa4251957b17124dbc36881dd218a31046b691710ade37ec3e4802b133e192c5cb832f02ce01ec2de844f019611ac00e8847118945c60ee8dfb22e217c472950c58a0a0c0c35586a90946160cabd936f0da20774554810f2ae243146fdc72b168e1934325905b0ef61de48119591172e37bc0cd825d0a9e00bc428844f118a233c44b846b092e37ec0e050c58606141435581dd0b0655ec5c4936f0da22aa408795712b12192cae9856b22223fb40968b572162177431386c1218a5312ae9c6d1134219340cd832f128a249c4be8aa9021e1f5c51d94c508d211041ab8ad510a241f43f488b3104a106c1cc557193ae3ed44a889110c9a1dec7b58235256d4dbe2c183031c5a4d449e35171988238cc6708e529c671f244cf4e2d83e6160c28283030d5238b401c84f32b1a156caa687b126a24dba716c3032a56160a70dc9c5065e263a6fdc64d0882029c7064b898a0a0c0c35586a90b0638b4abd8b8913a655441a58dfb0b2e134c2e084cd146e4d945228591012e579c36887031552043c0ba8e2300de04942bc894112ea1f343268a01088255c405389ea9bf70d2c00f9365148a45c4ac48591012e163c076848302b637ea5c4c50506061aac716834b0d52007caf28b890da238ca5c4c5831c5a2e24ae987ec9713579428283030d561aa42c18e2d0696007c5c484d3099a37bc0db8e1b0da2579e3f6958d16a1386e3958e1b0c992e2628283030d52160c7168b8907462d441db800309e607cc28e855b2a9a1ec49b74b89abca141418186ab0d52007caf386d11711579628283030d561aa42c18e2d2af635b41a595e507462d4400184f303e61474269855b2a9a1ec43f2948f087e3982af2c92712fa57b4af2859726c629242c88673092612543e68097140a19d40db8afb25ce27baaf6c9d7128a249c4be873b0e7a57942cb85c11476292477d8e0d0fda1b44554864d0c96043c0cd84411586029454f55e58696007c3f68aa902ea03bc0768089012e28ec7068a489c5b38b4aa883032bca0de428286a92af638b46b694552bda1b4412a8de9007a146c620864d2a9600240cd93ed065219d43bc801122a201745cb87c9148e148451c91b71f5d57be2b595e98b821602af3c7ed0b0538b62c195e52bce57b43688ad51c5a52fa437c56b10dd38b628283030d521aac697872b003e1dec6f795e91c5957b618188250fca160aaf5c251049a0812af4c72b06861f344fa89dd13f6182477e55e7abca160c18188250fca2b54a6255e58b060c0c05b4b898e561de42a4872b2b122e227a2c3291e89578e55487ecabb7285419489d2abb34d943fc557b8b06141418186ab2af6573e1d983450fda30dcadb55c3876656de15c82deaaf7160c181916aaae700e4ad883bb05be0b940fb81250bb619143608190aacb00e401b9555845234faa9fc4ef094151363f693d32347021c554516b904a36ac62493c69adb1f2453645839ada14141818a6314ea29dc53586ab0b06))))) (q (q (q (ReplayFast.packedGroup 6 0x250c4928a17145227b49689215240206fc59451e980f647a499e938901e629eca5484a30d4e4fdc2fe93890ede486ca878ef12b4e27fc48a89351402280c4fa89fb13f23f144d589c527b647f46368b3b0dbe4c4c6bd85732bbd553e48289b0aa1f1f444ea8a171376241452e540795fe1eeca0354a9a3d24cf49c48a7b01e64fdc2fe9457a8ae2b6aa2cd5cb14b5486e64a921b2ba9515e3e8941d940227ec60889f6a8171d5402453f780f647a49fb933c9c5738ac51b5407809e01443a9840f10294fde9fb94058f5a104a9fbc80f0f0632529b7ca5d147236fc514533d81e64e7a94cc40b102149463dd915ca3d303cca2c807a9dff29944928a171376267c7f18efe9c4b29a451e85af167629846368981128e24a4516959d290e123455584670dbe182c33c826729b62b12557c5730c9d11fe50b899f17c227b2079c07b0e8e11fc079878f0f261bdc56e86f9155e38941fa8c0f1de61ebcacf4e2580f62cd408786d11c4a17f430d804907fa204489087ad0f7629ec78591e906f254b44a38a61147a276452589f10b22029c42351e9888a1124a54812303ee1774360827ea24315ac8e091110b0a13342e386ad02ea3f761a5844a9c4b2cd4881881507fa5022557c07b01e61e3c5578add02063f743a386fb28ce38927eed1210f5e370a712d10324a133462038dfe955f3894079807b0e8e1e3c37b86d108fe2abc64c880f0bfa1874a4586a71f8a1f1c668941a955f1eec557951b0f8e506c353959c9c4b03cc56e807b0f1e1bdc368847f0ad62a9c71285fd0c3a522c3538fc50f8e506c02489678f76259a7e2d56f13fd38962b585d902023796a0387a499a3259c0244aaf8ede1eec55784a30d4e3f72557d59d1c5a502ca0c87e11bca36fc16389ca81e701ec3a38cd101e5195e32b84d30b011e962b587998bb210642c440f380f64dbc03d80f300f64dbc55787990f4a15ac0f9807b0e8e1764ac692989bcb506432687c70fb627148df89dc955f1e942b5807b280a49445538aae8f4b01ec3a3933d0d4e47a440e82a90f4a3794712861b0ac5379601c8de49c4b1d1c40788150f5638948b28fc4a3d301ec64a807b27ee47a499e86a726ee3c0c71680f30bfa5072079c747101e20543d58e250d924eb427980f2a817515c8769438a7ef47a499e86a700f620649bb8e2d27ee502c2fe8f03283b5074a15cc1114d1507660c8d94a8171d1c8ae87ab0f5a1b1c27985d9292a1d2a9fbc47f267a1a9c03d91e910320efc3cc81f30e8e56343a586451f0652540a4840d2a9e04bc540806f1e06558c51e89cb13f25074165537ba5f227c299ec07b267a1d1c668533d80f6325499e536f8c3a1d2a99ec07b08fe1ab48f4933d0e9618748ae840d28361f1c9f189c51a1e27d299ec4a31fbb1eeca0d94111de21eeca0d8fdd2856506432487db0f8e0b244e251e9a80a01eca0581030e961e46204830088ff11fc3c88add0df22d6499e847a8f2311fc0f98b5903e615ac03d8791007613cca0588548f234dbc01e4505a67a00f223fc07b0a0a1e3c3c98add0df21e4423f51158f5e0b823c8c747166a1e440bf818503021b3c27a804907fa55b23c8cb350f22204464c91e88f231eb43d793f7024a470440585d888ff01ec88a87470a0a1e3c37c86fb15ba1e443c986d108fe1a9caaa959d2a5a0de415c81a30c8a127c736937b1022203c30e80472a1d4dee0d182b90f5a0b94851948f024a07dc360937a9a7f0d2469f80eaa9ef1ebc04393d29d330d240778d3f84020b9a23fc07b222a1d1c282878f0df22b743c887930da21ab42518d3f08fe5544a0d952d06f23a6401085c509b63afc2509103154d3a660438e9929ed55463dd881119324bbaa96d4110fc153de1738311067a3f72a08c7c72a353a6632282b9032605fc0c086cf09ea3a64093937b101e173c3db537b8f5a176430e880b04fe012274cca7b1d32204440792ef0bfa174ca0d812f02b618cc326937a9d331eec74c83111fbb506c6ca9419168e192c3e3959112b227e44d589dd1f5b1184ad94d3f8df21bec56e82b7074e040c69f8b8f0302428c172808706a5141603d87470a0a334640e874b166b0ffc30e88148a0b01ec88a874729ee141401c8cd10d4e54b415c81a30e961874a4a85d90f5a373c8ae831106760f2459a8a3d141a27e47ee8994966b4ddc781956300de0b941bc95511ade3a4c2b9848d2822192c59a867921aa45447d65563a6ee43b42bc8d6f08ce4dec530552d810e0ae4ab14f03a4fe292a668c07b0e8e191436491650a0a00e40c08cd105721d2c30e94950bb21eb46e7915d25de0d4a668c6ad0946141403d87470c8a1b240c094f7007244543b7808705721d2c30e816f292a04bc2ec83790f5a5084781915d079254b4a0d85ef283649fc53d942b28321f8432486ed19a154b651b8a0d2a5a27e2282c07b280a14127d6d37724862434aa88e931ade534402b95911aa22aac60885ef027e14bc7d689a2aaa338b46df940281e71eb440587bb01e5334682b8bf11b2a50646688b3b1cb6563c3e390e52bbe46944d554f7aaca01eca0594f72aa1502e0f987472a9e00f43d584f32b1a502c3cc8810aaa307cc35695ab007a501603d936f8e8e3e0a88ac8191b5538b6ad28a2c9be3068c1734de589e63792668c9df15ca26b22c1cae513b91416322954e8607) (ReplayFast.packedGroup 6 0x364368839d26111e4e483881513e21e263908ce881b301ec40e83fd0542448422284491da6036488846db860601ec0b2881d27121a9c542805709ce0fd43e1892914d228b45258aab091a1c8439b8679102220543dd85fd13e2379c80a8afa89cf03cc03d84e702c9141659a87a4860703cc03d8165103a4e245378a4714ba15bc3b787ef0b46562418186ad0946139c1fa86db073a55845528e0f08921e4c3c4879d054e205428286dd8ba6147236dca6513763f8c492897913aa4d6c196819919fe493c8d286eb158600bc47788c508d6113c59d87410ce5139e40e9389273d0c0e03d8165103a4e240798a470b4629943538a2915561c849cf83f5102a17f47b6405792ea015c4b0416580f647a427386db2136059453d86dd0d4e0c0c55d861d1d564f6c2fe87c31e16236c494894714d2286c51e89bf2b3227c42c891fd2626570c59d8c2b81522b1255dc3030dba1a9c0b2807b09ce1b6c16091e9226a4f6c03d8abb14f60d5c3e188db1252251c4c08a69143628f44df959913e20ccc98995c319d22cec390881507924394ac348db8f86292a181c6dd0d4e128c0b28a7b0db647a4079876f11b617f484d830291b71b7435384a302ca01ec8f480f3157644d47d646dd82ca01ec8f480f31c4a1b7489a93da8dbb03cc03d81651c4a47a489a955882cb01ec273938923d21b6c0b28c2b0bfa187446d86a71aa21b74755c4050f76499246dc07b0d5a2a1446d8f0b1242296c5128a43155612346f390150e6e19e404b8afb036e27a43dd8b4c9857059403d84e7271247a436d8c2b0d4e2aec6a886dd8dba4f6a6a8c56b2b6a3a2236ed58915263b7488887c30db930ae9ed88db8ad65624a7946dd80de4b420b2c4e727121b6c079876f14ba29944bc8943124a285c5238a6f0b46562475584a30d4e2a4c4dd8eff2476267c7f1860b0c0e05ac0b285f30bea4444561806f153e03140dd858d0cf105960b58fe32aee18e42ac88d911b612b4561828302c91b6e03d91e901e61dbc6a886dd0bfa29ec61586a722ba44d436d515dab4e29744ea8925142e26ecad581990fae56e2615c07b1aa21b7453d85fd23d203cc3b7913518552aee20292508dbb47a436e86a71576354403d80f314f6457436dc7c30db6298255dd13500f51b6e77887c30db624a44a38981147a27644df959908c21d946bd8079157545763b78979226a56aa36ec07b23d244d436e4e2594ba299451c8a29148e2b6c24684671ac618a4a2946dd9aa201ec2738a8523d203cc3b786dd1c4a55526a8c07b22ba187430d85fd1aa21a9c25184e7271215bc8f480f3009255943dd8dc2a2bb3544353807b09ce4e248f480f32ada1d4c75c915d0f76558aa2ec38d125d3546273938901e62a146a885fd2b39486e3dd82bb1f49354603d84e727122a148f480f30dba1f0c5348a61145a292c555872122b6354236eca5d14ca29bc4ea8a171452291c55583290e4232ac40a915b07923db4303921a89cf47a41ab80f30ede01ec40c84e70bfa1b74160945d14f6569cad984a30d4e0c0c3e18929128e29a45308a1b147a292cacc89bf23fa164419993131676570c56195292b0d570e36f88f6860729745328a6f142e28e44dd8a4727ee396c1818576ab6729ec56d955928b35164512545d856e01ec3fe88050c3a186c2b5945d0f6d1b7603d84e70bfa2064079876f0dba29ecad38c2b09461a9c77895ab0f8624a45348a61143628f44ec8a4b2b3226fc36d8d7b0eca2cec2b98f46ab5729bc4ea8943124a285c51c93f7240d30ae56d95551ade53443e1942a8dbb01ec27385fd103203cc2b795ab09461a9c36e8c2aaacb559461546dd894615bc9ed8ef10bfa1f0c49489811436276452589bf266a1d942d18cff26f21b748f3846b118a00bc1c5903705a130ae7788a5d14de27544bc89251376291c9ad8fe319fe06642d191e70dd630aaad5ca852b3b3db4abdc7c3290d55c639b956f95f619e2273c07b10321e1c8f480f322b6139c25186a72ade55c47d6807b0d4e128c3c3915b10321f0c4948947130229a450d8a4b13e226fc18e81bd0cf2124c59b4fad94ba29944bc8943124a285c51c89bb13da4fdca29831d1f5955c6353878722b61e3c0f9881915263b749fe9551222155be03d80f323d220643c384e70d4e55b68ad9563aac655969ed87c314d227644f889bf19d21ad467f556394de27549b7ca17071a4eda273c07b10321e3c0f980f309ce3aac9b793db2ab3503c712d4d10f8638929b7d36f27ef556453744e780f620648f4878722b603cc9fb84e6a2b71eec8ad44e79032297453789d5142e0ca465584e6a81f1f0c51e8a2d08ce503aaaad5632aaa29bc4ea89791286249450b92071471558e4908971127e298451a8a13240e2742aaac7c3147a32dc516555180de543e23f87c325a152a65098a4313d22f844cd52d1943627c45258be1134511fe23f8a4689cf2a1440c84e70f762a0496893f7a7b635463e18929130229a451689f11496123433c8aab0e6e1ad46a8864b08b62bea968ca65148e28a44f692d1091a19e41758d5089cf2a143c3881922b6457454083c9080e102496884e727b71f0c53044e78f8624a44a3898114d2286c516804913e22764525848d225e147c6289201037e3554256845b08aa139c61352d194ca291c59d921b94ba299453789d512f2)) (q (ReplayFast.packedGroup 6 0x2a405394fb285611643038aa30cf1261e5ab8c930f49160e6a68a01140a1c8c501456980f601d406c80f7130e15a43528a7b1b22504420d8d650f8e160c49a8a01140a25644fd8fbd1c99364606c856900ea1a9403d80f7104e20541e485838f8e28044d5865d0b0515a69cf80750b4e01ec06c849f130e15a455d807b00ea169c06c849f130e15a46c887ad22421b6c6d19088a2430364357807b093e36443d680490bae1764a4b90890d82048c09391e29cdb0d148404d919576205a2b4d37700ae03dc4138e2d1e06205440783c90db61ebc368952d06f22a24a1c8b6d0bde37446ca8c1920ae11643e386071aaa277224fc63d09ea1b1c37f8569093e39b24c3c0750b4e261c3d285a71b224e7a761c95921f936462b58fc316ae134c6494987930e01d406c85a70ace2d5c3d28ec319270404844958d2929261e03a85a7009e1e92480c4f5120103de3dd9271102d01d607b80d900f6261c5398929128e26045348a61140e01d451e8c930e423dac33a86731b2209f44f881bf149612542498afb1986182c870cd99153d324e51e8a7b140e26044a3892922062054525927113e22cec9cf8aa70bae2aec2728a1b2bae37f203ac987140e036453980f70d560774354807b22aa1c846c8827d13e215bc5348a611302251c49484a32b123dac33a8673149612542498dfd15f606fc03a83df1aaa365c19189d91526268a03aca611302251c03a84ad0dca22f4235864a84fb1eec409827d25d9261e06c807b130e1eec8708a7b22421c84649941122b9448606c807b01ee261c3d6939f0f5e1eac3558815154e17642eb814f09e601249d691210e3d43869cf807b130e1eac87091550ebe01243d787ad0e4203643558b570bae040427986c5007a52f40db94aea2bb506454d8d950f8e1f6cac88b470c9619cc502895913ea27ec4ee8495089e1dec20e8df8a2ab01ec07b8815277e3792890c253294d43ee573850aa1c3013c6f24e8389ea3a0a4c3c07b01ee204c407827d0e420f246c8804907fe10344c380271b2a19d43e3867312b227ec4ee84951f5b124c57d4d918eba4e7a6a0c04901620ad46a043c395a2091c1e14c998292054c07649878f8e27d46c889dc81ef4e7c06c882701ee261c355807b19321c843af88030ff63eb45398929128e26045348a61140e28f402486751ed604c433981b71aa227c40df8a4b092a124c54f8afb1b333664372864d046a1dea84dc07f21913eb606c80f71932209c20d87c713f2546c2d78a9b21c23eb26f8c3451be13f8e15c93a29f5b1c844ff8915140a25644fc8e631ed64604749c23b21f9326606c882701ee261c355807b1d2629a45308a3d157616bc40b8a4b0f561eb43d787bb2b322cec4f885d90bae13cc7d6949502020514360871f15a20a8c64c94bc9f5b281c4c089471252012420c82591eda276418b90751ef6309c56184ad262e02a46cb4f6d868a505a755c461216a0c5c164835b1aa93a4e06c882701ee29ec649c41b0f8e27fc48a8a0512b227e4a8d8e632302396c2bb8a9b04762b8e08d90fc81ef4e7c2b5856f130e036435484a30d56077403d882708362b8c5398a6914c2281cac48abb16ae175c27980f70e421d7c3fd8675009206dc09881011aa200f44f8822d00e903de2b585d709e62d5c40b87af1bca44442c094950d2217041298c931fd901d65258a610ce6124c24a8f6b0cea26044a38929037e2bec55190bd095a03dc44388bd00da11ac03a819d26f1354619f8c3b857a0c1a571c07b01b21aac3548987104e2b8c6ca856b1aa21c843af804916ae43ec08084f30d761b1401e81f303420a8c12b8439187657ac26b85809aa3205c3d587af1bca2d5ca8e8145020213cc01e9495043e52f41518255193307dc2214ae3904e2aee1fe9434930f4e7c03d84f50eba0364027855d0c8a3a0a3c1cd9514d1157601c952681df1d541fe881481b3036435186a1004a01ec6a88e25193217f430d861d1576170c7b68e930c7e1574384870b0f06040c7558049080e2b8c7b38ef3025604b44c3834d01dd3db637a9574957701ec71286a10b4e15ac55d863f0aba1c2c77fc58122223b4e04485c69d2701ec7128e92993303646a8807b1da63264749863f0aba1e0c75c8814993301ec06c8d511da61d4c7498c9922061eac2ae870b02061762749c78f1d253b4e31e87470dea34c2749c63f0ab93a0631e91649aa3036403d8d511c4b1c1c64a4d6f828a530a6a8c0d90b4e01ec55d939e9a1713bc01e4b37a3de26cc19089e495771d1c37a86da8f3b0ccc7a98f811ef63e423c4cb572222053c20c46db8c7a3a02181c39d2ac24b0a0b2c4f526fd03d637b8c9481e7222c07a40d981e6059406c8a5d16fa4f6a06cc16516fa059403d830307ea036453d80f30db6236c3c486ad09461e742fe861b0c3a569c3e18929128e29a44df80490eaa163c32b849313e223be1908b368f3b20743e18a690f2626fa3c4c8db07ea207435381fb281e3a4c6b78c111a162aaa36dc81d0ede29944bc89251472291c53793f722ce389472d857708ce1a9c59d89bb1fc61b6c2fe8633249218c236dc907102a1e244f6430382ca2df499e40d980f6059440e9389060603649ed46578f764552273d1f5102903660b2807b09ce0fd436d86ad060620749c4856b2b121f0c53489bf0f26186c30e80490cae) (ReplayFast.packedGroup 6 0x1bf431e85a70cd6060436684f30f272c942ec8251024e00f21aeca01140a26ac4fa828f1b2103ce03a80f30b4e044637e863d2a2103e6881841281e701d403d835b00f603e43af875d0e42036435486b300ea1f5c2e48ad70f621eb43da856b14f603cc6d5880302220d740248131034655cc554934d03e656c41bc91cb09e656342ed86cd0a9213540788211030e08141888349121a0d7ca6b94dd20b61dfca1b825f1856284c50a89370f26283a615c3cb23b627ac4f489330f272cec7d7435d8e421fbc5008959009227ec4ee813125b2214a088c7ad0676350491640f380f601d407c875d0ebe2b5c2b58a7b0f6a1eb43d880d903ba1acc3eb85c91856478c540804901e61fb43c98aa881e704c439086b30b920de45ae80f31432284c50a893712ba277c50689c7141e19d483a81bf1ef62cec85e40f3a2ba0d740798111084d478e3ae91e315521aec2ed8101024e528c40187e8a3c71d7c3ae87e50fda200c6ea804929fa1322615c7ef23c52b5e03d80f90ebe1c8406c86a903ba1acc03a87d70fde172420985d90bae1fec07886c309e61aec3db81f30fda56c41bc91c5024e04c415e803d234a478c53d8a8116ba08b43598c2b22ba285449b895d13be283450786751eaa2cec56b515d96ba49244e989511386273433a867307960bbc249915ca4932d74165933d29ae53741e583cd00f2416c4f5958113c94696aa395baa2bb2cec57d4fe38a9e14ac3184c2b95022d7411686b30b9239a40988fe313a2274c4a88931139627344e18c2b0ce93f8e5ae927118723f8ca6b94dd079615d482d89e9126642d27f1c2cb084e4cf408a80f29d57278c4e18ce1131903e603a807b01f20d6e40d8f0481f301ec03a91a501b21aa41ad87b10f5a1ed4881881701f21afc55481a32ae51afead884f30d8d03e653d84a303ba1afc54083c90f621acc3eb87ef0b92478c75586d115521f8c07c4eab8b921fbc3eb86b323c62d741e487ed0d923aac1bc8dd50422091c098835f007a043c0798a13142a24dc4ae89df141a271c507907505da30ae59d81bf1f5d03ce5ae92652b1e10948548c2b13a2274c4eb8931139627340ce82871df62cec0794c2ba152563c165806901fa21e443d8865111620ec0cf896b2586250451b90c5293925ae28495968d7f0f243d887d7081a3aac3688aa90e0a1f8c8af810f0946077435987ef0b92478c07c8311245a007c35f83291432284c50a893712ba245c61546bf93a219340e493c481f3043c35987ef0b922d7435f8a191426285449b895d141a03e44e346bf96ba043cac7896b13a2272c3268efb2152213444586be92d71ec41bd84270596056c037812f01e217544b5835e9d571b2440491ea985703e450646bf93a20674326435b80f601d40ee924906b6176455385d709e656c455486bf0d82040402481c71fc50d6e03d8075234a036435484a30d661f5c3f785c923c62a0453d85d709ea13cc2ec835b020245721adc0f10d660d6c4e38fd9138609641e58c2a86b703c45ae86b30fde172475594d729ba0d6c7bd82cb00f2493c1e59353142a24dc4ae930901f1493e4f4893312aa493a984c6d1292d3aae5ae933d1426285449b895d13be283450780491d5641d41778b3b04b23d54984533d86f65744615825b06bd3aae5098a15126e25744ef8eab14194b0eac892c308ba20d2961ca352aee0212615cb5d2b1e499485492c313a2274c49889cb139a270c77d8b3b21ca30ac177530981522a7a961d0a92b1e57441bd842705960d7c08a82171142227c44d88511116228c0cf82930dc6192c234845f146e24ec5188e1313c549c65098a15126e25744ef8a0d138e3aae50793b116763aaa932d58f187227444e98931139627344e1864f24a32cec2308df8a49f525c3688846a49301ec3dd8817081a102ca0451ed850e3e428f4ca1906f6275a8f1c9ff122a25644fc89c513ea1f542d783291df641d47bc883aa34b15ac2ec8de50bae0404279915d955252528aaca6d1376424450b5121867a02ca85fc7b50a7e176c0d5937c99e318fc6784fbd94da26ec79d8a169b4732e44fa4d65a6fa538c2ed853f0ed133ce027804d0ed12f7e03790ec90131d745ef47938d7604042ed456984ea064203ac075273d127e2e291ec80eb01d42b486a5093e01ec6b28a69137e33cc3dd87fb10121e4ca0d4cf3893e1c846b28a6900ea15a435289bf1b4601ec3ae875f009204c450389811252169c06c8a4b19e627c419081bd15ca0bc433d83dd2949359603a85690d4a127c03d87211f7a368c03a85690d4a127c03d875f0eba1c842d380d900923594679c63d081a204c4138cf30f6a373425085c50042136c4bd85650dfe19ac0bf95449b4701d42b486a5093e01ec31e87210ad6368c53489bf22421eec85f5121937e29a43db82bd217f33a44f84da380f601d424f85690d4a1c846d18fbd8f7635926d1c56b0c7a1c843db82bd1ac936464d590bf13b915a603a849f0e4251dc2d380d90d5e1c842b44d4d8ad635345ab91110bae13cc3484d4d835e3dc22b4c7c7140a27dc2ab95570ef1127e9cf856900f6036407b89f1093e26fc1908a69037a281c4c0892915ca292c1ef83dd05e2029c649c3eb0cf1261e3d68aa6893f15a403d80d901ee27c403a85a70d4a127c2b38987145a29a4525848d0b7226044948a3d1862))) (q (q (ReplayFast.packedGroup 6 0x52be3d88b1ca2ef120c8bb4bdb8fc62f6c845549d81423832793d341149226849b18f26a8c3534c4f5542b946228344ca831b13c5505ea0887ed024e0ef2a08c5150e31503e50b8ffb1415502638387e4a7d7145433253e58362541a5b0c63d16c142560d59094a7b706ac58e53c5a7f6402a9dfd15d102d321e4c883cb13190c6e18d8c86a2eb064c8ba51fb856a2f9c8fd53b1824a02429bfce3701c9494625084dca0bb284c4ef89ad037a4172915ca43139a26cc8308a46a2a7274436989d4a207269c65c89c697d31fa45f4908aa09b021c5b44e11ab1a56c26c8ca391c1a291a6b2c467145534fe539872b14ed347602794b8966b28fc5268cc91349258ea2a872314e1153615c854c911f119c517465f94961664516846729f519560c9806f27c9104e2b584128b0733cc59a431f81420c7c17844c98dae309a118c0812189085e447819c81e7029c177407581b203cc11885830f62085c6798075217e06aca71876880eb01d403d80d901e608c42d385830f62085c32a87210f6a1eb4a128d7d007220cc2ed80f1024e1fa43f688030da2197ca71822b032206dc2648da3214e3ef465c8a15157e285a264c64701b2077435284c912c519563898654842f160c2b587b500ea01ec06c80f30462169c88182171a3a1abc6b28b690cbe1c443f18d3f05ca176c6dd808712f614ec24f4d658f62356a68ec7b122061eb440b87b5284a454c0d8915d0cd61c443f18d3f1b75085e03d85830f5a205c1e480d900ea03cc3d88231284a169c10b8ef11a3a1b446b2904d1f7935965008a0514061c8c6d14d1d9de21fb43358379032634748538fbd0592359232ac1a90cd5085e2c1807b01b201d407987ad102e0f243da87b1046250942d3864703ba1a9410b950326724cec6be80f1187200e401b8dbb032601448ae822b1c2206422c1c0d901e6195403d80750462104c3fd8d91284a33c42c151e38fa2285a6d1ca051b4626aa835c9d51872285a826c7d114da27548268a169f7b1f444dd4ad7851e2b5a7d8c9f9138a27d4835898e9b2301d406c80f30462195467987210d4a17648e295030fda1b443e8957c906714fc27c465580ea01ec06c80f3046220cc32a8d909a7f1fb45b4865f1a7d384e8888b5916d22dbe5b787ec9b2350942c1c5830fa254e26becb690fda19ac12883bc8cab20cc03a807b01b203cc11894250f76205c1e482bd0f6e19543f683791f7a1f4468e4d659e76271a68eca0513563cec4fa483380f601d42ec80f101b203cc1188413284a169c32381dd0d4a20cc4b181b11a3a205c3d587af0cd62da43f18d3f824a0b9268ec6a50b4e0364323807b284a03c40ee896329e6170c98d83c91afa10648e28d3f2486540c3e889ed1857291c573899e965705ac4cf4963a676540ca7a83cb042d20ce0ee80f1284a191c3dd8d91102e10641e4821704b706c4a144217aa064ce499d832906f630e4ae890a906be1f4412d819f042e226c443423181b21aac079807500f608c43d6883310362cac407881319e6258c29f9526906715ac3da87b11a3a33cc41981a31ac920ce53d8833185629ec4ff8a03138a4f543b28fb090670774174883318571f4452e8a6512f2250c49289d51472285c5238c2b06523e0459d83cd20ea3eba68ec56b14f61eb40ee88170792347416091531c2627fc5028a0313ea277472b8afd063a42a47d85153a17a0cec3da87b1034607249154d1d94f6454c5408b5d1a3a27fc49a8a0112b227e44fa89dd13f649449ea515394f60ba44198d1da2a63472118c0d901e608c4679807523c61762419c833138948b651d8a1913ae41ac4d051538fa230ae52e8a6d14ca25e44a189251472285c5238c2b065244dc59d82871f023eba419c9ff122a2804502895913f2280c41986d30eca2afc7aa93d122a5395e4ff8cb1140908c606c86ab03ba03cc354807500f6395c1608b8728c217642eb922d09ca4ff49bf8230a747285c18e89ec846308c4709c7d114ba29b44bc89251472384ca6d8efb29bd08c64ff8a01140a280c3698afd19621c8c7d882310d714dfea3091112b6a01bc9bcd243267b11fc3e892c2a613471c4d052d9948a1c8c52452c393ea27744fd8be1131d49962bb89f89c27002c52e8a6512f2250c51c8a17148e27b42308e129f63002c4ff8935140228144ac89f9140627744fd86d308c24f4455f8b3b1f5e2bec30585909caf036435581dd01e61aa403a807b28c2104c2ec881b01e246949168a8114f63ec41bc87ed0da249944ff89c513ba27ec72b864d058e029c0364fb194f62a0493289f9138a4f547d892718ae60b2a932c7d11a3a285c4f683cb2679493e1e592498fa227b272bc9ff126a28144ac89f9140627144fa86d31cad48b66c891e3a38a041c8edcde90fd9355651b893b12ca28c46aa89e2a2bb013c9f550bd8f76102c40b4fb193fe24d4502895913f2280c4e289f50da616bc56c8e579ef2211a6c8c7bb081a205a6a0c9d11306395c4eb4c2b93aa574450b4ad7aba23ec4214483393fe245449a8a01140a27e450189c50e4616bc36993d10aea19d456c8461106503ce03a80d901e61aac37e863d00f6169c33581ab03021b3427986c90ebe5094778819310121abc4bd8ad70ad617542508b250fca127c1bc8251100600f4024812b02b202c416491f095af01d406c80f30d56) (ReplayFast.packedGroup 6 0x15aca3856a794ce36844dc56a588f227a2b19c049120658ca4abd15d081e011c4ab56a18ad65a82b51c21b052e09fab50d48f0b095a7e3e389f4ad3b1f1c8d989c4ad37266c4f489ff0636290aa9bd53714015a668fb8372ad2f186c5c64ecf87fa3b3a90bc75b242d5a563ad86cead270bb44f75325a64a285a9c6c049093a4e32b48c4071b155a3e50d83d713e15a362c789e4ad1727645bb8a1aad1315042a28688ad0f412451c56858b1e2922b41c9d12d03290c4f48767133559fe52689db13e61d9c4d2567da456292237dc2210df61b22b3dca2b0e4a28a27c4cf8914c559e62478abcacef36ec739c0391ce559c629f853b194159beb378047162a1a2a05ac0b502fa0562824ca6d2ce22972755d3811d553a5e50b8e97209159d638287ecace7322c4f056718b5a28a2b37c68f12061a226a2c63b093a351458e566d8a7e14ec344566b8d16150c3475669a7d6040c5b486650fda11cc8cf53eb8bb636ec28993eaa64f0afcaa9836f06ee09349934249856e3d9c124871a99cb339453b56679486289452d89e927d226da824d04914b959963d787ab044e3802155c2ab048609341b75531844654c42ec56638f5a1762867c6f50c7a433ab30d65f0cca145401e565f8cd2094c332565dabca27cab2dce952c5758ac52f55b98fd20ed4a0895b8acb324944a189791589595e490893f12e22b1218ac31519d5595614f9653839a0832ae3d5c706e9594631f8cec905326444d68a131052271ab27c8df0ab159360db81930411592e27084df0a2e1592b24c64d0c9e1b4422b8e10ac8f07cc708564593ee44fc4d556438da63fec65c89ae864f16c419353aba75628ea992ca6d14524c944cf4479938611e44f6563fac7e27b2b20c7ed0a3a467ab1fc9e913d627bc7fd89e0a81f2864a078a12ac7b454c4eb563b86260bbab1cc9e913da1b4c4f75637ac521f24839563584a206d2b19c271041958c6200928cac5f09541e34b97972e1f92a99ce510b3254cc2bb562da84e1f249a1562b94b6284c4db943b14b958a6a2a87f8ac4f3344afc4b0b96161c7ab12c7091c15588e01c80370e3558862b084dcac3f0adc7b390a105c206cc043803cac3b19ac0f98666ac3733448b084808efb109421483790c5e1df43f65227a44e1d02b0cc38d0e5e55648d987730ee21ba437384250c622b0c82b8fd0ac2f0e2480e56158da218bc869c7ed06f2434ab09c3d3050e10a2b08c55723221dfab07c4930ce54a4694880c8ac1b187420488129ed31b9c7b4560b8be258260b38632ac0b581431b560782c618dab02c7f908421dfa294c5291585580e24685acac0305ac7fa8ca4a5d305a497455ff82d6005406455fd9b421de439189baabf70a1c3bd55f9809257de20495f5820a0c02af9c4f50eba344a963c6730cea57c424a92c7117957c655586731ed6124c2354e4b8b32163c24a91ff0e7a46dc2568e4b184d57b689b8c26abcf08c416455e58f8227c2aecc6fd03564904aebc5a70cd5404631e9010aba72bec55f55cf98a20fac2c752e186864b82ae5c6fd19aa3e8a6e5c7a71b961e82adcd1c50bb93fee3918ffaab671bf436d506786f6419c4828988ab572b64423559d8a321592accd49502024222acbc2a3035e562263fc08118fd437e77d958721be2b0aac3c6e521553d1e0038f46a977167485a5491803e52ea992c5bb193544a615e9490a057016489445bf8b7e40aa7acc3b11eb131f63528c7c92c71dbc4b14ca18f7a32828eec2ef0152029c9924cdba416336a193c32723b954b6ac795868ae316642b84ca59e1632927a3cf0b1e8d3e1682d8f848ddb1bb495d50b5801642d256bc67d15ad355648d8d54877300dc1dc50bf809e42faa5dc5c1297541663eb952c8b37166c82c50a5ab6a4292605c18118153e963dd8fa49d8724547615463857e518aa48c14f292144a60029128a6bb190c9ae5261856e4982566c6c1159947fe2cc91fea80f2064a034d5187f23542863d0c71ddd4ece15f93b2a59f4b3c0744b8b8bc22e2a828c69b20a1550e194912e99a31d7c66849638cde258a8c3c7bd2a8532863218ca09aa718ec6a94d8d8c7e36322d0c5a1230d3b262b585dc9b171ee46c545018c8a3b221f0c35707c103be40e80ee89d314042744a8f85822a3aa71c7b129c54f3619c93ccab1b150424e4a998f7a2a62883c501220d484e3dc921283df18ec0f7521f828a487aac4c34b1259560667086310c72182c0b6547b984e3e4455e860b28f555d6811846c9f5f1b947e685730c163c847d783cd050e55ce3bf862d085155b611a823d187e18b43c04f7f879e3dfaab2cc3903260ca47c0837b0596020403c893d12d22474a9c849114863e8c3e88a46892341d442386e31f22309c39684911579558e04085f121d9556602c805b0855555e31f86689f471bf47d155558f76385c0e4840b2519551e305954582c618caa9cc72f22a219d2a94c72d153d46a622a858f0c0e13b2862c0791df641d4862802f184e235c8d454fda9fa41d40528f908e7b0f6439e87f8aa4f3bec83a8b3b184e12b4a8ec7392a2306fc33a4d0f8cb2343a740c6f51d0153f677d90751e9e211aa69c7bb102e0c243aa8753229d4f1631e86fd0cca4f1433354c386f60782920c63d0dfa4902a5cca5b14ce29947fd8a26a95f52bc2eb93fb0cd219b43d987112145)) (q (ReplayFast.packedGroup 6 0x31ae40d8412878f31ac17e80d9271215ac12485d700a239ec2ec94f3273e1d5402884070206088c40b87af06de58bc1e38e7305364f82635cc6b0ad609242eb80511cf60bf4a79933b267e517499c4c6b80a215ac12485d71cf601342ec82fd222256ec3d2806f024a101c1119235011e038406f8c6b16d218fc3358c790cc931ae203804d00a21aa499d8e3f18d61c8448196330ce635ccb5290252cfa599c99886d326ad31ae40b915b0f5e31ac36e4e3f944e29945338a5b0da632c42ab8c812d4e064c71f536f80ae248c4a08a2714ca29145338a5b0aae1b4c6889003183a1e0431b896b0e4e4b7e0b1919096e32dc40244dc381160b9a33fc7bb19e1092612493890cfe4e7a60bc56b22221604a4785c70112300631f966096e31d5440e82a11b951c263dd830e8cff092417e80d90c3a186c5b887fd100e372c3848c170cfd1c2640387fd0f56092430d856b18021e7c38496d30e1519fe124861b05fa03645b887fd100e372c3dd9389150a18742fe867f08ae502c14f80488cff2dc43dd824905fa03649c48a850c3a186c2fe856b29e644442c085c701c24b7c04480df26de19fa5b8c2490c3a186c5b8881d1b8601225b8c56b16e2594422b824905fa03649c48a850c3a186c2fe856b28c60adc3db946708f601540c58755080e145c3d1829f281651fca40830ea817015ca0587c326623b6aa31c2492712187430d946308f52dc62b5965116e15b4e30d81032ae313e42ee540b94d224a45258a2d14de27c42468de715564054ab84b718ad653cc12482fd01b24e24542861d0c3617f488885810b8e4b7c04480e101be19fc5b8936fa8c600f4a31856328164dbcb63c2a5041e094c3d154639ce6476a998ca65148e28a49f489baa3b70afc02482231d720dba33fca69125226045258a2d14de01242468de7080e19cc33c8737036e40541828afb13e10926124867f273d3e3e1a48f8e9a0f1f1c534467f8cfe4c343fe856b1a0e19fc1249425261a1ff440088050c3a186c17e856b00922c046788189031a4cec13f82812a0653d41e595d12671092633f861d0c36476c99885a708ee4c3c081803d057e06a402482231d7218fca31866706de0924b175331a3b60bf42b594f326621eec40587fd0f5e1eac88885810b8e038406d861b0c3a51ac223844b06f20124a7a856b29e609ac1368191032646fc99c546b95024cfc99c933b071a4a3a998d6c70cfd476e33f856b261a3d8e3fe96508cff19fc30e82fd1ec6115c98790532dc542363f287e91fe641966f49064a0a747148ed8eb49ec719fc17e93c30cfe0bf42b58bfb181353cca81933916824cea5fdc81b1ec52d061bd892e8cff0bf4b72867f0ffa1eec5a084572dce5b8a5a0c56b29e644442c0806f0b8e036c07088e129ea4cfc99c83171b364a3c829933a91c32e8c3f483790dbb2a0416593388cff0bf454286dd08ae19fc74a933129f519fe17e96e52da61ecca3386dd04460dbc1bc818b08f613f401d805508ae2a1430e861b0bfa15ac2b785c90fae48d48468b411002554c14082b30cfe51ac99594f5268e015c99d8bfb237e10ac165806f1f9a04542c285c7017602144338865107623840cd85fb2d6a297a36ec2fd2da6519c3d996e51d82187430d856b29e644442c0806f0b8e4b7c070808901be0c24b74871529ea4cfc99c8317059a366c947819326760de460486dd06e15ba62c085c725be1ecc18494f30d525ba44088ba30fca1c84b1986d120495ba640d94f30f662a0499c82cb06f2063c1b756e7a11a1fa2b72c61b1d715b8e74a93470c96296c52f8a251cfa2972b70c1b72dbf192c52d8a5f157e2972b69c56b19d95b3e3dc96c69bcb072c97d4d8193e21f0c4f642fd9bca0bf46c096c91cbe1d5c32087b90ad62a9c3c4849d0b4e1a226f2c2fd1b0215acb6494710f12397a6bec7570c821274031804704e646543c786c885fb36043dc856b2d923794b69863b0f6e35f43dc874d101e205cb58868b103a0bf4b674d7d9afa1ee4b69856b1bca5b242eb863b2cda39ec33296232cc135f6b69863b1bca5b246c087b90ad650942eb8d7d2cda39eab67c7b9102e103c9df82792d9d5ac63dc96b0ada73604b64856b0bae40d4a79939f0ad6175c81a85d91a96104c40d96d30f495b6e77882caa04b40949ac4de59bca169c3dc856b0c761edcb648d810bae1e24b6d8816adbb29cc4df8cb914355b6e0c188330a2a19aa6bec56b0bb253cc3d281011af937966c08de52db34e249cf56d78f721d8c6c596d5901e0ff44134de59b024e7c2b596c90bae40d4a7985d91b02104c40d8de52da7505c027803b09f13b3e40e8eceada31f0c9db4fc58f8e3f129c4c81927115b3e24e868cad9b5b349b7d36f19595b364948981128e27c45258a2d14c2286c4ec89bf24024cd4327954318a206e42328ac4ad97190c5d056c98f72186c30e938c85330e7c14c84429b031ee42b58d80a6df1f0c9b756c58f725b12b63c56b2ca15b16321966cad8704142ec53e18ac61e8a6e9ca611ba64f82b60ca13142e26b483089c6ad7f28a4b5ecf1d13755aee5128f1d136d5ae61478c8119fe2722b5bcd1114515ad66888a24990f321c4c756b3920a26cab58cd3b102d4efe3b093bead5f041405a5025aafa1de43bd91032776418481256ad82d6263ab55c4a12c95463e8c7830ead53) (q (ReplayFast.packedGroup 6 0x52d263cc2fd073e2dc45e687830e4251d25e6c39f16e2209c472830d0ad603dc40a8d3b081d2dc617e830d00ea036c2b584130bb231ac2eb8b7109e6040401e8aa90c8a1fb4a4a83c706f2093412887fb206a1edc6c991110b020624540808f01be4a3c10491f0873f0c3406d9255179a0fd41cf8df6979b036c18692550e0a239441380db179a1d74afc4bcd81b60c3492a87051b6a20543d5840902ca0122382c7051799239606d830d009a334417e807511ca2dc42b587831c5a331c54282fd01b601341868cd100ea2dc468348e581b633441868c7918d638b418680db18f231ac54282fd11ca33446a693d7150a036c668804d061a1e9422b85570962123493f4d4d809a341e68394fa98f32a1417e88e500ae0c3406d8cd100ea1d7c0268b71104e03dc716880f102a2a043d583c9275a2d743688c791a9a1f1c49a89fb140a27d44e295430c16181c246855719025a748c885090961353654280571436251c52594fb283627c430384571a9a37e422d8a6098f3036c186875f009a334417e807516e22a1471680f711ca31e4683c4570f492dc62b587a528e211dc3c98fa291cb0bf418680db19a228044728c6b1a0d239617e80db19a228044e9830d00ea013450a8c3903261f1c53487a51f465aa2186c30d05fa187430d88e501b22dc2663c7c7150a27ec6c68a0491cb187430d804901b609641868a85198e25845fd841b0bfa378cad285fd150a331c06d830d12c2106c5fd825911ca378e4a38a2d149629cc555848d1bce400c2ab872d096a18dc09a80c1063133c6801901a998f0c3417e861d0c36036c0248cd117f61e0a60bc6d10c96500a472cc1124fd0c3606d861b061a0bf49c4861d0bfa24e4a45430d99e215aca79845705fa036c54288e51bc61e0c71685fd1c7e1eac3d787bb182e390c18685c72d4216146f5808d0b4e4224849430d81164f4c663830d036211ea721c8eb182253c271fc0db0ad6188a6f1c61b2c4e036a6c6c48d0aae390ca794cf199e2239454282fd01b625842fe8457291253ea678c0db05fa23944b085fd0ad6522412449618c3a186c49cccd10091239606d856b11ca4c343f287e91552049c09685dd206a4442472c7d71d822a1417e861d0c3617f406d86b30ad615bc3f785c91002300449c94f308ae258481a88e5291e5a842e38cf1144a192cb2486d103261b1ca1087b3198e4e5a678c0571822247449e8a0f009229245218d1104b2155c325964912d612c431b823d09162ca2604c33d061123964a08975142a289c5228a670092096447249618b4e4902472c5571a2212c480186370912058c41e88e511ea17ec3a190269273036c600861d0c3617f417e893909e625842e395bb205e37ac31e8b250b4e04b4583496181b60bf42fe861b0c3a2004600893909e6258481a8b138dfa525a4b0d11101122aa4a494939950a5a842e3856f0ad6523c8888457017630245898a2b127225845058a21139227dc024832906f609647bf82cb206e3f340428861095a1cb48804b138ade15aca47911108ae02ec60487d70b92015c608893d141e012452489fb139a09642ab8d11065212c425b8b131f02122c41e885911ca210c2fd80190a1a3c7263cc05715022d7460b8c11141e29244fd89cd2256155c7c083cb06f612c490094ab0595305e7df89ee981325044ba8a15144e291453389d31402576c024855706f609646888f7f059604742588fcd09123d72600c7fd0ad65112581ca5b144a2aac52144e78ad6175c2ec81030532456c202923528963fb488842cf948e2aac51440db859e4e2406d939e8493286c4ec8b41140d036e17e82cf01b215ac12485d90bae040c0828b0301b620741fa84e6960715ac81a91970e160f1e31f81a90ccd036e2b582490bae176408182fd059e036460082cf271215aca7982490bae036c2ec810502060bf406c91f522b60f1c1e4836b0092147c2778533007a08b4b6682a503421e9c3ff856b222216043db8fed0316037c10443c78ad609242eb85d9020a040c17e80d9102e1eac3d791110b023fb407080df009213bc299803d043a5b1c1b796350d050b3e124856b0bae176406d82cf18d64e7c1fa8103020a0afc02484ef16050b3e17e83c7059e4f0a1e3c2fd059e209c06d856b0492175c2ec8103020a0afc024853f09de36d407b8815007a1eac1e4836306da0f1c81a81a9151206440db82ed29e90f1ea79946a859f036c2b582490bb2175c17e82cf00ea0f1c60b953d289639ec817804f1812205c678840e9813171c28987ab0f5e1eec98d8b07006e048c115933b181206aca364c09950252340d28191036e53d46e49502960f2da401e87ed04a2199a1e3d03518110b3e124841301b615ac2ec85d705fa040c08282bf05320b3c3ff8363080a1edc3f680550da22da4a7991112b764cec3548fed29ea062c07080df251a40949ac93310e4638fa167c36f233e13bc024429986d22c443f640db84920f1c635939f0ad609242eb80511cf653cc1e383fd01de176417e810304460a6431f91110b0259847f686af01c2036c14e8443160e36346f1429984920f1c077856b0bae014473d94f305fa2a146359339267e015c74a85d902060ff420d8259009a44442c0806f1fda038406d8299007a13f48ed83790fc21f0c94782cf0bea24945148a6d14ba0cb40cd8e151901) (ReplayFast.packedGroup 6 0x1bc1ad85fd1b2a201e54092c3073e2d04a6a89de873f262c4e189cd17c2271a158cc01172d0866986839e83e3036c5908475043207c41588471273e15ac2ec85d728be201a590cb2101b60ac454981f1043215ac2ec8c6b0f4a44449fe806f179a21143dd9378979b15ac888806f01b64ff46358a930f72190c3db82b526f12f2eb4d8a1285632c8406d82b108ea07c410c856b0bb231ac2eb8e7b282e013c01b8106964307c49cf484599e6053c40b42b181b615ac10c82b089cf0d2c72443a58ad60ac6af48bcc83e308640f88de701b611d4b67856b0bae176488882b10076425c27c42b18d22145412bc1ab244507c66f38219074a139c38a80db08e23d9c15b856b0bae465c66384f90a7e08740d38db506de095c85087ab07ea07c415844e79bce036c1d284711ece115c15b82190ad631ac5d295b5232e1b4412984e717f62a0c0378e890c9652a2419c3112aa10e9642287150432379c5e580db15260adc2b585d712f62c8401d83a5106613e410e81a71b6a14ec85082570f5637ac0f8c1f12979331e111913a964315ac2ec81050bae25ec88880db15260adc34884ef2a7e37ac75c804923b6071c0d18223073a064441387ab1025211610c8de71796036c549856b056e0b041ab84a30ade176463583a9174a444427385d71c1e490c368941104a64ff403784e5045a44940ee8cc7295211fc326819d110e223444d8845003a2eec84c8a491642268284cc72327a2085435c4bcb856e2f2a829c2bb1601379e10c8de701b611d4829509780a2036c23a856b0c7e597c0d4821d057e1a9434150538ad61764081954aa037102408290969fef084435c4fe593b246fc4f84de78ad608642ec81030bae036caa58457232e39eca25821d057e014429d935d1bce36d474a87ab1fca5b84a5e4fe59d2a0afc34181932c6a19441b783f52cb5379e2b585d701b61764081954b289639ec29d935d057e456c28f9197043a115c6958c6b233e0dbc3f683c90da2192c9a38a5d14be24844b8893f13d2296c5098a879bf21c8cb07421984323f947fb939f1fca187430d8a87073a476a543c56b04323f945438ff701b63f0c2e084751d424444037861d0c36209c6f3804897c30c8c5f04de7856e101c6f350098c762e827fbc0db08ea18fc709438794e6275c1c38a049fcb08642b580db08ea44447e185c11fda177430d80db1a5613e27b8c697177e05fc6a94e2d9492275c4d08a19065e05ac8cc80c513de025c6cf4b218142031a403d5b11bd2041a181c161203909c6205830e8433187430d8219009101860308b21220d086606d8219100e187430d856b1ee209c42388f5b0bba0ae43db818515f24df2138cf7101b60864400839f0c3a2d645498271101a186c888806f1d424e7c15b83031c593f6e3398a689ee3086406d8801073e4ef410c80db10020e7c7b8939e8a4f149c8834f71843209dc06d880d1ee13efe3e18a689ee315ac2c091110b823fb4b4c439f9fe61f943f4839f04aa1c625fac7b90c862fd271fc7b91d69086630e861b043201225fdd5b121163fda10cc219273e086430e8bfb20a64c3a5fdc56b01b638fc7f987fd100a56d410c8bfb1d4244447b882b529d13dc6ada924300de3a2499e4f5d8a12140c3184eb58d3e073c321868a9ce727a49a996809c8737543f64e3f84321874721930f1d6a471471f4e4381b60864888954b025a38fe6f487ed273d37ae35586fb8042137210cc61d0c36012430e861b04321bec57ccf6723b51bee2b580db2b6a3a2415b8deb1d2a1bec203861d0c3600e4238817722223a8403796cb1c5a2a945cc839d0ba60dbc28e826b0a92110c188834515f229b45238a5d133e27b453789bb1cc61e0405091a095f31f0c5398a6915f22982716ce89104e379e7d28c0ba486543a10cc2191816186c30e8e2c981734ac06d4219981637ac74a840701b615ac41388110f5e34ac10c96d321310866081803d04320dbc126827f036e552c22b96de9a5700e46f34c0b9bd6101c30e861b1a56209c6058e2d9de6476a605c8270076302c7ed4deb8df6036c5d287ed233e0eb46f3c4712a951bee20387150df6088c91a4bbb931a2eec4ef4de38e462afc3bd82351a31331e8748a4513d62f8450a46fb8c3a186c06d839f233e476a1cfc56b08e214548d285dc861b52d44fb42fd9f8a511a06dc0db073e1d1c17e80d9198e0c342b586fb1adf175c2ec84f302022b74a4a46fb873e1bec186856b28e21e92663c63d18f31bd480446fb81b60c343a392552be61bec3d58eb9102d23960d98f70873f23941cf8c791ade331cad24c2381420c8c83f8c22998f15ac6634d958f76364a6c6c88b1a3135be17e839f1b2a31e26a6c63d2cbd31e606d830d11ca0e7c17e807518f22a142b594fb1a0f115ca794c798ad64904a3894f2979b15ac7f24b718aae50dc89e86751ed619cc12e8c27091612b259fc7c7167d23961cf8b7111ca1c845e694e72b4a1f1c39094b4979b0bf41cf8b710f0523961cf8c79179a2dc417e830d11ca036c07b878300920ffc6a695a50f8e2a144fd8a05138a27742468557062e12c422b8d069a9b2a1402489d929f627c422b83171a0f15ac2eb85d9251e44442c084f31ade04041bc8691011e0384a4a824f088531e606d856b154d2f361cf8b711c5a0bf41cf8b71179a1e0c3908c790f8e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e242ef855f09de14ec26e803d1ece0084a4283112a1d177e2b585d9020a177c20380488bbf15ac2ec8105056e036cada85d70022205c3dc8049198e13447b380210ac254fc26e421d82ee00449c4867f043a177c9cf42a7903a512c73d855f12121e7c153871c8bbf004440e80ef0ad60fd440a8bc10bbd1a0e00f91ce843b1a0c33f8177002215ac10e944b0eaa177e3a985de8e3f190c0254255a2b602e210ec17722b6036c33f847508ae00449c481f10ad6175c2ec8e7b0a760414081855f26361c7c7f6821d07922a04b4193df1db63abc615421d8ad6465c10e82bf0022036c1b78255049a3b842c2471f8b821c7c270806f003e4dac9ad8dd28a0b004440e85048e3f05e42e0871e92c3170483d467f82ee19fa405c01f041107c634d80d882ef036c0bb847103e2187430d801127122be49cf41778c3a186c02481f116b2187406d8a9302ee0044888880b103a0a841fe844b05b21122405c1f12222036c5498ea127fa00449c4939f00de101c15b8c0b0f760c2418782d904e60dba0f8c61d0c360124008875503e23d6c06d847108ea4e244058ecf103a0a841fe80d90f4e20443d084c70f5e1c74ab396a0901707c4008938910164e7a4a6c7bb0816074ca90480b80221d5406d847508ae187430d9389080e476c1118379264e074c0e396d126d5201e1a1801f2ca91c7ea48834d01d11a0eb6c80108493081c0c0827e843725447cb894c83eb3efc53241f18c36036c2b5954b1a5644440929570811f16042cb88068023036c124821b12c2004423881f1101607d4390808f2bee2f2c32282b9043e069ca59408f8492004410d871f03e2023c02441f58492004410d871f03e2036c238808f12c215ac02495f7179601d432282b9006e087c0d38ad105be0b940c886830afe07d4b55471f83e2036c238880b011e11d42b5804d19a21d7ca4b82b90e3e094c9be85d89017036c2b58c6b2b62422cada8aa9011a0ae46ca84cf85ca0b841c3c1a306a5086e30e861b009207c406d824908e20044267861d0c3611d42b5875f292e188c15c8d950e3e093c12a8253070e1ff440590a32b6a086c17281770892340a267c56b1b5613363fe86228563007c6bb410794be266c4db93bb11fe284a008c1f105620044047c56b1095004606d82490562258423881f10ad6041c26695f71b2a2f2c01b84cf011e0042267c1f101b6092426681072bee0ac44b08b40802311c45e5822d00ea04c423a84570ad61e0c59087210cea06dc0088b0b167e2fd4267858497eb0684104820b05460d3a5e5d4f916ad2d0603a847508ae1704b55801f2806193c9f187c726692c8660b8f82899b133408380db049211d4158847108ae07c42b596270c8a01246ca91eb0ebe24e41c386c915a21ebc01e81770da2093c12981911642529c02383510885133606d824908e2216c01e8475020e115c0f896270999041e06d824908ea0ac44b0847108ae07c42b584130bb231ac0838105020201d401e8aa90c8a36543f6949506f2093412887fb0f6e06245a0834f040e3bc48f88cfb05921c14a7881991352262418d89ac968315ac2ec886f214a01bc54782ca820f15ac1588c6b0bb2092406d847108ea115c0f881070206216c09387ed0da23654590c64b0e0b39cc4e84107807a1c14083496181b611c423a81f10ad61ee472f86410eae2a9c9e0966f20c652b2158c1f10492115c06d84750562258430e861b28ce1d7c60b9496899b19140248c17296d0ac606d81f1049212ec30e861b0ad60d6c1588b21099a36547b0856b08ae11d45e5858516822aa4a4b4bcba3ee49e45e54b4188ea115c2bf84cf069e0124540817b044a1914a4b86cf0da2174c09783791682064c5ad91f10c9639ca5a0c65305922742266c249164207c4158835b01b611d422b856b03e61334368902f23ee1fa43fe8d930c962f2a590c0db03e2187430d885b155253643f244bb8c3a186c3dc8757295a519c25d8bf4961729cc494898114c2281c52589a313b227c46118f6b065e4e8249cd6d5102d23961a78206849309240f880db0ad62a9c2eb85d909e625ec4728b59007a24e497587891cbe191415c81a7043e01d42508683032213740db81f5214656c49608721296124e60268cd1020d2396124867f874a036a124c93903e2036c2b58b41049256d45ac9111291e13cc4bd8ebf007a239430e861b03e2036c6f580490437086c32282b928850e1e01c80370e3e525a124c61d0c3601245a089391642036c1c387ab0ffa1eec4058b0b222201bc2b585810b82552c8fb81290a160d442238eef049247c43e38d9b13e9142e3528d82870f07c43af89390ad6444403780db0b021704590861d0c362c2c31e87b72a9647dc8f594970cfe06240c186d10cd21a9408782590b02165c8638b5d073e0ff413f8281070e33f44e243878b02165c94782cd070e08ec3c0850b26f630040088e3d1279300660087c713f640748cc813715cd30065038a4b203a0f7c5734b0b83e21d7c06d8b210c3a186c5854bfb88164b8a5e6d4c91a7a262a585c56b0b0217048888fed1616552a5a0cb4128cd0e7e540839f258642149684b0b806e2c2ca4b4b4183e21d5c32087b901b615ac2c08adf1ee238fc0c48e869273187430d893903e12c860f880db0ad656ec88885970b820ac4a4784f316422d6455495b09643) (ReplayFast.packedGroup 6 0x163c82b95a7069e17f466182590ca2285c5328a0306520dec24a849327de3dfc1658dfd00f236b2328c5fd1986025c2ef8abf092a124c3e88afb129a27722efc7d114011746a9789f8899b101c00881d50bfa569c26689cb1222260c4e989cd2c1e19cc33a8495198606dc57d8097073e270a266c0110bfa29ecad381d504b2133451c8a47142e2994ab1858f19860ca424a85d1128624949fb8a6f0c62551cb0c9281203917465238943124a004451c835704b21fbc2e487d70a0b217442980452a8e04f42f695ec899b00442fe840702ee172402b84a303aa131c26687c30a0a292a266c01103aa17242fe8057094613342634527812e285455f8495092606dc57d839f13bd13360088a7b099a17f466180970b1e2d94ad384070c3a186c3e18527157e12542498afb0ba645fc3fe85d08ba7209c90d89f08ba305dcb2845278f86101c0bb8a690a0b3d8c8bf44cd802217f4ad38407123628c451b8723157e345c24a960f036e164404b8afb073e278a263ca7b04b212eca72834f2b4e131c51c89251286291c50b8a5d14ca280c835956306520dec265d0c50595131ead3826d070e1b4c6588afd20c21d9490584c7127a27ec50782311e89131e82b8cc3297631fc3e88f550882280444980a703822afa25dd5a704b2101c1df8a3b128a249c5248a6d1432275c52f8a672d0a558c77d859116760ca43b28ca9194a025c61382a7134212b44de92e118a227ba1dfd5a7077e272c4ea89311222260c4e389d313a227346a08f6b2c1e19cc8fe849519860a348c88c27094f029455e43bf86ae569c3f783bf147224945238a5d230211f6ab18449ab0e3bec64243bfab4e09b414d89211486296c2c78cc3157e1254249809715f606dc4f4839f8f76367a14dc6d315fa1d94636920b08c205ec52292d9141e345c60e91fd0a9e309c463849682f732c4369920b18da1d9457e835720ae163c66182312ac6110461380a5113623447c982150e4e05ea136c93b1462283451a8a370da633fc57e8723258d075613687630f72015c008829b03aa354a1c3c7d113fd0a6e14d94e485fb1f44502429b8bfa29ecad3876305360bf41a7cd1b13a90bf612c82fd124a250c5238a1714ba280c83595630b1e0ca41bd819b1df6309c5618f8105962a7c03c967885fb096417e869f039e1a34241858f29d90bf677882cf124224fc52189ff142626dc9018f811e721e7480e872721210b3e65887d1158d0a9e0cc8aaf1af502be2c78483015d0a6e3b187b91472272c51a90611d6a26c2136c407057e07e60bb96ca80af004453d85fd00ae5b24a2b41c794f64d24ad386311e62071c14d826d03f10a6e51584a72d0909b636996b483f3092468881f9139109265158c0514bd07e6b5a8d111e1a1934a5d8a20838f519451d40db8fd241943f2405784b217f400880db0e4220043b181c706ae29ec2e487e922fe467ca5c84fd00ae4cec99c82cf160619cc0478b470eca47f4613889b11a208540fc817b8d72149c32540db8bfa004406d87b90ffa1eec0bd81c7a67e1f0c56d417b94f61fa43f28379075a1b445b486dd267658fc9b780572672564456d9459237e023c118864a81b7101c0bb80db19d905de3da85d11619036e30d84071022209c76080110c3a1ecc31f91db0fc611f4b2085d31619023e5188a3b143e39f451b40118ad605dc55380db011e00443a38d6f0091036e047801102ee1d1c85e80ef19a2013406d959b0ad6176420c81c72b6a1e942c2817b024e188c15c9115070e0b920e3c0db038e004404781770e8e42f40778cd108ea115c026839f0e0a33bc3a5421d809a01443dc8e5f0c8259ba0e3c17719a201342b58799011f036c00881f102ee186c30e808f0092004440e80db2b361d1c2b582a107fa09243d391c12222131c2c2408f8c3a186c024817719a2023c06d801103e2566c3a393890ad656d40e38967049202345ac858508ae11d426384b90f3e1e9c6e086d104da09bc1a980631022506c3d790a303261f1c32889fe838f15ac04784cd02ed05ee56e803d05363b82047d4670022036c0f881772b361d1c0bd824910b600440bb80db03e205ec4b39389043a023c23a861d069e1d2c36882fd1b820a7c0e384cb0419092656e803d05361e820bdc61d01b600440bb808f073e05ec9c4821d054e201423a81f10e8e15ac1df84bb0c8a365412443bf802205dc30e95cc873f216cae64249869e3a241df839f00de04bc2e986cf299609cc36882491f8a506a047c177089208742fe856b0b1201bc6ca808e889357bc06d42a78f2e1d2a10ec61b2c4e05de008938901b615ac0f881770bbe087423a8471054e175a10ec1770022177c40e80db043a2a4c5ac81f10ad6175c2ec8e0f089214143c4874d0cfe0ebc838467f8ac21454a9f87a909ba0aa4010444981b62a4c008881d07ea0e745da92b5102a112401087530f1a49422efc21d02ee036c2b585d70bb256d42ef8e7b009e014433f953d0e3a528420791c5056a35fca18471daa7a39ec02787af0f761c741a991c522291c7673d804f03464df233fc56b043a036cada81770bae177c74480112712512c23882b7232e456c7b381a705ca20cc16f45df8ad605dc2ec80112712177c3aa875325d64e7a2efc01127124e7c0bb915b043a0adc888806f0ad616042cb80db16b256d42eb801103e2)) (q (ReplayFast.packedGroup 6 0x330c2c78633017a125409a92fe956b330c2c795a7273e0e7e04b8b650f8629a455f8ab5036e0e7a55aca69156a27c256dc0571186539402b81f10bfa09640088a7b053e330c04b8adb2b4e163c5b28af914ca1ea44f64af980ae07c404b8adb1186004453d8ab095b7230ca12881b07fa187430d94eb2b721f92558c7d11402124c41948c390362e8a14fc41b002228e451d8a370512509471342898e4628d43698cb115fa1dec55f95f1046a077c461829083e3015c90987971dc502be2fe80ae80af015c0f880d905122ac456d8f03002228c44fd8a0f148a1d5440c92f515f227344f2837b0796301ca1989971f7a007c61c9201053e59321c7c5ef23fa551c256838f184d2b6e56d8ab1273d2b6e0f880111562015c53d875504b217f440c92f50ba22be456d892512f2285c53289d513da330c05395ce95f31eec94c4adb802217f402b8a7b03e22ac440c92f50ba20a24251876f2b4e177c3cc94090b1e125482b8b6504b2346c8fe87d115b627fa558c057226a3b8c0088057226a0a2425181f101b229ec3b785fd15622be420382b71c5209645b2858f1986415cad38b3f0f86285c52e93f723fa396c8568ca8967f025c12c8a6f143629a453091fd092a31b43d489f10f762fec184830f137e0c4419e81b722fa32944d14af98c3a186c31f962515f12ac600885fd00ae1dbc53d91351c520a2425182590b1e330c82b95a7167e17bc65186310c663d742908559026a2ac259fc1f100ae44d400885fd14f638a45b2858f2b4e330c04b825913b2286c534894d0e9627c256dcc6d0eca00bc56188df153e1564b0342898512004402b92f515b50a2659f939f167e015c0f880d90eaa186c40c8dcb053e09bc8c987bb28120a225a0c7d113f12cfe0088057226a2b6e0f885fd14f655ec56d4b21890620162c78f0283e31ee402b96c903e22fda3c4d6b31399137e53d858f13f50a26008827305120d3426f87d11d2d137e01280110b86187491f817902523a6c937428993fe27dc9f18b2684e728344fc8a352a9e272a0fcd01d1b4105de8308a1280af07e402b801114f617f426f8177148a24744b4893d1462291c52492d9141e2afc68b81b704e2236c5f488050ffa09cc15a8973060e26cc188833d197242444cb96151a0909ce5108a4728d206c4352827308ae555a139c57900de450ca764271a3fa155c0e2913d09161e22120c7a90b1d084e1a4909482ef015c26f864703f20b040088a7b04b2187430d85fd02ee28e44a18979142e29942c8858f183247f404b8495092609c44f6840b29d618fca18417789be191c0fc80570582004453d82590c3a186c2fe8177147625f44a289271432299c59d85910b1e30648fe8097092609c44f787bb056a102c1848273061e2fec188833d140a06dc4de89a102d658041098b31255a0a2461f824084e332f405480a7153e218c34380830af23d74236417783f2015c0088a7b0bfa09c40bb82d38b22025c12c87bb056a102c184830f17f60c4419e81b7157e28544ce89b923fa34140b5809f051e079c2f68ddb2a0208ec169417783f209c40088a7b0bfa164404b95a716ca137c02b82590c3a186c585892d0fa2277420381770ffa45fc2e9c7c30ba505de15b8177160124b62c7859116ca2ad425182c1142a51848fe8b0d0a9e1c9c848877f13720a040d886a5069224b2586c591014e02a465e90570b1e2a7c42c88631196020c24c91e70af12c2e53d90570b1e164499d94f501522abc55acb3b1f5a2afa557d1fd144e0714244878d0db20b4a138c1f900ae00442fe8a370e4619cc24a849312ca246c53d8abf036e164404b8afb04e2278a26fc1f9002229ec2fe95a709be291448e8a31148e292496c8a0f14864d1c7fd91fd1a2e30747b586d308c2153c3bd8497051a4b2a26fc0110bfa07e453d95a700ae0b0412c861b0f4a085c5b2858f1986120c04b84df14ca1ea44f687bb056a102c1848973067a1aac2e280212c9509ce3dd8407056e3e94187882704e648d23d4c0a92949137e02b84df0f8629cc17e861d0c360ea48ed44df83f2004453d85fd00ae0b0410b8cc3012e163c5b295a709be296c59d8493157e2bec0db89e904e31eec15a827089bf07e40088a7b0bfa015c16082171986025c2c7848316ca09643d295a719622bf40c9845708c21ea449887bb056a102c1848bfb067a1aac2e2802109bd24c63e88833940220cc4ee47a983f2015c0088a7b0c3a186c20387c30f52025c53485d310672cecae947a9880e0adc30d801107522dcc8a182df0fda040c04880e101ba567426d42179472283451d8a37146a1b4c6588afd0e4657c465c877b118a0a3410b47a5ab4e4ceca2c936f15b62d1c047858f198647f46368b3b26ae124c3698723157e32e43bd8afb051a2ad20fcc7630f72004453d85fd03f202bc52341f980ae07e43cb94ec8f331f444fa4797802229ec2fe87b90ec602ba3c6c557091232043c4d2df0c6d13364fb8f1d135507e620382b703f1075624984950626423c62888bd07d655d47c6405783aa015c251801114f617f42e484c7099a28ec5248a6d1432275c53387d10b1e330c502840702ee2924493897d04b21f0c539917f0ffa414c4f7874b98a2529238ecf55158619468738630899b133432886dda9da291a33fc5df14c9194626681d5002217442fe8a7b16ca) (ReplayFast.packedGroup 6 0x302c241849d0b1e182c3038045153e23cc3e88743142e190410e86c91e261a7c368810f135a1dec1458ac29817018c8f147a98022015c6c596910c36352c53d8c0b0f5133f677d8ca49817181c3059213181532968728ca499f7181c305831d16ca415c872958f109e2a7c256887b01fa32147cf822f86fa1094117835e995300b42f68faa994b563c8c88ac306fa1092642ca0513fe3bec561956d18d71b943264c0b80a21ee43b182790c3a102c1e4866f04b201343218693271a120c2518e3f1862003c0138c0b13ba25544f4957f153e3bec871837d1585302e007831d014e0284872958f008a2a7c42c88971086006c17681c325723d547d547a980ae004453d8d8b04f21d8c3dc864316721a4a30dc057002229ec30d461d8c76453230dc011242628346c5840b13c60c746a58a3b1276259413a827907921d8c3dc825900a2190c349848315ce0bbc054861b0f6a163c0c8849d0c0e064c2518e3f10b226c44218035851e00d230dc7631b1609e43dc86430d26484cb4880510022127471f8d531a1209ca02bc61d0c36015c02447978b32330c0e9858e8e3b1664901832906f63dfc60382cb1986163c03c84951b5a02ac1e6886d226e1c720e9c0a7092a124c0548aa30f521cbc33a40af86f23cea02bc05719a202bc1ad8f030bfa074c635805719a202bc1ad8f0303a6015c66880110f2e02bc1ad8a7b0bfa106c12c8c010bde1f1c49a8a0113ba15dc2c78cc3197a18cc24a80a925fd30064c08a69125227c4590cc010b1d1e5e057805706b633443cb8f0283a7015c057801106b62c82057c1d300ae334478180110bfa015c6688a7b015e074c1c7896718d6004402b8b2199a254124b3d5051e062fd43b7825912ce1e0c4028013092a124c5b295a71641259e49a89591402281ca8d8805092a123465195470c6220f47ae964e871f29ec12c882712ce1e0c248880500263c0c24a8493071e2fd64fa87c714350e3e5b295a7071e2c866fe85058f8e27c21c7cb65140a281ca8d91fd1946551c3188f5d203a0e3c3749058892328c40f889f883a7015c07a80570c8a074a120c495092637f460541d3848200440578a7b0bfa2c8428281d318d6283a0e9c0571642074c00885fd2b4e09645fa801318d6291448e8491149131ae661809712992fd6ad396850b1e291448e893d092327348fe832906f630e47c082cb032601e42488a430dfa575c7d1450580ae004453d80af04822c840e985fd19a2569c3eb86b304b21fbc2e48915126a27d450089fb09be27142c891fd092a0ca42824b21802217f4ad3825917ea2c84507891713be2854600c7a919852c865fa85c90fde00442fe825900ae1acc66887d72b4e12f459089271492299c4f794dd092a124c18e91dc9643004c2e487ef002217f412c80570d6633443eb95a7097a1d7c6008a45123a27948fe831d079623f417682ef29e219c41388c17139a576452186bf0da22c8260bca21063a24741bd82cb1f02559403384910d4a290a600c0130b921fbc00885fd04b2015c3598cd10fae569c25e875f0c3a186c5b28c01092a124c6fe8c0b1b561ff431191eb0b9e1b3a605ccc31502270c1bd8c0705963e047e68dac980317f48fe8cc316ca004c3af825913d60c741e582ed014e02a45fb89d32bb2296c35f8efb0da21e34586854f17f714b43bc4bf7802644dc79591391f212fd62e487ef002217f412c80570d6633443eb95a7097a5a142c7968d148a247449e8a0f063a0f2c47e91fd12e62734aec8a430ce64964590c64d0c9642a47ae92b692e70f2c18e8f81226e3e443968672897b24d450089fb13ba163c2c8849501520a8647c8a9e8483015c6688011015e29ec12c861b0bfa28c45068a3713f207c43dd840b05421ecc31e84a1097a12341208a1f12e63fbc355833d11b717140108e58897b16548c18678854300442fe8259146233444fc81f1141a074c12082a083a7102c0e98bf48483259448d89cb06520dec1658f811f9a0faa0f8ca0d12ca246c4f194d7063a090417740af802229ec057805703e2120c07a8cd10bfa20120f8c6410f721d7c30e861b1eae3b146be41d980225412057c057002229ec66885fd015e209c8ca82791642018a057c8db00ae19040088a7b0ebe33442fe80af14322814b42848300c63fc40db94dd13de0c74b4940af80ae19040088a7b0ebe334412c85fd015e102c13c827500c63c4c241810f0b1e137cb4684bd141d02be02b86410f72004453d875f19a2096430d85fd015e283c4fd91fd097a27940ec91bd0d1607c42418a430b5a288434f878917eb520ca1844bd927a247432087b90c360c741e582ed036e018c34581f10906290c2d68a210d3e12f43c489b32c8e0a3c79d86d10f022f2e6278bc186fa4072057c0570f721d7c0574bb5976a37244f489c3120a26a25dac9ab27c6430246dc01100ae33444fc8bb50906236a5daca0d0c821d7c0318ff1036e278ca6b8adb863a0bb246dc01114f60044150d09d146107c66a9849c80af07c4523805711b6230ca7641f183e2004453d805704b217f456d8b7d0eaa207415080d90cae1e9c2a48e29176a4fdc3184bb58836330c82b858f0f8629a44f884950c6218dc65e80a90be20c6256dc1f1002229ec02b83fd04b217f414f8adb156a2cfe5368af98f8629ca55ac41b156a250c53293f70aee))) (q (q (ReplayFast.packedGroup 6 0x2c4a25ec61b04460acc02b8075083619fc25e87d10ad2064c0d5906a8ad3014402b95571cf6175c3d887ad0f6a538c40b82790ad112f60088a7b0c3602bc82b8b650c8e09644ac95031406128c3918b3b2c1e35ec2c88097129a20ca159c0af0c3600441118a7b04b2015c2e48b6520ae0acc3af90bd097a25f45338a0513de0c746e489311816163a25ec22300ae0acc3af90bd097a017402d905b12aa25643c0831d0796496225ec5c904b2004453d861b015e088c02b807505661d7c85e87ef0fae1acc12084c720ae2d9420d804d00a212f43058607008a214c49889e91df6580c4f080e307920b4c1888333248626a44abc01f12ad038e00888171a7a1ebc4bd83c109e6128484587a909b2171406f80e305c124c630383cb1bfa000467d48f788c246a225ec5c90fde09640088a7b0c3602bc02b875f217a1acc82b8b6500ea1f5c2c8858f23fa12f42418493092a37f44f494ef1df624c454f919115861b9432588f70f02115c4d4854919ad24c60b1809f014a18dc4c685492c92064c24289a90692007c5ad44c7a0ae25d45008a5b13d63bec18e83cb06363724177899d036e02a40538cfb0b1e0b4c2a784890a5a42443bf8a2713720a0400f834904190b4e5b28ca5153d09065b280f304820b4c02c895112aa311c4ac42d38c0e182c20d8a8120ae2d940228a9f10a60b4c4e8893113850b4e7bd8c392ada3e42120d05708363c2c2c78241097903ce20d8a8112ea28044f589d3079637246288f7b01e633ec5fb858e8567088ca72861b002229ec057822320ae106c12c804d00a2015c2e4867f16760acc4bc8a0314ba580c16984c70c162a7c58587bb217a240c2058d7f856a0c1c890830e96172d9420d93a313da24c61e58cfc898f25e45b28259009a01442c88b21012e27b43dd90bd08160ad47ce42d394f62cec82b8b6504b235dc26342b3815e004453d861b0446172420d867f1676415c12c8723157e416c15982c105a6182c022888d112e1f444ff8e570da632e46f181c085a71c8c82d8d1709262d9420d859105a624c2159ca7b0e46416c73e8b3b20ae2d9412c84c70c162a7c3e889ff21be271213fc2b70752331a111c27f080e015c20d822304ee18fc91a8721015e33441ab861b002229ec12c80510b922d9482b82b31616583c6bf897d13ae182c30386751556558c4278673145621ec2c68d2b01fe44cc19289bc9aff416cb07905716ca191c12c8aab167635ee305883d153e2314aba8dd10c5250dc7aa4b0b84b201444ba8a6514ce274c30586072ac60eac5138d2b13722abe65c90910db240721d5c5532c210ace0088a7b0c3602bc82b8b6504fe101c02b841b044609dc31f923522fe1fec3908cd104b216442c78f0b012e0eac1598b0b0cea2abc60589ee961727b43a589d4955f004453d80af0c3633442038b650b22163c78591fd00ae09fc20d82230e4201448bf87fb04ee48d431f9057012e0eac1598a8104b219d45858c0b1a5626a465c90910db25854aa3901c85673c2c53389d313d6314415943ab809a0144a759052856747f45328b6504b201445578d2b13720a7e101901d2121088e8bf840700a2205c3d587ad0f5e331c3f183ab0446465c335817f2aa60694159427f815e101c668841b0c36004453d8259009a01442e48b6520ae09fc390890304ee48d414f84bb167619cc2418d771a821eec15d8d73061e02cca5180d701aa1aacb2593572c862c0a6bbc97914da29744ea860b21be2a7a6a0c41b15022d9482b84bb155619cc59d860b1aee25f46a04d778c16106c540905716ca416c0228a9f111a35dc4f490df138535de82d858d20ae2d949c78d6f03aa27426b7ccb121be55b40ce44bb92ea299452d8c6d097509fe82b8b6519a2101c1ab841b0fae096402b80110fde172485e88170f5e331c1bc919f075254c411184fd150203c4aac829f09762cec3058a9f11f209fc6a0c9ef14be275c3d2d5632a4d09fe12c8d17157e16341f581b7226609fc1408d408977299452d89d30c16181c3b2956315890a7e12c87a5094612ea057c61b0022096451b80af141a0d6c5be942514720a2451d40af80ae02bc07cc755103203e2057c0af0c36015c03a829f1ade00444fc875f24823e8c85e89cb0326530c4f14d6f80221742610d60f1bf90a7e008861b015e27e402b807508360a7c303896504b224ec3058859108628dc48d8a7b00a228d4681875f217a278ca1594d7063a23f418d8dfd1b924ed400c8c21036e128450f801f0f5234f41378275041206143674d3daaba205a3d4c97b25ed02be12c80111276259414f86070c16011445c861b146e015c66884070f52340c0088cd11472101c3d48a3b0e460d5c12c80510fde39f450f86751a7a09dc31f8d2b1362516c9c7805f07da02ba69ec40719a2014400890bd102e516c3d58d2b8d4a59a2681ca37147228ec391841b1276259451a82170da64184963864a853f004430d82591a0628341ad8b7d053d340e681861b002228dc53d825900ae106c24890bd0ebe1742681c61b002228dc02b84070f5228ec6688a390e4619cc20387a91476259448d8a7b157e06dc60589e30f760aec6474c0b8926125488447a98eaa206440a461b802229ec12c805100ae1fbc33787b91b165a443b18d4b242609e413a861b0c3a1ea4509895d126e245c4fa8a191df6) (ReplayFast.packedGroup 6 0x1b72077c0ef19a202bc77140ef880e015c66880af009a014458580f901de1eec8ad82bb0e42240c6638d7306f20c4412c804d00a2247449e8a47141e2924a5194ff136605a40b18aae81df015c13f8b0b150203bc057969101f209dc2d78cd104b201442e4891d12d224f452389cd141e29244f292d90ce651a47bc829b148618fc6958a210aae09c42a9848b286e421c7d483aa853716bc3698c33183a211c14d862915b109de02b9691015e2912077c011146202be4ab8011015e29ec02b85c904ee01d41c09505071e1d5407790bd0f060fa43e38ca308ae1f0c8088a0287d309644c08929128e281c4f88a1b063a0f2c1778a8b21ca029c1f588050c0e12b44278ca910f6309c035c06b045d0e3e008805714f602bc4ab82772a0a0e0403a878309a21d7c85e89390f5e2e9c1c7863d04b2415c2f78ca30aee1f1c22b806f167625644ee86691a9a1994545803d0da201143f088b906f20fa41888317222a27121f4c7e106f2277412c87ef12ce27d41f483fd15ce50cc4c789ab02ea0a746c249678326106cb4e81b106b90e3e31e875f0c8e29ec12c8a73130224a44a38a0713e22a2c1c78a1b18020ff43038a9f12e6316c4b3960f155635ea62dc321062e0c8c4df89d91f1e268a4b3c60713e2251c49489810c7a0964626858d014219e463a89a3036e26fcb518f8f007a27647f2810f12cd3136618867105e125ce0c986690cce115c3688dd10c52316c7aa496787063e421c7ca7b14e6281c4f889471252260431e825908360c6c18e83cb071e506c4d182ef21ca3e3c2c6897313b113460578277273d0e064ab805704ee00440578a7b04b21fbc2e484d107021dbc3aa80ef217a4e7c35989670f0631346bed4192d3e328c23484670bde15dc82b860b0c0e2d943e390ad12b22774aef883d063a01dc46b8cd791ee4e1a626c9811252251c50389f11436181c305922718410e06268895700ae09dc03a8011015e29ec12c85c916ca1e0c9cf86b30ebe42f449c87ad12fe25dc47785ef1536438ca0c85ef20ae396c59d838127ae2c4e72d8e63230208ec3e38ec287030e04856954712b22b12477ca7b20ae1e0c5b28a731302298432f89f12c063bec5458b3b107a235c60088f71862120c24984dd09b2171400f88ef137d134613b8011015e541213bc957002202bc53d805719a2101c58982770eaa036440b87ab0f5a31342684ca58e16040cb314c4d80a254c42eb81031cf65982268ccd100ae03bc3b78259002207d4ac88b3b09a225e48b393f714de297450b846708d2551c856883d2cb2237c0b495a089a3015c07784d115f31f0c50d44d199a207d43e18b3b2b222d9420380570eaa013412a90bd0ede334412c898113e22984545883d153e12b446f8ab313b22ad47aa95c309a226fa55aca6118da26045b285750aee119c03792830ab218e40ad816902d6309c4d195c3137e0d247114ab398da1d94ab18ac28ba72d948718c27047e4aa21cfc7c314d909de0088057015e255c6688407162609dc3238a7b04b207d42e9839f14da285c6688a6f00224fdc4bc905716ca191c02b840704b22cec55987212c1e2aac6bd8ab49567334412c90bd13da2a2c55983791de60e743f084fd13aa1ba4ab19658873f07d457c8b3b0e4639f468b960f073d174e057801112ae33445898a7b03ea415c5b28057080e09dc32382590836209c40988150f761c84b0785d312f229b44f68b3b155619d43398bf79af6302a2e9c1f52c1e2aac59d867315f20e7e82b8b6520b635ec1cf859084ef0d5c53d82591d2a2d940fa82770836174c4bc916727ee29bc5368a5d08d21f84326918121c63a4a2e9caf916ca1c8c55f87c3097a298213bc407009a209c40988150f5e1eec390827701720dbc1bc85d3164350f450d45d394f6101c12c804d00a22c842e986730cea2cec82b8b65063a2a2c6749559008a2a7c605888d0f8629cc6b78a6096434fdc5378a6d22322972589c0af19a22ac60088e289517182c87f4957815e015cb6b9691273e362c13c804d00a2190410e88bf1af9088e18e8a8a815f015c07c8223162602bca1285690c37478c4fa40af9626015c07c8223015e2864502835b214d02be0088a7b0c3602bc589805701f2415c5b280750446096402680510b922ac4359875f06b642f450a89f512ba284c4ef96031df62cec5058bf701c60f24a1989ad1642182c41e88d711ee0bbc1888957248523de305858d014e19e447b8aa296432d945904bf793be25745b289c71502437c54f931718992ac65fb8ab1170e285a558d05716ca096402b85df16761c8c73e8d17157e416cb0784bd1af6284c2c88d4715612fde82b8b6504b2015c5fb89791406297450b8a6513aa437c6a38b3b153e27b405483df1b2d2fde3cc83fd103650144094b1380ae186c07c8223015e004453d82590b923344203827f161628544ae8937122e286450b8b130e4639f43238b3b1a2e583c2938b5b9af6330a589ca7b03a52c2e203881b0746204c3d78cc683a72d9482b82b3167620cc4bc8a171aee351c2c8858f03a627b2419d05716ca1c8c73e8abf2c1e416c25e8a131af616446a3945113d20bac8ee44bda0b632c43698c6d0ef6077c11a82911c2a2294ab184bb91120672159d05716ca25d45328a5b13a612ec0bd422384460acc2b484bd29c915a602680510ebe)) (q (ReplayFast.packedGroup 6 0xb042a3c4d509f31b7c1b644d5aa5a2cb4141842488ff29b435a935884374394a96405b80ae352c0e3840903fe0abc00880af0792092425183570cde1f5c53d821b0582016c0248a4312e224fc4f48a5d142626dc9dd851f15160c743948f3b21d610a458680450c5a22cc3c086d90735016e10d82c100ae352c0e3840903fe0abc0088a7b015e0f2412483570fae3ae402d892512f2285c4dd93a321ca3cec77d8b2d0dca0db6854864c80b7126c1d482b70582004453d80571a960d5c3dc87d70da632c457e8c6d2416064c22b8a8322860b7c03783532abe037426d85490c861e04349805b046a06dc2bb85f1165a0bb4abf421b80ae352c0e3840903fe0abc0088a7b015e0f241248a8104360db40248a43127e27a452e8921142626dc4e8851f21ca314439482031f210db6540834d08120f2475c851f06d6291c9db8a1713da26ec4ea90e518a20e247b28e212cb10dae54087b90da61c7c24d87b9002202e415f86430d2606dc0c3935d06da151c1b582ed13bd0db62ea84ef233e0dd21b5c54909a613546d08bdd136626a44d3895f13110abe3dc80af0d3e25cc024424986ae1f5c48d8965009228e45068a3b13c628d418e86d3196242a412482c112ae26c41478f3b1b4243ac2aa8b2c8493272c8579201036e41520ffc1c7081202bc2b480571a96004453d82af160a2ee400880571a96092413b82af160a503c0e3840907921ee453d80af063a07fc0248a7f0c8659ac344817f0906450cb43806f0aee0dac9dd877c86d716b495f89ae83ff004458283a9056e170c35881ff06ea06048a1847f05bd0abe1248011038e10241e480571a9629ec05782af281e0dac52f8a2b13ae2a042338b27269215e40cc819b058e17b4213862f205612da1b5c01100ae352c1248277015e071c1e48409281e29ec82d8f0d06d601245218a5d124228944e8851f2a862a2c1d5436b80ae352c0e388290d62092420480570f7202bc024836b057e5b2c3d881cb222e176a1b5c0571a960db41b5836309f21ec40e587ed03221b440c98903996255f2124c0571a96004453d8249160a240c5dcca5f14562c2e2338b270af2064c03791429207004402b8d4b04922c141d482b70582240c05781c7081201241e487d714f629fc58589e914260c7492c96ba96173c3428f83570f72190cb358689036e05fc2418a830b5a5a1c77d8a0b123226bc39490e522fa54b223fc34900de11fa582ca39141a28ec51a8a1f0da6255c78e89b08493240c0e384090792015c6a58011015e0abc1248829802202bc02b8d4b038e0f2420482af00922c2c0bc85c3160a00941a6923f10512c2e08196c50bb520a674b88292d061b4c61996b9135d2c16204804914ff1ee44b9c643039659aa481c0110b86071c20480571a9629ec3588903056e0ea44ab81ff06ea06048a182df00de0c441a4847f14be315c515447f94f611fca548381186628844f08be1132507fe15b810302f24d340ff820105c248fc9d8495787520adc53d8a311472283451d89e3146a32c40c98939a2860b7c037834917c22652481c0571a961ac400885c3038e10241e487b9015e0abc12489030f621ed402480b903961a4c241853b0bb6040c71b836d02f206440c981ff01d25a1c6589682849329b435a82489207015c0e384f90bb120162318ac489f30dacb6542af9236259449d8a31009228e45068a3b13c628d450f89cb0a3e1b4c57e9543190211946289190838f1ee402b88170ec220143d881c7055e1a5cb3442af838e20143da87b900ae205c3908d4b002229ec05785690262041480d85db16e60ddc1b882af09ca08440c0818706f20eb4b578903101613e2481ca7b0d3e13e6b3e93ab09f227bc52f89bd26ea275a27cd3b717e21ae43aa90572c721b643698c7f142626dc79d909107a640720e3c8050f6a1ec43dc8057102e1d8440980af0022071c6a285a7009204141bb837103021f8c33541c78f72015c40b8761100a12743da87b10e42352c0088a7b015e012408285db16e60ddc1b884e509f208440c38379075a13f434796af0d6202ec0ee81c7147625f44a28927149227bc52f8a2b13ae2a0423382cb237e4d24a6d807903363d546138841223a2af20e3ca7b01f2503c0988f0d0a6200a42f881c68a63416c4818a43124228942ab96110c0e1224298490391722c1451448b9a0b62ee423385ad2c2212249a348058f72015c40b80af2d8615a23aad153220515a63b08048838f4d240e38a3b1aca297a0e3ca7b2692002c09880f9281e071c13b827502b618b40ac877921b6025c6cb963c84ef58e4b39427594fe3c3431c96130aae40745109563139103e651c9465183a28d2077c5af13f102be07c80ef015e3c0a10ec63b1af103e602b80f9043a03bc13b856900221d7c85e835b015e28c452489fb141e27945218a4507960c74177827505d90fa61e0897b0f52334c26c4275879650cc4d9831d127a25a448e8259009a014432291eb292e3c4c368810f0c96193460284692152305c6c6884c843b015c07c82770ebe42f41ad80ef015e1ee46c58641043a09e413a86931e261b2408786d107d113464e485ad13a10ff64fc89ff0b5a27da1f4c25900a2247449e8a4913f6283c4f2849d063a1a7c4d990bb051e2f2c6d0438f8fa209fa1c0ca0b1866284a13fc9f7186627fa13bc0ef015e) (q (ReplayFast.packedGroup 6 0x1ee453d80af03fe0124098840d102e1c84157952f08fe1f4452e838f13aa4a9415a89bb207e267c264c0b1181111fe00787b9081a205c3908131079a1f444928a5d071e275495289bb22aa32e4372901d02d2438c66c438f920a4fbc4dd899f0027074496e400f8026003c2c9893c855f27e448a893512b2280c4ff86d318da30746d1877b0a9e4a948c88c7f138907fe0088a7b01ba016c02b8d4b0f7219bc057851f0ec2205c1e4958f03fe54bc15782b5070e09243e889bb124a29741478f3b207e439477d842906f20df44cf884d184e058c19e8843095a0b7c0c981ed1f2a584400d43879a9600440d180cc855f29ecac7851f0fa224944a189d521ca3e0489b91ed2ba10a7e0e89054819b0ad495181d12852541c19d8dcf019a472c10241ff94f6563c4fc8915126a27ec50189ff27aa395c77d90e5038e30cc23090a9005e182c46784990b1d037602d80571a96539402b80af00b61ee49df80dd009207fc54082af151907fe14f81ff23c50dae36c828b0ef50d3e2648f84854f12b455e80a7235507fe14f9249002229ec02d80dd00ae02bc6a587b9277e01240ff829f249e37240db836b0e420d3c1578dc902620a9a1a7c131059e3724153d0e50fa20a9a14fc05b13ea02bc02d80570f724efc024813113ba280c4fd8935122a00440ff8a7b01ba0d3c87282ed036e0a7c15789ab03720dac3908aae86d71ee430e429f85da43940988959126a24544e282cf226e26ac0dc829f1f723e421a7c131140624d448a863b0f720f241e988170e420a7c15789ab19724244b2286d10db21a5c332901d08ae536a157c63b0d32424c15793ea853f04c449a8915138a558c167829f13550b3e31d869927d604045b48e43160d0abe0808b6883ff004402d85d081bb016c02b8d4b29ca004402d80570f724efc6a58a7b015e03742e88049026207fc4a18979148e280c50b89ed14ba4e8c1e58efb05da30ac87281b704fe22e451482a7003e1a7c1a4928c854f285c1e58943124a26ec8aa8f3b03722f0213fc3cb1c423ee416941ff8f3207fc18e82778fa227720ffc0af00ae1ee49df80490262037416081ff0e420e1c3698cb1183a416c124877b1972153c11a828710b2222c0ce41ff802229ec05780570f724efc0248817070e0f24098824929da071e65890a90da6482c636958f21ca097c56187291f722a7a06ec01100ae1ee49df80af15022d742e881c70e4203740248131069e07fc5018a1706f64edc34f827e83ff1e647bc81ff226e09da13fc61b15022d747bc81ff226e09dc50189ed185641acae882ed003e064c1408c1e84ef09241c3825f8da630748b7877a83ff07fc12480f914060f2c4f642498026003c618893c83ff4d4c4f440f98da630743b2877b04be407206ec5d101f209dc024813101ba0f2c13f8a02838f00442e887b9015e015c40b83c9081e04c406e81c71a761ec4b60834f069a2a045da81b70d161a4c74384c519321c1483382cf1405071e3dc869f2d621ec46b840dd94f6174407c80dd13924cac23389d081f30e0450b40dd95023c34ac7838f148e280c8248a5d145257442448efb050e0b4a02dc0571a961ee40088a7b015e016c8ad840505761c843b08813009204c40828b73171e0ddc8cf87e3042206040c3864311ce176c27e85131ae6025c058866b06220d5406e8a3b13ae268403f8e2c81bb07742728a7b01ba128c34f83e90906164c48689691462283c52189cd064e265a06eca7b01f2503c6fa8f0d0d7214c463f963c80b7015c6a587b9015e00440e383c90812016c8bf863b100601248ea851f260a07fc1a6824901ba292450c89ef13ae257c4d04249804a170c91f8179025202e493741ff80220adc1d481ab163a450c16f85a706a6413433540dd8b8629ec540834d01ba0924ac781ff124a250c52389ed13762754b5f90e518a2480486a81b91f2109261a680250b86283c4ef89c70ece365c4c8809717b907fe54083570fae563c0ff89c91222269c872847f1e3907fe54081ff0e520a1c3bd8ffd084907fe540958f004a3c340ff828f207e3cec21490eb0712056c0b1923f153e24344c98ac30dae3c720ffd58f136626a44d7890f21ca314454f91371eaa2b0c2318dd081bb246c4b2893b146228e450689e328ca287c4e589b12122550c6288f1d0e52080c36b8ac480b7071c20480af0ad2004405780571a96071c1e4840903fe092425183570fae29ec157805b12fa25144938a1914da27bc52f89bd1d72088c28f8c6d21ca151c636876524020a9c0dc95de80b7016c02b8d4b038e10240ff82af002202bc1e4824906ae1f5c53d836b058203744b889e914ba248450989b7063a439465c847f9e7611e636b86d91659037616083c906ae1f5c53d905b1d72147c24d80dd124a250c50b89bb27463dac8728cb90dca135206ec3a9056e32c460e8afd0326152422b914305be127c06e80e109b50dae02b8d4b038e10240ff82af00b60f24b3e836b127e27a44908a13136e2744aa1820321224804628847e86d7016c02b8d4b038e10240ff82af08f2004405783c9049259f41a68a7b15022fc475c87551516415c1b59563276e285c4dd915505da0e2423fc1b92039016e02b8d4b038e10240ff82af002202bc1e4824906ae1f5c53d805b12fa25144938a49143229b452f89bd044631b48728fb908fe) (ReplayFast.packedGroup 6 0x9fc0008ca8838f0d5c5328a170fae1fbc2e481c703e306fc1e982ec838f2a2c4bc8943054100fe009801114f600fca7681c70492177c13b81d58e46416c59d960f157e39f45b28a8b037e2bec54f8cc3111235ec3698cb121be378a0e3c91b12ca24ec51b89f9141a278c3918c210086181c0f8403f8ede004c0088a7b015e015c01f891d12d224f451889e5141e4b64522831d19d226cc68b8abf036e06fc0bd82cf0a3e071c4e682b7075207540d8914305be01bc1a4899702d6031404e8a9f1eaa15da0eacd170ede290c9a386d3196230cc2308de3092e233444641c7941e1dbc96c8a45002228c40bd8ce913660c7449e8969123a17247bc829b1f22290c0088a31063a24f44b4891d07aa313c6cb8281013a04fc4cb827114421a940d2880a82f70a3436c877a807f071c3b78013002229ec0bd864716da0754124803f142a257499d89df0e462aacb078abf167606fc6bd892c807f0ea415b8a8900222db40ea864705820d5c3eb87ef042e1c8c555960f1676416c14f836b21ca0abc01f953908f207e2157d0e520b635ec1598163055d0ace7fa8429051a54b210bc3a9056e2a240088b6d03aa0b041ab876f0fae02bc02b897513d60b3c545851f042e0acc87281f90dae1b64596919108490ace1d482b70566043c0b490e32a0206c49a64217951625d41d482b705820d5c3eb8729153e21644578843042e0f24872834f1e7640fc1cd823f25723c7400d434f937206c416f8ae70692267210bcb7302062da45d241d587520adc51b8a0d13c62afca2d81b1127105ee0e382c10ede004c0088a7b042e09245b2817b142a277c5098723157e06fc25e417b80220b043b7821707520adc0ea851f02f60c7454196391a5e27a20bdcb650ede0b040bd8e7d0e462afc14f963913d219349e88cb90ef60a34690429f8e46416c55f960f1a2e2a2c9c781bf18162a7c0e98d7a82f72d942e483a9056e1f5c4ba89eb14b62a2c658817b03260f241e9914316e62a7c03781250aee4d347aa8197137107563b780af00ae0b3a0e9c8891add071e009801114f6071c32381d316ca003c0ea8a1512ba277c73e87232c1e2afc59d81bf15f62d6a13ac29f102e14fc2ed863f04e907560098a8100ae004453d81c703a6003c5b2864706ae02bc3f7834f0a3e075482d8387071e274c4e18e7d1a2e583c55f81bf17ed0e3e872905b0a3e2d941c789eb2c1e0ee40fc86d70db20efe8c88ab90efa2b621dcd0e50a3e2d9401f860b02c6330c7fa8429014a0a34a3d438fa1ca416c5b28a8b075607e489b86d7232200bc3bf84290efa2314316857523ce55d21c3d05b16ca0dac54582b30be231fc87689d300ee583c5518abe86d7416c4f58e7d2c1e2afc1328d7b198604f45ea42b3a0b62d9454583d3055f2a7c0fc86d71e3107e682d8b650ef61de4873919083ab015c057801114f6004c0e381d3001e0d3c28f8b650ede1c843918729130625d44f58c512ac62a7c42c8b430d6a07e44dc81d5144e0a7c40b83c9038648020ead56318a22d9464081d52322365c0e2858d0b3507e610181f8853f1eb43d586a50bb209d66e3810316d107562518c81051a10847aa827483a745fc540876f002228dc4f187231a2e583c9c7808f092a35544d883c90d4a18fc6e382bf16d21f8c0818370838f004453d876f0026015c2e482af038e28540e9829f13bd071e0088a81001e17245b687d7015e015c1a7851f038e0f24159905b06d6296c4f489d11cfa345cb078abf07a62bec0ea436b8ede1b4c619877b050e35041df42b384d21c8c15941c7ab1e05ec52d8a8713d105eeac790e506ae32c463681c7215200fc305817b2a590d3e3b782cf8ed2012408284092cc6205a157c76f146e28344f18d03053f1c8ca884013815e015c3dc80131036016e4098b8d2869004e02b8d4b00b6004ca72422b856a1322009c05b0026186a0ffc7291e2d03763058cc3026a18da009c0dd002608ac0ff833506523bc414f898a8457037402d80af056a18ec00881d7035606441dc822a83ff004c06e805b00ae352c0088a7b03fe28e4492894312f2291c50189d52ac64fbc7c0899f053e26ec7958f53079a3e4480e8fb922a90a7e3dc8a9903a2033496e8b1a83ff004453d801301ba016c02b8d4b0f7202bc157804f0262103416788170e4207fc1c3829f138a269c56b80b111cd0a7eac7800f02620ba414f828f23e642441b5842921d62d94316862f02d60d3c6618ad91f9d0e1e68d800f053e42441b58387169e3dec1e6901c870f32e4368828f0c76245463f9645203a1a5c13286670326079a0ffc91b127627e44e589b103fe0dec1478f5321220f34b6d842b203a18b481b42af94f61ee4024851f0ec2205c8ea83c92b1e03340ff800f055e27144e489a71e3a44fc14786d70e5210a40b182d2855f003cac7829f051e3cac79d842921d62d941c48163099a591436b872915890a7e3e889aa83ff27e44e58f2b136103360e892fa80270374057805703fe0cd419483330026103406689d5070e26ea066c3110022352c066829f056a0e1c02489b72d2e32c40c982df15fa30cc84587e308ae26bc277855b0a390a7e7788fd913a20a7c61989c880270c443dc88170ec2012400982b5254a0c24058898880273bc4009898a819b28d44e589b11962064c06641ff8022037402d80571a96))))) (q (q (q (ReplayFast.packedGroup 6 0x1a548ea821d0f86074a10bc63b00224f6a0e9c1b70c7627c490093db13b102463dc80570e9a205c2048357015e1f0c5b283c9130227c45308049063a2a2c636851f21ca02442ba864f0c9615e411e8f5510762a7c45887f7084a0b1c1cd409188ce28b43219050811f004c771801114f6004c047876f104e38a40fa824916ca035c4bc93f714de285c4f693a31676551c04883c921ca33d40e9872f2cb211746fc41d3ac1e37e2048c0af00ae204c40a87ad01221da206bc7c303aa27c2047c0130ede4e7c01fc013104e015c3dc8b8d015e58340244013807e230c0098b7d29c9004e01f88c30dba00440578a7b0026015c01f8d47284a206c3b785831186012428f841b0cfe023c06b83c9280a351c4f68979124a206c40787212c1e477418b8b8713a9035e40988150f5a024629f85d6811f56443b78723157e023c5b281d52c7227a49e884bc811f278ca8e8288807f00fc3dd80af00ae023c04881d3149103563dd81d314310246009803f011e015c3dd821715fe5394047803f0f76015c009821715fe013c048801114f6456c20287210a8614e415782bb080a1eec0088aab0cea28ac0db8d73061e025c916834301aa035c27084db0b4e1aaa10bc057015e1eec15992ed22d1074e8b48aff25d9024653282170bbd023e04780910db903768758c148123023c30d801114f6004c01f808f0cfe0ba402b80af00ea0b3c28f834f04921eec04889791406037410d825f102e0f2413b81d305fa26ec65c8ffd1e750bf65f4833b05f909de188909483a71cbc0e9925909fa1554afe908b27c9086e01f801100ae004c174808f00ea29ec33f80af059e147c1a780911406037415a8249009e1dbc52e96031df628a410d83c904ee19d40db836506220ccc91d89bb06d7007c9464365ac1e3bec4bc8b6521ca0a6c8c882d308521df421281bb165643b41bc89bb00de4f4a14dcefb16ca182c7bf8cc3094e174a13bc9790a3e1dbc39781d306220ccc91d89bb04db007caaa421b8f76205c61e8d7e81bb25e453d8b6504922754835832906f61c74ab18f8103260374aab845728a617b431591a681bb1dbca9c8d768123147c5b2824900ae01d43b787bb0fae1c8c68b8abf02f6120c0db87d12a060374160809117d2097c13b88171356368c1e4833326261b5c10d40918ede1eec00889ff1cae1b4c57e8c1d0326368c22b85492a0e50a45a684d90776034404840dd8fa2271428f8abf036e1c8cb07817b20b62d9412487bb06521f44ab182bd04da0f2406e81f90dae0efa06ec76f0c16551c06e8cc30536025c04f8da306160d0c4c7426d8fa22afc0db872316ca147c2e48365061e025c13643658c16330c04b9520869f004404785d085fb06c413b94ae859f1dbc159c7bb0ed20a7e977881684ef06c45ed950684eb113c2bc425f8a7e42fc2eb41d385a6058c6c780dc811f1dbc01f87bb002602bc02b801122b6101415d872119e61da42a18539055e023c4e68a31141e291433a81b71ae60c3c04b92d7132e0d0c06a80d7245626cc15992f0811f0044057803f0f761014009876f00ae456c67982af0ed2147c3908a7b04be416cb07808f141a24dc48b8a17267639f468b85271986074c32382751af64c4c4d641d390660bf4509408f802229ec009803f015e1eec202876f00ae456c67982af0e42416c3b4851f0a7214fc1ab87d70fde17240478a39124a250c4ea83292ac609dc0fc86d103a61fb4b20919f09fa11ccb088a2883a7558c492844914b9023e0088a7b002600fc05787bb080a1dbc02b915b19e60abc12f87212c1e416c3b4851f0a72150c15d83570b9239f455f9591036e35cc1878311012e2db40478277198609b499c81d30c8e09d46bd9313134d074eac8905b22a6274465c93d103a62a7a136d59102f6583c82d956303f21b5c55c8c2710ea0a7a047c0110ede023c4e5826d059e02ca136c26d146a0bf636993d0859f035406b82b389c2169c26d425f8ede02bc02b915b0ed2147c39082e9002228dc5328a152bb6274c13b825e855f48d40c38d7e84bf558c4a08975124605ec0fc83ab04be1b5c561884d232221b4460877f05362b646648dd1015649ccaba429b8c52585213ac6a504e909de15d84050f76182c0b18cc3012e04f4187842706f239aa0e3c1b106920b7a01fc0130fae004453d803f038e28e4492894312f2291c50b89ed14da4e8c53292f513aa558c59d9135140638946e4912b14ba06fca7e41c7807e071c524913529d9071e01f8013002229ec14d8277038e177c1578b65001e2a2c17e92f50fa225644e28e250f323de4a9389fe853700fc14d913513dd0a6e01f829b055f2a0418e92f514310a6e009803f042e004453d81c7001e2cec5458b652a3a0a6c50c895d25ea389454f89c71566284a14dcb3b15162d94008829b0cea583c674913506ae17244be89bd153e2bec551887705de0f2414f89d7056e0ea45b981a306c90a7eab1958a853744d44be827113ae0adc1d4897d04e2275c59d8a8b16ca313435b80a113420a6c0de867115f626f422a834908c20b7c0d88a5e8537029c5b28c9284e32cec5458b652ac6313413882eb226e3e42138cb650e9619e210bd13514cd071e0088a3b226a2d0201fc013002229ec01f8a39124a250c4bc8a47142e27b49d18a6515162cec0e38a03079630846fe8e2121ca) (ReplayFast.packedGroup 6 0x39c30389ad00de06e486c857881c719043dc831d1cce0c7432087b901ea17240718dc905de06dc0538693090612742c7869f19f61fdc0dc8e21085226f413bc62d0efd038e18e81310b92038c12acbed00c509060bf87ed23460b92071c31d13fe3bec502958f001e43945b28483093a163c2c985ad0d3e181c05080a71356464467d8c85037221045e7408f80ae004c06b835b015e00fc207841509ca04c41e480f5002229ec48d8965141a27e44f1831d01c601d42508a371b920bbc9da81bf014e12441f5860715f6115422b95b3011d038e2078149156e190407182178dfa1b6c2d395ca81c719043dc801113c627e4506831d285637240db86930d16127426084c50d3e039c139808715521afa06bc01300ae0d6c07a87d7007e1acc0088a7b015e1fbc2e48e5f102e34f403a87ab09ca1284024813101ae572c124818f042e277c4f789dd13d2580c4f080e307d209044e183cd2a81085e2e4801114f600fc009805701ea0d6c72f88171a7a1394057804902621eac03a84a101ae572c124818f078225ec10b8a191426580c50584dd01c60fa400a8a8120ba271a10bc5c90fde004453d803f0026015c1ad8e5f01ea34f403a88170f56128405780490262035cae584e50492063c3eb86b3063a085c11783cb2b1d08be18e8b3b16ca07d41768c21037e19c4498858e842f03d472f8d3d094201d41ad8011140a27fcb0189f701c60fa49f1835c83eb0f2c1e982a0831f2d944ba8a151402299c4f5953514b60c748728efb04fe063c230857508aa1df42479190831f0bbc053883504e221ec07e822e81af139453d891b12ca283451b89f913c60c741e582ed276a0bbc0df80a709220fac3038d5508aa115c792808f946a0fa422d8a1e807f004caf9803f0812024201fc013011e1eb4553803f002502460578048811f586c009403f815e1202009c013273e00fc048808f00ae241c40e83fb0f76205c679801301ae07d402b8c3d102d035e15d83fb0f7645646b9409181ae024206cc17f2b11035e0098ee30022015c53d8013007e023c71483f501ae063c1cf80d9103a204c40a87ab0f5a1d4c12a8217194a199210bc3f5103a205439088130f5e004410b839d154a0dbc081954884ab39ec2eb42178bde2eac651910f16763f9c3e189ed14ba2754545867508c22b64551418f802229ec009803f011e38a406b83f5031e085c55281030356320a10bc5ef0f862eac87681f5195a003c59d8fe713da020403c8797062e2a2c9c3858d0ce61cbc7d086e907261f820c7c5ef0ede3a549a490ed0f86443c3f08b3b13da297408d8a8b27a2398c234823b2cb1035e1fa80af00ae251c5378a6901ae29cc40e8813102a1eb43a996c30091023e009808f273d03e64f283171399023e047818f00ae00fc05a87b9002602bc6da876101f20e7415b825481f3015c1fa80b5015e03e431d8049020a085a12fc9ef062e275a07cc7c314da29748c089d4811f015c01f80b5002602bc07c890701ee1d84024939f0f720aec04781d71bad03e60c78013149600fc0088a7b01f2097c9cf4271909a309c41882a7014e41fa12fc057016a1ee40578db5073a0adc3b08255811e012207cc0f9273d08ce16582cd0706449a10dd56315b215d455e887f2b02439c2ab8f0881f327c44ec8a8b2ac6015c05a87b9015e0fd46da87210ec20124082864301f2085e2ec93eb0bb636ec3da85a70a2a39fc1bb40f993b227c45398a6f128e24a44c08a61265a4d3c22080f9014e365a0c7c013156102d63dc874d103a203a048c013273d00fe009939f007e1eec008801314f602bc02b915b080a0aec3908813104e1e1c3a687530092041404783772cee0e9c2508181030e063c1158b1f1ae61714714833b00423964a3b85ef250615d42338b02807f004c9cf8013007e3b8a047c10508120dc201fc0131b02004453d8013011e00fc59f80d915622c840488b3f0fde003c05a85ef19462a2c7f387c314ca2cec18e857700de2d9490389d503e20c743238a9f10b220f434388f50e82583c41880a715560bc423681bd09fa26ec0d8940c816b29bc53480b5063a2a2c59d8981001e2d941ab80570b92547454f889d11a6085c1e4821b25a243b42bc8f55220e435431f82bf04661ae413889d928663e3c4df4233964608cc212421b863a439459d8a8b2a3a2a7c4318b651bf22b9c000960f04e2020a10bc753102e18fc3d68ca50cca115c2ba8f55045a465a05ac0af00ae0124082863f27d502465908d8103ea17240078091063a2d9459d85ef194615dc3e1897914ba481c77d90ad08ce3d1c05a81d3a1ca074a05ac31d0bde42b477d89790aee2a2c1e98fd12cb2234c03b8cd681230c740078b6503ea0d5c59f8057130229bc5308b3b151631b4a8e8a9f095a2acc2e989d901221d4c05a83c921ca1094a9682350dbe193205ac04f11b229bc4c0881704aa1eb455a8f550bb2175c11681031a15024615b80af00ae0124082840906e20ddc2ec83a70302061c3d680b5102e204c390878b19d251dc40589be807f004c9cf80131dc6004453d8013007e2ac43dc80570e9a205c20483c9011e02bc1248b65012225e49fb8a6f142e27b49d190ed240e43944ea81d314ba1a548ea821683a73bec856883b10ce0bbc57380a70105024657c801115621ee402b874d102e10241e480af0122)) (q (ReplayFast.packedGroup 6 0x15c10b875d09ea34f41e4835b0a3e03d435985c901e608bc4be8a5f13ae47a41948241aac6132c61c422f81ea147c3ae835b09ea34f41e4821701e62d9403a915d045e25444e896031392090418883351de209b44c542418eba13d469e83c90a3e0904368880904e71ec442542419df64f4432582d308c20a6a117c3292ac63e04ae891372b1e47b2079cb6512ea299c52d95db13a63bec8728f8101e5088e5b28959140a27fc23e89c481c7015c009803f011e085c3ae835b09ea34f41e4864101c61b3c4fd8a0f139a084465a837b01e20d7a10bc75d06b613d469e915d057a06243d88aa683eb0604172418989ea1d7402786cf03024df465a4091941a27e41e489cb04e60624048832906f657440c983430596109c1408207041e01bc0ad82ff003e170c96740e38022004c047875d00ae00fc1ad84f51a7a457415e83c9009e03d453d86411cde1b3c3688aa90422060465a8ca126fa03c420c81230906126c2e18593012e4b3c9ce83fd012213441af837b142630145054091941a272c7cd8994811f004c02b803f015e023c4fd80911a8e035c507807501c618f4aec8fa31e822732071c011011e28c4009805701ea2924057809101ae29146a38049081a1eec40b8721007e01d450786750ce606dc24182bd061e0c1c04b80b12a3217144cb897b07824b5c26c89cd25e20cec4d94091811e00fc4fd801300ae279404894250c7a283c18e8dc9036e038c03a95d91f4627340c7c1932985038e3dc87570c39024601f808f13f62794057804902620044518801300ae03d4524893d12d2247453d8a43012201d4522818f07920ffc59b8a0f09420c746e480e314420fa420a418f811e290c02b8013007e02bc02489e5002229ec07a8a490122291403a89fb026228c449e8969123a0d6c507831d079637248f781b70942038c510956507d2273469e8dab0ff6063c3d88ff8831f188c3da81a30322176c10886bd01e2329c1af40e38b5a119c33894db16e1024607a8a4913f624f448e87b91cbe1d5c32083c907fe283c18e8dc9036e1a4c345849d0d3e1e244d990bb051e06e41be80dd0f021b4435f408f8026015c01f80af011e038c04886fd0fca200c0088d4701ae18f4aec80751f461bf49e2866508e605fc3dd8b25160e1e4c024810102561ed40ac8307034a4bca0c4c9f9141a30e44e54091811e4bbc04840f3a3225742048c01300ae02bc04780d701e600fc07180750312128404882bd0e42351c3dd80f5002229ec5558675036e0c3c1838097016219142e2818f2a3225ec27986c50d760f040c884d90326282c61c95b11391063e1868fb11cb20cec010418980ae02bc06b80490c8a1eec6a3818909e61aecad88a01142a54dc4e98e1727de0d0c4ce41898bb604048948aa90d9903ce0088a7b0026015c057808f01ae00fc071872100ea351c3dd8049146e283420686751c5606dc3398483057a0c3c183809701620c442e289952bfe3962071c0570f760a7a06bd2ed1cbd023e0098057007e023c3ab807501ae509431e95d91f462a040c98b2506f20b240d291f081af004c1ad801300ae03d40478757015e004453d803f01ae092403a87210d661fbc2e480e313be25544f589ef13ba48444f48b3b155619d409889e1036e03cc1e693d104ba06ec4d4818906220dac9214189aba21b9477d960f16762d9467e90e50efa2ae4a6f8faf21d903ce0088a7b13d23bec09889ef12aa2d941248a9f10b212b45a185d303820ccc1478cb908561b940b48ac281c72d943eb8a8b01c603cc4ae8a19142a284c59d960f0cea06fc57d8efb21c103ce3eb8b6501c62a2c18e83cb2b1e43941178a6714b63bec07980430312063a079ca67098e03ca0c4cb6503f213b43728f2e81c72a2c4ac8a0113ea2cecb0781f51bf1035e00887570e42246c4b2893b13f2278c51b8673092a30841ad8a0c811f00fc009805701ae023c07180750942062431e95ca831300fc02b807500260d6c057840f082a04c41e480f5002229ec124818913be25544f589ef13ba27a459d96031df627841f487a9044626a400a82d3051e06ec0f541898022004c02b80f5007e01d41ad80af081e10541e48189143228545099603141650cc1f489ac831317243f7801114f600fc009805706b603d4057840f16ca092403a841509ca04c41e487d70d660c74872958f031208bc057840f026217240c7418994f6280450289ff1676580c77d919113ee0fa43d489ab002a06f40f540e38026190410b80130c821ee404780d706b602bc01f840f082a13cc0a48ab7079203d40088a7b01c6277c4f789dd13d23bec0c4868b0d12120c2c786070482072c111424192aa244c499813121ca4644ae88429084a270c0b58379131a0ae41204189802229ec047801301ea00fc06b83c906b602bc2078ab70292105427980e313de27a44ee89df0262062424e827f0d3e088a0c4c01306b602bc01f840f082a00441e080f512f60f2403181cb0026018c01f89dd06b603d400895410d620624abf89c3093e0de4120427fa1ca3bec4aa89131266120c24e858f0b261a7c30389a919fa464481f886d085202ac31580670aed038e32087b902620d6c0718a1305120bb413f8be485132a0492188eb2116188c3da944c84ff257448b893705da0bbc57381b7014e26443498483093a1304262858f0d3e) (ReplayFast.packedGroup 6 0x17f40078219043658dc4f9421b8bfa003c53d963714d628fc4a48a7103ab07545264219801e209410d8ff304325b9c888806f11c102be007938b03b202bc007882522fd08be00a84b6815f003c10b800f015e4d820e9d39914c502be0e980af03b3003c9e340af801e20942fe87e50da21fa41d488250fd20de40ec822f1472250c4bc89ed274629744ea80af237d08be11787c914c508be540864d0f92569c51f8949015e276a111ca3f111e298a0e9c00f03a64f1a10dc00f104a423210bcd6d14e907669dc94cf21f24ee4a678f891f0e1c941eb93a324b2192a0e9c56b001e20940e98a73143227bc18e8ff32dce1fa48d789d683a7003c9b0800f104a15ac10c8ff32dce4d443f491110da20de48cf806f161217741b383690c86074c0c98191039640947d981d9135a06647c441d9ad7e5aec39296b91381074e0ec81d3120507664f491bf13a1074e7d98a8f05a106263dc8d9c82e31d7c85e40d79cbe102c06b41018f76101440940d5935a0cdc4c840b5a4d637643bc40af84620b2a048c31720ea558c77d8b3b15162b12047c1731fb901d634481cb0d6101ae31d86950d11015e15b82e0807f14ec2eb401388ae15ea008d5e70ae9003e01f80130d66004453d80570b92023c007875d015e4584407806b07f6209c15e8e8100ea212c3d8880903121b4478180910f8e546cb4e89f4812328f44c08929128e286c5348a0714c22764194837b048101d627a8641162e3a940c3868a80d700fc0478f0300ae004c01f808f001e01ac3ae80af101e20748b084350866024403a83c909ea004453d80b501aa18f43678181030e081c84a8eef0f0619a422b8ca3276903560088a7b002600fc047800f00ae01ac20d80910eba02bc8b0880f086610d440e80b502021f1c06a4101802250e205ac05700ea1d740579161079213d428f86b30022172451e8a6913e250cc4df80b514c218f43678181030e081a05ac9f114d229cc5458a07128e24a44c08efb01e6300441e8a9f11ae23dc61882f5092619c46cc40af8f5a212a048c057002600fc047800f00d613d43ae804f002229ec3dc8e5f0c8239bcb4b80b507922404367855d086610c421b8181030e3a0c01e868b0d26354c97d818d218e120c2e1802501724ebc0768ead1d5643ec93f406ba2ba261c8b0400f8022023c01f8013015e015c035800f0f76035c04883fb01c6205c3908f0314f6541403a8783020217bc3e3804902e2263c66489c516c20ce48fd4171868202c45ff4101940e0124539810113b231fc09889471252260431e864702e217b415e8dcd13465304197807f180e33ac22b82330706064c72a8f8482e32764b0789471252191c6e88ad920463c242ab848d17f104065b08339045647ea048c05700260244007c08f007e3c0c057800f286a004453d8013007e023c035800f03b2015c05781d32a0a1e0c3e385ef01c618f40e980750836004449a895913ba012450281311ba2115c932806f042e1c8472688170f5e19945d39089286604040b889ab02b23db404b8d971389085e2f78dd108ae24d448a86472c1e086c4e286690362560a0ecc057015e18f40e98075002254143c1864713e2012455d80e3042e1ebc62d81d90e422e9c11141d9967627c449489812c1e07648ee42238f0627c462680970142268c0b9959902b1085e02b80750f062cec4f88929130218f432388170e42583c0ec91dd062e316c4ec87b50c450766539960f167627c45038947125226041ee8aab1af630020e9d4351cbd003e009806b0022023c01f8a7b00ae1724781950503a601d43c181d91436281c4f8831d001d07663e3863d2a3627d44ee831d1946115c33290110cd21b444b341d38026023c035863d00ae1ee43ab880f104e1a5463c406b811e00fc0098011015e015c03587bb01ae074c1fd80e3102e1c8478187832a0a106c03a80d50f8e01245308fdb0cbe19d424181b71aa20af46e688da83a7015c009806b01231eec04792ef102e44b4409406b8022023c01f80130d6602bc2e4809100d62aec01f808f1e060244008808f00ae004c2e480af0d6600fc03580e303b2106c06a87c7002229ec01f808f0f06035459d8b650492015c03a80130d6617244c08a7313e229845458efb01e6300441e8a9f11ae23dc61884931b321c8440b87ad12ee25fc47740f38e5e544206aca072a36035487640e3903a4e6a06ac9ff1536281408d8b1280d729ec781878317ea541406a800f063a1412007cb650a0a003c59d8a8b07963724ac790e505de06fc54f80a710ee01ac7d040d5922a24d44ac8a072a36277402489ff026215dc6e88469215a2cec06a80e307a62a7c2568ac30ba647f488c8d7c81ab460468740918022023c01f801314f602bc02b87b91cbe1d5c3208049101e0f241ff88272a0a3c0c048868b17ea06dc06a82c101c62b6c28240e3922a2564503951b13ba27fc18e81d30aed0356540920f05da4be2048c6410eae1a6c3c7849d0d92061c031408f8026023c048863d0dfa2022048c057002600fc04782170eba0d6c27a8d3d22ba03d40088a7b01c601d404880d513f6292450789cd2aca291206ac24900ae02bc10b875d06b613d469e915d01ea1f5c35987ef0b922d9411180f312ba035450a8a13138e437cab1827309ea147c40486d1196a4f4442380f1153e029489940f396ca))) (q (q (ReplayFast.packedGroup 6 0xb3c00f869f093613842ad803d035a0a8cac44365861a02e4273815b003e0d2c075808b00de29ec1b2838305ea28c4519858d1ad50e0e17a86331c8e28f2186c0b9003e0d2c075808b059e0d7217ec621001e189a167c34b010e054e0ba8e6081a301240d18f4a8173054c05c808706ba02e4037815305fa0b3c03d8097061902e605c815305fa0b3c03d80d1012e0d2c00f8e61279a056c1b2c36506d7386451e41538696022c54a95b48173054c42481730171054e0a980b886cb29ec1b2917b14950d966188d430906295c7238ca31c3a18e203dc00f00f5054e16782fd01a20d2c00f804f02e6398404384a100de054a186ca7b0619054e35286a7012e0d7453d815309b625eca8c830d85ea28c46a18a3285eb0bd42bb415386ba29ec0a9931b012e115c1e09519061a0d7415c83712a0a29ec2bc435d83460ae41d9934c861b0de41ce830c859f0bf4068834b003e0b3c0278173212a21244ad42cf8696007c167434f853a594a17ec34b003e073e34f930681a7073c14e820c81a303440698df0853717842ff829a81a70bf4007834b05fe034c2e08597012e0de41d9839d069e0c34154881d1212242c5ba83ff008d0d3e00786a7061b0c345258d4314ad0c367238a9a85fb0d2c06885c1012e068c17383b3073a0bf217fc6a521290bf6751803085f30d2c06cc2a90d4e036448542f59c8e178452b42d381b20832167c0b90567068c0e4820a855f0cbc6ac429f8c761a5c332429b8b3a37446b5863108ae45da129c2b705c242840468253007909b612e82350386229c1484249888215e2119c1c31126225c41680450c0e123c2c7421b8f5e1ecca0a4217831a1ecc17c86c90a2a1b3a0acc801100605620f2c57f024a3fb45548e1083ab0754007938a83ab09b4007821703ca075210bc00f0b2e56ec22b93b90f92168c52341e5815e079410d94490826092410b421b8f9207960578413042e106c0078949130a29c453186d319624ee422b95bb222201bc10d926b0466128c2e08a4d134a182c19180a12332031c3168c1d0f021ca40f292928467003c53886d324d632c42b58a2f0aae30743c08729046a26144a48a4d29e6182c4ed84ad19fe4c0a10dc00f14c629c405784130466085e0078824838b0d2c71140af84da003c9b0821b015e085c00781c503ab3adc4f941c58bfa071414d83b303aa0a9c14f42a18b5e28e214fd3cb0f9238e451489bb06420a7ca2a957883ab0a6c2fe81c5001e25245388a3f275228bc0ea800f27520ecc2fe863b0d2e3a9c52693850b1e4d0c24187ed068e1a245b4808722290a6e14d82a1054f16bc72942a1853617f40e2800f27961f246d283a3147224944a189d514520c5c14f94552c520f9463f93510da21de43bd8e0720390a7e2fe800f0d2e3a9c52393850b1e120c216868c853717f40e2800f129229c451f93a927ba28bc14d81d583aa29aa14dc00f275229c42fe86971d4e29349c2858f09061a340db82ed07921f4450483a31cd50a265458a4c838b2d4c20d800f05120ecc0e293cb056e1fb45b487130e22040c9318aa5086615320e2c3b309464ddcad38a71147e34442ab81c50be218dc3f686d116d21de43c089630e4e1ca4535829f134a0a6c0438321262a270214fc281129224ac05d8161004612b4613828b13821a6467b429b9292106c12083188513128c9bb829b27961f246d28a391286275479896b7038a0c5c31b85f104820a249a887310da20c64b2c8781046e301a14dc4a326ee569c495894914e228fc9ee89db1a22155c0e285f10c6e0a6ca4f8779286e1fdc3688e1526a207749f8429b848238843938319095a301c675823b184d090609b813505dd086e0079361042e090410d42898aae1de49e582738da24d42120c00f0ad64f2c9a88b690e22040c791421b842e17f410d8241001e165c2dc902d145d090600789f32802293481685c12c59086e00780af042e18ec13989db27ba106c10d8a2f0b72003c53885fd04822932139c56b0766384c3f68f5b261e2da433192670206523a120c00f13e625249ee89db043628bc2ab90030c6e2a2c2c78cbd09120c6439487f7293d086e31d869708ea19a45779110842f003c9b08241001e085c13994550bfa1f24492897913da299452385a3043509ce2fe800f14d627cc4b18985125629347ea821a848302bc007824104e6085a13fccff137509ce007866f083617f453d95a704e64f2c3e483a3147227b452e8a471b2236942cf80a9284e09fc4ea8347056e2b8414a862700de147c2bc857708ce17c4586427fa3fe2494ab1827f0dca2b0cb2c88811f7509fe78890ab2cb109ce53d894913e629c45318a3f149a4ee465885912686064c053827313b6420c9e34273aac61102120c24104db29b400787c914e909062fe80af0482092675b841b001e4f2c3e4935114ba291c36885a31e222a2c3e482491c9e56ea124cda5284e291c4a180bb0b8216cc7988cf0848317f40078a7114c608ce00789f315fa115cadd911104664f74191808b134908ce5268fd513e6106c11989db01164cca119cafd23ce3d7436989f30ade1d948308233183a1dec2ab87f7255e0a42119cf5d13e626144958e21046628bc2e093428467155c8018e150f0102be057800f26c2003c10cc82522fe4f1a057c0af001e085c10c9360843719cc60586748433) (ReplayFast.packedGroup 6 0x1ef434e86430d1e1a2c6ee93c68efb074434e8ded0c86253a3b5c34325a51da63218f288cb7196c2c44649a39a14fc3644543993e48242a1876a855f16dc03f86e50af201fc1978649055e0b4408f8f768ebf05240a3830e8eb71cb499487788eab20b422f8ac28c371a9c30d474b856e0dd2392c7b10e3b1b2429f86cc8e2b1b24367851509ed1c4e29d86ce8e0b163c2c985ff1d211be689f8a1c8a4f0a3c6d086d10a4d1b762f08a588a3b287453a85570a391afe1148ad28d6f11d428541b38cce19940d98477007919fe3da8dce8c4f19043ab924700c5105632085151b5210522b1d20b124114d600793f9001e3a8a288c7d313f113c63ad804889ab0fcc02442e3868a0ae417183b3244110be5278a5319622952171c2b909a2146c6ae8515068a13541ce81cb0346190c1718ccb0322144438a86bd09e21eb42b5868b0d3e008c102843d085e465477245118d3a0aa410344f195be523c77244d585720d1491044d1868a3b7c1d783e8882b1aec34442458b8e162a068c4150dee29dc7518415048a134434e874505521e9c37c8ef30dee29dc56e865f0c821f1452c81031a261b0461a80d126420dcc1e4967e89a3105432f89f30e8a077450e84d11a261bdc53b86d10dea19043a28a63063a1f1452c8add021e1dbc4c2892b0d824c844ed91b319561fdc2f98ac089a310543a2865f13e6287418e8d130c821d1437b8a770d823b2c99089db071a12fe21283c91bfd1056122865f13e61a743a292370f422874140831d082a29dc25c86b7143912e632087451a6110563a2869d048a1e84152879f246e197c320866f0d921b1c288803d1faa10540c38626848b1a7435f864109721bdc3a286c7103e197c34e8245186a1e8c14084bf007213544ed91b909a1135601c95b089a3287450483e12ba112fe25c86f70e8a1a7432086c7048a30d43d182a5007a13c424e81cb09a109167ea8a4d0cbe27cc25c881f143a0c7437b86410e8a1b2434e866f082a12fc4d2801f09aa0a9401b824507c22fb440544d59faa293437b86c7007a4c8c28985111dd632ca25fc6f70d921fb412393232236296220ac4150fda00e41dd919f07c259fa20ac039149a27cc50e831d03ba26144a4892b097e276c62887ed06f2467c504841518de454426a44bf8072422ca7b44b994ee208c25f86d10dea2b7433f87ad0f5e158c526869d05521b7453b87c514b212e451f84c921da1f840378ea306f23db4081837513b60604ac48b348973293434e82a90dba197c4f9885b134a0c8c05085350e0a161425c82f1036e1342382c08d025a59fc3e383c91bee282229acb592cfe1f1c1e485348ac7298c3e28a590ac6192c22b8efe8cff1a7435f456384464d5225fc4bf036e0aa43a2869d0f46197c4f986410d8e29342998fdf01a2317c4d24535ab7a282225fc2a90e8a1a743d186dd0c82134429a85630d9212fc33f46dd8e8a190437c87a30db7144436346bf8396189a35bc9f31dce282233fc1810411197e3de81d10d3a189a32ac641103a1ee40c4853d249a061c58b46278c8241e2310c7cd0fa629340078a408c37202c47245df84860ab22e9c7cd0fa616ee50e800f14210bfe1a482fe8b37168c31945838d4a2e6a2bfca11209626d22b4c51b0b0115763fc87cb0e5629522a6c99d14ce326c51345478b02161428d86908a630adc1d48acf2469149e6128fff1edd14760b585bb0c71141651286d3145108fe16682c9023608fc88644ef8592193432782cd023608fc69b44ed8dfa139e31e900c89ab029c11944d18d3a46b2110c4eb0b9900de01b82211e25133640f8e048997313cb099617085510ee21d8a4a899328fc2f78a76898f1b6482344c58042138a25ec7af0f5a023490c44a780de022caad449f95961612248ca59205e54f4add4487801e279c5088a5514a61d1c32b448192da003c4c2447f8c1217fc23ec9f3001e279a23ccb2b142d117682f80488877268c21d89f088ab3b5453b4449a70227c221dce1f14ed0f867cc83e1293510b67488a408833279c1eb8a10882b0f841764145825605140bc440ba33e38ea1fec7c90f96294a1f4d48500790f063718bb2877f05fc79443b9890e122c550439f8bce58221cdc44f092d0e3e5658580870f36ac3f683b310490e0e7238a570bc228f2012c4c500490d9632a857886bb055417e430d8af228fa17cc63b17222a641fc8b14839f00f45b48e0a812b025407240d1803e0d2c0e5923081730d2c00f81cf01720d9406885c106b90b3e40d83ff088d02e605c834b059e01bc711815b01a217042cb82f900f6487c1868a3d1496295c2f08bee861b391c3198eeb0f8a2d8c74542f9859e01bc0d180b90696388c173843b2b110b3e16780d10b82165c18682f91ca25104a998577192217bc3158a771a7e00c483b8dee861b03442e08597001e0c3417a8a3c861b0bd40fd9438859f03442e08597061a120c167800f1ca251042bb858f0bde4da21b2c0b90696021c0ba8e22861b007c06885c10b2e0c34169830d05020aa4167800f1ca25104a99857908ae15dc26e8c910bde152469f877e85a70d2c00f82d2861b01ec167c38305ea3bd2068c0b90696007c273817301a20e1c186801f069602e4075808b00de0b3c1b2800f00f629ec1c782a3007a156c27184570af239421c7c387003e0d2c03d82d2870f)) (q (ReplayFast.packedGroup 6 0x25e634f807a92ef1a6403d4975a1da15d456c90b292e31a244aec4831ad50cae29e832a92b3183cb03461393ee16844fd41d983b2184a437ca0712ba507a1c3ccef0fc907ce7208b2483cb3bb4a8a856b0f9a24544ac87ef278e1f044b8886f03e64444add806f291e13cc4bd81e516ae17f4a9586d102562aa44bc89ff021e04b45ac864d0fd2271470d82cb104a066c20d83991eba442a0f9d3c708ae25e41c387ed0fca07cc4bb89c51c360de441282c916a210f40c9847108ee008c10793e290df3bb4a8a856b140a1fbc9e389750b1221bc22b89f70aae27ec3048951096e16440ad8015012e03944bb89798da204ac6d949778fda1f9421c882492eb15ac044948f155213cca9549718b2e16f4b50902f131e13cc0448aa92a5502d67dc80b492db07443de952092cf14bc13084ac92cb1f2c5044147855220741fd8b9912ca2dd40a3929492cb0fec19f844492bf06ac5ec495d801e3a3217cc69905f249da4adc07905991d563aa864a89571f344ee41b3a11206ca252c4a5095615d2402c5b51009255eac88ab88123167404842f58ade0bd24aac00f1a3d21562b58854908b054442249518b722eba2ccc599167516962d28be08b6316c4b0540c9856a03224a3c56b2b6925163ab8cde86630cc48604941880a25024a1c4d90e4925060078612925316dc54847978bfa3d722f4c6050bc2551229ac5e90a0615d226cc6fd149613644d185ab0256295c37a8a7314d226044a389292112043c36888d70f2e209c50d8535066a34142f18ee51666350c73c809f13e246443dd8d0d0ef51e5e37e812b11ae1bd452584d9134616ac52b8a7314d2260449486d11dca46146a18e79013e026c4f88797137e0fac1428d268f2f0fec3dd833f1c2d136637e8a4b0dea29cc534812b2112235ca0984d90f2e2504a434797930224a43cb8a3c9283022449dc5c11281136637e94130256235c37a80bb14ae292c539864713e2250c50d84d9147a0e0c2ba8d111eba479c23682f51a863f34aa38fcf1179136637a86fd1286209c368812b11ae504c77287bb14ae13643908811080a24ea26cca7314d25b743bc86730a92521c24185c108ea1a9426c49438dfa04ac1a094131496295c7728d430f760fec04b8bfe928311d42c5493f803e2a7249dc7d3140d24de0548cc291af295c2ff8a4a8dff296452a8a512ad6288a360d68f14ed19a646b89c28a6b286c0b589a289af1ef46c944c3a42e24da1a6cc6513b507de3e693f282571bf429a80478256011c00786fd21121b441a6810303ed10ee18092bd1a2504ae0959089020610ea023c93b0dfa04ac84486ff0c7a011a21dc56b0bba42c436082bf06560dda023c9d90206011c0fbc3790d7d011e08183010d7e08a495e81571de61b3c50d853d259a011c9d995e113e104ae49d90890206003c37f86fd0da218f45ab82bf06021afc11483791de604b409585d90bb61eb427a86bb259a0d3451e8a4b26d2330c04b81f7069a10ec07480e50b86135c261801f0d1233921a6c7c109921f820fbc34d034a06440db81f70cd2115c49f89f12d1629da49fc7c126a924ee84481030dfe3d9c35f493986f241a249bc0490eb2012a481c5ff12064d8a1f1c3e31c421fe249ac8c7093124ce0078db092631eac3d9925c925b01bc861484b801e212a487c117023e166a485ca2b14ce168452a800f26c63062484ca730f8a3a3c481c00f14a92406045942091ef30dc0c848ef861203b40758c99011205e2475c3f5088d23960ab966e91c305a431b48db8e9e1a3246bc9c707ae276a23fc47f13c923365108a43148e3d3452448b9943a3c7c4e048af825a094416e83bc914f285c3e48a1c911f361c4ea48339d7a20cc5374881875a042243fc3fd14e21f3c52c427984f2076a402c285100a3dba431c733286d1c3638689a490972954424c7cf14d920ce3e78a5690532834670899090471d747b046dd8dba28fa409c5411941202637b86c88f4f26bc4d98c111371195e50883d113f9184e9178a030fa6294a298c2b70752450c1ba81250a6109367788eef0622093430989ab207a1eec1fd87c7137e195c6a346138f4e26d47788eef05760fbc30990f71025184e1888eef1de20fbc4d985a30f4e26d40c383051ae6025c30989c08f4f003c7778ef1207a26ac1f78823001e2704778903d13560e8cad1424d934e0cbc4c48ef11dde0c44404824d001e40f44d587a7137e0e8c411cdf7001e27043e489ba8f4f0c447778ef1134e0cbc4c4824d0897003c3d3424d936a112c3d782bb135640f412688138f8a26fa126c8091036351c408854505fa05cc126444b936a20243e289bf101e40f44d583a30895203e40d87bb1a8e3734405c78b1021112e45d921f055b0aec22182ad04860dba156c2bb055a09ac1b7424d8896111c1408809049a0ab4878926d101627043dd8810901720244de87cd13560aec1d19187060e26fc4dc96650e564a844dd480987f60fbc8ef89c08f531f1c4d547a78f82270232bc6570ea60d745ff47a1879a0f3c1be929a8f2719046b443038c660c0c3184701939a3bdc304800f13b50cae0ab82fc82c318ec6a740c9810e0cf417040c78656032406381610e011e2e2a282fc8f1315040aa80488f07074434e82bd0f061df41a189a50c860af43de830f012e1a3c2418a4d0b56164a3c1c65f03a2) (q (ReplayFast.packedGroup 6 0x298c0b293f5018607f431e851c83fb059453b93f5018628fc2d784c914c618f4368950d08ae199436a8ee483670fc4a6584f32b7906a641d81391f91030e0b28a770fb629d4109816514ee4fd40d48457145e16e4531863d0da23b94b0e80c322e628fa061c19314ee05949fa8a75145e3b9453182130352169c2dc855708ae12dc37486e70da22614495847703fa06cc4208ac30bea030a0fec017034a27020d9c213134a00640ee81b313b64fc48df95bf13e506ce31e8347057206cc1d8920c835328bc2ab85b914c618f453b86e90dce1b444c2892b03521f7c22a84c90bde17d42b5884d0cca19ac88888c100f625dc0c9846f09ae27044f98017237e269404589da835328bc2ab85b914c6030e68886390bfa18f453b8ea31dca0afc0618a3f24aa06a4b0e40c38272106c4c2892b129215dc0378115107622140b6807f0186276c25a839d262a0b9429589c10326201476b416594ee3b2c53181fd070e059453b8a75130a25242938a2f263a16e42ab87c31a2218f43c0866500f625dc33789c1154249ac31c828502724aca1c3c12b263907f6531816508aa07f451786d50dda04ac22d863f070d1bb6332863d2715116e2648a6302ca11542b5858103fa28bc2e086d52222084c28a85191d9221542eb845b1fda150471c86fa88b73fe417e85d683fb298c22a8a7515421c8422d81fd14c50e1e332965f0e35059653a816508aa132423a8a2f15420e1c22dc63b0c7a258a1c3c72103fb4e2c0958cd52c39059622b81651a4628fa0b2ca7714ea084c9a5863d0f8a296409587e106f23a8c23b8475057e567c51781fd07e6344455080490bfa1c840b24213870e084c5178fd508b6298c37686f908ea4cda37cca630a4f149c53b46ed945e298c53b84570a4f1f1452c934b0daa18f4095866488b729d41c38213145e116c7ea8a77143a1f1c3e28a0914b2192c293864d23661f849a5819313b60de41c882b70dda28fca9285768ddb0adc22b89851256252454982df134a0b94188816b1a0a01bc31c85fd24d603142819255027e00ec8c88e648a4f287453b89851256252426485ef0bea17cc29389db2a120e3447d9587109a366c4218865118200742358001010a29340b58e751bb610ac7e991908a4f15ac2f985f50bde115c517898512562a4c4d28589066a05ac526806f0dda032c4268843118200742358da10c52479a22dc213145e0e1c53b8a750da21b849fa8a630c7a149c2d7845b147d149e53b86e114c618f43688a2f0a4e28fc2648ee5115a1b5634b807a8a4f29dc3708a630a3b1b4422dc13b173601ec7724213870e29dc50e8a7508b6298c10986d127ea18f445c89db0a3a18f453b86e90daa1b9c36885b90aae28744c2892b1292064c0d889c106660a3c37c852703ce1c8413389a5036e2bbc55884c91a2218e429481390a5e4aca577ca770dd21b5437385b9130a24ac4a48a5908aa344429486050c024aca558c08b0c7a128c36384f52222127422b85a7149a12c4346848d14d522e653b8329071a2bcc28ed61d1dc9084e22d8a63070e29dc50e87c514b2084c4ed9509071a1f0c1648a71032618f4095961c8427116c531838714ea128c45c8a770f8a29644bb821308b6298c2dc838714ea128c45c81b114ee1f1452c897719020a0450e89851256252401189a50412083c0b5851d036e0cec55885f50be627cc9359191027e0504942445b870e29d42518a77143a191c37087c719022a8445c8f1d14120a3469a822308b611947318aef051a1b8478e85570b722614495894906520e348d98d9b0bea309c4268abd108641f40338019096a293429685910c164642577c1930946261449589db056e332c4d2851d0bea4ada1c2c95f07092bb6368829e95c3126479b846a870f0e1c45988251b56076256bc54f0e4e30721c3c8b31412287441289db2a120dec1c38a3f05962b5c03787e91e6637545318f07222254ac22b8cee95af22cc0ec4387941228741bd82cb00f20e1c5318f331ebd0e1e50e8a091ef630e44c2894908820e1a569c69f14d522ce4598a71159f20945cb48b3904a22cc8bf8a629167287453a88b31892276a459c6d30d6626144a4832915fa193422b887f23b20b2c0379111046228fa01ac199065a31ac428884d1166210c01a839895831ef48c3914f06112aee3e689fc957319145574ab784a204b401e4ab5a112199a324c6490d992ace22b8fe895632ebc53a4aaf8d921b3429f84f68edb3b343b64aa7a59a0dba550cc8b14e9027e04f809b15412a8e028804d05fa5a4218fca4d063e27ca1b2c3650c9d2a7652d8a5d0e46297a4b1c96314d52a6e044858a8a3b14745174a998e8a1b2254aca952b8e17642ee853d00912a560828aec95231a7c6014a8f8ef21e0411a82611c2916ee2ff86090b752a2634f8b9089e30c046ff8b19020a13c2543c2bf20112a0e3dc8693061e1d84976465b92be196c5b4808d0776162433192668cb72a0c32d863f16dd2a0e4af85890cb711dcad844bd856e257c5d28b690e22023425e940d0cb61eda53fc5bd0bfe350c05e859a8a9718042f1854b0c6129ce3e289cf001e306a537c72f2a5128f633c82670ce528b619e920c807f150401f48db8806236a4c3c2bd24bd26069c5800f106525fe3d58f1492fb18c43198507165114a639687710a523c824a7c94f060d) (ReplayFast.packedGroup 6 0x15ac1d880c315ba040c1d0831e88ab0d145db43b18c8a0afc0d9806509e613d477980af00910e5e31e812b0daa2e6a1cac7ad17010e1e5c0803c863f0afc54a42e3ad122392169c2110c910b163208a98858725a4304863684b311b479b849883ab16bc56c81d50ae908d602484032be902be0828aea8127132451f85ef05d222cc00c83a314c62c943f480af26a22da438881031b7617642ed82bf0a7e14ec3d887ad06e20dd41e48433086a10dc0c08187244a4284349809314d6500403d943305a627020e2c54f0c0218c20d4c7b524e900ae5928a628033030c109801907661fb43688028803329d451f89db003206a44c2892b129200a401582af134906a651f8647044615e200cc9db147e29d44c2892b00fe15cc4d280290c9e1b940cc8f55108200640158ba9145d00ae0d4802901861f5c1098a75094600ac0e241a9818600a43688213256228fc0148a75130a24ac4a489db03522694157832f213506a64ed8a3f14ea00a43728647130a24ac05d81a9145e088c2ab8b27072e12da0d4c213068202ec4ed8a3f018629d401486d314e21b8c37286d10836128c0158a4d04b206a436e8e6f09ea191415e86cd12aa061c3d6830a83532934ab18985125615c40d4823484b324ac53a86e5130a28fc3698a710da225244ba834107ee25fc36e82bd15825614aa64235949a558c4c2892b15b215d431984611dd639bc4ab8a6a838b276c4f993dd017628fc3698a710dc61b94368841b130a24ac4a48a4d0512558c1e0885122e23c040378ddb095a09640798a6b12ea1b742f08e6f10a6012481e81730389069e1cf809b12ad00ae01580c314ea00a43698a710da21f5c1098097034e1fb49a883b716a236245268d4314b215ac27985dc834f025c4ed8a2f14ea1b4c37186e5083626144958949147e069c2e482350c9e064c0cc89c10aea0abc2f88f55134a0f044288893069615e403c82c5157a214c16189f305e2365c83f81c3262e0f7c70a8a6f1be50b0e00f8097149a0724618849315a6082a11aca750dca28fc04b89db130a24ac4a48461046a15cc2f88f55119229346618607186218a43058f9309321cbc33a825d0efd08d651f89851256252456c81d598fe3dda0d3c09714b2350c52641659e0e28220aec2b9052901ce0d392668057030c01486d12562084a014ca750c8e030c109864d0c96064c039810f0052155c2a782350056276c1d98165134a059c319815d03aa3baa0aec21301860ecc0b289a500fa28fa015c985129242d41608a2f08ae28fc16185c9005626144a48a4d1dd635ac8f3859b15c211ac0ae93d11e850b0e52c95bb074a17042fe8a4d134a059c2cd423594ea155c517810f08ae064c32385e70be2296451f91112b7607548e84029821e00a453a864d0326191c20d898512921e043bc8261046a04642f385f10c6e296451f81d513b606641488a4d1146182c4b341d58fae0ecc0fe95e303a908d63bc878104c200a43268193083626144a486390c62059c0ae926b134a0114455829119fe276c1d98165868e129c173407394ea19340c9864b0426106c4c2892b129201cc01684fd0a12117c2818f6b1eba18e43c0926b0272098418c8859008a22ac1488cff066e077c4ed8831272627cc04c82f080e729d4325864d0426106c4c2892b129201cc0cc819b151e309c42685570a9e231c421801d02ca28fc2308231088215dc3148a4d0b1e1644052849927a23e4a0b2c557145e24ac4c2884d1182115c2b7846b089e08d40378165134a1704add8a590b0235ac5654165865e059211ad11114b235ac5264165819618b48f38a4c80e729d432681930c96030c10989db076601cc0fe89f302ca113c15c936d134a3164526416583260ecc0fe89f30ade2614495894902ca0c441a28347138226940cb8485109a026446082f108d6077c640416583260ecc0fe89f30ade106c4c2892b12920b9c037808b02ca269442688c108d6155c5478485013216fa0fec2b5272105961d98193046a065c3bd89c10fda0b8c1a2896305ce0234af140738186276c10983b314ea19340c98073032e27041a295b680e7192c51f8461180a191c11189db0c9a2614495884d10860ecc51f80730326106c4c2892b0aee05944e08a8f003a02e4a83862f134a2e7c4f94165876628fc03985770fda064c4c28949090a05944d290831eb22aa40ec4165947e0cdc526809b198618ac0624073832626144a4806f05ce0d141a389c100e62692061c213083629d44c2892b14ee030c3708165147e13242d795dd0c9a1f1c77d823b0aee4604571416594ea084c0618a770dc2106c4c2892b02ca28bc2ab82c313b607f47318cff242a2a3a161ca7714ea030c37081650f8a29642b582a39a0e192a0b2ca7714ea030c10981651faa1b843e28a591cc6192c22b8a93134a064c5268ea3073a0adc5db82e506220d1419c806f138227cc18f80a11911059610980c31faa29dc53a86e113b607f4326819913824e2c0b28a4c83fb0e542fa87e082cb24ac4c286e10ade128c326819b03ba1f1c50487c514b2106c4a4864b02ca1f8416382c303fa140c7b58f5d0f02182c4b38261260507f60c981dd094615bc20d8985125625244268a8f1086230400e846b23ce17f4305862d24aa407406582a327a22694569958882cb17cc4268a8f118218a480940c394ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b445648e94966f068ca144b35856a28b2597c405231e2e3a596d5131551240e4818a4896472c8c9d34b2b909a4a42594c7b50a392c8e3de81d709012c86045834917852c7e3d68b16963b01144558292962f072c3b44b1590ca16ea589c7bd0d152c360e495ea960b22bc3354b0388ea13b257dc089025d2be62148237109d2bce0b188a295df12b4052871a95d71ed419a8333133614744db4ae3939e48d44fe40cd8f7a033256ec9d5062e27b2569c72f2bf52b160db8ac384522dfa55ed4c905912a562b58a94956306ac8414aa187d619ca54fca51153330445114a978e3612aa324c4ad0955075668c864e80b3192402c81d4834f01640d34a9380b23c0201ac0590069027e3248059013d14a602c86490a5125f6324805912f925d602c864912e929be324805914dd201602c864910091d5602c86490ea92a3e324805917ad1e8632487a0855f192402c82ae818f016406343c180b20f02503c64900b256aa181c6490605280e02c8649223d0ee63248059077113be02c84ee930b016432492b289971924265497780b255ba4b4c64900b23dda119c64900b208ca124c0590c92092211fc059047d259e02c86491845255e02c92b692ab016460542718c92016413849498c9201647d0401180b2192400840dd8c9203723c6c0590c921e32048c64900b202424a3c64900b230820fcc64903f10eae3248059075524f602c91dc91f7016486f48eb8c920164b0848e580b2255a46bc6491e11230602c8e14917301647a748b38c92016472547a58c9201643d248a38c9201648c8423180b2192411848838c920164790484780b21924423486f80b243f242cc0590c9237f23cec64900b21e72193c059064d215632480591bf1214602c864919b5213e02c8b2c8cb3192402c8658890b192402c84848883192402c8440909b0164324908e817f016405f43eb80b20faa41ec0591ea920ee32480591f2120d602c86491f250c6632483189063192480e482d8c9201647e847df8c9220d23edc64910591ea632488308e37192455e46fb8c92016454f46f98c92016442c44ad80b2192425646dd8c92016441e45f58c92016442740458c92016402245f380b220ea2efc05910a100be02c802e8b77016442644c380b22b0a255c059184d0c9602c8324894f192402c8e4c8897016457d43af8b76283a086c14f02190d16326966685871b3c29e8714805300a4531415d8d3e190426140b98c863422015c3450585006600c8b87003200ac00780b9068e05740578031903a003c1a38b6307ea00c469681730211057653d800f070605741d785f5073a0adc1fa836f04d6110c0ad863284d709ac2ef43af94f6003c46b917b001e0e0c1d780578aee01bc437839d00ad0ebe2ff8a3282bb0d5c057c5f30be900c61ce88ea8057170404583af0cb9006637c89470df212ac22580b9068e02ec00c802b00620e74a8a40319c06192402c84a3083629ec160815d29a22fc43e0951526d226fc01885ed0be22a2c1f180a7094e020c2bc91e7015e12b418c88bd11b2309c31b846d032e31ac2ac40af856e02bc28f8ddb0092056c36e44a78c9201644308865095a220c7dd415daa2a15dc15b83c4805700ac049c3b31eb2578a015c6f9076612ac00c834700561f3450182b721060a540c980871706496c52e402b8df212ac3e4801994f60d1c37d8b7d0032076415b8093094e0a5200ccb7d07660d1c00c84a702b9006600c802a8df704ac53b43fd9b560ff237cc3471dca0ecc0b282b7052a021caf1887e82cb3bb40b246ed8fa6282236ec3f1246609ac22144ab89561b5633689f08cbb0ae49b644ab87660d1c25589e70cba0a549b6806f193a278a32ec4ab056e27743e989e68957003c4f9865d056e12aa32ec3b30dba2df44f7444b88960c8415c865d0daa279c3768b7d0642003cb2e46ed801e27cc4f795e50dbb0d1c14a82df010e064c5c189e91962578c4f646d585724db4225832113c617842d782b9068e1f142bb89f100de0a52336c7c513ce003c336465d88960c841d989f101720e743e3865c8cdb1f044f9444b8172112c15b89ab0cda270400787d3136919b605c82b723bd112e05c83470cda1b544db844b137e0b7c7ac819316fa578c4de8cb11375112e05c844b1e791b56336834703560b7a336c0b9076626fc1ce87a88c9324f42d1905687872b4411483c28bef0ae428e45f5940e1f144fe45f39d1a1f4c52b45bf8f8a19cc52845b5881237da20ac6cf082a1b222d3c47f2d1900762fb8ef8800b01640028bd10039003602c8005001a2b12295c1a50cd9149e72287f889031ec479443a18b1211dc8459266858706c4adb405d9612467a02cc3a112d20b0c240805900ba44c2161c05900ba0b0a17cc2bd05f114760d18cca8a130ad41d9939089931eec15a8b2e88b701fc2da8a96875f0ebc238858a87e70ecc59243a18b4625a218fd14b0c6506ce33a8a6a82570c7c51f87d71f4e3b949a58ea3083625244c280c3099216bc3b7812b07420fcc531857703660aec15b89f308b6276a0d9cee500ca13cc3228ef3007a06cc0578e6887e73a04867806500920afc27983f32b790e863eb934b1d463b941d081030d7d116e2d786590c9a1f6c8df412b8b5e24ac4a489850da204ac56e8a63021e19342ba95dd08d208ec0ea90fc863f1f5c772934b1d46) (ReplayFast.packedGroup 6 0x1fb464a8379089627ba482c9130da2193461f88e48dab24142c14415827626a400789e70f721d5c32085c70d3e25c44f2421d8fa6277209dc41513d204ec3a3863d0dea1b240c3821d13d64c644f089e508fe306210ec7b9043904ee20a89e902761bf436a413b801e279c20a89e913de04ec31e859703ba11fc00789e513ce35ac86684830f721d5c62592fc827718f40ee85971226170423a898d1dba279423f86151a8635ac1cf809b120a04ec33589eb03262ccc249832503ce07a4142828b0182241e4188636920b1bf4405441583ba003c4f38597122624144f786d506b6277c20a85c1131a0d4c4f2847f1e6a05ac81f8615073e0de431b87a12bc627743f680390da2094c65c89c304d2561c4184415920a0774323800f13ce2784358841513d616844f24415801e1ee43ab86411d0e061c20a49058daa2df497a8819172e277c4e1890513b9202e3e289f08f270ad43c9438588ee0e12365c7bb1016241a171c69505c50bee17d9406880f102420380490ea61bdc5d38aff0a7a2e7c3654ba78dee1eac3648b9f86c21f9a5ccd27b061d035663380d4971326d400789c096ff130c3e2891e96eb19bc53786fb0ef214842df4b5f87aa090421347738ee629bc586c425026e10aa577c31d059644dc6cb8e750b76019c807484d813a2132265c62f0856047c2654ac38bfe166a2a5c02d0a963dac37185550bc61e04318863904c218140b58291157301144554a9b95362da254ad0d506d909eeb36849c84f3019c17741db83b609e413d8dfe81d3056c0744a8f82d2228a089c069022603ea4a4c469209d24fe0e48ac292731b7446f4919895a56ba485c00f0c821d5c34586890936061c38a48f7880a37fa42dc20304e11c3e15c92748dff18b421546218cea4a0468c444b914610aa209c07901022a5a047c3ff011d0ec632593d11eba11ac57788bc872b1ed43d88aab091a1c8433c86c9036e23da1c7ca19063a27ba088c111071e1bf455487030126023423d8244871f4ac40884387868e370a088cb7d02220e1c1d1838f06b64d4436887cb0dfd0e3eaf18103057e2a521c3c11116fa07921a7c99913fa0cbc6214297887a10e465741118222008c542835b16fa0a5c137834f0da21bf4014434f86b62df49a8429786b63c145be807b049e00a436887ed076210f421c8caf27e104461ad8b7d052e04445178a6b149a359c2d0845714b244442b5808915522e2214bc90b1491044605d8a85052e04441a78a250f96093c03d8a22869f1cac5be8aab03ca2f1c52141118222296a14bc41b052e248c5139365148a155c68889510232185c1a78733063204d42c8434f8b2250dc7b58948852f106c39582972b92288448c85910f9a2cec6f7960f0ff2112c152c265027a2a3a14bc72b06b62df464586d126a20792088cb7d049e2c943578b5108ee0442137c35b02c9054e0448152849f18f437e8665039b11dc33341a18b1601bc3d8866b12721fb20bcc63f2631048e2d1812282a70d2c0a941239d1229ec54285971596048c0bc8b5f1d0905e64f2831702f207344d981a1148507361c7849f00de27940bc829708e2093c0e6826f0079093e18b81791486115c52482cb06f2192c36886e1049d0a5e22b8a43062e25e452082cb06f2192c3e286d1049f1fb452542438c4227ea0e6c2a5003e0c5c1658379059a064cac48209141e06dc1c68b77149629343878c9682f32b2c7e1412394f62b2c7448a850b2e048c0e68e851f8626cc5218199065a05e20e6c59716bd06860cc81799c6a2b2c6af4123824629ec2cb838e82472a140bc86a714921a94521829702463a2400f834314f6115c238803d039206841028243049e2ae49a24179852e29ec5658e89150a165c0bc81cc852f3a2453d859704df022424f41cd803e0d0c14b8049039a092c1c341799d122a1400f83430b2e32640e4876a82473a24542801f068629ec5658597024625e4137829702f20124058893e852f007c1a18297007a0724125c20b0496083214bc4710ab6138a137c1cd041a0a5c137803d072a30ea0bcca8512f2165c53d8e891596048c00f8343082601241a781788827165c5428e890686007c4bc816f001e293453d8173082650fa0b7cee906ba0bf40a580ec824702245b8812302de176485882fc8827007c1a184132b76216c4128471170a00f458687ec96e30d0c7304b6f8c7a4e0a02bca5714660e0c2d787c700ad0f0e32283c2929304d454948558e621bea3cfc0f307d514ce39090ee8657204419586c6896712cc4e7436b8fae3b944198e8d0812101c024875d0a3e1f1420289e707ea28441e4891f0f863ac43d587b90ffe2944520831d286626d442a8a4f0a6624245b7836b0b3a0bbc1768cf521ca029c05481bf129114ce37a86a30d8e14cc3cf4b6f8f8a1f5c75887c3123e0f247728e8d07ea284420289e70812101c024851f0f7229445208855149e50cc4da831d05de0bb467a842d015206fc59086fb139e22241c6819f0591215618e82ef05da215405380a9037e583c37d86dd11ea1d043708cf519ba1d525b1c2b721e52d86028804d05f92d6e2b6862296871be45a181c08ccf2d4459243bf8c760efc33344d19cda11dc2684b598bfe26625abc2bd23f12d4e86a80dc967f177c47486f2875705a40b183aa901f1ed440d83fb120e203c75088e69593)) (q (ReplayFast.packedGroup 6 0x4a043bd9041050e07f44e7838d1b3646cc5af811d106107f63b786e114a2010c3bd828725020b4c18e841b0fae193475e834f1dc9010e37081fd0a4a1e04146891f0e6229643938a5300860b4c528831d08361f5c3b7864d0c960d3c4e7838d1b3646cc118811d12d60bec577434f85820674443889103860bb417dc3c9104e4652169c6e11972368429281fd8f861f0418e86e121ae1d0c4c288f504820f5444c842905da0a3c0e1401d83261f1c4fe82b708360de400e8a330a3a449200ec5af003905c64cc8a1103fa279c1918455136a10b4692413386f228444e780fd0fae247c519838308d21f1c2bb811b10dd03f62d785bd146619744cc40bd9bee294a042c36f06ee0eb48c6406986ae106c034865714b20f2c4f387bb0f8e295c1e683cf079230e40c9832906f60b2c05e891f03b202142158c3f051e26d407e8a4f026617f409181708267397c0998a5082e340dc4834133936a279c3dd891f102e05c49438721009219d40db8b4303821dac3ad8891069e0f0207ec76f07923e8c7f486a508ae288c4a885b90aae17f42588639102e02fc08e87210f090216034842106520dec16581150f8e295c1ab841b0cae29641e589e70f7607643e883cd079e0f2461c8193017a247c07e8a23010a26d42bf82031f463fa4418869708ea1dfc5288a330e5a1e72042c35700d20f2c4f3816b1332056c194837b059601bc1a18b711c46165c5208097010a164207ec91f1902155c11e877f0e42205c2fe8d110a1a12ac2f985df095a238c474852d0bf6358c37940699872064c3e38a5706520dec16580bd06ae44dc21384251e5626d414387d103b20bec527863d1f461bf47f486990d4a2944511806905a60d7a034c115026601a407e887b10ee17d45378b4485f7056c08a837b123e0bec836835f026601a407e887910f621d43d485f30782117c32542fb80de0ca448f88a1113e226c2ef83c10c9611a422f846514661ea4511806700e231bc4cc89e70b822dc205ec35702ca29541ab80bd0bfa0bea05eca5506f60d5c19487df10c2279c1e5875316be30e41658dc918de44dc212915103be019c05e870a90c30d5c20d8685101f1f1c52b47df86ae106c3e38a57188e1a144f3462d8efe1dec11e8507098502162fe89fd06f60ca40918eeb1efe181c3a98a55010a0f241e583cd13ce20b43dd88170e421f7c215862b0c5a436a3efc9fd0796279c1e6832906f60b2c037875314aa3dfc091841b051e0a3421089b50f0a043cab1811d069e28cc31c83430aae288c00f85c121711e1652a891f1062130c8138638810b0ca41bd82cb187244bc89b84251f360a1c02288a1010a01a41af87d120d902162568861123e20ec042475393fa1f1c52b837b0652106c3b782fb0bfa05943428d4b13ce29441e58b5f03e250cc3039137163a109230dc7df11090bee4fe861b0f8e295c3e682fb14b11c2e0568293115221c230dc37b0582279c1e5831d0836247c52081231efe30e41658dc9084a064c7e681b703be454414089b50466186c54c42fb90321eec17d88110e8e076217dc81905f648744e742fb88364bbc1e4881913fa0ca41bd842505020bec37b87d114a51a163dd9169280e4bba1aec4050f760aec3a9878b06ba05445cc42e7944600644cc401d81760b0411d891f0dc24524511801d05ce279c00c868514220e4425584c311da210400d870b1972368466787c30f82149482181bd0e851c2e00e823b12ad0b9e1bc8193067a0b9c037870a8b6f16dc4e785af058e1c2e3ee85768b6f284411d914914460ba448f82c1003226642db92db003a1f1c437468585d20c5c191831d139e26645088019180a288a2c9c31d0a8621422beca4f001e298a2a1c0a905de13160a08cc2844308843ea43978af2536c04142758166128c51f89f3134a293405089db00fe16dc5e6866f2cfe41fc9a191ab0b26050437c88cb04ea12620c1c2bf1b7102ce35b86970c7602cc7e185c108ea2efc5cd839703de1bd40d5818102fe060c45f84c50b123fb455b8374874b17f41d28eea872f1a5c31d80b308ea2efc0c18ba10d2e18ec0598fc317360e5c5b484750b121bf438885c1177e02340c18181156e3fb41ba84c5a7964fc21cbc69708ea2efc0d586970c7602cc7e185c1004211d45df8b9b02fe06040c183972c46215a1cbc6970c7602cc23a8b9b072e1314346849b0e2913163ac87b72b3a1a1426e40b388ea13142c586970c7611d45df87ad02fe1a3c05985c10b2e120c2b58705159510462b58acb0b1e164c0508b5881671eb423a8697177e05fc6a9856b0c762e6c05987070e8a20ca059c7b513521eb434b863b18fa11d45df8be302fe10440c0856b173615f41aa83f7061e02cc98f804d015e1bf440785428afb24ec262c6970c762e6c63e87ad08ea2efc0bf8d530afa2bfc23a870b0f0a02242624aff8afa31f423a86970c762e6c57f8a9b0e22008480b4aff8f5a15ac7728697121620ca4d4c6970c761ef44c6c1d7129d1ade31f86b692e3069434c8c12920b0114980480b8e521bea36ac7cf13d904ee09d841593da003c3e789e68277165c09d89a9082a170423f800f13ce27946b590cd0906072c03144158b8e10544f5813b1352165c322847f001e27944c689e71226350c6b5861516660e7c04d849310160d6c4ef923d02d63fd436a89e9120a) (ReplayFast.packedGroup 6 0x49c0849089088a347423b90110f0e45fc3e08a56829706acad884771fd105260a48df70602054481d4149829204344fe818d043e20043e3814b14ad087e2a28d1d0c4906363a383f0829337fc0a4835f13fa1e143fe814b86b636ac3858a1082931914161818d030237fc4fe81490a7a1b1c30f8811015e1edc1ad8aa90fc6284476c870a829337fc0b28dff13fa19141618187031a08940868a510092055418789e702a2052c0c085fd1022290409181490d8e13dc01c80af06b6578c5088dd5197a23f410bc999199626d20a4c0af043e0d6c3818aa90fc62844281812e821b19141fd87b90eae043472f82c3030e018c345924d093a18749ec8336821b0fec3ab87b90c8a112c1e483fb0eae195c2608d1313fa203c32283fb0eae085c1e481230312195c26086cf044a344c0868945090603344f3835b15521f8c207841102922bea260c3fb0eae1ee4322853b0e2a12748e6818701661a2c19bc3370982162a32bc3fb019a279c03181b7039626d419082ec842f1d5c3228adf26ba0634389821687f73b940918a410c8a29641fd83c90cae19dc4f386cb0cde247c3e68609151627f457387f904522664390858f0b22388417686c90906029c11981b70dfa2cb437b868d03ba170435846cb8f5a2b2c810858f0ff2120c5f94677a74e2b2c810858f0ff2120c3908ca08caf0c4419189e70f7a0af40eb93a70c5f0c2c565902119810c8e18e832306420c5c5088999136a273c1d981a3070d0fee52c87c114ae2aec15f8dff04522e5c3a290f710490cde0378645149e1ee4066875707f6397c2fe82c3030e4934349868b0906127452081230d3e26d47eb89cf066e16521fdc7570f7219141fd844b8586055c0c3924d23d50fee1fd89fd019a279c3ab844b142245740348217139e022c56f899906362b2a225c18907f6206c1af43fb8eae1ee43228dff1a2608a41e483f51d7214ec16186c914222e34b3680630f1e072c52a8827136a40fc5548089133104ce6ff8832819b04cc4fe8405019a294c3ab8dfe819b03343174133819a203a07bc13314ad033606680f714220fec40d919514a6206c1fd86cb02a222ec91740f7819a1ee45b080f703ae112c4fe82bb061e05543c4927d1941112e0eb80f7019a1ee40918a410bfa01a44e782b5191d10e640c8b6681ef0334977880d1025033606681d1136a03dc02b833314ae351c50840f7819a07444da81b7087227f43dc86571a8e352c5088a5500d20a3c4e782b50896205c0f383c905ee064c33b8f3a819b10e44fe80cd14aa352c40740cd887227f40668a111a8e203a066c43913fa1ee403489cf019a0ccc19a89b51332068c05c89010ad9033621c89fd00d2273c3b787b90896205c97780cd0c82062403180f70d16126c29d89450d9e1bf43f181812a0e1ac2066c43913fa01a44e782b50f72112c40b83c9019a266419e8a4102460c2c04b8c5d1941033603489cf0ede05ac81f8427136a0de406695070ec3064c217444b80d2273c3dc891f0e421d843b192ef00924a9411589b51332424481f87a11e6910e63dc891f2d220aec202810122b61d843a6804914aa04c4520812303ae35cc1878311012e05340588b8f13320de421c8a11104e05ac1d4919f139e13f48d58c6108951e76042830e8bf31bf45d24391832629e20afc5f907221f8204ec15f013a03123c2c7cd14b11d0e1bc8b24898b04f4262470b80d2273a379c4771ecd1b6e1d481d88d233d9c23b8d5a8cbb455c33a45038d2204b404686bf0a05195e52b87c713fa456c3ab88328c5f1f0c52b4621a02a123433985950e5a25da2bfd157083114963268a4e8a3b1904a27451980c60762281c9cf00d227f226ac151060113263e889fc8977230c0ec4445ab2a2aba20ec5190db50fc655d8a58879f0fc426a435f9d16295a19bc08b08590b4e52089e71cf2266212dcb8714b104ce19c8133176e3a32099c7d702fe1324772405785a60c443eb8133136a0cdc1998a1100ae28444cc87d706bd051e1ce8e8c82670b4c0998a4f028e279c18e8a111c723a320a3c2d30266293c0a38a330b5e1f5c1c18af504b504ce0a38a330fae0e0c169831102660c7419a87c713ce26644fe82b5079e1b8452a8ee5080a1eeca6983090bfa331452043cf8b5e5774326837903264cba099c147146616bc3eb838305a60b0450883cf2bba19342ba823b02650f3e16983110fae1b8452a82a91d1a3b941ce83f5103a111208bc1170c71051e16987d7028e279c18e8323142226641afd561015d051e16982b5028e29541e7899906be3a2a1e7c2d316420d3c665414785a60ad40a38a11066a0dbe28e8998828f0b4c3eb836f028e3b921b7c2d32ac23a2a1afc2d306220cd45088e39176e0d3e4a58a4e85a70c443eb89cf06520cb418b8a11136a279c7468ee507de07f63dd8e168087029c1f5401d8dc2010c326875b27a20c74174891f05a636843c0828d03fa25ac88c91b3083a273c0ce801d05de221c4cc809d095907f6370864d27a20c741a787dd16be2dd40fe84ba869f1b8488c91b30722255a169c6e1008619343ad864b27a20c7448f850305a6446485691b30722255c2618ae505f70f5437d42d38dc2010c32585030c9a4f4418e87dd16be2dd444481fd0c421dd4317842a83fb1b843ad831d2b0e366c08e88508087247c18e86e10086))) (q (q (ReplayFast.packedGroup 6 0x24c51983830b5e31fc01985551ed218c431c872d0e5e04e44178318806700c44e78093146604343eb83830f86294c07e89b500660de43e08a5907ea37da019c91f021a16bc02b8c7f09862b6433780332bba0b2407b8a03089e16fa086c3930dd2577207ec031139e015c0498a330f86294c8c087d71dca0fd42d781dd18fe247c2dd888b033e564c16440f78e5a220a049c0851d7900c60498a5700ae03dc0868a5102e203f4ab08031136a279c0de899910722902018c0fd006229540b881470f5e024c52b814914a613441a7845481fb00c452a817106ae0434528809314ae015c07b818d13ce106c5198211149e38e44da81bd148207f46748e911516129c179403182e203dc0c689e70292294c07e83f51482038c01885fd197a26620b8c093015d051e049814714aa02bc0868a510126295c07b89e70292294c20d839d03522dbc5278e630422064c519838702e108463708e630b6e57720d4c39d056e024c52b80f7031a0524529808514660e0c2bb806f05ca06a41a7414781263b94049814914a6303c057410d8292294c0868a550e8a03f43dc8ecf103a1954934896e821b024c7728093042e0e0c5198a5700ae03dc4f3814914a604340db8d151cbe17f41698ce70032288a086c0f7031a024c52b821714660bd40378a410f7205245298757028e1904031868b0906411461887050bfa025c00c83471cbe06242e1926f086e3a6207ec0931dc903de07b809381260ce41088a590292294c0868a55076603f45208eeb043e29443de8591012e2e4c0b2421f8e5615742c883c9012e3822049c14914a6084452c8093042e28cc520842d1c19085e0a4808514a508460a48a53103636aa0fec39d056e1f5c1a3956105c228cc1c18bde831b16e42de82e682931acc41987c904b504361d984cc80c30214419808514a601843e48a5880c3021452980611422206c5d184c880c32b2c3da87b1010a294c2b7810d14aa05244e7895f149e10bc3698ad715fa064c0308a51019a279c0ec9143029701bc04585a5133105260868a5502462b2c3da87b1010a294c2b78069065227f40a487ed06f2467c27e814b149e10bc3698ad715fa4184ac3819308ae26d40308a51019a072c4f3819115160d841658851222605a408e84fb0c721524b20414b80d227f43da810d02921fb41bc87ad2376064c0c0817f237e279c202879c8293295456587ad010a294c0a486d10296294473e943b14461adc4da414b8166288c6458f1d0e4237944da414980d227f41948a5502462b2c3da87b1010a294c2b7891f149e10bc3698ad715fa4184ac38193136a018452880cd0396279c0c886811516435c1088719095a1bec27e84ab11a60e2c0b49107059610ac35c811d0eea18e2030c7230cea39f40db80611fee0642086cacb25ea273c89a8752810b05240c6835b142207f43da808506660ca419a89b506de273a042c18d03fa2b2c0a4835b1422048c04283c9021a2944322891f042e273c0a58dab25ea2cec527880314aa087c4fe822503020b0c3f695b106f213f421384251efe2a3a161caa90fc63b62112cdab0e2a1c9478986d10fc619340c98ed8843f08a45d28c370a61085e0c681fd159605241ad8a110fae048c3f780850792043452886b3123e44bc034913713fa23e442e84ab04523ae420291351286279c52a8a4f151629bc7b541fd829206341ad8a11010a19140fe89cf00d227f467687ff172d07f66d587ff0c4506360a48085021a294452b805707921914057840507ea279c508943305da26d40db81830326068c25941499dca05941148a59010a0f240868a510c8a2e5c0c689e7064605245659021024645020a4c645010a05941148b97029206361f78403104a4c2c4044149821a059432287bf19d902160428ee502921ebc0c68a4f021a29440428a5703fa37fc39087470cea29544a58ac483fb02140574149831a293c0868a51010a295c0a4864503fa205c39087470cea29540db8e630326060c74641fd9dca02160fe8eeb042e07f452c810d0c8a02143d6821f14aa2df437b8a110d9a1b243f687cd0a7e47341bc892f15c5021610b81fd14b204345288645043e29545be86f70d921f3439089fd0ff219d415f80850afd087e52c876f1dda37fc6fb83011a3a220210bc1fd045205920fec10d14a20d6c5088225139e0ae452082c313fa07f416d8181043e1eec4f388fd0636085a10fc35b142207f416d8225139e0b0c4fe810d14a2048c5208149043e206452a891f250e205c8f587210d7a2cec0988675128e1fb44f38379045654e44cc8f35168507f618883230666279c0fe89b485b708944e782c313fa0634527810d14a2191415c81231482052410f835b1422247c59d8337102e1c844118675128e06dc4f38191060e1d7c18782d705b6053409795e2866f2cec40c8a55123e1fec3dd86c91e26279c368810f07962a2c42c864b152a117c42842c3845248d2112c10d14a2087c40c8a5506b628443f787d70d6601a419489fd1bfe37dc390882306f219cc52081312a7212542fa87d4843f2e5c6d589fd044a273a0c6c18d043e27f411289cf015e052e37e814a844b01a4508835b101d087e0c68645057e37fc1148df70602208c1bc8127263e422422284770d2219ac4e7819302fe46fc38489e6831b04343228a591e0e27f46ff8df70602) (ReplayFast.packedGroup 6 0x52c4cc93b1066a05ac062809702ae26d40b882b517ce0c2a0abc7bb02ad05c616c87e9171e20644fe826f14a9052e0668a5100de024c02b8a330b5e006c52b80311422247c97a833d14aa05c4a18863f1262293c04b8a411676052c661417180ae15b20abc1c91699052e2f885ed0c52182c45187810efe1b9441e8a6e8127015c8e18a3280af2904030801b14ae00c45088057011602344cc833502ae3a4404983a92bc605c443f409382ca47940ec405780c2006c52b858908ae007402b8ba52b6205940ec84710a264bd4511894514aa359c528405799de293a00ec589074211dc33195b080371f5c7468ee5059e273c15b82db14a2024c3d687bb1482006c1c187d9003a162422b864b149e1bcc0e3401d8fae006c1c1803114223b940498a410f76279c167814b139d006e00d876f0fae3b9404987bb13ce290409180570062284454582db14a207c43d582cf139e1f0c75e87c1167612b40228887117a23cc3a08ce90cea583c55589b505ce293c85682e3033a0754326825b08d5006e17987d71dca024c3dd89e71482048c02b803114222a2c16d8a5103e20dac16789cf123e2954413801d102a2cec52785fd095a34146888a9f0b1e255441f899900360bfc66789b485e71f5c77280930f76279c520812300ae00c45088a8b0f560b6c52882cf139e3af448f87210e8e33a452a89b5003a4a047b4960f1556293c1388a2303621a940878ab481270bcc04942f589864912179c56f059e273c5ad8ebc85cf1bd45e942e3895a236437d8031142216bc6df90ad1df60c7c0b48b7e85b71f5c77282db1d7a1ee41678b5b139d0b6e75e86410fae3b943dc82cf139e3a340309382859f3af43eb82cf010a0e0a167c2db006228441c68057059e0b248d9823d0fae3b9475e87c70f82247c39087570e8e208c5288a5502621b8437395390b7e19d47f184ad0bea221c25588b7033e44bc0de83ec85b73af47468031142246cc368820885a718c42c7852112f90b3e0188a11071a015c2cb85af1466018484f82ca8413191469840c9856a422c06483e8838f01844f38031222a0b940d889b506a64fa451185c1203d06e62b69430813b0ae452c8d4914aa02744cc81c7136a00c4508828f0666247c10489e70796313c6e490bb21d606e41be8831212249643c0420981922e0a04ecd4914aa00c4508891f0b7a0cd40b5826f136a06c41729507164a01bc4f38a530796372463780cb013a584c21481b70132005414082090d321a945288a230772345a137c031142205ac2de891f207e3cd41e483cb0f42279c31b90910f7614ca135c1bd1309098615b87bb067a10140648b8f231a0c2212dc6d109fa1bac3718a5714aa422c64b42258b7625a44328396842f0cf452080cd14a21eec2d78efb0062284448f8b3b0422085c1e48309060e025c0db882b1985085e21290d521ca12ac256915104c219d2108c163098a109a0feccb7063e006c21181ec8353022c9e9418d851e40fc79a83790f422eb20b8c0cd0f764bd41d4805f171e06048a192050b6a21120abc031142201bc04589990b7a3782099cf5d08d5038e31d8db6817b18ec047c7b91a960b8c21c405b8b5e47f442340338e8e206437b8c97080e20448cf83ad0f562c2476340318062295c75e803114ae00cc528805b0f8e27f477283f51cbd016e0188a571d7a00c452b805b0f8e27f40ab84d480b700c452b861f0f161f1c4fe83f5026600c6520805b01c600cc528861f10361ee405e83c916ce20448ca8a550e421e2c529803102e2293c369877b136a00cc52880cd0502023c169417180b6509430f403180b6187c40d803314a202f41e4919514a62d9c52a803102e2273a05ec031139e00cc528805b0c3e03344f3831705da06dc05e83f507fe0bf42a08518817b02f401889cf0066294402d861f10362d9c8ca8a5514a605c68309425149d0526ab18570817b00cc528805b0c3e033401889cf13ce365c21687b91036038c4da834b017a20448ca878b02e60b3c1d181d8817b00cc528861f019a279c01889cf0b460c5c17681b71b2e02a43b387b90836247c1ff92bd05fa4bec2a09055149e1a340318a230d3a294c52a8afd0eca400c4a88f5d1525016e0198a51017a016a0a3c3a319c503f60cc84ee80b7279c07e8031139e0c5c0198a510246038c02d8a5907c6290454587cd13fa0e8c20d891f14aa1f245298b25149e1fb4af186d1021e42ac41886370ef21cc465e8318827320c4549863681fb00cc528805b14b21f3473889fc817b00c402d8a5901fa40f44fe83ef074602f2086c4470886207c13540fd8066294473b8eec81c700cc52885fd00b6038c43f405b9036484c3dc805a81c717f40198a511dd6206c0c440338062273c48f803314ae038c1d1810d146616bc07e83c907ea0fbc1e78a5913ce147c18b87c905da294c0df81390c1e31fc41d9075164a293a09cc3c9074613342ae40bd8f9202f207ec03314ae038c07e803314ae038c1d18df6821b02140198a5701c603f6461887e812303cc04840e3a45e294c019826f14ad00ce74580330127024c51940338066295402b87d70062273c20d891f0b5e17bc63f80fd1dca20cc3e1882f0aee121c1fa80e30cb229042fe82c91516166c1c98a9281fb17bc2d7803314aa1f5c77288330aea0fd43cb80e280671f5c01889cf0836)) (q (ReplayFast.packedGroup 6 0x1ee401289cf0062284403489fd0d3e057434484091482048c241909d1cbd015e01289cf00622844194891f0a9e155c2aa8a2309560574897813107a61bea019c7ef0062284401289cf00d227f400d8a5700ae1acc01986fd10ba23e452a809301c62942049c01b14ae1bf431e8093136a048c05e80990aae288c2c186a5115a28ca05ec01b14ae1bf401289cf0062284403489fd0652247c3f68379233e0b2416584fd032604747d184ab0d4a08f41468c81144502660188a11013218c431c828702c61bec537912281331e043bf812301ed024e00d8a57004a273c0188a1100d227f4194891f04060a3c3f68379233e10ac27e81690955015e00d8a5714a6015c5288093013202f44da80c51c4a2952062c025139e4c4c0188a1104061fbc03489fd0652247c9c78723157e0a3c4f39091036e037415d87bb080a153c482830f161a463462940bd8036295c01289cf0062284403489fd226a29540ee8a5300ae2944049801b14ae00944e780311422247c391817b017a28cc06286d70aaa2bda062c5af18fe191c19485bb1116067c4a940bd8126006c52b8031142200944e7806913fa0ca4030809d8fda0de4819919e8133006c52b8025139e00c4508806913fa0eb43f640938036295c01289cf00622844034891f0da22da4383810f14aa345c391875b15ee2afc0bd85550956226c468826308a61ae202bc01b14ae02645b4810f0062284401289cf0da2294c05e8a55019a279c02b89b50d3218ec194891f01261fdc14681cb0f721a3c3458b1b0e4204c441887788133294c00d8a57017a295406689e700ae26d434c863b1b8d024e529801b14ae02f452a80cd13ce015c4da86990c76024c3688dc68127294c00d8a57017a295406689e700ae26d43dc877b0e42379202bc025139e00c45088329123e080c1478c4f00ae1ad43948da125d220c202bc03114220a3c01289cf0652247c8488cb9227e132c3688a2301660a7c9298a32804b024c0628099136a015c4f381970e1e015c4f38099136a00c4508812514aa0a3c199801b14ae024c01291430326079c0de8a51018a293c0c0842f0c9a19043ab8716804b031404c89b500ae279c0cb80311422049452a828f06661fbc049801b14ae27f40ec809d1b9231bc1e5826f11fa06dc04b8429133229440ad87b90c821d5c0318e870d1600940734057824a295402b80c50126006c52b80cb149e052c0ec863d0371052e1d4870e824b031400d92f514ad032e06589990062284404c89b5018a024c00d8a5704de3cd44fe83792286060402f40cb813226d406282b50062284402b8a330666024c19e942105c2064c1bc82170c99026604c8093166d02660628057146616bc00d8a57058200c4508891f13ce0c7409280990aea15e42f685f104f2032c1bc819d084e109464a816b14aa020c1468b148197279c09280990036295c06587ed03b21b4437e864b149d049606280930036295c160803114220f241e583d307aa2b8c4fe83a92286064c0d88125226a10ba092c9fd0fde006c35985b5044e23e44b7851f0df5026602b8a33006228444f3831d018a024c2d7801b14ae247c177809701320de41d4908b16be109c21281d9245e13f40ad816b02d236ac4cc88190692388c0728a551446005414688a308ce155c25a8b3f17f5026615c8057146603143f7801b14ae279c06589fd013a293c0ec8dab103229540188a11063a0bbc049891f05ca4f4c0c9899918d605ac04c842706fe25a2065c057146600c4508831d012616bc00d8a570582247c1ab82b722864f4c0d88999149e05ac77d8427085208dc871884e818b006c52b80310189024e00d8a570062024c062ca5902ca21fc1fe929f1049024e0378057146616bc00d8a570062284404985ed0be2052c4f3831d0af2115c0628125149e119c0b886d1033a19340c981d5056e055c16f81dd069226640b580cb187e00120eac1710da200c400d8a5700de024c02b8a330b5e28440a589e70af2115c0628125149e0674326831d0be2247c4fe81d918de0f2caf190a9010e25a404c8998833b0ea4845870303b105c602b8a3300de16bc0188a110296279c2bc801b14ae115c0628125149e119c511831d174a1fb44fe837905b20b544578dc90796055c0db8427084a05ac1408d33133104960928ba50fda07644578fe8824b2da437e8711024a0764a3782b716e61ffc58040c580de015c51985af006228440a589e70af2115c18e80930be2006c52b891f0f621ed40ab817106920b644cc87ed0fd205ac3688819018a295404c819d149e1bf42858d5d14a6288c52881c78aae2bda0cec64d187e25a20b8c7b502ae01bc02b8a330b5e00c4508814b13ce15e422b831d0036295c0b88379075222bc4fe81d90cfe37241e59081036e1094527828108ce081400f8a2282e3006c52b87ed05be1b440c981b10a49055e02b8a33006228440a589e7063a01bc2d7801b14ae26d40ab81970fd20b7c0b888190326021c52a8999207e0cc40b58e2e832f00c4508801b14ae0de41d489fd03b242ec6d5881914a905c600d8a570fda0b7caf18b69170a1d820abc9b500ae28cc0188a110296279c18e806f012617c400d8a57123e0b641a987ed0fd2021c36888192bc62da452a842f149e0a3c6d090d7032e313c418414b80de015c51985af0036295c0188a110f76) (q (ReplayFast.packedGroup 6 0x3b94095875714d2208c2048197030627c418e831714360e744ec419786f2011c05782bf032e070c1b480471dca04ac00d87c50eae29a43908ce90cea26fc0db81910326068c16489d88387011c0578ee502561e4441141b9808e02bc15f8ee50256208c114931e836b03cc5504197808e006c3e28ee502561d5c53480af104610244f88183008e3b9400d87c513e21eec1bc812b0eae29a43a38909104604c43ae87210fa63ac40aa80b104fa268c52585ab0cea06dc6eb8b3b143654e40228905112e3cec0e041838e421eec32e417b8f7645b20bbc74102bf1b7447a412b808e006c3e280af1dca23dc4f88dff07ea286c18e8d130452191438a853b07920824095825509b104ae0238ee5015e0fd400d87c514360c741e486d114c219341768193010b06dc0424047801e507c0bd8105057e08a432280470d9e38041048acd09ea0f3c9668416808f05ec007941f057e0414081812b008e01942ea815e825705ec007941f020a4c2c32282bf020617240c1812b02be1b4435d85d7257a15142788d2f0ed9057e322956922c600f40248b791d9904ae007941f02f6041498582290baa2b242e48183001e507c0bd81052616242432282bf02561f043268193010a3b340db8177009104ae2e48183001e507c0bd8105261624242b58721057e29dc0958a3f149a28742ce8cb91cc62e240c98ccd127e3bec0af92810a3e164cb2e418394c21f042be417b801e507c35f817b001e507c0cb87c10372070c007941f02f6065c3e081b906f20afc18081b50792060a0dcc00f0255065e00781b902f6507c0cb81c3874e0f0a0dcc17b001e507cae28ef2832f05ec007941f032e06d6689830109ea4b320cbc379001e507c15f86c10307003ca0f86450452060a0bdc00f283e0afc0bd84f309ea1b0c36286bb06ee0dd49d683c9079e0de47b380490806060e540800f032e27640c189f0832f2a043e0866d13b6060e8c482c882f7176c007843b283d05de58c8def14d105c61d484bc82cb077c136415d840620c20acc5051455055e0078032827f0564411412582d22bca08eca0f075e28544c885a91415046e4d68177142d03de507911b1321039e4c4911b1365038e2f08a0c819b290c6b08a2481970214b1a967503690216322818280d33d9c129406182c60f6c213403191460c4c21596130712192200dc03310fe021400d402583263fa200dc03310fe00c45088025139e01a44fe8061149e08a400d8a57006621fc37e863d004a273c0188a1106521b34364853f239a3fa4332819305920de459e8787104901860188a11004a273c00d8a57006621fc03489fd159e00c45088025139e006c52b80bf006621fc03489fd0dee018427e91b8817f0ca486840618ede01845118031142200944e78329003600cc52c80930f92247c45c84ab0bbe33fc45589b5017e032c06683db083e12b46ed8a40819b00c45088025139e0ca40198a590126247c255876f0196033417a8959095903360198a590c1a1fe47dc8a40819700cc43f8a590062284406589e70cbe2944775873c819700cc52c8025139e00c450883291dd60f8a05fc9b50d4e1dbc01289cf0062284419482c91852064c0b58999003e02fc21282810526083c3fb834313cd02fe0188a1102c600cc43f8a5908320f6432f84ad14a248e45204093871644bc16587f5206d01860198a590f9221fc00d8a57004a273c0188a1100d227f4194891f00ae28cc0308b97104a1bdc04984572361024e018803310fe006c52b891f142200944e78a590f9201a44fe8b97104a1dbc194864f0c96066c049896b0aa246d4520409391721bc4897816911d20f6c1ec8fcb0089015e63f8efb180a119c5938dbf047a24a40cc883d117221042ab95ac806700c45088025139e01a44fe803314aa006c89a8a56806700cc5278025139e00c4508832900d2247cac3805715fa1b4c22b80c50126032c07184ab02462b5c05f84ad0e46058c5288637019a1dd462789e681c72bf40918f5c819700944e7803114220ca41c58f79059628cc037903700c2165c2c340bf9136234410a91070d71024e0188a11004a273c0198a4f00ae1b4c0628afd2b0e01a40658093017e1c8444d88d1042a13a435c40cb8066293c0188a11004a273c02b86d324d617f4062906115fa561c03489fd0df6011444e88d3112e085427486b90e421c8c8ad8a510386279c3dc91792401031639495fa817f00cc5278031142200944e783292b0e247c0a08093225e1c847b584aa80af00cc52787ef003600944e7803114220ca4034891f10ba23e402b8a51018a0f041c5912f02d20b2ca9c842b0ee604743bb8673017e18d2062c05714a2247c0188a11004a273c194801b0066293c3f7806910ba23e4529958727a21d6c37d813102c6208c04980bd010b16bc0428a32817b3fd431984ab023a2252049c025139e00c4508806913fa17f409f814122b658ec4f34057923e00c45088025139e0ca400d8033149e1fbc034885d018a26d442988d511f2294cac380cd0f72279c02b8093017a288c27285b9128a026436884e90c9503160cc8cff1fae0b2408d83c0817b03344f387b90fde00c45088025139e01a400d88f910ba294c0198a4f0652561c48f80570126288c2dc80990bfa397c1e4912f09560f044b584650a1d026631888e112d612aa049c6410eae) (ReplayFast.packedGroup 6 0x9ee0ab8033024a272434b827b1a7104960ab81251a7107ae2f181ea83131b6436b81690756130c40541258e020d7c0c18125104e271c01f89d700661acc3378911139a04ce2dc895102c6155c47081571e7e1fbc6b584890f1a23ac4c2826924b104962dc835f138e060c4eb80330eae19043dc891102ae06244e687010656400c6b58f3f0da21e3206ec499010621a446740538aae16e44a880dd11c2058c169403393a6055c0928325012e00cc0ab87d3138a274c48886750ce606dc4e685ff0b4625544e187bb1b8900ce380815706d6060c4eb805313a20d7c4e3803313a624444e685a31ad6124c1b08099026a04f45d840998e5e1cb453784ad0d0e04cc32586e50ee202621b0cd6b0926168c64e85e91f9a1f6c537432582ae31ec4e64077993a16bc2f0857508c217a424b8325119e231c03b86dd07824f42192c4970fb62322169c4ad07823202019c35f0065014e0ab836100a5085e8a8931080a7274c0ab8053139204962d089cc801b155c2dc90910ef21dfc143800d0916037430286f91086085c092816b204656b210bc639255607ae2f388a2801b155c3bf8287286e42442dc84b50962408c81589510c72181430085e7001903762ab86371e7e0492029c35f007e271c4eb89d31222055c0298015042e269c14789cd02461c040f581ed1ad6350c0dd8671212232e411e82d301ba179c09e8830842f055c1b7821680a7055c1af89c706de014c19286a50b2e27343808d6b0536120c4e584dd0b821524622898a864b0d7c4e389d7007e165c251864713a624440ab89a7051e27343808d6b1a862ccc24983750b82262c0b5903f11fe1854682839f013618dc7fa87a1064a1794598884e86eb27343808597139617142f08c9d171615d48fe85350176070e7e68f2c80a7055c1af89c713ae0dbc02989a7139a048c3808d6b0906136c2a4897b212218c45c5898303862c0c4e5436f88ae11d44e585af185d014e352805309c65674295436b869e27521b0c1831a710d7e0238339118627121a7c7cf02ad0ce63e98156866f1ef4321898c86631dec283877e85170a2c40242cf8c120b3a158d24305610a7e1f7829e85271eec149401d92be0072085c5c9021504262e48108864717242b6431b8b9213da189c5c90c3d006e2ee801a85ff176400d41038206006a082c10500350bce2e7801a85cf13d400d42e389e6006a16dc56b00350b565a387a4859f1cac45942b39d3e1532158ca7d2951004600882ca8013002431642ada4161d5214fc341055902a69218bba808702a4021429385762cba13ed0cb28c10986a91941c801f003c130427b8f72242a003c007082509be2278ae0813f2dec04f400b801625a2136c1570921098e004895684b7002c46b40c9867a03220a9c5c102a509563d6848084a70aec553424b86760aca11ac7bd1819089e3529596842f18fc285419d8c825a52080cd47020103460c180d081630674023404d9b56011a01fcef115020c440198329065e264401f8a1503a201340ea8a0b0b720ebc0588a1d1ae603d2058ca0f03a21f2450b8217012e02c43a88595090646f210bd25f057608563e689f483ab007c34f8216809b2a047788033065200fc50a81d1065e264418882150e9e01343b5403f80660ca450781d500660ca401f8c191415087e3eb804683ab00cc19483ae8293175c00d407b8bb6006a01fc66f00660ca419789911de22a04188801f0246283c1d7803f00f61a9c352801b1432284c10f8a1d2b0e16443dd80970292170415e88ee8293245c50680e3029100fe7788a81039200fa07ac5d313e900fe01983291de22a041978991062203d44038227060a00fc024804d809a100cb4f81d4807f0c44778803306520cbc4c8801f041606940198329065e26441888a811de2089c00f80f50abe082c0c98a13057a0c2c3d687bb2a121f2c327801b08ae00fc26e42278246025c095c3af0b22283a07ac01f049608341d78a0f02464a348af8cc125c100ce7788a810622271c19a898b02462734380803301ea08d44e4801f044e542412995db0256275c2c8821f0f9a025c4bc89c52c620c12129c69f042e595422e422795021eec4e680330e02048c1888591012e089c1854235939a16e43808c1913a63bc454083110b22025c4c340339de22a040db81d12bb600cc5ca89c880673bc454081d12bb606dc4e38335131604ac01995091f6a19d2019c00f00662a043dd8ef1138e0cd44c5801f02460c446a18097044e0c2420690190b82272c2f090ed125a2b0a113c00f00660aec69440f595020ca419a898b01620c4496a830506522a04201834c809b0ca4026800f006603d40b7c7cf142d01365408329065e2644058804d062254243e5801b0f9a27d43e48403142e25fc113410190320402095c31115023bc4023823502de54241a687c913aa1bdc129812b0e920822129c561237105be353801f103205bc080c1010d0908d6778801f0d4e17044e689cb046a276c007829b006508d66208a811de21a9c4038c650f96006c32282278dee459411a421783a20af4548824b22be37b210ac69d17221ecc3be41d593b20ca450d41c38bca27620dcd0d51171065e13d8688830703d4023412b8d4e0ac2023c047130102be33a8673037e0faa023c645008e3b94057812b104610246fb81b9008e02bc15f801b0f8a))))) (q (q (q (ReplayFast.packedGroup 6 0xc1d181e480071f2c05887ef0ade1fb436883ff0ff21f2411681e50006128c060962914da19bc0598b9d08123e2208cc01b16220dca060c7ed05b6578c381810301d214f41e7840a80070ffc0f2822d0f961fb405882db0ade000c06095e30e06040c20540c18f921fe4368841b2c5259ec536892527fe3cc43378b9d12a234443c0815b02320a042218311018227b4321944e81831ccc12082ef05da0bf418c80c102ca1a1c25b864d1eba11ba1ffc7cb0bfa182416d82ff23c2578c08181e4845b1f2c16d81490fda145436882ff0fde1f5c2b787f90f9207940818b692bc600f47c4945514da08b43378b9d07fe128c204c123148e192c2c784079eba09ba1ffca6d124a59ec4a88d11023225ac1fec5fb0be6238a001c3c90f9602c41fe841b05b61fbc2fe87f90f9207949a883a307de0f3cab086d1000614f454280e916d2578c7c4967b14da249479889ed148e1884326878102ca0bb2058c2db0fde20943f487e506f202c40f2803f2dce2e5c947888e87fb1fbc0f2806985b64d441e78ba30866171c2c2856900d23fb417f853d00350b9e173814887f7193451a43f585c61b321f8c1030a010fb60a7807a833b0554171801b029205440ce43e98be217b41cc85f311610f0e2f690230af50c5e31d8d56840f06940e5820685fb1ccc42a41558c821d640aa42a58d8e0b8c01e4095812a0c5c15289d91502025418b803313b61f344e283a300061fb2152c095062e29ca0cec04923d60672001c047054a025418b8a811552000c17e83c3055227121e1c0331f6d0bf60198d748553040c35f42a5812a0c5c0198d8715b9087e3d68148812b011c04a821f13de2a0420d8feb2811087e04a876f043e4f743e48add0f8227c437e87cd26a2277212fcb2502920b8c5a8413782060bfa04ac095008d03661e48136812b025472e82a904be270c10f93dd01b251445e687c915ba11fc3e487cb0fae16e448989510f9a056c02b89dd13c60a94af141378aae16e420d87f51a2225440ad8119026e110c14087810efe1b9437187330271087e06c8a81043e2dac4f842a9979a0c4406c8a811dde0aa42268046854b040c57d429d85c605220f1c9dd0fa61f3423e41cf8e360f0207cc72119f103ae1db81ce812b025406cc0eb27ba2a043e687c113ba0e8c4f84095979a11fc07c8123150202540ba817302b6036412f80eb27ba3bbc00f841b06221f24319863715ba15242a781e313d61a7c06980490936578c27085c10891078e3958def0f9a078c2c8409581b2097c07593dd1502106c04a89eb0e56048c07c847f0b221f346f7923903c70a943fc40958246025424185a6812b2f34777869f01b2007c18880950b8248fc027964a812b03ac5e68eef024603649ee80f90d3e007c1888b0f012a383426e809708ae31c4711415585ce1b1a06cca811dde2f3418880d881d7011c540835b069e2b72074c1030035031e8ff86090b46155c801895116da185c2c881351526218c18c40959dde2f3401f83110a9225ec063804f02e615942b38039003e03a40aa809481d32c3c5e685a3053a4c6c0f140c792f61524587825f179a0c4406380eb0a6e0bf42e18e5d1716055c03d93dd1c6e1824074895085fb03ac29b854912f6031c7778bcd0b46007c14ecb0f06222e2c0ab93dd0c1218dc0ad937f00f503ae587854912f6031c7778bcd007e0c442b3804905fa007c14e8caf09a603ac71b81e3971601ea063c5a3012e031c18b847f0b21031e04b87010b21030e16086b7018e1b440f180c30da21f24142d35127e1069e2ff81a683c729c4a8f9351008d031e35b80b31d12031c5388a6d148e29944cf89bb28aa1824b07875b0ef61644142809e818f031c3e48a6a818f0cb40f180c6865b0b04196824c83c71cd411a40c79d1224343e489c114ea29344d2875b0cea583c3bd9313013e078c06340c3a6be030a11ac96314e901ae0a6830e80971a5431d87bd0e9e462c03582350096377a1dcc1d123350eae35183a78c7e371a1ced3b107390e868dd817f034a0d545ab435d8a0e14348da4101903204041ae817a873b06043a541f5875248d45b993b103e901f62f8807c872f0524a3e801a87273d6c73d953b05fd0e362e08b80870f0df4213438385760ea4516437d82d2058c324437587520adc639436f867a0ad42bb859100de025ca10836b82fe0c2a1afc7cf14c902e605c8033056a055c091884b04f617fc1b5835f062231ec6b5890d06de1b4c37286e314ca267c24981a686df31ec2ff8a9d14ba296c4cd960f0db21b5c0d3436b856a0cf41afc7bb02ae31ec04b894106110c9601d95b085af1f3c52e412582d6268205cc125128200cc15a8047024a1b443dd864303ae02e418394831b161fb45d282d72452064213dca470da6290a092c0330da2035e32087570d921eec15a87b7024a4bbc06b818729050496b388944806700cc337835f138e24440ab803f024a272413d89d1064a1a6c34f89d7134e1c044e681231ad6120c3e789d50c821d5c03181b722fa04848f3864b0da2312a090cd6b024223846d0909107823ee449a41219ad6350c2a78555093223243ed84c300ce3f040b485e7121e0482195c1870d921b3c381853d06350c960ab8d3900661ee40ab86410eae1a244ae89cc85a7148424c88c9119e234c43980ab1f8217343e784ff09d5) (ReplayFast.packedGroup 6 0xb8c03240738f960b6a02ac2db025a049c1618588807b130c17d401d803a103c02a808b00e600f415a8901067a064c074809702162b2c5218e350b11042e63d815681d31eec1b5403d803a01cc0ab83a9007a035e3e989f481731684099403d803a0ea40398157233a00f400e908b00aa0c1c03992f5150a0ea40ec86b30672027e0ab85ff122a28144ee89f70c4204ca039c01d21160ea40398dab104a092c38182db05c6052400d8151261633e202ac01d075203d400e8055013e0eec0be87bb25ea055c845840f075202e423880731b561c0c31180d70f622b2c074810b1ad631ec24180971bd604fc20e4107a3ce0b4a074c33b082d02e600e8055013e3a243dd92f502ae422c20783a906f200f448681a30d62041c0d483c901721c0c3118645032e2b2c07485a1132628ac79a89ae81731eec0ab82b5058202e43258457048a53cc16c8acb191a0c220d4c1a91e76471c4c441a38676068a04fc01d075203d40d6801d2116027c74484a309fa0ea41bc803d04aa0cdc0ec8dab0f9620945048a4d0ede0f347bf817102d6376c48c8636835b0074845809f08e20ea416d8589072e0b8c0ec418d842a287204fc01d21160ea41bc803d0b8e00ec07a8e9f04aa0cdc3e58a09145e29341e685ff1ad631ec80a8489013d00ee16d803b035a161207bc7cb145e293424486110b1d015600e83a906f200f402a815725ea3a2406a8255190e03dc0b5890d0856063423f89e51a0a18546ed81ea84ab109c0b5833683534c2450c418d8796061207bd4dd1409035607b89de80ab00741d483e106f200f402a82150f9a5ab421340738db6007202aca1d238e269201dc2db04aa161200ec03b01aa022c00e8055057206a403992f50fde0b940c985c1166a1acc01e87ed0b16127c09186d108ae194c50989e914be26dc9dd8a8b1972079c7dc826704d506164c7911b13f5035601d87ed2bc62c9436886f7011a01cc06a82b505ca0b840c9833b0302017c2b1864d1336284c52f89b7031a27fa074ca1514ce28044dc818d1339035616e803a80e703a401dc05500764bd406a80730572022c18387ed23ae1c62039c03b01aa4bd403982b3056a0b8419d82e503260b0405c87e90fda475c38c817f030a146ca18858b15960d14326962a868b1eec0ab8e87100632344734073856600ec06a92f500aa0d143f680730b110d163da84ce80e711c40398718856700ec159829303b10ace01d841500de055c07b80b78f9e267c2d28a46807702dc02a82b918e6064c045803b0b8256d42c582db08ae1f2c3278a62816f01541598e89068a02dc01d87e90fda5754368879506ea0ad4170833b0706115c3e58eb2870700842c484dd1596408459c43758572133a1a2c2b300760b6c3f685890da2115c15c82e50326109475942c380363d6c17f42b3811a0ac605b8b850fd9095616d839707261602125c7cb0dd905c62ff86031499015602a8b25082205c40ab8055164a1fb437b86d11b56092ca7982c3165205fc0c986b104aa1934151424b84960152151ca251486168452d424b964a107a0b8c05501d31fb437b88251b55015607487ed02e22cd402a411d9452285cb5e8a6c80ab4bd406a8e9f00461eec368815700aa2b2c15186a9023a092c2ff8d6b264a1e9c159943b26ad0a8e3d88b2303ae1ac419d8b5680ab0ad40a1805529e505c60ec82b701d21fb436892f501aa0a8c0d4837502e2064c1a242a38da2055c1c1806f05620a8c56585ff0f9e4c92074c03b0fd21fb436880e914c6192c32684570326104a074c03b0fda1fa44128b850da203a476c8193084b19349cc40e980761fb43f48825170a53cc81a80e8883f474c3f640e983b21f2c074403b8fd200ec4124413904a53cc76c8b84860f022c18344118fda578c8e9808d0489103e84583a912be1c4423b863f160a1622149c293080a39aa1c1d1d304890b7615c95e3011a133a0d6c2e3072d065e4a28757032d05c63dc92f5056e0dd40d4817f0d621da206ac01d0c7e05c40468b692b621fb423b8b0480771c1cad8801d0c7e1fb401c803b05ba3b4201ec311081e06b406a803d0f76104201ec383007a00e41c2c3a9174a1fa45c28824870706b4386833501e90cde3e9898e8347104c01185c729e615a423b81c90346104412582050f7a1aa43cd87e4835b103c48081a3007a022c1838123081e24041c28383056a0c440bf81ad25ea0cdc2c484570832107c9d28a12883f0ccc8ef4419943a0ccc4e043378f5a18ba183c471200106b62078901056a06141c181ad0286079410941ad881e00f41c282b506221ac419b890102fe06040c980390f5a0b6c18387cb04264bbc0d68aa90e4906b616080b90c9a2bac99d403d881e0ad4188908b166a0b8416f808d007a06b406a44138f5a104a20bc2b50f76050c209cb29082307245ab440fa48617dc546440d8f6a1eb40e48bea88171f3c16d44098e5a2d121ffc7cf14e105060a0928a862f0c5c23b9394879f41a433541b9942e24943b781b886533a54143841b0da20ca44f693a307a6495a194ce95050e1b4405c832924ae29741e4826504d219d45328a470bfe164404b864f12da3aea185c6050df50bee1e982fa845b0ca48978aee833b17fc4aa416580722aa40ce40b196a20e343da87ad06820c24185843107ee075c7828b090ab61bba001c7cb0162)) (q (ReplayFast.packedGroup 6 0x9c0c5900302b6254480a811b258a05b20c5ca2902872bf456b84068137007401f8073226a00145658a850066055c2b7890d0136050c5058a29132617fc6b58afd15ae05ac7fa826e8287055c542890d013605bc486812582ae02f62ff815a81372a144818a2b143204944d08a6d1a860e7c7fa90150eca026c54b40b986fa18e431b85e709860c2a042c7cf1451001605c8073226a00740198157007e048c0428005141e290c5249587228e073c52280bd1b2a2792074c6d121a502f648e81f1017a07ac4cb40bd81c205ac05e86370ce61dd426540e18c6618c40e2855506f902f60b5839f0c6e02f441885211099001603980b902ae1f3c0028a5d01c236544f440e1a23607ac4cd400580e6050c6ca80048133163c24980990282058c5d84005828601cc122801d024600fc5ae80e102ae02142c780b918f6062c00280a993be03cc0214005803a00fc03981570b1e124c5998b5d18f6128c019856f0266561c123813b1e920ec437183c1000a1c6c7e680e90151062e0f5827c828701cc122801d024600fc5ae81570f9e038401980b9010a31ec04b858f094615bc50b8a650926091c36a82bb0f7610140a1818b061d091603981570f9e0384091801d007e02142c78483006602e463d8097226a1ee40e78a5d142e02fc099824513da0aec202896d06120d544dd85c11e91091652e815718a2509c2e08f4913761a7c00f89612c96115c28f864b06521b8cb2c40e1824600740398157010a00cc05c84a3226a249c52f8a190f9e02fc53681cf14ce2ccc07081eb13410216091801d007e02e403991350066055c2fe83af120617fc302860114861f3c2e58a47039e291404280f32a7227941bc915b0b6a208a042d587123a128c25686f91196036c326864b03260e6c042867881b70f043718529225e05a41c5914521b502e65428073226a055c3e782450172283c5058a19142e31ec60c901512a2400c50a851d02d902e6122801d007e01cc89a8b5d02ae1f3c06d8a25148602e452f40db848a007401f8073226a2d740ab87cf150a00cc05f80db144229245238f3f1a2225442f381630986073c5228a6f0019036e05f8a85226a055c2b78d6b18f604cc06d815b1452073c5138493048e36544f0424798a2029c04c81b481b728ac5369357202a3cfc28e80db13dd091600e803f00e644d45ae81570f9e2a1401983af1206172c2ff8605019a288452380bf0aae18e40b481cf148a003453784c303ab1b8c62a41cf8f7251120b6c135141e245c06a89df0176029c30d816c83132ccc24981cf0761056e0ab813318f635ac60c80de826705a42f38ac281bf055c79f8951026612243c681350311036e628827080e7036c039815b1412298c06f87d305b5037e00e950913b6282450e837b059601bc05f82130ede4fc40ee8a4d1faa1f4c7c0837b125615bc3eb85850b8226940b58f9b1886037c61483cd0c0e2ae20adc7cb003a00fc091807301b615bc3eb81d903960d345a781e50f9a1bdc4fd89f513fe1fb42c88093017e0de404b80df05920b2c0ad816b158e01bc341898e83971f34a854073803a072c16d902100e6276c4958a1d2a12084c5268fd51ad61f3c53886f70fda08241bc87210e8a4c2c16581b314d604c47e6915107d501ce03981cb803a075453182130ede287449589db01b6128c0918a4d039605c43e78a71048a14745358b33017e03840f589a481c305ac070839f05ea18da122c171149a4d0c0f5c5c101d1072e5268123143a24ac00e89db0ade1f5c0e58247134a05ac0f589f3057609141e49543049639d20f5c16b014202fc63080de83ab1f2c06d82470322007401f856f0fae048c0e581d5121a07ac15d824507921f249b988a7012611e4125c38901bd091e2e0838d0b0a467c04482b0848b0074122919f075a11c41c68856848b0ac4081837083d7007401f8123114e1f2452389ed20e6163c62883e30ff2000c293852d008a3dd20eac191003a223a0c8cb97104a1bdc3f68191233d072e00e85fd05fe040c158919f08e20e9206dc0db05b6072c03986ec8397036c54290210f62072c1098a2f149a04fc11486f718221b243a28a6a839701cc06d4145a06a0e5a096c265036503862f1957681bf18cc7fa83fc81b7051406d86ed0f96036e0a281d9028a036c00e92970dee1fb41bc8dd5025a0ef46de824704a211ec2c4858100de171c06f80e10c8a2b443c3820f207a4f8c4e2803f05a1051606d81450dee1fb48cf8191039628bc52685a1097229aa0e5c7cb03230b8c00d810587e204149854145828a29c43e7814514e200744ed8a85007e298c5178765149a287449581a905620de48cf84fd059601bc2c49035029217f480a90371f9a2a5a0a2c7cb003a036c0d48b850562467c0ea85850b12171c22b90350586145c0a4814506c60d9c1b481052b1a2d843c581cb194207ac0c881930c9e4dc20f5c2ab0d5a1e8a0c8c1c90686385c3d5819083974c6ca4693cf0d3a072a0eac1a905620de400e806f02f9072e0e5868c835b171c7f682c30b0106a608182c30b123b4c2c040db8352209410980db0fd21f9455487cb0259036e00e80da83532094b73858900de1fa41bc8b97003a05f20d1c34303a9065e289919e82fb229c8e4888e825b04b40938589206a006a09fc40b14e1042e8bf81d881d30e3459691b88117) (q (ReplayFast.packedGroup 6 0x163268b2702b100060008005004e007423a80430dfa3ccc31e8fe90b0639fc4d686c90e421fec411880302fe01544ef808501e901560598ce914290076013801d000200fc00281571416015450a85a11596027450b807301e902760138799004e015450a801d000a00cc01f8a0b02ae16845658001226a28642ab8af70da2027202ac005004e0004021875700aa0ce44fa4043804e285c1a78004804f007400280330fde00fc0008027015211d40598e2500861bf431e8fe90b0639fc0c986c90e42208c0988b4f1872280450289ab051e32e484881e70a9e06ec0de890516a502a601380050152055c3e98613140102a60028339003a00fc0028027008602a400086fd0c7a1d5c364891513ee51e40928acb18c502a602180050306009c499404383b2009e00e8005006600fc000917f008611d401386fd0c7a01547f48e7f0ff6208c401819302fe021405481a10b6a17041bc8abc815318f48bf80550ff633b2042c2bb263e0c3a013c001008611d4002801d006600fc01380850f5a46ec0c981a10fda17041bc83a1237e1052042c0270086000423a801d000a00cc01f91b0804f0004002913500861adc059917f003a055c01f87e3024602143d687b5159617fc6a18d6b012e009c06781090152105413e80e7271e509a054c4750b822a6a042c47502ae3f0c2c485c100de0a4c05b84148087000400e8005006600fc02186fd00aa208c03991bb1c8216d202ac6fd0411010e0029135003a00fc000804300aa02143d891bb034a1fb4357919f08ee1992042c001003a00fc00280330086027402ac157010a2da408786d1226a01545228a49038e291a02ac5b902ae17fc2d08d431ad6248c06f8a668087001400e8033007e00043dc8055150e2b2c8dd8123077e064c33087ed03420de48df80430275015600287b9000244d400e8033007e1b445b4810f150e2b2c0918055023a010c5fe80a9145626bc4f080c51b4231440ae40a997fa055c2ff815b1e7e40544de89ef18a2216a039c03300bf18f437e87ed06f2467c23b858900de0f3a02ac699162d00160028a1d042a00140658a1c800b0004002870702f201cc02f8001000a007402a8a0927e230e435181931f46076202ac05500e6048c0e587cd283901ce00080050e0e05e403980550151032e3e58072815302a43e58a2f017b168452640a98f9629aa039c05f00020014383801d007e0b6c04e405f80be00741a6405f803a276c3e5801d05b60644447405580020014802819300be01cc02a8c3912c901ce000870703de46e202fc001000a00744ed87cb00ab1a5438381ef0c7602cc16d87ed160e015409382c50e8a0bfcac681870d19001600088251e66042a000c00500e6055c04d800501ea01cc0ab87d3003a01cc0ab8033000a00fc02f81d903062d2450080011409027e2dc809e800315bc09189fb015217fc6a185a1166600047e6924b0761027e006872f013d02a609189fb0bfe35ac6a181330b42062204fc55703aa102405c405f800a01cc0ab805f01371f4c4ff405f80e6001402f815702461f4c02189fa80bf017c00e800500e600fc019809f01ea048c04d409f8c821d5c0ab8acb1ad6120c3138063030e0cac7898e5f0072457418d409b8c821d5c0c186b30f72055c3e989fb13ba027c6b581850b82120c6808c2d158d01d63e98a0480bf00140ec4043857a190c0ab8d6b1a86120c04b894d013500d607980430b21001601a8075094600143da87ad0f6201cc0ab801d007e048c56580bd1692017c0548a1314b627a46a180f11ad5017e1149135003a101447b805f0602208c3ae919f15aa0534250847100ca0c3c184897b03920d543558f1a815301cc0028acb02ae35ac00e8005006a01cc3d887ad00ea128c5658123007e02f40659135169200cc0ab810901d22854054812a81d3048c251856f2b0e17fc6a1814313d62ccc04c84931ed60ec436880e90fda0df41bc95388287048c0998d430bfe561c2418c51014e1e7c0a1827c8197076c06541438b82007c09086d100ca1fb44bd8e9d233d048605a864b1eba2142084ca1914ce27bc6a180f183e2010a05ec01d007e08a40ab856f0cde1d5c78988f71bfe082468983ad07923ae436884e50a761afc28f869301e206dc2ff8d6b0b9a178c13782ed27cd00d600287ad02460074565807302ae44d46a18027012e35ac03a84a30f6a1ec4019856f0fae00d442480cf05ae1b5405e816e819f055c202830f030e39ac1bb83ad108a042205ec5ff0f9e29942498246806b048c0ab8d6b0906350c04b83571546026c16b81570066048c424866f1ad6120c6a180270bfe128c2b780bd017617040a189ed014e05b49db89bb142e35ac06785ff0266561c0908035089e178c7be416d803e1a7c4b9964a817b048c0ab84150f9e509a04dc1d7150501d6002809b04522a1403991350f6a1eb43d8801d02ae00fc56580bd1ad6120c03a82a302da282c1ca8a1482db055c6a18027012e35ac2ff856f02b6289c04c8675036e25546d389e0817b055c6b5848326ae01d6031875700e9026e04d8005150a01cc89a801d02ae00fc5658b49267635ac2ff935702b6021204dc005150a01cc89a8157003a00fc565809b1242284c51280bd14bd026e00e803f00e644d40028acb0cde2a143da87ad0066055c2b7809b109617fc6a18d6b012e) (ReplayFast.packedGroup 6 0xf60138a1d13e60c740008a3f0b5e298c77d8a71125600243b782c1056e0ea4585805b1382024c01e85f102d2439418f83d3127100f6ae1803d014b0c7417784f9014e0892049c0bb0b4a0d4c1e2405b945e1a6c0ee805b01e2269202dc16b01422caa01bc16b15f2471a013d3ed27325264013800100121dbc72987c914ca1cf449285af23fa1f5c5238d910b323bec01b89d5017e22e4b2c80a500b500de00080090ede526401380371ca616bc0ec87c914ca1cf46c88a471df6025c8fe82bb0f9a024c3fc8675079206dc0fa833d0609024e1608a6500121f5c3f980930622498491d40938b32249454a9659109e084201bce530f9216bc8fe892514ba4e8c83989ed14ca3bec3fc8a9507c61ceca1985df006d009e45393992932056c01385af293247f4004876f00021f5c5a587c9148e07646c8858f012e3bec241809313aa015c05f8a2911721a6c67f89bb03a2236c4b640938b5e52643e48efb0002364404b81d9057647f400487d7254601841d489bb07921004201833303720124602864d1452064c82f82f705bd009e33780090ede16bc3e48a47274641cc4f6858f004e1fe2030c2bb0752042202ac045006f0df4455814c805b31b40b64009904a0184799802d00c2209410980010fae002448b8a0d1432284c7c58a150b5e36ac01f89c71bde561c01887cd0ff213bc1328c7f11f6066444988a5052207043bf83e5106100c6ac38def0b5e18343078c7f0256016412e94cc801300b403086b3104a084c00087d722d600fc5a480a900aa00dc2d7809314b6274463f80310ff2581439e83db02ba153c37d8831114600246d740318b5e31fc306860f0fea44dc018828715a60cc459f40318df6042c41e803082bb17b42aa90da8217595c451943707121bfa049c00104260184016916b007e20940548055012600de01b8a3480ab2d2452f8a6700aa275a067c5df1172225c67f81c081970e6c32540559476240c524873d24720152054c21300c200b441280a90e561f345cb8a008153084c03088250f9a2e5c50240558b5e240c5248c1923fa3bec83a82f500a900b603088251e6600b2026c6fd0d921b1c0c093fb1fd100b60168061104a084c3e68b9713e900c68118574805b084c02687cd005a16bc0858061104a00c43de80931242290c9b389ff236e1fe415d8dab07920f644e88cc32406025c18781d1136e0574b0240938b5e018441282131b5600fc0548f6b169616bc04987f923fa0f6c1ec80ce81273dac5a585af0c1e1c0404987f5114655ca018c213006227a49b38efc806316bc0308825042636ac01f8031015318342a7960480633dac5a580310ff247f41ed83d9019500c6307847f0e020f5c018404d805a16bc0858061104a084c390804d007e02a449089d10fe21f344ff8179023a0a341c484be82f31ccc39884ad0fe6058c6c7895881531ccc39885af02f21b94371877112b20bf45a380a882f3482c0bc417d890632820bcc7f10fe61ccc39885af1df61934854837d176104865fe891081530df441e8638805b042c03088250426000451a802d006f246c0918a310c1246dc3fc9605009a0f647b5854f007e272c37d95870126130a018d12f0062228c13b402d800228d40858061104a084c39987310e42246c3208123146218243e689f9005a278c01b8a1f151201344e590af2b0e1934371877100ab0df431b40378e4200dc30487330e62246c02980a8805b1c8430487cd13f200dc399873112360f5c3e5831d1516010c17e84ad021e01541e0802d0241042e0008a5f00c21f5c08582130f9a281451d85af124e1acc412890314921fe402683c91ee6275c3de82bb1986480c04b830f1df602fc0e888b919fe26f2085c721000228ec2d7892700c219bc359882504261f5c4818a490f9a28140bc817d0da20d74085858f23fa00fc24188b9237a08f411c81b703a2079c4de417d8f7a1c8451d85af14be249c320866f1df6163c7dc91fd090646f434481b703a226f43588333094645f426188c915d212620bcc9ef071e4114013c52d004d04768fe84ab0bda401a030c219114e084c0308d6d1692048c0bf87c9148e2974532860923fa0b3a030c06103b1042e1d487e680c320948bf817f104a084c0c28ba50fd60de49cc8123007e229c109888f16aa19bc08e810b00c23834ab1817903121f2453683c102fa21ac03c80aa831318245aa81e116ee0f8c0538199046506160bf82130da237a41c288a727320476109803f111e048c0c4811d03ba061425181a3121a0c9c7194185919a482c0c241898426048c6208095114e074c8f08d6d1df6558cac387c9016a27b45458850830b048c2d98d6d1df6558c2d686090f1905fe0ad8212828302fc45c412d82822414134812c82f301fc818824905a105b63b284aa82bf17ac86e415b8002394a0acca0924823e8c0c789da829b10a49538426828714842919044827719043de869f03a20af44a7413195520c94021412b8df612b426183c118d1049e4d890af218104763e48a5d04fe2752085c27b1491042691a81f50302508a078c349003e4c1a074c86b095a0f4c05540e785c656c206fce211309033e25688a307821dea065c4ad078207e2062c0731f8d02de3e689f68153010c04ec3ad055101ce30c893680ab0f041b684c280872aa415240278a86388400ec15f0e7d)))) (q (q (ReplayFast.packedGroup 6 0x1dbc00087d700960f44a3983d901de24544fc80a3138a033c5008c7f0fe63bec05f80a881470f4401b80a314020f2437b87f30cea06dcad8806b05c601ec985815101a3520c00d407bab620b8c67c406b856a1bdcad8803905c60a74985807b0f5a01aa025c009001600dc37b86b30ede012c068803f0f9a16bc3eb89ff138a245407440d181a2012c004800b003a03c419983350f9a00dc37b89ab131e032417180ab0bfa03e43fc40f1806e1f5c3e682c10b5e27fc48a8a951df6542c39e87f923fa1cec427838681a30024005801d006e0004a5f80cf806e1d1401e950b02fa137a055c2e30dee00e414e807b26161eb40a7822a81471bdc3a286410f261b1c1798039ab6200e414e87b10261012e004800b006e0004a8b403d8dee1d14320865f0d8e039c81e40378dee04140458072803b000453d800b0d6600243b780010fae00744958a1d147e298c4f9831d006e29ac01e83e114122a5447e8055009601861bd8efb002249c445c864a80973bec025405582d20dfc213404b84c6011645c864c807b0c7449586b30fae0d5c94f89db18fe41d44298efb0bbd00de005800901a200dc02a93f0803b002c35980090ede00043eb804b00c200f41f0951701ea00fc09087cd13ba27fc4e28a01003a0bbc5728a951df631fc0f88045117201643fc864b108e15cc39d80a3106900f6000804b007e048400586b300121dbc3eb8357007a283450989c720ea3bec63f88b900b2192c1f49270807b0184000804b007e048400586b300121dbc3eb803d0fe61fd441083d907ae19a44f189e918fe41d401780a9819e19d201ec00b00121bdc030804b007e0484359876f0fae00f405580a913d2270c074cefb152a31fc45c864b140e329c93840a98016002437b86b30ede007457282ef03e202a4022c60d0c1e17d40228871115605340b5862b205215da055c9eb003a291201ec00b00121bdc08280610002012c01f81210ede28d44f18a3715ca2a540f8803d01531fe4042c721041100f601e84fd00e7467c35f40618002012c01f800900160154a8b83e10d661dbc3e689dd00b700744fd40558016002437b84b88097002c004929f042a0024005929f07c200043b780372a2e0b043eb87cd13ba27fc48a8a01063a50cc56d81bf1df62a5401e87f923fa1cec1be80f0807b18343078054806f002400586f70e8a190407390b6805f17b4328402d8f964ea2005c00100160a9c9d4400b83b200dc01680011472285c53889250012002c3838a47005e18245328ba5007e27548229203092a1234514873d014a021403089ba806f00b4004876f14e2000451c907313da4e8c523801d8c1201cc3fc90451f723884293801c805f1c1c01b9004805b07643e4802d005e012c5358a4d143a24ac004800b0e0e016c01f89db18fe166401e88f1145e02144e09313014a1bec101883d0ca2130a052cca7042102163508707074d00f62cc8c7f1256182c01e89c126260186101883a80b700243838ba4809700240058707200a076401bc63b0d2a1ef40eb83c70302327c589804b1bba0212017c02d001600243e48a1d006e00bc4ed8c7f14d627cc18e81f1125600f44e09433040633a41ea8737107500f638383aa805f00240058707005d00de50e89f30012002c3839005032600bc4ed8ca703c100be5d281d8805b0004a16402791ba1562005c02714e21f3c000802714c629c450e800900b600dc01f89db001629ac51f892b0b5e47f4016886b18da1d943b78a4d198623c42cc8a2f05ea18dc0b1816b06fa00bc16a89a50e7227044f980ab003e19d4353834322ea256a005c027006e276c01f8001143a016c0048a3f0b5e298c77d91fd1256293405f904519861dbc01789c10f0627cc144859f149a029c49580bf098612ac51f82710016123c186864f0df603a41639151240100de02d8001004e28fc5388a1d0012024c0ec87d1007a29345318a6b0b5e3bec16091fd12561f5c2cc8037134a04244e095c3262612ac4278211095900de53585990b5e298c77d91fd1256167c0968036807b00040138a3f0b5e298c538805b01263bec0ec82c1143a47f44958009149a330c822806113e64d0c05382890b3e042401e89c1091e376c24280a505d64a72049c001147e16bc5318a1d00120c4420c8335063a26944f980c9149a0d942c784570446120c353801f2c41016e0008027147e16bc5318a71143a24ac004876f00b629ac63681d90fa202a401f888f18fe1d94261802f1082024c52685af18fe00b443a876518da16ec305810b01fe1ce451e960f0b1a44cc3d440a9943a002400080a908320cd408489a4815328fc53185af16161f445358c6d12561dbc05489a502122704ae19313149a042e30585990dba1bec1be88df107a0c7a054c2c1147e298c5358c6d0b5e24ac3eb816b00fa02a442784c3149a085c41691c682130d2493040f1909e177c97240a98dbe4aea02dc02714c629c40008a3f143a24ac004876f03b2016c3c184191382570c017806113b500be2d78efb18fe3f5c0cc802f0b7601fc32782c911be210c05440618f7a28fc2d78a6300c22c2c2018401145e1d3c34d871e815315cc0fe40938b5e119c6df89290c5256b202dc027143a27cc18e8001147e16bc5318efb03b224ac52682890c0e00f43808c7f017e12ac26184ad05f61fdc214862b12e9) (ReplayFast.packedGroup 6 0x43eb801d14f6060c01f803302ae0484003803502be012c50989e914be296c2f08c9d0bd207140f88ad90aea17d437d887b0fa6044c41d8389059255b43ed84510b99012e01a815f1292012c0718c9d0aea281c11880538ba608fa025c0bf0083178402c4035941a278c51a8a371476015404f803503e205a42f38133225e0e2c31c842b038a0f543ba87770df219cc32588cb073500d60f88055006a07140708605009612b441880db0c721e041568421084609e4165403580aa027c0f8896b0b9612ac463803500a6010462780b90eea1ddc065867280a7130c4188a6f0efe18dc2108423045900d601a8d6a800f00fc090803302ae014c0af87d30bc22b642ba800714261104277400782ae00cc3378183000e297c521805d8bc207142ba85ff1ad635848f3802f04b1001e2f08575193a252423080bf000d014e01f8121141a278c51a8a31030628ec32087570f72055c2ff8d6b0906018c34481b7024e2b6c34f83d3143e1224029401d8012000402e801d02ad017602e800b001200cc0ab800f16ca057c3e785e1142e27b452e8a6515b215d402a894908c2239202ec00902ae000400e866f001600fc004803302ae0004718805b8f9e17844928a1714ba291c6df85771ba22b642ff808108d21184220904505920e245c585bb0286441202ac19b07120782025c601061500763e782a08017002c008c00114f5002e00481570002002c00e87bb056a00441918bc8808b285452285e9005900e61d78a0f0b2218cc09a802c806f17a48a3802d8bc215d42bb85ff1ad631ec5c58a7f23ce129416940278bc227d44fd8a050bd217fc6b58c7b1716358453f8106803b00240ab80270002002c00886fd003a060c323802d2482178464e857508ae139c7f484e503622a3435794f1094635ac63d8b8b0bfe2b0c227813500ce14d42e6811508da1f4c07d887d118900b600585f90021009e00080090016004437e801d146e28344f1891b02ae28c46b58b33092621642fc89f8803b18f43dc8757128a1b240c38d5327f6095a008c00f001607640048157029601bc64e400f800228e41a78008801700440048157003a002c00787bb0fa615dc4fd85ff14fe0dbc4c7401d8012055c2f08011800200240ab800b001e1442005c00902ae004404d80110012002c16081570002009c00e80d70012055c10e800902ae060c2f48b65005a01d43e989fb0bfe31ec0538361036900b62ba84610aee36fc03a81c50486446c6b58c7b0266029c06e4027802200240ab80010bc2007628881568023002400581830582055c000801114be28d44f485e10aea284c64e80cd1486128c2ff911b0266479c01781c28023004401380090016060c0ab8a19193a00b40e289df01aa0ebc507801d017618cc5458a15022a03cc18c402780220024005818302ae00b4160894916ca15d42bb846100de450c0c9801d004e27bc23f89e513d647f47e68c6b11c9009e2ba84610aee2d944a48dbf0c9a00dc0138a49038a1b9403b85290ce5009e2ff911b1ad62e2c0998b3b1f9a0674041867510ce1dc401340379b7e299c52281c50dca17fc6b589350239007600482b702ae000400e402d802200242f081568023000400889e2803b0c8c56f401180162e9436883a92bc600040048157146217fc65e8995010e450c0c983fa801f0ad400480010752101400781f4801700240ab82d70012055c00081d90f9e28e464e806f0722450a004c01d000200b401c8011003a002400586f700021f5c01b8a3f0bc215d422b80450c7a19947f486a10d4606049f884ed009a1c743c3805d04a5011651f89db0bc215d464e815f143a24ac359876f14c6252411881410c9900f614d8a4c807300e400e4011807a002c008863d003a00240008037143a28fc4f993a913b617842ba84571fd240440c986a103c201341bc8054807b00240058011177a2a3400e86f70d661dbc0008037143a28fc4f993a9138217842ba85e908ae3fa40b09011032629ac35081bd145e07a40f384a9095e0a0c33d806b0c61004600e8009001600043eb801100731f4c01c4011812a1acc3b787cb1256287451f8a632752276c64e85e1010201e4008857508820e242348044807300744b28009253e002a01bc7cb003b002c004801d007a00e481e803680731bdc1d5403780020024005801d007200dc01e803f02461bdc50489f513f22714a8589fb019e0294500873d009501563c38b3c809727e463f8a01122a27ec130802f0b321a8437d8fa30986064c6d740398012002c00e8039007a012c02a87cd14390156004800b003a00e401e804b207a1a8c3e6815913e5012e01f83e100161acc004876f000228244ee80ef00b627e201ec63d0dee36ac92080e71d4900e6004800b0dee022c0058009020a01ca00ec00b001200dc0c68009001600dc359876f00021f5c025892b147e298c9d48a09003a00fc4ed80bf1ef2018200ec04b0002002c004801d006e282401e809300aa0f2437b95b100720b8c03d8721261606cc0a881b701a101ee37b807a80d714bc0bb40398dee00e40358721036e06ca049c04b0012002c00e8419066a024c4d285fd0156032202aca63006e282402a8a9514c624ac37b86b30ede1f5cad884fd05c622e432584572b52088a035c6f72b6201ac01c82e307da4c2a025c0090016007401b82e90d66)) (q (ReplayFast.packedGroup 6 0x245024003800a00040018509056a00bc0c08019298d00be0028001000614240c983b324b5006600083ef21ed000e01793990f9a00bc001888f065a012a001c02f0002001401a81d9005e006400280010f962d2400187c914ca36446f78097036e4b9a01ace77279100be01794c700120012017c7cd005e001400c800900020d0420d87d7122a271401a832d27c613ba01ac9f901de2454174803514021cac6f788fb116a542c4fd87f9098a09941f3403593f202ec09d803193f6031c4fb402f800a00240f24019800a00643e689ff00124e6200cc019005e003481e804a805f00640028001005e51540ec8001067e0e8c1f788bb1c1e110c1408c770ef500be73b81d880330064000841b0fae2d2401f87cd29c2263c4e289f919c2561c1f4401980324e643e5802703c900660f28005000222ec7078009005e0064006402f800a000445d80091c1e00641ab804a803300041f783a3067e39dc22194550502217c9a84009828e0002002c005298a002400294c680130004004802f068e00641d9800503ca4ddc3e689f913ee2c9c41b8c56805f00140ec800503c6001404a8b470002106c3eb802f207a0102017c005012a002405d8b47005e1acc000841b0fae1f344e280ef13f2015c2778efb18fe27dc0cd801f00b20fa4938864b0da200d434f8031018a0f8c09c402f83ca0016002803f1ad900160179399005e0024000800500a600648419561032632c45148b271471014e1ab809500972d1c000841b0fae1f244478ebb09dd001601780090002012c00c90832ac2064c00281fa809700bc004809506ae00045a387cb000607ec20d87d7111e13bc0cd805907d249c4139864a800700041a583a301760b6c00187ed0f920f2406c8de9023228a42e08547057e559a017c7cb013a2aa49a84009801200ba020c9c5158e13ba004c03f1d6e00fc00487c91472267ca4e8a468013002415b803f0002000c1e48aa516c6060487a808d008217f4301902105320522020c7c9133e16f4a134009801200fc00083a3111e4e643f687c90da209fa00ecc0707d23382004c00900824f2c020801d268200041ab81fb293235b4022c121012a000420d87d70f9227b44cf89d507c6301c67585b104760fa4181403193fe28144e28a010e5600c2020c03f003a0254090800108361f5c3e689ff138a27e44c794e109de338411d83e8807f1f2c013403780020ecc15b8bb7073a0a5201ac0011e0a0a5c3f640338f96009c017c1cb03ed009e00083a30552578a00ec12303ca00443e4800313da1fd4a13401180020e8c3e582db018204dcaf1400f85b616040a28584801b19f4126400b80020ecc65d40099bf60002003c00108361f5c03c895b059608ec1cc4001802200040038e25001100060058009006600fc00381570002003450680e30aea115c00789df0f9e285c7f4819305920de401380d6801f00040058009006600fc0ab800d141a038c50c81c515b2007450a8039001e035a016c7db0069003e0ab8357122e283c8c28493127a129c057400d80160024019803f000e055c00685e10aea115c00781f31fd1003e004800b0066055c0068c9d00f2001c323800f0f9e00b4523400f8012055c00e835e801b002c0008009006600fc0ab800d001e00bc16481930a22001c7f486fd001210146fb819700c900be004800b006600041bc837b13f2009e2028df6801b001c000800902ae002c019801d007e2d7451b87cf14721bf451d87d313f2009c16481931f46021433a800d28b61a9450f4027800e000400481570f9e1d0c51c401d800e002431d808f0cde0024003864702ae00740138a1900ba283a013c027005e00241748157003a19bc01b402f800e002400086fd0eae00bc4a2903927f5009e000800902ae007401380e30aea115c017816e807318141208632806b21b437d80ad20fd009e0048157001600cc01f801d000e1fbc2f0857508ae00bc36a815f0f9e009a017c0070c76002437e875719aa3fa2013c5e10aea17a45b2866f14da071406f84572046228c475877b15da28a200ec0090016000451d8a0d123600fc003863b0f72055c51885ff024a163c50f84830d2e1a243ab8e30800f000453d800b007e0024019815700021f5c0138b6502be001c0718a131df62b642ba8a070882014a003c009001600740138033000e055c2f08ad914b6290c016c5e10aea17fc60c91e7005e096a003c0270016007400380090066055c4a4815f16ca0ba42f08ad90aea118405f88e50089009e00080070012009c0c18a3902022d02013c0010012002c019803f000e00745068a3b146a055c48d8a372b0e027c5188a35146e246c3dd81570bfe31ec04c80970cea06dc6e28510803b001c174800902ae19bc00e8027142617a40168a42804f00740008009000e19bc005803f0066055c3eb80270306016a013c66f05d200cc0ab8041004e038c01c40278eae1acc019815702be25245b2866f05d21fbc01a9587095617cc43a88d10fa6178464e85e90aea07140898461044217f48ad80268083055c0208a1701c628641c0811b034620a2020c15716ca00d4ac38040806b19bc17481570bd200b4524401d8002001c51a8001001600fc5068009003a28ec40c81830e9a05ec2e8401d82ae007401a8063090635ac5184035836e0744093401d9c62055a003c00b0012) (q (ReplayFast.packedGroup 6 0x29d44958c9d0bc215d403c81c50072115c33286a5145e11646b0802c800f001404a800313e6276c4d28037147e003401f911b27e22b2c02f4005800629d453180072752003c0018a6313b624ac000841b0fae001401789c0800b000c53a8a63000e28fc9d48001000a002c4ed8009003628bc00f80290da200041a087e50fda191401d401b8d6624ac3eb8056801302ec495841b02be178452681712b0e15c2003c00314ea298c0038a710da6048c0144007801600140018001000e0b6c00493f109ae014c0884007800600040058a4d000a0c4c6b58c7b0906025c003814727e1001e00080070222054c05895e28017000c4ed89a5001628fc19785bd14ea298c49580428017000c4d285bd14ea298c005800f94e21b4c014400b8006276c4d2832f0b7a00145318a75000200249f8800b05b6003c01486d10fda46c42388b508017276c4d2832f0b7a24ac00081dd0a9629346b58c7b0906025c0038a6b20ea124c0d34007a592086c1dc83f90ea100160018a7514c6276c4f98095000a29c49dc86d3000e002c9d480288017298c5388457027e570422b90610da624ac000841b0b024a3c2e08a2f0aae1194005811f022d001e00189db14c600145388a750da6193404a93b9125626942de801b147e31fc63687650be611043e888b1000d006e00189db000a29c404a93b908ae04fc3e791b10b123fb417f801b0a7a2ab2002c00314c6276c04a892b0002106c3eb8027000a2702013c00314c600c402693a9147e00d405d86b314ea276c4f980951256000420d87d70696009c5048f7b00ae28bc00f8a4d0512024477d8a6b0d3e034c02a80590da21b941e08155152645c40248ddb00de05cc2568e23012e41fa02cc0b501be1dea02ac281195d013601a800314ea276c04a8001004e0b6c09193f103ba0d2c026805382a60e345a895e2809b0b6c4f9892b0002106c51781110aae05945a887ed2bc61b440878175011204bc005931b08ca08bc07240358006276c01a89c1012a066481e892b0002106c3eb84ee806b000c4ed80951256000420d87d7006a28fc9d4815f193a178403c857508821f4c277403580020d2c05d86b3000627cc04a8a7508363c3c0918a4d18f6025c01a81530b82007c076843f2bc500d65268a8b02e224ac51780f70aae168480189511e7e037ca1b8a928063000c0188035004e4fc2021c02900fe0abc86440358006276c53a8a63012a269401880271412310c0ee85bd13e624ac526967f01420f7c1ee82f1006a010c535802912ce0f02021c66f046500d6038907d06b201b2007c5c7001d00c600189a5000616f401486ed0da22f14000400b8aae322c3c08e2125122302001c003001600c401a8042809700041a3961f0e224d42021c00115624f2a01ac001006a00c63e580311ada009ca624031806201343e5800b000600040118043207a50bca8587c900a6547ca5f86fd0095014e39583410ff20f2433a81b7060a32fc4fd404b868205541fb82bd1581010e01887cb0006010401181d88083000437e87e505f218f45928b51076a0edc21882e30086553468e878b081a0b9a018c0311ada00c49e5800107460134020903d006202543e5800b0006106c3eb935116d21f240ba8103124a27544dd8a39054204bc03782cb059a06541f48576808300c49e587cb001600040018041003e1a941a58031012a0e8c8bf935116d205d4081812f00de1f244ea82cd0326083c10584351cd5010601893cb000201340fd83a306ae02549bb812103ba00c43e5800b0006106c3eb93510da22da43e4810f02ea040c4ea8a291e6204bc645878100de0b2c399823711820fa4231857a80631f2c01394c500061f2c0138095009a002c020903d285e27140188025964a00041bc8b51059211cc0124031804e02ec000841b0061010631e80010696012c11386a50081012e01386fd0fca18f49bb93c5016e00562ab804b002a080455984b6809b002c00187cb05b63f843e58003001a4f2c022c2db26a206a45b4400d80022c945a8847705c613b2005c00d0016000c3e5802329890036005800300020034019c1ab0a1100360058003001a1f2c9e580238002011445d400d80664d0400580030dfa18f43e580090046003481e942f138a263c03f804d164a00041bc8b5108e60f3a026c9ab138a01fc48a863d0d66191c3eb804d13ee1c8422d855719160f0c0b39437167d008e31e8001067e008c3528fa3035e0102011c6fd0fca18f4011804b964a00ee0008b51087a0fd4171818720160812008c001039a3fa2005c01100163c9a01bc743180d00460058d6d00225312005c0030066002c01d87cb03b200041d98c49006e0adc2198371008b040c5b4935080770004005803587662c94001400b80664d04005903d006a52643e48045147100d60058033207a000c3e58b25004e0de4a7040338006196c0018033006a030c44740358066171c3e582db035a1612019c00300021bf431e8033022211d473f86c91d521f2c16d825e8067000c000824f0d2e171c3e580270076199a005c00300660ae40054033824600cc02594990069012e01980030d6e4f2c9e780030d6e000434c8317163e2da43e581a8808303ac592403f8c7a1bf40008583062e044201ac00127961f3402281fa805f40f419680fc800b40f407e4003800635b400180050f9a) (ReplayFast.packedGroup 5 0x4700062df40004003800600041ad84ba8007000400280070066000c53a800b1382001c0008005076627cc0048a6b271e2c945384009800e0014004804b03b20fcc0004009800e18ec0068003001627044f9832100124ea453a8a3f125626940108a4d051217142cf80a100fa17f43038c310906003c51786972c961384027805112f614e410f91d4801f155c00b906f0516115c3c08af103d900360018009000e001400083b3147e3274037870e8017001c0008005076600aa004c0070cb60012003c003000a00041d987ed1faa1b44014400580060014003800927e2008c004800700064fc415d80190302276c00083a3000a002c51f93a90bc23d442ba89a508ae18fc14f866b02ea2da2005c009000e000c9f882bb00320604002801107fd00260038005000600240118a0900823d7a004c00313b600140048a2f0d4a1adc51f85e119c2269400f803c8013000c0008005000e0be405e8a6a800f001400189db14ea24ac00089f3012a001c538800b001200344e0903d27e20e8c9c78a6b001e28fc9d480150d2e004c03787ed00020e8c5b48175020604ba009c00108361f5c16682cb032606541f48013177d00560018005000e002c004800d27e229d453889c113e602544ed938f14d6003c51f8001074624ac51787ed0aae131c0ff800107461b445b48c8b0f02043c0ba81030e4e04bc03782cd03be20ec176813d05e1003e0598044801b002c001800714e227cc00289db14ea24ac000841b03ba0d2c0068a3f2752003c53582352a3a2afc0db8015145e1a9400f820b041a064c14091bf1ffa1dea00ac557227a154ca1b8c7f1181003e000800b06960014007801f12e1003e006930500090036000800b0696001c002800314ea1adc517855728021a6418b86d10f020a04103400b8006001c53889f3000a276c53a892b0002106c3eb89a50012002c4e0903d27e20d449c78a6b04ea28bc2ab906f098e115c006801d147d003600083a305b601a43f6858916d23fb4094810d06e5002e00189db134a16f400389f3000a191c53a892b03ba002c51f8c0700fe0c540c9823b001a08d41e1819f111a31fc2ef400d934a276c51f807f0d322efc22b830c80170774004800313b626940038a71012a27cc0028a751256000420d86b7145e155c0058a6b046a547457b913d286e154c36888c126a2310c504400b800a1adc16d800300020c5c5b485c7035209b2004c00307fe001e00280030dfa0a1400380bb000a18f437e800313b627cc04a8001007e0d2c51f93a90012009437e87e5000600fc9d4863d14ea28bc00a93c48013))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h52 h58 h59 h60 h61 h64 h81 h107 h110 h122 h125 h188
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3245,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z993,Z4084,Z993,Z993⟩,Z1571,(R u48 Z2384 48)⟩,⟨⟨Z440,Z3470,Z440,Z440⟩,Z1163,(R Z1745 u66 66),Z2629⟩,⟨⟨Z610,Z3870,Z610,Z610⟩,Z1366,(R u6 Z1912 6),Z2786⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4011,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1485,(R (R Z2164 u110 110) u122 122),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z3311 u112 112) u124 124),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1039,(R Z4103 u107 107),Z1039,Z1039⟩,Z1595,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z484,Z3524,Z484,Z484⟩,Z1198,(R (R (R Z1798 u67 67) u97 97) u107 107),Z2685⟩,⟨⟨(R Z656 u142 142),Z3925,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u60 Z1384 60),(R u7 Z1965 7),Z2806⟩,⟨⟨(R u81 Z872 81),Z4028,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1510,(R u48 Z2228 48),Z2907⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3352,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1079 u150 150),(R Z4123 u107 107),(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1633,(R u121 Z2525 121)⟩,⟨⟨Z532,Z3635,Z532,Z532⟩,Z1269,Z1833,Z2736⟩,⟨⟨(R u7 Z706 7),Z3967,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1407,(R u71 Z2002 71),Z2830⟩,⟨⟨(R Z919 u17 17),Z4047,(R Z919 u17 17),(R Z919 u17 17)⟩,Z1530,Z2264,(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3412,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1120 7),Z4151,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1701,Z2583⟩,⟨⟨Z569,Z3745,Z569,Z569⟩,(R Z1318 u122 122),Z1850,Z2764⟩,⟨⟨(R u48 Z746 48),Z3991,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1456,Z2049,Z2849⟩,⟨⟨Z954,Z4065,Z954,Z954⟩,Z1547,(R u48 Z2330 48),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3255,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1000,Z4089,Z1000,Z1000⟩,Z1576,(R u48 Z2388 48)⟩,⟨⟨Z460,Z3489,Z460,Z460⟩,Z1174,Z1751,Z2641⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3899,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1371,(R u6 Z1923 6),Z2791⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z4015,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1492,(R (R Z2168 u110 110) u122 122),Z2892⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3317,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u81 Z1048 81),Z4108,(R u81 Z1048 81),(R u81 Z1048 81)⟩,(R (R Z1612 u64 64) u160 160),(R u48 Z2437 48)⟩,⟨⟨Z493,Z3548,Z493,Z493⟩,Z1207,Z1803,(R Z2694 u124 124)⟩,⟨⟨(R u70 Z670 70),Z3935,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u60 Z1388 60),(R u7 Z1973 7),Z2810⟩,⟨⟨(R u81 Z878 81),Z4033,(R u81 Z878 81),(R u81 Z878 81)⟩,Z1514,Z2232,Z2911⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3372,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1093 70),(R Z4128 u107 107),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1637,Z2560⟩,⟨⟨(R Z552 u140 140),Z3644,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z1837,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3977,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,Z2011,Z2835⟩,⟨⟨(R u81 Z926 81),Z4051,(R u81 Z926 81),(R u81 Z926 81)⟩,Z1534,Z2276,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3420,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1130 7),Z4156,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1710,(R Z2591 u122 122)⟩,⟨⟨Z576,Z3816,Z576,Z576⟩,Z1322,(R Z1874 u5 5),Z2768⟩,⟨⟨(R u48 Z755 48),(R Z3995 u107 107),(R u48 Z755 48),(R u48 Z755 48)⟩,Z1462,(R Z2063 u112 112),Z2855⟩,⟨⟨(R (R Z975 u52 52) u148 148),Z4070,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1558,Z2334,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3259 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,Z4093,Z1004,Z1004⟩,Z1582,Z2393⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3498,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1184,Z1758,Z2645⟩,⟨⟨(R u6 Z635 6),Z3907,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1375,(R u70 Z1935 70),Z2796⟩,⟨⟨(R u81 Z840 81),Z4019,(R u81 Z840 81),(R u81 Z840 81)⟩,Z1497,(R (R (R Z2193 u41 41) u59 59) u171 171),Z2897⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3321,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1063 6),(R Z4113 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1617,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z506,Z3602,Z506,Z506⟩,Z1214,(R (R Z1820 u52 52) u164 164),(R Z2699 u124 124)⟩,⟨⟨Z686,Z3947,Z686,Z686⟩,Z1392,(R Z1979 u167 167),Z2814⟩,⟨⟨Z886,Z4037,Z886,Z886⟩,Z1519,(R u48 Z2236 48),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3378,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1100 70),Z4134,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1647 1),(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z557,Z3661,Z557,Z557⟩,(R (R Z1295 u58 58) u154 154),Z1841,Z2753⟩,⟨⟨(R u71 Z727 71),Z3983,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1425 u124 124),(R u48 Z2022 48),Z2839⟩,⟨⟨Z933,Z4056,Z933,Z933⟩,Z1538,Z2315,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨Z424,Z3427,Z424,Z424⟩,⟨(R u71 Z1146 71),Z4161,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1730,Z2613⟩,⟨⟨Z580,Z3823,Z580,Z580⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z1881,Z2777⟩,⟨⟨Z768,Z4001,Z768,Z768⟩,(R Z1477 u125 125),Z2130,Z2862⟩,⟨⟨Z982,Z4075,Z982,Z982⟩,Z1562,(R u48 Z2342 48),(R u61 Z3225 61)⟩⟩⟩,⟨⟨⟨⟨Z162,Z3292,Z162,Z162⟩,⟨Z1032,Z4098,Z1032,Z1032⟩,Z1586,Z2401⟩,⟨⟨Z477,Z3506,Z477,Z477⟩,Z1191,Z1769,Z2677⟩,⟨⟨(R u6 Z648 6),Z3915,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1380,(R u70 Z1947 70),Z2802⟩,⟨⟨Z860,Z4023,Z860,Z860⟩,Z1505,(R u48 Z2224 48),Z2902⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3326,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1073 6),Z4118,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1626,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u107 107),Z3611,(R (R (R Z526 u67 67) u73 73) u107 107),(R (R (R Z526 u67 67) u73 73) u107 107)⟩,(R u121 (R u81 Z1251 81) 121),Z1827,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R u7 Z695 7),Z3955,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1402,(R u71 Z1994 71),Z2819⟩,⟨⟨Z903,Z4042,Z903,Z903⟩,Z1525,(R u60 (R u48 Z2240 48) 60),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3385,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1110,Z4139,Z1110,Z1110⟩,Z1695,Z2573⟩,⟨⟨Z565,Z3689,Z565,Z565⟩,Z1307,Z1846,Z2757⟩,⟨⟨Z735,Z3987,Z735,Z735⟩,Z1431,Z2034,Z2844⟩,⟨⟨Z942,Z4061,Z942,Z942⟩,Z1543,(R (R Z2325 u110 110) u125 125),(R u61 Z3166 61)⟩⟩,⟨⟨⟨Z431,Z3445,Z431,Z431⟩,(R u71 Z1153 71),(R (R Z1741 u66 66) u97 97),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z592,Z3865,Z592,Z592⟩,Z1354,(R (R Z1901 u69 69) u97 97),Z2782⟩,⟨⟨(R Z789 u112 112),Z4005,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1481,(R (R (R Z2141 u41 41) u58 58) u170 170),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z987,Z4079,Z987,Z987⟩,Z1566,Z2348,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3246,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z996,Z4085,Z996,Z996⟩,Z1572,(R u48 Z2385 48)⟩,⟨⟨Z442,Z3471,Z442,Z442⟩,Z1168,Z1746,Z2630⟩,⟨⟨Z616,Z3871,Z616,Z616⟩,Z1368,(R u6 Z1918 6),Z2787⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z4012,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1486,(R Z2165 u110 110),Z2886⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z3313 u112 112) u124 124),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u81 Z1041 81),Z4104,(R u81 Z1041 81),(R u81 Z1041 81)⟩,Z1601,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z486,Z3545,Z486,Z486⟩,Z1200,Z1799,Z2686⟩,⟨⟨(R u70 Z661 70),Z3927,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u60 Z1385 60),(R u7 Z1967 7),Z2807⟩,⟨⟨(R u81 Z873 81),Z4030,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1511,(R u60 (R u48 Z2229 48) 60),Z2908⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3353,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1086 70),(R Z4125 u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1634,(R u121 (R u81 Z2529 81) 121)⟩,⟨⟨Z538,Z3639,Z538,Z538⟩,Z1280,Z1834,Z2738⟩,⟨⟨(R Z709 u143 143),Z3969,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1409,(R u71 Z2003 71),Z2832⟩,⟨⟨(R Z921 u17 17),Z4048,(R Z921 u17 17),(R Z921 u17 17)⟩,Z1531,(R (R (R Z2270 u107 107) u112 112) u124 124),(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3413,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1122 7),Z4152,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1704,Z2586⟩,⟨⟨Z573,Z3746,Z573,Z573⟩,(R Z1319 u122 122),Z1851,Z2765⟩,⟨⟨(R u48 Z749 48),Z3992,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1457,(R Z2059 u112 112),Z2850⟩,⟨⟨Z957,Z4066,Z957,Z957⟩,Z1552,(R u48 Z2331 48),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3256,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1001,Z4090,Z1001,Z1001⟩,Z1578,(R u48 Z2389 48)⟩,⟨⟨Z463,Z3491,Z463,Z463⟩,Z1176,Z1752,Z2642⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3900,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1372,(R u6 Z1924 6),Z2792⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z4016,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1493,(R (R Z2169 u110 110) u122 122),Z2894⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3318,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1054 u69 69),Z4109,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1613 u64 64) u160 160),(R u48 Z2439 48)⟩,⟨⟨Z495,Z3550,Z495,Z495⟩,Z1210,Z1804,(R Z2695 u124 124)⟩,⟨⟨(R u70 Z673 70),Z3937,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,(R u7 Z1976 7),Z2811⟩,⟨⟨(R u81 Z880 81),Z4034,(R u81 Z880 81),(R u81 Z880 81)⟩,Z1516,(R u60 Z2233 60),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3373,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1095 70),(R Z4130 u107 107),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1638,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z553 u140 140),Z3645,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z1838,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3980,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,(R u48 Z2013 48),Z2836⟩,⟨⟨(R u81 Z928 81),Z4052,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1535,(R u61 Z2279 61),(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3422,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z4157,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1715,(R Z2592 u122 122)⟩,⟨⟨Z577,Z3817,Z577,Z577⟩,Z1339,(R Z1875 u5 5),Z2770⟩,⟨⟨(R u48 Z758 48),(R Z3996 u107 107),(R u48 Z758 48),(R u48 Z758 48)⟩,Z1466,(R u121 Z2096 121),Z2856⟩,⟨⟨(R (R Z976 u52 52) u148 148),Z4071,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1559,Z2336,(R (R Z3208 u110 110) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3260 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1013,Z4095,Z1013,Z1013⟩,Z1583,Z2394⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3500,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,Z1186,Z1760,Z2646⟩,⟨⟨(R u6 Z638 6),Z3909,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1376,(R u70 Z1938 70),Z2797⟩,⟨⟨Z845,Z4020,Z845,Z845⟩,Z1499,(R (R (R Z2194 u41 41) u59 59) u171 171),Z2898⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3322,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1065 6),Z4114,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1620,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),Z3603,(R (R (R Z522 u67 67) u73 73) u107 107),(R (R (R Z522 u67 67) u73 73) u107 107)⟩,Z1215,(R (R Z1823 u52 52) u164 164),Z2700⟩,⟨⟨(R u7 Z688 7),Z3949,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u60 Z1393 60),(R u71 Z1988 71),Z2815⟩,⟨⟨Z889,(R Z4038 u107 107),Z889,Z889⟩,Z1520,(R u60 Z2237 60),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3380,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u70 Z1102 70),Z4135,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1653 1),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z560,Z3663,Z560,Z560⟩,Z1298,Z1842,Z2754⟩,⟨⟨(R u71 Z729 71),Z3984,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1426 u124 124),Z2023,Z2840⟩,⟨⟨(R u81 Z935 81),Z4057,(R u81 Z935 81),(R u81 Z935 81)⟩,Z1539,Z2317,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨Z425,Z3430,Z425,Z425⟩,⟨(R u71 Z1148 71),Z4163,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1731,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z581,Z3824,Z581,Z581⟩,(R (R Z1347 u59 59) u155 155),Z1886,Z2778⟩,⟨⟨Z771,Z4002,Z771,Z771⟩,(R Z1478 u125 125),Z2135,Z2863⟩,⟨⟨Z984,Z4076,Z984,Z984⟩,Z1563,(R u48 Z2343 48),(R u61 Z3226 61)⟩⟩⟩,⟨⟨⟨⟨Z163,Z3294,Z163,Z163⟩,⟨Z1034,Z4100,Z1034,Z1034⟩,Z1587,Z2422⟩,⟨⟨Z478,Z3517,Z478,Z478⟩,Z1193,Z1778,Z2679⟩,⟨⟨(R u6 Z650 6),Z3917,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1381,(R u70 Z1950 70),Z2803⟩,⟨⟨Z863,Z4025,Z863,Z863⟩,Z1506,Z2225,Z2903⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3327,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1074 6),Z4119,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1627,(R u121 Z2516 121)⟩,⟨⟨Z527,Z3613,Z527,Z527⟩,(R u121 Z1255 121),Z1828,Z2729⟩,⟨⟨(R u7 Z697 7),Z3957,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1403,(R u71 Z1997 71),Z2823⟩,⟨⟨Z905,Z4043,Z905,Z905⟩,Z1526,(R u48 Z2241 48),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3386,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1113 7),Z4147,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1696,Z2577⟩,⟨⟨Z566,Z3690,Z566,Z566⟩,Z1309,Z1847,Z2758⟩,⟨⟨Z739,Z3988,Z739,Z739⟩,(R u61 Z1432 61),Z2038,Z2845⟩,⟨⟨(R Z949 u67 67),Z4062,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1544,(R (R Z2326 u110 110) u125 125),(R u61 Z3167 61)⟩⟩,⟨⟨⟨Z433,Z3446,Z433,Z433⟩,(R u71 Z1155 71),(R (R Z1742 u66 66) u97 97),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),Z3866,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1357,(R (R Z1904 u69 69) u97 97),Z2783⟩,⟨⟨(R Z790 u112 112),Z4006,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1482,(R (R Z2143 u58 58) u170 170),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z989,(R Z4080 u107 107),Z989,Z989⟩,Z1567,Z2354,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3247,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z998,Z4086,Z998,Z998⟩,Z1573,(R u48 Z2386 48)⟩,⟨⟨Z443,Z3472,Z443,Z443⟩,Z1170,Z1748,Z2637⟩,⟨⟨Z622,Z3872,Z622,Z622⟩,Z1369,(R u6 Z1920 6),Z2788⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z4013,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,Z1487,(R (R Z2166 u110 110) u122 122),Z2888⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z3315 u112 112) u124 124),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u81 Z1043 81),Z4106,(R u81 Z1043 81),(R u81 Z1043 81)⟩,(R (R Z1609 u64 64) u160 160),(R Z2432 u112 112)⟩,⟨⟨Z487,Z3546,Z487,Z487⟩,Z1202,Z1800,Z2689⟩,⟨⟨(R u70 Z664 70),Z3929,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,(R u7 Z1968 7),Z2808⟩,⟨⟨(R u81 Z875 81),Z4031,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1512,(R u48 Z2230 48),Z2909⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3357,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1089 70),(R Z4126 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1635,(R u121 (R u81 Z2532 81) 121)⟩,⟨⟨(R Z550 u140 140),Z3641,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1283,Z1835,Z2742⟩,⟨⟨(R u71 Z714 71),Z3971,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R u71 Z2004 71),Z2833⟩,⟨⟨(R Z924 u17 17),Z4049,(R Z924 u17 17),(R Z924 u17 17)⟩,Z1532,(R (R (R Z2272 u107 107) u112 112) u124 124),(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3415,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1127 7),Z4153,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1705,(R Z2588 u122 122)⟩,⟨⟨Z574,Z3749,Z574,Z574⟩,(R Z1320 u122 122),Z1852,Z2766⟩,⟨⟨Z751,Z3993,Z751,Z751⟩,Z1459,(R Z2061 u112 112),Z2853⟩,⟨⟨Z963,(R Z4067 u107 107),Z963,Z963⟩,Z1553,(R u48 Z2332 48),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3257,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z4091,Z1002,Z1002⟩,Z1579,(R u48 Z2390 48)⟩,⟨⟨Z466,Z3495,Z466,Z466⟩,Z1178,Z1754,Z2643⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3903,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1373,(R u6 Z1925 6),Z2793⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z4017,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1494,Z2188,Z2895⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3319,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1057,Z4111,Z1057,Z1057⟩,Z1614,(R u48 Z2444 48)⟩,⟨⟨Z496,Z3551,Z496,Z496⟩,Z1212,Z1806,(R Z2697 u124 124)⟩,⟨⟨(R u70 Z676 70),Z3940,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1390 60),(R u7 Z1977 7),Z2812⟩,⟨⟨Z882,Z4035,Z882,Z882⟩,Z1517,(R u48 Z2234 48),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3375,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1097 70),(R Z4131 u107 107),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1639,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z555,Z3649,Z555,Z555⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z1839,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3981,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1423 u124 124),(R u48 Z2016 48),Z2837⟩,⟨⟨Z929,(R Z4053 u107 107),Z929,Z929⟩,Z1536,(R (R Z2298 u41 41) u173 173),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3424,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u71 Z1142 71),Z4158,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1716,(R Z2593 u122 122)⟩,⟨⟨Z578,Z3818,Z578,Z578⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R Z1876 u5 5),Z2771⟩,⟨⟨Z760,Z3997,Z760,Z760⟩,Z1468,(R (R (R Z2112 u73 73) u97 97) u107 107),Z2857⟩,⟨⟨(R (R Z977 u52 52) u148 148),Z4072,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1560,(R u48 Z2340 48),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3261 u125 125),Z141,Z141⟩,⟨(R (R Z1025 u5 5) u17 17),Z4096,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z1584,Z2395⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3501,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1187,Z1763,Z2674⟩,⟨⟨(R u6 Z644 6),Z3911,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1378,(R u70 Z1941 70),Z2800⟩,⟨⟨Z856,Z4021,Z856,Z856⟩,Z1500,(R (R Z2195 u59 59) u171 171),Z2899⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3323,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1069 6),Z4116,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1622,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u107 107),Z3608,(R (R (R Z524 u67 67) u73 73) u107 107),(R (R (R Z524 u67 67) u73 73) u107 107)⟩,(R u121 Z1246 121),(R (R Z1824 u52 52) u164 164),(R u61 Z2702 61)⟩,⟨⟨(R u7 Z691 7),Z3951,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u60 Z1394 60),(R u71 Z1991 71),Z2817⟩,⟨⟨(R Z897 u66 66),Z4039,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1522,Z2238,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z315,Z3382,Z315,Z315⟩,⟨(R u70 Z1103 70),Z4136,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2568⟩,⟨⟨Z561,Z3668,Z561,Z561⟩,Z1301,Z1844,Z2755⟩,⟨⟨(R u71 Z730 71),Z3985,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1427 u124 124),(R u48 Z2025 48),Z2841⟩,⟨⟨(R u81 Z937 81),Z4058,(R u81 Z937 81),(R u81 Z937 81)⟩,Z1540,Z2320,(R u61 Z3129 61)⟩⟩,⟨⟨⟨Z427,Z3441,Z427,Z427⟩,⟨(R u71 Z1150 71),Z4164,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1733,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z583,Z3825,Z583,Z583⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),Z1892,Z2780⟩,⟨⟨Z777,Z4003,Z777,Z777⟩,(R Z1479 u125 125),(R (R (R Z2138 u41 41) u58 58) u170 170),Z2869⟩,⟨⟨Z985,Z4077,Z985,Z985⟩,Z1564,(R u48 Z2345 48),(R u61 Z3227 61)⟩⟩⟩,⟨⟨⟨⟨Z164,Z3299,Z164,Z164⟩,⟨(R u81 Z1035 81),Z4101,(R u81 Z1035 81),(R u81 Z1035 81)⟩,Z1589,Z2424⟩,⟨⟨Z480,Z3519,Z480,Z480⟩,Z1194,(R (R (R Z1794 u67 67) u97 97) u107 107),Z2680⟩,⟨⟨(R u6 Z651 6),(R Z3919 u107 107),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u60 Z1382 60),(R Z1952 u110 110),Z2804⟩,⟨⟨(R Z866 u17 17),Z4026,(R Z866 u17 17),(R Z866 u17 17)⟩,Z1508,(R u60 Z2226 60),Z2904⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3328,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u6 Z1076 6),Z4121,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1628,(R u121 Z2519 121)⟩,⟨⟨Z528,Z3632,Z528,Z528⟩,(R u121 (R u81 Z1257 81) 121),Z1831,Z2730⟩,⟨⟨(R u7 Z703 7),(R Z3959 u107 107),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1404,(R u71 Z1999 71),Z2824⟩,⟨⟨Z907,Z4044,Z907,Z907⟩,Z1528,(R u60 (R u48 Z2242 48) 60),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3388,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1116 7),Z4148,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1698,Z2579⟩,⟨⟨Z567,Z3692,Z567,Z567⟩,Z1312,Z1848,Z2759⟩,⟨⟨(R u48 Z743 48),Z3989,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u61 Z1444 61),Z2040,Z2846⟩,⟨⟨Z951,Z4063,Z951,Z951⟩,Z1545,(R (R Z2327 u110 110) u125 125),(R u61 Z3168 61)⟩⟩,⟨⟨⟨Z434,Z3449,Z434,Z434⟩,(R u71 Z1156 71),(R (R Z1743 u66 66) u97 97),Z2625⟩,⟨⟨(R Z602 u5 5),Z3867,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1359,Z1905,Z2784⟩,⟨⟨(R Z791 u112 112),Z4007,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1483,Z2147,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z990,Z4081,Z990,Z990⟩,Z1569,Z2382,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3254,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z999,Z4088,Z999,Z999⟩,Z1575,(R u48 Z2387 48)⟩,⟨⟨Z459,Z3488,Z459,Z459⟩,Z1172,Z1749,Z2640⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3895,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1370,(R u6 Z1921 6),Z2790⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z4014,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1488,(R Z2167 u122 122),Z2890⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3316 u112 112) u124 124),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1045,Z4107,Z1045,Z1045⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z490,Z3547,Z490,Z490⟩,Z1204,Z1801,Z2692⟩,⟨⟨(R u70 Z667 70),Z3931,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,(R u7 Z1971 7),Z2809⟩,⟨⟨(R u81 Z876 81),Z4032,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1513,(R u60 Z2231 60),Z2910⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3359,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1091 70),(R Z4127 u107 107),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1636,Z2541⟩,⟨⟨(R Z551 u140 140),Z3642,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1286,Z1836,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3975,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,Z2005,Z2834⟩,⟨⟨(R u81 Z925 81),Z4050,(R u81 Z925 81),(R u81 Z925 81)⟩,Z1533,(R (R (R Z2274 u107 107) u112 112) u124 124),(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3417,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1129 7),Z4154,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1707,(R Z2589 u122 122)⟩,⟨⟨Z575,Z3756,Z575,Z575⟩,(R Z1321 u122 122),Z1858,Z2767⟩,⟨⟨(R u48 Z752 48),Z3994,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1460,(R Z2062 u112 112),Z2854⟩,⟨⟨(R (R Z973 u52 52) u148 148),Z4068,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1555,(R u48 Z2333 48),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3258 u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,(R Z4092 u107 107),Z1003,Z1003⟩,Z1581,(R u48 Z2392 48)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3496,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1181,Z1757,Z2644⟩,⟨⟨Z633,Z3905,Z633,Z633⟩,Z1374,(R Z1926 u166 166),Z2794⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z4018,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,Z1496,(R (R (R Z2191 u41 41) u59 59) u171 171),Z2896⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3320,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1060 6),Z4112,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1615,(R u48 Z2450 48)⟩,⟨⟨Z500,Z3599,Z500,Z500⟩,Z1213,Z1812,(R Z2698 u124 124)⟩,⟨⟨(R Z682 u110 110),Z3945,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u60 Z1391 60),(R u7 Z1978 7),Z2813⟩,⟨⟨Z884,Z4036,Z884,Z884⟩,Z1518,(R u60 (R u48 Z2235 48) 60),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3376,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1099 70),Z4133,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1644 1),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z556,Z3651,Z556,Z556⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),Z1840,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3982,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1424 u124 124),(R u48 Z2019 48),Z2838⟩,⟨⟨Z931,Z4054,Z931,Z931⟩,Z1537,Z2313,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨Z421,Z3425,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4160,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1718,Z2594⟩,⟨⟨Z579,Z3820,Z579,Z579⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z1880,Z2776⟩,⟨⟨Z766,Z3998,Z766,Z766⟩,(R Z1476 u125 125),Z2117,Z2859⟩,⟨⟨Z981,Z4073,Z981,Z981⟩,Z1561,(R u48 Z2341 48),Z3211⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z3263 u125 125),Z161,Z161⟩,⟨(R (R Z1027 u5 5) u17 17),Z4097,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z1585,Z2399⟩,⟨⟨Z474,Z3505,Z474,Z474⟩,Z1190,Z1768,Z2676⟩,⟨⟨(R u6 Z647 6),Z3913,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u60 Z1379 60),(R u70 Z1944 70),Z2801⟩,⟨⟨Z858,(R Z4022 u107 107),Z858,Z858⟩,Z1502,Z2223,Z2900⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3324,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1071 6),Z4117,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1623,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3610,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u121 Z1249 121),(R (R Z1825 u52 52) u164 164),(R u61 Z2714 61)⟩,⟨⟨(R u7 Z694 7),Z3953,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u60 Z1395 60),(R u71 Z1993 71),Z2818⟩,⟨⟨Z898,Z4041,Z898,Z898⟩,Z1523,(R u60 Z2239 60),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3384,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1105,Z4138,Z1105,Z1105⟩,Z1693,Z2570⟩,⟨⟨Z563,Z3670,Z563,Z563⟩,Z1306,Z1845,Z2756⟩,⟨⟨(R u71 Z732 71),Z3986,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,(R u48 Z2028 48),Z2843⟩,⟨⟨(R u81 Z939 81),Z4059,(R u81 Z939 81),(R u81 Z939 81)⟩,Z1541,(R (R Z2323 u110 110) u125 125),Z3158⟩⟩,⟨⟨⟨Z428,Z3443,Z428,Z428⟩,⟨(R u71 Z1152 71),Z4167,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,(R (R (R Z2617 u49 49) u52 52) u179 179)⟩,⟨⟨Z586,Z3854,Z586,Z586⟩,Z1353,(R (R Z1900 u69 69) u97 97),Z2781⟩,⟨⟨(R Z787 u112 112),Z4004,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1480 u125 125),(R (R (R Z2140 u41 41) u58 58) u170 170),Z2875⟩,⟨⟨Z986,Z4078,Z986,Z986⟩,Z1565,Z2346,Z3231⟩⟩⟩,⟨⟨⟨⟨Z187,Z3305,Z187,Z187⟩,⟨(R u81 Z1037 81),Z4102,(R u81 Z1037 81),(R u81 Z1037 81)⟩,Z1590,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z481,Z3521,Z481,Z481⟩,Z1196,(R (R (R Z1796 u67 67) u97 97) u107 107),Z2683⟩,⟨⟨(R u6 Z653 6),Z3921,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1383,Z1958,Z2805⟩,⟨⟨(R Z868 u17 17),Z4027,(R Z868 u17 17),(R Z868 u17 17)⟩,Z1509,Z2227,Z2906⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3351,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1077 6),Z4122,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1629,(R u121 (R u81 Z2523 81) 121)⟩,⟨⟨Z529,Z3633,Z529,Z529⟩,(R u121 (R u81 Z1260 81) 121),Z1832,Z2732⟩,⟨⟨(R u7 Z704 7),Z3965,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1406,(R u71 Z2000 71),Z2829⟩,⟨⟨Z916,Z4046,Z916,Z916⟩,Z1529,(R u60 Z2243 60),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3390,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1118 7),Z4149,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1699,Z2580⟩,⟨⟨Z568,Z3696,Z568,Z568⟩,(R Z1317 u122 122),Z1849,Z2760⟩,⟨⟨Z745,Z3990,Z745,Z745⟩,(R (R Z1449 u25 25) u157 157),Z2043,Z2847⟩,⟨⟨Z952,Z4064,Z952,Z952⟩,Z1546,(R Z2328 u125 125),Z3178⟩⟩,⟨⟨⟨Z437,Z3469,Z437,Z437⟩,Z1158,(R (R Z1744 u66 66) u97 97),Z2627⟩,⟨⟨(R Z604 u5 5),Z3868,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1365,(R u6 Z1909 6),Z2785⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4008,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1484,Z2158,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z992,Z4083,Z992,Z992⟩,Z1570,(R u48 Z2383 48),Z3244⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
