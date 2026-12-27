import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3162439) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118009301034123400) (lf 16108044400) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5302198343) (lf 7584161865)) (node (node (lf 1695903) (lf 3506557) (lf 1695903) (lf 1695903)) (lf 7084346957107568115856) (lf 15906513101) (lf 132507192058031)) (node (node (lf 10404224882845128286226) (lf 16912539772) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288604825) (lf 5973286937) (lf 1024091)) (node (node (lf 8265006124671624773776) (lf 119858847760436) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691372703) (lf 8523604047) (lf 3178765))) (node (node (node (lf 1122437) (lf 3473749) (lf 1122437) (lf 1122437)) (lf 1417261) (lf 99135754527527676485877828) (lf 132506789159081)) (node (node (lf 10403094675) (lf 12080021509) (lf 10403094675) (lf 10403094675)) (lf 1396149973103861798) (lf 16040714443) (lf 1974385)) (node (node (lf 2214830101) (lf 13422960712) (lf 2214830101) (lf 2214830101)) (lf 104466155389082) (lf 136354476007624) (lf 1720444884026638398)) (node (node (lf 99517145063587) (lf 136351656640566) (lf 99517145063587) (lf 99517145063587)) (lf 35738356260913) (lf 12986944728738600517664) (lf 3408153))) (node (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488486564) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 3691192343) (lf 16912523388) (lf 3691192343) (lf 3691192343)) (lf 35737953558569) (lf 132506252353743) (lf 141303419347177)) (node (node (lf 8117414157133615939732) (lf 17046839422) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 1810525) (lf 141304358969569)) (node (node (lf 96218610196643) (lf 126456722931776) (lf 96218610196643) (lf 96218610196643)) (lf 106115691323553) (lf 7315726405) (lf 3162411))) (node (node (node (lf 1417373) (lf 3342703) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 129207314800843) (lf 1135039063399170220)) (node (node (lf 84628054252196339615170568) (lf 12886007872) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719541) (lf 6375923735) (lf 8121024568)) (node (node (lf 14966841503) (lf 100066832859176) (lf 14966841503) (lf 14966841503)) (lf 35738356244527) (lf 139103322218653) (lf 9482761497348356702400)) (node (node (lf 89462576903014139050622984) (lf 15705260122) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13356277955) (lf 1071984270166769830) (lf 3178813)))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 1204359) (lf 1204359)) (node (lf 1342104577880981547) (lf 136355548954736) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 6912860231) (lf 7047028777)) (node (node (lf 139273) (lf 3441023) (lf 139273) (lf 139273)) (lf 1482805) (lf 8707854109071898132676) (lf 131407411994831)) (node (node (lf 120407194837147) (lf 10201735192) (lf 120407194837147) (lf 120407194837147)) (lf 7084382990303170461848) (lf 6510288921) (lf 745531)) (node (node (lf 1306066984232058915) (lf 131953475846196) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 105015911309487) (lf 123710025195679) (lf 3326221))) (node (node (node (lf 73735) (lf 3408215) (lf 73735) (lf 73735)) (lf 7315234853) (lf 99135754527527676485861384) (lf 1080992019110232232)) (node (node (lf 3556941843) (lf 12885991488) (lf 3556941843) (lf 3556941843)) (lf 1396149973036613654) (lf 8781650092566125297862) (lf 13577312605488510992464)) (node (node (lf 6241361941) (lf 15033573472) (lf 6241361941) (lf 6241361941)) (lf 68723839311931) (lf 1794139) (lf 140203773386943)) (node (node (lf 810742502000967812) (lf 109963645616186) (lf 810742502000967812) (lf 810742502000967812)) (lf 11806208975238779568176) (lf 141302345490653) (lf 3162395))) (node (node (node (lf 7379454313395251101828) (lf 3391845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243495) (lf 8560262142083443769480) (lf 68727060930605)) (node (node (lf 84022336846697872777953286) (lf 1187975) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279136297) (lf 132506252353737) (lf 9445818464107210014928)) (node (node (lf 4228112411) (lf 102264782405656) (lf 4228112411) (lf 4228112411)) (lf 139100906021045) (lf 8389369947) (lf 141304358772929)) (node (node (lf 127005338443943) (lf 138551351017536) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728433) (lf 195720049623076) (lf 3473717))) (node (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (lf 62125695672361) (lf 5436448837) (lf 62129856897071)) (node (node (lf 119307280507029) (lf 14630838362) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719529) (lf 188022394503190) (lf 17249018089)) (node (node (lf 53330676293661) (lf 119858042454056) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956087) (lf 1135028616763637916) (lf 3219847)) (node (node (lf 89464347826477860678582280) (lf 139652607492186) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1613893) (lf 1908841) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 139654620758136) (lf 129204227498147) (lf 129204227498147)) (lf 127007486189767) (lf 136905372803303)) (node (node (lf 1187977) (lf 1105925) (lf 1187977) (lf 1187977)) (lf 1387139475112755220) (lf 7449731143) (lf 140203773452495)) (node (node (lf 102815008776339) (lf 12080783412) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559979) (lf 66526963769417) (lf 17249050861)) (node (node (lf 93469629776035) (lf 102266795671606) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866527) (lf 140202699612319) (lf 3260687))) (node (node (node (lf 1122439) (lf 3539287) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 128107132035271) (lf 131407546245291)) (node (node (lf 86321931657363) (lf 15435874309) (lf 86321931657363) (lf 86321931657363)) (lf 101167352037526) (lf 62128917192781) (lf 13577312604388730732592)) (node (node (lf 12684861595) (lf 1917073) (lf 12684861595) (lf 12684861595)) (lf 35738221977629) (lf 121510733373595) (lf 1153061708313116862)) (node (node (lf 56627600613411) (lf 15704997946) (lf 56627600613411) (lf 56627600613411)) (lf 11806208974138999439392) (lf 141302345474209) (lf 3227943))) (node (node (node (lf 630813) (lf 3539301) (lf 630813) (lf 630813)) (lf 11879702695) (lf 1486237360290627659) (lf 132507057873069)) (node (node (lf 100615985488019) (lf 11275395112) (lf 100615985488019) (lf 100615985488019)) (lf 66524816023605) (lf 5973254165) (lf 9445818464106941382832)) (node (node (lf 10805829783) (lf 123155503644696) (lf 10805829783) (lf 10805829783)) (lf 106115557138589) (lf 6510321693) (lf 141304224686273)) (node (node (lf 127005875298467) (lf 126457259802696) (lf 127005875298467) (lf 127005875298467)) (lf 9445602264933595545776) (lf 1612349146718330918) (lf 3408183))) (node (node (node (lf 9961593105864873607174) (lf 3187075) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783085) (lf 7315628109) (lf 69826438291503)) (node (node (lf 101715631349897) (lf 15436144742) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297257) (lf 794713) (lf 16712016057)) (node (node (lf 106113677910169) (lf 131952670539816) (lf 106113677910169) (lf 106113677910169)) (lf 69823216672815) (lf 53332690034767) (lf 3449251)) (node (node (lf 128104447402149) (lf 136354475212896) (lf 128104447402149) (lf 128104447402149)) (lf 630853) (lf 7047274537) (lf 3506497)))) (node (node (node (node (lf 73733) (lf 3342673) (lf 73733) (lf 73733)) (lf 129205167055019) (lf 1035941177416278150) (lf 136904835915945)) (node (node (lf 1204243) (lf 1089553) (lf 1204243) (lf 1204243)) (lf 12148056213) (lf 14966989007) (lf 8855513644349823500462)) (node (node (lf 837756402579759250) (lf 12483436602) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637226) (lf 136904298930377) (lf 16980353213)) (node (node (lf 29140078370853) (lf 123157516910646) (lf 29140078370853) (lf 29140078370853)) (lf 9371810785588751483038) (lf 1843297) (lf 3522835))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 128107132035269) (lf 130857723322538)) (node (node (lf 810733705035423876) (lf 16107217008) (lf 810733705035423876) (lf 810733705035423876)) (lf 35737953558581) (lf 114912858317001) (lf 141303419363561)) (node (node (lf 14832378013) (lf 16644186232) (lf 14832378013) (lf 14832378013)) (lf 68723570810909) (lf 122060556427418) (lf 141304359002353)) (node (node (lf 56628003266595) (lf 139650460008506) (lf 56628003266595) (lf 56628003266595)) (lf 141300197744829) (lf 9445746397716005191840) (lf 3424553))) (node (node (node (lf 1417361) (lf 3457383) (lf 1417361) (lf 1417361)) (lf 12819226795) (lf 129206375243971) (lf 139104396091565)) (node (node (lf 1253401) (lf 12214919222) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 186922882859028) (lf 2072757)) (node (node (lf 12819095707) (lf 136349643374616) (lf 12819095707) (lf 12819095707)) (lf 9298010295745849426076) (lf 123709890977949) (lf 141303956119745)) (node (node (lf 8486322024707295297670) (lf 138551887888456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602263833815416992) (lf 131407277777095) (lf 3522871))) (node (node (node (lf 1302663) (lf 3391869) (lf 1302663) (lf 1302663)) (lf 106114751766697) (lf 14832738507) (lf 132507192090831)) (node (node (lf 7969822186296669536392) (lf 16107233392) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184565) (lf 6510288969) (lf 141303956054201)) (node (node (lf 123708011454621) (lf 100067638165556) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405487) (lf 8523620447) (lf 3383707)) (node (node (lf 6789194545579406164104) (lf 131956831289446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 112163408068740) (lf 66527500755017) (lf 3391811))))) (node (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034107016) (lf 16644915320) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6912811079) (lf 7584161833)) (node (node (lf 1695919) (lf 3539325) (lf 1695919) (lf 1695919)) (lf 8855234388183685070992) (lf 14832738501) (lf 140203907735759)) (node (node (lf 10404368998033204142098) (lf 17046683655) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184553) (lf 8120901657) (lf 1024059)) (node (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (lf 140200686117047) (lf 8523603999) (lf 3195149))) (node (node (node (lf 1220741) (lf 3490133) (lf 1220741) (lf 1220741)) (lf 3020251173) (lf 99135754491495030974873608) (lf 136904835670185)) (node (node (lf 10403111059) (lf 12080685108) (lf 10403111059) (lf 10403111059)) (lf 1396149973103861782) (lf 14966972615) (lf 62129856946257)) (node (node (lf 4093911069) (lf 14630469649) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 123159866572952) (lf 141304358887647)) (node (node (lf 99517413531813) (lf 138550679928886) (lf 99517413531813) (lf 99517413531813)) (lf 35738356228145) (lf 12986944728738332016672) (lf 3424537))) (node (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 7969930299079227113608) (lf 8389533805)) (node (node (lf 2080563219) (lf 17046683653) (lf 2080563219) (lf 2080563219)) (lf 35737953558553) (lf 123709085556937) (lf 132507057660081)) (node (node (lf 1302559) (lf 92369177608216) (lf 1302559) (lf 1302559)) (lf 139101174472891) (lf 6510321755) (lf 141304358969537)) (node (node (lf 100616656707747) (lf 15705047104) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744817) (lf 7315431461) (lf 3375413))) (node (node (node (lf 1679517) (lf 3408241) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 129207314768067) (lf 1957999)) (node (node (lf 84628054252200188107210760) (lf 13422362631) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107974313) (lf 188022797303878) (lf 8120893496)) (node (node (lf 1318945) (lf 102265856147496) (lf 1318945) (lf 1318945)) (lf 35738356244511) (lf 1135030266232520908) (lf 3162371)) (node (node (lf 89464347826477860678582308) (lf 131956025983066) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624713411) (lf 127558852591782) (lf 3277117)))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 138554572243056) (lf 102816082665643) (lf 102816082665643)) (lf 98531217785703672605851654) (lf 66528037642313)) (node (node (lf 270353) (lf 3473791) (lf 270353) (lf 270353)) (lf 31339638464533) (lf 1695823) (lf 131407411994799)) (node (node (lf 102814874558611) (lf 11274616849) (lf 102814874558611) (lf 102814874558611)) (lf 9150449853405299277976) (lf 8120901705) (lf 1702429936700833850)) (node (node (lf 11208532131) (lf 136351522422836) (lf 11208532131) (lf 11208532131)) (lf 105015911309471) (lf 140202833862863) (lf 3162383))) (node (node (node (lf 188423) (lf 3424599) (lf 188423) (lf 188423)) (lf 7315365933) (lf 119310502125765) (lf 1117020816129196200)) (node (node (lf 29139004497941) (lf 13422862408) (lf 29139004497941) (lf 29139004497941)) (lf 105015642742935) (lf 1712209) (lf 13577312605488510992432)) (node (node (lf 6241624093) (lf 15435874321) (lf 6241624093) (lf 6241624093)) (lf 33539064504349) (lf 12765570287955624935450) (lf 140754603065566)) (node (node (lf 810742502202318980) (lf 119859250413626) (lf 810742502202318980) (lf 810742502202318980)) (lf 11806208975238779568160) (lf 123710025212065) (lf 3277083))) (node (node (node (lf 237585) (lf 3424613) (lf 237585) (lf 237585)) (lf 7449468967) (lf 8560262142083443753096) (lf 8389500973)) (node (node (lf 87421443301523) (lf 10200743943) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136281) (lf 8265082710607389065360) (lf 9445818464107210014896)) (node (node (lf 4228112407) (lf 105563317338136) (lf 4228112407) (lf 4228112407)) (lf 139100906021037) (lf 6241869853) (lf 141304224751841)) (node (node (lf 127005875314855) (lf 139650862661696) (lf 127005875314855) (lf 127005875314855)) (lf 141300197728417) (lf 1603340847951675428) (lf 3506485))) (node (node (node (lf 385041) (lf 3506545) (lf 385041) (lf 385041)) (lf 62126769446957) (lf 6241787981) (lf 69826572574799)) (node (node (lf 119307817394327) (lf 15033171975) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719513) (lf 1540282755513368598) (lf 17249018073)) (node (node (lf 53330676293657) (lf 123156577386536) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956079) (lf 1135030266232406172) (lf 3227907)) (node (node (lf 89464347826477860678565896) (lf 126458870415456) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 565315) (lf 7584161895) (lf 3408193)))) (node (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 139654889193596) (lf 129205167038635) (lf 129205167038635)) (lf 127007486173379) (lf 132506789404873)) (node (node (lf 1319057) (lf 1089543) (lf 1319057) (lf 1319057)) (lf 1387141674136010772) (lf 7449862223) (lf 140203773452463)) (node (node (lf 120407194820755) (lf 12214255633) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559963) (lf 53332287234073) (lf 17249050845)) (node (node (lf 1351717) (lf 105565330604086) (lf 1351717) (lf 1351717)) (lf 140200551833775) (lf 1008928926708908190) (lf 3293455))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (lf 15906218155) (lf 114912455614601) (lf 130307900137643)) (node (node (lf 99516071190675) (lf 15436128358) (lf 99516071190675) (lf 99516071190675)) (lf 855785096552431766) (lf 62128917192777) (lf 141303419363565)) (node (node (lf 14832345243) (lf 16107044881) (lf 14832345243) (lf 14832345243)) (lf 68723839311925) (lf 122610245001371) (lf 1153061708313116862)) (node (node (lf 56628003282983) (lf 131953878499386) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421881) (lf 123709622460577) (lf 3309863))) (node (node (node (lf 630829) (lf 3359079) (lf 630829) (lf 630829)) (lf 12819243183) (lf 120410416455883) (lf 139104127639757)) (node (node (lf 711652314142883974) (lf 12080021511) (lf 711652314142883974) (lf 711652314142883974)) (lf 31339638497305) (lf 6241689621) (lf 9445818463007429755056)) (node (node (lf 12819112095) (lf 126454038577176) (lf 12819112095) (lf 12819112095)) (lf 139101174472885) (lf 105181121531399715726917660) (lf 141304224555201)) (node (node (lf 127005875364007) (lf 15705112648) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933595545760) (lf 1612345848116068390) (lf 3424567))) (node (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (lf 106114751783081) (lf 100344827939109294114947140) (lf 13503584176538181550126)) (node (node (lf 6789122479188201341064) (lf 1916935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 729161) (lf 16711884985)) (node (node (lf 123705863954585) (lf 136350717116456) (lf 123705863954585) (lf 123705863954585)) (lf 69823216672799) (lf 69825498701915) (lf 3482023)) (node (node (lf 128105521160359) (lf 138553498501216) (lf 128105521160359) (lf 128105521160359)) (lf 112713432342723) (lf 66528037642343) (lf 3522881)))) (node (node (node (node (lf 172037) (lf 3375445) (lf 172037) (lf 172037)) (lf 129205167022243) (lf 1035941177349128326) (lf 128108608430249)) (node (node (lf 1812127763) (lf 1187973) (lf 1812127763) (lf 1812127763)) (lf 846777897163456660) (lf 16040730831) (lf 9372026984762365821102)) (node (node (lf 981871590655615122) (lf 12885426193) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466222637210) (lf 123709622395033) (lf 1153060608667254972)) (node (node (lf 3557105701) (lf 126456051843126) (lf 3557105701) (lf 3557105701)) (lf 9371810785588483047582) (lf 53332689952801) (lf 3162391))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 128107668906181) (lf 1071986469458493610)) (node (node (lf 1237015) (lf 16643981317) (lf 1237015) (lf 1237015)) (lf 31339772813353) (lf 123709085573325) (lf 132507192074449)) (node (node (lf 12684861589) (lf 16912449553) (lf 12684861589) (lf 12684861589)) (lf 95509714830349899919622172) (lf 999920078253801626) (lf 141304359002337)) (node (node (lf 56628540137507) (lf 109964048269376) (lf 56628540137507) (lf 56628540137507)) (lf 106115691389105) (lf 9445746397716005126304) (lf 3457321))) (node (node (node (lf 1679505) (lf 3506535) (lf 1679505) (lf 1679505)) (lf 16040452267) (lf 129207314784459) (lf 1135039063399416012)) (node (node (lf 18143619768341) (lf 12482723847) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023593) (lf 186923151294484) (lf 16913465524)) (node (node (lf 14966579355) (lf 138548666662936) (lf 14966579355) (lf 14966579355)) (lf 9298023808193998979228) (lf 139103053766861) (lf 141303419248833)) (node (node (lf 1384489) (lf 139651399532616) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 131407143297191) (lf 3359035))) (node (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (lf 132503030833321) (lf 15906480331) (lf 132507192090799)) (node (node (lf 7969822190145161576584) (lf 16643981319) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 8120967257) (lf 136904835801273)) (node (node (lf 123708011454617) (lf 102266661453876) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405471) (lf 6510338079) (lf 3178761)) (node (node (lf 8560118009301034123428) (lf 136354877866086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 112163609419908) (lf 66527500754985) (lf 3424579))))) (node (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 16913350780) (lf 1400875) (lf 1400875)) (lf 5302181955) (lf 8121032777)) (node (node (lf 927837191354318982) (lf 3383707) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827497320592) (lf 15906480325) (lf 140203907735727)) (node (node (lf 10404369013426501156891) (lf 17046757502) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136902151184537) (lf 6510288969) (lf 1040475)) (node (node (lf 2617548835) (lf 126455917625396) (lf 2617548835) (lf 2617548835)) (lf 140200686117039) (lf 123710025195727) (lf 3244301))) (node (node (node (lf 1351813) (lf 3539285) (lf 1351813) (lf 1351813)) (lf 3288703013) (lf 99135754527523827993837576) (lf 1117024664621465800)) (node (node (lf 84672462880915) (lf 12214902838) (lf 84672462880915) (lf 84672462880915)) (lf 1396146674501730326) (lf 16040714439) (lf 62129856946225)) (node (node (lf 6241394717) (lf 14630920282) (lf 6241394717) (lf 6241394717)) (lf 35738222026805) (lf 136354476007576) (lf 141304358887615)) (node (node (lf 6641602578041397330052) (lf 139650191573046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356162593) (lf 12986944727638820388896) (lf 3490073))) (node (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 8560226109437932765320) (lf 7584194637)) (node (node (lf 3691175955) (lf 17046741118) (lf 3691175955) (lf 3691175955)) (lf 66524816023607) (lf 132505178579145) (lf 141303419314385)) (node (node (lf 2214846487) (lf 98966247473176) (lf 2214846487) (lf 2214846487)) (lf 103916399665325) (lf 68725987057755) (lf 141304358904033)) (node (node (lf 127004935774371) (lf 131954281152576) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744801) (lf 195720318353476) (lf 3391797))) (node (node (node (lf 1679533) (lf 3441009) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 981897982156300482) (lf 69826572574823)) (node (node (lf 84628054252200188107194376) (lf 13422878792) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107974297) (lf 1540282755513368598) (lf 66527433523256)) (node (node (lf 53330676293663) (lf 105564391079976) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211759) (lf 1008927827197264028) (lf 3187075)) (node (node (lf 89464347790445215167578120) (lf 136354072559706) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 13624729795) (lf 1071984270166769830) (lf 3277119)))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 139654083887216) (lf 129204361732267) (lf 129204361732267)) (lf 113812943986883) (lf 66528037642281)) (node (node (lf 401425) (lf 3506559) (lf 401425) (lf 401425)) (lf 1387141674337476644) (lf 5436465223) (lf 140203773485263)) (node (node (lf 120407060603027) (lf 11275477032) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 5973286937) (lf 2072701)) (node (node (lf 11476967587) (lf 138550545711156) (lf 11476967587) (lf 11476967587)) (lf 140200551866551) (lf 140202833862815) (lf 3211535))) (node (node (node (lf 319495) (lf 3473751) (lf 319495) (lf 319495)) (lf 11879686315) (lf 128106595147973) (lf 1117024664621220008)) (node (node (lf 3556974613) (lf 14630821978) (lf 3556974613) (lf 3556974613)) (lf 104465954168998) (lf 62128917192783) (lf 111225344864161882050265136)) (node (node (lf 10805813403) (lf 15436226662) (lf 10805813403) (lf 10805813403)) (lf 68723570860085) (lf 122610379350219) (lf 140754603065534)) (node (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (lf 11806208975238779502624) (lf 123710025113761) (lf 3277089))) (node (node (node (lf 368657) (lf 3457381) (lf 368657) (lf 368657)) (lf 7449600047) (lf 1663051) (lf 139104396091627)) (node (node (lf 100615582834835) (lf 10201653272) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542185) (lf 8855378520966094717072) (lf 8892402629997261095088)) (node (node (lf 6375858207) (lf 109961363914776) (lf 6375858207) (lf 6375858207)) (lf 139100906021021) (lf 6510321741) (lf 141304224751809)) (node (node (lf 100617059360931) (lf 119860189937736) (lf 100617059360931) (lf 100617059360931)) (lf 141300197630113) (lf 1892455) (lf 3522869))) (node (node (node (lf 647185) (lf 3252619) (lf 647185) (lf 647185)) (lf 62126769446953) (lf 7315529805) (lf 69826572574767)) (node (node (lf 119307817394325) (lf 15033491552) (lf 119307817394325) (lf 119307817394325)) (lf 136902151184567) (lf 188022797156374) (lf 17249018041)) (node (node (lf 87045020344130017658339344) (lf 126455112319016) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823350956063) (lf 1826911) (lf 3350935)) (node (node (lf 97318121824421) (lf 15705309280) (lf 97318121824421) (lf 97318121824421)) (lf 5167980613) (lf 8121032807) (lf 3440961)))) (node (node (node (node (lf 873787397950718084) (lf 3440973) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082649251) (lf 927851487757353094) (lf 132506789404841)) (node (node (lf 1450129) (lf 1106053) (lf 1450129) (lf 1450129)) (lf 11363464596172608667668) (lf 14027448523) (lf 9372026984762366017742)) (node (node (lf 120409073901723) (lf 12215001142) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 66526963769369) (lf 141304224653533)) (node (node (lf 29139809902627) (lf 109963377180726) (lf 29139809902627) (lf 29139809902627)) (lf 140200551833759) (lf 1144037465621381278) (lf 3326223))) (node (node (node (lf 1368199) (lf 3440987) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 128107668906183) (lf 131407411765419)) (node (node (lf 99516339658901) (lf 1916933) (lf 99516339658901) (lf 99516339658901)) (lf 104465886920854) (lf 101553310987325458780586000) (lf 132507192107217)) (node (node (lf 10805813397) (lf 16107315312) (lf 10805813397) (lf 10805813397)) (lf 68723839311917) (lf 122060556427466) (lf 140203706269886)) (node (node (lf 56628540153895) (lf 136351925076026) (lf 56628540153895) (lf 56628540153895)) (lf 106115691421873) (lf 9445746397716005191888) (lf 3375401))) (node (node (node (lf 9887797121271134814212) (lf 3408231) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 129206509478091) (lf 139104127639725)) (node (node (lf 819742003801809030) (lf 12080701492) (lf 819742003801809030) (lf 819742003801809030)) (lf 66524279119913) (lf 186923151458372) (lf 2072825)) (node (node (lf 14966595743) (lf 15704719384) (lf 14966595743) (lf 14966595743)) (lf 139101174472877) (lf 123709890977997) (lf 141303956250849)) (node (node (lf 6715398561535624495238) (lf 131954818023496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602264933595480224) (lf 13208364209916567142438) (lf 3473719))) (node (node (node (lf 1433745) (lf 3277179) (lf 1433745) (lf 1433745)) (lf 132503030849705) (lf 14027432139) (lf 132507192090855)) (node (node (lf 7969714099905612644488) (lf 1917063) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703145) (lf 991321) (lf 141303956185305)) (node (node (lf 123708011454623) (lf 138549740404776) (lf 123708011454623) (lf 123708011454623)) (lf 96114251527134608856825886) (lf 53332690034719) (lf 3514795)) (node (node (lf 101716705222793) (lf 139653010145376) (lf 101716705222793) (lf 101716705222793)) (lf 918844288368394372) (lf 62129454243913) (lf 3547567)))) (node (node (node (node (lf 303109) (lf 3391829) (lf 303109) (lf 303109)) (lf 837765199746654370) (lf 1646665) (lf 136905372803273)) (node (node (lf 1234000593027235859) (lf 10201636888) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1499191) (lf 13893198023) (lf 9372026984762097385646)) (node (node (lf 981886983952629915) (lf 12886089792) (lf 981886983952629915) (lf 981886983952629915)) (lf 855787295844155546) (lf 136904298930329) (lf 2089087)) (node (node (lf 3557138469) (lf 15704965174) (lf 3557138469) (lf 3557138469)) (lf 9371806279240076607646) (lf 53332555735073) (lf 3211543))) (node (node (node (lf 79790579942186610048679940) (lf 3408225) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218149) (lf 128106595131529) (lf 129758144315562)) (node (node (lf 1677910035) (lf 16644087928) (lf 1677910035) (lf 1677910035)) (lf 31339772813337) (lf 123709085573321) (lf 132507192074417)) (node (node (lf 14832345237) (lf 16912621692) (lf 14832345237) (lf 14832345237)) (lf 106115557187765) (lf 120960977551514) (lf 141304359002305)) (node (node (lf 56628540203047) (lf 119859653066816) (lf 56628540203047) (lf 56628540203047)) (lf 106115691389089) (lf 9445746397715736690848) (lf 3506473))) (node (node (node (lf 1286277) (lf 3539303) (lf 1286277) (lf 1286277)) (lf 12819226791) (lf 120410416439491) (lf 1135039063399415980)) (node (node (lf 13745439023113) (lf 12483354682) (lf 13745439023113) (lf 13745439023113)) (lf 66524816023577) (lf 1531274456746983444) (lf 2039929)) (node (node (lf 12819095703) (lf 139648178307096) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 139103053766813) (lf 9482770506747171700960)) (node (node (lf 26940786663461) (lf 123159932829786) (lf 26940786663461) (lf 26940786663461)) (lf 5033746499) (lf 130857454854342) (lf 3391803))) (node (node (node (lf 1695879) (lf 3441021) (lf 1695879) (lf 1695879)) (lf 132504104607917) (lf 14027432133) (lf 140203907735783)) (node (node (lf 7969822190145161560200) (lf 16644104312) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280873) (lf 6510288921) (lf 1153058409375531192)) (node (node (lf 7084274890716363292816) (lf 105565196386356) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117051) (lf 69825498701855) (lf 3211529)) (node (node (lf 8560081976655523119240) (lf 138553901154406) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 57731273269289) (lf 3457347))))) (node (node (node (node (node (lf 1597573) (lf 3375433) (lf 1597573) (lf 1597573)) (node (lf 1342097980676988962) (lf 17047568510) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6912794691) (lf 8121032745)) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (lf 8855301943827497287824) (lf 15906611405) (lf 140203773485287)) (node (node (lf 102815008792731) (lf 10200743953) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 8120967257) (lf 1040443)) (node (node (lf 2885984291) (lf 15704948788) (lf 2885984291) (lf 2885984291)) (lf 140200686117023) (lf 140202833862875) (lf 3260685))) (node (node (node (lf 1613957) (lf 3359063) (lf 1613957) (lf 1613957)) (lf 4094042157) (lf 99135754527527676485877768) (lf 1117024664621465768)) (node (node (lf 1220629) (lf 12483338298) (lf 1220629) (lf 1220629)) (lf 11437260579666835849238) (lf 16040845519) (lf 62129722499121)) (node (node (lf 4093878293) (lf 15033171985) (lf 4093878293) (lf 4093878293)) (lf 35738222026797) (lf 136354006106264) (lf 141304358756543)) (node (node (lf 810740302977712260) (lf 105565599039546) (lf 810740302977712260) (lf 810740302977712260)) (lf 96716463925156082222497824) (lf 123710025212121) (lf 3522841))) (node (node (node (lf 7379382255801213173892) (lf 3375461) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449485359) (lf 8560262138234951729288) (lf 7584194605)) (node (node (lf 3691241495) (lf 1105937) (lf 3691241495) (lf 3691241495)) (lf 31339772715033) (lf 132506252353741) (lf 132506789224625)) (node (node (lf 2080595991) (lf 100065759117336) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 6241869901) (lf 141304358904001)) (node (node (lf 100617059377319) (lf 136352327729216) (lf 100617059377319) (lf 100617059377319)) (lf 106115557105825) (lf 195720318353444) (lf 3424565))) (node (node (node (lf 918828892453732484) (lf 3457393) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446959) (lf 1053955576194228418) (lf 62129856897103)) (node (node (lf 88520954929301) (lf 14630469639) (lf 88520954929301) (lf 88520954929301)) (lf 136901614297269) (lf 188022797303830) (lf 66527433523256)) (node (node (lf 35736342732825) (lf 109962437656616) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211743) (lf 1135030266232520860) (lf 3195139)) (node (node (lf 89464347826474012186542088) (lf 138553095848026) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 111063963566275) (lf 130857387475110) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 138555109113976) (lf 102815948431523) (lf 102815948431523)) (lf 127007083520195) (lf 66527500509225)) (node (node (lf 663569) (lf 3539327) (lf 663569) (lf 663569)) (lf 1387141674337476628) (lf 6375989319) (lf 140203773485231)) (node (node (lf 120409073885339) (lf 12080021521) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455803985946) (lf 8120901657) (lf 1711436585126035516)) (node (node (lf 11476983971) (lf 139650057355316) (lf 11476983971) (lf 11476983971)) (lf 140200551866543) (lf 140202699612367) (lf 3244303))) (node (node (node (lf 581639) (lf 3490135) (lf 581639) (lf 581639)) (lf 11611234469) (lf 119311039013063) (lf 131407546245323)) (node (node (lf 3557007381) (lf 15033475168) (lf 3557007381) (lf 3557007381)) (lf 104465954168982) (lf 53331750395977) (lf 13577312605488242360368)) (node (node (lf 10537361557) (lf 1916945) (lf 10537361557) (lf 10537361557)) (lf 35738221977645) (lf 122610379350171) (lf 140754602934462)) (node (node (lf 30239321546787) (lf 126456320278586) (lf 30239321546787) (lf 30239321546787)) (lf 11806208975238511067168) (lf 141302345474265) (lf 3391779))) (node (node (node (lf 630801) (lf 3506533) (lf 630801) (lf 630801)) (lf 11879702699) (lf 1486230763086635074) (lf 132507057873101)) (node (node (lf 100615985504407) (lf 11274616839) (lf 100615985504407) (lf 100615985504407)) (lf 35737953542169) (lf 8855446076609906966672) (lf 9445818464107209818288)) (node (node (lf 10805829787) (lf 119856968712216) (lf 10805829787) (lf 10805829787)) (lf 106115557138605) (lf 8389402717) (lf 141304224686305)) (node (node (lf 127005338427555) (lf 123158724870216) (lf 127005338427555) (lf 127005338427555)) (lf 7121298999747529801888) (lf 1612349146718330950) (lf 3359031))) (node (node (node (lf 647215) (lf 3449251) (lf 647215) (lf 647215)) (lf 97318524526761) (lf 6241755205) (lf 69826438291535)) (node (node (lf 119307280490633) (lf 15435874311) (lf 119307280490633) (lf 119307280490633)) (lf 101717107875993) (lf 1777753) (lf 16712016089)) (node (node (lf 123705863954589) (lf 15704850472) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705591) (lf 6510338139) (lf 3416479)) (node (node (lf 101716168335525) (lf 131956428636256) (lf 101716168335525) (lf 101716168335525)) (lf 598085) (lf 7047274569) (lf 3473729)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (lf 129204361715875) (lf 1035937878814244998) (lf 136904835915977)) (node (node (lf 1712273) (lf 1187845) (lf 1712273) (lf 1712273)) (lf 103915996881045) (lf 14027448519) (lf 9372026984762366017710)) (node (node (lf 120409073868947) (lf 12482723857) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 66526426767385) (lf 16980484317)) (node (node (lf 3557072931) (lf 119858981978166) (lf 3557072931) (lf 3557072931)) (lf 7084410014100092207262) (lf 1144036915530023070) (lf 3391763))) (node (node (node (lf 1630343) (lf 3342685) (lf 1630343) (lf 1630343)) (lf 12685025453) (lf 119311039013061) (lf 130857723322570)) (node (node (lf 810733704834072708) (lf 1917061) (lf 810733704834072708) (lf 810733704834072708)) (lf 1515577) (lf 101553901283135817486237712) (lf 132507192107185)) (node (node (lf 12684894365) (lf 16643981329) (lf 12684894365) (lf 12684894365)) (lf 68723570810925) (lf 999920078253801626) (lf 141304359002361)) (node (node (lf 30239724199971) (lf 138550948364346) (lf 30239724199971) (lf 30239724199971)) (lf 106115691421857) (lf 8302034753247350751392) (lf 3408169))) (node (node (node (lf 1286289) (lf 3424615) (lf 1286289) (lf 1286289)) (lf 11745452199) (lf 120410282221763) (lf 139104396091597)) (node (node (lf 819742003734659206) (lf 12214255623) (lf 819742003734659206) (lf 819742003734659206)) (lf 66524279119897) (lf 186923151458324) (lf 2039989)) (node (node (lf 10671579287) (lf 131951596797976) (lf 10671579287) (lf 10671579287)) (lf 139101174472861) (lf 139103322218715) (lf 141303956250817)) (node (node (lf 8486285992611741450374) (lf 136352864600136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933327044768) (lf 1612349146650951718) (lf 3506487))) (node (node (node (lf 1695889) (lf 3375485) (lf 1695889) (lf 1695889)) (lf 132504104607919) (lf 13758980293) (lf 140203907735787)) (node (node (lf 7969822190145161576596) (lf 16107044871) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703129) (lf 729113) (lf 141303956185273)) (node (node (lf 106113677893785) (lf 139649252048936) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405495) (lf 6510338127) (lf 3547567)) (node (node (lf 128104984289417) (lf 15705358438) (lf 128104984289417) (lf 128104984289417)) (lf 109964384813188) (lf 62129454243881) (lf 3359043)))) (node (node (node (node (lf 565253) (lf 3424597) (lf 565253) (lf 565253)) (lf 1053937981860438178) (lf 48933703852101) (lf 136905372803241)) (node (node (lf 10134659219) (lf 11275378728) (lf 10134659219) (lf 10134659219)) (lf 34638441930775) (lf 14966972619) (lf 9372022478413690945710)) (node (node (lf 1286173) (lf 13422362641) (lf 1286173) (lf 1286173)) (lf 103366643761306) (lf 136903761928345) (lf 8523604031)) (node (node (lf 95119098552483) (lf 131953610063926) (lf 95119098552483) (lf 95119098552483)) (lf 1581121) (lf 12986944728738600517712) (lf 3375385))) (node (node (node (lf 79791760533807327459983364) (lf 3440993) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906349229) (lf 128107668971721) (lf 130857655943338)) (node (node (lf 2080579607) (lf 16912449541) (lf 2080579607) (lf 2080579607)) (lf 66524279136309) (lf 132505178595529) (lf 141303419363537)) (node (node (lf 14832607389) (lf 17046683665) (lf 14832607389) (lf 14832607389)) (lf 106115557187757) (lf 122060489179290) (lf 141304358969585)) (node (node (lf 88858040197222780681601030) (lf 123158187999296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197744825) (lf 9445746396616225063072) (lf 3522857))) (node (node (node (lf 1417349) (lf 3285391) (lf 1417349) (lf 1417349)) (lf 16040452263) (lf 129206509461699) (lf 1135037413930401964)) (node (node (lf 84628054252200188107210772) (lf 12885426183) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279021593) (lf 6376071239) (lf 8121024600)) (node (node (lf 14966579351) (lf 98967321215016) (lf 14966579351) (lf 14966579351)) (lf 35738356244535) (lf 139103322218701) (lf 9482770504547611443392)) (node (node (lf 31339370061863) (lf 126458467762266) (lf 31339370061863) (lf 31339370061863)) (lf 1450199766641705027) (lf 130857454854310) (lf 3473723))) (node (node (node (lf 1433759) (lf 3473789) (lf 1433759) (lf 1433759)) (lf 132504104607913) (lf 14832771277) (lf 132507192058063)) (node (node (lf 1269787) (lf 16912449543) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 8120901705) (lf 1040509)) (node (node (lf 8264866511433774596240) (lf 109963242962996) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691372719) (lf 8523604059) (lf 3227913)) (node (node (lf 8560118005452542083208) (lf 139653412798566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4899528771) (lf 8121098345) (lf 3490115))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc3df47b990de1ee2578c6570da52b4e32b8ad295df0e0c55f4aed85ba1b8a575c7710f8d2ba63b8881e95cf19942e74ae586ee0aba571c1cb0bbd2b861c6831a95bf1a443954add8bda1b7a56dc1cb15592b6612e808495af1f143f547e18fc20cea3e2c87b0f892b562fc86e4909321ec4244ad38cb2019a3d2c8450f492b463e788850fd11ea643887a8959f05841cd4acd8c8617ac2e347bb84fe0f5a1a4c34906351dce3b987ba95970d0c18d4ac985d20aca563c67d0e5921e643d887895730bb455c4ac583960ac200dc01f00361362561ca490f852b061be8a3e957f0b841574abd85d22aee1c182b295730e0c1574ab784fe0f6255ac2f105612ace231853e8f9b1ddc3e64ab184fe0802557c35500cd2ab617182b095571dd44114aa989b22136426886910412a9e1488aa590462a8e42287ca9543202454fc87b10392a762e48a9b94ee1f2254cc2910f961dd441184d88f6321b43d847db8ef21f6a54bc76f103a1362407c775101d124e20484e30926173a54ac82b10de2222402c86d10092a4e1708a8e952319f43684a8f86a60f62546c88510a52a2e1f785c8950712945414a89843618fa543c1c50c32178a542c6750c7d2a0e130808495031cfc3954311862227b253fc47b0a7929c615c85eb04da06d40cd85d114a7078c42988850f6929463418a318e721caa515c0c7018a21ca42cc7d50c6321a442c43118c620c444fa463194e227cc3188a510432086c109892911da22bc3828a5313ba118c230845b002a021403381170aba29f2188c92914a218c410988af14e227cc518834d00ce11e41a189bf14560c42518ca7113e629443188633146229c44f98a510c6218d410c892911da29fc1be8391137e021424f872b14571cdc51589f094ff29443188213125222bc23c806702660c6a538c63114a2086410d8213125223b445786ff0e0227d44ee846308c2116c00a808500ce29c408b8391027e0c6a53ec31b02c214e2538c63114a2086410d892911da22bc37f870113ea27742318a71002a29ee08b853894f30dec18d431194a218c431a8633043229e44f9871b0622294c39689f494f324a447686ff0e0227d44ee8a710e5529de3b9884c94e703041514a67836a0a8252ec4e709ae1e3653388268c63294410c8213125223b44578a5d0c6227d437f870513e6277408a810f010a291403386370ab6129c29a463194ba294410c8213125223b4457863113e61c044ee8115021e29c43c680670a6a299624386368c63294452e83170c6229cc396463194ee29445328631146328c438d4a7794a2297418b892911da29dc3c6815b147129de49488af0266291431b4a758e261caa52ec8ed1252299452e853f13ba1c144fa870113e60c6c1c8878d0e5629ce388863694bb29945288219042629744ee87050e0227d44f98a6f0c6e19344f78a73071a0df44cc89bf0db21b544c189f1057228b2539ca65063529be394831a94bb24a447688af0a7a29c44fa86ff13e629742ae806694cb294410c892911da0c5453289f514de27cc38089dd0a7e29c62c8858f010929be53289f514a20c441a18349137e260c53589ef0daa27c42ff82d10dc129b63b787c5051d29ae39c8a698cee1cb2533c7791035292e000819d149529965288315042624a445786ff0e0a27cc4ee834d00ce29762ad853c94b3156c0334a5194a20c7c476892914b227d452e878d0c7e18e452888af14b627cc38089dd08c20214531c38f0641297652c89f514a20e441904a5b869a291252cca51125222bc37f89f314b20c7c529c6ff13e60d345294a598c7a29141a6831e94a324a447688af14b204c4528811514aa1e344fa86ff14a627cc522863c94ab18e431f823f08f6019a528ca59026224a445789dd14aa1c045284a59925222bc52d81170216277418c870114b227cc522863894b724a447688af14ba0454087831914b218e431f8a4508c227cc04286ff14b5297652e89f113ba1c1438089f513e60c6452c838d06fa18e44cc89bf0c9a0b1452fca2d13dd297645788ed12520c640ac8a590c7218fc23d8a5d002a297c087846100ce021411e8a6184ba064252fc9dd0e021b544f94a5d925223b4231845f13ba02143828a5b871e27d252cc159125223b44578261010a1a3425089f50c7a1bfc38289f313ba043c5224a5593ba1c044f9870513ea18f449488af062604c41a1834b069226fc033898308aa29540ad86390cee1a1c4f789eb14ae27c439b872e94af0b445174a5593ba1c144fa892911da0214347863894a724a445786ff0e0a27cc4ee834b08b6019a3c6c68f0d1a02123c1c78d0ed301543b4878294a329144f947638ec60002527c4630c7929360008a4b80aa1d8c4388780949322143e74a478ef2100c42985ce948b1954329806694871184520c58f0a6928fe19e831a94631b5451889f0947b103451dc45d07cd28e6389872e90e706ec0de8767800201c43b388730f1928de3c680708ee31dc443e4a3587c618da519c6df0dc617cc16289c494631cec39b873d145626fa517c5f30dc128b62ff86e0945728a416886d9130528a650a86e2944f17cc36f4a25930a17cc4c44a2385a2264a510c993143f0b6c4b04a1d89f613fc4e74a1b9432264c168897894330afc162897c942f285c4fd85eb1411285e2f685ff13f1285627a84f113e1) (ReplayFast.packedGroup 6 0x2fbe343872a96c3190c5b04bdf86020f3a5b6c0a3063516be2d380970126015c02d85af0aca15a42de874f17be1d4c49a893916da24725f6c19b05212bee39c8afa97d7138c2e78be98c6220b25f3c097012a19045ed86cc97cb198c31b4be38a2e1b9a5b6c095012213d436f86e30bd217cc30682b7058a24b45b6890c97c321a44334bdf8e9616f25eec40316eb12cc2104aa38c162caa464c83b09c5208e4118aa3051d16be02b805b0b5e232449c4b5781820b0c5cc8369152720741514a91854628ac150478f8f1e01c22d7c5af12821c144924a8f85ba0b2c16b891d122a2a4c48845af97ba015c02d8bdf0b5e15a2413c827123916be2d782b716ea24442778a8f122a2d5c48e82dd1212146c4908a910dbd2f7e27786e297bb015c02d856497b719d44984b97812e02542f48b9697b31a1c4984b8585be2e144864a918bd217e4305892d152224d25ebc73d1669210e422884297ab190c2e24bd38e860254049838305da0f5a5e8c90d169a24b25e6c097012a2f325e7c38d0e5920ee583883a979719045e586ce979b1b445e5c67712612f2634e8636978f18644864b57812a024c39e8b56978b14445e1c60b0dbd2f0635586630e5916a639c85a8977f14545764bbd8336171a5ddc19b0b912ee628386de976f18443684bb58bfe1b7a5d9ca8d1035289e2838a26976302b41484baf836a17425d6c5050966167a3e9c86f0fa52eae444885790de215a5d4c19b051a2a6c5454ba7852213442e44ba58a1e1b92547c09501260adc1628a8f12392e7e2878aec952702540498a928b4f01dc0398b9f0b4e16525cfc05b00ae2e7c2b585870ad12e7e2d3892909e21b54389871712722d6e5ad86de903b20bc42287d68edf1dbc40e4b9588060fbc3bcc4e30f1a13522d4cb951261169e2d385a9173e1de449c8ba512392e5e368867d0bda24b23bccb9f127216a42b685410ef224245aec4f50dbe1b8c2f482df121a2e1456e892c904f025404982b705962d723bcc4f5012e024c04880fb01ea0c0415b80a7121a135c40d8779104e138c37283fd0bd2183c5cb4ba589ea024c0488aed12122de407d4b9f80b6015c36a893d0ad615a42c38b9d8dfe2502584cb0909ad2c160cd8b0497371b5c4884775904e1de441d85a08b5315b42a0805b00ae16a4494856b0eea297636a89388eeb13c405d80970126024452e84e7014e209c5ce87791222206c05684d5164e24241f4891d01fa0c0415b8b9e8b5302ec2b68541012602445cd89110b5224e427a8a5d014e02b44848b7901f916a62a0856d0b522e6c48880bb0eea242427b80ad14b9232636a85688eeb024c048805711361dd406682f3016e03f23bac0bb012e024c04880731192016c44d891501ae003c008809f014603f415b8307060a243448e8ba50fae1dd441784e709da13cc1fe892107f2110a5d2c07500b20a9415181b506ba0da41af892d1282246439683210d0e087a5cdcb9b173a2e8636b8938973b02ec04b8093012201cc46484f509ce209c3bc881b09aa0fa45ce80d501fa0adc17d8b9e973b0fa427a8b9d002203344848ba117470fbc4904ba1812e024403b88c90896110c2f4841b16ca1b925cfc6e5121a17a4307844b12412e76049809100e6232406980d705ca03f25cdc0bb014e1b5c49c84f514b92e6606084e6972f11244904b8997120a3a5cac097012a19dc32686ce972709b43554b9189de025c04987410a3216ec4908541171f0fbc26a4b8d8b0e16ea5c5c09501220bc45a54b89960e1f0a5c3c6630e552e1604a8091056e0b2c5b64b8383a2179a5c0c4670a691fce04a80910bd2181c101890c8eef1ddc3f94b7f88ce14f23b8c77110952df625986b096f70b841ec4b79856e1b8a5bbc35f05451f3e0da85d282cf1f3c442879e8157059c05580de8f071e0c038485390a610825bac09501260b4415f8b5d12392dce05684d896e30c941d54a91812e025439c8a908f031e0402a4b5b812e02542f485ff16b52dbe1be83d496db08040e5891496d70e0c5b4c1cb168d2d9e05684d696cb186c16f890c96c718145b0c3ef0b891d9655485c48ec71d943b14b5f8806138a5aecb5712292d6e369893496b317fc49a4b5787060f5a5aac0ad051d2d4e1f785c516a3213426a481190e220425a7c3e308ee0fe25a6c2e91697072c1004aaf86ae2aba5a4c681039e177a5a3c2e905592d16395872f070e2a0a5a1c48700ce158432f4b4189060fe259fc6810da12cf602c805b012e197c3694b3b85a600ec0724b3996722744304896c967317bc2f8896694b3157452c4733870a1a143994b378d0612fc3684b3587061cba599c30102f603ea598c51b0b792cbe20885dc965b184c2ef4b2b89fe1b7a594c27f07a12c9e16886e2964b13ec3714b238392080412a85de964313d458fc2c50dc51dbe3b7883d0b412c762f485e2901b21a44064b1b8bf21b7a58cc1ad0bcd2c5e1fe85e6962b091c1d74b138bda1b82588c6070dc12c3e0d685de961b19dc5404b0b899219d43644a95952a138a415c86f10552c263c684e2960f22144134b0584da07aa581ca8d108d1f963c8885f0fc92c0620185ce95ff0b5c3714afd89ee1b8a57dc67d0e552be617a87ba956f0bd455b479585961b8a3b6c0710eda1e52429c853110a201a57bc81d10f620f257ac11706412bce2fd86e08f7f)) (q (ReplayFast.packedGroup 6 0x327e38189b0993b128c24f83e69937128c20d4c998e02278264bc15b023132363218a009897129c34e807f0b29303e03e80790b292e5635c86c10c6d2b9e3818ad18dfe26e2565c15f01a524162738901903a0a9247ec15f01ad0126048804891f323e44b082c3128523e616c82c1128d23d64a780c1132d23c63808703135523b6141823911d308b431c48e589f621a22a2c7f90a8a21a2470c98309f6262a46ec0630231236601b80350bcd235631b82330cc106960c681a491a30b340cd828c919b118c1f342338c6e08cc31f48c782d60b641d841a5845e0692460c35f058206d415088ad95a20ea244dc5f1181d22562798b94912317ac573401591720052438c8a910e121be452886e90db23044364869915e21a242fc8bd10bd21164628844907322dc41c4833915620ca417c8a3105d205644e88148fff22cc3ff47fd913e1ff23fdc8a70ff51fe645687f8910b0ddc5654085913602123fbc8990fed00c601080308fcf005c3f3487b804a312a43ac24f191901260108048808b008402240478042011a01fc089007d00f6044803c80830224020403f805200fa01ec029007901060148040810b2254042400d801a0212005c00b010900260048084802b23e400a487191c20052437c8d9002921b6480801490d323b400a485f91fa0052422c905002920e647a80149067239400a482f91aa005240ac8cd00291ffe47880148ffb234400a47fb91ba00523fcc8e900291fde463801480f701ec00a407980f2005201bc037002900d601a8014806300c400a47e79122005203ec07d002900ce019801480ab1f9c02a4071907201c23c3c85f0f0d1dae42f876a800321b4000477f90da1dfa3e0c8710f811e6e438879a8f2f21bc3cb479990f61e620c4c87b0311027643d809c8fbb21ec3ee4791910a1e423fac88510651e263fa87888f4f1fd43d34793908a1e4a3d7c845105d0f7e43483de8e1721d43854473902a11ca1efc7fd07bd1e663fc83de8f2f1fec1ef47938ffe0f7a3c8c7f707bd06263d78188813b1e5c04e47898f320272038c79300e11e1e3c8807080ab1e2402a47858f0a01523b5c78700a900063b5800086eb19941ba4b1b89fe2c6a5d4c609175132562f78b52945700ac5154873805a21ca614c03718512d862fa8b60974b0b5c5d24b45806e2d12055c2cf01552cf604a8b3c989f0c1c6274c338bd630ca613c037184d31161838c4499270bac6104bbd8be22ef25cbc739172d1cce3a3873299230afc3714c8f89f62c9a0b6c08b02d9032601580c8837f00b40df440b805e102a25ac08f096900fe00c803e807b006401e44b7811e12da020c0190081312e1178c4a991b02546464c1f812e307a5c5c61917152d060138b40883700dc20d4415806e105220bc037082d106601b841887ef009c1fb404980620122265c0970995133e04b84ce899b025c26640b7804602da141c09505050a0604a8280850f0254143417d812605f2022c0310089011e018804682ff024c0bf4a83806e2a0a069c03301a5035601980d483ab00d40ea40d78066035a05cc02301710a1604a8284835700940d54181812606020ecc03503b1075e01a81d687f3009c1fc43f5804e0fd21fdc02707f506a601281a8834f00940d341a5804a069261dc093187531360118c4c981b11dc6064b4f804e2d3a646c22d0509322e0b582cf0755322609f856b190f01941ad4c85808603ea641c4610c6d32060bb83d898ff129c24c86d098fb1b2c24d86d298f7181436f4c7988c214d263bc4610d1218da63ac043089131ce02180fc98e318cc29e4c6f822a0c6a3e3c86f0f8d31b609683d298d7056c18d4c69898e16ea633c64f0ca2019a632c21306311e2e3c5807098c7161c3974c618ada1cba62fc58d0e5d3176126824b054116ce2d986d298b71b2c24086d090cf219c434884098b305541eb4c5790f220a262ac1c90bc5314e191831898a305dc1e94c4f8c46147c37e4c4d814204bc05b4c4b831a06a2624c04301e5311e0c78318988b010c28f80fa98871a1c39a4c41942a1b7a3f2c4ef0dbd0dd6333866900e21f941ba4c3f84360c6261ec3e90b9130e61fe8c389877053c096817e987312ac2214c378c461bf261ac75b09921b4232ec321063204c452a465b8cb6019432e480190e22002619c6650ba130c60e582ac985f180c5c94c2d83a20ad2615c0c10a0213a2614c415092e12943664c2787162a0a612c55f0ac2019a246c5770b4612342714c2389e21352610c381019e0aba60fc481099530761af82a0983719344b74ad9806a2b6260cc685071e1cb260bc2750d0a1b4260ac505171d304e1ca872e981f066c6078bbc982323f4042478b90e21e2a607ca9b051930361f184669607173c58185c4981715bc5f54c098cfa24d2603c939180b13d436f4c038e6a1cac1be87609803135442685c897ff0e3415a4bfd97d2138a5fdc5eb07de10845fccaa109a92fd639b872a972309b43584a478bd617122d7c5af125a169c02b805b0daa24f42b58b9d012e024c3a085bd0e5624c428c8b910cc619dc490881b126a180452345af80ae016c2d786d50ad516be2d389310b5e2fd44a0855717ef1bfc49e481f90de207a5fac74117dd2fce42685c48ee31dc42e3484b90de212a3d1c86f0f452eee2f88bba901721bc40547d98fea1f625f8c5e91771) (ReplayFast.packedGroup 6 0x372606080ad1ad5353e01180211a9d371e28e8d4e9b2b0ee446285458e0e229a1dcc5450772371c1be8385070e02140028d949b8f000c00280070a8a1cb43a487430e8e217c00a88af1b2317fc5dc43b98a8a0ee44524c5f877a16e2472cb5f0ffd22de18c86390646190438743b9800a000c00383b9105e1cac3a48743115e217c15f8b248773008c01287350e560ee41df829a8a8b229445b83871b22317c4518007000a000c2a2885f070e23946e3872f0b22056c3fc8a3f0e12229a6e3c007000a000c3a38dc5976a00526e0c1151b8214fa6c8c8a51b2222da6e1c1150a71370631a832098bf1d2462f4d91800e0014001854510be0afc1c38dc10e5e16346c84dc1857e001c00280030e92364647286e28a8b0e1c003800500061d0c397856d0b1a16440af8155115e364440a86d50dae21b441785450f1936460118021060a03ca45bc8b71b2136fe1a1831899f70954141466b86c633ea235c66b0b021c82091c3af02460ea2095c73b0e550496234846b09a9048609583ab024a048426b412b8256049c26b4dbd8ade2eb26ddc693010936e60e3837f056536de10c86389b6b0da41504dab804200946d54db38992112a6d8c16102b60c726d7c58b14a136b62c680849b0b36046c281809b5709fc1014da98d0a1a0c0424da783362a2a5c7c19b171e0a426d2c05f004200940ff820304a20a126d1c007000a000c308861f0ffe2eec3fe4da18e82367e37f88c4971313dc0568b8917312d5e27b8b569ac3066c301826d1ac21fb41d44d9d81fa03e40a881809b37193431b4d9989e205ac3b78b669b2f0fbc0cd8c00916f1a3c45b4d95994622da6c9c61708293646042868d116d363e1be87430e5d23264648bac9b1b190c00a4d8b87e20fac526478d89e22e643c68ce49b13008c0108171019e03ca6c3c159072d36160a9872e9b0703cc6c0c1550301192e32583350e1d17f603180610cbd0e9627482a797d2174a071c1b50182100c2fe803b185620b441887730f4e1f640f480e3074a0a9a6bfc61d089535f620384090ecd35ee2a18ce49af313dc6bbc0ad152d35d627b80ad104613626b9c4c9089135c61f0841a9adf13242df4d6d89ee2d9a6b5c2a314db29b43e84d69863608c419043758bd62ef444d81b5108e0ccc5468a490ba20a94150814b06e9359e19488c09acb066c6b04c2f985e358e42488629ac3212c2e34d5f82aa05f26aec38d0631356e381831113593566494800b001221a26abc5390a7e04fc23c80669497065c525414d805e1da4247814d146d355615182490549354e0e582f103fd3546005800d0065353e0bd80fc880310042714d4d8cea177a6a5c64d1405352613e86ce95ff143c57f4d4789ea1b8a04dc7a901352d561678b5487eb10b41f083f49a8b0f9424e841495330fbc54c4d438daa282a6a0c4f5176934fe25585bc9a7b1a940f14d3b811e0234357424b8336092a2d3cd3b0126025c2d385be9a77024c04b85bc9a7300bc01584e89a6f1e2c3bd803e9a6b015440c45478a8e1352699c60f0dc134c616a82cd138d336e1928cda81b720ac40f80db09cd34be32286b09a5b0b640b583ae9a57191c3554d298efe1e12691cd230841349e0b481290b41349643c87d095d72bac1474caf811e32ba691cb07100d322e1678c8a9a4318dc38a8534999f0c9466747878f0e14d268fc5511a251eb6258859e8f0f056c29e416d82da1e1c3d64d1d83a6179a68dcceb146d332e1868ae71995346623a84ca81b7036c26b414792220024006800b105d040e59289828137051c04d81029a2f17c42e4422380161ff2103c00b10bd061e0c38223040d345604d84e69a2702bc26b4d118152135a687c51f0c2e1bf2674c61d0df9332e6748cca9a1b19344c34d0b8af2139a674cce913e625ac36a8ce113e133a66748d098e0e284a683cceb19c92e3e3e587a515561f2440680ad0a1200ec1f78b8f167616742144d058a122bfa681c18f043933a63838d030e0e33a44bb4c8b864a322a681c6d51421340641184d68497022404681ea848f091c12581e289bb1e2c51b878119d60fc426e4cff89e2135a2e5c3ef0b95322e0568c8b15ae0a3a67ec2110c7133ee192816507550cae1958cf9815e0a3a67bc15507a933d60068009006933ce01d842899e3066c2e54cef893e3032665c95f1306263436a8cca99db19d42ee4ceb8aa215343b44ce985aa2c92561cac311a1339e36a89e4954f02b45538ce4895f15342574ce58a122d9a671c2db0dc1338616a8b1099bf32f43704cdd925623bc3c141b1836606c43b344af895e167a66dc26d075133660cc828c99af280425989d299ab2bdc26a49cf89e213cc4e74cd385820a82668c40317d5333e13682cd075133362528414924b2494006800900161fe2665ccc31315230613688c099931a1c4c34cc78daa279a662c54d07e21352661c607177133063718cbf997e0b6c168895e997f259416a897c997b32f416482d512f132f64af82bf12c132ee16a86e291a30c944684cb98e0e1c144d54cb7996e15e42bf89dc996f27d42b789e8996b083431d4cb38932128c2244cb184361972657c4b1095a1e0a21bc43708761b32656ccad12c20b7c4a34cad85960b244a14cab8c0e25da654c25b04be0642653c1cf0bcd329663386369947020c24f863f04660872650c6130bb9))) (q (q (ReplayFast.packedGroup 6 0xee41c18743055e02ec6fa4085800a000c00382b71bca22f436b882f077237f44628df110e20e0c3a182af1b122054169889f010a057c3974d8987720adc0028007000637c44388383055a1d0c6c480850e5a00146dd8b149c0b0ee46c48383055e1d0c02f86fd01d61cb41eb8da919f502161dc82b7000a001c0018df110e20e0c1568743038e1cbc39684a7010937c654f80050006001c15b86d7105e0b34167889f113a37c425786fd189e1b5428e88ab10da22bc1f78e038a9e1352700c2ab01e603e40a98dff8a3a06026fecde5117a379e0028003000e1b546f34dfb88c219e431b4df9804e008400380050006342c27488af07fa100c4198519088d37de15b83b9055e02ec6fa84af8e7e12ba6facc6109cd37c60038003000a354c3ff88490c3e188c00a88ab1bdf2d846e64d538772008401286191aa5379615b8ddf877200840128add1166376444f81cb03fe376e2f486de9bb3181c36f4dcf870630c26e5c5351b67129c31b48b78d1e095c45b4dad8d1a163c39a4da5856e351a6c2c25305091ae639a86b90e5d35d61c687349a530ea43bb882496e303ac0694b1584be075a257c7431b49092612484ae91cb061414644af848a0ea21dcc007000a000c257885f077213bc6ed47f18d4e0ec21dcc3b90fe122962c58dac87ff13dc5cc43b987fe228c1dc88a9114a0b146e547f187fe228c6e58007000a000c37186e10a0e142c2ff8607115e20cc45c8db3113d12be1ff86d711450ffe1dc88a9114a2394462836907fe12bc3f8888f0eee37e23f8c3ff1aea22740108023114a0ee445482b911ca23141b484af054602ec07a816306ce37646f288af0af222644498007000a005c001872118ba37e43f687f10f8e20ac4218c8f09e222f424685a1060e28dc3fe8cd919d512be1ff8d851bca22bc47288c50af20ee445488a506d235d444e805d004600843eb87d30f5e1fb427884e70176373c07a43ff9bca22bc47288c50af20ee445488a506d235d444e82b91132224c0118021002e13bc6948c8f117a147c45583ff0fa21f5c3e98a9f0f8a1ebc42187ed111204842738401095e089439080bb018e1da40798a3702c62c521ffc8a51bca35d444e83b9115234a447288c51b0a0da415c805d0046008415180bb01e6058c0c0814f07fe223c3bb8b7087ff0ee46f2805d1a52008c6ba889d0042229445482b911ca23141b482a3017603cc0c0814f02c603141508367115e323c45e851f115613bc6c285791132224c0038005002e000c38387210ff6317418d8b7106461fb43e3882b051a1004271818507fd373e0b18df7030136166e781531aea2274010802302ba36126e7c3b91bca35d444e805d00460084001818101ae361607a80f31a531bcc6e748e59bca35d444e82890772008c0108007000a000c6fa87fb1b9e3614472839101ae37ba47ec4b30d5d23961dc82891bca000c00380051bea1fec6e78d851aea227401180211bde239403f8003000e00146fa87fb077222a445282b9051223f40ab872f1a521cd2472cddf0fae1ebc1dc82891bca000c00380051bea1fec6e78d851aea2274011802101ae03d407984ef0a3e1be4455872d0e5e36ec2b688e49bbf0ee41448de50006001c0028df50ff6373c6c28d75113a008c0108ddf1bdf03d437980f29bbf373c00182890772017c02e80d711fa05746ef8def0e5d361602f805d0302054c0a78df11b0937e64528de51aea22741dc88a9057201740118021054602ec6fc80f499b30cbc66c4225865e0a3411283a88bcb07242f2478981521e226fcc1630302054c6fbc14f16e137d61dc88a91bca22bc64788bd000e001400186d50e0621b26eec6770ec134a602f805d000e001400183210636087c1ad86770d0e1cdc00a8d290ffd2dc61dc88a9114a0ae4003800500060eac5b883231bb937ce30a85de9be30c6c6f7c73706b537b610c83209a5328bc42f403d9a5200f26ddc6911b7537ae12b86389bd309841cd4de59b9e1b546f24a638432298a6f2cdcf1bca23143a08007000a000c43687030e021fec41c87f90b0e1cac397868d0d1e0e440424de5800e00140018de51bcf1bfc4364de58daa373a6f1c3331b99378610f831e86cf0ae41b380c7054533e61988cf8880316042004b7185720d7c5b84ddf914a0ee445482b9000e001400180bb01ae055c151815d06be377618d87fa9bb722941dc8b1f1151373e00380050006373c42f4db3804e00843108db29bb3008c010800301f203f40a880d69aeb000c0028007077222a46ba8b9f10bd35d645283b911520ae40038005000635d445786d510da2d9e19980ad0a9e14246804823815a13dc4118b669aeb229406083b911520ae4003800500061b544368333015a13dc6ba8b89051e15b43e187cb14922aac3d282a316ce037c1b4854102c623143a085b89b2b190c38743b9800e00140018d95117a0ee46e64b8f815a2e3a6ebc0e102ce0a926eac54f18450ee61dc8d9e9a9f14746a74ce98eae33a254cc19b153136ae30f8daa9b2b36540118007000a000c0128dcf11460cf414d82b705ea2c443fe4dd383aa177a6e8c1d50bcd373e45287e3857e351a19dc33b0ed61f8a594c75116511d9e27a86e487ff0ffc3b34dcd8daa21b26a7c3051a9d35d600380050006147428c881511560fbc6ba4dcb8dae22f263dcc7b1155) (ReplayFast.packedGroup 6 0xc6524079800601e2019c003006501f6001807c806b000c01a4037800600da46cc00311b1292e0018c248cbb000c32e4a458006319a462c003168522f60018ad29173000c55748b380062962033c00300cd22be0018a549153000c52248a58006296a020c0ad02d6017c0728d070efa0102451c09701262e3244fc13f02660c721bac2bb06e9227632185c6913308bc10e4893826a0f52417c58306da1c82247c5790b3d0ee6199870e848f0fc41f58a4a836713a424784e6810b06cc12385d080bb0ba41bb8c30802f065c1484007815a2a62002c61f0df9000e00b8007000a000c02e84f510bd017600b84f1115e001c0028003010a1b544368da10dfe2314381805d0ff5021600b83b9000e001400182f309ee2052011c68b1b6d005e0018007000a0ee40118017113a0bbc3fe82f310be021401047a18d0e1cb2012c7390e59005e0428007000a000c01183b9002e228c173885f05c6009237dc15701a5138635a85ba8617180c6b240278c2a2b8a00bc023010a0ee400380050006005c43882ed05d2217c012c7fd0043181c3734017873e02b414480d9004602140038005000600940ed819b0616005c41287cd1bc60a5200bc0ad09b200941cf8023051203640ed830b0de602b404280250336005c459839f00460a2406c81db0616001c001800507de20cc30b8b7110c61edc0138021089612ac27088b9099237dc45744e18336005c459808504da180c35781e30cc62c3a012c89f000e001400183b900460bc4452401780460ee400380050006005c178802480bf0cbc0ce8294802f001c0028003004a22f44578007000a000c3fe805f1152008c04283b905ce0bcc4178815015a05ac5e087a1105220f459d8833002e13842a7857910da23146ce873718c1138601180270042138c2d183fd0956110c37d8444802f001c00180050772008c179881505ce20bc0568085117a22bc02f88a902d61ff45e087a101be02f405f85f110aa20a4249819b1132224c00b8d99180213841f581b10ba522f6003800500061ff42f8805f1152008c04283b90dce22f417382f3105e2054056819b0be2009c0108007000a000c36a86f310da0ccc14a87c914ee2ef45458643106622e42648d7e9783066c5b8c7c5052112be192889a80bf008c1dc8007000a000c176802595ba217a011c0230772001c0028003004a017c4628383095e2f3c00283b907060ab43a18b710c2e075c12f872c96e31d0c1dc8383055e000c7028df0895f0ee4011805f118a0e0c15780250006377c45e8623095e313c6f8405f8dfe017a2a2c54503ad017e0428007000a000c43686d50dc6217a012c085000e001400180250bd2017c373885e962b046429c48ab843a18e22a2c25f1bd5017e01288ab0046021402f88af000a000c00386d7105e17a41f78b150ffa2dc44278aab0a8a13525b8c5e91b4d2c5645780050006001c6a98dab0ffe00542598def07de213c4078aa9880610822a2c54f1b99017e0028003000e1b5c41788ab1a9e20541f780ad1552001c00180051a9e205436b882f015a0fbc6d180151532227c6a98def0ffd00964558023010a001c002800318f622f436b882f004a1ff4304805f07de2c544578d4f102a02b426c8a9f0a892c5601183ef0006001400386d510da1b5c41780250ffa066c304854f180115163db8809104229dc68b405f8006001400380230daa21b401283b900be151445987030ff60ddc57282ad03a60a0c58a87431b3d2c5600186fd07ae05445b84545800e001400183b90b9a151436a886d0e061bfc3fd88c506ee1cb458a82ac804b0ee40108007000a000c0128d531b56080c3ff801504ca17bc2a286d510da190c37f8b61118a21241c188631781345e0cd8007000a000c6788d170c8222cc41c867519da177c1fe81ad0842078c25582650d9936a62ff86e68047001c002800300462296452885e979f36ec42f48a782d6037a452c0850dc51d362f486e68047001c00280031b9a008c4578d9f0e82017438188a680bb0ee41c6872d055a1cbc12f88a48047001400180070dae20bc1dc88a9004600842cc8de7118a37e444e805d0a3e1d3445580f307de033c36a886d0666153c611881f10fa365438188b90ff61cfc6d48bce9bf3379c46280050006001c36b882f077222a404280ad02d6367415780bb01be1e8454f8df79b9a37d62a78ce49be32b2c3974d9d87720d741c68c8b114d017602e8023004236726f2c7390e5d36ee04283b90dce2b7430388b31862227a6c4c56f09cd1d361dc805d01d606040a982ae8a8b001c00280030e9a1d0c6cf886c810b0adc1dc8007000a000c6f288bd0dae20bc04288551b1223142a2881505a60b3c44f88711aa636ac3ff8015186606b4156870706ee1fea2a2cd89118a021442a88291bca22f41dc8dbb1be20ddc2a24df1800a000c00382b70dae20bc1dc805d0046008445482cd113e38046f84dbb800a000c00382b70dae20bc1dc82af055a02ec0d68d0b115e353c45482cd113e354c3ff8df91866187c45c4d89810a20a40028003000e0adc6f288bd0dae20bc6c488a9059a0b3c44f889d1aa61ffc6fa8df71b76188c4194df5877201740118021072a37c415580f31bfe03e26f8c05f004200940fc81ff0c3e36126ddc5ef07720abc15680bb035a100c1d24d89810a20a415b8de5117a)) (q (ReplayFast.packedGroup 6 0x2b7449c4091810e24f402c892d0bd622740c98643012624a404a809100ea01cc03b8dbb124207a411586d70de607740a38203177a2432115c093125214245da893883d3024c4948087127a016449685eb0c8636ec49085c507d2227404b809108960774513893883bb01d403980770c461b5c6f1890c810f2d7452e405b8a2a2b7202cc0931252077449c80591242016c30d890d05be021a02dc1dd00b224843f9894101b22f6402d41dd9736024c494850900b224840ee87f3128224c434381e91272185c2ee822b121a2e2c48a891101820a9440e8ba084571fcc4a089310d0e016449081e91272185c2ee83fd05a6066c0568093125214241488aa70f86153c583893d09c615b45fa41e98fe625044988687012624a402c892101b21b7416b805b010f184c5ce405b8126025c048805b0bba103c29283f9089501660ee87f31282016402d841d0b5e19cc49a862d1272202c48e8087121a18643b68661126201dc34386370bba05361f28414810f024c494816b0966144c043889705b200ec1368d7103d21ef43b987b90f4a203c3f7886501ca33cc21388c71a5a1ac4357812707da08ac126814c901718b449c880b0fe625043a187a11261202e3f9894106fa24643b6870312791db652e862d8b5e1db436e841d0ce6202c31680931252144c3f9894116d6245448886e2901716bc5c28be28ce716bc3f989410b0624e433987470edb247416e8be28ce71fcc4a08583127219f42d780931252144c04b80950da2185448682df0dcd16be3f989410c0a180449c89350b071cfc2d741dd8fe625040d68583124207742f486011812177a0eecb2d122a244404989290b06248428981ad1722177c0ee86110dca24e20eec093125224d45968915122207745fb45cb8eda19ca0eec9351016219404989290b06248425981ad1722179c1fe85df0a261864486803b084e202442481dd17ce1d2a0eec1ad0bbe186448680931252248425986b103ba172a405c0931252160c49084b3035a2e442f383fd0bbe2cb448a89110a26202c2138a8f00762f1c49c4b918fe62f644a04b2d8fe625045ec858312422cb449c8b8b121a00ec30487f312822f4c48e80931252144c0d685e70bbe0ff43088935096635c4213856d10162fd4432893d0c862e426e7c383168d2cb63f98941165a160c490860517c52e765478934965b0adc16f82dd121a373c48e4583835a2e7449c858316592fde547893897430ff42744911857a0b2c5d08910973b1fcc5ce8940965b1fcc4a08b2d12722e7630b8bd90bbd2cb63f98941104e24d40498929151f14546d448278cfa2cb23f9c07700ea01cc5fb8147104e24e404989291a0a24245dc8bf7104e24e4547891d00b217a4303890d06022e743f94bf78db22fda5d5cbab0e4135c6304803b05b205ac13684b30b4620fc42087b910162f840f58cf30b862df25edcd7f1ae21122547ca8f1bd617a441389390c0e17b42ff890d125a24d45ed8ae2973b2e740d44deb904e301a6f3c1ab03212f9e32189350c222f9a685c4f11a15355e16d8b10979b191c3c04bb7858217c40da85d110ba1f646da4b9d812a0244101818b04012d961018201031606a2569c2c501262c944944a8f922a024c49488271272228e1628b24904f1bfc3a5c6d51279160e5b28b8481271d2c49e85831739015e049809100ae03f407d809f016d169e1338ad28b07209c2d3874112721d2448e8745126a160c36f85e90be61834496890d163e368c48a48278b4e1d0427a89388b4f160c2d3851d0a3624e44908827154624d2413c5830b4e147449c84ef1bb62f322d7c097012a19f45db4583951e25042c1890909ee16bc49c8b9f104e1b8a2d7ca8f1282160c3a5893d00ea01cc03b85af11462f46380892495fb0b0c056833314da355a547c74b17ed1f963dc81ea8b071d2c49e858312721d045ce4583921213dc2c182dd0596247448a875b126a1f9436f458395fa242205fc0bf0b06139a3f2c095012217a42f9860d17a11d2e547874b12721d3c3f24d5786d229ca5adc4630a692a3e2d384ef16b61b5449c8d57151e242428d8921178624c432689349aaf1b5449c8b5b12621934516893496b729742d384ef16b51f9649a85ff0fca355a6f1c19b028d1fc63f885a283e70ad40f982ae9bbf045c18f4d358c8624d225bcd35096d373608b853c9b77153c2828c949797025c04a8bca96df02540498b6e9b6f0aec44d4dab909220a26d3c0d701e9368e04a809103960bbc100466d86e219b43904da181fa03ec04f80d69aaf355c4908d9f8c0a30126abcd571b3b17a46024d57812e024402d844908960f841fc4d53889235c42254d5184fe1b2a430c35711510d1e10d863c868b0d141a380668edb1db44304a618c5e08f4530865c9a9f086418c82610c71345e58384e29a0f0d04087814099eb148c0228444996314046684ca5890e04fc0334c7b8c2a319e0e485de98c3103c2f14c25870e1cba607c73d179f1a4c1c2872c978324540058009001a21ba5cbc9c9136e30744d14b8d89921d6c2df4b71881e00da58cc66316312d6627880af16762bdc26b48159212002c006800910292d0e15c82a0891f12c42a6848e967705a42a885a0961f2e5c5ac4ad384d61e0a001c0031aad2abe0018d509533000c67a4a5b800632c203dc00300f529660018c0e94ab) (ReplayFast.packedGroup 6 0xc941af8c8b1182256c4ba8c450086060409a80f89253015c10c865c8f13015c2b689c9131a05542c8815b13ce1e24384895b136e03dc32e831b0426214e09d835a853f128c24c849f08822354242863681bf1b5449089fd053e037c39686771409059e1788321031e075a06fc6d513e61b5c4c686dd1252144c0b3894101be27241be838510a5037e4a0835d073e0c944db838f123a1a0c395856d0b1e127c4f380df0a86256c44a8a0513b208cc30e8c4f050231fa0b3c6d5140a1b7436a89f31252144c36b898d161a19dc0b0892d123a30641c28167139124b62b686d70daa26342c7849f13ce18dc2a18641112a24b20b3cb0d02c215b433b839f05720e5c04182590c72190444d89750c3e305c0b38c1e92531b541ca8393071a214e48e89b70d061cac2c786f38e12279a14fc6d5124227cc36b898d13fa282c49c829f134624d453686f307060e3449446f38daa27f449089f3141624e414f89a3126a29b41918a5d0dae2634396872f0cc61a34379891d03ae057c62382af136e0bb4429493585e224d4396872f055a0abc346815f112d24d652e86d50dae26341ae839507060e3448e89c9136e1a343958c8b0ada256c49e893494db1b544fe892113e6282c49c829f13461b5c4c6897514da0d741c1838d139226dc1668a7191a22b5c66d4a6d8daa1b5c4c68975033624e44fe892113e6282c14f89a314ba17ac396872f0cc61a34379891d035a057c2e882af10aa0adc3e2828c94bb0e4c3e7429f8daa1b5c14f898c92830e1c1c8892993920c944db4853864a27223ecc68d0e551f3e347872c853f17ac278829f0e5e1cac1ae866304c21a3448e8387072227244db80df064a256c4608975189e276420183ef0966214c2e7429f89e217ac2b6893d13b21f3c20484070fb21f243ea882d12522e64273835d053e256c3968c4f0cc61a3c3468975123a066c5388155051a2724191830507a51f662b6893d13b213c42f5893b117e29dc3b986310fb22e64273895b1456313c2e889750576066c69e8bbc8fb313c449d88bf105220c454f87d912520d7439686630d1e1a342e8891d0286164443989e70a863442494c93b11fe22fc5488695057624a23e7cbeb09c6198c41688310e5a18c43ec835d0f9e1a54494c92912e924f627885eb08060fbc2598d2316bd24e636a8a04925b27640b3c87112b6313c6db897481bf0ae427880c1015a05ac539816701bd24a6627895a92431b544fe8741124224a43958261125a24743468a04926b313c4ec492d8e8224a4395866306ba1b5436b898d0dba0e1c1ca815d02a60e444e48513136e0ae4192892d1b92256a498ca6d14e524b628e85b90b7a150449689d9080613cc2f783ef0b9e2ecc26a492d899231145058a7112e924a636a858b02c2161c48e89e7071e1c244db49218daa1d04396872f0b16163448e868f1409247602b800b001a00244364789857224ec47f80c1015a13dc438870917320c8c19889b7105220c418d8a9f0f8a03fc26c8bb10f12091a379c0570ada1b544fe82ad056a0bc437986f105e625d4022895b159617c4658801113b2246620d8915888e112423e83f892230574541490d8e821caa484c043040522760218200912f097c16cc05705b10dd632183748a030b4c44e40e38a02038a34bc289112d1a5615e8a728acf1a5404186968ac7158c031856691630b346b0489d8c122e3a123c01d048d038e16080e2913300bc6be40db89ee036a44bc71d199506c601681b090e30af45c4416d811605b2405c8b119b912be16684ae8fff0b3466c47f3894e328a3b6c68118f51d2e34385e68df70ba46dc467384ae340a0c6c18d113118b602b800b001200343ff45af80ae002c004800d10e116a659785148b07028c37d451580ae0024006800b11b1144e4d186d51341109e4b981cb13f50c2e02b8ad885b3002c54c40959a16284a049c7a7104901de199807585720a32039c38d0559016e3348d1a80b30da45a1405780b61b5c3f9894100b6025439b893d012624a42a7873f126a14543a1891d05b20164484807500e601dc0a3805707720c1c43e830b121902563f9894100b6144c2c1892d084e025430e8921127a0b640498dbb1251144e213893d126a016c28a807700ea01cc289814705b2016448480931252015c2a78305060e247448683b90336180c3b8451585b2016c02c8909012624a4277851f1242153c3008b528a271b5c02d44278daa016a16cc05b084e0b643a5442780b61fcc4a087370e7e34d449e405b80b6301a1f6c21b0c71016e02d893900b224243f989410bd217b42ff8607125a24d44868da30e8e2454569891c80b724e43f98941180e17a42ff8b0f00b5093654f84d48123070c1564087801e02da02dc095126901660488323049a021c49e87f31282024c4948059125a016c49c870312322dbc48e8333173502461268087127a0b640498929012229dc43f854f0e1d0b663f989410c862f2c49a424d80b21fcc4a080931252093439c8737142e24e428a86de849b016449687f31282024c494807500e601dc49e805b12721d0c48e86d7028e08ae1678b6683d314cc18d41dd8cee1d1c04bc37d0e59024604889350fe625042d48091126a1fcc4a081dd0e7e2f2c04a85e90c3a2e8c2e240958fe6250404b80950da219dc59e41dd812624a42848059125a)))) (q (q (q (ReplayFast.packedGroup 6 0x262c5d086c312f228645f186e08c17124c548410382061b0c0818ba112f2036c4c58a1901b6262c3058b131309040e06d898b0c1626140818a5113122dbc395873b144e260a305ccc90c152e861ca8393028d182e0818afb1312036c4c581030e561cec6c889828207182c1ca83830726051c081869117ce036c4c586df0dc232fc571861b16eb13fc4bf41038206289606d898b144a3012305c97916ea1cac06d898b020626245f6898517421cac06d898b0e920e1c1c2814716ce1b7c2f4860b0bba10444bf4bed81b6262c2f98a2f0dbe28643a48b6696eb09845ba8bec97ef05ec2de4bed81b6262c5d0ca191a8d040e5d0810296cf036c4704103931a2d9c06d898b0e561d1c4bc8a190e8a040a5f3c5e901b6262c2ee8ae30822257c307897e97cb1a0c3954be381b6262c2f485ed178e26125edc6210da52e8633b89868d870e1c1c281468b572e8436185ab1a1a1c6a2d5c057149616ac5e5c27d07b11b0e5d086c30e36155c38289808d87015c45e871702f216ec36183d897430d0c450492d82ba029206dc6d70daa26344c380db125a26245868b9c96bb2f6c02b81f500892d1e1838c729527125468c436f86de2a4a496c6a10dae261c36a898d0e061bfc380897b131e26044968391071e051c3468a4308c218dc24388d4925b1b5c36a898d0e02260437f898f0e0625ec06d89870e6a37046d6892d028d2b4e0658078949b0bb445b40db8dae1b544c6898701b624b425381470dfe263c2c88b5c925b1a3c5ce48b782be058415748a18e0e25ea14fc0570b5a05e452286ce81bf071c5a340db8dae1b544c68b9d0dae261c36a898d053e1cfc3968161114225fc45b86410ca2193c49680db028e306456940db8dae2e844c186d5131a13c430e873f179615b4041858f18fe037c140887d1102313c421894501b61682496c0570c3a058439f8ba10dae261c1be8385028e128c24c8c7f0fe60eec13f80130dfa0fe428f8cf4916f058436b89870c6e18e424f8259028d228636b829f0e7e1cb43258985179615b444a464b8c222f1a14fc6d71742260c5e5856d13120a7c4bf83ef0a0a120666a8bac853f1b5c36a898d053e0584240858f16b9120636b86d5131a051c1c78ad2853f1b5c5d0872d0e861ba4375897d116e1b5c4c489850bd61b544c3829f13062f2c2b6898d1142234c49684f10c6e2354240848508820ff45f584e30cd220a44158879107e192c2cf85a11676059465748b78daa1b5c4c3872d0dd21bac14f87431742260c5e5856d131a177c2ee83fd09e2138c41488790e0629344bd8591116e051a5ecc1c503fd2f4e0e985de97971b5c36a898d0a9e2e844c14bc782c2177c2ee8bbb89460c2a5d9c05708c6116c087811700ce298403d4ba18dae1b544c68ba1131e161c5ae4ba3839e06425d0c6d70daa1bfc4c64b9d8dfe263a5c8cb9113112e6e2318414972319d44c34b8f80ae1874264851919d216d41828303008a2e2e6bf844907c22d025c4c3ef080617bc5814b8589e632525bbc61d16ed2dd61c38b7496ef14642204b75828e2dbe346898696cf0e345694b5d8e0226025a9c4f10ade167a59ec2b916ed2cbe4d98963135e245c4c888db06e92cb60cd896292c30ae41668960961f05741cb4b058a7e14d40998118925b2d3c3c4892d08812b66030856a95a71c0c4bd4a998c8626ca547c0a3023129b602b872f12221caa526c0df0c86250638089e2926b18041f7850516e924862f785eb13a91c8e02b8009155d06c612c863e81bf1c044c083b9137902662a7854913b9005e36a86d713fa263445f88ff127624844f980df0e861cfc37486eb1392282c00b809913ce06c439189d883631b5449080df0e7e27f400b89f30dd21bac3a189c9141602644f387e50d461b5c220844b03621274496c3e5083506c64e489f3131a14fc29a8541026615ac24381b1094a18dc50247f1842a0c620d8c3fd13fa17ac20d83db0362206c54685cf17ca28120d8c4f1007217ac49d88ff117e339426b8c231a22256c0578247008625d413682cd03d61ed45468b070ba6138c249857b03611f963c4853f0a6a04cc3c8c47f0ad51e2624a8475099d1c8e27885eb08060fbc259842117f6202440385410aa215344248a9f0a6a172426c844d032e0674054879114991a8e5a7853f0a6a04cc241856a81331b542f586d7131a150c04c84f10ade22546cc89d912b61a8c40d8821153e2c1c53b883d1b1216842cf80bb02c612ac622844112ea0fa45dd46a39b32256c5ac84f1127623fc6118d1107d2091c22384410072010c25589750b3e09b416687e5107d02662a185eb127623fc1fe84f10ade2d645f584e3105220ac4248a9f107e308c688859f048e1a8c2e340178e7e1d0c37586ed0dd21c9c391856d0daa282c2f589c913e61b5c4c684f1127a27643c480bb02be139c414882d106220ac4248a9f0f8a1dcc3d38777107e2cec453895b125a005c04c8163030204dc2d0812d0636134c4db85c5064a1fc2496c2b9059a268c4ba82ad0086071c659891c8133005c0538c7301fa25d401c8b04802f057c278893b11fe22fc26b84d9002e017c2a1854d07d6279c5f687810b1e25d43b1891d0132035c460c1c70559229e05682cf114d1e2636a8a050daa1b5c4c689f31392282c2b686dd055e144c49e89d9053e1e2448e8929136e) (ReplayFast.packedGroup 6 0x327c5024ea9977227ca753c3f707f6004446e4439887211f41fd4ea5833e090274ec25d1d0f08540c84e63871e0e440054de79d0e398c00983f9169e0fdc03283470a6a0584005830b042a0e3c74e86231cea1b646f34ea3991a2812750cdef0dc13a7e189853c9d3b0d1c74dc5e91cd13a664bb8d5713953a5e5738e958e0e26da749c26104b218e2743c01307f22d3c0318e869d231d6c3674e699cd213d45014e879d0e3a3e0b081590a6d3a1e0078e869d1b0e541c9800a9d173a2c6658ad0825f04bc08c4e8b999626da09ac0f901f604d405b4e89999626c2731ce6301022d3c007801307f2018c743c1190a7914ee2c7853a9d0b17244c3819b12dd3a0e37f8a049d0318741fb4e7f8dbe284273ec8ff127627f44ba89a3010a263273dca130af227ca733c93f120625dc4ff898f06ea2692731ce671cc62d3c1a38e769cf313c44fa4e778daa39d65028e738dfe281a738c57913e139be4fa84fb1421399e5a783470a6a16147364d7792aa35dc7334e6d8bd239ae50a8e698dbe280a732cc8d1cc9399e3e886df13421a544ac4e6590921712731c58f1cc32d3c29a4e5f869a019a72ec2b7057e0ac45e0487390e60a8272dc06708b6295272cc25d0735395e0ab80a301ad3956031806506b1394e0cd82cd03cd2b5616b8ad49c3f002c70f4e5184e6393e1bf83d69c9b09fc30a82009c930194265849b092a3922725c8b306aa15742ab888506ee04541e883d505d605fa724c637140d391e33c867b0e4539161f9844508ea0f9a5ecc1a117b12cc62648b309c87068c14d403d82d205ac01e4e41969e111271fc0ad128d38f60ad8321024e08c410f4e3b85d60aca012c6850049373e0e38dce9c730e4c1ca800c9c6f071c1594e358b1604aa719c27303f1346e3488d1a9c630e54717c0cf056537ce33e8df29c5b118c31b43ab86660eaa715c2ef009203d2714c8970bc51b9e16a86e69c4f0ba45624e2586ee0c6a711c8b90e35388612986ce9c3f002400688449c3b129c0b082610015386e1c0830b05c20dfc39182b09c331a2c34487229c2f19fc34087229c2b1b4436482390501384e33e87470e6138461ca873485c70b8c6184e0f8d0e20e2706c009006d382e10081ff046a0a12704c2e31181381e24b84149c0b142c3734e0183a60e4c1564dff8d221a4c3914be7809203ea453c58917cd0cee3c680c1176221c42a785510a9a229c0ce833a9bfb09441414df985d62b921a8cc190e5a1a0c391434f86a20d3c0334df78a7214d4087845b00cd2b5e1d48ad7051937c617982f1008931961a58c649bdf37bc4a582c5128d37be16e82cb1325357e2df8d5f0b6933562a183ef19aa2d4a696c26d1a5933362ef8ccd0bc5085e10b800a9bd7186c20a4de38d261cb26e4c6c50b7136e61a0833f00cd36de1a6834b00cd368e1c680730e6a0ad41778aca9aff0ddc1564d7d841e0c626b8c72d0e5e096c25380089ac30c5c63d4d3d8bda181c4b64d358c0e25d2430c9f10a86279202bc05710c1298602b8a60994b015c652400380ae000a557c057155d296e02b8a5a94ab015c52a400b80ae002a004c0570011003602b800c984f015c6134a4b80ae292a32ec0570cb9291602b8a44918b015c46248bd80ae22f25a2c057168922e602b88b89167015c459404580ae0112023c057008d2a0e02b8a8280cf015c03348af80ae22ba454c0571151229602b88a49a57015c18c831b0426043c0334d2780ae1cf41be872d0e360c6418d872f04b6129c093852f0012046a691c6130cfe346e20885e09a33015c16c8009001a002c01b85e09a1b08ec0d4420780ae00341034c1180ae163c2c88c109a071ffc3b44cf58e5a225c15a4c6b858a1b82488c5b90b7a11fc266434580ae0d123f0c23f047a0a6a25bc59f1a4e12da359c0570c2e1114220851f0089138602b88a90c71124635984e08447015c0068222844f015c15885e31222177a0a5c133151d049e0b08c6a810b0aec0da85f1033617244238851151a29243df87cd0ba2174c15082a5010a078c14682910922052c11383a1024e1e2c3f04cf38022003c1fc80650351339627c8b5e975719945d58c3299bb0da43904cdb99b6284c38089e899b71bfc38289e699b3282c37f8a0c999327943828a10996318f431b825b0439328e1358d2a992b015c0058009001a1fea63dc2590439302642d87af09f215e45af400586061d5c0024c07893a0f942324bed8026117c10f4be780ae116c0338559021214e25f1c6190bbd2e46349873496df17b45dc4a8f82ae2a3a4bcc10f063d040e08180db09ea262a44ec6211139228616589788207036c4c586df02062dbc2ff8b9113091ca60b081590a71040e45080db13161b7c39481031a1a2632081c10317392dbe06d8a9195ba262a450c0db13161b7c37187290bd22a4447080db1316177c2ee825d092e051c450838115c632fa450c103131e036c4c5897914320dec4504a9181b6262c37186df0bd21b2436683c3143232fc4bc8ae311c32b744c2472981b6262c2ff89888207261c06d898b02062a442c588e10e522dbc6ed8bc696df040c548849f0e5218dc06d858b11c22dbc4bc838d12f61c0c5f1898c96df040c548858f1302036c4c5858b11c22dbc50c837d0e1225ea5f1c0db131619345d0ca170dbd2dbe06d86e313152a46081872901b6)) (q (ReplayFast.packedGroup 6 0xfdc31181aa9afb1cfc60c486d83d239d23f8c1e91e922a7446e86d50fe23b046be8f548fe333bc6e687871cea163c41c87f1001507a60f48a9d169e3d620f4cf49153a237436a81e91eb614d20f4ce8111ba2a7461f8f4907d217a40f48c631eae21b20f4c8dd153a30fc0f48dcd1d293a067408f4894d31cfc5344f5b88ee34aa7acc53d062a18f27abc591022e298c7694f558a6a14e423b810f00cd3b466778ed09ea700cc01a82b7057e0acc4374f51822a0c827a7c4a3094e179a654ce87039e002a107c20f0321098e397872d0b1e32a434c41f183e2098a793c84f15563c9a76aced512e93d3603d807d00f23b327a5c21b0641380e4ce836913852fce5a086d71e9121fe75185c514ee21fc502870f0a9e0c42436c01510da21a432184f117e6380a7a4c5e9153a2d3c6e68e9b068e301442f4f47822a162429b4e879d0e002a7a2c34700fa3bfe31b8f1f0d392a7677f86d51539034e79880d29d2b01ec03e80791e31357e0e982ac99f725dc4c78f4513952a7654e8eff07ee188c7a38e8b1e8e3bfc1fb86170c4618741fc8063169e2d0454e88dd19f6357c6b38e950e0e2cba6afc2ed1e9133ee77f83f70c2e188c30e843b07f2018c5a7843916822a7446e8bc91abe33ec7a4c2af151e14f27a3c6d71dfd359e5738a129abf28140978d5e97933c7c6e58bc89abf26e44ff8a0d12ee272c6b389a499f71bdc1798d5e953b33ec54e4e558c2e0fda67dc6d51dfd2cbe597897a953b237477f8c6307d217a41fc83f700c6019430e8623153a1d0c36b872f0e5a39542c88cfb07a20f54182817e953b318c54e8f438dae2cb67a18b2d180226b27a1cf430e0625d44c6819b180313c46004a9d98c63cd436b8a9c9e8b190c2574a9d9e86153c4ba89c9131a066c54e88d09e871c0c4f94f4193da153c5024421939e26a44db89ad135e10844d94f219e4227f2631c74118c52f764fe8a0b13e62f744ec4f3f819e1c8a79ec2b701f51b1e36383d69e770b6439182b29e731c1c4d94f37814600ca435c80f10d53cd64db854f13593cc60af8f309e6739c45084f3182ae14da797c6ff136d372e2308dca9e5b09c41204ac9806600d45644db388c236ca795c98f05a2272a787cedb0b123c3c29c4edb88c2161429a4cd78c72225c76d869c955327dc4e98cd71551303629c853d0b1e3032550c4f509ee2562210c4b30806380c55084209e3700240868f1a9e5319dc3984c6d826231b2793ca051c0627b2449c13b11253c9658f89989e470f441ea830118753a8628a8ca711b12d5e7508a111342271c5ab89589dff3bfc74d409f813e00ca77fcb41169e3bfc29a4f218a9e27aa78fc63704b618f278ec2bf05ae251a78dcf0900cd3c6648e86ff1c3d3c5e1068f1700f53bfe5a083f9169e018c0328efe996b1a3c65a4f178382064278ac98d16e6256a789c19f03213c4615b83d69e1f01fc34e8ef89e1b1c3c3818a989e171c0c4d94f098d1e083431c4f07822601e2782c9b51d6f1c0c5074aaf955e071c15682b505de3ada781c6930392179a3eec7dd061d085e10b86389e03084431e4eff8a7a325c0078cb09df304240898ef900cd028629a80a10a793be667e80789def27f45af89d89de70abc1568033039a1c8a050c15b01412abe0048aaf05b20ad276fc4830a693b560cd898c9d5f002408c48dd9d5e3bcc76a8edf07c63be446e848307f618743118ef71ced3bf62c284a89def004c1c7837d1dee0a1c29f8133062e0c4c03382410dae069a77dc25904a609026f0c3891bc13be67578ef31d363b561f1863d1d2628d418b853f02c23b5277bc38f0b1e003277ac2130c792f565068bd514253b7e0b08ede9de72d0446e4ef19d26084c777c6390c7a118434e4eed862e14fa775c52d0c6e129c34e4af385922bca733c01108c6399a774c9f5131e272c6cc895c9dcf15640334ee5942a1b7c76543bd877a0efc2de4edb832201ea5fbc74917ed3b56253800c9d5f3abc46e8edb0a5a3b540b08b4100261fcc0064e2184c23882771c00d1d67002c7594ee189f627ca76fc08102b2303429f4edd84fa3ac276dc8dd16822d3c0088e679cce14fa76ccc05141d399e09981590231288e7338a0c91bb23745118b4f0c7a0c5c29e4de78c3a185c34e4c7998f2002246ecde711ba288a76bca111d1f1bfc50748dd969e3a3c76a88dd0fe614d246ecb4f11b93b5613086369d8329ec76085349da7002424f8dcc9da3373441c4ecf93ee19945004ecd8d36145262fc3bf18bd3b2e4da8ec98e0e2842763cd09136d3b1627989da9d87020c1cb4ec1981a0f8c03e4b2d965a25ea75fc9a5057e263a75ec40316053ae615f899c9d6f028c0694d77866622c2511cb4f1d5e3ae474f86e91d5e2d3c75c8e9f0db2288c6f3835d07d217a475e8ebf06ee3adc3a983c5020614f46268e57142a35dc07b843b0a413afe29a8e9f0e4e3a3c3af85851d693af67578b4f1d723a7c3a78e6c9d3f3a7c38d4eb99446379c75c8e749ba318646e84ebb8012005275ccb4f1d1e290475a4a239d5e0de41c783891cea1b6436a8103143217a475c4a199432268415c89c6943328645114eb98dc2280a75bc3bf07661c6a46ec53d001a002446e83f89d6b0034759c00910713ac63a886ce9d5f327c36a8e9a9d5b281c097c70713610286050812e9d5701fc0418594993f) (ReplayFast.packedGroup 6 0x1d6c1a783d09ddb131c7b74e658426377c0cf885e842337ec005867b042d067e0cf82110481392e180817b07b1352e2318232976f1c0c4d7492d88b60d1a434c45b027a019a3ffc54f10d11a5e71d892d001119be2318dfb146a0fd2315c10f0a7d02166ce80851a963a3a042cd9d010a280a268c8b304fa392a042c62b1d1e07a47ba8d9d010a1d4445c86d90e3637ec4c588b30aae1a5c73240859b3a02147bf44b78db2262a042c62b1b3a3a3c7c381e91eea1c3420e86a1061a1b644c584b709a227c40428e5f02c20e246fd820689a316242c28f84896f3674747862b03d23dd436c898b061a3e1c386841d0d423da44f880851dda397a042c9731a62066c4e389fb126e22ec4d08e55010a06d45db8b4307e219bc3e887d70f8a210c14887ff09a6134425b4f878ada3da47994e659cca26d2716ca5b1c5a217a776c38b0712081c23086791dda18ea7c2ca35040d39967c08e649f0719bc20485ce9d1f36747474f8186f20dec1034f7f8e0e26d27bec38b0712081a7bdc03f03d53de66dc8d2a9eef022c04683ae844700241114f758c9a116c262855b0911397e6958c651cbd3dce2f48c40853f19ec13b8379053e0f527b8cc6511653dbe32781e91edd11c623885c49edf193c22d855509113db6017802d0ba53dae4598df69ed319342ab874f09921c6c59685b5026e146c29c8535029e116c45c817c9ecf116c2444f658eb63d8e0bd8b309ec30d0c38d4f5d829e3d5e096817c9e7b162429c40bd817a2262777c0cd006507362a28f3d039a3bba7a1c1330a7d26564bf82bf13293d0608685389e7b063c2a24f2d85aa0b7c4a24f279b723892773c633063d3b963ae83d89cab39545084ed988ce3732769ced314f52f962c78be49da3100c4ec4ecf8d061b3a760c38b0712002a745ce9302c2081a736c46307ce18dc2528efe9cd30d1c10d819108c218e412f869c88af14e429a810f08ae019a71dc11714f635a418d853f151e04fc23c856a992f0454001cd6900052d5e19f8c47041d000e001831a965b16ec21f85b8947b28f403e42078012081a56ccdf7151f15547734a359d26237633d89288d7b0ddc71d443d86f23cb221cc45d001909be0328ad884c70c6c18f8259043d07c611d835a83d307a424181f1192e23740f8826304de310c74d43f5801a045429f426f83d209bc2ab83f50bd23b921fac1e904de3b04459426f9d9e17a45738ed883e307c436a843c83e307a4131843d11ba28e45a781e909060fe4131843d0a7e157400885e903e20464040826f1dfe39a2137cb4f03d2120c1fc8263087a14fc008855d03e204640a7807f0aae285454788b3002623742f48e6d146a293c35e82311d162cb20f8cb4f03d2120c1fc8263087a14fc459843907ea23741a58ef5022a2d5c31385670952003413781f096af2d3c0f48483087a22cc77a855707f615041f485e90c421b6450a8ed0810b23ec49b89fb010a25ca21ec26311ba10f45ab8c630d452d5e79381e9090610f45ab83f900222d3c13186a30a7e156408c80811dfe3ab2793c1e909062d3c13186a30ab2019c77a8e74887b07a424183f900220fec21e843b169e098c2f486a30a7e15647678a8f0232053c78286df0dc23cf45504ec1969e3b02768cb511d093b3e0f48483169e098c351855900ce3b0677a8e9a9d4f1c0c4da4e8b8dbe3cca732cdb9042630fc0d3827d1b72090264bc61707f53036118863c913f36e418e426384c61b5444f88dd04c6318c0f4852f090615041f485e90ad604fc1fd862306363d0a44fc2630daa303413181e90906237464b8eab07f20fec2b580130c46185c0308eeb043e227c7324c9783d214b45a08ed11551303613181e909062d5e30e83fa90ff163c2c88de30019021604289a084c73a6c13181e90a5a120c2f48a4f1b663c7c554800d0b2221fc7724b2d996201842f48b950cea1b641ea83fb016e10ec21e862101ea075c15a8b5690ff084c033813f024d098e5a081e983d20f8c76086d504c614d2069c2f301a5098e0f483e307ee3b0400888dd07d217a443f826318c6303431186d71e822cb2606cc0d1d9e325a131c87f1e4e07a41f183f71d82098c7ab8ea70c461b5c7454f5784c60f8c00884391d4e10ec29e8c97025a1ba42df4ea780fe3a9a131c5e91552399431182629ccb1b5c74442638c32098a554c5850b12003243fcf5703d20f8c29e810f0f0e3c9c1fb8ec111ba0fa42f48f5d0b1e003443f86230c32273c5028e6510122aa4188487f87d217a443f86291ebf1ba46f1487f87e6019c43f820b18a53d760f483e307ee39d27adc6e907a13d5e0f483e307ee23747608c631ce93d5618c824f07a13d264e9896f130e25544a680069e5b09dc1ea4f279d821b547968ec10c3a07a41f183f70c3e0fa42f486d7139e3c9c7424f2d9d821b547964ea79d4e14f24a6c4f309ee2532796c1e90b1216140068ec107c623746318ed19e3e39d26e4cdc90b6d3b3e03183fa9d8307a41f183f71d353a061998ba89cc30cfc1058f2c9cab26841b489c699df3ae44c341f1841607c41204bf3858a0b244b24a9d845a0c62436c20b06311fc624c84a70d9d0fde3c38dcb1e3e00320f4ce611e921b540f4426393ee281c4e989ed1d9e302458041e9953a1fc40f48cef0f0e3d245f988dd1da221b42c7800b1afa395437482630476))) (q (q (ReplayFast.packedGroup 6 0x1caa238c46f08e13c4625284a107ce01f2612c74918493c3e76e8a8f0a69320e3468c829e032a3c4538534842f085c78d807a9dbb118411947ab8e5e09843d54eaf88c2235274fcf3b019e07ca74dc15302ba03ea6c6c0090016363217ac2f503420a6a532c45b14c939c61c283871239399613c83ce82a305441574e5f890e14d2724cd6d131938ce1c88e3b00f104b60a7812d1d5d372e0a983969a0f14bc6b446b99a0e367402f86b91822280c51a8a45021e298a35cc05f0d72367402f8d07071e0e441038dcb17c938862308b2d1e86290a6e5c05f1b3a341c1c78391040e1b046fd8a029a0f367402f8a571a0e33d40128c109a0f367402f8a571a0e30445018d618c9a3a4a683c05f19eb280c5f8c7390cdd2e96342872c965b29146fd4a579b3a3c12455c393040d0d461c6835119e922961c9872c8f570e5448e4727871e296c03d466f8cee1caa1fbc46307ed0d2e38787031e6909163938d610a7d02163188be10cd2174412286aa80bf017c042834a887f10fc07e409d8152091a042c05f010a284433786250c4e027459686d912ba263c2f48ba4813b017c0428a110cde28344e589ff0db22fc202fc8ab140622ac337805f1efe22a42ae88a480bf017c0f488ab010a38cc3378627013a1eac7bf49798b8e091c2e247ab9e46118c791845b0f55017e02f8085115619bc312875f1d363b747bf409d810a22ac724866e80bf22ac4fd8085141238cc4c5809d0cde25e4454811f0c82155c2cc8959126e23ec45d870d0bd214a4550805f138e0d5c74f405f815a1d941f8866500be20a442a8863017e30cc355824504d61e047c1878a80bf0b3c0568a9f0f8a35b402f855292f319bc2ab88ab010a18940f48e211cda372c78782071d26397c7bf48a5914a25e2455c5e9013a22aa3d5cdcb117234ac1bd87aa91572a8436f47ab91721c6c6958d4f077e0c2c778800b1da600c445546538f12133c24d86368293084c6ef409d9e020274501410584ae063c0ec409d9e0227ec0428a090cca38cc4c5893711f622ec31386250cde295c59689f10bd214a47388e650c82194c454811f0aba05dc78884ef17d61c1c2038409136a043c6838f27014e26843b2809d105221542738a2b186502761f887071092171c0ce82470ed6031404e87ab1a160414415814911121c82788ca570cde3c044fd8e65115205dc2ae86550c8202143138625165a39c450486650602010c2f480fd01f6029c3838a1517d626d43b283fd1bee0fa4221849902be1652732c0850c4e18943378b2d008617a40f48f11087e1c1c4da83431cca3d9c7918d2b08c23e02732c343116609e47368e649e2339c44fd8a090cca3c4450a8beb07fa110c3c48f7f1e4737341a38e6d10bd3c467388a090cca156c4598a1517d60ff42218789099e126c31d8707042626d2455c1a903f209cc1e1869d1cbe22aa780c0850c4e18943378a57165a3dca776c11700f93a3e24484b91dfd2cb618080430aae1d4c0bd851b16662cb42c285891b4239443914a579d1e280c74789f7010a38cc7478a011386295c4c34e8f8cde02143128d9d1d1e3dfc4528edd83d236dc2ad845b125a3d9c6e6843107ce217a747c0851b3a19bc747875f1d3622a42ae8e9f92f23dfa74dc0850cde1c6c724ce491efd3a3e33785571d1e22a432a8f7f021e37dc2c28589040e086418f4e8f8cde155c042862503d238847368edb1e1e081c6a78f7e98e315e466e4979821e31c44bc4c398cca171c4238849151a218c2e78c390d513a2e4e082d11309392645986550ab63bc472f4e338db219ba710c4c31ecd2fc652b898e906f13ec4f5476798760c6a38cc1c11c65154e02a88370aa51c5e43d81f88dcf0b444a2466f9b3a3b5a27fc555098616d2108c34306f204c6791831a810b04c4042862113b6284427f8dda826302140988a1112ee0844337834b869627d2337c5e90b0a16243ad8e1f04ee1d9c16f82c912ba26940bd837f1e210d2e5f88a108423021474c8a10826302144ff8a111d1608443a881310696188433786e70a4e281a373c6d9131e276c13f89f50a0e1d4445987190e2e2b54724895d1dba0c0459483d91c4205c470f86791d5919be1a1866e869702145088211026227d428386d9131e17a43738976826302141088e8b0ea2155c0988a06842302146b380851d160d2c5038a7b04222d6c6dc88450c9e24b21a5c0851d1628442f4834b067e2a3c747434b810a28442f4834b1d1f2ee44fa434b8696281a337ca070c9a084433788b319fa14c408b8f011089084653d8b5b108a086c61f831f02b2043c52282109d17021450885e91d321b7c310850b13b533f6109831e869715645478a450696084c33c867b1c3e045418f434b842619bc67e8ddf108904c61a581309c47172454d807499ef058467b46bb92f2043c32cc2590635149e3268dfb0a4e1c6c29e87871eb23c7c1ab8eae8a4f193422d8e2282633bb432680670e3604c429c434b8cb21c6c1a580610a7208c47b48dfb0c721aec33d85bb0b6a3abc0b985269ab300346ac4e2d9b720de41ea46c585ea068c0fc40859d363a3c6ce80851efe19340f48f871d16116c7b38dcd0d8a1aec74f8e2c9d1719346db8d2b1bf63a2a042c0851b3a3a3c7bf8f751ed53e1e459852d1de93e166db871a9eeb09ec326866f069639927b7c27f05ea) (ReplayFast.packedGroup 6 0x25ec4b189491352253400340e394ae0e9402d80e305ce0bc4179870312f6258c4a484f7000e26a428c8d6702f9038e52b83a5056e016c38189a71322038c28e82ff060e1a7c4bd89631d0226a2071c9a7135e1d5402d894901c626a428c84c902fa16f46318a8117ca054c3428c9481c713dc1f7840301c630ac4b1882905fa2a7c5b9897a8d3f1d542648b310b6a03c45c5417d8eaa13242de85b502722a3c0be808100fe2d7436986d10ca21a7a1d2ca570eaa016c37e84ef0a3214740238703135e25244d483a5134e1b5c06d85b3000e258a1d2c7550dfa14644d4851d1292011c27783a51322359c57343a58bde100c0608c2b01c60e944148963035a21245fd81fe800f0b4c00345b384fe0804101818b1a1a06a41ec823d0b65359e3aa8c63161a2a045f28393072a2c525dbc2b9057a252a52bcdc9002e37245db870314ae327a5dbcbb7002e37225fdc19315152ede36b8d5b176e2fec02d870313662a6479a89a712f617ac1dc8dbb045621f44d489491aca1f944b14bfb9b922c3464f4b15801200345828f4300c611e458a4b9793e61bfc4fa47e58a3e010c35187e508952e1e73d89c91b32256a581cf2f13712b0e5618b030ad52b0e2438ac2960704fc09c83d8958711fc3694a39989a03ca486ce7b1ded231e20184b317f5026e4c28b8512fd016e04d86d500b522b64c789db1b2e25da455c26d15ad016e02d87ab976e27f2313c2bb05a6251a257c8ad1685108639180090269016e31384af1b9222ac04d805b0c4610844db89751346263415d81b5140a2c0c4e48ac3172d108604d86230e062cba02dcdc9013622ac2f48529084222fc49d8a0b13b2016c2cc8741170e0882210cdc9013622ac2f48f0b0c861c0c4d483ef08423af4331890c895f372404d8627115617a42948a39118e1664631874106ba1cac6b386231aee26dc4ba898d13921eac257868d1d4535de78586430e06258c4d38d7712f5359e3318d670cc63c2c32187031a6f2e244d448c78bd2384420e86231c4626dc47f893b141625d44f9898d1daa272427888d1059a09b419287c90f861f1456b87730c622c1c3f5836306c207ac24988c71a6d388e31185e91e16190c3818f3512c6269c4bd8d6510fa0ee2708c5e900b63c2c3218703135a36ec4d44dc995ce3b1a67dcdc91d8e2b4437f8cfa9b933ce45064d6b941619945094d67917e24ec505822113b134a63ac83d0987322fc49d8a0b13b2284c332822097bb39244ad4b51890e198259eca131daa30e2141c28307ad08a60058eba84430fbc2798b011d7a215432386450441016e4f984f1141624ec47f88bf13b20fbc20184b3127a2f745fd85770af620244038849151a2a2c2e28b010452016a581c7430e5e1cac3468e7094af1d0c397872b070a0e1c3468c9494731d0c59a48ab8136327c58688ab1acd1f7e3ef86c69157026c64f8b0d1d2d1b1e3aa861d0c3e0124182817b0a3a03ec2de8da102ba1b1a3efc2ed0c3a187c024817b0a3a03ec07e8dc9019a156405b47db831600d2352ce1b1de5189e36b809a84432a7c11084d48c170fbc7424221844213621b3c55508a614d20f9cf1b03e61a347ac432b870e3b8a110c1290aa5061e15d898a829714d40a5853e81373674501809b030e367402f868d0d1e081c1c38a5703e71cf4397409b9b3a280c52b86d90136295c6ce818700be27ec35c8627136a28241b389c713160c94347868d040e050c331893711f622ec2f485390a6a1ca4089810902ae116c0c181f300ce268450c822106be1a9410b88991606173c1f583f110aa00043e2832b0f090d9e4da89c713160c9449b88fb117617a42a08557142a27c430589a114320d7c1b3409b94ae1b6404d411396b63c1c29c409b94ae36740c3805f13f61ae43138a09136a271c4c583250c8a191c347868d040e050c331893711f622ec2f4809b16b614e429a87290226055c226885f030607cc4d08a1906be085c35288990b9e21543e280750656170c3c2879900011a9613381bd0752174454687e8813726d44e3898b064a1914323893711f622ec2f485290a82155c50a89f10c16268450c835f042e3da404d85c304ce34a426a460b8d1e1a3410383951471061e6ce81871405134e26b83df815e02720c3c05f14ae3c6c0c34217818a02a46b5418794ae367402f87db16b6290c29c853508b61b6410b8d9d00be1f6c5218a570a7222a40848207048619044e389b50d7204ac45589a10a6a113407f89f113f6282449b88fb117617a4294898b14322854192835f06ce0f7c3b28e23015206740c343df87d6134c14787c90c161f0a1b3cd0101520f7a10bcef9042e081a0c3c35f030e0f7c2a8854d0f0225e44238a8d14922c1c24983670f150f7e6808f69015e091c187cb5112f1061e1af8645013615443c287810f821a947118197030e0004187840707be1f7a352c4d307d6091c147800115ae1f240dd86a50c62174204dc35f1a023da405782470f02026c3e081869157384445547db94ae29d402f409b864a0d7c5a884d50b8a206c3228a490fb61e0459e809b061d3da603a8c010f921f0c1f5860b8c622924583860a9ecf299446a4f59870a0e1c10348ab91561cd27a1c4a108cd3c9e05980789e47270c162899c9d870204761445d87261cd208cc0810022117408c853e94e70d7c5394f1b8e7a)) (q (ReplayFast.packedGroup 6 0x762296c52d11661c5465a47cf813a1f3c4da898b0db23ada3e7c09d01b51b0e2c785910e861b0c3e7814697db190436544518726124a04ec0bd013a11442c38eca88a302f44da809d08a23b242c78c111eb23adc39e87cf14052ede1778e3688a302f44f889b5138e02742948ec90e06283c5db856d0aa2304450a8451056e0b343cb8973072623025dbcc1114062ece6b08024971f0c0c61b40bd813a02f42c38b030daa2e3a5d2c5191add2e3e04e80bd0b0e1f22449c0451aa516ce3ac869f02f60c1428e87cb0c3e01246d080fd01f6033439180b704ee0dfc4494005860616cc00240ab84ea02aa5c5c757060609fc63f859502c23162598c9b1106632524a4c6d1183e1b2a4a3c5af1ab22054115891c817b02f44d789470e0e27fa4a3c947135d02f604e80bd12922cc4581c6d516052cc64a48a998daa1f224a4c5910b1e251c64a8743070a1cb434789b0928f1c0c00b4833870a1f3a3e5c3050a3e33a23e4c7031a111e961c284938e7e2e92238c51f0086188c659859502be0554622430f80120034005883284430b3c4a340bd813a02f411086d5136d088604e80bd04421b546844221813a005c05ec56d0e1a02f438189ad134e3cd42788551066626cc48b88db15323c342f5887d1096207c0f9cd1112f102f63868703134e3cd458189ad0ada36644a483330b1e164439f8c950d0a1cb4129839313220ae444a89a90c3a313c36589630c82226a055c61f0d95027604e80e303e626d204ec09d1662155c38680e3136a271c192859913f624dc45d85290926282450b8a031efe2844095873b0cc61a3c3468221040e275c0a1811303062e2c4ac8aa1015a2d5416787c90f961f146808a770c621e943f584710232173c1878553017a02aa5c5c51b02e616e25bbc51b099231d2598c0e31e09027607189b503e60272578c4c515e107ce38181f3141d231e66281190ed233ac68941198c8e06742e3409d81c626d438180e313f626d4144811913ae100c29489c7142a27c447d89371176283c5988a090bea0fbc49a88c71012212454f8a8b09b202a4094828b01392cc607189b51d922fc4598433b89e20cea5b9c4f119a90bee70482fa96bb1c8c5ae45ab8ea616aa01ec08b00792d4e0b08b52960317bc58048738d0e1d0439585870b161cb40b0830b0bce145412c863f1d2611ec60342a38546031c062887280830b3c020433b857a0cea110c6010441232627c88c88b671d6c2d94697822e1a5a463c505118d12be15c84ae86971c341a5421184e6084217dc2fb1d3d2d7616c8e5c8b571b642d5412d89e204b2352c2e10d4902162f580848d8f1b1c34f4b5986f23d5201ec01900792d4e03f8e3c8c6718cc5d94b2f8eae2e3a530c21b14c115462a88b58891f13c42474ad5801a3632286c58f1c41001e28680068a2f145c56a40f79c5603da568c54316a529d61a18d268a4f1d4429347278d1e1c9a50cc58d18491b1613c86c49213399c5ad48e185d23942408c4c916ed0d861cf83608257161c0954797851228623c9c08317d919ae11f8ca483e7280c38381f3142106e63b48781146e06e43b144938e0e33d450843b1860224220b5c4ad0b3d052e045808d076104664708ad101c6285402d88bb11f624dc4f8898b138e3b24504832502d625645988119092604b605785511a0104664c582b71a6228644b980430cd6046406682af05620e541c9830b18f21a3453a411990be2d6c231855d116614fc0a588a9016e0464784812d189119ae04881c30726382a333c57b09bb05942d041b98cd206e42e844938a521146504832513f624dc47d88bb142e0274054828f0f921f0c3e587c514ee18c45838aab0fd6124c26c866b08a2171c323830f09b911460ce85c3010a137204ec325013a1f243e187cb0f8a29dc3188b0715561fac4bc8493198a19ac32387810f160c3e33482490ba10276192828f051a06740cb809d08a219142a6830e88a30c943c0876910221d8c20387970fda19ac228885b0ba6173c1248667146d11463d7879309c615dc2284797880e20ac42b879709261142568c0e3165e038c75b8ad1137e260c5a3c2d11a8d2b460718a1515a22d165da89c495a3038c50a8c8f130b2ed44c448e181c62384597467186d619c439048e181c626145688bf1142a3b2454888e1164e260a470cc8f11c12cc60718a02930b038c59780e3142a26144e38a9195ba27024c2cb3115222612598cb271d6d2cbe4da89ad134e323c4bd4ad181c627b44e18987191e280a071c6d501c529ce50689ff13ea231c4ed4a579e2a11bc2a94931815a0af4498494d8a3e2d1a1b1c51d06c512362dd8f570a6d0d8e18386fc86c32edc161894482d70c94278816b015a0b3c6458b551a020d8c1b087c30f961f1458388430fd612341d88a3704d633aa1d2cf1f031a18f20becec30e69038e0718ec7002e038e52b817d0eb2038c02d8703135e2a64568872b074a198c69b469f8eb2147418286fc874b1d6428c86fd060a0c0c0228c63168a30941c28c5f077a111c25e800d168105f60718a5700b61c0c4d78a9915a2269c63187410e56198c1308b89135214640be8dcb15a21d0437e85b9056e1b5c06d8541165e0ccc411830712910bf61618a7282fb038c52b805b0dfa1b5c1788cfb18c60d746bb40e394ae1d541d280e3171e0be418183050e06) (ReplayFast.packedGroup 6 0x22d64fe89211169230661289a4916b30e44fe48ad9136045471d8f4b00f1226e03f80811485225608a838b1ad22a3c79e488186fa1cba42ec081186d1f9603180610cc11e0e45a88f3125e1e0a3d3c2bd17611e96040807f022a01e41fa821f08f2227a3c6c2750ecb071c10046c38d86284a32cc659063d1b0e44d8e1e8d330e2446e45019376252c4b2850112f919b64ec83ef1cf9142637f89f2899f095c12e831886b71124223847d099d0106284804086730e24460433785720b044af428b87120e2c78c4269847a06aa0bfc31902db08fc1ad4145847e29fa04ac48507f5021636b828b010a1b543ab86a10dba1f3c04a837d0f4a2f943978c7518be18b448e856d17fe35642a788950f1a0c3c3e58c82812b02547398939012b1b743e783110dba1f3c14580850daa0254134817f01b60c3427881450a9e1bfc0b6417f8daa1d5c13f861f06062e2c561862b1bee14e403280610ca20cfc08a8a350da60f6416c84cb113a05fa134c9ff0dfe27f20b6c977134a066c2f882bb115a2a9c3e5895c828b13c43ab898d117e39ec13487cb13b224341f785ef105239f4668884904fe187c3318bed0b89025614586dd0f9e0ddc17682ad055e3de403180650c9e24b472d85451c8e187c5c58dc0810b1b5c14586dd0f9e021404a874306fa1cbc396858f0d32090c12d86d513da3a8c3a1837d0e5e15b41cf89f701b6005c18c83230a9e13c4387887d1102207c41588431a3e35b469c84e709c616840a2840902d909a649d89a30676256a04ace77010b0a2c36e87cf0daa02143a1837d0e5e28ac3938bd518be326c2b686c3170a00346ac872317fe153c00488950f1a00c41878815060a147c09a40858daa1b743e7830d172e13c404a854f01b61bfc4ff88c3120624fc5068a730bd6190c1348a23134a19b40424269941a190c4ff828b0daa2e5c2a784f10dba1f3c1bb82ed15ca0ab47bc80bb00ca116c5e4826912ee07345de8b51108e14d4583856d09cd02164ae80ad057a1e346b687651a0215dc2bd882107e20ce419b80850f0509a6572837701222b240668b6d12ba0c8c6b68ae90e1d02565cb828b0dba1f3c18689fd131a22fc5098e7b127623fc5058d6b127a276404a8c250676256c13489750cdb188c23887e486770ffc41488310f8a1e9c19d409594260ddc1768ae5055a02ec0d6809517d230ca247c4610a7909a627882bb036a17dc48285d119a22fac06080c710aa216c42e863108122a7c42187bf1116347c247866d0f1606641348780970b1c9c0058e631709328e532806694ff19845a88a7e9793118c5e4866116a212145ad8787193a16525e4c463179239b478f8eeb0d450a2e36b828a84c70d14033810f04c523f62fa88fc99371c9c6d68b850c592ffe16c872317fe2f02122c2450c7d32366b4821e991712cc2d386ae8ef7101c2e741998ef61e0401f819903d5320e4ab8d7d0e7e2f9462f881498f3043c1904c75931235f439f8be5028e317e2c88c2f87221cba463c1650b451ffe4248a9f118d1e8e6178bbc85470da415c82a285171b541454041903e1e8c3e3804085171ffc36e87cf0516263437f898f130e1c9c5158b87028d2f565158727123a2e1e1c88b848e4f1c9c08b8a62970b04547a5807f0b22290c7194ad5871e0e442d74a4388c60fd2393c68f04321c9c231863e9457163c6d684610d1a290429f826f16a20c5c31d428b8ffe1b7414589f313fa272445f88ff1276005c6b58a0b09e2284c73d85eb0aa22fac204840709a61f1c4158857012a30cc05d81ad1456144c15882b705e60bc44ad8ed51761134e27885eb17d6102441f88651112123c338882f0f16328c3c0428b8ffe0a2c37f8b9713fe240c49f8e79139628342a783330c8617ac387887d1096207c5ea84d315990a2e3ff828b148632346ad854f140227dc4e188f3125e0ee4278887d1096207c56684d3148d0a2e3ff86dd0f9e356c5c28b870516270c60085ae85172e142a7833304562b54145887c970f27dc600862c95ab36543878a0118022b52145c33309e2153c425881f0f8e20ac6ea8d1f09ae344469c828b12ae280462f8c01071a0bcc5c382ae85170ccc32185eb1b2a2b344bc888305161ddc0a54c5f933e24cc1ef80749487290c6418c5984de2d42600c38f0d1e24a25c3c723170b164461b4853824e35a442980a482cf0abc0b382b4928f0f7c14647ff8daa036c3ff8c59128e12642518c5f093e1b743e78e75165a37ec08786410a7a150437f89f313fa2e1c5c289d90c3a147c238844112ea3b541f48c0098bf15b44ff89f51426153c44a8ee913b6147c30e8471088225dc1f4819b180317c46004c598ffe251c36e87cf1cee18ae230862b1659251e3ff86d50dba1f3c62c85951d56049c0ad815f02c232241908d690a7a0d6c031813b014a251a62cc6d50ffe1b743e78c3718b230dc70f8c5f140d316662c8e7518bf28d43288a451bee322435d4c598dfe247244dc9cb134a0ae419989ff12ee281c44d8641146930de03f81150a7214fc23c8c8904de15ac18f813d0d2e251e4a384670026087a4a3c463043601e23ffc0db0daa1b743e78d7d0e7e005c5f28c370ada1644004862d001a002c018894719361ffc44a830f0c3a147c48a4c378e7e35f43978b0d1cc60e4475a4c258dfe268a60fc51d1b412fee10181ff04a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16142c480050a32230478c82710d761bc45ac83231b7215542df817b10e1001636a800506f23c62002c6d701b61b540d280050b662e1446e81f6834b166420c88b4808b02ac07880850eb20c3436b86d5034a14645c78b2f09fe06c41bd83791e3212f41de85b50b7a1bf4547817b008906c66dc80031c7607d418c8115021e159c32d8ac2834b02ac07886d701b602140d2804903621b1c0fb862b15b219440fa8a3506f600ea0fbc96f0c4e3d220fac5b11ef106c618680ab01e21b5c36a81a5144619b20d2c0ab0dae1b540428005034a0dec73a8a2b125d069604280ab0daa0c0c001810f034a36e403382791a5106962d88e7481e302143ac837705da2b9415681a501e216142c48f3a81e30bb41bb80850eb214bc078817b0a3613fc6dc83d2834b095c128832107ae05ec2c140f185da0ddc04287590dae000c2978c4d0d3e05ec28e87df03ee03f2055c6d70daa02140d28755036216142c483370156146430e84c90dfa354c57481f5061203c45d28d07151d07d630e8ae9187207d2055c337010a06c42c48585034a0c3436b80db0daa02ac33686ff0d8502ae19b8085036216242c281a50eaa1b5c36a85990c3e0d8c0238ab504ea0da420b8ae91cb237a426381fd015608f432f441784ea187c36b86d516a2182c2fe80aa86d314a41b488dc866f02140d88585034a1d5419b85190c3a132437e8df11aa50cde04281b10b0a162419b81a50daa2f5434c83890dae274c20b82b705e63d2220bc2ad035a174a19bc417066d06c636a81b11ce9182e13a8b510d96316c436865e8ba72ce43058847151a27dc20185d28a5f000c2c182ae866f1c8c52141b1834a0c3436b86d5010a18ac2d881b115b2084c3288ef5149e28d45a7841b102214bc1b1866d0dfe0cda1b1c7550c3e0d8a297c62b156a166429488ad06d30d741b486ff117d06c636b80850d322254006872305b2106c1fc8a43056220441798b84834b1b5404281a5036239d220bc2f1067106c62c486d50b0a3c6436b8417043214bc0d88a571bd2224a297c3190642043c297853302da2f720d2c6d51cea1b5c36a8085034a16c43d188c314ae0984449c661047e235431986588f4716c40018e3b021e34ac496816d03e239a474a45b180ca15546fb428b808607361838134834b02140d285190daa036c44a81cd0b620a2c25e8edb08c215042aa8a8f11aa3bc43318a830c82224c37f89ff141a1e8c4e548938c46112402186ff1396257419982cf104516c604286d5112a069436b8003021e31342d888931db611842aa8a8f1a5605b477a48939e3208644948319112e2ea20e6c0850daa22540d285190dae27f46b581cd051612f476d84610a82155454788d51de22a0c3208afd0c46110422483e90086307a0e6c6d513fa35ac0428895034a1b5c0018c4d0b622bf432081cd056a23cc15645b18a32188c1788aaf0dfa0abc76d85b1129a160a0d2c6d5010a166429488b5034a15b420cc6ff14c1105e1c489290432225c57a82b5055a0bcc56541a58daa39d429480850b321b5445a86d7121a069420b841911262d6a0d2c93d034a06c44618a5707f60864330823d047e233474e8ddf1d29069671d8be9124224bc61f8a5b1126225c0d2493d927a06c44618a5707f60864330823d047e23346ef8f16927b38ec5f48921125e086c52d8a8f1126225c789490d8a5202142cc86d5116a1b5c44a892f0ab22a3c1098893051624f471d816d03e224b466b4893951e084c2ac8555121a118449e816d0c7901162f480450c823bc475146bb8eb214645c7869f112509c626185ad1b7209c435d8066958721ec0338b571cc23a546128f1890e32b0c43886ff12b501160228b3d14471bfc5114b3d93fa282c73e83e9167907d630e8c4f03ea2ad436886d304b605fe2fe817e95d337a4574839a9873187462781f5156a19ec36841b18aaa116c7a38de903620e6a5eecdcd07ee3d125c9c5f71725230e1cd8589022a370c4618f0094af3a4c778839b151e16246fb4931866609b40da84ae917f272c4d2898f12ba1a56199893086d322fc509893b1392268c4c6895b06d21a5427b8331065e1f4454f8a5717b91e8e3d1897695fb27f450589c9131a1e8c4ba436993920da457e4c25897a103421c8efc983f27f45058bdd17db21345234be98b1222b25d4ce3b010624b403d81a59d0e069463c81f080772054187862d028e2f0411180c109ee02b415e803b036a375a363c6c70b1229ca002c7550c3e00141b18046866f276c4e589a5131e25dc199833717512f562c28bc98b123c625dec9c1171226ea5d8c9fd171227625c2c81504460c3c003814696db0a04116823706312d8611e81a890db05b44364b5180fe020c12d889706420c640fe810f03e12bf64c6893112b52ba612986d0958726944c7887112b9082e53d82150416115c03d4ab58b5e247470f8bc1102a2bf40a3427184e238b20fbc62903ee0f5a539c30502f6307a530c9ff1d8a276c5068b5f1b562d82521c2f1156a0c2c1574a2b8a52166445a8555151e36e449e837b06f23c64486cef11d5e190433186ff121924f65478149187e2482497ca7b0a6a3b6c6fb8921001629846a7823b1cd124b62318b5b151e19ac77a49219d2a118c5ad855507f623544668f11083124364ff8b8913b523ce179858291873bc4109866b063d) (ReplayFast.packedGroup 6 0x8a0fbc22111b2118c46a416d95b2018436b86d500fe226c5f480790d2e054c05c86e90a3a16f207ec0030daa00142d8816d17d20dec07e416d841638ec10a8463001a1a2c46a40fd800a000c36a85b10dae2b6403080fd0dba01fc44d8be900f21ca434b835d02ba054c0a48541014e02e419180db02da178c20a8c4503e307c437f8a0d139625dc32188b083e3282c289897513923b5415c88aa82db036c36e81ad03aa31140b686ff141a272c4d28643168634941dc416d8a2627244ec82b909e6340207ec0fd04160a1c0b68d2a81fb0e2c5f44003800a03f4308800303ee003c0098b4903e2020433f80450b5217740e281d1031e381c024839b01ae1b5c3ab86d107820eec1da86fd063e28e4291426980c6321a0fec4f113e507de00280fd0c2207c433f809b0bba14fc2098eec83e303f436a8003000a18440f841ab84de15ac10f813f1bbd069e23081aa81fb1b5407e81a71ce906ae3448a88834f001463b846118b214d207ec00301fa069c1bd83790015069e36a800503ee186407e81fd0026001436b81a7195206ac032826f170107f600281f70c3203f436a80050dae069c0058ca904d2008a0fbc0030daa00140f8c20b06f6069e36b8c3681fb000c00280fd06f60de410582711d9903f636a8005052a185c1388a070cb6000c0f886190dae069c07e8115022e0c4c766830b1e9a3bec2f3845707fa15044e781f70a1103f600286d700060a5413881f10daa14fc29c847904de32242338de107ca03f40fe4271800a185c36a80030612045408b831704e22d6c62c8a4e8613001430b86d5000614fc29c847908c631642b58e93027a1a5c03c8270852b1b54001800504161b5c42e420b81560c2c54185de83e3098434d40fd84ba179a001c0030daa38ec002861101fa0204041867f008a026c2d485dd0826125c03e81c5031e311c190810f03e21d5c6dc8e5f0d9107c63088b6d18521b5c0b640fd800a184407e82950eae1b5471d80050c2207c410a820b04de1e94055800d081e09dc340894881fb001430880fd052b2d2464b800a81fb1b5471d80050c2207c410a820b01fa0f941fa853f0d02043c2ef856b04a2121c23f86cc842b00d401b85e2841714d429c811501560f9401b41f19c760a1c33a8a4511b2043c55940fd8daa09bc00286110bc617743408897043e045436b80d399120c72001c0050daa000c06982951ce903c62098a3a81a71b5473a8003000a1b5471d88ad18b20a1c011861706c1000e0028003041639da001c6d51cea14e408a80030daa29ec0028b5b1bee0cfc61f8035006e236403d85e31bce09c2001c1f10106020400280030c2e10442d4849b01a61b5471d80f100262a1c5a086b281e31a8c51e40d383e2001404180810006185c2d48689008a06b42088a7b042a01f40698c47150e0c8c07886d91ce903c65038987133a270c5008e0312de09b4257400383e2020c04080050daa1b5c001810f189a0604184829504de322418c821f031e011430c86ef0de2012407e82ad01e10c260f880810006043c0c086d7189a1b5471d80050416085429a807d093a026c54380d30dde03c40248da6852b31dc7b88c58842b020c04084390a69034e0e88b83185a0ab425080d2841729ec3448b5b14b601f20f8c0050daa1b5c71d8c370612185c0f88c5919120a1c18c8ecd066e08545b841f1800a0c2430b8003021e1b5436b8c371c760a5476683370416103c01b831903e22e8a184c6d50dae30dc001810f030200141848c5919120da418c8ecd04ae096c5f183ab0bbd0c2636a86d7186e000c08781811c76001414a85351d9a082c18c81f119523d341f2833706120eae37786f10092357c6d080f0850f38ec4568023001a002c01b828686d338ec00288ad00460d860068270866f178c2ee825f0d350c2630c8c54852b38ec00288ad16b609c430b8287006e0a2e52d868b00150a1e7148ea084e3105475082218d163c620fec69b1ba107de50089d307de2fe449a41f58bbe073c0c78f511a3106c62f38ea1031e3d42071c0e3138503c60718501137d038e47c8f48817b15e454a8c708157178c44b85dc8137128424e85dc808b177c25285e2800b021400287410b0e318c071838f072206c400280170dae036c36a80850b0e038c1868c6307221d043958a83071a0e3c6c7809b0a3213fc02284bd0d1a12842da85bd0cb614fc2a08a8f022e0c5c72b83131eba0a2c14382410326069c00983f9088217a405589c111be246c4b2899306ea2712055c33301e101161c8838f0e460024022828b0155026e00280170dae036c36a80850b0e1d04395866301c6318c1c6835d1b1e02f404d868d0942126c28e8ea30cb614d429f85bd177a15042aa8a8f022e0c5c189816306660fec78883b911061ddc1d583ad12c2099475241b197ca2c340d2ce631d6903c675187710e1d02f61c8838f061e398c00680090c5a247400a86431711026e1c685870e56198c1c880ab0d1a128424d8ea30cb612345de8bb10a822a3c04d8333077221f444187c70eee03c429f835d062e0c4c05e40f186c2088205ec3a904ca09040c980751c7e0a52055c391071e0d740a38ad517fe247434a8814808b0e441c7835d028e398c56a8bff001a0024316891d044624c400a40058dba036c05e86d701b61b54042852901561d6407880450ada)) (q (ReplayFast.packedGroup 6 0x27da246c60712e111c636f885e88df173c4fe44698102118458244578f2e286c4c544399e3a22844a244198602321220bc46f08d2167a1fdc61b18cd0ef620783e68777376c2ef43ad870a1a3c39843ab970e081a172c2e5055d0da65da8a0084f709ec0d1820286c309ec101823d0d990cde50d86e2862b2634670897486270e1c28a43098d0e0c2423184150e960c2c12b87a10d8218e2184c0f1172a09643d042f19bde1b8a173c73502fa082a14accc1140509062ff8a0a83df09e41e781ef04810a2e3498b910e560e143b042878e8e2f3a141c69318cd09c60b88bde84d31814303896682fb1a440be42558cfa2a02110c9c912ea26dc538898c83eb163c2c8800c83570ccc1dc82b915d505fe2c78ade82931a2c63341358d123aba07ec1cb05e2089c61840f18d1618fa069c00301a616441c88c9681a7000c002813501fa034c14e838d029203c4008811703562bd418d858f1ae22ffc39b8e010e4e0b9c05c4149871a30b40e88dff00e6177c37b872c81e3000c09a80d3071a0a74002814901e2163c5ff8e010dee378a0a4c13501a60a7400180050292163c5ff869317a504d600180050e860df46c78de310fe1e842c78eb281a7000c002817f0b1e034c30b8181026a00241c78f5e8303004c00584150d26329a09ac00302fe035c00280d30c2e1864024858f04420e3c3938de30dea1bdc36b813481eb1d2c41c40d3800605fc2c7800501ea034c004838f04a903d60058e630d2607d2069c00302fe163c00280d30e6e09a4071c38f1bc5034e07e800302fe09c406b858f000a09a4349838f0e4e01ec2ee872d07ca177c0d886d70392012406980f501c5034e069853c81eb043c62680f51b020602138c00302fe163c002822d04d3003410a422d8d2601ec20785dc82ff03f40018005034a06ac0bf80f100161ba456f40f181fa06ac0028003034a03c4110c00d03ef383c28a40f180060014348807d01e22fd435141ab800a000c0d2800f022e29ec004853f0d2211842298bf5035506961c78b9082ff1b5c0a4800b000a000c34880d7008a07142d481a702fe2b7a0c0c6f901e503d60878c4d030203d20bfc0490dd61bb409ac13501c505260018005042a05141058b910019051634884130bb903f6001800510e61d042c38c6315be0e3c0d240b984d2322476c4003800605142c480050172184407e8b8b02c2045403f8a4d1cee19d47a58dd2828b03f400280b90c221d5c00181e90b2a07a40a2800b03ed05163408277167e316c2d68e2c8173000c0a28161022a001407e815500fe02e430c8d690dd21bc414140b98006051436a8589010215b405c814907fa10541f287870a8208b20a4c003028a162405c89cf02c204540a48f4b000a1b540af856d0bba05fc03c8af5014a18d405387870a8209c437f89f5141a08844ed4271941627644f9822189ae2bdc5d6417f88c60f9c11087868173000c0a280fd02c204540a48f4b000a1b5451f858902be15b40bf8079014a049c7bc80a70276116c05c878708e215045a0847f0d660ff413886ff1cf22c22138c1fd161108b611686ff1416276446489f2845b27d450688c913b5088624183fa82ff05242318003028a001407e81610f0e103c1f384831ef10526001814502c2045403f80fd000a096c03f80810d36004c0a48d9303e905b6116821e828b39dc36a8003000a05140b681a7001505b6002800301fa39dc36a816d02fe051478c86d5028a18647a7849f094e31dc76e81d50c7e23b453f837705da0c547ad417f83d216520b6c0050dae1b542c2816d0c32185c0a2804905b21c8c5c286bd14e505b62c2820b01560a2c2c2822103ed03f6001800501fa184436a81e902da004c5a4800b0b1204540b081271e961b5c644826916fd05b6002800301fa18440f486d50dae05fc33a8ced02da396c08782710b120c22138c20b044234620bfc005000603f45a986110dae07a436a820b02fe0854004825583622bd20bfc61103d2082c00685950d0206c40f8875502fe1b2a0f4c4a3094e177207ec6d5000607a407e811502c23d2c73a40fd800a000c07e81e90016051473a41e9800a1b5c07e800304aa0a1c13881451e32045414a807908c61e1c62c863703d21764466427184e20a1e00280fd000639d45e4814580461a2c10c863f0a66051432c425584aa03f40018595050e095400286d700060454184c161052a0854231878719120c6a14ac15f02c2214a143c25504e3000c755800501fa000c766811502c2096e646832084ab001407e80030b1202ac10581f71cea088634582190c7e2bd4231803683ef16245548009042907c612a82510bbd06c612b825b0bbd03f636a800501fa069c73a40fd800a1b5c00184a3094e177424f85850106020407e8c7711aa31642428ed301e2296207ec5850106020432d81e901e22964769826f1912087c6ef400380061b5400280fd1cea11843448f0e81fb001407e80031cee19d456c816d8426194431c41498026003c03f837b0d3606c207ece770006001407e81490c2e1b540b68ad90dd21bbc4888153001632a411e802282db22b4145414981fa086c00186d5000a1b7456c86d701b605241ae820b07160dec08a831f064608ec0c881c503e105264568287047a32a207ec00501fa185c00186d50b622b64266816d03ee29ec0a480090cd6) (ReplayFast.packedGroup 6 0x280c0e78a1505150c9e1d8818b03b10a2e56e89f6839f02840e7828b0b5906ce4cf82bf131100063c28781000206cc0628d54851719f428941cf94060a2c0e78c9e8613270c168898685cf2b744f5428b824a0a740e780f5014235d41c6872f0ec21a0c14541cf81ea02840e7873d06120b9c500872b0e5e0e1c5288b1485cf285417380a1039e1a8450b83090dbe1f3a184c73d110104967918d46803734ec00d86ab0d5204942d342fd837a1742173c0f50142073c39e872f15be0caa172c3951d1a38e475d41cf9406270c51482d1039d0a5606782e483671e2c3b180c503650a2e64b8bfe850f0a0c2468a088507180c2ff897284eb07f450482218c0a27520fec5ff0c02275a0fbc3ef13ad03d607a80050142034c03f869317221cac1c983850dd20b9a0fac5ed18d5074e49a89ba839f1b644c340f581ea073c3e787271405073e07a80a1142a073c342873308ba098a0e7c0f50381069662089f70be6280207ac0f5142a01fc0508b910516069434983850726074c0e78a0283a72e4412e807f010614bc4138308839f1b7c2f482e683030b1450f40f58142060407a81cf03821f3a0e7c727140603d40e0ca1517410646050873483031a1451840f78f12390207aca1501422bec60780f5168a271a07ac69301422e4412e807f034a03d412c872b15f628540e081cf03a626d4504818101ee280a0c0c5770af6090c47d89370f1e1dfc51b80830d2609741c989a1117609641ae807f00f6082c0c085e9083a0fec4b9826d058206443f58863075e048c2cd8d2f03e90646160826d11f622ec54f8cc503ee1fb43dc87d303220bf40c98f7a83ef04840facf770b4e1da419383a883a7020c03f8d9d041503d600880f50bcd073e0e080a117220e4c12e8afb142a073c0e983fd0e96280a0e9cb91072626840d289b515f62824271882d106220343bb8a03052a0a0c4b941cf942a228c5da899e838302845c88393142a3c944f840f78c72138438a8f4081eb0f9458240a18b1e164405081f505b20024005803701ee03d400240f78b22163c0508d59182203dc5b7862c82d7051c556822281ef02840fa85910b1e02e6004800b03ed028605c87270142001407b87a10e6e07040b585d30e0607f20e0c00501ee1e8434781d30dd2177a0b5c1cf0ada163c2c8824301721c9c050800501ee124c3d087430e6e1c0c4d688db122e26cc4d38f3504420ff4271882910562a7c43c883f02d60702110c9b30156185c4d483ef0901073e05c80a1000a04dc07b87a10e6e1d0c39389c9136e268c4ba835f058203dc24980050f421cdc50581370e861c9c36b8220826f18640a440f7800a1a3c2c8858f04ba0964105874b0c7e185c5cd40a181721c9c0e787cf014203dc1c28a150d1e2e843a382770d72316c3658137056e148a0e7c0b9014203dc0e78a0f0e4e3a9a0e7c0b9142a1a3c0e781d30775073e05c80a1050e03dc50a868f0b22163c36f86e30bd20adc05581490362177c65e8cad0c7218fc0e784630a6600dc05987e114fd03de39e88328143285405080f701721c9c3e78add0f55098e5488add163e266a0e0c01b135a26cc4db8f3516763754333859f082e32bc0e08649069503de05c8bb30142285c05c8727014231043e740a1942a02e439380a117663c1405c876d0d1e1b7c37185e917e6177c0e98a20814302e450a87270b22163c2b680a10ec21e8412e820b1d261d2c2f4864107fa1b7c4e389b5141e138c1948c57069502861318a0901721c9c4da89c713e22854347856d04ea29740e985e70a5a0ff405089730db2262c4688d170f85028605c81d30d1e179c1fe85df07261c9c4da89f1142a163c2b682e3052a186c4c58809100e203429089d7082a0c943e28b07108212cc2318b5509ca168c05089590176058c07b42758e4e26d42b689a104ea1fa4403833512e63c0c1fe8294866b1c9c14189b4852b052430d893513ad0a0e1af8ccf096d09d65838a491342138c1af83fd0e963c0c0d68cd312e5098e05c8a150dbe17a40a486d9198102e605c8263000a1d0c5e742639406098c50a80b9070a09d401286850e8e09dc35c8c5b0d962de409bc3d107ae36e41a7823f026e0d6213ac263140227b451389f684c7280c05c8287045b159c60240b98b621a1405c80050c96124a05cc22d01721f3c14a85b10d7228546a38add13822e7c16282db12a6266c257896c8383153c59d86670f160cd43c040b9940616c41c78295045a1ae450a86850b2202e42d98d47180a0adc69e827505060bc406b8043113a09ec10182570382098c18c8063052e360a14aca03045a285436f85ed0c0a274205cc5b10b1e02e42d88a150d0a33046a38a1b0507071c6d1422d8b620a5436c8283099a2d2411685b3193d17664e482c5134516ce342838f022e2bd418d824f068a1314366866b08f63732141c5b10506285450182690dbd02e6008838f022e009405c8658852b28542d882950507185414145b1940216c406980050dae26c44e189870bb216cc4b745d984da0c940cd82cd0e062b5c502835d0e6e378a2e9c4f1135916ce30c82828b63280c2d6cc410acf17fc50045558c361792297c07f0106082c62145238dc62c4c41b45138e8e1caa284c6e315ba3a2a280c1cb1a3513fe1c88734899b184c35c44af85de010c3c6424b921e092c485449d9626))) (q (q (ReplayFast.packedGroup 6 0xcf413f835f86be105e5058bb5141d0cd628f82450c360c040218bd90a3613bc20b832306a60cf4234827303da0cd2234c0a10c3602ec10081c908d20e1c0af8e13188628141afc35f10fa20ac2408bb513ca36244f8448193c636244f744699bfe16a220bc2450c360c040218bd901d60eac19a81ed07b20f3c39283870b510cd668d87230196318403c4245866a0c04277851f0a3603a40758417048a1cf42348a170536064c05080bb05ea1b7c50489e513f627c45668dab1b110bd64fe8add141d0916234829b03460bd405083d907a609cc1be838707061c8c72b86d90ac6050403384b9048a1fcc346845514da12a2234c747156d105e19a80a1060203ac28f84ef06a6105c22e827f0e8e2cdc44e8af9070e0c2a22eca1707f5105e05085e907f71b7c4f28701141d0d7e04c8f0c866b147c19a80eb0602010c13f8621113a0ec40c583ad069e068428f83fb00661b641f9831300861884262835f08890fee28f83010086033436c83130c4213141af81a1088a121436c831304fe1b34100825f03b10eee04c854313cd0eb61d58201079e0aac0ec43ab810601fc139820106160f3a1d4c301008631cc224844702ee11f41b3c34f1c86019a1afc30100860d7c10083b10316095464980cd038e1c8c206829484ab0764041807f04a90d7e36b827f066b1b64189ca1705cb301476b4295806609be06b81c38342070c0ff4263969e121465886d3142e39aa12ac41b0022035a122cba1140502ae18080430c362f640558411081e21141148b231c3d02ae14480db14220c04021861b17b2178c2ee81cb048a211448a822909de02ac33f8bb5141909161808043002239141a7829b034607b4033817701e60f3c0ae80d68453032c0b88c48839f30c40e582268303126c25385bc82fb0b040da8a53175d04d60018a99137104ae36a8cda824b0b3c1998549104503fe28389ec8143049438180ff0142001406988731361049605080ff000a21cc49c40ff8142161c09280ff0d1a04ac1b381cf0e5503fe07f81350142161c092872b0e5e1a3c103839103023c1209ac0ff01421cec78280ff024a1c9c1d540ff824a02842c381350fb2049409a8d410142161c07f866f0142161c1d68a1903a503fe09281351a8205f4050858714ba03fc395867703a505f6050858717de19bc0be42178ca223a4365417d93f205f44cf41818302028209ac125026a02842c3868d06ce1cec0e7c7451d5d04d605087490e8a04942c38135039e35044e282e503a6351c16882dd13120a544ab41d3801a08a20b5c72305b205aa0e7c68f08b904d605087450e9235044cf8b211389049650184f5039e04945f28368824b073c09a80a11dc603fc50c8124839f02843a2822c8303155c39441358142161c09a81cf0302280a0e7c3930e5d060605085871a822804399812482ff1a4c3954135826a280a0bec4f5146504d60508745026a285c602413581421d242c3869308ba049450140ff8b22304a07ac6851149028607f80d301ea028400281cf18861a1c39587430302095409a8d8702fa185c2ef853904de31643398638826b0cd42308c771cbe04d20bec0ff014200140e786870e56034c621890902fa105437485dc82fb034c002817f0e8605f207ec61901f9073e07f80d3193e060636a80fe825b07146f94113937e074c4e240ff8142073c122818113e21f3c62186870e56044c2308c771dba0c4c31f8e5f141219cc2f383fd0822275c33084610c7e08141ae89b51e361b6438a89c7126a262c29d8809064a03fc3ee4113839e091405081810f9e26d44f88a1501ea3adc13183351886081c0ac890906ba1a1c4da8bf10a7e282422686d9131626844e38797064a04b41af8217064a1f14146828f153e24dc47d88bb198a23444b98337033a065c1ef85410f02044c3b181c5162e1e621afc7d10fd6307466781ad12e6177c6f585e6866f2a7c3e2894709a90c4e2308a851dba2e5433985de830302840e7824503021a346d684611dba18fc63d800f08d10bc60538c4884c7310c343831283232c7c4d14181839e03d40508181066a06441c182f10381064605080f5039e060419a8191142a098c1ca835e84c71cd46ee872e8303285407a818104c60cdc1c3835f95ba18b219bc1cf0302098c50a80a105e22e8217ec66905f90bc63a38f2884c728541314181832209140e78a1501ea028462186870a2a1cac1c38909161e054c3b0835f19da177c20a818113921c0c4d34181866e1b8c17882b7030207147938c4886bf1a1c30986150d82105431c874b0653063c0ea4191839e064434680a108c234843954191839e064405080f5066a0ca21a5c8a90c790cd66218687072a14520c8c1cf03221a1c050832997e207020c8c19101423c6c07a8245072e1cac389872885171b644bd4245839e03d4050824505160d2c1d5428b8516081c1c88dc109fd09160e780f501420ca419a824486971a342308a410a7e09bc0878ca2866b0a741c68dad115a2ffa122c329039e0284122868d0a1a300a122c24507220df407a8a1517822c7c56a432b94ca15aa122c329014238ec0e788ad01ea091464d8dad0e6a00340058d590cee289c00a428b8d1a0a2c39543298142073c50a8bf101ea09145d0428b88c229047b58715042618ea122cc430d0e0e44395851508c2069c76e8244839f) (ReplayFast.packedGroup 6 0x21428f84ef008a0284577845d04fe188407640eb81ce058c042851f0a3613bc02280eb01422bbc0c580ed04fe285c13782f50dbe153c09789e4831717a4310826f0dbe2794430812f8ade2c22076c12f01d103ae28d851f09de03b204fca17013d039e042851b0a3e13bc02280e707fa10d421780eb04fe03b45778747182e03a2076c0ed141e27c4799854f161103b636f82e701da20a454f84d70bda3c82076c4e315ba15e44ff40e7810a095407680b3016a091407380830a36147c27780450602010c0d181d9040203a41d8818b15de0a5c048875d16f5095605a824501ce020c042851b0a3e13bc022830100860d9c62481a303b2019425c820101d20ec42228abf1bf2062c1e28262816b011418080b502ee3122122c04500860c040b880f300fe021428d851f09de068c0ec83b101d20a5c1c0827083b309fc075c0eb142e0696050824481d30c0402183270401039e042851b0a3e13bc180804301ce02cc004836704e603a40d1c62100be03aa074c0090196080444b825701d213143668485088903a607580f701423b5c0d28e5f0c75039e042851f01d2039c050805f1e3204be0228043060203cc13983ab052e0ec2073c0850a36147c27780e70c4203aa073c0430602039c042851b0a3e13bc07580918602010c13d809100cd03a6021830101ce021428d851f09de03b41b380e901d6188404840e98a36032c28f80430142017c04880f71d2a0fcc29a847f08890246180804304fe131444e844507e600d2042c0450602010c07c8b330122106405381630db2068c0748255025e021402f81d884ab03a40d18045083205c402183010c3607240068914825f04bc0eccd53088e0d6c23e827b00cd04be310862304a903a60228043060203e405980e9083205c40d180e70db2058c0538091166600dc20783e5052a0764311812e83b3011420c8043060203e405981a302e2039c01b840f001a1bec0ec4295810a017c29a87911aa5068e17280e9008601140488b33052a021402f81a304f2019c25c84531dbe112a0d1c2e5008a010c599830101f2021402f80b3012208041d8818b006a068c2068e4500cd0b9604880430c36104422484b900ce0a660d1827907610a5614480db0db2011420c816300860c0407c80b3014e2ccc09782550602010c13f84bf04020ec4224818b081a00d212aca1501d709bc50b80ea825f28542f4862104de03ae36f8a1513ca2184189856f0edd03a636c804500862ccc0748cb30bd2186c311805f142a0fea074c045083205c40218b330195039e0d087190015032e2c980a10b29024618080b502ee31ca02dc6c500cd0116180805b019e04bc05a80e70db2024402284bd09861c8c1bf80e8808b0114075805b0db2024431185e905ca2fdc1c1858b05f5024609780e7016a016c06680cb01d6188c02f86210bd2011405d83010086091414a83830956024456482fb01d20fcc2068442825f032c075862300be18842f4804501760c040978c7280b7032c075862300be18842f4804501760c04021805b1b4204be0b1817b142a09bc36f89e510c215bc3ba8d88813f1b7c76b405f8142017a02dc0eb0c46395c31085e9019601141808043010201fc0ae817102be31cc05380b501d2019404f83fd085a10c420d83e500260954243805b14962fdc172405b8026016c1fa83490ac5016e50a85e900b6158c1a983d30e7a32c40978e7e84ab0574074806502be01fc72b85e90b6e3cc42448a150db209bc32d8a3f043a18fc331831310362a34478846e813f057407486230c4217a405d8255013e0fcc22184ab098611fc23a8f31052b285414c425582ba03a40af86230c4217a405d801304aa285414a844309561e2423f8f31053309bc36f829886270eec26b429993ca362441d8ad0852b1b6450a801302ba395c05d8b4f16823cc414a8323067a0d7a14ac5e90db20c6c50a86df1e0909be4f88bb513dd09562618443168216da122cb9717723b5a075c0cb008a010c0758081048a004c48c4245808a0c04075817118e6032c067804303b30a645fd40eb81960114180804301d631cc1d486d7048a1c8c659840d094a0a5400780cd0db20764100827f079a0f043988312848b01141d480cb0602010c13983b1040206840e3825481d7032c0228301008602cc05a80e704de027c0758447081a1c8c06b82730ec903ae04f83f3069e019c13c83ac8197011418080430c360724065872308220ea422480b309362b8c06b40cb8c360c040218bd9008a032c0ae817100f231cc20780b50892111c23e80e9869e399403340458602010c122861b17b20114040846909020d3a022c0430602091430d81c9066a03a4075851b0a3e1c8c2088045069e0fe421b829a87f30d3c30d81c90e4610445a680d700221b641fc83d9088a12fc3ae4045848a186c0218045085507260e48273040112060658079081e3912234c0e9048a186c180804317b203ac14d83ab0e46032c0ae8079079e103c21bc1ed0bc510ae20880a389721112022c0e9048a0cd430d830100862f64075851b0a3e0fcc2158485090600cc11480cd01461b6421b829b07561c8c02285dd03da19fc7724437969e186c2778323067a11a410081c9073a0f5c3ae8e17086d11a605d827f0a7a0d7a19ac2450c3603a428d851f09de02ec18080a1066a0a6c1d8832306a6)) (q (ReplayFast.packedGroup 6 0x5626486210891002e13f862118690026001820703b205aa001c1ef006e16bc0018d5901422494004851d102a00ec0f34009806e00340058009002a1ff406d800d001600240188723051202e40e688148173028449285af00771b54092891c802b0284492800b0012003400a8bff045d00560058009001a07b400a80b90c5a17dc01b85af04da000c6ac874103b21fdc3f382c1036a00ec06280c70dae051c0f88b4306ba0d94396872f0cc615b410a8899032a05f210acbfd0ba907c60da800b001200340f680150bee1f543b980b58336078a01dc0b90c5a06d401b85af0582002c004800d03da00542fb826d000635643a081d900761ebc273856d054a1f543e98be10fda1cbc395835d0cc60ebc35781631a7d00ee0da82c10fae0a9201bc0031ab200ec0f780b90c5a1b5c01b85e9028e002c004800d03da0054018872303e2062c1118ab903362f0453982bb036a205405a8acd002d07c6006800b001218b436b8037028e07b4018872305b20c3c314840316662af440a8bc1185620a41f78d78806f1d64005800d001200dc018869f0dfa0c0c48a8b8483df1b5478c403b8dde000c6ac85190a3a1c8c16c81f103de00ea0f8c00d0016002470f8215045100ee006800b001200c416c86d7017200ec18180848007000c0f880b90c5908be38487fa83e3173400180a117a2005a001c00900160034001830f03e2185c10a4229801a002c0048705000a1fe205cc00d0171000e0058009001a07b400a84b316e61fe405080031c3e1c1c3fd41ef85da2aea0f6c1ed0c2200140f741f1800a24943828e1e83db07b40f7c9250daa1c0448e41ed80160034004803705b2178c00241e78dae051a0ecc1e709de002c0068009006213dc40a81d90dae10820ecc00b00120034018803709de079c2788d5909e60c3c0f6801509ee20540ec82b7060a0bcc17f83070b5e2f040a3822304da07bc30b862d033606d40f187b710921f145d341ef801600340048031006e13bc2798915061d07b630e8d7283cf13d410341d983b20c3c277800b001a002401b80310bd224520ecc1d90bde18b20ecc00905b2002c0068037163905ae37181d302d616ba0e9c6df0bd20adc006800b001200c416c81d90c5a2ed42fd81d315621ff20ecc2b7001a002c004803105b207643fe8e4d0bfe00520ecc00d0016002465d82c9028e1a94437416b801a002c00486e3163e0b6c168816b10dd06a6227852a834b018410984e08347100c6048890834321ec43a81f8831b03b426a418b8eb214645c741358cd604fc24183e3181a019a097c923014224fa095c5790ade26940508996823b348c39140ed87de2762075c1f1167d039604980e481cf19145e640dd826a04aa05ac84710a229243df87cd054a079c06e8290813302644f3854313e502ae3028e04813f057c065403580860c040e4809f09de146c01a409f88923a6c2078e0c806b027c02183010392011404282d902e200d413c83b104760f6201ac04503520ec41da80430602072404282d906f608740ae817101e6029c0ac8161070e027c62781cb012202d401a813d081e177407b84450cc614dc1f48cb706ba2a5c05540b5814e05640b0835d00ce02dc00880b50db6138475640b58cc6176c07b8445090a2d0438d853704de32dc0558a9f0625021610081ff04f206a201ac2d9010a00d2055c8870e42284475f86e2813f02440218301039201141e183c5169a08041d882d91d3605741bd838702c20564277851f0a3603cc0c6875d0352029c0c9806500c202dc0088cf3088a0ff42ed84e108ce14fc0818cb7013e20a4271409f953e1f141488eb910c2135a048c04306020724022827f1c9a0ec416c81710122018411e822f047607bc1ec8e9b02ba03cc05b8cf3013e176c2178360813f111435f8ca08123010c022827f060239341d881c50351021618080b1045101161808043008a02d404f861b03922f640738067010a09fc72683b101560b640b880f30166024420787da81571314215867f090a1b32042c043013e186c18081c9010a02cc114800908221b642ee86910d123a0c0554085816a039c033809f0602010c30d8bd9010a147c277811d01da103c075411d87e603aa076c09f0602010c30d8bd9010a147c27780eb010a010c04f861b0a3603dc1de40e7813e186c14c409f8db2027a051c73d070e0f4a04fc0850a3e02d427780450602039c0538c4902e2028c097818b04fe227404f80ed014a0bd40d0811d15ca133c07441a1822e2b9a0c5c0850a3e285c28d81a5010a147c50b84ef07f5028e042851f09de028c097c5e900be0fea075cdc510bd028e022830101ce029c6248171016a0d9c02180850a3e13bc07581a1025e080413f8273142e11c41f980a3001904be022830101ce029c6248171016a0d9c021803507e604bc18580a3881a028a097c0850a3e146c022830101ce029c624817101d607b404f80ed016a0d9c55f83d101d21d7412f84c50d9a193c73a40ed810a146c0228aef01d2020c12f825d01961cd204fc0e7014e03ac0f68045060231240b880b506ce021428f851b09de0edc1e58abf01d2020c12f80cb18b61cc404f40eb808a0c04624829b078e0ec2073c04500860c04073816301e602cc042851f09de03ac1fe80ed013e02d4180827f0c42227404883b100261f6a076c0e702c6) (ReplayFast.packedGroup 6 0x2a4a201c5ed18090d263a48dcf069107360bd875b039905ae176816a866b127c19a43978afa231a049c4d901260382179c0bb09d90a2e0bd82eb07ad0656135819504b7103412d426b936e106c6e441958daa26d40ca89a70db225ec168826b0dc106560ca8753051626e465c85571db61c6c45c835508b60bcc78f8c9485171d4c14541958db21b544bd89b5032a1f8c4c8428b9432100a0cac28b0daa26d432a8a4b0ea61b644bd88a902f206544dc8cb91db60bcc6708c9511c2258a145c42d134e2d1c14540d1804a19dc3268a6b1d2603441cb426b8bd217fc2f68605136626bc4d4874f0c9a2c2a126c5050c020fbc323826b049a218c5be442d8daa26d2018ccf707aa0984018442b814e0292210c6d5136e2c0c20dc0a111e108261048188881b0284756429181520a420cac73b032a2974189872e88072cc43468e34818f2bec30a8ac7018e03da1fdc7370e59039607284d687f327cc2598a0a83733db40dc42fd8bd61ffa03ec6dd00f9076634381d8823317ac08c41178cea2952085c5eb05f901e608580788223044403c40b1816201e2059c0b300f102de08b80788023004405b411b8022046a007c00f0235035e00780d687eb253c380895a87c7150c26e43d993ce15bc4f9422b937a08ac4a743cf8e0e26aa001c74310661cac397868d070e000a0caca5d072a06521e5c74107960e441c7819487971d04397872d0d1e0c4a0a4c14904a10f0606d898a85e72a3c179410d821a01e21dec7e313450eee32c8008850b3d2c70e8a8884a3002434485a883b308cc0ec420b94161c0466c80a113c5080e10186d519b1080e6a180a1128103de0b0820a806f080c0ff887504a20a1401b80650c7a301c07b42fb85f60212095c12b13310ede0678ac4876b0ed40508e76876b1b541d6417f8e5e2b7c0bf83b1872200221d6cc9914090dbe346868f0011053612c8d1d029a03c214ac403054e2d7a13bc55f117103d66108008804b36bc01280f5024902960528078804b00941898de481a31cb40b0872a80670344019425b93621c244f042238e86025a0ebc17b0eb60f620e8c277070a0f5a066c29512d203343848962819b0a544b48cbf197a0ddc0668dbf0e0225d2066c22312d632f465f8377056e257c16b894309f6096c06681d71abe324c1568009045207447a984131bb617720ebc36f03ae086c4b741d7997a0a5415b81d686df08644b741d792d2075c039836e852b088c4af82d7128632fc65e82b70142332c4b18377019a088c0508cbd197e257c665896306ee096c1d683b11c4a043c1da829512dd0ed6522896e8763088c0508977197e332c4b183430dfe25d21d6ccbf044602846658963197a096c1d686dd0db50eb63a884d0852b30fc1fb8f5284b7088c4b584fb176a25c211bc3270e59033606682ae8447257c65f82b7197a0b5c111875b0e9225dc3838963075a250c0bd8237067e36e41a08c931bf20ab4066825b023625bc5478edb055a002444b892884b70c840c7825703ae096c7a980091c32104c22a84bb052a12a42428c9c846f0f3c54e8dfd0559088e4a1817b04460eb41eb83d3046e37f415683ad87060ddc4bb870712c5088e4a1817b04460d9c4ba83ad00ca01842b4835981420d621d6c36712ea2a3c1d4c70112d10dbe382897686cf0ec452543598dfe25da111c17b06ce088c1b780090702033c1e983d7046e0ea428d804901e604ec6fc8358875305ec5c68be686df05ec26085bb0b0a162c66d422382f60d9c1b78009098216ec24f84a7075a088c32b83a887630d545e543ad98360eae38d83b50fe10ea631b896e86df05ec1c082230abe131c45b85ba86cf09dc7274349966a28641a4435f82f6146c2df435b8ea61c6a1a4c58b00110b1e06082c706de2e6219ac16101950c4e2c58312864f129c06543138b1a0022187c4a302be002217fc2ef1c5d0bee0098ccc85f308bc50342f58cf219ec00442f3914e1e1a05cc08101710b9e31c84a10c790b9631c863f08f6119216cc72b0e5a30640b080088583138c274856f11e90aee1c48dec85370204041839883e7212454f81f28533086c18f4297870e0e1400442959c3218dc01184550011076634381d90e9508ee23d8c07047509ee344868b001109be1bd800884c7283c12ec4f504821b7a03ec07d0dbd0956033856504f2392a110c5ff13c501ee70d82e280f301e403d407d83fa088203dc07d00f6002211dc62f0bb905be0b789f5045e2694508825503a6097411d89da84ab05bc11789a5142209544e5425d942239bc37142559cde2c7a11dc2cb1d7e01144ae416f942205bc11789a50eb608ea122c1090a7905be11789a5142205bc13f823b9642272a0b7c6150cea28443658c5b0da213043b6800902de194433a863f047633b20b7c6150cea1b4426086cb148a13243b6800913b6194462d822f134a177c0b78605038a091463589ca848b01fc10e8db906f60f5211dc8a7180d08be0e586151a9908a6340867f0011088e3a988b907a507c6301896883df1d245e740158a36010c00a41ed939602844de41e787260e54280800883b319cc31f41d38c0a144436f41cd86021eea0cac0090b161f620bec2f902d71d6437e4125872a0022063cec30e5a129c39740b981060e6a01dc4b316e500de11c82848063000c10381d903a6000c10381d90dc5)))) (q (q (q (ReplayFast.packedGroup 6 0x310c321835d0722002404d81450c7e0c5c07b80a7014a02ec274881d055103de0d581ed062103962718829105a21e4406811306663652060c04304a200dc74d887b0cb9023639f846881171b5c4c0406b82fe1864343846f07c217741fe85df035a022405083f501161c0403589bd0586265a045c9f313920f644d180c109fa0b0c48240898bba119c07b406b8e02356c47a8997129e13f448082c0806f010c01b404980d6012437f893a8093012420d406b809224dc035808880f31cfc036c67d08d101ae380812e80d31d1422e8c190d06070a026c27f0099013e32b88b8809b0c0444e404b80f2019a024cd470116249c27d8bb51266023448d82c5122601b40358069009e012c026811b0092242c036806b00d2013c025804d045e1e0a046c08d1266022c6c88926811b022c493808d121e0b5c48382bf122613ec024890b04fe0adc036806b00d2013c025804d01ca247c02183b502372b7440540e583a6249a046c049121609fc15b808d120e0b2c48980e51256072c03d86151696348c02340e581162dbc493408d8116249c024890b008a074c48f408b856e012448584f50116244c15f82cb058a243c483891b02f6023413f81cd03ae0d3c1a9893b011e1bfc49f408f898e1d6c0e88387062600242dd8487086d0236024890b008a247c5e18932811713d4045890705ae0b74487891b011a0124485806d00d601a4027804b009a023c36f80d30bda202a069c67f00f5023e024890b04fe002c48f80470dbe17a42fc8b4d1255022e27a808b011b2ed4499408b856e13d4045890f05a2246c024890b04fe1d6c0e684311bb61242045c08b0dbe012448585e901f217fc499408b9b3e247a024c049126e01a4035804d00da012c02780d3101617ec36f804909ea24da024c04901131b5449d404981b60124499806900d60134036804b009e034c40585f7011a023c0cd8643159a358c358404980d201ac026806d0096013c069880b03b60224045811b1236036c36b8005033617c449185490092247c3e5890705a602b412580e50f6e13bc3e28ce90f4e0bb4489404980d201ac026806d0096013c069880b0be2066c0ed841d07de001c5458d970092241c4278505060a2aac49384db014e371a08dc0db00d201ac026806d0096013c069880b03b60a24166833302961fb43dc85f10495034e036806b00d2013c025804d0f06034c36b893709ea034c08d86d70dbe24da08dc607126e1b5c069c2811276023404780d31266190c30186b1050224ec48780d31266180c3218d6510c9034e11881e5121e0a0449d842303b635340d881ad031e07540f080d312360ccc12740d3850224ec381891706ee3894670893701a60bb43ab8ae518da046a127c7730fde0b340a5423183ca243c11884231a9a19cc140893b19c224dc06987011245079633a890f050224ec21181e5074e093c0f043a78646023404587730e061fbc48b865d115e0d741a0891b059a0e9a0f2c4230cea0a0449d8703122e0c7c5428639148a043c11d41e18336023404481e103ca0b3416a82d30c12246c49b89070f96247a140c28108371b5449b4281850224cc30186e105aa1b6448742818846076c36a89370c0e085c3a88ce31235093e0d68d4c842f19d432686390c6e1b2c3648217049e125423a8281001222e4033871b026629e420d44238846367449b44238bd20234044808f01b6184430b86d5033624cc48f893b0c860fbc678884f10a2212440787bf10c6108c0f286ad07fa2c62158c5e71c320ac20b7c16f0bfe283226ec60d1809075e17b81d6899b134406e84cd1421134606e84d11421133627a84cc89a3350450644cf88c60fdc77a8a8e899b05bc36f449182f6075c2608c7d0da231fc3358490898b09fc3ad828a89771d244198749070a28643468008896f074418943858e5a1cac1c2831288a71d1422944ad8e5a2ae4346809e88a7286417a883308a512a605088e6894303744bb82d51421124e30a805e891b12b42b8859e87c7116c7bc42f99cde272c17c8a10848b15d41f1413b827e04ec12284630149083633d8639041a396a0bec6ff13cd056628c817c801f05640074485915e0a621fdc3fb15cd120636a847d87f61b5423e438986320e2c1c4800888fb1f24210407f810601fc2cb43fb81a6336a1cac46917a616a43768395116e1cd207bcbf501ee0fea238c0b3014911be3a184698e5a2f1c395446789462fd2225c0d3073f1c0c210416f8dba32ac2f6816f13fd0be61cf86df15ba2c7c74c85ff13fe269417c8a0c87970f2c32c85390a7a127c00443cb822a29f21dac61b169507b62b7857903d9038e39d80e283870c4c0e1417f82fe0f2c1da417f814205fc4788016871f1cb4395838f062505fe43983b481c705fc071831287c3186457143b18d06070e1d8872e81f3010c0e184c90a362ddc22583e101663bbc07c44658eb609fc2648bda88bb1d1460c845386261caa227c37b18dd112630a81cb0bc1111e281802088670ed450142538396348c3098c31158a0574004822904a61e342aa84330d9910de3a38ece886b146c5c6443186fe0e04004442f8eb60d3c1e983d102f209f4033442d86261cc204bc7470cfa025a08dc11b02ae003a08dcf3702ae046a14bc7470cee1cb43958637093e0a5a20dc6751a9a085c339440d8c2a09fc6a886cd0eb6) (ReplayFast.packedGroup 6 0x1b544f3817d13c207741cf406b806e07c44f1817d12d21cfc2f485f100da277a01bc6d5006e036404c40378116039c4de816b01ba02b44a7806b189e27341f7822b13ba141413589e709aa206c58387030842278401b888081cf09ac4f38333045627740b580dd015a253c0358c4f139a0fbc28284d51036207c583887d1b2a1c0c4f189e104a200de01b856d01cd01ae03589e30e7e05f606e816b84d605f2035c26b13ce08ac4ee864300d6277c37f80dd0e8626f406d83b910fa212c40f8acd148e05ac67f406b80d62782115c6d501b305fc14040ad81b613dc06c86d513ce08ac0568323065a1084141817f07f50a0e18182810e860df43b383d285030fec4f340ad8daa279c1158303015a0af44cb86d519b601ec0bf82231b1e22dc19340ad815a3402115c0d90dfe03740bf822b13b909ae36e8ce684a310846be83b10e55059e1c6872d094e11441a8815f02b6059a127c72d066a18da125c17f070612b2095c12b0f6206fa123c8b906b508c60b08bba841b06d45338db506ba29a406e4207806e28120edcc5d03b504961c98124840705940c541f399de280a0f6c115063635a422d8f4b0276019a0f2c0b70a7907864f88f330ade02844f24187997a25cc0c389a081cf277c5af89cc809301240734005800a01240f941db809200142e541d5800a01246c541d180920bf2000c005009200020e2c049000a0cda00dc0050035070e024833a838300140248c8a837301240dc41b1800a01242694199809206620d5c0490545010602480408317001402485a682d7012400283de82b301242a9414d809200144bc414b8092340a0a4c0050092091a0a2c00500920dd209bc005195d04be0028049146d04ae00280490f1d046e02480050f1501c6002804900e1044e024876a80ab012402a410d80921e1207ec0490ed103de024878081db0bd452a40eb894e165a070c6210881026e31f849f05c9024e30d814880f7026c13540218dba1b94141802112e100b636e8a288057351c01582c9005a330c4cc402d80560b2436c89a3005a1bfc4d2402f9a82267a016c02b05920bdc01684dd133d00b63a4817b096e3d8a015c0450db225d41ac8045075100a60bd84348017079c1564005805223ec01688cb0a1e001457688de800b001447b802911f600b4465850f1769001601488fb005a232c287802b119e0014477800b11d62bfc37181d311a60b2c47188d70396348c03d400b805223ec01688cb0a1e00ac467800511de2bfc36f86e311a6181416588e311ae034c005402d805223ec0168d4111ed00b601488fb005a367c471402d800a23bc01588cf0c2a00a447d80431a8e00b446f804504fe234c5a680ec805b00144778615005223ec16882c511a6235c0e58adb095e348c79f402b805600a430388fa805700a460288fa805300ac0178029160e03f447584f101ed00a600288ef0126238c30b802900561e7c01688df01d6062c0ac85190d3e233c469816b1196189c05684f701c103ae01688df10360014477809311c623ac24080a10dae1d0c47388d31af6232c1828d0e805b00b401580eb11ae03f447586d711a60ae415287d70f5e13c4015802f09d636242bc810c81d703ac07ec17f0daa240c37f88fe81d723ac06d87b510ee206c00288ef005a00a407e86d5119e23fc729854f1baa17041dc4093805200bc279809311960fbc08988eb01d620b440684250c121804467836311ed044e1f784f3005600bc36a88ff1baa206c58380f789ca342c07b810d8952240a049c093056e107406c8047000a23bc36b88d3059e0b4c15e88df119e235c30c81cb05f5024e279802900560fbc04980ad023503b615f88d6800b00144738113120603b408687370e0223fa08dc6d711a5043600288e7005600bc07680f709da20a454f8113120605fc475810d0bde17c447188cf0daa1b5c62788ff11a637d44654113800a1c14473410d800a239c016802b005e301447d80f7054e13b207bc57f0ade03740bf88ea800b0014076c40311f500162e6800481d713cc69c40e58c2603aa060c29b073209840a6409d821a029204dc8f10de500ee1c8831906360224093803b0722041c45486370e5e1cec39b86771886070201dc39106360c640448c3f0222041c4548637024e1cbc39d87370cee198c10980671886028450489e513f627c450b809b07e600ec4eb409b93e20f9c1fe8a151815022610d82130222041c22c8066800f1b54326829719921d4432686d50db2262c003809b0e361574596820d0012113c04e40078ea2193404486750c6e030438d8479000e31dc459855709963522003c64d0cea18dc3a880c10e3611e436a8089081a25cc31c89d70db2262c60385e7000e063c12b895903aa324c103845f092a3bbc6a48df90ce5030604486750c9a18dc31c834311720d54339845908aa10542f340898cea022204dc6d511720d0c4da809b0e12339a04dc55b0a4d02363108d5081131d44309864d1aa2085a035c6d508fa00de30c80a102fe1a1c23785dd0bbe0ff40e2808900d60c1c046809b0dae030401b887b16c218e2060c0a102fe23c44e7809907b203b43bc409b80d618643438307011a080c044813708de0f842ef81c502fe028406d86d708d21bac060809b13b227cc4f383f916e5026e4e780a101321a1c2ef81ad0bba0ff4072856d0256)) (q (ReplayFast.packedGroup 6 0x32ec15f89c9019a268c02e80dd13fa17cc5054081802e02846e48a0f0a7a116c1e58db9068a2724593898c808b005c5098e83141e19e40228d351809011600b8a131d0603744d18cdb141e372404184610a7e16144f98081091e2cb46fd8a65027e19046958095159e02ec06a8d0b1a8e20a415f8849131a2d8c02289d8812b005c66d8a131d06123c5968139027a04fc6fd80dd1346124c04184610a7e37245078d2b014a2b3c64e827f012a31fc6a383bf059631244ad40dd845e27f400b8403141d034e00b822f13fa283c1c58115115a0c6c7a58d690ada16240af84f503da04ec3c38a4500ce120c23f80d31a8e138c15b882d056618c40d686370cc6175a069c01709260ff476888cd01c2111405280ef0a49002e2f481cb0c0a002c4dd408f8706039a03fc0a1000501b60b4820280d710844da403781ba2842001c003006e260200ec36f0c6d000e00189e5003a27740358c8f137901ae0e189df0006279401b8981003a2774036806b037a0b544b481cb0dbe2da421882211a46074c4e6406b80da000c4f28037130232444cb404f86861cf41be88810e5a0c9c0ad8a6e806f1b64069401d803a06f2018c4c90e8a01aa00ec01d137a000c4f2803705a206a44f3401d809e023c0bf8031000627940b9804f011e129c00e898100fe03ac34e8d470006279415f82d505ae265c4b4894f03960bfa047c03113c6000c4f2801d1302059c4f38753011e0b5416b8969129e05ec0be85b90a360442047c0310006279411086e08063013c04781790062279a0bcc6b50d6e1d6c32b88bd117215840bc83d50b7605fe1308161094e0022018c037009e023c35a86b70eb6000c4f286e10dc613bc0bf85bf030216f4335803082ff013c00189e502ea08a40c6408f8006279404789cd08ca25a4303800313ca00744c0808f139a11944b482d50dc1023e00189e503e2279c103808f1a6625a2047c17f13be000c4f2801d1302023c0e68222811f07c44f3875b02fe277c113871b0686091c13f804f04c208340eb82010766023c0b0839c844f00744c0800313ca05f4111c517129d075e027817503ad083602784310cf22782103c75b003a260400189e5057e0b5416b899712d2253c262817b02fa10c41d5820082ff05fc02742018eb631a412341f18006279430280370dc105fe33a89e081f7012c31b40898eb61cc414f842c809f27840b389e70ea60e144f483cf000627940b389e70ea6013c1a181a50636292c38d88a91b4a31b2025c2190426022400484550f26012a069c16713cd013e00189e5003a26040de81f1057e0b5416b89e7132e25a44a78753086205ec02789e302fa03ec24c84bd01a616e20bec7530ac2292c2af835504a903ee00189e502f60d7c2df80d3939a13bc5e1404f8ea609fc2608e91009e03ea023c37904dd00760be8037000627940bf89970dc2000c4f280470402278c00189e504fe0074069818c82ff05f401b800313ca0a740bf86e283af0bd44f040478c0e25a200ec5e90402278c3ad800313ca1b4462d8c35069e27340eb860f008e00744b4420182fa00dc00189e50dc21a84001822113c907be3a481ef14320e14348800882fb1b644f34167800627946a3803783e2000c4f28037132e0b1416589bd129e00ac0bf89cd0c0a0802088caa3139900de01b806d800613d44f2403780da00dc0f8800313ca059c16f896902fa278c3ad827f022208042f485ed0da2034c4ef420180061b7c4f2417d80062ed44f24167800627940b38dd912d1059e4a7806d03e2000c4f2804502cd01b601b81f1056e000c4f289bd05b60b744b4894f02fa278c03681679b3e273201bc00313ca277401b8cc312d100de0f882b70006279401b85e90c0a17b44e689df0402265c171816715b5080600189e5058a0b2c4de8045129d00de001803713c907c64c0800313ca0afc4cb82d512d20b444de81c313be2dac37f89e88387000c20189e4837b000c6a389e483531b644c0418d8bda277a0bfc00313ca142c28789cd0056253a0bec0031a8227920b9c4bb13c105ae0d4870a82cf0aac11340ad8432002200bc0ad002d054e50789a30f2a256a092cafb0cfa2b1c22484a30249016e0de83650541007626084c70eb63dbc1a78ab702a605e4185805a8033006400e81ea828b0c04640411185c2131c2608431085d03ee13f8e4a81f305cc06780fa81cf1cbc45b8236802f1b5400b40e589ee0b1c0e140db82220c6a06cc3f10a8d005e00b847c80f312d402a8818802f005c103807901b22814343839501421a1c2ef85dd0822103c17282570651036603c8617002d02661c68a5a80f3036404c8079002d03660bf89f313b213e405083d901321cfc2f4861f0c2225d44fe8ed1052a2fac0da866313462a040b3807a813327640bf89f30a0a028404c8a0b000636f441f881f031902b622587010005022e435842880ef07fc11a820080db188407c406b8c2619f40728e14806f2ee44ee4003998e036c1cf89e102fa01ac001874300da278c01b8969061a088c34389df049605144cb406b82fa05fc386809900d626f403689e30c8621f41dc80da80d701b44f1864300d600dc4b48d6501b501b64f0803712d21b5c4c0806d137a0b340cd86d513ce05f439f8677161a1cb4381842118320b641c68499132e385403b86110f86277c524820c80db) (ReplayFast.packedGroup 6 0x261c0098f2b0dfe03ea03bc1cb076a01dc6c28c3081f7263404082d1139103ce041809b00ba23f403d40f1943a01f200bc01703e503be00b845681db005c0c340eb802e0a1a073c01703c1038600b82f881bb005c13a40d5802e07da069c01703f9034600b8ba0817b005c7be40b9802e3952059c0170f2d029e00b8aa0814b005c76540a1802e109a04fc0171a61027600b89728137005c4f84099802e22ea04bc017138d025600b875e8113005c4d04083802e2822040c017141d01ee00b89d680bf005c4ac405d802e27ea019c0170c4900ae00b8a16802700343268739002619dc1278a3080270034229874500d20342008c0a117de0584189830b04b21d2c07883e505c9003e00b8a14801b00341d680a11ce9003600b800d00061c0466d800f0d0e27f4507807b06de0e4400980110056055c0194013802e003466d807b001e0dbc1c880030e021a1c4fe8a0f0cee082c2f9831b02ae053c00989a30022005c50782b7058a27241e987491d5100ce00989a3058a0afc4e4833d131900ae00b800d00061c0466d800f0d0e27f4507807b06de0e4415b802b13460abc067895b0a062b72015c0170066283a009c017141e0abc15b8b128023005c00680030e02336c007868713fa283c33b8a2f0415003e0088637001a336c03d802b001e298c189849f01960e4402e80170056003466d80030e02283c18984f500f60c4400886df15ba004c0e98d35048227f415b89d903ba094c2ec405d8e5a336a007c00d0022003c03d804581f618e2019c2c5057e2724560898c80570034015873519b500ae00b800d00f6336c00187011aea268c507837d13920b143958013802e000c3808a0f19b628b4371820b0e8a3b82008c01700220034001870104c5004600b864f001a000c3808a0f00f6336c009838d0e5a1b040088017001a336c03d8d75053a000c3808a0f17a6009c0f4831517fe0d140934013802e00340018701141e01ec66d89a3002601a404b89c9058a3b843714013802e00340018701141e27f42f689a3148a01ec66d8af312ea004c3a3837d068209fc0448130802731ac4e4400f802e00340018701141e01ec66d821b01322a241f68a5b134611ec1be89c9001e0a6445783450fca0c540968032801f0034001870100f6336c04c89a314b62a24009821b01360fb400b800d19b601ec1be800f00061c0450789c90fca00ac360823b006707d44fe402b802e00340018701141e336c5f7801189ea2b744fe400d814237240068115002202dc10d802b0c7e19741f6863308c2011c760839a805702846e4800d022a0bd41058d41002e3b5a008c0a1099a1bfc006805f00260112006c0a1002202540064011802e02846e4805d00220c6c18f829904260f2c5478081142a00cc015408182c2057429f8869014900ce0508dc900220c7c10983cb151e0c4437f80370a0e05bc36f40118142025400b805d0142372450780111392020c16e82d1058a256c4c689a3013a00cc238401180ba02846e4833f1b72116c54481e501020042019c0170142372402e809d0576283c777803312b600242478503005502765448f4b08c23b02041c0171a8e283a02ec0a11b92017422d8635063e0d1400b86da80bb14fc0508dc900ba129c14281e5151e027c0528083012b1bfc266405d84260c7c11f863c801b02846e48463156614f402e8081001a352a040c017141e2a3c770400d894e084c77a823f063a36c4130800c80bf02846e4810f0a62017c52a8f6680bf02846e48081016e14c408a805f001a098478f84870cd634aa02fc0170142372404080b7141e045417a82411416198c298810f0d1212944fe805f119a0fa424180671dea08e411e86410b8a211c4248a8d10c6174437086ab035a0adc0ef81fb12e9020600b85310142372408a810f1426283c10d8a890c7a198c17a8641090e19ac50580671a56090411e820f150606b418581a7093627f402f8c3310aa215c42488650b8a1b7c35483e909de107c22089d8805701740508dc9005602dc2988a888057005c0508dc900ba283c0408063027e156409e86591a560a644f9809d0056002405c89c91dde2efc4ad408181423724040821b0909020600b80a100ba283c00889c90102118429f858513e62efc4ad8083014a3bbc0c84081814237240048219115e196202ec0a11b92118c02e810f022a03b400b841680bb005c23180130a8202846e48a13141e004455989c90ada01740b0858902aa057c4f98bbf0636256c33581350c6e0f9c33183fd1612351c05e80a7056e0b6c4d180f312ea034c021807c80bb2acc00980a11b9201746a58a8f012a032a02ec327151e2aa42678213047e098418e4045802e02846e480b7021e283c1fb8a4504b900460508dc9002200ac247853d008e0f8a015c01701423724507805d0102011c1bb837b08c201144d180d50a7e282c2c28d4713e60afc5e2898d00562762040c017014237245078a3f131a2bfc4ad8eef077901760508dc908c62acc04a815f008e02cc00640118102004402e40b384323c7c243889e80bb005c04080a11b92283c0528095008e28fc6a3805d1809025655980a1008a161462c8db2802302846e4813d01062acc0088a3f008e05fc2c2832a8107005c50784f51b921b8c602805d0166256c0a982dd13920ddc51f405d802e3724507898d05a2))) (q (q (ReplayFast.packedGroup 6 0x5415b8017033e00bc0528105006b0b9c042402f8086186c0e4802f0ca6002401a827080c7061c01980ed010e03bc02b861b00c61cf40668043056e005c38280650046053c0794087810e03bc031873d019a0054076818700ae00cc045809b016e15b42b98111029e005a05bc015010e03bc031873d019a061c07680330086015c15b80b70e0a051c1f98477087605042198da1083202941a38ad2828f1cf4219814f1d1d0506077873d002a03b415b83c5079a04146df80a4820b041438b40b7828203bc031873d019a0054041805d0cca0194076818700ae00cc0458043056e051c5b283c30792003c5f580a507fa10cc18d8c3f1c8a02da0a0c0ef00c61cf40a040878e26018e043816100c600540e280ef00ae29d40a0c7050199021e07780570e360d0c032806301da061c0198043056e050423b8167002e0e9431e8cb1020a021c0ff81f908760f1c6394167802a03b40c3805700860adc30d80f30865050602b814109120054077871b068601ac00b8709029d050607780ed030e015c019808b0f1212e40a0817100123c7c00b4141806603bc076818700ae022c3c48065056e050400b871b068601940318043074a18f46588105010e10fc0ff414181de03b40c380570066022c3c4871b0686010c15b861b002e03ce1d2863d0ce607fa045c753028209dc1af84c3117100ce0e980cd0e0a00ca042c2131dea011c0b3889e8067005401981d3019a003402b80ef002e00e60e18023868606040118689008e05fa019c1d3019a003400a807b010603bc02e80330ea6068c04d4033802a074c066800d01de00cc1a181c28067074c066801503860054041807b01de03b40c38057001a050404d84b30e3615040e980cd00ba19942fa82b700660354282843303aa011c1738105043621ec0fd808504ca00e404580f283ab020c03d809b09660f4c1e8816304ca169443380f283a7003402b818701de0adc39e81d306fa29d41a18c5083a701fc00a81c48303008c1f6863702aa054c0a78047001236e406d402f8d1200ba08ec11d0c6d05063a98e4b0e3609e4525411d829e019a074c11505ea011200ac14101da005415f80ef056e03a40068103165103a600a82bf01de03a44c185070302263445c8ddb01de1d44076827f15e2074c08e4181802a0afc09a8b9c81d3005415f80ef0206060202bc18701de03b402b800d04fe22f43a880e8839b004c2194187802a10e40c383c080af015c00b41bd8a8613c427384d701760bc202bc141056e03bc0de807f001a1cf4454805702ee0f4c1be81c58e1201aa0e1c70700d506f60778141019a00343838705086601ac4548057036705dc0b480b0828335040d940b1821e0a640a080b102a6000a0bfc17f001106c60aa811081d30d5c0a2409182aa0574088404d829e044200ac015023a367c0444015811213d400a8bb5036500be0aa8636802b03bc07680890872013415b80150c42010c13f81b1005e2d92026c04d0c4209fc12f80e90cfe0242017c0430c420d8425f8091005e266a0d8c9990a0e0222017cadd01110056044802f087203b407781811eca0054118804c8353043c00141a785120b5406041999b6e0c6a0c8c15b0221063605b816e82af055c15a4129825205620c3c2bd00bd05b61bb83191afe2d641e88c4702d905fe08a831a82fb1d447b04179880e0fac3bc413582fe0f040c38a2d02fa05e41e082b701de32fc618813516e9061e5da83c080231a1c39d8e3500221e820bec17d144905e61e081791306141c1e0817d1309060621c81cd01d905fe4c4817d8026261a0bcc4bb130d04b6355846d0d5d002e00589c1025a2b7209fc51b0086110c26184bd034236dc1c440c78af204fa012c025018d01161f68044824b1ce409241738a521592001c53d000505be29c8002816f02dc00141698aba000a0b3c531000504260848002821f043c0014115822a000a0b0c55b0005057e2c4800282bb1614001415b8aae000a0aac4610005054e2318002829f116c00141478d4200aa09fc665036103962bc80e4803300640cc413b838a3402063c745018d00d630d803481eb0bac07a41398ea60d9a048c61b0121007e00f81d481bf0dfc06f41358c36079a098c5431829012e10d804a804b1ce4012412d89ea025a08ec99500f5033675f80368183033404e400b92fa0b5c4a580fb197e03bc15b80c1001626ea060c0430a3603e408e400b856e03bc65f897d05ae252c1db80ef197e25f400589c2804f08a4013400b856e0b5c4a5841d0016072c06089a718620ce456282b116ba309c6a2841315123bba060c30d018230c2005c1cb001638c408e8b2b137504760e58043023903ee65f80ef056e03ec16882d7137e252c20189c1025a271403b8bc5137501de021861b00ed04b60778cbf01f60b4420189c1045e270a088c535000503ee65f80ef056e25f44c182dd128a13d40968111026225fc02180fb023b186c56280770f1a0472098c1d3130504b665f80ef03963a2c0988cbf01de072c4be82dd128a13d407dc0fb130904460888e8b05a204b4098cb1b12fd04b674582d105ba251407d8a271311044607782d105ba25140678cbf056e2b1207dc0ef197e188425780431d160adc07d8111025a03e42648b770e9e051c25284a30d920d842da864d118904b67458b6715b904462778adc81f7) (ReplayFast.packedGroup 6 0x282001c16100990006042800100ba00ac05380830016026c04b809900e20254070800f01ce2fac36c840708120f042a88707018e01ac42581190146312c001888b111a223c5f088430eee01041b6836b021501060418099012e031c42b8c33035a20ac68580bb07821f4c0d58089034601ec382804100be016415b809f0566027405e804302aa06c40d0816906950166063882b1a16207c662884b0232215c02c8165072e030c1d786a7029901660c581b9075e1abc2ce8d10808334b40204003905e19c40854001801603840428099012e026c04180a701da2224415888b17c201c404a80a304f6050c007888d108602a459d881f198a03bc382870700d6342c05d80b301721f1c44787770db20f0400a82250102200404480c50fa6016427181150b9a000403781b70492102c00f832307b6136414c842a8003002c0548085012e026c04180ed111a210c04c800f00e20384382870700d602540518889105602cc05c87c7111e1ddc36c83c1002a089404087d301120164271881f198a2cec13d811502861a2c09b811b0b3e10142a08001017e000c4728acf0c6a314a077c60108020702059c27b0d12045405e80b281db021403880a70016025407080a90e421c1c1ae806b0e0a028c345868900120454059c31b064236dc31a8161000502a6005808501cd029e00580e1012a01c4042866301471c14383806b034a028a042c0850056002c36c80fb0dc10216005808501431b6405040a3810e05a41a6810f03523b9c38d40a181f62c92042c00b13de17fc4df8b9f01e2355c635895112d6015c4cc407180e210ca040cb3b01ee15343d64079801627b2038c00b140236444f640638db2006e07d86e28017002c01b80b10036002c01b80630866002e27a800b0db21422005c01b00e2002c36c874f045e085c65f874c80171b64184800b093901ce2a58d12804f34f4372400b803601c436c8d47056e002c65f8ac5019e009a038c01b00a600dc03880b100c71c14031407180a610ca031c64d0e9e056c0328f8480a71b6400a8d468037134400d80b080a3186c0e7401b814602040798099012e020c08286d90782006c444888b111e212c3e9885717c21ddc029802b00ba173c619877b1f060ff40d681ab011201441e08097056e0b3c04f805f013a010c09f81a107d22d3c2e286410c79014604c885700ba1dec04b83c10fa63e0c0d58089010630cc0d685cf07fa212c08c882b0f8e10742cc805119f2042c03c826504da027403882ef008604fc03181f880e3029c039405381da028a028c36b04ce048c355864700f1006e1e08083012e026405180810e0a0214015805d00360adc16780b3013e017c04e851b008603e4028848b0b023e0c20480bd0012216c5db87af05e5014604080a30e0a0adc059851b008603e4029809f010a00ac0ad841d0b32014442a85cf18660ff40d6813f169e06440d4815d11523bfa028c82f0e0a21243e2805080a7056c12180530ce1014608c82b9056e01c408d810b0f66205c0288331015e12d41498193032e06fc619885710ca1abc13283a303f21c840e380538ada06c4004401b8e0a021402e882f01321664386801b0b0211ac7c1840919ba215442d885717d6212454f87c50f5e219427b811909da047467c80fd02b21e74064829101520a3c26d83a10b861aaa00dc0990e0a021402e841d0b321c3408887d10fd6215443185cf18661dec0d5801b06d6099c1248123065e01e200dc82f0e0a10742cc811b00361c841ae8c6500a621443e68cf900922e4c35580ef0255014e08d881702b610742cc81190216014408f84b51152019c35784c3029e122413683e9025606142e4401b82361c7c26f81210142006c029882114ee042a090ccf9154a0482088c82f0e0a212454f87c5023233e408582670ce201e443288570b9e1dec26f8111023b0fc432285c48223056468881b880f304b403c410b825e046c07e804907e2291a082c0f30106028c33280ed00b903ce6a084f50db2262401c86e281df0e8447240a3845a10ca050c81701450206050807b09e60354041803701321664386808100ba19943828b01171221543238645153e135409484d88103028401b8081016203b6382808582b60212066c79b02360d940644085819a0694042808702be05741a6810f077503363458689019a02fa06bc18b00921aaa00dc049003503360af800880f301e4357408582b602fc0d28084817f1a2c34480b7801204540b740b18e0e0652051c049096a062c35840a181ba3012045c6d90029021e454811c810b056c0c8814f02a636dc033818d021e0a62040c43314022a8c4e94073817e017a02dc10b10b2016a019c13500fe0adc01982cd014201ca03bc4590c6d01960a780e90005002e00582dd0dcd018e0c98c3c80af0bbc03b403985a2002a017c7090329005e3318083086619940c0805c802b005c00a80ef005e001c0064033802a03bc01787010102001c00b402f801a061c07680330086005402b80ef056e018c45c802f0e361cf406680170e0a00e40a080a50162019c732821305ce011a017c06301de03b40c380570066005415b8065005e0332032c8b9011601fc39e8173028a01840bb813d04e6028c1e98c4900120df406b821d05ce10ca017c70501de03b4031816900ce09e438e88b9030e015c019808b0086)) (q (ReplayFast.packedGroup 6 0x69c6a3400b800200ac001c0050012027400186d90782066c219800117ae1cf41c1872d094e01fc04d8009013a297407a805f0a860b4c5534003800a10cc00280a50082000a004c00900a600ba004c00b0066096c005800105d209fc3a8800905ea0e040a883d680130024326800104fe1d44367808d1526366a019c00105d20d0c1bb8b28805f0004005802b800e10ca005c00508660014000800b006e01fc00e8021809e0712005c71d000a0084382800b014900863828019003602c200ac001068605b2004c0010c9a09fc3a882e901be005417a800909823ac200ac17507020f5a008c433000b1b6400281350022069c27a80208023000400280110692000439e82e9011d00460088014803b12ec0004015805600543704011800a00040f7802c800b1b640178989000a25c40d38b10800b0004008800509ea0344175801c800b1b64002802f12ae27bc6828988806300041bb8dbe805f00140078bb4800700041bb888518ca36fc10c804b022a043c00488a900ce18dc253800280231b640088015000a2c944f740239152008c000402580020d0c0d94011811628b2005c001068600940088d4f005e049c193800b034a021a017c1b1016d002e000834300c2043c0d4804d02aa002a008c02500021c444548211002206a40aa8008804b00040b481611152019c1098034803f3cb4060400589ea001200dc0010ea6011c6328dbf14960044056401982b60242002c0d100021d4c36c8019000a28344c78a071b520adc25082d7039601445b4895d070210c40bd827b0562128c24b8d450b7608cc525400580321b640008753000a1b8c1b48bb500350076028807c80370adc4c4857f034e0b5c0e5805116d2255c4ea8381086205ec1f782b10946125c1fe85bb0a821de2002c0190db21b8c1b482b702b600043a9800504f6006c0d380c102063cb41458d5f11d9006e17481cb1c4e2da406f82b108620c3c0d84005800a000200cc6d9002a1b8a008c00106860dec38d831b020e22a2002c15f000605bc123810911510006008800f003600040e6801b0032000403f8011012e1b6409a871d0e1a020c015801d056e027c16780c100be0014414883d10aa026c2a1848d048a0174018809901ce33940bc85510b4201ec0b181bd00b2208441a8a770232015408981b910263454384816a800b006c00086d9026a025c00e82cf00be0adc03f801101360064041802b004a01742a18849153e04640398d1109aa001400f86410866060c384806b071a0abc0678eef06de01dc022401d800201fc36c81350036025c008809b0032020c0158025003a1edc414883d005d00c632283f117da0362017c09b00fe150c24682450132039c3848d990aa23624568806b00be02ec258838d055e0ad40c582ef035a02d404e401d800201fc36c81350036025c008809b0032020c01580250a862a7c3e280731a22135400281490c8210cc1468323064a01ac5708d5d0076012c00e402580ba150c04c8089002a016c01c802f107a0914246811b004a03dc085884d01b1009608c8a9b004900be01c805b0132212454f813b000a046468884d5064a012400f81490f8206ec10440198002006c008809b012e1b6409a85cd003200cc00a809f059e030402f812500ae00f421940198002004400d86d9026a0064000801b0399006603f809b0a86025c041802f0f6e1f443f58829107a218c01880e70aa236f46cc801900f6017c02b80ea8033026c0418543091a025c122809901ce36f46cc8ad10b4201ec02f84b100da015c04e819b03d600640f1803f023609243be832f01f900c604185cd00fe026c2a18097007200c42f480d301d6180404d8543011200e424682450132039c1ff8ad11b12138c02f84ab096203141fe8043088a0fa4611881b104a1fd43e68025021a03dc40287a908161c241ee81010a5500e605783311a0100c6044809b010601fc2a1848d048a173404c871d01ce0ffc5688d8909c612c406283fd08661d2c0ed81ad01ae03345a1402f8106173403f809b0a86025c04c8a9f0f8a01cc06c8d7b0262344426a805f00f605241f5802f053a015c04e80eb04da052c3be879d100600fc07381eb0f6a1ef45838843048a1234064840b09c900be0a487c5109202240128075003e0c8c192818300d600bc2e385e901d610cc34380930bba0e4420780da805f190421986870c7208140c481ad035e177c30d809c80371b6400880fb000200bc009801b0a0e297a017c01101fe018c008c00100fe0044032802e802300442194025833a0cbc03a401189ea004436c8001026a00e401880130049019639d8c01071e0c4c617836e8063004436c8001026a00c4034825a806300e4012c02b0dc9004627a80010022038c36c8135007208b4012803104d21b9201ec013010601fc2a1807b01aa037409884b3049a208454f881f101a20f449a84290b4a0ff401e81d90c8a11342394059903e20ac0de400b824e032a000c00100160102022c045033101063828036805b0054016400180820004005806500b20292032c00b006e070c00080410c9a019402080010c9a03a403781991d262b3a037c64d01d236dc67e804c80b31934074805900cb05840324059857636dc18d831f0716084c004806702aa05a40d4404d800605bc0b480668017002c007800b00c5010621980790016) (q (ReplayFast.packedGroup 3 0x2c0bd8009130e26740d382eb027200a405589d2801700244b78009003e111c4aa40038db2003c00580010006008403f400380160f0404d8009013a000c0448099000200dc0098007010603ac07380a501ca017c38280251152008c00b805d036a2eac619821506e20dcc42a840903a204ba009c433001700b4001c6d90002000c3a8801300160d0c1bb888500620054175858318760ad421e83d5031e09f410f400b8026002c27a800100061d44004802b070604d456381a7004d00ae0048e888027002c00080030012004c326802b06860ddc442803102fa30fc02581331b36045c17a854502ad00ae0048ccb12f6) (ReplayFast.packedGroup 2 0x686d9000e000400480030032001400d801d016200da004c003000e0004002801d0081001e00880018002000c3a9800b0012114c003800f0dc100260008007001217a410b8d3c801f00240d3800f131d002e0058432801f002400082b7034e16aa005c00912de002c303829d0012337a005c0030002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h43 h50 h53 h58 h59 h61 h64 h106 h107 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3642,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1002,(R Z4158 u53 53),Z1002,Z1002⟩,(R u43 Z1751 43),(R u50 Z2659 50)⟩,⟨⟨(R u71 Z312 71),Z3878,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1210,(R u70 Z1947 70),Z2839⟩,⟨⟨(R Z601 u5 5),Z3976,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1418,(R u43 Z2232 43),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z789,Z4054,Z789,Z789⟩,Z1566,(R u43 Z2399 43),Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3712,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1057,Z1820,Z2692⟩,⟨⟨(R u65 Z399 65),Z3907,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1344 u25 25) u59 59),(R u71 Z2000 71),Z2859⟩,⟨⟨(R u6 Z644 6),Z3992,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2270 u106 106) u107 107),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z873,Z4074,Z873,Z873⟩,Z1589,(R Z2458 u64 64),Z3433⟩⟩,⟨⟨⟨Z164,Z3761,Z164,Z164⟩,Z1105,Z1846,Z2753⟩,⟨⟨(R u43 Z484 43),Z3936,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1380,Z2045,Z2896⟩,⟨⟨Z682,Z4014,Z682,Z682⟩,Z1510,Z2329,Z3296⟩,⟨⟨Z925,Z4096,Z925,Z925⟩,Z1621,(R u50 Z2553 50),Z3517⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3825,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),Z1892,(R Z2805 u114 114)⟩,⟨⟨Z551,Z3954,Z551,Z551⟩,Z1402,(R u43 Z2188 43),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z732 71),Z4033,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1536,Z2371,Z3316⟩,⟨⟨Z972,(R Z4135 u53 53),Z972,Z972⟩,(R u65 Z1670 65),(R Z2643 u113 113),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4162,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u43 Z1763 43),(R u50 Z2663 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3883,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1269,Z1952,Z2844⟩,⟨⟨Z610,Z3980,Z610,Z610⟩,Z1422,(R u42 Z2236 42),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4059,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1571,Z2412,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3718,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1076 6),Z1825,(R Z2696 u114 114)⟩,⟨⟨(R u42 Z431 42),Z3914,(R u42 Z431 42),(R u42 Z431 42)⟩,(R (R Z1348 u25 25) u59 59),Z2005,(R Z2880 u64 64)⟩,⟨⟨(R u6 Z651 6),Z4000,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1485,Z2276,Z3257⟩,⟨⟨(R Z896 u114 114),Z4078,(R Z896 u114 114),(R Z896 u114 114)⟩,(R Z1609 u64 64),Z2464,Z3441⟩⟩,⟨⟨⟨Z190,Z3776,Z190,Z190⟩,(R u7 Z1127 7),Z1850,Z2768⟩,⟨⟨Z495,Z3942,Z495,Z495⟩,Z1384,Z2054,Z2906⟩,⟨⟨(R u7 Z700 7),Z4018,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1514,(R u42 Z2335 42),Z3300⟩,⟨⟨Z931,Z4100,Z931,Z931⟩,Z1628,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3568⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3830,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1176,(R u6 Z1918 6),Z2813⟩,⟨⟨Z557,Z3962,Z557,Z557⟩,Z1406,(R (R u43 (R Z2194 u41 41) 43) u59 59),(R u122 Z3089 122)⟩,⟨⟨Z755,Z4039,Z755,Z755⟩,Z1541,(R Z2380 u106 106),Z3320⟩,⟨⟨Z976,Z4139,Z976,Z976⟩,Z1693,Z2647,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,Z4166,Z1037,Z1037⟩,Z1778,Z2678⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3896,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1293 u25 25) u58 58),(R u7 Z1977 7),Z2849⟩,⟨⟨Z618,Z3984,Z618,Z618⟩,Z1456,Z2240,(R u122 Z3195 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4063,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1576,Z2424,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3724,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1091 70),Z1831,Z2730⟩,⟨⟨Z448,Z3927,Z448,Z448⟩,(R (R Z1372 u89 89) u123 123),Z2025,(R Z2885 u64 64)⟩,⟨⟨(R u70 Z667 70),(R Z4006 u53 53),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1493,Z2311,(R Z3261 u125 125)⟩,⟨⟨Z902,(R Z4085 u53 53),Z902,Z902⟩,(R Z1613 u64 64),Z2477,Z3501⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3783,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1142 71),(R (R Z1876 u5 5) u53 53),Z2783⟩,⟨⟨Z512,Z3946,Z512,Z512⟩,Z1388,(R u42 Z2132 42),Z2910⟩,⟨⟨(R u71 Z717 71),Z4024,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1519,(R u42 Z2342 42),Z3305⟩,⟨⟨Z939,Z4107,Z939,Z939⟩,Z1635,(R (R Z2616 u49 49) u59 59),Z3574⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3866,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1191,(R u6 Z1925 6),Z2824⟩,⟨⟨Z570,Z3968,Z570,Z570⟩,Z1410,(R u43 (R u42 Z2224 42) 43),(R u122 Z3093 122)⟩,⟨⟨Z771,Z4044,Z771,Z771⟩,Z1552,Z2384,Z3333⟩,⟨⟨Z981,Z4144,Z981,Z981⟩,(R u50 (R u42 Z1710 42) 50),(R u50 Z2651 50),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3696,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1045,(R Z1797 u107 107),Z2682⟩,⟨⟨Z368,Z3901,Z368,Z368⟩,(R u122 Z1315 122),(R u71 Z1993 71),Z2855⟩,⟨⟨(R Z627 u69 69),Z3988,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1476 u89 89) u125 125),Z2266,(R u122 Z3203 122)⟩,⟨⟨Z856,Z4069,Z856,Z856⟩,Z1584,Z2435,Z3410⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,(R u70 Z1099 70),Z1837,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z473 u106 106),Z3932,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1376,Z2038,Z2890⟩,⟨⟨(R u70 Z674 70),Z4010,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1500,(R (R Z2325 u105 105) u125 125),Z3292⟩,⟨⟨Z911,Z4089,Z911,Z911⟩,Z1617,Z2484,Z3510⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3789,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1150 71),Z1884,Z2794⟩,⟨⟨Z527,Z3950,Z527,Z527⟩,Z1392,(R (R u42 (R Z2141 u41 41) 42) u58 58),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z726 71),Z4029,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1532,Z2359,Z3309⟩,⟨⟨Z950,Z4111,Z950,Z950⟩,Z1639,Z2626,Z3579⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3874,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1200,(R u70 Z1940 70),Z2835⟩,⟨⟨Z577,Z3972,Z577,Z577⟩,Z1414,(R u43 Z2228 43),Z3097⟩,⟨⟨Z781,Z4048,Z781,Z781⟩,Z1562,(R u43 Z2388 43),Z3341⟩,⟨⟨Z998,Z4154,Z998,Z998⟩,(R (R Z1744 u106 106) u114 114),Z2655,Z3623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,(R Z4159 u53 53),Z1003,Z1003⟩,(R u43 Z1754 43),(R u50 Z2660 50)⟩,⟨⟨(R u71 Z313 71),Z3879,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1212,(R u70 Z1949 70),Z2840⟩,⟨⟨(R Z602 u5 5),Z3977,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1419,(R u43 Z2233 43),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z792,Z4055,Z792,Z792⟩,Z1567,(R u43 Z2401 43),Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3713,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1063 6),Z1822,Z2693⟩,⟨⟨(R u65 Z405 65),Z3908,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1345 u25 25) u59 59),(R u71 Z2002 71),Z2862⟩,⟨⟨(R u6 Z647 6),Z3997,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,(R (R Z2271 u106 106) u107 107),Z3245⟩,⟨⟨Z882,Z4075,Z882,Z882⟩,Z1592,(R Z2460 u64 64),Z3434⟩⟩,⟨⟨⟨Z187,Z3762,Z187,Z187⟩,Z1110,Z1847,(R u50 Z2764 50)⟩,⟨⟨(R u43 Z487 43),Z3937,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1381,Z2048,Z2901⟩,⟨⟨Z686,Z4015,Z686,Z686⟩,Z1511,(R u42 Z2330 42),Z3297⟩,⟨⟨Z926,(R Z4097 u53 53),Z926,Z926⟩,Z1622,(R u50 Z2560 50),Z3563⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3827,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,Z1895,Z2806⟩,⟨⟨Z552,Z3955,Z552,Z552⟩,Z1403,(R (R u43 (R Z2191 u41 41) 43) u59 59),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z739,Z4034,Z739,Z739⟩,Z1537,(R Z2376 u106 106),Z3317⟩,⟨⟨Z973,Z4136,Z973,Z973⟩,(R u65 Z1673 65),(R (R Z2644 u113 113) u123 123),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,Z4163,Z1032,Z1032⟩,Z1769,Z2664⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3884,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1283,Z1958,Z2845⟩,⟨⟨Z612,Z3981,Z612,Z612⟩,Z1427,(R u42 Z2237 42),(R u61 (R Z3129 u53 53) 61)⟩,⟨⟨(R u65 Z821 65),Z4060,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1572,Z2416,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3719,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1077 6),Z1827,(R Z2697 u114 114)⟩,⟨⟨Z433,Z3916,Z433,Z433⟩,Z1365,Z2011,(R Z2881 u64 64)⟩,⟨⟨(R u6 Z653 6),Z4003,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1487,(R Z2298 u41 41),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z897 u114 114),Z4081,(R Z897 u114 114),(R Z897 u114 114)⟩,(R Z1610 u64 64),Z2465,Z3446⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3778,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1129 7),Z1851,(R u50 Z2771 50)⟩,⟨⟨Z501,Z3943,Z501,Z501⟩,Z1385,Z2059,Z2907⟩,⟨⟨(R u7 Z703 7),Z4019,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1516,(R u42 Z2336 42),Z3302⟩,⟨⟨Z933,Z4101,Z933,Z933⟩,Z1629,(R (R u50 Z2567 50) u58 58),Z3569⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3831,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1178,(R u6 Z1920 6),Z2814⟩,⟨⟨Z560,Z3963,Z560,Z560⟩,Z1407,(R (R u43 Z2195 43) u59 59),(R u122 Z3090 122)⟩,⟨⟨Z758,Z4040,Z758,Z758⟩,Z1543,(R Z2381 u106 106),Z3321⟩,⟨⟨Z977,Z4141,Z977,Z977⟩,(R u50 (R u42 Z1701 42) 50),(R u50 Z2648 50),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1039,Z4167,Z1039,Z1039⟩,Z1784,Z2679⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3897,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1294 u25 25) u58 58),(R u7 Z1978 7),Z2850⟩,⟨⟨Z619,Z3985,Z619,Z619⟩,Z1457,Z2241,(R u122 Z3196 122)⟩,⟨⟨Z845,Z4064,Z845,Z845⟩,Z1578,(R Z2430 u107 107),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1093 70),Z1832,Z2736⟩,⟨⟨Z450,Z3928,Z450,Z450⟩,(R Z1373 u123 123),Z2028,Z2887⟩,⟨⟨(R u70 Z668 70),Z4007,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1494,Z2317,(R Z3262 u123 123)⟩,⟨⟨Z905,Z4086,Z905,Z905⟩,Z1614,Z2479,Z3505⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3784,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1144 71),Z1880,Z2787⟩,⟨⟨(R Z522 u107 107),Z3947,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1389,(R u42 Z2135 42),Z2911⟩,⟨⟨(R u71 Z720 71),Z4026,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1520,Z2353,Z3306⟩,⟨⟨Z942,(R Z4108 u53 53),Z942,Z942⟩,Z1636,(R (R Z2618 u49 49) u59 59),Z3575⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3868,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1194,Z1926,(R Z2832 u53 53)⟩,⟨⟨Z574,(R Z3969 u53 53),Z574,Z574⟩,Z1411,(R u43 (R u42 Z2225 42) 43),(R u122 Z3094 122)⟩,⟨⟨Z772,Z4045,Z772,Z772⟩,Z1553,Z2385,Z3335⟩,⟨⟨Z986,Z4145,Z986,Z986⟩,Z1720,Z2652,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3707,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1048,(R Z1798 u107 107),Z2683⟩,⟨⟨(R u1 Z379 1),Z3902,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1316 u89 89),(R u71 Z1994 71),Z2856⟩,⟨⟨(R Z628 u69 69),Z3989,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1477 u89 89) u125 125),Z2267,(R Z3208 u125 125)⟩,⟨⟨(R u50 Z860 50),Z4071,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1585,Z2444,Z3422⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,(R u70 Z1100 70),Z1839,(R Z2750 u125 125)⟩,⟨⟨Z474,Z3933,Z474,Z474⟩,Z1377,Z2039,Z2891⟩,⟨⟨(R u70 Z676 70),Z4011,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1505,(R Z2326 u125 125),Z3293⟩,⟨⟨Z913,Z4090,Z913,Z913⟩,Z1618,Z2485,Z3512⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3791,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1152 71),Z1886,(R Z2800 u114 114)⟩,⟨⟨Z528,Z3951,Z528,Z528⟩,Z1393,(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨⟨(R u71 Z727 71),Z4030,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1533,Z2363,Z3310⟩,⟨⟨Z951,Z4112,Z951,Z951⟩,Z1640,Z2639,Z3589⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3875,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1202,(R u70 Z1941 70),Z2836⟩,⟨⟨Z578,Z3973,Z578,Z578⟩,Z1415,(R u43 Z2229 43),Z3098⟩,⟨⟨Z784,Z4049,Z784,Z784⟩,Z1563,(R u43 Z2389 43),Z3351⟩,⟨⟨Z999,Z4155,Z999,Z999⟩,(R (R Z1745 u106 106) u114 114),Z2656,Z3625⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,(R Z4160 u53 53),Z1004,Z1004⟩,(R u43 Z1757 43),(R u50 Z2661 50)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3881,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1213,(R u70 Z1950 70),Z2841⟩,⟨⟨(R Z604 u5 5),Z3978,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1420,(R u42 Z2234 42),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u1 Z795 1),Z4057,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1569,Z2410,Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3715,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1069 6),Z1823,(R Z2694 u114 114)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3910,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1346 u25 25) u59 59),(R u71 Z2003 71),Z2863⟩,⟨⟨(R u6 Z648 6),Z3998,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1482,(R (R Z2272 u106 106) u107 107),Z3246⟩,⟨⟨Z892,Z4076,Z892,Z892⟩,Z1595,(R Z2461 u64 64),Z3437⟩⟩,⟨⟨⟨Z188,Z3763,Z188,Z188⟩,(R u7 Z1116 7),Z1848,(R u50 Z2765 50)⟩,⟨⟨(R u43 Z490 43),Z3938,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1382,Z2049,Z2902⟩,⟨⟨(R u7 Z691 7),Z4016,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1512,Z2332,Z3298⟩,⟨⟨Z928,Z4098,Z928,Z928⟩,Z1623,(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3564⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3828,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,(R Z1900 u69 69),Z2811⟩,⟨⟨Z553,Z3956,Z553,Z553⟩,Z1404,(R u43 (R Z2192 u41 41) 43),(R (R (R Z3076 u58 58) u59 59) u188 188)⟩,⟨⟨Z749,Z4035,Z749,Z749⟩,Z1539,(R Z2377 u106 106),Z3318⟩,⟨⟨Z974,Z4137,Z974,Z974⟩,(R u65 Z1679 65),(R Z2645 u123 123),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1034,Z4164,Z1034,Z1034⟩,Z1773,Z2665⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3885,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1291 u25 25) u58 58),(R u7 Z1965 7),Z2846⟩,⟨⟨Z613,Z3982,Z613,Z613⟩,Z1428,(R u42 Z2238 42),Z3158⟩,⟨⟨(R u65 Z824 65),Z4061,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1573,Z2418,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3721,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1086 70),Z1828,(R Z2699 u114 114)⟩,⟨⟨(R u42 Z437 42),Z3922,(R u42 Z437 42),(R u42 Z437 42)⟩,(R (R Z1370 u89 89) u123 123),Z2019,Z2882⟩,⟨⟨(R u70 Z661 70),Z4004,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1488,Z2304,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z898,Z4082,Z898,Z898⟩,(R Z1611 u64 64),Z2470,Z3472⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3780,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1130 7),Z1852,Z2781⟩,⟨⟨Z503,Z3944,Z503,Z503⟩,Z1386,Z2060,Z2908⟩,⟨⟨(R u7 Z706 7),Z4020,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1517,(R u42 Z2340 42),Z3303⟩,⟨⟨Z935,Z4104,Z935,Z935⟩,Z1633,Z2594,Z3570⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3854,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1181,(R u6 Z1921 6),Z2815⟩,⟨⟨Z566,Z3964,Z566,Z566⟩,Z1408,(R (R u43 (R Z2196 u41 41) 43) u59 59),(R u122 Z3091 122)⟩,⟨⟨Z760,Z4042,Z760,Z760⟩,Z1544,Z2382,Z3328⟩,⟨⟨Z978,(R Z4142 u53 53),Z978,Z978⟩,(R u50 Z1705 50),(R u50 Z2649 50),Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3674,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1041,(R Z1794 u107 107),Z2680⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3898,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1295 u58 58),(R u71 Z1988 71),Z2853⟩,⟨⟨Z622,Z3986,Z622,Z622⟩,Z1462,Z2242,Z3198⟩,⟨⟨Z847,Z4065,Z847,Z847⟩,Z1579,(R Z2433 u107 107),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3737,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1095 70),Z1833,Z2742⟩,⟨⟨Z459,(R Z3929 u53 53),Z459,Z459⟩,(R (R Z1374 u89 89) u123 123),Z2033,Z2888⟩,⟨⟨(R u70 Z670 70),Z4008,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1496,(R (R Z2323 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z907,Z4087,Z907,Z907⟩,Z1615,Z2482,Z3508⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3786,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),Z1881,Z2788⟩,⟨⟨(R Z525 u107 107),Z3948,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1390,(R (R u42 (R Z2138 u41 41) 42) u58 58),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z721 71),(R Z4027 u53 53),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1522,Z2357,Z3307⟩,⟨⟨Z945,Z4109,Z945,Z945⟩,Z1637,(R Z2619 u59 59),Z3577⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3870,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1196,(R u70 Z1935 70),Z2833⟩,⟨⟨Z575,(R Z3970 u53 53),Z575,Z575⟩,Z1412,(R u43 (R u42 Z2226 42) 43),Z3095⟩,⟨⟨Z775,Z4046,Z775,Z775⟩,Z1558,Z2386,Z3337⟩,⟨⟨Z994,Z4146,Z994,Z994⟩,(R Z1742 u114 114),Z2653,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3708,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1051 u69 69),Z1799,Z2690⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3904,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1322,(R u71 Z1997 71),Z2857⟩,⟨⟨(R Z630 u69 69),Z3990,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1478 u125 125),Z2268,Z3211⟩,⟨⟨(R u50 Z863 50),(R Z4072 u53 53),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1586,Z2450,Z3424⟩⟩,⟨⟨⟨Z162,Z3759,Z162,Z162⟩,(R u70 Z1102 70),Z1841,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u43 Z478 43),Z3934,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1378,Z2042,Z2892⟩,⟨⟨(R u70 Z677 70),Z4012,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1508,(R (R Z2327 u105 105) u125 125),Z3294⟩,⟨⟨Z916,Z4093,Z916,Z916⟩,Z1619,Z2486,Z3514⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3792,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1153 71),Z1889,(R Z2801 u114 114)⟩,⟨⟨Z529,Z3952,Z529,Z529⟩,Z1394,(R (R u42 Z2143 42) u58 58),Z3052⟩,⟨⟨(R u71 Z729 71),Z4031,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2365,Z3311⟩,⟨⟨Z952,Z4132,Z952,Z952⟩,(R u1 Z1653 1),(R (R Z2641 u113 113) u123 123),Z3591⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3876,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1204,(R u70 Z1944 70),Z2837⟩,⟨⟨Z579,Z3974,Z579,Z579⟩,Z1416,(R u43 Z2230 43),(R Z3103 u123 123)⟩,⟨⟨Z786,Z4050,Z786,Z786⟩,Z1564,Z2392,Z3352⟩,⟨⟨Z1000,Z4156,Z1000,Z1000⟩,Z1746,Z2657,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4161 u53 53),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u43 Z1760 43),(R u50 Z2662 50)⟩,⟨⟨Z315,Z3882,Z315,Z315⟩,Z1214,(R u70 Z1951 70),Z2843⟩,⟨⟨Z609,Z3979,Z609,Z609⟩,Z1421,(R u42 Z2235 42),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u1 Z798 1),(R Z4058 u53 53),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1570,Z2411,Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3716,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1071 6),Z1824,(R Z2695 u114 114)⟩,⟨⟨Z421,Z3912,Z421,Z421⟩,(R Z1347 u59 59),(R u71 Z2004 71),Z2875⟩,⟨⟨(R u6 Z650 6),Z3999,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1483,(R (R Z2273 u106 106) u107 107),Z3247⟩,⟨⟨(R Z895 u114 114),Z4077,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1608,Z2462,Z3439⟩⟩,⟨⟨⟨Z189,Z3775,Z189,Z189⟩,(R u7 Z1120 7),Z1849,(R u50 Z2766 50)⟩,⟨⟨(R u43 Z493 43),Z3941,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1383,Z2051,Z2904⟩,⟨⟨(R u7 Z697 7),Z4017,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,(R u42 Z2334 42),Z3299⟩,⟨⟨Z929,Z4099,Z929,Z929⟩,Z1627,(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3566⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3829,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1172,(R Z1901 u69 69),Z2812⟩,⟨⟨Z554,Z3961,Z554,Z554⟩,Z1405,(R (R u43 (R Z2193 u41 41) 43) u59 59),(R (R (R Z3078 u58 58) u64 64) u188 188)⟩,⟨⟨Z751,Z4036,Z751,Z751⟩,Z1540,(R Z2378 u106 106),Z3319⟩,⟨⟨Z975,Z4138,Z975,Z975⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2646 u113 113) u123 123),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,Z4165,Z1035,Z1035⟩,Z1775,Z2667⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3886,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1292 u25 25) u58 58),(R u7 Z1976 7),Z2847⟩,⟨⟨Z616,Z3983,Z616,Z616⟩,(R Z1449 u25 25),(R u42 Z2239 42),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4062,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1575,Z2422,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3722,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1089 70),Z1830,Z2729⟩,⟨⟨(R u42 Z440 42),Z3924,(R u42 Z440 42),(R u42 Z440 42)⟩,(R (R Z1371 u89 89) u123 123),Z2022,(R Z2884 u64 64)⟩,⟨⟨(R u70 Z664 70),(R Z4005 u53 53),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1492,Z2306,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z900,Z4084,Z900,Z900⟩,(R Z1612 u64 64),Z2473,Z3479⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3782,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),(R (R Z1875 u5 5) u53 53),Z2782⟩,⟨⟨Z506,Z3945,Z506,Z506⟩,Z1387,Z2061,Z2909⟩,⟨⟨(R u71 Z714 71),Z4023,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1518,(R u42 Z2341 42),Z3304⟩,⟨⟨Z937,Z4105,Z937,Z937⟩,Z1634,(R (R Z2615 u49 49) u59 59),Z3572⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3861,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1190,(R u6 Z1923 6),Z2823⟩,⟨⟨Z568,Z3967,Z568,Z568⟩,Z1409,Z2223,(R u122 Z3092 122)⟩,⟨⟨Z769,(R Z4043 u53 53),Z769,Z769⟩,Z1547,(R u43 Z2383 43),Z3331⟩,⟨⟨Z979,Z4143,Z979,Z979⟩,(R u50 (R u42 Z1707 42) 50),(R u50 Z2650 50),Z3617⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,Z1043,(R Z1796 u107 107),Z2681⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3900,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1312,(R u71 Z1991 71),Z2854⟩,⟨⟨Z625,Z3987,Z625,Z625⟩,Z1468,Z2243,(R u122 Z3201 122)⟩,⟨⟨(R u50 Z854 50),Z4068,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1581,(R Z2434 u107 107),Z3403⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3749,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1097 70),Z1836,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z472 u106 106),(R Z3930 u53 53),(R Z472 u106 106),(R Z472 u106 106)⟩,Z1375,Z2034,Z2889⟩,⟨⟨(R u70 Z673 70),Z4009,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1499,(R Z2324 u105 105),Z3291⟩,⟨⟨Z909,Z4088,Z909,Z909⟩,Z1616,Z2483,Z3509⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3787,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1148 71),Z1883,Z2793⟩,⟨⟨(R Z526 u107 107),Z3949,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1391,(R (R u42 (R Z2140 u41 41) 42) u58 58),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z723 71),Z4028,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1523,Z2358,Z3308⟩,⟨⟨Z947,Z4110,Z947,Z947⟩,Z1638,(R (R Z2620 u49 49) u59 59),Z3578⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3873,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1198,(R u70 Z1938 70),Z2834⟩,⟨⟨Z576,Z3971,Z576,Z576⟩,Z1413,(R u43 (R u42 Z2227 42) 43),Z3096⟩,⟨⟨Z777,Z4047,Z777,Z777⟩,Z1561,(R u43 Z2387 43),Z3339⟩,⟨⟨Z996,(R Z4153 u53 53),Z996,Z996⟩,(R (R Z1743 u106 106) u114 114),Z2654,Z3621⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3710,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1053 u69 69),Z1810,Z2691⟩,⟨⟨(R u65 Z396 65),Z3906,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1328,(R u71 Z1999 71),Z2858⟩,⟨⟨Z633,Z3991,Z633,Z633⟩,(R (R Z1479 u89 89) u125 125),Z2269,(R u61 Z3227 61)⟩,⟨⟨Z872,Z4073,Z872,Z872⟩,Z1587,(R Z2456 u64 64),Z3432⟩⟩,⟨⟨⟨Z163,Z3760,Z163,Z163⟩,(R u70 Z1103 70),Z1842,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u43 Z481 43),Z3935,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1379,Z2043,Z2893⟩,⟨⟨(R u70 Z679 70),Z4013,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1509,(R (R Z2328 u105 105) u125 125),Z3295⟩,⟨⟨Z919,Z4094,Z919,Z919⟩,Z1620,Z2487,Z3515⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3823,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1155 71),Z1890,(R Z2804 u114 114)⟩,⟨⟨Z550,Z3953,Z550,Z550⟩,Z1395,(R u43 Z2175 43),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z730 71),Z4032,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1535,Z2369,Z3315⟩,⟨⟨Z956,Z4134,Z956,Z956⟩,(R (R Z1661 u41 41) u49 49),(R (R Z2642 u113 113) u123 123),Z3594⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3877,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1207,(R u70 Z1946 70),Z2838⟩,⟨⟨Z580,Z3975,Z580,Z580⟩,Z1417,(R u43 Z2231 43),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z787,Z4051,Z787,Z787⟩,Z1565,(R u43 Z2394 43),Z3353⟩,⟨⟨Z1001,Z4157,Z1001,Z1001⟩,(R u43 Z1748 43),(R u50 Z2658 50),Z3629⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
