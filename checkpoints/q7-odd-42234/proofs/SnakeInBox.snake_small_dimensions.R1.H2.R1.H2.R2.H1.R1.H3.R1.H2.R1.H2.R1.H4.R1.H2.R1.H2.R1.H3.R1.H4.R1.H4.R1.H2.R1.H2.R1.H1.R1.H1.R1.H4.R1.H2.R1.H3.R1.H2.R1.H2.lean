import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 2072701) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 138549740404776) (lf 55528357437477) (lf 55528357437477)) (lf 4228358177) (lf 6510321755)) (node (node (lf 385055) (lf 3260687) (lf 385055) (lf 385055)) (node (lf 1342104577880981547) (lf 139653278580836) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 7896134315035445444742) (lf 9371950412022486253726)) (node (node (lf 118209782161559) (lf 3252619) (lf 118209782161559) (lf 118209782161559)) (lf 483379) (lf 5436465227) (lf 62129454243913)) (node (node (lf 10805813397) (lf 1917063) (lf 10805813397) (lf 10805813397)) (lf 279256166205636650) (lf 423386749323493398) (lf 132507057823917))) (node (node (node (lf 73733) (lf 1153060608667254972) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 119859250413626) (lf 56628003282983) (lf 56628003282983)) (lf 3615931174303144902723) (lf 139103322218715)) (node (node (lf 270353) (lf 3178789) (lf 270353) (lf 270353)) (lf 7315234859) (lf 128107132035271) (lf 141302345474265)) (node (node (lf 3246879176145877762056) (lf 12482723845) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 32988704571412) (lf 44535523156041) (lf 136904835916005)) (node (node (lf 6375596055) (lf 12483436602) (lf 6375596055) (lf 6375596055)) (lf 8389107771) (lf 53332287348761) (lf 17114734767))) (node (node (node (lf 1630343) (lf 141304358904033) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 136352864600136) (lf 127005338427555) (lf 127005338427555)) (lf 112713432342723) (lf 53332690001951)) (node (node (lf 10134659219) (lf 3309873) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 1486230763086635074) (lf 59930162520133)) (node (node (lf 7969822190145161560200) (lf 16107044869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552431766) (lf 132506252353741) (lf 132506789159081)) (node (node (lf 6509830175) (lf 16107315312) (lf 6509830175) (lf 6509830175)) (lf 138551150198956) (lf 123709622509721) (lf 62129722499121))) (node (node (node (lf 630813) (lf 3293443) (lf 630813) (lf 630813)) (node (lf 101716705222823) (lf 131956025983066) (lf 101716705222823) (lf 101716705222823)) (lf 56630151012419) (lf 123710025195679)) (node (node (lf 1237015) (lf 3260747) (lf 1237015) (lf 1237015)) (lf 1564847) (lf 6241787981) (lf 57181517660230)) (node (node (lf 837756402579759250) (lf 12214919222) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639529) (lf 5570600981) (lf 68727060930605)) (node (node (lf 6644080675) (lf 15704719384) (lf 6644080675) (lf 6644080675)) (lf 69823216705583) (lf 423388948615282762) (lf 679987)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389361724) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 117659958689846) (lf 95119098552483) (lf 95119098552483)) (lf 34088887451696) (lf 6241869853)) (node (node (lf 1302673) (lf 3211543) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 138553901154406) (lf 129204227498147) (lf 129204227498147)) (lf 8486466157489704943750) (lf 53332690018337)) (node (node (lf 118209782210711) (lf 1105925) (lf 118209782210711) (lf 118209782210711)) (lf 3691405347) (lf 6375989323) (lf 57731273269289)) (node (node (lf 14832345237) (lf 16644104312) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 122060287959238) (lf 9298240007368016167084))) (node (node (node (lf 1122437) (lf 8523595838) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 15704997946) (lf 56628540137507) (lf 56628540137507)) (lf 111063963566275) (lf 139103322218701)) (node (node (lf 1319057) (lf 3162407) (lf 1319057) (lf 1319057)) (lf 4094009381) (lf 128107132035269) (lf 8302034753247350751392)) (node (node (lf 119307817394327) (lf 14362001413) (lf 119307817394327) (lf 119307817394327)) (lf 34638307581975) (lf 62127843418185) (lf 132506789404873)) (node (node (lf 12819112095) (lf 14362484822) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 6510288969) (lf 17114685647))) (node (node (node (lf 79791760533807327459983364) (lf 1157564759124410608) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 123159664394326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 918844288368394372) (lf 69825364451415)) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 120410282221763) (lf 486445941139456068)) (node (node (lf 50031738740763) (lf 16912449541) (lf 50031738740763) (lf 50031738740763)) (lf 3825655849) (lf 8855446076609906966672) (lf 9150634525732254580904)) (node (node (lf 6509830169) (lf 16912621692) (lf 6509830169) (lf 6509830169)) (lf 4228341815) (lf 136904298930377) (lf 508966138500743216))) (node (node (node (lf 1417361) (lf 3211529) (lf 1417361) (lf 1417361)) (node (lf 101716168319113) (lf 125359358771296) (lf 101716168319113) (lf 101716168319113)) (lf 98531217785703672605851654) (lf 140202833862863)) (node (node (lf 47830836387863) (lf 3342673) (lf 47830836387863) (lf 47830836387863)) (lf 3288703017) (lf 7315628109) (lf 57181517430822)) (node (node (lf 4093878299) (lf 13422878792) (lf 4093878299) (lf 4093878299)) (lf 8120639513) (lf 50583441129540) (lf 13429788193594314162220)) (node (node (lf 6644129827) (lf 139648178307096) (lf 6644129827) (lf 6644129827)) (lf 96114251522628260181950494) (lf 423388398255423514) (lf 2072805)))) (node (node (node (node (lf 1204359) (lf 17249050861) (lf 1204359) (lf 1204359)) (node (lf 774711505958748292) (lf 126456051843126) (lf 774711505958748292) (lf 774711505958748292)) (lf 32989107322912) (lf 8389402717)) (node (node (lf 1433735) (lf 3162395) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 16913350780) (lf 129205167055019) (lf 129205167055019)) (lf 3837319128084159971396) (lf 436900847076114464)) (node (node (lf 1253401) (lf 1089553) (lf 1253401) (lf 1253401)) (lf 3825623061) (lf 1712335) (lf 66527500738633)) (node (node (lf 2214846491) (lf 17046757502) (lf 2214846491) (lf 2214846491)) (lf 104466222637210) (lf 122060220711062) (lf 16175161575))) (node (node (node (lf 1105927) (lf 17249067199) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 139650460008506) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5167947843) (lf 1135030266232406172)) (node (node (lf 1543675923) (lf 3326247) (lf 1543675923) (lf 1543675923)) (lf 11611234469) (lf 128107668906121) (lf 9445746396616225063072)) (node (node (lf 101715094446217) (lf 15033171973) (lf 101715094446217) (lf 101715094446217)) (lf 279253966913847318) (lf 101553901283135817486237712) (lf 128108608430249)) (node (node (lf 14966579355) (lf 15033573472) (lf 14966579355) (lf 14966579355)) (lf 1024061) (lf 5973286937) (lf 1144046262452797646))) (node (node (node (lf 7379382255801213173892) (lf 3162371) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 131955757547606) (lf 26940786663461) (lf 26940786663461)) (lf 1026932878649892996) (lf 69825364418639)) (node (node (lf 172051) (lf 3162439) (lf 172051) (lf 172051)) (lf 11879702695) (lf 129207314800843) (lf 15906709733)) (node (node (lf 10404369013426501156891) (lf 1187847) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3825655833) (lf 680003) (lf 130307900137643)) (node (node (lf 725166411895472272) (lf 100065759117336) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228309039) (lf 1117015867454570696) (lf 16175145137))) (node (node (node (lf 1679493) (lf 3195149) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 136354475212896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118210990497987) (lf 122610245099679)) (node (node (lf 47832447049751) (lf 3211615) (lf 47832447049751) (lf 47832447049751)) (lf 91882494582086001678942224) (lf 14027432133) (lf 15503777959)) (node (node (lf 6241394717) (lf 14630838362) (lf 6241394717) (lf 6241394717)) (lf 136901614297241) (lf 50583441014804) (lf 132507057873069)) (node (node (lf 11476983971) (lf 117659019165736) (lf 11476983971) (lf 11476983971)) (lf 140200551866543) (lf 122610245001371) (lf 17249018073)))) (node (node (node (node (lf 1597587) (lf 141304224522429) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (lf 6644342851) (lf 8389369933)) (node (node (lf 1695919) (lf 3178785) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 139654083887216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 3837319128084159954952) (lf 141302345490649)) (node (node (lf 48932092846103) (lf 11274616837) (lf 48932092846103) (lf 48932092846103)) (lf 4093943829) (lf 14966972615) (lf 66528037642281)) (node (node (lf 2080595991) (lf 11275477032) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 8120901719) (lf 17114734823))) (node (node (node (lf 581639) (lf 141304359002353) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 125357748158536) (lf 100617059377319) (lf 100617059377319)) (lf 55530505183301) (lf 69825498701915)) (node (node (lf 1812127763) (lf 3260715) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 8560262138234951729288) (lf 6913024067)) (node (node (lf 7969714099905612644488) (lf 15435874309) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642742935) (lf 132505178595529) (lf 136904835899593)) (node (node (lf 8191210140627843104918) (lf 15436226662) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107741) (lf 66526963769369) (lf 1144046262184165550))) (node (node (node (lf 630801) (lf 3227907) (lf 630801) (lf 630801)) (node (lf 3837174991453258285064) (lf 123159932829786) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 47834058006599) (lf 105785658223678075989245982)) (node (node (lf 237589) (lf 3342663) (lf 237589) (lf 237589)) (lf 12819226795) (lf 5436448843) (lf 128108474179749)) (node (node (lf 102815008776339) (lf 10201653272) (lf 102815008776339) (lf 102815008776339)) (lf 466985) (lf 5839151123) (lf 68727060930661)) (node (node (lf 1335331) (lf 119856968712216) (lf 1335331) (lf 1335331)) (lf 8523341855) (lf 1794139) (lf 141303419117745))) (node (node (node (lf 918828892453732484) (lf 3326221) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 15705342052) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023060679) (lf 140202699579551)) (node (node (lf 100615582834835) (lf 3178861) (lf 100615582834835) (lf 100615582834835)) (lf 797232803100295312) (lf 15906480325) (lf 66527500755045)) (node (node (lf 10805813403) (lf 15301927012) (lf 10805813403) (lf 10805813403)) (lf 136351858475160) (lf 423386749323591750) (lf 139104127639757)) (node (node (lf 55528088969251) (lf 126455112319016) (lf 55528088969251) (lf 55528088969251)) (lf 860289795624386718) (lf 999920078253801626) (lf 16711884985))))) (node (node (node (node (node (lf 286739) (lf 68726792364093) (lf 286739) (lf 286739)) (node (lf 6778331173) (lf 139649252048936) (lf 6778331173) (lf 6778331173)) (lf 4228325425) (lf 68725987057755)) (node (node (lf 647199) (lf 3293455) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 15705358438) (lf 102816082665643) (lf 102816082665643)) (lf 8486430125394151096454) (lf 1843297)) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (lf 417827) (lf 5436465223) (lf 62129454243881)) (node (node (lf 12684894365) (lf 16107044871) (lf 12684894365) (lf 12684894365)) (lf 279256166205636634) (lf 423386199232135190) (lf 139104396091597))) (node (node (node (lf 172037) (lf 2089087) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 123157785346106) (lf 56628540153895) (lf 56628540153895)) (lf 13356277955) (lf 123709890977949)) (node (node (lf 401425) (lf 3195173) (lf 401425) (lf 401425)) (lf 3288703013) (lf 114912455614601) (lf 141302345474209)) (node (node (lf 119307280507029) (lf 12483338298) (lf 119307280507029) (lf 119307280507029)) (lf 32989107224596) (lf 62127843434569) (lf 128108608659657)) (node (node (lf 6375858207) (lf 13422362641) (lf 6375858207) (lf 6375858207)) (lf 4094124077) (lf 66526426882121) (lf 17114685671))) (node (node (node (lf 1122313) (lf 141304224751841) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 138551887888456) (lf 127005875298467) (lf 127005875298467)) (lf 125907571876035) (lf 69825498701903)) (node (node (lf 10403094675) (lf 3162431) (lf 10403094675) (lf 10403094675)) (lf 3288719403) (lf 1486237360290627659) (lf 59930162520101)) (node (node (lf 1269787) (lf 16107217008) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 132506252353737) (lf 136904835670185)) (node (node (lf 2214830105) (lf 16643981329) (lf 2214830105) (lf 2214830105)) (lf 138551150198940) (lf 136903762043081) (lf 62129655578704))) (node (node (node (lf 630829) (lf 3326211) (lf 630829) (lf 630829)) (node (lf 128104984289447) (lf 136354072559706) (lf 128104984289447) (lf 128104984289447)) (lf 56630687883331) (lf 123710025162959)) (node (node (lf 30238247673875) (lf 3342667) (lf 30238247673875) (lf 30238247673875)) (lf 1450033) (lf 7315529805) (lf 57181517660198)) (node (node (lf 981871590655615122) (lf 12482723847) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639513) (lf 6241853461) (lf 68726792429645)) (node (node (lf 2886000675) (lf 131951596797976) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 3468402267056396386330) (lf 6577340466)))) (node (node (node (node (lf 1204357) (lf 68726725247036) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 119858981978166) (lf 125905424130211) (lf 125905424130211)) (lf 34088887451680) (lf 68725718605901)) (node (node (lf 1433745) (lf 3227927) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 139653412798566) (lf 129205167038635) (lf 129205167038635)) (lf 1646665) (lf 53332689952801)) (node (node (lf 6715326495144419672198) (lf 1089543) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405331) (lf 6375989319) (lf 66528037642341)) (node (node (lf 14832607389) (lf 16912449543) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 122060287959190) (lf 9298240007368015970476))) (node (node (node (lf 1220741) (lf 8523595838) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 131953878499386) (lf 56628540203047) (lf 56628540203047)) (lf 1613893) (lf 139103322218653)) (node (node (lf 1450129) (lf 3211559) (lf 1450129) (lf 1450129)) (lf 7315234853) (lf 128107668906181) (lf 9445746397716005191840)) (node (node (lf 101715094462601) (lf 14362386518) (lf 101715094462601) (lf 101715094462601)) (lf 279253966913945638) (lf 62128917192781) (lf 132506789404841)) (node (node (lf 14966595743) (lf 14630469649) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 8120967257) (lf 17114685615))) (node (node (node (lf 79791760605864921497911300) (lf 1157564759124345056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707362447494) (lf 125358687682646) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8412634141899923931268) (lf 52232909938719)) (node (node (lf 1677893651) (lf 3195205) (lf 1677893651) (lf 1677893651)) (lf 4228243499) (lf 129206375243971) (lf 486445941139456036)) (node (node (lf 50031738707987) (lf 16912523388) (lf 50031738707987) (lf 50031738707987)) (lf 3825655833) (lf 8855446076609906933904) (lf 9150666052579047833768)) (node (node (lf 87046200935750735069642768) (lf 17046683665) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228341807) (lf 123709622395033) (lf 16175177961))) (node (node (node (lf 1679505) (lf 3227913) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 126458870415456) (lf 128105521160357) (lf 128105521160357)) (lf 98531217821735768226848774) (lf 140202833862815)) (node (node (lf 47832447000599) (lf 3277149) (lf 47832447000599) (lf 47832447000599)) (lf 62125695672361) (lf 14027432139) (lf 56631426072614)) (node (node (lf 6241361947) (lf 14362001415) (lf 6241361947) (lf 6241361947)) (lf 66524279021593) (lf 50583441129492) (lf 13429788191944442740780)) (node (node (lf 3615787041520735256611) (lf 100066832859176) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 105015911309487) (lf 122610379350219) (lf 16913465572)))) (node (node (node (node (lf 1335431) (lf 17249050845) (lf 1335431) (lf 1335431)) (node (lf 1026913085091496068) (lf 15704965174) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1597507) (lf 6510321693)) (node (node (lf 1695879) (lf 3195163) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 17047568510) (lf 129205167022243) (lf 129205167022243)) (lf 3246987285079943315464) (lf 436900846807679008)) (node (node (lf 18143619768341) (lf 1187973) (lf 18143619768341) (lf 18143619768341)) (lf 4094058533) (lf 13893198023) (lf 66527500738601)) (node (node (lf 2214846487) (lf 10200743953) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 1777753) (lf 17114734827))) (node (node (node (lf 73735) (lf 17114587327) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 117661166649416) (lf 96218610196643) (lf 96218610196643)) (lf 55530505150531) (lf 1826911)) (node (node (lf 1812111379) (lf 3162411) (lf 1812111379) (lf 1812111379)) (lf 12684992683) (lf 8560262142083443769540) (lf 6913040483)) (node (node (lf 119309428007061) (lf 15033475168) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091751) (lf 101553901350691461298487312) (lf 136905372803301)) (node (node (lf 12819095703) (lf 15301640209) (lf 12819095703) (lf 12819095703)) (lf 8389107757) (lf 8120901657) (lf 1144046262452797614))) (node (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663433) (lf 136353804124246) (lf 26940786663433) (lf 26940786663433)) (lf 1630279) (lf 69825364418591)) (node (node (lf 1946361877) (lf 3211591) (lf 1946361877) (lf 1946361877)) (lf 12819243183) (lf 129207314768067) (lf 130307766132933)) (node (node (lf 102815008792731) (lf 1105937) (lf 102815008792731) (lf 102815008792731)) (lf 8120639543) (lf 679955) (lf 15772246187)) (node (node (lf 1008894837821505680) (lf 102264782405656) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228309023) (lf 1117015867454570648) (lf 16174948529))) (node (node (node (lf 1417373) (lf 3244301) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 138553498501216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007083520195) (lf 140202699612367)) (node (node (lf 84022336846697872777953286) (lf 3277151) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 97318524526761) (lf 14832771277) (lf 127558852591782)) (node (node (lf 4093878293) (lf 15033171975) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 1761367) (lf 139104127639781)) (node (node (lf 93469629776035) (lf 119858042454056) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866527) (lf 122060556427466) (lf 17249018041)))) (node (node (node (node (lf 1597603) (lf 16980484317) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 139650191573046) (lf 30239321546787) (lf 30239321546787)) (lf 5033746499) (lf 8389369885)) (node (node (lf 927837191354318982) (lf 3211553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 138555109113976) (lf 1417261) (lf 1417261)) (lf 128106595147973) (lf 123710025179297)) (node (node (lf 3246879176145877778452) (lf 11275378728) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 32989107339300) (lf 1695943) (lf 62129453998121)) (node (node (lf 4228112411) (lf 12214255633) (lf 4228112411) (lf 4228112411)) (lf 499771) (lf 5973401625) (lf 16175128783))) (node (node (node (lf 1122439) (lf 141304359002337) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 126457259802696) (lf 127005338443943) (lf 127005338443943)) (lf 6778593349) (lf 53332690034719)) (node (node (lf 3422740499) (lf 3309867) (lf 3422740499) (lf 3422740499)) (lf 15906218149) (lf 8560262142083443769480) (lf 6913024035)) (node (node (lf 7969822190145161576596) (lf 15436128358) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465954168998) (lf 132506252353743) (lf 128108474212521)) (node (node (lf 1318945) (lf 1916945) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 66526426767385) (lf 1144042963649282222))) (node (node (node (lf 237573) (lf 3252619) (lf 237573) (lf 237573)) (node (lf 3837174995301750325256) (lf 125358956118106) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 56630151028807) (lf 123710025195735)) (node (node (lf 86321931657363) (lf 3162443) (lf 86321931657363) (lf 86321931657363)) (lf 1433771) (lf 5167996997) (lf 1062977070777794724)) (node (node (lf 120407194820755) (lf 11274616839) (lf 120407194820755) (lf 120407194820755)) (lf 466969) (lf 6107586627) (lf 62129722662989)) (node (node (lf 2617548835) (lf 123155503644696) (lf 2617548835) (lf 2617548835)) (lf 34638576148527) (lf 52233044189259) (lf 9445818463007429755056))) (node (node (node (lf 253969) (lf 3162383) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 131956697071716) (lf 1400875) (lf 1400875)) (lf 118211393151171) (lf 8265145767599913156766)) (node (node (lf 118207768879251) (lf 3309933) (lf 118207768879251) (lf 118207768879251)) (lf 1080961229026328720) (lf 15906611405) (lf 57731273498697)) (node (node (lf 10537361557) (lf 15435874311) (lf 10537361557) (lf 10537361557)) (lf 136351858360472) (lf 3468384250458863616022) (lf 139104127639725)) (node (node (lf 3020202019) (lf 15704850472) (lf 3020202019) (lf 3020202019)) (lf 1144019321196232862) (lf 120960977551514) (lf 141303956185305))))) (node (node (node (node (node (lf 548883) (lf 8389492828) (lf 548883) (lf 548883)) (node (lf 6778363941) (lf 102266795671606) (lf 6778363941) (lf 6778363941)) (lf 4228259873) (lf 6241869901)) (node (node (lf 647215) (lf 3326223) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 131956831289446) (lf 129204361732267) (lf 129204361732267)) (lf 8486466154191170060422) (lf 53332690051153)) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (lf 417811) (lf 6376005711) (lf 66527500755017)) (node (node (lf 14832378013) (lf 16107233392) (lf 14832378013) (lf 14832378013)) (lf 270248416591036442) (lf 122610110881943) (lf 139104396091565))) (node (node (node (lf 303109) (lf 1040478) (lf 303109) (lf 303109)) (node (lf 30239724199971) (lf 125356808634426) (lf 30239724199971) (lf 30239724199971)) (lf 13624713411) (lf 139103053766861)) (node (node (lf 663569) (lf 3227941) (lf 663569) (lf 663569)) (lf 4094042157) (lf 128107668906183) (lf 141302345441489)) (node (node (lf 88520954929289) (lf 13422362629) (lf 88520954929289) (lf 88520954929289)) (lf 1499191) (lf 62128917192783) (lf 128108608659625)) (node (node (lf 10805829787) (lf 13422960712) (lf 10805829787) (lf 10805829787)) (lf 4094124061) (lf 48934106505241) (lf 15772475599))) (node (node (node (lf 40134926082057) (lf 141304224686305) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 139651399532616) (lf 127005875364007) (lf 127005875364007)) (lf 125907840311491) (lf 69825498701855)) (node (node (lf 10403111059) (lf 3309887) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 113813212455107) (lf 55531981545509)) (node (node (lf 50031738724379) (lf 16643981317) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 8265082710607389065360) (lf 9150666052579048063176)) (node (node (lf 53328528777241) (lf 16644186232) (lf 53328528777241) (lf 53328528777241)) (lf 138551150084252) (lf 119311441666201) (lf 62129655578672))) (node (node (node (lf 9887797121271134814212) (lf 3350935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160359) (lf 138553095848026) (lf 128105521160359) (lf 128105521160359)) (lf 56630687948871) (lf 140202833862871)) (node (node (lf 47830433718291) (lf 3178833) (lf 47830433718291) (lf 47830433718291)) (lf 3288719401) (lf 6241755205) (lf 468430992672604198)) (node (node (lf 1286173) (lf 12483354682) (lf 1286173) (lf 1286173)) (lf 3825541145) (lf 5973254165) (lf 68726792429613)) (node (node (lf 3422871587) (lf 136349643374616) (lf 3422871587) (lf 3422871587)) (lf 69823216672815) (lf 423388948615282714) (lf 2072825)))) (node (node (node (node (lf 1335429) (lf 68726725247036) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 123157516910646) (lf 125905692565667) (lf 125905692565667)) (lf 34088887386144) (lf 68725718605853)) (node (node (lf 1695889) (lf 3277079) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 16108044400) (lf 102816082649251) (lf 102816082649251)) (lf 44535120453701) (lf 436900847076180048)) (node (node (lf 7895918115861830975622) (lf 1106053) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959840803) (lf 14027448523) (lf 62129454227529)) (node (node (lf 8117414157133615939732) (lf 16912539772) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 118761685827734) (lf 9298226494919463764140))) (node (node (node (lf 1351813) (lf 8523595838) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 136351925076026) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4899512387) (lf 1008927827197264028)) (node (node (lf 1712273) (lf 3227943) (lf 1712273) (lf 1712273)) (lf 7315365933) (lf 128106595131529) (lf 9445746397716005126304)) (node (node (lf 119307280507017) (lf 14630469637) (lf 119307280507017) (lf 119307280507017)) (lf 279253966913945622) (lf 62128917192777) (lf 136904835915977)) (node (node (lf 10671579287) (lf 14630920282) (lf 10671579287) (lf 10671579287)) (lf 499757) (lf 6510288921) (lf 17114652879))) (node (node (node (lf 110512261243017) (lf 1157564758855909600) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 126458199326806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1026930679425286276) (lf 69825364451407)) (node (node (lf 1677893651) (lf 3227973) (lf 1677893651) (lf 1677893651)) (lf 4228243495) (lf 129207314784459) (lf 468429893160960036)) (node (node (lf 10404224882845128286226) (lf 17046683653) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639543) (lf 712787) (lf 9150666052578913616040)) (node (node (lf 123705863954585) (lf 17046839422) (lf 123705863954585) (lf 123705863954585)) (lf 4228341791) (lf 136904298930329) (lf 17248952553))) (node (node (node (lf 1286277) (lf 3260681) (lf 1286277) (lf 1286277)) (node (lf 101716705222793) (lf 15705309280) (lf 101716705222793) (lf 101716705222793)) (lf 98531217821735768159698950) (lf 122610245099727)) (node (node (lf 47830836371475) (lf 3342685) (lf 47830836371475) (lf 47830836371475)) (lf 7583703085) (lf 13758980293) (lf 15638257863)) (node (node (lf 2214830101) (lf 14362402902) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 48384015106068) (lf 132507057873125)) (node (node (lf 11208532131) (lf 102265856147496) (lf 11208532131) (lf 11208532131)) (lf 105015911309471) (lf 122610379350171) (lf 2039929)))) (node (node (node (node (lf 1597575) (lf 17249050813) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 131953610063926) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 4765294659) (lf 68725987057741)) (node (node (lf 1433759) (lf 3244315) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 136355548954736) (lf 837765199746654370) (lf 837765199746654370)) (lf 3837319124235667931144) (lf 436899747296051232)) (node (node (lf 18143619768329) (lf 10200743941) (lf 18143619768329) (lf 18143619768329)) (lf 4094058517) (lf 14966972619) (lf 57731139051561)) (node (node (lf 4228128799) (lf 10201735192) (lf 4228128799) (lf 4228128799)) (lf 103366643761306) (lf 6510288983) (lf 16175161551))) (node (node (node (lf 188423) (lf 140754602934462) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 119860189937736) (lf 100616656707747) (lf 100616656707747)) (lf 6778560579) (lf 53332690034775)) (node (node (lf 3422724115) (lf 3195179) (lf 3422724115) (lf 3422724115)) (lf 11879686309) (lf 7969930299079227113608) (lf 6778806339)) (node (node (lf 101715631349897) (lf 15301640197) (lf 101715631349897) (lf 101715631349897)) (lf 105015777091735) (lf 114912858317001) (lf 132506789388489)) (node (node (lf 14966579351) (lf 15302008932) (lf 14966579351) (lf 14966579351)) (lf 8389107741) (lf 66526963769417) (lf 1080992568866095278))) (node (node (node (lf 237585) (lf 3195139) (lf 237585) (lf 237585)) (node (lf 57727649128487) (lf 138552827412566) (lf 57727649128487) (lf 57727649128487)) (lf 47833655337027) (lf 105784551419033653416149022)) (node (node (lf 1946361877) (lf 3227975) (lf 1946361877) (lf 1946361877)) (lf 1450159) (lf 1053955576194228418) (lf 15638241477)) (node (node (lf 120407194837147) (lf 1187975) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136297) (lf 6107619411) (lf 129758144315562)) (node (node (lf 1008894837821472912) (lf 109961363914776) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8523341879) (lf 1117012018962432152) (lf 132507057856721))) (node (node (node (lf 1679517) (lf 3260685) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 139653010145376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 140202699612319)) (node (node (lf 84023517438318590189256710) (lf 3318163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030849705) (lf 15906513101) (lf 1908841)) (node (node (lf 6241361941) (lf 15033491552) (lf 6241361941) (lf 6241361941)) (lf 101717040758936) (lf 52232641470535) (lf 130307900350669)) (node (node (lf 1351717) (lf 123156577386536) (lf 1351717) (lf 1351717)) (lf 140200551833775) (lf 999920078253801626) (lf 16712016089)))) (node (node (node (node (lf 873787397950718084) (lf 16980484285) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 109963645616186) (lf 56627600613411) (lf 56627600613411)) (lf 5570617411) (lf 105181121531399715726917660)) (node (node (lf 1187857) (lf 3244321) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 139654620758136) (lf 3288703019) (lf 3288703019)) (lf 110514274869385) (lf 141302345490641)) (node (node (lf 3246879172297385738248) (lf 12214255621) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 32989107339284) (lf 1827023) (lf 66527500509225)) (node (node (lf 6375596059) (lf 12215001142) (lf 6375596059) (lf 6375596059)) (lf 4094124077) (lf 53332287348809) (lf 16175128751))) (node (node (node (lf 1237127) (lf 141304358969585) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 15705112648) (lf 127005875314855) (lf 127005875314855)) (lf 6778626117) (lf 53332690001999)) (node (node (lf 5570256915) (lf 3178801) (lf 5570256915) (lf 5570256915)) (lf 15906349229) (lf 8560262142083443753096) (lf 1876069)) (node (node (lf 7969822186296669536392) (lf 1916933) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954168982) (lf 123709085556937) (lf 136905372803273)) (node (node (lf 2214846489) (lf 1917073) (lf 2214846489) (lf 2214846489)) (lf 139100906021021) (lf 123709622509769) (lf 1974385))) (node (node (node (lf 630789) (lf 3260675) (lf 630789) (lf 630789)) (node (lf 3837174995301750308872) (lf 126458467762266) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 56630687899719) (lf 123710025195727)) (node (node (lf 85771907383428) (lf 3195211) (lf 85771907383428) (lf 85771907383428)) (lf 12819226791) (lf 7315497035) (lf 1892455)) (node (node (lf 120409073901723) (lf 11275395112) (lf 120409073901723) (lf 120409073901723)) (lf 991289) (lf 6241804357) (lf 62129722662957)) (node (node (lf 2885984291) (lf 125354526933016) (lf 2885984291) (lf 2885984291)) (lf 34638576148511) (lf 52233044189211) (lf 811091))) (node (node (node (lf 385041) (lf 3211535) (lf 385041) (lf 385041)) (node (lf 25841543503907) (lf 136354743648356) (lf 25841543503907) (lf 25841543503907)) (lf 127008023044291) (lf 9371954918371161129118)) (node (node (lf 100615985504407) (lf 3342701) (lf 100615985504407) (lf 100615985504407)) (lf 1080961229026295952) (lf 8707854109071898132676) (lf 57731273498665)) (node (node (lf 12684861595) (lf 15436144742) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 423386749323591702) (lf 139104396091621)) (node (node (lf 6778298403) (lf 131952670539816) (lf 6778298403) (lf 6778298403)) (lf 1144019320927797406) (lf 122060489179290) (lf 141303956185273))))) (node (node (node (node (node (lf 548899) (lf 8389492796) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 109963377180726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094042145) (lf 8389369947)) (node (node (lf 9961593105864873607174) (lf 3162391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 136354877866086) (lf 102815948431523) (lf 102815948431523)) (lf 8486466157489772093574) (lf 53332690051105)) (node (node (lf 118209782145171) (lf 57349) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 5302214727) (lf 66527500754985)) (node (node (lf 12684861589) (lf 16643981319) (lf 12684861589) (lf 12684861589)) (lf 279255615845777434) (lf 122609976533143) (lf 9298240007368016167116))) (node (node (node (lf 565253) (lf 1040446) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 126456320278586) (lf 56628003266595) (lf 56628003266595)) (lf 13624729795) (lf 139103053766813)) (node (node (lf 1187977) (lf 3309861) (lf 1187977) (lf 1187977)) (lf 7315267629) (lf 128106595147913) (lf 9445746397716005191888)) (node (node (lf 101715631349911) (lf 13422862408) (lf 101715631349911) (lf 101715631349911)) (lf 30239992635415) (lf 53331750395977) (lf 136905372803303)) (node (node (lf 10805829783) (lf 14362001425) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 66526426882073) (lf 15772475567))) (node (node (node (lf 79790579942186610048679940) (lf 141303956250849) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 119861129461846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 125907840344261) (lf 52232909938767)) (node (node (lf 84672462880915) (lf 3350935) (lf 84672462880915) (lf 84672462880915)) (lf 4228259887) (lf 120410416455883) (lf 59930162274341)) (node (node (lf 32437673615379) (lf 16644087928) (lf 32437673615379) (lf 32437673615379)) (lf 466999) (lf 8855378520966094717072) (lf 9150666052579048063144)) (node (node (lf 6509830173) (lf 16912449553) (lf 6509830173) (lf 6509830173)) (lf 1564735) (lf 136903762043033) (lf 62129386946608))) (node (node (node (lf 1286289) (lf 3178761) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 139652607492186) (lf 128104984289445) (lf 128104984289445)) (lf 98530627489893313900199942) (lf 123710025162911)) (node (node (lf 30238650343447) (lf 3211601) (lf 30238650343447) (lf 30238650343447)) (lf 7583703087) (lf 7315497029) (lf 468430992672604198)) (node (node (lf 1946378261) (lf 13422362631) (lf 1946378261) (lf 1946378261)) (lf 8120639529) (lf 6241689621) (lf 13429734148748914294828)) (node (node (lf 6644097059) (lf 138548666662936) (lf 6644097059) (lf 6644097059)) (lf 69823216672799) (lf 414381199000682522) (lf 2040037)))) (node (node (node (node (lf 1597573) (lf 68726725247036) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 125356540198966) (lf 125905692598437) (lf 125905692598437)) (lf 34088618950688) (lf 6510321741)) (node (node (lf 1302663) (lf 3326231) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 16644915320) (lf 129204361715875) (lf 129204361715875)) (lf 48933703852103) (lf 436900847076180000)) (node (node (lf 7896026205551422750854) (lf 1187845) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959840787) (lf 14966989007) (lf 62129454227497)) (node (node (lf 1302559) (lf 17046683655) (lf 1302559) (lf 1302559)) (lf 104466222637226) (lf 999917878962077846) (lf 9298240007367613317292))) (node (node (node (lf 1613957) (lf 17249067231) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 138550948364346) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55530236715075) (lf 1135028616763637916)) (node (node (lf 1204243) (lf 3309863) (lf 1204243) (lf 1204243)) (lf 11879686315) (lf 128107668971721) (lf 9445746397715736690848)) (node (node (lf 119309428007063) (lf 14630821978) (lf 119309428007063) (lf 119309428007063)) (lf 252231819058266134) (lf 101553310987325458780586000) (lf 136904835915945)) (node (node (lf 12819095707) (lf 15033171985) (lf 12819095707) (lf 12819095707)) (lf 499741) (lf 8120901705) (lf 17114652847))) (node (node (node (lf 6198790635083801870468) (lf 1157563659344281824) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 15705227350) (lf 1384489) (lf 1384489)) (lf 1026932878448541828) (lf 69825364451359)) (node (node (lf 1946329107) (lf 3342661) (lf 1946329107) (lf 1946329107)) (lf 11879702699) (lf 120410416439491) (lf 486445941139210276)) (node (node (lf 10404368998033204142098) (lf 17046741118) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655849) (lf 745555) (lf 15906726091)) (node (node (lf 123705863938201) (lf 92369177608216) (lf 123705863938201) (lf 123705863938201)) (lf 8523341883) (lf 136903761928345) (lf 16175145169))) (node (node (node (lf 1417349) (lf 3178765) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 131956428636256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 113812943986883) (lf 140202699612375)) (node (node (lf 47832446984211) (lf 3162463) (lf 47832446984211) (lf 47832446984211)) (lf 7583703081) (lf 14832738507) (lf 15638257831)) (node (node (lf 4093911069) (lf 14630469639) (lf 4093911069) (lf 4093911069)) (lf 136901614297257) (lf 50583038361620) (lf 139104396091627)) (node (node (lf 11476967587) (lf 109962437656616) (lf 11476967587) (lf 11476967587)) (lf 140200551866551) (lf 121510733373595) (lf 17249018089)))) (node (node (node (node (lf 1335443) (lf 141304224653533) (lf 1335443) (lf 1335443)) (node (lf 1026915284316102788) (lf 136351656640566) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 5033730115) (lf 68725987057693)) (node (node (lf 1695903) (lf 3277083) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 138554572243056) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 3837319128084159971336) (lf 123710025212121)) (node (node (lf 48930482233367) (lf 10201636888) (lf 48930482233367) (lf 48930482233367)) (lf 3422855189) (lf 1695947) (lf 66528037642313)) (node (node (lf 6375612447) (lf 11274616849) (lf 6375612447) (lf 6375612447)) (lf 104466155389082) (lf 5973401673) (lf 16175161519))) (node (node (node (lf 319495) (lf 141304359002361) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 123158724870216) (lf 127004935774371) (lf 127004935774371)) (lf 5167980613) (lf 53332690034767)) (node (node (lf 5570207763) (lf 3244331) (lf 5570207763) (lf 5570207763)) (lf 12685025453) (lf 8560226109437932765320) (lf 6778806307)) (node (node (lf 6789122479188201341064) (lf 15301910628) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 123709085573321) (lf 132506789388457)) (node (node (lf 14966841503) (lf 15435874321) (lf 14966841503) (lf 14966841503)) (lf 8389107757) (lf 53332287234073) (lf 1144046262452601006))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (node (lf 3837174995301750325284) (lf 139652339056726) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 56629748359235) (lf 105785658228184424664121374)) (node (node (lf 204821) (lf 3260743) (lf 204821) (lf 204821)) (lf 11745452199) (lf 1679437) (lf 15638241445)) (node (node (lf 120409073885339) (lf 10200743943) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 5839151171) (lf 1941613)) (node (node (lf 1008894837687255184) (lf 117657945423896) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8523341871) (lf 1117015867454455960) (lf 141303419314385))) (node (node (node (lf 1679533) (lf 3293453) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 126459138850916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486189767) (lf 140202699579599)) (node (node (lf 84023517546408279781031942) (lf 3342687) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132503030833321) (lf 14832738501) (lf 62129454243941)) (node (node (lf 6241624093) (lf 15301640199) (lf 6241624093) (lf 6241624093)) (lf 136351858475176) (lf 52232641372183) (lf 130307900350637)) (node (node (lf 2751766563) (lf 125355600674856) (lf 2751766563) (lf 2751766563)) (lf 140200551833759) (lf 122060556427418) (lf 16712016057)))) (node (node (node (node (lf 1089541) (lf 16980353213) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 117660227125306) (lf 30239724216359) (lf 30239724216359)) (lf 6644359235) (lf 123709890977997)) (node (node (lf 139273) (lf 3277089) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 139654889193596) (lf 3020251173) (lf 3020251173)) (lf 119311039013063) (lf 123710025113761)) (node (node (lf 3246879176145877778440) (lf 12214902838) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 30789681315860) (lf 1712209) (lf 132506789404901)) (node (node (lf 4228112407) (lf 12482723857) (lf 4228112407) (lf 4228112407)) (lf 4094124061) (lf 66526963769431) (lf 17114734799))) (node (node (node (lf 1368199) (lf 141304358969569) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 131954818023496) (lf 100617059360931) (lf 100617059360931)) (lf 97926681079912863791333380) (lf 69825498701911)) (node (node (lf 3025491222364862709779) (lf 3211569) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8707709976289488486564) (lf 1663051) (lf 57731139264549)) (node (node (lf 7969822190145161576584) (lf 1917061) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167352037526) (lf 132505178579145) (lf 136905372803241)) (node (node (lf 53328528793625) (lf 16107044881) (lf 53328528793625) (lf 53328528793625)) (lf 103916332482716) (lf 136904298930391) (lf 62129722695729))) (node (node (node (lf 368669) (lf 3285391) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 15705260122) (lf 128104447402149) (lf 128104447402149)) (lf 47834057990211) (lf 140202833862875)) (node (node (lf 85772108734596) (lf 3244363) (lf 85772108734596) (lf 85772108734596)) (lf 1433767) (lf 5436448837) (lf 56631493189671)) (node (node (lf 120409073868947) (lf 12214255623) (lf 120409073868947) (lf 120409073868947)) (lf 3825541145) (lf 6241804309) (lf 68727060930637)) (node (node (lf 3422855203) (lf 126454038577176) (lf 3422855203) (lf 3422855203)) (lf 69823216705591) (lf 51133398278171) (lf 811059))) (node (node (node (lf 647185) (lf 3244303) (lf 647185) (lf 647185)) (node (lf 1342097980676988962) (lf 138553766936676) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 127008023109831) (lf 9371954918370892693662)) (node (node (lf 118208171548823) (lf 3285391) (lf 118208171548823) (lf 118208171548823)) (lf 450611) (lf 1695823) (lf 66528037642343)) (node (node (lf 14832345243) (lf 1916935) (lf 14832345243) (lf 14832345243)) (lf 2287666513556575436826) (lf 396364601467912214) (lf 132507057823949)) (node (node (lf 3020234789) (lf 136350717116456) (lf 3020234789) (lf 3020234789)) (lf 4228358193) (lf 1810525) (lf 1153058409375531192))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2425b885910b6225445b814f138a26741a6837707920e6c3a08731065610241bf89c1137208ac176827e983715345d94c0d815a029c046895500d6244c244844f096d30063c989bc8d2f26a42ff80a9014e1a5c6008c0d138a166460ccbed019204e460bc0d713291df63ed87990efa26e437c89b4982b26a460689c50b3230042ff8c151772265260ac5990152029c09c80c917d930364d480a7180202a4606813f182726542cd8c118bfe2ee2606cc01135217fc05480a7068a301c4ca813906e603246068998981f080c18f4c0d8fca1f9c4e489b50762080c1914c0b83921a3a601c7e51389300607089a90a9a18cc6018c011389300e2ff89a9180630264ca8c078b362ee2602c7e50c5d300e05480a700ce244c60180f906e203740a04c0381c202a4053808912aa267408782ff002e03040628141068a0dcc4cc808b00d20cbc1968223078e0f541e489b9139a26841cb87a3052d30062cc857c97ff16645fec54d0af92fee075857c97f303842be4bf785de1f125fac43b0ad12fce32f86ac97e315342b44bef88a612da5f6c54d0ad52fae12186f297d313542f94be789aa17f25f2c4d50bf52f8e31f8824964710ec5914be1860e0cb25efc3c906592f762ac8bdb861e1f8a377c6ef06852f663098bd78aa2154c5664bd592a2243c04e80cd01aa2b325e9c2ff065d034e0e180d302352f4600488ab179f241442a4ae1815a029c3988479096d215e42b843515c121f643e8086979b0aa41518410979714b43e14bc983820f4c2074bc781a60c725a0c0d716812f161cd840a97872544487809d01c6039c55c4bc186ba0c041cd831a977f2bcc4ce4bbd90de01925d7c0ad01561bd43858bae977718cc3564bb98a9a2ec25dbc71117492ed6182885295a710ac25b485390a62b4a5d9c45d0af12ec606b856a975f1f6c4e04bad8e1627025d5c3b110112ea61808ba781ae0c725d2c43b0d912e8e06b820306be0c7a5d0c90311b50f0e21284ed089d0f061e1807307812e7e11e8276973b11f45ce85910f3a1e6c084809a973b006c23e86f30f3a091a5cdca690b7e292a5ccc4f7089d2e565ca8b9913de1c3c51c4b998e361c344fb4b9780d201ac056878d0fb52e5653d8a3f0e2a27f25c9cb9314761c544fc4b938df61bf44f74b918b16127c2c84adf8c4e2b7a5c7c5cb0d5d2cc61a68b30971b0b543ed4b8b8dea1bca5c4c66308ea163a5c3c59916892e161ea88269707086419f4b818c7e2dea5bfc02500460c8a5bec3b116312dee1ea8828967708643744b2788ba1b8208cc119167625141b1802500460c7c3f08b2696f3141441248ef920623ba442c8f710cb021c432888496ef0e9c1c14b738a5a1a4a59dcb3b02322d125b2c5550c6a17925adc3c706792cee494811901c22d6c59d834516ca0d2c48e4b5b925204645ad8b3b8b7e2cec4984b218c662c825adc929023203845b98b5b12612dce01180210392048208cc59b02312d2e0af8396823304645b9477f8efe01e208cc92901c2046448e8b4b16ee24e25a5c5930b1a11e45a54b778b262d941b789190fce24d437e8b1c823304645984b758762102a5b9c5b312892dc6321882a96df11e42c64b578f062d5a5b6c6b30fc52dae35986e096d31acc3734b6784320d0a5b2c90f1212162c2c6833f067a06dc28c8b6385ba026a5b0c4530dc12d7e321882496bb16f42c54b5b917224b45acc65b0b152d5e3c2807896ab0b6c1cb4b538cca20d25a8c4790b1d2d3e1cc8390969b0c1c1954891920622425a5c5b11249224e482889296931d6437b8afc968f18fc4144b45804e008c5a04b4387620c8a5a0c54d0ad92cfe1d08808967b19b426885fc9677009c01187e5129218442b84b398c66209259bc23d06852cd611e833e966718cc4144b31804a008c597c2ff063d2cb6338859096570dbc19f4b2989a617f2593c027004615b2592c935163a24e2591c52d09312c862298590963b1acc58e4b1f8fba15b258ec027004a1b3258dc66f0b21217e42f814e9633180c4044b1788b61b8258ac853116609fa589c3c7068522b648088ac96231f842b64b0f804a008c18f4b0d88ca1b82585c4790de52c26012802104b92c1e43f88d592022352582c5550c8e11942bc48b9804e008c2a7856c90bf225c42f88b904fd2c0e47f88b896030c041d3831a95ff10ec3664afd8d661b2a57bc51b15ed2bee3d7851b01352be611b872f0de52bde170809a95eb088c3714af381e203bc55c4af18fd229a2577c0c9063d2bb60af85f695d703ac1964ae98876165c2b44ae784460caa572c5930b122a92571c83307212b8642a8008959700241028aca95bf189403c4add87e20e5a56dc3bd158d2b6603281cb10e2241444d487d90fa2b5e032885710e12b5642980d115a721440044ad189a61d52567c0d9159b0024565c06510a2240c4374ac98e161b2a563c77b0ef201e2562c6730be52b0e1ef882695831d6455fc3b1100d2af623c858888df11bc26784289577204c41a4ab9845208ac55bc009010e2154482887c956b21f40434ab386da04fa558c1010b192abe11e86f2955b2ab452485b514652ab62cf85a3146d2aae5548a7d150e1bdc54a4aa9955229dc37f8a7a95531be43858a84954b2a94553c5ab0b322922552ca530b2a29c2551c161001601e2550c02b018605ec0b0808900f1) (q (ReplayFast.packedGroup 6 0x21c079888111fe223213ec62d08a605a460a85730c4217fc34b89c513622a9463a85d10ba626d42a680ad014e15a4215843d096e15ac13e89cd180217fc3168c1502d218844d88573154a153434b89c518ea174c2e88453136a1be42b4843d014e02b421584b70ad6118c23286b30dba2544055809d121e27043a38bbf0afa1904371821901b231fc13781f50d961d74032886f120621ec04382e70f8e1a2c63e4c7f92a20274487836d133a034455c4c7d84321acc37c89510156029c04e890f04de07d4365875d0f820194437890310f6021c166835d081d2efe0648c1502d218844d8862d08c611942b98aa512a202a4053809d121e17fc0708577016204dc347836d0382267455c86e284fb03244e289b508c6119435986f90dba254405480a7013a243c31f857d0d1a1a3c07080b10382071c09b827d0e8e0db45df86e284fb122c3598951013a243c3de87410a62266447288e712062414428887b10e200240438065043a07f4181827d03d531e6180831a98eb26d463a8c79139931ee070857e98f31acc37c86dd0a9a15cc4a880ad014e0274044806712aa243c0468569085610ec21a8c43134a12d458686e70afe122410c80e115e60064213899d0bfa058463bc3ef068531d62a6863f0ad210ac621857898d70bfc5754c6785de1f22621c0ad014e114c22e8c4298cb1bdc3644c398fce26d2574c54d15d118b631689c5182b1f946354ad385de103a46dc6b30dfa30a2316cc6b13522b4c63389cd133a1a5c316859101c2236c5d7c2ff069a0cb2316cc670c5a27042298c39175d2b4e4d4862d13821a5c56985911892114c633862d13822ebe4dc8813182a1bd46324ad3935218b44e08ad308a630e44dc88130fd2206c4da8baf16d530e605680ab1026206c37687da95a726a431689c1189226a4633862d13822b4c37a881318292b4e4d481010fda05a431086970b12175c4d885ab0c5a27042ff8c75015a029c3ee8c3915a615a263ac9a918ce273463989b90dc6086408087ed02d2188434b85890bae319c31689c10676204c60a874106f531ce1e3882698cf18b461bcc0113812b8600c80c517cd236e1ea899c8c5b236c4ce8c6b0d2e18b42c880e110260d3417f832d078e20d41ea89cc8c5b05a46358621136218b42c9845315c211e44d2871718cd2b862298c6b13721bfc63248db98d6236c4dc86ff15c2114c6324ae18d2e18b463585930b220384080899502d2188461b89b091b705a46358621136218b42c9869715c2171408089a50b221c5c296845311b530ee21d849095c305a431687ed18d618842eb89950b2617fc1b187e9136a035c60685710fc210ac18f8ae1187531c600c847d02161642637c6b30eb22e92636c43b0ae118b63168c6b939231a62ff8baa8c5b1a5c0b48621136216ac316858908a631944dc8479134a319e29688db91b61242632cb6b0835318e0e48c2498af16ac61bc1c906d2309606b811a8c5b1c5c61289a482d31a5c05680a900ce01ac4d681690c5a18bc3578c371032273462c89a918ae209a630c6e118bf114c2c44c15815a02ac045808d182a1f6a62ec6f716d5316e4238c3313812b8e1e383cf15c5309605680a70dea1bfc61284ba98b319244124c57878e022403383cf13420e440b180c50b15315622e8c538a5a1242625c5af0ad130de41d86ae90ff21143574169935a019c03585ff189605a44d485bd0c5e26942a7887f08353016215856897ab0f3c413487f8b262fd20b4c06700d605a460289c482d326b42aa8c4b0d421a5c033806b0bfe05a432486470c9627343178c37133a20d41e383ef06ba26842c98951013a243c5f68569188e26e462987e9136a1acc21d843d086a1f8c5ee86e3134a0c342e58009132a21645ea8901073a21fc20482c5010d30de4d68649139a192c32385550b262fb42b48c4d06ba314c62a8c370aee0ca43744c378b26254404e890f0afe117423189a50b9626540668ab9186d31562c98951013a243c62a857f06620cb4231830b157131564a8809d121e15dc07589950b9626942168af30dce1f7c1954c538efa1bfc4e04c51865a2bcc1954c4f90fe021a60bc45d0afd05a662589ad0aaa164c2ff816917da15a460b85cb134a236e21d841b8fd226d20b4c9ad0aaa164c2bc809d121e17fc4e48805101217842f284dd02d20ab4283841b00ca21bc48188db0981313662389b89897019c035862c98931e444de477d815a02ac37a877c988f1e8c4de4c458032057c5f34c43896a2692620c0e1065930fe3ac86c8987b1d4c26a4c3b8406266261cc7290e6a26e435989b4986f0cbc3ef86e2986b1d5c4024c338eb22012618c52d0b6a1a32617c2ff063530b6200868e981716e46054c2b84062bf234bc06b00ce1a5c60e86650cde18b2614c2030d99309e3ab86c8984b11e44dc4b0788ce2c1c0434c2381ae0c7a610c5a90a5a1a3260fc2030635307659c89cc982b1dbc3dd4c0d8b662ec242dc101027d1a5e046808910b61a5c33f4ae38722268242dc06b00ce216c318865f0c5d216e044808d0d2e19ec2f685eb0bb226a44d88c150c6617fc05580a7011601a44de87e50fd2206c40f87930ba2174c3aa87a315c6268414a8301003607640f781f1181a1d1c137836d133a16542a68951121e02b4053857d0af215a45f680b101e2114c20a842b01b2) (ReplayFast.packedGroup 6 0xb7c0f94d09808200f42c64d078a321222682c10b0b1933fe67f8d03879e20a2680c1b102c133fe5bd8a0499eb33d45464cfd812a19fa67dc1b5021933e667c8cfb0b6a16ec4ed4cfb946e16e44ea4cf994e227942db8a4099ef06d408749cf8e1e1c6453e4053814e014a1b2c36513d60d444e7436586ca0d3c4e84cf58eb229e265cc9d901d6282a4c8c10706792636470860312a9262603a816092e307bc4b8498584062c024c0ca0f06e227724bec30106b2307a4bcc3c9069e10224bac4d3085125c6158821092db0c1c1e4834f15cd25a61a7822304b601242d08bfa92cb080457e49618b2e306a00ec94300392576495896892b3247c4b0494b929625924aac93312b9254e4a38958925f253c4aa490d927e254a484c9271211241648b8904920724ec4814901926e240247fc91b11fd23d649188f491c324bc470409b9226026a46ec91311b9235e48888d6807700a401d4031921600c2463c01f118d0b3e0168cb8855f0b3c15740538052014a027c029009d014601480508093027c0244047813e011a025c09f009501260198048808f00cc023404b8066012a04dc90d0135005600a809a8027004c04d40118022026a00ec985003925a64b6801c92c3258400e4965931a00724aec975003925664c4801c92ab264400e495393020072484c969003924164ac801c920725f400e490192f2007247fc95d003923d64b2801c91c325c400e48dd92aa007246bc95300390246048801c811f023c00e40418082007201fc03f003900ee01d801c806300c400e48c792120072049c093003900f601e801c80cb231c0324009918e0022447c8c7111d22c646388b0810f23d4043486191ea218243ac8ff10e9218e47f886290bb23fc42e48c391fe238245ac8ff11ad21b647f886c90b3240442c48a592022292445c901111521ae480886a9167241446e48a9920a22d2451c9051145221e48188c29107240c4594881920622a243cc903110d021e441808690eb2204043406590f20192439c87300c9218e43a80648013218c004486190c2002242ec85d0011216642c80088b03168c2c04ba58df62e925cec01517392bce01a8af2957300dc55c4c6f8e0231ba638c01518e121460128850992b1acc64a40d386b6034a5cbc0ab172d32f61b98cbc99e71bdc653462b808218aa65ac373196930ae37e8c2a8efb20e43be4afb80822bea07ac03501e90bc605182f0839702840e54207804a081a07bc03501ed03ce01a80f2845f00dc117422d806e08b2118c0370461119e01c846688db00e4236446b807211aa234c03908d110fe013843e8a5f0294297404980420122023c021008d14ce05285328a630294298404b8042012a65cc2b119710abe05582ae973300bc5cc454b815a152a244c041091112060208480890b010424244878082121a241c04109051136017844c80a700ec0294545815a15122a4c0ad0a91151e056854681bb00ac06e42f981560be217ec0ab05f9074605481d083ab02a40ea404f8076013a0ebc0a903ad014601d805095ef010457b410b807a042a086c03d0219092e01f824a848f00fc123410f807a043a224c02f0891037e01580de85f702ac17d4217805a085a0e9c0a903a5093601f824c849300fc124444f805e113a225c02f089511460178450842b00b410a4213805a084a108c02d042132ee0158cba98f713b463d43c3805e0f0a678c5bf0b11214635986b90d760024103885112062282677c5a717f50abe15782fa99db07241ad840a99d7062c3188ce980ee0f12673c4d10be5339602684ba99c716f42c44ce1809a050266fc7510bf533760d8839099b70a2c1c7487b90f6021a66cc65f1069335e22e87808c2f0aac18d43b98c2e0ee44044cd58c8a20a2669c3b9101233460ba831c90ef019447a8876999f1924666c5550af1332e3ee86c89993196c2c44cc790d22f3e5e78008919b24044664cc584761bca661c2c7058a0caa660c399071d32fe47388cb920a232a65ec7430b9e1ffa65dc0c302f6037265cc1ef042932de0268136996b01342e7813e9967143c2c44cb184521aec3714caf8e86170c3ff4cad8c722092655c293071d32a60bc83908f031e0437047898c0620123c0c7dd0afd1dfe3c0877e8f0f1e1c03b878891a3240c4684ca78d661b8a652c23d0675328e3878bf69943090c1a1458188ba160264fc0eb0b4a15fa315c3ed15ed18a6314862b00f109a613582690979327631e86931937140c2bc4c9980ea01dc1df4c978b2a2fc264ac6f90dcd324e1d08a28974b1acc5d24c91860e323e1e4832a991b153c3f14c8b887628d25b1c03f16c532262d4854f17e9321e1fb8834990b0c0417f8a0499070fdc33c88349903262404d4c7f8366164263ec6b3150521ee481887a98f7109426a4c758c6a15e2624c9b904fa27244da85ff100a1d6442acc49138109f64da827d182a05a431089b90c5a15342b98aa5015a029c2ff856910aa10ac21d85d3134a12d437684bc90ab26e431681690a9a15cc60a8621154a26c42ff8569085610f421d84350ad6215431f8bbf988e2732438c45318f5215606489a51372254405680a9014e027448785790afa1a34347845301c202c4281816d096e04dc2348731068a234c4cc890510e22154032800903fe0eb4181831a84fb30544e289b50df21acc13e86e090df))) (q (ReplayFast.packedGroup 6 0x1c643e34ea3865a3a141e9887a9d431b2c74fc7df06353a760d581d09d370fbc1c74e999362004c00889549d2f17dc2fe818b09de01e2565c1fd15953a561db8765100d3a4e35b83030fc53a3e35986f71d1e1b82748c0391d253a3e412850b1d2200e44138e8f03461bdc35987591caa1f0c43d886511ca2364364850b082a137c233863f0a5d3a4e56b8e889d231bdc35987590f8612343644e8f859a33ca746c3a706393a2e0d6810a9d13142c743c1a315693a1619682cd065d155e2ab84550afd3a0e11e836f04e93a060658305063939fe0098015007939f632688249aeb0d846ba4e7b840610ec6f44e79814a027c24c89a29cef153c2f24e758e1627da739c1e1040d39be3878e6e9ce3035c08e4e6f8eb21f22736c7e7136539ae2748e1390ee384a734c5ff167d38be2a680d10ac638ba733c5991c21399617384089cc70d6c5d34e618d721f8a442c49b0846112a32ac8850ca9397e2df8a4e9cbb1f9454b4e5b81a2349272cc8e50a5d395e019803712ee080c12c4e55814a028c3e34e53815202b431686ac9ca3367c10189b29c9f10dc24846979c9e02a405686970d61393e05480ad0d5d393601c80350afd392e297806511d1374e18083a51ba52b5656a8bbc9c9310f43ad8d729c8f21d455a88f30caa153c56b8e45886e390e30285689c8317046ad4e3f8736353a71ecd1914b538ee06b856c9c7316f455e4e378c222eaa71ac6e10fba15e230ac6150ebe20121d4c3a91c671d844034e318556201a717c0f30af92cee2298b3a9c5b17146ad4e2b8eba1f12714c6bb043a1b8a713c42509da112a712c75b0eba388e43588729c4314ac27387c29c3f071c0ba868e9c3b02c407a425b858e096a704ce09039509fe1808e1a83d307a413f4e1b86be2e9a70cc5570af1385e17587610f8938560528d129c2723ec3b34e118a9a15e240bc8170be5383e1cd8d449c1b144c26a4e0b8be606c42fd4e0990ea227a703c23f067534ee01c80331a76259a702c223169933461808cd09c071adc35a84e9159933461d28cd09c030e6c1c14dff87c2209a6fec1f7063d37ee1b180d707360c725e3c301074a2f1a6fcc047092d37de40985f69beb0ea440382a1070137ce1f183e1156937c63b289649bdf10dc24c4ded8c0e2cfa0ccc1990172053a6f5c1a30c7a2ad26f4c6b30dfa1b326f3c2cb04fd379600988fe9bc7004c4a94b319662247214fc1dd053e09fa6f0c87901e5156605885590af900860118021023204726efc10102790e8e63c83a31bbb07dc5664ddb8ab202e42be4dd9912e053a578caf117aa375e6e38a749bab1f9c5404dd381b20c826e8c5c71ab5373e10c8cf29b9b1f9c5344dcb8ca220926e4c7e713ed371e3088b3e9b7b21ec6de8ab481ab03540904dc588a61242067c5ab10f62ad46b48db50ad615a421e8435177a033c5e74dc3887612526e0c43b1b6a15a26dfc5ab10f62ad46b48dbf1b6a15aa6dfc0d5019a36f65de8431179d349635b86b5179d2bc66928a7313ea0e6c1ac8d7515e134966928dbb97aa2a7a6dcc3cf1b5936de6b48d611b6b15442a98bce9b6721ec55a8c4f10b22ef46b4843097f32d1c2a685950c7e0f1c5fc833c9b6303640688bbd10e6214c6d7c86b043a012412c4d2597aa34926d6c39b19d936ae2a68a569a4b280c69287e5153936a61e48a1a9a4b0d844e5898f129a34946b64da782022dba6d2c63f17f92dbe2e28b6e9b47090c23f8d7e9b4310ec2b64d9f813e028c12e4d9d828617da6cdc43b0e2a15a43ee8afe9b2316ac6c84d998fd226ca6cbc56b0ae2358c21e8bbc9b2b20842fb8d93873236326c8c87b189e2ad45de8d690862363c42c4d258b560c0410187130ac234926c7c55301a215aa218c551086215a26c6c1430705362e21d86ce9b132c545de4d87873636160e0840a9b070c041d28d8181b20c726bfc015002200fa6bec04504b535ee059814e9af3086412b4d778eb614ac3e14d75840631e26b9c2030d9d35c628a8c7a9adf10ac2b64d6d8fd22a026b5c7e914b535a6309860f15ad359e1b083a386020e8a2b0c31f0fba15843664d658c02153c6b04d638aa2154c4294d518c1e35426b0c5ad1761357e3b4806511f935764db897b10f9356e080858a9ab3156c3f14d578442087455b4d558a3e1a326a9c87b11913546293868c9a9f0bbc2044d4d82020cf21d1c3a31a9707fc18d423184ba096c0ed82309a93340c54f4d478b2a165c51b4d4585de0d642044d4387c60f8443e4d4189b2130269fc0e1067934f60a58acc9a7714b424b4d39814a02843494d278bca349c2f048c3912e230c2604d378d66289c69ac7a3145134ce5348a4b0c6a296a698c9ad002a004400988e09a5310fc00488ce883f107c281856b0ad2034424684df1a5134be3d18a5e9a5b0c043f14d278af215f469381990fc605341818859112934ae3f28a9e9a4f1acc35b8d269a5310fc46488d110a61aec2344d278072141c234800911b1349618087e3063e31e435a86b701b203441d18853177a348e3078d21887a15a268fcd19145934763478b5f0c1e21f268dc361069a27aa68cc39b12f9345e68b8d1914b219245244d198c7218fc5234d1794ea295c31a8a669a2b19dc33c80148a1f143c28c84ba9a2714ac292887c9a2328a41e483829a1f06c40b14d0d86d6011412e4d0b85b6) (q (ReplayFast.packedGroup 6 0x36061d78d8088ab16642a68911001e003400f800b08aa0ec41d6894b15ae10dc2b680d10632380c7a44def924e1c1438b893b0f32250a22ac599063a0c6c06889111216007c22a8bcf03ee07ec0238dee88ab244400f842d08aa2fc4248849509c23d7c0234f659216007c19481db0b4109561718219005200b437a825504e6246a795c65108b215e2787cb85123d37be56b8f231bdd3bee0dd8138978b0d1c1e48bc49d8f0b6c04d87a9052d339e48f857305fe0d1c007800d0016038408781ad065a06cc1e48c6d872223d235fc00f001a002c48f8573022a245c17f834700de01b401580290d7e24dc3f4894b078a0ec4636813901c2043c0d6832d03660e447874c6d822a245c48f834700de01b4007800d001606ec0e6840b078e0f241ea88f5129e0e441c781630cbe20d416d86a3052e339c04d46bf822a245c2b98c6d06ee003c006800b12a61af43f58ec70b32247c17f83471222242c00f86bf06360c7c5e083ad075e0344701843d086a21dc43988bb10b23bec21d89269df71adc48f82ff00de00a4007800d001600b46e1801d1df6147c792828103d60864114893b0e6209cc16a82fa9df700bc014800f001a002c25a84bd08a61cc448182291929380e488890b003e2fc43678e030d993b1e007800d00163d2c38889431b86242235fc91f05fe153435f87e29b8700bc01487411df51afe0fe82050b32093c2a681151222242c0178029001e003400f800b0d8a1acc35a86c30d7e15b449d80d901a22f3c4298869177a011c791849912121cc425e85430f860072636c02b0052002c09e8141034e043a08ac91f05fe0d1c007800d001604547b3894a8b43155c5e74115923e0d1c007800d00163d944a985a112663cac06b85b3022a0f1c1ea8401129e046c41d80eb16a6257208ac7e9126e247c17f80d7068e003c006800b1eca254c2d0893318da0c7c101891b03fa16cc79583af075a04441bc8911121600a400f802d065a0cac07080eb01c608644ae827504de1bd4171840f022a370c470854f0c0a3b1c2b64dc38cb62d642c885bd08a6370c4934f2b85fe2e9a636c00f001a002c7b2895301ae16cc79585a11266002c006800f123e0d1c17f8f6512a63d9c4a586210b66035c088856b0a9a257432d85f71d1631b448485bd16b131b66368f48987b2eac4a548f38a22026a2d0c00f001a002c7b28953123e04441bc82ff068e00a401685b903921684195840f04320b8c13788ff04a6196606b81208b43247c1e8891112160f4c007800d00163d944a98c3d181616e40e486950a0a21d447983d50b4235842a78658987b002c006800f123e0f2447a83d5129e0f4c1e883c705fe0d1c488890b003e01c42ff85a1174e1804307861312ba0e641d688e115ae19bc1c78ab50be613fc61e4f6d923e01b4007800d00160f1c1e483d511ea253c41b88350cde19dc33c8f6b9a1e2d5404d45a1923e03ac2d081c9068e30927b4c3ad1d213d9e1d88ba69ecb002c006800f0fca252c1d8891f1ec70bfc1a38ba698db16c46364ed9801e0034005873d0e5a3b627b0c5bf0b153d7e0ff8ad69ebb0e647adc5ff10113d6643380d700910f9e1f3832d034220a27abc4e510093d56059814c9c670edc7194f53805e00a42a185bd09793d46017802d0e6e1b6a7a7c54f1e053d3636287e29e971c2c7a4c7e9126d3d1e3f2894a9e8b003c006800b0b7e17342e4892b120a249c7a1c43b1d613d0630c88049e7f03c42be4f3d9b8e252a79dc15d1e6617f279cc00f00e21d3c26a4f3782ba17da79ac15d0bf23cce3a983969e63012c08e4f2f87322082746c0d71d193c1e0178029001e003400586f50e023c1a6c3c3cd1b0d0f8e1f18cd49e5b0d8c5d34f2b91c23ca62a7856a9e4f16645f64f2585ce1f1a791c4df09c22fc2290c91712662444485802b0052007c0dd81cb0272226444d85cb10f62b5c29089269e433c7c205817102da2fb278fc17702e62fb278ec5c50b153c6e10c806f005200b4160821f04560bec48d893b0e6209ca78cc7c7080a1a5278bc1fd1b693c5617387c49e271ebc04d4f11874e201a787c3c912453c3610283ad06353c2e1f28826822f06ec070802b0052164c08b8139122d3c261ea832a9e0f12dc4844eff9dfe2012782cd631e071f8c780c6c50ad93bfe3f186c10ad13bf63b6893e9df7150c25e4ef988f224ea77bc71304061b2a77ac66b01353b0675f8ec103a53bce6ef895c9de30384777c1bb026d3bb60dd840a9dd71e843cf809a9dd317dc4704ee78de61e741234ee580da00ac0148141027a03fc0e94ee38d6a1adc4294ee180de00a4016827504f20b4417d4edf801e003400587270e7e240c46d88fe9dbb0bbc12b4ddf805600a46ef4ed99db2007276dc6b715993b3e3998ecf126d25e617789789db33a3c4814ed78a9a166c5fd4ed58c922dea769c59517713b463ac801c9d9f003c006800b0e7e307c47f4ecd9b1e08140fe8ecb81b23b2621e8ec7886a2b32762c1ad0bed3b0e0d783f88d371e8c49f41d783ae074434d8ec1835220d275fc1ab03a53af63bb877500f13aee11186b9065e03bc42c478d80ea01cc3c64c9f88ba327a75cc73d09793ade2318465156d3ad6200811a9d6718046b04eb18a9a166c71d4eaf8a8612ea756c42309113aae2a186b09d53080c5014ea787220acc1cb4ea585de) (ReplayFast.packedGroup 6 0x2f3a0a8c91f068e0bfc08b892b03f624cc2cf8d810a9a3d7c488890b003e0cbc5fe857f0c6a37ac31e8893189e054446a80bf1a262fc420a8ab908d1344e488801f0d0e35a41d68c6d979a0c6a436c59f1222007c18e886d17d902fe06880be914706ec0e981a9034a31b2249c3af038e102a12ac25500de01b41be83bf0736247c1e48117125604547b7891684ab07ec499800f001a002c12a87e51e79095648f8347073631e408b892b07922d340ed82191ebe0bfc6c081fb126616542a68911121600a4007800d003e002c01689530ba2102417182a3198609446c8891b0c7a09cc2bc873108ca240a08bc91f022e248c1e4839b178a06ec4514117923e003c006800b022a245c75f85c70b2607ec49982550b8a249c04a806f00da124c0d781b1034a057447086010a9e15a421d8937022e0f544a788351a2620541e24d1380de00341c782970fd215163c9884e822f045448b8ebf0b8e07ec12a80ff0b26247c1a389331b1e00ac014813706ee093c17f8d810b8a249c0c78573065a045c195449384aa15141f98ee4822f045c1d684928a8b095404a891f00de01b4006839707220a5c1cc83c51a260f544a786790a8a20d2689c11503f6095448f834705fe24cc18e80d10636063c2b98911003e31b41968409037603d415181171ad222222a2c115122e07ec12a80ff123e0d1c17f800f001a002c75f85c712a624cc18e80d10636360404b80710b8a1514493818f0cf220e40dc87a3003a06ec48184831e0e14b4636841119623a947928d129d7f045448b81fb04aa03fc036802b00523afa636c91f068e003c006800b08162f141cc8c6c9d7f04e475f858a84ab0954772cf0f129d21b61d68d6884ab07ec12a800b001e003433788e11266180443689470fca30f2436c1fb1266002c007800d04aa19bc470863300da074c08a89170c0216ac346851f10da249c6188eeb12853b1e1c88e23906e0f126f7c2ff1b830d1c5ef48b585220e5a436c02f005600a42e281390b0e12d212acdef03f601b40e98dc107323b1c7ba83af075a045448b81fb1266247c17f8347122200ac014801f0fda16ac436832d0656038412a8139026e17141bb8927049e164422987e9126e10ec24884950a4e388c023486d8fda15cc0fd8933022a245c48f82ff068e24440158029003e16ac196832b081e03840e08139026e17141bb8927049e124c001855301a2363c2b6831f0c1e10ec43988a5040d124e488890b003e03d4444888d1ad22b5c43688b50a4e354421b8431008e2f3c24982290a1611b26e0c91f1bde07ec03681d31266045448b82ff068e242c007800d003e002c45183c707a20f4c7b6883512a620e4789801d12063d2c18d831d196237047728377049e36040688d130f8a1f1c1558e149a2716ac488890b003e10141768d131b2221443498f738a161b826e0c9111216007c2c985c5124e14b46c08f190f8e159c176849108b63642451c57303f624cc08a891f05fe0d1c488801f065a0c6c18e840b0812045c15180b1038235a444480f4822f07ec499891f068e102c0e084090ae6045448b82ff121600ac014801f01c2045c09c81370b8e17141bb8927049e363c07a888906360cac45182a303b637041034def83f624cc007800d0016310671b894a8d7f0bfc1a3832c83f701bc03686bf078a3dcc4a7800b001e00340fd895d022a245c6f78ec718813c4e3d68f129d8f247c037800f001a002c1e383c911ea3b1c1c74def8b8200ac01481cd01fe04e2620c91f05fe0d1c005800d001e1afc4a58115122e07ec4ae8c410762170401580291bdd3dce005800d001e1afc4a583b1022a245c0fd895d0b82247c17f8347005600a41ea832d01c237ba35fc6bf129e3dcc3198b7b123d3dce48f86bf129e0f5417f834718823dca7bac7e5128d3dce08a89170016003c00681fb12ba17042c54f6b83ce22b41174d0f8a361622479c2e107f91afe08a89170016003c00681fb12ba1704332883b106a343c17086bf1ed6049c07f88f30d5d3dae2e08913005600a409c858f039a2bda35fc91f022a245c005800f001a07ec4ae85c105fe0d1c0158029188204f20fdc1fb0fca1afa687c91f00da003c006800b078e0f2441a88f50cd219ac32f8f6a95bb0a4456e46bf83f61afc4a7883f00de01b4007800d0016252c1e28f73123e01b4007800d00160f1c1e488f5106a0e4432f8d0e9ee70ec40fd86bf129e20fc0058115122e15cc2e6891f068e00ac014840b037604e467b8f71975617fc35546bf801e00340058115122e07ec2e6806f00da1afc4a583c5022a245c48f83d507623dbe1a3802b0052339c6f7ceed027122763038baa8d7f1f940fd445587a2087c19541fb923e1a0c08a891705fe0d1c007800d0016254c35f85cb124e3c3c4a78def1b023d7c0fd83d11986103c0e5889b113a21ac22a4f5f85fe0d1c1e980f1065907ee48f834705fe003c006800b12a6166408a89170d7e172c787894f1bde3604493854d1222242c0fd8869156a11642bc857f0a0a03bc2488497087610dc2168047126e380c18d83b11e931fa44a54e039222242c00f8ddd83fe37720fdc91f068e0bfc007800d0016254c2cc8115122e1afc2e58f0f129e37bc6c089270a9a2444485801f08aa219c435887b08b215e42bf850501de124421b842d10e62f3c1d681fb0635)))) (q (q (ReplayFast.packedGroup 6 0x34005800f1dde0d6447f4eef822a0d744a3834506760cf40388937001e00340058ca50472240c777801d1d1e3d1a777c00d0016003c08a835b122e03f404d879512193ba641e8ee09d0701c449b800f0016003474189030e7e1d0c00e892718de3d1a741c115005200b43978e829c0715343f149138c222022451c1010b82163234dc115005600a41e383391dde10322e8c54d0afd148611e8ca51a2609ba199c51d0be501c6007800d00161fa44a58521129e2eac34d83330016003400787e9129604540178071005a17fc30886071266238432f85d10bee17cc16f8517035a135479c833d0f461b6c13282488a4301bc03687e9078a1a6c199800f001a002c4a58521003a2444485802f003e00b455f8bab1c661d5c3af861b0c0e1b6c5de88e111460f641e783d711ea21ec1c8838f09fe057416b809a8d370ccc007800d00161f9c4a987e91296148408a83430676038434d894f122624ac2cc8bfd0c6618fc7018933021a04bc09388491ee1244e005800d001e1fa44a58333022a0cec1a283430fce148400e86bd1222007c080890501ae38cc489861b0c3221cc45283b11ece339c61ec3230606093c1034aa3832a065c4144913801e003400587e918791a6e19981150686003c006800b0fce254c3f4894b0d360424080890501ae16cc08b88e10cde0ec47ad85d18666244c037806d001e01c42fb85f31546145c2e884d48d37003c006800b0fce254c290801d0666045419d869b12060d0c070802f005224ac2a685990afe2ff4229845d0c662424701810d025e0db425a88ff1d7f147c7524e03801e003400587e712a616643f4894b022a03f40d6890501ae2ee408b85ff1dd13106378859086670f1c007800d00161f9c4a987e91296148400e8c4106ba0ec41998d4f11fd0cce0378d13022a00a40168ee1066609ca689c2d305f531061e388a3801e003400587e712a61fa44a58521003a0d741d8840908160bbc17681bb12361c9439d8903124e31044ae8d13120a3d9c74081c306061f84006800b001e035c3f389530b5e1fa44a589111216007c60688a30ad9344e08a802b005204046894c41801e003400587e712a616bc290801d0fd2252c1d8835d08120bbc48d840b03760bb408a802b00521534790845d0afe038462089171a270db409b4c418a9a003c006800b0fce254c2d7835d0fd2252c488890b003e035c7b38bb901ca15b418188a38c32228a290c00f001a002c3f389530fd2252c08a8911005e007c0168ebf1206380c689892b0a9a16641d88efd0db63d4437a873511fe249c22e8bb30afe06840708c411de20d0c19f83c706f610242058f2102220ba417285210396124444d843715ad3bc60068ee585be0922620c00f001a002c3f48c409d8f1f3441a4d139a26380e007800d00161f9c1ae89529a27344c007800b001a1fa44a58115005e00b41d88efd0db63d4439a88ff124e2afc5d584e90c361844303893311c23b0448280d71c363a0419187e11c0610b42b64ec1820217045ac4d13801e003400587e71a26254a75fc02f005a1c7c77e86da9c470b741244d138b5e16ac48489330e6a3d4a67bc3050fc5339e08a833b06863276080837a97770b345dd4c6d83ca076c18d4bbb858a102258fc30b123f154c3f148a3885a2b32436c43b163e2eda2e8c7a90f563cd404d445583762eea194c5ff0d4d09563348ef483f7181c40441178a9e181c2b54115822e24ac0fd8933022a253c5c0891e82a30bbc29687c6822b07ec005800f001a095447a81510652045448b802b0052115409c87f9026d11560a8800b022e24ac037806d021e33dc0d98ce71c4620d2194c06f00da074c0d481a51d8e3b020a8c00b001e003412a81fb1266254c48f81171256167c1a384551146174417f89111216007c2a68d8106520cbc5fe857f02a237ac4368d1301a22fc47b284371ed20c6a194c11712561534005800f001a095447a81fb1266254c48f859f068e115445183c70ba23d7c08a891705fe2444485806d005600a400f80e101de0ca409c8ebf0376074c0d28c9d0d1e0e4455a839918da35a2451c91f03f6045448b82ff068e01b40158029065a038445181388ba3247c08a891705fe0d1c015802907a2330c742840f01c23bea22ac91f022e24ac0fd8933001e00340058953068e045448b82ff0ba2093c1bb8ee508aa247c1a382ff022e24ac0fd89330b3e352c6c08f5f0016003c006825511ea2444485801f156a36446b48ad70006086c791832b065e3afc3464ee58a9a167c01580290c7a32747788bfe9a970eb46a545d1822e07ec2e8891f068e0bfc77283d1065608ac78d879912753b9648d891f068e0bfc08b892b03f624cc007800d0016254c6c085d11ebe095447a806f005200b4772832d065603bc10c8f071e1e076c114831b12760e6439882730f320abc17d83f1071d3c3e2a6859f1222242c00f8d910c7a15e475b8bd188be2f441174f07875a0c6c775c2a308113b9608b81fb0ba2122c48f834705fe24ac499800f001a002c4a9859f0a9a3d7c12a88f51222242c00f815101de0ca475f857908a63b944818eb70a9a1aec3f14ee5805e00a40388731096e1e643d685489d7f0f1c2cf8911121601bc007800d001618d42bb8deb11c2344c5f88ebf12763c4c3d787a302ba0a5c1cb4ebf9216007c37586bb0832) (q (ReplayFast.packedGroup 6 0x339c1c8816301fa0d0c10c825705de1e444a14ce78016003c00688e1022a01bc016891706e2254c7a2894f067201c449b836d11fe1c4c101839906460c6c3ef8ef70d9a3ddc324895d19ce03647a78f649eef3d14412894e9eb73d1459c894e9e9f086479c4f458016003c0068db11276303e3d1890c924706b4086402d81ae01c449b83391eea00b23e9c715181d00b606b8071126e0ce4016820300e224dc488801f063e0c8c3f083af0ada10f47ad402d9b6224ec0378339022a003c006800b12360dbc4a9891b01ae01c449b8911005e00a4007800d003e002c491831f1b0207f4016843d087610d456b89091eee21a4398895d009611e409084b9039216f4499402d822a08f40388937005e00a4007800d001600b42b68f450fba15343648bb712ba1bd4385890908f209cc25b87d3128536c6037833900e224dc08a800f001a002c6d8824f06da241406b8f7512460c7c005800f001a04540378db106de254c1b6890500e224dc19c824f01ae3dd44918d811ece1be435989111216007c0fe8d971e9e3d143644f4f80e224dc488801f087a10ec56b886310d223ac025812103923d3c30e492381ae01c449b8911003e1f842b6843d087610d44918867177a012c0e181209eef2444485801f177a2b5c429886901ca3cc27bac3ad040a0c8a7b7c4830b213db607083429e730ba4100825684a7047c129840e89bb1b2426e84c2968701c449b8203001e003400587e51686252a6d8c115001e003400588ff00de0ce46d8894706e23db26d8c071126e003c006800b11fe080c37e86b306723bdc6f485211ed2139c21a8db112463ce27b6c90501ae3da60388937040630ac6f48323063e0ab41d78f6580e224dc488801f09ce3d6e21a892317793d6608483429ea7035c1914f3d9d1e007277cc61110093bc60b085f69b8b37142c44ecf8c0e15a275fc5551eb1303e1018c0f0fbe2bfa493c611186510be21786b50d99248e485801f060a1a6e181885280df01bc34d892680df003c006800b1d9e254c0378923003a3b8447f8071126e3afc2298ef118ba3be44ae4ebf805e00a475f84b69de31534007800d0016248c00e8071126e04542298c5d0afe24ec0708477067a3a0c7a94c638a3e12da491cc6312460034005800f07360c0403889370672045434d89091de23d4c19e833b1a320c7448d80d704723cf448b4f5392460034005800f073601bc767895300e224dc19c8029005a0f1c6ba891b04f20b8c2044ef180de003c006800b1d9e254c01780290a7212dc229847508ee24ac481854d1eb5318e037802f0052003c006800b1de2257434d89091ea624cc6318e830a7211d425b4c6386720454631833c9d0704541f683eb01351a6e037800f001a002c7678953067201c449b8115005200b4388843b0a42246c13a823d04f2240c17186b3176e2bfc0fe82051e8a035c18c89170d363a0a778c00d0016003c016806f1d9e254c038893706720454014854d1de2249c3888521123609d411e890308ba3d6a778c00f001a002c76789530a9a01bc08a8ef108a615fc7ad80e112760cf419f824508ee0fb404d4ef18ae60454017802b005212dc25c85430a72174c7788933026e038407e8da501361e844a74f5b80e224dc08a857f192a2e0e0708b829eb319242be4c63822a003c006800b01c2040463189049ea3072408d4f4b96f214ca79ec0fd013501be19c800f001a002c37a8071126e242c00f806f12863cf448d87410e56249c481843b0d661b2457f82ab03fa3d1406880d701b23d2c27184e9086212644298867008d3d2e488890b003e2b5c5de886910a6011c22b84949e8b2444485801f0ada15c43f08d6309d236045de4f3d8dea01c449b89111216003c006801f0016080c29089090e52240c6158de9087a10d479c83050606214c42c8db106460eb41d788729b6301c449b8435087a080c488890b003e035c7ac8db1054e097279cc071126e080c488890b003e0c7c6a580d71b611486038893704062444485801f08762bfc6cd8d730fba1f7c35b86b509d215b46c08d4b15a901be19c800f001a002c76786f500e224dc08a87bd00de23fc3a3820305de346412b890d11ea086419d83ed07d61e9404d406f8f7a003c006800b0dea0454290890300de0cec03889371e6b1acc78dc2190dc501be007800b001a1ef4290890300e224dc0378029005a344c6e7826e8a4304540378029005a1482767c00f001a002c7a38f1b12660034005800f1d9e3b7e4238f3500393b3e19c8f1b12663b3c4a78071126e003c006800b1dbe24242e48ed90ffd3b7e78d893300e224dc7a28071126e10ec3ff8f351dbe250a79ac071158224da767c00d0016003c1d88071126e20fc12a892306023d143ff8ecf1582007212ac11507de0cec41a82df04a93c963088c969e2718447894f1b801a002c0078e371e8d3c4e7b387e11ac12d6e0708b5a9e1f0f6443e4efd8c9220a277dc83910693bd62aa86350af93bc608a806d0252074c0d4833c9dd304542e38dde9d07045419e80e1020224ac2a68c1686730d744a38339129e0034005800f068a01c449b835906b6246c48b8e831dd21ffc65e87e50b9a171c493894b126624ac21d8eef8c222fc219cc34506ba251c08a806d005600a40168eef06b20d6c48d89171d0609d419c8137027a06a42e681d29ddf) (ReplayFast.packedGroup 6 0x155403689a517663e763d189b89f37273405680a902d23e5e59c86ac983b26d40458089011a3e5c6988c1d02d2273405680a90d52164c7c98649135217042de8995134a153c7ccc43b1c753e5e0b489cd1f1e208434c89bd0bee17cc2698bd51342057c46e829318e60e3a704c951013a10242058f2105ce38227cac89903953e4e41289cc9f1f02b40548f8f0d5105a631081689f231c645fb4f8f8cb630644d44f8d96f626727c5c71115fd2c461b18ba701ae2c427c4c2a708113e1e0bb831c84cb0d0c132833c9f0b08641394f8382be0e527c0c28103d53dfe0458089011a184430389b10cbe34c27bec60710093dee0af85fa9ef316fc34b4e53935219947294f7787620c727b4c5990ba13d6e3ab8abe9833166460c4f4f8156029c11e836d04ed37f61818dfc98870f5c41543e587ca20aa60ccf69188603842ff80a9014e3062621c54d1886269404e808b0112243c04688250c9218fc7ad857f1a6226c42ff86210ad2272421b88051012209c1568f1f07ae3a42624c141027e03040874c4398863d3c6248f699eb620927b2c0ad014e01ac25d84bd0846113a7adc0ad015218cc31f86a913613d3e62189b9015a029c39184bb097a114c215854d015a02a42bc86330c7e26c47a6c6a90bfe15a2621cc4310493d1622e8e34988715cc62186dd015a029c04686f50e0a3c6c4d24c438c7e26c4044808b011a192469880a90c6602b4354854d0b3218844e485ff0ca2194c4a8809d121e15a42158c430ad62014404817309ce0ab456b8ab50dd20b344134f398d9a1f7c18f4f1b89763ab425e4ef3810e22bc1164445888a3ba628d842897eb16bc5fa4e23867e388c19e4ee185261d5276fc2911db30b841c74ecd858e209a1d5c80510121d7c1d58bbc9d7b0aac18b80650fc623f474bc6c30ecd3a1e216856706460c7415581df060a2b322d2c5a517653a0e27d818b00f139fe18687e29c3326740098011002a25626efca2f191e2862436c5af10d9370e23980409b632c7c18488589b471b0c74f4d7f8b2a339a482c9950026005400889049a3b0bfc5b64d0985fe0d1c19542558a56183c12a4ce7838e184c3474bad80d2019c3ab8821077e0e2441985f6927720ec49d477d8efa2eb2623c2ed10f92fce20a8e189287164c1a2824f091624cc4ca85c506da26a44a1899c97df2fbc62389b90d661be43704bef989a029c0568453096e10ac05586b30df21b340fa8f1b04e5002e0058e9696af002c73f4b4380163af256fc00b1b452b6e0058d7e8123002c048408f8016023a01ec00b0079024e0058092807f002c01f4acb80163422020c00b00811dfe005877e8c53002c3144ac780162d5a4d6c00b15bd01e60058078929f002c563494780162b6a4a1c2ff0a9a1cc45b689b8927f153449bc2ff0fc524ce4a8809d121e24ae06b81c9001e3dd40908db710d2012a036c6970a9a16641ae80ad0152029c0458089011a172c4ca80d7177215b42ff842b12761ab40368d310c6603942bc892b17dd246e22989ad127626c430889c90c1e184c2a6859906ba254405680a7013a243c499856d134a10ac20a84b70dea246c2cc835d135a24ec2a6856d1362183c309809d121e0c1418f831d055201944678f4d087d24ce5f6854d0ada17fc21d89b5126e26b449d89b10c2224ca49dc0ad01522fca49bc11712671fa44e4492b81ae122c2aa835d12a2027448786f5181a1814304856d082a246e48d839910421fa43ab89b5005601c44cc8afd0e6226e248dc951013a243c18e8323060601c46944917831605fc1c949119d9a2fb2485c17d02c11a7e1a68c2e8a43141474343398ca60b961ec882a84ab18fc34641158762203a038c43d086a2b2a017cb0d08c6130c210402d8d6600bc016806f00e1026e2bf850b0af900b657e8965005901c66ab8ab504ae0a9c56b406f84421b8a036c57d08aa046a017c201005b07e4566402b8a9a15b4101800f086a0c7c19187df060a3c7c3658859055a21ca014cf751779007e005803f007a0bfc180895918ee23d2007c1fd06060c7a006c0d70fa5002e00f8593001e00340058029068a0d744a3806f00da242449983590136246a014c01f0b260454017802b0052003c006800b005a254c2d785b30b561664484891712662574080813900e224ec23c858f0d3e12d2038c071126e003c006800b005a254c00f85b3122e04542c9859912ba377c1b688ff04063da42b28de8805b007c2c98115001e0034005806d126600b448d836f00de242404dcdc30e863b82036c115001e003400585ad0b2a245c4ae83711dd100b60388937003e164c007800d001600b43f2894b00da1ffc03789091db2253c4c2825511e901be2c98115001e003400585b10b2e3bcc48b406d801e00340058ede805b0454007800d00160dc448280d71685007e49f800b001e00340388937022a01bc016891706da23fc101837112a62f0447a8db11276007c3d28e82803f36c449d8f5b00da1e943d3809b1b6224ec08a802d122e003c005800d067201bc1b8895300e224dc1b688ff0e2614844848da712563d144a78203178223d4488890b003e063c07e815d06860e440dc8219073206ec0e68f3904ae0c8c49982e501b218fc68e406d8016003c0068071126e0454037802d122e0db447f820306e2254c19c8713178223d46d8893b00da))) (q (ReplayFast.packedGroup 6 0x40462b899491bb16441a18453084e086437488dd194226e2789c35b1e253d2e03589b10fca3bfe71b89c89b4b16546d24ebd8eba2ef2743c6b30dfa2bd2717c3d51a1131361ea8c4784463422034c08900ce01a400b829302c101a6045806911ba057c14a4c398c722dea60cc427090530460ed86ca97732e144ce4ae382e2102a206c3b105fe0c720dec5550c922eca036c829033e15f2035c06d139206f457185930b82172c4d489a50a9a02b4609806a815b0ed430d880880d706f457185c1135201ac4e68bb9015a254404e8dcb18b621ea056c0ad037a2b8c2e589a50b8226a42c9806b139a30444e28bb900da27240888683013a243c433889911ca2ef40e583b3182a0d9c1a98999008e267460c89b9194a3d3c1e3872b13820bb42064c198e0a117440384970ec23d2a60ac3b3100e0a9c20840ad80d627345c280ac9827186421b8568815b01b44e481bd00d627345dc8c1115c6164c2e089a90b96269460986330a9a0d146e5811112a202b4054809d121e0ec45d58abf0bfe186c30c8e870d5a15b442480d10f7a3af418d8303104e254404e890f07ae3de46278bcf111603cc2ab4c138a9a0d146e5811112a202744878b7b10520f5c627888b07622eac55f8e2f0c361864743856c95c701ac4e68c11138a01b40de80ad0152029c0348067183226a431686a90c662dec414899d020204e41e28cbb15c52ee603589cd07b230444e28bb91051304605481bd0b9a01ac4e68c15015a1aa43198c0906e23e32604c0a9014e019c0a0813f018203725dcc06b139a06f40458089011a194c32789a90c5a34c42e08f8e95a70d4c198440d80da2724341809d121e22645de81cb07661032557c951013a243c550c2e7188d01ae0358c4c8f7f1d8417687c480d72abc604806d139206f45dc883f138a21044e080a9182217fc0568f7f0d52172c4d287170c0e1534411868312a2243c22e8bb30afe0684370806b0d761ae42b684910162141400487be80d7117438b854d0afe038430c861b12a20274487842d00d626740778cb110a638cc5de406b8e2e0224045808d0c0e34c47bf86190c3617fc4a8809d121e01ac4cc82ef06ce1f144018e8680d702a4053836d026e2b4c034806b154217da608c06d175627225dcc9a90b822ee2604caaf107e27142c98599177302b405489a90c5a19943544aaf80da27245d5806d139202b405485ff1efe1ab2408ceff087d06f60de8811132a166c05680a9155e30443564aaf955e27344ca88110b3601b44e48f7f17712abe0de80ad01523e5c6098810880f07c41cb425386a20bfc7d041bd837a271403689c9157e01b44e4884713821d6461c41bd932a0da403689c918121864303861b102215344ca859b0d06254404e890f080e26740758bfb0afe026c55783b300ca2ef443988f71d461f7c6d88463037a02041e888270cad06f604e8951121e2ef4751830910ee22bc56b8e91156a0cc40de8253045d2abe075809b17f601b44e48683100e02744878aaf054e019447b8b850cae06f41e9840a955f254404e840907a20f541e988f190ca1efe47b8656880f204403689c9132a1fb4044808b011a30243038d310c32186c2ff8573015a02a404e890f1f2623c404180851b962734420865f13821aa471985d500ca21dc56b8873119e2314434840707621024192830107d1101e24587df0b360bbc4cc804b080e201c3ac87bf1f5626d47d284530e762aba203c4071f513eae3df89bd0dc23e727d4c59b0cb12b4e1f7833c91e3204403689c9132a166c3f680890116023460486071a62186430d85ff0a9a15cc05680a9013a243c7d488410cbe270435485d5091638cc56b886911e203a40de857d023e068c569804a91e3208c3418951013a239c4788ab50a5e195c173857908a63a943e389990dea1bfc557caaf13713ea64e68fa91ef2209a7d4c99500da272460486190c3602744878ad70766201c7d3c2ab1ea53e963ef854d12a2243c37086e308c6079421f8859016a15b27cdc0e90ca615f27c9c06d13923d9c4ca4f7992a202741eb83d9156938261b48f6698b70f5c4134c099812204603689c9015a02a40458089011a26a43168811138a16fc354865b1a62181c61c806d1392316c7bc48118c5a26a405680a9102216f435486330cca3e4a408c9a5132a204403689c90b66254404e890f07622c445d58abf086e186c7434c258a9e30763038c0c90230d8c4ca45a18766102220dc1a1032e30920b4c5050f8501b620d806d1086271441d80a902d202b47c986330d52164c2d089a90b8226542de89a50d7a10ec4088c1d07322c422d0c06d015205a40568843138a20ec4228f930c661aa42c989cd0fd226d44e086510ca61a0c4a8809d121e15347d28c1d07320d747cd81110b9638244d283d707aa10ec7498ab5189e15b444580d101e616827cdc06d1086271441d8f930fd23e9460e80a902d202b431986a90b2626d41ae83990ae6254404e890f132a175474080d71622122c7cd83229f4b20440364f9b9f3601c27d1cf0118453e861ea8aea9f373e6c0694f9f89a617ca7cdc54d0b26254404e890f134a172c4ca80e501ae2ee42b68323001e10d40388203179e05c44348e538096048249dc725155d1a5e177841080db300c7cd80ad015205a435686330d2e164c0458089011a24ec72989bd1a62) (q (ReplayFast.packedGroup 6 0x64521848916c712e425d84f1089d2bbe41f8aef16a52c466d689e695df019c2df86650b16162456dc1b315ed2abe03383f707ea032c009801500222b2c5ab87f9067d273633b88350fe2343a4e4c04d04ed271616f8088938304242c5408980ce022220fc7dd083d26f63ac8c2a93730d2c63547b380ce05ec03c47b18f6202643d949b58aaa349a4d8c7df1b6126a63868bca934b16cc5884071804a01c24d0c70715e9267601c8eb6898b00dc6ab4445898a11124ccc3011d19265649c8d5c930b0d6c7b3496586b2352a4a8c70f1c91250e2d48d5092471bf44b2490f8e3a343242ac6fd1be114860528520854300e474441e9854207a23e0c51318311df60628e8a8c5b1ea4541437780ce004c0088015120509f63ac8f10837f0d644c24123818a248a08dca190fca285a065c06716c502260098ada80d72a7c6d28a5480cf01ac4d88067011226d2055c3b1014f0d1c617409d81960c7a046c4250891022e1f7833a81131fa477f406989221a145d94067837e1f9431689cd0246046c4ca809d014e2674034810100ce26a2034c8310679019e091862d139a1df44e2811b132a26f403589b10b562054053899d0d7a09f4045808900ce023407080f91dea2ffc69886330bee17cc0b084d300d23a6a054c59f1de9029e31689cd02461df441c89c1014e266417789c506a621541018257137a088c7ce40a7815608644e28353013a046c4ca80a9014e0bfc19780e1026e032455740ab86ee268404e89c50d7a02ac053826f03ea0bfc3e083c7059e330434f47c1814e02ac04e826f03ea27141a9811b132a02a419680e115de04da1bbc9c506a6027405580a707920c1c195821904de08760fa8bc0813b046c4ca806b136202a40538345013a268410e899d060e0f2419680e106ee26641cd8bc5063a071c06481390f8227244d24377849e0dda10ec11b132a0db468c8998813b0d144e288550c5a2734091877d1072270408d899500d626c44a8809d121e250c4ce836d07de266410182ef04ae26f410c834301c204044d4859f1c9215345ff802b0afe190406887a313721acc037821d1d6d250e1928345138a215435e82ff06ee093c6c08943139226947b2873113722eb46014bbf96c212d25d6c6b305fe18b44e681230efa271442a8d811072270408d899512a202a4053809d121e1d6c3ae8aaf10e62ef406480d1027203841978ea304522164591c4610dc127264e2806b136216ac091862d139a1df441c89c110aa046c04e890f087614b424c8bbf1c4a011a4a1c2ff0c5a2734091877d138a21541a28d8100d626c42d5832506ee093c41c89c1023602744878aaf175a1d6c3ae8ad710d2011c3e08b2313491f0631689cd138a01ac4d8894317dd1df64e483b100d6244c4d84123938a18b44e681230dea1c2c3be87c08247048c0df4b97847a040419f41bf80d626c44e48b971df1048e4e28c01134a048c4cc81bf138218b44e6835d0406046c4ca8c0905de34644ce8257134208641f78343106a0384080863317fe26a2091c11b132a048c1b6899d18130d740df89c105fe1af413e8951013a243c6c08c0910420e6434f831d040a07f45d6875b0d862ef46b187e298130bfc6c0875718072abc5d6c06b136216ac4a8809d121e03445d68ccb087a10d4038869f0d960eb476d4bad81a201ac4d88951013a243c30785670d9e1b2410281fd0d6a2b32557cd8100d626c42d58951013a243c0078f75063e365c3078f051779048e1ae86bd04fa2abc0918bac923708d419d41238c5a2734064811b132a01ac4d88c090b56171409189a9067e2fb410c823d0c0226e448d8c94975b032404580ab014e019c4ce82ff063e07d413c826f0e62093400b80dc955f0234045808900d626c408d89950152029c65b814101c2164c2e289a90a9a026c5fe8ef50c661904698862d139a0d7403589b1037e270435e827d106a0f1c5d68d770f8a124c5574be187922f82600c9c500d626c42da81bf138214b435e827d0236254404e890f08760d7424c8bbf0eae1d7441083991b462bfc10181fd008e219c4348d63178735a42b44bbf8876046c4a8890f176e35cc43686b70d6a011c0688cc68f831f044e04b978c5a27343ac8c3692d317c41c849338816104416382f08f8318b44e686bd0f262e5a08dc11b138206fe3168c011399046e03589b11e96300c1b481bf0eae046a0dfcbbf13721bdc03589b1194e1acc5db87c30f8a149416281be823701ac4d88bbf137216e406b800f0dee1acc3708453194e08646bb862d139a1af413e8951013a243c3ae8db710d222ac7298399104220c441781c9075e046c0908bbd01c224cc6cb8d630b220d0c29687c10d0a26a44ce8969009524ce03589b10b72035c5df89b90392046c00786f70d661b8465387c7058a3a943498933045a142c22b8bc29ca7035c58886c7064506fe5df89b900d626c42dc80d7001e254404e890f18562bf41028db71b7e21a40df8e529997332c2b44c118d6e30425dfc62d177d3dfe41382cd194d3de60e48b729e9f04347114f4b924e2722756ceb91d5a12ea62bc2a7055a10425dcc4e909c61a5246ec2a505e118b63168f4b10ab271437c870b10aa26e2316c06b13622f8c412806b13622ee441383cf13423d2c4e283c7135218b40458089011a18cc31c8d310bee17cc0af88dd01c2) (ReplayFast.packedGroup 6 0x336a7fcc83b16a53fde1b4835313a13fd61b489e09d3b1ac474e86a69c4b18047124b1587922c527f9c28f00253fc61e783808faf1f5c3554fef877a0eec03c4f89855a3e22775c2a91dd53c261a7830904363c227f6c287071d3fae3ca879700213a0e74189f70e0e29da741c6f90e2627e2033c0671d05002e033800a96af019c5ab4b4380ce2d0a56fc06715bd004e03380128023019c008401580ce005268ac0671a291dfe033877e8c57019c315462980ce18a25cec06717392b1e0338ac6935b019c4d64afb80ce2bea027c067009d0146033805095ef019c57b407980ce01e24a7c067129d251e03389469fd33fa453f87e514f93fa63f487e715353f9e2a8855315713f96033838f07220a2c0ab80789fc70c6c18f86cd02e6139c4394fe18df2081457e82ad06353f7e35986f90d91216e1b6885a9fbb168c60b4fdb857208527ecc36d1a993f5e1ad8e809bc7019c00a8de29903019c339867519013f565e78ad7060625927e9c9c506853f461ea8a98962b0d4c58a44f38d561abc27985469f9f019c39684b70966173c0274fcd8b1216442e2810a9f97019c03c89ad099217ca2fcc067077a0eec1c48079135a13342fc4de580ce00546f24adb80ce0cfc56d86f29f93145c7e3c5fd163617cc7e2c17f1f6133760db8cdc9f8716745d942958eaa0b6c14a4e2b85da38aa7e0c0670026004400a88f49f7f0f247dec35318a13eee31185f69f73019c26680790c4605542fb4b0b8e622c2a7dbc10706853ed61058d0a9f67025404c8481003204327d8c1ad1b2d30ee2d7871118753ebe0ab83949f5b198c60c49c98e8227227d5c1b71f5306bc2fb4fa5910222827d0c3b305da102221cc5290872124258ac3a1060e2eac78883a9169a0e0c1c084e902d62ef45dd81e31629174e02685d29eab179c2f0819d1ea93e763a087da9f2f09ec15f4f938a9a3d2a7c7c105011d3e360d980c69ecf184461a4ead9d5a3d96033826d009d3d461b98ce09e970c1c3f14f358fea1fbc3534f138b861f02782c23704e93bfe28c80ca9db70ae41c74eb78b2e2eca751c24103e53a3675c84bb08462e62745c45d1d131bec5b54e538e7a17242594e4989de1352712c5950c6a1a326f8ca2b144a27b44de8a269bdf289410189ec9b6317f42f9817f02c1355e039863098071f942c4858b1aba355c60184270a2616944188db1012a06b43da85f70ea617fc1cb88050fce371659f8db794561d645124db19a961eac16d84d500ea01dc27783c50bee0e3c6cbc0c502c135760338adb1069355e2d28d0d1755314e386843b0b52314a6a8c6fb0dee28fa6a5c06700222d5a632c6b318c934765358f1313bd3436308860714b1127624e84a309f9300e033858b0fde16943f387e51a1e352c2fe85f3035a03140bf85ff19d618c40b084fb1806343425e847508e235745ab4d0d80ce16943f38d0d14f23b843d5851b002a2402686cc33150a2e9451f4c0380ce33d477087ab0a36005456545a58fce1f9453f8a89180629cc2d2883d0fe22a5c37b882f1a1a290c2d4843b0a5a34746e28a54959f15440fe8ace9a1b1f9460185a5107a2a244178a730fde1fc454b8d0d14ca352c3f38d0f14fe12cc25e8d510a26109c244858b1b2e17dc0d680c5175a00ec6d8807500ee05841e28d569b6306b45d687ab09a9365e3f8858b0fca29cc3f684ef0c62135441887ab0ea6245c5d68a2f021203fc1cd811b13ce0f246764d5194e617f42f985ff19d605fc28d8d510b1611c40d680c5175a05846aec03b1aaf0fc46aac28d071d35465448a550b2a153402186f7138e262c6b08bed192e363c4f380d900e2013450082ef06b209726a5cd270bfa17cc0bf84f30c61349e28684eb0a9134762ca86f708ba10ec6294d0f878617f42f9817f09ee18c2686c7e70fca29fc3008d0d0b12295431a89611486165464b842b1aaa12ca686c6f70d662d82663c0ff0b15330611c833a98d7035c1ad8f5083ab074c0ea8181009a04f24e6c187078916963f289cd0b492abe2a68d1c939b1e4c54845a58fca2a246018a73152e31ac6608a190b4a0dbc4e6883506760cf43d481b5138927363d587e507ee1ea45d645a58fca2a246018a73152e31ac6608a190fce29fc50085a507de346451745a58fce1f9453f8c6b1512300c5398a97198228644e686f7106a1ea479a85a4939b1ea455787ab139933063f387e514fe0bfc6608a551a1a331c5008349183d34363d487e50f5627345d683f3073628ba663c7e50fce29fc6608a550f521eac3f287e714fe27345d683f3198e28ba4e6c7e5106a273433c8bac998f0f246d689e70b8e32f452185a9087614b466384530b1a03846f74cc78dee1242660c6f70d66330441a83c705c21ea45d683f3145e26e44f3896d140232f45938a42998316542a686330af2119423186330b2a1bdc35989c712922ff457986e298d71f945484c3798562802617c2e10f69306623a858898071f945448bcb05c2300c5d68c098f522a42601c3c70fca2bbc52a87e714fe1fb41fb81b303520fcc08d8a2f190a0d1c6018aeb13cd300e3598c031486117437d86e0980732d4600cd1914012fbe64287e297971f9441f88350cd219ac5d687ab15212eb60338013002a00444a545a580ce18cc3f28a550a9a2a243f3833b06860dbc3fc87f706e2013c4f38cfb0b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x42ae50d82ff215544de89a83fd036606dc2c7513587da162433691338026433a898caf7225944be52a8a191372279a896c66f0b1144ae36c91298daa2e62893c2e1051644963aa84d10f71448e0d98d4aa1fb1b5487e5121a1d243e48718a56a23f14743dc511d967e28b2854c01909a642a270dca031c3627a288dc62300f144662a68a54a22f0c047965115954a2bc48498568a22707cc04851118b6616644eb50fd8db243f417081b71732443e28e8014a21b06cc0d780c7011d38165178a1915123814500510b8c7e293a884ca2f14322a244b68a00a20f0054882c0132175440e539859f14a9440604b81af18f617f287fcc93101143f636c8b9907860064854d0a90bf943ee52a8a9b21f315342cc8568a1ef42bc87ac805152142a60bf81af02c11b6636a86d8a0f341e454c46d9a1521b641e18755071a17ea854c6d5215143ce51890c186020c7285bca7d153a2a6c85b8a86a1530f0c85482e106660f0c86046d98daa1b6286bcaed21ae17ca28ac0110a2a3dea878cf7b121909466368250a1df16442c485c70ef943b62cc9008a1d72f54517408d89da0232874ca2d21cf2f5454e50e5945a0c041c14dbb9b7628ba871cbd5143d2456522859714ad00860108914a1c3424c50f8cef13a538061808e00866b04e419a8140a1bf2f5451450dd95e228c286dca3113d22a741808e08a1b302641fc50d798f6109404950d5869a286a869c45d16d543461a68a12a19f19b4866c01500222b2a865c47b00810436062810ca1930ec46a250c5947a27ec53c800d13c1430e008801ca17f16a452446d98db242fc86183c32189430e1e190a9158a42f285fd0c307860f1c1f890bea18f0d741a38a16a1870f0c17090c3218b41ac2f950c3878642a456290c1931217ea85fcc3f0be5262600a80111312113a85ec0152177004448650a382fa3ec2061c0c3214542e667a8806a16f3a3c54a50b18b5e28f2254c4a909e21142847c49b0846113261fc63320b91b6661f801b211e42c436c90b305ba004c0ae81b70bea31ec26684490e461cd43dc42dd85ba42d614681f2a1670fc41f98012a1630f0c0e185f2a15f33d4548508f8daa423a856ca2d1e5a274a855ca03153a0d845018a8b15ce286a847c01b089e0f0c03a908f215306dc0d785f4a11f005c84750a787ee0fd400950a5a1422bc45188a25144e3a3c51550a382f60582850caf1145d16765568a4114a61674538509f86022dda61fc6d5187d42762cc8a4ea13704f409f818101b940be535902f144d42665158a6f1b5a278a84bc54d14a1406e80d8a6ca12b2bc451450938a9a287a848c4ab0936162261fcc3f012e0f0c00b801b089e01d4847c1610bf542168399084a11b0afc845c1f520e61b3453c508990821a9a61fc6d5187e006c21586f50786113439487411dc2421e8398a79210b30a44fd5083940630a45405081904a2a4a83fca7f1512236c500507d953e295431f8a72a0d341a4525507b94d618fc526507994062a044de8a8aa0e32a64528863f14dd30fe61f87e720e141de22e8a3ca0eb2a1422e8a3ea0e330fc1e19070a0e731f453c50719dc241be3f2905fa0be2a4261fc6d5187d41b6529863f14e141ae31983c720bb20a45494c3fa0ba10ac1e18c3ea0d318fc5344c3f9dc217cc2fd866d0cba0e2461f884d104130fe54886f5187d419e3088a68987f33d4552906714da18442b487dd0a9a30fc52550679df229ba832c9e11682293a82ec6d520b9418e1ae906185fe2b9a82fccf5157d4176339905b878617ca82cc6d5089d415e1de8078a0ab0d141a6833f1c31414e0ab81870729414655c832a9e7b3cf4480504f836606b41cb410f835a0314087504d9512181c52e425984060d6412c504b8df2329a824c5ab0b3229d432d8a56a08f199c331901d80264072567caff1b1e15c45678568a08b1e543cb8d4aa0872fc42b4854f148d2e3e2a18b8ea083155431a859f0af140fe0828590a07b16242c5847f01fe352a462c8c507d134f63ac8788828b051469e4d4f86ce353a813c3c3096d406e3088568a01f019447e876a9c7f1fa452542b383620e5c66e82b3052d345671f86770cf23454083801107ea3f4a68ace3f0cf21ebc3d18d15201a243271fd00f204e1e6471f500f802e406c81e83f507ee403a81ed01b0de23eda813c831204e328481485909c7f1eb441a903706ba0f1c1f783f507ee3f04806801111fe38fc00e503b82ba0dda81cce2d13bd40de1fa83f7002940d611c8340a0570db4815503384720d0a818c60114b940be6d689de82070fdc0818342a05b08f4585502b87ee03f41a0502988fa0102813c1092005409600a890ca04716cc2d789d4a0430fdc7ac501f938a1bca80ec011002a24ba0e1c51d036e0b8400940d58386035280dc1070b2140666a5833ea02f1e9c3d28d4aa02b1e6c3ce8d4aa02722944394c418cf20424620501189a60a52807c47d08fe0044020500d8f5a004a805c18303a1402600a801100262572803c84f106940165d583831b3b17fc6ce42fb84ee09d415a82fa823b0dac022811ca0071eb43d78d4aa00334542c84fb98cc23ee2727cf231c9d3ffe3d0879f1a9530b62cf863f0c2220246168b469ffb181c2f34fa58bee17cc0ab84cd00f109461d88bbb08120c6c7838251045e3e941034ffb86e20dbc0274cdb8776) (q (ReplayFast.packedGroup 6 0x45740878139131226944f051e58be617dc276815700f1478e54991cba396209a8efc0c321ae43c66b890f0921b030c19a890d0f4a1e9c8ef8293002605741cb51df921a1e8c36a80c320b218cc8ef91e0a0b317cc2769058a3c3209449751df87863dea8eeca8f14f227ec50982030d3d476e1c783992171243636a80c3089e11341e180770e623dec70585f3042e243428e8241a16a090400951d9906a19cc68587b4a3af080c50051d585fe284a8e9c09101261eda8e8cfd11429473e1ea8a108d2f2a3434b89faa39b0a4c1cb51cb87aa284a8e4cb7b1425471e4a589551e4a25728e2c013047e42d28e1c6cd23832a9453f8a4b20ce2fc28b4c9530122024c0479168a37f057433085f4a37b197c2f950b5a16a004a8ddca1307aa102a844c65f211146e67708093236f45b43dc44a98daa0f0a061c0c30fca12a267ec09919f946be0488093011e3cf2743ca8914fe28047438a18a14b3a3c512508f848a0cea4dec9bd140512a636a908f0186113439e87430e5a429406186d5089a1cb43a1873d0956113c03a83c309522e648478335236a46dc8d7833d1f6217ea8dbd0df236546d68b683330f7146ce5188a8b140625b450d51af8ffa0dc474e508fa35e423a8d8c7210e5a11328d7c7e5018546b653b8d1913f146ae4fb896d141d46a617e82bea34f0f24508508f866a030c21586d5089a423c2558743225a33648d390bfa17e288c64b8a1ea17f42fc5d58c9714a9469e66c918d217e1844600cc0114fd42fe5398a69037e27d26a3cd47217e28ca870d0e114a9469654b861114dd45be8b78a8899b320fc66c40c38daa030a8d1d12d0a36120a62aca8914aa2a5c5398c551485468687f8a90a33f43e452a519d808a072a034c5ab14ae36ac87c845d00d1466e32d85f2a3330f3c50e519782e21042777c59d1ddd244e4898a90868302246a58340a32b36ac2b6519397aa28aa8c8c0c50079463e5788a229b5336a4518518d945e1844511518b879e289a8c4c1b5035a17d28c3cbe314d937665458a451bb2295a199c4d106653fce7f99112a2973fcc0f943dd990a28c454c8a9f1436452c1ee80b30639428e32d85f72146163a8b1c09722c546168b1918389a219742f95113938a444c3dc51818bee17ec3398c7aa2ff0e040cd814ea2fb0de4137517b949a2fec4ef51798d720e8a8bbc7c7054e1f0a888d11114a6166c4f251758d2e27e26f3c3851bce0e0a8b9ca1f21c22cfa6ecc45d0dd10f761d4880710120e141c084e907ba218c6ec5171940e2ecc5084eef9522293c7778a6ca29f34e44d750e18c22292284ac3c9142941962b681750ad1416e17789f681872e6406180971c1631ec26690589daf2094879444b889626265298ed7142d112e2258d0314ae286c4f4854d19dd112e8708a048187112c06140c1818200f2225cb990786453c2f940c39732112c19a905b0c66030c32f865d0cb631ec2fd89890e8e457489e49898c66113c4c480751f62451489e40c39732416c319844b212a1d1425584ad089e0f0c03a85fb018642047d8842b0cde419276bced713c9419655281d30272419284ad171089a1cc484a51719732416c3398c7b0bf61ebc4c4516f8c2229aa8b6c2db0ea93cf60088bad06ee004c79e901ca2d70a148b58090a29f2e6422783c300ea01dc8a7516b846607ca8b4c011175a0ddc0098901003a1d647ef516794aa2d044f35165841207ca8b1c0950f71458659f8a2aa2bf056c047515d96ae456e11c833b06860db40865157a2ae17ca80dd0af08560f0c2f9865f154a41ac54890670d921f7480d5159941e3a3c50a51578a2e31ea8aac7410899454e1ea8a04a29728c454f9139874e0e12225cb990895422e14487548897422c8a591390e8201d403b84ed0896453e2fd8d01002e0a528a5d08b066a452c394914f0786382a8a8c1ad02b60d0c0f8808ea29f1e5c7f58795138a41140098de506ee24041a1914d9d0e3862061c5f3018617ea8a5c7910e9145261d38d74a28f29545448bb3148544ee19e833b007a08fc6a540c38362030a845d08b227641765498633225641728a2c24506852d5e0088b5701120d0a89ed13d1525450e8958828a28329c42d689e4a27b44f482e513f945e0f7c50c513d94260f7c514513b9732416a89bc3cf1449112e713844b09ee17ca89ac3cf145d44ae1e78a28a20b19cc33a9106a20300440b050fd945e2a6c5008a1906aa0f24702508b866a3b1c33a86730f424412688cc931227244c53646d9874e344450943358daa43f4895908b066a1b6427b85ff08a21cf4846c7e521ed0cd636a90fd22560cd4845c4250eaa0b841c685fd036e443a19ac6d909ee1144255912b084643f42ff842b22020cd4845908d20d626b41dd83fd05b216242f68394a11b0fac89a906aa11744b4835ca4f21f22a3a19ac6d9066a1f462ff90f6866b44ac21290fd0db21f444d683351e9f0a2c3aa43358fa243f436c89ad0c4e188427b84510e821ca425684ab2256108c2159101077644ec37a906b226e0ff400d801907da074c06e833506f63d3a835c2d905a642323e8c6d909ee114439490fd2256109421586f520d6343c2fe8623071a0e2403c8ad121161f4415f506ba1fa44ac89d81b720d60b843ca8014a2770fc41f9879f002944e639b8741089544060db9100a0c32a0c4fd90611425) (ReplayFast.packedGroup 6 0x29d471b8a9e884b092439a8737084a11ec1e38a930dea472c2558219150641dc52744ab86760d0c1bd812f024e13b223dc82715251096124873523361f0439b85910b1203842c985c1151e28f44fd89e101ae047219aca8914022a6c8318a18850f0ae41e2424998d22a42061c5fd02be0a1c141804108f60a52034c06909ee112c82c824900d20cd406188351026435a14ac01502ba17f2061c44b00d20a5427b86d508a21cc431084ab0186108c3138249084a17f47d8801902c22cb425644ab80d20a544d6824909ee17fc21586d5110a0f0c2288f4f095616248354295849201a427b85ff0daa221414a80c3003210942fe817f1f620584596842b224131c65d58a90921b16242e08c708897112c3f2890c889701a4124890d066a2aec22550f7a1f22932225c6d5078601a427b844f049224342fe86270032114425588850bfe10ac87b858902c2025c22591b720d5112e36a806909ee092448690f70c42221422884ab0b1217fc2288741089543de36a83c300d224344d68f4f0f621b541e1806909ee092448689ad1e9e188422884ab110a17fc21586f50e821624552910e921b1b54124833521ae243466c8d0e921b43dc03484f70daa435c486844f00320f0c12485ff1a1e17f43118161012e46dc8d050f780d213dc36a90d7121a0f0c12485ff1a1e188c03c8f4f21ed435e03484f70daa092422884ab110a17fc215858921ad443e8428bf114950a5603484f70daa443c1e182491a1e188c03c8f4f0529443e03484f70daa092422884ab110a1622878c3cf1b51435e5d590faa17f2d4c350912ca10f378c87c9008a0ef41dc374505d808200f42c750598e421cb42284249849201a42f5863320b24174337866d210e1cb48db9080a10f01a427b86d508a1417612487e520ba0cd41248cd900d217b427b85ff085618c40c586d508a21d0c1c890bea0bb4164124806909ee1b5482e8cfd08a21cb488f505d8daa01a42f58633173220bc8b69080a0b3092403484f7121b1ccc39e8450889b2eac539424984921134337890c889b01a412482958bfe10ac8354249889a006c00c80690bd618cc27b833515a214748b6882f2036005433a81b50356416414a80730c6209248db86d508a21cc4256c5ff089710ac88a4249852a01cc3c887e908a2037425584ad0e8204e4124834308954166145807903163372226d12900d301a43f2844ca03719b43388014905f19743308014889b1134212882f09361b5482f4eef8c222832680c61114d92f766b989fa905f01a43938733089a109424d873f210d1f5e2cb859b13a901a6226842500d217ca276c7d70d5101a62268425003201a427685fb1c16126c4858821105e2432489d0df152513b622684250dea126c276866f0cbe244c777901a922713b432f844d084a19bc24d8069003217ec680816500ea104c21586f50daa1144394874120e6470c8e08025122628bc4c589c7153628045398a55233e08040fc860f177a2f7442949139926244a67cc3c9144925a6548874da15e324c40344ed889a01a4212849b20b901a622684250bf6055c27686d51c1601a433980150f5e1e843a2844100f20eec417882080d3113421286d50936382c19a8969088201a482c86330e9a1d1486b866d002a43c467c9144a1e3472454950d78a3a19fa82cc335089a109424d89690bf61b5422080690c661d34705865d0cb60054549915b239140ce16d829680d311342128e0b00d230fe3ce910e93131f344104969889a10942fd815709da1b54705833500f211441dd8821071e0a0c00a865d109a1ca4034c44d084a1b5424d8e0b066a10ac37a898908821d24034801512d219fc61f8cf9206525a6319896880d318cc336865d151e20945228a8b00d229d267ccfd901c233e47f6ca6d18d6278261fca9314260f5461f4989889a109436a849b08561bd44c484509e670ec460f4eef8856110c7774e2787aa285a6b8cb7b141d2b762d78a3692d3196c5478903947a2a0c52790b1183513b636a87ea89530a0c1c7449b9c160ccc8b68014889b113425485f2889b030c48184ed1ae2382c24d833521e225a433980130f421b548d887ef23b20ae42268743042d25a6276890d8c664202481c4ed01860cd448190d71fda4792481cd711c1643c41c7828d0a3a004a276c4ed018612a41c544ed8936030c19a87e509da46042f944ed866a030c655849b085613b466c866f15ba471a276c4ed066a030c655849b0daa25a47bd91b1235d13b619a80c31956126c39980c30e7a389c7bd89010e7e23fc39389030856236a24dc49b121a030c19a90590daa3ccc8aa842b071613b47f791df220a2b748b45155921a1b5479983350186126c82c91df08560ccc8aa8f7b236e20bc4109168a2ab0cd4061896920b13cce8aa83350186126c7999058a3bf3b842f891cc9e670e2c2f88f32a2ab126c06183351956416424d80c3066a1e4c3199155230313b47f25105871617c48e68633072e0a2c1488079030e47848828514a2af25a48db51559ef647821c5c5fb07161d52882c1b5018d2b7633a815f15ba145224dc49b0daa455436a890d210f1bd4215908693131d04843449b921a1ec424d91570f42441224dc0c32302055c0ae91df002e1b54486833508561d1c3a284ab095a126c89691570c6619cc32f8013051a0e3c1cc81d301ba))) (q (ReplayFast.packedGroup 6 0x2b8c4044f578ec63d5c7ef44c58dea1acc8e08b1d1ca213128e0c039006e1b9a8d8c8270d6633dc7bf8b1d0346329c37080370a1646c2728c3611ca146c670d8654a34318cc1248bb50e921fac7f9913f233f2bc4512513f8ede435414583bb15a23e0c48090db99561e543cb8395035e004a86ac9ad1f493fce3b78621108a150c41084af0d4e060c2e585f7034a0742613c4cd09f9168617485a088971bd42158c2708953c3e0568f0e92473e244914e1b8ca6166455a8ad70c36386a730c645019d386e78f880899ef10f43b186c88aeb35a40e38694883b142c2ba841d08cd2ed612490730dea26ec4bf893d14f22a0c26289fa91f30d843b488f911f621dc06c8dfd176a0c7a262c2030d9a10d40378e290dc21b8c41288270a16068c15084c51b6a33da6ecc5cb1b2f06946c4c17903a12c862a185bd0d4d2b0e0838471008109263f482488b473eac06543df94560f765618a14874719842fb424987be0e8c39d83dd153e092437a8b211b1229145458a57153a168c6ec8b8319ad36261b690da9643092459083df15260e8c1ee8a9f14621b4c7888b3f0eae17fc774833322c61b5c7f9901d05c209921d1c3df04922c845458a03153e28c454c8a9d131e25344e5830106c20e9c18e80d901a2201c59f875f0abe39841d143dd96420f7c54c8a9f049228c454583dd049e286c1838a9d131e43541d3831d0d3e0ea459f80d10abe21443f143dd84920f7c5908a9d0bb20f726a1c61b0c322ef21eeca9914622a7c50d8a0306aa0ea4545830715ce0f6c4a689cb167e0e9c7888b0119a21d7c0fb8d8907b90f7e1ef824922d12c1e2fe817f16851e0635c86e087bf09245908e1b07be36ec5ea86f509161cec58391930da624844cf8a27104a18cc7198827078e1b4436b8d431bf2438c5f18599144644941a180e10f02365c2688bab0bfe186c8c28d4b058218647484d97a36e46d42fe80970c46365a892cee5233e08fc8924df99fe612962c884a50b152c1e6428d1b17aa258c4cf8a2713da28144d082231e160f9c41286b9065e1ba42bb850b160d0f7e70d8b2104921d2c1ef8bd51bf13fce0838109007a3fcc268851d1b6137e636986f5143a289c36886d71dd216bc4138825078e18cc13280e119ae287c083810911ea36c42688ff29a873e7c77485ff18690f7e590874b049e092437a91a1190a209c89f83df07c2257c48e899b142a281c1d483a71e222cfc2d78f2d0c3620942748d4310e63a445bc886b1bf1468612490df970a281270dc24921bd2c861248b21153e28c439a8a450e6e280c54e8a8b131e25344e58af106020e9c1b091a10b5e0c746c18e1b01a23b046d587e3182645e28d0ca0306c228c45458a1b044636a45a64b2184922c848b4510590ca23a4882516997aa28b2735c1751cd52c8612487350e6e1bd45908bd522d1467e0f88ee4a30f0e9c1808380a303168c60d51699242267c5178a1d144e27b450f83611b96168c22e8b2719ae209437487df0d720684262912981623dda590d0eb164244a451383a706022bc476091579e5a277a894cb2117aa27b41b08a1d104a209c8949155a31a2eaa894c1a3133e258c2b985d90d063b044e985bb008a096c32a8b7908b6125a12dc22104b52c865ea8b21144d44563be8e690bed2c866428d1b13da2814111832f01c2209459086e8a20b125424b84df0a651b4e369844a84931b441244e279c4e2a72831ca430c2228da28ac51515d9378e70c83771bc6418c6f24fdd9486117452a42498fd209224aec3ed07d6004a124c06904924454894895d1dd224bc7ee851d220a0b840db901ca2533b8489084cd09a2083403c87b902ae0b848e6495d96722572882c51d236e134c2f584cd220a455a4aec069049244544ae8ee91fba46e489484cd09a20a4c1068fa500f21ee417089169fbb057c8558aed0bfa449c17084cd09a201e47ee8010a25301a4774809301221ee24aed12112ba209c1e390ab12963ba626984290a3646da4aed1211dd22572890cee1052607cc26882df0f713ba66348aec92bb25742688ee9012525768db84d30082023c048803d22261644145895d1f4a2f8c82c8e98a23711c421444c98bee17cc0ab84c900f1445612487b0a21f31a42f950ab82be2bb475383910bfa41640c584ef0c613f0e0ae8aad9d4e002c1c844af8d5a12bc355446f88de024a124c7370e6a09243ca8797155a40745458a45215618cc330867114ea295c6d58fc2a1571e543cb901d1e760f1c1f690aa955b2ce41248aad221d3f760d98fdca21f2a6c3ca879721ae057487dcc690bed435e0088de29fbb06240634f6f8a9a3f72556c2490f2e1e5439a87370dea3dbc86b8aad21f605742fb905918e63a9a87dc013002a004480485a31211435e86b818f02ba17dc2ff8c691292271c5448a011486295487d845d0a9a363c2168f2b098a1ba286bc3770112004c00a8d4b0022402447f890908ba435a870d0591f49435e41386e9078e088c1a18958a0ef120c2c450598c3e446a7b7c73511093b6e2c880ff0bad355e76d8210910b1e54639888495bb1f042c848858f2e3cec36ac0151a963dba124ca9316720922267c4cf002912b603b8d56884b16ac56e4249884a092454884ad09db38dc53a44ad9522461c255d0e1175509262128735049217cc3e085910b12175c08091cb08f7) (q (ReplayFast.packedGroup 6 0xc046ba8a031fc228c437a8bc10e8229144c7894d139616bc549859d14ea149c307838887c30e1418781291fde1e0c1de83bb1f9626b4576892f23d22a4a1c2c30f02520f841c28d1f13122a4a68fc12904922a0454586b3153a17fc4d6829b0a4f29d437a85ab1462263c4a689cb06ba43741cd83011b1e34645e08d830e823cb403881fd148a396c2938bd6870b0c3c094838515250f8642283e0870b1dbc6ca91e5135a39e45aa430f82520e1468f830e9cf317bc0af908b125d347e68f8a931f3e2bb44978f3723b1347e7ae8a9e870b347c187c24902522a0454f8a311e221d943b18a9317562a2c3598a9d131e25344e580ad0c222ef453a830f148a16bc21d91ff1f150c36001830d03ba0e041c283cd029d0c3e5d086b3131e253437a85d90e82280c4b68a1b23c2295c6d58e03161a0c3c18684c310a610d423184209a3f04a468f8a931b2b2bb47cf892f0526436a68fc5ff17b32eac54f4b5585160e523eac6211fde20742a0806905c213f42f88b5487c3188441087d507c22b1a3b4cfaf02ae158616c839087c318848fc41f9802a3a620b7c5610fc504a60fc8a8f049207e48a7816f025229e43a086f520e61ef45418633147a200458e91c1137642c44818f8b176e196c1558a6d12861da2094c1f9049229e40fc812915050e2618081fd159e2f643f141299a3e07e409486f5049205bc3a0914f226e41cc127843b1f162edc15591430eae28a449e89bb10021ef41f0838914d90f8649e897f137621141808d951cb60f8415086e09a3f07e40b78741147904a60fc812915051da63b48acf11f6184c43b4129a29e1bd4124816f0e8207e489b90730e82093c3de86f5147a04a458e8801137629b47c58bb705560e2673c86130c1e357a094c8451a3e2b1c2fb882102ba0e647f783890a821ab435381bb03a204a413290c7237544de12785ff135a188414d907314f22a0c73cca3d084a470458e843b1cf215a43f0843b0ae229b456780d71cb6149e293907790d247b2836cfef104107e60fc88249e2f340c51248859a06289a0fcd14f0c6607e4442906d0c423e7c8e39168910b07e48a7863302de1d0444285f30f821f342fb8f9f0ede20840be8591238e3ec2442c633135a22148b44e5b8fc63c5c366488585ee1dbc8f283bb23f907e6124914f02de07e4319913f08db44dc413435587360d7420441f98c661d0437a835508da1bd43a083550c6622140fc8826910b18cc359859d0dea1d044424df38602287a5e1c3011445221658e86b32332209c3708ca72402434c1668a491f160a8410292068b3b1dbc3a08621108a20843ca91b10bee05f43e787970d5a0694880446d8b26167431088450f9e1a9a1aac63320ee15cc5e1897b127228ec21d888514d6190c1aa87dd0d6a15b42b48685187611b472d88d286ab190c21d863306aa289c49c897b136e3e2c5db82ab104e37cc6b49204978718cc359907723822c742b985d9110a466441386e1194e068c166850b241210ec7c58bb71cf2076c1558ab51b6a2f0a903cd69240d48264d78654a40f1acc8e08b1d08763e2c902cf170ad1466631986b323624662901c5f7028638028ccd199104d46c63b791e521aa0eec17b828b236122163b78621108a460c4108f9f0bee120c0be8591110a3ec283bc593084a18848c18f9f20ed4806052809f134e117424b51ff815a07f45de8d630fc60c5c2b64acf88762b3a5ebc5710ad203645eb51fd85163e0c8f78952a3f70c642b851f98d5a47de0bc85f6a3b31e548ec5011803640422eac1cf0ba947d653f9067167d47ce30c8e12a3e32cfc51151ef84120a2415f51ed808e12628f5cb3f11e947a62668ee0a3cf062403c49558c2225527c6d0ab1f1a00428f2c4d30f2a1e5c14a51d98f2e004a8d8c2bf1f0607d41048f8b1211347e0ab85f682df05bc1248d1f0eae29f44ff8c2b150d347e0b78d1f151d1a4647386909a3f05bc12489ff14fa347c0b7914f04921d24034853f23b246c448c51d993fe2a1c50b8e27188d471e86a83bb05163e0c4a98cab23620e540ae88f2a3630fb41f5879521ad46860af90ab167a0e5c33882910021453e12487eaa237209c787c3d71e1d415e1f683eb21ad1a4655a853103821a4281dc4d3223540e605080a3081d26263b789889fe700446f24e1b8d663bdc1b3831b12ca37a41d784e71abd2ed628186e08a7f1dbc266853f0c4a13f248ccfe519b6415a262c0d7039505be0b78824858f453c2d589ae82df09245da87490c6646840b78ff3058e0d545788a2686ab435414583bb0f2a3b7c81d839483f30f1c0fc918a858f18cc7f984c5058e2bc44f642c7a1aa0a2c1dd8f830f2a3b7c1ca815d1bc907e666d90d482df46843198249176a1d2424587bd0dea24644db897b127227e45448e1b14d645bc83d8ef90c8619142d588090ec61d940b781f9058e0d541b5903914210b1e41382c7059a095a0fcc1f90d8e15c42b4817317ad05be4bd89b710f605bc4ca4e1b9c36478487bd1cf104d386e74a893912f626dc526865121ee316c70d50f7887a186487b4919a3421bd48e3891912b6265c50091b113ea3d5c77c8f7f0eca47628d8c683132e1bd42ec8e95236147862de8b59021241120b7c8e502de14c434a51d98c86191455a83b915ad471e12484c5234108861108ca6a38713a43644ae3876a) (ReplayFast.packedGroup 6 0xa635991c1163a3ba41999185091212c41f0919318ba39541b1882517aa142c50f8fc10672301c5a0857701ae0b0443d84e501a600a2258cee9230a0ccc4108fe51dbe449c009851521aa00ec34c869d09690e964df89411306278c5378a2b06c616cc06b83010fc605bc18e85510aa607f410283a510b201c4439860f0ae10f7e12481290e8a453c13780c1056e213441091b5099a458c7f78b3907bd0efe4e983bf01ae3b5a1efc5f7094a031448542b78cb616f48c285f71b12149a137c0c1229e04a413786b30c4218942ff8e6107c2301c15b8db9143d0efe1b189d2855f0a2c7c1426fa29e030412481290e8a0f7c730919304de12c46798219167204a48a78e6104921d14034903b135a1d1c6fc82af22f909be094826f0cda17ac8db426f825209243a2826f094e1622137c24902521d148a78e6123261884312826e85e734b451642b79492209c2a683c71a5a2464511426f98ba0bcc2298cb30a9103e629a91b6818304a43d8914f049204a43a280c101f245a44a3825f80d23fbc31284cd23d2309c7bd84a10852254a07cc1290182453c07c884d02fa253c313817b22d105f6094914f104239848b440f9a29e18840949183230a435c76f91688183453c060881d0252097c5df80c101f209243a28747009a453c19991b51a4e13347f78e5b15e6373c13783bf030605f40c3800b19c232dc0da85c50cfd09be15c82b704dd2bce026836d05e62f542e28a23140a2e0450f425f8182453c40e824902521d142e58bbf018203e43a3804d229e1bd40348d951fde396c57983bf039e061c0a0813906da03845ea825f14092bce35982b705722c7472a8cf318ba0864229826f21460db45ea8a1f140a2c3423183d515e62eba5dfc0c101f2453c094881d236a464c13dc4cd1fdd06366ca8fef2325030607c914f0252030442688210eae253c0b2817b232609ec8c58a27031a0d741cd8eec84f70924094874509161d1c12786f504cf1acc36580251fbe39543e287c3238233cc62e82a3058a137c6088503082a2ef444088d110a621ec116846701da097e1ea8bae82f7055c66f8fae818303e48a7824902521d143a3826702f6097c0e780c10eae09ec5df818da316289c1ae839b06020c740648d8d03192efe12481290e8a172c3a3804d0dea1f0c28f82f284f7073c03985cb009a3e9432e866104f50bce37a86b308962efa147c13f1892352c1f58fe48183097c0e785cb009a01a47749183230a09ec060836d050b2f5486f40c1827e05046a580db01820a3c889427b80ea1da47f28d4b15660ff212fc94f230646d42668079230a0abc15f827b05160a1473c8fc082f709240948747229e03e413387450b96013437a81f5059e097c13582f300e6073c10a81410192414c0bd875715fa289c1ae8e99873643020bdc1cf028205ec03987551f76145c3dc8fb90cb6070c7038c4885e707d44a78ad1236a0ccc26687b900f23b7c170829b04120cec04890c7190a02bc5878e5517aa258c5138a050d662bf47f186cd086a32c442c426790021bd454286b30896099c1798e990eae1b2c7ef82052326073c0398165128226fc34185d902ae3e940c6865b019229442cc843d0faa2fb274ccee906662f548c28a2b22423b7c86142f3929e46d45ea84cd145601e414582af057d099e37a81f5059e099c5e08afd14561d5c7c18ad1003a3ebc8f791e900f103e68a7824902521d143a386f5135a188414d83df01f20eec15b919305e6013413791931b9e396e5ea8a2681f30f7c094914f0c4226b43bd829b04921d143a3804d0dea39848c982af23de0afc07c826f05e70d141b68c85161e39545ea8963144e288c5028ca707aa32c45bd822b1cb503e6094914f1cc226b43bd80691dd2188412487450e8e1bd410c803f05ae093488f8df901f209941e38ca720f620aa157c77b055e0bcc3aa85170f7139e61cd83011fe139864d6877b0c4a449c48c43df8252453c31089ad0ef60a6c12487470dea0b3c12f826b05721d5428b85ef0f720e5416082e10676431c6428b0f07be2f5472a8963144e288c50283d519622dec72dcb711cc1365629e8c268a4f149c3544d1f94d616e44ef4bdb862e1b324c4ce8f14dd248e4c8891b235d23e632d8ce28fab01942cec8ed0c3914fe41387e3059a0794779453185723b7a293c4a10b110f865ea89d287132eac4f3430f94a23a3c52a4129849204a45408a8b0d660f843a08a45153a0c3c1c4852714ea2edc3de88010c66250c7c582ab129a272c8248ce71abd149e82486330cb6306c52b43e1849204a4187838907c243740948249153a0e243a48a0306ce1bd45408a8b0d66112c400898f129a272c3de908304063bdc27384351526149c47c83c71245149e29f891887c3280c5408a8b0cba198480e88450c4230ac68c875714621f544104389849204a45408a8b0d662a7454f83890e8229141f08a750b6a184421d8f8b23f620221f0c12907121d04522830f0c662a74545865b2302295a1c4c2490e92122c0948a03153e0c3c5408a8b153a1ef437a8855071229d431986b3129a272c8248cf70c22339c3468ad711ce2ed42984389953e196c52b8a810d662a7437a9049150233dc5018a9d06ce263c4a689cb21062eac2b3802a870b358c5ed8852861f04a41248a8115161acc187838507c228c41cc8a9d06ba)))) (q (q (ReplayFast.packedGroup 6 0xa643a080291d8e0f1c1f883ef07e61e7c0088de2853300a40eb81610dea3b1c1f9879f0531075e337853f03ad149e2938a388d3b15445d54699805220e442082b70bd731c42a8cd011521058615b81610e8228a453c89fb04062f0229fc4a50f3e3b1c3d0912282c300a415b81d702c218cc481452794ee133e60d8a4a883b24445e042998f420ddc0098011002a402448490d312010586014841d0e92058415b84cf135a0bdc51484cf135a1e143cf8ec70f42189c31289ad0a4e06bc2fe84d500360a6440f821d057d149e880801517cd133e3cf8ec70f961e844108c990be63eac26784d483af19bc3cf8ec70f42126c36a4161883a0adc014853f0cbe05843a081d70bfe43fc87e879f0a4d075e2a1865f095e42242e591f703ad0586014841d0a7e154437a81610bab2a242ceca7f1486434c52a4161805214fc32f82b721fe17fc2fb8029056e107429f855121fe17fc32f879f1d8e1f3c3d081af21121ab400885d502c1154632f8b53093644c43cf87a10b7a1b5229fc2b707c514d62c98aa5225a19bc6ae858a8a4f3b1c3d084b187ee2eb224dc66f036606bc1d285fc883b0adc014883910820f8e6888a9087c3159c36643a5894a2b72199cc1b15110bce269849a856f1e4c014428f8022092213dc4ab14a909264a58955175504a61808a308183329c16287c4805f1d6c5de800f063e358c363856c805300a4060824902522a748a787450e8e21345498a8115161acc54c898f13961bd41ae844b005e1d5c4a7817b15923f7c0b28a31073643cc137c0d100e100be53a8a81131e25344e5848b049e00bc4f485b9125500be0268a99151629d454086b3131e25344e585d90b5609bc4108399236a12fc69384cd1fde28c487983011b062f040688fe100e205f40fe875b17ae2ef42af8ba110a600bc2108a5708a6171425a426f95322a2c4c7894d139617fc4d68e611b1e0a6c5188d83178201c40be81fd04cf1d6c5eb40c180522a4c014824915022a2c3598129153a263c4e5914f0e8a1bd40608757129e05940be8305123d03061ae80c113d2099c06b8a31073643ca060ca9915160d743418a81131e25344e588010dea176408880c114620c041cd8bc11b063f8487980d102fa01c43ad8ad700ca226c476861d21f2295c7608a1b178a370412fc193039500a6124802914f200a412481290e8e1d148a7825f109a2f54512817b1cc2208413d838a84bf29e412f8bd5144a05ec133c62100d2365415b8fef09623ba4199848884bf188402685cb17aa28940608779129e1dec4a381cf1f4a18cc32d865d0cc22dec147836d141d030631080691b2a3fbc2588fe51dd20ccc8c28edf07fa3b0424440298052030454741c58b5a0d6c6658afd1ac2363c038818d8fc23602060c029229e0634060417d8d6605f20c6d16902f7253c313817a82fb2bf403886c8818303040948029229e09243a2884d02fa097c8b4412194a603e62a68d2c818300a454380c1229e03e43bd812114a6253c0b287570d0627944e1894510021bd42ec86b30d9210f41ad80d7180e3dd43ea41218cb643548b440f9a29e18840148a8702521acc06082490e8a01a46ca82b714a61534199918521ae0b8448c82f28053048454186f5024203044ef8129150a09243a387450916453c01480f9031a29ac4a78363127225ec4db80d7001e07140bd8a26831b253c0b289df127225ec4db875710021764341836301ae16cc0c687dd0fbe3e8a0c6cac90d92081413741218dea092409487470e8a122c06080290eae0e9454686b3049e099c090861303190486359812100aa016c0308afd1fbe1f143e191c118ba33cc0fe82c50a0614bc20a88e511022344429887b045a119c18283df86a60f4c62843a58dea092409487470e8a122c8a780290eae093c4a7816504ce0f7c09482490e8a1d1c8a780c100521acc37a848b01f2253c1d2817b928e05ea1efc12904921d148a780c100521d5c4a7816509161bd434183df02432c7457e8fdf1caa1f0c62e820509be04821efc68310021bd42ec89bf1282260c4f18afd1fbe08142d9826f887a01c4032859d1b1d04862818e4a81f3093c2ff89ad0ef641cc0c681208053030412481290e8e093c3a286f5005241cc541848b04de2a3467991c1163a2784536836301f2035c0078e55104a209c5af86850c8a0b348bb8dbe877f278488b8a2884df2a344f08c5d19e616cc22988f9149e2c342a68f9b12fe26ec8e583250a7d063654680f9963a470462e89e106c6035c606800f1b6a2094469841c805301a4060914f049204a43a2848b0e8e093c01489df06c604840c68a4d0b4e0efc07c8a6b127225ec4db826f144e0c0470186b703890efe6ca8b410a9a09bc51383011a5a1b14611426f9fde3f941708fab06660dda0c6c24902521d1c12787450916453c060802913be048415b8333236e13340c641c586c60c041f18dff178e2d7c7968c23055236420c6ca6b109a36e44108fef144d04864ef8363127225ec4db85ff135a188414d8a6b1a3e035c606800f0ae236d46b1843d10d22ef402581c5024100a637a824902521d143a3824f229e0304034826f07be00a407cc4cd01f2309a014c029109a20841cc8fef07c2445c5118a1f0c7e0efa014c6b32222470401483991fde0f840c68cf31caa445c50f9093215a0ce458682ff0a7d) (q (ReplayFast.packedGroup 6 0x13343a78753021a32140bc82c31f56082440a883485870efc700420982aa056c03c8209011d05e67e08c2704d5043608689c50022352c485834310622082086cfab035a0992067c0af00521eac3d4802b0e8a1bd42ff89ad1026206c40f829b0a6a314441a83c7215204340bc8a251242258c5138a2b133e288c69b8fc1140a16ac0c7904b045208ac37080cf0a4a142c34641918812102c161819110bd043641a83f7214e00440868fc08da313948e143bf87923862135ca25144e363450f424b8d6603e20bcc30117820e6c1aa81f507020b8c7cb410da0122f04843890111ae00c44638910815f02bc548824b005609ac3a580af005228a424b90ff0bfe17cc2fb8517028630bc3da89c50da20d0c1df8fb1021a05e42e586a90a3e1b4e5468ea513f51b4664286d8877f16f42528ec1225a041c1bd84711c0e0102135c0af152200a4015824b015e09ac39d86d10dae0efc51483c1159a284c1e486d2959b125c5668517185e1ed48ae82db05aa17dc15f9058959b17cc4d0c5ff21fd0efe51483a50f6a0b6c16a83c1074e0afc82c85f30f8244b42e083be8da70c0487f8d9d16ed1a6628d85170852024a24bc097012a1ed217ec5c1021502be125868304d61b4c01580290dea02bc3a587a90da21b5c3d58cb705fa2a5c4a489c7145e28045d6818f07b60d84180829b05de3a941cd8d810f8a10442718f2d15b1112e44d81ca85fb1eac22583db05fa0f0415f8753221d112e00a8fc106ee004400990090d32379446b8031003a231c1b08f11003e0c74701875f01a203648bc42638762353a057c26b04961b4c01486f5049e1cec36887a90f56098c4a4898b138e2a245178a43175a16bc1ed84970536121c52a897508ba2c9c5eb8e4f0dd21aec35c87530432459404780af10a621446e98bbc84c700a43d5826b0da21ea439d802b04961b4c22583db092e121c4ba89a10ea631a42fb815b04c526862fe908b22bd125e24d8b53092e1f042fe85f3035a1a845ac44978b2242fc762444b802a27146a58fc106ee1a6436a801100264154180831d2012235c018801d118e380c06880d91e221aec35c87610ebe2b321edd0591f7217ca125c24b07c50e9628d8fc88667031457085fd09de17da125c26b0da600ac01486f50f521eac199873b0dae32dc5528b07049629544a4898b138e2a245178a73175a28040c78cd70a9a0d846428a191c0a088c4d083db065e03bc24b424b954a1eac3d491730896335c12583a50bfe17cc2fb875302b62d821d2cd1b190a45848f88809100a395460482ad0ebe2cfc5c3896313da28147148e031e3e0e9266bc3f7200d32de81d84a51a9606b40828109007a17f4125875303e52c1e7cf84ad160d112e00a844a874b3aec439433380521eac3d4826b00561bd43a5824f084a0e9465b8a5506662a245d68a431432335c1fb8d1e996f09ac36980290f521eac01583a5090e25d465b844a9813371c51343a598121b5425685f30bee06b41d24d1f81c2099265bc84f1756337c41a4c0980521b5458384831db6468a583c4d31f3e2c1c80844978d721aec5e7899d1bd615e2199ca431512295422e8a9714e614b42da89c7131625247b480f101d603bc62a8497066610b4023863d1572219c37386bb10a52c7623a912c8897004c008895523d509ae01580290e8a09ac2258a8914fe1acc6288c0909622c72225c02900561d14135890318a232dc68f844a9b1b15345b64cb7906a0b8481b83f7196d31463a68834896320d417084b096c307cc04749038f52145c8578be70be51d36170849b094a2bdc7e48d4a84d709ac5448a7f0d6600a4628802b0e8a1d3452a854d15121acc6968a2e91ef0c1c7df474d95121bd42de8b61225909ae015844b04d61d32225ca8514ee09f4513426b80523144481802b0e8a1d1c41887ab0d06208c2ec8d8d1a3e09ac49a89b314f628945258bab0752153405686190b3217fc0328f9f11ee32dc0c7826501c22ffc144c09b0cad09ae3d586f50d66329c22586e10432114c4ba8cb706760994081826b007a07cc3a9828920b246226c6c6f5212216f481d84a5225a32dc084845316d6363268fcd1f1b1b24d44d98a7b144a2c545074d1f8d66347a09fc1a9036604fa68fcd0104fa3042680cac11455337e2ff8fa8996f3f0460d8f10996737144024c518056213a613c5f7035a129260dc01100263b444804c11a12e3d2c50a4be78bfe2012131c08f0782082610481f304c647ba5ebc5fd2116056c4a54bbf978e3852481c02b120625a258eca2f14aa3e4c50c4af38bfe43d2481c7a9005114fe6038a54805700ac29f473787e642ac047402b80521cdc01587350cde18cc3c989028e6f00a439b8ec6928f06940bc91008e6f00a439b802a923f068447847378e6e0f1c1ae879311da418247cc1a907f123b61fb83f50f95234627785fc8f971e7c88347858026409234cc3a71f811a462f68ea68a7f14fc014402b805200ac29fc793151d0ade5388e3715350a668398a4f14523e4c50941d78b3229520b0c3ef1ffe3f4a015c0290d32075c15b87bd0dea0584319865f0a6a0a642458741005501be0098015120100ae1ae82c720e629e4541897f127a29b44fd8a4f0bd6080c673854d1002386c6f4806f161a348c182843500563f542b38690853300a40b0863303ae0adc481416182c2) (ReplayFast.packedGroup 6 0x30245788b07009a3ae425c85390fb2122413c801b0429351e4f48c55860226125ecc98513d1092e12580af0ffe17fc62a8cf715e20dcc5888bd8849717fc5d185ff0496171c62a8c11982233de5d58a2e98232eac67b8a9e849717fc1258c1118ab47c45394c11960e32f4604cbab14aa3b4c4f34b079c6e295483e89611485092e2c985ff160e170c2e3824a960f17fc5788a1f14622c1c2e78c0713a52c461e78bab16212e8e5d58a8884972bc41258a248e131c244fb49f19b5a277208ac0d713c102be05787e502291fee0838e228c5b474484c44b194062e8c4f4449b944a2a045348db913b9092e57889ed143a274c21d8ba30fc215a208ac0af0fce04543fd80af049629dc2588cd913e21d0c51d849b08762934316883f05c20ddc0d484f30b9a3ac44ef49f1822a2a241258a8514ee1d6437a8bf713f11fee08a859d9cb62a2a267c27d150912c608a84a5944e2a248b78b3e861f1ea425841bf9a96004484d4115815e1f9c12580af061e0454252849b0e8644246598df104fa06fa24dc49b015d129608a8c85049602bc2528743099e280450c83490446377a267c0af0e8632cc0578c85099e1d6435987431c0630ac4f844cf8d66304451544a58dea16741258115190a0c3c05784a5144a283c1d38a79068e133c66c883f02f21eac1fc81a909e617345d389dc894b092c37a87fa822b0c3c057824b0dea129408a8cd9107e0f1c5678743181229fc50084b118561ea48574c09980229ec5128e0f13ed3006600827d219227b2600ca2b1a3227f2567c59d07ee0fd43fd8a790f5240dc85387fd802224023fdc7fb04fa287c7458a1c8ff729448698a3e894b02bc3fd84a50b86041c084858908ea11c46ae8d4b20ba1ff41fa8e068ff702bc62a8ad90ff620d43d587a907ee1b5208acacf0e8604546008a2e822b2aec3a181bf0eb209f48c68114837f28ac0df89fc959f1bd456784cf899e2aee8338baa899f2aec3ac827d174a2872187c0af1a8e1d0c12586f5099e2b841878c091b2a16747348bd69b2b3cd48c18546861f16745498a79061e3a3c51f90751d11133e0578d470e86092c37a84cf0fea2b626a3c24b1379347e2fb85f30f8243ba5b0cb61184e31be2368a8096c32f5c84b8b6114f5133e2678acf20c646946379066937b346c6dd8bd717aa26f45404d1ba3262a6267bc9e7226a36b266bc53f13cd32de27d878e899f133c567cacf14fd133e2678a9918662a02659d1ab144931560578ad90ff6033a286c013218513ae28684eb0a8d126e56c87fb106a033c24d87a905c21b52628c43b1489309e7478c6f14893026266861f0be52f5e3998a3096ef0b841fd4acf94e629542ca8a4308763152037c01100dd2aee8d28cb28e67429451544cf9a8e1ccc51c9069099d1cce411830f1d1e28fc83889608497092c05787330e7e21568d68a26849702bc3998abb0f26092c54086b314621cf442a8ae11b5634b242ac0af0e662aec3c9824b15021cf4522843b153e28c439f8a0314ea184418083a71746307c64b89e90692295c6e88a1a8497092c057873314fe1acc39e8a2f10aa2b844bec0f914a9215612580af145e2aec3c9873f15e1092e057873308da02bc39e8acf15c21cfc1258921133e287c4f6909312c628742cb843b10aa15a46e586192235092e39f83a7049625f44f84b618d6634b20f6c1ed007d2b3e5678b60960f287c50e8b0714452b6656c858a959f02bc55d87930e7e1cf437a8af11242267c4f689631446463450e88550d6633dc2d48ace96c302bc3998abb0f261cfc8cf4b078c7e2582570c5bf16b22b662c487c104112aee05787330e7e1cf437a8a79147a254e21d908492170fdc85390372175033e4858834815f02bc0678a8e92170e9461742098be63f142fe40cf819e1fa410443c18c224472104c0cf015e00ac01487a90f56435c4858f9f0bee17cc0ad8155099a1d3c3a9895300f208341e082092351242e0578c691535033e05780cf151d1d367cf915f0bed033e05780290f561ea486b80cf0e9a2a1c0158a950e8e294c516839b060229f43d587a921ae063c35989c3128a1bd44858f9f0bee3eac0ad81ad12a607641328a17218e0f244a38e65133a1b82485ca53145a0e6c1808a7d1386261c2ff8621154a2aec50b90c70792251c4854abb8f561ea486b83f715751d360158745015e28b4014874d094a03fc7fc810913ca29c450b8acd879236b2137c0d904dd251e077832c92230a7c1bf490b97da029c06c807117e10a66441829e819f02bc53e802b152a2a6c3ac8f11145902be0158029015e033c20e87e90531217e0fa8831978228a23a5ca2318d6274a161c2c314511b6628b84d48daf293c57589e0883b188441d85f30a2e30bc41a42998056033c24b87450dae10742fb85f30a2e0a6236bc02b019e125c3a38745005210742fb85f30a2e30bc3da915b0be617dc252810101c23ec403a84d508e212bc896441d80561d1406780af005217fc36b8aa520d628a40138a79137625fc20e8a4e8daf204c628453594de31ac4f14299853212947d880c500ea3f3423884d4895f164c7f642c38792284a0bcc09721b1033e057802b019e1fa43a3410d97823f02067c0af0fd202bc01580290e8a033c41d8621095e1ea43d589470bed033e01487ab0f5200ac3a280af019e17dc7cf85f30286))) (q (ReplayFast.packedGroup 6 0x1f9425286b30fca37e435987e723e9394e008801500261f9c4804985920a26145d64e4f949a03e45134e4b8f5628a2702c55f063924260088015002624226a4c9050f562782255c4ab1a921f945174d49982212ac3198e050fca3522702c4ab0b492e8e6c7817c895720042558ba29bf31f9c51244ab900234b42a684aa8dbf2f4c36f857e982308545438e05100230446fc4e3f8b9607343554e05842a37e454d8215150e2a3c5168987138625147028a95015a1aec35c86b307520e6c1808e1b975618646ff4e05842a28b43c990e699cb172c2a18ce49bff2ef44398853114a034418e832106b2081a6fec3cd1c0137e610a8121824228b26f8c0d90c2615aa6f2cd2315fa2b5c6b48de381b215aa57ec75d040a2bf21d5c3a9075516de2db8f788ff7005c3fd4dd38ce2433a08ec5bb02390ace0db82b29b9f153c7fe40bf860a02fa6e2c32d01e203bc828402d8dfa00b2017c75d005d24ae1ad892a9b83057c7c6441f8072107a6dfc5971c9d030637b80c0921b11f44864db9812a456a6cec1af22a1365600a8f3c856702541594c0395de300a6c6c6f91efd09562ca8254844f1aec1134c1b802a306a110c6fd044110e6386843898d716b46354d898cde3f1a05fc553017d361618091389a8f42a47cf4d1b8a86394a688c3611bf92b7e1228ade99c30df487843dd8cb60f7266fc665208d019e15e806699672b5c5de8ab5044e214a151c2a305562f3434587c898df0f346c24b2397820d746c383010dfe0e6c18e80d901a225ac4d3892917ae38fc37f8fe102fa07f43ad8d91177a2c8c4294c6381b2184c7934c558142028c2084c118d663fa2604c641180307043474227844e1b8a5ebcbbb0dc5130e21085790c7a130a5d3c7e914f12e8e8aa8a2e971f1be46918fe11abe05f25b0cdc7153508563f2821495bb2b745154b418b163c4c2c84b1188a6318a583c0eb1b492b868bd8a109587170c2c58ac30b112b761e7909895b336b44f444b189622a0210ac7e704292b3e41a879f0f4218b24c0ca9f12db351c51848f98b9e3d423ebc5cd099d167629787c6899f0dcc3ff44a387360c04731435f8792274213fc8470a8626043ff4215842a09fc6dd42d3908e17243ff8b8f162109fe2d28215842a09fc1ee835f19e216fc2c584a305a62e8a1eec5bf0b160f7467844a3944e2f5c1eec83f1ab90b4e13f821515c20d7c267827f042a33c423884750b7e162c1af80af0b3a20fc1ee8dd115ba041c084905d1e7a44ec11f82d305b226f413b9165094641643548d890bed0f7613e83dd1531167613f82150b7e162c1af80af0ffe2bbc56e89bd197a44521a8c9df0fae28ec21d8b4084ff0d7c10a859d14ee29ec525827f0b9228e43808351159e283a1a8c5cd13ba28941838cf906a2302213fc21504fe20fc637427f944a0e8453b80af0ffe23e4192836f04fd23e61a28a25141e32cc1838cf906e62e9a2cec35f042a02bc2ce8a2717ae287c66c883f05c23a2c50e85c912da23e45138bd7107e1ffc35585ff1be2301c1b989d28b3b0d7c2678ad906be16746a88acf86be2d8410a8acf19b12b661af84cf042a17241af859d12da20fc56c4add86de26f256ccf110eb2346a4b6c35f042a02bc3ff836f137a33641e38c008b3b0d7c2ce827d14a10d7e1af8215108e02bc4b685bf0b162b842a18981971e1abc3538185034e07424b6c21506be02bc4b6836f06e22b6451289ed13a6003450e85c9160e2c4213fc98104fe27da56cc35f12da08541b8834515ba3364476c79311d925b610a835f068a25b45129093140a2b641b98c851e6627b256cca1f144e211c05789d3193e28742e4854316221abc66c879f03521e847e0496d86be0d144b68a11149a0f241838aeb13be0dcc42a496d86be2b6450783c9060e30441b9896d13ed30461a28ba7149530262e68ba795d6277256cc59d14120f2456c882714ad2e3e4238543171e1a9c09a8e8c9623211c2a186af0d4e061482c81d1012e025475687db0ee21eea56cc793149d16766428d8c86bf0854057859d144a211c3ff85c9143a10ec2df8a1f0b9a274c2c98b40801b0d7c006459d842a2b6405788470ffe17342df85c9160e2e8c588859c97472f545404b1195ba0d6c4ea8e8b13ad2b761808adc960f33643c9879f07ea0fdc24d4ad9842a02bc56c4539879214e256cc8470ffe17346428ad915ba0d1c5ea8a1a95bb0e9c5d38bd513d12b6666c87a107f2337c59f4539860e0d4457542158a72169410a497d944e31544ef45398a7238dc53487d9958229ba316c5c30daa06bc0d98add0bf914e610a87931a22169224dc011002a36c436c807509de3bc210ac2150fb211344c4849b145e2a7c89a85391379126e4de836f06e63214316849b1d1e2f623ecc44d015e08544c4884b0ffe1f645178a7f153e44d43598dad12fa171c4f347d9815e08544c4884b0ffe1f642e185c70936309c8d28c108fb308543ec898994e629a4535898914e91f663ec8a99124e2a023ecc6110fb23a3c8b047d997c6292a29ccdad06e6279a10ac21514462f5453a4215842a38dc5178a9f226a480a226d16f1745092e1e38b46842b17fc12582150899092e2ff8ba2842b092c2ff82150fe21fcc56c858b041213bc3188189030a33dc578830119c22c445ec8a9e842b092c25685ff015e1fc43f98d0f19ee) (q (ReplayFast.packedGroup 6 0x17f41f680cb02be432a278c36f0aea13c43dc45498f2a341c36a44f186de15d42c244b98b12162c3e081ec89632e1450644a7897612e42788548823712c4253811b0ff646ca258c4a70236085431984b112fa20945188da915b229d256eca2313b626f61cd8e6292fb32f43f2884a89631f943f384b10ff7046c59c821489632a2c54c8a9f184e2a02253c11b04961f944258add09624284253897d0fce26f2253c5c302020dc43fd858d094e1ffa258c24b17b2171c56e811b042a18cc2584bd995ba014c08d82150c66092c3fd84b18fce12c256ec7e50496046c10a86710cda0dbc3f38d9504720b8419d47fb82020dc43fd909a8b6f022417d44b18b6e28c418084b08b6f2b745788a23143a16dc4e949898bfa39242fb433385fe2f62167c58b18320ccc167411b82361f943f38989215e3be454849a986de32ba2c2c66d0ce216140448b2a925724e44bd89b714d6277c2d6c5ad12551ee63368671226515d61f58cc08a63083c36d4269941a31ac4e8424d8b12162c21381ed8efa17f209dc3eb07da365208dc13b0fce046c4008989049607b42e1824d04d246bc29889a9049a162c60c82cf01fe352c74391211dbe0ae410b4531849614c45c08d051aed07b609d87e7023620044c4824b0aea374c0f691af0ff21ee44d4c66d0ce2004c7b389a88f73092c74391210f72085c2568d1e9d0f2e046bbc74f0be51ee68928ee10676134417087b883db092c3f3811b0aea374c09d88012342057c59e87f909063a1c83c8b390496057c59e8d1f0b2240fc0f645758fce046c4008989049609a46bb85749a0b19b433891c50576085a27ac5890f8217ca134c7e70236374c125413b8236200442587e7049604ec2e18cbd195e0dbc6e9824d15960a4c167866d0ce2004c119916503e626a43c784f509f209a24d4c2e123bd0b3e2c58c191a0e042a126d1a102be2cf4126867105c20042126c15f167a162c5768d0703db33ac76f8d4a8277046c3f388011312092c09d80511ba6093416787f90fea3d9c00b91211dc207b426887b912470b5413b42cf802e092c4d48b81059e347c336867109063412167c29306de248c11a895d22ca19b47d2424da35e15d48d0815f167a1fe43fa8e87049a0b3c7ed8f829d0f041c1f583ed01120cfa6e9c80109a63ab45c08f9f0bf6406c0ab829105c237461c783c5857a0f122bad1af2342057c59e84830b12163433882e11a9504ee08d88010fce262412585c706e604ec2ba8d779ece26a677084d10f821ee417091df0b1104ee2698ead17023e7c2fd8e0b203632ec0c1813b0b0e25d427c84508aeb3b448d7411b8fce092c08d87e5131229fc5448949153e271c4c58a971d0e280437b8c2b0eae07144f385ad0aea290c298c24b1d5a26a48908ee1042e134429887b89353170c8d78ac31ba60fac8d041c59ba204041b88d4d0cda2574711411b8fce092c3f689a90fca26244258a7f1512252454f89c713162a5c4f386f706b616b40e48575148632bc1b78d77104a046c322864307aa393c55a81c519da3e247464edb90323fbc2668f7a9daf032c19f4ed3807a00fc19f49a986e61f944258a7f1512252454f89c713162a5c65786f7148626242d485758a5a26a43ad875d0ae93b4607d815f0b1a2cf42414ec789a217ea762c79500213aee3d5801321661cda756c4d31dd245b488f8d0e8f1701d4039878a98ef02246a58c771c313aae1d68e149d1b0ebc56b4e899d4e0a5a727c3d105ce103a715c52d15421f1a3c0c4630f0132de4338bbd009207fc12e410f821e04f2621c3d1133930460ab8396905719d4342c3f31069092e3f3824a8aeb1f1c17386850c8a190c55a857515411a16349882b080a1f1a0e2c6f70f861a140e24abb85fe0f541a38dc484971f9412547fd87e61cde0ae91cd0e6d1f661f890b307e600543fe4737812a19d439b825589a60a52125c24b0fda1f6452a8a73151225244c589c70b4a3fa454b8a9f20fa35fc2ca854d0dee15e4232825518860ce443d8e2b17791f6655d824b1c6e1f625c0c4ad196d273666e8ea7139a031a4c2c26f0635092e3f2824b0f2a17aa125c9850fca1fb4090824b0cfe33f466e81b1036a06dc67583971d4e17ec1e28075030e031c608424b8fca26143f681211a0e2e04727824b0f2e17aa125c0891a9607e4804824b0685393e683876897031fb409087e51a0e393c5c08797149e15348ea8e5ba0e61f8a5c0c1f920122e0470c4e4f930a1da6727901c8307074c0c187689c9f1e5c5494d07812a05742fb85fd09de33ac2568631072a06246e08c119822135400d82969823134c149808e930b1f943f681210f421e7c60886330cea00441bb80150026402401d801f130a341c4b089090e7a173c5b14c11907a1e8441a879321660fcc85e43c1a2b22862126c27904ea0b441264121894a3044090865f145a18cc6818a9c8243129454381210d6629f453887e907822a6a090c4a5024122161b69034894b30442528e4f0cbe18cc72d88851515396e319865f0d6637543f38f169c9f396c7274e798e7e133a72dcc11094a197c32e86610c66396c50f8fc114621f9473c8961143939e65178e790fce1cca73cca2f1eb62e32734c961147939862e48eaa9cb73044252865f0c6603e46818a569bf3398c4f44b8d908e1cf42a18b8c8957398c4ee44a58956) (ReplayFast.packedGroup 6 0x4ec42382330b921cf42a187ff1ff63c6a119c0dd01f61974330812302762f643cb83eb0fce28f4119834506e24312119c33d01c215d2091c2bd04a503ee07d91e301ba1f9c09d824b108e08d4091853b04660b4e63482918a2e17ca119c7e70fca1fb411982910b9a0ca2148cfe914862ba452a424b8e7a0b4a091c7e50fce03ec06e824b220e0fac8558aad0276211c24385ed0522365c09187f90d5e1aac1a185410bde08fc2288429007d17b611a80fb01ba092c88383eb06e2381c71180e10fce28f42bac70912a6292c53b854d0b2e305a11ac0dd049604ec42387e70e7e0af41e282d304a614ec244815f1b2e048c3568b2b0c3e08d422886988913145c2fe4291955a048c19e42539a962b3a07dc13b0fce1f9406e8795090a0a44870828b0ee23d3c56887970786122468d8253078a03ec6018b3318e60e8a1e2c8470e7e1f5a129c79504a60e8c1e382f3904e33b2148c7e701ba1e5c12580151a960224244844f159e0cfc68d8371168104ee06e813b0c660a4484042bd86de15d2148c7e70cc21f9432e8d95057a0a44479838f072e055c2f685f1078a0bca2c2ca9907b72a045608a9e82771ec43f387e501ba04ec2a482e107b515262428aad2156055c7f28737078a0a1c89091ae890b01dc30f8fa485bb013415dc373213504ee06e87e50fce121415d813b230617fc82c8c35224d0aee06e87e504960aec3f38aad02ae32ec16e85492306134430f90591fca0f147a745499b2a0a441c789c5184d121606e87e504960aec2e487e7090a04ec29b91830bfe41648938af70eae30dc3a184bb009a335a242c7e501ba092c15d87e7155a32ec16e8c370eae44941a1862d06750b762e4874306de45743ff833d23061a8c47c812285770aec319882512290af61f58291138a2d2c1a1833b06e233ea15dc7e50fce152415d90af157d0aee06e87e50fce24bc15d8485090e1a747cf42bb9aee1b542c283db1a0a1144148878f05760af44ba82dd1f061ee236ad0ab19821b543fd8cab0d3a27146084d779aee16141ed8d0508a20a443c782bb057a25d47c1916a9aef42ac66086d50ff60a4c82c869d138a4592497c0dd0fca1f9c12587fb0c464164145869d027624bc85582870e6e444a34ed0590516188c34e84d1125e0f143aa426d8e7a32f413682530fb60b6c3c68dd09a3f32f43cb82528b0b187c26691bf11e50bce7bd82f323710f6e1fe866102ba3cdc2c283da9a0b0b8489383fd20b219847d24ced94ae286c4dc89e8986f2a2461b8a7e998319841d14c27a156026439b8091182342d45c9c97118220a1a384cb9314721c2453b4c1f82460e5a601ca811436280c1d8834705fe307a5ecc6330cba1984804890912c20dda5a0c9051fe601bc006890896673fcc037914d06ed09ce04a809905b627141cb838f04e6055c14344c995da0a3414184c90121094e804901d1c32094c4824ad985162d0c3aa49159516295c6d5891517662912567c36f1656032c19e4aa3949e39a454149c98a9a282234ec3c7104e1a72497d059055e32ac36a47fb95da17cc8c18fa50daa004c3a78edf057244823dcc959170a24ba39bc4d31f3e41640338f4e8dab46bc7cf861f08a225d434c84868d3b2a2c52b8a451d162a02316c37102451756551840a8b0b449c1458067072915265448a7f1aa217521e0ca1b078228421d1c25502ba42ac8e6808e84ab025404b8254849705741f68ea720b20e8a06ec24b01ba19bc10a87e50a92158441e8acf226220d22a4c66f0fca300c2c287f1106a0fc41f78af70a9218b22c2c09707e61cdc24b4561812e341a2a4c5170ff50d0604490188667080c0b742f9927a25fc4dd887c85af24d44bb89b310f90926020803d0b21046e1a58c2281bb092c06e82150c661f9416b8671023644f417c8abf17561d5c2ff91d905e63fac12442f999fe2a7a16bc7e501ba0b5c8508e37231d0716080837103890b5e12580dd042a19c4336836f05ae08e419d82e105af0fec1a042cf85ea08e413b41c59dae353206ec7e50236037412585c30bd61e5c3dc8b32830715841ca40dd81ba046c12587e50fce071456c85490c6619b4338876901f638dc0c141c581ba046c12581c5059e1f9c3f2869d04650b3e3f2824b0a9219b433887970f72406c00980110ff23b4a126c7db05aa0be2119c9e714fe28040068a4283072dec50640fb94fe290c21d907e81bb046c12586d501f6060c3f284f1153e286c11983330cda19c406e418381f6092c08d86d50fca13c42c28b41153d03ee125811b0daa093427882330c66472206ec5c306e601340df82f50306272465a814105ae03ec82980dc84671f942e182cf183216242c583731a0e11c407d8d4b15960bd411989c8849b092c08d86d50b861f94278858509622ccc3388e3723b20932599c7971832162c6838d4a8b0b1f942e18373009a16143cb8c191a0e06fa2c2c04d0cda19c43cb81be89e3170c1b784f10b0a15d460c82d98212352a126c9e714320f5467683991666162c126905d020a468476282d91f052d061998a1a8ff743bc2fe46d58daa1f9c08d87e50ff62b668398a91142625f617f83b1068e1f8c70288088ff71f9412585490cda19c43fd8e370f2e07e23fdc797175915263cb85488dab092c08d836f0aea1f9427885490bd51616278836f165616445a0833d046a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1984417801107822eb211dc0c302821c8482f4141828204ec08780c30476091c33f901f06ea4684814424784760504061810f02ba06dc120803f09a6382c6758390848306d40db89cc8477050409d810f018609fc11d809519fa0b6c1ba8b4b205108ee09d87b6846b3a241cb4141818604ec08782350f4e1f9c0a042358cc220bc109c011007d0506061813b021e19841ba87b705b6476c548413b8a3a043e061810f0f361f94061810f0f4a145c12985f2821f030c08787910276006c3ce801302ba262209dc0c3021e1c9c09d8791046600fc109879d002a0a540ae8427155a1bcc1e383ed048e0f14179410f821e006c09d87e5046a030c3f390af1312057412081410e5e1cb410b80770a8e2bcc79a4141803626240ae8013051a1f941ba838f0036074c26a85f30bfa188c0ae8140821f04ec11a80c30466043c109d02919e1043e109827101861cb43978053046a04ec3f787f50fee13cc11d82731976043c6cb427383061eda11dc29104762ab2138c0c30e5a04ec3f281d30a8e0e6411a8f350bfe0b7211dc33b211e05740444213846a04ec3f280c304fe08cc81480410652109c23985ff20b20a5404a837504261f9c09d87e520b20a0c31185ff071e0e64143823b05720d0c19d83711f6508ee16a827304e20dcc028421385060b4411d87e70f0e084c15f839905bb202454842b9972a42bc54883dd23a21f14619905a846b04ec061838d05721cb43f282dd0fde1fd427981a904690b761d1823485730e34149813b0fca030c87082dd078e0dd40ae839507320ae40f9823707b90e36061838d0e5a1c8439786f502761f942428547072612043d3801089031e9c228cbad002a0f067f98c1b17ee00721c9d0e100e61f9404a82551982023c6e081a901be1fbc2e686ae871b04ec3f280c321c201cc1c9809504aa33040478dc10366037c1c685c716b10e36061813b0fca4384039838d012a0954660808f1b820f1c0d981a9055e037c1cc83c10de6120465a83dd904e2a646a28a02878308644138d0914350e361c6839386ea0b721c6c3ed198108ce0af838d15d9074e03a8ce88277030c0e9879b03a61f9409d80c30e4e0e4a0e9c7e50466074c3d280c2871b234462242338fca030c1e087210e5e08cc1c6801b0186341c120821700ee12b45f4438d84661f940618d07046908ce1e08233052204ea119c0c30e421f9409d83dd02ba057c1c682331f3e2e0456843dd81861c843f2813b0bfa17dc27784d30c620b840c48dc1011e08ca1e0c7e50276030c1c9c56106eb2bdc80f43658312060c6e0429185c21eda09dc13b01861e6c06182910f3a3f0c00942918fca42ac061872705ba00fc1948291084e1e7414a403f807e010437943298be617dc0ae901f084e0102148c7e5095a030c39386f30f3a271414b815d19d60e4a10ac21514d9094e3f387d083a71f9c82f413b81861f9c09d81d30fca42ac6878253012e11fc3d285890b220a442e3810b0fea2faa129c0c302761f9485587e71a1e074c129829119d635543db4291895a474c814842909de18c4819891684a742ac1d187a703e30054009824883a717cc28b8aed0bee1f940ab815d03a61edc264838f050e090481485890fea09fa0e9c5f702ae05742f98aed1f3e13341248fe502830a1c120413b84a61f9c061813b08ee144414887e52156050400d8af917323f3a0a0cd0f08dd04ee1298099012e1f9c06187e5155a055c65d81d305221e942568ceb071e0a5c0f880dd0e5e1fd43fb805302820cec09d42918522094a15ec2ff141d09b65228a0313d20034540425381861f94855826d0e5a094c67582dd071e1edc13f828d1b85094e061826d0e5a2ab40ab87e52156094c3db827f099211cc020838f050e3a8a136c7e504da33ac15e838f05b61eda136c7e51a0e2ab40ab81d321561f9c06182530be61edc264838f050e09048e9842704fe09b43fa87f700a6423c624813a85bb42ac1d187a7002a004c020901e857b42ac3f380c307461e9c00a823284ff1bcc16f87b684db1cbc6624253a1561f9c06183a31f3e08ca11ac7a7002508ce3d3801303f22eb40378927003908565468a3d18a629e209dc3652189037628d86f281870374061865f19b208541f883f304a603ee06185a50fce1f9406e865f042a336441f83dd0466172407d85370f521a9c2ff83b1046903ee1f983f11a96004407d82dd027508ce06185a50fce1f9406e865f042a33641ee89030465094e3cf8793049742cc85e4235a15e203a119c3f307e2242403783771d16402209dc3f307e20f1c63b90091372241207dc3f307e20f1c63b8377188e3fca061c0dd0fda030c252865b0429030e06e80fb0cb616fc2c587e7018604ec39e827e827703ec06e85bf0cb6030c60c858b046604ec3f387e511e60f0432d854920e625f4548423382ba06cc556413b8fca2b0c278810912ba47144b88b93071d030e06e80fb0cb633c43e085fd02ba16fc27a85ff0b161f94061904518e1030e06e80fb0cb633c43e085fd02ba2bdc3f2865b19e21f042df84f520b2030c2ff87e7071e15241cc90af10162a4207dc7e70fca037409d884701f619743308233046a172439e85430ffe3c6c479824b06ea04d4730869120b1092e4798d1f04d908d611980dd01f6198432e863302762f643b48797239108ce06e80fb0cba) (q (ReplayFast.packedGroup 6 0x1fa410a4547927608f48158afa842b08542a380ed0f5a441c5148a791a32128c4fd89e1047a40aa2e8c039006a17444b5470981e6026a36bc87b10a603bc04d42158fd21e645468215151d0b0e31e8e10842b151c3cc87ad01da0854514839b23ba1cc41ae8c85058628a450986d717820d545a6804d03ea0b8c7c246ed807200d41cecf6912d50b5667c8a0e842b284c883818f042a0f245144215954a0b54536835d1a7640e45278a29042a29e451e854d06aa116469182e70739151e2a383f301da1eb488346d5902617ca351d0b3204913c634c8a9509e229ea34cc9cf1cea27fa2a3c02b0f5a08cc0768fc30f5a1e1216ec2d5152a29ec3888a3e85ab0b7416a8a4081db151c3d580ed151d174e2d58a228a6f0c1c08540ed8f5603b2085c3a1200903b608580ed07c508fe04c8295047e0242076c7a10f5603b2138c3c31a4e14dc2e984b281db2a3404c802b021603b435186990f5e2a0c37f87e9150641cc37084531636038413846a3821603b401587af012a02645368a2921a2284c18383c9065a038458d858b0d46120c2e28dad13c11a8e00c828c8d3b288c1e48a0c8d33164c212912d0b1611c414a4575852a2c6c22984790fd2085216ec70b05b903b60768a4e82171e842ba83f10f5603b404a8099021627141a180e114da16ac527827182023fb2085c6990f421a743f4809900561eac11987af012a41cc55586e108a62c6c2c48fcd0216284c3a2812d025e2bd413889fa8d3b03b43d58a4e8d331ebc3d58a8281db1e84076467383320a72076c7ab005603b43d78099185e401a337ca830c831be453c42a9968a3c7c5de82ad05521b2a318ca6b0dfe29ba2bac02b07e2401a193c57f064e1b9a261c6411e7d03b63d080ec84d72d142a68573144a28143598d2304d62c7c18489b1133a10d4261439d968a0e7455a45618a9a39345a28a6b135e288c53485610d6615e47b48b0d123d0a8e1ae8c850a9a26dc5358a2714220f246478f5f1b06251c15185750af103b63d58a8f0fd21eac2a685730f5e2a941608aab20e62d1472680ed15062c342a689bb14da2a3453c86411bca2ad2076c57301d917c63c088f68a6f349c813439d9e4214da151c63d0c8215341a98b451c9a3c8481c8875156a21ec44b814f05460c1c5a6829d0be22ef214ec39d08120a741bf45f180c6183c6de81db178114de81c8aa115ae0e7420442a3945628943858d231a4a2b5c151875d0d950b1e1ce8ad6851b109c6d8402b8ce619d4163828d0022004c0158c0f018500ae33a8673058e004c146801103f219bc8048633190217c429b8bad12aa00ac63b8dc71f8100ae1bb85950026004402088d7118e00c42a6803b0ad63c945ff89611c2215643468c0908562fcc252890908ca147c25b86f5005600743188d29087e089c6a94537858e19cc33a85f106ee3204009828d0022235c463803103f219bc80486330d320c9463b8fc1060216546bf835d073631bc796831d17fe3844068846510de03cc1e588891e0e14da34cc8010ce619d433790090b2a004c146801111ae231c018854d0c66386434c834d05fe37c45ff80ef0fd22e3c03746998ce619d433790090b2a004c146801111ae231c3198bff1c221fa4318806e8d231fa4037463181de119423180f115721bfc65345f1858e17c2316c7a3220d17c614686750ce600440098c0e858f1eac16345ef806a21ba2f6ca190b6f3bbc5d5457580720e6c7838e0f18da2f446c84561807229ac506846508c623da2a8cc53148115264f68def1db90b1e3d082c687270e4c51d871114ed0b1e16385478f5e030a163ca8f058e2a3229bcd6915ae3c8c34642c78f5e0b1c37f8a82858f18cc3378aa50f5e0b1c1608a6d149e318c3f48a6d12fe24f42a88a910d1a30243df8e14858f2a9455580ed85822a34163893d12fe29b45278a791506318c2a68e1117fe2bf42328d2308c62ef417c80ed1d26214a1eec3dd14761c5c5424273868609ca08fc11f132512b625685fc847f0fd411f8342859f0db402682ce89e31c4c4fe44c994fe37a450044ad8a26109c4c443298652289a252c4e509be1a32243c747009e12da242c7fd21ad12060ad85fc88a33e7c2fb8483035a2c6a1eec6ff0e0a28fa1e0ca771472292c3828b2687271be43828a38871b0fc441a437586ba3dda194c3a715110bce5398dad145d0b7638b8a3885ab1c3453e42bf952e2fdc50042b988e612ca14ac20909aa262403a8fb085230c04514428d8ce619d400a42838022005401d427f83ba02cc0c84273877e3f02138c5b7138a248a129c23d06de2b6c652424b8a2e109c80f423b80d208ec123c67507e63f0a120c15d07e604ea11dc06901861ebc8068241018601a43d7823b002a303a120c0c300d21ebc3d680108477030c3d6806883a701a406187a319b21eb41f8824a8277025411a410f98362012034c10f018601a43f2851d0276006c3ce80130cc205740db8cdd239a33ac0e98be48277030c0348791027505061ea8a188277030c087806905661c9c28e8375187e00fc00882db169501a63f2810f00d21f9c09d815d036e473482f413b818604ec03487e700261e9c82f4069818604ec08781410dea1cbc390824704761e9c129815d0482023c2698e0b170201a4376897484a70044228424781860504390872f0dea04ec087823b0f4e) (ReplayFast.packedGroup 6 0x2a445098b8713761da45464253949e284c01588410f5e16641ae85d1170e1534160821d150626ec54686ff05fe3d7c7bb8d810f0232c43df80d110b217ac4ce8c4f0ebe05a471a42338a9a166470186b90d7617ac04183de843b00ac41d8a9081db2c54504406f8a9a0d347f08c631a460b0c261887c807b19d4643402b8056030c3d1802b0fce00ac0618799007a01ba067c72f04a501be11d8968807b1f94015c03d005628b45388b61007a00ac538806f1002033c3c98a9501da13446c4845308ea15447f440ed819e00ac01e8a7100de03b486b821d0f461fa40848b1b08a62a1c3c98a7d15561acc81082190dc9087686b8a2d142e087458d80ff159a279210ec7e908a61e8c543879314fa2aac5b5412d98824082067c03d151d00ae01e80ed00561514547403d805600f403783a5019e00f4015812d07de08ca096c03d0f5201bc015812d16360384067803d043a08ce41a879f109d08761e38baf142504b628d803c819f1fa401e87a9007a01bc015879f043a04b411980cf0daa144c58d858901c204042574233805604b401e83ef106a145c36a412d843a00f4037802b025a08cc23a8b1b0efa1222119c5d7097104b601e806f025a171458e412d825a284a097c0e1175d04b601e806f00561e7c10e8aab0e8a41cc076851b15061b8c58d858915ea0864096812f05f627ea10ec7ad007b0874119802b01da01bc0f8803d0ffa0abc1e38d47036606bc58d85f7090617fc147838917560bca10ac5b30b56276a01ec7e9005601bc07681f1043a085401e8d47046606cc58d8483051e114c1fb8793155609c201ec7e900de00ac10e82330f2603b40f88aab007a042458d845304aa122c147833d06860dec10c824f0dd224ac53b403d846608740158793155601bc41a826b01da08540f8818f054640fc6c48b2d0b12134c69383c301c203fc0d6803d0b26175c7fb85f7190a121c4d68819053647bc5878add0a6a1d2c17187c704f609c41348039065a0cbc1158bbf06bd0a8e119821d00561e4c555806f01da08540f8845304aa09c4147c0ff1e3909c6642827115ba09ec37086b305aa27c213dd1a7205d09c65128b6b144d09561198255043909ae3a7881684ab01bc015883501da07c4409845084671e8c10ec21d005601bc07681f1048208cc1f14241836606bc2568b1a846703b4037802b1df61ed410e857501da01bc0158efb0f6a20d40f8847d165a06b46fb41f1802207c210ad0d50ef60a2c1dd8f8315a208546558248843b01bc076802b046607c40ae82410036262210ac3f321660054124406f842a095403787a3024107ce4c2856880df08543d4802b01da085410e806e83b30ea46a183aa80df08540378255154a176413d81d9089a07cc71b826a83e729cc5178a1906a607ca135c4650f2629ba10ec06f04aa0abc6a390a707ee0a3a0f9c54d168a17b42e882c309860c1c1e48c8f20723c84196822b04522ad407788930ce636ca0ecc7a3042901be10a87a90fd201bc525821504aa29243c98a510f4629343598b23143d01be3f4806e82072f04513406f842a09540ec80ed0f461e4c5528aab0a9a1bb45a28103078e1c841fb8e551f8207e41bb806f0586348c1ae8d8718c62a841aa4103842a00ac3c980ed03b21e8c5558255106a0a8c13582a90206289413884cd0ea61d3c41a8793102620542fb830107362f040d68155095607d419e807906da46a2081caa5194e08640818343011e038407e874b04121d4c10e81f2855303b45ab42a3805603b43d18377106a0a8c51388551236128c1b689de8547204c3a642718bfa05546ce894f0ea909ae4098f9e83b31fa410a802b0f261e8c55580ed154a095437680af104617641358a0d1422281470c8a0f05863a2c65386b3140e1b8422981d907960b141aa41d980562a9410a854d054628345078d23031e28544cd8b450dda2ad4627887b115a0aa40ec83670ac107664f5822d04e20764240808e8ac30bbc65184110eba071c56b42a39f3e25d42ff8c0484d72d142b0826b060e0d4c1e490390be20a8c661835485470a8c542426b8a9a130c4cf8a27144a0b0c3c08ca704d62ae41858fbc8ac3158453545f185862d142f8426b87920f4455a8c4f116609aa2b0ca230d3a1584183835304560caa14ec307065a03bc42e85eb112e053c14e45458f52435c1f98f3a87470c941f787a9074631da12ac2150f5215141f9825501da07e41f98e371759151612a802b042a0abe2a2883484ab0854076802b055e1ea412a900907e61ea479d9008855f0c941f787a919b6246463b89ad099a05742fa42558fd208543d4879301da1e8c5528aab04aa0fcc36b837684ab00ac07687a3106a0abc12a86d78f022d142a681f91c32004400a801300de0b0c26188d70d66329c58f8ab8855f0ddc12ac25502ba473404790d51db60aba2f5c873177a216436b80ef1d09085610a85ea8ee3284c3b4cb151451119649889af14e6288c58a8a0c842b2a3c23280ed005608545468efb0f3e242a10aca4f154a085407687bd14da2a0c37f87811caa1ed427f85170ed21fa4631854d12fe24f437f907314f22bf46918cb305630c14701429785620a5a3b4cc090bfe2b12232c215149e284c17f87e920e6380a161c46505851d0e72a8b450f8a1f0c7918aa08e6f08ac653472187ee429c81b90c2842b))) (q (ReplayFast.packedGroup 6 0x197c31080ed0f463e7c41a83c7020a02bc0f18fc10022004c1fc8283003e0e6c1ae8f2d1a9204346a7840903ea3fcc171836d04f1078e146802a820b05ec2fc88208207022c3d4802b10762104045810503c61e8c0a3810314a228ac54b8a8506ba0c041d08941130626fc4038e030d661ae435d8bab0c320c6c1558254843b005428641038116041408181478056197c3d587a3028e04240f841038056022c082883b03c61764104821d020602fe180835d0dda0e84015865f0f561a0c41185d917560ea40568c550bfe3e7c120818f017e24a40ec889111060c7418d80d1061a053c6f340bf875215342cc8b87017d09061d486ed0022004c80488c70a9a166405fc0bf03b1040e01587ab0f461a0c1bb8a4d0a9a0c040c789b712720e843f18f11075209ec056875915ae21cc44d88a502060d7470481e1040e072c1279174843b1764015883b03c608243d587a3151229540eb8bad04821f7c10e4241805620ec37f898b138e09241e582e706a9087637f878106ba0874120424980560fdc0c786831046176458686e311e208647b68bfe84831bfc4c58949138e1acc35d839b06360954119c2ed05561f1210ecf2304821f0a104c7ab0f460c94341892112c6267c5178a1f2126289c7e085990dfe08240c787bf06ba3c8410e87df04f62c345938ad71542239c2ce421d8dfe16643c087bf1e4216647e0818f133e258c490882304f61f8c5de86bb11de214c894809b0cae2ff2104c99f1242208c3d58fc1031e1bfc3df827b015a2ef456b888711de239c1f4808505ce0a3c2ce41e38056197c3d583a2820b00ac41d8841011607b410e810504d22a5a0cccae3175637d430c8232820b00ac420883b03da176405c8147020a28640cc87ab1a950666015865f035a43ea082c5d90056210441d81ed0172051c070835317c200ac420883b03da176405c8147144e0bfc1a9802b0cbe082426980e1065e086411189ed0f561d4c7e08fb9020a4594124419186a62f8451741478056197c5ac8b1b0b7a1a847cf848281731a0c4118247017228245028a1112be24744cd89c90b320e841d481d9015a321405fc8ef110622443f186b90d76214c6f381991bb6051c14440b981720c1c05f40b986a602fc1d083c90752323c5ef8ae307020e0c0f180b9032102fe4908963133e287c05f8a26848f28645448a5503ae271c4a4898b145e1bfc2a683c906a60c1c7908ddf065a08ac11480f101de267470888f102d21e0414e824189ce13a487c421d8f46022a0f6c7ab0f463aec3fe8bad002a352c00883771c32235c4638031003a010458d9009017f38cc120408b951e022c0f6821d1342145c8de802a811708740f680bf0116441c514803d14260c1c1e4810b8056197c08541ed817e022c015865f1056056c1238b5303e22bdc8988517163617040f64247817e022c41591070f5a00ac32f815b142608743cf8a8d1c662a0c5468a4f137625fc49e82418dfe0d4c13d82a282b70fbc41a40bf843a022c015865f1082091c05f8a8d04a6056c24b83a503e1056e51489bb127a00ac32f87ad03e22c5412081ad02b6284c58d8ca12051094e01580bf0cbe057c0ae81f104e2146c129412f825e162a138c2710055091e0158841043a022c34188230bb2091c49e89bb151a28a45278c9321720b0454180ad04f607641d4887315ae224447788a511ce1ed427f828f0a5e1b4c35e8a290bb2093c418830d040d0b060158841192642e4514893d151a26ec58a8a1305823fd41b3854713f50b06514893d0056210454689bb0bb238cc05681d91122220c3d68c931452441c418818f061a0c0418e8d7b1bcd0aa60b48c9b0f85091e10e82470056197c169428f92c20a3c7b742a3815a16642a68873046626c43ef8463064d0a3e0d0865684f71d7c7a042478116091c883421d843a2a44147808b0056197c13d87cb083909ee147802b0116197c3d6827b09350a3e015865f106a0a363108faa84f700ac32f87ad106a1884045882b0a2a1a8a138c3ef0a2e146c85f919a84ab0e6c6c18dfe81db00ac32f82e11069022e015865f0116095411f80ed151d09561fa8834847f0b845a940ed81da1e8454640ed84aa08fc40087bd01d90956548802b0cbe1e843d7841c847f022c015865f0719022e0458a8e817f00ac32f85f7095a1a842c4408b817e00ac41d8841012a026432f825507ea1ebc16f8fb7011608fc6d8828d18f642fc58d85f71f621e2c015865f015e25a442f86da811700ac4208a8d005620ec05f82550f5e0b6c74d839905be022c5488ec115061bfc3df89e1015a26ec49e8345100e1d643af8873114a0dec79680d7187909ae181820706450956015883b108209545488269127a26ec3b8426994564254015865f145614dc50a4255817e00ac41d8841012a197c1f887af2156094c2298a91127a25fc4dd8a8d15061bfc37087df18fa1ae435d80ad0f7e0ec470d42538056197c58d82fd0b1102fe015883b10821ebc05f812115222a3449e897f137628a45278c93150615345d5830106ba34b440384e90c360c7471986b90d762b5205fc02b04a60b7c16d83f50f5e210474d808b06860e5c1cc834501c2050c6dc8a8f149e0b042cc854d0afe2e1c5418bfd017e26ec546869713f61bfc0cb8e291339094e1298a8e81db095449489a7143e29440768a5484ab) (q (ReplayFast.packedGroup 6 0x3e9c5de4213970a352c00a80130112004410940418026005400880411a9616f42c7830b8c66209466f43098a861d0425d410f803a435c00980150022010404486f50dfe1bcc1bb401d803a40740098011002a352c044810f042725640e9cc730685043e1099009003a40741ea810f1dfa34c2087c0110026005408781f9003a40740e982bb97aa23d200ec10f03f200ac698801d0b9a0c24482401d802a004c008801d11fe005400980110076352c18582bb12090c2e0158d310613084c80487e5017e2eb200ec0130022005400e8c7711ea34647294161829237f200ec013002200540b0801d0c5a0ddc38182132012235c4638223061203bc0788d0907a21ba44ce86bb15e90c26316837704460d3c0098011002a084c804802b1a6215540df88d7118e15fc2be864b065e0cc418583091885043e1a0810f08e718b41bb410f88e6242434181610026005400880410076043c2538341005634c423989090c02173c4828213201215546b0410f88e6242439c86dd068200ac34181610b4a00540098011131a043a1a0c21306824022239c013002200540b0801d0a5a084c8048e2511c200ac1a0cbe32039084e1a087f5068216fc0fc8013002a00440b0801d0426030c69886010fca2eb46198e528683004c86641618682058470c9009002600540088041007611cc484848903f206fc2a684870b9e2414583901d0056126c6984487802600540088041007611cc484873d090d0d0623989090e7a004c00a8011008200ec1a0449b8c6a2fea239c013002a00442398727018634c43f389011e8e153c21d81bf1d9d11ce009801500221f9c480843b037e11cc698854f0fca3b3c5d6447380260054008804101121bcc06143418b86121a0b0c013002a00440b0834106de11cc48280d706b6010401d849b201212b406184af0912170c33e8588895f3fcc48487d31ca512b600980150022010404487270de5126e0098015002211cc482804109361c9c80f449b8026005400880c31a62126c3038f468937035c0df8bec8913172424d416188e624141ad8015002600443cc816111ea26642d24473802a004c00883711da506fe2c98013002a004401d84892012166c48281bf0026004400a803b0082164c2428489201216540fc85971212126c00e859b120a11cc1a2837106e638647f982ef095a1ce4396890106ee080c1118256895b1214009801500221224804803b0082164c2cb84871211126e39e8eae891300542c9801100262b2a242c013002200542c98acb21da435a240c543096911ce2c98013002a0044020803b0dea12041bb848521ae1c1437f8472890b1214484859300260054008804100761bd4243c7e716c5121624083770df6394a109c013002a084a240c0110112004c00a8041171511ce10e89090976150c2d581f888cb2f247278eab08210e361c68a7288b7117462e44518b7a2d42226c18b0c5d10762c381b5203d0fa62e184790e5a16241f1c51d203e06d42c643df8c7230821e1cb6f01fe40521d5c7e106c60c7201fc93b08fa08f439280dd1f6e00fc6508fb505b1074678d80970a1e061635386af030a07421d2c9ab0056272a002c54f03f620142b482ad02e6139c5de8065119e23f41d28005062a091c3f14005800a02d440843a58a9e15a4273843b0ecd0e7e00280b31b9e39dc28484c0858f0e7c16343a3953e18e453243a188463b9a1c6ca19153e30e453243898a9a29221afcdab005606ca193cda919c2454a187ccb9148d0c36521843b14fd0bf62a0824c85e70f5450542d399c22d32162c6671ec10b0e4128a9e8583088c22d86e88547032454d835d1d3228ba14eca1b081a2a7a147ca2b144a3174513428d9dc60a263ad8ebc8507035c2d8856c84f3115c22d8ab684e31054233426994b6180453442559a1a29943008a728197356c19f833d0cce198c065425385fe3232124c7e31d260c8c1828853075e2ef2123cee30ecd09060da81ec841311cc22184b683db19ec015867e83c716640f14029805600a20ccc1b3033215aa0f1c56d0367153c2a68a46832318d40c841999a1a1804532409d86c60c1404e41918b32325c820868d08562c420a3c5110a3a1aba090c58b01fe07c2085c1050ffe1f9c3f28a81153e042c4238ac11531042e0348a310fca375c54f410586de04140348a1b05fe0dcc4f489bd1461041653387e5113a2a7a081c0710ad903b60158a20817f181c60340b98b5629b2057c19503260cb2045cf8b147900f66288a80805700ac3f3802b0476030c3d187e50f3225a2015c08b0f5200f4057802b0cbe022c3d180bf106a1eac86b83f3024102be01e802b107602bc04580b90f46051c09040b9807a00ac41d80af145a285c18383c902162a6a057c03d01161eac242403d81161ea40458103017200f407680ae807b1eac01e8793043903b63d180ed017e1e4c4df8983128229445428a2b142a42541838353033102be0458103015e02e43c98a9681db02bc015865f0f560e8c3c981ec8173022c08187a3017202fe015865f16a608fc0f881b3035e041205cc0af01da064401587a30bb202e43d5803d041202fc1bb41918056197c3d18683104617641878a19048e06445a9823f01c23b0c082cb59163617f42de87c081db1ef4057802b0cbe1eac1d181ec815f00ac32f879301da20d40f1821d0056) (ReplayFast.packedGroup 6 0x11fc6ad81b70389161e81485871941071e0e386928cf70d1c1ad89d08cf319cc061802b00d241bc10e8679050a2a4a33cc37301fa2cd233aceb114ad19ce3f28673018600ac03480cf050919ce0158069130119ae41a87ad0f5e056e1f98010818b0fbc0ad851d092e1ed47e982db1d360e5c1de80c502c50a36068828c801b274c50e89ed001a289232fc1a909e5195e4f38d6114e518b64f38a1914e62b3451745f98f521eac00845f593be29747598a6a8be308dc58545ed8a9e296a2ebca811462174668c8a028b37025c04a87ba80771e7c2cd87a10075173e1e78a208b3b031c047459b8f4214dc77d4575933e258c04345618b961ac22a8c6bb0fc6079437345458f521eac64180108a6f19a429b41518e3605420f6c51d03d905163af81448a6f19ac0084535917a24ca28ac791152514463e787cd0d6206ac353450d8f2a1e5c00845099f72382a26dcf75063e003c1918305075e3b22124c6fd10e636bc764409d86b2080c37e86b318561b347ba831f09ce10d43f08248805f16cc06b83630eba02742b689a50fc200ba04ec0d706c6003c363809d064605dc76444b98352069c1a144b78dee2ed43e14433979e10cc56b44af87623d4a256c3eb11690fee177870f04ad026604b809907f5129e3008a6689371bdc57e4487862e15ba1feca3f191229ea0d7c395071e06bc1fe447398121a340a68501118511961f983f1002110de33c801088631dbc52f411b85fe046a20ecf9f15da023a20cc2930729100635c8d5886ef11f41a7c5890cc60d062c6841d0b11085610a91408667147480f4309a04627942d88a408127024c52d42f18f4a1e9c00840dd81ba1eda160c5910b1611e42eb40938e162982048c1b718fd023e0478093012200420aac1550bf50aee7be8a66805f05dc01742738c0e299a112c60714c508763ce879b0021084e3248a6483f3138463341e78b96013418441d587ea0fdc3d68010837f01346ad810110b606ac0ea41a1806a00dc5e9895e832f167c34741378f520042087c54f0c923ada044ca1b18b2282201dc3f70021007671e89f2802b354437140138a5a3892008c213203a11cc00a80130022352c044803b12b22c4c00e410d894a15a200ec01d104e4072020c045220900ee00e8b85203900c600a801300220aea00fc8250a161ba200ec0150026004401d89010d66007486b80311fe61c1c1b0801f066500ee00a801300223d240158d310c0e00ec0098015002200ac69881bf003a435c0188ff30e0e07ec08b81730c0e201415688c711ae153c2b484e7177a2e844488873119a1af41be8c771eaa105c21f82c1098100ee00a8011002647aa018c01d21ae06fc0868353042640740158d31007618040fc86090c0a153c10e824f002a004c00888d7118e00c400f8d09175e3c1c43988a5021e0c7c2b681db040e01c421d80ef12120104804410f842640740158d310076182400a80130022231c46b8605043a007486b810d06a6007c7838ad7117e226c5d78607129618040fc883b0bfe093c06b856704be102c20783990632330c41082f10fd21d5c08786cf12010436109901d005634c42a7801d21ae08741278015002600440188c7711ea0d7400f839b0fc6043418e8f070c5a03441a0403b842640740158d310a9e007486b821d037e0054009801111ae231c018803b026e31dc47a835d003e0e6c2b580d90fc607cc2b4810d1e0e178420c81e109b637fa09bc213203a00540098011003e084c80e84730426407400e90d706a600ec0158d310a9e08740df80150026004446b88c7006236042b487e30bc2106435d86b31e0e136c0f38dfe8077084c80e802b1a62153c00e90d7043a06fc00a8013002200ec6a5819712b231dc47a835d003e0e6c796856b120a03241b68eed026d065e009801500222eac4a58213203a00ac698854f003a435c10e81bf11ae231c19283530ad615a40cb88f507f22f841838b4d034202c43f1862d08320ddc55c86470c6e40247fc81f8832f007486b81bf06a6084c80e802b1a62153c2b5821d06fa09cc205840902da065c1128eeb014d0896109901d005634c42a7801d21ae06fc2b48353043a0054009801111ae231c018834f044a2ef4439889110f63d54661841713610d3e109901d005634c42a780150026004446b88c70c8e142431b90091eaa07e444b804110c610dc484427386fa0eb40df8213203a00ac698854f003a435c1a9856b02e615a410e80150026004446b88c70062079c21b82251212191c31b9009008207e2112c54f0ad210c426d85e71eaa02cc0ce88951126216455a89b1044a0caa0f3c56b02e615a446b88c700622ef400f8d091b1e1f8c0f3841910a50876109901d005634c410e889d1759087600e90d7042640741398c7706a60d3c80483c71ff206fc01580150026004400f81f91a62231c0188d810c02121c20083ff0d1e1a5431984651df60872243c213203a00ac698854f003a435c1398c7706a60d3c80483c71ff206fc0fc86010ad600540098011003e235c01881f30d2109ce1e38d4b011209ca1a7c213203a004c00a8011069e23d463b83d107a6084c80e84730426407463b80150026004400f801d21ae0d740158d310aaa06fc46b88c700621f8c35c86bb160a2ad45e783bf81de1b7a1a7c3c71a9602241a183be868321441bb433189d2)))) (q (q (ReplayFast.packedGroup 6 0xa341028bbd12c63b8c0818483862e1f8a146ca2f0fd228943f28a2d0e1624844cf8963051a2b243668289086a12342418852891b0c14068831e890728bc3f48e9314490a363f48a250fca28b43858921133e258c3ef86b3063e308c51380d113a608f4771836d05120cec6c58adb0e622872124c7e9144a1f94516870b140a080c1b08249146205bc1468be3143d05be3ee87e102dd0a361b08a2504061c2c3de85ab1242267c4b18df1090a274c2418a1d1b161f4c1468afe890b0d841018c23181a1f7c0178ef6890704042e28da70b1a114c147424986c228a44a88a05049e24844cf8963005628842a781c31446174c3008df11aca366c2b48d8f086a120c50f8d15144e126c12444838c6a26d20e1c83b026e070a10dc5371069046e51782ff0fca28b41b0824f0fd21a646f78a251242267c4b1848312a20c7c08d817301a2086c5648d731b161adc152cee31d920a9465b421b945e093c3f48def0fca28b41b082ff063e034434c848302e62894490899f12c61d7414485491dc6086c76486cc89071fa46f7869e886722bc117441b9a4a1b2c36481fd08650e862de834e848f1234247856880df166403740c580560312000c001048d03ae2b980ea85a71acc25b40158d66005215fc32505a5006e00d83a0854716bc261419d86b612ba085c02b0215058e2da8b728277023c09d41598dee1cda047c159011d041e083808e82bf057c04740198032058a00bc01702c506664ec81fb13cd036e2d98e3a80171f9c3bb8b430eea1dcc3b68757152e2a6c54486ff0332137c00585ab0b6616bc53989e714860afc0e7804d10b6036c0c387ab0f5212120c3ca9f0282209a06dc1cf009a199c07f858f027211c406d81870f661424151400b8ee61f9c54d8a89001629943b68a970dfe1d5c0ce84a50f8506763b9876d152e1f9c54d8a890dfe066426f87570f8a1dcc3b68a97138e262c4a48b4302ca1af43ab8a9b0016299417688730a022a8437f87c30a3e019447488e30a9e120c319863b033a29cc297841b039e1aa42ff85690aee179a20dc7730eda2a5c17682e713ce0da420d44838ee61db454b89c7131625245a181650d7a1d5c54d800b14ca0bb4439850115421bfc3e1806511d2120c2ac84d90a5d15de21684c08ab3180460045018dfe1f0c466854f0a4605a428085030dc21aec35c85e9087e2164059856c89072a5c37f8a65138e262c4a48a9f031239f424187c489bf1dcc3b68a9b152e1bfc0058a65138e262c4a48b4302ca1d5c2c984df153e062473e87c30f8a0f642528aa089bf1dcc3b68a9715361bfc2c9800b14ca271c4c58949168605943ab84df0b7a1714539825513ce111460586950c7618dc2958aa10f89137e3b9876d152e2a6c37f8593001629944e3898b12922d0c0b287571486130c26cc7ab0f521f0c3e280110a46063c55044c38a9e391220dc77313ce15cc4e3898b12922d0c0b2841b1c8d12962a7860509be15a20ccc7730eda2a5c544800b14ca1f9c54d8a55168606644f385a70aaa1bfc4c581650eae2c1425286d70af912963b98a550332279c07280e90fce2a6c2d3800b14ca2a2458284a50d0615543b68a970dfe271c4c589490eae1f0c3e2878105ce2ad45e786bb164e1b842bb886511d214bc26c84e10bc112963b9800b14e606644f38d6514c906660cc87730fce2a6c36a9103001629cc3b68a6514aa155454b8a890dfe2d0c0b2875709861292284c419011d12965328b0513161d0a0ccc7730fce2a6c36a910300161424539876d0222299452a8555152e1af412a8569186212945f9843f03323bd42ac8c091bc2232236ac773001629943f38a9b0eda2d0c0e781650eae29542aa8a9715121bfc0eb86d514321b7c5ff914701c2172c15f86e5809a2aca36fcb050dfe262c36bc64b0e851b5652a81d715121bfc582898b0e8619fe32580f117fd14265328a730c6a2952161c3a30585120e1ec8aa08283050454f446f8cfe2852222ca730392279a20ec153239903ae57091710afa2ecc07589d4826f1eac1fb813687e30d941f2c3f307e204da1b2c83f038720d43d58536831719241ea8a088313209c54f400b80561dcc0058f5b1b75055682c8508818f140c37440678b1616442de848280171f9c5a181570eee002c82c874f0bf5002e033800b16861d5c403815707321d5c5a781b717ce3b1c0c1801080cf1dcc3b6800b16862a5c5398a9b00562a7c319806716f62862033c15700ce0e6420c8633018d019e319815700ce062c50c80c782aa2cf47638a550bfe06245ff90f9186203842158a43018e11ba0c5c9c7131600ac54f894902ca070a0aac157095a004466e83ed03160e5c3a8815483870d741ea82ff014e0f946848b7108163c1c0ed81c11b21019e0e191cc80172d0c0ab877700ce002c20c40679686055c59487770ee61074222808f00ce0d92222c41d09a217f40bf815f00f2111404746d38c320ec488d887b18ae226419881ca8573110c15c46a38b7a2e2234ec7e10d2f16ac2b545878ae61a0c31a858720e11a461db8617100d032e08080ca8b0f00ac53040fb81f62eac72e40fb8d2203ec3038e5c81f703ec53040698b0e01a454c46918b0e2a643f28a9700d32274530806923251a3e50a8a990cff3f4441345878f462a320e2c3710b8e356c55881c51322161a0e2c5c71562) (q (ReplayFast.packedGroup 6 0x1cc44f68723001a287c3f58801023612da002c083025e27b43a08a2b0e76289400686dd005228840b98a31000a03b450f8a2f0aaa06aa0b9c0830e821cec00686dd0052288462c828f0e66287c2298825145e18cc6718226825f003404186dd00522884516836104ae0c9404c81730e6a04bc5188e7d04420ab632782e482e7020c006824f0dba00a40b98a2084af020c006824f0dba00a4510825702e705cc3a34257801a28b41b086f5140a32145738223049e1cd46f7831b07fe095a076c00d01061b740148a210a9e1fa451286b3126e1a6a041c0ed145e020c50f8357144e1fa451286b3212624dc25b40ed801a20043f580ed01061a0c1568a1f001a28b41ae84de855b00ac51082ad02e62892156c083143e00ac510855501da0d5c51386bd0d6624dc34d8a2f025e28ac0d5cdb70d661f8c5a48313100d04be42081aa81db020c50f8357144e00345168a230b3e03b4518802b144218d4113854881db2f8c511408386ae289c0028a3101062e1404c408386ae289c0028a31001a28b42de8083064a0c9c67f8633025d020e50285bd06ae289c002808314560d5c5138005146203b431986670a1a450a0b9c7e90aed03b62de858b021214345144083946200345138a2d0f7a1bfc41286330b12356c22989d3051e1b843f487df1c1228ba002c3e3000a19942c4858b1aba20ec34c8a2e800b0f8c0158a210132089c36a800d145a174c51180990a9e28bc30183251242267c4b1856b000a020c13d8789163218cc076863b055a05cc2c58ad701c22ad46428e84844f02641928a23001a28b4490899f12c61fa46428a250ba60d3435986f90a9e18042b4856b1b1e10f406c826f1fc221dc76488bb0452089c7c043e3805628842c985bd0b8a288c4e986010a9e2ec21abc5a707420d5c69a8a30874311e41f18abc86af169c1d084790de608642e28099001a28b44e98357104a18cc16080e117a50e8623c83a08dab00341a68a2c8cfb3c9c2b48d8f1d95169e33e86d5144a1fa45178bab0c0e288401585a68dab287c49f8d370b4f0c942d3467d943e19f451784b78d3628c43f48a25013200345168921133e258c15284b7108a28aa25bc54d06ba12da34dc099140a070c514467d943e19f4518869980562274510467d81320034516835d08ee372c19c8827015a1a0c490899f12c60f5c78783b3100e1b4c40445e9833e20a22f2c3c7007d00363f28a2f001a2eaa066c0cd0ad900363f28a2f001a17922f3c47919910036192800c8bcb181c510802b0b4f28c42d1c327104d04de09b83648aef227451745758d662fba2a4c083145d14d60fe816f1d25105e76089d2873f1b4469040ed8c8618dc0768a3084031c343ae82011b15020e490854f0c0215ac40481730ad22014273899f055a2ef45d088910bc2105c2a785e50bc20e7c0a680830981140633380ff08a111de30c90f909ce2012018c29b14521e540aa8030854b0a9451384770f2228a2152c00d145a0a94518835d01321a0c28084df0e0e28943598b0d0672088226fc7e909bd0886383824f1242267c4b18a251bde1acc1108c2b0d9a2ad4273809d091a10d406c8fd48a1305c429a4501801a28b41528a3106ba0264341854d09be1fa451286b30df22c3435983391d261f8c1828c5b1242267c2ba899d115e08b464a44df946224844cf8963145e2eac4138abf015a372c19c83d70da513667ab8d8d10f911de00682a5145a28ac1ae8573212628c4490899f12c611dc51787e9144a12de261870b0b32372c7498c5b06722ad425b80610eb610f420d80d10ad9130e3ae83ad040a3a7c56444b795ae3604832830510ad11de5188921133e258c719827b1b96446a152ce4b0132281429b8835026e28a20d5c099140a1e8429b883507ee1e7c7e0400d896e0a9450287e5145e181c51080c3019e17fc04c88470e4e00341b885cd0ffd003642387e7009e003424485c90a86398423b86a70f3a06ac7e044b78fca33da152c7e5145e1f9c6808a2484930dc40e285c702023534061858d1ab614640db867c8133092404c4117800a045a124ce37144502665118a05145e1fa43f28a25145a16ac124809913da37bc389836102de348c6f883610e261234490899f12c6123c21d84b701ae130c36586b7054a3a7a261c43508761234490899f12c6357c15682a706361a6c65b44b786c2344418f83231d921f7c1568ef6891f0d843898d730d9a357c1568da2813328ac5178a230fca28b42d587e9144a0264518802b1442153c300856b01ae274c6448a1d096e1d040268191143d026651787e5145a0d7451787e51446093c3f48a251242267c4b1848f0132287c5fc836d13a63d0c2d640998fca28b451188230b561fa451284b7087615a406d85ff0c02274c510836d02023f6419f80990b4512de1278a231242267c4b18a1d0b5a274c257c36d0b8a06fa247ca2d14561f743f090931b02123c0b78f8b18461be450e89d30786289a247d0930aa61f8451685ab1242267c4b1820503fa01c46b18bbd0c1e15c418c90ad051b31cc7ec4249945e288c3f28a2d0fd228945028921133e258c3858249091e0a343ee87e10aa605bc0fe8d631b0201c414486c8891f1f941ae8a2c851b28bc3f48a250fca28b42d58df113da0a34247830501a23c0a247c99f145e1fa451287e5145a16ac6f889211a46) (ReplayFast.packedGroup 6 0x1a9c09a81cd039e143c244801108462e343bf844e803704c42e4873d108e1ffc07483710a861f9405f87e71732006c21180c30912113409581350b1a1abc0a383a8826303a42e4873d108e1ffc2a187e51a363ae409a86b10d5e14643f383f102621e7400887910cc218bc039878d049904c639e88470a8617243ff80e91d7204d435883f10fce346c3578519025604c41b887e5017e030c226862f00e605fc12682170f1a0ea423886670b3a004416f914a875318cc3408cdd0752175a1f8c07709f609321d4c327105903a62a188470e7a17240278489097a108c21b87e7089d039607480e5156d0d9630083fc84af16fc2e383511a1a08ec12b43518ce634321a5c4350d990ca637c879115150c4e1db8e311d3d0b563988b9e832f16e431a8ef50226065a0d5cb6f0b8a11e439181aa83a720ec0e942958a6e056a10dc60714bd02fe3f380be81d7025c32f40bf817e14dc3d587af05b61e8441987e50b4a42bc0758806826f181c50540eb87320e9c1c7800c817f02fc10d82e101d60a541f985a500221e7c56080fa81d7086c17080eb107e04dc16a87990f5a00440d486ab0bfe423216ac137001a0c044118aef06be396a09bc21b05c203ac41f81370f460fe42d281a91ee1086e41f8834828b0b8489140bf817e04dc53c40bf828a02fc10d879f0fb102fe0a287e514fe00ac52d80eb107e2bbc52580bf13ba39e43cc89f7001a283c1a384b714ed05160a287ed1fd105161d8831305aa05143d190b8828b29ec189800d075200ac52d82bd126a25dc4d98a7706521f8c35c86bb1c02051455f4329805617b2189c3f1217103ae19480eb03aa0ca43d1831301d6284c1fa836506960d421fac3290f46397a1b2c3290f4617344f04351990a0f1c5754329904616fc1af85c90b9a164c34183291466275c06b8da10fce2e6a194c7e501d60ca41fa83f7002204dc18987e70f3e42bc0068f1115210ca63f385bf10460d7c2e485cd065228e453b8a0f193e2772194c5c90b9a0d442df882306be15d4189c5bf07e2293c2e482950b7e03ac1f885cd10460d7c1f784f7150503ae2df85c90b9a164c41f836509b20c4c14a821b106a125c29b866905b60ca441a863310460d7c0754329983e3f4a189c3650b9200ac5e5880109ea138482683290fce0c4a27bca3d13c2327c50944f5907e0f9a270ca3d0fce29e40bb8ba486270c4c40644df81ae276226cc3651cbd12de1118c90843720fc3d0821a87cf1ebc10d4295907e074e33587af0a6d056e0ad883483a31cf42a185c90fb61ffc7b281d082ef05cc1f38a8e822f181c08b417382e62a4c0158a5f052a33d40b98a930056297c42087a10a6e1e7c00886070d0a43fa0b9c31303a641cc0bb8e83015a020c0b983d9104d05de1ae817685ef0f6466a41778626190412781d320e60c4c04191c118b60bdc67a87bd07622eac62a882707b205dc43d805f0a11126633389c0890b0f642ea44839aba162221bc0750a8213dc74e43e787ce105e44e8a5e87cf074c06143e38cee10da1abcc2513c105ce0e990730626470449e81728667150c7ce43139506074e0e98cf50f32478a17bc76314f10a565be8a6c83a733d410e8295149e042417b8a6d0cce164467a87991526087414a8a4f0212074a17bccf50f322a4c10e8295149e04246568a5f165a074e37881d2852b33d43cc8a93043a2f8c4138c59104a29b41e38a5f0c660a5489542e59aea28a2152c10904390a560ae8ea720b217da12bcaf10019089e1b68b96844316340d5c58901fe0cca0bbca790eca0be20b9ca790eca26ec26c8a8280db194c03640199a66149a00bc019035a005a00cd191035a00620aac2f71f3904be5de8289040a1b3a041cf73104900c656d833a800b00345168921133e258c0028a1d0b5e020c01887e9144a1c4421d80990ad2036c2b680d101da04bc0028a1d001a28b401887e9144a1c4421d82051f161b3c51486b30eba289c3c88a2a825f2ef4771811b89061b32076c06309d2138420d8d7320ed026621d87110b5e1f743668bb7040608140fe8d6310ce2ef427484e30ae2126406b8046806328bc5d58a2f157e046c00687eb0bfe463451786071442026406b89d301da287c01586190d7a00c44908083133e21dc47d8325001a1d9c3de8849054900c60158a310ec228ac51487970061046e00685ff231a28bc3038a210132035c4e980ed143e00ac5188619010628b4490899f12c62814642834d1b960f9c7858ab50d222b5a076c0052336196c76085c10bee2d6427a8589035a24342898fc10f4e0a5204cc099157e28ba04cca2f0c0e288400687eb145a001450e85af0eae200c04c8553060a15b4190831d085607d41b086db13da00a63928028813328a451786071442200c30c918d0106001450e8921133e258c04c842d0aba03b4439885906061f8c0f0832081db0a6c3b081550a1a28aa04cc00d145a001450e85af134a15b44e987e121263b0418e834d1409020e0418a250fd202b45174083801a28b40028a1d0b5e10ec0768083013103b606c834d05fe3e1c2b84083801a001450e843b01b228b42d78a050ada15c42a7909302ee28841d58416800b03b40418005144e1ca4515873113da1c8c51286f5001a28b4490899f12c637bc1b087eb02de2004242811b13a6369c50240ed8106001451387291456))) (q (ReplayFast.packedGroup 6 0xd0c1b6811e862b01ec03e805700fe015402c816b132e08f44ca821906ba07dc4e387e920960b5a112c6ff1ca905fe112831506520d740b58997020205fc7208663002222141e39038865305ac4cb89af0652164c2dc85b50b3e264c4d189a7037f0db40df432986ba05ac4cb80a3013e028469c8329134e103c1e38fd90749047e070811e874b19644c943298c6a18fc1d243158b66264a112c599134d05ae03d807d00ae01fc02a805902d6265418a89c30e0e08944e383670fd20b5c1018d9e862b0894122c7e5138d08961ac81f7876231520b5c07f00fa01ec02c805500ae05ac17c41d98bfe20820b5c16b138e028c03f807d00f6016402a80a500ae1e444df81d91cde0b5a0ecc791137e1f9c4e187191ca905ae6cc816b02ef1f944e1416b8f2226fc38786bd1ca104c608490168257209c41281a3025604c455a89ab18b2269a098c96f18b225aa095c6510c9a291a085c3290e162a62082c00314610206082812b02621f9454f83b10b92020412241058fce04ac01e81310fca0f6c54c83c5020a27a42df8674820b04c4095884702090206061872f021500a62de85e68003009443b88fb177a07dc6b180d10fc600046ee400380d208940408a9d02d60e9c1808315063a05dc5018d672292009400180291e2239ac404416b844a01a40408a9d049e05ac1ae81d883373f7c545416b844a02040348a9d074e20241ae8cd081033c441d3880909d205dc1558025000600a418083cf230e427c0ee816b10ee23ec0cd87e30bbe02020cdc2ab1d2d02f62af87e2810305dc78882ab074e20242748029004a21dc45d8863112e0c046f380bd029e02040cd83f486433cb44f142cb80d226644f241e9804a218c43980fb112e21643f1855b029d0766180802902ee00941d388091e2213a407d8e050fc505de18083a70642008c00180291e222024274817502ee1af47098301044a01a46fa8bc1079e2a720bbc301074e0c84404855f06020e9c1908c7900d205dc1ae8a7c82ef0e9c40481751e2213a4011802906023a54749886310ee225c45d8de70c0e05da001c0690006089487340039bda07a40128f110eb20e9c40484e91c6600a418080ad03b221dc4488883114e0b2c0bb831d06c2081c00181dd22fd05de05683a710123c44180855f01a21f8c0a7819b02ed07a61d3835d18f105de8c3909f02ee07a2112c029074e0c04788880909d208941ae8b0f16020c7466882ab10c621dc44b88bb059602cc1fe81fb029d0ff604083cd07eb0a7c8c342cb874e0c041c18d8505960a7a112c3a700d22024015822484fb181c52d41998d66292a07dc2ab20260fda034c19900d20e9c07d824583f6299a082c73f020a1ffa07dc199100202fc07d41998fce01a401580c3048a06645404245805604ac0fac7910cf1066613e8a9882ef02040a740fb84aa2cfa034cabf00d203ec35e8177074e0c046e38e6303f606643c880c283330e9c400801d14b20f140cc40fb80d21ef45d583cf213e05ac55f84e9060237d401480fb161e384a07dc069074e0c046e380fb03ea1f9c25541f5878a373207dc3591b9101a65d583cf213e05ac55f84e9230e0c046fa8029074e01a401180b310ee2ef445d8891113a157c0a7808103d21f8a034c31d06420d6401281dd01f621dc560824480532cfc3088607135e26ac01489c3018607d406b89931cda01a468c899680d30f1413e806883eb030c03f807d00f60164050805500ae0e9c18083210fce0b5c1018997019e2f144cd40298c0e26ac30889af074e0c047968993005215342af89a7063a3b041a6899a80530fd44cb8301074e181c79689931e221d5c3f689ab0c2226bc3f183fd01a20c74190834d03ea1b0c4cd89b31d8200a44d386db0b3235ba1fec3010fc63c4403e807b00aa0ff444a88b7029e07a46c243fd86021f8c02b88a517820fde3618e7287eb181c1d28f1100fa01ec02a83a706020d841e7831d230e427c068855f029e1f8c44b8b0303d10fc6015896e875316ac6c785691be23b221c5c0cf01850c560958a0306c22a7215dc3150d3909b629286370d19099e2d58a7482df05bc23d424d8c7615620bdc6b71cfd05be0b78a9d14ea43741ae812902f50916453820682f728c41cd8a9d1e5a27a418e80d11ada28c454e8d871b062f042d5824f07362a644e5894d131e1c2c26181fd00e209142ff860f1ad2129c5de88ab10a63b8c0bd826d1516099c1b6824c84db2f5c37084611b21099e12786dd194a093650d82bf177608ba0bdcfab16ed05be4268a9d153229d44e5894d131e05ec3f48a810e160d742d584c3049a15a412281fd02dd093653a8a9d06ba093454c8a81098616ac6c7870b139625344c785351d91093606c869d1b0109161338cca842f1f841818ec90ad105ee2ff84a7042e20840bd8a92842f3fbc54984cd0ef218941c5418b82020d0c122801102ff170424c4147904a209c0c582f2826b14f422384bc825704ac098c7e508f504ae50181311532211c09a81470fce2a0410187270ffe04ac3f28a9f04da0dc40558a1a828f2a2c0958a030fce2a0401e88da826b04ac2e687e704d904c66ea8d2b0eb204c4788800c82631d6411d82ba82571f9c00d87e50b0903a61c783ed07d6004200dc73d108e150c098801b00ee13e4126401b826203a42e4873d108e1ffc2a1801b1cc2) (q (ReplayFast.packedGroup 6 0x1c6019805500e100b602a803300590d36019852085430154150434980aa26721a3c0551d210d160198db4868300cc6b1431580aa35a217dc0331a490b1601980551b210a560198e14852700cc02a8dea84fb00cc430400980660022134c03310b909660198bce848b00cc42c42378066214a112c03300aa2ad2110c03300aa313a0fbc055006621ea0fac03300aa21920dfc03300aa21d2043c03300aa021a0d2c05510c5068602a887680cb0154032417780aa21ca0b5c05515ad051e02a8bbc814b00cc4da40578066214201cc3c5003500de2e28588806b153c30086968067051c4c381a50066256c02b898f028e261c052897b006e00d40d0822712be0f5456940338072255c0bb8032807305ac0a389870e3a259c38c8983014a25ec01a803907860e720d0c1470dda261a0bbc14706c2261a0b5c147130e1bb40a3898706c208944af8e570066255c3f4898b1c6e22744b98ec112dd00ce0a38987006600d42d98e7080af015c4ad817712d6051c4c380a512f60d8468a81a080af015c4b9802b12de18040a3898702ee25ac2a780a512f630344ab822712be0d340d0405782ee25ac052897b0cca38e44b38147130e015c4ab836302d5015e2e087af00ad05ae0a389870b5e05aa0c8c73108f21714110417782ee051e01a8039028e25ac0df89730a9a16540c841bf828e25ac05f898f006a00e42a685830c9225bc11d8bd512c506462bd8da503220fc44c74147828e256c052897b07d2259c3f389770e2a08da0a3c14712ae02944bd83e912ce00cc01a80cf0cf616c47384147814a25ec0a383e912ce1f9c4bb81c50b8e257c0df895b06921c5472b41bf8e5e133a0a3c7e50fe21f9c4c580a512f606fc4c1814712de07dc0fa895a83ef1f9c4bb80a512f61c9c122871503ed09163f38977046f00dc0198258828f051c5be897283ef0e844b341bf93161f9c4bb8759028e3be44b94147908e210c4c1898b0fce2b044bb40a5837e02940a3896b03ee08dc4bb86fb0dfa259c4ad89a9197a19ec0d042378fce06fe4c3835d130e051c4b581bf131e0294112895f0a8a25fa112c037044906fe0df895f069a00dc0df895f044b00d45e942138cc639020dfc1bf12ce1c140fb41bf828e25ac0d281bf167239020dfc1a5028e25ac2e28213037e256a109c70703ef00dc01c86e8834b255c2d9836302d700cc01a8e70814b02944c38037120e00e40b581f70df225dc3f4898b034a1baa0fbc0a5130e05ac01c8037120e2da48e089770fd2262c0d2c055015a0d745d58abf062647ca0b5c03700721bfc37440a58fce25dc0b5898f034a02944c141a58fca211c4c58e3712e505ae3f38977005620dc05f883d12de262c4b98d3d1305051e0a3896f0aaa00d401c816b130e160c0c8c6490c6a020405f8972828f051c0bbc98702d700d401c8f68828f1b7406140a59d1e1f944c540a38b32282200cc5990b5e28ca009c3f3071e0a2c1c8815300f2028c66e88350026204c1f98cab011e054c4a78835107620dc3c981a5035a1e8c0158095012e1fa45548cbb003213f4214854b1722114c24e84a1093e06cc09c85f50dc21acc52d8a4b14d209a40c840199552135c209802b0856108c220900115ca06cc00c856d0ad24194052903114d5029602a80230dda3f7c00a86b30d9a0aac0ed8ad480270fcc1c8838f014632ac0478153129e337441a883b106e1e4c1458079035a00ac04a8097152a298c5388813014a108c22090011482004c52940a58a9e29c427e84290a962e442298a53154a31d2051c2930516023c0a984cb00f1027e04a809701d206ba03fc343067a0db4772407d84262952034c069001901ee397807b0f4a01f41a085bf0b8e027a03ec0cf0f4601f4040407b8fca1e8c06787e700f6028c3c880810d1e029411d807e814b00341938069225d028e03d87a70e5e11f423f83e9002201443c8809f0cce16fc1628f8f034e08dc27987f305f5027e06787a30fca027c12a8bab0719027e11d862d07620d44404407b819e1e8c3d3872f06e601ea03fc07f14ca286476a8a5480f702043c887a5002201ec03e407f97562b0413e407d828e08ec142407b8fca171c07f87ff058a212a02cc2551755015e1f1903c80ab027c4e1822500aa030c4d540558146271c303805503ee301c4d340558146271c03d807d00ae01fc02a8059044a265404f89c302d6265c4c980a5139605dc4d783c5062a26fa052c09f1386089406189ab03ee269c05280bf052907de04f89c3048a0d1c1a281f6868f027c4e18225018626ac1a389af0c021f945d589c6868f0d1c04f89c300f601f402b807f00aa01641128995017e210c42389cb138e26fc3f38e8f05ad0d1e04f89c300f601f402b807f00aa0164112899502d6265c65787e713460b5c06189ab065226bc05f85bf13961ffc39f87e5137e3a3c4e343298c02322218ace8f1cd90a5671289ae844b027c4e1816b132e033c4cd80a3138e0ec41a38c5482ef028c71b89c6814705dc04fc07f00fa01ec02c805500ae0be405189b70f46027c4e5411f81c21142050c1cd0d61027e04f80a11335028e04f899b0146272c050c3d50141028e08f807f00fa01ec02c805500ae028a0bfc8410f421e7c14a411f844a26fa051c79305f102861ae9038813f0d7405180a102fe103c1e3831502d6265c04f80a10676) (ReplayFast.packedGroup 6 0xa0e03d8a630df21e4452e42738d760912135ce39146903c6078832d04c7068c5ff42559b9611dc019424b93a237ec50242498e4611e408481070886092c214420b84161c94782423b810e231210dc2950d2507e61598407068504de11583d106550496303892d0c3205aa055c3d3015e102a023c07b14c607e430d8619125a200440187610492011c0b5904d11561bfc34f831b1d3e0c0c5eb822d0dc5011e124861b125a18643b08177114a05ac434875914b6086c03d8a6303f227cc30880ab0d3e04dc49d8125047606741918453146a011c2b38494815701ec5318717146a02ac092c92d205a291c3d1812514cd092630d892d0c321d840bb88a50eb201ec53181f901f6081c18180bd1eed08ee2b1826b0639065620481950821077e30d8619125a1f8c07d8806800f067403d8a630b66035c2b5861b125a18647198177114a15b40ef8007086a07e410341df81ae16cc2b5861b0c320d8c719814707620c7474081df046d056e2de815a8403168417483b307ae120420841f984c60d9c17782010e3207e45848611100209542ff8e171d4a2fdc0a3816b0a3e200c44d88e7082206ec0ca81cb0492209413986070b6608ec28185231c2228d452386650b7a1aa211dc23b03ed0926473834d0a0a08ee16681670a5d08061da919683f31d7c0fc41c582d6112a0c3c1cb0821059e1b58d7c82b711e43948beb06ee041c2c6413f8f560f8a096c2ad1cfa07da091c0b10659033e03b82fc80d301a411d889d00f5030e2608f5480fb1e843cf83e302b501ae3d687af025a0042029c5951c222d1420f8e24805302cc0b3814c803700a400d87911521006e035802900a6211c2e4873d0ffe030c03d854f0fce29fc54486b300360dbc49b8a1880d701f452a80c3059e29cc1d1825500f6153c54f865716f628640358b4706e22d6a03ec0c3059e29cc1d1825500f6153c54f8d6116f6279c1248a188053014c167807d005229cc1f480c3058500a6029807d0b861f9c53f802900f6153c09f8187019e2a2424c8b6d060228bc7d68122827f01f402983e900a61f9c53f91d7152e280403e802900f6153c4a48a891d261324087c49b12a210d402a809c80fb0e2c03e8a54819737a42b2809c80fb0b3c03d8c59153d014e0c3828306e21f9c53f83c500a6475c065807d0b8e04046a68ab11ab60cfc09f8efe80fb2a441c58a43059e2a7c52a807d12c21e4454440cb8fce29fc5218a010e2a061c141838b00f6153c1868949152e032c0e28a550b2e2544366842f04021adc02a856c81970a0c1678a43071601ec21985cd030e0dc454f8a89021e032a1e2c18705060dc4167838b00f6290c54f80cf15120f14219810f0b9a032e0658a54878b0a0c1c5818714860b3c1e28a73074625841248a5485070e2c03d854f0fce0c34521828313cd0e2e3f38a7f030e0e2c500823b1a320032219c433152d061e1678186890312040e5448986e61b32240c1bf113d1106297806511d110ce539825507463082014c02901850b3e25385a4856b1a2c208427d895629ba02ac0d101b2015213bc27d086509d6200844084af27645108363178d078e13a82b504ed04f60568bab09122afa092c339015a372c5d58827157e0f5c2444039824a00e453185430b960db4026874119ca0b3c372813d097a0734064842b002211d40f18a46824b040401c8a63148e16640d980e10a86172c12b8a5b17fe15fc39a863308a612cc25d842b024a3d3212bc1b3148e038401c8a63125a3da4229809b0afa18cc12b8841108a299c5328e9508ee0e7212bc5430b961abc35381250bfe12042159042815702ac50541d18b9e209a03dc7e514ca297c03d89f30fce296c0e88a59158229843c88a5d003639ec51a41d18d061f9405fc05914c901ee3f280bf00f6297205fc4db04aa02fc0408a650fce296c7478a610e7e211c0e88a4704ae1ffc1b784e083a3136c12a80bf010229943f38a5b1d1e298442383c50dba15cc2798a351eb60742279c4db04aa02fc0408a650fce296c7478a61078a3d0c4ec44e1970a282a03dc07b14bd136e3f28bab14c9136662d8032899f25c46ab44cb844222b411644b78f062082255c58714a1129e3d18a90866f0cdc2ce44a183ee396224fcd4f13ed127654e8a8120962a2a1f2c3e51ff109a613488968383070407a41998332293202ac237028d00ce0fb8146800300cc02a800083d300cc02a81e881f7015407d449780aa384a1d4c03300aa0ea210bc0550066085a04cc03300aa0262076c03300aa03b208bc03300aa045a072c03300aa0392097c055025d123e02a80330cf9122602a80330da511fe02a848e88370154019841a858f0154163402f80660154017428980aa0a2223dc03300aa2e8a04ec03300aa027213cc03300aa09e2238c0550066136a230c03300aa3b22081c0550066040a198c0550661010601980550081113e01980550bd51136019805511e107ce02a803303e501be019805500dd111e0198742888301546e2443780aa17ba1fec03300aa37fa1fac03300aa38aa1f9c0551abd0fc602a900e87b7015465b43c380aa2aea1d3c03300aa2a821c2c033070909be02a803304dd0e9602a87d482fb0154019817c874300cc02a85ac873b00cc02a911a871f01540198654871b00cc02a8f0e86e700cc771436180aa2c521a8c0551fcd))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec42480031046298c52381630b3206cc341892d008e1864154822503ee113411d889919de186c1d381250766061a01cc7e9003e20ec53383d907ae0f54400807b14c6000452381630b3206cc341892d14b600e4261875b019a05ac1d28889044a301c6c787088073007c41d8a6707b20f5c179807b14c600045238163078e16640d987bd125a296c04984c3055202cc1128f1f07fe05ac79187c8803f058c1e381e90076010401c801f14ca01ec5318001148e0f1c2cc81b30f7a1a0c49682f307ae0f642e787e91fde296c04984d7098602cc6d180cd023e05547938d8f042e07ca066d06501b21b1c23840b380f6298c0008a47098616640d9892d05523a840fb80b30441010601c801f14ca01ec5318001148e0f1c2cc81b30f7a07a44968041104220d43ab8a6705e60f5c1ec87e914b6024c15481f70442130c75080b383fa080c05981848083007c53283c703d2010201cc01f14ca0f1c0f48039008318a441a83c714ce173c66d8a5e8073291c03d8a63000200e487c83ff0732007c53283c70b3206cc3de81e90d0620843ab883514ce0f5c1ec87e914b6024c21d843d055212843e44039878e07a401c803b906a299a01cc399003e29942ff88210eae0ffc03d8a63148e00042cc8f1f03661ef4341892d07ae0f643f48a5b01260aa43e481f71e460554097401f876220240008047100d000653082b314be29840008a0b02e61e4452e803b02c601ec3418a63125a02b400f83b117562afc30c8497055601043828a350072137c1914041957e0a9c1d8831318b60654041813c803f0004505807b14c600ec0b18a6102e61e4452e89f30e0e316c0568683125a209c1e383d90a1a2094714801f0ae616642a684771b961e04128812b0402232c12c8041087e033200fca47071e04245b3801e82e701ec0008a0b03d2298c0b985990b66291c72089d882e700ec1d886bd14c2058c03d8a63125a2eac403861b0c321d940b981470506368c29a83410fc60c14230816d97b615b201dca6502c600ea0aac5671eea0e9208fc5690d9a08141d2403b8002282c53088450076299c03d8a6303d224b408f83d707b21fa452d8155148e06cc2cc8dcb1d2608840fb888b02da04440c280d101e609142bf84350aae118c8218a3514ba17fc71f821c830b16647938f750ada139421a8147048a0c146c0416d80f6298c2cc892d13b2137c6038eb11eea139421a814701ca034a0aac0011416047c3f48a5b078e01ec0f48a631c82055408483430b220cf410c845306f6325411e8a5c82ab29840008a0b108a00ec533811f0fd2296c0f48e4109be003c1ec83d702aa0904698415580f6298c4ec85b303d224b427f853b044a06141a285bd191615b208fc0011416298401d882714cd005e084859080030bfc03d8a6306a62984341892d003a28840008a65108a1fa452d817f14ce0f5400b8a350b5e10c421d8d811e0e02640b681d90ad1005e00e8a2102fe299c1ea87e914b6211417f807b14c60d4c19281e9125a150c00b86bf1e0e03845ae8a4703660c3c2e586a70bfe18a440d848f02aa3c244f940178a8621140f4807b14c6164c2cc85b310fe1a9c52389d9039e073440f8fad0b1607c400b8182814f047c35f400187620bfc03d8a6306a62eac403861b0c321034053855f055600040ef41139b96117459386e90d76132a058c6bf05fe102c18e80ab022602c40e5841b113505b635f82ff07323fbc205831d0156135c089816d0389094603d8a63148e24b4056825484831e5c52f41e9967207a4533421b8762342417f825083d314dc3d58a5e83a3020c1c74041808a1174020825b104d058e03d835d14c5053e1858e40818b0f4c11240bd80f616ac53140b3864a27cc26f80d106da3f646528a4714ba015c3718b0d016502de41d81c307ce031200ec37d0006299412085cf0792299c505801d0386297a059c1db09950076180839b03a20df412085cf14ce0f24505814f07960f3403d8a6306ba0c745e0892d14b2007420282ef05da02dc4f980b3148e058c05e852d052a28d42578256817b02f43e1416394b201ec53185b504fd02f64968695177205d407d80bc803b2964180839b03a20df412085cf14ce0f24505814f00f6298c1ae8411003a1a24343868b1e31053e03d8a630e32053c4f940b7880a0bbc176816313e500760018a650fd2296412083c914160f2c1e6807b14c60d74180839b063a2f040e8892d14b600746ba81fd040a058c0b68405052a1f24144875b0d86220c3f18de7016e07a20b1ca5900f6298c4968163043609fe13f8a348437387c10d427f94b201ec5318aa70b7212bc4ec4241873601ec531835d08160c0418e816d1e0e2f041c0827f1c010746530837d03a107763e387c50556138c0b5414f8f7a01ec53186ff012629742a38f2d13b102ce2b98a21073601ec531835d14b22a9c68b8c6f0c7a074453080b307920f2c5058293029e10440e486870d16276478c8ea50dfe024c4f9854714b9053e51083cb00f6298c1ae839b14b207445308c6f0ae62a9c176840518c629844968295062a1a52059c07b14c60d74180839b063a2f042498f0708120b9c04388bb029e02cc488414f837e225c180807b14c624b40a782c503ba0dfa0e8c24103a2299a159ca6704831e4c52f41f991da3bea0f6c3ef0f3e07b412081b103f1) (q (ReplayFast.packedGroup 6 0x21fbc5f70001057e0af800087d3189c000415782ae00020aec15d00010f96312800087c719c400043df8cc200021edc65d00010f1632d80008783188c00043b58c4200021d9c61f00010e962688000874719b4000438b898e00021bfc4d300010dee266800082e71f7c0b940538c02014a076c4e501d90cc65bf833086f32c241ed41f383e60c720eec02503b9017e013847080b7016c02f437186ba130a0c2c3c10389059e0c2814882331c740b3405580460152072c11901c903ae0db80ea86df009c23040378cee00da05bc17f016d03ee01280fa85731c8c15c42098e4608221b5c5bd1f590cde59882168147028c0f8433585560fda085c10b008d0c563188240861f0d740e341d783ae07aa186c35d008d06a60d4900a86132e1c10b41e3809a1cc40f142fd8f420f8a179c5f300010b762fe800085ab1c147a242cf87da0cf2161d0e10001078e11e82d503c6344c65242399c820c2c11c82c2859b0d740f542c382020db419f42c18dfe1b8a00dc01b09e10ade00d849c82df006c0b742b380360b02158c01b05b90abe00d8308842b006c10a429780360aba149c01b20ad0a0e00d83348503006c713427f8036431a13ac01b216d09ae00d90e484c7006c888425b803643a212bc01b06f5094e00d884884a3006c4ff4241803629c210bc01b1289080600d837883e3006c50b41ef80362a520f5c01b153507a600d884e83bf006c52041d98036294a0e7c01b13c9071e00d8a86838b006c53e41b380361d220d7c01b1555067e00d82b6830f1acc1294185803608542578424806f11d401b41738d6a1adc227402b8056181c00041718e8201342e58f1a82c72c1413a4155952200ac20b414980362a92099c4cf0db501fe07e807e8257006c3f5412380362a3a034cd1913f5006e3f28069003503a60158000817b18041ef408183de0a5a03dc30102920e0a006c00d1459011e0408a9c80773b7c3aa81af0a2e03a200ec35d1e19001e34681c70da2051a000c00700f6298c1ae801d008e000452c82f7017a29745af8c5b044a22a46b586b3024600ec18181fd03d63f84140403b808e01ec5318123125a000452c82f7017a297462d8d6b0d66325437c8b5f044a00ec09587e3060a096420a816c825724b41a2412585620d22091c047104a01ec53180bd14ba35ac37c835d0a6a000402388231a2e209c10c807b000229640238c5b16be0bdc1e382f307aa132c1a1833b049e327207bc6f90d660d747f08205060a1b3412c841516d502f66b580471046000407b8d17148e02f41ea83d700f6298c52c82f706ba24b45ff81b31b963a4c0fb8221030a222c06880d701e503de02380bd05e6007451083c70076200403d8a6306ba000452c892d01ee27640808fd9068627cc6d38219146a047c31987e914b6080c1fd820319ce250c21d847e81ef15cc02380bd07aa0f5c01d800114b20bdc4968b5f044a08844458c6b0246363c07b40d3875e034c7eb80f6824731ac18a80f7075a3f5a08fc1011ab6164423e862b1a9a0d0c6508133066e023c56f40bd904e011a05ac0b5024502ce3ee8f00808f299c0598a67008e299452f811f0002299c03d8a6314b20074510804714ca297c3c98a610dfe02f41ae8f15125a3fbc26b85f90f861f140c78525074e124c11d82ff1b0102f652f804714ce02f4092807b14c60d7437f8a5f14ca24b408f85f9031e04ac3ef8303060a0bfc5eb86e30dc2282c10c83492042291a095c07b14c600745108a651fde135c1ae892d063602fe1558d81028e0fc435981fd017d049652f8a650732047e00e8a210027004c2fc40bf86821f8a05ec79314c101661828244808f200400080588077000405e8a58803f1b8c37486b908cd001e05f80018076007c0f48001000e27642e08a5f198e17e2003ca0b05fe01ec531801d144200ec00f8e0914ca0f9452f4001807601ec5318001003a288400f87bd03d20fbc05b8a65076239044ec84df0756001a01dc04700762972023c047003e07a471c403b803e011c2de803b03d2318403d8a6303d2007c08f8a0b008e299c5ae8e4113b216cc3ef8125104d011e023800100f6298c4968a3500be04aa023c07b14c600041ae8bab008e2afa02fc5af06ba017c1d78d8101b20c8c3f08303060a15b42b5843b085a05c411b841111420bbc103413d8fbe0c0c1828c5b04f21b82095ca65125a01ec5318683000200ec51a8d6b01270d742618092824b01ec531835d003e038408089d909be3ad4796411f94ce0c9427040938b5e10ec04c80db0ada312c06880ed074900ee00f800103d201ec53186ff0e2e09ac52e40398d962edc7758440803f00e45328d6b007601ec531835d003e000452385991e4200e40d98683125a130c1d28e93091d00ee03d8a630002291c2cc8f23007229943de87e914b6024c3ad87c2807300e4000801f02c6291c7d08a670672316c128403994be000400f816300f6298c52385991f423c840d98683125a17e40c78477000e07145ba401f800200e4532801f1582296a00fc01f00021ef403d80391092298c01d86ff016734bc52e403b8d7a01ec5318a470002007c0b180410f7a00e44248a650b3206cc341803b010a0b9c16687c70f8a3c8c52f80470f4643e452e87810dd2091c21f8cbf0a5d01060cf8262807700e45328bab00722994000801f0f7a) (ReplayFast.packedGroup 6 0x29142d78717129a0d7c8328093083204bc22c81f6802b03b40c28a31007a2a0454c8a450e2e02bc545819b0d663e2c5b5801508ae076c4a6838500b60a22057c0ed030a28c401e8a81153229142d78717129a1a0c36e8161015e286c0c984190a9e4194094835507362f0409782e705320e02057c5af0e2e25341a983071922069420c854f015e3684832817b0fc602d435a837304ee0a2478a41a586a62f840708c91060e16bc4a683b5078a0fdc2c8858b0286114c2e08383070e30ec21c89e9058e0b2429180e70449064e51883c51c8204a41cd8df882c328c401e8a81153229142d7894d06be4194049841906aa058422c83a681272a0454c8a450e2e25344008092830b03b401e8a81153229142d784d1043e1b740c283c7034a064c20c854f08ba1c5c2d790651b4215cc4a68a1b06a60f441e982ff025e036c068887911020dcc07a8f8b065e076c101822e834b061401e8a81148a16bc38b894d0d060d7c52b919517ea419402085ff09e6106418683711d6204bc0688459034a0dcc1d3889f1f16072c18c8410830b00f45408a4503ba061210fca81153229142d78717129a2a2c0cd86b316d600543ae875b1f16115c02d814703b60d0402a8da083bb16bc38b894d032610642a78da120ca077409780db01a20dcc4f48f8b04723aa20eec7170b5e41946d08573129a286c1a980b50d7e0bfc09780db10f20dcc07a8f8b063202aa0c9c3c509dd061601e8a81148a16bc38b894d0d060d7c52b919517ea419474585ff151613cc20c830d06e23ac409780d1034a0dcc44f8f8b0632102c0c981ca81db1fa441383cf043e1344002818505620f541e380ed055e16bc51c8a07047204044f7835d06860bbc1018d7881db0f1c1ec83d7030a0ac434184fb19b60fec41280ed1172193451c822103ea07dc27c841906ba23a421a840900b23602076ccdb07f615cc1588683100211745928509097a0d9c02d80ed054639f40968147074e08941d681dd063512f621d84bd09f2136a284ca770876016c27c809289f715cc1ea83d707b21a0c5078a07087613e41e284ef104a473c25e838e88bb1e9c3d282d10022062c12b8109166d061615883d507ae0f3c1ec83c7003206145128a1f124213dc50e4185830a249451c8a3318b20ed42798a3b0d662c343c0822100b2380a0c2c0191002336c31484fb1496372c62c808711f613cc53b8185022611743ef8bf71b7e25943b544f38f4e1e9427984e089f71a0c21d84f9104a18cc2778b2509ee0e3c25e8a4c89ef10ec2a684f689f3153c45c8419104a419432681f7074e0a243e244f79b9641940fb84f58512111a279c3df002113c622383a70eba110622087c689df0ed4270c7a70f4a0da6008815d07ed0d9e1b3836906a627dc4ee8239141d102614484088833153c21e8e42881314bc1d387c887f70f141da83fb06f60dfc7f7807902be055c20c421fa326134441383c707b247441eb8cdb0fd228fc3418a7b0876087c20484df904a2de42858c3a881315cc34181f511d2102426dc38f1049102653d843b0d06153c15185331876114c45182e181b6278a10fc5af1002294484b8f2b21f2316483281bf11d6187426b8fef081201e2057c35319220c1c1778ea512f2087c2078523058e02bc11241938c96064c5ff40dd8e4a00fc17080dc89a3134409144d9878a0fea268c4d1174d134e216805889a32a3451e8717152624f4341880100b60dc404982a3055a39f426c44cf8a5e3a9218bc3171b4101661818058899b0f2c73241e183c2015c00482ef11fa1f14206876a898f29445428a15098e058a241ce93024910260ab839080030dec253800083c70db40f1440587da06e2171c665090506de53a83cf144506d6204840b05c606ec3ed86ad0a3a10142cd81b7036a1bba264ca99079e28aa22cce7d148a295c22c86471999131e84a8a2a8987316441286391491130631a863914ad066e0cd8a808907120c2c544bd8d662c5a062c3d10189046e385875d0eb624f4074854f0ada41940a380d106e6046a25dccb109761ae412244bb99621b8c370822b04f112ce2e08120895745b4008848f87be0bca203c3a5080e123a090c30b0241129e0ae850c894b1e4c091449d96da071a24ac3a505e5124e0ab83f6891f11841d283db05e511fe1bd82f288e31bfc3e2446982ae0002231cd3f1d7d0fee1da82f285b317fc79483b485a3423c16c833c82bf057c1fb4127908a0b84168833305be049a168c2e105ea0b44093c543108a0d0c19d8257024e158203bc07700e60fea230c3b3078201e2227c15d07be0fda213c4271c1911366c983f688970b741fb84ef0db108d65ce81ed87c6087206ec23d01b906c609d823508fa06b40d88590813f07b40fc4081812a020404f405f8c26036402f856e8887047c0809145074510ce12b833a8863035c1ad8d811846003c0a386c7068215b2217c2b301c231aa1d1c3e307460042214c4631c210f9e41d83e6883f03fc801441b8a06155423488d311b222cc44780f31bb635042f144178fc6153c07442fd85fa07e2018c243006110562828f23094a0e3a206c7c509c61f1a0b9c6530bd2160209ec7dd02e5014e31a805281db1c0409e405d80ba03b2087c027021d01be17f806e853b0c3414e40b787de02da203c07315b110162ec868087f7176431740018bf6))) (q (ReplayFast.packedGroup 6 0x1acc2a781290fc5029e07680a681df00e40608a3115020054021800f019616f450d830717c203840778a8b0d662dac229858f191a0f12077c45101db1e9c18540c180720054021800f050a16f45ea88250c66029c62f828e814f04c42284061847227e201cc0150086003c06580c10d060584030894d1502153c0538a8b0d6603b45b58453114627a42d9802f181a03bc20c82d30f861f143048fd707fe00e2077c54f005e3034304817c81db01845408043001e029c5458a1b030e0582053c0611502253400a8043001e032c06080ed14060bc45fb850101dd0186021800f02c2005406580c10ae6122c3418e7d055a316c110886b11aa029c09e806114ee209c00f83c704320cec1a180e10202277412b85b301ae093c7984061864a2c9462d8e7d055a07dc4728221115a08942458683104a153c0c986b300c233ca0c9c54f0c6623542b9846b03260bec2468e410d8a036c4ef413d827a05365c28a0e827b2c9462d8e7d055a07dc4728221115a209c1ea91cf0d6633cc2a7806180c601843f140a78086003c0538c7308b9029e0078015027a35c4507863307aa029a09ec0150086003c060816118b60ab42b9848b104a209c1ea891d0335030654c80c10992209a065c5bd0dea06bc23c834e8183003c021801502c2032c73e80c0819706bc076801a8183010c00781610a9e29ec2b9801509162094319864f104e3f441eb8221115a235471c8a850d662dac65387e304e2236c0bd409b8406032a020c40f11ba102a007c0c1061a003c060804715022a643858a570b320d7c00a868300820aa404d875d0eb602bc0a68ea5140604f454586b31619053628185051ccd04f60238a99129a078c077c02f13d102be51880470b3225341938a1b1e4214e40b5889b04be2f12020c04301822a040078a311532295c00a80af031e0bc454586b3008102be023870b0b32253424586831b06024e278875b088d018e0fb81e500c602ba020c1291c05003e060830d01822a0454c8a5706be010c00a800f1436024c54582b7008e1c2c52b849b0d662c344a6848b0d0601041738bbb075e087a049c04715321c2c2cc894d002a122c341809303ba106407784f109fe191c04d8e6701c2140c3d38ea50022280c1f68b3681df063c178400f808603045408a5706be04bc1be804715321c2c2cc894d002a122c34180930cfe10640ee84f10c8e0aa404d8e670eba0a24077850708be04f44488237029a07f400783e10bc5077604980470c1203647934041808e295c2cc835f129a380c749804117b64652097caaf1515030609780c103b72f5400640c1825e005423680c1035e438c1848bd50672316462d8dcb03b6289a030c17b00c2133a060d0e309161a0c5ea8339104a209c2cc8a2b124219441eb870b03ee219c47284f500c214bc75287c713da012c20180d5018104be09781dd03b106161ad827f06b206140e741dd838a010c62c8093035e085c62c809303ba071a10fc40d0881079611281f702d60a2421e8c6483bb0ce462c8c5b1b96076e11288b304421acc2a68e930fc6049402c843509ba10820c2c1e304a104be0218801025e061449a8a4b06ba316404981af017e29da0d2c4e709d22fc205fc5990f020ce42a68dcb18b6089411080590fc6360435d844704b212346c784e9017d06160978043002a122c0c2835d12521c2c412882718b614d41ec83d5033629340cc904b0106132c101810f1bd1066e1b8870b0dba024c2a78e7d044a07d411088d908d6064c3ef82fb1b021234068816b0d8a18142b741938a9e1f8c02c843508421b342ed8486830b0054245868306120ce42a685990e16372c62d81f70442239427a806120ca14bc21a87c30d8201643f1417b83ca08b2097c043128229ec528909718b20ce404981af150a1acc3708c5b0905041e1ed80108087010c48940cd84de0c72060c28517aa078c4e94043952600540668043035e03040918b25151a29e45418c5d170a114c509802f11462782017c75b0eba16cc01784310fc23032060c015019a010c2458a8d0246041c12781af20e615cc53c8a831592412c0fe80c10d9231741698b85086a119c11688b111b1010e2de847901da006c083812306ba2a3453c89fb0eba1d6c177820304ba010c752851f096a10ac3668f390d6e1ad402a410780362a34091835d14f227ec5ee83711dee080c4a884350fbe1adc02a831e81db11e42de8e390be21cc4333830b06ee16348c8810705b623cc1cb40cd949e2a4c341801501da048c1ae8a8d14f2048c184854d0b321d743ad80cd1b96316c19c82f881db048c0768a92808310d42cc830500b20dbc11080411e4103b65278a8d091629e438585990a9a1f143e1833905ce3c8c15484a0815f239420440158fd2005402381df042e134415881c5015e04bc1e3828107b20f3c1eb800d19b60fec07681c70a9e2db4181830504f22daa0b0c3b507f60f141fb849507760a2c0ae8ed9002104be00a80b481db11743d28292816b209c02340af802a07140f7804703be13440ec80af079e003405a8c59012502be00a81df03b207140f780af016b116c0e340af802a134402381d904b63bf4049c3b509e500563f48185002a0c9c076803d15022a6452285af0e2e25343418093032610642a78da120ca04a409780d106e63232049ca3107960f3401e8a811532) (q (ReplayFast.packedGroup 6 0xc24494405d8b56007a00bc02f14f62504034800f02de2f54515805d06ba11bc00b82b106ca28fc21d82f70a6a209c26f83c707ae110c112834505c1005e23c87a70f4a32b41d18017002101760b7827d104900be3f4800f02de29bc498806914d2209c41281b707aa18cc506808900ba00bc08f89da80bb3e4402e89f5205a28da044c827078e336c412863307b2316c3858931154e292426184f71b96024c0b2807907ca138202ec70b0b5e10ec6658bb710da1f743ef86b70d6a05d400e80db00aa034402e406980d2048a03dc00f14d901a63f4800f02de0d745368a790b562a3449e801f8e160dc462d82f716be14d411282c5068a37c2007c00f00f6007c03487e9038a1e44044800d06020e6c0508d1904a208e473181ce814300340e386b301f20762044c00f003e011c03487910fd21dbc03d88450f2e02844108fef0a8202bc04480bf0a1902be42288211fde1504087830b1c8203b4356900b035212e40d38265067a09843ed40a1801e01a43b780ae811307643b780ef0f22071c422882107323fbc2a080890a1a063c05a85cb014102d60e78e6303b2192410b8305060620b41eb8106811306f40ef40698246007e03d87e9003e2a0403485990b66022452b89e9146208e42e8406980d2007c00787e91502042c186894d0ede01ec42287bd1002032c51881290736360c68c8df9003a280c28a82391516295c05a81a507e5032e0078069003e0c343f48a81021625343b788450f7a20041be879101de2a2c2a7841901ea1acc05a83f3053600747ba82050c522bfc3668821148a10ac21a85671fde150c02c84fd112a12fc7aa40b58d661b2c364817d08f609bc18285ff1e5e0c7200fc01f00c2022600780690ede0224057c629103e00ee145803a81131dbc2c988450111007e007807b00d202bc00f806197aa001200fc35d01de1fa40308c5b055a39f411088d50ede1e5c4228827078e336c31488211fde02d474180cf01da1434288848b18b2007c2e58219086502d62a084d70732316c1568e7d03ee22e42a780f5028e02d40658c591495032e18582390d5a27740dd80d7179a0c8a05ac2251d2603da030c7e901de153c3b7884514ee0c3c7498419104e03d405a83c710420e647f780cb13be018406780ed0a1a172c28840cb81ae3f5c081832280c3093c03089df149a0db423140af801e1e44034408990423fbc1de85411d3a1ac40e6850c80d32a4c3f480af011201a42a7907305221f8a057c06900f6003c05780cb0726043e2de810e819701ec00780af06ba022403480cb0b2616bc51e810f893221142a1836b00220fac08786b1024e2b1c40e8ca8821f18a440f84a881970ab42a790730fc61a0c53c8a8308320c1407a808318b605f417c81bf1eea315c44f84c4815f0d74034866f011201a4007854f0196150c83987e3164a0c0c1828a79015e427400782ad0a9e01ec4228419016a20841cc81b507ae293c54181078692333a07ac54f0c12378a065ca4f0c922a8a05ac5ff0c520b642b4829b086a0152057c757158e1b2c364816500e1022603d800f108a0ed405783c507ee39046cb86ad0a8202d41da8845011241b2057c0af016b0ed48a1863307ee00140a183cf1c0102be1da800f00d201ec4228089016a20847f780cb01da0e6405740ed8366033a065c3b5108a02244108fef0a8202d406583db024e0042057c54101da0d742a080ae81db0ccc06582f507b61eea057c0af078e03b43198aa281db0fdc179838b22b902be4148455081501a603d800f015e03b407a815b020e29e40348a28820f089c1ae82af020e28944ee839b1751041e2a78bd5143a3e644e940f5801e01ec07a80ed908a02bc1da812f01da00141cd846d05ca27ea076c3b50e5608f4379821d084e123a057c827078e02bc076810704ae1e6c16841078426062a057c0af01eb316452740ed847a3d6410e40af816a0872044c0b5076a2b1c40e81570306041c1fb407b801e02240238281015e1fa40f882ff04fe1e440e380ed001a0e6c0878c9117c23d8c03d822b04d60e0477e8c79029603d414f8b031119043e0f882ff021e0f7c28640ed838a1acc17f8c8d01dd02be0918089801e022407680af0fd204c450d8a8b030e2a02098c00f011203b48f185a3015e21143cb830b170a283c48e8a110a9e1be435988270fc60f1c1ec83d70106336c110862900b22c8421a8a070d9a16bc18b412f993212da057c845076a0f1426c83f716421f0409885910b821df2044c7e923c609fc34180ed01120c9c64285a315020d7c52b8a1b15163c1c35f810b0d6616641cf80ae821f1dbc42283b510421134002408981da02245408a57025e286a077c76f108a0ed4000906c8113003c8f1876f108a209c1e38cdb0c5220847f7800107aa0222076c00f0f22478a065c6a70d5a37641fb40bf908a164c13181cd10fe1ac440f8cdc816b0ed4227400f8fd2003a053cfd907d6053a02bc14b00ad010e37f80be80730bfc2cc893f08021aec1df8244802b0d6c1ac81cf04720942007c039008e0054021800f016a076c0e280a7038e07bc06581610a9e2db4359830301da043c61440ed864a33cc18180c1855a39f462d84ca816b00e414080b480730d7401c406180c2277a01cc0150086003c06585bd0072030454080ef014e2a2c5b5845301da04c61e2858881db) (ReplayFast.packedGroup 6 0x3d42a781af00a6180401a824d1b1e15a40388bc1003e0074014401f8a9e18042b48435083203d445c8059003e225446f86370185014e2a7806314dd008e00b8325001e000407486dd00a6015c534803501ae277412680231496089c68a40578002005c00787990f46015a031c371005303d40148e930fc60c141b7816c80af014c07480f5083222e436e8325151a0dc40a38a6d0c02359401a824d1b1e15a4137802306e6022c5278da713c1014e411806b06bd005e007800101d2005c0298593042a0524212806f05fe153c2d58a690fc61acc5358479083e1632029c79306ba03a419b87a30a9e014c53482bd141e29ec53b8601049a09b409b8d8f0442100413987e280a7153c74980290fc60bfc5068a150c020dc41d4402d94d2014c52540298fbe106400e8e930d6a0154059831e802f003c05c800101d2003c8ea8a790a9e1f8c35b86b514da106400e80550069003e000800f002e070c0914017800203a4007854f038a07c417f80170f46127200bc123001f000400781c3016e28a4180801720e6105a007c0011076208c016800f0b2600a403182e306be166450f81991a5900a60078593000220ec171909d001f00b4000835d01d2208c0148793035e2c940318c8500d23fe41e38c8d001e283c53b8a2515ce3c1c5e080571c01003e359800f150901a60d78b2506be131c3f18199001e283c53b8cf902c5003e35b86b50d662844513839b0792003c648406390761eac29b86850bf100a6016800101d241cc0148c85191900a600080631ff20f1c332802d06ba03a40148465035e13fc28d8b2501ea47545468a1314f22a0c1b8832d02b2079407080e70b1e17044f04063805a41cc000868301d2208c1af806302fe2fba031c1af164a03d45468a1314f2293c5418e8b0cfe05645828062805b000441d83e703a605e4016859300d2199411f8799028a0fe422880ea80d300b400085990f46293a016c0010f46074c51483e7078e1e641ae8a79073632140168a13151a046c066869e805b0e6c6428683151a1c2c19b831d142603641b880b0805320e403e40238c0215a42b58635208202a4712819717e6091c20d401783aa0f9a007c307099a25e41c1814b04ed00060078001002e09046568046803f363c01440178046005c00f800f005a1e443f48167007b3a0c59285ab14d227d404d8a6a805b003c0118001002e01a43f48a751aca27a42a786010ad200d406880f5049a2534540803d083209bc21a8bc1146200b4014c54f0ad210d47498269005100b653a835d006a03444a68633098218dc01384af151600b45014069801e005c00080230fd232b44988a69055a153c74980f500f6363c2b5856906de09bc21a801d178209145e1889500d200a203dc07b079e38042ee8d0280f7288c4128069883203d42a78e93055a24c4319864d0c9229240138a6b18b604b411280f7028d008e3f48001002e007c0078801004609040238c3903e1008e13f87bd0046253453a8a811436099c2a780350c02042c17f80d901a207cc2b48071075a10f41f9814706e61b2a011c8250c7212c2000c7e90001001e321864506a2021a000c01f002e001c034802300020034681804680d3001c02382811052008e0038047003e005c319802303b6129c7f78b5500d1008e3198022800f005c00f800700021ef4007880100f6253453a8a8104ce28c4085879115160d7486e8129003a36041cd831d1bf203440be83f31a460d7c04c84af148901ee00b801f000e209c00083cf00090006253807b07ca000203dc4ad1fde0e441ca83ed0516004403c83a507d211a2034c02307ee0fa403c4007801e001c037826707aa01a2037c5ab141901a60078007104e099a003c01f002e003c03d8a751502286c0348a8b0d660d4c085894d0f7a200417f80931fc22c7c29a87e300de05f41a2834107e6138c0628f73000d01be1a982ff065608a4573832d026e01bc7f080930d662c7c3f1817d068a02641f98bb911120e840e040878c8619140df8087111a230402081c90d0e38742b5407b80d2003c1ae833709620bdc41391cf07ae0f545af8221044a283c04986f90d6614d41a282c50fc608141a5805880d3007c3c880168077183c08640298a9e00a200fc7e90246007c54940298ad600a473b402f83da009a00fc01f104900966d28e03017603ca00fca7900f6007c1ae893d15061be4012401f803e18cc00b800f17aa472c5148027823e0a94159401fa21601ea00bc00f02de209400b800f048201a40b786330c722f540068023003e0fa4249401f9fde01a44a7801e80470f9423f401f807601e200bc7e9002e06bc007816f10020d745928023004e007c41286450c8616ac049882718b601740174093831a37c202ec60f0a563c62017c2d7074e45dc1d682b4803f2004007816f002e0d7401181af004e16ac592801e804f008c0d78b2514f62a1441280258d6616ac3708535104e316c150834501ee37c46918346804706bc5928a6f14d629a462d85350d66412c4138083104a010c24d83d907aa0e3c0f280c101b2027200bc7e9005e01a4007816f004a005c5ea8a25195a053401187a70745008e08f842f13b9005e0178017001e05bc385835d00460d7402e4025801e05bc0178017004a41a44124025801e05bc1ae80928047009c01180251e71024e2d5801f0113)))) (q (q (ReplayFast.packedGroup 6 0xfac16f8342818b227400e409783ce11d40088797113a00a2046c929022d0206010811680c301f40378003005a007202fc2cb015d013e4b6809a805b2274042401d806a007438f800700c200b402f821d07be0574027844f05ba17fc1e0808d019e20243bf86db07320202027c15d07be025c01a8543089e0ecc1e084610efe0b74062804f0f22082426a40c58e3e083c3c88c7b0db5017e38f821d07be057402f844f05ba0f04046877f0db60314040c7910101017e0e6815d07be025c2a185cb05721aa41d9879109aa0b72016c71f078a00b411a821d02ba1e44225402d8e3e1e6c1e2802d0f3a00440ae844f05ba0f04230808d0efe14c200ec007006a018400e8047170a07c40918023894e101c3cb82930046004200ec061000e00d400e809b129a0ec402f8a5708ee2eac40385ff0c362a4c3ab86bd0f7a101c2558797092e0dec1bf801105363e241ef8079078e10740af405f800e0f1404d8bab0bfe0fdc2538a92803b001c01a801d00be00a434186bd0f7a0ec404480ad157e2eac62d848509d2293c24b80d51b963054088848080bf00740148007003a00d435e87bd00be0f148e58e41015a0abc0108bab157e186406ac9e1017f125c155819c80bf001c00e91cb00be2eaa00ec061000e00d420387970022007404f8bab0bfe113a00ec007006a018420387970022063c05f84a70d061ef400e80b5011603840668dcb18b606fc0fa81f711d623a443380d5013203cc3828f6f0aa236fc2998491085a0f0c07280b1020a029206ac0cd000e00d43b684070f2e0044253873501aa02dc08283ed01724734215813281ab122c0668683049e030c02580a5019e02e406a84e50c3900763cb840700390416256801107be073407e8404803b00441ef8bab0bfe0072061c54302e102fe20384a7078a0fdc16e846106fe0a2c286904f00cd0186030807d820a026a017cdcb100e009e30d839d05560a9c60a819d032a316c240400781f2009c04e889d004e02741d88a751262001c5d588070c36000c2588827144612141eb802f1492372c12a81f7182a226419881ca804f009c656807c804f009c03ece370135009e71b802717c6022a013c0071c6e01bc3ce83a3004e015e0758826800f03e4083800715e200d435e87bd017e29ac04e8931144627d41d88c4d0e0e202450686190c36181c55f8c5b090a29b424b807d03fe0c4c524819d0106015a05fc0071c6e02fc656810b016e00a403ec4a700f902de07580c280fb12b403e80b6800f03e4003810789da026a003c107000e29ac04e83b1021a12c462d848514da02745d586070c3618642ff83b1100e24c401a86bd0f7a129c3ca8497095a02dc18982ab003a29241c48e03091a18cc2bc8303069104360b384b0800f041c2d58e37013e00a43de810b195a093c2538795000d042e0608824800f316c65680b50ae602dc07580b110520bfc19580070d7d02de256801f002202dc1f68390820f041c0db8826820f38dc03740d98f52119409f80d880ef000c0574001800201da081c001059903e6000819e81ef00040aa40f380023f72077c001031103b6000844481d700040a040e780020a72070c001223103660008296819f000466b40cd8002075a065c0010a7d031600082868187000414140c1800241f205fc001214102ee0008274817300048b340b7800233aa05ac001129102ce00082528163000450c40af800207aa054c00103d1029600089e68143000454b409f80022a2204ec00114e5026e0008a9e81330004521408b80022952043c001140102160008a2e80fb0e8c1d282dc80e308f403882f080f71d7c305880480e3057408483e307da12e40dc406f800243aa036c3d5043501a60428ecd043d017e2ff8607078a38b402f406386c616bc0568c13181a036c3f1842d06060c1402c823702ee0edc198880680bf0f142de85430d52365c1fb40578a9a1f8c1828303127e049421b8f6880a701b412a403d9b960e7201dc337022d00d6000812a805b0f1471c402980022a42011c44f1d4e118200fc3a3003b12541b4401b8b5e28fa00bc221044a09140b586051b1d004e18183010fbe2c14092822104761b9c4568d4f02f5003e1548446801306941f883ad0c2d00063f48001001e002400984a50482052410a81c5002e071c12085a903be052410a8217003612bc04d82508037071c35980e90a9e24dc0f8401783de16a40ef80e90a9e071410b806b030a06440f8825100360bfc101895100be259418f848d028e159424440138012000425280090002004c07481c5001e090400b81c70d6618042a7856b06221f8a009c00101d200240e2800f0482005c0f781c70c02153c10b849b01ea10646c7856902ee01c421a805902460c6c1cc839b0026003200bc00100121e8c0914009801e000400b80090292059c68a803c80130004007835d0046005c00e80090f2629e2004c0e9117203d45348a77049a18046c7854f0ad229ec0d7826d001200a400f40098d721aec00488cf1c420fd421f402981d235944ee86010a9e0c9441187e31a5a0aec5128bd707de08ec7ec849e803f153c53486010ad203d4525802d0c6a2d945f98d2d007611cc2f0401d801e0d740118017000203a400e800101d203d445c854f0f260bf40fc8c7d013e18cc3f1830117860c146f98a270c020ca421480a4803b) (q (ReplayFast.packedGroup 6 0x5e0578bab113a048c2ff83c500be007a00ac001002a09fc01a86bd002e026c5458a99129a286c37f83b105fe02ac34f8cd31c662afc09b875f02ee05ac65888a5044a081c11180c71d49005e00b801500ae43dc1d8827f0dfe1efc413882510120f541eb86190c3624740bb816b068e2afc452834d0dc23a9419a8e9e802f008400ac0070002005c04d830d15162a644a6803515821bfc1d88809000617fc7198abf14621d5c549875f0c0e186c203817709560dfc00f8a570f02005402c8e2907f9007e1e28061003e057c1068d0a802f001c00080350d7a005c05a8103013e0284412802d0086022a016c0010142209c31983c70dfe1a0c2b9802d014a04042e083431676163a016c0010142040c41383d703461bfc2d980d70096013401682ed075a11c41558322809b16cc0d18415081a1f0c1ff84e71349012e6c080f50fbe0742016c1a3016a01940b588fd044a1dac0b4401786ba005c0258e33005a24e4526827b0079012e00386830002250452883b11b9611dc5d588070c360e7419c8c5b182a0aac0fb819d1f29005e00b804b1c6600b449c89f9104e09ec1778719071a2de43e3402d9c661bfc41383b117562afc5bf84e9071a02b45bc80831d4a00b2025c24f002e00d435e8007000638cc0258939144e0ec413d80ad014e455c0bb89df06062294103819c809738cc12786ff104e0ec45d58abf16fe13a41c680ad010600b607d8e9e802f00044a080350d7a001c056889d17562afc00b8619017e278a003c0f9000205bc0038057170a16da010c00108dd001e003835d000205bc10a8021005a012c04e80ed01420bdc62d8ea51f22024c62b82948097093c68e870704ae08541ae802100e62afc7198827104a1d7c1e3833b04320b0437487df19a6316c1a3402d842a0d74000802102de00b404e809f01da028405282f718b62d7c07786590dfe024c0fb805d10ce0fd4025402d9a3a08541ae802100e62afc71986ff0ebe00b44ed8e09073a1f7c041402d904e20940d18c5b0099001e003811106ba00040b7802d016a027404f80a1010e1bfc41388250b5601741eb83d90c8608940fb809302a2014a016c02d157e01cc719875f1c6e24c475288250a0a0e72016ce3713e9001e192800102de093c034802d0916042c71b800680e7000471b8a6e806700040198a50805b00040b7802d00e600041ee803300ea01ec83d882480f705cc62d811280eb2f8c51b40339c66292449483b918b60bdc019407380022a1413e8a3f23022942034c001051a05ba030c3c50585017e1bf82f280a70de4175816a807718cc0af401b807606ac00d404f9672013a028c7a7003d013e23c872317d609242c8404d9c660ee4019cb5f044a18540b540239cfa01ec019401d89ce0fc200bc3c51c8100560d08177114e016470186bb00aa081c18f40119c6609ec056816a800f00045538089015a29245378315071238cc0348052800300040038791024500060038001003a005400381d9002e000413f835904a200d4008812303be165c10b80af0f7a000c08b8023001900b655380c10116027c16a8098802b000413f8017000e005200ec35b039d005e07c800786ba0006000879301ed000600e8081000200b400e8007011603ac77e40078f7a00ec5c280a2800300b4000801d006a01840038263002e013412b80811dfa0f1c231404d8a9e006611e893b0c5621c41a140178a9e07640458c1d13ad001e0308001005a00d400e8007009a020402087bd0032005c62c808c809b150c2e587910572087407e83ed194204ea016c0070002007410e804d009e00b412b8667019e38e415787bd0042014408b809a80a3209c08b80ea809f00d40038001043a01343338e39005a01440278201041602543c8805f08fa02440d8405f9f1e023c2ce80c901be06040738c730371013e1f6803e805b00d40038001003a0874026871f0cce38e4027805f005a025c5ce825700ea01cc3ab8abf0946029203ac28502120cfa039c09704ae086415f8073190a092a039c10904860cf488680df00ea01cc22482110db5017e02f800c812f013c14285e5104d013604a879b0965000600e800100832274057400180020074040889d002f316404540118186146c0f34001803a02040008011031e018400e8007113a02d404c854f0b5e0a8c07a8e7d18b604b41108899117a051c1d68017014a17040208499016d005e06d84d31cc5000600e8097000e00d439a85430022018400e80c50002013406980b68003153c05a85bd031e000424c80a5016216cc60682ff0c123cb43f18401075a1aec73e8c5b002d034e12b80cf82120b3a026c66701a500062de8667039a03fc02686a90002033a069c0ff16b9033e09a91e70271004600e80110103227404d40118102004400e80070d06227405a8099010e316c156812d113216bc15180f5028e0eb417481ff0822243c0e54081803a025c008857300c200740038081016a02643828e7d18b60ab40968221113222f44458041014a16ec067832501a6153c15180db028e10b41d680591e59033e15680b501d602c435f80e30975010612786830f7a044405380eb0162010417f8d81039502063de80cf055e0202067c7bd014e00ec2d78b85140d004600e80110a1a00a42868356812f227404f4011800e007404b8061018a02dc08086a30022) (ReplayFast.packedGroup 5 0xeb40b582a30c0a3034024401586ba00040058003055a028462d8e7d03ee219c1928007006a01bc011808705de1b7411088ad0462004c07a88990822013c04c80bd2339004e2d785b30091002e00180010142001c01a806f0046021c177800b0132004c052825701ae04745c18118800b01ac04d4003876220240158001157e1d5c1d888090bfe00140018007016605bc44e8a1b15260bfc17887a51bf20f7c0e684ab1c7e13ac35640058036001400e80148037006c00183b1101200ac2ff8007000200bc549860700a1006e016801b00060ec41ae80350d7a001c36e8809003a17fc71b806d0066284a00dc003076200d40038001142a008417f8a990642006c074403389e612c2017ca99129a286c1b08a308043208c0018020805b000c14240278f4603da011c93b0c5600fa001c89d000500761d8835d101218347198b7f090a316c011400587620d74000894114a211dc616802f1755000e00280e90762001c00088090bfe000c00a816f09e62a4a00ac0e900060d7400a8e330762202455f84e916fe17fc003839d1b9600cc2798a4e80070d7400a8e330762202455f84e916fe000c03e803d143d005600083b106ba202455f84e916fe2a645288c2d1b96009a002c0e9000e0ec41ae803500062dfc00280150026095c06782f1152604544f0800b06ea0eac51e87df00c500560748007000201c406e4013823e110c1f583a28017001c0278034800f001c0748041001609fc00380e9002a02d404f80b10a9e0bfc09b8013019a022c58280f100720882009c007001609fc01a8015013e000405080e90a9e00a435e80b105fe10043f18013073602143d580d9003a0a8c3028099181a16f405280370241007600a80070002002c13f80350d7a027c05080b105fe03a42a784010fc6004c1d686bb1b021bfc05a83f100aa05dc59788a517ee081a009c2ff0dfe02d434f831d01a208cc0f0400b80160054057400b800e03a400080350d7a005405a809f01421bfc014800b019a022c58280f500260e641cd83ad010a0fbc65585f900fe063c05c801d088d004e00080150142001c04f80e90016033407a808b160a1bfc014835d006a02d435e8325104617e40c7844700121f7c5eb80128017001c00a8001005200d40058545015219940168399073602141f783911d361ea42fc8153035a0a2c3a980670b16164403c84230d4a1a8427e402d800e000400a80a1013e1bfc0148545015217e4810810904320b0437487df08a63cb42c685c10149007e0fd80e8802b001c44e80e8800f005400080bb000e01dc0068017002a02bc00081ef008e00460ec82170022316c19c8dcb0449))) (q (ReplayFast.packedGroup 3 0xc1ae8001000a022c06680e1014202d401a80070dba0ce46e58c5b00de08840df8225111622b444f8019010e0bbc118800b00b60114009816b034a14a4633401386720eb40ff84111d3e00940e5400b800e00d4001800501c2022c066806f0032316c19c8dcb0442233443586bd0132316402487230222032c75882570bfe1394018843f082600ec5f940058006001404d80070f4600a2002c003000a2e1405840058006000405080070026002c00240138e321c5c043902d0131002e19280030002028405a835d006a001c36e8c5b00de008c04382ef001639f4156854f03ee08941108867115a08c400980f5002a) (q (ReplayFast.packedGroup 2 0x2eac00b86110481000e00380030026000c00080a100121c640438005011603340708035001602c400a893e8017001c00c806e80130d740018001000a022c00580b105fe36047af80cd01c2028405a80350d7a002400740159ebe001c36e8dcb18b638bc7b582208017000c003800b0027009c04d400b864a) (ReplayFast.packedGroup 1 0x602bc1d88001003e011a000c003015e0014000801103dd00160018035000e00140064007800601da002c003015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h26 h32 h42 h53 h58 h59 h61 h64 h96 h119 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3158,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z4046,Z858,Z858⟩,(R u32 Z1590 32),(R u42 Z2330 42)⟩,⟨⟨(R u7 Z295 7),Z3386,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4152,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1794,Z2434⟩,⟨⟨Z510,Z3854,Z510,Z510⟩,(R u57 (R u26 Z1223 26) 57),(R u7 Z1962 7),Z2653⟩,⟨⟨(R u70 Z670 70),(R Z3970 u53 53),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2195 u59 59) u171 171),Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3208 u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z4081,Z905,Z905⟩,(R Z1661 u161 161),Z2358⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3488,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1067 6),Z1831,Z2473⟩,⟨⟨(R Z553 u140 140),Z3911,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z2012,Z2675⟩,⟨⟨(R u7 Z704 7),Z3988,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1485 32),Z2230,(R u119 Z2841 119)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3298,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z4110,Z937,Z937⟩,Z1720,Z2389⟩,⟨⟨(R u65 Z396 65),Z3550,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1110,(R (R Z1875 u5 5) u53 53),Z2547⟩,⟨⟨Z579,Z3931,Z579,Z579⟩,(R Z1373 u123 123),Z2051,Z2692⟩,⟨⟨(R u32 Z749 32),Z4008,(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R Z1529 u90 90) u96 96),Z2256,Z2875⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3325,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z982,Z4136,Z982,Z982⟩,Z1758,Z2412⟩,⟨⟨Z474,Z3666,Z474,Z474⟩,(R u119 (R u71 Z1156 71) 119),(R u6 Z1920 6),(R (R (R Z2615 u55 55) u59 59) u179 179)⟩,⟨⟨(R Z627 u69 69),Z3950,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u26 Z1390 26),(R u42 Z2126 42),Z2768⟩,⟨⟨(R u1 Z802 1),(R Z4027 u53 53),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1549,(R (R Z2297 u61 61) u173 173),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z4067,Z872,Z872⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R u42 Z2336 42)⟩,⟨⟨(R u71 Z301 71),Z3424,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z4156,Z1037,Z1037⟩,Z1798,Z2442⟩,⟨⟨Z519,Z3896,Z519,Z519⟩,(R u57 Z1231 57),(R u7 Z1973 7),Z2657⟩,⟨⟨(R u70 Z677 70),Z3974,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,(R (R Z2217 u105 105) u123 123),Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,(R Z4085 u53 53),Z913,Z913⟩,(R (R Z1687 u105 105) u113 113),Z2369⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3498,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1074 6),Z1837,Z2483⟩,⟨⟨Z560,Z3919,Z560,Z560⟩,Z1339,Z2023,Z2679⟩,⟨⟨(R u71 Z720 71),Z3996,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R u42 Z2234 42),(R u119 Z2846 119)⟩⟩,⟨⟨⟨Z163,(R Z3312 u96 96),Z163,Z163⟩,⟨Z947,Z4124,Z947,Z947⟩,(R Z1741 u106 106),Z2394⟩,⟨⟨Z421,Z3632,Z421,Z421⟩,(R u7 Z1122 7),Z1883,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z596,Z3935,Z596,Z596⟩,(R u26 Z1377 26),Z2061,Z2697⟩,⟨⟨(R u32 Z758 32),Z4012,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1535 32),Z2266,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3352,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z991,Z4140,Z991,Z991⟩,Z1769,Z2416⟩,⟨⟨Z481,Z3696,Z481,Z481⟩,(R u32 Z1174 32),(R u6 Z1925 6),(R (R (R Z2619 u55 55) u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),Z3956,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1394 32),(R (R (R u42 Z2138 42) u58 58) u170 170),(R Z2777 u53 53)⟩,⟨⟨(R u1 Z811 1),Z4031,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1560,(R (R Z2302 u61 61) u173 173),(R u122 (R u121 Z2977 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 Z3195 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z892 u90 90),Z4071,(R Z892 u90 90),(R Z892 u90 90)⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),(R u42 Z2341 42)⟩,⟨⟨(R u71 Z309 71),Z3441,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,(R Z4160 u53 53),Z1045,Z1045⟩,(R Z1820 u164 164),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z527,Z3901,Z527,Z527⟩,(R u26 Z1272 26),(R u119 (R u71 Z1994 71) 119),Z2661⟩,⟨⟨(R u7 Z688 7),Z3978,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2222 u105 105) u123 123),(R u119 Z2833 119)⟩⟩,⟨⟨⟨Z88,(R u119 Z3246 119),Z88,Z88⟩,⟨Z924,Z4089,Z924,Z924⟩,(R u42 Z1698 42),(R Z2381 u106 106)⟩,⟨⟨(R u1 Z370 1),Z3506,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1089 70),Z1845,Z2487⟩,⟨⟨Z567,Z3923,Z567,Z567⟩,(R (R Z1347 u59 59) u155 155),Z2034,Z2683⟩,⟨⟨(R u71 Z727 71),Z4000,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 (R u26 Z1494 26) 32),(R u42 Z2238 42),(R u119 Z2853 119)⟩⟩,⟨⟨⟨Z189,Z3317,Z189,Z189⟩,⟨Z952,Z4128,Z952,Z952⟩,(R Z1745 u106 106),Z2399⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3642,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u71 Z1142 71),Z1892,(R u122 Z2578 122)⟩,⟨⟨(R Z604 u5 5),Z3940,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1381 32),(R u57 (R u42 Z2072 42) 57),Z2736⟩,⟨⟨(R Z786 u96 96),Z4017,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1539 32),(R Z2270 u106 106),(R u119 Z2892 119)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3373,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z4144,Z999,Z999⟩,Z1774,Z2421⟩,⟨⟨Z493,Z3752,Z493,Z493⟩,Z1186,(R u70 Z1944 70),(R u119 Z2639 119)⟩,⟨⟨(R u6 Z648 6),Z3962,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1411,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2783⟩,⟨⟨(R u65 Z830 65),Z4038,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1575,Z2317,(R u122 Z3090 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3200,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4075,Z898,Z898⟩,(R u1 Z1650 1),(R u42 Z2346 42)⟩,⟨⟨(R u71 Z313 71),Z3469,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1056 u69 69),Z4164,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1825 u164 164),Z2467⟩,⟨⟨Z537,Z3905,Z537,Z537⟩,(R u26 Z1286 26),(R u71 Z2002 71),Z2665⟩,⟨⟨(R u7 Z697 7),Z3982,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,(R u42 Z2226 42),(R u119 Z2837 119)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3292,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z4106,Z929,Z929⟩,Z1705,Z2385⟩,⟨⟨(R u1 Z379 1),Z3522,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1100 70),Z1849,(R u57 Z2502 57)⟩,⟨⟨Z575,Z3927,Z575,Z575⟩,Z1365,Z2043,Z2687⟩,⟨⟨Z735,Z4004,Z735,Z735⟩,(R u26 Z1500 26),Z2242,(R u119 Z2857 119)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3321,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u148 148),Z4132,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1751,Z2408⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3651,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u71 Z1150 71),(R u6 Z1909 6),Z2583⟩,⟨⟨Z618,Z3944,Z618,Z618⟩,(R u32 (R u26 Z1386 26) 32),(R u57 Z2080 57),Z2764⟩,⟨⟨Z792,Z4023,Z792,Z792⟩,(R u32 Z1544 32),Z2276,Z2905⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3380,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,(R Z4148 u53 53),Z1003,Z1003⟩,Z1780,Z2427⟩,⟨⟨Z503,Z3810,Z503,Z503⟩,(R Z1210 u96 96),(R u70 Z1950 70),Z2649⟩,⟨⟨(R u70 Z661 70),Z3966,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1424 u90 90) u96 96),(R (R Z2191 u59 59) u171 171),Z2787⟩,⟨⟨Z849,Z4042,Z849,Z849⟩,(R Z1581 u96 96),(R Z2326 u125 125),(R u122 Z3094 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3178,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z860 26),Z4047,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u32 Z1592 32),Z2332⟩,⟨⟨(R u7 Z296 7),Z3388,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,(R Z4153 u53 53),Z1032,Z1032⟩,Z1795,Z2435⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,(R u57 (R u26 Z1225 26) 57),(R u7 Z1965 7),Z2654⟩,⟨⟨(R u70 Z673 70),Z3971,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2196 u59 59) u171 171),Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3211,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z4082,Z907,Z907⟩,(R u65 Z1670 65),Z2359⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3489,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1069 6),Z1832,Z2477⟩,⟨⟨Z557,Z3912,Z557,Z557⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z2017,Z2676⟩,⟨⟨(R u7 Z706 7),Z3991,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u26 Z1486 26),Z2231,(R u119 Z2843 119)⟩⟩,⟨⟨⟨Z141,Z3302,Z141,Z141⟩,⟨Z939,Z4111,Z939,Z939⟩,Z1722,Z2390⟩,⟨⟨(R u65 Z399 65),Z3606,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1113 7),(R (R Z1876 u5 5) u53 53),Z2548⟩,⟨⟨Z580,Z3932,Z580,Z580⟩,(R (R Z1374 u89 89) u123 123),Z2054,Z2693⟩,⟨⟨(R u32 Z751 32),Z4009,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1530 u90 90) u96 96),Z2257,(R (R (R Z2880 u55 55) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3327,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z984,Z4137,Z984,Z984⟩,Z1760,Z2413⟩,⟨⟨Z477,Z3670,Z477,Z477⟩,Z1163,(R u6 Z1921 6),(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨(R Z628 u69 69),Z3951,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u26 Z1391 26),(R u42 Z2130 42),Z2770⟩,⟨⟨(R u1 Z804 1),Z4028,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,(R Z2298 u173 173),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z4068,Z875,Z875⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2337⟩,⟨⟨(R u71 Z302 71),Z3425,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z4157,Z1039,Z1039⟩,Z1799,Z2444⟩,⟨⟨Z521,Z3897,Z521,Z521⟩,(R u57 Z1232 57),(R u7 Z1976 7),Z2658⟩,⟨⟨(R u70 Z679 70),Z3975,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,(R (R Z2219 u105 105) u123 123),Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z4086,Z916,Z916⟩,Z1693,Z2371⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3500,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1076 6),Z1839,Z2484⟩,⟨⟨Z561,Z3920,Z561,Z561⟩,(R (R Z1344 u59 59) u155 155),Z2025,Z2680⟩,⟨⟨(R u71 Z721 71),Z3997,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R u42 Z2235 42),(R u119 Z2847 119)⟩⟩,⟨⟨⟨Z164,(R Z3314 u96 96),Z164,Z164⟩,⟨Z949,Z4125,Z949,Z949⟩,Z1742,Z2395⟩,⟨⟨(R u26 Z424 26),Z3633,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u7 Z1124 7),Z1884,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z599,Z3936,Z599,Z599⟩,(R u26 Z1378 26),Z2062,Z2698⟩,⟨⟨Z761,Z4013,Z761,Z761⟩,(R u32 Z1536 32),Z2267,(R u119 Z2886 119)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3353,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,Z4141,Z992,Z992⟩,Z1771,Z2418⟩,⟨⟨Z484,Z3746,Z484,Z484⟩,Z1176,(R u70 Z1935 70),(R (R (R Z2620 u55 55) u59 59) u179 179)⟩,⟨⟨(R u6 Z642 6),Z3959,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1395,(R (R (R u42 Z2140 42) u58 58) u170 170),(R Z2778 u53 53)⟩,⟨⟨(R Z814 u145 145),Z4033,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1571,Z2304,(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 Z3196 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z895 u90 90),(R Z4072 u53 53),(R Z895 u90 90),(R Z895 u90 90)⟩,Z1640,(R u42 Z2342 42)⟩,⟨⟨(R u71 Z310 71),Z3443,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,(R Z4161 u53 53),Z1048,Z1048⟩,(R Z1821 u164 164),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z528,Z3902,Z528,Z528⟩,(R u26 Z1274 26),(R u71 Z1997 71),Z2662⟩,⟨⟨(R u7 Z691 7),Z3979,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),Z2223,(R u119 Z2834 119)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u119 Z3257 119),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z4103,Z925,Z925⟩,Z1699,Z2382⟩,⟨⟨(R u1 Z373 1),Z3517,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1091 70),Z1846,(R u57 Z2490 57)⟩,⟨⟨Z569,Z3924,Z569,Z569⟩,Z1353,Z2035,Z2684⟩,⟨⟨(R u71 Z729 71),Z4001,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1496 32),(R u42 Z2239 42),(R u119 Z2854 119)⟩⟩,⟨⟨⟨Z190,Z3318,Z190,Z190⟩,⟨Z957,Z4129,Z957,Z957⟩,Z1746,Z2401⟩,⟨⟨(R u26 Z433 26),Z3644,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1144 71),Z1895,Z2579⟩,⟨⟨Z609,Z3941,Z609,Z609⟩,(R u32 Z1382 32),(R u57 (R u42 Z2074 42) 57),(R u119 Z2742 119)⟩,⟨⟨(R Z789 u96 96),Z4018,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1540 32),(R Z2272 u106 106),(R u119 Z2895 119)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3375,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4145,Z1000,Z1000⟩,Z1775,Z2422⟩,⟨⟨Z495,Z3754,Z495,Z495⟩,Z1190,(R u70 Z1946 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3963,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,Z2170,Z2784⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4039,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1576,(R (R Z2323 u105 105) u125 125),(R u122 Z3091 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 Z3201 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z4076,Z900,Z900⟩,(R u1 Z1653 1),(R u42 Z2348 42)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3470,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z4165,Z1057,Z1057⟩,Z1828,Z2468⟩,⟨⟨(R Z550 u140 140),Z3906,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u119 (R u71 Z2003 71) 119),Z2666⟩,⟨⟨(R u7 Z700 7),Z3985,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 (R u26 Z1482 26) 32),(R u42 Z2227 42),(R u119 Z2838 119)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3293,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z4107,Z931,Z931⟩,(R u42 Z1707 42),Z2386⟩,⟨⟨(R u1 Z382 1),Z3524,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1102 70),Z1850,(R u57 Z2503 57)⟩,⟨⟨Z576,Z3928,Z576,Z576⟩,(R (R Z1370 u89 89) u123 123),Z2045,Z2689⟩,⟨⟨Z739,(R Z4005 u53 53),Z739,Z739⟩,Z1516,Z2243,(R u119 Z2858 119)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3322,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z976 u148 148),Z4133,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1752,Z2409⟩,⟨⟨Z448,Z3661,Z448,Z448⟩,(R u119 (R u71 Z1152 71) 119),(R u6 Z1912 6),(R Z2590 u113 113)⟩,⟨⟨Z619,Z3945,Z619,Z619⟩,(R u32 (R u26 Z1387 26) 32),(R u57 Z2081 57),Z2765⟩,⟨⟨(R u1 Z795 1),Z4024,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1545,Z2278,Z2911⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3382,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4149,Z1004,Z1004⟩,Z1783,Z2430⟩,⟨⟨Z504,Z3816,Z504,Z504⟩,(R Z1213 u96 96),(R u70 Z1951 70),Z2650⟩,⟨⟨(R u70 Z664 70),Z3967,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1427 u90 90) u96 96),(R Z2192 u171 171),Z2788⟩,⟨⟨(R u26 Z850 26),(R Z4043 u53 53),(R u26 Z850 26),(R u26 Z850 26)⟩,(R Z1584 u96 96),(R (R Z2327 u105 105) u125 125),Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z863 26),Z4063,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u32 Z1595 32),(R u42 Z2334 42)⟩,⟨⟨(R u7 Z297 7),Z3390,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z4154,Z1034,Z1034⟩,Z1796,Z2437⟩,⟨⟨Z513,Z3868,Z513,Z513⟩,(R u57 (R u26 Z1226 26) 57),(R u7 Z1967 7),Z2655⟩,⟨⟨(R u70 Z674 70),Z3972,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1453 u61 61) u157 157),Z2203,Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z909,Z4083,Z909,Z909⟩,(R u65 Z1673 65),Z2363⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3491,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1071 6),Z1833,Z2478⟩,⟨⟨Z558,Z3915,Z558,Z558⟩,Z1322,Z2019,Z2677⟩,⟨⟨(R u71 Z714 71),Z3992,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1487 26),Z2232,(R u119 Z2844 119)⟩⟩,⟨⟨⟨Z161,Z3304,Z161,Z161⟩,⟨Z942,Z4112,Z942,Z942⟩,Z1725,Z2392⟩,⟨⟨(R u65 Z405 65),Z3611,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),Z1879,Z2551⟩,⟨⟨Z590,Z3933,Z590,Z590⟩,Z1375,Z2059,Z2694⟩,⟨⟨Z752,Z4010,Z752,Z752⟩,(R (R Z1533 u90 90) u96 96),Z2258,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3328,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z986,Z4138,Z986,Z986⟩,Z1763,Z2414⟩,⟨⟨Z478,Z3689,Z478,Z478⟩,(R u32 Z1168 32),(R u6 Z1923 6),(R (R Z2617 u55 55) u179 179)⟩,⟨⟨Z633,Z3952,Z633,Z633⟩,(R u32 Z1392 32),(R u42 Z2132 42),Z2771⟩,⟨⟨(R u1 Z806 1),Z4029,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1552,(R (R Z2299 u61 61) u173 173),(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z4069,Z878,Z878⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2339⟩,⟨⟨(R u71 Z303 71),Z3427,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,(R Z4158 u53 53),Z1041,Z1041⟩,Z1800,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z522,Z3898,Z522,Z522⟩,(R u57 Z1234 57),(R u71 Z1988 71),Z2659⟩,⟨⟨Z682,Z3976,Z682,Z682⟩,Z1468,(R (R Z2220 u105 105) u123 123),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z4087,Z919,Z919⟩,(R u42 Z1695 42),(R Z2377 u106 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3501,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1077 6),Z1841,Z2485⟩,⟨⟨Z562,Z3921,Z562,Z562⟩,(R (R Z1345 u59 59) u155 155),Z2028,Z2681⟩,⟨⟨(R u71 Z723 71),Z3998,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 (R u26 Z1492 26) 32),(R u42 Z2236 42),(R u119 Z2849 119)⟩⟩,⟨⟨⟨Z187,(R Z3315 u96 96),Z187,Z187⟩,⟨Z950,Z4126,Z950,Z950⟩,(R Z1743 u106 106),Z2396⟩,⟨⟨(R u42 Z425 42),Z3635,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u7 Z1127 7),Z1886,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z601 u5 5),Z3937,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1379 26),(R u57 (R u42 Z2067 42) 57),Z2699⟩,⟨⟨Z772,Z4014,Z772,Z772⟩,(R u32 Z1537 32),Z2268,(R u119 Z2890 119)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3355,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z994,(R Z4142 u53 53),Z994,Z994⟩,Z1772,Z2419⟩,⟨⟨Z487,Z3749,Z487,Z487⟩,(R u32 Z1178 32),(R u70 Z1938 70),(R u119 Z2626 119)⟩,⟨⟨(R u6 Z644 6),Z3960,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1409,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2780⟩,⟨⟨(R u65 Z821 65),Z4034,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1572,Z2306,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 Z3197 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z896 u90 90),Z4073,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u1 Z1644 1),Z2343⟩,⟨⟨(R u71 Z311 71),Z3445,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4162,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1823 u164 164),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z532,Z3903,Z532,Z532⟩,(R u26 Z1275 26),(R u71 Z1999 71),Z2663⟩,⟨⟨(R u7 Z694 7),Z3980,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1479 u89 89) u125 125),(R u42 Z2224 42),(R u119 Z2835 119)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z4104,Z926,Z926⟩,(R u42 Z1701 42),Z2383⟩,⟨⟨(R u1 Z376 1),Z3519,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1095 70),Z1847,(R u57 Z2496 57)⟩,⟨⟨Z570,Z3925,Z570,Z570⟩,Z1354,Z2038,Z2685⟩,⟨⟨(R u71 Z730 71),Z4002,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1497 32),Z2240,(R u119 Z2855 119)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3319,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z958,Z4130,Z958,Z958⟩,Z1748,Z2404⟩,⟨⟨(R u42 Z434 42),Z3645,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u119 (R u71 Z1146 71) 119),(R Z1901 u69 69),(R u122 Z2581 122)⟩,⟨⟨Z610,Z3942,Z610,Z610⟩,Z1384,(R u57 Z2076 57),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z790 u96 96),Z4020,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1541 32),(R Z2273 u106 106),Z2897⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3376,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4146,Z1001,Z1001⟩,Z1777,Z2424⟩,⟨⟨Z496,Z3756,Z496,Z496⟩,Z1196,(R u70 Z1947 70),Z2647⟩,⟨⟨(R u6 Z651 6),Z3964,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1422 u90 90) u96 96),Z2181,Z2785⟩,⟨⟨Z845,Z4040,Z845,Z845⟩,Z1578,(R Z2324 u105 105),(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 Z3202 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z4078,Z902,Z902⟩,(R u1 Z1655 1),Z2353⟩,⟨⟨Z315,Z3471,Z315,Z315⟩,⟨(R u6 Z1060 6),Z4166,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1829,Z2469⟩,⟨⟨(R Z551 u140 140),Z3909,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u119 (R u71 Z2004 71) 119),Z2667⟩,⟨⟨(R u7 Z701 7),Z3986,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1483 32),Z2228,(R u119 Z2839 119)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3295,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,(R Z4108 u53 53),Z933,Z933⟩,(R u42 Z1710 42),Z2387⟩,⟨⟨(R u1 Z386 1),Z3545,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1103 70),Z1851,Z2541⟩,⟨⟨Z577,(R Z3929 u53 53),Z577,Z577⟩,(R (R Z1371 u89 89) u123 123),Z2048,Z2690⟩,⟨⟨(R u32 Z745 32),(R Z4006 u53 53),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1517,Z2254,Z2859⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3323,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z977 u148 148),Z4134,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1754,Z2410⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3663,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u71 Z1153 71),(R u6 Z1915 6),Z2594⟩,⟨⟨Z622,Z3946,Z622,Z622⟩,(R u32 (R u26 Z1388 26) 32),(R u42 Z2122 42),Z2766⟩,⟨⟨(R u1 Z798 1),Z4025,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1546,Z2280,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3384,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1005,Z4150,Z1005,Z1005⟩,Z1786,Z2432⟩,⟨⟨Z506,Z3817,Z506,Z506⟩,(R Z1214 u96 96),Z1952,Z2651⟩,⟨⟨(R u70 Z667 70),Z3968,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R (R Z2193 u59 59) u171 171),Z2790⟩,⟨⟨(R u26 Z854 26),Z4044,(R u26 Z854 26),(R u26 Z854 26)⟩,(R Z1585 u96 96),(R (R Z2328 u105 105) u125 125),Z3096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z4065,Z868,Z868⟩,(R u32 Z1601 32),(R u42 Z2335 42)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3422,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z4155,Z1035,Z1035⟩,Z1797,Z2439⟩,⟨⟨Z516,Z3895,Z516,Z516⟩,(R u57 Z1229 57),(R u7 Z1971 7),Z2656⟩,⟨⟨(R u70 Z676 70),Z3973,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1454 u61 61) u157 157),Z2214,Z2800⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z4084,Z911,Z911⟩,(R u65 Z1679 65),Z2365⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3495,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1073 6),Z1835,Z2482⟩,⟨⟨Z559,Z3916,Z559,Z559⟩,Z1336,Z2022,Z2678⟩,⟨⟨(R u71 Z717 71),Z3995,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1488 26),Z2233,(R u119 Z2845 119)⟩⟩,⟨⟨⟨Z162,Z3307,Z162,Z162⟩,⟨Z945,Z4123,Z945,Z945⟩,Z1731,Z2393⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3613,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1118 7),Z1880,Z2560⟩,⟨⟨Z592,Z3934,Z592,Z592⟩,(R u32 (R u26 Z1376 26) 32),Z2060,Z2695⟩,⟨⟨(R u32 Z755 32),Z4011,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1534,Z2259,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3351,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z4139,Z990,Z990⟩,Z1768,Z2415⟩,⟨⟨Z480,Z3690,Z480,Z480⟩,(R u32 Z1172 32),(R u6 Z1924 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z3955,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1393 32),(R u42 Z2135 42),(R Z2776 u53 53)⟩,⟨⟨(R u1 Z808 1),Z4030,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1553,(R (R Z2301 u61 61) u173 173),(R u122 (R u121 Z2974 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z4070,Z884,Z884⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R u42 Z2340 42)⟩,⟨⟨(R u71 Z308 71),Z3430,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,(R Z4159 u53 53),Z1043,Z1043⟩,Z1804,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z526,Z3900,Z526,Z526⟩,(R u57 Z1235 57),(R u71 Z1993 71),Z2660⟩,⟨⟨Z686,Z3977,Z686,Z686⟩,(R (R Z1476 u89 89) u125 125),(R Z2221 u123 123),Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u119 Z3245 119),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z4088,Z921,Z921⟩,Z1696,(R Z2380 u106 106)⟩,⟨⟨Z368,Z3505,Z368,Z368⟩,(R u70 Z1086 70),Z1842,Z2486⟩,⟨⟨Z563,Z3922,Z563,Z563⟩,(R (R Z1346 u59 59) u155 155),Z2033,Z2682⟩,⟨⟨(R u71 Z726 71),Z3999,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 (R u26 Z1493 26) 32),(R u42 Z2237 42),(R u119 Z2850 119)⟩⟩,⟨⟨⟨Z188,(R Z3316 u96 96),Z188,Z188⟩,⟨Z951,(R Z4127 u53 53),Z951,Z951⟩,(R Z1744 u106 106),Z2398⟩,⟨⟨(R u42 Z428 42),Z3641,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u71 Z1139 71),Z1889,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z602 u5 5),Z3938,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1380 32),(R u57 (R u42 Z2070 42) 57),(R u119 Z2729 119)⟩,⟨⟨Z778,Z4015,Z778,Z778⟩,(R u32 Z1538 32),Z2269,(R u119 Z2891 119)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3372,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z4143,Z998,Z998⟩,Z1773,Z2420⟩,⟨⟨Z490,Z3750,Z490,Z490⟩,(R u32 Z1181 32),(R u70 Z1940 70),(R u119 Z2627 119)⟩,⟨⟨(R u6 Z647 6),Z3961,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1410,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2781⟩,⟨⟨(R u65 Z824 65),Z4036,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1573,Z2311,(R u122 Z3089 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3198,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z897 u90 90),Z4074,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u1 Z1647 1),Z2345⟩,⟨⟨(R u71 Z312 71),Z3446,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z4163,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1824 u164 164),Z2462⟩,⟨⟨Z534,Z3904,Z534,Z534⟩,(R u26 Z1277 26),(R u119 (R u71 Z2000 71) 119),Z2664⟩,⟨⟨(R u7 Z695 7),Z3981,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2225 42),(R u119 Z2836 119)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3291,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4105,Z928,Z928⟩,(R u42 Z1704 42),Z2384⟩,⟨⟨(R u1 Z377 1),Z3521,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1097 70),Z1848,(R u57 Z2497 57)⟩,⟨⟨Z574,Z3926,Z574,Z574⟩,Z1356,Z2042,Z2686⟩,⟨⟨(R u71 Z732 71),Z4003,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u26 Z1499 26),Z2241,(R u119 Z2856 119)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3320,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z973 u148 148),Z4131,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1749,Z2406⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3647,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u71 Z1148 71),Z1905,(R u122 Z2582 122)⟩,⟨⟨Z616,Z3943,Z616,Z616⟩,Z1385,(R u57 Z2078 57),Z2753⟩,⟨⟨(R Z791 u96 96),Z4022,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1543 32),(R Z2275 u106 106),Z2902⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3378,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4147,Z1002,Z1002⟩,Z1778,Z2425⟩,⟨⟨Z500,Z3757,Z500,Z500⟩,Z1202,(R u70 Z1949 70),Z2648⟩,⟨⟨(R u6 Z653 6),Z3965,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1423 u90 90) u96 96),Z2188,Z2786⟩,⟨⟨(R u26 Z847 26),Z4041,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1579,(R (R Z2325 u105 105) u125 125),(R u122 Z3093 122)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u122 Z3203 122),Z35,Z35⟩,⟨Z903,Z4080,Z903,Z903⟩,(R u1 Z1656 1),Z2357⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3472,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4167,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1830,Z2470⟩,⟨⟨(R Z552 u140 140),Z3910,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z2011,Z2674⟩,⟨⟨(R u7 Z703 7),Z3987,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1484 32),Z2229,(R u119 Z2840 119)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3296,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z4109,Z935,Z935⟩,Z1716,Z2388⟩,⟨⟨(R Z391 u137 137),Z3546,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1105,Z1852,Z2545⟩,⟨⟨Z578,(R Z3930 u53 53),Z578,Z578⟩,(R (R Z1372 u89 89) u123 123),Z2049,Z2691⟩,⟨⟨Z746,Z4007,Z746,Z746⟩,(R (R Z1528 u90 90) u96 96),Z2255,Z2872⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3324,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,(R Z4135 u53 53),Z981,Z981⟩,Z1757,Z2411⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3665,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R u119 (R u71 Z1155 71) 119),(R u6 Z1918 6),Z2610⟩,⟨⟨Z625,Z3949,Z625,Z625⟩,(R u26 Z1389 26),(R u42 Z2124 42),Z2767⟩,⟨⟨(R u1 Z800 1),Z4026,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1547,Z2283,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3385,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4151,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1789,Z2433⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,(R u57 (R u26 Z1220 26) 57),Z1958,Z2652⟩,⟨⟨(R u70 Z668 70),(R Z3969 u53 53),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1449 u157 157),(R (R Z2194 u59 59) u171 171),Z2791⟩,⟨⟨(R u26 Z856 26),Z4045,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u32 Z1589 32),Z2329,(R Z3103 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
