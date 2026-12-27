import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2438034 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 486447590205374506) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 3309933) (lf 15235063971) (lf 15235063971)) (lf 103916399583387) (lf 16040845519)) (node (node (lf 647215) (lf 131407411994831) (lf 647215) (lf 647215)) (node (lf 97318121824421) (lf 15704342535) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117023) (lf 53332555816989)) (node (node (lf 1253401) (lf 69826438225983) (lf 1253401) (lf 1253401)) (node (lf 4228259887) (lf 139650191573046) (lf 4228259887) (lf 4228259887)) (lf 1613893) (lf 123710025212121)) (node (node (lf 14832378013) (lf 3162395) (lf 14832378013) (lf 14832378013)) (lf 30239992635415) (lf 8560262142083443769480) (lf 1062977070777794724))) (node (node (node (lf 172037) (lf 1941613) (lf 172037) (lf 172037)) (node (lf 11611185315) (lf 1089553) (lf 11611185315) (lf 11611185315)) (lf 68723839311901) (lf 15101206729)) (node (node (lf 663569) (lf 16040730801) (lf 663569) (lf 663569)) (node (lf 8560118005452542083208) (lf 13422362641) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356260897) (lf 123709890977949)) (node (node (lf 88520954912905) (lf 1153061708850118846) (lf 88520954912905) (lf 88520954912905)) (node (lf 16040583343) (lf 138551351017536) (lf 16040583343) (lf 16040583343)) (lf 1026930679425286276) (lf 9445746397716005126304)) (node (node (lf 3468267126628559306774) (lf 3195179) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 105015642742935) (lf 120410416439491) (lf 128108608413863))) (node (node (node (lf 1122313) (lf 130307900350637) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 15033171973) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472861) (lf 6308806678)) (node (node (lf 10403111059) (lf 1153051262549885104) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 92369177608216) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744817) (lf 69825498701903)) (node (node (lf 10404369013426501156891) (lf 3187075) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 7084346957107568115856) (lf 126458870415456) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127007486189767) (lf 15369789603)) (node (node (lf 35736342732825) (lf 3178813) (lf 35736342732825) (lf 35736342732825)) (lf 4362543145) (lf 7315628109) (lf 57731273498665))) (node (node (node (lf 1286289) (lf 69826438324271) (lf 1286289) (lf 1286289)) (node (lf 8486322021408760414342) (lf 10201653272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216705591) (lf 121510733439179)) (node (node (lf 30238247673875) (lf 8389492828) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315365933) (lf 119858042454056) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 140202699612319)) (node (node (lf 1946378261) (lf 3326221) (lf 1946378261) (lf 1946378261)) (lf 12550824083) (lf 468418346611146760) (lf 486445941139456036)) (node (node (lf 123708011454617) (lf 3244363) (lf 123708011454617) (lf 123708011454617)) (lf 34638710399027) (lf 7449747535) (lf 15638241449)))) (node (node (node (node (lf 1204357) (lf 130307900334283) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 3244399) (lf 12013887651) (lf 12013887651)) (lf 855787295844221098) (lf 53331750412361)) (node (node (lf 1695889) (lf 140203773452495) (lf 1695889) (lf 1695889)) (node (lf 97318121824393) (lf 17046683655) (lf 97318121824393) (lf 97318121824393)) (lf 140200551866543) (lf 68725718605901)) (node (node (lf 18143619768329) (lf 69826371108926) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228243495) (lf 123157785346106) (lf 4228243495) (lf 4228243495)) (lf 6778560579) (lf 123710025179297)) (node (node (lf 8117414157133615939732) (lf 3178785) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 252231819058266134) (lf 50033081278531) (lf 61029808365639))) (node (node (node (lf 1220741) (lf 68726792478797) (lf 1220741) (lf 1220741)) (node (lf 15369314469) (lf 11274616837) (lf 15369314469) (lf 15369314469)) (lf 106115557187757) (lf 119860928987282)) (node (node (lf 1712273) (lf 17248919761) (lf 1712273) (lf 1712273)) (node (lf 58827831877675) (lf 15033171985) (lf 58827831877675) (lf 58827831877675)) (lf 292768064666533936) (lf 139103322218653)) (node (node (lf 6789122479188201341064) (lf 17249067261) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737416605737) (lf 125357748158536) (lf 35737416605737) (lf 35737416605737)) (lf 4899528771) (lf 6913040483)) (node (node (lf 14966595743) (lf 3211569) (lf 14966595743) (lf 14966595743)) (lf 9076653869361651925142) (lf 981897982156300482) (lf 135805726941351))) (node (node (node (lf 79791760605864921497911300) (lf 15906676941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 15435874309) (lf 96218610196643) (lf 96218610196643)) (lf 1564735) (lf 14564262040)) (node (node (lf 14161240211) (lf 2023635) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064430763) (lf 109961363914776) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197728441) (lf 6376087583)) (node (node (lf 120407194837147) (lf 3260675) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691405331) (lf 126459138850916) (lf 3691405331) (lf 3691405331)) (lf 1035941177416278150) (lf 15772442819)) (node (node (lf 87045020344130017658339344) (lf 3309887) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12953526455) (lf 15906480331) (lf 7047258185))) (node (node (node (lf 1417349) (lf 13503584176538449985582) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 12482723847) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672799) (lf 122610245066907)) (node (node (lf 3691192343) (lf 68726725247036) (lf 3691192343) (lf 3691192343)) (node (lf 12684992683) (lf 128654135607336) (lf 12684992683) (lf 12684992683)) (lf 5033746499) (lf 1144037465621381278)) (node (node (lf 4093911069) (lf 3260687) (lf 4093911069) (lf 4093911069)) (lf 12685090981) (lf 119311039013063) (lf 130307766132963)) (node (node (lf 8265006124671624741008) (lf 3244369) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 34638576115755) (lf 6375989319) (lf 1925227)))) (node (node (node (node (lf 1335431) (lf 131407411765419) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 3252619) (lf 55528088969251) (lf 55528088969251)) (lf 855786745484361882) (lf 114912858317001)) (node (node (lf 1433759) (lf 17248936173) (lf 1433759) (lf 1433759)) (node (lf 101716168319113) (lf 11274616849) (lf 101716168319113) (lf 101716168319113)) (lf 7084410014100092207262) (lf 6510321693)) (node (node (lf 252219172996694024) (lf 141304358887647) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 11879702695) (lf 138550948364346) (lf 11879702695) (lf 11879702695)) (lf 6778626117) (lf 141302345474265)) (node (node (lf 4228128799) (lf 3178789) (lf 4228128799) (lf 4228128799)) (lf 105015777091751) (lf 12175328513094859710530) (lf 495453140528414758))) (node (node (node (lf 73735) (lf 13429720636300764741676) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 12482723845) (lf 30239321546787) (lf 30239321546787)) (lf 12685107357) (lf 557076)) (node (node (lf 3422724115) (lf 17248886961) (lf 3422724115) (lf 3422724115)) (node (lf 10994736874783114616866) (lf 15435874321) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421881) (lf 1826911)) (node (node (lf 7969822190145161576584) (lf 17249067201) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11879702701) (lf 139651399532616) (lf 11879702701) (lf 11879702701)) (lf 6912811079) (lf 7181492323)) (node (node (lf 12819095703) (lf 3195187) (lf 12819095703) (lf 12819095703)) (lf 1515577) (lf 5167996997) (lf 9076870068535266394278))) (node (node (node (lf 7379454313395251101828) (lf 139104127590605) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338443943) (lf 16912449541) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956091) (lf 51683221266506)) (node (node (lf 1946329107) (lf 1728691) (lf 1946329107) (lf 1946329107)) (node (lf 3288703019) (lf 126454038577176) (lf 3288703019) (lf 3288703019)) (lf 106115288670369) (lf 8523603999)) (node (node (lf 102815008776339) (lf 3178761) (lf 102815008776339) (lf 102815008776339)) (node (lf 1499315) (lf 128658296356966) (lf 1499315) (lf 1499315)) (lf 57729259987013) (lf 59930430972003)) (node (node (lf 106113677910173) (lf 3227973) (lf 106113677910173) (lf 106113677910173)) (lf 106115288719513) (lf 14832738501) (lf 13282128667113555558440))) (node (node (node (lf 1679533) (lf 16040943823) (lf 1679533) (lf 1679533)) (node (lf 57727649128487) (lf 13422362631) (lf 57727649128487) (lf 57727649128487)) (lf 106115691405495) (lf 999920078253867162)) (node (node (lf 87421443301523) (lf 141304224522429) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906250925) (lf 105565330604086) (lf 15906250925) (lf 15906250925)) (lf 14161584323) (lf 53332690051105)) (node (node (lf 6241624093) (lf 3195157) (lf 6241624093) (lf 6241624093)) (lf 103366442500260) (lf 119311039013061) (lf 130307766132933)) (node (node (lf 2885984291) (lf 3342685) (lf 2885984291) (lf 2885984291)) (lf 279256166205636650) (lf 14027448519) (lf 59930565173323)))) (node (node (node (node (lf 1597603) (lf 8781713157805590528170) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 1089543) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 68723839311931) (lf 15101206735)) (node (node (lf 1187857) (lf 16040927441) (lf 1187857) (lf 1187857)) (node (lf 128105521160329) (lf 12482723857) (lf 128105521160329) (lf 128105521160329)) (lf 9371810785588483047582) (lf 8389369885)) (node (node (lf 119307280507029) (lf 140204310388927) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819226795) (lf 123158187999296) (lf 12819226795) (lf 12819226795)) (lf 125907840311491) (lf 141302345441441)) (node (node (lf 6375596059) (lf 3211559) (lf 6375596059) (lf 6375596059)) (lf 135802102669479) (lf 129206509478091) (lf 495452590436827174))) (node (node (node (lf 1122439) (lf 15906726093) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 13422362629) (lf 56628540153895) (lf 56628540153895)) (lf 12953559213) (lf 770118)) (node (node (lf 225194276496244755) (lf 1153052362330144944) (lf 225194276496244755) (lf 225194276496244755)) (node (lf 129204227498147) (lf 16912449553) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389105) (lf 53332690034719)) (node (node (lf 50031738740763) (lf 141304224555201) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751766697) (lf 128657491050586) (lf 106114751766697) (lf 106114751766697)) (lf 6912860231) (lf 7181459491)) (node (node (lf 1318945) (lf 3326259) (lf 1318945) (lf 1318945)) (lf 31339772715033) (lf 6241787981) (lf 9076870067985174806694))) (node (node (node (lf 368669) (lf 69826438324327) (lf 368669) (lf 368669)) (node (lf 127005875298467) (lf 139271) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956079) (lf 51683154018330)) (node (node (lf 10537312403) (lf 16577781943) (lf 10537312403) (lf 10537312403)) (node (lf 4094042157) (lf 100066832859176) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595545760) (lf 123710025195679)) (node (node (lf 837756402579759250) (lf 3195149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550856883) (lf 139653681234026) (lf 12550856883) (lf 12550856883)) (lf 44535120437257) (lf 59930430971973)) (node (node (lf 123708011454623) (lf 3227975) (lf 123708011454623) (lf 123708011454623)) (lf 12416524441) (lf 1695823) (lf 15638257865))) (node (node (node (lf 647185) (lf 16040911023) (lf 647185) (lf 647185)) (node (lf 3837174995301750325284) (lf 15301640199) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691372719) (lf 1810525)) (node (node (lf 711652314142883974) (lf 140754468700348) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8707709976289488486564) (lf 125356540198966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15235342531) (lf 53332622934048)) (node (node (lf 12684861595) (lf 3162391) (lf 12684861595) (lf 12684861595)) (lf 103366442385556) (lf 8560262142083443769540) (lf 1062977070778040516)) (node (node (lf 6644097059) (lf 3342687) (lf 6644097059) (lf 6644097059)) (lf 279255615845777434) (lf 14966972619) (lf 61030076801067))))) (node (node (node (node (node (lf 548883) (lf 495454789460115498) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 3342701) (lf 11476983971) (lf 11476983971)) (lf 105015911276715) (lf 8781650092566125297862)) (node (node (lf 9961593105864873607174) (lf 131407411994799) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 15704580202) (lf 92919941079177) (lf 92919941079177)) (lf 105015911309487) (lf 6241869901)) (node (node (lf 18143619768341) (lf 8523726942) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449485359) (lf 105565599039546) (lf 7449485359) (lf 7449485359)) (lf 4899512387) (lf 141302345490653)) (node (node (lf 12684861589) (lf 3195163) (lf 12684861589) (lf 12684861589)) (lf 34638307581975) (lf 8560262142083443753096) (lf 1892455))) (node (node (node (lf 303109) (lf 68726792478821) (lf 303109) (lf 303109)) (node (lf 15369281699) (lf 1187973) (lf 15369281699) (lf 15369281699)) (lf 11658630518499585654812) (lf 8265082710607389065360)) (node (node (lf 1187977) (lf 17248919785) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123400) (lf 13422960712) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356162593) (lf 139103053766861)) (node (node (lf 119307817394325) (lf 1153061708849987774) (lf 119307817394325) (lf 119307817394325)) (node (lf 8781505959783715651750) (lf 139650862661696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026932878448541828) (lf 9445746397715736690848)) (node (node (lf 10805829787) (lf 3260715) (lf 10805829787) (lf 10805829787)) (lf 135801968320663) (lf 129206509461699) (lf 131407143526599))) (node (node (node (lf 40134926082057) (lf 139104127639757) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 15033475168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 16980091053) (lf 123709622395033)) (node (node (lf 12013723795) (lf 811059) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022243) (lf 100065759117336) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744801) (lf 69825498701855)) (node (node (lf 10404369013426366930962) (lf 3195139) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1466419) (lf 128657893703776) (lf 1466419) (lf 1466419)) (lf 127007486173379) (lf 15772475619)) (node (node (lf 53328528777241) (lf 3277117) (lf 53328528777241) (lf 53328528777241)) (lf 4362543129) (lf 14027432139) (lf 7047274569))) (node (node (node (lf 1417361) (lf 69826438291535) (lf 1417361) (lf 1417361)) (node (lf 8486322024707362447494) (lf 11274616839) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705583) (lf 121510733439131)) (node (node (lf 1677910035) (lf 8389492796) (lf 1677910035) (lf 1677910035)) (node (lf 3984766962290204688420) (lf 123156577386536) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 4765294659) (lf 1144037465621479630)) (node (node (lf 4093878299) (lf 3162383) (lf 4093878299) (lf 4093878299)) (lf 12685090995) (lf 114912455614661) (lf 468429893160960036)) (node (node (lf 7084274890716363292816) (lf 3342667) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 34638710399019) (lf 5302214727) (lf 128108474212521)))) (node (node (node (node (lf 1335429) (lf 130307900334251) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 3285391) (lf 15235113123) (lf 15235113123)) (lf 855787295844221082) (lf 53331750395977)) (node (node (lf 1302663) (lf 140203773452463) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 17046757502) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866527) (lf 68725718605853)) (node (node (lf 18143619751945) (lf 69826371108926) (lf 18143619751945) (lf 18143619751945)) (node (lf 7449468967) (lf 125356808634426) (lf 7449468967) (lf 7449468967)) (lf 5167980613) (lf 141302345490641)) (node (node (lf 1302559) (lf 3211553) (lf 1302559) (lf 1302559)) (lf 279253966913847318) (lf 58829979639883) (lf 56631493189671))) (node (node (node (lf 1351813) (lf 68726792478765) (lf 1351813) (lf 1351813)) (node (lf 15369347237) (lf 11275378728) (lf 15369347237) (lf 15369347237)) (lf 106115557187741) (lf 6241689621)) (node (node (lf 1204243) (lf 17248919729) (lf 1204243) (lf 1204243)) (node (lf 58827831894059) (lf 15033573472) (lf 58827831894059) (lf 58827831894059)) (lf 292768064666533920) (lf 1008927827197264028)) (node (node (lf 7969714099905612644488) (lf 141304359002337) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11215841098488869093392) (lf 126457259802696) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 56629748359235) (lf 7181475939)) (node (node (lf 10671579287) (lf 3244337) (lf 10671579287) (lf 10671579287)) (lf 9076626847213796245654) (lf 1053955576194228418) (lf 131407143297191))) (node (node (node (lf 110512261243017) (lf 15906676909) (lf 110512261243017) (lf 110512261243017)) (node (lf 100616656707747) (lf 15436128358) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244535) (lf 123159866572952)) (node (node (lf 7748434236364146507923) (lf 2023603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053944578930204834) (lf 119856968712216) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115557105825) (lf 69825364451407)) (node (node (lf 102814874558611) (lf 3293443) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840803) (lf 128658162139236) (lf 3959840803) (lf 3959840803)) (lf 1035941177349128326) (lf 15772442787)) (node (node (lf 87046200935750735069642768) (lf 3350935) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12416639145) (lf 14027432133) (lf 7047258153))) (node (node (node (lf 1679493) (lf 13503584176538181550126) (lf 1679493) (lf 1679493)) (node (lf 31338833174565) (lf 12483354682) (lf 31338833174565) (lf 31338833174565)) (lf 96111964126363120197550110) (lf 122610245001371)) (node (node (lf 3691175955) (lf 68726725247036) (lf 3691175955) (lf 3691175955)) (node (lf 15906218155) (lf 138549740404776) (lf 15906218155) (lf 15906218155)) (lf 441393450110713923) (lf 1144036915530023070)) (node (node (lf 6241394717) (lf 3293455) (lf 6241394717) (lf 6241394717)) (lf 12685090965) (lf 128107132035271) (lf 128108474425541)) (node (node (lf 8265006124671490523280) (lf 3342673) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 34638576115739) (lf 7449731143) (lf 61030211084387)))) (node (node (node (node (lf 1597575) (lf 129207851638955) (lf 1597575) (lf 1597575)) (node (lf 55528357404707) (lf 3187075) (lf 55528357404707) (lf 55528357404707)) (lf 1548349) (lf 14027448525)) (node (node (lf 1695903) (lf 16040960209) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 11275477032) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751548590) (lf 68725987057741)) (node (node (lf 252219172996677640) (lf 141304358887615) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (lf 97926681079912863791333380) (lf 123709890961569)) (node (node (lf 6375612447) (lf 3227941) (lf 6375612447) (lf 6375612447)) (lf 105015777091735) (lf 12175328519692063703115) (lf 4058752127208773959718))) (node (node (node (lf 188423) (lf 13429788191944845393964) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 12483338298) (lf 56627600613411) (lf 56627600613411)) (lf 16980091067) (lf 6174572564)) (node (node (lf 1812127763) (lf 15638077617) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 15436226662) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421873) (lf 6510338139)) (node (node (lf 7969822190145161560200) (lf 141304358772929) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106114751783081) (lf 123159932829786) (lf 106114751783081) (lf 106114751783081)) (lf 5302181955) (lf 6913024067)) (node (node (lf 14966579351) (lf 3227955) (lf 14966579351) (lf 14966579351)) (lf 35737953558569) (lf 6241755211) (lf 8781695141208057757862))) (node (node (node (lf 237585) (lf 139104127590573) (lf 237585) (lf 237585)) (node (lf 127005875314855) (lf 16912523388) (lf 127005875314855) (lf 127005875314855)) (lf 35738356211759) (lf 51683221266458)) (node (node (lf 1946361877) (lf 135255098540210) (lf 1946361877) (lf 1946361877)) (node (lf 4094009387) (lf 128653061865496) (lf 4094009387) (lf 4094009387)) (lf 141300197695665) (lf 105785658228184424664121374)) (node (node (lf 120407194820755) (lf 3211529) (lf 120407194820755) (lf 120407194820755)) (node (lf 1532083) (lf 138553901154406) (lf 1532083) (lf 1532083)) (lf 40136939708425) (lf 59930162520133)) (node (node (lf 123705863954589) (lf 3342661) (lf 123705863954589) (lf 123705863954589)) (lf 101717107875993) (lf 15906480325) (lf 15638257893))) (node (node (node (lf 918828892453732484) (lf 16040943791) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31338833174537) (lf 13422878792) (lf 31338833174537) (lf 31338833174537)) (lf 106115691405487) (lf 999920078253801626)) (node (node (lf 100615582834835) (lf 139104127525053) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992677) (lf 109963377180726) (lf 12684992677) (lf 12684992677)) (lf 15235326147) (lf 53332689952801)) (node (node (lf 3394471143134332141588) (lf 3227925) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 103366442500244) (lf 128107132035269) (lf 130307766132901)) (node (node (lf 3422855203) (lf 3162463) (lf 3422855203) (lf 3422855203)) (lf 279256166205636634) (lf 14966989007) (lf 59930565173291)))) (node (node (node (node (lf 873787397950718084) (lf 1071986469458493610) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 1106053) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860077) (lf 123709085556937)) (node (node (lf 139273) (lf 16040927409) (lf 139273) (lf 139273)) (node (lf 6789194545579406164104) (lf 12483436602) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371806279240076607646) (lf 105181121531399715726917660)) (node (node (lf 88520954929289) (lf 140204310257855) (lf 88520954929289) (lf 88520954929289)) (node (lf 16040452267) (lf 125357211287616) (lf 16040452267) (lf 16040452267)) (lf 125907840344261) (lf 9445746397716005191888)) (node (node (lf 4228112407) (lf 3227943) (lf 4228112407) (lf 4228112407)) (lf 135802102669463) (lf 120410282221763) (lf 128108608643271))) (node (node (node (lf 1237127) (lf 15906726061) (lf 1237127) (lf 1237127)) (node (lf 30239724199971) (lf 13422862408) (lf 30239724199971) (lf 30239724199971)) (lf 12953559197) (lf 770070)) (node (node (lf 10134659219) (lf 1071986469257216176) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 16912621692) (lf 129205167038635) (lf 129205167038635)) (lf 106115691389089) (lf 6510338127)) (node (node (lf 50031738707987) (lf 17248821441) (lf 50031738707987) (lf 50031738707987)) (node (lf 11879686313) (lf 138553095848026) (lf 11879686313) (lf 11879686313)) (lf 98531217785703672605851654) (lf 15504023779)) (node (node (lf 35736342749209) (lf 3178809) (lf 35736342749209) (lf 35736342749209)) (lf 3825655849) (lf 7315529805) (lf 1908841))) (node (node (node (lf 630813) (lf 61030076833871) (lf 630813) (lf 630813)) (node (lf 127005875364007) (lf 1187847) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956063) (lf 122610379350227)) (node (node (lf 10537345173) (lf 139654554501302) (lf 10537345173) (lf 10537345173)) (node (lf 7315267629) (lf 102265856147496) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595480224) (lf 140202833862863)) (node (node (lf 981871590655615122) (lf 3244301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12282388643) (lf 139654889193596) (lf 12282388643) (lf 12282388643)) (lf 468418346611163204) (lf 59930430971941)) (node (node (lf 106113677893785) (lf 3342663) (lf 106113677893785) (lf 106113677893785)) (lf 106115288604825) (lf 5436465227) (lf 15638257833))) (node (node (node (lf 385031) (lf 17114718415) (lf 385031) (lf 385031)) (node (lf 3837174991453258285064) (lf 15301927012) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691372703) (lf 6510321755)) (node (node (lf 819738705199775878) (lf 1153060608667254972) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1433647) (lf 126456051843126) (lf 1433647) (lf 1433647)) (lf 14161633475) (lf 436900847076114464)) (node (node (lf 14832345243) (lf 3211543) (lf 14832345243) (lf 14832345243)) (lf 1499191) (lf 7969930299079227113608) (lf 1062977070778040484)) (node (node (lf 6644129827) (lf 3342697) (lf 6644129827) (lf 6644129827)) (lf 105016045559979) (lf 16040714443) (lf 495455339820105802))))) (node (node (node (node (node (lf 548899) (lf 131407546245323) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 3162479) (lf 12013854883) (lf 12013854883)) (lf 105015911211163) (lf 1712209)) (node (node (lf 1302673) (lf 140203773485263) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 16912449543) (lf 128104447402149) (lf 128104447402149)) (lf 105015911309471) (lf 8389369947)) (node (node (lf 13745439023113) (lf 8523726910) (lf 13745439023113) (lf 13745439023113)) (node (lf 3154468903) (lf 109963645616186) (lf 3154468903) (lf 3154468903)) (lf 55530236715075) (lf 123710025212065)) (node (node (lf 14832345237) (lf 3244315) (lf 14832345237) (lf 14832345237)) (lf 279253966913945638) (lf 1663051) (lf 57731273482311))) (node (node (node (lf 565253) (lf 59930565189709) (lf 565253) (lf 565253)) (node (lf 11611218085) (lf 10200743941) (lf 11611218085) (lf 11611218085)) (lf 11658900734477227884572) (lf 14698569923)) (node (node (lf 1319057) (lf 15906709713) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034107016) (lf 14630469649) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738222010401) (lf 139103053766813)) (node (node (lf 101715094446217) (lf 1153061708313116862) (lf 101715094446217) (lf 101715094446217)) (node (lf 1450033) (lf 119860189937736) (lf 1450033) (lf 1450033)) (lf 1026932878649892996) (lf 9445746396616225063072)) (node (node (lf 10805829783) (lf 3309867) (lf 10805829783) (lf 10805829783)) (lf 7010591510958326464662) (lf 129207314800843) (lf 131407143526567))) (node (node (node (lf 79790579942186610048679940) (lf 139104127639725) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 15301640197) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16980091037) (lf 15034163400)) (node (node (lf 14161207443) (lf 802866) (lf 14161207443) (lf 14161207443)) (node (lf 837765199746654370) (lf 102264782405656) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171377) (lf 6376087631)) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959873587) (lf 138553498501216) (lf 3959873587) (lf 3959873587)) (lf 927851487757353094) (lf 15504007363)) (node (node (lf 53330676293661) (lf 3309885) (lf 53330676293661) (lf 53330676293661)) (lf 3825541145) (lf 13758980293) (lf 7047274537))) (node (node (node (lf 1679505) (lf 69826438291503) (lf 1679505) (lf 1679505)) (node (lf 8486322024707295297670) (lf 11275395112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705567) (lf 121510733373595)) (node (node (lf 30238650343447) (lf 8389361724) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686315) (lf 125355600674856) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 1008928926708908190)) (node (node (lf 6241361947) (lf 3211535) (lf 6241361947) (lf 6241361947)) (lf 12685041829) (lf 119310502125765) (lf 486444291670442020)) (node (node (lf 8264866511433774596240) (lf 3178833) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638710399003) (lf 6375989323) (lf 15638012073)))) (node (node (node (node (lf 1597573) (lf 130307900137643) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 3309935) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855787295844155546) (lf 12396576851988690042896)) (node (node (lf 1433735) (lf 9372022478413690945710) (lf 1433735) (lf 1433735)) (node (lf 101716705222821) (lf 10200743953) (lf 101716705222821) (lf 101716705222821)) (lf 140200551833775) (lf 6510321741)) (node (node (lf 252219172996694036) (lf 141304358953183) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (lf 55530505183301) (lf 123710025113761)) (node (node (lf 2214846491) (lf 3277089) (lf 2214846491) (lf 2214846491)) (lf 105015777091763) (lf 58829979607107) (lf 61029808136231))) (node (node (node (lf 1613957) (lf 68726792429645) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 12214255621) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139101174472891) (lf 753732)) (node (node (lf 1543675923) (lf 15906513073) (lf 1543675923) (lf 1543675923)) (node (lf 58827831861283) (lf 15301640209) (lf 58827831861283) (lf 58827831861283)) (lf 292768064398032928) (lf 1135028616763637916)) (node (node (lf 7969822190145161576596) (lf 141304359002305) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11215908654132681342992) (lf 128656283091016) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 5302198343) (lf 6778806339)) (node (node (lf 12819095707) (lf 3309873) (lf 12819095707) (lf 12819095707)) (lf 9076653869361651826838) (lf 1053962173263995074) (lf 135805189808295))) (node (node (node (lf 6198790635083801870468) (lf 16980484301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 15704342533) (lf 127004935774371) (lf 127004935774371)) (lf 35738356244527) (lf 1794139)) (node (node (lf 1220629) (lf 1859795) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 123155503644696) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728433) (lf 69825364451359)) (node (node (lf 120407060603027) (lf 3326211) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840787) (lf 138553766936676) (lf 3959840787) (lf 3959840787)) (lf 1646665) (lf 8634112179769926238370)) (node (node (lf 87046201075363972919820304) (lf 3178821) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12416639129) (lf 14832771277) (lf 57731139051561))) (node (node (node (lf 1417373) (lf 16040943847) (lf 1417373) (lf 1417373)) (node (lf 22542605918217) (lf 12885426183) (lf 22542605918217) (lf 22542605918217)) (lf 96114251527134608856825886) (lf 120410684874907)) (node (node (lf 3691241495) (lf 141304224653533) (lf 3691241495) (lf 3691241495)) (node (lf 11879686309) (lf 139649252048936) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 1843297)) (node (node (lf 4093878293) (lf 3326223) (lf 4093878293) (lf 4093878293)) (lf 12416491669) (lf 114912455614601) (lf 128108474425509)) (node (node (lf 1335331) (lf 3178845) (lf 1335331) (lf 1335331)) (lf 32439015923739) (lf 7449862223) (lf 61030211084363)))) (node (node (node (node (lf 1335443) (lf 1071986469458690250) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 3219847) (lf 55528357437477) (lf 55528357437477)) (lf 35738222026797) (lf 123709085573321)) (node (node (lf 1695919) (lf 16040960177) (lf 1695919) (lf 1695919)) (node (lf 128104447385737) (lf 12214255633) (lf 128104447385737) (lf 128104447385737)) (lf 9371810785588751548574) (lf 68725987057693)) (node (node (lf 88520954929301) (lf 141304358756543) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040468655) (lf 109964048269376) (lf 16040468655) (lf 16040468655)) (lf 112713432342723) (lf 141302345474257)) (node (node (lf 2080595991) (lf 3309861) (lf 2080595991) (lf 2080595991)) (lf 135802505339063) (lf 113813212455107) (lf 468430992672604198))) (node (node (node (lf 319495) (lf 15906726117) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 12885426181) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021037) (lf 6174572564)) (node (node (lf 3422740499) (lf 17248690353) (lf 3422740499) (lf 3422740499)) (node (lf 129204361732267) (lf 15704342545) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421857) (lf 53332690034767)) (node (node (lf 1269787) (lf 17249050849) (lf 1269787) (lf 1269787)) (node (lf 11879702697) (lf 125358956118106) (lf 11879702697) (lf 11879702697)) (lf 56630151012419) (lf 6913024035)) (node (node (lf 14966841503) (lf 3277107) (lf 14966841503) (lf 14966841503)) (lf 35737953558553) (lf 7315497035) (lf 9076843046387410583718))) (node (node (node (lf 368657) (lf 9298226494919463764140) (lf 368657) (lf 368657)) (node (lf 100617059360931) (lf 17046683653) (lf 100617059360931) (lf 100617059360931)) (lf 35738356211743) (lf 423388948615217178)) (node (node (lf 10182728842672787832836) (lf 17114783975) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7315234859) (lf 138548666662936) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 123710025195727)) (node (node (lf 120409073901723) (lf 3227913) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466531) (lf 139653412798566) (lf 1466531) (lf 1466531)) (lf 57729796874311) (lf 59930162520101)) (node (node (lf 106113677910169) (lf 3162439) (lf 106113677910169) (lf 106113677910169)) (lf 12953526441) (lf 15906611405) (lf 128108608659657))) (node (node (node (lf 253969) (lf 17114718439) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 14630838362) (lf 26940786647049) (lf 26940786647049)) (lf 106115691405471) (lf 990912328639266970)) (node (node (lf 100615985504407) (lf 140754468831452) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906218149) (lf 119858981978166) (lf 15906218149) (lf 15906218149)) (lf 13624729795) (lf 53332555735073)) (node (node (lf 10805813403) (lf 3277077) (lf 10805813403) (lf 10805813403)) (lf 101167016476820) (lf 128107668906181) (lf 128108474179749)) (node (node (lf 2886000675) (lf 3244383) (lf 2886000675) (lf 2886000675)) (lf 279256166205571098) (lf 16040730831) (lf 59930564976683)))) (node (node (node (node (lf 1089541) (lf 1062978719843958954) (lf 1089541) (lf 1089541)) (node (lf 11342749859) (lf 139269) (lf 11342749859) (lf 11342749859)) (lf 68723570860061) (lf 14027432137)) (node (node (lf 270353) (lf 17248936145) (lf 270353) (lf 270353)) (node (lf 8560118009301034123428) (lf 12885426193) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1581121) (lf 123709890977997)) (node (node (lf 119307817394327) (lf 140203773386943) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819226791) (lf 126456722931776) (lf 12819226791) (lf 12819226791)) (lf 918844288368394372) (lf 8302034753247350751392)) (node (node (lf 6375596055) (lf 3309863) (lf 6375596055) (lf 6375596055)) (lf 105015642841255) (lf 129206375243971) (lf 128108608643239))) (node (node (node (lf 1368199) (lf 139104127639781) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 14630469637) (lf 56628003266595) (lf 56628003266595)) (lf 16980123837) (lf 573462)) (node (node (lf 10403094675) (lf 1153052362329948336) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 17046683665) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744825) (lf 8523620447)) (node (node (lf 10404224882845128286226) (lf 1157564759124213952) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953460909) (lf 139652607492186) (lf 12953460909) (lf 12953460909)) (lf 113812943986883) (lf 15772459235)) (node (node (lf 53328528793625) (lf 3211577) (lf 53328528793625) (lf 53328528793625)) (lf 3825655833) (lf 6241755205) (lf 7047274597))) (node (node (node (lf 630829) (lf 61030076833839) (lf 630829) (lf 630829)) (node (lf 6715398561535624495238) (lf 1105937) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 34638576148527) (lf 122610379350219)) (node (node (lf 702645114753925252) (lf 2072701) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4094009381) (lf 105564391079976) (lf 4094009381) (lf 4094009381)) (lf 9445602264933327044768) (lf 140202833862815)) (node (node (lf 1286173) (lf 3260685) (lf 1286173) (lf 1286173)) (lf 12282388627) (lf 468414498119122952) (lf 59930162274341)) (node (node (lf 123705863938201) (lf 3162443) (lf 123705863938201) (lf 123705863938201)) (lf 864792845495894168) (lf 5436465223) (lf 128108608430249))) (node (node (node (lf 385055) (lf 17114718383) (lf 385055) (lf 385055)) (node (lf 3837174995301750325256) (lf 15435874311) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200686117047) (lf 53332555817037)) (node (node (lf 819742003801809030) (lf 139104060407996) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3288719403) (lf 128655075131446) (lf 3288719403) (lf 3288719403)) (lf 15235375299) (lf 53332622835744)) (node (node (lf 10805813397) (lf 3227927) (lf 10805813397) (lf 10805813397)) (lf 34638307680295) (lf 8560226109437932765320) (lf 1044961022799544484)) (node (node (lf 11208532131) (lf 3178861) (lf 11208532131) (lf 11208532131)) (lf 105016045559963) (lf 14966972615) (lf 495455339820105770))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131407546245291) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235080355) (lf 3211631) (lf 15235080355) (lf 15235080355)) (lf 7010609527555859234970) (lf 53331750412365)) (node (node (lf 1433745) (lf 140203773485231) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 16912539772) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866551) (lf 6241869853)) (node (node (lf 31337759301653) (lf 8523595838) (lf 31337759301653) (lf 31337759301653)) (node (lf 7449468971) (lf 119859250413626) (lf 7449468971) (lf 7449468971)) (lf 5167947843) (lf 141302345490649)) (node (node (lf 14832607389) (lf 3277083) (lf 14832607389) (lf 14832607389)) (lf 279253966913945622) (lf 58829979623499) (lf 61029942616103))) (node (node (node (lf 1122437) (lf 59930565189677) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 10201636888) (lf 125905692598437) (lf 125905692598437)) (lf 12953559227) (lf 14698569875)) (node (node (lf 1450129) (lf 15906709681) (lf 1450129) (lf 1450129)) (node (lf 1400875) (lf 14630920282) (lf 1400875) (lf 1400875)) (lf 35738221944865) (lf 139103322218701)) (node (node (lf 119309428007061) (lf 1148553160883421374) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737416622121) (lf 123158724870216) (lf 35737416622121) (lf 35737416622121)) (lf 1630279) (lf 1859683)) (node (node (lf 12819112095) (lf 3178801) (lf 12819112095) (lf 12819112095)) (lf 9076653869361651925158) (lf 129207314768067) (lf 135805726941383))) (node (node (node (lf 79791760533807327459983364) (lf 16980484325) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 15301910628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9298023808194401632412) (lf 15034163352)) (node (node (lf 12013756563) (lf 2023651) (lf 12013756563) (lf 12013756563)) (node (lf 1053937981860438178) (lf 105563317338136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557171361) (lf 8523604059)) (node (node (lf 102815008792731) (lf 3227907) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405347) (lf 139653010145376) (lf 3691405347) (lf 3691405347)) (lf 1035937878814244998) (lf 15504007331)) (node (node (lf 53330676293657) (lf 3277119) (lf 53330676293657) (lf 53330676293657)) (lf 11511056563710617518104) (lf 14832738507) (lf 57731273269289))) (node (node (node (lf 1286277) (lf 13503516619794991923246) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 12214919222) (lf 1384489) (lf 1384489)) (lf 69823216672815) (lf 122610245066955)) (node (node (lf 2080579607) (lf 68726725247036) (lf 2080579607) (lf 2080579607)) (node (lf 11611234469) (lf 126455112319016) (lf 11611234469) (lf 11611234469)) (lf 6644342851) (lf 1144037465621479582)) (node (node (lf 2214830101) (lf 3244303) (lf 2214830101) (lf 2214830101)) (lf 12685041813) (lf 128106595147973) (lf 486445941139210276)) (node (node (lf 8265006124671624773776) (lf 3211601) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064487963) (lf 7449731147) (lf 1049465172316979368)))) (node (node (node (node (lf 1204359) (lf 131407411962059) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 3342703) (lf 1351717) (lf 1351717)) (lf 846779546229620890) (lf 12396644407632502292496)) (node (node (lf 1695879) (lf 16040960233) (lf 1695879) (lf 1695879)) (node (lf 128104984289445) (lf 10201735192) (lf 128104984289445) (lf 128104984289445)) (lf 140200551833759) (lf 8389402717)) (node (node (lf 252215324504653832) (lf 141304358953151) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 11879702699) (lf 128655343566906) (lf 11879702699) (lf 11879702699)) (lf 6778593349) (lf 141302345490593)) (node (node (lf 2214846487) (lf 3293473) (lf 2214846487) (lf 2214846487)) (lf 101717107957927) (lf 12175256455500821782594) (lf 495453140528414790))) (node (node (node (lf 1105927) (lf 68726792429613) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 12214902838) (lf 1368103) (lf 1368103)) (lf 12685107373) (lf 753684)) (node (node (lf 1812111379) (lf 17248886993) (lf 1812111379) (lf 1812111379)) (node (lf 10994520702001000833058) (lf 15302008932) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 292766964886405152) (lf 1135030266232406172)) (node (node (lf 7969822186296669536392) (lf 17249067233) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751783085) (lf 138551887888456) (lf 106114751783085) (lf 106114751783085)) (lf 56630151028807) (lf 6778806307)) (node (node (lf 14966579355) (lf 3162419) (lf 14966579355) (lf 14966579355)) (lf 9076653868811560468630) (lf 1679437) (lf 9076870068535266394310))) (node (node (node (lf 7379382255801213173892) (lf 16980484269) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 15704563818) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244511) (lf 52233044189259)) (node (node (lf 1677893651) (lf 1859763) (lf 1677893651) (lf 1677893651)) (node (lf 1417261) (lf 125354526933016) (lf 1417261) (lf 1417261)) (lf 141300197728417) (lf 8523604047)) (node (node (lf 120409073885339) (lf 3350935) (lf 120409073885339) (lf 120409073885339)) (node (lf 11289668611578869858322) (lf 139653278580836) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 44535120453701) (lf 1876069)) (node (node (lf 88521357631641) (lf 3195205) (lf 88521357631641) (lf 88521357631641)) (lf 106115288719529) (lf 15906513101) (lf 7047028777))) (node (node (node (lf 1679517) (lf 17114718443) (lf 1679517) (lf 1679517)) (node (lf 26940786663433) (lf 12886007872) (lf 26940786663433) (lf 26940786663433)) (lf 96114251522628260181950494) (lf 999920078253867210)) (node (node (lf 84022336846697872777953286) (lf 141304224653501) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685025453) (lf 102266795671606) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 53332690051153)) (node (node (lf 6241361941) (lf 3178773) (lf 6241361941) (lf 6241361941)) (lf 12684927125) (lf 128107668906183) (lf 125909316706469)) (node (node (lf 2617548835) (lf 3195229) (lf 2617548835) (lf 2617548835)) (lf 2287666513556575436826) (lf 14027448523) (lf 61030211084331)))) (node (node (node (node (lf 1597587) (lf 1071986469458690218) (lf 1597587) (lf 1597587)) (node (lf 10773096719422698307588) (lf 1105925) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 35738222026781) (lf 14027448521)) (node (node (lf 927837191354318982) (lf 17248936169) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521225897) (lf 12215001142) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588751483038) (lf 8389369933)) (node (node (lf 101715094462613) (lf 140204310388959) (lf 101715094462613) (lf 101715094462613)) (node (lf 11745452199) (lf 119859653066816) (lf 11745452199) (lf 11745452199)) (lf 125907571876035) (lf 123709890896033)) (node (node (lf 4228112411) (lf 3162407) (lf 4228112411) (lf 4228112411)) (lf 101717107859607) (lf 120410416455883) (lf 495453140528185382))) (node (node (node (lf 581639) (lf 16980484331) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 12885991488) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021021) (lf 6375923735)) (node (node (lf 3422773267) (lf 1153052362330144976) (lf 3422773267) (lf 3422773267)) (node (lf 102815948431523) (lf 15704662122) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744829) (lf 69825498701915)) (node (node (lf 50031738724379) (lf 17249050817) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953460911) (lf 126458467762266) (lf 12953460911) (lf 12953460911)) (lf 6912794691) (lf 7181459523)) (node (node (lf 8191210140627843104918) (lf 3309875) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362543159) (lf 5436448837) (lf 9076870068535266164902))) (node (node (node (lf 630801) (lf 1957999) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 17046741118) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956087) (lf 50583642390554)) (node (node (lf 10268876947) (lf 17114783927) (lf 10268876947) (lf 10268876947)) (node (lf 3288703013) (lf 139648178307096) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 140202833862875)) (node (node (lf 120409073868947) (lf 3178765) (lf 120409073868947) (lf 120409073868947)) (node (lf 1466515) (lf 138554169589866) (lf 1466515) (lf 1466515)) (lf 44535120453641) (lf 55531981545509)) (node (node (lf 123705863954585) (lf 3211591) (lf 123705863954585) (lf 123705863954585)) (lf 12953526425) (lf 8707854109071898132676) (lf 128108608659625))) (node (node (node (lf 385041) (lf 16040911055) (lf 385041) (lf 385041)) (node (lf 2066251531580122365960) (lf 15033491552) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 140200686117051) (lf 999919527894007962)) (node (node (lf 100615985488019) (lf 140754468831420) (lf 100615985488019) (lf 100615985488019)) (node (lf 15906349229) (lf 123157516910646) (lf 15906349229) (lf 15906349229)) (lf 14161600707) (lf 53332622934096)) (node (node (lf 10537361557) (lf 3326229) (lf 10537361557) (lf 10537361557)) (lf 103366039732372) (lf 128107668971721) (lf 130307497435301)) (node (node (lf 3422871587) (lf 3318163) (lf 3422871587) (lf 3422871587)) (lf 270248416591036442) (lf 13893198023) (lf 61030076801099)))) (node (node (node (node (lf 73733) (lf 1071985919098699946) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 1187845) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311917) (lf 15101206733)) (node (node (lf 401425) (lf 17248936113) (lf 401425) (lf 401425)) (node (lf 8560081976655523119240) (lf 12886089792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356260913) (lf 139103322218715)) (node (node (lf 119309428007063) (lf 1153061708850118878) (lf 119309428007063) (lf 119309428007063)) (node (lf 16040452263) (lf 128655746220096) (lf 16040452263) (lf 16040452263)) (lf 8412634141899923931268) (lf 9445746397716005191840)) (node (node (lf 6375858207) (lf 3162411) (lf 6375858207) (lf 6375858207)) (lf 105015642841239) (lf 129207314784459) (lf 135805726957799))) (node (node (node (lf 1630343) (lf 130307900350669) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 14630821978) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472877) (lf 6308806678)) (node (node (lf 14161191059) (lf 1153052362061512880) (lf 14161191059) (lf 14161191059)) (node (lf 129204361715875) (lf 17046839422) (lf 129204361715875) (lf 129204361715875)) (lf 106115691323553) (lf 6510338079)) (node (node (lf 10404368998033204142098) (lf 3162371) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953460905) (lf 125359358771296) (lf 12953460905) (lf 12953460905)) (lf 127007083520195) (lf 15369789635)) (node (node (lf 53330676293663) (lf 3309881) (lf 53330676293663) (lf 53330676293663)) (lf 35737953443865) (lf 7315497029) (lf 57731273498697))) (node (node (node (lf 9887797121271134814212) (lf 69826438324303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486285992611741450374) (lf 1187975) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34638576148511) (lf 122610379350171)) (node (node (lf 1237015) (lf 68726792364093) (lf 1237015) (lf 1237015)) (node (lf 7315234853) (lf 109962437656616) (lf 7315234853) (lf 7315234853)) (lf 9445602263833815416992) (lf 140202699612367)) (node (node (lf 2214830107) (lf 3293453) (lf 2214830107) (lf 2214830107)) (lf 12550824099) (lf 468418346611163144) (lf 486445941139456068)) (node (node (lf 123708011454621) (lf 3195211) (lf 123708011454621) (lf 123708011454621)) (lf 1531963) (lf 6376005711) (lf 15638241481))) (node (node (node (lf 647199) (lf 140203773485287) (lf 647199) (lf 647199)) (node (lf 3837174995301750308872) (lf 15436144742) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200686117039) (lf 68725987057755)) (node (node (lf 819742003734659206) (lf 2089087) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3288719399) (lf 138550679928886) (lf 3288719399) (lf 3288719399)) (lf 8338874188302428700867) (lf 53332488618016)) (node (node (lf 12684894365) (lf 3277079) (lf 12684894365) (lf 12684894365)) (lf 34638307680279) (lf 8560262138234951729288) (lf 1062975421309026468)) (node (node (lf 11476967587) (lf 3195245) (lf 11476967587) (lf 11476967587)) (lf 103916399648923) (lf 16040714439) (lf 495455339819909162))))))
set_option maxRecDepth 524288 in
private def p2438034 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xec41c584571a1d250e50a89429a4307145c5cb8b0105347e4718aba9a3b149c31e4d1b81d218f268cc0a9014e0194031887517b6215445d4d1785ba0b5c2574d0d81d20e223c9c20f0f7a1e4c686494590061ff42da858e8f272adc68b872b0e9e02a405380a300ca018c1ea83cb153e2a5c4ac8abf12522aec42a8823128a1d7c55185010fca15f414f87931175256642c8c8e928b0f2c54b83d5153e0ec4133872b14b6287c04c882311c2238c3af85bd0842107c02f884512ae256442c885d10b625044a28abf12c626a4497808306562aac0df84550959345e39580a701460a6c152822f0fca34445514d0d956e02a405387bd1a1a208445e88c110ae1f9455187bd0e562112686cab70e5634343af4d15876e2f6454f4d0d956e1cac10785011a1a344e2878aa29a2314c43ca4d0f87aa2a7a686c0a9014e028c3f288bf053e15f43c9c857045e149c3c94d0b8e5602a40518763179e140455187e50af934264108bcc9a0f215c682c6bd12052f6e05480a712522f6a681c6bd0c7134064ab805e99ff02a405387bb118133f66788aa299df1ac435b8cee99f7104c4724cf98546094c54b4cf7955633d634788e099e7208c678c7c919b933be3378aa699db0c1c1574b8792822e1a675c4490826136a674cab319cf14c431c4ce5955e338e41188e099c311f426e4cdf90ae211266ec50f0ebd336e041886712d627dc50649dd9426277266cc4ef0b8a148a66bc1fd072e0dd2630c61f18c133561e782530545300e2208c0299a7173c2e5877899a321e412b87b0999f0f3c1d34ccb99963336353885111e9332e60d88f511ee1aa46014cc9976216a2663c5d500e61aa442a4cc58ba21472661c5d10a45330643c88be997f21d45594cb980c601940548855118132d665a885110a632e265ec73b0ef932ee65a884f109a32e65c88073196f110447c4cb591ea23dc21f8b909967010c0894b918d4a2e42658c5fb0bde22fa657c47d124532b63218722995710f41b94ca98a821eba653c7d90f61310e0c085d51885329619f84d69947145c3be4ca190ae241264fc8210ef1327642b8902993708bc3dc4c998d661be264bc44b045e0e1264ac4611865324e526882314892f96012801f0f862f92648c3030959323e22b890497ff104c5ff4c8d8d7a322e22b890698e731cc5244c89810611ac4b48a0b138d321e4638c8584521f843bd4c838d8e3206228890698ef11142218c7698ff1cf44694c7d84521f8439e88350ef531ee4bc8a13131131162ef8c4498f30f546134c0b87aa302a63bc84d00e527ce50989f298eb0d4c213837098e72fec522496d87aa0cfc26a494f8106253c4b64c7182ae19da637c157082131b621688f898d721240394c6990c6240a633c835117531963bf8c639042238a630c8491181317e4268c4298bb235c23e8c0c98b71ca43c74c598a62315e3948794984711c46114c5584a61ec2629c359090e102a628c5ff117d313e444891e989b21944824c4b863a025a624c5270f1d311e36086fd188b17844814c43909e01ca620c8590f3130fe1a283849303284c4c04c3d8d62241a61dc353081530e60da8498986f241c2f68904986b28544c14c338d7a241a618c449120d30be21e88f8985b18e42f5890298571b1c4834c29887a0f2426c4c27867e1372612c4330815308e1ac83a8984321ec30c88bc983f1cc43c84c1d8832239260dc85300e530663588902982f21d44904c15804a00843184c1388ee2de2608c35111a5303e35b8906981b0d441e483a898170cfc26f4c0986162412603c5a70ced30161a883cb0749300e21f807298030d441e583aa97ff211c47b4bfd87aa08a414e4bfb8e520094011876297f319fc4724bf78a5e1e3a5fac30912092fce1ae835b0035266e508899a97e30d0c4624bef925a23d25f6c83d11ed2fae29c86390bda1e3a5f4c5270c71276650889d897cf1cc44624be58a6215725f1c85912092f8649a88f497bf1b1429c863897bb0f245ec4bdb90ea22fa5ecc43d09bd2f5e496843d11ed2f5629c873110b61e3a4d1c9871416268a5e9c73311892f462e88072979f143c3b14bcd8e521d825d8c5c717612f2e17e82ae97931df43bd85d3109601ca5e3c77d0ef6174c28e4bbd8bfe2ef25e2c2c3103d2f0e436881e978318c43b180cd041e0dda5dfc72b10461fea5dec321012d2eee3a3801a97731cac4014bb78b920bac0394bb5857a10425d9c63b159a03a457b4bb18b9223d25d7c2b308192eb631685270a0213fa5d5c87b1252247a5d4c0ed01d62db25d3c0cd0c5d2e960a3840a9747055c3384ba188ea102a5cfc5090ebd2e760748386973708e41c24b998baa20525cbc40b119624825cac8d50e86234a5c9c8c710292e463518072971f205c40f82f70b9201ca5c6c05f0396256450a898a971725945c4c05f128a25625c3c93f000d2e163a485a710392e0e3a4874b00352e06003805f127e284c4ab4b7f92c6284c4f24b7d964e2116298878e90872114421807296f7169436f866e96f30d4c213840a96ef233c4658b6296eb11844824b738a1e2c9a5b8c53d16df168427f4b6d847e09045b5c0070106250c50a896496d325940414b67868a23125b2c4f309de20525b1c2530f692d7e114877c96bb2d745af822916c32bc41e08ad896bf2d741dd83b704522b725aec3b106e1) (ReplayFast.packedGroup 6 0x21452f811f19c203fa685c015002e1d325cac8d3172a1cec5dd8aaf06d635f4065495791a62aac3228647153e1c9c05480a50146297c0318a230c7618e4317862d0dee1be406f80ad0a4e033428084e30b6e0714065857d02522e0c3dd8ab717762acc4ab801b0e7e2abc3c98d0b045a349a4abcab714b6287c04c81ed0e82001c557893f0f2625045e68957104e017a5ddca5f14461d145dd4d8d8aa21ac433c80a9014a028c3808d830c7218bc3168527019a1404095857b151e2a8c6bb85310a1e2a5c5598aaf11ae362e1a8873b11a535ee45f88c110ea211c55987bd155d1c0e3818d830d6219e46bd8a8f1b13029c0528d77152e0f2426f8413087a239455d4d7f9b061ac433c8089010a2aac3748d7f153e35ec5478d7718ba2a5a6bdc0a5014635ea6bfc0a5014635fa381cd830d6219e405280a30112021403280610e062aac37486af125a2a7c6bfcd7f1b0f071c37c4d858a4e15ea6c1c0df1b031ac431d4d738b062a8a2a8c6b10cf20224042806500c2196c35686eb0d5624ac3808d731afa029405185511aff2a3c6bdcba70255154646488d11af20ec435880a9014618b43178501019a0ddc1078d7b0c7618e407481050a4e2a5c2bd83af07962a8c1178a930aa209ea6bdc8f70d62247446688c90152028c0328a230c7618e40748527152e0e443dc8ab30a622a8c2bd85810ee213c42914d798c5e35d606683729ae7196c03280610d561c04356808501121bac4958d7311a2232435886791aea35ec5478d7f1af224840438a5f0c7603a454b83af079621d412f4d79875235e26bfc08514be031407c4d7b814a028c0428a5f174e04ac09980c5079a03fa6bac6b11aea2a3c5d38d7a9afb037c31d4d7b814a028c0428a5f025604cc1c980c501fd35d620984491aea2a7c23e8d79952e35de074863a9aeb0f0c31d862f020612aa6b9c019002a196c3144d718152029c4378837117935be287862c9adb215c45d4d6b8cf21c826b4c20111a5359e42b878e9ac7149c2be464b90ae247a1b5cab70f260dac547872b0c962aac3218aa31aa71f245e7464b8dda192c3224d4b89ba11dc23e8d631535192e2a68ab70f260dac54780cd0c962aec09380a9014e028c52f8a231aa61eec3e587bd1a962a4c55982a303fa035c00d853f0afa359628086309aa71cac52d8a1f013218bc31887611a6219e434885091042209c02f89571a9a250455f89d50d7a240c31c885f10b214ea67ec41311f9192e395882319ea2aac3218cfc86d71e4c6a9836b0c95355e0de86fc9a572114559464b95760194031874f10aa2adc395864b157e1d843958a1f0152029c04c87bb1176215c5df87fd12061d9469c88e109ca16c4169864f0bca05c402f858f13ba255a67cc0a701460ec41de8cf88c972adc395874f0ec21eec3de8d2a86d7355c494874f02020dac6ab8ab70e56021c0318061144623e406e8015002e02fc1ab80bd058e103c54d864b11a6235c6b1cb67152d192e463874d1a3221d43ec891f0e02192a6b0c2590f71357e12c87b49ab719ec3174d5980ca01843554d5786d635646ab8d5b154e357634f88f89ab7193406680a9014a022404286eb1aa21c826acc9351aaf04043234d5382022adc4118abb1aa624d43234d558b5619da6a9c36b10422adc41188f71575353e49488f686d7033455b841306d620844118abb086610f454d8a9f1a9e2afc6a68d518cf218ba6a7c3c30152029c22889050956215c0e388bd126a2aaa6a6c92911e90dae3c98ab70e560dbc1b587611a97029c05187bb0f960a945494d498e9a234a6a3c8590f1d35161a28386885b112423084db085a2a6a6a1c8590f2135061e484de9a7b215c3c84d2f8a1a1d7a696c5050a5215725e0c6b10cdd239e0748d348f271e4c54987cb042208541078ab70e5601845118d3117e2239c5558bc11a5a0dd41b8850f019a104c551862f0c862a3c06e83c5015634f455d843d1a5e2a7a5e0cab70f262a4c10a82110f9634c4473872b17e2083c52d8a1f013202240328061144634f455d8d27151e350c33c8d4106ee2f0406e8509002e02ac05f80bd000e16ac49f894112ae017c3438675154d350e698862d0c5e14246944d41956e083c3c98a93042a08443e5872b17e234c447383b11a7a2aec2198a9b118a0d3421e8a9f0826349c5478aab0cf234bc3af8d3f90422f82697c211042a296c50f80990a1218ac003893f1282255c02f81c11a5d34f65558d310e56296c50f809900c2288c411875f19e214245518643151e34a4317869900be255c4a0893f000e02ac06e8377082634e2473c72b17e2083c37686471a7a18b4317875d019a0dd41bb8d270826239c55d4d3d8e562fc452d8a1f01321a3c3488abb00be255c4a0893f1a4e34b41b885090866001c54d8d3b869a2312693c127079a0ddc6938a969a73208c4714d3784721e5269ac44b070d34ce1aa8357003534c639588250a221d7a697c4af04ea044a696c72b17e218c406683749a5734645594d2994b6287c04c80cf01a62e02693c43316ce2a6a692c1c7153d1e4e3c98ab3041e029c051808700c61f6c14f822f049a094c16382a50e9e1f6c68c8abf07622a5c05480a7010e021403280631a1e349454f849908ae0e144828343068a215c54d88bb117e215447784089a4b0f6c0748a8e9a47240c42b87ae9a1f)) (q (ReplayFast.packedGroup 6 0x143c284862f1bee1af45f98abe9bff149c6fd4df78202296c50f86390c761bdc37c80ad0bba059c29d8df713ad2fce08f8dde885b154434f8aab155e047c52d8099143e19e43de872917e6191c080842d0c5a1424317878f17d61e5431e863906162ea405686bf1bfb020c0778969141625fa216c5370a72149c2a8869f0cf2047c5558bf30c8a191c55787290f7a296c05480a70146026450f842d153e18b428085110afa18bc6fe8abf125235c43f2879315261d841e08821117a353c42b84130f2208dc11c8233152e235c4918449090e12ac54d8d3b037e2daa6fec53902021af431d86f70df202b40e2854d0132287c30689e71bef28544b880d4885b154434f8679023e2aac5f986470f0602940518df7157e1af431d80df0c5e033409483d1085a2a5a6fbcaaf0e521ef44968d710f261d844108bd697e72abc6fb8bf3157d37ee06f863c97e71ca43de878314b602a40518099010a018452f8a1f011218b4280850f0a12368c551857b17d61e5431e854b045e037c5d480170c4a13d454b867717e6235c0ac8df9890e0eba6fbc6bd0c5a140431c8da38152028c29385311b4537d61a883729a67288c52f8d3298cf02a4053886d18cd37ce43f891e9bc718dc2af4bf39bc62fcc27a86769707021c0318a2314be2e0a6f8c0a9014e208445e88c110da1f4c55b8823155d376e3988859127d10b655f8937085a376a5ecc0a7014a0ec41db8a9f126e2f626edcab3157e376c4824def8e7a1de26f6cceb120937ae40984109707082c5c182c69bd302140308de7818e05626f2c50f0ab52fce5118a5f17e5378e042806106b20d740ac4de18a1e18d26e5c3db09a923b622489048e0703042054551823e02a4052806100ca19e455385510d561ab43918dcb11e223b43814ddf925235ca6eecce71545376e05480a710ae216445e8837156d376621984909baf2acc42c8ab6885b029c052842c9bab02a40538821104622ec4368ab69ba709343d84dd1808609ea6e7c0430ab9373654f8c1d15351c0e55f86c70e052e5635986388e071c0c3298907068604d422483eb1729372e49587229b2b0d5c4694d598d6e240a4b3c73b04521f5c3be47f788a22412388c015003218a22a8caa71ab21c4408f806100ca19e43fb86c70d8a1b2455f86ad0aa22a5c46b891f124636b42248487153e259c1d8836b07822a3c54983510c862a8c317862d019a143c6ca837492cf2a6c54f885714b6026450f862f0c5a21d45598d7b1b962abc394850f0a2214244628d3b0f222a8c1a58643000e2a3c4a38d29142210544b384a905fe020a6e5c0a9014e260c4238aa31b931f7c4604dc78f26371639587608aa32a9c3638abf0d921b14317862d0aa22acc6b9c8d510ea247a2a8c5511af63714224892510ae35cc31b838387061e5a6b9ca5b0132287c31e85310a6e2a8c3218a8f019e2db46b94dc594b6026450f8dc50c7a0e2c1c3853706922db26e2ca5b0132287c31b80e9151e190c551850317521e5446183849b870e1c5d483849b83259c0414d2b90ae21d46c68d2a99c314c431e498390ae21d46c68ab312cb1f0c42247f7954e296c04c867919c22afc32886531206241c31c863b061a17ac0cd84e90166020c4b28a151306277c317862d02c216c409e859107d61fdc4624dbf8892242a6c4c7d30ef10dae1e183bd153e0dac54b4ce19ab201840328d890d5a1c441d880a5014619e42a88a9719c22a7c1e18a8f0c5e18ec06680df025136266ac8711023e19e431c8dbf0c5e18b42808d890c862a8c2988ab311aa33a448f4d898c7618e429380a901462a3c3248d771b12040c2be8a97153e235c48f8923089212ac209888f11ed36fe03080650d5936f639c88c499d321d46744dbb8d6635da6dcc8471a9d35ee05480a70f7635ea6dbc857117936d642c89029b6711844834db1838e1bfa6d7c449070d33e61e28cf9152536b64968cae9b571acc31d4da98d66361a6d3c35311a5369600b81571aa9368e2bd8aa29b430d4c2044d9f8cf223826cec37306ee08a41ee4d9b8a0218b26ccc4131b2f19e44724d9584522aba6c9c20f0ec1364648b88149b1f2adc43788bc9b1b21d44378ab30e622ada6bfc7d90fbe2acc3948aae9ae70e2446187909acf02a405187bb0f9235ca6a5c4191535349e39e8c1099c3029c052892d19c13456398878e978b1d2c5e24d0b86b210225eec5271acd128625086f8975b327445e4b9588162a6a4abc8210ebd2506394893f84721e42381c651118a240c2c287270fee215c40a8ab68e031d0c40a4551814e02941d88d1486d7029c0528bdc823f1ac433c8089010a047c55f86e90dd61c0434f865f0e062aec54f8c8b120e239454b844908a2104c54d83510815047e0328061023e1abc36b86ac823f154435886790112021452f8a231b1a2aac3728d7f0cba197c08f88c71196191c1b5863b0c5e037c066893f019607b400d493f8202296c50f863b0c7218b431780ad09c6001c49f894112de03540b386f8823f02140448d8d0dca19742a886b10cf2297c511811f119e0d541ab801b06d72eb431c411f8aa2234c393808501123634372865f1afe1ac433c80a7014a297c5118957125a2e541b5873f0e82006c3238d4b024e047c065436b9b1a24b46bf86471ae22abc49680a501460dac6858d2707ae04a2693c0a7014a) (ReplayFast.packedGroup 6 0x2fea00dca370035294e5178a64947f294c5304a1b9486297a50bca5714b928565278a16942728ec50a4a11944e284a505ca4b142127fe5238a0a93ef28ac4ff49ef946627da4efca3f13dd125646c8494812f288c04b49cb9446277a4dcca21139500e60138038805f28640174051803a26e2027c02700a10136013804c8093009c0274031813600c2022c09b0089011e04d8048806300c4023404580620112024c0310091025e50d80968027004c04b40118022025a007c00f012d006e537801a94cb299c00d4a61950e006a52fca7700352976545801a942f2a0c00d4a1594e6006a509ca610035284653f801a941729ec00d49ff94ca006a4fbca6b003527be53a801a93bf297c00d49cb94ba006a046c08d0035022e045801a807f00fc00d403d807a006a01cc039003500be017801a9373285c00d408f811e006a01dc03b00350d3e4e5834e80bf272c02f40079396001a4bbc9cb12ed020e4fb8082929727dc4a5498f93ee263a4aeca0b12b92536505894c9293282c4a44969942225a24a3ca11128d264e508899292fb28444be4973942225ca4aaca1112a926be50a89ae936f28544ff49b5942a27ba4d9ca1513bd268650a89a092e328544b8496b942625aa4cfca13133d265e509899692f3284c4bc434f93720d3a4d8c9b5069d26be4d8834e92d726bc1a7496993660d3a4b0c9b7069d020e4b5808292bb25a4041405f92c2017a4adc95b00bd25364ae805e800f2534003494b9296001a4a4c949000d251e4a380069d970ef47654ecf8e56231270bc7bf1c2d2ea60198ba896db00d45b64c43814a310a719c03f1c6536963138da4997724dc65d4e238e52388a749c73d1d2531de4238c7699af0d6c66b4cb9814e32e2620c7311881305e46a8c169c6300fc718449586b61252762c8d91d89391646c8e449c3f0f4470f4c2586a630926c5c8d91b153b364948d7a99a31d1c668432d813e0cb25e1c74317850cae04f832a839302740e441cd813a07320e5c09d039508660118218842f008c10b40ef806603ba122c0350489090e01a8242848f00d4123453b806e14ea289c0250a25011e00f8046808b007c022460f8142183a306c0a10c19012600f804881ab008406a4e1981523862633c7d318cd35c64948d70998b00b46624dad91ae36b2661c02d1985152e01f854a8a8b00fc2a24547807e151a2a4c03f0a911486016852080a300e402846238152188a06ec02901b90d06053834083c702940f141e9814a07a2026c039009907ae05281ea809f00e40274bcb85a22f2a0f2c0a503c92ef601f8bbc81f300ec07c40fd807603f207dc03b01f5098e01e826284bb00f412e40ff807603fa28ec02d0a39079e05281e684c300f41304265807a099212fc03d04bd148e01685228a3f00b428f4525805a1492116c02b0459395e0528e569c0717147014cd9805a3362765c0e9071608bc68e87b69d93087411282c69d8f230c1a382170ec13b161ac8e449d87012c0984ec18b4a19ba75fc7210e3607843244ebd8a6239f275dc1e118153ae641b88f69d6f169440a4eb58c0217cc45f4eb3917217d44604eb18b4a1d0c44088149d5f11246194ead80961602755c5a50c053aa60aa8b789cb30f5472c4ea788ce2412752c04b02653a8e403877a9d431b1c4814e9f901a19d274ec2a70ff93a6e0ba84d89d3323544904e9787aa135a74ac51b0f013a4e41f88150b8a1de2748c1af0815310e47b8c4311f13a3e41c883b00e53a3615d840892c7258c0414e8b8b322052744c2eb058d34562988d149d0f215c35889249d0b0c3418583849d0711a4740c6c3120d39fe35e86fc92bf017c4fb895e9cfb1b1c31c4e7b90421dfa73cc8b90b9e22fa73bc1df09b5250e4a1800693a328444e84e7586020bfc1c24e7385821022738c9e7139f28544e74e6f809604a2736c20504061022735c8cf0e7a1d04734c2c70811399e43f89269ccb102c206835f058d398e42b8c189cc308fc39a87909cbf1adc6da4b7f8c1a2dfc0414e5d8586102272dc5170ef139661148c748e070d843814e558a4e395272bc1a302ea079272ac6050af5394e20988e29ca319fc4704e4f9276188445f4e4d8a361de2725c22f01be0e92724c411081205e45c74e47884e1352635c84b18d5275650989d49c8b094c1d34e43868a11841f94e4196ea241471fc45115e1125612c83ae892719bc17b8179176201ca1d6c4950122124a1d2c3ad11960e9262ac8d918a938f6298863e9c7703a431f4e398d2a23940b486f89c6f11a471ac6d1120d357e3a388d91abd38ce2a285f10bfe22ea718c485177938be18d82c69c5b1a9c354807285230a4c14885829c571aec37e8e298bba18e2713c4c9096e0e9a712c1b5092d388e3de87949c430dd41b8818301b9387e23d80f5075138765878419163d2f1e5e38e1b805a1df270cc5cf0c45385e3948cdc9bb310f46ec4e15868a384e22583849c23143c5924e0f843e1dea625c03d1895383643e84891241382e19a887d117d382624789229c0f19c433984fb0b553816394872b16a1258e50989629c0713bc2d54c77948e31da5f9cab3085a2aec55786790c5a143c55188e10fb23752502ca13140910b6557842d0aa21a7c55980a9014619e43168bf30a02143c3238aa31c031f642c14df79bbe2afa5f9cab30aa21a7c55586790c5a))) (q (q (ReplayFast.packedGroup 6 0xdc5c49084a11723141c383850e6603840728b6ca1130f5c63a50878e8a1d1c50a50858bd2420e0cf8b68a1030e1c1848388a0ff1dcc3ba85d69df3233c77c507d8022004c01d507b8d9631a283cc86d0f6141de050809b0ac22a8283ac6cb120541ce1968246a0e31b1c59a506f8c3e1c92836c33d117941ae0f084d8a0d324d447c50678a7618f2832c199060e2da2831c3f10fde2412830c6990d2e3d2a82fd05516d1417627a85f70a89414635488f8888311043549050a0b7140482cc0cd0c61306e4288c1aa0af142c2ad50559f722312827d04f014a02a408f8724a0a71cc46a3505188823ddc21f8e2ca09f02940548722a09b00dc019863ca0972544018504980be27aa823c1d909b5411628590438d0618b2820cc450bd2157a6f1cde3022140fe34a903d883a2392800c35b200140ee71c8f5b1a0140e6181830b04f940de20d88e2a06b09f413d82d7065940ce41588e299fb19e467e5031877e40be0e384aca05b1cd41198790a05713bc2e2851ea05314c42ad502792aa256a7cbcf97118940965b2851ca04714a431c5021838a05bc37c5007860209f23f9d007039507ee0fd87f2a03f20bc5c4501d9dda19d280dc5f70b55402e805866ea03320d43bc50178c4e0d7446950158fa61cec423877aa01f1a0480750138a5213aa808c35b0e96234a807c1370ca5403632985b30cb1402e0d78674a0130724803c95d1319401637e85b90df13fb63e780431fd9400e12d87b8a00309541d34fff926e2c527fec239187d3fee397872d0b822e027fcc83d11f93fde41e877e9feb0a9c40b4ff38142027437f4ff18836238c16a83f09fdf11942318b689fdb31142f5855e9fd720bc5304f4f868a3d3a7f4c90708c6119447288e10dee3e5420d85bb17153f9e1f883f5069a04fa7f2c5c30c453f8e0e384aa9fc30654059813e9fbf010c0884fdd833e1aec5b44fdb8e521f043b14fd9802227da7adc6931eb53f5e056863a9fab2e245b486c11f2a31143498f2d0df91fce3f982b09fa7167c3114fd1816618ea7e7c1910df13f364c08d00985b1b3c6164fcb8d9e31a27cac6c11f293ef64b18fbd16d13f262888b8a9f8f034c0894fc591f223dc4298b909f87258c5b48f6f0c5e18b428885091a0203444a14fc192c62da47b7862f1f7f034c0678fbd9a02141c4a14fbb8bd618e27dcc72f0e5a250a7dbc85916853ed631785bd0c613ece39e877a9f63258c5b48dc1128e34047b785069f5f080c1624fad8cf2366a7d5cb2308962c027d4c35b06ba285a7d3c6bd0c753e9628786309f47026c04f827e9f4304d43384f9f86060c2c13c4f9d89ce23127cdc96316d234047b785110c69141e283862c9f3304d41f94f978c5a1c9c280877e9f2b311437b4f938a1e1d9a4d1c13f13460ac27c8c22f1a853e3e3a582b9102d3e360df84aa9f1706a426d4f898026003c01e4f87808609f27c2c7fd0b6a200a7bdc73b106a3dea7c1c73d10821dfa7c0c60b1eff010c2b04f7d8e763dee3e9877a9ef31cac41287fc892723e447a84930ce13cf622086a30d4a3cf27bbc84311ed3dd62fc8e029ee721844824f7190da1eba7b7c6910d1a2e227b6c68d1eb51f363e68bce9ed720cc02f8a029ed311944834f67956229f45c54f658f9e2ca22a7c54f0ded3d8e39b88c49ec308dc1198b6a9ebf36d45a04f5d8cfa3d6e30586f69eb306e426d4f57908e22da7aaccd30c45091e13f827d03de091a7a9c6050ded3d462308b9a9e9f11841c34f4d8bfe15127a5c46508c62e2a7a4c8cf07513cc610a841506520aa47984f4788a230ca7a2c13b17013d0e4b9895a9e8317046804f3f8142027437e4f3d9086300c47b4f3b967e1acc59a4aa7954e004c007801113bd3ce6289800713a53cde394872b166e21fc59c4f279e4e04f279ac18f0166057c09e4f338a1214ea798c82705c5110647a88f90882210a797c35b04bd31ee0c781370276072463d80ee9e5b07244a6898c8bc700dc2f1853b000e276a795c68d0a2218b2794c729166d3c9e61a8b689e473c8c792c6bd0d8e2cca791cb470d662cf2790c2b510353c7e2f985fd0b013c762258f1b883212a278cc2c31c913c5e5878b1f1e2b112c1f94f138ae215d445d4f1193fe34e450a4f0f9e1e2b641e28ac29e1f0ef41dd8ac09e1b2bf44118af89e1706bc0ad4f09878a010c13f4f07968e19fc59e4f05969e1f2c5764f0386360c7c1064f0184ae1ee277fc2c31d1e205a77ece8f10293bee04a85f91df3207c53582c49def1f643d74ef5836603f2779cb0f1b662bf2772c5fd0a95350e3988d429c7f38fc7724ef188a211845784e3f920e36cc71f4eeb9dd63bbe5ac8823169d3bb60d781589dd72d647708b4e9dd33814773c8230ebd3b965818c8b15dd3b8e50a89ff1dc31cac3af4e1b8056386a69bcb4f15da2d5458087291a6d3b7e04886e89dbb00ac01483749db71d2c373c35511a51b8e37380930dc53b66047808b0dd13b5e44b88a310293b560d980f89da706cc07f4ed18e8a1eba665c35511a608041b84a8b86e60de41aa822c809f028c0274a87959603a457a4a8385ca205a53fc06f02b129ee015802906f129de01f803d0f7129d639488c494e70dd41b982f3045929be2d384fe94d72054175881e94cf071c1df84ae94cb0d1422583b31735298610a8bcc94bf24e46654a5d8f7a) (ReplayFast.packedGroup 6 0x2c0049110a22701ac006800b00122f9c888c34513de443e2138408a21b025c4428889001a002c5278009141628bc23b90db1465442e1d8829aa2131ac44934e8188ca3a02883c4ad02d212a2882c6791add38a62ef8e28a20716dc2dc862ca1ff43e4255816b02ce18ba87cc17121df05b431750ed8d661bda872c0e90395433e0e290c98d221be2862c0e902194196128833306453b4e465847712661b5c4914a7b849e11e41d2438d81d60e1a1b1cb89033a2da2035c00d001600241a1806b071a295c53d8a3f126e28dc7698351145e115c1c38363218a03ac83250c5871a295c03580090016003453d8a3f126e28dc1a88a2f08ae3b4c1a18385045e232c4678027005608c411f8a2b14961f6c14f889f0f610d8e1b18a4706861cb44625065871a295c03580090016003453d8a3f126e28dc1a88a2f08ae24d45218ed30686288450c801d12863a0c4828c371d0a2da21b1c0090016003453d8a3f119e00b4015836294f743240358a7b148624ec51b8ed3071a295c006800b00120d0c8628a211432007422884190fee30747f88c3707e60fc4255816b0d2e2e2483250c980d629ec521893b146e0e3452b800d00160024645890714a611441ac89ee9da700340058009076e433a53dc68f071a295c1a18a211432007447288e121de104c1708a47105a3e5476986c306a628cc81f8b891e962da41a88a7b120a28bc1d88e84a117119c74289049da73e5448189071442286400e8901061a38e487686f8871b01ac4978a430012002c0068929147e1a3c1c64e1b8582205a1c6c06b126228dc004800b001a24a48648a3e80d73b4c87288cb00d6295c490838d145e0ec42248343070a08bc1c3891f0d6200340058009119e288450c801d01d603b431c85270f72282c120823f215501ae872806b146e3b4c1d8800d001600244678a21005a00740158e1b2116291c3be877f0fc21f4c4108835108e27dc5058a4f147e350c39888590ff6238c470841f120608dc6a38905084216cc846508b9da60ec40358a370686288450c90f906a228bc22b838706a628cc71f8b75186e0674742894f141e0ec47428385001a002c004908b13ee08e47678866a1170ec4510800d0016007400487db07b2282c8458a10a1f300340058009219e0034004800b119643944678ed300d628dc87c87b114160ec41a18457070e0e1411c8a2b07b20034005800921fd440609590ff81d2284287ec6b11c7d43e61d88343045e0e3c87c4e1b91960d0c46787bb1c36291c3de87cb149628ac3d88c55045e43e651790f388ae0e12872c06b146e0034005800921ca295c42b87f713de0d646478a2ea1cb21bc527800d0012002c43a8a0b0e622fc21b1c8470efd01ae769800d001600241a1806b14ae0d8c43a886f21f90d8e465800d001600244908449071a28bc1eb90e5142101ae769800d00160024467802d00560d8c51f806b0efe43cc1ea8a2aa1e7291c1d8834321e61fa446290f721fe43e447150ff8d321a5c397872d1442286400e882f0ea634043188b87019e0f5c51350f3a1e6291a035c00d001600241a188cf005a00ac0358a470efa20d43e990fd949e2f9c505406b801a002c0048a3f0762208447188e100d201ac3a788550fd20f5487c89f6a1f71d5c31850f982e21a5c1a18a21003a0d4c1a88a33145e106c6d9846116ea2e242f68c3f1d0a281c11c886686c730bc33c800d001600241a190ef148e0d8c51f90f791c243d646287530c590d8e76983630cf243bc5238343106e43ce7678a4ea1e318340e186fea1df233c016800d00160024015877f1042211c4708a3e86c70d8c47b50ed83222e2a875c8e3147d43a636d8baaa1c306c409450dd8dba025a769c35306a229ec5198a2f082643747698a5721c228dc71f83b70686288450c801d1c860fc44828c37187e0e1c25584a903320c1c0fa80b302be0b445b48b891f7a30d43418fe0a1c33b4c52b90e1001a002c0048351145e29ec2098353146610f451f800d0016002446888e51c8619e409a86710d0a277a870c35314660d4451786b11b653b4e86e800d001600241a88a2f11960d0c01480271da6248c48f887d10f6025c24081a7036228dc09483b7173a2842769d0dd06a228bc53d88cb00ce00a401380091da643848728a27025e04a438490c1096a2484873c87d10f6025a872c34321c703a41de8386a1c31ac4006800b001200a401381a90252437e6bb8a10a1bb0d445178353146600340058009119611242308a57124221d44378a0b149e436e3988b66a1b31ec41888340a1af1ebc3da887904b94356396872f170d434e099812f034a079a868c8371029433e1a88a52a19b06b433b50cb8a2214245c050c9983a4312863c1ad092143161a989eea18707ac0f18709034e248a860c1a903cd42fe417841f11d542f6420883f00e542ee11c8733071242e60758946a16f01bc0368854a16b083c859c41306ed42c629890af8f8e1e52856c5311a3542ae29b853916d542a6221844500e52f4647b88f5088611145e850a78d6218e2852c835116d428e276854a9c771aec71d50a181d22b5a84fc17b081d427620582e908210c1618281f5055d426e61d840f06323a2284cc2290ef5425e21081c1095d42561c3908108aa258a849c487081142465558011001e286a7b8c7431ee1423e41788e2a11b)) (q (ReplayFast.packedGroup 6 0x1e440c7913b223217ac0b585c117151bd61348a47005a00ac1c6c7d3197909a6006800b00123194517916921be28dc013802b220212a419286f5142609a43f289ab054a08bc1ec917284d3437c51b916918ca003400580091a7a440425586f514260e34254826905b6288450c801d13ee0c9c8bc8f41144e190c52181bf22f637044ad86bb0b76170437b517b801a002c0048a2f22d2437c51b8c65220212ac13484a905b61bd41c689f7064e45e47a087cb143200744aa897300620354318875d0a1209ec11889469e833194517916921be28dc5108a19003a03a40dd8d77071618f42f4823112c63d047de438d98ca28bc8b48349071945e68b48c6521be43fc51b427186922312134c00d0012002c37a8a1322d2437c51b8c65145e34f488084a9064a44641178271135627dc13482390ec2292c393872b0fb2285443688e30f6628fc2b48837117526ae013802b0fca0a7a37ad16921be28dc632910109521f2437a911905fe45ec8bc850d0ece1d7c0f782690e520914195899b135545ee88086f5223208bc3e4916921be28dc63284a9064a009c01582d706522f345158a4b0fb60a7a8bcd16921be28dc632910109521bd488c82ff0f9212ac510801d1ade05ac5c489a9065609a47c95119945e0034005800922d2319461f89ef11c6446237ac7c921be28dc8b48c65145e440425584a91442286400e82db1ade05ac2e0895b1a02264c37a838b070a063c4618349068e251c2828763042e09d419385610aba17744b146f5944235bc2e0801d22d2437c51b8c65220212a416d84ab02d62e244f389a90f920bfc195826f0a1e15842ae86f5227b1774307513b945e0034005800922d2319461f89ef11ca44668bb8a3ea20301ac014802b21653c460e38d871e171bfc2ef860c98cb01ac014802b21660024005800d145e437c51b844b13de45dc51f845714ae112403580672232231c632886f220224bc78889251e16452286ec5310c193c4649790dd12493196006800b001200b40158c651e214466006800b0012437c51b8a2f089627bc8bb8a3f08ae295c472913d125e44ea880c009001a002c51790df146e112c4f79177147e01ac014802b2201444634788e4a2030ddc89e8cfa9a7b01ac014802b06ee104c517800900160034880834513de45dc51f88e500d600a4015837708260024005800d145e44041a289ef22ee28fc34b869921be28dc69e8a5708ae45a45108a19003a238c4828c37120e12ac254830303260b6c5c54d3d8012002c0068a2f22020d144f79177147e230c88886790d1e1a1452189df0dae45ec209917908920df44978c172276249450591191a7945e636b9178a2f701ac014802b06ed45e68b490df146e12ac0dc892f0e3d45de0358029005645d62198376a2e728448b8c0e9071544460358029005644428b5c5090c59440686f8a37145e01ac014800d001600240159101089627bc8b58377082610cc8b7ca3f227a23928b5d0df146e28bc880845714ae24bc8b5516d9ca60dda8b5c00d001600248808a2f21be28dc22589ef08ae295c224806b005200ac89d88d506ee282c2098433147e45ac4928be710de28528b5c00d0016002436b916313bd437636d90dca20344048b4d0df146e0edc51751679442286400e87950f2217ac5b48b8922cb14443af85c10c59458e34288e4a2c314448afcf4301a94406517838701be437c51b806b0052009c006800b001200ac1bb8413095606e4880515d8d0a18ba8adc78d0c7145662448408a2af0b5c25451558d661bf28a9c6b7191545463ed87b0a29f0b04208514d862e205a8a5c321093144ee86f8a37145e01ac033800d00160024224844b124624844f786db0dba1b5c89d5149858212242084f0b8dae3c2a8a3c92f123d09c6192822f004e00ac3dd8271053e28aa8a2c6cf228714b431c4ffb9442286400e862d0ece3fec3b1514188ae2e7289fc943210944f63478a42a2773c2c04b831b0821437e86f806b005200ac21383769dc7208c771513990be258a88fc02d00561eec3e2911ea26f11a41c3819d120d44d62de88e0a26702bc09e51318a1a16e42ad512f805a00ac3f08780a25b1adc4838653089204d42055129929a270a88ac9371949437e006800b0012437c88a8a3ea1c711841a290e2a1bf28cc51790df14ae444c2308345144228644828db3186e0e1c1c28e85033a020c4d29128a25720b434b88e0a2530d142308ff100d600a4006800b001200ac1ba837707aa104c4fb88e307e208c483182b0a1bf01ac014802b21be12c61ba84b106ed44962f3912189ca163a86fd121145e437c8928920a24f232448f4fcf8d7e3f3a886c0ed0c75437e517910d0902448489289230d6201ac014800d00160024015837507ae437a892c06b00520034005800900562354889837506ee282c1ea83d7084e27dc5088a33047203a41a28388a24725344e18422a24301ac014802b06ea13241bb511f997a292a88cc00d0016002446388d52232282a88ec6e10cdd446e39388c4a23300b401587bb0f7a1df452351178dba248a888ccfb06ed4436517910d0636221c445800d001600245058a4f22222f9a88ac06b005200ac21e8376a22701ac1d88edca22300340058009068a444423b89eea21b025c4428a4f001a002c0048889141601a4163910d222628ba888c06b001a) (q (ReplayFast.packedGroup 6 0x34c45c4402b9dba09a41e48a3700ce45dc5199101222612ac2288a570053019c035802900560ddc8898edd04d20f240138a4b11b221d404b806992522482033c06b005200ac85980090016003451f8ffb22263b74134838d148e0f2c4fb87cb079228dc510801d1a7228540338c65212e299c471882d0eba01a45c48a3b13ce290e0218f7f227a1572034c02714961d0c1348edd07960f2446c8069104221b43ec90d914853196006800b001228fc1c68a471a7228540138a4b064a21b4471882118ca290c5094c65801a002c0048a3f1dba09a41c68a47079627dc3e5806704ea1d747bf855d0bba0e34523882d1ff6288400e88e50d1e1a64824860e80cf009c525800d0016002451f8edd04d20f24889838d148e0f2c4fb87cb1a7228543a1806b00d2019c014802b11c620844369193064a290c51d804304f608bc1bb8447102e0fec6324a439dba09a41e48a37004e292c3ec88bb0c0a188452181c7232b1a3c37f5193871a291c3e5826911b2003400580091e1209e4509822f194d3fee006800b00123b74134838d148e0f2451b8ffb147e45f6417901f883e238a7fdc00d001600241348edd079627dc1e48a370652444c1c68a47004e292c46c9177146644047988a6709522854521844908a2295c43f892b12413f261948a669127224c3904fbf8fb6315272ac93711ed009e76e82690796009a515c531172900b631e822f01be0eba013c00d001600244fb8a2b146e0e34523802d004e3efc521901f1422191c0e3919314263f2431c8e550df93f26006800900160e3452389f7203e28448c98a131f7e191c5218269005a009c35886bd0d66295c8cb88d70a4e15ec2bf88af1132247a7dfc00d001600247fd89df071a291c006800b001227dc3e08a2b146e1ca48898a211432007480f8a111f9208541088beb228e3efc71187910a6e45f4317915d0d0e1a0c51f8b891a0245dc5b48b8714660c34183910123170d341f8517d871a291c3e08a211432007406790ab064e0c3413e810b09593efe1c68a47042208545108a19003a08dc1368b6912c646540698fbf0d062e227e4c38d148e0034005800913ee3f6c28485110f822f344108729203e28445158a372226288450c801d17d6451c8be8791233a3f247cf862f16d21a1c5c4517d871a291c8a3800d001600244fb87c10e522fac5108a19003a3d8406780e30c5e45748bd8679147e353452b514781ce451a8b3c139089e06827e4c0cf01a609ec13c81051f92451e364863aa03f3b741e682689ff73b7413483cd071a291c32686ed001a002c00489f70f8228ac51b8729222628445f59197203e1e4442b8ffb01ce038c8a3918b04222f3413d8279104204141928fc90c5e1a648be88bd126a28fa8a3c85704d2219452b88d70dae451a7fdc38d148e444c5158a37001a002c00489f70f8209a4376864d1422407c8ce87290f22215c8cb8beb0c761ac48cd8ffb0382459c4328a5711ae451a8cec329042a09e27fdc38d148e0034005800913ee1f045158a372226288450c801d021a044406980cf1f9212b413c830d042242aa7e4c38d148e288450c801d06520c9c13a8fc91ff5466e0dd819f220212aa80fd197071a291c006800b001227dc3e0872917d628ac51b9113046e08cc8c5863b203e06ec0cf9199822209bc256501f846e08cc8c5838d148e1f045108a19003a2da485589b5019e18bc3189195021a144413681c10d36407c5e6518b9442286400e918aa32f0e34523800d001600244fb87c10e522fac5108a19003a18f4711878f01ce038c11b8f6116d2142427589b30ebe16d43f68592a32b0e3452386310a121f043948a2114320074087811301ce038c0e08f6104f609f410a832722cd464e3e085310a1e373a8c8c421231f1a2c472518d8d9a241a8c5c0e701c642aa8a6c25f063e45328c4c6850c59461e26c88b109a946162988e22a307154c13d5181864a22ea8bfc6050af945f61c68a470c0a188451d850f205145ee363863aa2f3186445b5173988a183a8b7c8c5016207cc4b5516992a2011289dc487124144be22d8b8aa23f24a44914caf91ae32ba88cc68f0c5943ae4388814a1cf104c8884edd80d63b7286fc66f1fef180440a4f41910a1b7c4934e7b8322064c4834d3d924e225c4914c77890e249a4d5c31d04bd0e36016802b13560e345254c6584d2236403587b91bfe0eba527c1ab01f126ae006800b001201ac0168029005626ac3bf8821108e45b451f49ab8e7a293c3938a2b146e1e0c006800b001226ac4fb911f04d201ac5108a1900520074015837506ee0f342098a1118ca295c42c89051206351c3fb845b08b217a44f7896322ee28fc47188e5105620a434c8d0098cb104c4639113012e319463b4097882628dc134806900ce1124243848d091e12ac2238097038e43a45214c77918e09a4035800b1242248c873887d0366097c1d74c65801a002c004892f125245ba511c931144528be3938e7a945709a4035802900560f241ba4a2388fa24824d5c26900d600a401583cb06e90bfe18482ff09511bd639e8ff684d301ac5118029001a002c004802b04d2291c1bb84130dea28ac897882118ee43aa37ac00d0012002c37a8a0b00d600a40158269148e0ddc2098c65145e45a486f8a371442286400e911f095212ac194832704720e14461838b0f2a) (ReplayFast.packedGroup 6 0x48ae5b49229a1f22e226eed2251576487433c88e1104218dc6ee92278a021de2912c8472426292c559921d0ef6083c3bc850101be2fd455180a50146019484c8a930f9e147431884ed019a04ac54780e900862a5c13d88d9045e1ed25fac0a501462fd290ed21d14964892098c133026202ec07f52259566021c04280890c7645ec7d39219154e2aac33c8bf30d3e18b439d8abb2447140464f88e0a443208445d47b7918e1eda90eca4b15661f4c90e521f878a010c087521d94962fcc90c863aa437236446952139496484c3ec8ab2a427484c05480a300ca16042c184ed0a45486605480a50d621af438e8aaaa427292c55980a901461f542c085830a4e14046eec0a9014a18e435886bd1556368e38e8cf98cf218b25fac3b1026233e45474a4b8152028c5fa8a4b19ce2a8c31c85270fbe1602525caaf2426292c33c842d1556377455d4bf597ea1e0c05480a301121eec3e1921515452fd635e8aab010a021c04486c7154e029435880a90e3a1a7c55d86790d9e1b4452d8099143e18b42808da30c5e2384472816d0b7e0b845c48b6910ca2fd43cb5213955e292c55586bd155e292c55588ff011202149094a4b9496413a909c6e92425485e30686fca427021c042808900ca18e46d185010a46336431684f10cf648463378aa69bbb1af452d8099143e38e44708d051f9630cc417882d10ca3f3c5c54a4b926a2aec6ee87bd0f06296c05480a30132287c044867911c220844118ab70c5e18b452585010a1e215c55192110af5377605480a50e3a1ac4481885710b22adc6ee87830152028c0449213242b16048518582a4271e0c3a780a90146022403288a3242215ec5b28522a423152c27c84f51029483e2808da29c8f029c0528e46a41b20fc28c88150bfe13fa905c471241605dc5bc520b87920dca904c41915dd481e19f88b8a40b10cc6d0400b91aa002a901caef1626376c5875201875626ac1d451ff830a33148fec01701b947ee161881ca3e70dd41b8818323e547e61a9837123ef10bc2188072a3eb0d543a0837506e21dec3be81830ba647ce17b8072a3e3253c50751ef8cfe1adc32a51ed86be0d8452951eb89120b044438927118e205a8f4c8cb081610440c382e900e5479e3a0877ea3cb189c3128a52a3c717540c38072a3c3194432989070bce065c0578161061a25746e08b69130e251c7dc813d23bf0d2c46251dd8d6e356431685110a1e194c4838f950dee065c1868b7ea3b747643548e2d18be10d447b4f278cb219440cb81651e4d476647c88f5086e317a8ebc7db23ab09443d84d2f905a34ba8e9cf5b0dee1be43048169171547462408922a39f24b4445847f1241473654b8011001e004c52951cb8e7e1d0452951c9926e471e19f88c0a38b23948e1c6f1095547064828c371cf60c0c5b451bf91ca3fc447183f107e630dc25584a90b822e2417e818d16d146f65908b111c262bfa77cc3570e86232c1aa8a7706a20d4c77c84f50f5e1ee43ed825ca377188449d8724a37300940118766a36f2894546895ea36b23643d887af0a7e096401f51b384e20d1c4a351b180be280c4184c9b88c22dd41c28857193546be0628ed494232a3c0088013001e28428d6c8d111920e9c1d581b101f118a61c28387047203a456844fb903e234c27d80bf0cce18a28d5c375017e38828d4c4e30c71469e3598aa697a323f420984ae801300245e850a9801242a283ec00920f9306e0048c1aa17b002485e4f7780123dda249c00909253f160048fc49e7b002479e4f8980123e2277fc0091dfd3c660048f18811b00240464ed980123b6277ec0091df9022e004808a8077002401d408f8012023a01ec009007900fe004803e94ef002453b4c6b801231aa716c0091c5939260048e489d1f00247474e2180123882663c009198d317e0048c5e996b002465a4a5f8012297a601c009180532ee0048cba972300245c84bb780122eda5e4c009179101ce0048072971f00245c748438012210a6f4c3531bd146962e285a8a3470f0c7f151a182f205628cfc2e70589466e0c280dca32f0d147674c43887a24dc6219193909e23da621c937087a310c47c517782fa136a621c00918860f544e58937087a23dc41b8c5f108e28540c289ff045a1cac5f883769887272c49b843d18860cfc19e88f70012317c4238a8b030a23e2621c009126e10f462184dea107177c841513f8a1e284a889c74311b21ee2880c74321b323543dc406b801201aa7fdc6d108b6242276ec6bd0ded319649588f494af230c0588903120a1e3c3c884e303ee0c2489f4a4b91c22394481890502da0b8431685bf12be280441890f7033e230c05883e10f1e1e442f481f706120df40418960948f002401e803f0f761ef45058a3b8e8621b43d94a3797d628ce29b8a278b2613aa220c72900ce00ac1c68440944318843ec857c943318f42f4863a80572f34530802a88833d845b4827905b62e221c6c2371f3e1e42134c0e70c76064c086409783721c82035c9390881019e10a802b84222e02014c3cf08e23b12013c47d003b0f3c1d2400984d23b7400483cd144d00363a188831c35002e43f892080133b7413483c9146e00ac0e081bb00ce45dc51991011ff6444c006800b00120e3452383cb13ee1f2c0138a21143200740148a5708a230dc48284a90606253c5b48a0f10ce))))) (q (q (q (ReplayFast.packedGroup 6 0x14442848d47075e2a5c5c18aaf0f261d2c3a489cb0156083c08f8abb14b6026450f915f153e343c54980671ae243fc22b8abe9a1f1c9c5c18aaf0f7a2fac08f8abb085a02a405380a50146026450f829b07b22a3c3238d7701d21ac4390892b157e1b445b68d0ea2bf047c55d8b831c0310b46d2c937185d351e5c18aaf0f261d2c3a489cb0156083c2848511023e2aec2168a5b0132287c2248d471526019c41b90ff11ea23f425b8a9e9a8f029c0518087010a0a6c1e583d50932047c55d8b83085a021c04283cb07b23764323892b11f1344e3c18087040e1f9412f4bbb925a30ba5c1c73b023e2aec39e8b830152029c0438089108e22ec460892911192e0e39d8ab30e7a2adc08f8abb0e4e02a405387bb0ed21f7c55185310f1e351c42b8abf125222f2488c4550e0706ec255411f92221d0439f89cb0e06047c2a888cd00ca022439e85ab0cee02f46d28a9b00c223743578679119e02a405388e511c230742098821153e0ddc49d876d1181244638189110cf22acc55787bd00ca18b491c862f019a2e0c467806311ca2384209875d06ee492411649118f061cec5f9480982ae103a381cbbb019a1c0c4668087010a022403288090e7a1cfc2d5866f248d202638180a50152244438e8aab0d1e019491c8aaf1ace23844118809156d2eee5dd8a8f0e06029405489110e3a2aac466868f010e021404480650c5a2e0c6898e010e7a4872700c9111a26140405480a3155e359c2878809154638043a64d138a0202a4051873f09f22abc2bd8d1297771c0c05280a912221c74555868f014604ac06f915f1776483c5594b838e821d2c5c1520f8c7a483c316515f8e06029405489110e3a2aac079922092231c0c4668087010a022403289110e7a1cfc2d5866f154e48b439f8741139602ac39e8ab70132287c342862f0c5a458c47085bf21f220ac8af524d92e60352925c0cd22b948b6042808701122334381806512221cf439f921d8b5619bc55386850e762acc46787270152029c31780cd0c5a458c47085bf08260b8441083770eda08a445d8a9310ae1f14816878f09c634a26ebc82d11c133fe34488e0922333fc46e891110131d243a589cb155e1d0c5598dd7243a1c0c46e88cf119a02a40538087010a018c030808900ca48e4916822d06ee104c8b18aa70cde492c404880f088e132445e522d9bae1c0c46e88cf010e0214031806101120f54924820f06ee104c223922d249723345d152498e4e02a405380a30ec22f3c4109248a43b2abc3a18ab30e921d2c4e588cf0e4e02a405380a3243a375c1ba820f0ec21d8c4108501179e492655187e50afa2f7445d4dd78e06233404380850112375a923d15d154d487638188cf119a021c042808914e6375e06680bd22ba487267fc8dd12222abc3938ab70f2633a6411876092232abc05480a7014601943dd87c90f7a2a8c559891111761e8c91c857c8e072374393808501121c0c6748dd7155e491c3a18911156e1e4c4118761249233fa923c703157e33a46eb8aaf0d6202a4053808501122acc3de8903120e31a442b8859156e491c45e92498e0e1ba2923c449119e1c9c52d8099143e208440588e111c61d7c3b0841302e20b742de84091e962a6a6ebcabf0d62240c39d873d1bad491634288e1248719443f6890299d31c0c672c107157d1c0e3818821247a2382488c06300ca1d0c39d88548e072444921923d19d22aac9228931122a2a7c3818ab30e861cec5c1cce5156d1c0e2a686b10f06361c5478c1d1536239446780a50146021c03184131cd6102c20487e717060f6405e87030251491605480a7014a021c03188bd10de247455b88e111ca208c2098aaf09b639ac6e64ce98d6202a4053892f19d222f2921d23d12222a8c3ec8ab30fca2a4c3ef8aaf0f7649149218aaaa48b24bc6c788e0a4871ac43938099143e3fac37b86f90c5e440c5f5924182ce4126824860ca47f279c306523d810e0214044868f0d0a2aac36b8aa6922302a405388bb12222302908c6b10d66484291dc68511c148e6279852299df2334677523782ae19d291ac6b119cd363e05480a71042208c6c7523390de2ada918c793179948be736825c8187031406188d2a45b458c55352258d1e2e9a910c0a50146021c04280890d1e18bc066812b01be03fc31d8dab018a0304358921d8ce22a9a90cd05906ed415605380a304a60f4c1514ddd8826292e1a883c91ae9041e5258ab317ea1f4c08345b981d60dfc82a410794962acc5fa87bb155e2fcc90c92131546487406f80a50146143c8a2862d0c6203340b7812b151e041c07480e7020a2a5c2b085b906a2236452d8099143e241c4818449061a0ebc6068b69045e094c54f8b89233a2a4a4d8c94913612fd69098aa314962acc05480a717ea1c9c39d8aaf17e648644818857244233c25fad2131546292c559921d01be2fd46ee8aaf17e61f2490c80df14b602940518099143e143c31c862d0c62149c29480cd02de3f5c0958a8f01d2041454b856111b216e43da822f04a62a4c033827a9bbb484c5518a4b1566487452d8099010e287c9128abb1bba486448389030892066c42b830d245a208447188e1082605c434b91450c722da42938b890f661ebc20d841f11b22a6c54f8e6d1cb20972916c0a9014e22ea6eed225157602a4053867911c220846ee8d6d1205) (ReplayFast.packedGroup 6 0xe7455d814312c22afc52b86b101520294390867918122a5c547862d193e18f4271862f01a6413c04c8a1f0c92153447288e10b7e0b8402f8d2913a60d1c6bfd0f70a25302646b892308fa302264fc0df01d22a5c46b8c9e94af258455f8143151e0e7455d80a9014a35dc31d8a9701be235c52b87210cf2327e4918c5d1813121c6e64a5792c22afc1ce8abb010e021404486d7247a2a9c3299163026a104c62e8c531b9925860a1904f151e0e7455d8a5b0152029c0528099143e295c39086b1120e240c42b830d117a22fc41087bb0c921f646bf87e50fbe2acc5498aaf118a30b43b08feb11c246fc6bb863b0422418404180e312c1295e0a1904f0c920e7452b8aba974711246504a578cf2296c05480a70132287c317862d11c22e8c4108ab3118222f43dd8d7f10ae295c4624ba38f06047c33c8bf311c218b43ea8c9e93f3080c20849118c4a234a0a1ca8f02860f0c8da4143873a2aec0a186970d0a1a6454786ed14b6026450f8ba3152e03a46bb863d143224448da841f00be34044ad89f9212a230c8d98537233201f422986d318120e2a8ccc09914b6287c6809095068e257c4ce8b89211a2da41c581bb23320912488c0e9143235dc1ce8abb0dda238c48891b592762a7a488c099143e46d416d805f171227e48f089110da5478652d809908ae470425551b594b60264254845308ae11546f4c94f1bb327e43694ba39bd22e8a6a5c3cb090e0ea25d1c92f1745347e25484871a952e8e1ce8abb151e24ec54f8085010e02240a18685154e19e408f8a5b01322afc08391bf0e0e192468f91311bee2da44828ab30606215c3ec84a9236a10643138ba31535347e55f81070c921534547839d157646fc49d8a9f1bb2050c34b8699023e296c05480a70132287c4e78b89083e238c68f82db105e20ac2548aaf156e11643ef8c671b8222ec559885723c21f1484c8a92a3c3230c52d8a1f0f1e1e4429b81f70a26251c0588630a37f039c368863a9ff70f3c7224dd99bb237a66168de89f7717b47dd4dd9873a2aec4628085010e02240a18685154e1a5c34c8679023e026450f892f157e041c38386491afe376454d8ffb083e2e248988905120e215c3688df7156646d48d3c627174544c652d809908b2116c5b44ffb820e19246bf839d15762a3c0a186970d32047c52d80a9014e026450f88e31a3e22ec42b89051ff611646e08b69171220bc4158aaf156e4264633877915262acc28087c5205a1ccc31880cf128d376652d8099143e106422891be8343088c1bb41439bb22a3c1ce8abb023e026450f893b125e2a7c55f81070c9218bc06780d30c5a23944708c1d0a0216fc1708821129a2e244c38143034237dc55987d91baa1de45574df794b602647e58b69189b116462641a181ce1b4473d845b034137666ec8de9925e2afa6ecc6c71bd22abc52d8099143e37626f4c39d1576029432685510152022404288ff0dd61c74363811f0c921f7c9228ab70c5a20d49134c9f8a02327a6ecc62f0c5a240c28491e09b8f1cb43978d290c6135ee08f86711bd2234a6b3c1f71189347e410839d1a3d358e20c88e29a7f03741bb4d13883e12a21cec935073933be2d3866e9707083c3cdc0cd06f10e7605480a50f361c841ce88f9157e1ac421e8433153e320454d439d8f3623e43cd80a9014a1c845c18821209e33bc6898aaf1d9a1ac431c8527073a13ee6e38ab6873b235408f808700c6002c43f91011a7e121c12c8391073a094c7d7822d09f60dd269fc087010a37625b1c7d716c5344e4238b8299df2e0c6778847155d33be5598d7b170620848278bcd1ae21e4a5c1c8f50f371a7c2a8436398aa2a4a08fc11f157633bc1b18935209d0d8e5c18aaf0f362a8c2878d1300ca48e46778d6706c62acc3a18ab7023e2aec216872714b6026450f8aab1a621d7c410882711ea353449b8abf153e433c48389031a02116422d91388f3733bc1b18ab300ca2e0c91c80a90146160c3cd857a9a2733bc032808906c62acc3a187450b56047c55d8b83085a233405480a5010e0214358871d0cde469c5554cef80ca02241b18ab30e861d142d5811f15762e0c2168d3f1556344c3588cef1bed34fe1b18ab30e862e0c557879300ca48e408f8abb0e4e02a405380a31aa62a8c69f87610f7615f43d18935117d34fe08f8abb170610b469f4d1397060d8c5598065247202a405186450fb2343e6b1863897b30dd405d8e2093570f0c255436397062abc3de872714b6026450f8beb13562a8c5e78cf10a1e14c467382df0c5a18c43c787950c7a44c40b7830b06c526ae044878309f22e0c03292390152028c2be857b1356037c31d8b83155e1ef408f8abb085a2f6447a8821106e48c25ecc929126a2afc35e8aaa89f313e42a549ab8f06233c4638d0f07622f641d583a9040e1f944d54bd9823e2aec5ec8a969a1f2e0c55787bd023e2aec21687270132287c6898d0f104223f42098433087a2a6c54f921d21fe12a416d920f0c5a1d8c2e0879300be1fa45018832a41f343c08f8abb170610b441088fd087a2a7c20984331536487425482db21fe1c9c69d920ea43b233c463844908960ebc54b520f97062abc2848511023e2aec216882111fa10cc54d872714b6026450f895b23be251a8afc0d70251351e16d84a89a1f2e0c55787bd119e231c393875f179a)) (q (ReplayFast.packedGroup 6 0x2aec65c8a470fb61f941ec8ab315461ca47c088e508262f3c287879b841e1e6c31a4d198586205a65cccf700c22afc05480a71042208c91988ba948f10b40de8061157e1d3c0a18aab023e026450f87bb0f7a1f2476687cb15662a8c55d8a9311aa375468c8f711262250429f8a9f049a291c055868f11d642fc317862d08424582216c061157e10b43dd8ecd197110b62168abb1b1e33da5f9c44b1a8910b62168ab300c22afc5ed87d91546029c0548875117a20846b88ab70f271cac678442d8f06018455f8d71156e1cac3a7842d0152028c71d8aa311ea20843af87610a021e4c5f9857a9c77018455f8d71156e1cac3a7842d11ea20846784d8f80c2363c55f4d298a7238ea692c4ab095e0c04195436b90de24c423b892084db1ef45e641bd8e9e3c4421681431556018455f8f11125206f4559872906d61ef46b88ab71a6202a40519211154644c45e6875f0f26140428485830af61f942938a930f2a2984108826d1a52044c5dd8d24a26301848988abea423018455f8f11037a2acc3948cf1226320846a64f119e222aea65cc061157e1d3c05480a7117e21bc65c4f1182862aac3478061157e026450f8cf7105e20b46c78931153e37345c489e71ade3c4267bc14319ed3e060a1868f15552fce29381431556021c04280890a9618e427b84f5242106f60de8aa30fb22fca6e3c6470af5329e00a820503fa38825f9c1bd1546018455f88d502021d3c43a8143023e02a405180650f5e14fc32385230b05182e0728110837b06f40308abf12522aec0a18aab0d1e35ba0dec061157e21d43e48143155606f405480a7117e22f43ed882115260f14021827b042a33c42878f811b8d06f60308abf11aa047c11781bd0f7621d43d841bd80c22afc5f98a97077a050c5558ca7154608bc46a811f22621ee43d885270fb62a4c11882350086157c2ae86090c16141492a81bd0221495652d8099143e03940708b6a837b050c555804300c2296c04c8a1f038e06f40e18b6901062e244a189c9042a03841a48f09021e0e1c16c82d1015e0fdc236525389ea151282ac72f20a944c60308875157d2fce1a88bf3153e08bc0308abf11aa380623e83c9074d2fce6538aa32262010c0308abf1c02050c555822f0e9e1e0c5f988d5038e044406f8351075e112424384ab1536104c20c8abb247b24a447c513186a244c28f7c47d199d44c65498061157e38040a18aab045e235460083cb01be0e9c224847d153e071c08684ab211f033420983729c030ec41e283c315262a7c23e83511c89329e0308abf023e08bc4a0c8d510ea329a1cec865120a0c2492243638836423a030c1431556380455d868f06c62a7c08f80a5247a109c1a9839d152e44c44b68a930f9623846718821156e10245bc8061102a215c43689411565018609a81431556021c04280890b0a47bc0308aa6873b0f241ce523d8286380455d8aab0d1e2a6c0a18aab14b6026450f903f0d7a3fa2700c363153e1d3c70051318892050c6198aaa86c7050c55586bd06c62acc91e886310ca23fc24e885710b22adc898925324aa1bf4827925794b602644a789eb21bb437431c52558f7a050c5558a5b0132287c0e281bf12c6340431c878d0a622a8c3f28a9307824672929c1431e562aaa928c2db05c212ba927c5c10b761bfa924c2d90655413e36184fb88b6241a1b1c1070286413c91e885706c6127447f84fb0fb2191227dc0a9014e22ec898882109f50d8e08f87bb0f960d8a923c22d06e101862d38060a48b1ca43c8523d82863414555523190461cac69c8761082648b61078370a44319fc671521d83fa08b2907c7290f8224fa8f0d19911a546d649e88bca333189c31289ca80c302140309199002a0b0c0ac5199810e018c4e58157058944c60a180a9014e22fc45d88371279418641b88f4a09f413c54b505583de1d82827c143191a2aaa723c16b095537c605480a71042208c45d87d3155d347e5028d0099cb00540ac4143a09e19e40a14961920e066c31d439d88e2391a0a1c39d1576347c54f814319ca190c5518961157e02a405380a512763afc358890719ce112455984db1be2394a827c961157e347c54f839d157624ec05480a7014a23844728821082622f45d184da9e5f066c5c54df78b7e18b268fc39d1576050c6728643154637342858d1e9b9b108434c88e49a3f050c4b08abf073a2aec6168d1f02021bb452d8099143e3734827894d1712258c4c691311bee072c4828ab3060612b41e083b715263cbc54b504f883e296c04c8c2d11c6258c417882b08b22abc55b890518ce21945594dcd828633943218aa312c22afc68f839d157604043768099143e25444c489e51a02072c6c683c1076e2a4c0228a971b9a2acc797c7db20a937363e1853122e6157a6c6c41f11c60b6c257450b8d2e142c3164ce592c2339268fc961157e116c48389610da22afa4b0c92f12c1327e1db838a9813112468f4a5787523cbc1d249838ca223842c28821102925866048143209e190c551896113062acc3e98d6f155d260e4b08c090286413c3218aa3073a2aec4c18a5698130e7455d80a9014a19e491e872094af029c05488bd1042385c55788350ee62adc5f3862f11d20d0c06690b29307050c8278643154614c44b087bb10ae36343c749618286413c3218aa30152029c4c188be8287) (ReplayFast.packedGroup 6 0x46ce3478c1ca33f2afc1c28387118a02b40fc8b86a267195c32881992265466636d916190f6247a8afc7e51181450619e84dea20317bc7f250ab81e2022a851c2e50681424e030870d03be3a3c45e4ccf849e333a05bc0b70279421e12682a0a10b096c3d850838bfa0222320c6d1120e066c320507d920e240c328830d0bce336a773c72b1dcd409629887bf18b540262e385aa9fd719dc337817b02b13ebe03686ae9f3303040ac4f8980c2003c83e4f678d1e1a145994f618d7e2ada784ccd90cee19bc0bd8f018ba21aba77dc24f074d35ee2468d7a9dd3221448f4d7b910e2482699c0610022004c0078a3e9a57152c683c57f0b02172c2914cf783622ef265fc04b054932a602582a299370c7c043c061010d312e01e803b075d30261a28c9a95671d245594bf5876a45025f7c7e91dd11ede030817700e51ece3db87b2957f230c8d940678046019a55dc03721552ade01a8f60956716549064aaf813a4022555ca491ecd29863e08a608bc713a42f14aa38c023bea54fc7cf1e112a6e3e08fea952f21e48eb4a938142420a547c037210929ee3a38f0094b71d2c8fd4a4f90fe440250fc3cf14f5272e1ac909283f70b540fd4777862e3eba137c1ff233d050e3a19086823f15fc2f88582820f0184008800f0026282a054c0610022003c009801a814f32a405140a58182293a051c061001e004c0088a7681130184625408780223e22032cfa716b5018e39985370f1d01860308aaf00c6088c137808880c7018c0328aa300c22abc4e5851704de2aca031c063010e2a4c1e28a8f07762a5c1d880a5014603cc8af408980c22abc08f92550ef5021e03183b100ca2a8c0308aaf014e028c11487e30549018e1378063153e01945518061155e050c0448abf020e2acc28b80870c8e34cc4e583d70446296a044c061155e047c9318063153e3eb45dd8a1f1575021e0318a9f02862aac05280a3020e191c1eb80d722c204a2042c461187d018e0308aaf00ca2a8c0318ab71575018e03188cb119202a454b814315560184557811f010e0214044826f1566140431686310cf219ec0668aa70eee1dec1bb9233082610cc7018a9b0cea112c1a28f988eef0184557814315561ddc47e8433153632546a68abe95670184557811f24c5018e1378061155e047c9318143155602a454b8ab3157609bc0308aaf00ca2a8c08f8087010a018c04485010a2e18b43188d330cf6033455388d32332088c3bd8377246610cc54d82c9089608345edc22f187d2ade3ef8a1e815302a455d8ab384de287a054c061155e019455187df0151154682d877e84df018455780650fbe2a8a054c1431556019455180a9014a028c13788d7157e484c35e8fa70c8e18e406f83cd0a4e2aca137c14306a2019455180a90146022413783cd0c8e2fd42c18581157e2f6c851426f8aa201945518061155e02a405280a304de296c1118d7b0c7218ec29380df156715f482d812894b70184557811f0efa416c1ba455180c22abc08f86790aa218b428088d30efa088c8cc426f82862aac0328aa300c22abc05480a3151e191c37981c70b063eb41374a1f80c22abc0a18aab023e33dc3478821244e18b2379c01504463882137c1431556047c0438085011235ec37c867b23c22a9a04cc0cd0c69019692d814315562fbc92a80a9014e019455f893d1a0e22f2032d25500c22abc05480a7197e34ac45d87d3156614c404c80650f2902660a18aab197e496c55d8bef153e018455780a724aa02a469588bb0fc22a4c3e98ab30782287c28085310ab602642ae860919ee16ec185823904de2a5c46b8c09221238f492b81bf033612b2032c061155e029c92a80a911761f4c5598a1f0a9a01943989025156d02660a18aab0c12496c55d8cf70b7614c45f78a9f00c2296c04c8ce119ce1e3c3cb819d0de61cc411b9251106249b64db8b68997f495405480a70f761f0c65f88baa4b7495450f850124b62afc930ccf91a99496e2a6814324c134860df8d2097df050c5558bef1576287c633c50122312fbe5f7925518ce37c621e8e5498cf2afc0a18aab1576319c55b8d0519ee215c42c8df11565319e55f8061155e319c92d8ab2a4d7239437c82e11cf6474a934c6b724cf19fc37b4bef943e140467c925517dd499602183bf04fd287e08f8061155e287c931d2550ef135ee0a18aab010e021404486b10d662a9c8cc8d7a943f018455787d3143d49863228106a46701845578821107a48ca92ec8d706b2121c1d34a1f956614c43dd8061155e047c3f092551526497454b83bb24b61dfc107823914b6287c3ca879711861cc439a8fbb1f3e21a485d8a08a4bb2acc0a18aab00c22abc92a925b157e047c043808501121dfc111925d24bf28ac553525d91ae047c8cc8c10a4b7050c55592598d7a339a92ac061155e2084423923399ee2aea912c01702b148463fc88c4a2c3037c7d351318d8231a2894c5310ab61bbc6734f8187b20dd2788c1c721893b3635986509c770f541b84dd591aa234a6c7c2dd05b209e26c2c20504b935c606f8daa9973361431e442d83fe08b20dec43311f901860308abf085a24a40de4a47a25210920decabb037a3e042168061157e24c454f8cf710462adc08f8cb9148e225c45188170e9e018c4728c1d08262a6c1618353045a0dda523c143244a2aaa0dec1bd151e))) (q (q (ReplayFast.packedGroup 6 0xec41b953ad905a4eae1708b8aa75301cc2cf8efca74f0d4c40b88391d1e484e8fb9212a74b06c40d58410a74706ac06080fea7432d4c3428b36a3af24ec8eb539f8f7a4912677c62519dd4e7622e845f16d1414611483d506f1297e49c905114bd4e6e11b939990ba1e429a9c01126a541be49d906ea72f172c2e88724a72b11e426e5393867e1f6c15151938886464a8bac35322e94e462198b12a71f4c5c1bb538d917a22dc18782e50fc20d029c5c5150afa170c27f538980e64c149885087843a421a656c62119594e1e3f092a8a70b234c1aa8357007d4e0e4678374a6c31cec1269360a7031cec3d787b90fae09729bfc73b0fae087e10f8bc6a6fb08941bc446f939211ba9bdc73b0fae1ec27a2c1371e894de618e825ca6ef358c57752d38e764b4a9bac48f0dba249a9b9c1af06b2104474882e9058d4dc61ad808aa6df0554083536d930204f2034c87d00d14dae4d68d24a6d3093c1d75367891a123c0094b778fba14fc5bb53658fba4ada9b1c33305354d5624780f7075d4ade44492b6a2a321d48a85351a6a24d525b1c73b16c54d863eb87b4a6bf11c4205535d84a60f3c3ed935b99ee3fea9acc31311794d5e066921ea0d323d49749068a6ab06d4300832126a7003c0098a16a6a318040da832100214d3e2818b869f8f07047e3534d88f602241a883c908f23e241d5534b90ee21e47c45349917e22dc1788340a68f264c4ad534590ea24c449253438b4e4a2a74ece9d08114d061a883cb1c894cfe0bf81e2a67b19ec6c3533b86a20f2c98553398b2a180c2e584fea66f10ec0f24fa1983a0fcc33c8fa0a27b157489e8560a66b01342c0533386a20f2c77d53319ece2392997cb29165e34e4596532d8e8e1d1401d532b9c420374036822c9ba30f146e853298f62096c05353278be21512992c3411c654c8e1118374a64319e460e531f84b612341d3531d845647cc3bf4719809e04bc09487190c8949d636c9274a63721cc98cc33511754c5e1ab8355142d4c5640d881504160b1289cc8612271415e8819056a6271204490530d9c1a248443d8f8891e723cc986531181b60dca987c433037a4c361b980db18bd4c2e12988d90755128635e868f11ca128461953098d0a195a983c8b111460be2982c43b087201ca981c6710cde053c980c59f00e54bfe466881f25fb29ac3bb52fb8c4a189c50552f9886a3a3297bc3cb06a247ca97ad2f3158e0edc56152f387860ef457852f195a60f0c58f52ef85d20b22976c3f907ea0d2c1a6841d08362e02975c8f911ea4ba642690a89e9b1ec47a687b4a5cf1a2c5c552e392622324971887d10f600442409116a5cb112c1f842bf857e0042971c8c9224e24840da86db08fe0042970c449181d4b7e2288c0ea5bb1ee43d887d50a894b6e4458920a5b322bc38f52d7885610a403952d5931a072a969c7d5014d4b4621b843500e54b3e2c38b8aa59b24a48ec52cb890e497449383af07a63b528edc93523b54b2629886c716494b1e4828c3719b5351e1708d46a2af0b748ab43b387660d1c11890f2a58b101493e52c387620dd2960c87110e6003a95fd2bf0e921d2c4fb52bf902a207418d88711fb14af695e8ae50f8a2d2295ec7bd0f962b9a8f1cb4d0f962baa030c06123c547a603091e8a3e701848f951f980c247e28edc06123b5476603091d8a3eb01848fa406b80c201aa004c061001142a603090a89837018460d50bd80c242f27bbc0611eed124e03084929f8b01847e24f3d80c23cf277fc0611dfd3c660308f189dfb018477e401180c20042007c061001d004e030801298d701846354e3180c238c2716c0611c5939260308e489d1f01847474cc780c2331a62fc06118bd32d60308cb494bf018452f4c0380c2300a65dc06119752e460308b90976f01845db4bc980c22f22026c061009901260308048977b01845de407380c201ca5c7c061171d210e0308842a5770b8489152b98fb221dc95bc5410f654ad659d8c2b16b54ace0308087001e004c008803f0f654ac643a88d512821ebc2a08088a55f1ca43de875ea55b20dc40d4819950229e441a881899d31cac67452ab9242326c1d752a980c208a484c877d0ba647ca953d0af11860e22952caf704722d028fbc06123ed4a8e17992a1830e111a94fc2f705ea0de294ec0db07ae2a2a94dc62f0df23f5c0b38103039203544b8898aa5333e9c35e868f1a0a2384316862f0df238e448388e50b7e040c18682e11fa9408637b902120914a5e3478ce2a52b01844218816912722444494fd980c2004c7ec4cf780c223641d587b519ee1ec2949c48908120c6c4934e91836a3a42297c52f0c12157a948c8cb119e1ed4768831f04b94a3e55f895aa51b08e4577528b903a205418d82c4a5130184008800f002627ba93fc81524fe206a943c8c712322052942c44b25070edc6e1497b81de03544b8897aa50301844378efd1036248493fc74b24fb0c64162527b80c21a8c35290a91eed42be11c90aea4f317dc27a85a8a4ef00642d182c6a4eb01842cf80730d42052433852738a8a49c600b80f8a4df222c49351dd8cf647727ccc1ab1f31498e38f88a90e39496e0be81e2a4af1f4c3d84de58f92379292ac16d171149463ea87b0a467112461e5213829e103a654c7e51951483649d9206a3f710648b151e18a062afa8ebc1e10e45) (ReplayFast.packedGroup 6 0x125c04a8e030f4250541d684bd0eea51141ca867527da50b2a23cb3119ce2d52a22d4330f4212f43b59439092e505460883ac9b9f1ac44838b3115da2b5c5aa85311b9d510e1a88bd9075551065898b2323662d1aa19d433123612f448e94390dbe1b5c9f5891511ea1e84280943d0ed630449ac8490a87f35dc562543d8c4a189ca1dca3f2232286aa1cc0931c06501aa1bcb1f17c62c7240cc0371032414c53e54338f4250cca1b86250c4e50540458490a86f19c433781ad1c0650d604a8490a86712f43ba876b0f42123c46b80c711a2189ca1893f4818f234c338866f018e50c2858c239216150c670184ef011d50be04a86e8a85b0d441ba542b969e2cc45aa94298a62316aa12c3c914e5507e2768544a8372d5c42c8b52a82f0f641b953eb8ae6172c31144bd897a06f4a0b84bd0f42506c22485010f764fac66c85010f76469c33786250a4228fc50a89ff0fb22fbaa0dccd9280e14043dd94230026003c6998ee3942a3b8c4ff44bd99b2501ca0287a1282e507ca0d849b092e12f453f94210cde1804a12542786a232aaa12c937283a12cc47d541b99b2501ca118a7f283619caa0fccd9280e159c22485010f76507c24d8497097a29fca1093eb0cdd12f6a028cd90cea19cc46488d10c4a189c290803b1db200f42ba84bd0755507e66c94230a0229fca0f54238dbe19bca10c6250c4e023aa0fd3ef0cea19cc009800f011234cc46688c9123a28544ff87b917dd29fe009800f14fe148aa0ec9371179505e0488cd90f425054a0b866f28360c4c1908095280a22f449a86e8a837245447a541799b21e84a0a94170cdd504e107829a897b12f4a0953ed817a4fb2a0cccf5167d505e1898321280a140445e87bb089224549f554158c4a189c046541389761c92a02c5730b96149225bc31306424c1425b94018b9622f280ec06f00e2111a2b3c56709da14823d0c7a100324074a0287410eea504c0088155036a19cc701859f2801504e1af831d28230af410654098912122c0085405a03a1e8400c850119b214842b39405036a004424481bd0f76112452d93eaa80b296c1af84490ce619bc0aa8405119a23240088089064212241068a7b041e504280ec019002a5014466876b0a463364037901d0cdd50163d094090fbe5012a05c3210632205aa02c7a1281215cc2b380190a02148c66c940700de501400a801102b20c8440a940b0cea232453d820f089250463dd93dd9c0a4f72a07c93b117950366b18b22a7bb1d8c9ee8b4ea81700540ac867300220c4c19089151179502600c85210a3a1d043ba806f0b8a5016a029407836a06b43395405802a00440448159063219d4468820ca807123c2468010a7db05dc0ac4d1196aa3444598420591aa1ee410288d28f4300649f687a10b2e50063ef851ca7ff42a447e52a5a54a2b8a9fecc0311f94fee98293f987920dc29fac67327e74fcc0ac47a181261e8404a93f5092e4fb400c8015089214043ef8cbb0a3a01bc0ac86730d624f5e36a93d6a7ef2d6c5ab8d4316a54fd69f687750f42024c00a86df27de19bc0ac88d127e705dc0bc8376a7db1e8404980150032148c037815927d94fc647e84b711e94fbe36f8672a7db336404a8093089214049ed84970ce61ac436a8cbb27ad4fae35893e9920e4f829f3cb4b16922ca49f2c53120a54f8e25e84b911794f867758b5aa7bf4f4c48253dd9c0a24143b193d3969621645a44d69925e1c6a3d0c5011ad21e849e986b10daa06f422493d7920e4eda9e9cd690f4200643ef851d0b8a01bc3ba835f002a19cc1fe93d2a76f4f245ad47a18fbe1b7c43d87a09ad30d7c04a80190a463364290806f00e2172c3ec87e51ad223349ed93b70daa180433493d703fe06f4207842727a94f5e300835f012a00549e9835f07f64f5c10653b7803233649ed87bb0a02148c03785210fb2296c70284490ce64edc1fe885727ba083c48293d8a7bb0d7c00a93d2a7b71b7c43d93b69ad319d433783fd0daa1b7c3008d68a7b31d8c5a753d784c611c40de93d49ad30d7c04a801511fa4f5423888db1ad24f4a9eac34123694f4e04a809306e20ddc06e9089079a12629e8cb5b0d7a2d129e7c6bd16814f363cb8531165938167028b4b0e622d229e5caff1aee2b529e4d119168d4f1e35e8b3ea78b236c46953c38d1e2cfa9e0c37106ee0f6406e53bf8e561d8a9dec67307fa23f29ddc17d06ed1e863ba874106be006428e85c50b9619cc30184050a8e1e8410653b98d1e2c62627c8d5189d4ede29185210b96159c30153b3886e01ca2b8c571233f172c28e4d0d80de004c007817b276634348f489ee9a1b343433c800f0026021c7c493b3183a0e941e4801a9a1b06140c38679001e004c46591cd233e4ebc4f78345183a006c1b983d707aa28444fb8b9d08c24d4c46a8107047234329d9c187030a232c9d9839506e54ece0c28187233e004c00791cd275e112446589ef0922126c1a288d5020e0dcc5cd83d51fb1467e009800f239a06140c393af02f619e40ae806f005e26e402891e908924ecc9a98477015218b431788e511c2107c2df895b1a0225cc8cf800309c64ed668d80d4a76701b4465818702f6103c163806f23d2112433c800f0026231c4708905120e208442b86b1102a16a49d986a114354ece03788c9029e19c475791e8a7632db41c253af9196)) (q (ReplayFast.packedGroup 6 0x380c291867500de1ac4a56942b299324ec19b8baca98f50ac49d91bb175a134419b8f89075150aea6493e88a3f5074a5a94cb19860ff4280851f00de01c4a1586b10f76531aa68c879066e503aa15c6d51c061b6435887bb29a21f9c33a8eed295a005419a824f05960c8c42b89032855534646c86751f32379ca5694cf84b60ebaa65d4b50d6250741fe85010f7614842b987d90fca532c77354cda7d2240c9e983c92976525aa65ccc30a46336433a806f00e23bb47cc81af002a1ba404a860104be4f541e483a49dcf3b9c9f04cd7a0b2335aa64c903292e52c4a5dc85917de2d4a773d4bb1dce241aa63d3e1298b4fa477394c39622118457f4ee7a96e118477354bd9c0a52f2a60cb1115fe2b541a284611e1e2e72a5fc5750ae61c6aa5ed2031b9e2d9ca5b54bb96222d4c5ab8aff297321645ba4ee79dce2c2aa5bd4b715f1390e1a284611c862dd47a791371fe230dc20e8e8500662e2a773cee7161d52de57e8f0d1dc152d666194b399b219baa58cb0b08a22c6aa55d3cf18662f8c5a154a596221144590549b90b21fdaa4bcb0f08a22c7aa0ec3fd0a021eeca4b88c91a7a330c29086d71a9a1f643f2941d10fa50544908931294a526ca5354a591a223248008255075e46be1e691aea92f525c6618d4ca92f14842ba8573295652943f285010f76525c4988f09283a21f4a57c3371179507636f86e1283952b60078158a9571b5c49794a999861c6aa4bd4970f76529c280949aa94f2c445758aff16420eec225945ca94b0ff4a4b88d71a7a1b8436f949f28e5528e0438f8929430d441d7549f8e9a082c008820710fa24844588322a937526c5f7949da78618b2a4dce1d293344445a15185969a2cbc8c28b52a92f1f642905495a8b623946718e1ca9271b54301549186320c4c17c548f8d5e0614a24548d89121b7c009548b86b2486aa44c22505f1521e15d881ca90b122424580130dbe21ec30154838d7a2d0a3d0c1b50f4152065f1882910c22aaaa3fcbe3279d3aae36f88851d5551f64378816a8930d4ca24547b880a19daa3cc1b11f113f165c884351f8951de5848c3316253b6e46d8eda88071894201547587762e6a76dc8d31db60d5c045547391ae3042201c0170b4e100aa38c6a100e550e60469438a8df0ddc1b883cd01b951b60c2818706ed50ce0499432a8d70f2ca16546981d22b12a33d30520a14fee1a893faa8cb0d441bb4cb5925a32d2a31c3cd06e151864658370a8bf0f34a16542586a25092a2ecb1115fe2d4c7fe8aeaa8b72c2c60e8b1aa8af4c141b9535986424d626fac3c91be950ce04a849aa83b34cc771c0130022003c77153fd86b60d74047535191ca2d1459091a315a91e8604981ad1c0619da1fecfad07f912de19e941c880719dc0bd81ad02b10ff61fe93510ed6502c25b87a10892100ca1981b528b24ff428b93d6a7fb50cc0da84b707fa4d443b5940b08061e84224944f27f950ce1fe9351096e50cca26c7df289d100e9a8876b096e0ff4a26891d1236511440b8667080631faa26c4b7091611dc24383fd26a21daca0587750f4211242808cef234e50cc047803d007e006c529859f289e293c3f1810713ee0edc5cd863106860334a24d1f706ed4ff6a22860100264ff29a8c4b707fa112466c9433288a24746509350a88b205440d88cd080a19d2a19c66f0ce62334202881ca7fb003c9eb53bd832a2e2a25bc3fd096e1daca0587a10a0250cc0da8aa3002612f428d94451a6623d49fe93bca88b06d400780130d621124a2d943980265122a19c3fd096e1dac3d08cef0fbe12f2760c6271d82003aa03c1ad0116189c33844bda89e12f428e44b787fa1e8425b53bd922a125a91ccaf9077a2b3a25bccd9280e12dc53f94210cde2a8c300923900e249fa53fccd914fe004c33a8523119a12f6038928a896f0c84790927e87fb1e8425e84b707fa23f421a843700e6171428d8519277a1ac4a2b53d7987a285a1fec7a1097a1dd425b943328721124a2693d708e2511435894592862516c31285190cea10141fe814f00e60cf417c545b920e285aa22d1a7288a23243129421142e285401f890517c6215c9c08106a88b469ca18866ea7af1dd4a26943927ae1262a19c09506320c4ca0a8e03246e19d404683fd029e1464a2253d78eea5134a1994390892120c3ef93d6a8b3003c2fc9236a7af1ac4280945727ae004aa2bd44f246e1f4ca2a52378c4e48daa2aca1319ce282aa26d4390a021224a2694338a02469ca18866f0ce623441fe9218a7e303341bb44b7a8664fc425b545396ae2d4c9f28b2ea7eb1fbc1f84dcf96ae2bfc5a98ddb15d512de9fa943928a6126c04a8e030f425054a1984bd0eea12dc465867527da12c225bc7a1097a4fd4a2994552872126c04a831d0642515c9fa943928a6126c04a8e030f425054a1984bd0eea112428087bb0fbe1f8425b945907ae373a858c731216151661bc93ed0ce9515e3b587d5283e1ee2a2ad439093650543b580c6a4072c349018adaa8a750cc25e87750a020f2482c942ca89f1714277851ca7eb50cc25e87a108fe50e43ba876b27ea513c465891b0cde19c42e293ed28a34c141bb53f591a218943139421286228fc28093f528931b5ca2453f58eea4fd2a27d4390a02031ca26c6df0dae004ca25cd3328934464848544585f201caa19d4392866) (q (ReplayFast.packedGroup 6 0x539442c8afcaa4f0834468900aa6e3547ca608c0d26e1547e464900aaa1b2c443478b08a6e34dc4048807100de024c446901d27aa1b64339815328dd534e5868451163953060d981ab0ce53b6e76d893d1c8540ae38684da9db7215c43980a925121fdc9a94e43a71a205a25ed4d30fee341458442098a3e1f843ef81e70eea1dac1fe85010f76513c28e84bd102a207476b85cb0406215c44d8871057e0824a958edb20564edc2d7951f276e191402781350356068c26e83b107ae5304a868631004241dc35e8e429db7402c4648edb2a4e0eba9eed3dd120954ae36c867303461c8286fc5a521bd0cbe15a832f05f13d461a283bb1ea154a615f820c803b00ec01e801caa4f06cc3394ff78b4a3fdaa92c4512a471af4584552186a20f2c1b8551f983219ca721cb091c862bdaa8ec51b2609546e2d286d50cdd546633895179b06032a78bcb2122322c620f3cd4d03cd0ab64628f170e6e0ab2a8ac5c521512df65be8b40aa2735dc568551195a62f9c568550b91a223241d780872a1600f2a87c51b2151079e0f3911d8dc2024c1fe8d3d1192447433885c51c0621bca5e44c98dae24bc264950590de249274dc1791d35540e50990b114293b9e1d8834306aa3b9a156c3f307ee112c22e845f055a28d45368b6aa9f32bcc6738afa83cf147c3ba876b07fa079c36b94f9119223443138923124e24cca8185730ce6513c2fd87d50fc6326c0548fd900223e249448107075e29948f2457382b201bc0ba851d0aea15cc38e41e78a3e0ff4a7c862711a223240f39504aa1723444648255075d079e28087df0fa61f8428e806f009e191436f86b12872004443e89211262079ca8580ff294e5436318862d019a1a3c0958bb2aa17004412a95099afa0ebaa83cb531c7a2cbaa82c8c91a79540e4688f03282945de0c19176aa030364a2854ff80da053404682c4a9fb3cfc5544d919b2219baa1cc6df287228faa7dc4d709b60f6c72b44c99c06132436f8924a9f3147c3ba876b0fbe513c28e866f0cea532c03785cb0dbe52b46f3887d11a6243445e8337203a0dda9a3d347042d53de318816f0c5929de0518a7b14ed53d62cf93fea9e703ac55d54f18b3e42a2a77cb011aee2b5aa1fd43f15dd53b605d803aa9d70f7453954e98d1e2d02a73c81506362072a72cb0d1b662beaa71c21b0419538644382b5102d537e0a9808aa6e30d749b854dda73e2d4a733c8d51ccd507688c8b42a41f08941b8480f86e60a4c1bb44c98bf6380a263c37506ee407426484c70e49147e28f880f1986507490754d988ae12aaa0ec8cd283a4182907c51f101e330c6a69061112e24d490754c796064f7622b8aeea41f330c2918cd900e219bc805942f2629203e28f83fd0a02203c46688d10c4e330c291852119b201c43ec87e5102a207476b928b10de226c43881ff057e483c36c94bea41f4edc815920f09ba0754710520f90ae0f249ee8b0b15b62c349078aeea7bb215c90cc90316ea1af457b502ba03a4862407ccc3101e33648054a7f83b246ea407d4c70a3e203c4398871002229fa407c51f205615cc40793dd29b1536e3a582bf102d53662918cd900e219bc40a881b0e960b1404a8337281e1ba2407ccc3101e531e3f28520a97b05240a994bd00e53b6e0d58153075e080c045480fa7ba147c81587d9298e536ca6c900b101e3b6aa6dd4c70a3e40ac3ec94d910ae21cc960887100223f6408391cd241e27faa6cc51f27ba531c66c866f102a1ac43938e3f29b1531e28f83fd298d534e5918d05163153369a99289190202a2a65c66f29ae19d2815d02b0fce21b438054c78a46336403780710cde19d40d78eed1bce3e6400a92c12516206c4638777075d4f76661851f10de0ff45bd85210ae64f744988925124241b445e86e1118e0cdc40b801105894f7628f886f27ba231c66c8814a97b3e3c04553dd87fa147c437892127ba233ca0eccd91dad4f761fe851f1a7a1b8429087e511a61d2c2918cd900e2407433a822d1e2b4fb41bb4ee79416006c4fb89ef14a6112c5cd4cd796a6339c597451f87fa14043dd941d0a3e233446488d10c4e330c2918521280a336403780710b5e15d43ec87e51c0a335c65d88f511fa24d42098ee70ce61ac478a94bd045e38fc8d7c8d111920ebc8d783a69e2b2af45448b4f16262d1c5aa8aed27b218b44628691069a532a773c13502b23e64048818b01160b240f68ee71e2a098c106820f1c0a4f743b194b09dcf0ebc1d4822f079a3b9ca5ed4b31a862c349e78c81163952ce5a1949718653b9e55e8a55169e2d1c5aa8b2315ae4e7c71186312346033c1868aba99af01c403794b30d623b9c35893e119ae1b6436a94c69db30ea41d3803b04aa3e2266bc6b11db253341d48cd7074d52ce33981591f32024c04881a3111a1c749f093d5181a52f228fc51f19862f8428f8cc3296614843ec941d0fca1eeca6954d9962653565b38b00a9a7330ca6a94d2a9af06bc9f654d58d62330c280852319b216bc33a81af0dd2176448389031976525ca588859277e2ac453e8a4915ce2c345a08b1d042a433c7a554d3969e2bb45aa8b4715122af470286b10a02369447e8b23215211142d785c50cea4f6477690cf0156532e03394b58a6e18e278acb1316022c8c1a28f148a3f50743dd94b52996147c2b987d90a02330c36c86d527c2) (ReplayFast.packedGroup 6 0x95c00853df856e08329edc93b1d7d4b2e58e845715f5330e161841093f32be458d845727bd245e10e8f80903352dc47184570aeb2c6c4118b1e8ae3282c509803d2a9e21bc4638e3d01d24b2c5294567879654e2063c0c719861f7c66240c78ace15d429087d30ace15d432283fd018e50c491b85670aea148428e806f0eea34fc2d780710ed61d3c2b885010f761f8448b89f910323c0e5098a0b142a4f9450b481986a619249ed81bd22de55447818818a7b70ddc0938370a2df514c5ad4f038daa1c1c781481988261924aa883530cde19cc4648401041a206404a826328be0f3408c83a8903308341179527002245bc64d82fb0c5a238c83b881927b618c46a1882b004205bc5958afb1712451471b8b68a7b72c7c5968b5115d22bf41e090f30a622ed646190ae93f31b5c69e88c90cdd245eaa8923706a6296caa7881d011e512c35886310ce6033420083768acf245c29087d9122e031ca02852107fa50c43dd85670fca2ed44fc511da7a6240a4fcc1bd0a0248dc29185af2876296c038806f13f234fc52d81bd223a4f6c466866f0dd2180404a93d4a7b706f452d911d127a14043a693e1246e0d4c78193db28de54ba781c01128223c0c18888bca7b7104c52d93e1012a4f5442b86010ce61004106822f29ba34e46828b42a2df004412a9410a23b024c048888d27a92ed648b83fd018e50c43dd8501037a48dc2b3943b14b63814a02835327b644745da866f257e083c8b788c7293d4afe3b1874ca2df004443e835328220c4445e890d11a51d36a4e8b4c8acf245c29185af018e06f4a02852107fa50c491b83530a021eecaa887e51ad245bc4fc8567118e23343a6866f040e4afc9f086d52a5e312e76c83af079a55324fcce05246e083c3b192be8acf1eec28080c707fa50c40de9237122e148c2d795510a421f94a02916f00de159c6b49551246e0d4c3dd92bf27c227e433786d5189628545f78a3e98970044a0882552a5d27e63dd8d6927c248dc95f8353119254bca3789f9189554be702876329ee30b46e7802317de1d7ca5b904d156a2d444178e37073a2e2a4fcc3532a5e19a44fc91aeaa5f5544339871b0802225c10694932a5d4afe7028a45155a2d245728b4f13fe2d2c31893d303da240c46286d101624e6c55d9052a2df0f7c32687e914b64afc50589ff005e01444dc8a3f0e5218b43b186990c6208544ad805f1a0223144f1916f146e2afaaa8c1550db219ca48bc7751efa245aa6cc45714a55046a088010a8972054a73943990ae2f064819352922f1dd43b580c707fa50c491b81bd06a614043dd87df0a3a01bc03885af1a7e245ca1c8bc106a60f7c32693b72a7e1ac49e7866f287a07b478b941d20ee350c8298be312b22164398822f006a17a40cf8459118a08345b482a7136626bc40180030b1d2f0691b93a914b6215c50b8903287a2f02a1cc0c706a60ff4a1881bd246e1dd43ef851d00de34fc48b85cb00e21f843b585012872512c35886d50db2515400882bd0822083433482552789512e91b8d3f0f7619bc339871d02aa06e40f1905906a60dd41bb945f0762104c20090b128965364117820d0036282c4ac91e4a9b3350c58e94d915f5512e58f94d915f950e691b93a91dae296c42b871b1832285a48bc7df0a3a172c6b489169a7f0d4c21390891a7d245e88e87df0a3a172c3ba876b018e48dc1fe8501176a234c33789170dbe2434a1c88bd271a0044188820c976b2324a1e8d3d0dbe19a45da944a9ad31b5c6b4554f90de4ea2a18c3530b8a33648fb8775081230eca2481570f6e0aec15b9430aa9b530407c4edf812a3b7aaa5c25b074d5526a769200aa8f024c9f6552d963a112c57d54e9a9d22d4aa8ac52720a553265938b411a2a2d0a773c3571dcd526e46583768a3f0d1447340c79f5a031a0f3c0f51f11031e28f87d303ce532428f80c711fa5454a4d550f961e2c149f28b0ca937543c28087bb197654b492cd4b329365524aa38b0524b22c32aa4cb1d24b22c52aa3c45128fe3202a96cb5516622d1c894d1290c5954565f080c6a993147c06388f511fa1daca8a8ed6a6e32adc3ca50fd81d23d3a858cb5916aa2bb459890b1160115ce5878ae9098f3d4457e42098e6242ba063c51f0fbe131c0f387d30fc2082428087bb2a56031ca96941c818f1eec0f382090a3e1f7c3e987e1098e54ac28e85cb26e2031c49d8ebf0d621b54a6440c78a3a513c3ba876b203a43f406386730c4e15caaa2cb2107822baaa4dcb411612526c58c554383362da208bc3a7022e0ebaaa0cb0508a22c52263c1e70a3e1f4c3ef937104121404a27851d00de131c9db953f0d6254d6339953502b154fe481941d10b254f65a9911916815076a0e8b56a93352645ab44c78a3e1f7c28e85cb0eea140426354c9a9920044a9dc00f28a954de48189072a6e525a263d059098d54e60438f89074954de42c94d2898f0d44a2f8649098d13161ba84c506ed031e71f86b10ce63c544658355018d54d6313866eaa67189ca855531818200eaa97c255010d4dc610481e70a3e1dd43b583fd0f761f7c3e987e126e154b6a9693cf29c954b66a188591a0a4a92a95cb5515da2c0411c95269f573eac589552796b22d543988d10a6e3024c70180910a02147403885cb05924dc413195270116054c33986b10db24edc9018db31206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eec3f087df069e0d4c8b780c70cf2239420995692ada2064ab9876d0456088c60886631bb155cea36946eaadb19e41a980150c4e055c33b8dd90b8e55b2ab4d16f0cf223942098353127a231c464956911b61dfc11194d902f61abc2e6957108121124241890510ae4f52ab8ce2f271955be42c9554a9b319dc2e391f71bb330ec2078319058d0d3eab791a70fbe0d3c9ed861f0c32381c0a78073045634fa5dad06d00e51dd65748afd04721dd21a7d56f234e1bb43ef87e107be031c3dd864d1e060d4c5da8b5516b242c4576952716621cc41bd8beb0466339c5f38ce1016a0d3c0ce8dd8976b1eec3f087df176a11244828c37286e241ca6c8b5315ce2cac5a88dcd07822184368850b2ae953664838c37120a2f8c4328ab5150229345ab8b2d15d2373429886d10782415c4b195731a012ed63dd87e10fbe031c40c8bb5045e53644828c37286e241cab88b5315ce2cac5a88dcd07822184368850b1556455c1948278aae3350c4328ab5150229345ab8b2d15d2373429886d1078218f482b896301be34041d49157079a1dd2a6cd57116a62cac5a88b1d1b9a116c22c8c2d0a162aac819c41f20652ed61d383af079a192407c81a507fd2066a6c8bb516a62b9c5958b51163a0f046e68819185a1b44285890510c255d65559573883e351c4714bb597c62cb45748afd163e14c41e08bb517355366ab988d30efe189411194d9003555ce39f87412396115c00d55719a86555448093cc9e07469c46388c90efe19bc338814f0456088c039859b1e05520673d9480aadf1a7435080730cf255b68fb8353045655ae5d38376aad3231c115877eaacf189400981550ced36166c2825eaacb0ba447b5563a15251ba778cef11f55558611c8c1eaabf4c1417c555d8e2e136a9e6cc1f2799554e30c9492975b51241a982e7175955360748ad2aa571cc43ca54c59426345450a549f90462c6aa4cc8192aad519620c8b12a8971af46da544785d22072a17cb0519ce2c32a15cb0515be2cac5798a6516294fae5848c1d1631361618b8d84975f10d45d752dba60a136a7d6cd8715a9031e7d680c6a5b31b5436c801296fb1a3c5be52bf8d1e2bda8d0c68f16853bb6204830f09ad0e3e19b84da818f031c2778625071e19ba3bacb2d15d2374456943ffa5b21c721c7c0c709de189400b83ff071e19d480591a111f90ff6a9b94468733235496d438f871e1b5c36f93eb018e1894277900b0026006427990df07fe005c33a8eed00da0b2c0ae806f2342532c27083fd0a021eeca4e83990a4a1f643f28e05257e1d34011877516222a1455c8aeb168a18b410a82110d1a50066808d3b9a762e1a3bacbef1c3a52621ccc87d09e600643ba87d30fc2526c49088b1064651cc130438f8a020ff406383ff0c4a13bc80584f321be19d400b91a11dda05d41c7839900da13b43dd942b0fb64f84a25893d285e5002a25c6b10daa004c43c94c520072364801542b8d6214043dd942b293d0e6635891870f764f841e494c4871f145c3ba8019002e13bc31286751dda01b4165817520164684a6585010f761f4c3f0944b00260e3c358953728ca54aa1c7c7e10fa60cdc26d84d5112e0c8c1308399071e55321ffc1bd07fd2066481890710b24b2a1ffc0c70c4a13bc33a814f09e6437c40c86d720161b7c00993eb07fe0d4c6ea43ff87fe1ac428087bb1c0a4afc10795530a2a335c3a68bef2aa9554eaa9807287ff14641ff80729b0b0c4417c43ff85661dd443e8331117a0be448683ff2a992eb68fb84089033031c27784f321be189480586750d620ff428087bb175a225c4588d850fa655742098401084e24f436a80130646096c40c555d9b0a1f6c3ec87d3112e053c1ef86b109e613b400c801707fa14043dd83530812149403885af045a0b1c18b87b911b234fc9f088192976555c3958ee10ec6209c4118023157254fe87c8a46a9772c6c6458af8a7ef219c502903a9b0b22c444b814f0d620ff428087bb1b0a1004a5d91f70a2a512c00995550646556c1178bef27ed52ee28c91f69b0b0ff428087bb1b0a4f841a984091b0a1ac428087bb2a7e1454a5d555b9692339c594553f8d62140403982b300261b54a9f54bbaaaa240ca5d93d2aaab2cb46738b509b0b14043ba8519289601cc00982b3260d2eb606384ef09e6437c3128675029e402c35884ed07fa14043dd9555175a1f6c1a98d85082647dc21784270b96500443c88bd06221ee446c881990324f825b0cb6127d30edc1dd8adc90334fa440c8b2119162bfaa00c013068255626c2c4f30812361418794009b0b006416380132ab20b9420488cb06b23614a084bad818e13bc3128675201613cc86f9555029e0ff41a98bad0a2a01cc8fb840905660b94aac8012975b0d4c35883fd0a021eec3f3955b00260cd4a00840923ee2eb4a4f555b8a02512aaacc5f30c0222f2aabcb1f19162bf2a00c2b3063650040394bad8b962eb2aaac14f0a021dd43e9851900e6512c009955385660cc48fb82f8a1bf189480590df29ce004aaa6c76b11a537ae467866b1bd550e6aa79439275139761af8e5c99870d7c661552f868222f2a6ec249064552de573885915d1527e5a78b5917de2d6aa4ec87d126252baa25c6b10daa54fc9db543b8cde19c42e2814f00e550c657e8457163d50462fe86010f7150161af87472822) (ReplayFast.packedGroup 6 0x52e41dd9137227211847f88a49083a55d4680869729b115ce2b98ddb10b2345457947718ee2031aa5ccae715d252e456c5575956229f45248b5115f620a41a2913716ea44e46805509a60619cc468880d081d39ae1a78773106a1f7c42588491cd631aa9afc35926bd53664708dce9cd7053c1ef94d90d620d4c8fb8dd91d22103c15e80110daa39aca83d575166153660a788a5114620843dd835323ee5124a368c3b02fa1124390916f11c252ac625c68f168d08264638d3d0fbe1b8436f86b10eda1d0439f88cf0fc20824a6c95071896104416383172a11312e0ab866b007a312aa83c06d213a10bc0ab946ea9b334f43588679215a197c209842f08220b1c18b83af01be2394a8342098dae1ac4a6c81570816104c104958baae2339ca745571a0fe2cba104c2092aa9536637086df011a540aa62c857298941fe3478b268eeb1dd43ef87e1069e031c3bf822320fe1224243848b29b25166a2c91a6a9b35154a81507f818e1dfc111822b06a61dd43ef834f29b247dc21383692ae222bc2eb907f08220b1ca0a88d3121a19c283fd1f70b2e088c0ab8155080219b4a39907eaae30d3cac58411058e55c4a0a85c30ce9562e0ab81550802515483f88d71c1a54e283fc7df0fc20984a81887d011a0c8c2cd88b320fd540e00991cd020e540c7ec54d986a637642048157029e0b1ca2a8073282a02342cd958aa90b21f419b8322a8ab5154a1151618dbe4582856c40b0cbe34f23bac7df0fc20d3c06387bb0efe083ca4283530456088cacb841306de0da4a6c8775121e1224243848b11a6189431392fb28424794509803b0e3242b4508477586a619e4208866328e64e8c38c8775041323941048b532b3314c459747758eea2d42104c8e516a62bac597820915fd53661a98401058e5054469890d29b1565e1a98dd902ae198c33288d3121e102416380952b160232ab0c87b11795216063877f0fc20d3c3dd822b0446565c8fb84270b9a171cab895990912121c2458341117a215c5de887b290a4734083800f142a55844fb559986a61f7c3f087bb0822055c32f81550cc62494a39885710fa21ec8e68fd9020e08e49e6559786a637640a7865f0cc601cc46985cd2b2e122423b89192a5d565e204892510fa0b1aacac6131179564e20488cb1a793f167e288f4ab1f12142418010869f0d3cac7876d2b2306f48ba8679174d563e1a780c72b1a1dfaa55d4ab120d20261b08808ab1b06f41158b90ab17152427f5589a3ee102aac3c35302ae53648d35585aaee1feaac1c6250ce219bc0a7859b00e555de33c85850cdd50e60ab91a7213a102c33b9471030e4f7e2e386aea7af4f444814b71a8e215da32dcb71011d19062148e6d27bd15de39085770e3d0d3e06387df069e19045aa8b31246a1cf48758e1b26a60d4c3bf822b044655da320c641069e1cf470d87e1018e0d4c3bf822b0446097c9eb81b503663a4421891f706d24ea42cf83a51132175c46d865b11a54f5e358873d1c3643ac009800f27ae1124a1c814f086230eaac0c3d7271119061a7873d0fbe1f8406387bb0efe08ac11183530c8255deabb86250c4e022aabbc15518fe4c0c33b88db0b3e12148f446418e7a386c12f835321d6041c69980131f12003c4dc89f7142600bc2988fcb2b02232467386412aee1af442b886520ae424440a93a9129e51c4336843113d645cc2af80431422077406d8188ab03004c39e8c7f260651c468690910d7a50e2abfc8571f1d55f635e8b18aaf70aecabcd471260555de4828797089208e41d78a52aad3234420851ed86b247b270dc8731c3539cea058e72a8e31a74a3850eb8b4a43aa1a7d5690fbe2cc41a79575a46a2d52ab4c34f0fbe1f843dd9568871f11cc1c7556986a61ac41ef8e6b0daa1b649358ab114fa2d4c5738b2b16a2041c17d8c2d0a16240c483863b0892066c89c896f2ad20404ab78699155620ac4718413083e2c7449d83d71dd955be31788e502da02b406a556994fa2ac431d819b12ba271c6e0899b15a2544c1e2804308d6091c7e38329155549b6481885919ce2cb2935d56f1205461e57583c515a939ae481890729fa39ac186885f10b229245a98b2b168238e4a748cf51eda239437c882b155606fc95d4f0390562e02735c90712060c34a7e8a81149a2d5c5968b430d1e49ac67a481992c6269c196434f8fbe1f8406387bb069e20647818e6b21613c0e213835308e20f249058b79081231d41b9918702ae08ac11180dd022a0b1c18b83a49cd739ac46686250c4e1dfc11191e51e064bea735c49d07be373c7358ab114922d445a094e919ea239441490ef257539ae73591a70cde19c40a78d3f0456088c039859b14a63c0e4fb8ddb142939ae7818dcf0e9e19e447288e11f2a0b847358449120a241c5f188650d862ad45408b2d16d226dc28588309cd73ebc21383530e9e2de42048157029e199469f8e6b0d5e088c2d782c705f6023427f852720a62ad45408afd10623a0c93654558b42023a9dbc5a100253ebe0388fae9e072b8c5a18ddb15ed39ae39f8741011a39aa40cc34f0fbe1f841ef87bb103229545448b5516b242c4576952716624edc398837b046614c446285030c7a02d44d848198f761f843ef834f06a6031cab491a71e062064aba8c110efe18941119454aaeb1cfc3a09455a8aa55b635e8a1aaad3)) (q (ReplayFast.packedGroup 6 0x1eec42c8f85135e240c5488a631d3a32ec56e8859273e414c5f189590bd211640cf8083133a359c1214e9d952228a457589c599d22fbc6718d3920a60e745f182dd0b7a05c484649af90b238144e283c11d3a32ec4818a9d135d3a761dd83b11b6a3de454a8e9d15713de670289af8c9a2fec6a189af20a53a761a89230938b2164326939f120608e45fd90531d3a237465d89af00aa014c04e80570136027c54a8a9d1f4612bc1a887f7041e104c2128a9922ea0dc44e280cd079a044c8db49af97c617a41198239046e2164547950f13421fdc4d788c49d3b414c42c939f1d3a240a4d7c9af00ba0abc7bc4e9d97c6067c2f48bfb046608e411b88591a623a7424e950f152a2ae41a883c92461543e0cf85e9047208dc01a808313922314235834d07d22adc2748bb89d3b112401a864d2a1e2da404e809f152a2a7455c84af06a21fdc41184131d3a2a62a87c8c5135e0f7c1f08d39294926be4d989a1135d3e1642c81651c0a1eec3268aad15ca543c65d911d20a64e6c5f185e908922a3ca5889b3240a0a9c4018f8509d2163aa87c16515ca1f9c3dd854d2a1d552649d952783c232b2a87caad148a2164702890320a64e6c8168be3151e067c4e788c515762d3400194f1816218bc31886970a2553660d1817503c526be4d780030b1e1fec4018827060952e61828802a9032b9449f8af8a8a7338cabb8bbea77b037c606531da46a4f6a97bc6b127b5401e49d83c90c3e22cc30c9305269a135a7fcd34d07513d86038931c9e5f187c0394d858b360232688d2f7203a54821fec3c107862b021a7cb0d10b22c3a0b2c1651976401c0b28771108e0d3c9de83fc8a5f514c7fc43fd96aa1f845768b2316260f043dd87df16622f845a38a651602211c52a8abd0ee22d64398939b1b0a23d447e88af2152175c2d7859b0a5e37ec68882231a2a285c42d80ab22520ff42818f608a5f104c5448a55157a0f3456b8043038e299c2978fc7095604441948f2e9b0b0d4442387e10ee21a8c5c886a5215208ac8c99563260e1dfc1bb8015002e0b3446394ed1b0a0c641d74ff984562e447fc545385e620f439e82232152167c94553c587623654787500782ca1dc4423834f200e4ef639e877f0456088c5c8928b29e23fe298bc3c1163d401e0b28847069e2f8465d87df0f76543ca9b93cf296621643fb8edbaafa54da5f0c8470d3e2f82735c0f3007537ee1a8877f06ea231c39f87412a91365606d8378873705ec33b43838a620e0c67041659cd61dc43ef81650e7a20d41cd8b5516621dfc11582232516167c2d38073262e37ec50b439b8ee2059441a873d0efe08ac73582232516167c03985a70fbe1f846ca8351200e3b6c1a892fb14164ef40a680d90196037c1cd80f31f4e18ec1b9864916821ac40bf818707fd3b6e39e8351045620d4111928b0b3e01cc2d38edb120a241c42b86b1102e09bca7f9415011a19c460880d9030e032c1cd83729db70d4439e88352516167c03985a721d611242289371029a036431380cb18223b6c1cd94572a813b6e39e88352516167c03990eb0b4e4dc406c814d06a230449e2862301960e6c07b837308763b6a9b8c08b26e14f161a8859f00e6169ca38927526e2053406c80cb0ce2037c3588e3ca6e3006c04683c92a71401e5828b0d13de37ee313814d01b214c46fd80ca9b2b4a2c2d3900711b64dc49de8f5113ee189c6ca53bda5f636545055371a3ca365452950b1829a19c2803c9ef0c4e0d5c9e2432d929e27ac196455d833a1572725cdc10c1f1cd485d4573846e401a2aec19302210cb62ae855f0b6e183a0b2ce6b0fbe1f843dd8573157a29545448b5516262d6c5ac8aed166242c4a9382371a2a216c725832d11ca238c2e0882b0fde0fd40b293bd19c10cb629883510826106c20c841d16460f241b8820f04560cb431e819d19cd0cb65918a8914aa2af45b48083171226b42d7832d27122a7c56b4e4b846e08bc5898a8914aa2af42248e4b11ca238c2e0882b19c2037c0cd83a516d20ec41e68b8915ae05bc0b58cb29c970f845f345738fbe1eeca298e6b0fbe1f843dd8e4b0ae50f8e20d841d07c63e147a54e4b8fbe1f843dd8e4b15ce49b657493e515bd392e3dd87df2a1e0d447258b2b16a249b4a40885f10c24dc447288e30b8220ac3f794b9120e0fd43688165155552e642f8a4914fa2ac434c8f4aa6e3104c20d841d06e20dcc115822325f64dc448386b10da24f3c55594710b5e1edc338537188322c7420e841b149229f4558844908ca24047a58f5b168224ec9b854818fee24144818b1d0892118c23293cf0d9e24ec9b888e511c61704415869915554dc6209841b083a0dc426c8aab0456077c2d78072a4db0ec41e483cd163a534c56887f70832358c25581c11a8e30dca404e4baa1e1d3ca5c8ab51502293459685311f9649b435e86d129b2239447185c11c962194480894f13d6280c8b988310ab63fc4461834d0a064dc2725cb2d0fee392c1e48b1ea9b32cb45268a81156a0d44209841b0832107470e83c906e2083c1158e4b10ca020c5b489ad17120cb42d78a9f27122b4a725c905279a33842248e4aa97321648298d4317c6240c2f484651a2a14dc51c8aa117ce0d3455b520395b60eec5774573a40652e42b98b5115f60d1423094d920c6238aa6ccb5115f62dd453e8ab1068a) (ReplayFast.packedGroup 6 0x24f448187b710ae01c441c859f0c3a4f5445e830f103525f6394805d02ca26bc3f3862129e239cc1d883c107760f149b786d90daa25f4aba8a9ca6df1884a7894bf26dd25f64be957592761884481890710ae11245da86a103be46ec26e8643066e28424beca6d015230b417d897ca6df1ca43dd95a52b7231a44bec9070c76066c4628dc1016a25f40774e73935e05943f3862129e201743dd8e730f6e4dba5dace8f17693cce98283531e662de2739c09b013e09f48ad89028f6f12744838e7315361eda9b7d5b90e5256945fd8c69220f567448350f1a3ee0d4c7cdc40b1e6710240a795ac9ce71274adc87292b4a2fec63489070f6e274689a912e80bb05944d787e713a23ccc74e805d279d2f4641b9255057610d45c2880914161d2c1af90eb1ce64dbc207405d9d3a017435e8ae294cf1b0c3608b6912e2299caba8f6f00b6000437880d51f35299e482886516d2258c5c489a70656441a02ece9d00ba0f0465d957c8de3071c92786ff0b6e4aba02ece9d106e0174050809d013e2aa465d86ff153a19e45e8405d8f7656e439495a517f63a7441b854d21e2016402e82cf14c2085416d8fdb04fe142453395c90d821b0c220896312a200c4067862f0de2231405a810cab932e446d28b1894cf298439495a517f6351c53395b6a1e33a7441b86bd21e2571e65d8b18a1e31eec39491650d7a56dc61b90f0ab6f11242288b0906a606f497c8b90a1e31eecadc87292b4a2fecadb4f3393a205944d787e721e22b9c5a98f33279d57167cf890506020c2413c55c38eba18b2799c6b12b622c741e08f32ab631884a78893b2b66215c44d887110e62414083844903b2136cacdcd990e4153c641c80c72b553cce376854d0f7645f46e68a4914fa2ac436786d122562e24abb898b13ae0c9c22c84ad120a072c185827d021604243188f330c7943c64e88165135e1f9c2a687bb2b3628a45318a9115d653c457186c10d861a3c89a8cf5073a20bc5b489632b7e570c5c489e521e153c63108a910e521ac43dd89572b5653c43dd839d226a2a445318a2922fa565aa78cadd127656ccad88857059e53c448255b5873a44d46e6917d29e2257c5c48c37135a2da419581930959566eacd95b513a1570e36086c30d1e258c7ea88e513ca05a4ae0c60d0dfd56d69e891952b6929be3a48a6ea32b028404e9195155156fe36086c316d22e24adec6952b771084472559b82ca1f9c31089d10e521ac44d787bb12ae56aca5f95b52b7256ec59087b70782566aaddc7bb12764c14ad98857113621c4439893f1a662bfc0ec8d40ab7308dc43292448f6f1124a52835323ee102472e840b057608b43db8376ab371ca4ad28bfb2b361b3c8b295b78da243fc5c555a78b821d7aa5fc6212b4e0f041e28a9d297e2a32ad3c09f01361eec7d1827d041e08e454a83512b4e4fec54e55a7813e0274ad384acab6b44d43dd839d15361ca4ad28bfb2b2f53c4acb55b38c4224ecad8883b20d956c603981df16e156be982835108e2482c20495ad857601caad5c8390b3e56a634e85d6ab4f027c04e844908a212bc54c84130812397420582bb02ae51c467789b89c8f108472388e4a26b20b489a92aeab4b00dc01a8794a9e31ca48db839d17f62404922878f006a17a4abb49d182ca26bc3f38b4915ca274474e93c6a4ab2e449814e9d8d3e24d483049d1969a29e45568a451d3a1c9ca7889d1167e4f0c36086c319ea2394316862f16d20b842df925493a31c9ca7887350e661b447e589d0a9e30bec43289050892118c22c846716162c6c57c8353084e2de490583c902aa3a3c875953893a318843768a79155a2914358854d1b822574a7889d1128e263402c805d0a2618c40678acf0396190c8eb8b1b0782363274ed3c70d62188474e83c1078a2c6c56794bf8c86475a74ec7bb0a9a29145568e9d120a219461b86210d6253c416794711a262c6c49d8b71297e077c74780732b47167c2eb4d138652344aa78ca79155a2914abb946f8d2e18b42df88e09d3b24040cf902d0f221e3c11b8a8f139e2aec29b94f1118926be0b287bb135e3a74a374dd78d26375aacfc05f171227ac5b4860d1cf61bf24abc7bb0a02255c063546f95d22d445a58e052b3e32ec58f8c81161e51bc4834f8d9712291c7c68b68a8df0d4c219844928624814612814f02ae51bcad0c2e70859567e5ab8ab51502293463489071206219454d91b7225e567631d88c5033602d431c837f01062aec4e4834b08d5520e67a868f1c723fa495d88e4a25f37348974e9d935e2d440b28b4b1c0a3a747c29482ab37351c5304a6787821b0c360890108b240b4aba8dc114c2085416d82e112aa09fc53380309d3b2d5c57487bb236e0e7454d8a4d15022ad474e9597986e55de3688b692ac62e22abac6c31f853a7654d8e9d2ac71a64a87d0f911c946de288882d0ebd3a765268ab512021e3c895908c935f05943dd89af15ce2d2474e91b716a63de67bc8906a36f292453e8ab119d22fbc6718d39042a16f4834c171129a270c6808903120e217c89c8f4b08b6108a74ecb490f76193474e8b53279e3e1634f893520d13de665d84492596534c1a88433240a30940ab814f18be06f45c882e72ae53a765248a7d156233a45f78ce31a720b742de817100be34044f18d67177e1b4489c4d678bca44824d7c1651c0a))) (q (q (ReplayFast.packedGroup 6 0x614a36829306e51e6e5a08b2716321ca428783d50f362f3a9a1c0190e924d0a4d7c82d160a2c245188a6915322c3428789af0c6a05b495d51b5818e1ac4ad5947100e646d4858c627216146d6358947119de031cad580730fca1eec8da83ff87fe225c44c94e38e361c84960c1dd0c910ffe3a590eb06aa08743f294db03a60ffc32480db1f0146d6505802f142626e4028850f0e5244d41ce86cf0ec64abc16f9576a21721cca6d4ec19276302a197c8b10d62059402e8ec1169a4f1c585833b00da08948858cef065e2c6cada87f72afe27fa885c67919f6516c1ea893b181657ac1bc95ed01b93f8e2098fe297bb1d242d384ff17ba3bf2760c8b10d62442c9e88faf19de017419d80710fca0894a7186270ce219bc0a985a525823b0431182b52abe46d2a71d5e12a1a55b43a582b906aa3e3c10d94e310ae092c21c8e40abc3089467d821b011a5422885c8b10d620174af0910b162233bc1978b212b6a1fdcabf8a3ea2175784458910b00b9086e10d82b905f1442e358910b065f089419d806d00e20f5449d93052bc657ac19783791d820372885c2250d6233bc19d87bb2b6a442c3a582b906aa3e3ca718857045e241492294d2ab6b089419d86270ce2546c05e8153001e4b0415a8817270651ac14583ad0645442e13380390036282c01789b900a200f488595b4abc319e4af055ed83b21c5c960940eabd70f6c0f084deabcf1d242d38a6aabc31eec02e87e511620b3caf48225067633ecaf382f90e920ad487595e1002557a66b78b2eabcf089419d82cf0d6233ec17c82b9056a542431395dd0cee169400795e1abc65784af2cb0d183a2c72af1c93b03b2302aaf0d5df0e5256941ce8bfb11c220b428790772b2d577e5828c1d162957761ab80bd06ed54264f7808b011e00e401e8c1d05360f5405448b18d62059402e87e51162208441d8e8f029e5424ae9d5d11699542641088e111c619e42099508aba32d4c70b8b2ea27f053ca38950902fe1c82458c165227e22c402e55cf8b3e296a458c6b1278e031cad595d3116224ecae7513faba244fc9e7556d8d1e286a89fc05d0d625744ae6943d227e469c98188cd2bb60b0cab655dba426167c40e543d8e92169c8758e1b2acd44fe1a987bb00ba574439495a517f61ac4ae6913f11360a3c19f82972bba504c037859f275223341b884010ced504e03991f7030a0de289fc72900ba1f9435895cd227e0f54213943d0586576c2cf94130c4e31c2a09ca13007200f4a098d52abb7109c1a98073030a0dcaa1ec353242610242cf84491942206a89fc7bb00ba1f94ae887292b4a2fecae695dd058644fc16082c32ba224f43dd805d0fca1ca4ad28bfb0d625734a1e859f0b9a19dc45e88712bb550f603995df029e19da89fc627227e50f2aefc5a51022188c8da55dd8d62484c2cf8a5b1036207443888732bb6233433b55db82ae05548488d33137226bc00d521386a6484c03952cba5962412ae8c6b100ba5744ae955d98e96386c00855d7919a1984a4355d585f22024107821b1aa6284aae9c0c72b5657348fb80732ba6077c60555ab8c3e56aaae9d5cf051e0a5c8fc55cd885e0cecae655d18d62017445788b1127653c4ae7c35321e247dcae6807328e2053c67791a72606103c46482c30632501c01d803d18021262ae6c2bb2911572e86795b78dee2e242ee89e7295d56c6069810c9e331d2c1af8f18a8730d84a1c512f88b244ba6abc05f171227ac6ab559f90c614e43c74d5796d218346ab54af96d218340df86faa20f20dc9ff4ceb859e01ca531c37d118926be89a917d073a56fa4bec6bd15511ede04e809f0959128e8fb835308923e6a02ec9af02ca1f9c02e84a316923de45248a7d156215345a987b70b5e20e42cf861d018e175ca788679168238e467a8903120e3e5453147b796a6292453e8ab10a9a1edc58e897d168253a471c8cf51206241c7ca882d14c720bc186959e92fb24ecad8897d1042229c447890711c6424c675497d92761884ad886d90daa240c0838857295d1ede24e8c81161a241c224897d2595128e02e8165135e1f9c3db8837018e56dc251890719761124a5d91072961128e41b80c72b6e15343dd8f850946298aabec00f1fb1298e5718a9114c61ca44818c6910ca55f2251cf85106e031c3dd84a2ab9317743c755c78cf22e4431786f90dee0b3c920559d8bba1bda251d5b70a9a128ca7e872912062194ad2959c89471ca4481886517f65694a7e84a2ab6f20dc2cf861d0d46175aacecc690e5220dcae3957daaea19e49ff55758df21bdc73d896313ca183428885bb0ebd128e4838c69106e153422d95b709464ffca5fc59f276718742eb510786b23e6c97c93b28947258c4a883c10cf22e4437c8d87059e128c0188fc3042209fa3dbc05d02ca26bc3f3854d0f6e29145568a79169a441c59f93c31c7233d4472890318d21bdc17088650b76567a883c62129e2441c53c8aad148a240c634890710ca56743c48638a20f12746408b0b120e52ec224897d86b247dc7cd47b780ba1edc575872912fa2a445318a291206218c432910692fb2a445318a291206218c432917d13a2241a3dbc05d12fa53f43db53d593ca18323dbc7b70e5201743dd890310c621945fd95a5220d4dbe584903d9e9639ce34c903c8f6f25f402e8165135e1f9c3dd94fd093a) (ReplayFast.packedGroup 6 0x1eec32686971a02267c4ee948316b22d3c3948aed27365062a41cb5b1dde2d3c3f28cf1166150665ad869716b23bbc5a7872927c214245f3876103e60abc3fe880110b6163a9e0d1a719de285c161835f1cba103c0d6814f1d1e442a638cb5b16462d3c3dd867926de30746388b12a6df49ac5ad4c7198e2208474781850ec2083c1a9837698e34c04a1e93c122164dbc50b85a5284231c29e0c15506a630ec20781b10586285c31380cb0cee06149ef536fa2164d4c50b82c110114c0635094711d1e496415d943d10e221cc4049353142e055497dc35f081d49ae77788e0a4b30aeca1e8f8f1012285a8e9c30f11793e2e0da8f8aa36b0c64205516f818e175a849c33710e6424a4e8c33f1472274476095e30112077c7bc8072843751c419f86a11d1e086c4e88ec11ef2100caf6803c8e13136c38481e1009a255c2bd513d8c4215dc38d81a30c86078a814c6052051445600990909e433a3c4398f20a07b4b5c23984da9fff005406e4f7987aa089414d44a39b6a2d2a197d1d9114606f202ec4a300ba1f940b287bb27ce1eec0b2805d0fca0cbc251903d1ef23e146d292589ef30cbc7ff8f7923b64f3a7ffc05d0fca128c935832f0f7601743f284a323b63ffca5589012851441e2879076a07b19e434f93e7207a441c6da8d6f1659441e6b78ffe9d3b26844d983051289299e10780cd22e9128e533832f00ba1f940b284a32ab61f9474e90c9906e031c883859f0bae22bc47a4e9d906e2e4432e865f1d3a2f4621a82bb290e233c20744a394ce0cbc02e87e502ca556c3f284a321922f445868c8119762c725e8c83717a2233497d88f50586225c40b50c98fca128c481890710ae11248648cbb19ce5502864ccef234e3c64834cce71425128e33c84a3207b35bc59544a38e52128c74ec679120e32ec6b7954094fb071c06a4a6782ca0cbc02e8a671f0a4f1a533ca671d3a4f3a533c83714ce29f446688f529ea3b5a7ffc6bd164d299e74e88370fca1eec5c88a67119a198476b95651039299e33c8d6f14cd128e5c888372bae128a5fdc1a3295929f6358866f0b3e441a533c6b10e52128c41b8b2714ce53d43374a67960a1a8c5c88a67120a2dd4224954115e6300c1e7911494cf1ca4ad28bfb10ca24041678aa104ce42a48c982252a423ffc57983b714cd128e41b943d24aa10d419d82bb2ba90cbe3dd816500ba1f9419784a322de4f9c702903d156229f45248b2b16a234bc7b68ce320d234e281ed03d18d214c471e80df17f627f48298c57120e408c5d4822f0892301457e50b182d6349281ecdb516593db6417876105ba238a71dc19b1c7927f6050809b0a62157a4e2d2d71f35128e3f4832f02ca01743f284a3138a2a1455c8b53169a2cbcae88b110e5231a46a982df120e1124a528fef13a226dc5a28f6d10652716251832f02ca01743f289fd138a2ac453e8a4916562c341b18903120e112418694d308ca2744a748b4123a623924fec7e5148a2ab453c8b291616241c64084492962274459f8f6d2905274651c8a70938b128c19787bb0e5227f463489c517f60e74ad294fd120e44d43948cf1105e2744a41936e938b27f4251832f00ba1f943dd8a39138a01cc0ae8c691206241c432844914e21ca42878d53004644d467890772b4a20bc7a58e3a938b0b3c6348903120e219422489c51c7632045368a9d146a44d481e4e3b946229a454c89d11605271619d89c493fb1ca4251832f00ba1f943dd8b0513fa28e46408907162a1124538c33f07aa24ec98284d69473187ca7849fd954229c451c9571164e30748db9482938b0f5421c893b09ad128e0b2805d0fca27145978b4d2ba22d4c3948d5305be2ae45428a510fd20cbc6348903094621945a28f6d106627f4500896312be39ec86449c580ba0cbc0b287e51c762714595850f120e11248788839018e56aca9e4e3b948a2ab453c8907089243c42d78839018e56ac59f84a129052716197805d0e52271425194fd1c75128e4ab89072b56128a71dc7bb0e5231a41a98d53041e008c89a895719e20e74ad28907105e11244e890f1290656ac58c84271c75271602e832f0fca2a8453887290f76255c1ce8c69120e112487895ab2ae255d459349af90765732197c32f02ca01743f287bb27ce0cbc0b28e0500ba1f943dd89c514a22ae45a98b57165e57446a1905317c6143c6988827135d27168588823237233c455089c5165542c68db8ab5150229345a88b2d073a354c67882df2b2d26be18494f7211922c611293c08f37254c4f3804522790cbe358805d0fca059419788211146229441d8e8f0f362d341ff94188f370cbc41c8e8f10762294451882102ca01743f286b10a4a0ffc4d788e12ae21a3c70b8b4087ff51c4a71432f8f3622c419793430d6201740b293c7018e56aca38807307fe42c44ff43ff8fca0ffa3cdc32f018e01743f2879b135f2cbc5a987291aa6574416f850f157229443f489af168a3caca7b8f6a935f2cbc5a987291aa60b7c55c8a510fd256acaf480730b8205747b5479b865e22c4358805d236a1e6c4d786270ce219bc0a69300935f1eec3f2934304ce1af44d7510b8e9643ac8858010935f2d045938a411552286c39491350a1e07b46788bcf105e085c4ca94f712bd1e6e02e87e511620cbc8da87bb0cf223944708413135e307435e879a8527)) (q (ReplayFast.packedGroup 6 0xffe48a92c50ced0a6602e886f0dae24bc51c8925224e247c46388cb07fe43aca058817080a11dc98295b304de1f9c1b8829913a10ffe4528e8f10761a841ff8b7102ea19c2202c92f10de1b5c48f88d71196231c8938925250e502c40b85a7080a43243384405a97a101424850c98cf251c417482e72ad540a60c781ca9e430edc22a8dc29d3f0aec4044e41862e080c1324d9382ae023a69bce4127ba2c0a638c8211b252f760a78e9f24252f4632183d901b607747524a89a4f6418250bc22500e527c631e853716da0e224abc8e31b9a231420f895b03e6264c10b48b1819e02e2124c24926c519a602f89f10d35177e161820c8a6b1a4c470421b8e9608320b9c17d02fe0dca0b2cac5158e307456a405d80ba2d540b287e5166248d410d41658cd232ec0b2805d169e2d543948b230f7619a43f38f8512ae05cc58985df219235745ac8413215234c429a884d0c3a16142eb45df8cd244fc2ef41738cd2086c219832f1722197432f8173109e2f42384c8bd1fca206a334c66900ba086c3f295068cd301745ad821b02ca1f9c576866916261c244588b4718e22c4a458cb4f0f761b5436c862126a634dc5aa8a8914aa2af43268729118a2a6c8db92af069a496428488e9083a00aa384c05d0cd22c4c5ad8165169e1eec591841911ca238c4178b1316aa2a2452a8abd0c9a4962334c05d15da2d6c4588709168e086c358816500ba2d3c5aa87290f761a3c4ab8ce30df22d641a984271d223c84334814f02ae3a3c5ee910b142d3c86213849d0d624d7c61d8b0108920eec11c838b031e4a6a384c8b100ba05943f3821b0daa1b6449d862126a60cdc3844d37866e20847778873281d1c2636a86d926a611cc5a78b550e521eec1a984271dda1c241e485271a6d22c60b287e70a9a01745768b5b04362d3c5aa87bb16462a6c4588b470d621ca452a8abd236e1a3c86786f71712279c30685e12b9122c65918b5b0daa1b649a98aed0d621eec31d86390a6e3c8451c91f711613c865a78729236e2a2452a8abd1dde373446280b5005522c61a98a390582103c909866b029e3c8234fc93711f6137c0ed8c5e8437086c65d869e843701744588b1316b6059410d8b4718e31a3c638421b843601744588b1316b61a7c0b28b4f16aa1eec326926b0fca2cc4287902927b549ae49d8b4f16aa1ca45448a55157a1eec3f38aed0aee078456b88c5236e2a6c1a592590c5a18bc28480d32801496639488c506960d348db86991a02277492c8b8717de28da10dc67900ba22c45898b5b02ca086c638c8e5168e1eec81f8b4f16aa1ca48db8a55157a106c68088e11512570c9ec85091a760d2c87b421b80ba22c434f8165169e1eec49d869d28e24c1419e8c710fca57ac59880490a1e086c9f04c718d3e51c419e869d260a24ec33c805d11622c4c0b28b4f16aa1ca43dd87e70c4231c40f08713009a255c2bd85271a6e1e3c1e48857281e18bc066929e98e33504a6a4b7f9072573a458c69f084e0f7c02e8b5b093a05945a78b550e52295455e87bb11624f047778b59236e1d846718d3905ba1a6489148b180ba1a7c2138b5b02ca22c45a3805d02ca2d3c3dd8b550e5246dc34f849d18e21f945988e17105e2dfc8884c718d3e059402e87bb16aa2d3c5768a9b0cf21ca48db849d16fe2392625c22d040207fcaed4b7f87be295455e91230cf243ba458c67916b64c04935469f8d3e312c854805d02ca2d3c5aa8c71227e213406388f5115e175c2c285af21922d647c28b471626104c59187bb116214d65a387bb169e1ca45448a55157a1f9457683c11e624e6c5bf86911ede34044ad897324b24f6431888c5069a019c06a84eb038e14d4255844f16d1496628488c5069a0d2c5c3513f8d4642a2638cc4b08661a7e625869f18e2177c6aec8f9114623f22efc05d16262d1c5918165169e2d5439487bb0cf22e4416785df1a6235745bfc7bb1512295455e854d0fca2bb41e0939b24b244a40e284170dfe2dfc25551299a022e244b189e7037e57022efc2cf0cf22c4c46e8b23169e2d542ef8d5d9ade2cc22efcb470f7619e45a787291512295455e854d0fca2bb41e08a651602177c28886f127b218d456b820f019a517a2efc6791aba433c0e284170dfe12ac2ef844d16ff113c5bf4d5d86a219e44af8a01106618b43b08509041e019c055957298e3312c02e8c7102e60cba458cb310a1e44a234fc9351ab905ce02e8b59164619e43518b910d4a1a7c5a388dd06a605cc20782e7174e51220b9c05d16aa05945a783df059e1eec698913f06a61ca409a815702e622c43f341738f760b3c1ef8a8914aa2af42a687e515da0f049cd9259260e07140b984ab019a11245d653079a022e247c6896313ce067ca57525990b61e3c2f495ca856f0adc1109306a27f295455e953e98e320dc9e08b9124b2225c47b4c4b80ba05945a78c7128322d6c2098d3916b2520ca4388211146229417b8e8f11d644fc625548796b6104c69c8b5919de469c50b8a5b0b3e47daa41cd9916b531c6638941982ca01745a78b5b16462c4c6b1882f105a106469c8b5514aa2af46e68d0113ba1ca45448a550f7619344628beb069a0d2c2c98b870a124dbe29b84ea98e3059402e8b4f16aa1ca463893c102ca01749b78b5b1dde238c0b88b23083e2d549b78b5b07be2d3c3948a55157a) (q (ReplayFast.packedGroup 6 0x24c414c857110de2ed403986051166185c2b58f8f122e364450d8a6f8c4a29ba6c8c073260a21bc46388cb102e5384173926b01ba514250dc9312626288c490891f1e1e112423f86b128ba003c848956d0ded245e1eb84df09ae06e40ea847f1a66004c007956d0dfe424217cc47706d63ccc46388c90b3e3642142c131053201742b8886f0f76193450d82f900de01b49a18285102e370c3f289170e1200541aa821d22161b84a5e86711192388469e83b10796112485680cd06ee104c9a8957129d218ac298874d255e3c5c62b87291a8e0bfc7e050ad8c5e18c4ab8850f27862d32384ca3901b21c2248bc06d268615c406d870906aa245a384c06d058a53fc51c94150e11370e02e886f050a205c8758a1b05f201b49a1806f0262031c14c8571085a370c856801506aa442c37094bd0ce223247108d3d28060f72856c04d0fce01b402e927d1472371c1ab80d911ae53aa6e1c7e70a9a0be4036805d10de0a1440b842d14364d0c0378131053215c43dd864d01b642b41aa910b0dc2073ca5e81890ce2104c464945f258634f422494a7182a370ca8692bf1d3e0d147f84dc3a94e18b4af2945b11d61d74394882f1b8542b606d806d058a53fca0a808d0e1319c41ab9516850b286c17c806d268604c4063829900ba15c443788c7119a233c3a58b7b215a1f9451c80d9029a19c433a80cb0dc2204c00783350e1224541919333050a4c0407e50ad80ba1f9c856804d1b8e4c1c51c800f01b21234a7550ad80da08b406d8377147205e4a8c42f9943604c4063805d05f2553c03988c70b3e568c457928085f31eec02e85710532496450d813110de19341678f8f25361c9c46388cd0e9242b45bd8a390fca089419d93631a7a1b8400782b506460be41178413230a305474f88e4a6c728e4167864d08924c1c00782fb091a52442098fc1982a4d44a74957113fa56942988ce1108a339c74f8795033a17b457f8ad5168a08fc7e0529b90de3e3c2b8929aa15b1f9c2a6804d00ba21bc7c782cf0f7615c414c8a1b0262031c39388c7119a1d245bd8dc7260e11243268a390156003c2468f0f2159371e02e8d3d12423b944578dc6a60f1b84a035259943604c414c805d0ae24964962954f00e6111c46688cf0b3e532ca0b52c58ae221bc7c7822506764c048758817102a538417485a724d64b1451f530187b21d249c180d7147e0234962d56d2a11496602e886f018e04c43f394bf00e63e3c1678a1b053215c492c929ba1d6205c40a94e105d20b9c2d38a3924d7189caee800f0dc219c200dc9ef183a006a92cc7bb00ba0a642b887e70a9a193439388c7119e1d2451c80ab01ae29cc1d883cd182a42b4a5384491d3e34f431795e528b64fac7e786b117d646dca7e863b20424a6a856d04d182a517474f862d2bca516c6e190c9236e14243ae87b7183a43fc0158ada9d3f41349e194e90d1e543455492589b87413460a95e528b64fac8648beb236e1edc60e90ff22520e3456d4a39947e27bc00d956d1839286e098829900ba15c443787bb06a6286c037815d00da10c40a790f12426452462984490916511416194590b4e28fc505802f00a226e400d89ff14a655b439483b70c5a144428490bf17d6256c55f8dc2943704c402e8a39135e286a51cc0c710de553c03988c70b3e568ca2288af1241286e09880c70fce52fc03987bb00ba0a642b887e70a9a0d4c43780711f1e0aec2178e9f1f36272c9d38b85147e286c505802f00a226e400d89ff13ee294c22487272ada46dc31683c1173624fc284862f21fe10141a485ed0d7e1102098c29900ba15c443781311f5e24c451c90ad030e06046059235102e205432e892524d649f293dc93118160de426c822d24d7120488550ad9f5e553c62586ae947311dc492865f16f115c64948a8882630a6433c805d14721f9c09885710c5a42b4287945b169942b6aef8b2e9dcf061c46782928ae30d4c2b88187052515c67d7867910de553c35788c7119a1d2c3a4859f10360b042b8848b258a0ffc33b91610d6228445b8c0a91b0e42422b8d54f0e921d2c4638f411a7a1ac43708a11001e15c2098c3d902623b9c0c2818703022dc41bc4ee79f5e4d0c1ec886f2a9e1abc22388cf0e96167c1b89417103642b4137413187b23ebc098806f030a0604a098b71852a1914099413186a60f647d7867910de553c35788c7119a1d2c2cf85cd103604c45d38f8082630a3c1428295117a49741ff8d3d0dc24304322813094730a647d7805d10de1f9451c8b711dce06140c3923521d6205c40a842d0cba0de41ee88d71a7a500c93e4ee79f5e0174aa786af1dce312e463859f25012dc63f28faf00ba312c5b88ee700de05ec0c3941318a60f72773c8af0fca01347d780c700ba21bcaa786af118e23343a587490b3e206c1ff8d3d1dca371a51cc7e50532017451c8ee6a1932bc45818ffd15b93b9e7d7934310de43240c2818715160f3491a8817085a3b9c1bb5235919e1d2c89fc22d28d943267d7934310de553c3578447119e1d2c2cf822d10360ddc16290ad81ae023251cc05d05321f947d78c4b14722dc61a9946d1f5e21bcaa786af118e1874706952e94731f9414c8faf18960d4c33c805d10de51b4aa786af118e23343a5859f10360b041ff8f411a7a42b437089d18826239469944059e7e297454d8beb2041) (ReplayFast.packedGroup 6 0x24bc3dd8bef1a7233a467180250b7a104c1078679257e469c9f492591192189491883771a7a55b41ee8125024e0adca0480db0af601cc2fb85d6a4b3338c33c8d390f7633a416e81710826208c1ef94530cde161440082a703e20c1c1579593134a11244af92358f6e2a728c2ce0516962d445ab8ab5149a2c7c5a18ae915fa430c1db91b70c5e2a6c11c84050f2a18dc1c58dcd08a642328bbd1a71f5e561a6f5c05d055a225c63b8929125e04c470287bb1bd644f46e3cf112ae245dc6e38b44a2ef143c5f7513d96922ca457c910b8a62338486fc79507022312861d1a116ad31de46b8c769e23338caf44deb96962cb4287941c9abb2c845a28aff1e222b52156c05d1bd60ab48488d5ca16b2eac46b8fd89abb35349748d5ca123464c5c84fd98126025443d849112493556a5680131aa93f069db85aa855b37ac098805d1fb21b5c15687e519e619e4a4a94a71e67235c8b08fc099e7188436b85771ad2190c67988c90ce205d489e4cf3a2c2430c03781751c0d0ab602e8deb1fb21b5c0988e050f760ab45a98b4d16222cbca1488571e650ab602e8deb1fb21f9c36b8131292a19e415686710ce623244688625224e45842d58899203a35a439086490246505a156c05d026237ac7ec86d70f76525433c909111ae0ab4492889910fa21ec6b487210c9205d40eb94ac855b04d47028cf3089206b49f690df216a2ab45a48b1b15f210645f5834504e20ab285ac8cb19d242d469c50df9c3a2bf4856c34507e533ce5858b0f19e62c12848c6d722c2247c69e889910fa06b46b48721001e4b040ac4fd9826237ac702805d0f76370c5288a8515722d4c5a68b2116222d145ab8dc70fca23145f594a715d60d2c46b939b1e6245847e1818b1a6621f47e9c48d12413f0646b891f1a7a3e3e43e848f1a653cce48f88d71b213b9e58d8d6316153aae46b8d3c9bd704c4702805d0f7624a44978deb0d62370ca7e8a51150a2d4c5a68b2116222d145ab9165219e371c46286390fca0d2c1a6853715d6251c798895a9bd704c402e8929125e38143dd8dc314a22a1455c8b53169a2c845888b4516ae34c44628beb06960d1457f88d71a7a11246e3854d0fca2bac1e0939b1e6243fc7e18b890d7e06fc4f392169b8f2d4c5f58b4d1a622ae45428a51165e574c66b8531108a143c41386bf0f2a0c2ca7b8b8a9b875254a8693c32342208c6b19297163136465b38afe9af71b5c3508d0d83be1c82625c0111a192ed68a488cb1c192dc62448f190119245e46b8d7a914b003c00981e88ae315c436f8622901f01bc03889168ae321bc48f8925118e4a1c8758fd285f30be45c88d4c8ad7339c5a9442d8e92169c86f42f980da21bc463929505d2353a14cc00f14710a164638deb1a7907a600d8a3e8263017443781311042228c4538e8f107620e40f488b308760a143f283d51816135c0be847f06f20874145891f22c21ac4149c00f00260be2145c8cb06e50a16142886f116615c41458293243a08b4100842d103e1694008829588fe5212149c43b11660a4c511892122c24f14224847f001e3f6494481071ffa4732149c8c9119651440bb9177123619c2145c43b0cf2060426f84db1a820ec422488e128b90a1623b90f083d301742b8829910de04c4451883910763a3c45288a710420a143f286450ad60a4cae988e3082607a400c8355043a1d2c2a38eab0516248448f86e1011254a2145c21d06aa23241bb91f3299605dc145880d16e107a65da880f1242247c93e86b10dc218ec06f829503d20624335814d103e1d2451c429587b20a540974bb581b22ed43128a38901f2324465880f176b0364a6585a71471286e59795712bbd199e46580db282d0a4e41d8e8f114621bc77382931242247c8b086e10cba207c15f927c8527061c4658292852b0a541bc456b8fca21bc1a98431029e43c49099149058615ac464891b05264c0a2b5c48b123e4584358948d2a750be68348106850b1eec02e8571053221bc09888a3107220ec74788a5114e20843f382850ad6286c00c85230cce529c471841305f20134323857b1dca152c8938b7a85f30d5406d82f906ed199e46b892122c2500a17cc74b06aa083c90e842d103e169417c817916e2247c33388d296e3232433886e112360c8c00842f985f2248448f94030d6219aca53818903722dc437c93ea85f3235ca5382f916e354349e18d63179a2c7250dc22d143601343238b710c4a1d242d394cb103e19d493e817912420de446b83dc96e3148c51c857b0c4e2dec2a54a1b81b6286c31287490b4e207c33a927d02f2526c490456b8ae221bc33c92350ad610b440f865d123e235c17c4a1b81b628e43138357029a54622b5c57110de19e40c2818706f20be446b83cd1af6248448f916102ca4d9c24786b116e10be647094a6850b20e441d8e8f06a610c40a7921318a610b48f9837701b60f72098c29900ba21bc0988285126222cc885856b0fca0cfc45e82f900de188ca108b7a85f321bc49888b305f2245c21c92c503ca302a48bd54f189601ca459c4810dc224922b5c05d0ae20a6414280c702621f9ca5f93050ad622cc02682f900da4d0c437822d122e205c93e82c51b8e02344659500922f24c446388cf06e224848b093e30c0a286a459c06d07ae036c0ed927a8ad70a1406381310fce52fc982805d05f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ea6247835117522ed6469877f0c4a189c1118a38975323343b68f150ce107a63dd805d024a1dc4451892f1262225c3ef839b143619e49f595e511ca23841708e1d10521cc4ad281e905f622be4ab884517ca339c42d86bf245507a63dd81250fbe017449787312b4a24c450d890f112e22bc4518957108a2f9442e885b03d212ee248818b245507a633c8771091e0d4425d88d30efe1894313822303d112ee33c873f0e821db42a388a528da4f7c301439b8e7a502c40b826f0efd0a1614288a31d1e053c5da4285858221f42448e1b050a206a197c5a502620e6c5bd42f9906e0be215bc319255a197483042ad925221bc41b82f9123d04c674790ea824f10646b183f110423fd2092c05d0262381409282ad1692049c5a542ad80ba04940988e05056e1b5c65d84bb08ee0cbc5d487e505590cbe498892510ae1eec5a8832f108a2ba43f28b2c897701740928931056e1b5c65781311c0a10145d486210fca24c436b8caf055a12ec2bbcd91162112ee2408d7b0dae1eec6748ce31a72083c33c84130aee54d425d8585177e215ca30891e97531b5c4988f110cf24f6c44c861f0c32449c45989250cde11fc7e04405961e2d9c57e42b7824a32ec092805d175211dc3dd81311c0a193415b8cf3055a1ac436f86e129fa10145288a8516a62d145758d330c7649ac9cd887d17d6288c57f80ed14ea0d1c7e1440586a637aa156c9310f7634f446482ad16a610145754cf388ee24c43dd87e51e2253a4ab88ce71d0e345215bc7bb126238145a88ab5149a2d5c5a190c3283a0adc8db862f0a1e1f945f58ae915360cbc35886f924821bda197ccaf124a0cbc57e4ba9824a32ec3dd805d024a24c40988e050c9a2ea46798b11118a0d1457f88d7195e317451191610dc221f47c44cf38f76208c6748ce31a7246e416e8e9e97532ad45408a4d16ae2d0c861941d161e46dc4708509207e43dc417834b2801049e5568a4512621eec5d48b0b08ee049c59487e515ca33cc35886df0dc2371c57c83592535371e9cd8239255533ce657892510ae5202093caad148a24c468a853110ae216c3ca892514461ac40938af897531eec4988ba916521f9467986df0dc22d9c57c8d1f879211f4a9c887d144533ce5728caf15f252041dd823910ae30fc22489249753345442b8b6715f2288e46b8a22880b32bc4928aff065f215c49f42ada8a6215c49241279c7a408c5d441258262381402e87bb055a049419781270dae3aac2028d1f148a2ab453c8b4916362be45a688c51b9a44f43f28cf315ca19e4a38823911c20b3c3ca88290a6e4a3a68fc40500ba0ab409386d71d56049419781311c0a1eec68f87e719e619e4a3882cf19c629445428ab916a62c84575916515fe18b41db893f0a12215c4928a7508922afc87f895a9a3f101409386ed055a049419783df026238143dd864d04ce1f9478889571a3e294459795d322ca449268fcd39104633a45f791b90e99255e55889fd15411d362de82dd02e2255c891440580ba0ab409386d71d56049419781311c0a23fc3dd8b4b16a22ad45408a4d163e2d5c57e91b717d6101459687e519e62ba433c8a9b0c5a14246e6928f1189101629894290a1e33c43ca830b10d253dc4178d1e824f01741568125065e0d4c0988e050f76371c3f28405024e1ac436f86e129fa4a6c8488a4514f22d245728af929021d349cd863b10b646a45f380ed157e3702848c6b129fa42448c2432fa3262e441975185a9fa29445428b5316422d14575916515fe18ec867939b24d62fac0768b8aa1231b8436f864d19c637ac33c8489291a5024a2c956c824f10146e387e50a9a1eec02e8125055a04c47028eab2122049c02e8eab0f760f7c8c28a51150a2ae45a98b21168a2bac8b28aff07824e6c935893f17d6215c492844921fe3e328c2ceab0f762fbc67192bf004a16f433c93e924b2469c464862522c234f4a04956c880b371c3f2854d0f760ab40988e0516962d4455a8a4d16862fac79591850d621014ae3832ea30b371c3f2854d0f76017409282ad02623aac84891849b8f1eec02e82ad026238146e3955b0d623aac89e4dc78f7604c402e8125056e0ab47028dc72123424496652ab8f2a2f9c31d9281868e0d24940529b890e235c98692aaa50f235c600528181da2aea93ec6370f2949ee008801313fd3aae2438eaaa24b143c41394f70cd10ade5a58b5116862cb4aaa85310a1e3794377862c824b0ab41ef81311c0a01743dd864d125224bc09286b1122a0d4ca7e82b70a9a1f94202912514a22a145a98b4d16422d148b28aeb219e18ec1e0939b17d649ac5c495431f1949ae4138a60a24b37ac5228a7916922b9458d8b3f0e9a4f0c9cd8dcd0dee23944708beb0b6e0b848944deb99c62fbc69c882319d200942de841302e20b742048d01054e27743fe9125100110167028b4b16a22d5c58f8b4315d2430c8db84050c5d0ade3dd8e052aaa371caad412580ba24a444b892f055a04c470287bb18ee37ac2a687e5230a0494093ca45155a29e45a48ae5169a2c6c59f93c329022be41e0939b047223944708fbb1b1e37344149128824b017449787e5112e31dc49487bb024a29445428ab916a62c845a2916515fe2bac1db939b04721e548ce8537118a09c41a38abf1576256c35f90ce824b0d4c3f2805d112e31dc45180c7115e) (ReplayFast.packedGroup 6 0x24ca1a4d7b91ae123449349a3895212ac17e818d134535564968f3c9a3f16f4ad34cf38152112c8e64cb5844a5482610c3cd01f12fee4998cae97cb24cc8e84be1910a3ada5dad47124ea19ba5cdc2e717092e661158f82972f169453549f7ab0a2382486c481115f4a2408380130022003c8e689ff11330d1453a488f91ae3e3c4914775868a4a122b8cb8f05d2111a25dc3d5043a0de21fac3d528ad0a4e2cf8b98850b11fc2408d3284130ce426a41e990fa11fc4924125824a1f7c02e81e90ae20fd435886df0dc20a1410488990eea2124635888f029e12ec24491f7172d0a163ef8835050a5764149489980ba1f7c3f088c7119e1d04706929b115d082602e85711146245410487748ae3211c2b843f5824a07a402e8eab0fbe1f843dd83f5113224344fb8775109231ac447814f124a247ca0488cb23ee426a4fbc90d00ba3aac3ef87e1118e1cfc3a08e0d0e1222ba486c05d1d561f7c3f088a30eea1cfc3a082090e121224457c00f2a0522663dd805d024a1f843ef81e91d560fd443d889922c2449c46388cb0eea1dcc635814f28da19c244cc05d114624bc3ba88cd0e7e1d048bb808e87eb1cf4437883523d650f440b83f505861c240078107239a26e40178a1313ee01442988239077618f4673819d215e1e5c461873521763a142f68dc08e13122c045864b8c4e50e22b8c9291f890fd639e90ea83d304943ef805d03d21ac436f86e10dae0fd442389291a9a353c5c886a305de188c38488bc87eb01740f486d7024a1f7c37086df0d620fd466b85712aaa50bc3258d1f1132203cac5833711ca2384209882109b6135ca4e83d70c4601bc0f2489988fe203e08390db239915c639e886f106a203c2b8881729b6390c836949d05891c2643e84bb801e041c008801320d10fd602e81e90dae04943ef86b10fc21eec4518931112e245448683f50976192e50d8ce70ad753a4af244bb96a62d5c5758b2f0e6214c43ca90af0c7e08bc57f80df29410fd636b86e10dbe1cf440b881529b6169c32e8a39001e0ad4384954e83d304943ef877100ba07a44238be112520ab465a8d4d1a9e42d45c886a30d4a0bbc17986230efe22f446388cd0e7e21f469e8d550b5643320f4c1250fbe1f843b8805d0f7607a469e88c711ae0fd4492888f1132226c437877f16ba249443d886f10fa215c46b88c90ad6068ca38864b09760bcc823464b8c9650aa0d1c6710e42068c0ba94ac8ad723242b588af082610ec1b488e509ba19e45fd8670915f136c26b83d71cae19c433b818127bd15ae4ab942b0ad622bc8618d1529d12d765a98405962210145ab43f580ba07a469e88d7024a1f7c3f087bb125e24c41fa94a71436255c2b588af2a1a4afc22593b8915f18b49f595e511c2239401285bf05c238743988d152b4a339c42e92291fb915ae464856b0cf2543495f8671068a4fa409a8b9b176915ae5d3856a87eb04943b8805d03d234f446388a30efe225c498892f11ae232c46487df0fc2205c40a826f05ce07fc2d3954f011a53fc06c8671019619e4a5380df14363384af241e9824a1dc402e81e905c60fd45a98b1116ae3ccc202c7311b210fd602e81250ee207a417187df07ea1014657848108fe22bc312862725c6285452989ef21b6282a457c4bb1d7e19bc30f86191f8112eea3886a10d3a212c19e8c211aa91016376877105c611243ef87e111fe1eec32684bb2856255c32588af123e449c46388cb0ce204d40d6849105f62ed420283b116ba3d840bc8446976b2c745868afb083242b2202c4050e623454ad28ce719c2216c5d4c19d1bd115aea1588e52bca15ac70e87310a6230743ca928d15b5192e33c947111ca5794425822b1c3a1dfc68a88c70c952e6e5f38404915f226443e8721034e124225dc8d7091e123425d43f580ba07a422481250fbe1f843b887bb05c60fd424e8caf090211fc25d88c9119622bc338866f27da4edc258822b044615acab6814d001e243e2cb80728ad723942b58413275d22be46588c9093a19e47d788e5082615ac1d88f0f05164e249f685c70ced15ae47088e505c2255c60a856b0c5a2c3457d90f90b7e0d141c38b9d12b625ccab7456b982a238447282e1080a20a439895a50c5a43e44628d0122460d2c1a2834d269e2bca202c40515d22bf44618b9a8977458448f800f020e004400994c487eb1dc417187bb0fbe255c22487e1143612eca868ba90ee20b8c86186790fbe235c48f888f07e912ee47088e50c5a4facaf2841305c2387401285bf1a2a1cc442b885d10b6569448f88cb11ae2d748648ce71c8e1afc5c542e390de20d41cd41e9889204943ef87e10ee201743dd88a3125e24c444b8a1b073607a45288a8515722d4c5908b1116ae2bac5a294a70e620f049cd848f091a34cc2ec856b0a6243fc35f905716d22e2419482a91a8e455c20a82e283d3017409287710fc2228c4978931112e1f7c1cd844903d20bec24684bb1752543225dc7bb14364facaf288e511c20b8470e88290e62569445741e983d211243dd805d024a1dc43f088a3125e24c444b87df0736286c48789570976543486183f517534afc9f48345070a1a3c95243f5aa1a11243b887bb06a22ea420988e3176a1c9c4668671026a0fd43f78b7c89771eec3b895e511ca23845f2841305c2387441487311a2a569442e885b0976)) (q (ReplayFast.packedGroup 6 0x18043d755b38b3619d2a2ed45d082156ae18a83110f61569e18b831b0f61568e15d883b102d55de6749576ab2f1eac45d548fa94248a4111948eab2716944408bc4ab1b17ec2fb8d60ab171894313957eab0b55cc0448bbd0f61560e07d81eb036d55fe01e803f0f692dbe2a18b6e9a07340c5a155779f262cb29dbc095012618949db866ea52314fc9485575969e4f1c31c55738f6a326c3d755718bf617dc3d7556f8f6217fc3da52298ce6381c2e292289e2b3c54595556980e21a74981480985d62022ab2c77b0ef2088c115851b2921557e39887fcaab71b64981554b8e7e1d040464e0f8e7e1d04047465b9c1e196c28b808e98df0d8463755438c321b5445f833d097e51c43905541854e0c8aa9fc8cb118e0b04724549f9e1a50c422b949eaa7b0d0417282ef081154eea9c95690ce147a646491e90ce154e68d382bd0566560c04655358e7a0aec85e881ca88b51143bc85c900e554ce73d84aaa88b1df417a8778998751140aa864b1986022aa22c09101265112a97c0dd06ed532e19b8479299554a65268a81156a2e2aa8cca4514f22ab45c55517866a544e12782a28ad715ac5a9550996122c6457b8a6515c51efe5a98b4d0e521efa8dad1b5081d541e46088b7062a0d02a81c6a518bd540647288e329ff430c41193c28f7f1efc5e754f5866a0a8aa79c9eb0c1953c602f89d30a25402633b90090ce153ae2bf84f31a0d3bee1ac84831df5538e2e98524a9c323c4968859f246d535601d803d0755532e26e84d702fe0792a62cec92b4152fe5078866a95f53a431754ad8b4a508433a53a78cee053c3574b7f86a61d2c16194ad274e21c40088155081e2dfc8fb54ad90e60b049d354a1909239322efc73d06a6088c2ef549b80da08ac5e45491a3ee01cc0a79372a91b18742be548786a647dc8fc83730456036c0395213907e484aa42c73d107a5634a41c77f018e1deaa40d1611a6537e604380131f1247348f68df8a3e347c443443ff903e50841ff545da13a0b1aa2cc6e12293122c49141c383861be2384cdfb0e123e3c5b8cb7106c2055c8a4470982aa330c3844dfb8912502424580131bf51c2604886e1288a1c22a2bc489091602a2a22c5a72acd2dc644382c116e21d242d3881ea87b286429d49118b4a21c44888bc5011d50e648389030892215c78c49118e922442a1ac5a70586022aa14c0ed29e5509e747940ea4471a3c9119118a83308a48f594068ee31dc43bf5407854a0a8418882649ffb24a48c98b911ffa353280cc73d203150060e381c501a94fa61a28af6a7bf17743b553dd959e35dc57c53d9918a33ec86453b99ac64ee447042b7856e01a29e2c26f102d4f0645f8e199c3222e2509c00f0026004450953b18e7a20d4a0553af8672089c65f539b8c86075c38f4ead8c861884756439b906a24bc4378925116e20541cd8621289d40864c38fe09ad318843218d688ed70084810402b8f8200aa1c1c7c307051da63b58768a6ff1f3c6e85371836a4dc294ec43b25394c1e1ae93069ac323646b0520b8862482a666c935232638b49754a5f9272297c6668c02a6eb0e1c07680eb276111063e084409fd33cfc7f44f8d8f6e3e326abcf3f1aad408679f9020805746e4015529989424a625eecbdd00e512f647f84bca383027c8e04ec7a3723b1a3b4c73b0ed13b661e48ed89033027c40c4eed88e63bb29b9c3531bb119061af8640840b1d1c102537181224dca987c353261d4a9e11c92a6a53b01b494e509b8f7a0e72849c35321351c3e3879092865f1b7c19750b5925242d232dd4210cb54d8e3e095b8a3b31a948ec5355811e4dc25d6c07117594d463129532a69f00649bf53238e624e6a948c019252143b633d90eca5631f649584b71910e2dc25f2c6dd17c93de619c8f78a63f2364aa5530d829e53fa25bc84f096d100e2018ceea60f235c9aa530191ae4dd28a8c8d522a135863a38d60a5d3235c98f52518e7649428f7c8d723dd49be46a926ea4170d449054eff8e963bfa778c3df1de107a649881e89acf16c46b352e38792509a5b1c8d916c54b161aa9322a4ef025493b51218b6244828e7c8d5239d469627791a480c30bdc0304cbf87b632fa961c09d013e12ba7d9c83d1f654b0635f92ad837e1be2955c4eb0c721aec2c94ff591ae3fd2484c45910ca242294dc78911894a3e42e8241183d46168c2877aa51b3814462517f8a4e45fa942c8ef1d2a42a293dd51315f549664608eb30c4549064c0813ea45747ac11482a505420ccc13252298b921de28fac2292a4147ae11191f4a3a317443bc51ad84462f1a8c2d44f227b539c137881ca24b364449348e7868a0ed44734e2186a2189c31291ad1ec2388206ec0bd02ee0372875c7c119d143365768f4f15b143261a18d78a17717542e688c0a15b10ec0c2828aa1231a8c5c890a905ea23da834cfa716853ff697488f89feb247c442888e9bf7003c4ff476d863a0992373c7410dcd1da63b687691bf51bce1aa86f29f8b53b45394fc38a1e2cc27e0c06f00e2167c34e8bb52a693e3e007927a9f07083c066942c9ec307f401e4ed986a24d3476c4f3d87723ff2799caf9068a2c2a78acb2d10b22cc2788d3d3169d3ade5888aeb1642299457f4eab8c3e1a7475f4e9fa7b6187c9824e8787720e2272bcb9d15a5390e114946a9b8f2c7c1db8afc9b23) (q (ReplayFast.packedGroup 6 0x149c29c85370c76037c9a8802b0f7a1f143c2842d2366349c5a6442d91ae2b8c462834326d100ae06f825529fa305424688d714de10b486791b301be1fa499983511a4e2bac1d78b4d078208bc795919d1ed600aa216c255091a235c5b887e905f623fc5a293eb1ac619e4410842d011a0d749b483af045e45343938791118a21a41a594f3928e28227e9cb092a1a361c54c8a690c7214e4317863b25823f4a940c2fb25022c6454e8a6d16062bc45908b1d068a1a3c5e9863921ee38e429c85312c8a18ea940c2fb282a15ac31c80370a7214dc60a94fd250150565848a6915322c34588950d0c7214e4298911925821bdc4a7961f29e54a063ba82f995fe4afc60e42b784260be415b4a6f81563f5c04686310a0229ba3b8c83d0ee23eca7e9cfd71bf93d6601b8b4115ee14e429b8774856f221c49482b694f7084c3a188d5110e1b8436f86b10c72149c53d8a4f282a0c5c40f85a711a60d5c53b4baf876e30fa109cbaf042611fc17d86b1197621f44988337024a288c45c88bf104218147ac8b4321861bda7acc49d182a18ec826863929fa3f4c7ac8b4115ee4a045f34fd396a62d1457f85390dee1bf46bb80ed0d222aba7acc8e30dfa104c7ac4f038c764b3437c4bafabf6084e5d782130d623ff431c856b0c7653f47818b43163e2c3c8d98b569e0714dc29c8c15006e0bec39888c5016a197c781868f22321be4472961f1fa638e431792cd831e040c5574fd38d1e433c9608963083e3402781c0b50686037c17d8b110aee0d2c46b848d15760ea407383cd15a9197e58c8b09168a4fac9dc834b1b9a1a5c78142bd91ae3f4a109c65f259a15345d781250d62193415e848906a6381417d8c150c7218ec82694fd042631bc29c949116862c7c5a590c3219e1ef48db90bf2b6d5246a7e955516362cfc9e18dcd22322394960961f083e5462637d4e92c19084e06f8e0505f62d5c5908b53168a2d3486785390f7a34c41098aff11ae4da41d483af15d60ec41e6822f233a355c56a42138f7a14e407580ed16d22aec5c4882704250af663786e10dbe552ca50949b057a5242aaac7bd1bd54f7e29b8b86a59b1ac45d78ffd259a4f7aa67cb410f862c9a9efca1b19ce15aa966c3df1ffa2ebc3588c152aaa58f431c8cd729fa1a3c88c8e3911ca238437b862f2c3e153c41593df257548deb048b2b214f1f245a4465f8912197c9664baf975e1f4c46a873b0dbe1b84ab98cd18a4e429a5d7c8d50d623ff45d7963119a2574463788d510fa48dc12d8be92c5948de31c85271dee1c9c6e1857698df21f4244815718de30ec18791f70c3a22ec03085c9246d2ebe7fe86b1175e370c31d961d01be533c2bb4baf91aa122403486b12ba62cfc5948b4d0d1e2ebc31655d38dbe122446a80690dc2574c43e96472c32507cb1f9572ac8f1b7c24488d500d2383437095d310fa228c063961986a65054358863b0c72037c293961902ae032c61d80cd082618c4287932eac335054b0c808d0f7213fc18b866b082159166bb80ed01d62da44b889cf01aa18c4b0f85128427084c3b054cf91aa0d44a675541864a5502af9c7dd2be5590e29387b2ac8314240334baf8a9e18e232fcb910cbe2ebab1fc4f30a4158f65a08ce7164d58ee46a8743014d57f6048809511aa399c3a19584a9bb4abcafe8b4ca2b322ac18788169b0b0d4ca9c9159066a53746c291f6ac7331dc32580feac6f185c45d52b784a64adab11d6230ced58d646a8ed0ac67012c14f56318fb20492b17c22b0f0158b643a87d90f65095646b848d04aa0d6c1d7562b87a6012ca8b55e1abc22c72b14cb4d18b62d4ab13c0930b4a3faa9b4c48d26d15896025825cac4717dc27a90089d870f6c761415980de166c0458158a3cf088c8f35159aa724562b10c8c712450af68fb82bcac3f16f42db86f6ac3b2d5c3958b4cac3701342be56198e8a1d1c046561788fe221c4924c59965e31645a654bd99de19bc338859f02923a3ca5e53c5a78a1dea812d025167d5856b0487c30f8a1cf441a909915bd584e58e8b531ac62c326fccdf911ae4732b08c3cd075125965a489651651583e19d8225054935b63028d6cac1b2d446718b48ac172d4c5978b571a2a58263de87c316512ede2008bb711f90af61af8011057a5024204560787b24aa2b02c4810145580e43f87432c06169c2a28a4f01120c5c00588a3102d580e3a195d71dae0c6400555ef91aa249caf7848d04a64acc2fb87b2abdf235424891252bdd58064738afeabff34e458755fd9ac62c6aafdc9312bb957be46a888b04a21ec4af787b296df235436f86e1014520263a28b6f00250bde04781570cee17bc2fb87b304ba0cec45d82f71011573646a87452b99372e0ea8dcaabf31f243e58adeabef09449bd55f58a7e15e2af9c2510f6557c61a99449085e0b9c207512591124492af7c7450a89533e24694ceabdb02941d74a0b8e4e1cc480b8a0aabd31b7c3708012abc7003c009803899e733cc9444e87868a03a411c8e86abc32b4458688e715f5577e36f8c4eabbb11fc1cc51d591064752995d32b14e5576631285a71fd5575e441881eabab0554245809106a65172ae9c019002215144458a7aaba3222c046853f1da1573e244926eab9b22242a187aeab97096c3d955c989325172ae3c09101160d84a2e55b99642115c57f55b58bfa) (ReplayFast.packedGroup 6 0xac59f8ce30f9619e457191a724ae515253ec7bb11aa00ac43a892708922bfc5a691e31d961f2492b8ad5165e508402585410c2e3c242be42179ffa23540158875124e122c224842d209a305410b8ab51686430c5ab8b1f15fa371ca0e862f21fe37ec53e8b4a9bf73cac85f8509129a256c4ba8abf070e2e7407580d4842f30541ef821716322c8454e868f1eb1085e46a802b10ea249c245842d042e29f63e992d3256657344e1c73b11aa580a10bcc1511aa00ac43a8927091611241ef842d0c9a1d3410b868f2232373494b88e50c5e4b044708af91bf62ab420f8829076e176402f894d12b654644f1897522421fac17e88c30e6e1ce485c908085fb09c440180d505fa40ba3f5c3b70fd60c0c1a48a7d0959085e60a84491572587457f8b4d1a660edc36f8d310bb243fc958862d0ec63b8416f8f6f129a2da44e182171cea1094254421792be26541a39429042d4ac66998aff089221d446a85010a1e2cbcb1892b12572150430b8ecb0e8e15f4b128ad48e9b0f7c5548b4515ee2cfc6e6882319c634e4674872b1a623b843a682712c81580e6d38bc70446562aafecd310e6223141a5834d07823cc487f805f13d643749918fb0a1bb1afc86e95c0abf7138c31855e985ce0b1aaecc22907b20dc2ae9cb4121b62c22ae8c799070a14dc55f55038a72540a940d28116811fae3f588c4aa970d44aa555c18d7e18ec0c786fcab6f094c9bd554b81ea58429b2c25326c954ee4b18b8701d62862a81c6bb0c713b8e7718b08a923209c8ab8760a8533e34523832709515056157880094cf143c6a98a670c61495e3a3824d2add2dce5b98b3ea3c30d147d0c4191f41355639d925698030eec5734b718122576404644939bbe124a3bacb0915ee112c58c442d885a3554015864d16e204943ba887d03d235ec2b58c01024e1a3c8f093a72232489e41a873d244d4fa60259418a74f307458f9369a1b62bc28f0c1e910fa35ec2b582fb146229a454c8aef1606505435d86bf1b82446428091e120322c3a8f0d1190d1e1cc493791e117cd049e5848af716320d1422588c517ce1c9c0938b4298030bec55c8a51150a2d145888aff16420d141db844b11ce384c1c386df21fe08fc0758abb0c721aec4b1895d1802261c68093519fc20fba96ed60715a94a065f393e9161147c69118b091686436c57b4775885a00ac5b88d5505f623fc326887d03d235ec2bb87e9250215ac3ba8dfd9bfa1ef45858b3f15f22c6c20c83b7089647126fed2ab0d1e516c6fe8b0315e244a61a290f69bfb446428485110a1e1a3c317904d0d7e1aec60a8c1d217e2a645779129129e37041db80d113c627c655f8dfd13e11dd655c8a51150a2d145888b4d15fe2c8435d86bf0f7a47c43ba52ab96122cfc44c8af69b0b4fb43384b71885a355404a802b16e2122443e8125124e231c4648d8525564b343bc8e030ba24e9a966cc6b1092053c8f452ab812a54ec337814f1c0651126c2c02b10fa35ec0f48b7105f638146c28c6f0f861ef458d8b4d155a2cfc5228a7927862be4937c213118a1aec35f8349068e2da44a188e51b9a141c20f91289b0b2dc4702802b03d20bec63795a517d6361455a8b43283a430c5ab8b4b163e143c28892c1217e253ca9489eb038a57026c2c02b03d2361458c8b211bd74a5c58d4d8596e238146378beb091200ac43e8927119607a417d864d1b0a52446e68deb0d1e4a5c35f88e511c2107c41495189bd72aa46f58b3e9b0b2facad28c15091200ac43e892711920244b1c8d7b0c962dc417d8ab9168a2bfc5a686df1a62253c5b4896313d63f4c8d986791ede19bc9358d8515d546ce5a68d3115723054316862f0a1e0334997860d0dfe06e40e281c71a022b549358aeb07b239ba7e9cc1521f2340417082dd0ec13d6647288e121f220a495d4c6f98de2d4a113cbc9044e01ca7a1c63d1e070e043ca46df8d7e4432216cd550122025401588d524de573c445847f091a0c7436f842d0aee49bc18e8091012a1d0cafe89412c0515de6e1961d0aed35560158d55092537f635f87290c6e03ac3ca8dfd16d93b8e5b38af6892721f409284929bfb14249554ba9a09a30545a08aa916122cfc7ac87290c7218f45f58ba898430d441d38c21075d124e4948dfd224e0c4c45c950309251dd603187749bfb21f449489249aab00ac6ef43ef882a12a416883ee980325744ba868d16df03543174a6fa1f210545c446df802e1d143dc862509ea3faa216c73b25b900ae37086df00560044af4800f222a1ac42168ffd1a6655b40838011001e00fc01c812514dd29ee1a3961f1e7129be673862d142614047a9857c8f0b3004abe442d80561b7c37080112bd2003c01f8087149e3ff4699962d10ea284c5b792b30f761cec7c7850f1dc5084e6c3862f1c7244644728fd70dee03542db841f1e8500de62180a8806700cc6fe402b8d6200ac10980370c75084e1098b7114f600ac6aa86b10f0a127417d842d14db1a3c71c862f0c7218ec82686f70df21774966442d95722d4c5288b11085a2bfa3c2c21316e229ec17d86b1168229045548af7161210b61a282b7918a1cd431c94290c7500de06f8c5c80570bec3588a7b056e00ac58e8b2116321a3c53686391c7214e4781862e80571ac417d821316e229ec15b86df0dc24a041bd88d7091a15ac7e98639006e)))) (q (q (ReplayFast.packedGroup 6 0x84c43d8927089217640498b5716a61cc45a28125118a0d341a585770cf21a343488007042e196c2808631019a0b24466876f0cde517c2fb85ef289e191c99a42c986a251cca4d94210592088c8f583910419196e32d88cd1c1e19c4337814d0b2e31acb1780728cb751cc3be82232841085e1a883cb2552390c4668d84800f1cc4462834b069a2c845428a5115722d343de95fd000e53743b18827268d001e2848217000e27ac86e4577950a294455c862f0c5a4b040668217169a390c57587c507824c8c87f8dc11f6225cc20a91a301a9085e28480071286278c5b49121055621745dc4213805610b47fe80d10416235c699848f1246249c44e889110ae2d4c5ab812506a2552c32382130a02380c31686790cde530471083af079608bc57587c5183d084e10987810ef2088c114873f147e097c983421396ae2d4c3988b4d2c161ef4624857884173ff40f680d10416085c216887511ae00ac493848f2566084c6e144058e8e29ca10bc7d31b85082e7fe81ed01a2235c216802b10ea249c2478d330416084e6aa82592842362a105c8d71642082c216802b10ea249c2478d332b9a085c2ec844916ae2c445a28a8514a22ae4b0e8b4d118a084c1a6834b0cf21a34348840523c62bac7988f6f1a02256c69d89730a123b84318882101aa40c4192832711762da430295c0880b235c493848f26ca495caf79422842f0f0c1e08ad515d64cec92b8e6a84272c845888b45150a294455c88c506963cac31690ff0a1e142450d8d3b26ca34047988aea84172c845ab8b11168a2a145288ab90f761f643e987db143658745a68aeb1aa62314795850f1e620d34a7b863112b6019c4b98d2d008603520f6c0d111ae0dec7fe842d005631dc243835910ae248c44b887510f637e4aea815503da006420884130862152c0ff82030416552c5e4925d0c8e38141e592bd009a341cb058b7d265e18b4287896481a33ff43268217024a03442b584050426430c9d38b0e842715dc2b584050e62084c17ecaf116ce2c0a17bc2290f01084e10992bf05af30745774213aba6084c34793a714d107b60aa848b0815034610b8ffd024a00ac06881ed15fe2bdc91188cd23961d048bb41ed9ffa085c09283df03da2c645908b1f0d1e2a7451a8f5883db034447f864d209a07b416b868f22321b7c3178501019a3fcc1098b512a060bdc3e28ae904521e04424944885ef0edc31780cd182a0bdc229824121fe0e2c1c280e901d6230c1a380d50f2a4f7c4b742f7876e1d3c5b48dc1129e273c507886900c6398455f8947250603ac1c183890a2608e42d78ae904525122109c3b70d1e3fcc31786df223230544728dcd11c2107c414821312b6017c5c486bb12e6278c5b4912108a61fac17e872724450b5e01582d705ee19e48d393b728aa383c1118bc70efa5284280905928910bde1a9802b0c5e18b447288e1019a1404209882106ee1de4111822b119a561c70742d7885a00ac88a95d502aa00643a08223291e2f1a0f6c3b7209a1d3c0158ab9168a2d5c5a982d703da1f143e18aeb165e0bdc224874d0cf2469ca2a8e0f06be196c120838b01d24b7232dc3b7209a2ae45a287c515d61cc432d96071ab91d3639883b7182a18bc316865b048221743cc838b070a14dc31b80eb14f5196e1db90ff0dbe540c5b489710e990bde43d864b124e383c32d41ed8e620edc5a286df2a062ae48268c1507be00ac326928f16d226844d982f70892227c31786310cf23dbc89091a728aa351c0f6880117960b4c254489f876e43fca8186df251e2da44b887310e9b30544628271068e2aec9da42f790f6192c4938e0f11924b343bc85010c5a19e47b782cf28750b5e216802b1a6657540aa848b06be1d04208840b245207fc0c38bc881a30b5c0688aff15ee2bf494b8af885af2c645908deb163d03466378e050c9a0edc60a904d05ae03443e187bd16962cfc55693c311ca49bc6e688e1083e0bda068c3b7182a2fac3a6868f0dbe4464317889f156a2d2c79590bf0a1e1dac06889f1a1fe37ea068c3b72232142434790bf1e562ad431786df08a63f74a948dc1136603444f8489f8d1e2f9c947929711ca09c46e68347155a107c7de474d8e9a2d0a16bc3b7209a30546378e0507be00ac55c8b4516ae2d34a8186df0f7a34c49478b6912c63f4c44f887b14fa112487f84a91f1a0b5c413876094fb024c4f28b4d0f7a2d5c55c89272c7223248d986791ede19c433782cf1387053c487489f86a62d343de8e05085a00ac69995d502aa122c00a8019081610448048431298a080c4649583124e248c42b889f127e582cb198aea8cb74b3432d42f79052256c120845310ba574210bcffd085a00ac46a8217224a21d449390c705ee15dc3e9873b244648a433c93ea85ef2c445908aff076e0d142bb8c971aa9085e46a802b10ea249c2458ffd085a085c3dd92b32b9a0bdc96989c285ef10b443a88d50056249c24587bb2566112453e82f716862bf45a58ecb0f961f245698ae9165a012c63342f785ee37ac58c4c678a82185c633857c85ef10b443a88d50056249c24587bb2566573473a8af90f962b6492b91e5011e0bdcac34e75885a2354015892709161eec95985d908920edc7658e47182a1edc73a868f252e1b7c472862f11c2107c414894d2a3225d406a80eb0692420273ac7bb11aa) (ReplayFast.packedGroup 6 0xbc46283491b9a25c44b98abf0a6e18f40748381142203543ca862f0f8619e46b48a1292e337344b288e311c2107c34b895a92cb20a4415895a92332afcae88537070218f2488c0070dae27da486c8d7090e248a44ec0070dae35ca44bc013001e004450a488f95ba0f14563488b839612b209fc42d0cb63ff409f888b16ba235c1ff9480911710b432d8ffd027e001c36b81250fd634cc30c916110f622fc45b88c905e251c433789c30ce11fae00386d709160554a2c91e911921a74338413f800e1b5c32688d52bbe247c4918d33111e0a14245813e8927088c3bd413f962223545ab8a8514a22ae45908aff224a0edc1a2844b1a6623140c587370e72239c69a90ff01d604fc5c3896f01aa3ed2216c0070dae196c21688d7091a248a216c4930fd6001c36b865b11160494216887d03d2249470e8313112d10b600386d70cb6124c3f5888b024a22740f4887d124a0c4c45c88bf10421884216889f8e622f9c1a28b050f8614c47818ce0913b2c3443e81e9124a2c741898419112f318c45c4493800e1b5c32d888b0fd6124c5ae8095111e35ea445c8d51116247a249c0070dae124a3f5c65b000e1b5c244887d12491dbe39d93848e13231ca4146e1918a1ccc39a81ed00fe3c8232dc92f000d10b69bb8af087ff235c3708e08865f21f415e42938fbe188a10bd60115a9056600790091fd6003c0ac85aa8417212c45d41318e761f4c3d74127849a4542068d509168100ae9e1945a800f082c003842d0056085c093888505323d0420180d127fa0a4c466813085271694442962716f619dc7d7814d1d1e49fa098c5a5110a024c40f832f026209bc313946d07fd0346003820b024e00ac149842d110a0a64068456b8e4e4f6214cc5a5118e23245cb881f2c4e005416242939b223d0446388c9065d049e003842d0526049c46b829908fa528c69383c92a96388214cc02b085a001c14c8127805610b4003820b042e049c149873d0ad6049432d8709089212049448011239a578c1a294752afa0f54a0c4709800e049c01582f88cb71cf45a0922316a515ae46a8e6710fe5812093c00705261cf410b820b0c9a196c092856b0e12488c0934709968a2c845888aff076e1c22093c86f024d196e003820b05261cf4216887f0fa620d49e24293800e00ac149865b08fa0be232dc02b085a001c149829991ae085c10582ad0806500c24782988527085c10580070fd210b447f864d0cb60a4c486865b042e00ac003864d11fe10b43f4820b05260be64989504852715ac14982f90e9b2bc432fcb1b11322c0a17cc65f0e120edc17c4709982a0be482695030dbe0d142258e130f6e43fc1c38241047e2da40758c3526a23ec2149caf7167e1ef4149465f961228c45348a991622543457792891616062c3168511217e540c32f845316d22e246fe90ce8cb7085c1058007085a00ac46a8e6710fe1d0c051891f08921204201865b0f621c2458c8b2115e22c6c581868f22511c26117865f175e0be232fcb09146229a454c8b112a1a2bbc58583b70c5e27c488c465b8e8621fc3ec87db1146151440b8a4f0aef080c12e43ffa7e64fba149c29316810fbe22587b685272c2458c877517520d141db8241070904fe1a2838701d625240f68987027e0fba105c007085a00ac10b820b06f6235c2438f41198637e2105c00700560a4c1ff88c71192246410585a528f6207a1ffc0070056082c44285a5178a50841978677119e055c488420b8526122c10b802b085a001c1058d33239a003c0098011222a55b42458d3308ee515c88c8501076e112487f862f001e004400989b9005e01440928dfb20321c22149c00707fe231c46488cb0aee22145f08b7b00c20a4c7cd457787fe085c0158007085a21bc6618d33119623244638e4905764c0c62582930d5d0ffe0158007055b21bc4934217800e00ac156420b91aa399c43f87430916247c05185a52b262e5c1ff4007800e00ac1058931195d084e6ee862e8417084c10b81251ffa001c216864d16ba196c1058afd16a215dc587464b997e07f4132420b893a4a0460a91190d1e3fcc826862f11c22394414882b02da2e2402f89e713c6082c398950321ba44845b492bb05562174401420b8d1e2bec586820b0c96300232dce05118a196c57e8345161d196e77188c5252e3cca325c33f07aa2ff48f582648aef0d1488d91f085934a045a1421780563ff4003821308ee192c21681251262248c49288c7119221ec10b82c9259a1de2164c4771262248c465842716f210240a794c51a7d085e70186770cde053c7804213800e00ac0a9420b868a231439b873911ca238481f86df083620a40f6c95b1a02251ca9d80eb2101054e46a887501a324c448f402d91ae123c9b3800f29a9001e00381ed0056082c0928ffd01a20d4460a856b1b864134016809302a619e4861868f2a1a085c5f3873115522c646b1834d15c6197c32d87c50a6e140403187ed09d5054e6e1835111ae10b4015862f0c5a239447093eb10f6033428084131042488c4938e430cb60dcc4668e0f07263ebc0658341029a22ec30986ae805b305446b842d0056054c861868f2a1a2f9c3988aa9222a0d34247865f124e14dc42b802d0f31054e6e1842d00564fac91188cd0e7e1d048048a3902a62292003c0d111ae00ac326842d1ffa082c0f68b111642)) (q (ReplayFast.packedGroup 6 0x12c3ee908716fa04647c48541138616042bf80d729da17d428b94eb18aa03fa08cc7dd07b6012c84380c101e206c40ea808b1d4a14fc06d85810afe172c982820900e503061ed804b0c8628543ee90870182024c5bd8413087a28e498240c180960f6c50a87dd16fa04641d18f890a8203049828a8906f20a043da88cf07e92a263ee8b7d1f1215045448cd501fe005c29186170af9030650a87dd009603045b84b7d84a20ccc1514a3981be03c4045932d0a7e4e2c3128a3896f7046450a87dd07460f6c0259087023a0de44f88f8901e206c4045932d09aa14fc14087b496e315045aec6110af9030608c8a1515121f741ed804b210e190c28a85d100760d5c06280c119560dcc66c841301be19d451c4a89a8ce146c4b34a858afa29f62e988ba94f72d1459d8a698cf62276359889c94734cc45a28dab1675286e72187e32455285608e83db00960cfc3f28ca9197e07f44fb9305043a285401d851500961f9430e8dff0af928561ed804b01e61f9430e8dff043a15f42e9833f11760a8c18f826494173d9c33d8b3a93ef27c415184d5074209924f8c09501220ccc151808909a9270e1ed804b1d4a16042bf81db0b962466982937d00e5152e13280950122152a488c03b116703fc150c21d04960a821d1c3db00960e8c3d4c33f05450e8e1ed88cb06ea087414583f5118e2324025828113863a941d182510f521eb49c589111166021c308857d0ba63c4a1d1c04b07b604a41d188cb06ea087448c809104c9270e1ed88cb06ea0a0414583f5009607840ea84b5099e270c4f88095049e0c7c46d80070dca24924f8c0870c2227c42be85ff1cf127c62e988c093870f6c46583f506ea0a0414584cf0f5239e22a5c54b12e3005c07f491987b6012c0948ea50746190c46d8265000e025437281e892230f6c025803b1ec239bc26582a2921f06c424d48b381e2075473748af864e1134818489f8e761f543bc489d8c5a2e5437b850122fd203e2fa86010e451fce058816d17011fae1a0830f062610223d0c6a721511c2639e90bd0efe08ac111928b0b8e01ca36bcb9b2685196e0c8818f070d124e8cb8b1288071cec3eb83d92552232cab9439b96ce2c4a14ccfc3169d04fe39e9098800f04fc00386d70cb60e6c04a888509260a6448f439b827e196c3d080070dae1324201961710de049417c891f116611dc463839b115d100e09f865b0f421c2420147a1800e1b5c46b886f123d1c2600386d709921c240928a8910de247c8938925118e232c1cd8785176a51c4aa78089092219c418c83132816053445f882116e21884b09820d2c12083c5e68ee68f0b20ec54188b88807001c36b813f0cb613245448709024a1bb447f864d15722a147fa8b5316222c8457f94a710de0d141db891f124a231c201839b0a962d344738d35237a1ca43de8ad501da09045f58ead1bd2335a384c0070dae21bc48f9127118e568cabc46e184561dea264c8d51be5124e2d28885000e1b5c5e294212af219dcaf38d92885b3e24043878487ff221c6bd41a38d2e2e220afc18d02be1fca09fc0070dae196c09f95df024a068c43d95431249068e3f580070dae196c09f8fd911ae458209fc13f0fd6196c21680070346225c58783ff15fa124c24081d909920ec41dd84dd067e2ba2264c897000e2c3c1ff849317ca23545a888b310ae2bf41a286d709922ba411c87c5279a0e24a93954c8993225c00381d9090231e2249cafd068a2ad45408a4d000e1b5c58f8dc70896391c3848c1d1fe2449c34b86e110ea2d420d1c7eb113a10b432d8493027e001c3d08125101e232448c88c7121e120445988570346227c39880070dae23141a2945312222be4410949b0ef251c4264489f9232001c459885703462bec1a286d7024a2314702949b28e219bc3388e03029251120d1c125161a2bbc00386d7113e514c3108b0b0346526ca384919800e1b5c009801102b1203e4878be5101e4a22487cb0326d22c723d0c0070dae2fec1ff80a8892704fc3f5865b085a001c36b889d0926235c1ff891f12464a2400980871f12003c008810710ae112420c89b900a200bc0ac8a0b11a20eac1d888c511c6391c1a6834b12ca251c1e580630f8a55f2384c0070dae3e82249c0070dae04943d088570926248c46388c90e122bbc57d849d000e1b5ca2993a71ac62be433c88210ef21326264866e8e13232400386d7024a514c4878731113e2f9c4888621068a20840d188c116161c241769470921f127400386d7161a54b48f04493893a1e8442b81250892431c4878aef123223348f28d631042124c7864919800e1b5c9908670921f12741db8c15209a1edc4b8890f119a270c398891917cd270e00386d7024a2c34af283450cf248a4946490f800e1b5c804867109c219e455f8be72bc91e8600386d7024a127448f9127124a231c86384910cee19c43d086790d425114a4a489d8cb622723f5c9c30cb610b43f588972bbe243a4e7c4271a7e57a420449c38cb62274487865b000e1b5c4e1842d0fd602a423b892510ae248c46488c7027e2274009800f0022049476989b9020e1cc4326955512223e3c41095650ef23aac28e49c3885a04fc32d889d0fd6270c487c0070dae049430c916110f622dc45f88c905e251c4390866f0ce205d448749c3800e041c6fc8013001e004439889b900a2) (q (ReplayFast.packedGroup 6 0xcfcb1689310fb621d49e040279cc2284c7c48087004e0a8c73380c11421399e8e68007154e36ec88a4e61800e2a9c1518a2b2229395631087e50b01384e46a87270022004c007803f010e293c3da88970fae1cac4ff42a385464d4c7c48087004e473449980130022003c01c833f1c261f943ed8a13020e14c41ea829b1caa346c5084e5587aa0784af5836f0251386619f87e51c9d0a8e70c80110026003c0438039067e1f941514e13867e384a70cce190022004c0078039010e39361ea939294771f6c51d4e21802600440078c429c33284c0838e191d7a2a9a70cc8ff002600440078039010e017419f82a29c27004c008800f0072021c151c3d50545383e23e83a48af718842bd4e09908e35326fec7d50f6516e600991ed001e0044529873d154e3e240438c2b1206112442b83a5106a20548d285a90efe01bc0ad83690815064655393530d6e1bb41ef87e9001e004400989b900a200bc01f80871ab2064442b867d185a30ac8bd8b95061a066c5b489b30b72294c88981070e5214dc4628591016a3c9a0c8d353222a2a9c6ac8c0f061a1adc0078011002626e40178f950df206445b48c3522f63cd43294dfb80da0aec94a4df3926e3ae26f5c6cf120537766e391cd1d06003c00880131372014401792989b8f12846c9c0130022003c75793549b0b1bb40078011002626e4028802f2ada241c74184671c7233d44728f95275935fe2e585d10e4135ee3478b5a9ad30d449544d5da37a2c441a28afe9a6b2444ad588791c3134ae069862e9a4f104c8b14cc39196231c1ea92a8997f10f44238e54992f1744a3686aa98df232cac44c6780c2061c3a4877f0ba213bca23807298ab001c57a8b17167221bc5114a03954a001c55e4003a2c6238431682e102da16fc4a6805f12ea274c5018c5501aa000c0588d7e98ab18b42df850f1062035405880af118a1fc49844c4b800602bc9848653189317942c84c018d7a1acc580800715e92ff653d800714712fee7b8886d17c349e440a4bbd889230ea5cdcb2117362bfa5dacf0716b529ce53980bb26552ebe46686250c4e55fc1268f4c97534afc57f4b9b96b64f446454b9795aa2d1457f8dbb16752e06a328b2296f72bc49048afe96c7103c20481ad2295282e2a29327012a282a5aecfab1de2531a544cb0b2bfe2c42542cf0d15fd29f661f9469071529ee7778b5a94732cd459d88231671287e8ae863114372cbc2878b4c942b2bd422b8b16941721dc9a449f78d0a2c824e1cef1187d2446ad58cc0916702541a042d795e20b5c57f44078862101a0e7c0f5039e036c09447a9849e47ba372c8e111ca16d40b192ba8c97483c039457f845601ca0e1c681038515a67b38b3b0cf62d1225ac8f711ea10d471644039f0618c21d1c1b30be90ce639d8c5516c611ec5de42498a7e145c2be420980e6306c72640c187b6012c06088b304121f745be9087067201cc19f9393197e092404381d50252035c201853f1ec1092630e8b7110ee29f2104c2090491099623d83a4841310f445982090c860f6c19f87e51976317c34f91c90b9a1aaa124c3db0492033413283570fca0cfc65484b506e509963f2826486672cec33d8c9884cb0f6c12480cd0096099410e87a901820f6c12480cd1cde07544598919009600f428a8333011214f45ae4333807a082432180c107b609240668e6f03aa0e8c13282810ad222cc48c804b181a0ccc18f8edf0806187445d84f709ea20842ea866f14f63d9c47045698412190c0608c5d0666025418f831d0bea249a25ac249019a099414083a301820f6c73788b3123212d42678c0d06660c7c73c426581820f6c7378379099632fa124c2090c8603041ed804b0492149c2b7856904ca286c19f8ca9045e15fc62e89311c160cca2bfc6e50c5e55d43de94e884cb0824124856f07b6012c06b81230afe244410e836f007e14f400987a90502192c1324911867e32fa372d4af18ae55d2124c24901ae22cc1ed804b0fca0cfc1518cbf03fa100a124c8b30dca092404a80c107b639bc3f2833f07460ccc6068351096a0dca459c0c107b6036c0ed8e6e8dcb030402583db03aa04a404887e5067e32fc199836f0c9711ec6e5433387b6012c32582a284930f6c025824901ae003c48c83330fca0a8c64d861d150915fe060804b07b604a419989f106de32fa124c7e500960f6c124840387b6012cb07807307b6012c19f861d195215f428a803c84130f6c02582090dca22cc2bf88b30dca030476181d500960f6c3ee840316fa004c683457f8fca48542bf85cb2c1e01ca459c7e501823b0c02583db025e035c10486e503aa092401f853f0026287c90a9407044a187403946e99aca160a372c0c100960f6c09780d70fca0f6c025833f0c2e0a8c65f858103fa14f401e4249843a092400845f58dca001c3744339844a0ce43f28cbe8a971754355420987b6036c0ed8ea481831f940604119941618ba060c11901820f6c0258209012603d4915854b003234aa2a5c0c107b608240ea8ea5023203d402581b1280e0dbc4b64209823203041ed804b0412270c2a58f890a7a244400a80f304ca1ea22a5c0c1138604641ed804b066632fc151821d049e152a104c11901820f6c02580d701b6045445994ed041215fc29e8f8901fe0ccca894209a9da14549828073067227da08cc0c107b6) (ReplayFast.packedGroup 6 0x44043800f078207e4054401b80260044007801b13fe1ca42168d33118a23fc09f957d00a200bc28390eb1fb600b439487c5077608e449f8349068e0e3462b85eb09c653cc434450780260044007801b13fe1ca40038aa7085a34cc462813f2afa2a6c3e289b900a200bc1088506805b37e401645078d0a45748db862d0a121d743f988e8885b004c008800f003627fc09f957d0f8a10b44108837179a225c1078be7068624a4975946d18bd10b63c1842d0a0e16c488a892b18ca1e8447b45b186a2004409f8f8911ae48041e68a11010e0ebc224957d001e004c62180a907823f8c6a74507827e55f400780130022310c05491cd14ca56444f7442d8022006c09f822d0886353a00dc0130022003c00d8a3f085a117e2198db8885b0044009800f003628fc73a813f2afa0044009800f003628fc2168a531c4202a41e088d70f063e240438351075e480422483cd1422071c255892917fd10b60038013001e00444f7801b147e04fcabe8a65068a02a4462892d0e4e1cc46648897107a2fb421f928a803704fcabe80110026003c0038aa7137201440178f89010e1a148ae916311c218b40b682e10b7e2e2421689ef0036117c0fc91cd047230fc1f2939d26121794329442d8022004c0078007154e458c8ae816d0d0a23841708051137218b42df895f140234044c0895b0e9e00bc1ef8df92266139455f8be7106100b60038aa7027e55f40098011001e26e4028802f010e27bc2168a5311ae2f7c22f86890d16141c05483c1083230841a88449005a12a42558d13079a0c9c6808a110376258a283cf8918b9117e009800f00223e2462e801a885b004c007801113de001c553813f2afa26e4028802f07070eec11c8c3f08ba117c1a28bdf1c962d9a11dc23907761f143c888c307120e140cd87330f2e40b41c180e901d62aec5c3904b0ae507e61d883bb1c1e294a0afc7d70e761ed209fc15f26a60044009800f000e2a9c09f8685147e19ec88a892b0cf207e48308c6511f2225c21990a913de21441a28ecf13fd07e60af935304ce004c008800f085904fe0af935304ce004c008800f085a004c00780110a0e27bc1a2815f26a6001c553801d01520edc11d813f1372014401788c50c5a229432986510e4e384c2738c3f0b0a16c408381f90e521cc47a28f8f112e0b3c41e928a8a0f007405483b70476057c9a98007154e099c0098011001e014401783df13a20d241a3862f019a18b428386530ca227fc0b084e50a1e2afc4a48b87130a25d44a8813d01aa011c0dd819502212746009835304760044007862f019a141c4ff90f7147e10cca0b8d771421141e1a9822922ea27441bb423b82be4d4c13380130022003c11d842d885a294a11dc0110026003c0af9353000e2a9c09f801d015226e402883b70c5e18b411d89ef17e60d1461f819d015a231470984e7020e1b145b6423b803a02a41db862f019a0044009800f19e628fc09f823b09560d4c2198ccd282e44540e38a1084770f7c00e80a9076e18bc06680110026003c6798a3f0a0e057c9a98007154e007405483b70c5e05b4679813f0026004400789b900a200bc73486c50475141e209815f26a604fc00e80a9059e0b641a984ad282e28440e39115125638b447c423b8c5a141c2d88657226602bc0cc8985186a251c5b48abf04760e12734c62f02da26e40288a4699e7057c9a98007154e007405480130022003c4dc8051005e45743168dcd0036307447088e51bf20b842df8d0112b626044ee913309ca179455f85910fe2231209fc44902be4d4c003801d04ce004c008800f027e28fc7348cf3085b235c2164e69801e371c612883702b605ec0de413f82be4d4c00e8f89010e04fc9438cf2827f0074054815f26a6001c2248df908a6115409f8dc78022003c1a9945d02b601b42188e68827f0074054815f26a6001c55380110026003c01f89b900a200bc0438a4f020e2f7c4b1813f0826107c2108c3b1a0204d4602c6890cae16d4470413f801e0044009815f26a6001c55389b900a22394471868b0d122084680882f1f1e1f8409f415f803a02a40098011001e3e240438c0502bd159e3638f270c7213a42c842a3aad243c20afc01d120e1ac447f815f092e12647338ed3112e0a8c88a8267085a26bc464957882bf00740548eab1a6624146e3810710ca30dc15180130022003c4dc8051005e159c8e683b71dc627bc1a28419226e12ac1f98edf02bd3b8e0098011001e241448386b110ae3b4c44b82a3222a26bc61589df2af243c4466806f27513b7e5ce80e906920d1c55d863c9da73b4c5f18dc7020d3b4e00e80a9002600440078f89010e30162248457180a294a75cc45123b627ba755c2a31ceb333488a4e6798562a9a6e3c0110026003c01f80870fb6361665087b2854723fc00e80a90d7a533401386ed0026004400789b9005e3e240438c8b120e294c8f6844908b611641d783a52a1623641e985f5020e2844a258fcb038e225c4b190050dfa4be44f2860d24aa497a013cd330d7a02a40098011001e322c6e38a52803b0a8c88a802726a61af40098011001e399c4f78e5913fe0a8c88a802726a6310c699801d1b0a4732733c2a3222a009c9a9801d192a473200ec2a3222a009c9a980130022003c757801c9cc33e5455786f8804f021c15180110026003c01f8027020e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bf45e1479f8a823bda399c74320f119ae3a18efc8b7324ccaee44f389e6006403885d3251516c66d58b468a0f29d458d44fd963a1f1456e446b8c86012c72a442d83fa0972175cb23000e2c5a151d5fb1285068e246848f256e003a0c8c3d900961f8c114960723d6506465e88cb06ae145cabf41598fe219420a1c903061a241a09fc3db184d041e00786db1dd1028e247800e810f23e43548f7680a3206c5c788bd09fa18642d440399b2200de4908601124500be04a8498804f0d4c219840f26e601b403882eb0d5606f2009c353086623dc47c8bed1836214c0bd946d04464dca008c44311ed003e01393530022004c007803f0072041c04388d52c5a21d4509813113fe00bc51f8929220a4baa017c087004e4d4c0088013001e00fc01c810711aa21d409889ff149e001c55388970d0a338a013c8ff0072041c0088013001e00fc7c48087006e028c24e81910346241c0ac8857004e1ac488a86c713be00bc44b8143222629dc24c88c9054500be01b8d33001e021c00880131f1200e408380a30322241c0d188570da200fc3d987bb027e55f41e08e471a2626e4028802f227234043e987d913fe284c3958d2e85ab1a5c054c82911c1028e16a80a90072041c0088013001e10b4482890710ae1ac435e8c2b222a277c23588970a0e050c0514507918e2324abc957b00da205c17a8d3e88d700dc699842d120e00e4083890510ae1b440088013001e00fc04387b30f760b541ef813f2afa26e4017913913821f4c4ff8d3919c633a40b88215084510b605482d5084e004c1a980371a6600e40838011001e1124216885712061ac428388c7119237743cf8409222a3a844ef957b112e0b1ca4d846a8a0f00dc699842d10ae240c358844905aa00e4083886d10ae003c008801326aa0f7c01c8107027e55f401f89b900a2225c28390d70f761f4c3ec89ff142634e46718ce90e5634bc0b882152245141e44b8039020e004c008800f119a1cec6e3846ba8a627fa216c00f0022004c224935501520b54213835307be00dc6998039020e00fc4dc8051010e1ecc3dd842d01464e0439381430e8627fc20482c71a72338c16781711a3e448a216c0110026003c2249355239a02a416a842706a600dc69988c7119237745bc8409222a10b46e3814f139d10b60078353027e0aec2168aa702b645ec03780e92b022842216c2bb2af2053c3358815217a568469f42d58026004400789ef02b21124230842c82b3004c007801113de00e4083813f2afa00fc4dc802f120a241c42b86b10d8e1b444ef82d514ee232446c8159239a1fa41dd83451d0a4b1a16ac039020e004c00888cd0e86056201bc0130022003c01b800f010e00440098f890072041c0c88c2b1866277c7c29114832311440c841a38fee24140c8c9ef0892115c52991ed11b20eba01cc0130022003c00d935303f202a401c81a30d7a44540c88eb9147d064600d935303f202a401c845908b6004c008800f137200bc22881a30d9e2da44d989a1027e55f43e281911d42018c816846b112e1cc44a282af05aa407a235c013001e00442358a53007211247c481f90152006c9a9845113de06440d186bd222a1ac475089df2a160a8a0d1c19100362f020c8c013001e0044235803903f202a400d935308a227bc22c845b137200bc431885912022da444b89b303462a9c2dc917b13fe1ca40c888c5222a02d475c8567226a34ca0d1c0870026003c008846b14a600e42248f8903f202a400d935308a227bc8f683af118e216444b88572b464ea403790f080bb587c316403980364d4c48281a325361e0c00d800f0022004c9a98907120a30dc61981a31856277c02e8865137200bc3688b69222a00e402885071426188490a8643118a18f450887350e66038c4a1450780364d4c09f957d03f202a43e2890510ca30dc0098011001e00bc4dc890718661b444ae898d12c6014427183c121fe415c0e58d01065212b20d1c0110026003c09f957d03f21f1400d9353120a068c3c688c308d630cc88a886510ae30dc4838be30f0600fc4dc803900a200bc61586d10c7a277c5b4895d016a01744d9897f156e03bc2718a130c4215f49a48501126a18b42758d330d2e164a271c0430659068e461813f2afa1f140fc80a90782006c9a987950026003c0088c33222a24144328c37120e1e0c01f89b90072014401790ff185614c436889df14262da402e86210afa33342808d330c5a344c0d1446b827e55f40fc80a907821f1400d93530472115c1c590f3118649f464541f9893a006c9a9813f2afa1e0c0098011001e07e44f78f5114a60d449aa8d931db20f242249115118e2324482890717c6215c35888971856277c49d805d1f821e14ac082c5265620d440b41f98022004c007813f2afa1f1400d9353137201442358905120e2f8c42b8865112e07e41dd823928ea0e2c4618349068e437c0ce8aba83f3241c3588f8900260044043800f14a611c40fc8c332a16231c88a95a32af2399a235c0110026003c24e8449085a006c9a9846b120621940088013001e26e4028863b06fe0ada235c0110026003c09f957d00364d4c4dc8051005e2404271823b033e0f7c24e80130022003c4dc802f08d62724367808289c7006c9a984490022004c007849d08ce10b69aa8a5283f311c48f683ae805b04fcabe8f890026) (ReplayFast.packedGroup 6 0x3c63a185c924f203c24e2d1b9148926e623a84088f5b11d4007469f8f5a10f41ea833f126e317c60581810d3d20160448f788f5b10f41ea89370f5a24dc21e83d5100a30bc2ea89190302302a402c937233630ba3d6c35719560dc406c82f500e6175461746e395ae0ef458045ef8c4e189404545b18892241ca7743358e764aa20e9c7db067e0a72046c8d9269a4d02045c08b0119023e4c481cc811b023c046800e81e320143d7403d807a074c41b882113722d1a01fc8e116b500f601e88a516021f6c4368743240e22dc45c8b23064a0edc01f8b5b066a0a0407843358f5a2c8a078c86d0fb600f445c833b00e62294580920716460edc19a8325116e074c5a38743102a17bc880800f028e03c42d88431081516c63a1886d102a205c4658361286a2802078c4490362069c25681c715ae0f6406d8e6e807f21b43ed803d11720cec45b81d3114a1d0c40b88150b8601cc4e287330f5e1ddc8ec9278807b074c3ed886d0e8616c441b8817102a00f454b87330f5e55c412684f5001e00fc0788071058a0a24508854481e31f6c2d888370e8621b440b8815007a1ccc3d7824d152e55c4007803f045e2294580893716460edc0398dfb1c2a2c4a01fc4f5007e1d0c037806d028a49e43bb958b0d4a538433883611d2100f63a185b1106e21b440a81d30fb627fc88088bb007a01bc46590a927fe51b40c2828d051500f62d8883710da1f6c0e98743102a27fc88088bb06760c9498d88a5160224dc59183b7102e01cc9d485c70b3a166479186e311fa15140078413147609343bb803d176e0fec25781b9036e03c4a7749ff83a6229458085b1126e2c8c1db88370e8621b440b8b470fb627144ff8ad70096284419d8dfb05ce2c4c5ae8bdb2c65284641b881500e64ea42e285c31e46343a4ffc837102e27fc47e82e9275236ec59e49ff906e20542e380731bf6273e4738b12938b2c0403689c515ae03a422288fd17223c8c31d49c580de42a433345b183a62d1c49e85b1104226e65ad8d7b11c122d614c93c88b631f6c19f82c503a62294580886d0e8622ec2d887af0a4e17c431180c113fd16c60e988b5045e0cfc43687db11760b144528b010e86232c40a85ef1fca030456b83bd01d20e2c1c485b108920d1459e89c5162522d619f886d0fb622ec1628a3b0be2188c2b68e4c858b21b43a1883911760a062e1881483a71f6c43681d305020b1441c861f11750b160e9893505022d6c3ed8743058a2a5c399824d142220844dc8d9f116926e65ad958b139d22d649a87db0e660a043a18a97049a2844410883b1d1e21b43d789b9001e546c45a49b9937222d40a48674942321b43a188bb0e2a1c2c30c800f1402562ca5e4a018e862fea162c1d3126a2d6c3ed886d0e86232416287150e1622a430c8621102e205450094bd19de536c338930d001e0ad40394a01967a469480c89d185324622162c8c903a624d4140893b16462d6c3ed886d1176208441d8d9f1ac62c4c162955b116b273c5ad42c583a624d45ad828110da1f6c45d882112762c8c464883b1ac62c4c6cf8743058a003c1288a3b0582575c5ee9278858b20844648b5b1b3e546c4e74281927624d445a88ab066a0cec4368743058a01cc1408e8b001d0a0619d886d0e860b1403988a516021f6c04982811476149c40a85c50b3a1514500863d00964282140c33b10da1d0c16293a9167a01cc19288a516022c8c1db8b5b049a0a1c1408f1d102a2c4c2ce803d06c22742500c5270a8a160c32189ffa14218f24e8cb5b24960dd2162c33b114a2c0459183b716b621b43a1806f058a274440a8a010fb621b43a18a3b0f6223244dc49d1864a2c8c45287ad8f5a2c02162c325114a2c0459183b716b61eb419a800f1d6201bc4368743102a49e450841d3914a2c043ed886d058a0c9419f833b066a2c8c1db89ef00e6074c00784990c3222dc410883716b63c7458989d113fe1c842fe8a1194762806143828123f127fe0ee933f29b230ea4e8cd9f16b5074e162833b10da1f6c4f78073114a2c0419f8b23076e0c943a189d114761ec446488cb1372074c40a8821106e22b45ad8f1d1626367c39088e308263a424f7c8390c3e22da4e8c8a5058a0cfc19a833b0fb621b43a182870502274441b8e2d102e205445b88fb0eee170c96849d1864a2c0459183b710da2d6c78e8b1313a220e474788ad03a610c477c94131d221c824e8c86d0e86205445b85c323f11eb678e8b12858b1f6c43688b91cf222fc41a883b0c0a18643108b4f13fe003c16289d1049a20dc5ad883b104221b43a1881f0f5a3dc44649275139f48ec59e47ad8f5a273a4e8c7db10da1d0c51d87b1119226e440f42c58fb621b445f86191172208474786050c4220d45a7883713fe003c598883b1cf2229458082c513a24c9c51d49d183a62d6c117824d0eee27440a38b23076e2802162c86d0fb622e474788bf0c3220843028621106a2d3c41b8b5b13fe003c0e98b31107639e44528b01003227441628b23028e0edc4f7822f140333c446188e3070a104c5de49ff966209444f7ca3b13bf149c6f249d18122272416249cf8e8649e4ac589b893934b5c23a84da937349d493c498583c2190c76148a591b2094c3ed8732912f1a1459e483190f221dc00747f18e421c7c31086488f431d0c43b893111aa13241b585f92822)) (q (ReplayFast.packedGroup 6 0x3d264638f4881ef076407b5011a3ae400ea4e8d0c9a431bdc37c85bb1a412db683d8b6c9ffb041c4904ffb99ee0e9a7fbce7b0399218e4318bf6954f1f6c19f9207117624ec88044fb8d9a13ea09fc1e1127604fa3c5c743154d03e60d880f8831b063458846a991861e2c1c446a783c20f4426e40878fca382a028c007106e21bc83086a91c5a1a9c02880869ce317b41818962831b28c433d862f11ca05b431688e10b7e2a641708d011302194c057813d031a1be2625c5131ce2183203fc6530ca2312c09e807f0b213e2e19f893108fa31747c58c79034a4cda7c5c47d079e135a00ec33f0c421f9470c88c1106e211c4278c5f198e28fc0ef86011f16136c190801c9feb1f247704ee991ae3ba27f5c6991a553f966e682d51a0244bc89c89049fc74e6c3f84b8ba26a426c5c54e3588b638d27eec6c31cf61be219cc7d706723fea001c00322b93f4e87c92ba9f9b35c41d4489d8fca012c44e4fc59a1a248a7e1c7450e8e53b27e0c9331ccd3ede0ec87209f6b00ec0a280ca988723746214dc391ba370a3f9c0210fe503ce2f780f291d71a3c47549c386f6270a7d7c3571f89087e00c821e9f571f146ed4f3790fe58ea18ac31522b1325e0a895c68c4f0d54313480986a2325a335c86d0cd5101e1a984068c4b18944044bfb86b22fea5bbc87f0e010d765bb814a82b7001c79b414b86b6056a045c14b011505160a2808a82a3054404540d781ae022a0abc15701150326064808a817f02fc04540bd817a022a0adc35d01150316062808a815702ac0454017802e056a00ac01502b503e600a80f881ff005407f4fa995d64dfc5974fa18d0a2c1a7cdc67b25593c9e1ea8f2687ff025404885f507fd3e3e364910c9f1b2cec3598b449f1305fc0ba8a969f0b56e45ad40fb968a2c840e38ad48187030c07d4917a4f653e431d8ce701d22b22083c917091e041a63fc17f2775310e9dc950c97bb35ec5a34aa791b2405c808808a900f51c4621414d829a022a3b9d1eb01b20dca313c22304190e566d9943e805f42f40a78841107e47dc1ca8a97101a00bc33b8aa70c4e022a017c841072a201c85e814f107e47dc54b8353236a001c748800f284200bca5685fd18fe3964ad7946d085a1dcc3d988da872b1cf490995da805f1cf41a9800728423fdc63f883f217a47dc8788bdd030a0a2c1ca802e86c30d7c1b04f838a2e57d2617c1e10c861c7217ac43d185e23dc0c2909118360bd442185d5198e1aaa7bcc5d509b2135c0c082f100e53d869b093808d3f10f434f88f68bbb18e431686f90dee46a40e485dd1312275429d4f09a00a485a742c8c7119e0eac103920094db050c536460f877608ec95390af01da230c3078fbb1d0a3702079c0f501e63c227acc16902e21be27a6c67f0d6638e447286df1eba1be420d8f2c9e83037c8bd4f3388ee1362793c43b09a93c860da95849e272d047db8b469e1b20c43d94c0198022bda784c80901153c1e18e8262910b2214443800e843f1d0410f4f038b164b3a780c7430632400c92995d695471d0c005887f099206d42fa8039154617f46b04ed587520e9c76a801504bd3be6389843e94af003c07a847b14ad0ba656f8ce715cd014617482ef00a13bbe049809111193ba68748069065e028a065c0cb011501a60348d0d223d3b9e3d987af040e0972771c921036a247a07bc48109b500ee07b803a86230c7c18888b89dbf248c240800e9db3078449d84de9da70244a654ec38fbe5282725c32f1c953ae619b847f09b93ac665f929d18bd133645d84cd116d3aae574882315c93a2e6878920887f38b421f91409ceb0cdc9ca4e4b91ae32bc5f28e4a9cd3078449b83d7087a302c26f929d067a317c7168e4c9ccf078432187249cab1cd446281f70f292fb63a1921a8ee320f439e86f50ee22fb2277c35509dd36561ec8d949c9b10f449c88fa91f304dc1f9454b91f2152c47b4e4b8db6003a710c0190e8246b2709c5190efd383e28c80729bf3299459b46e78e221b9a6eec1b50be93626176834098cb1cec6c44853868222ea1abc35506ae022a221c8530886111460d8c6490a724ac4294c9781b6325a632ce2d18c9325e1e6837297db325c47e4709802620f48308bed0012061c38441ef83de08626e3c4571855214e47b88f910a638b206cc0d90115367e66995069b27158c8cf4d0d8db6343269fc0dd06e5343e30085f489df0d4c1ab928b09de022a686c6dd001d0d861b0808a98a315149938c5099e717f40d9800e817733cc7d48253114a1f6c1e5933b268211240d88cf726964cb43d980f301762b5c1b984131a1a4e4c04685410091343659191a3168e33345ad8a7b11c533ce12987db0e8a0f2c1a88cf7268133be00c87471e9933264b189a71a4921ce4388873001d310e93a900a805f024c0174c2786a6103a610c817103e17242d44c07923e248470681b5001d2ffe31c863d0d662a1a5fdc483229d2f6e0498095092d2f062078409035a12625decfcd1e692ede2458489001d2e4667791a701152e3e39d8cbd0ef6174c8f941e582e607925b6d13511c6239484d882f25cd2a9e3128c06952f0b0c97d4a7790ca118c4824a5395ee36cc5844a3f927634320fcc48108fe07e2509c92f11924662441c00f04ae0afc44183229423003c12e941094030bd411643358fae0cd24ffc8d12355) (ReplayFast.packedGroup 6 0xe4662c87d919b20e4441895cb001d0e463ec8d5f11ba40241e48391192e452e0c588dd223200b4755949511be2a2453d800710ea28e45fc93011c792a26a4a85c111be15d446e8a89190211443678e471b0b12a419385948723112424783911b0a29ea804c8dd0fb2357c0a5839711b20ea422481b5091e06b453d8c2b147217bc8044dff906202243d94cd998b233641e6814b0a4e37fc321839711b20ea41d582590112075c8a0c0d7025937fe1cb88d91c7a23745ca8a39000e29ec61984492c2133662938c5911ba336471e8b951472001c53d826b0c713366310911921ba149c0a588dd005a1f644108cd9116e22ec49d892f064a15d453d863d0c723fac07386cf28de165422c84ad0952040c46f862e99b30e5c46e88d910ae21d43d58a7b11da0eba1cbcdff22321f6446c8d5f072e03d401d804d1da2215c43a88dd14f6037c8a08a2119b21404316917b0cf2530451c514191ba29ec1358902872f1f6488c88d910623bdc3d988cf1f860e5c2025125898222ea88cc8210796391612992b906ba1f64722930b0362003c41883132a2e57cc2b688baa22b153446c8905120611243589071278e1b3c88a8e0786b2055484e945d28e21254aa88e0701ea06942e186490e3944562248b4b105220ac5568a4514f252c4585893b03b23d2c20e88e50cf2552c3f850a7ac12429a889c33f1042503c71e867f0d6e38e40a186f91cf61652886c9312ac1441645c8eb3111943ce5a4882316a140ee7258a849e6b1eec8e392bc92f32d2c4158aad148a19fc6d586f9031e40ec4728653130225e47e88f3501de10647a641ef904243c430f893b240e22e4192833d00e62d2c5568a4502ba25944c9862118b2013c30f81d9127607bc86e90e187ae4c1406d90e109b107be75587cf11ba00b45a5882b00862a7c0f7827ca1e324ec4189179212143ae2409344a12320c40078337117141ce1a38dbc9f9f08740e94f5b84d638f448381431f2a3d6c7e78e390b2918fe19f88ba8aab09ac71e94fd1c723d6c31f8f950aa938f68798b3e8c7f2374a7f45559206050c48388dd0b2a3a0473d8e3508d2066c37e8a850c7e38f42ab855521222d2c5228b1b16922c2c4158965171200a44cd89a920e63aaa848c823105e29349fb459587c62d2c417952887c720ac411951881e724ec30c94930daa41b42cb80f284d71af48784115927656a483680f380e651c451f402d90420ec487490eb04d63aac1dd8a8506a200b446c8e1f10620454606931f074e037c00782591cd6150c76883e3126229ec8bd8a39018e03ca1f1c26b1d560eec54290e9022a43ac1a8802d11b2387c1d8931f001e20c460683a704b239ac2a18ed101be424420993050c2616541f18c1714f50f8e41088e522f619e48b78a38822b2084875802d21d209ac75583bb150a0d4446c8e1f10624d341f184c3209611f453d8449076230ac4838c3314721ac408a81e121e343cc9e344c3a60a12ccaca41159a82045419e861928e23afa1f1d0eb04d63aac1dd8a8508fa29ec01688d9269a112487483511c3e20c41d888211276130c26081150fb258da08ac04f0c8a04cc0668c3316e618c2016d0e904d63aac1dd8a8521d60d441d892bd21e2387c70283e3000e24c423e8c5d074e424421c921d022a39d4016887b21723d9c9ec50f390462d0a08acc5d022a517a848c4d909ae045419e90f287c709ac95e8e0521d612748748a7b182a413461689612122237c87c862d1a6616fc5a58aad16923c4495d83e317c542468268c1511ca540433c869903c24242878c8d714f638148268c1527b219e446f8699185a54040f08961212334cc9f38eaf8c8646ea699c823105e2ad45c58b5092c31b444b04c59965a208c594426b95d609ac1dd8a8484d72d5c87583b104d624c449d8a7b168a3abc5a2835128962d4c46c83a901be0192135c3b121d243ac1a88b5718b229ec1358ff9212203d4699931f1cea506c0f093d6a1233fe48f18dbf11b22d4c7c883a49ff311e423d800e9b7f0d447fc426b98b209ac87490eb23c6424453d8b57220a36fa848c26b0c2e316453d90e921d6208406f9091209622dc09290f0a20b024c418860116a6549ca258b449b7f185c53d83b116ae208482588b716a6506c0928a390d8e350c1178dbf0749424642b86012a4e4f5a62cc3b121d243ac1a88821000e235c23e8c5d1472387c1d380df18b2025443d90b9193736ac5a24c59993634cc4928eb9293a1c341d1426b86a243ac87483b104d6236470f8c5916b64ba4848800e98b343a487583b104d60d4446c8e1f106258744108c59263e30341d3800f01be09647358543220a3e9c5a25105a1d60ec486b85952aa643c68bd8a3898b32cbc1a888d91c3e20c48f18b4d08924d3462c8619281e12cc50d90f1179d43ce90e8378a1e30ec41079059a0b20de262ccc33168909ae8f18aeb16a62cbc62c826b0f7d43aeaa28eab21d60f0458d50eb9d56208c98b50e9a30e3aac1e290dd95a6208c56750d792764c1426c84d703be431e19e8072a17334344925091a1224d145a68b571d322c440038a390db62d148cb8a85214335c462e50919d322c445a68b5708fa465c5425079926221d445b85f302a5412e3ec8617116d3a66498887508ee3a62188cd55062210b2817c6b71b65405e80b81ab0029405ea9881ab002d))) (q (q (ReplayFast.packedGroup 6 0x5684007862502ae1d1c32080730c26165cad48e391c791c3646e8035150a19540038a7b0f761f6c755802d0fb201ec48384691206134c3c18a81156a1c3400785d919b51c3632a88dd000e29ec01a8a851b6610e41f18ea88cab0f8c46e87d918b201ec24e8035150a28e44bc865514f621d44988e99217210e471e8f3f11f119564bc807b0caa003c0c588dd14721f6462c8d850286240c3868595188a17ac42f8de5169525e603d8655001e062c46e8a3907c61eec3ed8eab005a1f6462c8035150a3614358934514f61adc3658e3d1276076426985950d162394209816902da13641eb8cb321b9134e8458467068a241421c886109a5195646e8a3907c6195471e89790d621adc9a28a7a92f3195471e88dd0fb2316451c867f1fe6176424e8035150a38e443c8a7b1d3210e447ccd7712f23d344118a4c90f3361474188788cab21dc2ec88dd14720f8c03d8035150a361449d90b914f619540a1890708d21fd62ca870d8d1623940b186528cab23743638a388aab143c8c443e391ba11241f18e9914f6241c2aa882320e2237403d83e31d3229ec23a800f0aaa20c4224890710461ac441080c7022b4f1c079c61901e617dc08a45558f761f6c75588dd005a1f641f18e9914f611242aa8905006a2a143c18ab509a60e422aac8dd006a38dc54244d39696316411a95c5060609f4107875d0086109c86e83d720b10f8e22487db1d562374016807b006a2a143c18439068a0f8c5408ab509a630fc11a8555258e29ea2aacb4b105e11246c288dd000e120451c800f0bb254a420e88f889a710e422488dd150a062c24d8007147204e41a283f3070e237c0ce865287c723745428439068a11246c284d314f6001c2408a39001e17641f18139070e0fcc1fc819d11be1fd432a43e390462ab45228a7910560d147b18c3f046a08c41f18f45083a0fca269c345089223fc24d818b20c630dc845841d07c501ee46e87db005a00d454287831b0a0bec03d844908e611fc53d8c3708720d1489b859500a610748318390872f30dc4838d850d861654029903f072e0e4203dc8dd09a601ec53d44d3866e2374410800712624d14a4e8a390d621814269870d0c3e4b6a269d2671c7910e6587839790462c2a1c8ca81258d01ee46e87db005a0cdc17d87d918b23aac01a8a851b0a20842aa8e3729a2187c03d85950d9e24ec19b8db312063fb442f90dd161e078481e407b8aaa24ec0ae80730872435c26d83d7037243740748fde806b23745448a7b12c220841c8854d09a60e5c4ef8eab11ba2a2453d802d0f9e01ec24e8d85079230b42ca805919b243740218b8d041e2a7c13d8035103133661cb83c906a220841c8854d09a6277c46e8a8914f600b42aa893b11b2387c0f090f11cea401c0078cd90d621b544838a3908924ef48bd4cd983c224ec39086792a1d01ee46e882107221534269839713be00b47558a8914f6236417d807b0f9e15540a195c50d621b1c1078a3906a20f245c690dd1c3e003c87880f30c3217dc0638114971b010c1a88371285a104c06688e502d6044a4efc7db1f7e0cfc53f87451c6501ee1e48351010201ec03b8d850f9e277c415882310c229144828f4b06020c245858279084e48b24efc7cf11ba050c3638a390aaa1bb417d8077093a36145268b4b105e2e244c589e7039a45cc4ef90dd0086378a4efc3511042387c00789df01e50e5e46e8a8914f60e446c28575072e3aac01687cf0aaa1bb471a8cd900ee0c9c22c84ad1c8e2414689830b10c209f45268043171933666168e351b0a3364add85949b0b20b44148b4a99b338d42e08c2d1b9a16521cbca8909a60e442a688210fb63efc53f87451c660e5c2a24a8989a6236446e800714723364224847d091e1234243800f0bb22a2453f85270bfa247c4978b951c792a262ba88dd1d5600b454494950d92237c31d818f0955336666c86b111ba001c51c84d311b2288c60b8575125e38f433f8d8721ba0d441e68fcc99b323740038a3909a624949a28c77125e38f433f9494951315d4a4a8e4711be17046c24a7f8fb6094c3d9487982861652269c8dd10ea29ec418818b10f221dc42b83910a9a23643c19115104620bc3e48a81156a34144828ea1120638f42248a390d621b3c7038b0f08c637044cd934108c6112446e818b06f63aac0168a89093a2064aa590dd0086091a1cbc57511ba0e5c43b809514f6236471a84d31f7e55bc3d78eab04b2150c544814b14fd134e2ba88dd072e025446787470e8a134c66c8eaa89a71d143a388cd10ee237412987b30bfa4cec06f953122f6588c51c439790ee236446e802d0786495c7df90dd0e8a39ac99d439191b2208462c87d922320e5c1c88093012a21dc825879f0a82185c6b08ed11176134c878892f11ba29ec2ba88cf005a3aac71a8cd9951229fe1a082ef05ca54f4207844902ae30ac51c44d391ba38f42698a7b000e24c451c83410cfe0b9417789cb2929134e46e88ff186624f422484d31e910e4662c839111ba14fc46c87d91da221d453d88570e8a55cc66c90dd1a0a38f4310864314fe15e42808e030c5a19e43429551147129fe29f87d90c42190c2bc85010c5a452c33c8a7e99b3237429f88d90fb23b4443a8a7b10f2215c3a29573072e44640808ea1009a28e46828905120638f422486b11442380cab38c0d2295) (ReplayFast.packedGroup 6 0x361443193d31a86414c6da8be31ab20c24295908d151e40fc74e426b8c7e237453d854d00fa38f41f180351c0a324c6c2826b094638e4acf81431a0a3cfc2ca93d31cf620bc82486fc894701f446e863f14f609ac1f187bd094518fe03e8e3d072f00d47028c931b0a23740c7c00714720456359867f11ca0b8431d8f590df23fcc4628653031e02d468083e726d901f6410807d072e18848018114872f01f462c80c78d62339c1f1407d92760f8c01a8e05104204541cb8c592c1201f403d81f919be249203ec3e3072e582446e80c721ba316408a893b064a0cfc755802d008601f413e439791ba04540038a39018e437449d849d07c600d47028c931b0a20843108f35032e3aac0168397064a458c7f588c51c962a1411c834504fa026c95d439783d224ec03d800f03b2566c07b419792760cfc2694115822a0e5c62c8621006a4af446e8e0514f60f8cacf8eab018e437449d88211fd613043208903032e18fa320c821033e1b34482863f9472215c09288b68c4b20ac6da8be3211a414a260c0351c0a0f8cad28c931b0a1654699932316950e5e01a92bd11ba00b47028a7b07c6567c75580c721ba24ec6c288210a9a010c3f38397064a0cf419b8a9f04fa08dc2608cdf116d130616f86050c3e18647bf8073001e1d740ae818b2a310e5e01a8e0511ba0f8c49d8821118222e4882861f10ae0c8449f8a850792435a08ac93b10420cfc08a81d903be0e5c26984c118b1134e310915e8983112419f88dd14f6031c410854d0092241442b940f0c3e186421cc80500e50e5e1cb861f14e10f8e01a90f2872f0cfc46e8a7b127600d4410940f1182215c0928ea11471045649d8c790892237453d893b006a324c4108907120a215c9e99207104604945408ab516a228e43668b6d0826302a063c1150d62040441088dd072e28e406386210c86404453d81978d0a361448189070286194c32881970bce1fd21cbc6b1127600d441088dd000e049436c86d514f6003c19b8c9d117104560f08101127600d441088dd2a4e031c0038a7b024a0454038833d220a22e481e8857064210e43538b751509045608080c7000e237453d8c59006a429c64994710e42187c039904d27ce057461689611a65031e62c88dd006a38146498a3922c61a148ae88c50c5a05b4058850f01aa2d2c556897312c901f611c903a80f71864886403591ba00d4542807b0aea031c71e807d14f621d446a81ef0872112c03d80c711ba01f453d887511aa00d454285751c7a04540f78439076e324c6c287b71a8e2e244c5949511be2fcc25580e9205107be4978e0d1a1a247a08ac3b71c8d01f603d857511ba00d454283b7293e391c03e40f3865612b203ec07b006a527c6c28c3700fa01d403b859480fb01ec01a949f0aea237454283b71a8e361403d8575018e324c5c4898b11ba00d4542949f120a0edc079807d06160c0c64f90e5095903ce01a807b0aea527c61b8d851c6a1652063c07b0aea237401a8a85018e323453d40c7818e0f7c46e807b0aea36140038a390cfe23947f982e108421acc6d586f90ca630545de40c791ba00d4542807b0aea1bb41db9495022a19fc5fe407b80f638f446e81ef10ea29ec42b80c7006a2a1446e80f314722dd4482843908923aa203dc8dd03de21d453d80c700f600d454281d91276215c0c58d85104223745ba8903120a10e4358846705661c844608679067a2394a388a3922ba1b2c0b685948567076449d88a10c3e27220f7c0c70316024403d88dd006a2a143c18821056638f449d9207116e22e4755802d0c4207bc30f833d18b2208c3e4807315022ad41c88a7b09a64b1c224846108724b5c0a38e6487231b7487542b3818e01ec41088dd056629ec003893121d628e445b86b10cfe3d4a159c8dd056628e437680c70722045423a8ea88723031c049807b11ba00d45428821005a0ef419f90dd1176030488086230b9a547c5d7900a8567237401a8a8501e71adc33f8e391f2a21e2063c07b006a361441088dd106243c471e80c7147219fc1598a7b01e610e41c8800f0bb23d6c62c84270c2e412c95c88bb2226130491743919062208403d90f11c7a23741598a7b018e28e419b88bb0c0a49a2159c93120f24242079c8dd006a2a14410807b21e238f4063902f1471031e410807b21e200d400380c701e610e208ac8dd006a2a1421c834508c238f43c1908b072d03ce46e8a7b1c7a325454240c7800e208403d90f11062237401a8a85018e11cc00785d901e6316430b91252095031e003882100f643c441888dd006a2a141a9842716f210240a780c7012a17640798c592572185c31f922e81e7237453d826b1c7a3d6c34a8878818f003c2fa8337056654e445d85cd00e501ee46e882100f6195400380c714f6189435881151062003c079826a822b045455a88dd006a2a143dd87d90fb63aac0168655000e29ec26983e30f06062c1c884611d5210e208ac62511ba00d454287bb0fb21f6c755802d0caa001c53d84d307c6361441181150316190436785948c8323740038a7b1d5210e42308345083a418a08ac6250d62237403d8655000e29ec41080c710620454007462591ba00d454287bb0fb21f6c755802d00f619540038a7b09a6208406383e31b0a240c4838db308d210e4386882b1046217ca8c815d084e0d4c5bc840902aa)) (q (ReplayFast.packedGroup 6 0x2a541dd8fa3041e21b413e822f0f66149c3a1809b0142157c73e8aa1154a150429f84c520760afc4be8638898b514426282c4a077026c04e80cd01ae402e0898a8c857f083415c82be9f673ecc55c82670ac21e2c44f8743013e026c05091951e9a2af47b885270abe2a845de8e7d154a234c2f7886d0f6208bc12c900b04f9227e3c585610e86099c04d809d0f961f3c5568aa1106a2ef4761889f1efa1b8498280732b02145c11180d9151a0dcc1e283c9152a404607481108f1715847d98ab9153a0f048088aad106a40647be8501041e088c7d187cf1542145c3168685154a280c2f7878b0f6e115c54a5011813e2a741e0809b0f96158413e822f0e6640ec46a8abc90f31d0c41a88789f67404455687430ac220f43bc85010a5e2ff667c81bc8a5f3ecc297883d0ef244f45fe944e8a5f521429750498b8e207281ec6791fe540462b082670f9640444948937157a2a7481dc3c10ac2027c04d809d04fa12b411784570e66236454a50118e8621b441b8817102a22e445b8785061e170c1a08c031be5402e1dd8a948ac31f4c3dd85610fb22a822b0c05500ae01d403b807900a6546404d80a10a1e1582804cb5b283658a2803c8e3179a107420d8cd9268d201e14c8630857f201c15f46e18e7a1b82785cf0b0df11c5e0ec871710e6503a801c3d71db13f7e7ef868b0d12257a7efc8e511c21084416895e9f9b1cc45ac4f9ba55e2d527adc7c727c93d66094812d0c86013a7a9c03b001d3d3649988d510fe3c4279aceb91a1934563e18d149e4324bc7254f119242247c23f8d0c87c7235c1f14ec98e7a51f2755d5b51e413aa63a188789d3b1f6c9034e65813a028473f4e3d97ce54a271dc3371276078476c84dd00c24d62719cb5b0d0a2af452a80029c0f01c403686ac9bcb44cc3194de391ca378611484132a41026628080989b0b1f145764d4986c2103a699cb0107762bb25d0c1551741275616e93471a02019c4ea80e3287a18f2092c7d50249337e39f80d699b71ae47cd4cd98e5e477a664c94d12b6261c4a384e522652ed65da88e516b5079e46c931f03ce0ea22fdc0190e9617ea312c8290c49327630d8c938a36160a62cc26f012a46925fec73d1f6620f489e8779234a146c28b809504de17ea5dec35125220d5a5d7c6a7102d0efe0e383bf02212e360ec89c88bf7205c40e85fb0b512db620484850906003a5b5c0710baa541a55ac09501221baa544c0e701c62daa542c095283d2a06b21863c94f7025404885f52b9d29e60d1934093bf1cec84c49d3826a032a4d5cc23014a4d7a201c4030ec525e6073916692cb2c5c33f8b2091f33b541d48095074522867fc931f001d21e643688169097036406548058e9e3c143de803d16a91fd622c8f728e1b13ec4b1913920e90bae35986bd05d51b3636286c91b811a9ead390a3117519563598dab02061be2303c6b50cfa181c37b463f9a1a452400745ff8efa1e043a0873f18d6212c215808b1bb1179e3428af48aeb03246a444c1864251e2251c5311a3642bc56043e3923e0af4686438d83b2003a079cb6715e5031e11c8e1480b3031c03e857507c600d47028c931b0a237402c8a7b000e28e407984a31d5600b495e95a509821a148b18c1d0c5a18bc46282e11a02017c4c08a0513a644cc27287f30a2607cc8168823071a179c43445958d0a000a260cd8500ea01dc03c85948947237402c8a7b000e28e426084a31c7913060638c590fca237402c8a7b000e28e403e80351c0a2084310892f1c1622dc43d800f0d0a18bc46280cd06862394a4a841309161024764837680b301f42ba80c718b20f8c01a8e0511ba01643dd81250fca567c51c8eab09f646442604059818e316431f8e3d0c4201f42ba83e3006a381441088dd00b23aac01692bd01e6567c260845b1cf6241425688572301016631f8e3d00fa15d402c83c30bfe437231fc3e300fa15d46268d852262413cade859480b30f8c03e8575189a00d47028c931b0a01643de8b4b155a4f4c4158be31b6a1fdc22d80f31a021654846899f0bca52e462040f380fa37342ba405984ce0f8c03e8575189a00d47028d852b4a567c079845b0c7e165486e805900a610840e08cc881e70f8c03e8575189a324c6c287b71c8e351c5c48595135239ec079463f87b201f42ba80351c0a0f8cacf8c4d018e31646c2949f08b6164c2ca95bd1c7917fe0638c5900fa15d446e83b1076e2a142c9c04b054218843218ead0b0613b4282c0d71cd604ba275c5ff11190e5e46f862c818f031c46e8a7b0a9a00d4853807d0aea0f8c7028c931b0a14c482688c51f9627f472a826b27ce414c71a8ce11cfa2da405a89b31286164c28284ea818f153401a88dd214e01f42ba83e31c0a36140038a39072e38f44978531118a27f44228beb04d6338467380c710ae437c05a86c9124a16540198449084207044d544a3806a38146498d85022909ae3ca830b0f1d063e22d953280fb00d47028c931b0a237403e8e3d031e128c31f85ed07c609ac46e807d1c7a316401a8d8514f63c4484d86c30b2a1a54472816d1bc118fe01a8e0507c609acb04884518b1128e31f83e304d6582446e8c59006a381453d886307c609acb0488dd00fa38f462c8e3914f6128c01a8e052b4a324c69983e304d63164320ce3b120d128e5a5882b155a0f8c01a8e051926) (q (ReplayFast.packedGroup 6 0x27c41ed906a93e310fc54a897d013602748088a8c930b11243db489f8f8627f230ac1e1079e190c3f1898500963a949d780f5193a01cc0c1818513e2003c30a8f1f185d10fe13b8a910796227c21f8e6493231bf48768990913f227c732caa91b6f3cfc35989918d7a280a44fca8d06a209dc54883cb12fa026c04e8113019a0dcc4be827715220f2c2098991113d255e3e189569a832aa404e80a122a925f64be8aa9013a028437e8d410d66280a6a0ce6512fb0ec413b8a9112fa2a541de83b7151a2a740f0833f127604fc8018449260a187c65c8abd19be30f661e872099bf17546db89049973187c49d8eb90902343400787210baa44324bec3b112fa2a341e18a9d132332e413b8a911276392c4c88abd157201f466f4c7990ee023203ec93b067e24142248c7921ae135c0ec841310e6238c03e87e118c1337e49d82771522392c55e899115720cfc65c89050892435c26b861f0826318c45e4cb984ee2a4442b833f1c322a840248cb90f761f0c66a8ab0997309dc54888571c322a8404d80a10abe149c53f8956932324ec19f8fb3087a08946a08e2d03be317c726497d876210fe13b8a91087e25f43c58aad1322388466f8d68932309dc54887bb0fae255a4bec27715221f9413b8593152110fe13b8a9100f201dc03a805700a6015472195190f1610fca2f478b95421f24883443f844a0874321804b17a204bc03980df1cd6186c28a8cb884ef25f404e80a104ee39fc554427d887e46ea13bc07500ee015403c805300ae09dc555897d0f1654a47ad8aa104fa0f1454683c1153a25f403a807700aa01e4029805704ee2aac6da86b12a911e2e13e83c5151a01d403b805500f2014c02b827715561f141e08a9d00d62ae44ab864303c246ec33c893b07621e2c2248cfb09b11e2e13e83c5151a0f0454e897d00ea01dc02a807900a6015c13b8aab0f8a24ec4ab89070d62549a13ec78b153a25f403a807700aa01e4029805704ee2aac3e28991013a027c25689010136456c13e478b9fe62a3403a807700aa01e4029805704ee2aac04f809b0f8a09f411c8a951f46083c3c580cd079250b27f9c97d00ea01dc02a807900a6015c13b8aab0f8a3fcc48386b1013a027c2568a9d0d7a402c5544ff380ea01dc02a807900a6015c13b8aab013e026c3e2897d04fa26443c689010c71264603a807700aa01e4029805704ee2aac04f809b0f8a25f413e8239152a08bc7d1820f120a240c3588d05155226445468ff3153a402e49d952712ad3fce224845125862a642098353079a51841d3499180ea01dc02a807900a6015c13b8aab0f8a25f40318903013e026c13e82331f46296404e8a1d0f1604440568637170e1e3c4c8872904313ece1a8843d27f125f655e897d157224a466692eb207a2aa24becabd12fa0eec1e08a95153a380662e89311b0632ba4becabd00ea01dc02a807900a6015c13b8aab0f8a027c04d809d04fa08bc11c8a9506a2235c1ba8a9d258612b4209841908922a641d383af18a60f34052437591ae0d4470042bf8cfe3fca13bc27706a22a541a98a9906ea027c04e82bf20162a7215fcfb307ae099c15f903b15710afe4be8fb3057e09dc1ba834300aa01e402b807700a601d4a948fa3041e418c7be9058a0c701e403b807500ae014c02a882111c6104c1bc80db18d641667679518a07710f449b8eb19d6223da805c44b09593ece546827706a22a541ba8e6981360274808497d84ee099c3dd87cf177a2a821bac27707760d4454a427792fa2ae413b8375041e015402b807500ee01e402995190f963e8c1dd83c1078a2a5454e8a8d25c632ec73480cd154a356c554497d80aa015c03a807700f2014c13b95190f960dd410782bf19d254a213bc7d304ee2a843e783750e76083c7d183bb07820f1454a8a9d151a08ac11188d9182232fcac085ef1572212455287b58ef21e9e3428d9a84ef0dd439d820f013e026c3d38ec30f6a235446c8abd152a0eec13b822f1bfa215c4188903120a2dd475086b108922a64552815523d11ed63d383750e761f543da8ef710ae07f443a8abd12061b1c55285ef11a51e9e29f85410a4e1f541ba873b057e3b0c2d5897d119223543d38abd0c721ac436386bd154a2aa4337862128e20bb41054e659cca2aa24bec73b06ea3b0c29f8527041e027c04d822b044601cc06c8fb304ee18f411780df12f93ece1d883c106e610ec54e497d8a7e1cec6aa894110ae20c455e81451d42032c2f78aa48f17026c04e83c502250dd602a805700ea01dc03c80532016546415f878b15720dd4a948d3908260dc4066809b013a0ec44be8113153a2a343db83cd152a45747d9500b86ea033404d809d0e761f4c5c783b11792044c06d8a8c92fb026c04e83b107ae402a3c5d03b06ea033402a807900ae01dc0298075057e54a404f809b013a1e2ca8c87cb0e5609f40898a8d12fa0dc41eb83cd153a2a5453187b6a0770ec41e08371087a2a723c5c73b019a026c04e8113151a036c60d877f0ef614043dd87d520ed0dd61ba8a8d078a1e2a1bac375153a0f0485992c29f67115c501437587ae0dd23c5c2bf0f162ae41bb897d882610f444fd2c315391e2e02a807900ae01dc02980752a520ddc2098d3911c62ab44108f7c8ac319e4262c05911c10afe04f809b0ac21e2c44f8fb31192232c46a88d9157a) (ReplayFast.packedGroup 6 0x19e40de478b818210f4575841311ca1db633c868f15c61bee0f08eae8d3f0164728463786ae1dca25dc8d91c3e20c499444b58e762ef47618497a936560221fc6210fbe42921f2c77d0f02233c3a0873f18d603641bb42bf84520f5419f87e123d60a9414e827720a2548444f876d009204844b6427787aa1f84114833f054a47ac982843b10922f243c0873f2706146c06b804882bf212474a40a1845200243c0409f87ca241a04ec7d919820c4c60b409b803a18ec0758c2d120e050c1bf905e80f32f6c24b83211e0101de1a8825326820f2c99d8cf71f860dca03acb1122c62c1a02bc48b0812102c0a38e5d02a21d2402a884310de205202ac2c3057605440a3859d00e5014e074838b033e35da00fc01d003e409c023401d9cca015402b807500ee01e402982bf2a32026c3de8ab10f922a8413b8a91003a2ae40af8a9d067e24ec07b8e19032e2af442b88311042076425a406991aa18fa00ed1db00aa015c03a807700f2014c15f9519013624d413b8a910f922a8400e8a9d00d208bc21f8a9512fa18da04dc06904ee2a44117897d013a027c4c28a9d067e028421f8a95013611241c584271b6e03a455490031519026e13b8a91013e261454e809b15720fbe49b869e813701a413b8a91045e015402b807500ee01e402982bf2a320274a94809f1a862ac41268251130a2a740508ce30136215c43b883112062efc64b86b10b0a193cab38aa48137015402b807500ee01e402982bf2a3234e4209827715221f6c0348251067e399449d84db117e076404d409f80aa015c03a807700f2014c15f9519013a0284a948abd14060fbc54e8957089212ec46a863f1552488443a809f157112ee034897d2586104c21f8e411b410fbe55e805500ae01d403b807900a60afca8c8069045e24c474c847715564e7c42b89911241028602a805700ea01dc03c8053057e5464a94872b087e2a545b38a98813b25f402a805700ea01dc03c8053057e5464034822f087e2a5404e8aab273e215c0508a9d09762a640428c3f157a112449883ef124112ee0508a9d00aa015c03a807700f2014c15f951900d208bc04e8aab273e215c21f8e4104ee2a4437d876d1dfe10ac613817709751bee0508a9d084e015402b807500ee01e402982bf2a3201a404e8aab087e1ca47208bf1081102864be8069045e027421f8e41152a385496189571532104c2248da0813b25f4034822f087e2a5404e80a110da1e2c3db8a9d1c2a26144ab8a99157a280c224863f013e1bec49347b780d208bc21f8a9512fa1edc54c8085187e2af42248931182d1ede13b8a910fb60cfc162886d0e8601a412895a300e6399449d81df117e272404d478b90da09dc54887db00d208bc21f8a9512fa235455e8985010a36dc54e8a9915520cfc49d89ef25ae57ac4f8409f80d208bc21f8a9512fa027c04e88d50f1611242568c3f153a11dc54c478b924224ac73246379c2a2a6225acded11c50afe7328277152201a4117843f152a25f40af8a9d057e021472c8a98857f399413b8a910fc2057c54e893b067e31845018a5f15724574066946682bf01a4117843f152a25f470a87b7130a2a6422484b50c7e2af204dc619001d01a6034807900ee01d402b805300aa026c3c59518813701a45508db7155218dc13b8a91013602846178a8d02be157c3e18ab10e764dec8a88857157a24144c284491cd1057e13b8a910a4e14c40af8ab081ef1f943108e0b1a1a38640cb833f10f6003c0ec80f700c21c82034c9fd153a18dc034898514062af44be809f013a12b42248aa929fa0afc358911f1571261621f8a9512fa2612034ca9d087e2a544be8069157a261622b87b680d32a7452c8ab912fa2614034463f925e07bc706887b0c7d296621f8a9512fa027c04e84ad1e3a112422b8a99157a24bc7068fc48df71ac455c8aa90cfe1bea4fec277152227c419f8a58913f1f8c1148371119e328c1ab463780f201dc03a805700a60154654863715560fbe44f8aa115320fbc54e843f152a0d1413b8a91118a1ca455687e319850fbe21f8a9512fa0fba44fc07500ee015403c805300ae227c555401d832e00744268c028c6f32a454c89fd1542235455e843f152a118404e809f12fa12b454e890704ee2a4404d80a11e9e18dc2af87bb0f9235024fec43f152a32a454c88d5157a11844be923519522a6413b8a91087e2a5446a8abd16ea32544fe4d4199862ab2654c9910892255c54e8477157a11cc23a800f087e09dc54888db18562a9473287db106224ecaa14a5987b632a24fecaa910ae38624c8c4b51cca09dc5488957153a30bc09f8a8c92af25f43db494b811601ca25ac07900ee01d402b805300aa264455e8a0311aa2aac6178a8d1296350425a8ab913fa255c55044b5925612d24fec43f152a09dc548807900ee01d402b805300aa27f4a8c8729057e2314554837f143b1f9468e8eac93fb231c13b8a910fc61ed24a5c8c7087e2a5413b8a9114b201e403b807500ae28740298055104238f4461834706fe0d2431e8ce10a6e2a844a58191132a27f4a8c4e3d94ea2ab403c807700ea015c0298055106a38f2734c13f153930be21f8a9512fa39a24fec43f152a09dc02a87bd1d8e23124c8c09d014227f44c88aa893fb10fc54a8457153a109c21f8a9508ae2a7449d843f152a115c54e82771522))))) (q (q (q (ReplayFast.packedGroup 6 0x6368fe94ec824b24c475c409fa62201ca03ac20101ae1cfc116402f818200bc49c82ed013e00bc00380c107ae040424e854d12ae15a407f8075024a112423f8481001e08d45838b090d66063211ad04d003a17642a68345187e0e1c11792b9254a1b7c075823512c62794120805b02d23c2a120c01d209a258c4b78b6e846b08d41208ae6824b007424e8101000e01d420989310ad2136426b81b903aa0cdc007887b124a1ac40c681250df22ccc520800281ff24c400383d7084e0d4c609847701fe3a6c0ea8017002a035c1b940758ad201d44728f8d024b0074826856916762bac5288383168903fe2138f32805f0ccc07f809f05da03041eb854d0f161eac01781252186139c7b1801d209a422c71b88c5185a305439c8731129e37044ed897d128d139e8618c2d1006139c5a248038d7a30cc1bf863a89cf00748268349068e38dc0808c150d1e1a64273846706fe258c5b4863d12de035415146d7803a41341a48347118608ec2f1880289cf0074826834901820404482886122723c4cb18896f096a03544e48630824b139c1a2880f0826109c4728b10805f15340178413260a109c2cf812511ca139c1a28b10824b19e4a86834508c236cc1f986b1026a19ca017c54d1256203c01780cd06e60de41a9835506ae1b5c41a8a00805f30b471b8c150a9a18c428085bd13220d0c1a2950d174227c44e48125005e37ba4f8c2fb08ce050c00789050d62169442b8bc51721272600e904d06920d1c6e08b69157e0a8c2849574932300748268c2d1c6e305484588c51f3a258c4a78b69139a276c2898fb90e5225f60759066925719e4407d0c909cf413400e91372116139c5a28a41185a51bc47288e12ac64eaa273c01d209a422c89b8f9512c627344628edd182a18b435e84e72206026c28947ab99760cca3c5c1010a9a32ec00e8b4714aa12745ee8b5b0c5a239401f95630dbe0b842df8b891e5a18064f38f0a866703fc04f81010c020ccc59e8e3301821e2a199c0c102021274199878b926e32fc94e854a866741347918569120e050c234878b16762d143298c2d1ab60ccc0b08aae8f1700743728b3314821652372d04d028638e4730418d960e063458446018826109c21e856911ca2ed4a6192b48bbb03342b4862e8707403c36f83830bb903fe49d80fe89f3007460a8fd284fb2384106c27d11c903fe1eb892b199a25f430d86010f161b9473385c70baa190c0f093970e4601c407f84cd0af2203c67986eb025a083443684f91dca0d9e00c928a841b0d9c1b792ef1dde14fc3d187ab041a035a07fc3d7199a25f430d8e6703c2190c391867901821f7c31780cd025a06cc4b880ff1f5d18061eb86e5199a25f430d81e10c861c8c73385d500e224ac060842709b211d40078601209622dc46d87df084e0f5c844822d0e22332a4bec643260a24ac0f080c107ae18848dd878b0d5a521c06d897c930b3d3c8bd8b06925724acaa4497d86a60de409695a12746103a0b1c3f107f2058c7f0492b87ae1b5436c86e5001d1db6213847305823682372c64303c2188471d91ba84fb007460a946f1fa5027e00e904d05da03041eb849d15b209f457f892b130a027c0038b0113221ac4481890702861b947dd896119111b9600e904d11ca107447082e1082628b43178c2d28de25840668f4b17120de44828b69041e3e7a04fcaf5132200743b6827d15fe26144728a2d093a1ac44be86510ca62c0404f86e4932355243b649858eda19e437d492b81822b643dd87c50f9626423b6c27d15fe127400e8af7145a04042ca8af5000e2c046008a6c84fb0f5c65d8af5125632ac0668d5b15ee190c13e42ed893a0bb41dd898515ee2724600876d15ea001c5808a6d19762bfa3b6c2ed0776261457b876d07ae19ec31789f115fe033465549f19aea45724e4c2ed077610f457f898508262ea4472499195f212d457d498592760bb41dd864304fa2bfc4ab8b0107ae0784a9386b12376366461884d892af0f5c4ab497d92660f5c0f08d0d08fe136420993050c36365c7e049579266078479a95268edb0bb41dd80c106ae13841a99203068628b42a6895712fa1db457b497d803a255c17683bb06ae28b41eb810103c2190c310893b2a4e46ec71d92d90b2a2bd24abc2ed07762bfc495c0c112561f645de492b86862bec462872912561f7c57c492b86a6233c394873115f214bc57e476d803a1a3c31690f7207e238447285bf05c253c2176c01d01820bb43b68ae315b228a4080892b15da001c57089390b2a2baa49cc43d125a3ac2495c0c106a6325456d476d86ae0d4c46880c107ae0784321876d08264c1421d843d06ce2bac0968f9922c62b8434e95b28edb18841a983d70eda1e2e32181e1127646ec8eb8e3b09b23434a1981b50dd51db64c2835684fb07841eb893904f90bb606083d70f1624ac176876d15d632ac1b8929d019a08840398cbb018225f44ab85cf0baa2b8c49c8e668edb0bb449580c115ca2b6408089910eda238402c8b7f22522b6a4c8c01d14522642176c78b07ae0bb41b949918b2a2b824c2c643200618848eb833725b10bb606b80cd018224ac3c583d706e256841168a0105da25f45c2900319762b8c575802d19e925f6570895722ba18bc5718aeb0cf239324abcd5b15c124ae3c583d706e20dcc111822b01ae560439f8ec28f6f) (ReplayFast.packedGroup 6 0x12040078619125e3434391872110f6001c59b88bd27c612cc77c8b5322ba03341458f10a077036c7058bc8a04f0f0c71a8c2d0c5a258c5c388df0286241465584a88d07161c34186509c5b0f2430f86191ff2435a25bc4b71c59409626a88ab09b11a4e3de8d4722ae2f32054c6930151404627d907b12c5402e4a389e0a00f55c492944058e8e1d1406b8404870f02b41c34ffd830a1c92783c817214622f2131c26104c63c1c18f8f189fe704dc7f7c0d5129225d2319c025004218ca7f4c97313b53f9694e8efc96fb2df40074fdf815e058409e4fd58df2071c2ca489f913e54744b34fd3883a2a427e2c67b1add07ae0be81ea855323143fd87fd069616342c382a91a413f061178ffa82a305442054fbd8a22410a7dcc4fb028627c210dc24b04353e8e2b48d6e9f3b3e740e54c45988a3e8a7d8c94f13d53e8e4b193d49f3b25744c64f9b815a00ca7b7ce43240115de18b85769ed707f412f4f65890e3c621dfc043077d3d6e00c854311aa4e021aac091091651720d0c35503413d2e42491d09e8b05e480b4f3fa51e2a92617cbd3185d3ce6593902516813cd61e7835d04a64d6a6d3c7e50c3a160a6d1ce6b0755366e4af89ac943b150430b8580926b38d459e457b8e7a369a08dc0df02362874570411b81be1884321857b166a18ec31e87df0d62149c2bc85810a02046c6d1457b81be1f2c51e854d020218f42938a190c761ac4aa48b17078215ec4978935167a2cec8be8e3528de37345c58ca9170e256c5bf890512aa00c481c457b8c42190c391871b023619e46cd857a8b271f942c94f338fb221d404e934887c32c5c1eb8b3b167a0f8457a802f1d7f2c942878ae1077607841eb8a3d0c5a38dc3188679013603343588f591d7e037c30c861f130a4c1486b838f0f590f8658b81e106f639d41f08b250a1e18b433c8631019a3d6406f80f50c76003c35886191d7d0f8658b81e1195a190c8dd86b10cf230b44b090f7120e050c47283e119113cb6a9f90b8971b503c30c861f171a003a78fc85722113abe3a0873b1d5d002e2648eab00153c0e1a9910e9e03025404885f49ddf033c0334167830a11141b9412b93b6266c121410f83ae42ac095408f821e04444b18167011d3b9665589b89dbb1ac43398f229d7327644ed435b836a420a07cc35b01f139c673885909d6327744dc4eaf8e7e39ac7424ead812a21ec4294ea5843a51aa74dc4872bda314a40fc7431102207a73fd0ab019539c64d989f09167541c92c88b30c4533be1268cee9cd323643d84e67968a19347c68cd7172a21d4732c527026115fe2bf93fa814712340514e61972a2d12726c73d227a1dfa71ece3d167d39061a9912c9c7b361c5674e3b895a0b645234e3388260fc2706d205160d382e39f874101ad37be46c95b682bf08a41e5815f23f137b67cd8b4e9bd347dc8da4dc180b2238a179cb4f273e2d5210dc2c3043508860a582f3044208941e680d71cd60a2c9004db7926211f44924da1905620a44dc4d99844642226cbc1c5037e49044dc4d75a2fa37344dc4d57a1be18f263fc8cb190e08a4635946d18fe1c826a0c2b900e534ee0758469928e276a1dccb3719ce2c921c4c23901d20ee41c5838908d2119c1a38349154a18f2690c9fd137134062878bcf0ebe0b7c6304ce392c626e21c5c0e907720e2a04dd04d0135007600e9006999700747ef4cc9803a46c24ead04d003a2752661d04d003a3322366d04d003a1b322cac01d0b292a26826801d1511189600e86249983413400e8d208e1b413400e870c997700748268f02995700748268e709913413400e8c88971700748268b8a8c1f413400e860e800700740014ca9a09a00747f242a3a09a0a8a537c01d14dd08ee826801d04751fce826801d0fe5159e00e904d0acd328e826801d2195138e826801d09c50ade00e82b698c300749a341eda09a00740f64c43a09a00747d84c31a09a00746f44c2f803a4dd2019c01d00652fc68268f38976b00747b54ba1a09a34ea334c01d0cd12e4600e91229033413440c4b89a09a355a5c3d04d003a44ba5c2c01d209a56fa196c01d209a0cb25bfc01d209a4b1a5b7c01d209a4bb25b4c01d209a4e7255fd04d003a3d1255ed04d21a92aee826801d22712ae600e92ba956f413400e907c948f00745234ab1803a41348ee4aafa09a2afa556d04d2381019e826801d00cd110600e904d08812a4e8268a92955300748269094951f00745474aa5803a2aea550c01d21192a7600e8f6e953341347dc4a95a09a00747f74a91803a41347a54a8da09a00747ea4a5fa09a2aba52cd04d003a3ef2501d04d1fd125268268948928741344a14947a09a251a4fed04d170d27c6826801d16d1276e826801d1b81258e00e904d12c5253e826801d129d2576826801d12b9020e826801d0105253600e894c92bf00744af405f803a017a4adc01d12b5272600e8b889373007468049b1803a2ada175c2eb163121163e388449323109c4dc497d988623822fdc6790446238441085fb00b1255e82689b0927357e47b28ae48bf708040ff85fa901f33a4407492b901e00d601a88e0901f2d34b0e8a1b0ec517ee82485fa8f5722f49ac83408f17190cb0d40f9875603e41d344e791ae21bc7fe4383803a4134298860e866710cc84f854a85db28ac5974241a9ca2d5211ac7e50af1)) (q (ReplayFast.packedGroup 6 0x237433c86fb0ad107961e483511ff213540f281a5012236fc1d288d91ed5046e65c9304803b05a41d8811b15ea0edc1de83bb162e2b2c570802f03c22c9409f833f1d8209dc9828b350c3e32e43e4801d1679046e1a8879b07c22cd408d83c5092e2b8208dc11b1595125e19c82be8237046c592879b02d207841f08b3506a212945838a3d1e422cf4616850b2ac6258449d8e2d092e258c4a789b9141e106c47288e30cf2418c39086b119ce219c481449794ee050c59b86b10e761f4c9ed8f4b092d046e0b4879b07c22cd41d8861503c21bec08d8679174e3d621f0c79b02d20f841e28ae112760cfc7168e4b167a00743dd87bd117e31e459b401d95c20cfc0b4893b094a2c1c1d88a3d00fa386445f88bd164a1f6c410850b003a2cda03ec85700f90f863cd88dd02d22b2c6528f21093a24ec1f04ca595961e6c24e837b094a2c1c13380c1078e2c944de850f0c5a53dc1b1898c8f3723742528b0702d20ec451e8b1707820f0c20c8ae115961e6c59a8593164a143c3e4862d29ee34e434b8b3919b222947948d008f3708a47218d11209a1542252c169076212943cd8b350452396458b83b707862bd4565904d0fc235a23cdc169094a0ec43cd8acb07860ef458b8af5084e11c449d8ca48f3705a4252879b15ea0edc7748b168f3704040b484a504ce1bb41d88a3d1df62c5c2c98b250a1e1f2431694f70d2e45f44e4879a9df705a42528ee983c2109c76044a595c20f141e083bb15962c5c82c8af482d32ccc873816915c20eec57a835116660ec446e8373019a04620b4c3b111ba15a40b48b350452129457a83b7077a2c5c565904d11ca2384209882120a202643bf44a582d22cd411488dd0ad233eca904169876223743a781690f761f243de8b25166e129457a83510eaa39149a0933b11b2094c85b81b120fa4ae47e1808d001e0dcc94f8efb088d12961db83bd162e03045654169966623742b48a3d02d242fc470882d11ca108425287538c5a017c28789eb1e1505a646e8569162e2384416882f16664a5c59c88dd0ad228f4472862d0ea6143c59280c115960ef457a88a51f162cdc59e909b2b3e3f746228b8b02d21bfa708c7292b3e2e2a6dec33f1db106463f18229209a35a40c84a3981d62a9251bc45513e10e1682a8347070926561ec87e327d124760b68b9090473d14204475d893a24a446b875b1dd21d744908d0f12523ba459988d72a964bac56587ab8cf2361a3aec9291dd22ccc24e875b11ae028c48e85f323260d449758f570cf22cd46c38acb079a23cc45b87ab0fca3844316475b91ae447c85a80a28eab1f2c3de8ae1114a2cda10cc8e305be28f44a689751392279c4dc89dd10421bb446e82190eba1d3c411875b0eaa18c451c88c503e602c463089fd138e28dc59b886d14862c943ec8621116e24bc49d8b3d204e2c5a10cc2df04311d7651e88e305be1d7410cc95f1992265410c81f31b791cd639a8946a13f1ef459a43978eba0e5a3abc5090eae2abc462509996aa001c59b5095833e18ea4e3c63129ee0352477cc2d12c651bc4dc476fabf614ea236c46d12ba271a2b2c8750e761f5446a8eab000e4dec3d795f725a6093429f81a70ede234405f91270a7e1f5439d8b5f045242642808d930aca0ddc47780610e3a15a4316476f91aa1f5439d87af0a7e1dba848c83125a542364188d54a107569c163507d874233da83cc8d9089211ec23c890510ae4b4a65ec73b044632f43bd8501104218c447180cd08260682152c3d5054941de43688ba9f2b3f747ca8c888dcb3f743725075867e135c6059207034e20c2237c08308dd056633f86510b0e0562838cfbb0106283443587c30a621e5446281f709c604aa154c8c5069a0aa21ccc3991a19056633f8e5102b2045262bc72918ae09ac095506d91aa3552005c74311aa002a501ce390dee23844728a030b762ae2745c35117d9260e3938982995f235c7458caea0d7556485a4bab89161224007887b106e41b45d585f920d6206a836c837118e205c835c3fb11ed3d5e42389211eae1f843d543339bbe21d460b8a7f0bfa028a013c43306a6152c199946d02f607fc0134013a5d6001c009843306a6353c2a588f3066651b41ec95a086231f4c7be887511aa0c42447c3fd111d419e47088e51b9a0b844efc5bf199126363428a3d0d2e272232dc4550cb612aa44bc7d713bd10e630c861f127629c49828c0b034e077c21c456f9d1e21cc45b906d0ade01cc2cc86028603418c4b182fb0b8220ac3428a3d0d3225344c689f311be1a3c46e85690cf232a444b86d3125e343431d902909560c042575029837240a408087f0a0c71a1434c8a3d1b411a9e39d887910da1a9a7cecd130652107c22c8f9d095d222e5c389b913922414655898b1115417e11c8c9e9f0f0f147c3505983c20f342138471127613623becacb21c62c1a152c22925521df41ab851700920cfc152504d9c164e0a824c43b1d1d40f64978337112a42e225bc47708fe120423e84b7161a003c57d81df097e18641a2910d18d63a3c94644b788fe120400786191a1a24bc39084b71df311fc240800f0966018488644b7925e12dc6058ae6896f001c23f8481001e18644978d0d0e4221ec25b904308fa2bec23b8ef90baa40f2821c8cb1e2140f61dd8b0d068a1124356818506e60f5c3144ef988fe) (q (ReplayFast.packedGroup 6 0x2c5c15e8af5076e343417d80b908e61ac451e86390c7603b418e8b0700d22cdc15b834714710c76225831c857b24bc15e45cf85821cf472442bd9a1a11cc15e45b3879a309406e91748ae7285448344b391721c2c45d431d868a106470a8f1d07e208bcaa0423186b22db4082cf45082102e6082844901722454246848915ea2c1c1a28231164a1884043809d15c251d459b423188e6041405c8915063a2cd42448b07091a2bd403e8b17076e0c4c17d84490d6228f42a687c917e6408c07680eb096608c457087db077108c603e8b17076e2c1c5f980eb01da239c70a86ed147a08c44fe8989199a2cec20c8e47039612aa259d023117220841c289472286276a18ec07d162e123457a8489160e0c74189906d166e299457087e1117220844238d63167511fe31087df117d11ce7318b3d10fa3432211c6210fbe22da1c8c7c526461cc4acf8ddb17c636d40cf8c8880ab0b0415d8055001e166493b894a85031ff43ff87370b661794758858e839b173c140414188e61eb2082cd0d017348cc59e407d9276185400e807d167a392c57a80b915c2041459b87c5047205040e686b11a1a21f419b8773200608366bb8aca839b249417c8857183e2ce20a0c44908ee30fc5834105817224ec03e8b3d1c9618547a6887511aa0e445258113020a0cdc68690b9097212cc25f83710e4210b433c8d550069041603e8b3d0722044c7a68b3910ea24ec30a88bf0fb21f4c5928b350e560412089c93b0c32187c007930503d211fc19b902a817301f459e889f127601f459e80f7164a0cfc30a8783057e2cd4394810510de02e43b9861903f2101a082cb3500b233c205cc615127601f459e80f7164a1f0c3c182bf166a1ca41ea833f10de410ca07877318e20dc203ec93b0c2a02e457a8e2d020a0cfc03e940f117e1dcc3ed84071d822cdc22481df17c63a3c59c41058c2a007405c8af5028238b43768ae107c22b2c026820d166e108c59a91bf185a558c2de8b250fbe044c08286310a0215f480c95151671041606681051bea18f49828527193a146c3c54113879212742b9896313120734088811301be03347428df51d864c122dec0430a62138c2b9c8650ae62412211c20d166e185405c8af507c22b2c5708a9b26c628f48df82b3aac623ba106c61501722bd41f08acb15c200740a0849d0dda28f43c1820d166a0acc8df8c2d2ac651bc1cb95c519d223bc5bf836319110e5e51e821904220e5c4ea872d173d0ace1f08acb15c228f4287850b0c6253dc52180cf13ca279c55e89c919e20b7c3b1420d81722bd446c861507c22b2c570814107920d443e9873b171e083c1068b251f823742106c73b079241e476190d6828338b41e4893b0f76050457087cf0f8a1f2c5928b37166a1cec46c8ec3122242440a3c47b21ad050619f8be518f22cdc15f909e81730dec49d80b910ae240c4828b750d6211245838427080e2b840a087c5041a2cdc44a90471061050649d86150172215c482844916ea2c1c213840715c2240c3588147028223840ec82b31ad5101e19f8e96841b1eec21383531276185446e8ae10f9e1f143e58b25166e2cd4017862110621cec02681d91d861dec12487210d5a088c045840a828f02e442b8b75160e109c30a8905089224ec03e8ae10282051c0ec8acb07ae136203ec3d500f9051e30a80b910ae241423389030d622dd471b893b093a051c59286210282076439086790419050643988310281051e0219041093a329416d8818817338dc1bd893b0c2a007424e8a3d080e051c3b9900315961df41ef80b90c0a1884592804908722b840218f7f084620845c6838f03722a1c088442391c2238c2de817117220b7465c40b98c2a101c3b990030efa0d4c1ef8acb1276127445f940f1042238447180b9166a39643e9883515c2050659b8ddb167102e60b88a3d197a083c16e8b910846347c4e088c30e5e1cb44c089fd028203849f880b8997b05c451e8bcd0ece2cdc2de87d90fb62e445928ae119730b6454f477388264c14471861f1042503a0a3c37b127628f4192833d067e0cdc5708773164a051c6528acb1d7e2cd465c8b3707724b243074cb98fa6388445b825d109235544659580994b040454f80e90efa083c90f8353084e4fc20a3c33f0ee6013c19b833d1276186430f800f260a01cc0ec90e10efa051c23a8c3a930b20b44e44773880e0dec017877d07be2b2c310833f15c224ec51e8773116e1f641c48b368ee70dec0178acb067e2b8419e8615093a28f441088e111c619e40b8877300e63a3c63585af16722cd45c8821519d11dce3108a3f0d6235da203c37b1276185400e87bb17ca0cfc19b8ae10f9e1f143e58b25166e2cd40178621177a1cec02688b71d862a1c1248c6b106a4c144c28cbd0ee6022c74484b9080d2f963dd893b117e39e47279305164a400c3e7804908722b82499c0dd26bd227e59b85b991aa24cc2dc8be5113e3c42525c8d51266410c2dc8be5113f2224007479b87aa227a30acccd1675129615f8ae0892f237451e8b330ad2280a1f0c4a5092e12941f083c911ba19e42b481e11e422cf449d8e2d27b648cc26c44a5803a0f84592850b15c21f3c51e841321ce238c4728b330cf21a647908b3d185a258410c8e2d27b6571435888ef129e240c673882b297d0f861f08cfb07c2125e525862e87c3) (ReplayFast.packedGroup 6 0x11dc17c80ff0d6208320dcc3e115ea2c1c1a281b916760114599903f004e28f42b491110c5a238487b841b13bd125e213835306ee0dcc1ea822c88db06e459e804516662cec24e8a3d0ad23c8c50143e183722cec24e804507c20dec013849d18a90bd605689428373009c2af8b38804f06e425280450fd20bd449b8027160e11b457a8573068a2b2c54383bd1e9e2cf46d78c1688db129421e87bb00ee2b843e58cbf16690f8659e8f23092d0bd60228b3b037212943dd8b3305ea1cec91142f5808a2cec3f483e0837301143f482f503722cec1f0c569098906e617a8b35008a1cac599843d07c23ecc1078761126e20846a788fb167a3c8c33c8c330df211240dc8c2887c32bd417a8b35008a1cac3f4802716ce2c1a17ac46d15ea14b459e83e116763ecc971892d05e90f862368af50a5a2cf41ba822f06022cdc46b847d06a20f240228c1f10ae0afc6db83e111f114b60228b330d7a11b457a944b12062cdc42b87d30e762364251cbe90f5d11b62368cbf167511b60228b33147a0074054846d1cb22c1c1a28f6320e60d142fd446d808a2ccc00e80a9147a41cc2368b07068a3d8c2fd446d86f611b4592802f150e2b2c5708045003a2ccc36f8bff1aee286479184771e060a9c2bb84a31ec62f9c8408eb90a75128e2938b25147a0d2436b88571bfa3cfc59b446d95c201143f48b3320e611b44618803068a179459e8b07044608ac23b8f030bba0b1c2518a7b166d11b60228b330dbe0074054837b093a28f47b185fb160e17745658bff150e35dc5ce852d21021af423645dd884e0d4c46e804507ae17741b945fb8dbe40fc2de81ec8bcb0dec1a18345160e109c844837715962a1c9ab45bd905640da2b9c7bb005e2c943e787c915c22cd413b9051045240ea013c937004e31b2252cb370f7a1f142528b348abf10f46f9455b87920d441d3428185560a02269c04518662cca24fc0451e8e2cca1cbc363171500560bc801486ab06bc1aa430189a62c5c1808b07090e0d6402288d5072e127c3588b330ad218ec6c380df2c222b2a180c045093e2cec18084d391aa0e5c358847d1afa303224fc045072e127c58b847d125a32bc0d48c28893f127c259c929182d127e1cb86b1090e1d72146c8d5051a368a1cbcddf01ca2c1c1cb847d26890e5e0228b3b06032c5c15ec56918390a3646a874526ce150c3dc40e590ea31da05cc1bb01ca043204bc19d186101f60cd9094808b02e403e8b17008a2bd430a801d012e2cf449788d70c7e139c5838b390832238c4158dcd183a26344d4828d1a4a12ac224844f124a0c0443a8b370e621f145f5428d8c2a01f458b804515ea373404b8b3d11ae18fc5838c1d125e139c59c801d0832238c415898d131619e405c86ed2052286431d81930601025e04b8b390c2a01f458b8a3d043330b471a8107a06632a204bc097166a20d439e8c850c2a01f458b804515ea373404b8b35020e2cdc41a873d003a1bb451e8ae10f8a3134a378c2d1c6a23bc7ce841f065236342de8219164a09fc3ef810b1aca1de2083c8350e7a236443687d3114a04c4353861f17c1025e30a801d00fa011457a8b170dda28f46e6912b020e2cf48be8d75185a38d45c3828d057a32a44838905166e0c2c59c8cab11161d544528ae11f0e025a083c07d008a2bd430a874f01722c5c49788d70c7e041c583829180b2358a083c8d7020e248a146ce351715025e57087cb164a185403e801d22562c5c6e686ed147a1e0c1238b3d126a45f461682bd028657141cb888a808b185403e8b17008a115c1db86ed147a37344828c8b186e025c20f8e3728de0af444580eb861645c204bc4ab11c612a44728d47131a2ab2022cb3d051a2c9404b8605125e02e451e80451ae62cda022c53119c21f0c3078e551a36156c2af80eb0a0601144a18952812f0a345928b3d199a2cec497807d162e0edc05c8a3d012e2c1c034863f166e338429887c30c1e437c570872918fe2cd2146cb3d199a2cec497807d162e0edc1bd80b90c42025c583835300d218fc59b88c7093e19e4703862d0c5e23944708501019a104c410828b06ee17ec1488cad07ba0a3426942918c421c4c0c0829100e63b0c116449f8a9a01f458b83b706f602e43768a3d0e361c8432181b915962a1c8628d77019e18f450c81110a6e1aa44628347155e250c4fa89530da6011c11c8052812f106460e844b095619e404b44738a620ee64b1916906590ade0de8b06848f18844978f32817301f458b86b108e60adc59e861501722cdc1238b3522fa38d40a182bd947a373447742478c72322c2938af511b204c205cc24700fa2c5c15b8b3d156a02e423986b10ae6320471a8db518d22c1c0a18b3906b20af4133953d07722cd43ef883509650ee6358861500fa2c5c15b8b3d18d238d40a18963147a44d46ba42bd810626b41238ae10fca185400e807d162e0adc59e86b1147a0f2c2c98acb19022c1c0af8b3522fa0cac84b8b8a848f0adc59e86b100fa2c5c30a8b2519162bd46408b0706b2240c0a18e35017211cc1dc87832682236457087cf048e2b2c1e681e70bb217f44a78131141e2cd49188866848f1f3c15b8b3d0d6201f458b8615003a322c57a88d90f06240c0a18e35120e11cc37680431fda0cb44ed894f0a4e266c5078131048e219c59a849f1a710ade6668b3b00fa)))) (q (q (ReplayFast.packedGroup 6 0x22bc255841702da23141f3834d128e163432c86570d721ad468f8ce282db1cac504895b0c0e20942c3886b0ff5056e4e4923e808b49344ad40278e96346200ec24303ea00144a2400b804e2c5c0228b33055a2b2c0e383c3001628f4827816d08b2007459d8c471b1a258c1958e39200a26e200ec027001605b450a8449055a056c5838e0d184a00744818857014a0d9446388d9166e36d459c943904190d96224815b160e30947068433004e002c50a82ad06a634fc1d783cb1cda0c5c12f80dd184a45d45d695a1058e1cec106401d803a002a0b6c0451666009c58b800b209e0ab4565815b120e241461b836502da2cea1b2c027162e011459981c70786002c51e91c5083e12b4181832b970a0c06927853482db009c58b80451666071c1e188dd095a12ac1818cab05b2269c4e089e5084a016c0b681710dfe1834659832a857b02c41c342ad804e0ab40058a1509a50ab61568b3b004e2c5c005804509422cca156c3cd02b62c1c1a9843306e603346a8930e84030d4485488090c9505a62288aad094e30d44e482d11fcd056e0138b17093e002a00ec0451e49004e22891c31901002e0228027162e004c59d82bd00162cd40098b3b167a007446b80451666009c58b8b07090e056c565856911ca361c20986b11396314c63b82ad01ba2eb40d08e2e82b7007459e80131676011415b8119882615a4472401d95ea004c59d801d00162cd40228027162e28f42b48dcd183a23944708b070826107c1a98119019a0dcc1bb822907ba040431685bf1372256c4b980d5016202b450c8aa88233011408c8b328027002c59a80451666009c58b8a3d00262c1c0b48413215216bc2a5800b166a004c583816921520c0459e836510a208040228b33004e2c5c2ee8acb038e0f0c0ad45dd8e821cec4638e0b1cd60f347b7415b967a002c59a801302d2104c013815b162d0c060058b3500262c1c0b490a90b5e104c59e80451666009c58b8a3d06022b2c1e181c7077e2bd40adc4ab0892056a180cb3d00162cd40098b0702d20d948548851040216bc20980451666009c58b8a3d0602152e57a83b7077f0d142258bf307e20fcc25584a905a202cc6cb430191ae0c041e694730e22031406b8f6e86cb42a4428873f0a321dfc3bc822915c20d945658027162e17743e98df915e90d960138b170e7e214428c877f04522b843bc87bb041e13840228b33147a071c7048ec30fa619e45928b37115e1bfc1df8dd1046618245444201919e0d5c1b28e1282d336e459e401380162cd422f8b3c8017002c0228b33004e2c5c0098acb038e0f0c59e8a3d167615a46e68d8d11c217ec3a9400b804e2c5c0098acb00160d441a98af511ce2c1a005c0451666009c58b80131596071c1e18b3d0016104c21984ab160e11242258af502b7235c0138b170eba1ac488f400b967a009c022815b0f761ef43e58b3715c224a418088d510ea049c6ef8c1723264bac2a5800b1dc63c040bd8dd90921056e59e815b1042353a0adcb3d008a24a46a792eb0a9620dca368b39041e3712009c04516662cf4100815b11d62cec0b48b071252004a15bc35311ae0f34243880918a6405c1d441698402056c0228b3302d223ac59d8027162e2cf451e82b70bba2bd215bc3b7068a112c5f984ab09520fcc1f88385038a02cc16889a31a62365a0b4c15b0402011459e80270f7a2cdc43a830111aa238c59d89291bbe305c0098ee31e0212420adcb3d008a20840ad87bd0eb21d4459b830115ea231431683450cf20adc2b4415b967a20841008045004e2c5c0b4872711861ca4395815b21ea2cdc59c86790ad20c040de8af5102e2c1c15392e48bf720842d7882d167642a46a7416982d201145998027162e08040808b3d147a3cac46283430bf62bd41a28271068e2c1c30784530c2a18140e290cf0d2253dc37f850912862a4a30ac821105e2cec2198d4e8c1f3cac2558d47038a18164ad8ca312e6271a2fdc3cd06022cdc46b804516663cac0138b17147a2fac2f285fb08920ea41d380df045e18ec78f939e8bf712a46a390ff1372258c17f8303273d17960df807d095517760138b17008a24a4009875b0d621d720b4c0451666009c58b8101167a28f41d88169076e2cec57a8301166e1ca42f28f2b0c5a18bc462850f219202c42198b070bba25bc4f280d5038a3c2a2f2cb3d008a05a459d88210cf235322eec40319b21792100cb3d004e2c5c20985dd167608041db83c115ea2b841a883012a42505c59b820f019a1ef45e688211aa223f2100c5dd1676104c59e82010cf248f22f2c509174108060228b3321de3cac0138b170bba040459e8a3d0c5a143c2848b250402291c4ad89b912e618bc06a8cd9015a2e845f9872915ea0c0459b4201804e2c5c2ee8b3b08262cf420a82e1174e2c1c1a982cf0e9e45d4a0b95a1243a2b841168e0d14c20804a048b371112150486c45dd808a3d9c3168101008a2ccc0138b1711c2107c51e8421105a256c4b988dd0a12177400080d502311776470882d21ee1fcc31745739ade3c2c01884a704fd14b6135886918b5049e3a38126894b24845d88b9288db21bc49488371a9e2eac49092d1086e231c5d88efc839b21bc4948921124a22f44639559039a188a1f0c92d239e23546278ede841b015486841b986123222013c1b907c22bd40138b3908da) (ReplayFast.packedGroup 6 0x736310892f0c861c9438d81dd1a1a3a3c9ac419380aa005c035812396362264578411d85ae0d142838345183a29d45a641058fca012c321921481cb001c005810501ca582407988c30e52291407ecbdf185d03ce88580f31609039607e810115f22bc45bd8aef15e61ca42558531118a03946708e2303260d3436282ff00650416003800b01fa04040828aff145a1652082c3b70cbd03f697a80fd15f228b45788b7b15de2b0c57987292c1212ac29880e5118a33840c981091c463364362834d18ae34b44d840fd81fa29149ee8b0b0d8a0d1461740fd8e52231453e83450702338458240e599ce03ca03dc06b10de24bc00b86db142618647ec891f119601ec38d872101ca1924437892f0db6247c46588c700d6005c7ec8a1303ba04740918eff1d1e3bf438985a301950396049864301fa078ca6c925b1f12032c2d1853d0c0501ee437806b002e24bc36d8fd9123e231cad188cb23b61864509809300aa01ec0c2818102f6061c3918a9701ca180c0828cad0a7a0e1a082c187030a1924a0b913e81cb186436d892f00d6005c7ec91db10de247c463807b02f6232c0c3840f152e061450980950126168c40680cb117a22dc78380fd051e3e0203dc86f000e1ab42e38efc80d724bc072848110de3c4448d85b9096e07e4082825b0cf2552403d861908ee01540359043002e001c1038e070399096e30c871b147e15ba103d0490985073622492bd0c5e03340e684b11516083c68493e2839b2c2c5678af91e7a2b92082c07b01ca16e425b81f90c3221bc4978f11123601543f388b7117e3a3c25c90ad147d01ee07285b9096e07e430c886f125e3c4448d80f7067e01ec74781df147e1c8c77c8ebb0c910396497886f1e22231c17c90b90e1e0cdc26d80e508763bf2072c92f10de42e417c870f024a1b6c35880550b72005c00380e5107220342d48295003209841ed80f7122d039619b86b1125e527445c86210fce0f6c48b405590de20d40e6892f01ca015417c90b90dba044ca4e405590de073449780e500aa1cf441a88150846513c17140e5839a24bc39e886f106a20540728007271a18648d281052762003c24582e2820b0734497886f106a039439e8815000e108c08280170b0a192c49280510d62096c3f0800700161944a158ce7274107360e68055040d09561768b4480ab03944378835004e1cf440a80551825081e0e6846d0e7a21bc41a88150b0a1d3c003800b0fd215a43288c151f1a07bc17541cd8e7a21bc41a881501ca001c12d87df04aa1cf44378835102a001c072825b0fbe4404103858500160c641ff830f293a07345cb8569046207fa12dc8350e7a096a103c73d10de20d440a80e5000e081c3ef825b8ef6316480c42078e7a21bc41a881522020394103949d04ab09bca27877e840f21bc39e8835102a4404080858501ca4e34494820684631acc9f54207800e002c2b481ff1f1a080e3168025000507fe003800b0ad219420f7d0670c59041646a81310fa6401a072c8351d91005e49784e6802b0414243835911ae001c00a809101ca0ebc12a831704b61024208857502f2005a072c015000e025424382310636360c63b401586b2001c243801501ca102c20988d701be04140058dc11b5618fc5a240e586b2001c243801501ca1d740ff901700de05dca2440e5a8ba1dcc411401583de0d6424388d7075e001c07282070406005420881af18ee2244486420791ae18fc1ac8487075e001c005945d04be04d443a8c770d621d42072c8d706b2121c1d780e511a6081c12f879d0e8a1e9464b8c77256617cc0fece992a7a22ea072c8d706b2121c1d7822f020a001c00580e504be080c00a8411035e18fc63b88571c0a4af43c88b530d3e2d02072c359090e001c24a945d019207f4163840902f2005c1aa80e48dcf186c2be41fd890e235c1ac83a900da0f348fe8bac820b121c1ac88d7020a0ebc0fe8e6d1396314c18b8e890a6a1b9c12f873b1baa1dfc27880c88dcf04140f744018e6204520fec359090e235c08283af03fa080c18b840128b907f61ac8487082205e40828c6b03de235c31f8359090e0ebc0fe86e7063e3c0463b41fd91ae0d642438411075e001c3a081fd002a06bc69e877a8dcf235c12f887502621f4c63b85fd26e24aca0f7c8d706b2352a082c48706b2001c0f78105081107be373848706b2235c0038773063631dc0f78f008ee75174163806d202d1d769d280148dcf001c46b86e68eab35c45a24753800e002c3a8c5690ca500562048015082105461b081508e27205c02a88148e17235c89d46d791ae0d648fb8c53139605dc160837304be0f3474d46b990d21aa64a78a0e8c9724bc796863e8c2b24bc390460f87862b5a304cb4501f63c2200dcad51642001c005801b168a3e3499e401b800e002c47f837b15aa1bb4497860909ce2d4c5ab860f0c42192c30a808710f6006a325c92f091e235c88b461587c62bfa307c731165e56643e18d1504d6451c838460990ea0f8a303c62d0c5e034c651435d84a623641ae873b1ff517ee55f86588b0f001c0054405919e10122a5c749251514d60ff95e889a72abc4ad44a79b762b1a24fc67b16310ab646782ac884b17542e3881a870f03f40654365930226e2195cfa716810ab63a4880b0116103a106d07b1f7107d62c685871a4105b63958f31038e)) (q (ReplayFast.packedGroup 6 0x1d0c8ea40c79b5a031a0c8c3d9032107fe43a906c83fb210437041f98e82189a01ec003007907be2768d9280d701ac00a41ed8cde002a0d4c673001503c633b800a818f24a4486875a80f722ec45b83371279015603980d928a20fd41164027853e0f6c0244017a09e050c4b140038fd221bc02a8017018e01ac03d80f1004e001c2b4849d001618cc0018b4516a6095444e813c8007000c59f8b410f7a1ca4472862d118a1064210841f0a1214444dc8beb1302277405bc591016d000e7ea8f3b0d6a35bc472862d0842107c288800302b7056c6d84027800e002c47f92bd18e6009c5a28b4d1f1a2d4c3a98aeb19b62e545ef8fbd219e3f441e085370881009e95e8c730ad21fa40f7802716821acc7ea4027a57a15a4472841f0842104c6398c1d11c220b439489b9118a26041a180b70b0a205440d874b0e9256841bb80d7004d02de3288657033202da09ec0071f1a006c9e54027804e2d147c68fac804f1fa40d48a41167e2b343de872911ca30744708421083e2c2441689b917d6451c013898113ba2814055813d00a2164432b41a98d66361c5128acf02a71ca40a940518a6e0144031419596822d4c33f95e48233056c37f40f190de03c403d8b7703524174527800d004e23543a181770fb6097463b822f0f760f7c2c280c7002e01ac02a8007001604645288b45169a3e345978aeb0782194432c919d1b023d7434081951fa20d9409e41a980f603c4006886f004e2ddc3a188d5002e001c3cf89410fb23bdc79b853f176e469493c8361124e0b142e181fd19e606a414482871b4e191c0bfc0d71cdd046600b807b10de03c401387430e2600345bb88d5018e001c0bb87db20ba293c12e811918a505de80387ae81e301ec5bb8585018e005c035849d000e002c2b481ff04623e3203dc06b093a005c003883b02ee05fc46a807b114603c43998777178505fe0bb8e8f02ba2084063801700d6127402a8007001607e40bf81ed03262c445a68f8d16a62b5400d87bd0e524abc6c38aeb179a231433e834d042f46a4033417f800e002c02a8017018e01ac410817702fe3a3a103c94912fd05fe0fc819302ba2c445a28b4d1f1a2d4c95787bd0e522f34462820f069a36ac8d48cd72c3e037c03383cd01b62bac737817f06f107e60c980e5162107b65a281939ac63944584417790723a3c0bb874b23ee0ab20bbc0171d1e057441080c700d60154003800b02ee07b40c98a51168a2d347c68aff16a64abc1db87290f7a355c5e688c50a6e07cc1a489fd1b56587c1bf8693137107b60bb80171042031c437800718ee1ac431c8193018e01ac24e8017104221bc63b8f6507fe07b438588a9114620e47478055169a2d4c95795990a021b5c2be804b003507b6243835911ae33cc2fe83af0752003c12f83d31d22394c00d417790de001c46a801714f605dc3d785271042031c0058e61032715a4470417791aa21bc3ed88a30e16247c6038921036a17e45e28a1080d7031c03540f39e024c52063c837125211b4437919311ee418485484a50b8e49fa03dc8d5154501ae063807b002e015458d806b000e259459083df001628d417580f280f701ec03540f39ca238e407988e482a739444168114818f01ac00b8b1900f721bc1b588c72b4611dc78c80551826125c38981771d1d01ae02a801710de01ac511807b018e04769558b40818f01ac02a80070016031c5188b1116161acc7288e3917f203ce4168ab8818f01ec4378a2300aa001c00580e50d66031a072cb5315fe22645a640c790de001c005867f0ca6260c5fc83e7118901ee498801710de23540a987a1262617d2035c055002e01ac58e8b21000e005c58c8965001639444108b770b0a001c00582eb0ca101ae0038b1912ca2c8458d87bd0e522c0c51a8007001623fc3f488e511c2107420d882d118a33644dc834d07ce28144fe865709d21624296405184d621a200bc05510de005c497806b00a201ec3258c17023a1d344378055002e24bc035805100f6192c60b811d217203cc5888aff08960edc07280c70c42021c57540f390de015400b892f00d6014403d864b182e04743f480f3002e21bc028807b0c962bbc00385e7183903ce49790b905f6001c00588ff076e0c745188b0b0e521ef40798621010e2b6c11c893f1536388c2f588691996283208ec92f21722d4c57d8b1d161a0edc18e4051925e014203dc07b000e0474034819316a64e84470419390de24bc08e863f118e2edc30c806b0912208440b88bd1e0e22dc1fd8297051e518208ec07b00d624bc00b886f1b22047458e807b10de24bc03580171b2204745868afb068a01545a48b531492112420c83b70326003c0c588e31c8e20bc41688c5039b1cb439781ec832701ec437892f00d6005c6c8811d15f62c345a98419068a446c03d8b5318c6502a08ec0070e8613240da8d0d01120c6452795d709ea308203dc86f00aa005c497806b089201ec5db805101ca188408e87bb0f7a22fc5a68b0b15f22c6c19283b71e3904764378055002e24bc035844900f62edc02880e50c4204745188b1115de2c0c58583b70e52391c46283470692064c47090bf104220b44dc88b713fa1f9429b8adb21be417a0c9c07b176e047449780511622001c7d0411d80aa005c497806b089201ec5db805101ca001c005811d0cf2064c0e68685042d) (q (ReplayFast.packedGroup 6 0x4de412e8131017e56ac45d85631ea9074e1a98433037a18447a5817b0cc5009e19f802703a51b860218f0a8dbb2e1c5f1469d8c4e1a7236cc15700151b5e21986d586e60dc4356c0dd0c21005e61680168d57183437b46a78d6e280a352cfff03411a8e30e8c928d4313844fe45ef82ae17bc39f88d28d3b17740394611984e46d429a45f18866481461280dd06e60ddc1e595a08a5327c44d9872b1772251400284e920a631043e0812a89872aec48244a391ee23d42ee8c02891f1a4469543fd83da535c00542359eea380caa3865e83873c0432f4187838a06fc67140c783861634328400980b2208446b858700122d3459f80c712522f5c6a68d4f0d660cbc58d8679030e361c86080e3159d002602c8e050b0e002411a8b450cf6161c02c8b450d6600545888b57104e2094528862d0a12070a11ac8211a9a353c5eb80c7030e430449486790d620cbc46b80e283872314329834b157d038e1e683510c5e18ec06680df28be0eac09482831ed5002602c882100121ef43ac926116a5002602c882118e6123c0e18009159a0f0c58c40099042123c0e183b111ae0d442c38dab172a038c06f852715a22b5456383a9145624a46a783fd01462b2432380092152184411a448f8b0e31745eb8754838720842c381c315a22b545698acd158e28ac5ef8d4d104a209c35986790ed6356a0e1c5871042451c0718b41168a2d0c58c80c71a9a353c41386b10cf2104c317865105fe034c65d40e39042161c3598dab172a038c2518825104e070c5a9848f1639070e35981c3137228ac29c853717ce2e2442e89fd03ee4912251cb57163e123e3d58d4c8743033c1ed43339ffe3a92146c67911e2432205fc889017e04c20b6c92f217102fe2fe85f1268a1a7200dc821003602fc23e80a3091a121c008c3331252130c0088340817f12cc00dc0030036305c46b80a31112313c2fe83e3026220842c38059169a0bb425d8b2e8037000c00a882111ae161c25180a302da006c05f8059169a24bc14b8b5716222944b0e8b45165e209c4128e61118a1acc294834d069627f480789b8817f0f342478913091a028c46b83510b0e362c44b92d30cc20a341d08719017e150c098401b922605b4051847d08921e0c41088d7003604c42f8869d912e1f4ca4d8eac8d0703e406283aa8037016400d892f168905b623e84490f061cec02c892f168a17ec00dc05915aa2944590801516222d5c5a6858711fe006c87491e315d633640b645fb8e8e1d141a883cd1cd64c2c20244a38006005446b83510b0e128c39d87450e8e01645a680ab126221d44978b57162229445a28827104a249c3598cd9201e360431c81f50bf6017c06f8533204627ac1d483cd0c11128e00180151042235c2c38683045e24c443a892f124e1ac42518f7d00b22d345ab8b1114a258745a28827104a1a74462900f19b2040434fc34d0c091a765a28b210d624cf456a44a38d624d04107869f09461f4c3ec80590d391a7e9a08351079a079c14b95b50f761f4c02c802d169a2d5c5758b2f1cc2460c9df469d9f522b52341c35111ae0ebc06f863b0d6221d4493439991aa0e6449143ed918620041f6865685ff1cc417f93988cfb1cc442d8bf68cef1f0c8854675883e2722339c7390e6e18bc31686830ca602bc1c3403788fa24c401b467181124232202c73b08090d763ec8351088a23641d583a725720e4c0d8873b0e8a3f0c0078faf06e6120c722835d109a4072222c8d90e8e09647fd435d879622941ae8e45253e01cc42a844500ed19be0ee85b70e391906368864080031e54135812b000200ca2b4c7e90ad114b63e9852c8a0f1f6c283466d91863d0a258c6bd14d912960dd84b0873f1f54252433392520cca1c9c393073d125e444849687ff57dc1ff41cf879a073a1afc73f06bd199603695348c9b193437546638c9a1aaa330c64d0e2116b632685ac8b5319342d4400b8cea002a32fc67100151976a6f800a82af055c005414d829a002a325c65d001516862d0800a8c4f1a9400545ff8cca002a0a4c1490015053e0a7800a82ab055400545f98cda002a2f7c6630015179e330800a8b37166c00545dd8d46002a2e2c6d90015170e36a800a8b6f1a8400545a78d3a002a2d2c5a50015165e2cb800a8b3f169c00545938b3e002a2c4c5ef0015073646181cc8af30084661407f8d0a01fa2bac5cd19bd15a63a7880e8a5f533ca64452d906a1a9a283c3d520e913ce80c85fe89df282c2a344e7812a34d2264c8dd2a0101561ab8054898724a483544bb8c9a3e8a25ac41b1fa512c63648978894b064425a43d18fb212ea15bc3d114ad089e3f08226800f001c15b43b58b6e312a1cfc39f20f902e61da80b8892f02547ad415f8fbe057a24ac14b1f69122e3e78f7e89131e2c2bc446d982a2a22225c5cd16d510261e6859287ff37bc7b043f59e423e2a1edc0251945008e0118c6087a701c4af84387804a2fc21c0c479199d08061e6820086bf0d5c2ee421b86be086a1b5c7d914390d963ee8a7886ab1f7479a431d8e7a14ba18cc353132103de49880f6862f0d645b642f9879236fa176c87720950a861e582a085c701847bc42d78faa3e0a156c8cf09dd0a7e46c9084852f21dc3cf41a38fba068a14ac3cb1ad10a3e2e284f285130f5448c42498faa0922143c7e52c5509863dd96148463) (ReplayFast.packedGroup 6 0x18ec5848449016a00cc08085f083971b1c0e541878106061c4d68aa283971af46668b43167e1cac58c86cf0da2072c5a08f130f7a1e3c4628c8f183e2f8c3fb8c4d03ee2a3c294812b134249ac15741cb999a0d1c1f88b09167e241466686d10d9e2c6442b88611576020c4ed899d121643fc0e5490b96320f0c1e0890d159a2b8c2fd8fbe839727b4666872b14822374462834d0696251c0e58509215218b42d7869a868f0d1c480d2eb23261a721a3cccd167e1cac1a38ccd16320d4c21988c5120a112422b8c3b15ee053c2f88935079a0a321a3c6d10d9e218455d8901010626742198ccd0e562c6446e81cb02ba24d446290ff07620a320e5c9a713121e0c3958b191482242c3dd87cb15c601dc57b890d118a2a8c1a381cb048a03a464f490b93da1cac4628d3113721a6c41390c914d61d823ffc5dd0ffd23de83086270bba42a47bb4763886623da00bc6bd104e005c4dc468780fa11bc1868a048acf45ec61580b50acd0ee633e87310a622834673952b0d9226c20fac19d077105be93587bd1a621cac34387630c6218b40b7872b00ce07d49b746878a120f6c4a38abf0d0e1b3432943e990b21b1c4628cd91216118c23283e88fdb1ef4829465999b230dc482872b10c22aec46289db13e20d344a38a6f0a1212a4a7b8ee105b626e21f5c46508c61f2c3958ecf06960d341f586590ca640341f487ed0b1a1a1c033876095eb143c521416982d212a2570c74518a12b2e27d8ab5a1162dfa559c85708463c52556cb0116b22d54398839a955305542e2865e8fc70edc58040a18fc6390c11491f503064a1460d80a0952710cc8fa461b8c36146c54941b9833e06e2551c4ad249212aa421c84310a201c49ff4a938b26175a544c1f704852a1e284846894f326e4334870d8d8e1c3253acba722e929b690293410be25684a314a6b8762455a530c3b71c290bd6811863b1f4a336417a4a5797f6003a525c5c5001d28f69a0933b036201e251cc0cd1f4928dea7b869a90a3210c428415185860542354c6a910cd1f5e39d87d7052928763438d2a942b16246084a138816563c2e1958d03512836281858d2025282e7ff80dd21251e962c487a4834712cc01c81a30146185c7994a0994562cc23bacf130a5d03f657b8b410eea03f22d4c5f70b5100e646a8929182e377c01c8ddc8d0307143408c98940b0c2417949fd967e1f2459343f187e22c623a4cb1919162bda2cec7490b3a20524efc5930016227644e815510e527563ed824d0f65273e24281b6938f215c69b465b96ba30aa1f8cb4708a22c22168cc2b095229545a78b0116262d1c1a2865b07e21acc80788c505a207324e0c8c503e6008a4d4cb1f1632512c58e49a388a2548ca9b499ba8fe54da4c8c82712490fa61a683e9177216342c58468894f2bc42538b189247248c591498d96621f245a7498b9b762b124c1c35300ae22146fd497f889248145ae49798f7a2d3a4b9c00b1eea197a4b2cb47164636a456b494b98561b1c2248653026a30ea4a0d53718565494175493f92b22d0249acc5f037924b6615849396b22d3c2498b00924f2d1c58c8f13191e2bda492c2150ec116b62e485ac92472c044e78ad692431adca4c491b95920f0c58a49198746197a48bc2eb120e2c8a48ac2eb0c75244e1e08ae31e8e2b6a125cb2307822bb207cc24b01f123fe47f8b5d120e243617583b7180123ee12c80f891f3114c51b47c787d6194a37fc5a503d9171e2e385ac8aaf08e43e390af264609ec13c85570652061c37f42f78fc20bda47ac019012a2acc16347fd8e7a1d2c923471780e656041b986491ff912fe0ef84bf284d137e2d3877d260a0cf441d871709bd0a7640087fd10be163a14dc29b053a1f9402448eba27a239e1fe8378903b164c40e48a3801607b40d78de6913f05cc635400d884e1fcc0068141001e055461d489d829e222477f8156911706b40d44701954e1c02444c59f0e922052443c7471ba52206467874902ae103a43ec2c1110e205a437d4e714b6003c2c485c503d919962d2866514b6203a3f9c74311021fca435c6b103d92146428881490d32054ad188518b2601ca426cc2d1c6e27c2422c9031ada1bda3b3c75f0ece1cbc16e802290831a143a84825a0164482411c1490cbd087e10f85889037165c0f6481982ee33bc53585890efa07b2407c77d0b12202e2d285c303d9200e35b867f0dc91ffe2c981ec8fe7169440a47dd829e002a3e0c14108151eb62c48d8a8c2b522c2788cc50379078e4978093012a186443d8615117a22dc0f187e100da0d023d5c73110891e960ab865e87c7235c49183e310f6028a3d0cc850c421f7ca4d95068f3f20c47df829f001e18646c488ba835706ac1d7479d8fa61cec46c88311f7e04c414f80a7283e150c9924791879a521a3c5d1df17411c360a1870c8eff24bc492477d8b4e16dc039477383b220c218fc337063e22f23b5c7d321e10c6e19b831b11791d762d385b7218e24ec75988c1028255723aac93b0b8a07643f847518c32170c390474d8fa63c3239bc14f0663383c0ab42e585ca0cc45e04719871e003a389c6211b911c460a481a889eb13d480d46cb8d62197a09bc3f307e204e409b87ef055626e448586cb12c51c3e2808c648e17077c38f46eb9d86526c9c440bf912e1cec46a87d31efa07fc43a87790446)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10400b8847199a082433d862d0e1e2502104cccd026a0fc46158040826b0a8c1048b55008233345a38b2303a6005c33d862f019a336c5ac8be714aa0d641ef837b152610cc864917515da18441e687c5026a2b5c99186530cae123c65d86b5065211bc81842a387be010410482a305562c7c5a8820d8cf61adc10684fb186a1aaa155c67b0d6e397c4818143163a217c27d89f11ab630d419542a3841201046668f131d4108260e98017108e1f4c39d8c650a0218b433c88fd086a10dc104861483a7010400b8847199a074c32d8b59168e2c04589867b068a2f9c5aa82358e1e18b20e9c041199a074c5ac8b1f1686454c57e41d3802e0104423874f199a08d452a8b23168e2c040e9867b076e41cc5aa862d0c5e1cc45f38501019a09c41a18433037a0bdc8ba861102f62bb410781350cc6195c2d7858d0b16155c1c34235808233340e98921068d074e00b8847199a40543e9873b03a50106666804116b2120ca59404189060a8c11a8731002e33340208b550a662c72020c72711b2010480a42a3846a1cc400b8847199a0a8c52a8b23168e2c045aa83b718ca140431686790d1a23f420983bf27210a8e11a8731002e211c66682a318ca14042018b5d1186211c666862d1a6e38fc33c87f92a4638cc47e42a386fe2c7211ac5ef055e0dec00b82a316aa120c5898235199a2d1c5918a55108e092c57688c50f8a0d341a5932305561794552863885571afc35d82ab0c7a00cc2478c43082a3f2211ac901108e32148fa8e4305ee233447882348bcb4b0467e85e485470a8c00b45ef802e0abc1518ccd09063b6c15780170546120c6668532846b08d41fe45339346266a241c0170807211c0de86790c4e1774039822b14e90e6e42b8e64855f0abc2418017108e2c0446d8403073614041a981bd23ce19e431385dd0bde18bc03980cd07a5120e5808017108e319428084038c5a1edc1cd42af999a0abc1bf82eb29310dfea4c8c0112b24f3a1a3cb19127e2bda157c017055e211c63285010d7a2ff471f42af908e31942808ccd15ee18b44628679068a06f458442a391b2405439d80418446285200bc017199a2d1c5a78b590e56010433d8fc51f7a231431780b1168e2c8c33d81bf219e361c328860d0ded06fe3598b46814f209c68b87608083010400b8b4f16b21cac05380bb969e2c8c1d8824b07860edc56b8b01017608045aa87bd080618e428082990a4e1f94025948c814f005c0208b59014e2d3c5aa87bd1a622c8c6668b47219e1cac52a88c50c7602d41518b13055e33640df80e709061812151cb55199a18e429b863b016a2d1ca818b4f0f7a34c459190cf14aa23741ef82a315ae1a1c576926b12161102151cd7701ce0a8a053c9010082005c6668b4f16b21cac59180a71e0a02ec58088c529de24941cd40a7968e2d645a78d31219e1cac52a88c50c7618e405a80a716260e6c1a58b0101762bb402389b90c0a2e8407388af0a66258a053cb4f0e56231405a8a5511ba0f7c0538b0120e60dfc4844041802e2d6402083468d0f0d4c21983d9282e4c3c1b880db0bba285a245ca4712be4daa241c8271a2e2f321a3cb4f16aa1ef46668b470e56295446286bf042a0abc151cb13199a2d1c5aa95031646237448082a304960f0c4928ad6855f1cac3de82152a0623141a6834b055618f41358c57006627c49358a9d0c0d0aae29b8aa5128e0aac42e89e112890a8e5a78b550f7a34c452a86870d2643fc52389b905fe258a10ac8c50cda09c48398f3e814f23645a78f2b14aa0abc5338215090a120c5988ad710621f642fd80a6808f1cac4c84041802e2d645918ccd008202ec1258b47169e1cac46283430d761afc5a780bb1e0a34c457688d90e5629540238b310fb20a8c56b85fb079a0d1a151cb4f14aa0854589834d06963cc445786070d22310a10ac8dd07be0abc22490ff1219011e2878d531ade3e94a7b81f3042a1bbc058848b0c09010600b8b4f16b21cac580827116460edc6668b4714aa237446290730d760e6c1a284331202299c59887d900823c14484837f11f225fc31e89430546568427080cd271d01065988b4714aa099c4928ad70c8e071c07481110c7a010402385271a0e1a844a8492587b20a34987490d838e38ec8d14909a1fe3cac3959491148e468c302460d8b16183406a897713d51aae317832b9fbe194a0e5c67b1f8a1aaa00bc1cb002e0cac58f8db516390cae00b81cb223a33340e580171c0a5264486832b16a224241bd90692a06339c79586fc874b0f341d2490b948e179237ed04f118a311405a86fd038e00ca195c37b1206217c6da8a49209e050c867890b065524367af8b42802f24341bd801716362c7c3958ccd163228d40e589071206217c081c14312c23e9c31c88c51e5627c4644834d06960bd401982a3188a040c37e490d802e2c6c0e58af1199a2c6451a8e8301350d1e46981f7888a162200bc1cb002e52ec6408907068e2c2a00bc1cb03ee24340e58783002e240c0a1904f185a1aa200bd0cf1902241c481904f08922aec3958c1526820abc56d87cb1e56005c49289b8921b555c8678c150e56240c0a18c8b209e217c7d3890b918a3cac05a8017006633c40e38c450df90d1e22482af86b210cc53641f78396240c66681cb0e922cfc5a1872b10be21841bd8ccd118a0d0c6408e35120e) (ReplayFast.packedGroup 6 0x194c328834d0c72031c28781610272178c41382a910ba2a920d5cccd00ba047400b892925d619e42c38d6f03562c6458a81a3163a00241368d5b041e0334a2f8655158d06ae00b892925d619e43ad86b10b0e06ac39588c519b23ef460a862d0c5e194c32887c7069a031c284816102720f9c2c589431292209c15489f112ea0c0c06a83c3095106ae00b892925d619e46b7875b0d620cbc1a888d716122c146c381a3158a04d61e681672182038a08ec351002e10cc24380070be1017666680171252034402e8b0b023a2be202ec01712520344666805d15fa2c3c08ec345118a00e4702405d999a005c395892925d619e417e80170b0e35bc395805d118a047466c8fbd0c5a18cc1a2834d104e142457b86070c0a250c0e28600823b161c319872b118a0d3431685090696251c4f483ed0b160d1457b8fbd1802072a02ecd6f0e5628c45848aef00ba18ba068d2eb08660d4c3b18c5f28da05ec308405da0e609c44628fbd0c5a06dc28489e912923c2c4ba940080b719ec077401780b603446668b470cf6005c41b862d0a02017439e877918ca1f7c5048b5480bb016c0688ccd168e19ec3168d5b14aa005c3f48b4f1e56142402e8b1319b21acc32886530dee176c2c880af2015017666680d100b62d1c6ad80cd0cf601741a8843306e60f344b240d180b6005c3f48ccd01a22c6424f80ef8d6e3f7455b80410c5a19440a1907b09ca39c2068c05b002e1fa427d80d100b6333407783f11855034635b867b156e4b7c106405d802e017463e8b6100b620dc3f48ccd01a22c8c5a38b0115da19ec3168cdb0a021bd46329019041e2d543dd87df04722cc413d82790aa61564193879704021bda068c05b199a034408e8b19093e2c0c2198e4081a3016c00b805d18fa33341ef8ef1063a1f4c48386b701a1047600b805b0fd2333427d811d15ee1adc33d820d156d04766e3805a80bb016c00b8ccd00ba3bc41ef811d16462d1c5a78b010cf60edc317862d19b2144415e81eb07b61054168411d823a04d46078b18826b0edc96f8af6823b1fa409a86b716322cfc57b8345023904d6a5d8ab10e91047622b88c50e522b2a02ec05b199a01745ae8b13181e2c2202ec05b002e20dc6668433037a0d4c33c805d01de2c8c5a38d870c5e2b5c0669175282e56842078b6302f6109433140ef802e20dc0de86790866252c02d405d80b633340df86c700b7005c02d805d041203ba02ec01700b6017407740f396ba51da077c73d106e1c2418e87df1dae164ca2793ff1732047205dc20701dd017600b88370546005c41b889d25a22a5c2c4805d017630e41608881281502ee968840d0576047447e405d906e2274968813501e20aec2cf8d4880b7017402d8b1b002e2c8c6668b1905562c7439487bd2b3e28d41bd80bb05d6040a05dcccd122d016e666828d168e005c5a7880500ba082458982ab16aa02ec0e98449089e113402d90cf01e619e41bf832b0dee178462d40f3906e4ffc0d5859301e6215c43982f3035e08bc1c340f3906e0824079405b84122c4c226844f169e20145aa87290fd2237435881ab0cf2189c2ee8073059e080462d85e9151e258c19589b713ca016c0e2883319e23c2a100c5ed0d7106ae41b82af0356215c11782f281770a345a7801700ba0aac5aa872904960f0c05d8ad70d620ad410041d386a223dc5a78b5504122c4c0f5869303a608f433c88f11b0e2b5c1e68d78847b2d3c52a88370fd223749ff85af0b262ed4957850127660a620e9cb4f100a2d543498209162607ac52a88370fd2237435882e705e6316c11785e903561afc1958237047a074a0d5c83727fe06ac1578593111621ca173c6b106a223dc5aa885711120abc31385dd11e201cc1738303095a071c56b83cd04420dc2173c5ed0d7e0b9a146c01700ba0824666828d07e252c4228820905562c3422d84592a46433c1ac4387a35e002a079c0f327fd0dfe86786792b3a0caa0d5c351106e4ffc15785930ffe21cc0d488c903550d6639487bd041220dcacf890310ae0cac9ff82af01e701c42c980f28657189c2ee8ceb05cd0a36619828c85cf258c52e87bd0e5245944dc42b58b26177441b82af0ffe06a443988c9035a552a146c05d199a2cfc666801704122c241558b41106e1fdc42b88890296241c35888f7055e189c2ee88f100e60a341d883c106e20894571428d8e521a4c462834d06960a32157d3ff00de1ffc4668842851b290433c828d0c0e0f3456642ab906e21b43a188150b263a2c2f393fe841320dc44e8209054717742c989df14b61622104cbfb06b24b4454b840b081e162424282bb001e01cc2d286270fb904d63ff865f023b189c039405d802e1fa466688dd023a29545918b47169e2c041db805d16aa04d45ae8b130d26270c532823f03d6074e79581d283d7071420b84aa83a7008c5da826c830f1b043618186823b005c09a8e3f199a017400b81350d7a04720dbd16b155d04d641b889d086606f461386270bba56b202ec017106e333443687430fe6434444488170b260d5c85493ff0c4e192c2ff885110d20ae417382b5075a0ddc00780d729da07ac0db40418d1a017200bc1d30082005c4238ccd026a08245918b59168e19ec589862f0c5a336c066850118ca2d545f3834d1c862bb43e293230d66361c328900f01aa162c7f44209826a)) (q (ReplayFast.packedGroup 6 0x35ea300c007175117fe003961c8be7001c3df45f1800e3ada2f7c007254105960038164850b001c14245e7800e430a2b8c0070ae117960038d108bc3001c9e845dd800e506a2edc00719ad16ce0038dce8b47001ca864599800e3c5a2c8c007294d163600393e08b17001ca614585800e53a22afc0072839156600394a48aaf001c80e4553800e478a032c00700c9153e0038d5c8a67001c85b452f800e2942288c00716ad12ce003893c8947001c57f449f800e2c8224bc00715a9124e0038b52890f001c5a24483800e2d6a240c007165d11be00386ae888f001c2234469800e215222fc007169911360038aea8887001c588443d905e26121dfc6b7077d045608a8e50886f1ac407844358b4a03c2219c7bd073a44d43948f6d086639ec22d8e471b362a8a219c7bd0e52567c1ce8e11010610844d690b111c9109620a8417883a463a20ac3630f7a1ca4acf913517162a448c64359927621cc45b88b90c320d62207d011232226e20d5c1ab185510361a68961154a253c4f88e7d13c6289c4a14403800e2d146dd8ad487e31b1c6bb43ef955220c43ed88d91f7e29fc443874520ba1b621f6c82100b21d0c4368817102a0fac3ec910123a63c1a1f5c8170f0a22e4187834087c31d0c43688170fb218841aa88bb062a428a1e7c821001a01621dfce510cfe208442243b58fb6208402c886d24190e1e3639243156d07ae30c81df03d509164e48b9113320d14230808521160e14122431788c244dc55a42a7854e0c5a1bfc6210fb22eba1acc337001d0d5631087d9116d0cbe3ed88d510ea24c419f93c1117e17cc48f409b800e2d145ad8e8314a24f4404d432b800e2c440148afe863b33d4571430d920e30b40814303a0a6350c5f1830915490bf65528c5685eb161c179c68500061312101c68504050b9e0a78e8f11390b4633c8840858324bc43a80030fb2190c310809d117e22dc68682f1198e1c6a15ac96111dd052e3f988890a8a052c6b0858917d907ae21581ea855f24ec43687430fb2188472789ef0f0a0cdc039877d03be28fc3a88a4a8557178c4004215a2fa081671a8201985a32a20e9c1550eaa42743be41cb867e1f6c66a41678fb224ec19f825306aa0f3c70c82070f463c32003cccd000d03460a0800f03b21362063c6c707d6241a003c21502ce0804003855f01a2072c21e8db9177619e45eb8c5f253a031c102898b068a4a348e783e10966120488d81d2840b0aac59f40c7945a2bf457c8aef1802031a0e5c007197e001c0b380d10abe080424e84930396081415586b71b663bcc51880ae85572d0c8cb8b0881a3001c2af893701a1072e57b8afd15f21adc33d8d591e563f7442f8abb13ca072a154cae315ee2d0c5a38fab168108161028b4e85471b04146c85f120502be35b890310be050c607867b1ab63e5432986511fba41cc057858d08d1059e1a880070792059a11ecebd164d059e0038937120236946f881670baa198a10ac3ef000d083635e86390a4e348a0d7c1af15f1082665880f08403001c49b8200840f076423d84dc840b2cfc57c902f16150806251884f18be1a7465b41eb8282136a0e9c8d50b0e003c6878a110bfa1984102413387ae076c06d8132838b36ec57e41bf985a0bd454a41bd9ff2079a0d7d3c71b6506ae8a38c88834735dc56641618b3e03c209ac6ff0cbe0554007412b961633c4582411daa4650fa07eca990ebd03861a2813b01c222c206acf8f027103263638ea1185618e431d830d0bd6066c35440a1936a230c1a691651286142451b862c80bb36cc60486b100af41740f6403997a61cd4462401786a60f7436a401191ae1b6c68680a32665001e00b8003002e017401c800706f6110c2c380110cf618bc02b811d1605015e00b858700720dec008867b0c5e336c3598dab0d0219547eb897a8023305400b805d0072001c00884430b0e2d0c5a08b0917be2f9c1a6805715c61f141dc8b27125236e470488470fbe464ca8385cd2151015e003801708862c242c38b4316822f9c1a5837b04ce0284a67852f164e58f442e85310d9204aca95400786a2005c46b84430866121c00389cb0dae16cc29a8f012525004601c805d00ae211c0084057802e0d442218433090e001c53d89cb0dae14d42d94039802e161c02e8039107a03242218057182a035433d862d0a0239342c28ecc81ab2c6457b8b09076e0d1407e4057802e161c02e8039107a110c39e83df08660d4c0de887d1306015c3b88679110a003c111862f102a168c2cc80ab019a16140398d9d02ba040406a896f130244ca064c73d11aa21fc5bb8897102e15dc527925120b900e601c80170b0e058402e874f0c5a1acc5ca90ed0a9e46a471483b4807300e400b805d08862d0c57b8b410e6223141a2845f161100e600b805d0886058431780cd00721cec221843306a629ec6ea91750342184429a80c9026a48120b0c05d002e19e470441398e62085209ac497176d047617589150df2194c32a8c7a80bb005c001805c81c709c41ed405d999a005c02e88d706a204743ad8929065e1ac49758679026a2c6c59f8d87159e0f3447981672182038c008c01712520cbc2598011014504d609a81ab163d04d6666805d023a005c49492eb0cf21d6c358832f06a2235c0d58b431ade361c5968ad3034604d2063c72b118a33647de862d0c5e) (ReplayFast.packedGroup 6 0x2232282c3c900a20afc24e811f009e191435187690a0a20d438486f3119e01b421d928b1bea167c06c48cf86ce15fa384c1330afe31ac1e4835106ce164c40a91e7258a21cc2e883fd1192387a351c051057e047c24e87090a0b12c43ba41e5879247ac1af813318d615fc3bc85190a09047e3ef86eb0c8e013435186eb009a1f7c1e493050afe4fec31b873f0a2e160c08f81e50ef11f061e487df23d6162439e81fd20323b0c60880730a2e4c1406c828a8dd70f243ef835106be1baa261c41b1372332425a84c2855b1cf441a81fd20323b0c3bd8517055a0fe411180d9029a032a27cc6f916561f3c57344c781ba197a1b3c0710e7a42f42c9928a8553513c1b3851c847f29dc154903f1d0244c44f88c3513421abc263823e87f331ac982807308de08ac0fe949b0f02233ca97897283cb22b40f2423fa19a2b647f0834508c202141fc8ff1047d06be24e805128de06bc91d84f922c506bea379563093a1b045848a31161a0afc0d78adb059e0e443be8b0f06b22c14a1783830d622bbc71693da881b2c343e282bf15b506be518849d1722238c586874f057e33241c88ada80a310340d787c116aa29545898b4f16461ca43de8419183a347c6b18d391eda336434c8beb087a26e4503805117411f060d787c116922c6c5858a452962220660e86771ac62f8c6a385c119911f060d787c114922c3458e94d311e11f060d787290f7a31cc7b6909b11f21c6e5818dcd1c6a23ba33bc4511c8d15be33b8480835f06bc206c45f09261ca424184430a5e0ace4628cd90f7a1ca4acf834d12c2459453b8303150e1032147c41b11d106be14782b316922d3c5858a4515f206bc1a2846128ea2b9419f893b21fa2b3c01795eb260a1f046d985a70c3e4bda159c28f05662d54589889916010ace14782b3161a2bec290ce37068a1184462872b15690ace14787290f7a31cc7b6909b2b3e0acc17dc8511ce62e2a159caef1c6e0aca120d3cf04810a3e24e83c905f62d245a78b0b148a12c43e08b3f1ce629dc15a82cf083616f43be88e3169638b441088b1066e0a3c86b80731ff2170c51f428f92761df42c993150bae21cc14785210b8a07647f142fb8792127444088fd14922d54a3784b1168230b41b18e7315220ad46158907120a0bec43086b116a224ec71684df0e361c849ed8a3f03b215bc00748fd91021ca43de8c731eda336446291b71ce60d344dc83db17d618144ee878b17de237451948f99ce6214470846ff88923fe448386b10dfd22065868a3116261ca43de8f6d2136220247bc93b00b20f5419f843909be3edc45748f3a2c624748ae48f188323074723869706c632043fb818f1dca12a246ec68522ba33640678606916338b449d83c9040e22be410805910e622f244ec97d1612168c5818b851981222e5a0868f2bc9221e4f88f63128521be4bc8b548bd717ac5b4401388322d040098c1c8d4f19fc353483786c620da41fc5431cd510a62148e8c8ccb169c39e883f0b261994437461b8b4e20fc30d488588ca4632440d5630569182e73d860a90ff312403f487d85761df242acaa91016003a428c6d11ed1213e5158480908f17842ed484599ce1202421d52319ce2c12420c83510e622ea41ecd5910b2016a41bd03f1d0238421ccc8d507323aac48f456590ea24bc12386210aca027485c44ef89de57340514833963a2bc458a838315b920166358e9500e51ffe5a88a4d15fa2cb41c18ae88f47000c3d147239682056635981588e331944615439b9d420e6c73e45fd90621c620c0c8d90fa61cec4188719053e04c4324800f0a8617f4993871b0e4622dc0c08c6a8ff32c7475e8b148b6b16fc20f8cc8881f1a1447288e1083e1084626907b09f6103c4f885bf0b6a30d46f2479787062c0211bc4e3008608dc81c87968f831a14a378c2b1f9612d4472422798d61f84113873d22091efe7a884a28f6f2c343e18b048f472f9c288478991c2239420e8a770c491dc62498ebd09011d8e5868ebd16091d6e2ac8c2a80af1f4c02b87b28e33236499442ef84a253d2172c2ef05c910ae49d85b708561d4438c4735962a1cd458f475397f6003c2e281d701ea273a082c62102091bd637a926c8e6b1f0c387c7312b3e06e21acc93b0fbe188441a83590e2607642e2833d0efa1c82384c8350e7a461480c46fd892612042ee8d150a211be63e286f58f862b7a377c5c510e51b6e49d87511ff213721acc83506b11b666d08cff13711b5e33f86b7182a280a36ac39115811b0e6268041a26217840328c8d0c72339c48180410f121bf21b0c2e701e2167c2d283610f811b0625884428d77512c57446b996822d0c1c88ae28d6b2bf41c88ad88563124c2f08db50a2108fe11f82b08d5f16f405489c883732f8c6da81b91a851aae55482e71016295a350c09510e22e3234ec4711a1507ae436893b067e1f6c74e88bf03d63a3a035cabb1d4e258a003c00700d501ee003807a827b001c09e4255800e09520cac0070329039600380e4802b001c00a4693800e1d4a348c0071935182600386088977001c25d468d800e399a343c0072b31198e00390088ad3001c2b44661800e24aa016c0070059196e00392a28caf001c5ee40fb800e03ea32ac007173519460038f84807f001c01f464b800e27da319c007143d189e0038a1a8c2b001c5bd460d800e))) (q (q (ReplayFast.packedGroup 6 0x305409b829104f21cc45f3834506960d345f5914715b21a14317932301a60a3e4b18a591b420a3a148cac3068a544213ccafd1d0e2ba209bcc15026d071613080ad0026000c13c82c9182a004c2c3829102b20712148c15915a509fe577898b161109e649882bf00060d441e488d708fa0dd4769822f1daa097c6db91eb10ae1f7c9e642618202004c121c2030b0d05be991816e82d3358c3254011802224bc1f1413b80b2238433f8b1905222c2209bcaef01aa2c3a08dc33f07aa078409f811b1b7902b617a801281030164028d23b0b0d00e658580199eda2e42009c0390026120c00c875a8073004c24180190ab2110c0288039093e120c249837b010211343e28be314ee32043fb8c370a22215c41a873d111220542f085930d7a214418a84810d0e147467084e323ce02ac0194081893e31f42ee87f68073164463e85dd1a6d004e009801900722c4c8fd8b2280c70ca416f827e8073004c00c803916ba018c5868b1d15f60d1420c8a4901022d4447288e30b7a1a2409b40818fd22b2a031c01900722d74009805100c647ec040406380a2006401c8b5d00c602065818af1068a51d45f38add18fa2c7a01cc013003200e45868c83163900e6009801900a200e4056808100a20064009803900c602b65818a35163e192c3c487c51bc62b72040c4510cee358c60e907b17c6221453b8d470b8254a201cc013003201443a787e9007247ec031c0131462103a01ccb03146a192c47288e1083610746648c0520f6221453b813b07ce00e44ed401380320144009806316aa2c4c0408b0116ba0d14a3a8aed18fa436c5ac40819646106452a8b550dda0dec0568b590e622314471834b1ce636844cb89f30f1614dc31c863d033a1b4c0408fbb17d61e643e282428167113c38140ad9646106452a8b550e9e1fa463e831515da1be459888e3183a33842e0869901be33246a3832905be112413c9265045e0e9456b4063803202b40318b0d163a2bec0b48b51259651bc71b885f10c219dc2de8aaa80c700640568b5d02d202cc0b48c1500c505a605688db003201444e380c3906a1cf4444881506ae234c2c4822323ce51343bd40b39a6e2f8ca1b8787069e298457e40ad803202b45248b0d163a534c20c946f095619dc4288168815b006405687c301661edc13082d0816702b43e287bb002600640288315055a0c5411483cb081247d472189ff0bca1e0420980dd11ca19e44b940ad86f6004c00c80510e9e30540318c7d062a02b40808309018629dc58a8fcb10a214c467090572ac600cc0418963137202d405989a5083623140fdc3f703f6238a184c6ed00322c0ca178e35189a3734367821391de257496a8d8c80c70064028874f042654dc7e588590e62350c5f186d100c60c244a782d52ac6278c312858f0ff50c5631087df0e7a20d430d901903fa1e843bd851700e6088c06c8589101e1254007831510810b4678a87f716290ab656e8adb296e1fda109d497161e2c7c526888080270064a20801909660144009897d097a208442b885929661cf463e8817102a0fac9c687df220102b660a86ed015a29dc0618add158e2c547e588510a62138a061c451110102b63768b0315b62b145828e35189a010c2988fcb0659004e58680131639006600c84830886124c02882bf089a1efc00c8493015a014405d848305521dc205dc483107a121a056c0190906110c2498051057e11343df80510032110c05684931c5a0aa42fb82ad090102b624982bf089a120c7a884a3023e1784422401980322c4c52a8b5500a21d3c15f8aed015a2c041a282d1127608ec5f3838310ae2d6421f8b30815b030c00c868516aa014415f8aed0f8a29541bd82130dda0aa4598862d0c5e14c42818e5517be18e467086c9015a08dc05d40c380322c4c52a8b5500a21d3c15f8aed01862c041a282d107062f9c598835916b10b4611c83450f8a29545a3865728ea2394470841d08360b446fb8cc885a31abca9585eb183d030e00c805116aa084c0618e2d0bee2cc4156c57f0b4e4c72109c657042623920d7c59f11d500660d780510e9e006460a88851d421a14739923b22c618b420d85bf1992217c261406d80de01b40ef843b0e2d0aa671683c9057e1f7c375804d055201bc21d863721ae145c7fc853d0af90aa615f86eb009a1f7c716893b18d615fc21187130a360cdc2be901909d5030e2fb85d68033014415f81af0636236c06182ad182a39cc61682d10e7a006441a806f00da0aa48f385892516234c2cf835680331cf4635831f0032479ca27851d0b96174440a86ef27b50c7e39e858906ce234c039834306ae08ac7cb859f0cf2228a168d46f10a21ffc11f85bd10c223ba156c31b035e030c49d80510a9a0d643108c151ce651bc616823f10ae2acc23f882118d60cdc47081df0b6e28fc1688a4a847f24145ba8a910b7a2bf2061c31b11b6014415f81af2432215c120885901861ffc39e88351112205440b83570b26234c2c491e705720aa2061c31b0482236c02882bf035e1f7c0178c15047e1cf441a877b0186088c2c482ac86370144282893b1c5a17dc635857f0bae169c9ed86b10b8617144818ff9001e215c19b831f06360c8a2fbc93b079201bc0ef85b721ae1d447fc45d7857e1bac02687c10fbe38b449d8c6b0afe1c4c21185a70a360cdc37385d70bee) (ReplayFast.packedGroup 6 0x1cc0ef893b0eaa1d44418800f066e11fa12fc7d90e76526c7618073260a18dc0ef90f118ca3df4280822306da051467c8188831f002403d80f3005e063c02c84c511c619e42098193009a0954342875484ab1f6441890f11c9e14cc19b833d00e6003c2e98b70832738643b98ec0831f24ec43682af06aa0606410923a81e701ec00480f3028f24ec04f83c90e760604761814681e724ec0b3816f00b2238c20987d906a20f24222809f11b229cc1b882f914020bb2056cb0f15b62c2c3e5923080f7002403d8587000602b491d8821017e0162056c00900f6161c00d80a30326394458c40a390ea288a03dc0090fb2028c0568b5d182a25f4079882104661cec44b8c6529363b0c03d850100e64f242cc855f02ba38fc61b84191b4230040c7806a846725f441080f316ba12cc0048dc310da08cc45c803d064a38fc78d82ea846703cc259800904aa08cc5914255801238fc175823387da358a056c0a3096600243ec88d912fa20840568dc30e761f5c632949b0a02541c9e48563097a071642b8130815b1f643a1886d114a0a7c45c8a830681028e00487d9093a071401780a3015a095439d823324462d1a0f1c1e3160101ee3ec886d10f23dec41a90190aee09bc6fe856300f509561198b47169e2c043069128846743f40f1c4b115ed07161a881950672047a0cac16f013e191c3ec83510792111446c84c500b219e491d88e30b12104c03b804d06d60be4052891882df1f641a883c9088a23643a18f71052e17f429f816580760be209eccf5159902b656b8acd192a2b0a051c11d1625027e1a885fb07a1023e847862e802742842c340098026023c2498443015a002409e844d013e05940b785f10902124c00185110f56215c42e885b0b0e124c34388d706a2125c24087c50006144439887950bb6338411782330d62037c23683af09c2028c2a386190c06171c2d681e282df125c22687c5125e127c00185110e6214bc2c386210fbe2f9c5b3834306960d3425188d7094a4c8c55287950f1e18f4117885701be0ebc2469348813f023c09e844d0026002449780ad0926000c288844302ca027c24087c50a5e161c1568be6813f127c221809f14ca128a0b2c08f092604f422680130886117c3e280030a2214bc2c38be706960d340b7413d8012023c249801300061444398844300222d9c2514087925e18843f2864308d6012c043858309da3434a544009811e02b400980030a22124c2c38487027a11343e280092646213c07d8497090e153435991471c563ec43044009811e121c24980130b0e213c004813d015a023c3ef8591001204f404784870026161c1a888d7079a47ac6b89200801304f4056808f093e004c004859082b312ec240400988be113424384930006161c00486b31b561a04957826d251a46a4b0f80b500cd04f60478159015a04f40094159811e124c009858704aa02ce24387e5009629a2056c08f0026110c05684931e42128c1a287a2815b023c2498013088602b424084871456161a056c4870b0e02b424b80b302b236ec2514159857e047a059c0ad0006144422f80b302b2465c251415992620f241ba8ed3194e097a059c58707ea100c25140ad9c0200ba047c013011e02cc1308165015a1edc27c80112bc21f0c5648b150a3e2bca056c0b3011e004c2c380ad02b21f140e240ad8026161c047826102ca02b42a6874f000600440ca8a49161a2d445688afb0d0a09e20cac587032a47ec5778b0f0e6241cc3428dcd0c5a18bc8b1827111c216fc1684195982a2c0c58f864b15e209e456341658026000c047826102ca004c2c384a7059219fc60e827e82cb02cc3dd808f015a059427c8229052a47d42f2873f0aae147417b4165811e098405987bb015a004c11b80130b0e05940ca423786a208a414a8e4323ea0f2c5ec855703063d2403980a3067621ec30b820a832b004c0ca858682cb1f140accadb23f62b7209bc53117be08da059c0130006023c13080b30b0e056400895e1026e1a149d341598026161c0b28159182a1a143178c1d163e2b745638be726462f7c8a380d3019e0d2c1474165982a004c2c38b0d161e2b1491d8adb10562f7c8a393231fd60a42059c0130b0e06540b28c1506120c6c0c98c1d083219fc34580b31686368417f8bdf12c50c6e58f8b1901521cc408a430996062c3c584819301521002168c2e10af10596566867f02c90ab61a683b88523258c36c42438202090a0e2cb0d02b347ec58e409f8c8618843ef835106be0f343d08ec32936227c8f9809f0cb61c92047c0ad0026000c2c382bf011e1eec20684f9024a056479086210522071425b8afb068a1a1449888c50c5a1c9c2808ec329361de49828073207a39da13cc0e9068a41cc46280e11ec619cc4a390810d9907163dd87c5055a2b620acc08f0026000c2c381590f8a29243918b5082b302b415f80130006161c5718a2902b22ba2092c6eb005d023e05682bf093a004c2c381c5161a2b9c0928ad104f21bb47908afb068a0b4459580430c5249ec074914708ba1b1404742d19e422bec0928ad1057e161c3ef8621055b1a14074862d0a0234742444279838a09e4009412592620f5c13c81e1096e049426e90d71a1a05b481e8d7f2c42226c3bc427980062d4452487230b0d08de8a38236838b004c0e28f2104c202b415f80030b0e)) (q (ReplayFast.packedGroup 6 0x2df20a5c05911c6271447085e70c02195c9e1907f1dc21434122414993722aec11f40ab84fe2bf201cc059138a13144718171161e2c2c3958d1f0071017602e87e900f600243c18003015502f65828555161502ae06489d080bb161c3f4807b001201740ba81cd0dda305405588211d1e238c2db8413017a0524468814b12460f7432482ad02e61ac4931414b91a216dc0ee80db03120ddc2fc95a11785052602e858700f605d400481cd0dda305405588211d1e238c05e83ad082616dc41d87e90292248c1ee82ad15161ac426341499d1e16dc40594e30e86077406d81890292167c27f8cd103d905267478149001e21b42a2814d04ae220c45387b2817b104c0ae8939017a2c14585812b15b620242858fa51f261cb47778ac4817b104c49c841908362c5458d8add0a1e142c7d28f9300be033410789eb06f2290c1e68ac68157002402e817500f6073443687430fe6205440b888920ba56841ab814b0aee1ee446480bd0156197ca36877d0ae20ae4a30837701ae0f72055c58700ba052c5ae800910da22243f98175182a073435885c51c7e536c5898b23169e53bc0558e471ac6351c416810119b2181205ec88906ae20542c98817046601cc2b882b9017a0dda0a5c00910da01ec0a5423391120524a6d814c839b161c25983ed12f905d602e800910da161c3a1807b114a1f6c01e82331c7e1ac440c88c9023a208474788e30b6e104c32f866702ea1924931411d90da1f6c3a1881911921fcc40a8817111241744ea8a3b04a21ddc007833b0f0a197483b87150cbd01762c387e900f6002402e826110423a3c0be929d02ba01ec60a88e311c219e408e8b13169e2cc45768ad71602106c2858cf1008635dc2ae81cc823b01ec324849d055a1ac408e893b0e150476004878303c609fc08e417d90724c147478821009e161c1a883c90bee191445a88e1026619e404e858906e61bfc0be902484c301ec004805d10da161c3a187e9102a205c44480f30b264174ad0857706ae4c1413087b911920ddc06680dd100e0ab43588d510cbd0ab603d943f00121e0c1ca89071206050c5798ad9158611947f686a880bb01ec004874307aa22943ed833f007a0b14982828f10423a3c41d88e100ba01249c990870eee2f0c2cf805480bb19e403d833f093a161c0048d952006199c10e81e30b46162402e428f90da1c0213fc345062d098698283d706f2035c06d8d4081e70f241a880f30fe606f20fcc7d50e762364745858904b2088c9288ea303f1085602c923a83ef0f240fb8d8a82d333641a683da82c3089402a41458b1208744ff40f387920d4446c87f31ff20be42ad931f014a09640078589007606cc0b0409d91b223ea03dc0090fb201ec31080f3028a000c43a892f048e159404e8355117e0d941608d0d02da0bc424881a7198e1fc20a2c0f300f6188400487d904c20ab45de81451042085402683dd11c6104c470828f1c3a0b440b4827e85a31f6463582490c6d0a3e07981451042002410a88e10cf20984471861508260ab41ee8b5d0fb21a1453e8923045e0e5439986b11192131c1454215828a208491d807b0c4203cc13082ad00121f645de81450c860a3c410821518d60b5c0ee80db0b6e238c209818903420532147c82124763a3c06d81dd106a20841d680090cde16dc2e285c30e4a22ac4418a0122d9051600487d9055a2ef413080f300f60f840a283dd051e05a43d38c6482d30164056816929290a3e0798009028a098415683dd009a01ec1f086210fb20854491873b1d860b2412491eb1c7e01cc3be8589029a1b2a0a2c00900f603cc15683e10fb2051414782c98e76526a0a2c07b0c86002407982ad07c218843ec828f0e763b0c6328f7d05ae01cc2808223059233e40ee80d70e3a0b441a088bb106242ac0a2812d06d20622168c09501221932164c77d0b1205344b9421580b2238c70e88e1042a2e02156c26101e601ec00487d9055a208416882ed11c6104c70e861511c20b2433c8b5d12ce29f449186850a2e08bc483835725721ac46ce8e0301ba06a2176c6210c8606441ec804b2c1e160c2e9846885a30ab441080f304c22d7403d80090f061fa401e8e8f17a2238c69b861514fa0c2c71b8b7e855b03cc03d8009112e0ab402c810f11c63874a4a82c98d0a09fe0798261042a248a087c6210fb2190c1ec804b08d6421c1b5853f04fe035c08742ad84c203cc03d862100121f643c187e9007a41dc19d8e3f0d6203243be9077067621b43a187f3102e205413f87770b261ccc03988c9104509fe4189319001d0986079807b0c4200243ec88d904be0984026827f0e7614b4a4d8ec3049217f414b80730b560a4411ac68511c2208411a42918efa1714388427f81e6002403d827f051f0164a4a88e30d0a387410a8281a81a2c4a10ac8e302e2305410a841b10a223bc0a18861050108565818215161509fe12f88d90e8621b413c868511c220841bf427991b21f6439982590e8617f47b8853f0076097c1a885890b8a19741f0865f019606147474261801203cc1a888d900f618843ec85fb0c860f342fe84450122075caa580f51c4a04b438e80d70cf214fc16b8f710989097e12983cb06b9063e3ec873b29363b0c03985b704c103ce004807b01e600bc310818f0f360134124825f1042238433c868504c31f6439d949b1d86) (q (ReplayFast.packedGroup 6 0x2b8c1dd8af682531b8c094816595ee0ef45664129a07e3a040b183bd15f628b40948af882c73a0481f8ad1144a2b3c094d131072d01166398b55169e195c58082990e523db41388635236e011207ec0f103da05ec77e40e18fbe396a051cae3078a2b32048cb41082a2d1a02ec61710e222ea02bc68f098900e61ea83348037078409480cd0c65002601c805d00ae002400d81ff045e028c2a787d31c420242051c8d510ea04c43e985870e761f5c051829f0d1a24bc277816c80bb015c01c801b00121cec46a858710ea0a5c77b85270c722e5435884870aca0a143bf401b8072110c00480570036128c1a280030bfe231200dc45f00ba120400d80030bfe33c2050c0df0d2101762c383650aa6113400d845f000614442ff80a31dc223143b0849f048e0d3424386b30d02587c10b40578072120c02b81670072002446c8c2b22f61d6c22493bc80af00e400480a100ae0174288848308860384251858b068a30dc5ba908b226e3d3c4ae89872422058a070c0090142097402bc0390906015c2ac8c2b0072015c24f80a10012120c221852f0f06038425183451c6e23146d986cf04fe422c7a78f630e7234ea070c7d305921cec761807311b207e42fe820d090e0a443fb84f50389015e01c80a10012120c221852f0f060e7c24b8057110a03f4251858b068a09fc0709073186e422c44340fd8226051c08f4057873e120c0c7848700ae0e7c0c78113023d028600480390886120c22f8783037e00e422180a1093e120c2ac845f01fa12043e4852f1c6a3e9406681650a2234c432c41658072120c24f8e3508861fdc240855900121e0c3f48a3d16fe11341938f9f207212a410780430826125c1e6837881fb03f401c848301421d6a07ec039090602842ac845f088600243c180fd037e127c71a845f0a5e097c13c85530a2217fc8b2865881fb00e405080c7893e120c22185e11901028601c845f0906110c0048783014205940df845f09021f2431394f70c663f14822852f0f060d4407e85fb26ba113406380c881fb189c240845f0a5e125c02480cf0396113452189e513ce2af407e89c905be1f320b2c45f09021f2431384830f0603bc0b281bf8a42128a0b2c93b0792073426f86790b4e198431a9305170503be240848708be120c29785e1037e30ca050c03908be120c2218009014203bc0b281678b1630aa0b2c52f02de059c28880c7089903be22f84870d6e19ec0778c0f0e561f1c46240a188be120c29781650dda0abc28885ff118a0d141a58c2d094621440b3855301422a547b989f082cb117c0b2826f8136128a0b2c487093a117c241852f06f605bc2ff85e1061902162f0890680af32542514039801200e402b807b10ea1f4c39d8277125e0e6203dc8210036225c05f892f0621015e02b923b001200e40b28057807201ec00487d31c42017416480850b1209bc13b877d11c6387460a825d0c2a0a0469b8e3f10ae21843588057045e270c581841f0e3509de042897c84df00e403d80090fa6388402e82c9010a1cec410889718ca513c130877d0f5a2d741378a5516262d645918b010b7a106441483451a8a0fcc739894d204109be2c4886b1c7d09862598d9f1165091657687cf166108fe11f8c6b03be24ec21d87d305921df4089804f04661d543a8800f066e136c22487f10d62241c1224085801200e403d87d31c42024404242458fa638840488113009e0b243be81cd047e31ac21d81df04661fc435894ee847f1f4c39d8779289e0912048c1130fa61cec46a893103fe028c0484085810a48ec0048039010a05963e9873b10421ed2042c03900f60024089804f02ca238447186790826021449d81cd046619243aa876b18d6077c38f87250d6222b42d884da810b19e401c807b00121f4c71085890cae168c12e8601010a2dd46d9822f10ae1ac402b4165801201ec01c805d0fa6127439d88210ef21404a278245047e0594472841d04ba30542af81e3279248646d084611e9e0d143f7898102c509763e98e210f59059641087d30e761de4a2782450cf2195c8d088df02ca18042308b75068a4fd20b2c7d30e761de4a278e2111b207940b28df501ba06a4ada85f504af06cc17c416591b21f4c39d8779260a334c28c84cd10ee059441841e58226013c3e9864503c908fe5188b0f0b460b54415823e848b1f4c39d8779059224ec3b585c503b20a446bf8072847f239448e863482271f4c39d8897054a08a413b8d9518d5024612e809109ce044c488414d845e149c3a6405d8fa60b2443688791ef640643bb826f150a1eca01cc0390b0e017410a414b8b720cba01cc05d00f600e4095c05911c638740958419162a1e4c58d412b96161cac0954149962a1f2458d40ab969e2cc414c87c91dd500e602e8009006a1a1403d805d029624e40c4849d00720164471841b083a271400480350cf21e0c0a681cd0156214416a8c2d029108ce49d83d72006078419b833d0ea2136400781b10b8a04a49ed80db1e5d07361a883c91c5a4f6c2e285c31141062614c8eea829b01649e1907f0f26179a0a5c05d00b248ec00487db07aa017402c807b11c6104c03b84c5029619e40ba893b1b7a1d542038049029905d69e187c920fd052e00487db07aa099c24e805d00b201ec3c1803911c6104c20e841b029624ec6de8ec1080e01240ec814da866) (ReplayFast.packedGroup 6 0xe74acf82b31139015600483b100aa124c0728497078a0ef422684a3057e117c3de810300c20afc249848309020cfc49d82071c5a117c09485111a8608bc14d820f0be504a649d8873117a208470b410380aa124c00480e5092e0f1422682bf08be1ca43de83bd09460cfc24184430a5e0ec4030893b040e065c70c882110ae21cc28883e90e5204a43678b9f020504a639486390a7214dc081c8c50ebe1fec1a6834b1049018602a84930012039424b83c5089a0afc22f8729077a0182072c0550886002408184a30776113415f80e48207015424980090762110c0818481090604a475e80f88253015400483b10886211c081c101092614bc01786eb08be1ca408195490df603e43588679296a23143178653069a0d2c7f941038926117c394802f06f60186241852f093a121c89885e1020630ca02ac00900c204a402a81af1e1d01560948061001206fc0b1805504060f1436382e880ab002403081bf02c604a402a82a9257a31cc2ca83c515ce2b942128ada837f04a40d7c10104050606ad083788253018402a893b00120ec40948f0f1a6600bc0f0804f02d3054c76c84dd260a11242ba861f1879054e19b833d01221df474f82328253018402a8009076238b42fb80f902c604a40b4815318d615fca0785a710ae30649ed41539c5a24ec3f388b102a504a600480610762015407c8163055205a4094817395ca0f14567416981f217dc1a8893b066e0cf4048877d00e61fc43aa84cb001e165c69f81a882534af46398351127600241d888b1040e2384471867902e2104c26b8697089211e47fc89050122096c70280ad296e3db44628cd9078a1a7a07cce2d1276078473a80910e42169c3be9305067a400a048c5c31495018602a8009057e018404880f90dc605cc91c81290302065a094c7bd0ec631cc21240f98122018415f8055027e112461581288123018415f833f00aa24ec00483b101221b8c07c81690c421f940a9417395a20ef457d416da60a29c4760943306420e320b4c055057e024407c800900c21b8c19f893b076248dc024843911c6104c760840703b250cc24d808906420a6c25f820f1c0a1d849f340f9867e24ec4108197009210e447b85c5115d02460308055127600241d8802f027e36f4224843b260a169c30f93db0d62171424d93591d1e241c5564061857e0cfc02a88b124760afc02a833f116203e45aa8b4f0e521ef40308cdd1661018600483b100aa05a419f81450bee24ec3f281970122169c03082e305123b047fc80dd0e0a0822048c05501f20cfc00483b11276081c70c887316b2065c15f88b102d2051404885c916aa2d3c00483b104da34e4107841311cd03e600483b1057e0cfc4588e2d127603e447088e30cf2104c9ed816d080d03e649d8e19032e215c07c88ed05c503e60b481451276394c2038ff90b8603e20a9c8e30826054a048c5f714e202440b6c5c31ff105a619f81e11b7a1b6c2d3930482c72bb41e28ad682a722fc5d184d681f317dc40d8091898e0a2202ac0550122002478781671a66040424e81628123015413382bf01f20244094cb5516262c0444c8b4e812300bc91b810101222d0459f8af714a62c9c79c839d1c6e17b423940f9801204a456283bd15dd02461209131093a0024080802f246e31cc421903f14ee3a044b18a5f13760c041e38a8d068a11847f84055893a002402a80f90122047c0a98b3116aa28ac5a34153822a08f45a0411590061a9c1e28a2881234af463980910d6619fc72886a70dee2d545a785bb0e520452048cb3f1612105c04840f980aa0afc07c8b5514aa2d1c0a98b4e81f30dec02a82bf067e099c24e80f916822cfc5848a410e521ef436388c5120e3f2c66c834d08ca118c17e40f9877e1a9c3dd8c7280ab00241d8805501f22d5457683c515ae05a43758eaf0cae013c32287091f9a4f620b4cb4716262d54576903f169e1ca454d93c902d2231207cc055093a00241d880f902da028c379817302c60f1435d8ae682e716241a888350e7a233c608843b215a0dcc0d780d882db015407c811f0c8a013c24e80090762040475787090eea058e35e868f0dc903e602a849d00124af463980f901461b040b183c515ce20dc57240f980aa4af463980f916822cfc0528b0881f3015495e8c7300120ec402b80f900de01c441c859302da231c77e881d10e61ddc07a826482db20e403883511c3e21cc2ce9315012a05b207cc351260a03e42cf85a502da5184110958082db3fe415b82f9200239aa07cd305093a03e4464828b037e0ff207cc3511c3e21cc07c88cd1fc903e6982849d037e0ff437f81ed06f2156c7808f6a80ab0afc02a8b41167e2d1c5848a410f7a02961b188f880ab0afc1bd800900aa2d545a78b130e521ef481f8f6d014a2b5c32b93c919b20e8431740a594aa099c24e810101820f1c59889bd1a5e272202ac2bf067e00241d8816d00ae015403780711072164c05288c706664a2a052c351070203e4438931480ab05141a89305014a167c2d281c51ff20a2c26a8cb502e63ffc02a40f981f2152c0e2c351070203e47a982f8814b4c1460a849d037e0ff414580a4837f19e4237817b086e280a052c6ff00160294606416d84ce0dec24e8009020203041e39237137626f44df898f18e61b04740903f0392311c1808963139229dc1b18b4882cf))))) (q (q (q (ReplayFast.packedGroup 6 0x19140568071059601bc089808500b202540ea80bd025a4e8c1d180d9a47606a205ec08500b248ec2c483fc812b1f6c007825120ca3c342249327244a3b7448340278002044c00d805700120ec432280ad00761f6c98280950a6611a4144846f044a583c06b802728c204843a28251204a126c0bb8449036a06b449681a8812b4c1419f88bb0c460254a1982cd12da076ca448072815b0cfc3ed828f058a3a3c98280db03b6199c793812d0462243a042c4830b16021202bc0010226006c00483b1005e191c02b886d0159015e004801b02ca015c03b40ad867e1f6c1629305015a02f429f8f710f660a0ca3040bd867e1f6c16293050e8600ec08980bd1dee1ccc2b6828311760de406c8e8e817b4c140b09460815b0cfc3ed82c5260a1d0c089939305de583c1b58777001e01cc0e88c0b015a14fc40b85231152160a056c58111523aa204ec44d0776128a049c8770c2622ea03cc413099101de25183bd092d01b65ac8b3105323fd202ac15908bd00ee1268fce8037000400483b111b20d4400d803b111e17ec02a806d0fa60b248f58077009e01e40f386710726075c0e78f5918d601cc06b808d8a32319203cc7d323d60d4446c887717b604c441f83a880ef1f4c8f585fb0c42190c2fe82d703ae03d48a0406d8012006c1d880010076015444781290bf60404125835111b201b40278203025621b403b81e700f2075c07a81cf07563d6474782591112035a03bc35117b6170c2d283a725fe03f2036c5fb06a223641d887d90c860a5c2fe844503ce075c07a8449025a035c29f8ca10f5d0156004801b0762000401d81290496040c1e0806080770d443ed825f04a64d0499d8bdb19ee06c46ff85fb24e5006e1a8800111b200241d8808d127638b400d873b0fa60b240a3806d00e631ac7a588b727b621dc12b88308037000400483b1011a01dc00d809d009a01540b9803b182a024c10180bd06c62372049c077039a02b42b0403b91b205bc12a809308f60be486b803b0a2a14fc510401b800200241d8808d020203e4101809f0c4e00241d880f906a206f443b809500ee013c716801b0c6218b4066867927b633cc6b0942481df3d0400d408d8002002403b808d0906058c04f81e511690236000807700120ec4046811f03ca028c12e8d8b25c21f4c8f588d9181a031427884f724e2319409881a51122225426e408d800201dc004808d0886015404f80ee811b000403b849d001202340518195022a015c056c17d01e50236000807706a200241d88101013e17ec0de8645009e24e443b8133182a16540468907278e02b42c492311ac256342938efd1a0502b63588077013e013c322813306a206f443b88d91c3e17ec056958d19ca3b7407e8560815b1ac409988d906a2387c0de85fb015a04bc7358f990b4203c2056c6b101ae4fb42a185a1267211bc76e408d86a200241d881bd0bf62364224855b181a096473585890a8617641a880090762168427f94e30a4a03cc2d780ad096a132203bc35111b21f6c129935d067e023463c8a7f00ee4ae47138ae080ab11341e28496800300241d8805500022d8497a8b5d0056048c3f0899518fa08a48268b5f29362f2481d8379178e13c40bc85ef120e1b1c4b941238012048c1db8aef15f628b457c87290565048e58181231639031e47f802a814b127c1db84a280571f8c591400180aa00240158001049604a400480c7111e0ec40528eaf032e1eec27c87c523d6526c7618add15b601cc06d81dd1eb239ac07088211ac5065e00483b1111e029475780c7020230547e58199078231340e58595032e2b7a0ccc009018e3f2c60a83b1111e029475781010dda0dec5818add14ee21442ca9563010625744f889a5130e065c58a853119c2142c19680331fc22724139834d083607ec3ca41978fbe18843218ec3062a526ca9b80730d6219ba052c009018e305405240c795ce0f0458e40a580123f2c05283c11c6a313456d8ae513e2358cab1843c814b3f2c5818b1b06c60bea000c02b06f6015400483b104ce02942498483093e0f0c24b840903921204343845f246e3f2c320863d0e520002052c02b06a2015400483b10332031c0cb80a50f761ef43e1891b0c4206fc9c391f518fa08a472188c70aae2f64a21818300e63d24127833b04162f6c44640a586a200241d880a5270e31f411488c725e23e44a2140a5982a00240e283c31606029458d41c5982a2b145638acf06c607120ccc2670056015400483b1020210240e49237033107261a8835f270d06660cc8c15161a2d545a48b2b163a534c20c87f706c6142c61695631c6a2aac66c8605060e462a0ccc6ed03322d3c598853119c21ca46738beb04d607d20cccc15033231340e48b29185a072e3768e3508e507268be8c15038b558c71a8e1083332c545818b1b0e522f3c28583631ce6218c7088d01152200140f8890703322dba0dfcacf07862c6a0cbc60f1645031e56883c3163900ae02a80090056031c094c49f07821132063c00900aa00ac063824a82072b742508ae281cb205440b83eb0b261694149938c818f0024489806189622c62015c055018e0154259835100120ec4030802b270e47d41148e4306be231c2ab94430306093c223833b044d00ae44587bd0055018602a888b288212f40308859005631f4a59406192fa3054394882f105a) (ReplayFast.packedGroup 6 0xe143958ce91a3e008a04ec00100ae0256173809480af000417383530b12015c61391b51876112461c8499120a03c40d888570139028603383d9015a22d405080a4815b0f6400083530f7648dc76282530bf633da052c00106a6028e26293c32462179a050c00100ea162403cc21d043501d600082e717f6015c0364067800e019c03a8a55169e195c5808b23007e373485f882d12b606dc87b407580ce1f941ec804b2c1e001c259800106a601d4043809f05de421c16380791781027e04984c4810f0004173809500020b9c1a98589010e309c8da8c3b1872126407881b110220276409859f101a212c434407580ce001c133807500b2131467a93c30d321a5c95f85e7163245f41db8457070a008c674407580020b9c03a809585862a5c3a591f71072207203ac00105ce001c03383d906a6162402b91b5187630e424c81a701e206c42cf817e80cf001c3f2804b04be0a1c150858900ea024c03389792131019e25980670989024e9e187bd0b09019e00082e700ce021e00091f70c3a000417388390b2622dc73180f080eb001c0808c7300ea2d3c32b803f2ac620bc87b862f2256256c058924c80eb31cc02b806d1352131470285e727861a5c2c28f6d00e3567c36e406d80020b9c033cc3b08921214483800f0d6210d202bc001082647dc47284c91072014633c89de800f000407f80570906000400383d7290e0d4c21383731b32035c28c8849024a31943b8805080af0f5c0008353084e0dcc066915d00a3001c000842706a6576409283d7290e0dcc6cc80d70a322124632807106e201d42c488d300a2236a02ac00107be2cc456f8b2b07222cb2028cd990b120f5c1a9842706e65764a43807106e201d406b85190b3613fc34e88f50a91006628782390e523f6c71182710a56019a009c001084e0d4c896803c800f00041eb8427000e03fc009848308be154c00c804f00a2400c077815280a312040008427097600bc2888569041e28e41bc402f8002109c173809b26be128a00cc00101fe120c24e83df005e0dec04f90590bc2124c7e5863b1206241c0cd88651911004e000800701fe0f5c21381010032013c49c801303c224ec80184d90892054c61589d08027127400083df002600de02c84c5099227149e1907f02e246843958f6d1a5e2e4200cc001000e0f5c213849d06a600bc238920b013e416495e801908523974747822d0ffa0dcca30914d022d0066639800107be01642628e0511c64f0c008cd1f02e20062003c00107ae109c08080c11b7a001c015801104de117a015c33f084e304c23b893129f50046133801102ea01b491b40118022004e10180088023132402c84c519ea4f0c34c869716e61d9a004c001084e0b9c5bc8a97116a11242c489070d620d82003c0010182109c1eb8dbd093a04040148007108e080c9af82e700b233d43ba4001801200040098011111e4bd40158e4323ea060c8fe8557045217943f082f7046e1472015c0370022004c004849f0786125a008c0010012004c0088587035e04a2008c011002600241d88229209a0144052802b1c85014600882290002161c342800907622394209924b06f100b669391f48023002400980110002000c01680510251004600480110026015405280010006015a02ac0090026004405280010b0e000c043813a80230154008800080af004c095405580ae004c0008587000604ac02a40578002161c05980378002000c02b40138002002401b80931e1e3c8400480370126028c00080131e1d024e01b80010b0e002404982430001024e04e8c5d1e42028201bc0010b0e00241d88037012601dc3428095045218b428093d9145e238204ac009012600dc000858705e601da049c0c10002161c001814b02360afc02a80578102000201bc00107ea00041a887a911ae387c01b800e805717942a840278b4e170c2cb81a88037024432f400180120ec4000801b004e2d8497a8b5d00561f6c02b809305920cd444b89670452232c1ab8c6b09da40ec1bc81dd07fe17bc48386b11125024e0048027003600045ae802b00ae2d8497a80a50fb6021497983b10406241c358812b023a1d0c4108e8f11c6036c209886d05162062042c7db17a2043c74782ec80af002400d80c7004f006c00480271e1e00bc02b81e11276013c699809d02020ec4101816880af009c00d8009240612740b38d33013a32540f140278036000400483b10fb60cfc013893b00ae01dc0428049087222fc460883102da17540ec864920dd021608983b51ca6064a02bc93b067e1f6c060813f1b7a4c1430f8e79217620c40da93da804f000408980090036015c042802702ca1a3c036c4c511c220841474027803600040898057010a0cfc00483b10c8a02b402c806d004e215c4188905089201e46e540278002044c02b80090762006c32280ad010a0164036803b004e024c2e485d5012a075405e812d274606cc06c4095804e0004089805700120ec400d8645015a021402c806d012617542e4833f0fb639e401d80c50e8a25c405e812d025e03cc26788cb012a0de2062c0270002044c02b80090762006c32280ad010a016403680930baa172419f87db1cf200ec1ab80d701e64e8c062923b001503ce09684cf282d025614187b080db01b45a74093804e0cfc00087db117617340498057154e00241d8803b0036)) (q (ReplayFast.packedGroup 6 0x1df481a804b06fa446c01940658d62215c3378c6b11760c9417284a908261faa022cae30f8a2d0201fc0190002001c0d78035896606441a98035106a1cf404a82e701c203942c480d71cfe21ca01ac4b3004e1f7c0c883530066233439f87411c16055c1e980cb26e642ac8fb95c90896070a019c7df1d86526c8fb8073029e036c0d09372804f0d7c76187908033001c0138019089a117c2a98483007e189c01a80330ca230ac2408007008a1132019c4810c4e117c003849f02020dec03284fb0c6630b461586c722f611647eb803280cb001c022c49f1ade53dc05140358906001c24380350906001c24f8487209e1204080837b0bc201947d28c2d02863e6a01fc019000e117c0138129089a120c2a98045007e194438c80070252113424f803f09460ecc297810121fe028c317862d057a14247f740a38dda14bc000867900961444698804714f100fe2a68007093e040400083df06f6028c2498c4d0e5230b44b0896313b6459446289510062031401f917b016a00ca062c52f0c5e18b40588509136225a40f9827a807f124c62689f1136a26841bd86ed00020f7c33c869b007e05c40b585110bba12bc8168bcb0a51011600c845f04de006424380070906127c00080a3008900d63288c328033009c0038101000200d4062893901e203e452a8b4f15da2c8c598829916023bac6e685950a16012c00c85b716aa3a3c3a1886d10d103e601380c501e200d40d7800101f224e400380010cf2012c02c88e3138a05c434b810516362be45a5841f191e2724430884c820b24e40038b61000219e4025805911c61a5c0b889c5020203f4056957722fa0844302810501fe3e9422b82bc81e306bc1e68027018a24e401a8007000202cc14c81890c5a19e401f40b3982a00040788679007e016447181710d2e02cc209800107be55dc10782dd06f22e440668fa5040a2cb2079c93901e203cc06c40f181e20002079c0010cf200fc02c93e71c0a33c2062c1af006a009c003800101e603147828aed16462c046e680e3022b0b9c089c04b0b4e1df48fb82bb184d038e5a78b591dd61cac023907301c50316003854d01ea0314082c007182a03d43c180010cf2012c02c88e3020a044c087c7cb15ba2b64574917d021d04160b88059000e1a5c082811396362be45a5841f021f38dc1004105800e2d8408080fd22fa256c02f8955141e00c407f8457017a241461b8ae92072219a07fc20515f903f657880bd163d03d600080f501f323942628413010b0b9c042804a81eb4af4639800107be19e402589f900b2381468f88e30ec21d7c7b686991722256c3ab8afb00e22bf2025c353009503ce000854d006a009c00380a3257a31cc06c8b4f15da2c8c5aa8dcd22561ca454d805f12be2fac4f189a501e60b9c04a87530b12170c21a40f3969e2a6c394800107be01645ac8eeb0ec24c8c89082112829036600080d901e32394262841305ce02545fd858900d9036695e8c7306f6000433c803f00b2238c0b8869701b203be7028b1b16922d2c20f807081b34af402c88e31c0a31cc00083df0ec21d7c7b6928d0a122e444ad81f313b2255c05a8c2d1c6a18f4708853a818b238441083e100b1012e17380950095021643e8c26807f02542c486aa806b04041018027010a24e400384b3007e03140558b61013a0fb401a84c923424f0c063c0bd257d03160138085127200fc00083df00ce016401b84c5099246844e2841f278641fc0b8872b1dc234bc5b989b9209e2aec682403f800e040401f8b4e810b009c0038101010a2d3c782803f95da2c8c1258b471bae295432b803f11ca373421e895313ce570c2b94085835e0212051c7d911b217ec0514085800e12cc013808516c202ac1f687d911c6021c47093c3257e468405e87cb063902f639588e102e200041ef91b91dc2347c7b6805f12be2e444f189a508ae322c6478d67070a2184a0a40ab813a016467a8926810b00041e680850f764af420288d9014717f4050c4852a9502161e6800106a6028c033c00100ea02542c44027800e000401380850906019c38c80a10ee1019e03380850906009c00384090e31019e04284870906009c00380670ca2303a042c1af004f001c00080270a5e127c22f848301561bb403c85110bfe021424086270f9234c43af88271ade53dc53c40858906021423584930a4e1fb2055c26f00cf121c0038483093e000405080458d86124a013c001008a019c01380790156000403c8059000e02f40a488e30842107c60a84c50d2e26e406087c929762d2c57c86d1228a01aa060caf3165a38dc616806a817b000403c805904ce001c47189c5098a02b4059cb1b16962ca471a841f228a32a2056c69711c605c43b395770a1e142431590fb05ba2bcc26988c480f30d4c4d782e7012a1df4025c589001621542c98de8804f019c02283d900961f94042864317a2583c0398105004e4e8c09780cd0fca012c32186210dd1019e000804504ce10240568067014201e40c440a187b21f6c762933b0bf60e4a03cc05911c613140b88e0527ce46dc3b08f6d19e2008c5968b2b03e62f9a033c9af05ce01e44078752808b099c003810100ce02840528299169e2c8c5a38b310f921634888803d08420112052c09d014a05d426240a580b200041ef88e3006e1314210841f27864afc2f383b708ae) (q (ReplayFast.packedGroup 6 0x107c4708e050bce01c42c2409180ea127404b4011963631cc702805900020f7c470801111c501d63f4802500020b9c08980910032001c4478c73000202542c4807515da2d3c5aa8ad7168e2c8c32b93c90c5e3734394950325821bc4462850901621102048c001012a1624173800700321274213876d06c24d7c5bc86b10122112448381e315da2d5456b80ab84720e2a03ac075015502fe16d82df24c902ee0038aed15ae04dc59840b7884e0c6423a81508103001c5d986c7168d006600c80810032028e2c387e9004b1a1400083df009623943168421083e00948ae88e10b7e017c4a689e3130e44cc272887e8033006470280590146099c00388e318e613140b880970d0a1a5c20f805f13c601fc07780b70ebe14243b092f1053a07c4011407f80fe2d3a05bc0a300320164471826718e6025c262869701de10cc076407f93821d8200cc0a3000e31cc3f48001003201e404a80bb00ae2d1c45a8b4f16aa2b5c59186571602071c694848f0a9a42fc8958118803331cc00083df00321a148ae9163004e16546e6841f0c5a238406785bf0af2332402f894d000a395487b89e3130e01fc2f480b681770f2c051800718e600040a2807900ea2d3c5aa8ad71646195c5a393c90c5e3fac85f912b1ade0e843978beb02b5028e24e809701431274050804b8d0a012c47040a18002001c1ea8427028a0b9c1b0935f16f21ac42d840979c0a016400083df11c21a6434b8c7311c62e447b682d316922d3c5a593d32abd023e605833f01a2077c74786a080971a1400083df11ca18b41708025006316fc4794019800e2c8c56383f10031009e0648b548033001c00083df16462b1c58d8b1d20f60e740d5400b90c20ad2003c0070002002c0018015003200c428884a3009624bc31f8069118e124c01387310add012e018800106a60064061800b00060054025849303fe1f4c53d80bf085a212481d94488097002c018848700020d4c00c80c3089a000c00a84a30a2214bc3e28731047208ec42d885d0f2a1b7c4ed8be70a6e2aba013c6430c421e847618c6b23ee036c0ee81a10e4a05ec84940198002002c00180150b0e009c03480190a5e117c28884a309261ef406a40318486002a013c0010016000c00a8587000e0d4c00c852f093e117c28884a30bfe121c35988c520e60d246d58b950dbe1a0406f8527004e124c46a887514f600c409387db2c6a1ebc34980d7119a274a018c6b308be14bc22685531dce011c3ec848120463d7469040278f7a3cfa00cc2f50017001c00080190016120c018804b004e028438c40278096002c241877100020064005804b0906001c0138718809700c400c8001011e1cec3e980cb2936012a047c0310016120c00083530032030c226852f09261f1404784810dfa0e0c33287910945023e24183530186009c2d9803591b601ba018c00b090600041a980190186001c24380310d6e02ec249873b0fa60b2401a826110921e443288906806b002c00c8001000e00c42438483093e009c8a984a2806300041a980190186001c01a80a300621cec3e982c904c100c60008019000e002c01a8846801704040058a550b2a023c00580310032000404b8b550fa60b24025ce210095025e047800106a600640618031001609145988aed14aa1e5c37680010f2219945ac8ce719c24c8c33e8096811f001c00083530032030c018800b168e023c39d87d3059209844108e510145023e018800b166200041a9801901862bb452a8b550f2e002c1e6800106a6195c04788e48097028c3be858918ca012c39b897281431f4c39d8353079a1e4446c8b8f109202843cf400b835e00c400083530032030c003800b0e761f4ca4d80a31efa319413082230efa1624a27804b12e61f7419840a3906a31ac218814f01b6013e0d09092801700c400083530032030c003810100161bb460a804f11b620cc03787ff01462f8c57d8e370189013e0038c150dda0404000837b0f22199402780a3120a52dc6e683c11a260394076c9610189039643282b48147305422d80c50dea0f0405140c596a230b408340a388b6116460a8dcd0145013e00083df0e6a2c72005c019000e000400588db009e01be04a85890af5013e4d494992956115c600400b806200041a980190186013c00383cd06be1e440378849018a191486980e5012a0b9c5fd881d001616241fd806c81cb12843ba400b86a6025417385930b12035c205800b06de319a062c00705d62c546738b1c81870f64114904d270d00fe8fb8c3a806720d439e8e1b03fa214a018c1af007e000400c80270322001c06588db00622d5452a8aed16462c043e2823b10ae030c5ac813908aa03b482f40318002006401f80270196236c31086430dda06440038b610fbe04041a98031182a13f46e680c5120a241c42b86b1018619bc0198c6b0e7e1d0445d815705ca0d04189830f0821032e3ef873b059200cc032c77d009500c60008019007e188432186ed0322001c0138b610fbe04041a98c1500623734062890500ca241a062c45908b6028e61682128063001c00c81910002009c01f86210c861f7c1a98031120a241c42b86b10cde31ac45d82e506820c4c3f58073100a173c1b48ec3080a50da018c01903220004013803f000e2d84ab18af11c6e30b456e8c150a9a0404233896311de25444d382cf0062) (ReplayFast.packedGroup 6 0x1ac358898913723fdc16790c502221df406680430fe20dcc02a81df09a231ac389407f80020f7c35a807f0e62350c5318be280ff0e24574407780020f7c0f1807709622d545ac86df027101e60008427000e24cc6fa40778d722d1a023c001084e1274002804b05ce01bc9af88da806f1a148b1859511c218b47f5802f8b7e2ae200cc00700020f7c56b8ad10daa2b4a002c007000a125c00080190006005425185110b0e14bc8a381391b76124c03484868033001422f802f0a2234c4297807f089a011c00c80371371006604280050906006424f802f0a221fd455d8deb12c500de003807f009a0014226807700f200bc2ff84970032127c1e1845f00020d4c7e381c101a6010c086848101be1f64310803721fe53dc192827508921944280876111b228844109597075d02160028019093e38d4241407f80f200142418019093e001c24b802f0a221fd422f8d310bfe0f0c297800107be099c0448c37120e524403f8963134e26e40e08aa280ff14bc0dd819d2b62122a03cc0050906006424f8007092e00bc28887f508be34c42ff852f00020f7c24986630bba350cacf8db517c62564547819f134201e40238aa1060a034c2948bb90c9e18ba03cc0050032127c01785ff0906124cacf85110fea36d45f1819f010626744ac8d4315122f9a03bc0050906006424f8007092e00bc28887f508be34c42ff83c30a5e121c07d8077209e0a8c0538079089a258c4f889e513722a743708fc680f3001c24b849f0786120c2978267011224144838861030d01de002802f0a22120c243944b092500de0e090f9095d00be3f480050906000401781150192001400c849f08be00bc00081151f7a120c27d87e90e520e74acf894f118a278c00083df0acd00be00087e9000a001c24b8019093e0f0c241848701f6016c82782e7005e124c01b8449187647dc21885930cd500de4828c9116fd00be00284830032127c243845f073a010200cc005005e01fc24180851276006401b8091094500de002800700f1006649d86ed000a17fc288800708be006401b84a300ee11341388d31008e001c24b852f20e6181c334816b01a64312042c00508be01fc13780198002109c014801880ff12740028493005e144424185dd000a117c394848300020f7cacf924517c6298c0dc402f800200142138483000e125c017893b010a024403f408f92761db421383d5011d02460008427003211c4203402f8fd20014241845f090e016c017408988924d04328407f87e2128a03cc3f1092d00160028587042a028c002406784aa019623a81d2806f0004213800706a61f6c28383d5067e14cc5058eed01a20a2443b8e78804b0d4c509401b86a646d400d4019800e00049af869d079203740c040118012109c2c482c3152e39742fc881f0281002e0008427000e23641e489aa80130004003876d001a208447086790d1e04d442a86b103461802002c025098a1a14012805911c613140b889c5001200041ef800b000a1bb434b8019083e27244dc89e7133e2774008818900f2001c01b80651dc244846b3828c8023009402c80070022271426288e3000a1a5c0b8800107be00240058019083e26e4447804d00ce2bb45a78b591dd6038c7678ce90a0207cc4b58a21016a3472033c05911c6107c262869702e22714008806700f308145a540678a9a238c20f89b913ba27244eb8007009a0004209878300ce1cac77080bd0a02142407f8a21053a15041534067800e2b4c57482b5185a11641938905095a40e4084810b0ede18f2032c00700020f7cabb80370e5620045df81f119d900de5698ae915ea2cb2002c02500b2238c2628171138a00041ef85e70cae4f0c002872b1dc2011c68f8b911372277471a8abb185a44843fd400b804a016447184c502e227140048267000a01940c48067006e02b420f80ff1696002c6474067879602ca032c025000e0044262805911c6099c34b81710012153412f92f5006e107c00f8065169e2d64395807e80cb016447184c502e2271434b841f12b6264c4dc800701fe115c61b8065159e2d2c305806a80cb001c05e8ec71cad00160b88059138a179c32b93c319d21cac16e8d1f1372008c4ee800503e20a7200ccadd1636006458f405795fa32345a140378012001c97a802500b22c8c07e8b1a804b1fa40128037002200043a1886d2b46002404a806509660fb4470865700ce015a01bc7e900120094008803d114a000403c809c80131274025800700120224026801100b2238c26281710cf2271424e800107be00dc3aa869717220b6416e82552aee2b3c5728a9f165100de0048089000e004402c88e3098a127400083df006e179c32b93c3032a3c3c0634089800e004402c88e3098a05c44e28001084e12741ef87db07aa00ec025869717220b3c9b980dd02aa055c14588310e8a3b4484187b10a8602247814009802200043f4874310da568c004802500c9002600380a1009a1fa40088001004a191c173800900eb2de41b5814080e305543ec92b91e1a501429f81568033011c5c840118022161c10a80a3002301d402c923b00ea381402c8019000e0244447801111c2238c20f817118e601c45768b5515ae37b45ac8697264618ac5f589c904d227c2038c091003201c407a80d90a9a03ca038c07500b223842f393c31a6231cc02c88e30022)))) (q (q (ReplayFast.packedGroup 6 0x31ac35280410eba16240ab801a8063077c215402b801601e400e80050002396427c849d07be01143478c1511ca23841708821008200ac018862c8057000421383530056012e0d0837702ae08ac9b9402b8002109c003835301ba00ac3088c7480831cfc070402b800a1eec0008353019a0db431a850109e50076002800b0002396427c84270f761cf43b681fd04c620d476185df01c201cc31b80b70116003c5bc84b900b9002e00582f5003a00140058041182a00ac019805911c630b44b0804b0f7a2d2c58d841f1951012e005801d008200ac0198961182a031458e4033982a001400087e9022a1a142ca862d22c648ec50e85bf0eb20b84664402b801630540028093098a239447087e905c251bc31695630eb2332200ec005246e4af4000801d01ee00aa00ec005257a0cfc0008427246e1eec00e80331276393c203885708922414020c86f000900ce002809f0015007624e800500164af400083df011e024c13e400b800a117c3de8492800b001c000800b0b0e007446a8005092e00cc00a84a31b7618fc243403980f648ea00ec00b00060014000800b002a128c2888587092614bc06a40058002002c2c38033003a00540039163082600141a9924b1b3900ce001800a803b002c2c3849d0095002e0058033000a007424180390e320014005801d0066001c24b8039090619444828857093e1f4c16484a3000219540748ecb0efa327c31e88c91552053201cc0070946125c24183f1006b001c24b80270bc235da019c01d00160014016c8d9090600041cd8054803b001c0058497003a128c2498483000a00b424f865112b2144463e80ab089900b6003800b092e00742518483000a000472c85b307e200d200ec00b0906001401685dd1d42002c241800500f2127c0038497092600b42888be308b63134398959f010626746da9053151e26cc2938d430bba0dec297801d0dfa0ac4133902d0fbe18841818489019e3592016c493090601e424f8c4d000231f401681151d421dc442b87df0c4200ca016c4830082121a013c0070071002e0058005000e009c44792f500ae00b40024057800e009c97a888f1c8600048fa843123fa03741d8822913fe014e8fa843118d631f40294027800e000472c80791e1d002e0058005046a009a021c0430e1a1b646d0901e808f0004213800711b20f249058df50de60634611400b8016015c5918dcd004e0014000804716b2001c56b8c150e761f4c02a922316020244a7780e90c7a286461886d32102114c4fa89f311862abc64f8da109d20c2c3fd40578016009c0238005000230543c1805500ae1bb4031821900d501b642b822f150101ae0038ad315fa50c40748091120a327c1858b7e80c7001c60a800106a62bc458f8ac7185a558c71b806b1b4226244718ff7082601fc8624057982a018402b87f500c61d2436886cf1b9a025a031c7f5000e001460a8001209e0a8c05489f112c6018c00b841311c6239434a8da080c71f4c39d8229112e2f24410815d0cea238a02ac7d30e760d4c6c58589044609647108d5f179201c473484311c62102a005c027000a002c39d80070fa6488c01c8b468017009c0028007001600e60c7823e8017009c00287d3059200041a9800b0072109c24e8047000e30540f184b116862b345718e3701d230b4a3795630c7a01ac6d089b90a4e26244718ff71b1e431411780cd0f661d340d08e2f0631011e00280270002011c43c87d318fa21b40288577203200cc0f787b280a31f5c46c873b0fa621b4296901903de1eba023c005004e0004005800d86a600e439d88790fa620d443685772032003440a87b31d262d942d440438d0a458c91d85b50c59009e002800700863054013804700a22d5456b8b5916462c04048813880a3305402a807701da30540318afd28622fd407489050cda1e3464f4047804e001c60a8043000a011c5aa8ad716b22c8c6e68bd500da025c8a3805080db4c8c17f8de115d90146000800715ae00141a981bb01ce01f413484ab0c7618f467080cd08261afc2938b311c8606841bb8b470fbe188430884890a2e055a023c37b182a00041ef804700a203b4031c7f51b9a1cc45f1959f08b6025a028cdcd000e3054002874f15a62d446268fcb28de258415a8963083e36344e688e31042351c224805115d202fc031810b021218c431e85370a250146003800106a608a41e58c8717b20ea2023cb1d0e1e2c7a013c007008600140008353008e009c46d806f22c602148ae4047800a31f43f48c15008600045aa8b231b9a011c376811501761a143ef92270c59011e0038ad7000a1d3c5a386572792071c47085bf1b1a3322013c7e9182a011c6e680510d0a458c91d802720f613ec31682e1189a258c2df89b880a3001441a80010e7a386c04a858900da104c8fb805111c9011e0218005008e012c18a8060812f258c4f88da111c2238c34b86748123001c00083530376115405c84ab010b104c03fc0cd1b3901de0038ad115a625645614055963a2c7ca1b8af10e62298c6a1405382be0bdc6628972808f00045918b1d162a1fe4298811505d618e2021c0050002127472c80470032305403c804316aa2bb45ac8b010472014c09c4043893a00140008e59008e001c00c8c15009601e403b893b0dda109c1a9807f15ce2d4457d82d52ac630b471b80e91aee) (ReplayFast.packedGroup 6 0x1f242408193090e02bc02d400f8002002c74c8009000a1eec1a9800f03ee00d4251400f8002002c74c8427001200141ef855308be0cac00c819301350026008800b001200e42c34009801e00140048245000e004c787800b0022006c00e80330dda30543c18001002e018c209806b1b9a238c3fa882b0569007600480130016004400d800f000a1eec164873b04c2208441a802111c1006e005801100020f7c24e8c15003600dc013401b800200440058013001a109c00287bb001e38841648007003a16249b9814f02ae31ac04683f8801f006c007801100161cec761800123ee004c0048007002d006e00287bb0022002c164873b1d8601cc0ae849d003600041ef8c150d0a18b40179162803b002c11a8010803700143dd801100160b2439d8ec300e6001c004804d0002009c0a7864700e9003e00980110012002c000800d001d004e00287bb0022002c16480090f060004023805100aa00540098245003623844108c650f3a062c1c3401b802230543a7868b0086192a009c0110016000400287bb05921cec1a98ec30bfa47dc039848517490046004800b000200442c380690006007a008c009000a24e42a68f05002201640118cf511c6131400e84130cf205c43428c15003600a4087841f00262d2a00dc00b000a1eec000801b0e8e00940aa85fc8037002c00287bb00021624554801b0bfa1d140ab402380120014003800b0022016449c804d00020d4c67a84c50d0a019c00ec01d0009007e00284c50cfe007659f87cb15c5004600480051e0a001c0088033020601843e593c3278e38f2008c009000a002c0008f05093a01e4019801d0021004e3fa82b48013002c00287bb000e00041a980090e760b24114889718fa2f2442484312892037400981271bb1004e004800b0e7600143dd82291792000444b88492892001c06e843118fa0b24009934f26e5004e00080091cb2002c44b88210fae23841148849289231f4010923b0061002617a8009042a0024005803d0fd2002c3c180c880130024002801300b2007c0a484c511c619e40ba86970d32107c60a89b90046263400280ff0182115c3e4890500562d2a011c0010016001c1a988d926760f2c9a0825307de06c49388682803f004c02c8009000e002c1338783000a153412f92f5098a238c0b88c150d2e00a420f805f1372007c4fd87d100762d64580872b20e609c401183db0ec900ee0038c1501fe115c4828c370076182c075896280772b4c015ce35157500a600384c50d2e305402c88e302e2002c3c1800107be2c6c5638af1163e2e44074872b05a641cc31e8271055500860038c1511c6195c95f85e7027a018471a80e9083e286465440138012099c00580050f76000401e8115114a029425980868013002400c8685098a1a140058005000207ac00989fc80330f5400c800707aa0514000800b00924e4c01d8029084e0d4c3a182e7051e0d845bc8c271d1e538c4068ef506b613fc42540098002002c0148427093a064c0048685098a002c01e801d8dae0202004c001084e002c0c9854d079e002447040198002109c003835318ea1ab41b94009800e0f540a2800b00020f3c014849d0f060f7c34786970d324f0c95f8acd1482238c5c882d30012179c395880101d241cc31e82710bc50026004800b800a001c0008353001600642c3802109261f143e1844d090208a40298377003a037433d91b5090e343431f892f0c4231fa010c0010032161c0038021000600540158d27002d00ae00c8005000613e4000800b0f76001c1a98427182611dc78180dd06ee06845d685351c5e0cdc0f48e4f1e01008600c8587001600041a982290d0a458c209956a803b002c000822906a6014cab540198016001400080190926120c3e287c3089a120472c8c7d02be1774328890480330064005874f000a00ac27e80410d0a007431788e500421084021401d803a0012007c0050f76001c000873d03fa20d476180e11c361dec1a091f700e6088c02e808b0c6e003c61d848507b9010600c8005005613e4005804500ae000400284f900160d4c47288e108262084020804b000a1eec003800106a6033406e86350c2214041f24057800200143dd83530e7a07f441a82e7012a04540378ec301c2386c2c484b318de01cc1a083eb10963acc26040458002001427c800b06a619e43478045022a00c402b8377034218440a7815718d6010202bc621000e013400287bb000247dc21780531092327411180412a0e1c1c3d24031800e000408a80050f760d4c06680dd006218446b283e480630dbc029402b8032002c003800106a600ac34280310c5e03346938d9c806300ac34280050f76002c14a83cb0ad500ae0058229000a1eec0038001006200ac02b821f1c4201942d391f7289247fc1f240658452001c000835300ca0ddc06e801a80cb000463e8229000a1eec8fb843110922f2417b873f02ae25ca02bc00b000208a400287bb06a6014c1bb905b07c9014e00287bb000210bc2188804806300143dd800700020a5472188cd0e7e0374029402b801631f411480050f7600041a9802b11ca104c1bb809907c900ae00c85e70cae1a3c1a3401d9b0a2d5200cc0050016000472c84f9005600c43428079003a12741ef862f00320084069862d11ca00be01788e08063000421380050f76001c1a980650062)) (q (ReplayFast.packedGroup 3 0x1eec005801105921cec00480011cb211343e784811d8601cc007852f000e0f7c74c8483093a011c0068511015e121c0ef893b084e005c3f8818502f6013a00bc011000a1eec00582c90e7600240008e59089a1f3c2408ec300e6109c003804d001e14bc1ef8e9909061274023800d0a2202bc2438621049218dc49d81df071e0d4c748864d25723ad425c922e8027004400287bb00160b2439d80090002396422687cf09023b0c0398427000e0134007852f07be3a64241849d008e003428880af090e1884124863712763df438982230972022c01f4011801e0024000800b1d32120c213849d0a5e00141ef855308be) (q (ReplayFast.packedGroup 2 0x1400180150946002c0348487000e161c6dd8496800b0024006800b09060044002802d0e310016003800b00220024241800d092e127c00287bb0026128c328800e8027002c02a800080230024006800b000a154c22f87c90902097c25180890906127c00384970f76003e074890500da327a006c013000a) (ReplayFast.packedGroup 0 0x90002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438034 : (runProg 6 (evenMask 217) (s2438034,get4 s2438034 0) p2438034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h43 h58 h59 h60 h61 h64 h90 h106 h107 h120 h122 h125 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u44 := (R u60 (R u43 (R u42 Z2226 42) 43) 60)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438034 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2725 u61 61) u181 181),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z828 65),Z3816,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1462,(R u71 Z2004 71)⟩,⟨⟨(R u7 Z297 7),Z2844,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z978,Z3969,Z978,Z978⟩,Z1570,Z2333⟩,⟨⟨Z527,Z3231,Z527,Z527⟩,⟨(R u7 Z1118 7),Z4076,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1693,Z2462⟩,⟨⟨(R u70 Z674 70),Z3441,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1336,Z1850,(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2753,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u90 Z876 90),Z3901,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1497,(R u120 Z2054 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u120 Z2895 120),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1001,Z3991,Z1001,Z1001⟩,Z1590,Z2359⟩,⟨⟨Z564,(R Z3259 u125 125),Z564,Z564⟩,⟨(R u71 Z1156 71),Z4100,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1743 u106 106),Z2485⟩,⟨⟨(R Z709 u143 143),Z3519,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1365,Z1889,Z2630⟩⟩,⟨⟨⟨Z141,Z2786,Z141,Z141⟩,⟨Z916,Z3923,Z916,Z916⟩,Z1523,(R (R (R u43 (R Z2196 u41 41) 43) u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),(R u120 Z2911 120),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1045,Z4015,Z1045,Z1045⟩,Z1622,Z2390⟩,⟨⟨(R Z604 u5 5),Z3318,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1210,Z4141,Z1210,Z1210⟩,Z1778,(R u121 Z2523 121)⟩,⟨⟨Z751,Z3598,Z751,Z751⟩,(R u60 Z1393 60),(R u6 Z1925 6),Z2651⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2821,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z948,Z3944,Z948,Z948⟩,Z1547,Z2307⟩,⟨⟨Z477,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z477,Z477⟩,⟨(R u6 Z1077 6),Z4039,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,Z2424⟩,⟨⟨(R u6 Z638 6),Z3380,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u121 Z1261 121),(R (R Z1825 u44 44) u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z784,Z3665,Z784,Z784⟩,Z1429,(R u7 Z1968 7),(R u120 Z2686 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z835 65),Z3821,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1476 u125 125),Z2016⟩,⟨⟨(R u71 Z303 71),Z2849,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z983,Z3977,Z983,Z983⟩,Z1575,Z2337⟩,⟨⟨Z532,(R (R (R Z3236 u59 59) u64 64) u191 191),Z532,Z532⟩,⟨(R u7 Z1127 7),Z4082,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u42 Z1701 42),Z2468⟩,⟨⟨Z682,Z3469,Z682,Z682⟩,(R (R Z1346 u59 59) u155 155),Z1863,Z2606⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2761,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u90 Z886 90),Z3905,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1509,(R (R Z2112 u106 106) u107 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u120 Z2899 120),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1013,Z3999,Z1013,Z1013⟩,(R (R Z1609 u64 64) u160 160),Z2371⟩,⟨⟨Z574,(R u120 Z3292 120),Z574,Z574⟩,⟨Z1174,Z4106,Z1174,Z1174⟩,(R u43 Z1748 43),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z721 71),Z3546,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1371,(R Z1900 u69 69),Z2638⟩⟩,⟨⟨⟨Z164,(R u120 Z2791 120),Z164,Z164⟩,⟨Z925,Z3927,Z925,Z925⟩,Z1534,(R (R (R Z2273 u106 106) u107 107) u124 124)⟩,⟨⟨(R u65 Z412 65),(R u121 Z2937 121),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1054 u69 69),Z4020,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1626,(R u43 Z2395 43)⟩,⟨⟨Z610,Z3323,Z610,Z610⟩,⟨(R u57 Z1232 57),Z4147,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1797 u107 107),(R u121 Z2531 121)⟩,⟨⟨Z760,Z3611,Z760,Z760⟩,(R u90 Z1402 90),(R u70 Z1941 70),(R u60 Z2661 60)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z2830 u56 56),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,Z3951,Z952,Z952⟩,Z1553,Z2315⟩,⟨⟨(R u43 Z484 43),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u70 Z1091 70),Z4043,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1653 1),(R Z2433 u107 107)⟩,⟨⟨(R u6 Z647 6),Z3386,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1306 90),Z1830,Z2568⟩,⟨⟨Z790,Z3691,Z790,Z790⟩,Z1439,(R u7 Z1976 7),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3854,Z849,Z849⟩,(R Z1480 u125 125),Z2038⟩,⟨⟨(R u71 Z311 71),(R u120 Z2887 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z991,Z3981,Z991,Z991⟩,Z1581,(R u42 Z2342 42)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3245,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u71 Z1142 71),Z4088,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u42 Z1710 42),Z2473⟩,⟨⟨(R u7 Z694 7),Z3488,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1353,(R Z1875 u5 5),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2776 u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3911,Z900,Z900⟩,(R u90 Z1513 90),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z376 1),(R u120 Z2903 120),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1027 u5 5),Z4003,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1614,Z2382⟩,⟨⟨Z578,(R u120 Z3299 120),Z578,Z578⟩,⟨(R u120 Z1193 120),Z4112,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u43 Z1754 43),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z729 71),Z3555,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1375,(R u6 Z1912 6),Z2642⟩⟩,⟨⟨⟨Z190,Z2796,Z190,Z190⟩,⟨Z931,Z3935,Z931,Z931⟩,Z1538,(R (R (R Z2297 u41 41) u61 61) u173 173)⟩,⟨⟨(R u42 Z428 42),(R u121 Z2944 121),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u6 Z1060 6),Z4026,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1630,(R u43 Z2401 43)⟩,⟨⟨Z618,Z3351,Z618,Z618⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4153,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1802,Z2542⟩,⟨⟨Z768,Z3635,Z768,Z768⟩,Z1407,(R u70 Z1949 70),(R Z2670 u56 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2835 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z958,Z3955,Z958,Z958⟩,Z1561,(R Z2325 u125 125)⟩,⟨⟨Z501,Z3200,Z501,Z501⟩,⟨(R u70 Z1099 70),Z4064,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1675 65),Z2439⟩,⟨⟨(R u6 Z653 6),Z3413,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u90 Z1317 90) u122 122),Z1836,Z2579⟩,⟨⟨(R u1 Z798 1),Z3749,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z1991 71),Z2706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2749,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z870 u26 26),Z3897,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1485,(R u120 Z2045 120)⟩,⟨⟨Z315,(R u120 Z2891 120),Z315,Z315⟩,⟨Z997,Z3987,Z997,Z997⟩,Z1585,(R u42 Z2348 42)⟩,⟨⟨Z557,Z3255,Z557,Z557⟩,⟨(R u71 Z1150 71),Z4094,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1725,Z2480⟩,⟨⟨(R u7 Z701 7),Z3500,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1357,Z1881,(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2782 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z3915,Z907,Z907⟩,(R u90 Z1518 90),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R (R Z391 u41 41) u137 137),(R u120 Z2907 120),(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,⟨Z1037,Z4011,Z1037,Z1037⟩,Z1618,Z2386⟩,⟨⟨Z596,Z3306,Z596,Z596⟩,⟨Z1200,Z4135,Z1200,Z1200⟩,(R u43 Z1763 43),(R u57 Z2506 57)⟩,⟨⟨Z739,Z3561,Z739,Z739⟩,Z1383,(R u6 Z1920 6),Z2646⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2817,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z939,Z3939,Z939,Z939⟩,Z1543,(R (R (R Z2302 u41 41) u61 61) u173 173)⟩,⟨⟨(R u90 Z453 90),(R u121 Z3040 121),(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u6 Z1071 6),Z4033,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1636,Z2412⟩,⟨⟨(R Z627 u69 69),Z3373,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1255 121),Z4161,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1812,Z2553⟩,⟨⟨Z775,Z3645,Z775,Z775⟩,(R u90 Z1415 90),Z1958,(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u120 Z2839 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z973 u148 148),Z3965,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1565,Z2329⟩,⟨⟨(R Z522 u107 107),(R (R Z3207 u122 122) u125 125),(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1105,Z4070,Z1105,Z1105⟩,(R u65 Z1682 65),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z667 70),Z3422,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u90 Z1321 90) u122 122),Z1846,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z808 1),Z3757,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z1999 71),Z2713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2726 u61 61) u181 181),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3817,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1465,Z2005⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2845,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,Z3970,Z980,Z980⟩,Z1571,(R u42 Z2334 42)⟩,⟨⟨Z528,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z528,Z528⟩,⟨(R u7 Z1120 7),Z4077,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u42 Z1695 42),Z2464⟩,⟨⟨(R u70 Z676 70),Z3443,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1339,Z1851,Z2594⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2758,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u90 Z880 90),Z3902,(R u90 Z880 90),(R u90 Z880 90)⟩,(R Z1502 u26 26),Z2059⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u120 Z2896 120),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1002,Z3992,Z1002,Z1002⟩,Z1595,Z2363⟩,⟨⟨Z566,(R Z3260 u125 125),Z566,Z566⟩,⟨Z1158,Z4101,Z1158,Z1158⟩,(R Z1744 u106 106),Z2486⟩,⟨⟨(R u71 Z714 71),Z3522,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1368,Z1890,Z2632⟩⟩,⟨⟨⟨Z161,Z2787,Z161,Z161⟩,⟨Z919,Z3924,Z919,Z919⟩,(R u90 Z1525 90),Z2267⟩,⟨⟨(R u65 Z408 65),(R u57 Z2927 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1048,Z4017,Z1048,Z1048⟩,Z1623,Z2392⟩,⟨⟨(R Z605 u5 5),Z3319,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1216,Z4142,Z1216,Z1216⟩,Z1784,(R u121 Z2525 121)⟩,⟨⟨Z752,Z3602,Z752,Z752⟩,(R u60 Z1394 60),(R u70 Z1935 70),(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2823,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z949,Z3945,Z949,Z949⟩,Z1549,Z2309⟩,⟨⟨(R u43 Z478 43),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R Z1079 u150 150),Z4040,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u1 Z1644 1),(R Z2429 u107 107)⟩,⟨⟨(R u6 Z641 6),Z3382,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u90 Z1296 90),Z1826,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z786,Z3670,Z786,Z786⟩,Z1430,(R u7 Z1971 7),Z2689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z837 65),Z3823,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1477 u125 125),Z2022⟩,⟨⟨(R u71 Z308 71),Z2850,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z3978,Z986,Z986⟩,Z1576,Z2339⟩,⟨⟨Z538,(R (R (R Z3237 u59 59) u61 61) u191 191),Z538,Z538⟩,⟨(R u7 Z1129 7),Z4083,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u42 Z1704 42),Z2469⟩,⟨⟨Z686,Z3470,Z686,Z686⟩,(R (R Z1347 u59 59) u155 155),Z1866,Z2610⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2762,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u90 Z889 90),Z3906,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1510,(R u42 Z2135 42)⟩,⟨⟨Z368,(R u120 Z2900 120),Z368,Z368⟩,⟨Z1019,Z4000,Z1019,Z1019⟩,(R (R Z1610 u64 64) u160 160),(R Z2377 u106 106)⟩,⟨⟨Z575,Z3293,Z575,Z575⟩,⟨(R Z1186 u56 56),Z4107,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1749,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z723 71),Z3547,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1372,(R Z1901 u69 69),Z2639⟩⟩,⟨⟨⟨Z187,(R u120 Z2792 120),Z187,Z187⟩,⟨Z926,Z3928,Z926,Z926⟩,Z1535,(R (R Z2275 u106 106) u124 124)⟩,⟨⟨Z417,(R u121 Z2938 121),Z417,Z417⟩,⟨(R Z1055 u69 69),Z4023,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1627,Z2396⟩,⟨⟨Z612,Z3325,Z612,Z612⟩,⟨(R u57 Z1234 57),Z4148,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1798 u107 107),(R u121 Z2532 121)⟩,⟨⟨Z761,Z3613,Z761,Z761⟩,(R u90 Z1403 90),(R u70 Z1944 70),(R u60 Z2662 60)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z2831 u56 56),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z953,Z3952,Z953,Z953⟩,Z1555,Z2317⟩,⟨⟨(R u43 Z490 43),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u70 Z1093 70),Z4046,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1661 u41 41) u161 161),(R Z2434 u107 107)⟩,⟨⟨(R u6 Z648 6),Z3388,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u90 Z1307 90),Z1831,Z2570⟩,⟨⟨Z791,Z3696,Z791,Z791⟩,Z1440,(R u7 Z1977 7),Z2701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2745,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z852,Z3866,Z852,Z852⟩,Z1481,(R u120 Z2040 120)⟩,⟨⟨(R u71 Z312 71),(R u120 Z2888 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z3982,Z992,Z992⟩,Z1582,Z2343⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3246,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u71 Z1144 71),Z4089,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1716,Z2474⟩,⟨⟨(R u7 Z695 7),Z3491,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1354,(R Z1876 u5 5),(R Z2617 u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2777 u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3912,Z902,Z902⟩,(R u90 Z1514 90),(R (R (R u42 (R Z2142 u41 41) 42) u58 58) u170 170)⟩,⟨⟨(R u1 Z379 1),(R u120 Z2904 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1032,Z4004,Z1032,Z1032⟩,Z1615,(R u43 Z2383 43)⟩,⟨⟨Z579,Z3300,Z579,Z579⟩,⟨Z1194,Z4132,Z1194,Z1194⟩,(R u43 Z1757 43),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z730 71),Z3557,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1380,(R u6 Z1914 6),Z2643⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2797,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z933,Z3936,Z933,Z933⟩,Z1539,(R (R (R Z2299 u41 41) u61 61) u173 173)⟩,⟨⟨(R u42 Z434 42),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u6 Z1065 6),Z4027,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1631,Z2406⟩,⟨⟨Z619,Z3352,Z619,Z619⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4156,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1803,Z2547⟩,⟨⟨Z769,Z3641,Z769,Z769⟩,Z1409,(R u70 Z1950 70),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2836 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z959,Z3956,Z959,Z959⟩,Z1562,(R Z2326 u125 125)⟩,⟨⟨Z503,Z3204,Z503,Z503⟩,⟨(R u70 Z1100 70),Z4065,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1676 65),Z2444⟩,⟨⟨(R Z656 u142 142),Z3415,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R u90 Z1318 90) u122 122),Z1837,Z2580⟩,⟨⟨(R u1 Z800 1),Z3750,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z1993 71),Z2707⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2750 u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3898,Z872,Z872⟩,Z1490,Z2048⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z2892 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z998,Z3988,Z998,Z998⟩,Z1586,Z2353⟩,⟨⟨Z558,Z3256,Z558,Z558⟩,⟨(R u71 Z1152 71),Z4095,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1731,Z2482⟩,⟨⟨(R u7 Z703 7),Z3501,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1358,Z1883,Z2623⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2783 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z3916,Z909,Z909⟩,(R u90 Z1519 90),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z396 65),(R u120 Z2908 120),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z4012,Z1039,Z1039⟩,Z1619,(R u43 Z2387 43)⟩,⟨⟨Z599,(R u120 Z3310 120),Z599,Z599⟩,⟨(R u120 Z1202 120),Z4138,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1769,(R u121 Z2516 121)⟩,⟨⟨Z745,Z3581,Z745,Z745⟩,(R u60 Z1384 60),(R u6 Z1921 6),Z2647⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2818,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z942,Z3940,Z942,Z942⟩,Z1544,Z2303⟩,⟨⟨(R u90 Z459 90),(R (R Z3050 u107 107) u124 124),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u6 Z1073 6),Z4034,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1637,Z2416⟩,⟨⟨(R Z628 u69 69),Z3375,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1257 121),Z4167,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R (R Z1820 u44 44) u164 164),Z2554⟩,⟨⟨Z777,Z3651,Z777,Z777⟩,Z1418,(R u7 Z1962 7),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u120 Z2840 120),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z975 u148 148),Z3966,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1566,(R u42 Z2330 42)⟩,⟨⟨(R Z524 u107 107),(R Z3208 u125 125),(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1110,Z4071,Z1110,Z1110⟩,(R u65 Z1684 65),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z668 70),Z3424,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1322,Z1847,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3800,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1456,(R u71 Z2000 71),(R (R Z2721 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2729,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z832 65),Z3818,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1468,Z2011⟩,⟨⟨(R u71 Z301 71),Z2846,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z981,Z3975,Z981,Z981⟩,Z1572,(R u42 Z2335 42)⟩,⟨⟨Z529,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z529,Z529⟩,⟨(R u7 Z1122 7),Z4078,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1696,Z2465⟩,⟨⟨(R u70 Z677 70),Z3445,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1344 u59 59) u155 155),Z1852,Z2597⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2759,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u90 Z882 90),Z3903,(R u90 Z882 90),(R u90 Z882 90)⟩,(R Z1506 u26 26),(R u121 Z2107 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u120 Z2897 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1003,Z3997,Z1003,Z1003⟩,Z1599,Z2365⟩,⟨⟨Z567,(R Z3261 u125 125),Z567,Z567⟩,⟨Z1163,Z4104,Z1163,Z1163⟩,(R Z1745 u106 106),Z2487⟩,⟨⟨(R u71 Z717 71),Z3524,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1369,Z1892,Z2633⟩⟩,⟨⟨⟨Z162,Z2788,Z162,Z162⟩,⟨Z921,Z3925,Z921,Z921⟩,(R u90 Z1526 90),(R (R (R Z2270 u106 106) u107 107) u124 124)⟩,⟨⟨(R u65 Z409 65),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1051 u69 69),Z4018,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1624,(R u43 Z2393 43)⟩,⟨⟨Z607,Z3320,Z607,Z607⟩,⟨(R u57 Z1229 57),Z4145,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1794 u107 107),(R u121 Z2528 121)⟩,⟨⟨Z755,Z3603,Z755,Z755⟩,(R u60 Z1395 60),(R u70 Z1938 70),(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2824,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z950,Z3946,Z950,Z950⟩,Z1550,Z2311⟩,⟨⟨Z480,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z480,Z480⟩,⟨(R u70 Z1086 70),Z4041,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),(R Z2430 u107 107)⟩,⟨⟨(R u6 Z642 6),Z3384,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u90 Z1300 90),Z1827,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z787,Z3689,Z787,Z787⟩,Z1431,(R u7 Z1973 7),(R u120 Z2692 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2736,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z840,Z3824,Z840,Z840⟩,(R Z1478 u125 125),(R Z2034 u56 56)⟩,⟨⟨(R u71 Z309 71),Z2858,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z988,Z3979,Z988,Z988⟩,Z1578,(R u42 Z2340 42)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3243,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u7 Z1130 7),Z4084,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1705,Z2470⟩,⟨⟨(R u7 Z688 7),Z3472,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1349,Z1869,Z2613⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2770,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z3909,Z894,Z894⟩,Z1511,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z370 1),(R u120 Z2901 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1022,Z4001,Z1022,Z1022⟩,(R (R Z1612 u64 64) u160 160),(R Z2380 u106 106)⟩,⟨⟨Z576,Z3294,Z576,Z576⟩,⟨(R Z1187 u56 56),Z4108,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u43 Z1751 43),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z726 71),Z3550,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1373,(R Z1903 u69 69),Z2640⟩⟩,⟨⟨⟨Z188,(R u120 Z2793 120),Z188,Z188⟩,⟨Z928,Z3929,Z928,Z928⟩,Z1536,Z2276⟩,⟨⟨Z421,(R u121 Z2942 121),Z421,Z421⟩,⟨(R Z1056 u69 69),Z4024,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1628,Z2398⟩,⟨⟨Z613,Z3327,Z613,Z613⟩,⟨(R u57 Z1235 57),Z4151,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1799,Z2537⟩,⟨⟨Z763,Z3632,Z763,Z763⟩,(R u90 Z1404 90),(R u70 Z1946 70),Z2663⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2833 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z954,Z3953,Z954,Z954⟩,Z1558,Z2320⟩,⟨⟨(R u43 Z493 43),Z3198,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u70 Z1095 70),Z4047,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),Z2435⟩,⟨⟨(R u6 Z650 6),Z3390,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u90 Z1309 90),Z1832,Z2571⟩,⟨⟨Z792,Z3742,Z792,Z792⟩,Z1445,(R u7 Z1978 7),Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2747 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3868,Z858,Z858⟩,Z1483,Z2042⟩,⟨⟨(R u71 Z313 71),(R u120 Z2889 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z993,Z3985,Z993,Z993⟩,Z1583,Z2345⟩,⟨⟨Z554,Z3247,Z554,Z554⟩,⟨(R u71 Z1146 71),Z4090,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1720,Z2475⟩,⟨⟨(R u7 Z697 7),Z3495,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1355,Z1879,(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2780 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3913,Z903,Z903⟩,Z1516,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z382 1),(R u120 Z2905 120),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1034,Z4005,Z1034,Z1034⟩,Z1616,Z2384⟩,⟨⟨Z580,(R u120 Z3304 120),Z580,Z580⟩,⟨(R u120 Z1196 120),Z4133,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1758,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z732 71),Z3559,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1381,(R u6 Z1915 6),Z2644⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2804,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z935,Z3937,Z935,Z935⟩,Z1540,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R Z442 u26 26),(R u121 Z3036 121),(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u6 Z1067 6),Z4030,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,Z2410⟩,⟨⟨Z622,Z3353,Z622,Z622⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4157,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1805,Z2548⟩,⟨⟨Z771,Z3642,Z771,Z771⟩,(R u90 Z1412 90),(R u70 Z1951 70),Z2676⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z2837 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z963,Z3962,Z963,Z963⟩,Z1563,(R Z2327 u125 125)⟩,⟨⟨Z506,(R (R Z3205 u122 122) u125 125),Z506,Z506⟩,⟨(R u70 Z1102 70),Z4068,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1679 65),Z2450⟩,⟨⟨(R u70 Z661 70),Z3417,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u90 Z1319 90) u122 122),Z1839,Z2583⟩,⟨⟨(R u1 Z804 1),Z3753,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z1994 71),Z2710⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2751 u125 125),Z35,Z35⟩,⟨(R u90 Z873 90),Z3899,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1491,(R u120 Z2049 120)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u120 Z2893 120),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z999,Z3989,Z999,Z999⟩,Z1587,Z2357⟩,⟨⟨Z560,Z3257,Z560,Z560⟩,⟨(R u71 Z1153 71),Z4096,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1741 u106 106),Z2483⟩,⟨⟨(R u7 Z704 7),Z3505,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1359,Z1884,Z2624⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2784,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z3921,Z911,Z911⟩,(R u90 Z1520 90),(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z399 65),(R u120 Z2909 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z4013,Z1041,Z1041⟩,Z1620,(R u43 Z2388 43)⟩,⟨⟨(R Z601 u5 5),(R Z3313 u124 124),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u120 Z1204 120),Z4139,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1773,(R u121 Z2519 121)⟩,⟨⟨Z746,Z3582,Z746,Z746⟩,(R u60 Z1385 60),(R u6 Z1923 6),(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2819,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z945,Z3941,Z945,Z945⟩,Z1545,Z2304⟩,⟨⟨(R Z469 u106 106),Z3158,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u6 Z1074 6),Z4035,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1638,Z2418⟩,⟨⟨Z633,Z3376,Z633,Z633⟩,(R u121 Z1258 121),(R (R Z1823 u44 44) u164 164),Z2560⟩,⟨⟨Z778,Z3661,Z778,Z778⟩,(R Z1426 u124 124),(R u7 Z1965 7),Z2683⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u120 Z2841 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z976 u148 148),Z3967,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1567,Z2331⟩,⟨⟨(R Z525 u107 107),(R (R Z3209 u122 122) u125 125),(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u7 Z1113 7),Z4072,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1685 65),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z670 70),Z3425,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1333,Z1848,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z821 65),Z3810,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1457,(R u71 Z2002 71),(R (R Z2722 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2730,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z834 65),Z3820,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1475,Z2013⟩,⟨⟨(R u71 Z302 71),Z2847,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z3976,Z982,Z982⟩,Z1573,(R u42 Z2336 42)⟩,⟨⟨Z530,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z530,Z530⟩,⟨(R u7 Z1126 7),Z4081,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u42 Z1698 42),Z2467⟩,⟨⟨(R u70 Z679 70),Z3446,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1345 u59 59) u155 155),Z1860,Z2601⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2760,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3904,Z884,Z884⟩,(R u90 Z1508 90),(R u121 Z2109 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u120 Z2898 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1004,Z3998,Z1004,Z1004⟩,Z1601,Z2369⟩,⟨⟨Z569,(R Z3263 u125 125),Z569,Z569⟩,⟨Z1168,Z4105,Z1168,Z1168⟩,Z1746,Z2488⟩,⟨⟨(R u71 Z720 71),Z3545,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1370,Z1895,Z2637⟩⟩,⟨⟨⟨Z163,(R u120 Z2790 120),Z163,Z163⟩,⟨Z924,Z3926,Z924,Z924⟩,Z1531,(R (R (R Z2272 u106 106) u107 107) u124 124)⟩,⟨⟨(R u65 Z411 65),(R u121 Z2936 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1053 u69 69),Z4019,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1625,(R u43 Z2394 43)⟩,⟨⟨Z609,Z3321,Z609,Z609⟩,⟨(R u57 Z1231 57),Z4146,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1796 u107 107),(R u121 Z2529 121)⟩,⟨⟨Z758,Z3610,Z758,Z758⟩,(R Z1396 u26 26),(R u70 Z1940 70),Z2657⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2829 u56 56),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z3950,Z951,Z951⟩,Z1552,Z2313⟩,⟨⟨(R u43 Z481 43),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u70 Z1089 70),Z4042,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1650 1),(R Z2431 u107 107)⟩,⟨⟨(R u6 Z644 6),Z3385,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u90 Z1301 90),Z1828,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z789,Z3690,Z789,Z789⟩,Z1434,(R u7 Z1974 7),(R Z2697 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z3825,Z845,Z845⟩,(R Z1479 u125 125),(R Z2035 u56 56)⟩,⟨⟨(R u71 Z310 71),(R u120 Z2886 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z990,Z3980,Z990,Z990⟩,Z1579,(R u42 Z2341 42)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3244,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u71 Z1139 71),Z4085,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u42 Z1707 42),Z2471⟩,⟨⟨(R u7 Z691 7),Z3473,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1350,(R Z1874 u5 5),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨Z88,Z2771,Z88,Z88⟩,⟨Z898,Z3910,Z898,Z898⟩,(R u90 Z1512 90),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z373 1),(R u120 Z2902 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1025 u5 5),Z4002,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1613 u64 64) u160 160),(R Z2381 u106 106)⟩,⟨⟨Z577,(R u120 Z3298 120),Z577,Z577⟩,⟨Z1191,Z4111,Z1191,Z1191⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z727 71),Z3553,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1374,Z1905,Z2641⟩⟩,⟨⟨⟨Z189,(R u120 Z2794 120),Z189,Z189⟩,⟨Z929,Z3930,Z929,Z929⟩,Z1537,Z2278⟩,⟨⟨(R u42 Z425 42),(R u121 Z2943 121),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1057,Z4025,Z1057,Z1057⟩,Z1629,(R u43 Z2399 43)⟩,⟨⟨Z616,Z3328,Z616,Z616⟩,⟨(R Z1237 u26 26),Z4152,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1800,Z2541⟩,⟨⟨Z766,Z3633,Z766,Z766⟩,Z1406,(R u70 Z1947 70),(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2834 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z957,Z3954,Z957,Z957⟩,Z1560,(R Z2323 u125 125)⟩,⟨⟨Z495,Z3199,Z495,Z495⟩,⟨(R u70 Z1097 70),Z4063,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),Z2437⟩,⟨⟨(R u6 Z651 6),Z3412,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u90 Z1312 90),Z1833,Z2577⟩,⟨⟨(R u1 Z795 1),Z3743,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1449 u157 157),(R u71 Z1988 71),Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2748 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z866 u26 26),Z3896,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1484,(R u120 Z2043 120)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 Z2890 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z995,Z3986,Z995,Z995⟩,Z1584,(R u42 Z2346 42)⟩,⟨⟨Z556,Z3254,Z556,Z556⟩,⟨(R u71 Z1148 71),Z4093,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1722,Z2476⟩,⟨⟨(R u7 Z700 7),Z3498,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1356,Z1880,(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2781 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3914,Z905,Z905⟩,Z1517,(R u43 Z2188 43)⟩,⟨⟨(R u1 Z385 1),(R u120 Z2906 120),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1035,Z4006,Z1035,Z1035⟩,Z1617,Z2385⟩,⟨⟨Z590,(R u120 Z3305 120),Z590,Z590⟩,⟨(R u120 Z1198 120),Z4134,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u43 Z1760 43),(R u57 Z2505 57)⟩,⟨⟨Z735,Z3560,Z735,Z735⟩,(R u60 Z1382 60),(R u6 Z1918 6),Z2645⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2806,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,Z3938,Z937,Z937⟩,Z1541,(R (R (R Z2301 u41 41) u61 61) u173 173)⟩,⟨⟨(R u90 Z450 90),(R u121 Z3038 121),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u6 Z1069 6),Z4031,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,Z2411⟩,⟨⟨Z625,Z3372,Z625,Z625⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4160,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1806,Z2551⟩,⟨⟨Z772,Z3644,Z772,Z772⟩,(R u90 Z1413 90),Z1952,Z2677⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z2838 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z972 u148 148),Z3964,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1564,(R Z2328 u125 125)⟩,⟨⟨Z512,(R (R Z3206 u122 122) u125 125),Z512,Z512⟩,⟨(R u70 Z1103 70),Z4069,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1681 65),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z664 70),Z3420,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u90 Z1320 90) u122 122),Z1842,Z2586⟩,⟨⟨(R u1 Z806 1),Z3756,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z1997 71),Z2712⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2752 u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,Z3900,Z875,Z875⟩,Z1496,(R u120 Z2051 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u120 Z2894 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1000,Z3990,Z1000,Z1000⟩,Z1589,Z2358⟩,⟨⟨Z563,(R Z3258 u125 125),Z563,Z563⟩,⟨(R u71 Z1155 71),Z4097,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1742,Z2484⟩,⟨⟨(R u7 Z706 7),Z3517,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1360,Z1886,Z2625⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2785,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z3922,Z913,Z913⟩,Z1522,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z403 65),(R u120 Z2910 120),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1043,Z4014,Z1043,Z1043⟩,Z1621,(R u43 Z2389 43)⟩,⟨⟨(R Z602 u5 5),Z3317,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u120 Z1207 120),Z4140,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1775,(R u121 Z2522 121)⟩,⟨⟨Z749,Z3586,Z749,Z749⟩,Z1392,(R u6 Z1924 6),Z2650⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2820,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z947,Z3942,Z947,Z947⟩,Z1546,Z2306⟩,⟨⟨Z474,Z3178,Z474,Z474⟩,⟨(R u6 Z1076 6),Z4036,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1639,Z2422⟩,⟨⟨(R u6 Z635 6),Z3378,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u121 Z1260 121),(R (R Z1824 u44 44) u164 164),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z781,Z3663,Z781,Z781⟩,Z1428,(R u7 Z1967 7),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2843,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z977 u148 148),Z3968,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1569,Z2332⟩,⟨⟨(R Z526 u107 107),Z3211,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u7 Z1116 7),Z4075,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1687,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z673 70),Z3427,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1334,Z1849,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z824 65),Z3811,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1460,(R u71 Z2003 71),(R (R Z2724 u61 61) u181 181)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438034 ok2438034)
