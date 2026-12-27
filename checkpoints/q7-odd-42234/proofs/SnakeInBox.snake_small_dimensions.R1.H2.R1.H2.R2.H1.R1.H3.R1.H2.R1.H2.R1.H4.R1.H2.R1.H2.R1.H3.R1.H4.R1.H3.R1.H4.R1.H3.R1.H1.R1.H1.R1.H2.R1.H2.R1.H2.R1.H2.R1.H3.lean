import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2449783 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69826438225983) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 1105937) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705591) (lf 6107521051)) (node (node (lf 1433745) (lf 3162391) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 119858042454056) (lf 4094042157) (lf 4094042157)) (lf 4899528771) (lf 9371954918371161194654)) (node (node (lf 100615985488019) (lf 3227973) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388627) (lf 123159932829786) (lf 12282388627) (lf 12282388627)) (lf 1695823) (lf 991305)) (node (node (lf 4228128799) (lf 3424627) (lf 4228128799) (lf 4228128799)) (lf 33539064422427) (lf 118761551708308) (lf 8523735087))) (node (node (node (lf 873787397950718084) (lf 1153061708849987774) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059360931) (lf 14630469639) (lf 100617059360931) (lf 100617059360931)) (lf 1144019320927797406) (lf 6510305309)) (node (node (lf 1712273) (lf 3227941) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 136351522422836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120453701) (lf 1153045214564909264)) (node (node (lf 14563844233) (lf 3375445) (lf 14563844233) (lf 14563844233)) (node (lf 99517816152213) (lf 138554169589866) (lf 99517816152213) (lf 99517816152213)) (lf 16040845519) (lf 13355938164705535475754)) (node (node (lf 14966579351) (lf 3416479) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 122609976631447) (lf 17248690353))) (node (node (node (lf 1237127) (lf 3195139) (lf 1237127) (lf 1237127)) (node (lf 792726454291169416) (lf 12080021521) (lf 792726454291169416) (lf 792726454291169416)) (lf 14161584323) (lf 69825498701915)) (node (node (lf 12013756563) (lf 3260721) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 117660227125306) (lf 11745452199) (lf 11745452199)) (lf 58829979623499) (lf 15369789635)) (node (node (lf 87421711769747) (lf 3342685) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579116744491030) (lf 1728595) (lf 68726792478821)) (node (node (lf 3422904355) (lf 1187845) (lf 3422904355) (lf 3422904355)) (lf 4094074925) (lf 66526426882121) (lf 1728691))) (node (node (node (lf 1679505) (lf 3195149) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 15301640209) (lf 129204227498147) (lf 129204227498147)) (lf 97926681115943859833552900) (lf 140202833862875)) (node (node (lf 14295670933) (lf 3359035) (lf 14295670933) (lf 14295670933)) (node (lf 3691421747) (lf 139651399532616) (lf 3691421747) (lf 3691421747)) (lf 1053955576194228418) (lf 125909249589412)) (node (node (lf 237595) (lf 3539303) (lf 237595) (lf 237595)) (lf 3825639465) (lf 14430134419) (lf 139104127639757)) (node (node (lf 55528357437477) (lf 14362386518) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022429913260) (lf 123709622493385) (lf 140754200477912)))) (node (node (node (node (lf 548883) (lf 1720444884026638398) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 12080021511) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672799) (lf 12765570287405265141786)) (node (node (lf 1695879) (lf 3162395) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 136350717116456) (lf 7315365933) (lf 7315365933)) (lf 5839052867) (lf 1843297)) (node (node (lf 7896026205551422750854) (lf 3227975) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 138553095848026) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 8120999977)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051482) (lf 1761367) (lf 17114718415))) (node (node (node (lf 303109) (lf 17249067261) (lf 303109) (lf 303109)) (node (lf 819750800901554310) (lf 15301640199) (lf 819750800901554310) (lf 819750800901554310)) (lf 1441185969646010400) (lf 8389353549)) (node (node (lf 3422724115) (lf 3227943) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 109963377180726) (lf 4228259887) (lf 4228259887)) (lf 110514274869385) (lf 9445746397715736690848)) (node (node (lf 972865490509791368) (lf 3490133) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 846777897163571364) (lf 139654889193596) (lf 846777897163571364) (lf 846777897163571364)) (lf 53331750395977) (lf 131407546245323)) (node (node (lf 6509830175) (lf 3359103) (lf 6509830175) (lf 6509830175)) (lf 855787295844155546) (lf 9076798002144061571270) (lf 1153052362329948336))) (node (node (node (lf 9740061023700435124228) (lf 3260675) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 12482723857) (lf 1400875) (lf 1400875)) (lf 15235342531) (lf 69825498701903)) (node (node (lf 46732801122323) (lf 3375413) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 128655343566906) (lf 16040452263) (lf 16040452263)) (lf 12175256455500821782594) (lf 1053967672365564066)) (node (node (lf 120407060603027) (lf 3318163) (lf 120407060603027) (lf 120407060603027)) (lf 9076653869361651925158) (lf 5704933395) (lf 68726792478765)) (node (node (lf 11476967587) (lf 11275378728) (lf 11476967587) (lf 11476967587)) (lf 8389107741) (lf 66526963769417) (lf 16712130743))) (node (node (node (lf 1417373) (lf 3326221) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 16643981329) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 123710025162911)) (node (node (lf 30238650327059) (lf 3277117) (lf 30238650327059) (lf 30238650327059)) (node (lf 3959873587) (lf 125358553464916) (lf 3959873587) (lf 3959873587)) (lf 630859) (lf 811079)) (node (node (lf 237589) (lf 3391851) (lf 237589) (lf 237589)) (lf 101717107974313) (lf 1744981) (lf 15906676909)) (node (node (lf 88255274378863047984037892) (lf 15033475168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 14564368585) (lf 1153058410315055288)))) (node (node (node (node (lf 1335429) (lf 141304358953151) (lf 1335429) (lf 1335429)) (node (lf 3691323431) (lf 12482723847) (lf 3691323431) (lf 3691323431)) (lf 140200551866543) (lf 122060489244874)) (node (node (lf 927837191354318982) (lf 3178785) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 102266661453876) (lf 12684992683) (lf 12684992683)) (lf 118210990497987) (lf 53332690018337)) (node (node (lf 10805764233) (lf 3195211) (lf 10805764233) (lf 10805764233)) (node (lf 33538661834773) (lf 136354475212896) (lf 33538661834773) (lf 33538661834773)) (lf 14027448519) (lf 1925227)) (node (node (lf 10805829787) (lf 3449251) (lf 10805829787) (lf 10805829787)) (lf 105016045559987) (lf 12617996333166656897046) (lf 1144045712696787118))) (node (node (node (lf 1351813) (lf 17249067233) (lf 1351813) (lf 1351813)) (node (lf 3825541159) (lf 16643981319) (lf 3825541159) (lf 3825541159)) (lf 1597507) (lf 6510256157)) (node (node (lf 5570224147) (lf 3162411) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 123157516910646) (lf 7449468971) (lf 7449468971)) (lf 114912455598217) (lf 7181475939)) (node (node (lf 972878685320413320) (lf 3473751) (lf 972878685320413320) (lf 972878685320413320)) (lf 846777897163456660) (lf 123709085573321) (lf 131407411765419)) (node (node (lf 15100813469) (lf 3473791) (lf 15100813469) (lf 15100813469)) (lf 4094124085) (lf 9076798002144061472918) (lf 811059))) (node (node (node (lf 368657) (lf 3416479) (lf 368657) (lf 368657)) (node (lf 58827026554915) (lf 14227767313) (lf 58827026554915) (lf 58827026554915)) (lf 1613893) (lf 69825364451407)) (node (node (lf 10537312403) (lf 3506485) (lf 10537312403) (lf 10537312403)) (node (lf 3288719401) (lf 116561655005256) (lf 3288719401) (lf 3288719401)) (lf 120410282221763) (lf 7315693605)) (node (node (lf 120409073901723) (lf 3490145) (lf 120409073901723) (lf 120409073901723)) (lf 9076653868811560468630) (lf 6107586627) (lf 13429788191944442740780)) (node (node (lf 15235080355) (lf 12214902838) (lf 15235080355) (lf 15235080355)) (lf 103916399665325) (lf 136903762043093) (lf 1144050661371592886))) (node (node (node (lf 253969) (lf 3260687) (lf 253969) (lf 253969)) (node (lf 1053944579064430763) (lf 17046683665) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377215173) (lf 140202699612375)) (node (node (lf 10256777031044682629126) (lf 3440961) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959840787) (lf 139652204838996) (lf 3959840787) (lf 3959840787)) (lf 893005) (lf 7449894983)) (node (node (lf 12684861595) (lf 3178861) (lf 12684861595) (lf 12684861595)) (lf 136901614297257) (lf 5704933445) (lf 139104127590573)) (node (node (lf 99517413499043) (lf 15704563818) (lf 99517413499043) (lf 99517413499043)) (lf 8523341883) (lf 16711950553) (lf 208915598770236)))) (node (node (node (node (lf 1597575) (lf 140204310388927) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 14227767303) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 860289795624386718) (lf 999919527894007962)) (node (node (lf 663569) (lf 3391779) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 119858847760436) (lf 15906250925) (lf 15906250925)) (lf 963880284776317062) (lf 141302345490641)) (node (node (lf 14564139159) (lf 3490127) (lf 14564139159) (lf 14564139159)) (node (lf 11363464594523139899412) (lf 136354743648356) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972619) (lf 59930565173291)) (node (node (lf 10671579287) (lf 3187075) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 122610110882003) (lf 17248936145))) (node (node (node (lf 188423) (lf 17249018081) (lf 188423) (lf 188423)) (node (lf 92919941079177) (lf 17046683655) (lf 92919941079177) (lf 92919941079177)) (lf 6644359235) (lf 8389304349)) (node (node (lf 14161191059) (lf 3309867) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 138550679928886) (lf 11879702699) (lf 11879702699)) (lf 972888033719779464) (lf 811075)) (node (node (lf 50031738740763) (lf 3277145) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835947558) (lf 14027432137) (lf 1071986469458493610)) (node (node (lf 2885984291) (lf 1105925) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 48934106603593) (lf 2023635))) (node (node (node (lf 630829) (lf 3547567) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 14630469649) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 105784551419033653416149022)) (node (node (lf 117108525670547) (lf 3424567) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702697) (lf 125357748158536) (lf 11879702697) (lf 11879702697)) (lf 129206509461699) (lf 125909316706469)) (node (node (lf 981886983952629915) (lf 3457381) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136309) (lf 14295916739) (lf 15906726061)) (node (node (lf 29139809902627) (lf 13422862408) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 15101272279) (lf 141303956299993))) (node (node (node (lf 647199) (lf 3195157) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 102265856147496) (lf 3020251173) (lf 3020251173)) (lf 8412670172895966150788) (lf 140202699579599)) (node (node (lf 14429642899) (lf 3391811) (lf 14429642899) (lf 14429642899)) (node (lf 12148170915) (lf 128657222615126) (lf 12148170915) (lf 12148170915)) (lf 14027432133) (lf 1612349146315407398)) (node (node (lf 846764701413228692) (lf 3285391) (lf 846764701413228692) (lf 846764701413228692)) (lf 16711622837) (lf 12544182333624451366932) (lf 7449960527)) (node (node (lf 125905692598437) (lf 16912523388) (lf 125905692598437) (lf 125905692598437)) (lf 8523341871) (lf 6376087627) (lf 17181941948))))) (node (node (node (node (node (lf 548869) (lf 210015244632158) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 1187975) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705583) (lf 52232909905995)) (node (node (lf 1695889) (lf 3211543) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 123156577386536) (lf 7315267629) (lf 7315267629)) (lf 47834058006599) (lf 9371954918371161129118)) (node (node (lf 118208171532435) (lf 3260741) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824099) (lf 125358956118106) (lf 12550824099) (lf 12550824099)) (lf 5436465223) (lf 991273)) (node (node (lf 6375612447) (lf 3473779) (lf 6375612447) (lf 6375612447)) (lf 32439015923739) (lf 972894631594852500) (lf 17114718443))) (node (node (node (lf 1089541) (lf 1153061708313116862) (lf 1089541) (lf 1089541)) (node (lf 783718705347707014) (lf 14630838362) (lf 783718705347707014) (lf 783718705347707014)) (lf 4228358177) (lf 6107603021)) (node (node (lf 1204243) (lf 3309861) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (lf 99135164195684672269221896) (lf 1013431976446263456)) (node (node (lf 14564139157) (lf 3391829) (lf 14564139157) (lf 14564139157)) (node (lf 103916265447589) (lf 139653681234026) (lf 103916265447589) (lf 103916265447589)) (lf 8781650092566125297862) (lf 109411845445267746617638954)) (node (node (lf 14966841503) (lf 3441021) (lf 14966841503) (lf 14966841503)) (lf 7010609527555859234970) (lf 118211661586583) (lf 140753462198480))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 828755251310133384) (lf 12080783412) (lf 828755251310133384) (lf 828755251310133384)) (lf 15235326147) (lf 53332690001999)) (node (node (lf 14161240211) (lf 3309873) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 119859250413626) (lf 12819226795) (lf 12819226795)) (lf 58829174300739) (lf 15369789603)) (node (node (lf 102815008792731) (lf 3162463) (lf 102815008792731) (lf 102815008792731)) (lf 105015777091751) (lf 5839167571) (lf 59930565189709)) (node (node (lf 6644129827) (lf 1089553) (lf 6644129827) (lf 6644129827)) (lf 4094074909) (lf 53332287332425) (lf 135255098540210))) (node (node (node (lf 1286277) (lf 3244301) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 15302008932) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 117110136348821) (lf 3391803) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 117661971955796) (lf 3959857203) (lf 3959857203)) (lf 1053962173398212802) (lf 1062975421309026468)) (node (node (lf 2214830101) (lf 3211625) (lf 2214830101) (lf 2214830101)) (lf 8120639541) (lf 14698569923) (lf 139104127639725)) (node (node (lf 55528894308389) (lf 14630469637) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429913244) (lf 136904298930389) (lf 140754200477880)))) (node (node (node (node (lf 548899) (lf 1720444884026638398) (lf 548899) (lf 548899)) (node (lf 2751782947) (lf 12080701492) (lf 2751782947) (lf 2751782947)) (lf 105015911309487) (lf 122610245066907)) (node (node (lf 1433759) (lf 3195163) (lf 1433759) (lf 1433759)) (node (lf 90673421238059478307651620) (lf 138549740404776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5839118407) (lf 6510338137)) (node (node (lf 10805764245) (lf 3342663) (lf 10805764245) (lf 10805764245)) (node (lf 33538930286643) (lf 139652607492186) (lf 33538930286643) (lf 33538930286643)) (lf 7449862223) (lf 6778593321)) (node (node (lf 4228112407) (lf 3375481) (lf 4228112407) (lf 4228112407)) (lf 11584834534455803985946) (lf 52232775720983) (lf 17114718383))) (node (node (node (lf 565253) (lf 141304359002337) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 15301927012) (lf 1384489) (lf 1384489)) (lf 1441185969645944864) (lf 8389353501)) (node (node (lf 5570207763) (lf 3309863) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 116560447045686) (lf 7449485359) (lf 7449485359)) (lf 119311039013063) (lf 1153045214162190496)) (node (node (lf 972878685320429716) (lf 3359063) (lf 972878685320429716) (lf 972878685320429716)) (lf 846777897163571348) (lf 12396576851988690042896) (lf 131407546245291)) (node (node (lf 6509830173) (lf 3383707) (lf 6509830173) (lf 6509830173)) (lf 846779546229620890) (lf 8191327264458147414166) (lf 140753461969072))) (node (node (node (lf 13490266249) (lf 3293443) (lf 13490266249) (lf 13490266249)) (node (lf 32438747504683) (lf 12483436602) (lf 32438747504683) (lf 32438747504683)) (lf 14161633475) (lf 69825498701855)) (node (node (lf 46732801187861) (lf 3391797) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 136351925076026) (lf 16040583343) (lf 16040583343)) (lf 12175328519692063703115) (lf 1876069)) (node (node (lf 120409073885339) (lf 3342687) (lf 120409073885339) (lf 120409073885339)) (lf 9076653869361651925142) (lf 6107619411) (lf 68726792429645)) (node (node (lf 12013838499) (lf 12080021509) (lf 12013838499) (lf 12013838499)) (lf 68723570810925) (lf 12691792317210438565960) (lf 17114783959))) (node (node (node (lf 1679517) (lf 3162383) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 16644186232) (lf 129205167022243) (lf 129205167022243)) (lf 125908377182403) (lf 140202833862863)) (node (node (lf 47832446984211) (lf 3350935) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405347) (lf 128657088397396) (lf 3691405347) (lf 3691405347)) (lf 7315497035) (lf 811047)) (node (node (lf 499741) (lf 3441003) (lf 499741) (lf 499741)) (lf 12416639157) (lf 5973385299) (lf 16980484301)) (node (node (lf 95119098552483) (lf 15301640197) (lf 95119098552483) (lf 95119098552483)) (lf 4228341815) (lf 16711885013) (lf 140754200232120)))) (node (node (node (node (lf 1597573) (lf 141304358887647) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 12483354682) (lf 30239724199971) (lf 30239724199971)) (lf 140200551866527) (lf 122060489244826)) (node (node (lf 139273) (lf 3211553) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 109963242962996) (lf 15906218155) (lf 15906218155)) (lf 118211393167559) (lf 6510288929)) (node (node (lf 12416458903) (lf 3244363) (lf 12416458903) (lf 12416458903)) (node (lf 11363464596172608782372) (lf 138553498501216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966989007) (lf 61030211084387)) (node (node (lf 10805829783) (lf 3473785) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 12617969311018801217558) (lf 17248936173))) (node (node (node (lf 1613957) (lf 17249050873) (lf 1613957) (lf 1613957)) (node (lf 3288670245) (lf 16644104312) (lf 3288670245) (lf 3288670245)) (lf 4765294659) (lf 8389402701)) (node (node (lf 5570256915) (lf 3195179) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 125356540198966) (lf 4228243495) (lf 4228243495)) (lf 972891882211819716) (lf 6778806339)) (node (node (lf 1269787) (lf 3490135) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 14027448521) (lf 129207851638955)) (node (node (lf 1008894837821505680) (lf 3506559) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4094124077) (lf 9076798001593970114710) (lf 679987))) (node (node (node (lf 630801) (lf 3449251) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 14228267092) (lf 58827831894059) (lf 58827831894059)) (lf 46734143692867) (lf 69825364451359)) (node (node (lf 12147925139) (lf 3522869) (lf 12147925139) (lf 12147925139)) (node (lf 3288703017) (lf 117661166649416) (lf 3288703017) (lf 3288703017)) (lf 129206375243971) (lf 13134568224772871192612)) (node (node (lf 120409073868947) (lf 3514795) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 6107586579) (lf 15906726117)) (node (node (lf 15235113123) (lf 12482723845) (lf 15235113123) (lf 15235113123)) (lf 103916399665309) (lf 14564384981) (lf 2039929))) (node (node (node (lf 385041) (lf 3293455) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 17046839422) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377247941) (lf 122610245099679)) (node (node (lf 10256777044238822162438) (lf 3506497) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 92484965266054652776169490) (lf 119861129461846) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027432139) (lf 7449894951)) (node (node (lf 10805813397) (lf 3195245) (lf 10805813397) (lf 10805813397)) (lf 16711622839) (lf 5704933397) (lf 9298226494919463764140)) (node (node (lf 125905692565667) (lf 16643981317) (lf 125905692565667) (lf 125905692565667)) (lf 4228309039) (lf 16711885001) (lf 141304224653501)))) (node (node (node (node (lf 1335443) (lf 140203773386943) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 14228185172) (lf 96218610196643) (lf 96218610196643)) (lf 1144019321196298414) (lf 6510305365)) (node (node (lf 1187977) (lf 3522851) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 123157382692916) (lf 12684992677) (lf 12684992677)) (lf 963883583378350214) (lf 123710025113761)) (node (node (lf 12416458901) (lf 3178833) (lf 12416458901) (lf 12416458901)) (node (lf 11363464596172608667668) (lf 138553766936676) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714443) (lf 59930564976683)) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 119311441748167) (lf 17248919761))) (node (node (node (lf 319495) (lf 1157564759124410592) (lf 319495) (lf 319495)) (node (lf 101716705222823) (lf 17046757502) (lf 101716705222823) (lf 101716705222823)) (lf 97322144410151951708749891) (lf 12839366270349736509468)) (node (node (lf 10403111059) (lf 3457325) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 139650191573046) (lf 11879702695) (lf 11879702695)) (lf 972891882211819656) (lf 811043)) (node (node (lf 50031738707987) (lf 3391835) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579666835947542) (lf 15101206733) (lf 1062978719843958954)) (node (node (lf 6644080675) (lf 1089543) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 66526426882133) (lf 2023603))) (node (node (node (lf 9887797121271134814212) (lf 3383707) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 14630920282) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 105785658228184424664121374)) (node (node (lf 117110136283283) (lf 3473719) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686313) (lf 128656283091016) (lf 11879686313) (lf 11879686313)) (lf 129207314800843) (lf 130307497435301)) (node (node (lf 1286173) (lf 3408231) (lf 1286173) (lf 1286173)) (lf 3825655849) (lf 14295916691) (lf 139104127639781)) (node (node (lf 29140078338083) (lf 14227767301) (lf 29140078338083) (lf 29140078338083)) (lf 139100905971885) (lf 136903762043081) (lf 141303956299961))) (node (node (node (lf 647215) (lf 3227925) (lf 647215) (lf 647215)) (node (lf 4094009387) (lf 109962437656616) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 140202699579551)) (node (node (lf 12282224791) (lf 3424579) (lf 12282224791) (lf 12282224791)) (node (lf 12148170899) (lf 136353804124246) (lf 12148170899) (lf 12148170899)) (lf 15906513101) (lf 991333)) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (lf 16711622825) (lf 117112149942421) (lf 69826438324303)) (node (node (lf 125906229469349) (lf 17046683653) (lf 125906229469349) (lf 125906229469349)) (lf 8523341855) (lf 6376087579) (lf 16980476092))))) (node (node (node (node (node (lf 155655) (lf 210015244632126) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 11274616839) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705567) (lf 52232909905947)) (node (node (lf 1302663) (lf 3227927) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 125355600674856) (lf 4094009381) (lf 4094009381)) (lf 5302198343) (lf 9371954918370892693662)) (node (node (lf 118209782145171) (lf 3342661) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824083) (lf 128657491050586) (lf 12550824083) (lf 12550824083)) (lf 6375989323) (lf 598057)) (node (node (lf 2080595991) (lf 3506547) (lf 2080595991) (lf 2080595991)) (lf 94902964506261946789871642) (lf 117112082825364) (lf 16040943823))) (node (node (node (lf 73733) (lf 1148553160883421374) (lf 73733) (lf 73733)) (node (lf 819747502366670982) (lf 15033171975) (lf 819747502366670982) (lf 819747502366670982)) (lf 4094042145) (lf 8389353557)) (node (node (lf 1543675923) (lf 3162407) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 139650057355316) (lf 3288719403) (lf 3288719403)) (lf 114912455614661) (lf 1153045214564909216)) (node (node (lf 12416458889) (lf 3424597) (lf 12416458889) (lf 12416458889)) (node (lf 103916265447573) (lf 138555109113976) (lf 103916265447573) (lf 103916265447573)) (lf 1712209) (lf 13355938164705535279146)) (node (node (lf 8191210140627843104918) (lf 3473789) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221098) (lf 122609976533143) (lf 140753462198448))) (node (node (node (lf 1630343) (lf 3227907) (lf 1630343) (lf 1630343)) (node (lf 828759099802173576) (lf 12214255633) (lf 828759099802173576) (lf 828759099802173576)) (lf 13624729795) (lf 69825498701911)) (node (node (lf 7748434236364146507923) (lf 3227955) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 123157785346106) (lf 16040452267) (lf 16040452267)) (lf 58829979639883) (lf 15772442819)) (node (node (lf 120407194837147) (lf 3211615) (lf 120407194837147) (lf 120407194837147)) (lf 105015642841239) (lf 6107603027) (lf 59930565189677)) (node (node (lf 87650737709102135901454371) (lf 1187973) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8389107765) (lf 66526963769429) (lf 17114800375))) (node (node (node (lf 1417349) (lf 3260685) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 15704342545) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 7822230220957683957892) (lf 3440955) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 119860995244116) (lf 3557187619) (lf 3557187619)) (lf 1679437) (lf 129757741613220)) (node (node (lf 4093911069) (lf 3228009) (lf 4093911069) (lf 4093911069)) (lf 66524279119913) (lf 14698569875) (lf 16980484325)) (node (node (lf 55528894341157) (lf 14630821978) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022429847708) (lf 15101272277) (lf 1153058410315055288)))) (node (node (node (node (lf 9518817198302440767492) (lf 1720444884026638398) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 12214255623) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 122610245001371)) (node (node (lf 1695903) (lf 3244315) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 139649252048936) (lf 11879686315) (lf 11879686315)) (lf 98530627489893313900199942) (lf 6510338129)) (node (node (lf 12416376981) (lf 3457353) (lf 12416376981) (lf 12416376981)) (node (lf 31339638579237) (lf 125359358771296) (lf 31339638579237) (lf 31339638579237)) (lf 100949364644900102929465414) (lf 8120770601)) (node (node (lf 6375596055) (lf 3408249) (lf 6375596055) (lf 6375596055)) (lf 11584825526706189451290) (lf 52232641470487) (lf 140203773485263))) (node (node (node (lf 1122437) (lf 17249067257) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 15704342535) (lf 26940786663461) (lf 26940786663461)) (lf 1441185969377509408) (lf 6510256205)) (node (node (lf 1812127763) (lf 3424553) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 117659958689846) (lf 3154468903) (lf 3154468903)) (lf 114912455614601) (lf 1859683)) (node (node (lf 972878684649324680) (lf 3408215) (lf 972878684649324680) (lf 972878684649324680)) (lf 828761849185206420) (lf 114912858317001) (lf 130307900137643)) (node (node (lf 10625756950164884652048) (lf 3408255) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 855786745484361882) (lf 9076798002144061571222) (lf 140753327751344))) (node (node (node (lf 7379454313395251101828) (lf 3326211) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58826892337187) (lf 13422362641) (lf 58826892337187) (lf 58826892337187)) (lf 15235375299) (lf 52232909938767)) (node (node (lf 10182836931262867980292) (lf 3424565) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8781505959783715651750) (lf 138550948364346) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416455883) (lf 59930162520101)) (node (node (lf 102815008776339) (lf 3375457) (lf 102815008776339) (lf 102815008776339)) (lf 9076626847213796245654) (lf 5839151171) (lf 68726792429613)) (node (node (lf 11476983971) (lf 12080685108) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 123709622509781) (lf 17114783927))) (node (node (node (lf 1679533) (lf 3211535) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 16912449553) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747322053) (lf 140202833862815)) (node (node (lf 47832447049751) (lf 3375425) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405331) (lf 136353669906516) (lf 3691405331) (lf 3691405331)) (lf 7315529805) (lf 909383)) (node (node (lf 10805813403) (lf 3457387) (lf 10805813403) (lf 10805813403)) (lf 136901614297269) (lf 48933972369477) (lf 16980484269)) (node (node (lf 99517145063587) (lf 15301910628) (lf 99517145063587) (lf 99517145063587)) (lf 4228341807) (lf 136904298930377) (lf 2072701)))) (node (node (node (node (lf 1204359) (lf 141304358756543) (lf 1204359) (lf 1204359)) (node (lf 3691307043) (lf 13422362631) (lf 3691307043) (lf 3691307043)) (lf 140200551833775) (lf 122060489179290)) (node (node (lf 270353) (lf 3244321) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 116560312827956) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 6510223393)) (node (node (lf 14563942551) (lf 3342667) (lf 14563942551) (lf 14563942551)) (node (lf 11363464596172608782356) (lf 139653010145376) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040730831) (lf 61030211084363)) (node (node (lf 12819112095) (lf 3506553) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 12617996333166656798742) (lf 16040960209))) (node (node (node (lf 1105927) (lf 141304224751841) (lf 1105927) (lf 1105927)) (node (lf 89462576903014139050622984) (lf 16912449543) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033730115) (lf 8389402653)) (node (node (lf 10134659219) (lf 3244331) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 128655075131446) (lf 7449468967) (lf 7449468967)) (lf 7969930299079227113608) (lf 6778806307)) (node (node (lf 32437673631771) (lf 3539287) (lf 32437673631771) (lf 32437673631771)) (lf 34638307680279) (lf 15101206735) (lf 1071986469458690250)) (node (node (lf 1335331) (lf 3539327) (lf 1335331) (lf 1335331)) (lf 4094124061) (lf 1777753) (lf 203416228479026))) (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 14362001425) (lf 58827831861283) (lf 58827831861283)) (lf 55530236715075) (lf 69825364418639)) (node (node (lf 14295408787) (lf 3359031) (lf 14295408787) (lf 14295408787)) (node (lf 11215841098488869093392) (lf 119860189937736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314784459) (lf 130307497681093)) (node (node (lf 837756402579759250) (lf 3391845) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825655861) (lf 14430150867) (lf 16980484331)) (node (node (lf 8338730055520019054755) (lf 12483338298) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021045) (lf 123709622509769) (lf 8120901689))) (node (node (node (lf 647185) (lf 3326223) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 98967321215016) (lf 1417261) (lf 1417261)) (lf 7822338331541218279556) (lf 140202699612367)) (node (node (lf 10671546515) (lf 3522881) (lf 10671546515) (lf 10671546515)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (lf 13758980293) (lf 6644359207)) (node (node (lf 12684894365) (lf 3309933) (lf 12684894365) (lf 12684894365)) (lf 12416622761) (lf 5973385285) (lf 1957999)) (node (node (lf 125906229436579) (lf 16644087928) (lf 125906229436579) (lf 125906229436579)) (lf 4228309023) (lf 9150593986187843240136) (lf 17181941996)))) (node (node (node (node (lf 1597587) (lf 1153061708850118878) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 14362001415) (lf 100616656707747) (lf 100616656707747)) (lf 1144019321196298398) (lf 6510305357)) (node (node (lf 1319057) (lf 3178789) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 125356405981236) (lf 15906218149) (lf 15906218149)) (lf 963883583311200390) (lf 141302345490593)) (node (node (lf 14563942549) (lf 3211601) (lf 14563942549) (lf 14563942549)) (node (lf 103916265447603) (lf 139653278580836) (lf 103916265447603) (lf 103916265447603)) (lf 14966972615) (lf 61030076801067)) (node (node (lf 14966579355) (lf 3375485) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 122610110881991) (lf 17248919729))) (node (node (node (lf 581639) (lf 3162371) (lf 581639) (lf 581639)) (node (lf 101716705222821) (lf 11274616849) (lf 101716705222821) (lf 101716705222821)) (lf 13356277955) (lf 1826911)) (node (node (lf 12013723795) (lf 3178801) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 109963645616186) (lf 12819243183) (lf 12819243183)) (lf 972891882211803272) (lf 7181459523)) (node (node (lf 10404224882845128286226) (lf 3490139) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437233557518980268054) (lf 15101206729) (lf 1071985919098699946)) (node (node (lf 2886000675) (lf 1106053) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 53332287348809) (lf 1859795))) (node (node (node (lf 1286289) (lf 3211529) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 15033171985) (lf 129204361732267) (lf 129204361732267)) (lf 97926090784102505085681668) (lf 123710025195735)) (node (node (lf 12147990677) (lf 3506487) (lf 12147990677) (lf 12147990677)) (node (lf 797232803100295312) (lf 136352864600136) (lf 797232803100295312) (lf 797232803100295312)) (lf 129207314768067) (lf 129757741859012)) (node (node (lf 2214830107) (lf 3424615) (lf 2214830107) (lf 2214830107)) (lf 8120639543) (lf 14698602707) (lf 130307900350669)) (node (node (lf 55528894275619) (lf 14228168788) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 14564384969) (lf 136905775325369))) (node (node (node (lf 9961593105864873607174) (lf 3277077) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234859) (lf 116559507521576) (lf 7315234859) (lf 7315234859)) (lf 43435608825923) (lf 9371954918371161194702)) (node (node (lf 14429708439) (lf 3178821) (lf 14429708439) (lf 14429708439)) (node (lf 12550856883) (lf 138552827412566) (lf 12550856883) (lf 12550856883)) (lf 15906480325) (lf 827465)) (node (node (lf 2214846491) (lf 3359091) (lf 2214846491) (lf 2214846491)) (lf 1116994424628740264) (lf 119311307415701) (lf 69826438324271)) (node (node (lf 125906229502117) (lf 17046741118) (lf 125906229502117) (lf 125906229502117)) (lf 34638576148527) (lf 6107586635) (lf 140754468831420))))) (node (node (node (node (node (lf 286739) (lf 210015244501054) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 50033349713947)) (node (node (lf 1433735) (lf 3277079) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 128654135607336) (lf 7315234853) (lf 7315234853)) (lf 5839069255) (lf 9371950412022486253726)) (node (node (lf 118209782210711) (lf 3211591) (lf 118209782210711) (lf 118209782210711)) (node (lf 6863008549520194945170) (lf 136354072559706) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6375989319) (lf 8121000009)) (node (node (lf 4228112411) (lf 3539315) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051498) (lf 118761551593620) (lf 16040943791))) (node (node (node (lf 172037) (lf 141304359002361) (lf 172037) (lf 172037)) (node (lf 819750800968704134) (lf 15033491552) (lf 819750800968704134) (lf 819750800968704134)) (lf 1441185969646010416) (lf 6107602973)) (node (node (lf 1812111379) (lf 3211559) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 102266795671606) (lf 3288719399) (lf 3288719399)) (lf 119310502125765) (lf 1153045214564843680)) (node (node (lf 828750302433935496) (lf 3473749) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 103915996881045) (lf 139654620758136) (lf 103915996881045) (lf 103915996881045)) (lf 53331750412361) (lf 13355938164155175485482)) (node (node (lf 1318945) (lf 3539325) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 135804116066455) (lf 130857723101360))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 828759099802157192) (lf 12215001142) (lf 828759099802157192) (lf 828759099802157192)) (lf 14161600707) (lf 53332690001951)) (node (node (lf 1220629) (lf 3277107) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 125356808634426) (lf 12819226791) (lf 12819226791)) (lf 58829979607107) (lf 15772442787)) (node (node (lf 102814874558611) (lf 3277151) (lf 102814874558611) (lf 102814874558611)) (lf 7010591510958326464662) (lf 5704933443) (lf 68726792478797)) (node (node (lf 11208532131) (lf 11274616837) (lf 11208532131) (lf 11208532131)) (lf 8389107757) (lf 66526426865737) (lf 16712130775))) (node (node (node (lf 1679493) (lf 3293453) (lf 1679493) (lf 1679493)) (node (lf 129204361715875) (lf 15704662122) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 140202833862871)) (node (node (lf 1237015) (lf 3522875) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 123159530176596) (lf 3557187603) (lf 3557187603)) (lf 5167996997) (lf 909411)) (node (node (lf 270365) (lf 3359083) (lf 270365) (lf 270365)) (lf 8120639529) (lf 8043744303020015894674) (lf 15906676941)) (node (node (lf 88253503491431971867082756) (lf 15033171973) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1135011022027194524) (lf 136903762026697) (lf 136905708208312)))) (node (node (node (node (lf 1204357) (lf 141304358953183) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 12214919222) (lf 3154452519) (lf 3154452519)) (lf 140200551866551) (lf 120410684874907)) (node (node (lf 1695919) (lf 3277083) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 100067638165556) (lf 11611234469) (lf 11611234469)) (lf 113812943986883) (lf 6510338081)) (node (node (lf 14563860629) (lf 3162443) (lf 14563860629) (lf 14563860629)) (node (lf 31339638579221) (lf 128657893703776) (lf 31339638579221) (lf 31339638579221)) (lf 14027448523) (lf 1621361843262521384)) (node (node (lf 6375858207) (lf 3424633) (lf 6375858207) (lf 6375858207)) (lf 11584834533905444192282) (lf 12617996333166656897094) (lf 140203773485231))) (node (node (node (lf 1220741) (lf 141304358969569) (lf 1220741) (lf 1220741)) (node (lf 3288670247) (lf 15704580202) (lf 3288670247) (lf 3288670247)) (lf 1441184869865881632) (lf 8389402709)) (node (node (lf 3422740499) (lf 3457321) (lf 3422740499) (lf 3422740499)) (node (lf 4228243499) (lf 119858981978166) (lf 4228243499) (lf 4228243499)) (lf 119311039013061) (lf 827491)) (node (node (lf 972878685320429704) (lf 3424599) (lf 972878685320429704) (lf 972878685320429704)) (lf 846776247694688404) (lf 14027448525) (lf 131407411962027)) (node (node (lf 15100813471) (lf 3441023) (lf 15100813471) (lf 15100813471)) (lf 1548349) (lf 9076770979996205891734) (lf 811091))) (node (node (node (lf 237585) (lf 3350935) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 13422960712) (lf 58827831877675) (lf 58827831877675)) (lf 8338874188302428700867) (lf 69825364451415)) (node (node (lf 10182981046450943836164) (lf 3473717) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1450033) (lf 139650460008506) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 7315693637)) (node (node (lf 120407194820755) (lf 3440993) (lf 120407194820755) (lf 120407194820755)) (lf 9076653869361651826838) (lf 5839151123) (lf 13429720636300764741676)) (node (node (lf 12013854883) (lf 12214255621) (lf 12013854883) (lf 12013854883)) (lf 95509714816837451367415836) (lf 119311441764553) (lf 16577650871))) (node (node (node (lf 918828892453732484) (lf 3244303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 16912621692) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 10256632915856606773254) (lf 3408193) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959840803) (lf 138552693194836) (lf 3959840803) (lf 3959840803)) (lf 630853) (lf 909351)) (node (node (lf 10537361557) (lf 3539307) (lf 10537361557) (lf 10537361557)) (lf 12416639145) (lf 48933972369429) (lf 139104127590605)) (node (node (lf 125905424130211) (lf 15704342533) (lf 125905424130211) (lf 125905424130211)) (lf 4228341791) (lf 15101272265) (lf 8389500989)))) (node (node (node (node (lf 1335431) (lf 140204310388959) (lf 1335431) (lf 1335431)) (node (lf 3691372583) (lf 13422878792) (lf 3691372583) (lf 3691372583)) (lf 140200551833759) (lf 120410617757850)) (node (node (lf 401425) (lf 3277089) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 117659824472116) (lf 12685025453) (lf 12685025453)) (lf 927851487757353094) (lf 12986944728738332016672)) (node (node (lf 12416376969) (lf 3457359) (lf 12416376969) (lf 12416376969)) (node (lf 11363446580124630417428) (lf 128658162139236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13893198023) (lf 61030211084331)) (node (node (lf 14966595743) (lf 3539321) (lf 14966595743) (lf 14966595743)) (lf 103916399648939) (lf 12617996332616565440534) (lf 16040960177))) (node (node (node (lf 73735) (lf 17249050849) (lf 73735) (lf 73735)) (node (lf 97318121824421) (lf 16912539772) (lf 97318121824421) (lf 97318121824421)) (lf 5033746499) (lf 8389304397)) (node (node (lf 10403094675) (lf 3260715) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 136351656640566) (lf 7449600047) (lf 7449600047)) (lf 936859236700815496) (lf 876643)) (node (node (lf 50031738724379) (lf 3178841) (lf 50031738724379) (lf 50031738724379)) (lf 30239992635415) (lf 123709085556937) (lf 1071986469458690218)) (node (node (lf 2617548835) (lf 57349) (lf 2617548835) (lf 2617548835)) (lf 8389107771) (lf 53332287348821) (lf 2023651))) (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 14362484822) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 69825364418591)) (node (node (lf 99516339626131) (lf 3408183) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 123158724870216) (lf 11879702701) (lf 11879702701)) (lf 120410416439491) (lf 130307497681061)) (node (node (lf 981871590655615122) (lf 3424613) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813353) (lf 14698586323) (lf 15906726093)) (node (node (lf 1351717) (lf 13422362629) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 136904298930391) (lf 206716306915384))) (node (node (node (lf 385055) (lf 3178773) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 100066832859176) (lf 3288703019) (lf 3288703019)) (lf 8412634141899923931268) (lf 140202699612319)) (node (node (lf 12282159251) (lf 3547567) (lf 12282159251) (lf 12282159251)) (node (lf 12550840499) (lf 125358687682646) (lf 12550840499) (lf 12550840499)) (lf 15906480331) (lf 7449665575)) (node (node (lf 12684861589) (lf 3342701) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 5973385237) (lf 8523735147)) (node (node (lf 99517413531813) (lf 16912449541) (lf 99517413531813) (lf 99517413531813)) (lf 8523341879) (lf 1794139) (lf 140754468831420)))) (node (node (node (node (lf 1597603) (lf 1153061708850118846) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 14362402902) (lf 100617059377319) (lf 100617059377319)) (lf 1144019321196232862) (lf 8389402715)) (node (node (lf 1450129) (lf 3195173) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 128654940913716) (lf 15906349229) (lf 15906349229)) (lf 1646665) (lf 141302345375905)) (node (node (lf 12416360585) (lf 3342673) (lf 12416360585) (lf 12416360585)) (node (lf 103915996995749) (lf 136355146301546) (lf 103915996995749) (lf 103915996995749)) (lf 16040714439) (lf 13355938164705535475786)) (node (node (lf 12819095703) (lf 3391869) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 135804250415303) (lf 15906513073))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 828759099802173604) (lf 11275477032) (lf 828759099802173604) (lf 828759099802173604)) (lf 13624713411) (lf 53332690034775)) (node (node (lf 14161207443) (lf 3211569) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 116560715481146) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 15772459235)) (node (node (lf 10404368998033204142098) (lf 3277149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835849238) (lf 8265082710607389065360) (lf 1941613)) (node (node (lf 3422871587) (lf 139269) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 66526963769431) (lf 1859763))) (node (node (node (lf 1417361) (lf 3178765) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 15033573472) (lf 102815948431523) (lf 102815948431523)) (lf 97926681079912863791333380) (lf 123710025195727)) (node (node (lf 14295474325) (lf 3522871) (lf 14295474325) (lf 14295474325)) (node (lf 1466419) (lf 138551887888456) (lf 1466419) (lf 1466419)) (lf 981897982156300482) (lf 129757741858980)) (node (node (lf 1946378261) (lf 3457383) (lf 1946378261) (lf 1946378261)) (lf 66524279136297) (lf 14430134467) (lf 130307900350637)) (node (node (lf 29140078370853) (lf 14362001413) (lf 29140078370853) (lf 29140078370853)) (lf 851282596235411612) (lf 16711885015) (lf 141303956054201))) (node (node (node (lf 1302673) (lf 3293461) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 117659019165736) (lf 3288703013) (lf 3288703013)) (lf 47833655337027) (lf 8265145767599913156766)) (node (node (lf 14429905047) (lf 3195205) (lf 14429905047) (lf 14429905047)) (node (lf 12282388643) (lf 139652339056726) (lf 12282388643) (lf 12282388643)) (lf 1062963875027697860) (lf 827433)) (node (node (lf 2214846487) (lf 3391859) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 118761551708356) (lf 8523735119)) (node (node (lf 6641602578041397330052) (lf 139271) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148511) (lf 6107586587) (lf 2089087))))))
set_option maxRecDepth 524288 in
private def p2449783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x318c3e387c50fd6277c4fd85b50bd617cc2f88c4113b6275c4f389210a86121c322892b90b624ac2c74bf396da27cc5f98c810f920d544e74c8186a61f9c2f585f113b6324c4f34c43979626725f9cb6d13e6272c5f987b90f921f1c3ec8ba7139e276c4ef835301ce26e4621835b0b7216dc4e389d713ce012c41a8c8113ed2fce4e58b6d06a627cc3f385b50bbe310c4ef4b6d93e6320c5b689cb0052009c64589df17e632543e489cf05c20c5c4688857125231043f54c9596da272c64589df0fc62fce014802706e60dec4e789c705c20c5c4688857125231043f087c517e531062da85eb1881323e3c18b9099171f1c2ef87e0990727cc6478c83191617ac4ed8c938c5e20cc4fb4c8b9916273c3e48c930fcd322e6498b6d139600a401382e1062e232442d89a91922322a649cb6d13960dcc1bd89cf138e20b45f9c9fb07ee08445f94c918c8a322262dc02b0052009c62d4c8f93e6277c6478c798f8e31e25e1c029004e0c5c5e082df13a62f0c1a54c8f8bbe2db44e580e70052009c1b989cf05c20c5c464885b1352320c3e38c8f174616b44ed855d0c36278a647c63d191227ec4138671191b27dc30f89e299130fdc4034c858c8a30fc63fcbbb0b1d24be4c8892e98fb26ac4954b6d98fa0de46428c7f0fc61fac3e487c5139e27ec1fb8b6c98ff321463e8c43988620b44fd4c4386f2039c63f8b6d0fce2e9c4ed8c0b1242216c4d48c4296db17ac2f889db13ce302c5b68c3e990b32146444c8b93f61f143f34c898b6a321e1bc87ea990b31f42da83790fce2e9c4ed85b7190720e44f34c818c4a278c097869d0d3e184425d84bd087e145c24e4ba781c22e9a63fc3e907ee30244e74c7d93be31ee3e3837918f3177c3f34c77834e04ba63ac7b7181931ce29e8bbc98e31afc3e14bdf8052009c1708bde98df07ec636c6bf0ea61b7a635c83713cd31a61db838898cf11ec2514c658e02275a4a1c999128521d64a5884f80fa213c43a4c6386a61f8a630c3bd0711317e3e487e697f31f245fc4c358aba30d262ec7c70fcd316e4658923062e1ecc2bc4c5985c20c5a62bc43d092d31561ea87fa98a7054c1d64c518ece01ba3bfc77f100522b64c888ac989f0dc43f34c4d8eca312e23886dc98931d9c3d64c338ed630ca623cb49119931165a489249887201c41c864513cd310660589da987f19144034c3d8f921f8261dc2c701212db65b689a8987323bc61bc9a1119530d632e85ac97eb1f1c5fa495593422552619c76d00dd30c63e38ba2985f11c43704c2d8eee1be246ac8d5135623b2615c853131d22264cc888898530ebc2144c27931e26444784c2583461082611c8070a162012610c07d027e21b4445c99b1115307e2f387e6983b30544644c1b8c8a1f5c60ccbcd100d305e2c785091005305642d89a9100d304e1ea83a698230bf41a54c0b8056009c6054c0f8f920db43f14c0d83f61b7a605c5430af130263e482f506da0d2a457c855115d301e33784db0c3130163b8806e98071f2c5f44c01931a2ffe4d0899e97fb17443f34bfb8ba21f925fcc36d0fcd2ed6015802717692fde2aa85ae97eb176c3f04bf38052009c170831706722fc65ae88c897df19044034bed8c7a16b25f5c5d50a7a1aa25f4c5550b9a199c2d64be78e06271a5f2c6730b652f8e2ab861291a721644694be197b6248a5efc31717bb232c5edc85117b326343eb4bd7979a1f5a5eac2f506d20d324acc8571251249e2bc895912f6249a5e9c9a112452f461bb87e6979f07ec11f4bcd93162f2e4d589a8979319c42d94bc78bc61f82454c98911512f161c388e190b623825e1c9c113721034205809097830b8c5dfc029004e0c5a5dec47109792eee4978991135d24264c4890897731adc3da464d8a9619345dbc48b0b1d2ed62a28578976715542e785ae970b2e144654bb18a8a276a5d7c2f50f920db41a64bad90721f825d5c88f116f25e445b4ba985c60ef41894ba78f7216025d2c7c5105e17c43f24ba38aaa17442d64ba1854a095a5cfc90f133223f25cec6e10dbe13f43b4806e97371b8436f84fd08e92e4e28f8b92973309ac39e4b978d621d0438f4b958d621d045aa871f12cf26744d5896697270b2c0484b918f8a20b440e4b8f8d621c9a5c6c26507592e2e27b87f497131b0c3e14b878f1220a440e4b85934226325c1c0ed01d62d3a4afc97b12bd2e0618981d70dc52dfe3e584130cf6209207ac0f501892df61d38b7b8346184a5bcc1530c252dde42a895896eb084419c4b738be62b5a5b8c3a70f76207a5b7c85111960c525b6c85b12412dae1ec8b5a96d31cdc39e829f09ee01ba5b3c5dd0b5d2d96436884380b6210c4304b63907a00325b0c6c509ba1cea5afc00d00b620f44cc885e96bb26ac46a4b5b8ec61d840374b5989b619d43084b57880220125aac3c50fe12d4e24784d7089d2d4637d8b0c969f085410b8b4d801a01f4420899b10d92d2e436807c9693214c4d14b47888610fc39a4b4586de04ba5a1c55f0ac200825a0c0ff0b5d2cfe3e085590ab6038401081ed06592cf61ae87d6967707ec3704b3986ce29da59bcb3515ea17245694b358b7e170456b4b33955217045564b3186ba0d8c5474b2f95ee16fc5864b2d965a2cbc57185bf15cd2cbe2e285bb15e92cb65768afb0b6e2c42595c02f016e05bc0aa807f00dd) (q (ReplayFast.packedGroup 6 0x2f9a65fcc7d131532f65f8833a997715940aa4cb986e20d3265bc3af0ff532d61bb87e299670fc45f74cb190521fda5e4c7cb179132be41487f4995b20cc3d64cab8d921f0a654c9b511eb10a442cc85911e9329e23c849d096d32762f38c9c994b19144014927924e1b4a651c2e906752d265a4895699430db417a8328993f027c04d8371048d327637e8a4e99370ce411684269933153441f4c9787d60cea64ac2f905f60082646c7410fe13206108833c9083266c4204b6596ca01f2635c28504fe10ba633c2e106753196393872109d61322631c7771901316e1bb824698930ec42144c4186c6301e17183b10625217e42f805a97ef1bec5354be98e0229aa5f3c6fb14c52f861f483a497b717bc5b1c701149d20fe41f8b629787121c2c74bb58aba301a404c3f11011243e4cc890e87c710fc27a847887c30f8c03483e0968714ec62449c189f613e436e49b7936e2b5c2eb8ad2936f176c2f68af49253017c03080a10ee61eb2491c70513b1216e37e88578dfe29ea255c5ad095616ca428c7890a661eaa423c5ef0d511a7e2e98bf6800332645b68c650d3e272c5b6800113be211c2f489db135216d442848478d3e272c00089df16da211c4ed85bb135221464918851131a214e1b187d6908f012c073869f139600044ef8857025e04b40b9885b16da0d8c4e089e7036616fc429808d0fae273c4cb88d3108d215e5b68029004e0d4c1b789cf05c20c5c46888571252214c4f389a913b617bc42d49a98b76302a42dcb6d009614f44db48538b7e2f7a000c9c11372039c2ee804b10b604bc096817300461a7c42980e50ac216bc24985ad032e024400081b30d360b643d582c90489216e5b6869f139600a4013835306de273c17083171192216c4d4885313b62ed44f380e70bba2d0c2d8863d0cce326a5a1c5dd00022db407384930df62d0c4f54bb58b8a2f7a5a1c9c1137230d429e89e30c4a1aac35089f7032e1d94048890d8f5a0afc3d148538bba039c5d985550922012c5b689c11372008c37d89b713d612942c180d501be00840f786c317391a7e48685e913b61a7c4ef837510a52436073804b06ea04b407089db0d3e277c429cb6d121a273c2dd8c0b124621444c68b3c8d3f039c02583750bba04b4070812f02e627044dc80230d3e12ec25c85af09f21ef42af8b4308f207b45ce469f81ce012c1ba85dd025a034c097817316da27044dc802309221a7c01081970df607b42d689eb0f7a2e7234fc9c11372008c2498491012200840f6858b8436090a000cb6d00021a7c5b6800110a6162a59fc21d0699214e5b6800106a6214c486cb6d01ce27044dc802305ea243437d89eb03f60cb406980dd00421b045ce490d843a2f52465c97b1219214e1ae89ce8d3f0d9c4e3458b86c6272a000cb6d0002272c2c5869f13b62f6c62d469f8d3e2db400089cb0b162f7c4e780e70052009c42989df0fae262c4c6885b10a226a4465831706362f0416f89d306960fa420789fb078a30fc63589f690a72db400089cb17be273c07385d30aaa16bc2d6851d17ba211e0738bc28d3f2db400089cb0b162f7c4e7836f1931162e00089cb16da039c2da884713be16ec2df85c10b16276c4f389d71932012c429812f0d3e2db44dbc6fb097a11c44f548538052009c1b789cf05c20c5c464885b1352322441889fa908f16d45b6884713b617144f380e7186a278c312883713ed211e2da8b6d01ce15542d68c63138e211c429869d025e012c632485381ce16d42aa85ad18c6271c4238b6d1382279c2e489d7009604bc0968173032e06ca423c0e70b6a15542d6863d0002272c014802706de273c17083171192216c4d48c8913f62fa44f3863d0052009c1b789cf05c20c5c464885b135232244fd867110523232000cb3f0b6a31045b680010fae263442889231816276c2f48c648d1b100461f40f393de1d044f540018b6a039c00089b713be17742ec85d313ae279c4ed868d139e03cc17a834b110a0fa4423886f16da26fc4db87d71316263c42d8853135223c431789f7105227ec40288070a160634347807d10ab0aac216468d96da039c0158027004a1f5c4c5898d1326216c42888551352248c48685790c5e15044fb882913f6322431e868d18ce16ca59fcc4116da039c59f89cf05ea0d2c1f48c95176a277c3eb898d131e2144429892311e2302c4ed80e102560cac0d38c28976b039c17a834d06960b1c5b68be713b62f844e089b90056009c2bc8bb50a82278c2d785ad0ce614740484be781ce038464b812d04720cb259fcc4116da039c4e089b9004632543eb898b131a216c42889a91246327460589db01c204b45f3804d167e16025f3cc4101ce2db464a87d7131a2144491898b10b626a464e8c0b13b60384096804b17cd3276073802b004e277c64989db0af22ed42a089e30b5a19c431e8c9b991227ea64acc4116da039c4e08023192a277c2df85c10b76279c4eb89db01c204ac0d885810b0e1f04236832d06560a6c0374c959882325464ccc63138d325e07389c11372008c0708555025a160c2d784a9009932565b680e7138226e40118c9313b617142e389e713ae012c097869d035e16b42d88b43092607b404882470576090a649c0e1190715542c04c8187ee2012631c70316d931065b6837517cd2fce1bc87e296db27cc5b68bf306a6) (ReplayFast.packedGroup 6 0x22164c4888490f7262443d4919933625ca488c99b122122ce4cd88b2913f266c44f4879933621e2458c999116122964cc88a49103266444048c593222312439c99110e5245e4d08d6a8877268421d41c59342071247bc9a11275238e4d088e2917726ac45d486991ee21a2473c8f711cd22664a9889891f7254c49e48f992a624ca286c97b0a190a2e4bd828a8f6b261c3da48c7930a1ed2462c9810f6922ee4be87b49137260c3da450d922e143244cc9190a1910ee47c843a90e723ec21d42f3918e0bca438c8c505e50a2e45d828a838b22640e248699136071203ec87300f92196438807c80b721a402d486390c6016a426c86500b50036426800c9097212c006484990920032422c84500192e663638b98970700e45c14b4f80762d3a060c0c1198d20f6014883c9b6f1afc6ea4929813e24a2616c6b7185936be1bd8db68fd30dec3f44c1386f636ba5efc2f71825214e1ac8bde891b16fc42940f1807203c216ac09705a906b604a81ac819f009c06741e78052079a0f4c02903d103be01c80ee843300ec10c4461807a123222fc02b08bd1176015845c809300ac2304025804a0122295c0990a55033601380cc88371f1c20d4d73814235ca62bc04518ad1276022849c8933011424c449b808a126a24bc045092d013601f804c8a7f028429f40e5805e039216ec09f05b92e8613b8ba0972701145c942278086089a084c041021111d60198474840b00c410241b3813a06ca112c043044908a602182288447010c1114479806611e223bc03308ed080e0188202840300c410041ff806207fa6dac02f1b69352e27a8d4a87c700cc1f1483d8d5e1ae435d800d03d220f44cc889c9bdb01b41f34deb89b618425dcc5f10fd525fe4d0897f177137a626d87349bcf148428987aa9bcb1e9428a87ac9bc7012c25d4de189b6148a4b6c97b12d9267e4cf87d69bbf30ac3eb4ddd809604c26edcbd71949376618988cd932223324b4c64f15c921b64d0896890c31f1440f43cd8c6a1dec03e886d133621841e687490e8e016a6ebc46f0dc937563ae87351ba713d436e499f933e26326e8c19d074d373e2a58ae29b9b1d5c3ac806e9b97098c1d2486b90d601f26e4c29304dd371e3e5866710410f363f883cd079618cc02d42b5856e0ad419c4dc58812370e32588069b8305a418a486780b625244334dbf8c9e36f62a5858e9b772ffc496484190820032480c989120136e615482a706712476063831491ff24744cd88fe9b6f17cc3f547e98be61fa26dac0b702de03926d9c1cf039a0e926d8c26f074936be02585f3025d36b62f987e69b57012c25e499f9342267c3f84da98e7e1b926d3c6411b4b1ddc4014da384d60e922d5c7b90b5536861d781d70625367e23286dc9b3b075c11f4d9b892216a26ccc6711049365e2ae87c29b2b069c34b4d93809609126c8c70115a1363e2a58ae49b1b14f43d54d8b88de1b726c4c3ad074a05c45b44c518ed23142663c0c3198d361e03e886b11793616174840107112e8e2ab87f917c61076308829f02e22e2c037441b833e068c5d1434f883a022c20d4347869e1eec1a34d838812360632b88069aff0b141374d7d8c861a5c281858e9af701ac03683de9af3068c20f4d77876e2b225cdcb9b1aeb00cc3704d7389f614fa6b8c35b1adf0ba46b6c3eb067135ae4bf87b49ad307bc36f4d6790b6359656c8705150930ee0218c3a9ac71e2c208881e9ac30b643c587aa9abf00bc01985829abb105c4104d5b86f61f8a6acc29707bd355e4168c8a9aab0b8c1708aa69aa715542e885809aa328cc0484d4f8dfa2b42690c01d003e3482225c6130c2a112c2704d4d82e2185a435c99910d5352e21f84e09a9300bc0bb8c32998b1ed4662858e9a8f00bc01985849a8b01f4077887112f2221a6a1c2e30625350620783509a7f209c3e2881c99871f146614d3d8f8a20b43f04d3b8ee6335a64ac9c51406325269cc5e7177924964c889249a6f0bf43e149579322255a69ac6fd14c534ce21488d5067534c639986189a5f03fc2d648df91ee237a4c7c98f132226bc4024d198df61c045318a4f0b9e3462696c07f00ba34ae06081549a530bd43e14d27938a280c64a87c29a4b028404d8a03010612ec25e84630939348e5e688029a430c1c3e14d1f8f8a1f8268ec7751009346e17b8c709a332ef45b14d17907229aa68ac54b17850d161a287c2977b028404d8bbc9a2710fc36e4d118f9616a2687c2fb0f85343641b86a8995b1d94050809f1959342e2aa85a89a130fc44024d078f962072682c01b003e159a681c3b105c60c52680c33b17060ce2437c86f00f933fe243859299fb1d946584cfb90523306050809f198125464a9895099f31f5c535496792ce1c8267bc46b0db933d63e084dd16c20e8430c4cf38f9616b2678c73f0f4d33be1b987e699db1cfc36f4ceb8e0a28fa674c40f103d339e2f587e097f71f1c5fd4cdd8f8e3372672c2f7074d338e1b9812e99c30b841894cdf81fe1a7a66ec5d10fc1331e66387c28e5f1cbc1d64cdb83f6091a66cc76519af1e443d34cd58f8e176c3f34cd387ee3224668c339199f26bc46cc99111b133364d7895d93222572665c0ff025d33263b286de998f006c00e86c8998b24b44d0897e994f028404d8083140601844e28ca69987209c37f87e306f628fa660c7ad0eca))) (q (q (ReplayFast.packedGroup 6 0x26b4466892f118a238c6a183150b1e16441c4802903b2029401e8439026e389a59ac1e11c2e2cd45848b1315462c9457e8a8b1652152c17183650b7e1f5c4c6898b122e2f2c7164b35966a2a9454d8aa1140e2a5c71083f118352cd670b82e3166a2c9c58a8a8d15fe2c2c1b285bf0a961f5c4c6898b186e245c63e86ad0b1e31040eb86b716461d6c24386e308e22b8259acb3515f6396e3818a7e9c3f1ddc57c4b359c2e387c3d78b3515062a242df8dd5135e24bc626c6e90b1d2cd670b8e1f0d5a37544d78c2b166a396c7328b06966b2c441b287d7189a2cd272dc9af1856396c732c3650b7e1f5a72dc9b510b238ec4718c3705c615a44f98a3107e20d841d8831507120e1c6a18427026e04ec0dc81df05a2033c43b8e53916220fc35e82589c7f1564235844e9c5b0d9440187af0b7e1f5c4c58c7d0de2163a70fc2e31c3e2a0c5448a810b7e152c6628917135a1bb44014e1f85c638ec48b854b16022c1c2df8c1d86ca387a0f0ce1706fe38fc0f08a85153a2c741718c1d163237544d789b5119a236442c83f106c20ec46a18427045a17ac19c8ab313f21f243f24e1d8d6e2c5a702c777162d30765428e1d183907860f08e051c5a2bea702ce531c2e1abc7028e5a9cc310142018b649c0b0b8c2a588bb131638145938c1d1519393e37d8a889c931efc1a54e0585c6152c7304c1d86ca38120f0ce1703c22bfc53f8c1d152d38de43b80ce83c307847278b0a9c4f033c424887c83c307842da854b1c4e1abc61e8aa5151e0a2e6ea82e91c7107862a58e491cd20fa40f08aa316520b8c71b41e187d2152c7378aa514ea30fc73389af136224bc462858f05de0bc44e58a090912211452086210c3a218c73281e107660b4c127828a9cdf0fa42a582e30d5e245c4d688071cdb1bfc5464e6b8f9217ac1b987e49cd3152c7138aa51546399c1f88c3f135e24bc462859105be0ba40738a8f0f92280c1a54e678d62399671a8a9e9cc704ec5af4e358eaa1fd2713c54b05c638d47134e61922e38ea71bce37187d397e420888301dd397643d88628133026404a86969c932c545418c1d153538fe71f8e489cb72a043848b0694b7296c00c8015002e24f2729ca750e122a8271fce531c7e2ba2482c45f001a2412729ce5314fa2b945718a951c6b152c71a4e539ca62bcc30d8af49cb31abc45d4e538a86394c5408e351531394e30d8e529caf21dc0664e558be61f82729c54315062a6c71ac2e30d5e38d2728c2e3122d38de71b89ae9c9f2a0460e8a989c9b186c5864e4b8f8a2082724cac5157e186c5614e479c4a04f2722c84511190a2e3a2828a9c870dcc3f14e418dfe2a7271fcb0d0c362c0a71ec88510dd389e5468e271c7726b46ea4e39922e26b271bc6af118938d63da88d3137138ce5448e318dfe2c62717ce27131938b63848a7e9c572c0c3848a809c532a6431f8a969c4f1abc48b4c1d87e230744dc4e2591162d2a711c54b0b2138861b3836314e9387e3eb8e1d9316386e5e58dd49c3338641af8365151d386653a835914ed26e61d889b89c2f385c70c8b010c9e2bd270cc6410c8a2bca70bcb1515fe18fc5854e1585d20ce2709c25d0e713846588861f160d383e33c867b00313836289851d0975382e1f58e09876e109a703c26b1b1138163eb8b2f0e122a0c2df8a7e9c0712bc3d34c01930225944c3897b167a30046464e01956a1d045594dff9506172453d4dfd962a187c5854dfb88e61b8a6fcc2c5059207526fbc26b1b9a1cda6facdcd0e6937ce04785190e7a26ac1364df1808a01042d74def8a3a1272663ccc71bab0fc44034d7596461d0458e4d6b833a0552663cc89154d28ee0188d74946f10044034a3381161a12517c6c70d030be43e1467d8d02023433e4a2b811202143424a278ab21b143e14a238342042201bc09b006d287e0078011060d285e586861f1605264650b899094370bec2ad87c2942f1fc41de8a9b1427187c54c4a0f851a1cda505c93d0c3e260a4f2c01b05f62792503ca9b152e16fc55049a183922682501c373151d28060f18ba893f30dcc55949e581b60cb4195829b040126f62ab84dd09aa11dc2bf49b985c60d840f1831293571cd4149873c93430a3c0ff499b85d20fac1ad8211067223542134999968e1afc23984df0e692646562861f158500864f08020931327744c8498793a226224c2c9f9130d260e4f48984930327d44c1497d93fa26024bdc9f112f925e64ec897a92e727344bc496593da25ca4a9c9c912c925264ea8952927b27944a44091938a024249dc9c5127923ae4e1893a807f00b401f4035937600d2026c02311d500de016804c804b024c01b8024812326f404840198032024200bc0170121005600a80908043287c0104991943600824c4ca0f0041261e51b8020930b289c0104983946600824c0ca3b004125f6517802092f7285c0104979941600824b9ca2b00412596503802092a7284c01049499446008249eca03004124ee5008020810f021c0104085810a0082022c0450041010e0218020807f00fc0104035806a0082475c9b900410226044802080830104010405b91d6016a006c8eb001901f64a4807c90972524425487f929221fa432c97910c921364bc884c909325e4424490392f2240a460c979118121c64c48870908b2624422493393122592450c9891141) (ReplayFast.packedGroup 6 0x19147688a7e9dc330e418a4ebb8d8e098439b43b9940a271c51e82e307720fc41d88807135e26b449788e307120e1c1588edd06aa0d4c7738a770f921f942da85df14fe150c462858f0b22070c28484391d753b764da8859135a238c4d788cd07620fc45028a3d0bee350c6268ee11db90ee61dc8405100626b447189af125e3b8c773c35305c60ec41aa838914ee06143e487e50b6a177c53f8ee58a861642771c3b9080a200c76fc9b510b231361d881a908510ee640189ad11c60b8c62683b90fea3b7c1278755150d3b861dc82e304f23b7e1f88386989b200c4d7892f05c63b7c1a987e30fd61f1c2da8a7f0a8631344624edf940a28f42fb8edd935e233476b89b510b226b447182e307e20ec4712842707120c5403d8edb814e04fc44788c105a93b662a188c49daf0b8c1dd8e7381960c52712c9b510b226b447189af119a0b8c1f883b107120e1c18a8427014e04fc1528e24974707847398ba31d393b5600c8015008513ae39084eb0e4d3b264c68997186e238c42c8ecc97470dfc5d189fd14e62a345788b270aae1fe43fa841d053e1c2458e875b1d920f7a5d1cba315da3b4e3818a7c9d9b0b8c1f883b11d992e8e76983611da61fe43fa829f0aae351c1bf8ed51baa18f45d18be30c2201840418a6b16561c242c28a630eb6352a76ac5f71ce13b4e3fc83af0aae0b8c5448ed3135e388473e4ed38aae351c51f841d1d8b18f46ea4e7d919a30ac18a87d7018e16d42c04e7383c239cc5778b291cfa191466e8afc9cfb2a2c73e8aee9ce326d442c89ad11c626bc46682e307e20ec47384e7386fe39cc5398b3515e139ce7628a5313ba29f4739863d0c8a2b8c768c55d08393b3e1588c209d9b0c541c484270852029c0ae82d1019e21ec437441d8ff21fd420e86129ce70b8c2fb83f107620d8473988069d97029c7374ec586fe3b1459ac7f90fea0a7c2ab8d4717462cd43ad876f00de3b260b881770c2e1614763c5191a953b163fc87f5053e0dfc02e83de9a9b3adc1c44b358ff21fd414f85571a8e2e8c59a817700de2e2c30b80b71ad52cd614f85571a8e16042c285e709fa11dc037843f1a99078659a81e11d413b0e3818a829d831df440241e19916078275bc8e71369393e2288578966b2cd40f08e4f1d6d3afe318862d10853af61b28e8585c63a12727c7031c9d3aee5a580ad10813ae65f889b89d6f322c5768eb58c362c1a759c5470a9220fa727ca7d0c362a02718c55310892cd659a81e11c622a1466e8e4e96831f3c5a04e31966a07843818cdd1c613a563868ad8966b2cd474a8ea09d5f15542e98d2e9d2b3a5459a8eaf0c822a04758c703160d3abe59a8ea89d5b1af4755c551122d3a5659a8e951d532c9c753c70315193a962e9857e9d47075c6204ea195063a7e3818b109d2b2cd474a81e09d3b2a2c3818b249d2b3a5474dca750e062a8274acdd5135e26d44668c2b10b23a5454483f107620d8474cc4270466350a74bc70515b93a562aa8e910b6a37fc749c4710afd37fe3818dfe9d2338843eb4e8f83ae1b7a746c1d70dc93a2e37086dd053a07fa4e0c9c10a7d3a1e07f834a9d0b0ee460ec1df06252cd666e81e183c22cd460e8e7595de2c2430d8b12983b3a1c73a8b2d1c2e3a1457d8a7f183a2a5a742ce75165a385c73b8e8514ea2a8454f8da5135e30ac1b387d69d0b385c73a8e771d0a0b8c2a58e67150e1c0c58f4e8986ca1f5a495c92b131539d673a8e87962a2bc473cc61b161539d670b8e7515c62bcc54b854505c639dc7338af89ceb39d454a8a9b0c362a6273ace771c2e0b8c73c8e870a8616dc73a4e8795ca2bac2a58e669cf339dc70b8e791d0b0b8c5728b051d03150c7334c9b86a60b8c1bf8373155e331c1f883b1135e26d446688d910b2326c6a14e7985c639dc70b854b1cce3a045438adb1cf22ad4741c7c91ca93a062a582e3090e163c66288f913661b9c4014e7f9cfe2b9c2dc8ad69cff16dc2de8ad09c5b2eec4014b3583c2385c59a8e2d15462a2c5948e7d9cd639e455c4e7b90b226d273cca3708020d5c1088e7a9c5b385c7168b15151a2bfc5858aa51cfa16d42de8e7915c139f6171854b07620d8473b8b230d6e331445d848711922b8418a85e708e2031c3f087b90b0539de3ad87f49c5b38b453a8a9b1cee2a5a73dcccf1c2939de1f88c3f135e236467387c9151e0844174835b067138b670b82e31c5a2a0c5808af50a960fc41d88361100e26bc46688c51a861ab40eb8cc89ceb399c5874e2d85c6385c71685b51cee29fc6ea89af136a233446c885907e20ec41b084271a8608b473a4e778b6a16f473b8ad51cf311c43f087b90afd39de17185690a960fc41d88c3f135e26b44da88cd118a238c42c83870712070c09b813b0fd60d4c2138315054a09dc067887d116e1adc12c4e2d85c6385c7168a7f1baa26bc4da88cd11b221641f883610762109c6a1822d0bd639d619c8c3d155938b617185691c5a2a041f88361076230fc739c9af135a26d446688e310b239c618a838908520574053817d1cdf04fc067887b111939a6200833a9c5b0b8c2b4854b1c5a271c50283f1076230fc4d789ad119a24bc46288e30b1e16441c383890872070c09c8137027620fc4248877110e033c07783550629399e35b8777122e39964d688029c5b152c171856907e20d841d88c3f135e)) (q (ReplayFast.packedGroup 6 0x2a2277ac2e3131a262c61b88e31796350c1c38805050e3bd25b7c36116dd3cb605380ce9e53005c4c04cbd9e5a2ada5b7cf470aae17dc17183bd0c6a3ca47aa8b6d8c6a0b8c1de87f10c662f145b68807135e26b44d988cd11c625445df83150712031c05385810b6a026472e4b6d8fa60b8c1de86451e8a2db47a48a4514aa1f1c2e88d5317da031c5b74b6d96da2efc65e89ce9e93192c1de87f1178a18cc31a82e31e9621340028039141a223c19d813f11ae238c1c44f458c8a18f47a48f451d5e29527a2c6450c7a18d47a58eaf14393ca62fb82e3077a3d3c7aa85f705c60ef43f88633178a3ca47a88f450d1627cc429c853139d3d3e2fb82e3077a3d3c7aac9a3133a23344708bcb062a0e2440380a70c9639ba7a9c87b019d3d3e2fb82e3077a1fc43198bc51e523d3c7a8c807135e26b446688e3177e0c541c4884d014e21f40674f4f8c7a19147a28f499d5e277a7a2c68b1e8a3d2c3eb8a309e8f3d1c1b08f49155618d47a6ca5113b617dc17183bd1e9a201c4d789ad119a2364471833b071206143198f209e9b286452889db0bee0b8c3228f4b15c62ffc2ae87c70bbe2fb27a4c5f71ce230fc7a44f4b8c92192c17183bd0fe218cc5e2884310ce2d2c4ba8f4b100a26bc4d688cd11c63c841c44f4b85c60ef43be82b1070e1d3c47288cd14012f161718bc49cbb39740674f49866617dc799863d1ce2201a7a3c70315d93d1617183bd131a262c61b88e3179618d41c488070c66192c7904f438c7a19147578a7e9e8317ac3f54b4996921fc279fc0a50a9e164279ec777163d3cee29386969e731adc4624f378e32096279ac4d50a7d3cce5558d2f15c53cc63818a689e5f11c43724f2d8c7a191457d8eaf8f9e3aba795c5570b013ca617183bd14d22944384855714c23ca42da85c91d262932794c7d7131a30dc18a80c70b0a11c4386c70d14993c9e0ec8b5e9e4b153c05685909e4711ac2bf4f2185c63a1418a884d014e223c09f4ebd97ba3af278cc1e11e323c763178b149e3307841f8862f15063a8478c836105c60ef47908807135e26b4466892f11c60c541c485730aee06142c88f1c9e43195c78ecc8b15e93c6654185f71e320d8452e89e705c60ef43c08f1d10093c6654185f7144a279c52e83611e313c7e06483189e330b8c1de8f1918463c764d789ad119a238c76b8e85071218dc78b8f1b9112217a78cc2e3077a2194435888f1e321fc431b863910be2f16742827d178a232278cc2e31346267446688e11e2e0e2238ec71d04b134be3e4855d0bbe34ba78bc2e31dae0c54064813e982f195460b45098a12163a63fc65518fe1dfa78ac63d0c8a29fc2ae87cf01fe16b42ee8f138e0229ea0f0c1e1154629d46648e409e231ac454f4cc98eca1fd259ac6b50d6621021dcc6451dc907860f0837f05c60ee458a8b1313d2297c5418cc915ce155c59a87f9083a2c441d7863d06ca375473e89ae99932c545418a5d144a0b8c1f883b106c23a8478589b91a862c340eb8c8b15ea150c7888805135e23143568cc89e233324787c6bf1e1b1ddc5874f0b86c20ec41f882e3119230dc4708bcb11de0e241c38805100e10a40c482b10a1605760ae8ba390d622de44881ac877307845d183b9116e2ca2784c5470a922102783c1cd04d93c0e4228185111a04fa45bca8b06c22a2c2fb8f03164a0fc46458afd187e26bc4d689b511c6216462688b69e0b232461b8bcb187e201c57e863d0aba1f1c2ef85ad17da03fc55c4bed91ae26b419d880701ce2fb2781ca6d146a17143eb898d186e0fc4779cef318810ee65d183b903c13c0637f8b1c9df71d6c77cc6bf0dbd0ee61dc8a8d06c23bec5468703164e29c44fd82e30bee0ec46458aff0a86390c55d8f011dae3a146a1831503ae032477c8f0313722c72781c6ad0dbe1d6c35b8b229df30ec417188c511ca23c41c48c4d1df13c061d882e3119230dc5ae88e111de0cec1c48c4d0852109c075815d05a63be677c813e9dff150c57f4efd87d62aea77dca8d0e062c9c1f58e4315753be6447862d1099301e3868ae087730ee46038ef91c422a2277cc361180d3bde1c481330c253bd61588b649de717143eb898b1796201c324864b100a077c0148ebf0f022d2a76fc13307113b4675f8b4a980f0ee46038edf0c8a18f43fa86ff06fe3b42777cc2b11c93b467778ed09dcf0b8c5188a691dce23245ae88e1067638f405683889dcf0b8c76b8315019228c45348e3d1dce235a71ec33b056a38f40784ef18f9e34ba773c8e307123b3c1c34edf9d32375276ec5c50fad3a664d788cd136a21641f883b11d31301e17185f7147a281454485c507e20ec476e87d7100a201c4c6864b0c9230dc4718ed7062a0e241c380c91d9d0ee61dc836107720dfc7778c070c7a19143fa86ff1da1301e1dc8edf180e26bc6ea4edf9dbe078c1bf8ee70c7a19147778ed10fe93bbe02e805f07be1fe2768c7651dd63b4457b4eed8eea1e925d5c13f17560962773c37f1c86331a76fcee7080a3b7a775c76513d93b9e2fb8ee69dd31ac457c4c07919a301a729c62d0ae6217c72988c49dcf26bc4d688e3136a216445bc8cd1dae0b8c5df88d907e20ec42138d43062a0e241c382d105a608b40ec80c9027e3854446888f116e09647718845141a390e3e48e429dc7151c35e88c4877328fc4e483b90c7a) (ReplayFast.packedGroup 6 0x230a70cc0051c3215a42fb8a891d130d847384e198bee15a44d78c2b06fe3dcc2468a7f1d1238647384e898aae174c2c080d501be15fc6a38eaf0cde1f3c07f85af087a3a240224f738bee15a41b28e70800b00147504f6d85fe3d1636387c2800b00146ea4ef391ee1822764c19d0c2d3a266b582ff0c2e1f0c3638d4a96573bcc3eb4005800a0b8c1bf8b2b15122c941f88641160e191457d863d197a0d5c2e98e891d922322595c00516563d147b4c70315153d162da86450c8218f4171837f0e062a047a28a7f1d123abc4648a7716ba10045ab8ee78dde0ce2744c5571a8e15fc2c08be30c22031c0b780b702aa10fc27a8315011a01fc1d784e116b61fea595c6450c7a00141718b2b15162bf41b28e891d5e262c7738ab89657190431e82e31656385c5408eaf06ca3a24557898b1dcf1004764cb5d16e92cae322863d05c60dfc2ab8be30c2204cc77383651d123b244c68a55186e238c75785d3148a15fc2c08d8509ea031c59583af062e1fec0f1877114c13b9e31e8be30266155c3088d470c8a0dfc51f8f4514fe1f5c75785d3131a29dc2bf858111c6361421f84f501be03541d781550ff602345ad84e087770b8c1dd476d8eda1fea764c6450c7a0b8c1b28e8913162d7476480390076287419e8eaf14193b261b28e890c92192c2b48ec8800b00147504ecf85c60c541c48387019206247674005800a3b9c6ea4ef3932a254404c4ee78c82288452c8a8115ca2c1c1f88ef2800b00146ea45278eb61fea1ddc3bb1b810016171863d0c8a00145448a7d14fe157430886130266191453f8a05138e28f434586490c9618f477388051e2a239461587d70a4e386278ac38f071209ec1588ed09dcf100478a8a7698d313c442140058d161924325800514a2286457683651d923a22293c55d0f9e03fc63440058d1617dc002852714d229141b28e890802262c5ae870d84223852293c6450c92192c773868b0c920b8c1b285271d1226344c58c3716ba2f0475f8f69080228347b640058c8a18f47b9800514aa15743e780ff0b5a17743864f7395f615743e780ff18d218427b8c4450a2e125a002c62d0c621a2c32585f705c60d942938e89131a30dc4718bc110be22241f88ef3000a04fc7b5c3b107113b9e55b840106ae2d5c1d88ee69ed33bcc01c803b06822832779c3650b8a3a244c68c371de53d8e3ad86e29d7b092439b4e6b8aba3bc2634c5ad0b66111428b8a138bba125a293c3651d7907860f085271536284c29381e1154a3d8c54a8a9b0bee3da47b589af135a23645ff88e31cd62a3c17484011ede17ac6344f6f877e1fc413e838698d3100431a86331482272c42f88890fd60ba41a9833b1eaa31a2735ce6b15293db6202840316953dae29381e1154a3d8c54a8f69153637543228cdd152d39a61748e689ed3149c74d4f67870e0e2c178813e9ecb1c045494f638c5e2a6a7b0c70314e93d7e279853e9937290c00a8019002e25ca293c1e10a4e326c6fe4e9f8b7e2bfa64dc52703c2326c74f4e1b9c36267264dc3610a4e078464d8e9f9506187c5404c9b8a4e0b8c0f083bd19362c041f88e9f119223845e583890bf6201a74fc3f11d3e3d6457382e3077a350c742831503b2031c4c8899d1796201c66e8e1693232c0452e89e7144a0b8c1de837f132213c431588631aa6385c57a88070a9626bc4d688c511c60e2409d86b910893d663128b009e973c3c36f4c9b8a4e07841f8861f0e062c1c603861f193626745e58c3f19162bca64dc5eb0c3e296451089e30c6a15a45b68f4b0f72326c3f24f198aaa160a73ec0ff0f9e0d2a603c61f0c5e2b925b7cc43100d149e78c8b6f151a2bc4293835706ca2aec7358b268a4f3c645b78af10aae2a3453889fb162a17dc17181e1077a149c31a8e7d164e301c46488d316ba23844d38389070e1fc413e8633109a223c7aa833b1cd62aea7aac185015a04fa603ce7d164e0b8c1de8c069cfb2bc43848b1d1eaa0ef417183151d0a2bc431a8a7113f618cc73e886311ca21ec79683888a4f3c645b78b150a4e0782603c31514022c740638af1180e179c7ad4c079eb2160a293caf1151a155c6038527164d3d662388f5a8a4f3d6457844a38a4e120c2514f5d831e190c5a54f5b8e0a2b827acc5eb187a3bf27abc5eb0b01301e3848b1d15e2301c7aac8d3132e1f5c2da85c91d262b82603c3bd15e21c2458e82e3062a031c2c28471180d2dbe78c85f703c22dbc54183f106c2308652e89e7144a0b8c1de8bc51346267446688e117960c541c48805100e308c0af80a70f0206246104f51911604fa5e2c2e3077a1fc42788bc517f605840b483891e930c5477ac8cd11c92fee31d884d127d2dbe78c85f705c607841de83f116de29f451e89c71dea2fec40389af135a23345ff88e30c6a1fc41c483870c6609f4431887b11423d227a7c01712a53d2613e8f49019e0c640dc8f469e93001c05383191e8f1b440f44bfb86a6191453f8f4517f62a227a2cf431c313bd64e38a3d05c60ef431a8ef5100e26bc4d688cd17fe238c6a1831507120e1c13c81b9014e18cc4318867109a228445c888f03d204fc646807704b13bd631a8a05147a0b8c1de864b0c923bd44d1899d119a23845e5831507120e1c40280a71d9d3bd63228a7f0c92192c31a8a05138e28f41de87f10c661a2c77a87d719ba)))) (q (q (ReplayFast.packedGroup 6 0x13f43fa40478f6e3f7458e80470e7e1b7c0eb8b290f922aec17083090f760d4c1bd8a8d134208441e2831311922d7419c83e907d62b3c1d683a5115f0a6c7eb4047808e2b841bd82d38e0a2a32023c7c715fe3c047ee8b1d08e22bc42a1846508de2ca422887c915760b8418487db0fba1eec3db835314e627f41e2837b151a084446880c701963f8c0eb89a10626233c4648959115e2d7413a82d3067a0ce4037823501ce0fa41f58047159e04a40b683ac9fc71b7c3a98b230d6e3f864628fdf93461fc24acc54314e228e44fd88c916ba31f419e833901da0fcc2bb86370c5e210c58a8b4b0a7a122c350863d0b1d23461a98aff0a860c5446889590af216dc58a853d0d561a840928def09753f761bd8e6c9fb714f425d4fd9887a12727eac53d0d553f4e2a588c49e031f2455d82e106121eec3db83531faa2ca41bd8a8d04223f4c1e2831311922d7419c83e907d62b3c78086e11d1607cc4d083a5075a3f5e0b883e69fab1edc1bd8a8d1faa1d947804fd5951a1b747804fd383ae078c3708b1c9fa31eec1d383ad05220f9a7e7c3a705220eb2156c2ad037a095a7e6cce507560b0c6e44fcb86763ee41fa886a9f931ec41894fc7881e0e9222ec4e708b93f1652f8017002a260a7e1c6b505ca23127e0c3cb0e9a1fc27dfc6b505ca245a7dec36d06913eee01e88430a0e063c5a54fb986760acc19e4fb788da2e8a7dac017003201027d9c6510efd3ec601780330b0d3ebe2d7851d18ad3eb641b8cc89f571d945814fa9906e1fe27d3cf9f070d3e9618a8fa38aee1f5a7d0c5bb1dc93e7e0dc827904b13e760dd81e89f3716ec2a18591197e1f5a59acb3516953e660b08bfa99db075c6764f9591ca26bc7ca4f978d7223127cac3870e2e20127c9c8e7134d3e4609d8137019d3e3e2bc8959118d3e363dc87e09f17150c53e487590ea19627c2c6690cca3b527a6c4511e97031c2bc4c058ede30127a4c02f0066161c4ee4f43813a02843554f37807a00e42c94f338a4a1aaa73dce7b100d39c64dc8b029c831784469c5571d25078646981e11ce22a6c53a8e410e0a2a4a720c61f153218bc54a85571eea3902790c2870fe1078646981e1154620cc7384f1585d20cec71e80ad1e293b2e2ee8ef09d3710fc744c4f508ed39c674d88d3800a39c45468361151a3c045468703164e0ef476588d3134e1fc458a862f15e237f42ab873f14e627f42f58e890afe035406f846b08e625f40378f1f8d8607cc36f4ecb962a3b2c785c62f15e13b2e5468703164e17ac1de82e3062a031c744cf2b1bf939c600281e1165220cc7384e858a862f0a738c0051d51308623f8f84978b11c45d1c5550b9e15fa4c8c0a501e10d5e2e98580800b0b8c0f0800506ae28944f38a5d150620cc58983bd07e20d844c88ae7178a201c61188050f0230844d1899d134e233447088591dae0e242148189174530861f889e714ba2f144028361077a28943f8873f1e1626e45d48b0d03ae3d2a5e2c361077a0b8c4d789ad136a233447188591dae0e2421486250c6e05f4790499186c20fc41de8569132230842fb8e711c2d26462b4836107e20ef452e89e705c6201c4d789ad119a2ffc18a8ba91d0a2f1406381d90bee26420e1c1c31e6d39c617185fb1aa60e240638f4896db233418a4b3583c63c7c59a435786ae2db4738862f14f939c65b68357077a001417183f10c3e39c44038c3f0c7a29fc61880e71e8629dc1aa833b16ba1a3c47684289ce315a4738835306aa3b2453b4b6d86ae00145b683f10c5e187c57283611ce218d44038c3f1e9a18f47998ae4988f311c18a4b6d86ae0ef400282e30ad23a24320864b07e23e241b0863516da268c4ce88cd11c20c5476583889f1315542ab8e169d1315a41f8861f1d12201a7c3c4710b053e162a6858e9e2f2ffc5f64c5d8ba23172782c92f0b2d3b263e48e538bd61f9a712c12d025e05cc0d94439925e23341d882e30b6e150c2c78f251dca231421c8185038621044228883111a03bc1aa8f1686af0d5c0f0800510662a2a1abc00505c607841ab8833146a29b457783f107620d8472986410c9619243228b0915fa3c142ae8ec90f8e177c76b8ab91c4a2d5c5f688e31d9d394e1b083f1076227dc5368a3505c6201c4d789ad136a233447188591d0a3b5c6a1831507120e1c21381d9014e0b447294f8386e631e27bec5430b1d338e07f85df19c53b361b987c91b590d5e171856906ae3df451a89f7161219041f883b106c2201c4d789ad136a233447188591a860c5474283870712109c0ec813702760b447664f818bd63dfe3e48cee9d9b033c43b88b1107e3ab412c4357800a15a42fb83f11efa3a245368a350aae15a41718807187e308c31e864b15fa1f1c2e88c3101ce3abc55c835706762fb47828b5d11c623b47664f7d800a20cc0f04ec98c7a19147644f7b8bd633ba7bac5e71d253b266978afc9d433b24308400583c200143f6883a9d3311c443fc7530db90016750800510fe3dd454483611d313de64d0873a9d33001443f8f751d322a227bbcf5507113dd64d78c2b0e0629f42e28e909ee7159418087c290ff001443f8a8906c23a6266fc7cf19bd386658f86b1163121fe0028e190ad21c0c54089b510b226b447189af119a0b8c71083f1076231041c48387084e0c5413f813702760a9416a80cf10fe) (q (ReplayFast.packedGroup 6 0x19e03385f1041a1c4c4fe4d1f84d210441d64b358be21c4e4178d1e841b08340098011001e019c2c485f120aa0dec4a9905713ba150c4e882e106aa0fdc7758985208e20146118d830e26402c19c4713938626ec5a58919078a008c46b8bff186e245c5aa83130e262cd414386370e9d402e0098011001e162482a837b2016254a823c3c507ee0b841aa89af136a233446c885906260ce4116905e9dd727441fb80130022003c03385890be241541bd895320ae27742a182e106aa00c4108833911ae245c35686af13da3bac36f420d8026004400780670b1217c482a837b12a62744170835507e60b44106833911b223c48238426a0c71e04406505f878a109a033c0130022003c4c080670bde417a830c3f3042e0ce2793c2e106aa0fd4076833a83bf077c7934e73878639ca82fc70113b131261678207005a00c411782411391309e3eb8c270851159e32a84830b1d019e82b89dd0026004400789810b7627442c482e106aa0c24017802d006241541be80670f72159c62489fd07ee1f5c4c5899716ba216419d833901ce081c09481a720c210b2624c30913a20c74032806300260044007866118920fa41f58821104a252441583e7074e0e940a8869a9893415c4ee85bb13a20d54184806500c600bc01680130022003c624882b0fae26141f3898b132e0f145ae885908524174816c1a70251312682b89dd0b7627441708355005e00b40098011001e1f5c4c5899716ba216419d80e70252069c21483af078a1fe44c240678612162482a837d00260044007898120ae27742dd854313a216241708355138626ec017802d0046003c3eb898d1316265c61b8b5d18fa216481680670252039c084905d1f720cf42c9817b075e0c5418980c9036e3f72033c9d10026004400781a7096a019c4a444b586aa0fac6244067835e069c82b89dd0a8627441aa831d00ca018c008800f20be0ebc21483e907ee27f4415806702ae0eb425a88230d370b14048878d04dd12d6019802d0c7a1a6c2c7847b096a121c4ec4067905619843fa86110d42208c28a8066a0bf069c4e882e106aa00b4018905f067210b41039061859e090282fc9d107ee27f482cc82b0ff140b64e8835520ae27742dd87d7132e21644c58b5d06120194031802f005a004c008800f130a0f9c1e2905d025240b482c505d93a216241708355063a004c008800f01ce04240cc833b033e0fac82dc3a7129141664e88355063a019403180130022003c0d381af08520fa41f583f7129227f41d383a502ae198441282c504de37ac048500980260044007870712f200cc0169008a0af17947d85055805e00b4007812d0262064e0c98108a0a7201c6118874a0a30f9c1d3504f8a2a0242826c6431e75412e16283aca093069c35250478026004400783af078a261441a87f8a08b1edc3f04c47988e1fc2821c70312a541063bd886a97c309245f0440988120cec0c68806a07f1f5c65f8592a07b00cc016853d0baa12f281dc033005e40e62ab858491d3213447450258b761f5a78ac401138626ec01185c50fae26344c588e317962d7461f9025100a308c78a4f49801e004c00889890bca3d2281bc7650dc940d62e88d5f8aaa357a819c435099140c63dc881ca05f03b42c840678026019c39484e0a05b1edc51d502b9dba2602814c03300621b92813c8bb1315406e0098011001e15142a1901a989b0fbc6265025880a370a0b2c42d02ca109a811c82b103940860b5901f82ce10a280cc7bb0f82406280ec5dd0b59406e0108671127940662ec85aca02f0f041894407880e0ad4402501584d21cda809c1a701ce00bc01685b502510c760098011001e0c744c087bf147540461fb8338947728ec807c6fb13d940362c184bd13ba171c4ec500b84222742804c53d0979401e0d1819d075140163358b86a00700bc01681af033e049a69fcfeb1a7e06ca800c0e7034e049a699c02f005a04c409681a701ce34ca7ffc78b0f1202427fdceb3113a079a35ac063005e00b4098812d01fa06ca359c6b30d6a20fa50fc37b0fc90c763df8a3b13da0c743dd80130022003c50f85db1ff61f9a7fec6ff13d9287e18e87bb0026004400785df143e1f9a18ec31d0f7617c43f0883906393fee1bd8ff98dfe254a7fbc5ed0fc13fd62f887e09fe704c409681930365351e3aa873488b71b844f6445788b6115c5af431d93d2003c0088013063a26143e08d471fe318bc4ee44398c3624f218ec9e90f82351c4ee831d00c6004c008800f0c3624f421c8ff10f82288c08481990c2510e63e081b303223fac309431d93d2278418e89fd0c8a1f046a389dd05be26ec00980110046003c17a82fd12e627541d883f1187e26bc4d688e3070e0e2430d84388723146430b431d80ca018c41387f9063a0bd417e83de863b209c3fc87bb00c6003c18e83911042288c7f58ff1805e00b40098011001e2e9609481270be6287e1bd89239246254a18ec7bb00c6287c18e8ba49fdf066c20c4fed892e16ca69fc19510412e9641387e5005e00b40078ba51a7e177c51181271fd7065c0d94d3f9a7e20841658419033e06540934c838b9a320a7f4c75f0eba01ba7f3c3791fcb03841954fe3888e144424e4fdd8912122c5a64fd787b60f7403740478fb6011c1bd8e6d19922c72468c3d707b22342780c33b12b3237c3da48d180de) (ReplayFast.packedGroup 6 0x274410689e100ce27a44c085bf06aa1f5c4c58b5d05c2320235ac9d1041a278403389e90b7e0d543eb898d186e003c0098011056a2524170831d00c600bc01680e701d6049c06781b303220c541d783a68427274410689e100ce27a40098011001e26041aa845b042511fe0d381b3032a0644614445b8b7e0f0c0d58c26842708344f089d105c20d5403389e90b7e1f5c4c58b5d067603ac19c8f2718fa270c4dd80130022008c007845b078240ec49e854b0c7e18742c7884310c6120c23f8b4b0426211222dc20d13c22744170835500ce27a42df87d713162d7419c899710b21ad215ac9d106aa004c008800f07d60ec415a898908b616d42f589810fae262c4cb8b5d10b2385435acc49084d116e007801300220ad421ccfb113110ad603389e9041a2784184806500c60dfc1ef80130022003c15a848d13ea18bc4178984856b27441aa83b1131a30dc6a1820d13c20fac4c58b5d1e4e0b844cb885918fa019c4f485b70a86270c4dd8023084e09fc6dc8ed10c862eda106c06713d227441aa80130022003c6ab89dd0d6a16d42ef89810fae265c42c820d13aa0fac1d88f15096a27f40d3845a841b004c008800f00ce27a41068d5713ba0ad40a88438856b27441aa820d1aae27740098011001e1ad42ef89810b6a1f5c4e28413056a27f24e2c20d0612274418e806500c60e9c1d783e7138a0fdc4fe87cb0cf628ea4e2c9d106aa0b840098011001e1ad42ef89810b6a1f5c4cb885913162d74614833b034e2712699c31d00ca00441d6878304dd30a64e88355063a004c008800f085212d41d7905a8d6b019c10680fd1aae27744f4800f00260044031802d005e04a47f586b50b5a157421c46b5841a03f4033802d005e04a40c88195034e355c4ee89e913a20d5418e80130022003c3e587c713fa26041fb85c51e2a1f5c4a48997074e216461444598ba63c62106c0130022003c1068d5713110ad64c58bcb13a20fdc03389e90b1237144028c2313a20d544c58b5d05c20ad44c68c3707ee019c4f489c31376008c71e8b4b01923afc1e08314841b274410689fd07ee019c4f482e106aa270c4dd80130022008c00784590b6a177c4c087d71316265c5e58b5d10b23714403880518461a3c15a842916960f0475f4459801e004400989d1041a27f41fb806713d2018c0d982e106aa00bc016812901ce0cec46c88df135e265c40388050c8224f42ae902b00ce1ad44fe831d0026004400787c706f6254c3bb897b18e23ff2106c06700c606cc1068459001e004c00887cb13a20b841aa831d0f861ab469985b50bbe174c4c089dd0fae406c8134d3380ce018c0d9820d08b200cc01785831a662772775c3a71abf209c1f34d33801e004c008820d0ce224f4033861b13d11a6e1f58f008b3309a41d64459805e00b42cc85a10251083610687cb00ce018c0d98d33075e1a6c22c89f5105f209c3fc445987860f046ab89dd00ce27a44e882e106aa171441784589aaf174c6af44598fa6162403389e913a20b841aa8309138600bc01680230b8a1f5c4c6898b132e2f4c61b8b5d10b20cec21680e7035204a409385dd06fa27641158d57000e15240648579062e18b422c8863114207a26abc9c3004603c475f88829a6708343e5806700c606cc22d83e9147720a4410445b80ce27441708355005e00b40098011001e116c19d80e7025216d42ef89810fae265c42c89c488b727a40098011001e237c4cb8d5713021f5c2da85c508b527164e883550852109c170802f005a004c008800f01ce404c09485df130220be3eb898b16ba312419c420d8f96019c03181b313d20c2403280130022003c4c283e70d3608342e98ff0841b019c4f489d105c20d54017802d00260044007812901ce08344c0833b11be265c76e845b9abe2622106c06713d240d47f8406780ca018c184820d07ce116c4fe800f0026004403380210f96199c4e2882f0d37274418e80650026004400783e907d625241d2869b104927162ec802f005a06bc07e8128905f27441708355001e0044009820d130a0f1403380210bb234cc22d89fd0cce271407381130676235c46f8c37132e3ec435289dd105e3e944c049c58f9617640098011001e300c61a89dd0c4a24f222dc00f0022004c1068985078a019c01085d913a20b841aa89c3137600bc01683f708b60cec0738129034e10a447888ed119a2f2c18a8805184610240528e3c88b70f144e189bb0046235c46c8bff186e23c44d78b550626417c2148807100a308c14384f102ce0aac0c18b64841b08344fe800f00260044033802108b618f44e883f70bb20b841aa802f005a32244d789b511b2216419d833901ce04a40d38c490859116e41b800f00260044033802108b61edc3e389c488b7274410689fd07ee3d2400780130022019c01085d905c20d5422d80e70676237c4cb87e11302248c81e89789247171c3eb445b801e004c008806700421764017802d025204b42d685b1035e1ef422d80910926004c008800f1246004c008800f06f6271651d898088b7003c009801100ce00842ec8033006227144c0900908b52716047801313892fd6134873c938b2fd424b471385961082106c00f0026004403380210bb21f2c333882b103a2084165820d0e26044c07e904f0d511c4e2ec89c5005e00b409485b1035e2e4a106d0031ffd))) (q (q (ReplayFast.packedGroup 6 0xdc425149bb804a27b40098011001e3fe2481c593040e23760738350919719543bf48618eee201242ec2cf0f4d2156167842689471bec4c0431d801e004400984a30639159e3ba87368947128c4f488390acd1e7e2f687ea8acf128c5dc89e88947008c3e487e3001e004400984a310662612251cff10946159a37bc3fb16c91ad632788068acf004c0078011063914a62a5863f0b210c764c08025201d02462a1859280cb1ae435d884480c71844290873480671e3433a8824806306040c18806805f03fc2ec8c34804b00cc0189037004900b61638222804b00bc4fe800f0022004c4c2802d13ea00944b9831d00ca018c01980310dca0f9c39f87530dc22d544f886ad134a26743bb896d17963424390880517c22522017c023005a27d43e48065006600c441687e30dc20dc40178415082e0b740488fff1bce2e4215acbff11dd00b60098011001e00b4821402f8f6e008c18e8011103e20847ff878b0342088c1a8402d80460dbc008800f002614a44b98363056a16d4019802f005a00c481486e1048e1ef43cf900c8a53008c18e802f00620da419642b58026003c008831d005e00c415a83af065e25cc1e289850eca40a215ac033006236a415a42a785660a9a23fc1bf036e0c4a153c2a7084d10e635f8f62856b004c008800f20521d944cf898484270bb42a48916841b02945af40678e7e267a012c31d005e00c403340238046273418e802f006200944fa806786f20cb2012c31d005e00c401189cd065a1c0c1ba89c88047274401289fd07ee008c0338439136a216423f4067841a278403389e9004a27f44e8804991b226bc6484023841a278403389e9004a27f432289d107ee0b841aa89c3137600bc01680230b6a012415a848d13ea17ac2f989dd13b2150c10988d711ba236461b88f911e226bc8108ee50ace18b4277880b01ce03b442181271696069c42a421393a20b840338049004a27f410983f706aa018c017802d0676039c09381a70366064421c89b510b230a221cc06713a208344f0802513fa32444f442b593a200944fe806713d208344f0898b17963242109c2b5032a00b4017819f04250ad6033820d00c600bc016800f03660424109c129024e0126109804913b1084e2da820d13c2019c4f4802513fa19144e883f705c20d540098011001e17cc2f4898113ba1f5c2a1898b17962d7463e880b06721bdc2c7404993a200944fe83f7041a019c24f870513920dec10985f4804b08340338309005e00b40098011001e0ad44a48025009210e420981091749128e2f58fb0887310e41848067001e004c00882b512920094024802f005a14a409484a3024d14a621c808b004a1f14007801300220ad44a4820d14460664699882489471f1418e806500c61f7c43088210946067482844398872237447c830900ce003c0098011056a252401280490f8a08344f0802f005a042409481270b6a17ac2f987df13ba276441085430c7a2f0a21cc30900ce003c0098011056a25240128049005e00b421c8ba489470c740328011011606741d687f50e5609ba21cc0250f8a003c10689e10612019403181091446067c82e8d5f104101263e2831d00ca018c0d9819503223bac69f4025801e004c00880250872003c009801100ce27a44c089d1041a27842df83550fae262c5ae899710b2009423f8529094608344f08543001e004c00882b51292019c4f4898113a216fc1aa87d713162d744cb8859004a11fc1f485291e4e26544a88c7d131a30dc170831d138626ec031802f005a008c0738129034e06cc0c88d7d074e2d2c1d780491d7d11fe4e8806705c20d54031802f005a0cec073847f025114a64e882e106aa00bc01683f31b723ee421680e72059108e1e08c1c804b083403389d113c227a40098011001e26042df83550fae262c5ae82e120c227441aa82e1041a278403389e90026004400789810b7e1f5c4c68c37004a27744c58b5d1e4e265c42c842306760ce407584ef042a150c2df87d7131631f44e189bb00463b443218fdd0b1d13be1e0831304ff09fc2134423841a019c01289d106aa0b844f089e90026004400789810b7e1f5c4ee854313162d747938c7d138626ec01184a301d6108c2c78fdd13d2004c008800f130216fc3eb898d0a861aec48b44238b7e1f5c4cb8859131a30dc4e189bb0845128e4e8835505c208344f0806713d216fc3eb898d186e262c4cb885918fa270c4dd8ee508473d744e180230d1e3afc1e0804998d60c4a012c9d1041a278403389e90026004400789810b7e0d543eb898b16ba3c9c63e82e10bd2276410983f30d6a00942a780eb19fd00962b485bf0fae265c42c899512a2262c63e89931196263461b89c3137614a442e8f5d16960094241904d0946163c211870709de153443e8903009114a62b489c3137621e4211904d1b0e14a2211c1ab084620be06783148a5321e42b489c300260044011800f105e033c18a83c1108640ec294893d0c7e1a5a417c05507860b5421746b593a2003c009801104260fcc10689e100ce27a44c085bf06aa1f5c4c58b5d1e4e26544a88c7d0612270c4dd802f005a08ac1be86b51eba2d2c241904d2002165235ac30904560df400780130022084c1f4856913a208344f0806713d226042df83550fae263461b82e110f220bc35a83c31b8120be00780130022) (ReplayFast.packedGroup 6 0x2eec61f505d85ea1f3c07f836b0699416e4948a630eca415e8018a6e9bbf17146ef504f8bba12f280dcbdb14be1f143e487c714e6291c6488a56a0072d8c5298bdb20352d8e8278b63200629aa0e7c92914c6027c04d81ef039e090262dc92914c6027c04d8c5a8eff19243bf4d2581c234661ba832c96c734645b185e91a49316e0fd8c5aa0ab0ef43f850038bd60dec801504fa09e28fa828c3f71b51413e4948a630e061c145358d39149d41361bd87e691d316fc2944201839208021e7c8e9079d41162f48580a08709ac39b4c9397b6297c2da85c50b7e294c6498a56979315745e4503d843a0d22661c01b01c9328e1f58ca297ef0dd42f480e11bb9290e214842f05520b52494c92917ee290c6618a729253290c5398bf7105a290c53986cb0142027c3d5878312510cf6170833ca06f0a0c144842e9e770a0416a4c9f8c923cea521cbf714861f24365805f0dfe1bf451f8a4f06e2327c81b82030be62f427dec2f51f79345e2ae8d36877316dc1dc4c9d935e24bc7724a4394861bfc51f4a43948e028404f809b0102345c3ba86fb14d61eac3d388330e7e29bc64e8a42a07715942b1893a993b0fdc64e89a316a940de04f809b048e071c1225035848e09140e382029fff19046444d1797ee291c1fb8805148e0fdc04f809b010226bc64e8a4394860ddc123824503da08a264ec8d9013e026c6d4820706f609125edcbdb1a2e32745298fff1a32295a7ffcc9d14a617947ff5003a0061f9a816c3c520570b8418a4d378f9e34da69ac54b0c9e2f0a653c8070316164264ecc9d0bde293c69a8be8993b34d45358ca714de020403f8083193a3ff63128a5a9a6b34d45398ca714de15a4050809d0be21a8c31e8ffd06f240ac801c7c70f92400a815c09d0be2329c53785691a6a29cc05086a30c7a3ff4814c3790fcd3ff6040807f0106326c6c3837306f6291c51f8f43a08e32226c3c09d01360174098812f016a039269dc35d067d30462078c109a6b20c45edcf430be22f6c5354d2d839a0eb267dc5630f8514262858508982f31f45e58c1696f315945bc4ceb83ea0cba66cc0610c261f0c17b8d2c99af0edc3f84ca7906e329a660c4dd0c21329e6538cc114d5329e7a185ed149e32b469a4c9d81420274351865d1ff901860308cea8893112424b4be781a6049a36bc283084d018635f806114de1b5c53580a1013e02040418cfb19b116760a983aa80c316743de808100fe020c0308ceb0d7e1b0436184e11276184452d862514a603542c286d714d611c45b1459d8dae29ac5b18be7193a028404f80810106329c531859d19ad33ae5318ca78dae2fda5f3c6d714d61afc5f34c9d8dae29ac64e8ca7149e2f9c2cec0a101361b0436a84b7097a16746f74ca78dae2fa264ec0a1013e1e9c40987ac8daf1b5c52785f31a751b5e69d86d70bbe295a36bcc9d14c61afc65386d71a76028404f809b1b0e1eac3ef824719d5361e64e8a63090e1afc65386d70e7e32b453786ad010201fc04187750f2640a464d8b551346257437c8705040e361a814c7b717e5329e050809f0102020c3d387ad105a1e4264ecd3b193a1b2c69d80a10136018481586fd149e176c6538449096d361e6c38a3e9a771ef48148a530afe4114050809f0102020c4168d3b14c61afc36a8cd69a7701843de902914a615fc22186cb208a20b441985810142027c040805f0106035449d86c71a7540ae2218478a0534114419883914de406e3178a5ea027054c30b500f84520902806c44308ed330e6568cc314c5402e2218bb6a013152c71c86b4a007027404d807f20010bce42482f2a00304c409780b502113ffe2c48ffd8142026c04187011fd2293a7fcc52b0d2d3fc607085809fd312ec7ec84bc9fc71f241b887e29faf0bdc1d24e89968e3a22251c4a306993ed6135873a9ec70cb419481771ec53ec617b83291f4b0f441e9806e9f0b0be4361832d06521b7c370817709fa3d8e14f806e9e930c0c18289869e2b155478a4f198d861b8a78ac5d10afd3c062b28563130d38c62a88e309c8f18240c381611c8d3bae3fc87f507b22f8276acb5b07ba1fe2703c5850db60cba6fbc53d0bc21a826faca47002e005400c89869be31a3c3458c269bcf2014611803105562d2a6e6c21305d621126e2c05b12ee1d3a6e0c6cd1f910e462ab839117c536a617083550671362625e8fe309711c363868ac09b0f027c04d824091a30ebc217400f801e23426bec00f1fad357e0078f849aaf003c7da4c05801e301269fc00f1fd11076007841c9a67003c76a4c81801e37da635c00f1c0d021e00780869457003c5154c51801e37d2042c00f0109010600780408113003c0444043801e010a624c00f1be1011600780449867003c6284c29801e362260ec00f1b992f860078c32973b003c5ce406f801e01ba5b4c00f16d12d6e0078b5a96d7003c5b54bb789fa11da5d2c64f100527f623689f58bd215fa4f8c5e9025127b62de8bc293d313d426f49e19bbe23c24eec17102a9276641b87f493ab0a3c13649d18df625924e6c32b065e0ddc10049c98cae0fec40549c590561fd24e1c5930a0e16424ddc00f0086010416f82e105c6261c4a487cd1a81128e016834a863b20a440f40258f2a1a9a011c3c103ca0c6a009c4870023152c31f858e801f00944f680130022003c011831d1376)) (q (ReplayFast.packedGroup 6 0x7b4020509781c205d47f287c10b0133fe2e08cfe826b218c09a886e9d0f0dbc74350958d821b0c4c04f2980ba00647944d5180ba19d433b8d50a1270174849867b0cf20052849c05d0cf619e400b8e0f1301424640f89d506a1423e3de84fd0b09423602e81fb181a1b8427e8f62a117084455842258d860892844c7b91d253e9602e8fa4856b0ad466b508780ba2d6c39b50858bba16a2012c79300493d3e02e80191e9d420e02e8d7d0eca362a840c51b0aba18426e8c1a31ba141fe36a8862a0fb0fdc405507b8e761cd4162826ca0f31c0c53c506d80ba005c00a8019129140ee39a903b0e7120663db88190e6941ae1f5906986ba340282dc8791105415e02e878318a21ce440f903b8d8e0b0c1364ed580ba3b543fa501b803e1364137500f80ba135403781450c2537e60f78df8a0170c14181897297b706645ed50038d4a1e6c3514fdd8e0e2a4a7e3c14b07553ed613187369eb3124c2d44f078df62a7276fc417082a326a71fc66b1c371e2440e4103820602126f9c1af0d5137361bd8ddc9b0f143c7af4d39935a2d5a699c40105d20d02693c1e1152133e66848cdb9886335a66cc40119ab245c4d6880c995b0a6c1d24c9799262a9264ac657100e062c2cb4c938eee2a7a62dce1b19ad30ee54882e9151d2fa61aa8c9697cf0d541b08a7697b702ec0aa4bbd80ba00546ab44ad980e3d6457344a9895212b427f4b6387c61842539c21f069129be0d98173009604b2535c17707cd299e1b883ad039a088a531c5430b6e33143da848b0912237c6804a57882a295a52fc78d1039295e3c7881e8fd32a2c3f48ade94a71bf456f4a4f80ba005c00c80151309292e37f8a8a948f12e425d84f908f128fe37f8a7e93ab0b24030493b820e16b2030c05d00c100161848004925301740b7806e8dab1ec46e6445d807a3f72002c7ff0009108e1b08422886b14846f943218d8e3ed2017c7cf005d073e21a845c83870bf47e340478f8a011a050c27d0385027e3608e3e813b0b04783409b8daa402a041c1c913a9020625c8511097901fe02e8c3a80c3005c699405f95de2ca41dc8afc80bb020c040807f00be326c02e806106c6073a030c05d039e01845b18a5280c32f6c52f85c501360b7c3eb898b179601748018a6f17b6297c03080a1013e020403f808320b61eb43d388290eea29cc40186450c82295c04e8a5a8137324c5ed8a5f0b8a400c537892914c6018482d86dd0fae263461b809a839f28fc535409d8f9e365a02ed00314de020c040807f00be326c4948a6300c2291c1aa82e1064229ac02e85b50fae263461b906d18b6026e041808100fe017c64d892914c6075c36d8cb706250176190892914c62fa45278bbd0142026c25e8a4b148e020c040807f00be326c1aa8a6b17b6297c52985c50fae263461b846509760b8404f809d00ba3f640e78129018e039418b801b03ae403a0e7c06101f2168c2d3893b039e1f0a525c05f06fa361a51fcbe91d9a293a02fc92914c6017c0fa8c9280bf017c5f48a4f1252298c49d846520d9017e5258a6b00be299c51f835f148e0d4c04e809b01ee2f9a649c92914c6018462dd05b0dbd299e02f83531252298c04f809b19b5292e62d8a3f00be41e41ad8a468d1b0ba44bf459f880238522cdc1050945017e649805f135e30ac67c83219252298c5f48a4f1a72294c5ed8a5f195a18bc537405f80be295c5f48a4f00c2028404d8321097a12dc2cf859b0922349a190ccd9148e3354535805f14ae324c5f48a4f1252298c030847108ca294c64a87d713162d7434687cb14e6318c5339069181a0c8451f468d97b6297c030808100fe020c83d4321a00629bc02f8a5719b2291c3e587fb14e60f541fb82111c2a292a02fd05700be1eec3dc8cd9148e33545358bdb14be324c4948a6300c2020403f808316c6294c2a187d7131a2f4c471906d08a215e430d80c714b60c8436f832f20d20ebc1ea8d4b1496185c1f582e91dbd0c864948a6317b6297c36d87fb07aa292c3468caf14e5017e4948a6317d2293c030805f14a611c483e86e10f820c842c2405f9252298c030906b17b6297c66a8a6b19b2291c64987d713162d744c68bd30a86400c537892914c62fa45278061010201fc02f808308a211942bc8c950c36031c52d87c3207607d436f832f20d20f54525827107d607541038e1499ab2fa45278379203636b2649cbe9149e24a45318bdb14be324c5358d3914a616dc52b837919a9336666c85b519262fe45354cd996c6336283ec92914c62fa4527847100c21f0c50d8559127607d43704cd994a62f6c52f82f500c2020403f808319b2295c3e7907b9b2e3d3630d8a5a99b341e45358a5317b6297c5f48a4f0142027404d87d70a8626344c58bd318fa33643e68a730c8a0ee42c780e706d611ec7a64cd9a0f20bd41b58a5314d61f5c4c68bd3131631f42a18be9149e24a453180a1013a026c83d81f519b2163c7d0847b01ce3d3625b8f4d024d41ee4948a6300c21b847a6832ca0f32fa452787c906da36b283bc3c519c12fa65f4905699c30d54670507587ee08446d44be99252298c6568be8a0e70c0c3e1507186260c6c17380cea0df26841d2506d9252298c030906ba0b61b7266ccbdb14be020403f80830c7a18fc52d903b19b141a64948a630eb6415a833c7cd05fa103c1a450658b2a) (ReplayFast.packedGroup 6 0x64e55e85c9158904c609889e5032604b28c9c6150d4606448c951e987e22b1a8f3ce9b0c2147961f88acca3c71ddc68451e187e22b228efc01502a9477617e87c90f85471616182bd0541110e221843f0ac61cec8b18b47073e18640d191c4a3b7098c39d51d995f2191458751d7860a0c0c6244ee99dd22bda5c9c6711a222e4c6834de18cea1e346f04d118ce234428ddc2f7237547566528ac0a3a71f3469451d195de150c57e51cf8f760be417d8c48a39b2bac4308af0a3970da48ca51c9859620728e3c36b232947162908018a387067c0cd8085060203128e0c2ff060202228dfcb130b7e2bf28dec2e9213946ee7d2832ea07715946f580149c270b2c709903a999b333443051b996f246de8cb8610a36b005428c90138aca404a8d9c70115c146c61719116a35f177c2d451ad8b8216ec56851a7a34e2bc28d5c4f5087e11d28d4cacb15420b8c1c451a795c216e457f51a5957a1c1453c4f6b85c63daa8d1caed15962c7c57d8aa105c6150c8d0c6b71c7221828cfc6b7213946760f08ace97832f044e9519b811e10628ccc7771019465e6a5843f0111465617a832ca327155c30a915d0b0112563e785ad1a162ef40828495008946463bb8b20a31f0dd4195518d8b862bd28c5c041094546261b18355156d461e1ae8aaaa30b19d430891838ac61594044515d816e45728c0c8e70f6945fe2b18565010d45f658e917b8dfa2b828bccadb0b8e2baa8bbc06b00da0f928bac3c5153939b67368b1ca2e70f144cf51718e022b7a8b7c1a303362f8a8b6c303058e45ae13281d4a2d310442098016a2cf2ba48b2c6ff14f9458e16582c30e6d45860d1819b0c29457e20b8415002d45760b78154a2b701a4138515983c22b328abcb3715ba2bec2de8b10a2ab0b8c63051538f8607543e6822681cb04b4097817301c9454635b8aeaa117422c5414d118aba34428a7cac10a862afa8a6d13b15d1452e33a8614a29320c435050c586ee43128a3c377065145165258b1aa2872ca457e8645162544f689e8af69c3b1abc70e51419e162c5289fcafb0c8a2c42597cb2f16313a7e58a8e9f164d44f63228b0ca27718bc586513987b201ba89bd0a71d252d3e5a78338a26b01bc26a8c50a2670bdc39b8757183a3f1e7d28fc6a263067c0cc83aca25f0b1c2104cc1833202ec08443ff8ac633021fec3fd07fe2d2a896c7bd0b5e16b428e8448a207005c881512b8aae0e446a58616a1c3438419751298b0a15fc06385b517ba0c52744c7b718a2307474448478a7a211a893c54b0c7e16fc2c7512585e222ea891c7bf065944860f78b9aa23f429c88ec5d31fe1116607084589cc704dc73151198cf6446288dc8292185446633c80608523067417e83ad1ba20a441375117877a41547c9cf930711445617f8084a227031c641511181fe17642d58dc71a0e105c5c9510f875a0b041a8431d8f160c727acc5cf1eb1443610f8350a217105420b8018a213087c1a351078b0a043c2bf50e980321254874510586de00dc0945103802a00644be51018a42068c1658016a1ff04142b085b2a1fb1eac3d1829905b943ee4508862a1f330cc3d350f789ba41ea010c019002a005c01050f58f1a2092879c2f506d229ca878c06f08e615fa877c5e50b0143b60fa832ca1d700dc2fa812ca1d3383c2af85b2a1cf124c2d550e5881e2092807c663201d438e3c382d90f4d438617d82f912f9437e2a18cc4a1bb1ce439a81d304d941063be90408b630f5462a832b01ba2f822d5c5ab0b61436e6a98f1502ee13f403750d981be01ba86ad0d50c25435e2ab8be321ab18440a584d500dd08361fb86f30d720832634c3c511e2268c4d7905f08522d541418de702ce31a2869c8d9118a1ae468050d18f7a1cf44d5809c9b970f5c6e550cf9056371a866c36905ea0172864c5e71a7908361e2835505c220144d789ad136a233446c8bff10b20ce419d8b5509de0c5423f816909e20832863c7bd0ab2156c238802103de1b827c6c5550aae3e3457e90c7219215548538afb0f722eb2865cebd070d4326579861f15e9431e2aa90a70bd62bea862c1ed0651430e3fc87f50ed635f27c6c555214e2bec41985eb0aaa429c7c68afa8e1b2ab43868a7ea18307d436f50bf84ce005a85ec7b9063942ee0d38bf69bf742ec1ed83dd1bf542ee85d8c050ff542ee3e080e3065d42e63de86e308e642de3fd90b587b20f5c03750b38ff21fd41ec8c04a16313045b24dfb8f7a01bc6028dfaa15f1c1c56950ad90523baa855c36f20cd42a641b8eea92cf1ac4646874112cd429e2aa855b0ab200843de87010e061bec5698a7f15ee30be0f78c2ea14b0d9c53f46d785121b5a13fc28504fd08261ad82eb04124042851c8e31b0942865e68d08a13f03548224f638df61c0c5424eb59d6a2c4202ec05d1ec53ec602e8fb09dd701747754f8580ba3e12007c05d001d35f602e8d7c9abf01746af4d5780ba355a602c05d180934fe02e8d3e883b017420e4c8180ba3202635c05d18d5314602e8c50802f017400b401580ba005200cc05d0031383e02e8e0e986701746194c2980ba30a260ec05d1839352602e8d4897c301745f04b9d80ba2e725c9c05d172501be02e806e96d301745b44b5b80ba2d6a5b5c05d16d542762a190272049426e2a38549169d332e1b78ccaa1331f042ac855b065a))))) (q (q (q (ReplayFast.packedGroup 6 0x34c42ce53558f9a207c70d915ea4bf19c46835057a4be415c0375353882645a400c9351802a26229a7c0f90081415e3db84d520ad411606f9044a69b05fc0d6534ba3f240e2654cca910c14d265b587f8a68f0d741fa8d00a68b0b040e682289ccb3944732534382a60222822c55720894d0606f8f2aa67f0fc41d882e30acd4cf62f7837501ba06c46ee533b9356435a99cc35918cd473e0b981750655366e3dd8d9b239d4cde6a487f4a66b02ac06753338bd23fc2892ceb3224a20fa983c757260d49ae181926aa663001c17781b924514cbe1c683ef027d4cb660e930ea6570c0c1d5532985860e9a993c2e3117532ee3088cbb0c294c9612d83a4a6471fe471a87f517c235240b8912b20714c862a18aaa9f8b00647e2531f91620ab298ec2ad18c94c6e8098988a63304cc7b5531787620d8c213531595820b8c54b5313958a0b8c54d531195a6191456b503d85fe40f297dcdd515210f463ac83d0a5671924325863525f6217c9598804a61f1b1c95d930f002d43de00f86c521ed4c3e3c391fea61b07ac13082a0a6171e1c00b53098d8a13744d5530789aa0c82982c9890c5e260a7e3c2f71f8e01ba1e8c3d105b6098c0fb82a0976b054c1828b79176a0eb43398269002931ae363830318d54c0e63486f787f21bda980c40d08164b02963c6c509ba4b1a97bc2f71f4a4bda97fc53908da13fa89cc095012e10b27a7c0151e9d372e97b8dcb22714bf66be87faa5f718d473052f9813229442e28a5ca5ef0e9c1d2814b25e14bd63a683c70fe14bce324864b169618d442152f184c601ba80fc99710b20f2480f4201851e080237bc6390ded4bbe3228a82a5db20dc3fe52eb8a7a175435052e985c2245a973c2ad0e4d4b0e43692c3172d4b9655e85c7157d4336866917724594b8e3bb8ac8a5c3149c14d875b0d7e07d46be84d520f502d65ea86c101694b7e6848abea5bb0234331844aa5b725b44d852d98ad625fa687cf011a1e261a2b3c8e5135e0e1c40282490acd4b5e1de82e3070d4a269448b26a5a34b4456f4f298826104400a8f28a5ab138480952d382960f9a968cad10c5e2b5a967c2e115261c1453a4f298822104c79452b5a56a4612794cf290e063d3a70dc6751c354b3656f848715f94766206840b002d30565e58c1510c24762965c303075a0b340a880168b3b0c142ce52c99f4a0e9a963c491089d4b162b186130c22052c268806ea58712fc3084b5396a60222960c0151e514afe3e083ac9e930bf47a450158f0e405295eccad03fd3fb600c8bbd1fd94aee26d87850e694ae63a48b5ea56f03842c252b38f0221aa87fc7cf21fe4aca95ac4d701114a4626b8018a5074a442e29282a5671edc95685b2a56333941d582c304dd4abe14d83e6a55b1b043618040a557158c00c81510c314aa63c58822a54f0f1455052a58f8e16ca946d28d04454a8e1f88efca44b00dc91252a194fa0844555528ba3760bdc147928aa53f1e0c5a3529d95b61724587529b957a29ec6b88aa8a51b0b0494652998f9e34a294bc66f0ce600627dec7c91f794a5617b87c2a5272ac43178aaaa4c34984587527f8cea49ec00c51f590061ddc93f49dd93ba47d2948cad10b922b9a8d3cbcb18fa491c5708aff1dfe469c5e1528f87d62b1a923d24710054a3615d82a0a5173e941d2528987ee2ada943cc8915654a1610f82cca507171c56b4b3986ba2ce2940c2db00dd49fe6448ab4a4fb158c7508063242a006293dc7c5105a358a93cc3a10e7549de39d83a10f85368e1818da2a4eb05dc06252678606499a939c777150d49c6308861309ea052c037526f87ee2ad2936c151075949ae12f81d49eb73d6c546526998c62aa2933c26b0759499623991baa4c70cbc0918328a4c318bc575516ba2d6005a8a4c6612291497e3c19134a4bb2b1c92dc6ff14f128ce0478a32a4b3333c1a052578aae47e48958d4b231b02348ae4e7f9cfe2b4c8c68ae2a4ab487c57e525386e60d2a928ca7d155635c61088d70a49f0edc1e28a90a49b03ec5de51e3a3c62b12925c3f1157949262f28ff0a48f201c3bb91e0a48b01845de8346a487147424b524186a60d1a91fc0bb00813bf677e8ace97cb15745f2523d8f723a8291dcacd158a18bc55f513fa27e2c9a77fceff15e1475668491d5158948e61fb8df0a46f037c2c0523581be43ba031c4db00c548ce5628645158148c61b18aa4a45f41b46ea9102a45b0bd41b48328a457184c30b86751a9548a61c68387030e04fa12cc38d07120abc12c520f802a0524907806ea44f1c04554522586fa049a386cac1155a0fac386522397862aa2910cae315ce27b456840998132297290fcaf50c5e2b8a90ec8d911c9486e87d81e6a4330fac555521785d22ada05ac0b50081030640780c0a42b1cd4162873aa4272acc54e83590629274600a801713a148460d989f0a41f1e3c12e8736829f053c042511586024452906c6fb1635355e6ab821f06de0d22905c825240e1842904c1f70651481e28d8d4aa40b0fdc55352039d6e0e1a900c3bd071947fe36390bf0e6d47de0a2814f23ee01ba8fec35123f703dc02051f98c2247b430b51f79d7602128fad15d065d355657e8bc315bd30ee6aa8c3aa3e70dac1a451f195f22c3c8f08c3ea3df100455551ed833a45726abc0151aae01841a851eb8f9e16ba4f2c7cf2219) (q (ReplayFast.packedGroup 6 0x7cc16e87ad0ece112a930c1f5173549468d5921da42a020c39d4799905a356a04ed23b0fd2456c04e87990be60de43f387b70f721eec3e4908d0c2604cc3178b1515622a0c1db8d85243a35c23cccabf15ce2b8c57883f1187e26bc46c85f306f21f9c3db87bb0f924234928409da476456c3f481e10be60dec0258daf0fce1edc3dc87c925663e543a983ff1e6a1b7c24e81f909761e643d08737013a364a7cacc3b076e4efc3f892550c5e4a4c9308543162a0fac35b88c51f294efe4d1899d17964ee477f8f3916454ace57393d715c54a961bc8dac83971f0c0e586dea3030dec6d6515b8be634f27ccc82d1c961f145c8878b191e32d41138d650f7a1f042b28563010a07d45ce915b03a935960cd8612977317b48c049b791b20ba46c288c5070e3d5405082171a651fa63f48839136e1f1c2eb87e0936f2ee44db833313f226dc3e487e910721f845dc89b706e21fa42f6885a936f1fa45dc89b70be20dec8c08d64936f1fa45dc8f99136e0dec8c093bf15a526de35789b70a860de41bd8c3b122e235c8c086fd2535460641c853d0d413e662f887e897731fa441c8bb8972f3dbc7cc8388936f2ba41bd91648fd326dc4168e4b0f8a386c5c8878b1a7a31846478e1d172e2b345778b1b26ba2bf455c854305d21ed446f86fd1ae21fa25cbc9b7105a1f143f18379172d3fb617489591ae12e5e4db882d1c961f1470d8b910f1634f463087e30eea323c70e8b9726b531863e2855d0bb63fb40cd819f254a18625d7c41700412e5e1b989a3187610645cb88c5033612fc2a08618972f268c4d288c512da292c2a18af7172e2be2525cae9172e2baa4dbc9b714962b149e983772799292e4db8baf1636292c1bd915894970ddc5254baf975e15744db83790c5e31845784baf936e0d4c5d78b1313ce289452e8b0d15ce2b1458a8af50d5e0fc42a1837915364c4c785c8c518d12ebe5d78acd15de2c6c5948afd22861abc2a18dd5135e26b44628e5105d22a8c1b68ab8975f0de43178f0a936f2ebc4db918096db2db463449b78f8e162458687e70dfa26da8c0cbaf158a2c545898b0d0d5e0edc5738af50a86460495987e6a3031ee43e48613156204cc17491811b094ace5d78b0d0be6445e37e8ad6975f31e45d74c61957e276c5288a1915d22a5417183f10c2604cc630911711c61d2c3a689ad256637525d7cbaf27b22b345778b1b16522bf48a18aa30d5e4f7e2a193dd9baa39444d64f0b9e162afc5748ae3152a0b8c1db83f10d5e30fc4d789ad118a238c2a08ef6a7b72afc5748ae3076e191431a863318b61d347bb4baf98f22eba529ca5316352ebe2fb93d9159a27dc51a8a6d15de2c6c5948afd2286479435785b70a8637544d789ad125e2314471862d00be163c17482ef05e218c4073848909162ae46048baf10922114163888f10c6107c7aa83b302f60e2c125886ea7b317dc91d9255229a18bc31a863315e219141db8c5b0e9a3ddc3f387b90f924f5e309813327a93dde4ed8a5110be222457892550c8a37544d688e3135e24bc1f885b50be649549689221090e1ecc7bb8594a7ab18bc9498af124320ba464883b71a994f4e1bd81e0a7a34f1456353bba7762b5a9e7d1431aa94f3658693cb8dfe2a0a669c35b19a54f2641990c2a78f07745d550a38266428a9e2c6fd157946be3e3855d0c223dc48d752a59ee24a92340c6c30d014f0e2ab85e30afd4f060208baea6db00549b6413181c20de42f58130a77f1c2c53f53bd838e010a642c48719094eee3828a829f173e2c53f53b78aba4eda9dcd1f10eee47528f7d1ef157d4ede2d48f710c21387e70f8afea76b2b6c3bb8ae0a767381458e53b195d61ddc5784cbb811a01ac2668cbaa75f2b7c9d6c70515154eae568870514f94ea62ab841ca6ff4dfc4114f9385d20edc66b83eb1f253b6676c8afaa6cb2a1c35b8a7d14fe4d9453a53a78a3613829d2cd2b238201ac27051cb83f6472a9d1c35d1569466e046919aa7431f3420a8824a73f05c4037539d993631048364f1b9e363d525d5c42708520a940be8baaa7371abc54e539987d637d29cbc701157937a63c68de8a01f403c308539583621a8a907c28f16c147fe8ff920f010d4e4e26d89aaa6bb1f3441082cb26b941ae174906aa7232b345778afd1572150c17488baa71f1f2c7ac538d8f9a4dcc40f538b8eca32ba9c4cb7901093cd635f92ba90331e0c3a98f3510321e8a9c3c6130d4e477e0c8816d23bd4e16266806ea7072afc9508e1515554e063c1875326f94dfe5f19039033645729bec6bf22c61cdc04186e2a677136c99d537b8eaa32ba9bccc1d25754dde1db83e926e62adc17488c511ca268c1c48c8d02662c7c3c190310c254dd66b88ab6a6e71f3420b84151c364b026ccc7cb1b314dc61db8bff11c6335c1c3873f1d7928061b28a00a0ff122483f536f95de16ec57e536d802e00644b2536b803a13829b4d261164143963e690e4a6cf2e1c3e69360a6cb150c993536395822af48a78bc2a6c3023404787890832208a9afc415103d4d7620b8a4ea6b748ec8a692610e82335a9acca851ae22aca9abc41118d6021a52bc7cd14ad49f64c68bff19ae26345ff8b551521415e2ab861322ba161240cc8190cea14fa79ac06b00da415a40cc783103a208c3db881925763cd2698c6c509ba49f22cec7bd02a6) (ReplayFast.packedGroup 6 0x17dc3ff942115ba121c7428593031a039c382894500f6142c37c8207114e0a1c7b78ce11a860fa49208ab6914f210c426805b1126229c4478977035a3d543a784b52402095410c49458cb625144a58843109e0fb47b754218a7a17bc8a45377946229a44f987410e9a2c7c4219377164e34246ea87810cae31fc5a553778f0620c49bb8822a81b02745888aed0c5e02741848b250bee02745658e45165a2c44576937b281926de20089b6879b1df41e6541b8b7e506a908c04b2421166e00d859aa74b1a24002429183460a4288ad1152749507e41b90c2969f0cec07680eb169d3b3e2858ecea83b00644e8420d807608326f3c0971bcd32162de8c84a1231f348484c7f891631fa2cdc3010b353fee0148ffaa5630bdc95844958aaa1252148c08b052116c617b85b09f9b0bdc7e653a585fa4e929b3c82926cd2d4e8c18b52a51701b4945516b860645aa863c555218d4416882812aa23b155488e4be985c22fa222dc36308b5366e3e08d9aa6af17949a04e858b723a12963c78f26ad4a8e2b192c6a1ff1ef487f520185c648028dad1b516f1431617c90c4a1d31f2c87450db853e436a84fc55b213d44b63db912c9eb315547ac511f8b12447a888c667222137e63618df89d0f1f3c74340138b7a004a640c6c7190143b61bf92a2a0670be4876501b811e406a273c4e72065402e17b900a93d310fc4f4541b87de06a46135419812a025c217506387f2418aa0bc6fb1639391659689f314622bb45888afb15422c9c89f854305c60ec41f88dd5135e26b449788c511c60ee435c86bb235218c47aa8f251c8950563228da49dbf20a49b387cd1dbe28eaa09c86123e1504641486fb19922bdaa06c09d154220a4a0791892819503e41487cd26e628eaa06cb1f0d6e2a841718afb0a86245c4969327119223b45348a3113e650346648b18a81b18b417183b1062a03247398d430a8626e40f281dd1d7e217c45f883f14861224347858ea8171bec6648ae89e6b1d4c79a5409814e0962a03c62f154549363e6882506961e2c3c4924ca80b18bc59254038d7e1d6c928c6dd24a21b7aa00c3b119c14b8635f875b25c21b7a75bc3f11a123adc7b553ff8f8215942b193fd277a07bc020834ca7fb1ef42b18b9a817702ec0fd84a28fe71fcc6eb8d7ca7f7043c25153a78a2e12ea04ec09d274e4fe64198e34a7ef20cc66453a7a74e02729facdaf279a38742f987eb06a630ec9fa89d314922afc5088ac1159e2a9c32283f714c54e9e41987f5083a1fe45f0876b0f72158c0b887e30c2a112c1bd93a7011e143c87e53f59b5e07829f9c7ad1bca14fa9f8c315264e23223efc889027d027604e87c70fbe4fbe2eb8baca7d71c1456f4c6198c21f823efc7df06f24faa3efd3eb013a1f1c9f793f10fbe4eda9f8cc8b013931863e38d071c96386c3c58c60a7df02743e385db0fc220b49f5837b03c248ea9f6cab91ae22a2a9f5cc7901394fa64ea8244a7cf13dc36e522d83f648b264cc54f19313e160fa8f849b9b17cc6e653d7a7ae3de23f4c5f12565027604e87e927cb20e49b153e383f60ddc9eccf8527a7091c12182d904514ee63828a769ddb0fc41db88f1134626bc2138cd7100a0b3c39f8eeca6c717c46434ff58f9217c467747e9813a1fa441c8e431fe93de635f87530dba1b7c8d58f789feb2ee47fa52b386f61faa7facd010f6e1ee473f8db5198220e42f887eb06f600dc09481b11f3330cc36e91ab0c2139fe3dc86129cbf1da436e4d0190723fd204ec7e9013a2b345778b1315fa16dc2a18e5f1cfe2ca48a191e51baa32144d78adf11b224bc2c7848909163e646808ab89f3302745898e7f15fa2ca457785b70a8647946428ecd15bd34065368a3513ee0ba46b88d0115160d4c0fd8daf009636b41238f038f3a31d273fc7e9013a397c5c8882d0f161e249ae8f99149d397e04e8aef15fa150c5898a3513ee2b342fb8aa305c6397c594914323ca37544d789ad125e2314471863100be1ae435d8f6b015a3c0a72fc09d0fd21f145668aa30762323c5c88d3d105a2c843c5878926ba392c3f186b7149e4e441a9819b1192350c30981d70f7a158c2f98b9a813b397c9e9809d1cfe1fa483d92b3158a2b04567864527722eec9b152b38fd2027472f907b27a639fc2fb92b306661f241b687e71eee18bc4f38a5d15ea2c5456b8b0f0a864ee4243877727c626bc67c82f1125e1d1c3a486391d0a164c4268657110e03ba7bbce7f15ce2b8c5788ad1076e0fc432293b9190a469c4d687b3133a238c31a86331ede3dda959d07b256618bc57a8ab10a860ba49f1507b8d7e1d4c36e86df235607f40fa907a9cbf02749e9923b0fd24f6419987c91cfe17dc1db81e106f61f9c9f0862f13ce289457a931315362c5456b854327c61d4c35f86df267e075c72f53e3962a4ee4587897f13594f861db8ae715c62bc454a83f10c8a18d43198f77187e316c13e89ad11c64b5a9ecce7f27b22b14560914f159e2af455383f719094f660f092b31f2a4f5e35f87530dba1b7c8d581f903de41ea959ce7f15ce2b8c5788ad1243232142a092b2a7a74f5c9e94e5f890e150c466892f118a0c6474285930d721aec064818d1cbd4f5e4168e4297e71f144168bf2a7a702743f487c5191e2e44416878b0f12392c3f1841906f6066c30987bd0aca158c4e080851736))) (q (q (ReplayFast.packedGroup 6 0x276c5738a510bee1b2c97a93db06f21fc431a84f110ce217c45c8c5f11120edc46c8af107e228644ed8ae715564f5417489b71eaa0e1c64c81bd1a65159e3e2882d196a456c9d54453847a159c229866115962bb457d85430c7a391435786b90d762c647d68b2707e20ec41718a3114d227cc5928c5b1baa13c431c89af135a23345ff88e31ede252a722d3dd164d114e11e84530d6e2c7c5658aed061217dc722937b16e75014588481996ba31f47938da90b1e085422e480986de4422229c23d15da2c4457d8acb0ace17dc1848e450c5e2c946a882e3146229a44f9863d0f1620a49c68ab723120fac531423d8ace18f440c86630cbe1984229823d20da1abc35b8ac715922afc18484cb8996202211ec23d106a4fdc71a8e1c847b17dc31e86890cc22dcc18486af0d6e08f4404c809285e4f5c8f08af926aa2b6aa17d1e915ee2b649aac8071ddb2eec7424809963a4f5c591423d8c7a198432f86630bda1adc35786ad061220e43f588091dda08f439f875318b62c8211ec5ed10721fac29e942b0f5a1b7c00b8295047a07fa776c3530d5e1ec458d8a6113d63bb44fc88d9041b08348084809a2062c7459184cb8ea650aa229c5671032198432f86630c7a2024560914f20da2b3c55f83090bee114c41a87f50ff20a7c1ef817509962af49fb90df8dfa2b1a265c8352861114e1518a4913a628445669355157a121c2dc8e8521be31fc496892f05ca0b9c4d78637100e36941fd884f1696245442084cb08a610ea9aac5ed159a0c2441c942b0e7e1fac5aa89a3133a23145e58c3b248e0dc43a9925c9013159c40c86610c7a20249aa542da85a1f82404c8350ff20c243fa829f07be05d40ad83af05c64fdc3aa942f28622024a19cad30dfa2bda404c543118e245c47c89ad1d0a2b849da8808a84b150c463891711f226b47429424a86317b47ea542f85c62b8c4ed8a1915e22ba49d886ff07e229f44068fe3135e2aac46688c50a9a153c6a753558ace2064331865f0cc218f417186890bee2dcc9aa8a5515fe277c50e8afd07e20ec431b86391baa26bc4d688cd118a2ffc47185490a8e15cc7b783870632218c0dc8844a85b011c3f553558a860b8c9aa88c71176245c47c899d135a3a1466b922f0e7e5094a15c839121b14f448654259baa2b825cbc2d90f492dce1718a5113b62bc457783b107e2316c6ea84f1135a2ffc4718b969033159c5b986af10322b1c9fb923a9033206435b86af0f5e50949fb93f91c395096184942503c2304ca1393d728532c843178b0ea84f453458d5425957e2b8c5738af103c20fc46098c8515a1206633b8675105a1f1435b86af10321e2ca0682bd1caa35ce3d58d730f49206641687c5002a006400b897b103225928d3c7c5234e5032a11cfe303c1389e00a80191c4d5036416878b103d304e2f9804b1c1a1a140d0819718254fd62b98314a7c3005400c801712f14f7e5598e838dfe29da713c0171311353e1aa8ce1062a07747134b738ace2dcc1848d4f159a20cc9fb8ac727be3a0c9e253df959a1f147ca925c9d074fdc74193f927e94d4635f91a78ea6458a6a7c5671a9e2dcc31e830926a228cc0f0935510664fdc7ca8e431b5e1ee487693f9234e23b43fa87f907622f840b886170a321e446b987ab059e109c1aa93bf95524df637e8ab2a6ab2bf49ef8b28a6a3159c5b987c5105a4d449fb8d3d0fc617cc1bd93aea6a3159c5b987c522b6294c7ca8d66a2cb0a5c3d44d4f96e62bbc9fb916510660c2457481e11b5e353a8b2d3f715d2456c6a74f959066356a5b9c7ed247618f41718b731f2a487c2a188c50c5e26bc6ea8b149f2b0b8c31e85f715e229445718ae713b6375462d83f109e218d44d789ad118a2ffc47185410a9e45547b7813310be185c4448519027e05ec3424b7396e619d433b8f95105a1f143c1881f22ca150c90f516585c622ec317899d1f8a2d5415e873f0f493e5641687c50f06207c7ca8419057a459440cce551031459657487a50f5635cc6d791649f2b1e0c52b935522164d425b9c7ed0c7a0c249be925503c20dec9df8b7318be3e529dfc7ed05c64efc9ad830926d22d5439f863d0bee2bc49d893e11cce3adc3f3854102661edc30b8ec70db94df631e87c5105a34f49be921f16e716d417185430c5e33142438b72a6fb1f8c72a837b27551bd619e86f50b254dde14d86e4a48325b444d4567a81a159c04e92411f5a2c629b9c9ad1a114906a068567013a20dc37e8add234714f47a3c5ef0d41159e04e85670d6e2c7c3578b190d761ae43568b2515960ec4a0682e315da28c453489f30ea625147a38b27267e233431b863912953d1e3a9809d159650344a28b27267e233479a82e3061209d421190f7151212749eb8de38bde14f46f1494b90be218c41f88a101920c5418c836103d125163a988310f06208c3d1873526fa14f48d54567813a2b2c59283b105c62bec576854314d227cc2fb88bb0f6a267446488e70fe218e42b384f10aee0c5418c8361050e2134431888f11424cc47a348a78f9a4dcc4104567813a159c59243ef87de3daa2b3c09d15960ec45768afb0a860b8c45d899d0fe213c439f8639118a26bca06830926ee2c644538b2707e2468c35f8566914f0ec42a182e3117626743f884f10c72232448b892d1136257c3da88e711da1a245188a6913e6) (ReplayFast.packedGroup 6 0x23124b1ca630fa6258c0874dcd904e42ca5b7c5b52099258e54a8ae727ee2bbc5b78af10c8a258c4d189af16aa3244652873f15564ec469887c90d7e49fc7b9930492c72dbc9fb8aef078a23344b1877527621afc3a98f35202a1b7c39a87371c4e075c74b8ce10aca4774555496395ce2dbc57893f715de32944b18a7d208e2aac3828ecd15a1258e9fb8aef16de2bc465289ad17fe18cc31a8b55119a29444ed86cb0fa608ac84588431b9a258c2de870ea1171cfc1e282870e9233845758aab0d7e34c43e48f730dbe07bc4c44dcd845625744978645143229444ed87d31086219c42f896312ea1c3c3a7848713da30b42ca8c99040e039c10a8cb915552dbe3e2927b105a386c5b78e270cee392a699c1a90d2d32e63e482fd19712d3e17083f706aa2d3a68fc4131a65321e643830502a6347a699c15124ce022c33b938909ba4aaa643c78f04d24b1c36284dd0e792dbe208935294c71f4c0878a6314cf20cc7754a639a66299c6438b6f16362bbc5898afd228618c42a186af0b6e29b451a89f716521404047808d0fa6043c2fb8a630f920bf431691b51a9e464459088031cce26bc4d682e505ce24bc436913a96df4954643914114ce2dbc8a68543011e02343e9810f0c5e279c5128a5d0d5e3c2c55887c905fa46d46a790d3161e1ddc5ca86fd097e2b5c37f8a830c7a18546da814b036637326a7c4db0f0a33ec5cc808896df321c8a08a670fa6043c57486af2116353c26d87850f920bf45cc8cfb20260222533cd330fa6043c6438b6f14661a140ce81a10346299c31e910916522c6c3578a6294cf1f2417e834b14ce0d42884d14124aa44248a685430d5e434c933862f13ce289452e8f0b243e2ac2884cae90d5e44249338d4f243f1f2417e834b06a20dc41114d4f878a2b9c50c8a5113b62aac1708c911e1618d44d7854d0a9e23346a74b6f96de34ce6998a9496df321c5b78b1b15de2c4c57e91430c621abc59487d3021e298c3e482fd16f2487c4d79415164249fc67d8984a43f2de4577862d05fa1f243578afd0b6e150c5368a3513ee24bc7e188c500be163c17380e7091220fc42f8275258a26148ec925296df49545b78c87228245343e9810f0a861abc31789e7144a29741e28f0b15621f2417e921f161e33ec5bc930504d647641d68c6b02a24c2a93fc80710060fa43ba8c6aa43f0bf43bb8c8d12ce26741248bcb0dfe201454183e9075a05446ab4f0b85c20fdc1aa8f0a96df321c8a087d3021e2b8c5738ae90d5e422c5b787c905fa33ec90f89ad17fe2d5439f8b79260a4c3c135840d24d9487e61f8ca507d21dd45bc8c6b131133ee3628cfa96df2b8c573864515560b8464883f7135e2dbc5bc83ff118a1cfc98285411e3a4c3a8d3cabb1d9a2b82643c7d3021e1f1493d882d1c36321c33b927f149e005400b9304990f20b493d8e4b0826321c5274b6f96de2d5289dc58f09122114489886309921d1438f5109a29a422c869c3c50c5e2c3c83d8da4a1172b9c9d88aeb078a329483dcc431919298e57e8b1315de2ae44fb8a3514da450c1fb835505c2298a7bbca4f1c4e18bc7e24f1d82a2184a74bc4dd04d60212643c82d24f6392c8b48413002a0064982424b84964f9454849b78d7e3032265c8390bda321a125d3e5013a198432f86630c7a2a5464d824b0d5e1adc9cd84cb153d092e04e8661154a2a5c31e8a950a864bec14589af151e24bc7428ecd1525043e0878b1108a62a845658aed136e092c35786b70c5e2c6458f92e11649092e57d8b27227e2bb42a18b2d07e237544d689af125e163c58883b90c6226d442c85f7049539160fd87f30ff5092e24488e315da150c5188a6913e618b448b82f105de20fc422885f111a0ecc7aa838b04ee092c21581a908b938b60fd93d898132c44a028aec936f043c2298aa1136e446c59249b7821e2bb43178b1090ff3a5c54447af8d7e21fa2b3c73701061b7a087c4530ace043c22986af0d5a027431e8e2d146635e472293c9136e3c0c92a87af06da0bd47de8f85211a088a3d7c6af1e061adc3d887af0d5a3c746068f7718122c527bbd0ed0b6e18bc4fb8a6d146a2ca455c8a8b1baa31fc1ad90d3135d3c7639f87531642316c5914f03a2762c6a722ca951a664fdc9cd4e2d8d6e027433a867717e61ab49cd8a9f234e326a087c453021e159e2b38a9099a738b41dc4567a79248ea087c453021e159a604cab11506422c1748cd2821f027431e8e45021e4f244198aa5152e4bec2a181e1135e3f8c61d88c4821f28cc6bc8d331e0630247de87c906da36b496886fd0fce509c7c2810f2396088a781c63d1e06304c78e8b2915722a2c6ea8ccf1ae13c7690f85431e3a37544d788c505d218bc5584f03a1da3c0c57e8b1316522b7c2a18c849e07487ca1282e92525391604e863d0f8a19d433b8f032792272c5208a09152e2a6c64d940d1c8a0fa461d8a8f14c60d6c7ca8a749e072fcc6994e458f8a1054a064d33a80e2a6a2b3c453152a159c9e489b7813a17dc4db8ae91a661afc83d87531e6a1b7436f868508de11940fa81fd0342065c042806f06f217cc068812a9a672bbc699836d0f921f9c6d68f769a672bbc578863d1baa26bc46c8a3315560de46b88f8514fa08a460981fb047e3ddc3f38f030fd526de57783b715e2027431e8ae31baa26b44718bff135e)) (q (ReplayFast.packedGroup 6 0x319a102c29b04092f4614f83e6967f03fc59f4a4b85fa1f1c69780ff06e639f433791d9094528ae43880f492034d243fa40438082010c1a6487186f631e21dcc4690db90dde668880486e3445c58642d3993a369207ac0f505a64f2492a40f586e20ddc8b3837706e21f4c08780f50f8a49ec4168e1b21a64db437f8f4e81eb0ddc1b882d3279203d43e9810f06fe17dc1dc8bd127990ee616993c901ea0ddc1b887d3021e0dfc78183330bee4f2c70e83090b6e21c41dc437786e20b4c9e480f51c3a1f4c08782f714560ddc4ed8a5115ce2ba457893b115d62bbc6528741135e26b4319863512ae2ffc43686fd0fe24bd452583af10c6451c48081d71a9f073c3694a2b8f8a20b465a437785a64f2407a83770a860dc470e87d3021e0dfc2fb8bd113ce289452e8b0d162a2c3c5588b1307ee1ddc3a08805234226b417682eb17fe21b43f8863925ea1c7c31b83af10c612fc80990c5108a10c45154bd19c3a2f4431785b70a8627dc5949143146a2c8455c8c91232231fc73389af135a24bc436862d0b1e1c7c24484c90daa244a5e8c5b71e0621c431785b70a8627dc594914314da28d45908c911cce1d143a189af135a24bc2c7863120fd0dde169837127920ddc3e48f0317a21bf46d68ad697a317dc3e9810f06fe0b4c1b880f527920ccc7f1882d0f922f442da88711c3a0c241dcc62f0a8627dc5949143146a2c848c88e67282a26bc4d6892f10da0ee42c78721015e12240e082f290e33c0c4388b0f0e822c4a438cf031c3a0c24317854313ee2ca48a18a6d1642464463f88031cce1d143a189af135a24bc43683b90b1e18c4057848910c6217c438890f038231922cec2ed108903d63e9810f05a60bdc9e4859d01ea1f14643882d191e33ec70d8677197300545f9d305149d167617b86c704d6362c8998785002e05441d593071f4903d616993c90fa6043c17b8bf30f6e32e42ce8a3301e9304e16e87a68b3b054c3de859d1826186207ac7d3021e0b4c17b93c917e61edc65c91b50fa6043c16982f727922fcc3db8cb902a61ef407a4bf38fa6043c1698d8b05ee2fcc2b28153236a03d606980f497e71f4c08782d31b160bdc5f993c9197228ac3dc8d4e9b171e1c13491329a9f137416987d3021e3a8400c842126f201ac97b4cb999f6353c04380851eed304e26a8fa497e71f247b98cfb00864f021b8c2d317e60dc25efc677271125f63b38d8a8ee301a40fe8b9c88873e94037814b25610dc616984430ee21f4c087837917be3e143b3837115ce2bc45758aab192226bc4ae897d0dba1b943db81fb254a4a845688487185925f627a846926350dc63e9810f05a62f7c3b383791f0a0dc44be86dd0dca1edc0fd92a51eb525f627a8469202625f21b8c7d3021e0b4c5ef876706f23e14221877106e20bdc60987b70fce4a9465c93bb1b9a150c1fb8c8525a1373653b8d418e0a2aa265cc1fb27c6048468c4c138dba13d4234901314574c144c247718fa61dc408749839f621d9c6eb477186da3e143b886c10f7a1f2417b898303f632e4251498397be1d9c1b68f85238e1b940698a2b23711dc63e4836d05ee298c8ee8f730946158c02044438fa6043c16982f70d7e1dc43d78753202a1b7c0fa898325ee3e9422184211ba24e224c1c46f09aa11a480989891306261c4be89790a860fdc6424bdf86f2258a531c3772119258e17b8fa51f620cac0fe80dd00dd1dc635f836d0f923dcc67d87531f0a30348c543719b9a0dc44b183d518aa30143b7877102963f1c5ef8fcd04ca10840d1808d0895258e1b883d506da3e1462a8c0502963f321b8c75b18a90b4e16991a724a90b4e53187d3021e0b4c3ba837112c62c543e2927b105a2e4470d86771f89258e3ba87771e1e2c3c3a98f350dbe405439a87371f8a0a3c0a88e97226a15941828f1d1ba2068493a460f9c36293a1b8c7d3021e298c16993f712c60dc4317860e9393018400c8bbd1bea3d246a0460f8f8a1dd493d882d1722386c33b8a4e86e3258c31787d3021e298c16993f70eea2ca48c88db70d7e1ebc3a98f35202a1b7c5a387350e6e293c23a89a11d2e15946098f1c85a70dc44d789a312c6298c1698a9b0fa6043c3078b150f8a4502307ca5d144a279c3e9810f1392200c40288cb0c7a0fa41fb83f915622d2c3e482fd27ee2c4c5bc8b550c7213c439f884304ea1d249628b0f130631c4190860f24cd41f67e7826e85a71f4c0878a6305a6373488489630c5e44ea169d10906e226bc83e8ca505a544265318371135e258c3cc93f7221218bc8a151098c5e200c594507d92c60dc44d79109234e18bc83e51a7a7ee298a884cca5234d41f6594914320f932e607b92ac86e3258c531837115364fdca034371a43e258c1b8910914c632e44b1510991b2150c31789e7144a297458a8a83041a1c145588ecd15ad0dc690f896314c61f4c0878371197332e49fb8b12997324942a185b7181644221b8c95d125e23642a1862f13ce289452e8b15041a2ac43e483710fce16d42f98ad727fe121c8ee85930d5a039c37c82071971487e4b18a630fa6043c3e28dcd0f3244ec3179141a4f620b470d90d31f8944ee545870522b62b7a3ccc7c50f3144269fb892f11b24422106c2e106aa0834785510994da2ca48a193cf0b1e3b342458489169e2ae2869c6772167104c410508b85c2) (ReplayFast.packedGroup 6 0x184c95b90570f16023c208814b04b620943dd83a517a20f9c6f682d72641072e23b93430cc219dc33a92a30aae203c9608b25159625e4608912b08d611cc099853f03961cfc619814913024d4c894c7cd25c1203e9518477268619c433091570aae355c4b99257225611ac23986770cea4d5433086750a7e072c39f8c330db60524043880f02e20be4197480fa2e249f43eb83531c42086c16c823e83971e2c3d187a7101e0b5c037814920e6072c04349738aae4adc81c91f901be03546cb86c10d8625248948972a4571bec58b4d578df6205e3808ad888ef4a8c23b89790cee4a8c33a84772582155c40b8fb118223b1c2359013010d304681c80df01aa30cc84a86dc92f32b74364c6fd163111de23b86c9102f205c40787bb0f6e198433a855713821e8c3b38c3302964eec91546c98cea198423b880f102e35cc33b8d6705b24d5223bc55718223b1c895901308ee11ac7d893ca88ef155c23b82f70f861b24806809b0f1613e43d382d91acd11de0a586770cea11dc20782fd1aae359a23bd2a3268619c433091570cee19d459887d7131a2ffc9e4917112f214fc037847725b60b5c3d3873f0df62d5454e497988ce37b49cd89650e0e25e2608c55718223ec481c80df01aa30cc36e86c127971c044bc53c98f1650729ddc675029605dc30b8bf525b61382608c6610aae4adc9a186770cea40e42bf910701be048c0908c11277614fc0378f6305b64fa49e0c2db048e0a743d353bb80da37b49cd8f031acd4e6e181801704ca45a41d2538d86ea42329c4c415101144a617183b106c644a2364c6770cea4b6c00b86c8a6c7003c3fc53558e024f829a9cf93156d4d262ab8611011e022c6a59056a68720a4991533b97fe238c5aa93299ed62b32990c53f0f4d4c6e58f8b190e822c92909cb1b22ea484a384c7070e1229ea600ca4f19360f14600530b8c221384309806b17b54c1e0d58428a58f4b1c80052e185fe2e2296dc6750cee006296ac5eb20994b2e2ab92caa5a7031c2c052cb8cea1e3426d933b0c321b149a152c7836605cc2c052c5a73241b2957c557255d4afe06a8582a05317ac81452afa3f21602955ce9b25561ce2956c70515794aae74d809b0e79287e2f58a1ea54717ac69e522b8aae48ac81c4bdf82a219dc5ef85630c254a5e8e781b2a4ef37b496a527591b2319a929d2db0e4d49160458085060a41f290fc3f715714776306844ea0fb41f41d651d784c61d6439b51b5a36a2bba225c44b1bdb01ac6f651b5962616dc57e51af8e3e4b6c40251a78032005c693518b811e02342b192910c21456654e82e11565451e30a844b09ea4f9a88bc09d166a445a8a0c61902a60e7462987c2a2670dec6c95117813a08f4884c7c727dd438660e873897730c0c96583a5075a0a5c969423d813a08f42f688390fd614f45dc865f1fd20494a1850c58d6e1c8283fc4d109fd38e61708e38a0e71b04361808698a71b04361808896a735a45a984650111313e3e48c4e84970c14629423d813a1f4c11e824b20e6359a83ac3af1887201c62187f0a0df1eec3db826918513f1e1fb8e009f330b7414682970749080e14e82029ef3096c95f8612808f011c552424ba0e602747cc86630cbe3f1c41c85f126c61f847bc87b70f72092c8378713057a2d0c3d28c330296185c8d584e1003e3a2a837c7bb0f6e42a483a814b173a4abc83750758f761ee43db83ad04ca185c8d58e8a9f333e6404e425b96f2099412d92c5010d3e6641c85f10fc21edc3dc8e7f02963e62839c09d1f9b20e43f44fc79fea0272125d3e10e0a3d3a11ec23d0495375e35f82631a7e1cea6e6d1ab1b2f397c36e84f700dd31869908aac81eb00c4214409d81ea1f1c04e8671105a31825b2c9ef145a29945b24d2f93d628a45308b649a4f011402085b294cf3dac9e383869457107c922444d85b2087c122409d81ea31ec04e430796520c1c6678cc6860f4fb4566409d81ea28ac04e866f0c7a1f1c6978a6710664fe42ae87f90fea35ec5f081710c2e138400e801f089a0c1c6cb4a6790e245648ce81e11a4e29e45539047198d292e0f0906c9457373407a85db0f8e1f9c1bc8dcd01ea299c5158a4b1bae45149e6862f22cd375e53385db0f8e15745b1866f0ce6375c7d88c490d8211947454fb18d8641ca6ebc55d060a054c07c8015018a03446198bf5255e404c6a586e497eb4ca41d54bb595462a2c83a8ab896c716b42d480f909224ab48398c48949703d46e685db0f8e292c5158a670aba375c7878b630c7a2fd46248e6d176a0fa48a28fb10c5e4a4c4038a7d208e2a525fac6c509ba4a5c3c38bf496c715745b185ad25464d3a525c0f51456292a7c1c3af21c13dce3d687a3057e0b7242bc85715b1373607a8c7b145637347ad4f438d821b0c4c44dcd94564eac5158a671b9a03d452593af0bbe1f1c2ae8f4315622a6c58786b717d93d0e5158a670c5e4eba6e6cf7301ea37345158a4b228a3e0c31e8fb10c5e29f45558f4315293ec65588a831e862a6a7c1d1af01e93dce41989009e8b1d0454f4bed85c20f141fb835517da30dc9fa89169e1f0c0c7a24f0384064f4a74bc20703ae09026ebc5db0f8e1ebc638846523ad37363e3855d0d7e1ebc3a991ab24ee185a6c5c56f062934be7c180f494e70bf42058a7299a31bfc5434c9d86aa0d6c53a4c6786aa)))) (q (q (ReplayFast.packedGroup 6 0x2bb2511c98b18fa3df492a45398f1610440a9824b19ca0ae47d285390f4e13dc809460b803a10440a98305063a49dc5fa424d86fa00dc338809b0bea19dc33a9001036605b40b9806b21d6185c9b58a22817b00dc2fa9001036605b40b9817521d602f41d341db83f60dd402593d8817b02f451141c5838a11745a5824d1d7d07162458f2701d611745a581c503b63afa2b3d327131512be358932682431f043058b8d22fd02ee5738ad71d0a2bd204dc09b017619844188df68177026c2ab93330175030642183ed1eb902ee2ab80c116b241142b387831822326c5de903b07fe005c0228bc900424d0c5278fc525464b043098133091a2634471812120da45541f480bb258904862ab80c116b24a8c82285670f0630449609343149e326c1b183c520760ffc00b89bb1f8a2ef40228bc9004212344c68c37062a031c04d861321ae04840a584aea08b026c2b380c107fe411284ac6fb158d4116045904493a30b3c2174567a12a026c2b3846308e24a8c33b867513a23542886c79d05721cda84ac09b0ace118c33b80c1208b427c822932d010d096e12d8aca9f271bec96049f1809627c2060c09b0182155c2b386111a9614cc28b8471254617a425d804b20ad3bbe13781c2895f06cc2f48f928183425406042cd80960902060c6750cee0b3400a809b1dde11b4895814900de0b5c88684711d8e1e2c95784af01821eaa777c2cd0136155c777510d803a4d0c0a99013060a10441d38ded09c10b361669095813635ae2ab9332896307f437242cd8cee19d404d92a30ace11c4258941d1aa1088611082cc97731f3420a822105fe0d42258c5672256026c231808708e24a8c33884b124ae35ac0b68bb9089a415e7b18e32977317a4511812b13e2012c1be44b1813617a43c586770cea19c49a192a308224e6c0a5826517a20f9c7f58bb905ae088410d87a706fa12c4800444d86de012c2264f93a4220df40954f29a2b2484a78cc2d925090f5e0258fe882ab01bc1eb81549ddf17a495f4e09a3122cc455045678ace026a695c4152219347e03584d1010a05525cfc1f51e3127d63818f4e839f073c5cf84e693933e949cd480f959a4c9c55145678aae27d2102cd1f2581026e102809b0aae203c5f18b5907fe184426a87831062304440e87b719da27243a991ff0acd33b68eb90d6901f081404d8783101e34ac67686bf0ea63cd43d78db70dbe1cdc94f8be323fe020a695c557182133b64078205139130461ff86110c2613540a28c1d23ed27262ab91e720ad203e951809b040a1e0c86b880f00da1d648eb853f0f4e1edc16d8f29104925ce35f8e5e901f1e3426d8b9925951d8e64c891687af1d8c1eb87fa840b4a8c04d86750cc21e0c1028d5115ba1c1437e8a8916320b6435f875313821e9a102c09b040a1b266ab87010e061afc3a98c0d14f51a064e487cd1be9081604d86750cc24a8c9a1867122ae19dc31e820522e24d5438885f705461c044eb8a4d15a62b5c5498abd091a0d8c1d882e3131a262c93e941b0c6a30dc4718c7d18820c5431982871e7e219c42688b9111e3e7c09f920088ef0a343d342058cee19d4643935483970dac1a540bb8f9a209204dc2050aae072c04d861117c620c405d85351a964dfc3c591df0bca1a92102c1cb01362f8c0a885570c2220c405d853b0a6a138494881eb88224aa205dc5e52291026e10281eb0176026a12dd37506ea2a2205dc1cb0aae184430992b72692495c27a8e9b1a96481c046850f12e6482c3408419232e0dac8e382f50175026e951809b03d62b2c55082e304b60f8459283b716222b7453489f30396155c2b486110c2604cc31986350d92304492b84f508d6352c903808d0a1e11dc0d98bdb02aa34ac0378c330036028c13a87a710c60a5416d887b173a2a249469225019e1edc1b091fd062a0fa446488e1235111de951809b15ba096c0f58acb0aae072c3098133164a1b2460892570c2205240b69095232e44a455b8cc11f26489439f8d6883d7026c9518add0396155c3088613029607ac60886c884b7072c41493a8840b1f2c0e584768243103c09041f785b607dc123412186661f3417e90e51f9e1e2c3c481511391026e0e5880f0242096c2ab81cb0c26184410292571d36481c6a584f5011a143c04d89732416466c8e989818db2471a4b9c7b70f761dc49c6806f05ba05243d386db13b9026e9518121040a155c0e586111d36352c28784f5087e481c9a191570c2604cc4b9920b07d2466c88a91290f864ad404d81490f4e01bc16782db1c421f5c4c6899711c621644c08ced1c122a42676d33b18031fbc2134981a6522a8a4b9c7b70f9a2cc43eb898d12e63d945988c3717fe4e5c66b8ced175125ce55c8aa3159a0fac5898afd26523bbc2464205824225cc6ab41218aae072c3098611029604840f5c5571d3646e49388c331e3d04862ab81cb0c22096c309815102962de40908d9718a64d52090d2a32686155c95b81cb0c22096c30981512522052c5bc915713024394102839d1802133428792b500de359c16d81eb0f5620442ab90390afe1f0c0e881210481300600b8c0093031e249e442058aae072c308861302a2052c5bc88250f6e1eec81c857f024604849aa84cd0a1e4ad4037825f27820e941029152901f1f2c23bc5d3276d096e9a18557039618440478d4b0116) (q (ReplayFast.packedGroup 6 0x238c77b424b8136288c8098c11011e02f492a8d110f164e84822903b2026288c04d80bd182249543c593a11b320fa44c58b5d2476092c9499013017a1e2c04d8c11144649546cc93a107d248ec4c6898b16ba092c471855d05d23bde1db8ef684971f2c2ae808f15720ba41ae824aa08b02f40478d111ff2026c4c68bff26b6483278dc9db14a22bbc55f8aeb15560edc59e82e906ba26344c5901f133e238c5ae87470e920e2478d833a94270ffc043424b8676039c5e485ad0496284a688c7cb0aba026c2da92831a2216b4248930aa027304404d841114461e2c6cc92549aa312448424c118136288c60485890136288c59680bd0bee3544809878b274230443178f54a0771f5c380835316622cf459c8aa9009638b27aac543158a2ac41748b3d06ba0fac4c6909d12fe1ab49b88b0e9823150c2c482a314da27dc51a8b13159a2ae4174835d07d640944c6898b132e238c5ae8c7d10b235b419d8b8d20420854075845d1822190c1c2c86b10ca18b4447885f1eaa0e121afc35f06b22a2c817d38d15451a365628b0f0d1a2ac2809c58913b6294450c8ae715de2afc3c593a124322aac59e83b706ba37c45d586b7105d3fe637d87d706ba2aca7bcc09b0a713c961ae8df09d2f45743094d51944602f464384110f1620943db87b91aa235126cbcc33029639fa6a8c08f1ef218440a58d4b1b2d351604d89c897e72e740fc806e971b191c8174a23817a19d240cc2f523e519d63c58829206210721c2c3b3084e09dc1c2424b8ac6111430840bd8136445c33b8675017a005c96d801501362fcc05e824b1aa119c664d8bd51e9d092e33a86772716507205ec09b222e02f2090c0391a8902f604d86710242495404d8671165a048405e8c87021e2e3412587d70e021c0c1b190130d922a4a125c09b0c7a19c405e8c87165a043c09085f710322e342a1898d1316288c1258c7d1f42039c38186e91d2e18bc199903a9d2f1f34541891705be34aa5c6c5f7013618f433880bd190e043c40c87010e062e3456848198e222eac92a923b182200f4245848910321f5c3818b3120261b2240cc98d131626545e98b5d12a2302c97c88189823288c3eb87010e060d74968929320752eae5718aef157e2aac1db921906ba2cf4174901f131a262c4cb8bff11c62d7463e88591ede0e1c1c48e15037a3c945d54819a0d607169498ab882434dec05ec09b222e19c404d8b2d017a048408781c524aa026c560878b1052446c5e78a9716622ab43eb83eb131a262c3818c3716ba4d940258c411b520b6474b41c58ce2026c090810f017a2cb431e85f7103207146088ff90e06404e812835d202618bc81dca8b089a2ae2809ca83089a2ac27fcc98d131626545118c7d12a23e8497c942909122f4c605803d17fe150c35b8917015e35cc31782df01ce4e443e68415039535ce5628b1319ae0bbc31c8637257130464ed8a5114322b9c5759151157e2bbc41787d7167a0d9c5558b8d889a29f2417c3b7131a262c5ff88e318fa18d466b87490e8e217c5af89170b1e0bc4177882e96bf22243d9854f1932095491441c5813620643388121021e02f4596863d049a150c0e2880f931650a435b880f0c5e2d7a40cc671013604840878b2d0f160a8c31e88292236502c2a18bcf16621f5c4c58b8d18fa27bc5328ac9153e2ad47d083eb01d620625e7c7cd26bd2e3604d863d0ce22cb4090810f1052446ca0586770cea26344c5899512a24be46648c7d1efa122424586b71f42039c2a18f3717a6302c5ae8b8d152241ac48b8a8f05be10548484b8d8d6e4c9c84a4b5f95364c9c5624121813642b4604809b215a19c4090925488871bec57b4121813642b405e812108862726906860b8df6453229cc6fb15d1110e29c86770cea41cc4be87711392110a090c09b215a02f43388b2d0c7a093409081c59d2240942268b308243026c31e8671165a42b41268543131a262c4ca8bd318fa25446058f7d1e6e4be45af862f0ce242b404d863d165a09344c68bd31816262c63e8f7d0a863cdc4ca895125f22d7c7d080e708f62d7405e849f05462c8455186b70916122437d8b1b171a048455c80eb01da2e0c0e241218cea42ac20881210f9a0bf45dc860b06a2021c160846523ba0eb25c6c48909160b9c172845d107e06a448d862d1ff12d7e5ff8543161e2a6c589848916aa25fc31c87490e8e0b9c1728b5e849b276c5288a1915ce2bac8a88a9515de0f141b1848d133e26344c587490e8e30dc63e8635109a217c43e824d1176163c17382e5105f122441f424d8f66153c41740bd813619c4126911b017a043c6c889c10e0218bc56f49c18e022b5a125c98b18fa4b444f680ba817b093488d8b8d16e619c48228b8d049a0bdc208809b223619c459686770cea18f46ab8c11204a0d4c7c280bd04960e9483980871f4a27043b3846920fd02f620882c10572419c5e780bc9823150c4c58c7d202602ea5c6c09b17190936338809b165a18f4608810f1b2209348b8904525a24da43178543090e1adc9898cc4849b1e2c33a88291ae60b6415e90bd063a1f341264c1181362e348568b730ce2411404d8671171a2cb481d8e91204a3044598503b813642b431e8671171a2cb44c58c7d207602ea855c7b70c1641ca822c70115a540ee338863d0a86404e3178d549823087c8554b8d9b22) (ReplayFast.packedGroup 6 0x26c596824b017a116c0e2878d09b60d7c40e83ff0066470479a8deb0f7a43446f4882f0e7e1e743cd8de10932240c3eb898d17fe483466b909492070d4c6c98e20905f136c3c6808d0e7a2d640418565105d00ce0e280c1089600ca1afc7b91bd500ce8cd80330f722d620e2c0bd049603040e287cd0136116c25783ff22be105c65c41c58182260435f809b08b6112c3888b2d017a17dc92a890306be0ffc5b98b5313ba026c2fb81c506a62cc41ae8f851a1d2dce5898acd15720d740e2435f813617dc38889030d7e1eec1af862f16a71e0c7aa49dd8c5e2b121afcb13159a2ae41af81c4930302f412580c113021f3425784172839260604d845b0896030438885f7165a49545a88903212a07141c2c35d175d07162a187d7131a262c4cb8bd311c62d7463e8859181607140488c11171a0ba41f58d6d2272408419d82170709240e5738aef17562afc5559219076e3c92417c9dd229512c60eb94008897030422584b10826026c22d824b1eed12c625880bd01821e0c407c7bb0f721edc614826321a912c605e80c1095f1e0c412444b8f1a112a22dd37b0181112e26d8b9923090d0e0e3822884e30d64835424d90c6217c422904501d63ee207bc13f0719030604d80c115da116c5b940c18136116c92a8271089602f4060824d0136116c596824b0a860d0c3eb8353095e12c437d82f5011a02f43e6880f1f0a460c8e98c5316a603dc251481981a6472a407c09b229912be59687d706a61f3425784b105ea3e1440781cb1031203e3e684172216005402144b18fae18bc1b18a9a895f2cb43eb83531c3a4d6c4d1899d118a0b7c25884af082e4932258c7cd0df64db420b81ca868703042a18271089602f422d824d01362cb44c689931316203c5ff895f18fa0bd49ad8091068602343178b531d850d0e5e98c0b17fe150c3e6824b017a026c9b4862f247625fc35b8a5d1f8a0bc420b8d73104a12243ba89030df109c622580bd049a1f3404d845b165a092c57e8b13105e1e2441283430fae1bec246836716362a8c54582712396034c6294343849a1f3405e824b08b6026c0608afd089620bc3c488250a862cb44c6880f17a6483425884510af2031c4c0827185ea474c3b8918304e207d47c2834303a912c65ef87bd18a6184c3088149099a30cc258806e97bf474c37081f523052d4e17a8369211a472c3de8e96905f116c5898afd049a1f341258a4f082e20bc24681cb154520be125845b049a030457e844b0f9a293c20b85430396203a060c45b0896093404d8b2d0bee276c5288a1915ce2b8c5778aeb157e454431986350a720304273c36306ce2a5453e82f509cd03061db87d7133e20bc3a480c11be1139e0fd938d238e034c7a1444b849a0ccc22d824b017a439420782fd0f121a045ef815109ce0eb422583d3039207340e98b9d20ce0da47b1424d8136116c2fb824d26d24954596887916a61c8a6a2c1fb0dc92d4e949862f215521e655f92191e351c8e5778acd1642424455c424d8136116c126925489cf054420983a6849b026c22d81c501362cb422d824d1a8a0d74273862f204a26345e98543017a026c58790730e462de48c592b518a607d45cd86e112fa11447a591ba8e47092c05e8d971f89139e1ae902513162d741bf80bd0bee2c8476f87030e022a2c56f8b5307d22de495a8c53036a0c0c27382171b5240ba273c35d204a262c63e809114da2c4c3818a8b0d6e150c5c68c11131a2f4c605899710b22d744368b4b10f222cc4888ebf0af2139c36b90eb271a1c8c55186ef1b5121e61ae9025132e2164810898b18fa150c5c68c11169621e47bc4b538f122de44128c5316a543ae5d0827b084d3de6812898d213a084c17080cc9dbf092c05e8a4f1b2f2f7c0a886c3228d2ebe37d8ab28acf052c9c2424d813602f4555835d1ef21c0c3808a7d15a2159c5d783e916f24ad47a18303049a4e3454a424d95de2b9c18483c51be209325d7c78901362de44128f4316a7365c5a94567849602f404d8e2716f205447a1914688b702f422d940f08b61f3412580bd1dbe159c51d8b87175d3b7e3e68a3b170e105c8af910b002a25ea2b3c45b017a1f345c386b7013602f412590eb0a861f3488a912922363b7c51d841720da159c24651298f9a3f1420b8a3aa22b1f342078a3aa1d71f3451d8b87082e389a83fc28f04dd116e04d845b215a043a22dc45b271648aa22dd41101362cb422d90ad20fd42f659890bca0ff41fc35b911b217b30ec84e50ab958a424635b82e906ba427283fd11b16612d7e37c833909121b5222dc09b0bee276c50c8ae722a22aac1ae911b152a1f5c170898d1316265c61b88e316ba21648568abf07d638546b893270762116c2779317042e0b545af88bc9823122c608507395622a6c35b906b85c2427240cc0611031072e17a80fb0395024601e803901222872822c86b107e03ac4e14c118c863df2511d28f156512be01080150032005c836936d1936150c257897a8497026c88b824b0136288c6044a13a6164072125cc110136288c125878f24aa36649a88a13202714e47fcc5c516a13d7e55f85c51589284e125878f0136304451180bd274249546cc93511ff226345ff80bd2026288c04d824b0f1e304492a855d1b320af43e5808b011e42549068cd70e7e4c3c70987a714263d7c07c84aa9a23))) (q (q (ReplayFast.packedGroup 6 0xec477084b4971b3424902880496e748240374b6d8ba215543e38faf18612d7e0fe806e890b11c42f38f750b0e1ef406386e103ae0c6a240c481090a2d325acceb515d92d4e2568e749427199487346b38d661af43a74a0f878a2db24fac46d0b0d27760d0867e8d0b1efc3e0844e8cff19fc0198684930315142a18af290f3007c0f68f850b16005c43c8493148d251658d88a78df62c9243cc041021220be0f6821d048519d600e81088cc3218c7188bfa89af1fd427d86aa88a7179c844444b85ba0ae415e83a4883b16b407e81c486bf431c749425b91b231a2126c8371bed081690790f682ff06040bf833a813726bc615902480cf26bc1ae8dde8067026c88b80330cc2019c102878d06be20c440e420589ae00cc330824d0896026c417841d040a114c55087cd156e2b2c1748b250f761ee43db8aed15f6150c1f5867511ae4dd412d8a89211a2c6435787b511ce3bda417c24d006619844178066840b135c0338c870409135e033824d09ae00cc33087cd105f1e0c40e44d78066198426b809b0f06207481888230f6e25142b3900f08320af4338c7ab0a7a355a2b3c759141e1e9226bc0330cc21e0c40e90310f6e475c86a449983fa1b7a225c0330cc215743e58dc7095e07140cf819b186a2f2430c85d51ee10d162988daa85332ef40308670818330345204079931a4092033c0330cc201e4060824d0f12229c411919b049a00cc06087890a6a019c87e824d0182386c3c480330a6a1ee42b382db0f5505760be815c818301e403380330cc24b0412680c10896371a060c07900ce4b04126882f15960d1455b82e90932026c5768afb0a862c7c35b88c511ca2c944bf88d708a62a84019866107d635c454481af108e2b7437e8b1903f64ff477b4079853200cc330824d00f24d843e68e1a80f3093403380330cc201e42ae87cb1b8e112c0e2407989ae0a64126806701822be44818ac9068a01e219bc703150d01e655a82e901362bac2dd8a65145a27bc9d183eb167a407c4c6898b17fe238c5ae8c7d1ede18dc03c40c189ae0a64126809b00ce00cc33083370f9a0d148368e27003201845de80170042030435b87c1069a0d4c84e82e319360da44fa4337813600cc330833715c62b0455683b705d20fac43c897f0a8219d243cc35d11de26342148b3d034e171c4238ad28ceb00cc3308d10866f026c01986610fda17dc43c833710421ee433a898123be1c044238aa88ceb1ee42dd80330cc22cf433a853d270d0cde04d80330cc21fb42fb88790b76284c3ba8b5307d23fbc0ca8337154e0edc35b90bd13021ef47808b59133e0d4c7c289dc96b31cfc8608e00930300cc3308612866f16ec2a1835d167a26344c9898b132e2f4c4af8b5d18fa21644d48f372272260435b833712fd2d4e01986610032005c20c80c10f722082509c0330cc240c44118fef0c2527764238d5690f3389c43c85c1035e211c5684567806619842b3429980ce093441789dd0066198429a8e1b0f121e8c3d587b905321a9c308861302da4e124eec0330e0250849f049818c721b544cf83c70c6e218a36ac7470e92218a19bc5bb0a861b545af8489066e40fa4bdc7cd081e2082481c019002a005c4bd4677835a10b2307caeb0b762be226bc0330cc2093426b8dc7089617645c944d780ce093433b809b1206135c3e683450c1d240e033824d0cee00cc330882f149e14d470d87890f561e8c3dc82990acf18442b38612905f00cc33081511cfe434a33bc499083a019c01990051f5a507224cc0330cc21074410819b22c22e2c96e41eb916a244c98e4067806619841268677095e026c24c81eb00ce2bb458f8afb156e2b2c2a186b705d22314472878b2062208c1f48ef68cef1f3420a8820895f371c1658d0680cf12640f580330cc2093404d87ed0bee12bc33b8af90f1616ec41193a31aee0af403346778bee026c0198661049a12643f681eb095e1e2c41182bd0f4a1eac39f853d0cee171c2dd8ad28cef19dc5568ac106ba1c8e1db899e8cef19dc4c6867517fe335c5534677a076355a33ac543131a25fc1749396895f2b8c3c5882310f20af42e087ab0a7a2b42033c0670f4912660198661049a026c0f58499164a12bc3c5925f09af1c8c57e44af811e4d749d044998066198433a41eb849a00cc33081ea883b1ee4019866108390936418803280f3150c2dd909d0d721aec1268079268d0d163e686771ab9092e3c58bce8067026c88b80328183184c30880151a3e138205ec8f90b2500ce0608b1101362bb4a028033017a12bc06080330f96092c05e92c1089628ea060c0330f96157405e80c12102366424c882f09ae2f2487f83448f3b1da43d344d7817a157428b8610893302f401980c1093200cc41780c109ae1e246cc44d78f96157405e91411f62135c3ce482f806602f42ae87cb105e42146ab482f818200cc2498d568f3b02f45bc8088895f1f2c5c34499a102466c6cc40c180661f2c05e855d0496071406084af033e0ffc5e4849708b703f480e410f86ea08fa060c033017a092c2ae87cb038a030407e8be48183026c05e8033049615743e581c5089603044108d99021e1e4c22d84911425116e4e484498892315c36e444b8aba35920e2c015234d043e01987cb0aba092c05e8b791e3a469a060c0330f9602f451d40338136112c087844b0182) (ReplayFast.packedGroup 6 0x296c35a802090ab0d8c63443d190aa240c1158c9b05320f443dc90d4838b010c96085db149e25943c0834313162f2c611899710b2263447181c50032005c00a88eb006a263c6fa835d127a252417483b7085205741c4493d80864b041a18c2b0032005c00a88eb009a00d42ed8a4f131e37d41ae8c69193625944c58bcb100e18f43ba885512060f445258c490d6a24f486a92f70f7a01ac89a4c498bb6293c1a1898b1796201c31e81c51f8a005c00c8015008a2ef401085ab1a4e17342ae8ffd1311292e1a185db149e010c4c58bcb100e18f442a8903038a3f143ff8017003200540228bbd0f721f4486a85ab14b61734505c6251311263e2ed8a4f068630ac00c8017002a23ac0268035177a01841a3835306d231a464d48558686262c5e588610032005c00a8bbd00c2203e1f483f7060e261a2edc34313162f2c0e28fc50032005c00a85db10aa1dd440745db87e2176a42ac1c51f8a0d0c4cb885913162f2c02192c110c2240c3aa941f19360d8c41b87fd0f4a0ebc42a480f8032005c00a8d090bb742a44a4434380864b045238d54838b010c9608a471aaa262c5e581c50032005c00a8bbd00c23224403898707d20c1e1b78346838b263c1a1898b17961dd43ff8019002e005401f80610c7a19143208801004224f418385db0aba37d421081c518c61edc48187550e6a1cdc26a8dcb04da020c14682408687262c5e5877500864b043ff8019002e005452783430c7a19143208801004224f4183855d1bea10840e2835d18c637c448183b7101e25221a1c98b179626345ff87750d121ffc00c8017002a23ac0268035177a01849178c89100e3d244c383e907f60d4450587b70f9e326c33f83cd06864c124c7c0432582291c4c78d231aa928ae1ea922c931f006400b80150c7a19143208021127a15740e287cf1bea0fdc4b2c0432582291c4c78d5492a7010c7c945db8f761f0400c8017002a30fc40380210c7a349a25cc6b7204d055631e8a368087006400b8015008631242ed4043802e006400a8045007e254c9f08efd008637d433f8eff0bce432425c9103084211b44b2893d0aae46dc2ab8019002e0054475804d006a2f8c2c0816f018e45740aa92f71456293a4b2c019002e005477f895327c200fc02285e7097211c477e8fc521922594021861f130a04c44198eeb14953bfe00b8019002a2624022803f12a64f8477e8fc5222e3d324b2c95327c2005c00c8015008a00fc03085f31b5e44cc3d084ba8bb7254c9f0801700320054022803f1dfa2ef42ed91170b5634f434149538086006400b8015007e259462485eb0e0a254c96a8fcd06f63bfa624c7c718913bfe3dc92c692cb006400b80151dfe1bf44b24eff802e006400a911714b6262431293f7130931262e88c489dfb17b47ed40438f920dcc021882d0fc528ae7708c9a8087006400b80150f92010c17e8a2a9dc30fdc1aa82e1141d31262aa8c48983f114c60f4bb381be06c40944b6fa0b20a7c4e24a478b6a005c00c8015008a00fc52392c10df61c047704a478b6a005c00c8015008a00fc5de8b6f27c23bf45238eff0f8e2eca77fcb6f27c216d400b8019002a011401f8efd148e259437f8953189e12ec29e82469dfb2dbc9f085b5002e006400a8045007e12ec29e8fc509722ef42388d3d222e262434185b70b5600825b7c019002e0054382895316de1f1c01085bd1f9a3f12770d36d27c212e425d84710a7a26242e28fc49aab006400b8015007e01843eb835306ce0d8c4a98c9b0df6090c0fd936c976b1edc3af8fb48a9b153435e891694172ef4030830707d20dac1a34343920633b450543078032005c00a8807187e2fbc31e8021127a1f3c2ae8d2680930ccc5898b291dfa26bc46c892f00923b848a1830706863552024cb29009221c463d8bb49dfb0ccc58985eb16523ffc58485571dfa0124749887122893bf656f8efd10e24eb277ecb131652324457e4ee190e21f1c8148bb48687150457e8b29157232444d785eb00922b7c3828a8b06f61f9c3db85810f66233406380df01c22a8c1aa831703ae1bf45ce8b1a809317ac57e8b290c8a1a2402442478bd6091a183cafd1652191434485b5236a46fc2de8b2515be01261838049048f012c8268daf06f61ee4963808d01163fa43d08d930686091a024cab9165201245da430781c20de418385830f72307a183d09f06f20384231846d130a0be47f3832d1f4a07b418348798bca3c8a07cc5dd00960dd407e80f910f2011276fc35d1db93ad6578862f16513a5e17a908c99c70de417a8ce31cfa065494b42b5856a382a703c7bb0f72038c7034e7f8f764b2273ac51f09751de626287790e3d389e2ac846b0b09386e52c803314e13806322863f157600cc5574deb8bc61faa6f4c5e31e55378612983869bbf37f45944dc795ea2bf430f8af29b332f2c7ff4d978c3e2c2c61a8c429b1f2ac458a8b1307ee310a6bacaf50a862b9a6b9c645187e2eec7be4d6d9dfe00cc6184d658e7e1fc26aec3ab074a066c3894c31986226045714d1f9dfa43b49024d0f9c022ae265ccd751651321e5818b090e822c12629c53b1ee530d61fb8aae986326046c74c29a1da3852605c08f05b90e8e1e983a297cb199c3504b9385c22e4a5efcfcf14d60e9a0d9c175032206ca5e4cc8907ee49d44d74bab954a2aec8168b289727)) (q (ReplayFast.packedGroup 6 0x3c963dc8f56818b0314042431d863a19b451d4f119e222a7278dc0150cfe1e2c5c84f01a7ee359a080cacf05c62a92020c10100813bfe3e287c71c2e1f244068777156a2c3c7ff8b049d5710048cc4e7190661fd271fc2c905761e92714c6c30db937d654387411509372e5e594149b7308441bb4db1952e38a43228033154936be41a87e89b2f31ac52f4d8f803e1b0c9304d5588d21b8a693c1a30cfd0bee17c82fb0109332e06e836b0655035e06b80848cdb19ac3364c498a4219fa5eacbcb23992d7e5af8328928b42d4293466d8cda0052182c305010902f605e88c6914f178c41c942c8f2f1b642c247298d7e1b7436f921d134227a428d873686fb1e143c38014845317842ea8d6c80c302340304203953205e63128a9480931d4c60e87550f0e1cac3c287970e521e0c00a819b009225140bc8b1b06fa0d3c4c3822904061bfc545823f06f6229a1bec34f04830bdc1d541798f061d5460e87530e521e1c3c28015009225140bc834f0eaa1d4c3c3872b0f2e1e0c3c28015033630743948049128a2c744c383ab04520bdc10186ff151a0b348be41798f061d5460e87530e521e1c3c28015009225140ca81a303361e5c3c9872b0eea1cfc1f4834f130e0eac11487c10f760bdc30c820302f21f8c40289ad17fe00943f88e110df645d20bcc7bb04821f84091817884830df4120811f02f1256617489591c2925163c9894517aa31246658b1c97ab10343ba873f07d22b3c5ea88051522336e4d68bff16a9332e3c9894518921bfc5468fe3083531263ba873f07d2336c4024bd5832a068c0cd817922c2009407184ac928b2c6c45386ff1fc62a2a024c19503461e4c3ba873f07d20ebc8b08025009210341f08c0f128901261d78bd500922d4a5eac3af07d225164a287f1133a2f2c4028b1d08371bec59340498836385c6c78d9700922ae25dec7bd17071cdc28d873a96f31cdc39e84f709bd29be71c8c8894bf15842af808494b7068c00a459988161662527c08d011e107a525c8331b5d10861d583a503361082505c413082200524ddc5e321e2160479180d981b202121ffc3ff16f202124dbcdb517bd263e55d8a8d1ae22b3a4c4cf8505ea4fec8ca498784d64caa4c2c781080620124b2c6b91d55159641887b91c7d158e2ad8559010a1ef461740898dbe1b740fe847300dd021e2b28563010b021404480870029254e0a2861692932bb43128b06927b14f46b0490397ae28da475c36b1cf920f62f08e92901f1d94606468181ce300a07cc49101f119ee0258ef101fe332c0cb8a6e8c9b19ec33c80148bb700e401d833d141912be00a866b14bd0d0e1bc8c1e860f105c00a42999ce22a0210bd009152d07168cd881f0a422082030c08f084101365db8586808b15fc2c084fd125100fe1ea88330ff100d636083b880430f543fc40198cce12ba00bc74907961fc200ac0151e9e010c38192c0802b00fc18385db038a440c00c8017002a26ec02192c1148e1f5c4cb8859131a30dc27788e3061200cc52d822b006a00842a5804d0d0225249ce83b11ed6245c18a80a71079008600b8019002a0a644c481c5220601145de80210f961a7a026c98b16ba00fc02192c1060e36a410a8217267231f44c68c3717fe07148818019002e00544dd85db12a64db40198a5b148e23ac02680351e4e1934075845d10d62e0c89383431d5a3f144c28903105639da01fc95326da326c0fd80170032005401f806106ea090a2edc1c5220608ac02192c10032005c00a835d06c6203c4c343d183ba38c448b4299838a440c00b8019002a00cc52d8625130a186c7e28299283e326a14cc1c5220600cc52d86270032005c00a804d11d6188c183804325820a641ae8a470fae263461b899710b226ec2778843117e224c4c58b5d2672186c115934d085a36e416a4299838a440c0198a5b0a8a010c96083070456291c00c8017002a00d45de8061130e1a043e6894905322f541b189bb07621f5c4c68997186e245c42c939d062a13bc064883c860f0714881803314b6006400b801507a2293c50581c522060c1c01087cb002e006400a8045177a1a7a1e8c1c522060c1c01087cb002e006400a8045177a0f4434f898887a30714881830700420fa486780331e9a3f12183c3e9038a440c019822b0032005c00a83d1130a0c1c2ed92c5101f1f3414c45db9936176c37ac75518a90c1e0e29103002e006400a830712921a041f983f5038a440c3408019002e00544dd804325820d8c0198a5b0a96291c475804d006a1f5c4c6898b122e2d7463e86b90d7619345a5884101d61bd2183c3e9177a0184183939887a30fa45de806107a20c1c96243d180864b045238d55131a0714881803314b6152c1f48019002e005434083f307ea0f4448185db137625fa2edc019002e005464d900b20fa055c03483d31b610f4602192c1038a440c340835d148e35544c58c7d0066296c00b8019002a23ac02680350c9a21ac1e883c7079218a442f43d1802a005c00c804325820714881803314b6291c6aa898d17fe30dc1a18c9b11d601344cf862b0c521cfc42f874d136e4db21a1c8eb009a26ec1e28b550c5618a4189828710bd071600c8017002a2ef4030880f0032005c00a8035009a23ac02192c1068630ac2ed8a4f10aa262c5e588070c7a1ffc11581c5083e108414c83d10f9e) (ReplayFast.packedGroup 6 0x321c312913298bf1fb46878a6113d628a47e3825a84131fb498d8c5f0fda4c6c0b291171dfe082457b912190e2359a62fc37b1acd08268949121162e1fb4243820912b630b465c8d67105a4aca104ce1d041244cc0b2837306f2317a104c7ed0ad20822890c5f10bd6453262fd159122d27e63f6931b05a305948998209a22e189464341658bd6431c72987c722821f149d987ed19721f248a38ca5135e26d446c892f12ba21640b29081225216f469a89f9190d05968a087ed1a1e29844f58a29162e44846fa8211185a3f1c24584892022082419f82ed108203b44228b4b0daa0b440b249f98fda00cc65c8a6113d628a48a685570bd616047f880c71e8a3b8468789f918bd452e24f88178e0e205a8a3d147161945268a48b170e9a2d928a4c7490e8234ba8a3c741161d329e32b8ca6a2832be43a08af6a2672bac3a08ae8a2532b6c3a08ad8a2430d4c8949121151544a61a98df522430d9c1ad931b1a1e1f246d68d669e8b3d1454e48238cda208a88cd1190332006a88cd23f03320072724c7b71c91445641b8e34a21b17645a0510b8b822b02881c3f710a943de5e686b4a1d7194c1fd8806a1bf039484a8aca9e83158c7494d338dbe07f40fa89ba98bb28bc04243438c9634ca072c0e5222e2b0c55f80bb0c4a2b32072cc5d14f24ab47668c5d14f2039486492ac81cb3d0454880e5068631748d24f4181762b3462e8a79154e08445678aa713a629245088d1f04b531761bd8c3d01ca307c55e8f4118ba2b044168839159e347c5628c850a9643ac5614c3d8f924b525b6ce9723963e1447fc6c10109177e5b6858281cb03945628fcd24b903962ef88ff158e039486f8abd24b61a2412345df81ca2b1c2ef85e7278923fe563887124b5177e5638c4f24b5039688b90f7159e2afc5618545158e1abc88180e50bbe2b143208a6f11fd177e7e6925a81cb440c2ef87c7154e0dcc61e8dad10e220e40725103958e2b0437e8abd0be6440c7bf8aa6a2072b1c55f9117158643dc56786fd157a17cc32785450d5e29bc5488379220602ec56651038c5e431c56250f7a2b64f42875c37b0066445c87485eb0aae02ec5488acd159e274c5248a110fce1f2455392d31dc143a67d791169b433bec6d08526a1cf142c155886a865f0bec1974d5f94be417476b821f1abd23fe63d8a9088bf117c47f852a9bf737ec0fa81569ce31f3473850d38c7218dc42f86f720822012868c78121a136061fd8d80a1a30fe440250c790721faa85ec1050b6542c61b785dd0cf542ae17380c9062d427e33688209bc3173c74943fd85d22114420886f07fa3782848c58101be0c0460290f11e3e03520a0c04102820312842c54b12fd402e2f285810602035276bc5d91de13b3e76b8ece84b70d5412d46b38fda402a001c0030d6535ce2db8d72a0cb191483250819f9a091a83ac55726952e4e1aa8b9298530ccc6144e0f8abe383a4ddc15713753d0e00f8f428ef31adc3bc4c118b6e30426a8c2bf22192cfe2af8d5085ff0bfc59f5021829a4912807c663201d3c8e04391b899eb0be481043a385ee0e8a11ec033047923ae2aa938e903333d4181459985fa16622adc2f511d50c062ac8f2282af156418040db85fe055a042c0db0109051e0a3808482830504042414d829a0212082c10501090346068808481ab035404240d381a602120a9c1530109030e0618084817302e404243018ab6021205bc0b70109055e1808084817f02fc04240a38146021200ec01d02ad006e00d81568213006c084441785ea23ac07f905d082e10548748f850446206404245618f821f3c07f834d14be2ee488c834b22be15842af93bd0aaa1ef45cd9073892617742d5506d8ea62ef2835c1a70d4520f62b1883ca08b037c2388586968b012c5a2503b860631c2818d21f16513e4e7c98a8e9c1f383c2d4502f8f8a19348598042a04f050c93344af94ae105c257502183ea075250dca1b144e021280ec64f07ee2ab2805ccd72475401675a8b14829305240424ccb85ea332a495c5430b7624ac8124ce39a7e4d5c88b4a138e7e13743968303075a0eac1f49074916f150c2dd8c16860b18dc4cb885918564c0c43588b7206d0c0e18183048b37175450941d18f6e1efc1a681d10945039607f8373006e166c67180e49ffb193c77686b49fdf03848e34f059e0a26ba12dc25b1b513f161ad82e103c6376663483c51bb13ee62ab857f0b0244ac23689289f6b445c2f1883925653c367868b148d2f06ac34b4faf8aae17ac7f84f959d36352c287804b274d3e4e1fb8aa49c032ac47008aac9ef316b47f581289eef05dc14d832707bd3d5616382269e9f199c6834f4d8cf21e246834f4b8f1a1e3c00a4f4982860eb27a1c6c322413cae26290b09e4f078453c4f25a00a0c1c18e4f0187d6256277fcb030a8a2ba2775d1ef15e1292e53d8bc314fd20ce3fc93370b011c2e3858a76817720cc52587e10be602ea73cc08d01161e4205dc0bb1e0139c6802831d04960c1a6d7c3f11585292e05d8e7117c220cc3fc81751a92430c775875527ee1ee452585810bce359a525c7c9187638743e28d1f0f8e08f461888c50f6a26bc46f898f1dfe50c46b340bb949639c43aa88331dd63e543e290c31fc630ec9fb87f91a923c9470e87c7047a30c446388f9118a26bc68f8daf1c2e3bfc9108e790175)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc641ac81d70d9a2914530802f14aa1b942dd8e4e80cb0b8c48b8bff20aa01cc038804f11c6019444688b5027e0284900406585c6245c4ff89bf00c93dfe3668f9c9eb70bd482e802d1cf93d660a983aa9e8b0d5455d4f238bd6445a790c6c10d86034a78bc0871e463b1c30b4f0b8d864302703c6bf1c0e1b7a781cea10cfe1842780cf850d82034a77fcdfb256d3bf617788ba97031efc16f8b8092a7021c0bb895309ba031275ac1510cc62f8a741c5d914be24ea736c01f0d8e146a713c29b02ee01ba703c1ef03f201bc0a48be29c0b200c402901d186937d629b846f097925a64b48ae28107020c04789e89be71afc77d875b243a1b744f4846f08ca023c041851a808f39b40238f5a9ad70c0c3e14cdd9ad6445a5b4c6df0dba11ac2398ddf22564d040a981f300dd286e235903a912b02ec5948af1222e1894585483581aa16023cfc895035917b617b8a1b04d62da44c3451b8e6e1cec28d84de89970e94206840b0029049641c853d0f3e049403684fd1ee504963cf84cb0bda20e43f5853d28621a8409281af0362383477e8015087a50ac61984788f3f20e429e85ed0fd612f409286aa899717b441c87eb0a7a3fdc3dc84cb0b06047c25e44cb90723fdc3dc8cdd0bda1fac29e84cb1dfa047c87744cb9fb2023c28f90fc808f17cc69e883510722eb426580470f3d20d62f98d3d162a02ec75a8ddf0aae3dd23f2c54512fd135e2f188350fca4d8c3fc858709ae42d26f5c5d10bae12b604e84ac9bb7238c1db85ff07192df65be8bf50c26185c28c801496fb05445be421b811e086c8b54dc387963c847e44d5f8f8215fa687c6c30d821ef406a8582997332e41964cc3819e001ca044cb99c4e0bea655cdfb1956301407183dd0b0a1b6c235832e995732e465586dd11ff1b0c47f4cb99bf61614655c47325f92fde23586e28f2f0bdc6fd8c55180a1dbc0718e0723761e5c3e14bdd97ba0c6a5f6c66d216600525e7c2ff1abd291e17083f71e2e2d52501c62b10c5030e0618caa902f20745e7866c89af046c26b47418e0a29fa330c2111e01059641c8dea81e702e42f58f8115662ad435880f302ca0d4c1bd837914ee280c1e28b5503c6268c4ab88cd0da60c6c22880c70b0d059663c90811d0503ce7c093be81731fb440b912901724c6c52387ed01724c6c5f68661197205943a08a65145a205c89480f306660fdc5fb8f451f8a37d4438908097ef1fb419980b926362fb40b28817225231ec840915e97db1fb43308cb901724c6c0b2874114ca28b440b91290be638740799133222e321c2a28bed1e163d141bc87eb10723fca5f6c7ed01724c6c40b9129148f17cc7bf8d0e8cc31fb405c931b102e456c89440b99ec61fb405c8cb90066321c330861f228d1a763e5864d11d6116c00a4661902e44a42f787ed017232e440b9129106214f46b0866d0e7e1e8c3c485a39be6005205ccf630172451c85d85a2817302e44c58bcb21a2376c3bf85a70c6a45222d3c3fb1b85168e05c898b179643444c9895f131a21b470e80f31bb61bec58b8a611c0a1d244308da51a120fec2d1885f22923eec458850525ce30b22d1c8172252376c07986fb162e1d245148a610172262c5e590d11b4a4bcc8a387ed0c7244cc31585e1190e155c330458b80623bfa05ccf6317ee44cc84b8e1d01e61fb437d8a2914c202e41b783751a1e3d14785856f1dc102e65fb8817225244cc84b85c5228e14f42da804b097a16ec8a08de3092211e4036806b0e7e1ffc7ac80f91e8a162c096812f198602e434e8ed71e05162e5fb9133212e16ec8a085b51c3a1fb407f85a70b462fb468740f98922124c02585b501f204b409780d3035e07b42c58a46a177205c89487ed06a60d741b18d0f1bba3d1284bcbf72266205c89487ed0fae2cf47b1835306c6343c7a28ddd1fe718bc8a34ddd809620bc29e85ef1bc612f421e80d323f604b26c9c0bf017204b25fbc81722523d8c6c987d706a60d8c7a285e917ed364e37d8f630fa6205c894873f0b6a364c2aa8559165e14f40258de31b123fa46f7846d0a3e1a8c3d381b12501364e3ea85b50df638145308b170e063d8c3ff87d3102e44a43f68ddd10762cbc6c98fc786de19ea6c9c7490ffe205c89480f31bb61cfc3f68d0f1f8e318c1e489b51086216445f8d9305a20b3c82f842d21763d126c9c81722521cfc15182d91c7e0b546c9905f06ea3d127acc5b50f461eb425d8e790a3e0afc5234ddd8faa16d437d86611ec5317e3328f5892771f3c334893a8cc3205c894853d0d122c5c2b4804b097a118c236924922ea19841b78ddd01be0354037821d05b6364a330cf45162e1d247028a61145238740798ddb0fda343c7e38c5f1e160f2410a86609bbb205c8948de3009614f43ff8ddd034e06c4654806f1f8e4f04226851f0f212fde5fb804b01c2425c0968ff32132492240bc7ed093e458440b931a81eb0fec07a4fe586d63f92817c82d24f63d348174cef8ba21f1c67751618dfa05928afc6ff1be9454e06a812ca29b14f43d648f59062358c336881c87930f2440289b502ce23d277fc2d50859376e3a58747162d27e62df8dda86e719cc337801485a31e946f2879084132eec65241658fa60b441048fcd06f605948a642d18fda0dcc16842099bea1fb498d8d0f13f208441bc82091e8a317c65c80332192) (q (ReplayFast.packedGroup 6 0xc64013806511c62ffc82a84f102d2028436580ab01ee21346e2888f10fa245c38c8387071a061c0538403027d1aee5ff905511c60b8c48b83f10e324b5a07bcc37188203da35cd1fb018903de17188e317fe3dbc085876307e22c9a055cc3705c60ef418c8bff02d2415403288e30ae602ac07b827d1ede0e340c385ff1cdd03de055857302d213c40138e5c814330dc17183bd063205a401380a10ae602ac0678bff077a4154278810b00ca238c171887710fa22244268fc104fa3dbc58e838d080a17fc09f40a185c6245c5ff905501721c4461b83bd063205a427880270216019447180f714522c746e2827d1ede0e3405386bb0d722124425888f10fa22e405084038c4a033a07bcbff077a05a482a84f1004e019447182e31f823efc4268867111e21f445c8cc304b218945ff863920aa238c17185730192245c09f8187128102862018405014203da4a0d2d722aa250405048a797fe18ac82a84f100ca238c17188a71b81376e7cf92d69b833b2448b4ba98c4a28621fec3bd186e0b8c18a80c721dd042e5ff905507a200cc3b182e31b82042c58f874907fa20c4019911117510ff63b1806511c60ef41718ab707d64b5c8aa825507f9042e6e0810b17fe415439f83d110621e0c6ed4dc182162ffc1de905509e2019461b82e306c6245c5df83bb1b8637044bf8dc482172ffc1de905509e20f4434480330ec601944718c3705c6042c4a4836318822efc18a83bb050e15cc5fd88631432229a085c3d1106215a477b86670b9a300c352810b19053bde1e8868900661d8c77b8bff20aa13c403288e3186e0b8c1b18c41177e0eec1438bfb10c6152c50e88a69def2c1c2a58afa9d7b2ba43128b02969b28c44f98b4c87fb21b44718a3113e62c1c55b8ead027204ec73183fd0e8e1de25d4cba9160d376e6ed88178f9a205a6edc76311c60b8c55b891707d61ab475e92d697cf1afc3c187369753421457d48a78bfe38c40dc920087a32ffc1e8905509e2019461b82e3114e187c3158a2513ce2f9c5d4828710c637144bf8ddb04aa38c25f3c0330ec60d8c70848a780661d8c708836300660f445ff8b010c6a278c1de905509e2019461b8ba9050e217c444886711461d8c70888e326621c0c0f443d180661d8c61b8bff07a22c1c7ec905487a300cc3b1806517fe41547e0861f09e238443158a2513ce218c61b83bd05c60d8c6208dc107a11d8e3b18be717fe415405c88e3189e1cfc4534ec9850e43ec7bf48a78f8a2cd441690c9191e1e0c40f83e903464b5c12487392556146478a8f1a8ec7313c48e87630fda229c6ef4c4f923a1d8c6278b0b1c9f18945784c4f923a1fb459a8b52923b1d8c0198c37077a0b8c88b85570bd616040638315123a1f247a24be797ce3c8c3b18be7189e2cd43f685eb16a5313e3f685f11bbd2f9e5f38763189e34f40234be78ec630dc5ff83bd0fda0b8c5f3942d0fce0d4c82a8ba9062a1cfc0eb80c70dbe1ef42c0911718f320e45a94be78ec630dc5ff87b70f8a2aec82a873f137f1b7c4dec1d720ed250603b813e8ec7238c17183f122aa250436589bf0ec6445c3578f9d15c91d8e1718bff16aa238c1f889410d9626fc61b89b922aa05842788f6f0ffe0194184837f0ec617dc4de89c717f61a2479349bd87e2238c5ff8b5512821b2c05c876305c6155c77b91550266185c39f92d7049230dc1de89bd0bd624763f3858106a624724dec6cb0f6e1f243e3873706fa198c2f5824713791d8e5ff8b550e7e238c1f892d70492250436580b922aa2f9c3b187b70f721cdc39d878513d230f62f5857e97cf1b2c61b82e31f8a0a623b1c8710ec62f1e41c8bc68ec71ffc3f68e171b8e3dec6ea89af11b225045ff88e307e245540b08b5509e24b5c1718f6f00ca30dc1de8e5306a62efc5d48dc10bb6217c0dc8762937f15a43178625222e30dc14c8fcd160125065ff88e307e245540b08b5509e20b8c7b78065186e0ef44df8bbf062a219c4ba874f128215cc8d0494197fe2d5417188e307e23dbc278806522aa058461b89bf177e219c4ba874f17524b5c38c88a3037207a4115805b128218ee5ff88e307e245540b08b5509e20b8c00289170d1217fc31d49bf86a60d844df8c3d14fa3b245f34c3d97fe2d5439f89bf06aa0d4c1718c37077a1fb41bf8fcd187a2aac5598ab11ca617ac30f87b9155e393c2c04c3d98f21f24729823d16a526fe3f685690c5e26fc7e68b93a22e2d4a4dfc36117ce3fd45414065937e29a40328a711c362cd430f8a5c80cb019452889bf14d2025c04a8c37077a0fc421588ed17963fcc51e8ff7018e2e4c61e8a449fef354c52a8c3f0d6a29746f48a589fe70fc403a807300e2014c04a804f00a20ef44dc836114c22ea40eb8c6d19522d927ecc6d118813f163578f9d8bfe245a4dfc053009e01cc03a805100e226fc747c6fb1a5d26fe0328a51186e2ffc1de82e306fe26fc52c855720aa1cfc727858508e227fa727c0c70632075c36f86e50d7e495a4ffc701149926fe30f8a5d137e152c52a806514a230dc1de82e306c6444c18a49bf97fe415417189170d5a1cfc1b18c371d1e2ea2032c5690c4a2964032911714d101963128a590c5e297461b83bd05c601942a1857314aa0c5401783591489019617183bd0c4a2ffc82a873f14b218bc52e8c3717a6245c03280c9062a) (ReplayFast.packedGroup 6 0x2904969807514da0f141aa9419187240b203ac04f017629a2012c7750f2a0094355863d0b6a2f5c40140738f7a297c038c1c70dbd013e02789fe80a7179484840518b0a11cc2358d7d065d013e19a809514ba08a419a809514ba030470d807500e601c4029804f00a226544a8861b14a23a3c0498a3d0ac63a4c2da85cf01322952114c8891dba1f5c52885b50b7e1bec8538e9314c1030611a8a45111201d4039807100a6013c02883f7227223c44768c2b17963b746318a5114ca07647474095846a2914444853d012a29b441b80c114e20fdc89c88ed0df62f2c5308c631cee2992060c093147a14f404a8a6d106e08d4444807500e601c4029804f00a21ffc18e941f1ac2025c1f48419148219b45248e35227206545b288ed1a1a1adc1149326812b22240498a3d012a23c447688d918562f2c3eb85b5018229c441889759ac224fe33686a081831bec5308235148a024c51e83f718c6201453286ef0ea61afc6d480c0812f20c447a8d630f122fb204ac235148a222404b8095085a382c1f483f7149229c44188d63213d22b647f8584866b0cd44568a711c3629243e58a550a9608d452282e911120fac89c88f111b235bc479c6eb118922b619a8a49046a29144448401227223c447688d9179635bc3778b56866b222404b8095066a22b447989ff0b6a024c51e8235148a222446686fb14c2422452885c514ba42a40ed8a6d148215dc81648f391e210b2456c88913c244e219ac235148a0cd41fb85b500ea01cc0388053009e014453887cb14aa16ec2e08a51149a42247474335866a2654479484b828e01ba19ac8f912a2212c5388e1b0f96295419a8099138a29b445689fe8133297431f8098915b01d4039807100a6013c0288e8f0f6e312c3128a50866b152c11a8a45012628f403a807300e2014c0278051115a0b8419a8a4119fe29340ed8e8e915b1bec530888900ea01cc0388053009e01443a98b6509721f5a425c23507ee291233dc7b90bca43bc06f90f0846b212c5208889115a1f5c4cb8859283208d453683af1f5219ea456c093147a22b452a85c1149a012c2dd8a510b6a19ec37d8c7314c122b63e7867b1112024c51e836f01fe0bfc52f8e831dae18f4333866514e2005440483e91cf644e233dc093147a297445685b50b9217142df8a4d14a229541b785550cf522b64258a411112024c51e8097012a1f5c49f8997115a216452a9419085a0ec41f48a4912830bf4743493f91122caa425c093147a0da442548f391121f5a456c63f0c8a386a453c36916d92256366924891130d8c520835d148a0d4c425c093147a1bec53087e99d2e3c048e546cd9a4a07b40ab463b8f9e2f3a242c0db08c6357a049cf31012602ec536436d8c7a3aba11ac3c52831024e049835306b629143e48dad0d99024e2428a410456024ca0c9139075e0edc1f48a4905ee08d452283f714e21f148178b35105a208440f8dd1189108d617b8ca11f7a071c111808f0582132a049c485148208ac04b809311e223b447988ad1796254438286ff149a2984092863b1a7a29c41b68bf903ae2914108823486db01c4039805100ea013c029822b18da2d941b68c63148918ee3f6863b0bce00cc5a9436d8f920db44c48bf8890b01c4039805100ea013c02984850dfe34ba242c3c506c2506447888cd0fda08ac24286cd8e0a2932242c125090a2e4a35dc4630afd18ee2da8a5d14e202643228deb14a9126677d875b0dba487427a92fc8837118c2c1440394422e9450e43fd829e198c30943658d7e126212ccb150b8a2bc2023c0471639076635f8e98808f106c021c0431072011c3f4804281571b7c0f781f91375010e02180bb2009010e02380ab01762ca4021887106f61f9c3db87b90f922aec1238ae11fe22a941e2835505c237f42bf858124ae031c37e8c47163a1cfc5b44043808602ec6ef4043808e02ac2ab858100864abc26a84dd016702ec7d7934101aa0f8460e806f05b64c32021c0ab0aae1604023837b26821f9c60e87b70f7634c4031901501aa010c135815122de0eb2055c5eb1129028691a8c3280cb042c05580650ec63aa2001c02910ce25d442f81d91d66032448b800303bd0196085876301562c9c184822b04b20194918836480cb0964115810b01560284014806511c62ffc1de82e3162a187c82a828709e22134764888f122e0ff4059800703724cba1ddc70715c10e36228858684b3042c0558763164e30dc1849231077502ae2018259186e0c249d28e21000a02ac1c6440384b230dc115840306c60eea201cbff20aa13c4050802900ca0b8c764891707e20ff605088e325ae45540dc85ff016509665ff876320aa13c405082870052019447182e314620fc496b915503720584433884d10be25d449f8259122e17fc75980b3045618ea12cc2870d9a1c643a741878cd20052059c0a117fe415414383bd09e2019401488671172218c450884d111e238c17181e9191a0964059813f00ee061c6ed438d87760d961718065014200a45ff83bd20aa13c476489170a820a1c3448c37062a15cc5fd838d07fa2862055c0a117fe415414383bd09e200a403288e3186e0b8c50083f106ca455418a83bb1b8a1aec2b980aa871b02845ff9055050e13c40148065114e280a026c01f009903de093812b0bde00da055c5ff17f5028661b82e3077a))) (q (q (ReplayFast.packedGroup 6 0x244645403d903e341c8b1864c8077092c32640399462059451c805d143a1f2c048803906a60d741b38a0d140a444417f8a5f007500e65188165147200f451286fb14520db401c8a0d063a017450e836f0ac200ee85882348073262c5ae803b00720ccc3808703067a285450281db141100f6518805d143a059451c87cb012200ec01c803d0cce444404b8a0d14220fac69d832f11b628d44af90231c6a1dd451686b70df10cbe01c8a3100760cfc46f899711b223c459e83b70b6a4124214416582ca28341978a2506ba00ec0b28a0d00720d641fb833e86b300f401d86fb1452236c46f895f132e30b43eb8a2d0e0217143a986bf142a312c50c432f82ca2834048803b007200f419787010e061bec50a8a051452012c1ac83f7067e236c46c895f135e30b451687531a3a1e8a1acca0d06a60d647168a08865f14f411a4165846a017450e80ff0bba0cbc2cd8703140a2d140d7816500290cbe02e8a1d065e297c18e859d8f9e0dbc17f432f80ba28742ee87031f8e28120b2c703089a2812048c16514120244518832f146a1bec51487010e06285450287651c89100e3608d28865f024451886fb065e28642018a290b3a283404887ed10760594504805d143a02445188703140a18ee1b4863a8b3b0cbc50c809114621fb40b28a0900ba287401d8039007a1c043818403142a281451c883b07ee175469d88db11b2257c4d78c2d191228b431e86bf1b364e32201c0330c4a2882197c09114621fb40b28a0900ba287401d8039214e100c37d8a29065e262c5ae859d141a34ec65183f7142228e43e592950e0223fc50a85db8b9e3e1a2cec09114621bec51481651412229c18e440394620d4c1b3835d140a283431d855b1d5e205441d432f812228c402e90a70fae1c042da8e93142905960b28a39006628844188829065e28921b6c6fb145201743eb8edd0b6a172450c9137142905960488a3100ba287401d803d02ca28941b68837146a100c5168c2d0eee256c4af80651362284440282fd0e060fa47438a048807024451883630df628a435f805d143a28d4201898d00ca284468b8d37144215545d44403812228c437d8a290ea61afc02e8a1d0fae16d438087030f5e1b7c50a8a0503de14f42328a5f21c6041449d859b00290db60b28a25007a00ec0488a3106c61bec5148a0d0bb6235c46d8c3712be30b451686bf0ea620dc36f89bd1469059601e803b012228c41b186fb14521ffc344883b02ca28342ed82e111ae236c61b895f185a36845164165812228c437d8a2900ba28743e781651432429c1b68a2d18e21ebc23580da86db017450e803b007a30b44af89b106da36920b2c7ff01221a2401e803b14620d8c37d8a2910761d9402e8a1d1dba26344c98c3712be30b451686bf02ca0c763818a0482cb1f3c1b782ff0dbe297c0eb8d3718822842048c0911452017450e87c70dfa1bfc0b2409188060c7404880bb0ffe017450e87c7007600f49f781e101ca16746168a2d0ea61ebc63689a10d7e1cdc39d8785087e27a42ae903a8b3b017450e87c727de28945028a0906c228d44b088df0bb618bc6778a18880720b451c4335a052445a18ec05d18f62872048c05d10e2287202ec31d14720174416809082cb28548c08a0481230244510854b007200f402e81650b2e24d446f831d14721f1419a8a050e0a456c50a43358fc60d4c7f18cb50bb6282202ec31d14720244510854b007200f45188701142a0cd451a879500ba3cdc2cb91270b7618f45128df71431017651886fb14520244510831d14721c0c5028335146a1e542ce8753145a1adc3b3854b125a25fc16f805d14120b8450687cd080501760fd837500b91e56418861f1449167619a8a350df628a43818a050e0228540488a210c4a28646258f2f08e2158c35687b703f62824201854b1e6e16d42bf44038122288419a8a35063a28e42a5803b007a24b4498891700ca257c1708a110df228343ba8ce8866b1bec514831d271628e218ec0911442152c01d8039007a193c2cb893111f2257c4ca8c2d145a0c7451887010e061bec50a8a0514521afc3a98c0d1896282450c836320490c760488a21063a289405d832f8c3e28d218ec03d012228842a580390c9e165c49789af0b12100c01e803b012228842a580390c9e165c498895f185a28b43ba831d14521bfc7e68a04863b20e435f87530f5e1e8c29a89e90e690596327863f00862cd4512409182ca28c40488a250b7e00cc51c803d007219142ca88f9132a1bec514803b1262257c6168a2d0ea61afc3818a05181a123450442358e022852048c165146200cc51c8589007600e401e831d143216ec2a18091207e1c0c37d8931140a28a44af8c2d145a1d4c35f8c0d04690c760b28a310e02285472086fb145108d61b18a0882cb08d488b8de9018e178c2ab80bb02ca20e451a83530fc21f2450692491412176c5f8902c846b445c0198a39144a08d449789af1f0232445064235806628e45128645222e00e401e85970f663e045068a39007600e464483f724b108a6175859c829b2aac2dd8aac8287021c0a480c4818346b456985c715c502666d88a9a812b09ac131814d0286134c037409381160234265842080eb02ec583404f8126294403a8a6d009e29a488b862514b1024e0278a690bd6024c51e837b1ca61ee43e48ff1148a) (ReplayFast.packedGroup 6 0xe441f42938072013c5a5428f8072013c4374285809e00e4435426d8072013c42742478072013c432407d8072013c03e423f809e213211ec04f10cd016e027805a844f013c43141f3809e210a059c04f10bd02ae02780390799018e3e3823d0f8a1f243dd87b90f6e018c6f493c30bc602ac895925702a202cc022829f053a0a4c1d281f3060202dc89781d483e74f0c7da8f5524d6054c2318d6681671f1c11e8063278602ac89585e31bd202cc7da8125824a359a059c16f0f720c048788f1f016d02ae03187c7047a178c9e187b70166338c180847318da02ac69989a107f902ce7e687c7047a178c9e193410e12101c744406380c633743e487c7047a018c12380b283e3035406240b38f721f1c11e80630bce160405984530f8a1eec05d81e101ca0a141be815122de2f7a059c06301661f1c11e85e71f7201b43dc857f0b0244ac2319257016e3e9412f81f10e3902ce3e3823d00c6114c2f38fb90f8a1f243dc824703c24974059828f0afd02ce3e3823d0bce1f143e487bb0f6e023c2998061044e3e647e780b30966118c0a9825f195a49aa059c533091e147c0a987a7053a49aa031c0b304da1da413680b30f6e1b7c0f980630f8e08f43dc823f225611ac05b8f5684db018c05987c7047a1ee4136823f225611cc4948f5684db018c3e3823d0f7209b489585eb00890a3e6a58f0284db1f1c11e87b9187908fe3db86dc80c702cc3e3823d0f761ee43db87531df208fc69880631e061354037826d01c607d40a1814913ba2f8a136c7c7047a02cc3dc87530f6e08fc0318f0309aa34c477c860d00de1f140ff813121ae052c6939266847f02cc3a98ef90f8a1eec0fc81fd051e07cc14d8b611eb204c60f080e481671f1c11e87c50f921edc13684350f0a11dc03687590a7e02cc8ed873b01ca48749a2828d047e00dc09881e0847f1eb43ed823e816709b421a837d0f761ee439880b302a22dec1d640b384da10d474d84dd0f0a11dc036853f0eb21f1c11e87c50f72039425785830cca02cc0f046658f8e3ebc11e44af8f8a1eec3ec87dd0f5a0b6c14a82970652078223bc26d086a0df43e3823d247a135486c891c886b09b43e3823d0f721edc14284771e06184439a9075111210d223bc7b704da11dc89a87c7047a037c48e44778f6e1d644d587371b0e11da142c7c7047a1eec3dc87b723ae44d40a5861716fa05dc48e426d850a09b41b842858f8e50ca136c0bb14a6013c01c87c50086191470e87c7047a03cc3e487bb0f7202e46b3822b23ea26bc4d6895717fe17ac874837b19ae1fc407286350c660ebc8ba857f08a23e543698f0303ae00a4142808f10be10849a2823f05b609bc0da921b19324ba2079c7c901e6082605d8ab881e71f243b18ab1095e1f8c3b187c70f723c0c332820904da03cc1be87bb0e6245bc46d926d01c9236e10487c904da1f1c5568ab30eea1d8c55887c50086329437e8aa9135a019466e8a8e84db237c104866501e61edc39a84d509ba09b40378ebb01aa2472136c04f00721f24332820901e61edc46f873509ba1cdc3f18ab30d5e1f1402187630f8e2ab44e7815b122a039446d874b0e9a217c13681b5193224740718a8f1876231499f491d8f7240e42c085e71d3509b6034826d029228cc5f149158f761edc676826b13ba03640a148df8fc61f24104866501e61f1402187630f8e38043dc873f183a3c0c46d80e50296284a46dc7c90f8a010c3b187c71c02316a3f1c665041203cc3dc87b70f0a1f8c95d93792726136c3ab86170c2224a40a58045207210d42f38889803e2eda3f1c7c90ec612bc55842098f921d8c55887b70fc62ad43a98209257612be30f8aae84131f243f18ab50ea61ebc332845315521d8c55887c7155a1f1402184af0b7a2abc4cc8d350eea0822257c7c90cca1f8c55a87af08d611cc3a98c6d0ec61f1c3dc8f03095e18363dd87b91c0e07e40f789dd0c1a01bc06c80c48fc7013c3e4876315621f1c556866508a62aa42de84870f8a010c70089cf0f761ee43db86b70eee50544d789ad0e0a24bc4ae8bff10da29dc0098c210df218cc5318aaf151e247431a801710ce016c45c8915055a1c9c63284bf0a023c0a3b1c6650f721d8c05087630cca178c3dc80f3246e30723b1c7090f9219943db8aa90ec602ac9dc47958f8a1f243dd829b1ab90ff63dc87b70a361cdc1be83fd1e3e403a3b1c7c915521f249be44078f92101c1be471d8f8a1f243dd87b7084245b47eb47099f9a0492332c7c9222e2abc3128aaa895f1f2453b84531a81106e0218c3b1a3e039420d8db9151e1d8c4d68b8c883729d43b193728813148434344078be220e43e380bb166a1dd473c81af27ca1a943e885f1006e06bc02187bb0c7a198c0d181a1033a04a45ef8d1f01ca20344d788d92536101c3a98728880f1bf49ac42f380720bca1efc7091d2a2a121b6c7cd0f06295c257882286b32b2c5448fed156d0cf690b8aca865f2c9c5658b19156e0c76357828a85ff1cf428c8b7884f72b2c560892b157d08d66cb92948257034c9a7812a8163013c01c88e305d22d5c51b84011cd2101c204850b1c7a01f405880ad1172245c6c2838f04f61c720c3c70314ed024617d87c10bd202420b2c1a30d0d0246070841a80bb19940c3400f8bca20ac5b79059249215fc91b800f07bd00e602e8a1d0072)) (q (ReplayFast.packedGroup 6 0x16ec61880e70a7a17bc1b38f9b207e18f423d84bb02221a8a100d06f104505be17b832b06520804120809302de006c00e80d280eb17c454080750dfe2c0a03aca4d00ea20b4021407594ae17c45408075161203cc5148f7b14a22a6252bca4d00ea31e20e8c6c303a126864d092bc94a3278c5578c350422096a2f8ca0500ea03cc82685f116a501d63e98074949b03cc5268ad50e0a294252ac0f31ab529466ad8a80949b03cc72a4a498d0a0c0a522c08f011619fa520c28f115322a410c4a3d8ed61ff2498c253049e24c251cc0db020a128a51bc4711b123a4a514c5eb06f228a251ac0f32051243e48780b294672b5431f8ad6823f11c460f8f751b12047c2c34a3182ae1612475c67911d50d5e2aa835683a31b048fd81d0945b0bd47f24085810a1602514c0e11fe240cc0ab4a25a38a4c92510c46b06052876079867f002a47247254a1981c20dd42f4804b266642640964a158ed64bfa509c7c10d992846070837503f632e2507cf7327e6302c29f437388e60dca506c07d11860b52504c0f3178d281607992d494073ffc6679010940301a43ce8295173927fe9a78128860f105418349e18f9e036c3e149bd9eee1b8a4dbc70314f50f3e97d8aa4850310b414083ce935717a42c34983a6463eaa4a9c1531e2d1db617e89ab00291d9e0fd836913050dce3b386e482473e945fa406381160544031801f136e048c17b8952824726dc031801f02a2155c0918ea117c63c5c26889bd216a1db2091c9b700c6007c0a8855702463c5c2bf41238bd626dc091815101160dcc5f149b780c6155c26e8ea08247018c00f81510116048c17e89ab881a41f24a9c9ab20f9048e0198eb5136e018c0a88557024618f45f141238246273c05c8952939f2a8c8188afd16522c4c4038bcd0919254e0918e0912a647d474f91731549254e4d78c2b0fae16d435d915682472c9c3e28b2526364a249538c4280c705445f180630606155c0d181a112a63a82031c30302a2155c78e81a3075a40840e9812300c61f0a091c55706063c740d18151075a40840e981cd0f8600cc2ab8151225615fc2c286730342068c09183470fa126ee5928c8d163126de0a8808d0aae26dc4e7830313760eb43db8be31d4206844a984e1204213dc0e486de92a705441d38fcf09aa499c4a9806e939f273c3a98d30939f11ac360801f136e0544045907d05ee397c5f189bd803e022c2ab826f1d42161480384d1216a29aa4ddcfb1207640824dbc1511357068c5f1486781fe4e2484947df810e054c30b47c9867a22ea081c10301891f1e3a4874701651f165888afb227e18fc0198b068f2b18243f18621044d1da67088b248e83005403f82c319e9114e9a785ac845306ac0d487df0165042697a8639016503ce031810901762d4c05d876902122c4c3a080631612152c3e280430f9240c46428adf01e632444d7879508a608a23b4c7410212018c07987c500861f1c4f38b010a960fdc3b4879508362a6a3f5c0bb16a51f1e3b4861f0f2a17ac3e2806301e6010c3dc89e315324b4c46f47958bd62e9a3b4c1090176018c5a947418f8e02ec03181091b8d1c3628a8e748d4b2f0c56a43c387864c1a33ac74115a5106e1aa884511b20832084c7090211080e14e80b282133f342f8810906f2431a0ffc285016505960d3842c821304246b3412595fa40c45848adf1ffa2bba084c839017600dc2f8812500c603cc3e287c70f921edc3f5835302122e6c5ce8c6d0dbe10c439f81651a3e07fc9d74165836202ec2f8812500c61f143e387c90f76080c09489b7200601840b24203803e1f1c3e487bb0cea022c6e4913083ff080c170804301ca493c62788d7135a308c623870d004e219a084c5f110721fac1a98063017604943e487bb134207fc39f87670212389c0638db5075630ec9d7924f188e080a0ffc839024a1edc36e841b052a3dcc0ff853b003e11d2084c5f1107200dc3e387c918661da40d881ff025204240d086a4883720e45a189a10be21fac1a980bb024a1f143e487b70dba1e9423a8775003e07fc3ca841b275d04963dc87b70bc60494050867b0dba3c7c2358834824b3f34092499993be2bf446f8a9684532c6c5848aa30d5e152c845404f8d5e402201cc0390451000e01c804f000526560278b4c9313013c7644961809e37124a5c039009e440a49ac039009e414a182c04f00720c12498c04f00723caa48ec04f0072439a12dc039009e096a48ac04f00723762482c039009e434a0efc04f0072077a240c039009e120242ac04f0072215222bc039009e115a46fc039009e3b8246dc039009e283a0aec039009e0572444c04f24351b5602786d48243013c090487580723262437c039009e252a435c0391209219e0278b4e841b00e4027820c90cb00e489248638072013c834485f8072013c981484f80723fea426c04f007221d237bc039009e1bda424c039009e398a422c04f007231a2421c039009e410209ac04f007204d2420c04f21350f3e02783ce907f00e40278e468fc700e471847dd8072379a3edc04f00723f2a22ec04f08b91f660278fba8ec700e4784473180723aca38ec04f1d7d199602780391d9d183601c804f1da1160e02780391cc112be0278bfa88ef00e40278e3c886b00e40278f5c801b00e40064407807221221fec03910810f3601c8844853b) (ReplayFast.packedGroup 6 0x19345798ac306c60ec4246899710b2109c16787aa93071f3451d9367060d0f464c68c3700ea2c1c62081d70d120f44584898b18fa2bcc5e785bf0b1e30c403a8b070e021bec56a8b0313063cba5e7c68900ea2c1c4148b09091a0f444c64b61881e1f3417e8789189227740ce8b60978714b456a484780ea2c1c4f187d70b8e2b5429e8de30926211c5858bc3002a11345578bc79296233446c902d0ade08325e1c5d9176319a40d786a2908f14f441886671ac2211c0d78014974f01d45838ba717522a0402583751c5a2eb637d8b02975301d47584ba780ea2c1c3e7836b179e2df25c3c70115a92e065b78b0296fb1c0c5404b6f80ea1bec5834a218fae262c60b863703fd20e63618c2e8e17055c2bf858108da0364037408582ae02121bdca211701082610485eb01e60dec3f34209955612b4104437b81762ae441c837b15662dbc385437b8bd64d041bd8a77186614b46a0483981762ae42568aab0bd62abc07987e110722dee30f8ab08e172aa405d8ab9095a2aac502870a96df12b455580f30bce41349ef452d8bd214b25b6c4731dfd2da675c93748fef104c20880150f121d545b48b870a321fdc39c4b698eaa1edc39b87f787261fda5b0c2911a5a0d425abc7cb1e9a358c00a864d21651f963f28aec969f2ec43f14b4d969a18a431289db03e52d364f18ae50c6e07ca0bfc99710b2262c5ae83f502fe10a20c0c427030210ba4c4cae50c7218dc5ff89e3122e26243f84a638e0e2c0a4a4ca63050a265c42c898b179613c43a4862513c618e411f8897095a25244a187ef180e241432d8f9b269a10a4154c2a9085d298e53186250c72278c3e34a6393b6298c5724677932e21644c58bcb0dee02cc0f98805123a224c33b4b4b9e42448a229c7b70d861b042294b4386ba0b844c68c37062a265c42c898b16ba13bc99c8227014a3d4a59bc35d07ee1a4c6f88c888d2726bc4da8c2b10b21f5c349842896570204226801494e303747908b9c94db42c4468c59d14bd1ff637d93b28f5314f441b85ef0d56069c0d88be10f521ff416788d094d7173c89b413d85ce04f2534c26b1b4637b47364a65977636fa531c62b0f8d29861fb88df0836031c2a0858084b70fdc12d4a5da1d63ecc14245d7975a2cd402185b50bae34d45714a59879a244a19dc0a50675295e0368c52825f06bc07d812e94ab03cc5d644ad895a294e0798d0094a304fc445829291a703cc95244ad8ad212b2092c4c70982093c101409d813a03cc8c081248f331e640d6409d813a294a3ccc247112d1c260d1807e824b451404ec79914a22ca4469809d0e12445c092470994121c22528c709013a2b7c41c8fe32759287e0a380c48e1303cc3848ab91ef62e4a384c79911a62c4c5948afd013a2b7c1fb8709151628148e88c8491a721c45458709a7d602767668799165203cc55c85f323024a946d68a8b15460d4c108870905c22c4c5018b0911a602723ccc0f30f32460489d411f8bce047a50ed1cb0945235625a88d519451e663cc93ae8abf1b042af87cb2529266e3608d1290330be4675466191660a4a19ac661066a20b470b475982e244621ffc0c90196080a19ac75907fe039401980f3066a07821ffc0f3222e3dec1ff4759940a445a1ffc033008638041fb80f3222e0ffc52885570c7a1ddc43089ad258644f45148e0101e602648238e5306f628721ffc5570c7a3c3c1ff466181e618f43308a51191e385c40c80e5222e1f842f3875890331984528863d191e385c021837f07e2266c700881905d21dd48ea9117135a155c688499b8c7a323c6079422903318f43308a51191e385c0798819143e287240cce01076e266c6b882cf11ae1e945ff873f19ad198631e8a551c86295c70b8a591032039470082e9076e01d450e835b0d6e35c446b88e307121814330481981e6206252cc3e91c95295e52a8a1d01e600cc02187e1222e179c3829310943f287c88b4a1d9506287453f4a51961e2be450ec6450c7e010c01980749033208440e84130f1228723acc0630aae435c787837d0eb2098c98488190e723d646c39164949b0774189457b8af61b82296c4711a1e312a19fc70304690c163de8580848b0dbc8fd834c846b08d42df8a830b6a2cdc3e98b2d1e822d42121c3f1201108d63e98b2d166e16d489b84428103012c1b7823500de02042318243043a47ec8a9424384860a54122423588da14b425e416f9c1a277433f8197025d04260848b0b00ea2c1c1b387d713162d745e583fb100e06340b78211067d05be03a8b0706ce1f5c4cb885916160fec4f1898b179636040188429076e2b0c1d78c2b108a2a64579822b155e0bdc2ad836b20ba0ca401681f502dd042603a8b0706ce1f5c3448b0b13162f2c579810921a22132084c075160e0d9c3eb8b0b13162f2c4f18c891baa201c4019063155e2b0c3ba82850f9e0c1454c863707d22c2c03a8b070fae26345ff89e30dee04241e38b03133e1d2458286bf04690c163eb898d17fe18e41828b548be30f1c81b899e865740944c58bcb1b0226345ff86390a8616ec60b8c2b10aa2d541fc8304822320dc58481110e122c1c29e85ef06de012c6f1844d168a06c40d780150a3e4f040378df50df63af2088cae50e122c1c07380ff15e630c42dd811115020dbc6f18ddd08f62a641b1903e82231c245838ae515e6)))) (q (q (ReplayFast.packedGroup 6 0x375401889b5153221644a387a8908f01d43eb8b06882b01d45838b8700ea2c1c41884150cd910263918b090d22199c58580250c7a10245578c35191226b44da8bff10b2211c1e28a9914762e9c56a48478fe2109c39f82cf0d331e9434c87a6881310244238ac30062156c54c484780ba102417e80ff00ea2c1c4f28b7c90270bf426587598eb20eb2391d41f153216960188411a1522b0a204c40900ea2c1c2d2881508222b5420ac53d1ac22df2208c075160e009420485a5102a199c5798a6300ea2c1c20a8aaf06ba104456182bd1b1a2b542e087a50e7e1d943918b088b4b1024163808f03461a1c2d28ac3069e00c482e8a988b4b01d45838b8707d22c2c31e84090346023c34390a9100e26b45ff8b09057a009429e87a70e7e2d545d38a9888130fa431e866d00ba2c2c5c08c1907a100962908a5b004a212a1e4ca9900622b0a012c42f00ea2c1c40987750c7a1a244f180251586200c6d789af136a30ac42c840916121a441e483b719f2109c39f86d709e20b3c2578923229a2b52204c025158600c41d1d41f153100962048c35004a18f43ba880b135e30ac423402590261024557863d0eea30d440589ad17fe148403a8b0706ba1ffc3c882bf058a01d458386fb0e022c0c56a90a9229a2c2439f8c3316aa2a64012816d0745102603a8b070ffe14843ba863d05fa1a4440189af18561f5c2da88471cf21e4437d870108122c0c56a89e51bf214f42d2810508ca12ca423c075160e1bec581878700ba0f42409c81316161dd431e8075160e200c4d78c2b175a01d4583883716121a441e885890e021c0c56a8a8114d62b945d388471531296e1658a5a8a9f153c48b4a5180da01ac2f286a309e643c419081568a374bc428d484b96161e2c33647258a7a1e8a267c2af0d7902561348263012a0054267901b10951af639087250d7a13a4282890f099128ee03a8701160d28363a581f2928f01d4583836706ba2a0455782f511291a462178075160e1a441ae8aae91ab07ec40d46918d222dbc58181fb06a60bd440dcb4b27191a4603a8b0706c62a622d1c5e91655163603a8b87160d0ace1598a40896b07ec5a58e9703b510be5d48a8087a301d45838b7d07a201d4583836306ba2a6455783f583f629c48e543d180ea2c1c57987d7204a16d42e08ae51e822b52119cb0b10622d5a116c0eb08b906261fa829282bf1d641d2403187620b8c1bf8075160e0d8c1168b0b1b5e05f46848dd51846029c2148427006224741558877048e251c0af898d053230dc4718659062a19947b581ab1e59057e03a8b07045a2c2c1bf8daf02fa34241d883631baa308c05384290fae1c0c11940a787620b8c47888ef119a238c18a83871ed60ac40c480a702be2942119c075160e08b4585837f1b5e05f46118dd51a120ec41b18031096a08cc4778427123a0aac44888bd05aa01540d6423387620b8c47183871ed60ac40ae417d87620b8c1b189af135a26d446688e310b2310418a83871ed610a427784270466058c152817d1db508b61bf8075160e08b431e83d11602199c3368af30b1a0b645be422d87620b8c1bf8075160e0d8c2178691155e0fac2d1898d1316265c14c817f186e2d7442c8c41045a0c522d1c1a700ea2c1c1b185a28d2310bc0d3837f00ea2c1c1b18983161201944c685a38fae16d425a8b0110621aa429e8b86896b1a441e8442f87620dfc03a8b0706c6206c25a898316120194477842f059e163457985a315ca3b7458088519062444225ac075160e2abc25a88ef00ca2c2441486fb19922c0a2d1caf30f960dfc03a8b0706c6429c2d18b0107a218f440d87d70b6a16b475780e711aa2aba40dc37f131a265c0328859161212d44c18aae8b4701d458383631806039c46a80ff155d163603a8b0706c60a6424687d7160216d42e0883115aa14f442887ab0f1619b42d14299958626340328b09132e21644c58b5d186e0ec403a8b0706c60b8c14c863d1036260c2c68aaf16020fac0bf90610e06190c2778a0d084d230645e82d4903701d4583836315860b8c1d8898d186e0c544cb885913162f2c4718b0b1b5e195c21384291ed6058c3ee80a71ea11636561898d00ca2c2441b863d13162d7403a8b0706c6260c71a8aaf160a328c35b858d264d0a66561898d00ca2c2403a8b0706c60b8c1d88c37062a31044cb885913162d745e589e307a237545808b0b106e38d414c8b05155e15346b78ca3096a06dc0758163269a101c44b43d1958601d4583881b15e60f44246898d131601945e58b091baa0a64585481b80ea2c1c1b1858910361f5c76e85c915ca21d656a85550df63784581481b80ea2c1c56183b106c60b8c4c6898b132e30dc0328bcb16ba21646208315161237546268b0b05322abc1f5822d9ade328c2778427045a0a9c05280f105aa230444343d180ea2c1c34483b1155e0fac174835d13c62bcc19f848d131a262c4cb8c3716ba31f442c8c411ade13bc21381d7040e06dc11682a7059e2a0416a82cd117a21d43524299958620a403a8b070f9a092c4c18e710c9a2c04579881b103e1e0c3c48c49160a27740cb86b714762a6417183630762123484e898d07a22b9461b8917090e0c542a08ad5018e17a44f88f87053128ee3e681ca903720a440d90c31531206e4c183070a26206c1f48075160e20a47388b010496) (q (ReplayFast.packedGroup 6 0x21646518387071210a42138277015a08a221ac7cd06d6474c2b08d05017e034c50e40359afa1dbc01a431f8f7e0bec18f8d54886733f45854021877e2a645858829004100960d4802508511046070918e8217042c0ab43bf82222c241df8b0a87db1b045fb43d1948a4e821e4ca5909910efe01890ad15850d7e3c188290eaa32c43fb881f216a0f643db8b8b18a10be617383cc82230be403a8b0700062c045b78b0306be12340888af3214e17246f08ad486bf2dbc58182f900ea2c1c4c68bff16aa1cfc3808bc285f31fb40018b52815702ac3248292815726344c58bff179602ac40142a9967e4d3a133c5e90821079e3a483bf133d063e52f826b1779044603a8b070d221f5a085c10b160a06d40018b0100ea2c1c4f185410aaa429c19f811116121a443eb898d13162ffc63e86350c66063c2c8858f04ce1fc45aa83c70166089c45081e705522c0a0f3c95513c61ac448b80af053a10cc3698ba903cd0aa603a8b070006155419f811116121a443eb898d17fe099c5aa8a990fe20ebc3de881903ea15ea133c9e300ea2c1c0018b01036a042c58290a70aaa0cfc0888b090d22063c3eb898b18fa15043de873f190e312c352418f8fae26345ff86430c8e063c3eb899710b2263443686350c661a3c2f880b311620a1413387ef053210b448e8ba10d790a6615b84ce84cf0aa46f8418f8c6a0edc66b8df10c661d241f681f30869044603a8b070006155419f90a702162c1458081111616099c4c5818e84cf000c6e58b00822301d45838111214e446c54c90ad0531044603a8b070006429c580911b091a2a62085c003160201d458381110216429c1af818f8fae12341e48a988217063c08583d10d8e007c17c8ac300622a641338ed486bf262c0c783d10a820d7c54c8031158609ac8b4840f20da2abc58182e11cb10f263e08075160e0d9c3668a8085f335ac408890084cf2044517410b822201d4583869102161f5a088c18f0d8e007c0018b0100ea2c1c2e4833f15aa1554475869d0f1e099c5bc410b961201d45838111175a2c240c783d105f2042c56142f984d641b48b44111931a2ffc0c783d10d8e2dbc581810b158609ac8b48fb10f1a2e645da873709ee01bc39f83c90fe22d541d788191531042e4c68075160e063c0858a990e060be40fa8110831f0f441f486c700062c0403a8b071616063c13586910872162c4c58bcb100a1dd439b87531759162e3488003160201d458387d70b6a172437d8ad51d262c0a204c69100062c0403a8b0708122bca21cc555214e102619f8c1a831f01d45838ac3031e2eb21e8c075160e2eb4363801f031e2b0c6d1926702e234fc28d84730f5d063e0c78b090ea60f440fa92fd08e610e21e8c0311531063e1bf8003160201d4583869107a226343eb870106be16d42df8753031e1ca21e8c06515320d7e03a8b0717521bec3648a8110722c0a0c7c35f15a9062e6d19267033a060e0b8801a8223349454040258316063c7d0400380ea2c1c204856900062abc2c5869116de2c0c0128b0b10621f3404b836d15862c141db811115e60f442dd8997133e21643a48639169a22fc0c1832b8e06290a0c1c58b00ea000c557840916de2c0c08883d10c7215a40128b0b0f9a025c5618b0710620db45828691076e2bcc2dd899f0e922d34449898b18fa2604344934d13863e840c189488223000c557802510a22c2a012cb6f1606162c348807500062abc2048689160e278c380870315aa2a04088802515e60f44195858d0ece2a62012c003155e00942e3c8d11dad04460888b0500062abc01289a3133a30ac5e587a910c20fa407f90191d0d04460018aaf16de2c0c3a986bf0b161a4403a84090ad200943448b0713c610bc6068a9906562bcc3808ad50a7a175408886a08b4b25f47d2458d932e21644c58bcb0b16102431c86910ad22b0c6d783b70b8d162e3918b0882131bfc520400380062a64084941f161104260018a990b1a0fdc03a8b0706ba10242d287d7132e21644c58bcb131a2ffc2b4868913c618e46448c230b8e0f1c0848d830c6e19da084c075160e10242b4835d00062a642d287d7131a2ffc4c58bcb132e21642c683f70c72171c1e38c2319121ffc34489e3021218dc05981f3128622fc32c80770b15171e21487f1084e1b5c5a687dc8b1b163458588310a7a00947a345a5881201d458385c715aa16ec5d38af284670fac1d882e1131a262c61b88e316ba39cc5f48d6f062a11fc1c480c9030a04fc48b888d0a8e0f32001c0030b4a2c22001c031158601d4583835d0812278c00185bb15e62f1c1194003878a0b8403a8b0706ba10242b487d7133e263431c8637186e40b46708573050e000c4c443279f4a11cc37181f5064e28c220ac89f03d1102603a8b0708122e1a208c1570d761c2a1e4c92902ee038c4c383c888132b942f0853d16de2c0c23884bd1752012c540402580ea2c1c31e841516161024208870300491ea603a8b0707a22eb2208c075160e2abc64489af0df630ac1e88b02804b009454c858d15020e8e1b48ddc804b2a042c680250d2201d4583841516161024579868913c60cac57285e10df63d04581402580ea2c1c584802506c60e8a012c0251612211c4c58bcb082a2c2c31e8dd5082100965848075160e1054585840915e6009431e85bb0b822b9456a90a91586) (ReplayFast.packedGroup 6 0x6c0c8818b01e6178c26b86a304823e9427d84f3064109069338da302e219da022c0f31e1e191c19380f3144e0e84362804504821cea022cc1d064e17ac022432781e6012401f8391064e1cac1d4829f187a119c03781771ead0c9e079803f00920e4419385eb06e2098c03784670afd0dc6362873b087e15fa193c0df1ead027e29085150d45018e024803f01e615547878063013e0c9c0a38390864f15542e8857f01e61b1421f843d242a16bc2d4934101be43bc70780fd0a421a0a04fc06301e615547878049007e027c0378d53064e0dc41c8c3030e5e35aa1b8c0f300c6027c0378a270d8a119c2698a490dba12448904327816e289c36284d324f1027e03180f30aaa3c3c2e8803f04c615fc6a983710f7e0c0c21f91da80c715542e88049007e1cac86d83a9183a01160348044809300fc6358157064e0c0c02485d10afe118c235912080930c9c181803f18d6055c0248b47187901261938303009210f4031803f18d6055c2bf85e709350126024872d064e0c0c04f868508c628146b3406387220c9c181803f18d6055c031843d0b09018e024872d064e0e841cb80f3007e31ac0318a09072620b45b8439381e619f4291879b19cd0e461c880df16b50e46024872d064e0c0c17b80f3007e31ac03181570b160274063873f0f7e000c10480f318a205cc1c9851d072220944cc8afe872703cc342857d0fc22954416879b0cfa148a1c8c0f308f610f428e85110afe20941c985b5008636fc6dd858c864f03cc01f8c6b144e191a031c26904c6018c86b80150a320e443ef83a119f5012601f8c6b01e601241938371944e02dc1d64327807e31ac0ab87bf0606090439e42ff816e2f7a024c03f18d6055c07985810b0a179c50d92aa807f162c01f839f01e60e74513804902ae054c05b814703361a9460e873905fe27a42c242ff80c214645c84049807e0e7c0798f0f0aae0e7451386c70336162c3528b7905fe323c030403f8d2200fc193826b130e012473680bb1bd90126193898716d61cfc1d780f31e1e155413586c7003e1a441f4804906e245a43c682ff191d0dc604e83351886010a024c3270d2209ac363801f0b162cd4030804916f10c9e0798647144e0e6c36283270e7a012439d43278c8e055c120c43f1879067e4138900807f1a44001803f013a03cc17b8a2707d2162c0cf87bd02ae15544c383af1f4a0f4c2f6877522021a9404681950826010c40289ad17fe0904190832709ea13cc1c9861f093a0dc42f384b28727178c35142419aca02720cfc0f305ee289c2c58f0f252a346c62e80c5033e1a4c352824104c60e4c4e6424184821ce48478fa48d4b3d2c38946938e6609047d284f50b091a4607985571e1e185c26e86468d1741f488c806902e23bba33bcbd114d119660e687591b65191e0ab85eb1069190e05d809c8b7f155417e8a271e1e04122c5c0f31ef6162a2c6c61f0fe20f1454d458ba22e02ec7fa8b528af7299435a454f817e0d42267c1470755130605d848d94a62e4a21ac1a907f610a2217c02700520c6a204c0cf063103960728aca8543010c5934281898e1304101411185b60a82028c58500a211cc36d92fc80070a0454c800302222c22055c3c506c61f5c4cf86350c66262c6158749179621140f985a707f202aa19dc69310090c5e3a986bf189601d639a8d870f4500c6363904280431174173854e800701d458386fb000600841408a990676262c5e5803115861ffc58184091c2e0c5c40283e9186a0bf403a8b071d0e2df218bc0031602008458184090c8a1ffc70b8075160e0a0454c833b13162f2c2d390d10efe0a3c4428285113a265c42c8b5d131a30dc0188ac306c61dd44008777160a1d9435f873704d6297c69b8aaf05c241446338b7509de08540f48991062d10261408a990676262c5e580311586008440388031b4a0fa461a8775160a0bf493f87550d7e1cdc6a38095074e0ece6db90b4867701d4583836300062c0476e848d0fae2b9457985c910e90a060188ac305ee0c240108075160e0ecc5578c3508121fb41ea82810f2e1044715428180ea2c1c1ae80310042000c58089e315ca3b7c4c589971796216464486310d1e18b41408b36815302a419d440980062d4c03a8b0700420ecc61a911f08110ece21783b303f62e021d9c36b00622b0c17b84ce806301d4583803115320ecc1a9835d06ce2abc540843505ea133e40d8b80886b01d45838031153207ec5d6443385ea35f46658b72884b0fc43ee8425111607cc13b8f66877f0dac17a8d7d19962d7a058cc2305d202c40038476876701d45838003160200c454c802107e20ecc40389af18563b743eb8ae5223e0cfa1d9c075160e000c5808035076600c454c83f10ffe278c70b864b0c921a2c34787d71316265c5e588591a1210b415582930e3a447c572403587e21a4c6f88dd4804300845b78b03077e2a64001803516a50c7e47f86d924c900d6508842e80432dbc58183bf153201d458380031602278c0108ac308660ebc6be84e5086a158457284cf077e2a645b78b03086635f421a80350ede0c7c27b45618f7a11cc45644f78d861edc79091fb06d6287221acb0b077e2a645b78b0300422b0c21980351afa1dbc18f84e5075e01d458380031602278c5b68ae5086a133e557835d1dbe10e617483eb131a262c4cb88e316ba))) (q (q (ReplayFast.packedGroup 6 0x1cd40cc836d0a2e466c66f91ab270106663e58b7f006209a400a8a5f0c9a0662137c03f006609bc0ec8b5886db00cc1b684f30a1e266c26f436d8bba1e9c15c828d05ba012c25d84bd092627a2137c6bf0f061d4c39a8d8704761d4c3c188290f4508ee01f80330ed1074e6a887a68333136428b934f0b65057e3a98be682330dbc025816e822720c41b640c38172163200ec09f081e0bf43e680330226022c08c835117720b041d283ad018605c400e411981fe044c3e68033011e103c40982c521ca025c5224113807e0bf420781190066044c0af809f1c660bf4019840f0232044c0af809f1ec5060e01f8b25163e259c58c415f881e1f341b7903c822741f4089815e8233046401f9057013f103c17e87cd013e0d440c18db303860b04111809f0231060e17e840f0f9a027c1a88183039a0b041cc907c83070bf420783ad02e21f3404f8351006630cc08c819903a6088c326801f038e060c372808d00e616cc2d684a7092d074e04f811902e230cc3e6809705fa103c1a58351011e2ee416482bb14be08ec3d386e509f2074c29f84a523d508ee19189a083a713e4701853e83331f3404b82fd081e0d440cc82230592291487241998f9a0bf420783510d8601c208cc7cd05fa103c1b7834a813f103c17e8033013e1d641d2409f813e103c17e87cd0066044c16290e511ea291408285a10d8234da089d07d04de01a488c409f881e0bf4019811304ca027a089d1310305027e12481990cda439417e8033081e196483380fb0226046404f8014833303fc17e840f00661964833819903a6439411d82fd0066103c32c906706a60de43eb898d131621b463e8dc70eea039c01980031c4614a458785f90d6e1c9a1bcc03f0066384211dc03f0b6a2cb48ab8117146d074e01f82fd0066103c32c906706a6039c31e864d1c2200cc001833f0fae262c63e8e231b8d066601f840f05fa1f340198003164a06640e990e50476060c13281cd0cda19341a89067162646fc57e80e706d60dbc2948cbf1d2108ee20782fd0f9a0de41a8823b20fa0b041d6423b807e0bf43e68379164a08ec6958f6884771f3417e840f06f2074c8728199002a144c1c883a502e230cc11d439183a643940cc80150a261f3417e840f06f2372411d4379881e0bf4019868b007e074c019840f011e204c160906706a6039c872863d164a47ec07f811906022bf47cd8aee83a7066420782fd03a60de41c8904b20f90e46019911900d205c46bf81c286f3103c17e87cd06a21e244ea41d38332103c17e803303a6060e1d281830759074e0cc82c50f1200520d0c2e7050106662078033011a022c1bc81a10332204c872935d0eda010c0e987930dbd0de601f87cd05fa103c1a88b2506f2408410e8f6886f30bf400f87cd081e0d2c1a8808b06de088a1b8c737012a1cd211dc34b06a2088c11d87a6866b034406243278f9a33a2100c8310402025a120c26908163c62104c53d0bde24fa0f8c47b096e11bc85b419f8bd228da0c8c2e90d35062e243854b198904c642480f2807f1304502803e8177019471d403f94a6062c05d803f0261062e95184c08177294c05d8a35172505ae019800281e718743ca409d8e4224c438f4049849e21ba021c1c920fd00fe05d848d01e6012401f8a05147d00fe5028049017602745048335007e03cc36580b90d5e162c104816b0316010c9e683f71922215c30f8c43135e179c319863500060f141e389570aae15fc228846312a61b4c0da80290dfe22220c5d0c910b505ae37e80f2823f198412b40f38fa6047c15092a30fa6047c15080f3017620b404e84ad1a7a356c2f993aa823f190c2c5820907ee05ac4d788cd11b224bc08f818b0322067c1708355177e17ac530419f807e02e439f858b04120fdc07992d50a5a29d464e92cf16e906462c5820907ee05ac4d788d9125e047c0c5803f145202e20c5c4ad0b16082402480f3222e2b944ed8c3112d2083454a88d315a2175c910411f8b1608241fb811f02d712b43ff858b009200fc8e691f514120cd208fc9ad17fe12b42c5820907ee1ffc024803f0fe205ac1e3811f222e4ec457289db15d62b8c8a891af0c52131c8048039044d047e4d68bff0fe20f1c0b583af16aa21b44d7895d0b1608241fb811f05ee3f9a08fc7ff009200fc1bf8c97153e2a7454b89cb0d6e431408f91af152613a424380b302174c7c6164049807e162c10480f3009221c405d902f013a010c05c810b0aaa17440c58a8506b6291c5fe83791539062e438803f205e010c0c586ff24e5062e05d809d0216174401f80490172162c817804310e2387410483f70dfe334440291af138e26bc4d684e91e2a29844ab8bff10da11443f892f50e421b4c0b581b91111042e02480bb013a12b4438916680c74d3c89640498092442488b87ea809303cc024801f0d8211ac51492d51d1501262aa80f31f624d3c02483030aaa07c2024c5d10aaa012405b923f0bb6177a024c55501e63ec201fca53007d011682d80f0807f02ec5c9858b007e01243ba8063008a15042ab810b02ae368c93381710266062c0c8819f16b6010c7c483211c0a12fc77989ac832300fc02281570aae090401f804502ae368c9338171183a17ac01f804502ae499c2ab83211b4605c400d808d13d203cc2c383250fcd062e01f804502ae499c2ab8da302e2) (ReplayFast.packedGroup 6 0x48c454d8a6d09f636c454b81f11e0e272c2b18205152a2a7c2a18da505a6399c4d780e7015e24bc03f8f7c83e329b454b8a9b1b6213ec0258a91079e0fc44d789b3125e254437d8a9d0ac62a546b98ee508f6039c25d8b450a4a36520b7c44d00961f344148f2514da05bc0a1c97b130503362f785e915362a540668aa5006700cc30d8002819b177454b85e9152a150c2f78a9b013216d44e5849f1c4217cc199835302862a7c6d282d31cce31fc4d789b301ce02bc492892f185625447be836d0df618c4244807f15220bbc1fe829d110621dc07780cd068615e4316845e80ff1d9424482df089a0ccc1bf82f3036a01fc36e897d0dbe119485a8bf30086133a03fc76500961edc3608e49048a103403f853303e1050e71081431e0e08163aa86bf12fa42da0a1c7550ffe177454b85e9152a150c2f78a9b013216d454883cf07e226bc6b9892f18563b941b680e70dda1ba435f8efb19aa25f46f981ef040a0b7c5f980d1028505b633b816d0bde17a417f8a9a82db08d4017803d246238842f9816d152211141e783f1000618f435a8cb3152e171c54d4235805e19dc2f98e21089a08ac4d782c318562a6c536823506da1d4c29682ff8c5e2a520b6c02f007a48c433b8e21009617cc1a9816d153629b454b816f0c5e329461f8a950eea0fa417f86c5072233b4001416d805e00f491885f31c4211340258353023a04bc29e8de302da2a5c64d93c1091e145c28e82ff17320fa46c986b521aa000a222c02f006617cc710844d00960d4c22283cf0c7a39ac04c812f0a7a378c64d84bd091e145c65d8f35232611e2222c6771c4208ac2f989af058630ac54d8a6d046a18bc1b68f4115290b0e0b685f31c4200bc1a989af135a26d44928bff10b21c04549804b0bde04bc64d803d0a6217bc710804b0be600bc08e8a970cee0d4c9188e0d068a12ec228848f0a2e0b0c5cc91fb025a031c06a8a950a8616ec2bc42ff8be6036c1a98c6b23f60bfc09642c39522493c1f88cd70e7e1a8c0d387a7059e10aa0b6c5f31c420d4c3808a93009617bc097870d1935047607f859d14be3b5c886805d043e202433882c305961efc06d84450e7900be33b8e210be60d4c54f802f000619f40b687cf01fe167452f8ed70c7a199c02e9231192e087c4048a73100619c41f48a91249e26b416f88e3023a468233ec02f0722000a0b6c02f1c4217cc0b6867d192d05b654b8e210be605b40014685952a1a0e2968a9282db05b4552867d8e022a4c104c44d106208220b6cba5135e1c044978a93009617bc0b6847b1fb505b632787d51b7900be54f86771c4217cc1a98033246200bc33e8f650096378c29e85ef1fd212f432f85170a3e4f0430a86a302da01bc2378f068cfb2a5c27d8a9b282a18bc4d78a9518561c041b68563152500be0178a6d1ec9158e23885e90ac615fa33bcaa306c6129a288c51f13aa1e441658350895716cc28884ab092d19c63e780ff06de0d32330c6c10d86041232cd34f16cd0cd69a783348c8f0ec4901403f807e3cf2321c03f16d117d601f87e48be700fc70445ed807e1f122f5c03f1375179e01f87c88bc700fc43f45df807e219a19ec03f0679176e01f8994865f00fc197427b807e09ea2ebc03f1c31174601f931a8b5f00fc98045a9807e4dd22d0c03f1db1162e01f92888afb00fc9534529807e2cba291c03f2311146e01f91a88a2b00fc74e4513807e455a287c03f197913ee01f8a0689f300fc2fa44e9807e2a2226bc03f1621134e01f89f2898300fc58f44b7807e2ada256c03f1075129e01f8b24893b00fc56e449b807e2bea246c03f1659104e01f8aec87a700fc55043a9807e1f421d0c03f16310e761ae8902873700fc60443978b4e418c1424393a0c604821c8caa30c3e2a6a1b6c7d70df60d8c54e435f9432355a1acc0330c3e000a15aca6d250509be5368d56840303bc2448407110d076650c8ae8822b16042c285cf176d044e30f8ac4807b0764089937b007a00cc08a41d9807e4dec59280330006044c30f8b10833316d408c41158df6285c58d4113833200fc3c1803d022620c47a781150402208c019800315f62c642a586af012a24f41ac41998f0600f408a883110463d8c16c8670822b00fc3c188311e9e044c01e80330006045450580950a7a066457d8b190a961abc0af835883331e0c01e8113106204545058e35012a14f437d87a30f562c6c5638ab30e7e0b3c1ae82b482bf012c2f78fe8823b17fc1c44115906219ac29a86a10d4e1e0c418866b103a1eec3db811326c215940d88115023a320460e8c5106e2136406240959aae020e01f8978807b00f441886bf0f061d4c39a80330f4614d44f4808326a200542099380810700f43c1875302be1afc39a80330402020a01ec19906be057c13487830ea600c435f8735006600f4209801509b2143c3d188111ad6055c5a9403d8f5e06640af87830ea600c435f8735012a09bc01e833f00664a7c4f484f50606146c28c90f51cfe034487287b9018a2cc43eb80e7131631f40cc835f04de00f419f803300062d4c6e381d91c461c0451940838ea61afc04141998d7e1e0c3a9873502be00cc041c6df01061eba01ec6bf0f061d4c39a815f0f9600f41b68d8703a61e0c3a9815f0d7e1cd40cc87cb00661934412839113d24e021c8c7cb0f0620943a9815f0d7e)) (q (ReplayFast.packedGroup 6 0x1da084c00700161c24150803f026a039426086cb0ba21d143a184d70e7e0ccc0848649101a26bc46c81eb067231542f941eb89ae134c10a87310c6202ca084c5430936151c2a486b108121d1426b84d30212192c40689ad10da094410a83cd03d5094626b864b101a26bc46c817b06820ce437e86ff01ce0d4c24e84e90bba012c71241098812134c4208ccd0a86151c3a186b1185a1bf43688461120e242c488876304da13241288b8f10d225ba005c709054204d400384c10e8a1ac446289af10c20a8426b84c1007e399c324864b0c8a1ac448b895b118a25ac20483f707f20a4c14788b31212042412b81bd001630b437e846082130a4c48886b1171e31940058437021230b2204c4d7076b19042a28e66826b001c26087090e8a1d0c09a82a109ae19243258641083e130435884d307e200fc43089af135a231477188e310da15241da825304aa176a1dac38718ca0ed448742298ce619bc00a41ab896e10041bf8647198d04d626087430e8a1c24003841f05421ac426b84d3007e04d425b8eab080226b44da8cd511c6216437f86d104521d8c39888bf01660ed40d5847d070d08a612a821510d104d626086b10e8a1c240038743083e10241e984d30982135c150803f0c360dfc92381e11cca0fc41d88eb7135e26b44d985490a8e08a42d088e312a229b41c3849d04a609542e18c9f079a04d2204c37f0542399c2a085430812126a20fc2e307a60bbc1bf833d05e2135c30d82a107e20dfc101855d08131f3c2ad82c7083e35e437e845b0939080e26b84d3093635cc3188489040504f619e8cd8800f1b2c2e8841309821c24150873f000e155c3fd83af027a03941f88861135a238c20485850b02068400181330a3635f423680768813155c1c183810afe1bf42f4849c870718448f6800287033b1c6a5918d0c25068676384f51d36481c30992fd1c0605c46ac413d8ff6155c85a89fd00ed04c61e984b70be640aa03bc6fd0939001e36585d10826130438487450e86135c39f8131070201dc00340f385fa0f547f24077854219041fc880b135a21b447b89af01ca1304269862118aa08fc11383d3111e188435880770bfa3f0c0d088c480ef01dc39382510fc603cc09e88c4800f0e0436585d1082604c407284d70e120a8432084c10e8a1d0c35884d30e7e0e0c2628803135e26b4466886d0e4e18843fd8c55047e08f41d783d310fa22e412b800705ca06e42044383882604c407284d70e120a8432086cb0ba213043a287430e7e36944da8859070507fe0d581a903fd0e0e26986210ff6315411e81f3075e0f4c461829307f606a421a842b06c20b521c0c709007e0a82098c4d70e120a84385870905420fc436585d109821cfc47181310e3618043fd83af071504c638482a107e2135c32084d309821d0c3a28713101626bc43688f711c60dfc36585d10d621cfc393825304aa188409880f30ff607cc218813907060e04149870d08aa14046be849d09c62852389c8f711c619043bd877d0e2e1c5431081f3052604e430487b3071d11f6215825305a911563a18745044e07cc358838707121c6c1298255027221243f1829308aa11f4439470d854203941f886b107a60b8c38688e3070e3dac38b85ff19a91c3615080e509ae1c2e4d68cb28e131b2c2e8873f195d1ba601984d68dc71bfc27446db9062208a1c8cafd094e24ac577427387a60e44783403b905200ec066411185b63c7c3d2827303f20442139c2c504e519c63388c330a590e469c583908db318940b5439182d60f4c381870114ea2a4c5518625072220f454a44fb95360f4c27d85c5178a2a52342ca9b07a617142e4868486b72ce425b835b09d11b3617193f0858f4174163855a8d7b17942ab869c8d7701742e34235846a2eaa352cf2907410dc6018837080a337ec02844f78d8213da343c0691bad17de2fb8686803717dc00d46178bee341226fc5f709bd138e2fb84e282b317dc0ac40038c2e000a308c6110005184e3098002829f053c001415382a6000a0a4c149000505160a280028297052c001415182a2000a268c4d1000519ce33980028cc7198c001465f8cbe000a32ec65d0005136e26d80028cdf19bc00144cd899a000a26ec4dd0005135626a8002810f021c001455d8aba000a2abc5570005106e1fb841a81f30dd407c422d8bba2d8a076c0ed045902062f480808d3b20dc419469b8a72104a19aca5f06690ad615a848c8333066428943ff8f9e28e2013c02707fd091606d82448283036c0a044b386d63d6a22bc5ef0965077e1ea8796805300a40ef402b8056115a1a2c5ef06891a4e015886a88670dac21944f785f613da348c58914d51a2e361874089331afc24c435586aa40b2265c2fd0995086e045821a8cfb155434e436986d220ba338c5e9208918662f28bb28ab3156443c44b586ea12d230ac85309a505360a684b686cb1d7c1b2459d8d8633d2299c8291ce114964e084d6899f3d7c072445fa6de129a222d3a309810bfe94e84c085e74b9407242c3a2f213020c9c19301c908d691882a0840b2ccc25b41f19352134a03fc36300fd05be74387090ce105b692388030eea351a0a1c615000501fe03f8f64825f186400140cd9052050a03fc5f31c421134025835302da033403f812f0a7a378c41b8c9b0a3a1a8203fc3530be638840b680cd02de) (ReplayFast.packedGroup 6 0x443a128c4e90ffe12dc2c58250855f126c2f68e80847713a401f801b047612dc2008251842212dc1ad83768477130400d805b0826001c3ff83a103c2088e1b582f50d6e135c11d89af1b4e36942f687cf0aba088a11dc2f50b4223143e7854104472e2408441df8d8635a208fc2af023d02b63608cf680b7001c260801b044600fc26b823b136a21644d98951135a238c4d7895d11b2129c1d0873f015a0ccc287805b01ca0bf4296849d0ff642d42398161093601cc24387050a8230b427491070dba081c1b787b7069905862aa8ea480b70fc425383a109ae134c39f87fb075e0e241c3852d04fa127402d85b50b7a144c1808f8d06ae1f3c06d8b8901a9016e0ef84ed02c2016a0efc69704a102b61d087ff09ae134c39f84b70b16077c0728d7109d228441e985f31d6e36a463383c30762418436b8c4d015a085421383870e3614b402d82d5093a13b445e8481050a192444c41df8ffe162c25383a109ae134c39f81df07a617cc1e186d700b6139485b42c189ca0c442754223800e006c26b84c109a61cfc3a487470fde187c31a822710f622842ab856909820e8426b84d304460f4c35b823b135e26b446688c500ca039499a88df06320c5425b81d706c20bf41f681e9036a03540a986b8847721846d283f70a1d088e29681fd893a28440e4c70509d1071e37b8860838707ec606831f0dc901c60a980c48067054c001401b800e0e8426b873f0066104c03881fd02d6070c00d812b8c3e129a00dc2df02561f340b5840f04461f0c0ab90b9038e07243fd8351075a0f6407d801a84471f3436086c323f60d2c1a8836f04460b241e841c38f9a0b7c2aa85d319be447475780ff0a3a0f4c326830705c60d4407282c1003a070c69b90b508e6343a0fec0710066104c16f823b03fa15542e987cf01fe44b43e1423b8066104c00383a10e7e14b20fec49b09ae01c4199803308260a8428787b3098201cc24e412b81ca0b8c1e9810d96da0efa039d415177627b2038c0330826001c1d084c10e7e12dc19e82e105d60bb41e98a1101c2077c25387490e8e14b424e823b054212b403984590a2601c2039c473237607f4507407189ae134c24d85ed192218d44d78227125e30841e6403385be001c1d084d70e7e15a401985b50b86123424e80710f960e2c25b833d05c20f4c25a855f00e62d5c0958393021a4d3c40c86c30b490e4e3e5839319e60aa43de90c08727157c3e5816b102a193433c84e3072609942ce439394be1964069928b018a051c03784a91ef104ae7c2896302560aa40358fea8717135c2b4848d0c5e00ec25340718e7e001c1d080330ad2123426b85c3093a0b7c03887b70f9e12dc19e82e107a60e4c36f877112fa07d419ac06f028e0cd2038c2a10e7e001c1d080330b6a15a424684d70b86127401f82df098201c452f82a90c7a200c4d7895d07160e4c9a7865908f6124c6168395096e0b8410883d3096a13a21caca6d20ba0d440f085af01c90e4e3608d9e8717123452f8207185a11ec32c86c108ca266c22742a994be0aa42d640718e7e001c1d086c300e2001c1d0873f006615a424684d70b86127436182df09ae1b7c0f781f507a6078417080e5096e03fc1a891d920e6186c33743278be6076c1ad40338f620b7c00383a109ae1304269873f00661ba415081ff094e13c430d86310aba1fec01f805b064e0fa41f8858b1d0e03943e780ff1a6e4b841a886c104460b040a983ac864f09f41d7855d10c226b44da88e310da216439386d7097e0d4c0018133071603941ea83951cfa17ca188c249216a0e92112c705093901ce3e5822500e64a52144c2e101ca007425b413586d6105a019c4d7026a00cc150413583fe04d41e980070bda0ffc25385ed09361ecc39f892f0b22315407384d709e2129c2f685690742039419e83f11baa0dac27b83bf136a18c442c84a70742134c02d880f12fa0a0c14484f9006e31dc2154135800e129c2f6849b0f66135c17182e101ca12dc188891b12e2033415084f10ea204d41c989af136a249449788590b1e140c29584a10af21a541879036826b0b8417382e301ca12dc06682a1026a17b424d84d706860c9c49783ff935e0e4e01f8802864f0b9c17282e10f66134c2c782010b2104d624d87b3129e25344978bcb182e329c09a431185c212dc17180e50bda126c26b863105ce129c3d9800709820c441e0828307260a84066c829019a2d841934393872623b41ff83fb035210aa1ffc88101de210c66943939796305c1cb431189a60946278805b80b625dc3a841ff8c5e135a016c55b20ba3e1401641358f66126c2f683930b2104263e7840307fd002e25f8610800f002c3d98135000e130438482a10d9617443a287430d62135c269873f0212094417082e505ce12dc43089af135a26d4492895d10da216420f8311061e032c0138435084e10a411e80b3108622e45d08727098610dc0ff82a71859107e2b484d70c6200ac2bc8341891a170c24e8a6d0dc5094639f86cb0ba204d412880e484db169c61182928117022c02180928213039415084c10212094662a83d28213135c26982e505ce0fec1fc860d0ef6192440189ad10da18c411e80b311720a7412b84c3171d002e09a80e5000e1c240058543093604241f4858b05fa3a1c3714109821212dc37180070016150c24d81eb94da))))) (q (q (q (ReplayFast.packedGroup 6 0x134421f937700dd08de24d8671015a127438284e903be045c3278ba51366088447c8dbc844316d441a411782a6184a05fc7cd1042205c3c48306811f27641bf83e109ee30342748225011730341ca40438b6a4242020c0070e7e27642e880410e7e001c29a808f13b2129c3de86dd0882010c05f8f1f03be0b7427487a70e0a148424e897d022d010e3de86df0a6a010c2748705093a19c44be859b0826022c30b8f1f0cbe045e03785ef2729022e3128086808707bc0ab838b010d0106003803904960a8401f873f008220dc2538117002a1e4411b84a704960a843e087b90f7a1b7c021822101ca022c898829b05460b5a110c7bd0442342211bc24b05421ef41f485af100a0394110c9ad046e019424e83d30a7a30343b88c12822f20dc253824b0542045c20582bd0596039411b849d0a7a1e9a08bc837094e092c1508117093a08dc07288370f821ee43de86df04420b141648295099508863de86dd088220dc15d853b0f4211d40ab826504410aee3de86df0f821ee43d38a0105b20ae415d844b052b0eb41a48323115d045e3e087b90a7a0a543d382bb06a20d242f780ff022e3fa214ac7c10f720b241a883490bde03fc08b80928083001c01c873f00820a54168890d09390b463e087b90f7a1c1427486df0dba38fc0f784410a9d08de3de82371a110a5615e82cb0f49010612587f5094e0a8401f87bd002a1e44392849d00820fa42d7880501ca08de4d6806507a630340e4404184961f043dc87bd05a21b7c36e829505ba110411b81ef0081092e3dc88310aca092c183909e85af02341f083e705fa16bc7a442a386460d2a12fc64f1d09071e1b5896282c7157469b411b935e071a088cefd10c9032e2d58447092d024e25d851f1fd1018629a865f0d4d00e60b18007007242a42e84039896e00e42f982d702d6162c26082a102c6044420980070d96018485484a680c30f4c17084d30e921d1c2be884504b6237c4668ee308fe032c43740398e7e001c0b182d718aa174425384c10222104c26980390a82150c24d865d0c26184431c87c70e6206d44cd8152807300e4260873f000e058c16b8c55094e1d242e8816b05ee162c150837f0222104c25b84d31f4a14ec049811b173e13fc030808709a246840a982eb0c720eb430987c7184a073645882a304ad046e23784f508d2046c6c7815282370bdc0b583ad0006050c3de8087184a07d48b640939f4a14ec0b582a104920e6403084f50006050c3de80870cc6197c0fa81cd22d5018626084ff007e12fc35b925310c100e639f800702c60b5c62a84a70ba205ac2c584c10542044420984b709a618e436a8093049201845cf803f010e1adc8d08861007226b4218886d02361c9c25f800280c313040b5809305ee162c1da811b17ea33940308c250725046e17b839f0296054c0a886c303ea20646d9825f22d60ca4931811b00de14bc32f86a2876b05ac15084b709a60ed2049c2f702d6162c15084b709a60e9404983ab00c21a2c0a983b5886200e48d042d782c60ed425390a9000d0a3614682d708410ed6088838a872b1dc429e8f728717189420941b78f6e2e720b1c1b70be60f4c25b80e507d6044420984c1071617442538065135a058c0b5854500ca235c3a486cb076212dc1f584d31b5216a435b8215264e1b3446480cb072a41da1c5c0070e7e27620fec3a103be1b7c3de87bf0d8203120f4c6b71fd906de00381b7283e17420dbc4b701ca0cf40888413000e130439f81b709d23034a0f87bd094e1b6425383b709821adc1f582a110c218944d789ad0b42238c32e83890266184a0dbc4b707d616a435b8fed11b215144d7816b02c7218415041118222062c1c581fc8223130439f8007096e062c4ec84a70e8e1d2436584d307a615f42f982e102c60a840b58831036e03941f083eb00ca235c1da907703ae16a46b784e9042a04440f4837300de228c0ad823c876b039426988c911c20e241c381370e32095436a87e30bcd06de418816b096e0b845ab809709361edc2a586b7117623244df4163896e0b843a486cb09a60fdc12d88df122a21140db88d919522dd40b1839583d2228436a43939a96050a0c5c0070e7e062a1c5c0070e7e19c40c5c9d90ba104ae2ef8eae803717b424e849b0a26062a003c01b054205ac00383a109ae4e2c095431199be490c757423b8476135a176c4d700360a840b5823b8c36104a016c36b00590106020835080b7110469040578452184a00dc05b0826006c00383a109ae130439f803f04760bb402b82af06220d362ae86b703be0c6431e82291b4a0b644d6886d063e1fec00190b5097e266c279872706061e9c12482cb07590c7e0a987fb0d820ee485a431983be184c0a982539336184209fc2db0f39015e003801b00b608ec176803f0826130409f80e5096e08ac35b84d709a61cfc1888d090fda26bc4d689b51dc623144718859196e100402b413f81ca001c1d0801b00b608ec176822b09821adc01f841309ae134c68483f1135e26b44da8ee3118a238c42c83110fda015c1d783b1245a0f4a02bc549070e0e24129827d04aa1cc41e688bd12e2223416a87510856015c0d4813e862318bc25342ed89821024209423b807e016c20984c10036001c1d084d7047603941578251076a15743e782fd1a6e3ec4360866102a6184c33782290b5e) (q (ReplayFast.packedGroup 6 0x2bfc0098b14834303cc0ac80511afa103c201911f0862144c3eb898b18fa2f2c1ea81a10366091411c434795fe37545604245887e45ec2234239962a0fc456241b393162f2c20b83ba834310e41b58fef086201446be8159223e100c070840f07ba0f542ab82450b0a1dac0d084610c2206cc5ed8a451af2049c1a38239006d10e60288d7d0806056488f84310a26103c1ed83d501e6347c21c84550fae262c5e58417008d11563b0855709aa18440018a45033a0df486e443980a20f5468f8d7d0806056488f84310a26103c079843908da0eea21cc0511afa100c0ac911f0862144c070840f09ca0f541d780f30aae09142c2876b0342184431e87d71a3e262c5e58455198e27ec55d8439159d10c60288d7d0806103c21889d888af0fc4208d233248d09162ab83df048a16021efc55708ae1602028c3df01221044070805108d111b65eb841688d33d8c0ac4467974a200c3208af488c3000c763861288b710fc8f18b0e88b32f843fd44578aae0e0c1c0857e88ab201c58a444f8c7e190457f444795b2004c57b43df87be1d543fd43dfa23628b41ef443f8c82491a21dd1e90e0e492a1efd41f07bd10c607085e52492107e1ff8586882f2fbc35a8af487bf32ac0ac83bb1956056420b8a1307bd105e20f8cab0ff62f84289815901e64adc74d8b510fae105c4c58bcb083a0b5c923441fa23e05621ddc3bb1639107668f8bef1e1a2e3220bc0b50c822f5c8fa440381c2100a207cd7d07aa37ec3b784730ac210064de8584822b155408a43ff88822eda122c4d50705056665583a101062864371410d842213a2079c401283e01ac08683ff05ea0d4c7f780e101e628b488f840f142607b42c284f508ce47ec06281b3024e08e412283470f9a470c52781590cfe1842207c40101c2100c0868b6d07bd10261b38a8c880711b44d5440187fe35f4516410d87fe04341ff808301c228b42f489f51af90ffe1ad8a19195602521f9c0a9019d06261f9818887db0d8c4cb885907862d0a092c711000e134c38f81250e4104f625b813d01c90f8641b80831d5618f497543d1a62a0e2456043b99d36161214fc7f50ff20a7c308861317164e7a1dac4db0c210e3e26a873a844f238c75686290aa617fc11383cd04aa0e3a1cfd1cf18650e660a583951902054a1cac4dd0d8a1cd21c9c0651a710d46851800286931f8c7cb83cc859717641654323a42a0c8400a80870cc61842180c4db064208ba16bc63d0c210b4639a84d500dd0b2e02e841c858b155c05681df022d0aee025904e8547012c29885ef1c1a1a8a14acf43010d08de1148610846301bc0a58612845f021c107c4db0cbe18420cfd0f101be320a0c5c4d50c21046e3ba9086816b052c001408f8096067a020cab9003a2b3201cc5b5011d009e85a83a6800f1cfc00380390082062c0138ed713b2129c32e838b0ce21734047c3010621009e39f8007007201040c5808f004e104c338849d016a0a84418866d0f162e5c0e440b5893619c424e84870c7a276425384c1007e36944d7892f0e0a13a445381df016a02b411080e501b634d42ca865f02a6039c2d78bdf0189009e08d80270541046e39f800713b200a636c84a6804f126c39f80070072062c4ec84a7011e18f426086cb09a600fc6d289af125e3a1431c86d5004e24cc3874027893636944d7892f1d0a127429e833309a60a8c013847b0235009e0728da5135e24bc742849d0c7223342a18e670e8e1d2419984d308ae11bc08d8489038e0f4c2be836105ca009c17380290635046e6d286390f8e22044d7892f0a86399c2cb822f015e0fec077408f89821cfc00380390082062c4ec808f10620a8401f829509d2082c08d8412841719c4112411b89d2089425382a109d20a8c072849b0e8e1d2435b84d30e7e14f4105847b0912122c22b811b08ca168431c86d5041e0f3417380a31e160f4a107c1b5046d082e26984a70e921d1c24d82a105961adc616820f041608c408d85a1045e0fec15d82c484630a8426984a70e921d1c1658c2d0416150c32a82311cce02bc162822e8597257c4ae89b11196046a162c2a107f60fe42a184a70d6e134c16287c7050a0a744658c7f098626b42ba843a858b18e425342bb8a8602bc11882850c721f1a118c8cb0caa3c12117c861135e26d44ae8859185a08bc1188c008547126c35b84d3076e0fc468489af136a257442c8705093a19c420985a10c720bc417787c7053a1224616822f0462109a14ac2a10936129c269873f052a19c42098543054603941f880b50c72468424487c705e20bbc14e42a38c4a0c6214ac49b094e127424380b501ca129c0ef8265015a266c20986250c21099624e849b022e2e9431289af082624bc1108d34846f189408b40b59a1226bc4d6895d00ca30b41e98207181a472c63a81df0169023e39f8007007201040c589d9094e023c11b80e504ca02fc1504265807e34244d6806507a648b42748705093a13dc04542378936276400e82a1007e468c24e848704ca193c5d289af125e3a1411b841284cb184413285e50afe1a8429a8d4a84cb184c0a58611093a46ac38286e509d207e40f7806f09a2045a047c49b13b2023c072801d054200fc132848723461272132c0e5094e08dc20986250c22184c0b88265022e1b0c14a806f07ce303452b429580da0a5c6f284e084cb) (ReplayFast.packedGroup 6 0xcfc3eb898d1316238c5e580991baa4e5a00dc0010eca14b48d98051001e000403f801b008a03cc098898b17961d94320880302360452098c5550087010c3eb4115808a006c32088030e024ed2079c33f0fae262c5e58c7d01e604543b2846702371fec3ba83b281e70cfc3eb898b18fa2f2c22780f31b4e0456570801315fd03ce57c8d1515b5027617282f8808b003c292401b801200043b2805100fe155c3fd83af216a11cc2c2857f018e16d45ee81d706e5002600080510eca1c043414001801e0144000816b04e6002402284d30742039417186af003600f44c1803b000e130431e849b0dfe152c65784e9122e23145f08199125a23944b5815b1b7a016c376809c80b704e41f7401b808a014400082730012039400783a10c8613a425b80510be60e84357827301ca0b8c0b588290ff235ec6578be11a9205d400d85550f9604542c085850b9e016a00dc49b0036152c4f880e70321016e806805a808b000401e8051000209cc37d8009001e01fc0b58569008a00ec0008569001e01440b58273001201fc37d80450f96387456389eb14462acc3818a85012a235c65180e71aae19f434f88291ac212940b0409587620b8c61b88e312ca245c62083151ed60e1c2a981370372101c43e9334809f0ec43eb861d07d9011619f87d7131a30dc5e0898b18fa2c3457b8ac7162e18fc310854b05c631041d893270a9a0c540dd8f3f00430a7471b4009a15a0006023800900a2003c01085570aaa06842aa85571f12055c3e087b900fe429c19f80010fae07844c58bcb18fa201c6638e2307d2087446e40218012025400780510ad200841e983a101ca135c1f8804f0b1203cc3208807135e23344dc84e914da17cc02240f3812a013c2e7805100420f4c00480e507620fc41d083df0b02031c1c184db01e618f440389af119a26e409884e9090a05ba079cba308c6173c2c083df1f6e184c099915d016e24a40a28eb70d8e098408d404f80a200841e9800901ca0ec41f882e3001e0e8404a85ed093607846ea89af135a2334471851b0266013c2f4805107a603941d883df0006184c2c084db0cfe27740638197168a04c2010c05100120084783807f0ad203cc4d789ad136a233447188591782425417183f1076231047b59317062a0e1c0dc813b054a3e4443b88b1053a3ab47cf40f3801e002401082430c822d42010c0f3012a00842e78581001209144d788cd00a201fc06380091e0e340c84a42458c7a2e8c23185cf0b020f7c66387cf1eda0352079c09500422e8c23185cf0b0200241ef8fb700a2184c099915d016e24a40a28ef10d8e098422c8c3b1a3e421c1d7877521be3534684402180a2003c03f8009067e1f5c4c6898b186e2f2c63e824501e6105c2338bc123d208e415b88011baa43ac56091270a960082122c051001e01fc19f87d7131a00244c58bcb11c60264121c80702b31bec8f440998c7a0264919861307e24c62004c04702b2003c7c481570aae15043de837f00a200041e983a1001249fc13589ad0eaa06cc47b8321170612dc25f91d90c1204cc933400980a2003c04a849f06fe05647c4800107420f4c269855702ae06d43e085410f7a15a400384c10bae29bc25b803f1b4a399c4d789ad05ce255c43686ff0e421c7c2748249098e08740ea829d03ae23f46a740018aae055c0da85550f72150403f90a7067e1f5c4c6898b11ee2f2c63e8c1720c6201c4018ca71b7e388c149800900020ff405786f1122d06ce3578a6e8013002421b883e80433efc357802082b302542f489fd0b0242d406f8458814b054c522907c808b190407283f107a60ec466384b702b226bc4da8bc911b2188442c80a507e6313402241a187a6126c1d080e505c60fc40274159826212dc6cc88c881d71354001804d873205441be400f801e14cc02680eb190501360ac8fad0099056635e85e5106e093429e86ab036206bc5f085f70a421c92026c051222a42a435e81b30bca05640ab89d901d601320acc3bb00a206841b18159215e2bda0acc6bd0a9601448549115034243bc06f8be125da0ebc06381590b822b6c56c8abd0d621b3210bc7d713162f2c923864f1582387c68441b385420f4c24d80e50bae0b8c121415980a21f5c4c58bcb131a238c854911501e6056421d880682b3193c5608ee907620fc4993860507a103ce54b864f079d03ae7d48d4913b1014e20681a4801f014c82c89c510562f840ba800f0bc23f52007c053138a41646a4938b138a179420f800e80a7179402988370a7a1aac0d88be10fe9014e2f280510be6445441b90a90d7a30ec68f805309a612dc24e82a107a6130407280eb1f1a1a72075c3b10d121ad432789af135a26c44da8bc911b2238c42c80eb20223dac1c38429054e04dc0ae8255049e069c140877b09063ccc286405381e615540ac8ae10e0e014c58e415981e617942aa909100a20d5c0ac81a19fba2a72079d0a91a3e03cc7d683ba81e73eb402890a918761af488a85e501e605642c0858707fe27620acd0a900a230ec41b85f3018e037c5f092ed075e356418a88c90f4a2f2c3ba8b8c81e73c4410b4051a23601446be8159223e100c070840f07b60f5407984310a2610e417a8fef06d61f5c4c58bcb18fa06843b0845503660fa411c844f048a039c4748346848b39241a5921d0f720ee20d9c41715c2))) (q (q (ReplayFast.packedGroup 6 0x8a21a4c349282d0e661ba85b086971bec586861b15d10d2670e8349003e000429c8399077e2d442e28edd06da0d8c7b1914b0df627ac58b834b1b4a2bdc21989af0a860b4c272876b124a24bc4628c551efa02bc3188ac709120bbc349829d1cae15e21dfc34913162f2c37d8da5162d04862d381208777369458743998a720e645a883b98df63b7c559439993162f2c8fa4067a50e019c5594121922e02bc090434986920b4400f80010a721ff41a5839907670fdc5d743998df62acc0338804869709bc7b1434985a2191422142d1803e2d420f8c615139504960f889de80b7162c402401fa22a007c15080010826016c41b90a901ca00fc16881250c7a193c24d92eb093a1bf47d683a0824b151426086b707e23354406862705de0bc44d6886d02490b46260803f000e507c1e982bf05c61adc1f8849b0b42150c472896b19aa3dac38f863d026612fc0a142bf8aba197476b401fa22a007a15bcf07053f0b8c1d88fa7188106460008538803f20dc664801e827b30dc6c58916803f505c41b8cc92152007c02d8001027a14e47b18f071aae06442dd86fb15ee085e22686ba8323151470e836d131a394484a413d827a016a0b2c63b1ec504f67b1813b8746355a09ccaf727662e9200fc83705a242a4a0f8001026e007c1b680618b76110a00fc837283e0afc4c58bcb248e18f414f808713b23ea400f8be102e205d40a1806109c104de55f8a9527620fc40be92de80b7445441b8cc900b6130425b800108260a842eb803f2152039419e813709360d2c2fa89ad07c104de41b8543027a020c31e91a280b7445402d40c997962d747738b8c80b705942c480012152347c1a580c915e22aec5918acf06ba151417481e90d6e22ec3da8959032223244738215282e1b2ca0f8aa50762310402d86cd070e26441278415110503260b2834b2152347c00080c915562ad42a286b710c226bc462941f1875032606482170eca05941a590a91a3e20dc3448001283e30ec15b81370a8a248c09c8377171a23cc4d741398eea1c949da413793b62bac55f8a95276247341d88eb706ee26bc6548137027204ec10a83490f3d0ade68f898d13160adc61b8bcb0d5a2e3436f92e31d46325a064cbaf02ca0d2c8548001283e30ec2f98e1d1a3e162434d85451e0e425448b88bb14de0ec446b89ad119219443298315171a032423b434b906e0b462ae865d053d0afe6bd8a3c856f26344c58bcb239a20142a292e9192d059688a8217215200040b28af115fe2aec59186b7068d085ea0f85f282cb0b448548d1f0eca20dc10b853d0e4a1eb43ba8e79059e0afc5c68015135e26d42908c2b10b21f5c2da81651a19085e8548d1f000203043eb898d131630dc4718bcb239a201c5c692e3283e085c15b8c9685a30b44a0b4347a37a2b3a168cd570a7a20dc000941f0be60b444c58bcb2152491c31e8f4685a30b4434d42f982a2198c30942d1a04a110a15bc3b10cc90a961ae8aba84c30efc259876f08de2e7a126c65d0b8d091602589fe84870bf4743840b0d7508763e7855d0cba34dc33085ac82ef472c0fd922d02ee1fcc60287f483a705f44c688071a1230dc4718664837f16a427441458a6e11bc0a241bb935e0b8479c41b7959e126477d84b11549068625a8a7c83330d8408e84e8832f0474710416d835a40da0adc42d1e7610a2022cb5b008a01b497e414589aa13fa098c1bf0431046e87b90248137026c684411787d2156c2c5411586ba35ba04cc599002901ce0a4861280a329ec08e8aa8809f1a2449a404596b60b42019c55d0c21003e28b81428013021c08b4001808a000400487650a59002600482a1001e135c02883d3000200cc3ad86bf009e039417183b107e201cc65989ad11c60e1c124873b170602b436e847309bd01ce028800907a6013c07283b105c6003c00080330d7e1d6c15085570a4e35ec200846b00e602644f084e907e216a412880f391ae1dd447190ca81331afc3ad8bf31df6077c0a4921d0c26361c871822880e70a8407283f107a60ec435f875b093a135c24d8513090e30fc83289af135a039c46688e303c2146c5f981331df6077c06f81d7018a350c06d85f2809f000401986bf0eb61b74239894480670024150805107a6001c260803301ca0b8c1f8803f1a121adc75b91af135e231409984bf0a82181c001403380120a8424e800f00a200043b2803f006601cc02780ad062217ca039c0090391013e00482a1001e000401f800709821adc26b849d0eca013c6d389ad10da1c7c019805107a602b40ef80a306220a846d389b510b226bc46c88cd09a6162c25b8da907860b8410a84ef0501013e0078001001200fc01984c1069a0722019c4c10d6e001c26b849b0bda505403989ad0a82152c43687050e3e13a425f80ad03be00ca004c009008b4e2c000404387d6013a00dc0db18e1002600087650a5a006c0048043236600043b28051001e01fc02288c913161f5c2da833f0326001462080ad03be075c9a7912d0dbd011600780010a4a19045e58c7d1966116c6638abd0d7e004c0b68ac11ee2337a021c00100a201fc02180452365010e2ab8042808b0144007801b0aae00043b287fb008a35ec3fa898b1796026431e8673045219bc923837d0a7e1afc0e940999af6155c309861102e23dc40378bdb0b660a6c0db404580fe) (ReplayFast.packedGroup 6 0x3c400f8b0f1e1a04044d78c2b0fae1c0c03f8a2b1505040635b801f13ce151417e886121d63ecc86883e9051e0a4c080807f15361f5c4c6886d12fe189c160809d03e6131c38f827d0e4d040600f8a2b1d8503b605b809501e2007c0008ae70c824ec440187030e0226bc53e8ad118561d9c03f87d6812b02dc0788765003e0004076928304b2040410f89db22a22aac08b81a9064e1c0c1fb89ad14fa025425a8a94843f17142a28ab11e1a0fdc40286b70e0626bc54188c5096a0b8434241a984b24a0c08089db15ce4ec48a88aab022e1904193870307ee26bc4d689b514fa233446c886d10b212d4342905105c229bc1e184ef042a154c5a78281116a4b9a076c0b7003e000407681a915e22c8c58a8abb159e151476f82e9097106a609b841d135e30ac3eb84450c36070209bcae715562afc320839c81db02dc00f80ed13162f2c09b8b23161e3ffc55a4137816e007c000813703432bc40a7c61b162904de05b80ed13162f2c00f81c10c8247d208bcae71ffe2aaa076c7d706a616c403f40b781e2007c00080b7091a03b415a802d0466078426740ed8002007c05b8259020203c494180ed099e347c08785c51562318c381817d150612d454d410f826e1c0c0d0410195d6171458740ed81e21d9400f8001016e123407685c51e1a0d3476140ed81e21d9400f8001016e12349d8834d1da502de078801f016e2c8c076810123c2043c8f888070352094a087cac9135e05f46158a9f0fae06e41b38a86820303b4078823301da007c05b8b0f00022bac59189ef01e21d9457c864518aa01fc54f87d7125626344c589970916122461b8bcb18fa21648318025021e0a3c543809d08461832076c01f016e2c3c0008aeb164649bc55a84451dbe26344c58bcb16ba30fc0768ac9171a169c05840ed816e007c591800115d62c3c9378ab51dbe262c5e58c3f15f2263461b80f104a22a7c11b8336816f1adc078801f016e03b40808233159e045c03f8aa5233a053c3eb8229131a0b6410f8c3718820dbc6ce411781e202dc0bb810181da02dc08b80f115fe0a44753810103731d9460691cb1a8a1ef40dc429181da02dc00f80f1021e3a9a012ccb70049043e3b281df021e021c148831f0cfe14640014101820201fc84e40ed816e03c407681a900fe1f5c4c58bcb0466491c129c63d029f15740788765029e094c06d414f8aba03c43b2861304661f3c97087c30d82198487f84ab0292053c28887a71ab21fea119c55d0f9e4b8417e8d370d8219840a980090452102c88741a981e205de2ae81a881db03c400f817700fe1f5c4c58bcb01da1f5c4c58bcb1b4a18f40878e5b0c8a3b0a0bbc0b701e209443b2801f000203b44d78c2b0fae0d4c1b38f85010e05dc1198f8b09ee3032119c353125e1d943fd823303a2420c52542338eca472c6a281b987020e0a0bbc701262205dc97790a481db115c43040b7822e03c400f81b913f62c5455d835d1dbe02dc55280ed063208cc567431995763b7c4c68c371d4e08de2ae876503be06d618f87fb075e33842308e8c81db2aec58a8edf13162d741ae82e120c231f44fd876515fe0ea46088347046e3b944958e85091203b45708863036a0fa404383190f861b040a9907d148a002218cc7bf1b3e0c0a11bc63d1d4e043e3b2831903be021a05bc01f162a2aec76f898b16ba0d740788765046e157405b8abb0eca08a462a8acf131e35bc0fd82d9040e043a05bc01f162a2aec76f898b16ba263447180f10eca0944567898f1a3e0ba460681fb03be184c3608133016e3e0c1c4425181e21d9462a423795762bfc62a83468373000400f825100fe1f5c4c58bcb01e2045c11b876503721ddc5c6834d030d0c2660681fb0f7e3c8468c4251803e070408b80f1055a262c5e58250855b3b7476f8327244d09e6380926884a303c43b2877718aa2e3211bc1c1046e47d44d7892f18563b7476f8327155a318491142379c023b7c5e68c6283832ac41ae81b997ae318a08bc11700022bc400f8ae701e206e403f81370fae262c5e58da5282a18f4571855d0f9e34dc97086c1001106e6381870114fa12d456841a98f9e13dc694411780022bc455583f706ba1f5c5ea898a81e3007c1a484d70002104c30d8349054213041d085d7003e0004176841309ae134c01f81170b6e07042c584b700b606a437f89af135a26d42a385490ada255c46c886d10b21b4c86281b904f21d8c1e6884f110622d42918c671b5203c462682ac8383135c1a084128353070411b83d2822f0d24150803f0742175c260801f00020bb420981170f660abc0d486ff03d613a20d4c001082615242a187b30542007c26b84d30b1612dc02d82510dfe26bc4d689b512ae23644368859218a0c241e985f318ce36a483082150ec6220c45f80f10352056a184c309073203941278255109e0b4e2b886d2822f0d24150803f0742175c260801f00020bb420980af0aba045c1e98237058e18f43378e6705be05bc37142c79de2177403b4237854212dc71c805a822f000400f83490542104c17684c10bae00fc057855d0382045c4d6886d0e3e12fc1638236822f0a8408b880483830a841d0805b0dfe26bc27488c507320cf2057c4d709a6126c2f682af05a6505463f80af135e26b4497886d0c5a3df4862871f091207041e440d385f6034c19643bf858e)) (q (ReplayFast.packedGroup 6 0x34637835b003e1f5c4c58bcb1ffe3b0a006c005003e000404a80b7001a135c1508413074212dc320854506390036876800d008d00961ae80b0801b0e141bf800d01620ba434d80250192262a006c37f0fae003409b86410a8a2c3455882e91c5d025604a84d70542104c1d084b707a619042a281b2812b011c2f980db012903b6012869a801b1f5c4c58bcb0019036e3208ae7161a2ac454d854505c238bc01240b7800a007c000823b000a007c00080b51a3e2b3c55384cf158a2fbc1ae8bd6816b1bd40244095801a404c5eb40259dbe2d42006c6fb250d0016024801f0002003400280b5093202540f0802501c9025604a80b7016a1afc3aa81df28063bec36e808712fa48742328bf309b605243fd86131c4e01ae0a0867e804b0004024800d000a02d424c801f00fe025405b833f0fae265c42c898b18fa2f2c4c68c370eaa2b3c55f8ac5152248cc560802520c601aa05bc55d0f9e31c204ac0b50d7e1d5406d84dd243a3bea035cabf0c62274c560827b0c5a30442448293051e027477d81f303ae405a002c049001a1afc3aa801f000203b424c806b07a617cc15084b701ca0ec400281df28063bec36e808712fa075c2328bf31a860524464861317960552035c00100921d5400680ed0932007c03581e103be021ca0186bf0dba11944be8bf30292184c31e8d1f012a2bc458a8abb036e2e14156409580fe37544d7817d18561a143eb406b803e01fc61d8d1f00022b3c5538abf158a3b7c4c58bcb16ba1c0c830804599123b7c4cb8859016d0036024801f0002011415084130742025405a80e507e200341e982e300d603c41b084e9100e1abc4d781eb0b4103c605a80e507620b8c15083f109ae1c4440386af135e26b44da88cd118a238c42c863109de0c4c2a48a6680d7011400f8095074218f42f6855d058d00360228049012a02d4072833307420a843aa801f00020bd435780f106a604340ad806b09ca1354006855d0f9e062c00187c304522f6c7098e48801b0fc440389b312a226bc20984d709a6123424d85a10a8635cc6428c7f05e20bbc244800d123e14ac1a1819a81e301141d08049012a1abc15080b501ca0fc4199801f09ae1d540008159100e26d442c815b0ff60ebc21a80f1077e066e40389af125e104c26b84d3091a126c2d085431ae6164417882ef0401056e0ad8048812b01141d0800108260a8402487110b1612dc0cd83d30be60b8404a80ed01ca0ec440381ab135e26b44da88cd11c621643578ce11ce613bc6c28213278d03b6024875501da01243aa90b6812b011425b819b07a60b842f9858b0742000420982a1003e135c26980490c7a17b4324864b0aba1abc0d480e50c860ec404a88e511e226bc1c384271a120ac413b891d118106a63aa804d0c25066e02284b70b160e8415080490eaa007c37a80e50d5e056c26a87fb075e066c403828b135a15041a8419b8c7a17b40bbc55d0315056e3aa92fc82b31d54086c63d0bda15740c592fc812b23644628841185101160238049012a02d40ac8049012a02d4388819105a21714022836d131a262c61b88e3179642544c2826d11660ada022c19105a2012404a80b50eaa01141b386fb150a10cc03684d501e2355c226804b21ba0da41be8087033a000a022c5c5016a1d543eb898b179642546ea8d090c7a1dd402240f189aa1d54022818b02860df43dc819b0395011697e806b03161ef402240b58eaa013405a80ed89aa03ac1908086816b166417e90b5130e0e9c1d58087081a098c00a806f09b602d2058caab0b8a2ac204ac01f012a3fe4000869a812b011c0248711003e000404a80b11a3e1a6c03f8b5118761f5c4c58b5d179626344718c3703e22e342d38c230f020a4c84a88b30dce0a7c48b8a8f10820ce205bc6490c9601f4461868f02b502c6024809500fe1f5c4c58bcb07661d5440288070eea18f41ca80310011025600f80490dea000434d8b51077226344c58bcb198e007c00080490dea1a6c68f8b51212a2e345d7864b0c8a0d7476f898b16ba02c2024c01f0002025426b84130c36025400f84d70002104c02485c3093a03c424680b714da08cc13081e101c9012604a801f0002104c26b861b012a1304150801f00020bb420984d709a603c436580b701da03941f8810d07a60b8c1d88861135e26b44668ee311c60e1c318862d04aa0122086c2a101ca0fc42608413037200fc35b8861135e26b4436872104aa093c08687b3044504361f8841309ae2314178862d02ee080a076c0b7012a1304150801f00020bb420984d709a603c412883d3007e08cc35b849b0bda0abca0a8543135e26b463f892f10da163c38f8489013a244c31684c8816f025407887650d96007c2c584b7016e26bc4d688cd11b2238c07680e5067a04341e985f303c20ec47b58be906260c5409980e703ae031c0fe410d812a02dc4d780ed01ca03c446c8765061206fa076c0f1012a12dc15080b7135e2364466825107a64144086876503be021c0da40b7812a0a8401f805a812b007c0008095016e0ad476985c51d8502de05b801f000206840768095016e03c400f8001029e186c00f80f1012a06a43eb807f06ce0fd454141a9803e03b405b898b1796116a0a7cae7157e32cc4d78c2b09ce1f5a076c0ed016e0004080caf1003e053a076c0b701da186c0768095016e) (ReplayFast.packedGroup 6 0xe6a026c62f082500a600089c9001f03241d08077000202dc2f9800f0b6a03241d086af08260f4c25384d30a7a00a42be836109d2085c104804b1bc616841eb82a111ca268c2808e0d0a2e18942f58fc116aa050c26086370e7e04cc02686f70a3500a629e80b7001e16d406483a10d5e0f4c186830b06c213a402584bd08a200a400084a716921b4a05bc0c9074201dc00780c907421abc20980b700020f4c253857d0aee0c54464856b117502de00080c90742003c37f84e907a60b8425b82e301ca14f42da84a70052090c025836f07ae024c70693c10afa1fc481a86a3016e269a014c0010dfe13a417084b705c6039429e85b50826129c39f8007023a012c1eb809300621894117400f81920e8403b80c90826003c0008028805700041718288801f032420983d3074203c42f9800f005615042a185450936175432e8ef0805717cc1a9841307a6000435788bb133a129c37f84e900563e3c3678b548057031c2f7804b1bc6085c096847b0936039c05e400f800214f43578413094e1ecc17182e505ce0c3418780e50dfe13a4007874d124e11442f78217068a0f5a007c0010dfe13a4150853d0d5e129c269802b0e7e001c3a586cf033215e424d892118fe2f2c37b8625100e17bc6f183d7009a18f4007402b8c7200ac49340f1800203241d086af08260f4c25380f102021d341e581e50626233c4648b7705a622ea080c0f101920e8400082a10d5e104c1e984a709a60404086857311be03b425b410d80020f4c25388bb133a23242be87f10da20c4a080c001094e0a8435784d3093616842a18c7f020103c600080c907421bfc274853d0d5e0f4c25380f10e9a07947e089a312ae1b4c22885ef1b5503c606483d305c212dc1d086ff09d2085c00084a7082618e43d982a1093631fc00082e705ca1ecc27482a10742104c25384d3005603c42bc8925020318dc42f40f18002126c17084b70f660a8429e8413094e134c06385ef0096378c1eb836f025a12f423d848f01ce11e42c984e5125e217a076c6250cba011a064c539000203240b586fb0c4a2c6a06dc00104e64564171801d158d03260648d56819b052c60e804c8193000437d8b1b163a27ac783853d1ec603242ea80cd0096378c25e849108f213f406d88d7042e2acc10680e98ade237a06dc00116362ffc03280950c4a2b1c8718042819b000406485d51e0e1bec7b1853d16360d8c0258de30fae12f4248898d08f22ffc032862509fa2b1c2ae80eb012903260008f070df63d8c29e8b1b15ee16ec2f783630096378c1eb87d7097a145c706848f131a11e45ff80650c4a02540a184fd009a2b1a05bc1a710b2274205ac7d7131631f45e58ca7144102c632e855d0b5902560008b1b01722d52024c7031e25011e2ae8eca80871574114803b876a184c0a88014804f2a542a18a96804315146e7400d8c9e2b4a002d2410e410006000938b00090006002816b0002009c11d80270002008404a800502d6009c0c88e4d0322009c006807f0fae26340108005001a05ac2a2803d00761abc06689170c364c4a010c005007a00140b580010042151434d4021800a00341398001004e008405882e11c3a245c4c680ec804300140b580010ffe003402380430a8a01fc3eb898d1c3a245c0108c3a808f35b403f87d7131a387448b86fb22b1010e006802700fe0014139816b0002276c5738aab0086008455f4027800a14cc002803d000a05ac01384c10bae001c0068273096e0b842f98001082615141d084d30bea22ec463889b11ae232447d896d20c2189c3118779008e02cc0f987db050a06240c280e9031a0ce430482150501011e0f283c119c1009e0028533000a20ac0138667219e00640238419032a2fac6ab4047800a0084013c005105642a47b18d57009617bc29e8d6101260f5c36d808d083100864148b56803f1f34335866d060e43ca006d11b000b000400f8005047600840068049003e0004013848d056a07842678047012b0ad47b14027803e001400081a10002008400f807f0fae262c5e5800d000a01243aa834b0d7e02543208bef10060fa43ba8db7004e186c0a7402785fa0dc401340958002007c0028021069601fc3eb80490d7e262c5e5898d11c61d5400f8527012a200c40387750472351c6e990b4812b007c0108a9b000a003402480010c9e17ec57a8047158a08e47b540478a4e1afc3aa8d3707b242d452f897d1b9a0c82010c00500020084209801f0c36135a010c005000204040108367000a012400f8001008e186c5418c6f05a1011e53e8c6f0a710086006801f00020084941848d056a09847b14021800a01243aa801f00021f5c010861b00920b4405a84988043262c5e58ae71966315455f400d800a007c000823b000a007c00081a1008e17cc024800d0d7e00143aa801f000202542da9283091a02c4342897d1df61b740eb8465004217143818a8303be2fcc068824502ea149a010c2e107ee276c5738117140626bc4d689b512ca4a8410a88cd10b2077c62c83c30146008204ac5f30fae26344c58bcb022e151430d8b5d17962ac454d83f705c2414440286f3122d011e002801f000208ec002801f000206840238049001a0dfc24c404780921d5400f8001008e3154267404780920034637835b000a007c00087d713162f2c08b80470c362ac2023c0050092)))) (q (q (ReplayFast.packedGroup 6 0x36460a80ab24dd03663a98183015a0c0a052c15b05fa01d460a852507d22d5430f873f058a077c05680a480eb0bf435f87530f5e060c36f807503be02b423987b903f20df403780d9028103ae8ea84110eea0c5a05ec1951b4a05a200dc0230d22006c7b240399536053c548924f0069006e011869103ba008c34891b30046056c348801b017a00e40b085250d2211cc23580b70aaa03ac348847308d60c0c0ef93f305b60cd205bc3030aaa1afc3a9807517e6077c1be814701b2040a01ccd1f032602da00dc0230d2200e40f287d7131a2ffc00d8b15159e0bf45aa861f0e7e0b140ef80ad0452041420589e48037008c0ad86910f9e00e42aa801b05fa060c292816108e611ac10080eb9866187c075420185fa15540ef93f3020a0b6c03780d9143d07962aa85b516820c4421e81608037493c4e98ac50326267c055873f159202b400d41dd8e0204720c1c75318e2077c0ab40eb82961182031cc3317e6077c03140c98ac6008a05ec065131a1f5c29285c915c2024e0fe8aa8807301944c687d70b6a0cfc7a080388047024c01180eb10620e8400786ff09d21bf424e853d0191008e04982a107a60e840aa84d3004612dc170858b04b6245437786d119b62012011c0eb001e024c1d086fd093a178437f82a107a605540ee857d017a001c260803f03062d545ca89a3133a269c4ab88cd1796216401180f510062184282811f05ca293205ec3d3054213a42f081dd01ca02f404041dd82aa134c1de81dc810314f402583d7010238349ca41e38aae026617c80cd041e026205ec5cd0aaa24ec3e7837d017a017424a80151a16145c5cc41dd85c601941f888ef135a201c82f8805122a03d448e82ab03c6079446041cf8ca6201a075c09309ae05541ac809305420e8400781550afa135c1e984d30ad203ac4d789ad119a2ffc7e086330c6a1fc411f86d110fa41c2075c6ff09d2055426b81cf0bda32246ea8807100612dc07283e90eea00fc63582410c3e01ae0ab82fd01d603340d98fcf00de00ec00184dd09b601aa0e7c4d70b4e1dfc37f86fd0d5e05542be83d30ad21624054820116aa268c4ab8203098200fc6d38861172a259c1fc81cf05261b4c45981e503ba095a101c3d309ae162405480e50aaa080c24e84e9191229b425b42018b1202a4072855502aa134c0038201040718f432080cd0c2502a62d3815509a60b8c0328d0907e2375446b850b11b6143c054847684031d2c3a6877f072e18d405941fd80ca235c1c986ef0b3d0006000839083e7000433b402f800200ba0f5c0010735072e000920c803b000400e41838002060a04fc001013d06fe00089ce8373000496641b7800240120dac001206106ce0008bde8357000411a41a9800247420d0c00108bd066e00090cc832b00048a14191800246420c5c0010a29062600091e4830b00048bb405f8002017a0bec0011fa105d600089f682d30004590415b800212b20acc0011571055600084a6829f0004551414980022bba09cc001162504ce0008b28823b000456f411780022bf2086c00107cd040600083e481e300043b940e780022c6a06dc001151502c60008acc812b1d34506409380021bec54e8b1b001e024c0b5803d01b6387405c8b5513462364462854b15ee1f2c04a88311806025c88880e7158e328c5594095800205ac58d861f1619024e00086fb153a2c6c0078b1d0162024c9d98e1d162e02e404a89a5133a25b45e5871f0272369425f855705ad024e37d80b115ee03c458e800f012624b44c689ad1ec61f5c6ab85b50a7a378c02583d708f6023428e85170202193c2a592870b2e168c07386188203155c308409380021c4437d80b115ee03c43448b1b163a2a740078bff00ca2d54563873f00aa3d8c3eb8d570b6a14f46f1804b07ae024c247851700621cd406a830480ab2ffc5aa84f11316265c5e58859119636048688293050a2464448874f00aa05b2058c0010df62c6c8ba80f10d122c7454e89eb0b1202c49d98e1d162e02e404a89a5133a269c4b68bcb10b21c7c8688da501ea1414147884d098e180c04e88ba8163000400785890df62c6c8ba80f10d122c742b480b111de26344d687d721a203d48a5810114ba24dc2e541018aaa1624344865d126a184c06691e881630004388800f0aaa1bec0788a9d163627ac5ff8c3700ca2d5456384f11aae02c455986a520ee05a4143896081e3000437d8b1b161a187c00086fb163645d45868b1d153a27ac007855701e20cfc57b836d0156267c31a89f9131a04043198035166e1cfc4b082870eea30dc5638ab3063600c41ca80cd0606031c35c40f1961a2c747b18d57021a2ffc0788094821b2c344d68a6d156648e494340f180022c6c0328ac7166e03c4559410180022c7458d898b17961dfc4c68bff0c6a21b44f593b3162e02e440188050c66005c32582991a5d03ae3ab80ea81e3010c0668598819335843368df6817b0df412040b18002173417e87cf1276317c1be80150b32102c13483a50b7e289c6f681710162137c8704041800226344c58917264e0b8402040b78fae07c46158854814f2ac41fb884480b300044fb8acd23ca0b8c1d8817d1a12375461180a7262e03d421482ab123a22f416a805500b213bc77a842480531cdc2b387a505720b72011c1e500463f24063838d0da5003e0008029001e) (q (ReplayFast.packedGroup 6 0x14c0b9858906fe1a2410e8103931a2ffc31c899710b2262c5e5899312be21b461b8c2b23ea0f145aa90d101ea10bc49a884d0206200428285070d6e005c3e3810b0e4d05ce57583c51b22197429e85d501d60fdc10e8aaa80ab499c04340538022008c02c8147006a014c0ee801100461d4c180815f0315014e3a98301019a1c44365805502e6014c3a983010d7e405400a8663019a0a5430941738d961c443a9830100aa03340b9805280ab1a2457180550fae1c0c8d6815f14f9014e0c0805302fd06068128e5a82ff26346158bd3024a252c0c340538b32005433181af01f6014a0b9c7530602057e29e815e80ab01544c64147819a19742ae861280b300d4008802300b22bc409982a1154a2b3c03288d7131a1c04570853d204a1c0c2f78aff151a1974023804b272a2aec6fa806f1ade04860fc82db040e0b3202cc03500221a2402c83d30826032407240d98a0a2132064c15500ca26b447783bd0c720fc468480f50852308c3c0879880b300d402c80c901b1041603280bc81b307747b280c10071032602c8035002214f4064814f0292045c0588189204a0ec40e940c9a49e03244e58a9515222a5c01383f10b76409480f899f1316265c5e58859130a1b5c05a40c9a49e1a2401180bd00ca23bc4c689ad0fae16d41f88dd51a12109c31e8775059e4e5487c40bda49e453c4e98ac1157e18dc2dd902518fe267c4c58997185618e442f8283179621642f8818121a21e6202cc059017a3d940088059017a493c2ae865d0b121a249cb8ed7019101660a780590456062a05ec0110baa14f432e924f017a2a441f880d9153e03ae8358ca881b300447b080230d7e0362074c3f1131605fc5e58985126902f62ae80110cba03a400880bd0045032668f80c8817b17542ae865d08a602f2074d07903fa1c0c76b8a7681b3175432e80bc819301944d688ef130a03d449a40bd8a7a25f49ca8bf2814f01945ec40718ea61afc92840358022008c338803502aa0f4c150849d0afa02f403880a709361304003803f090e1fc44d1899d134e23344ae8bcb10b230b438280f5100a232c153847f07ee290205ec15500460f4c26980e505c60fc40328915135a075c6848c6d007d00d601186712366004401180350aae02848058fb11e3e19ea053c0710aae0be40f186bf0ea60df41d483951ad500d600880230ce2029c05e805f131a262c4cb8bff11c62f2c42c80351396053c5488a971526493c3f88d8107e2170461384f1203e10942134035806a077205ec023016f155c055c0a103be402a053c011004601c62ab85cd1906197403880a70b9a3c7c0cf40a7986605cc80140718aae402a035c03500bf1f5c33a85c1136d00e63eb8035931a01949cb4011802207ac01a8ec3002200d4769862f014900d600881eb002206dc011822b002200d401c8a9b15ce04e44f383c500be1f5c4cf898d1326262c4cb8c2b0c6e18e45ff886d12be2f2c42c80a710aa252c86880f507d201ac7868b0f07761adc00b87c7120a1f644528505185a1c9c0de821880d704e45738a9b0c4a1f5c4c58c7d131a30dc5ff86390c6e0f144cf89e700461b2c38880cd12c2499c2cc80711b860a1c043803b15ea35d484e90ab0c7a163c172845c80bf279c09c8ae7056a2ac4022c0e9083500e60118011006a1b2c01c87d7131a262c5e58c7d00d618bc868805f008a05a443083e9128206d2022c7d7131a262c5e58c7d21a2017c30d822b019a011202fc77f022e06540d4805f19223df440186f1024101163eb898b1796434430d8071036a01140ac40718b32010a035c7d713162f2c4c68c3717fe2a540a489db16aa18d43bf83c5015643442d38633050a258443b828720e100e62e282b5152a05244ed83c515560fdc12d86ef067500d601a8a9b15ce04e44f38239158a4c4c46d8065131a3e8a01ac22b0072171494184cf09f605241e2803480731f5c4c680390036186c3178058803705240328abe8023008c008815509a60f4c15084d7003613a40f080e502b602f425b8071093602dc26b8155062e1e143c385af0c3e0334933806a80e3055430f8070817b084412d40a9978a089200dc4d7054205540ad801b01ca02a424d807580ea02de260800719b6505203ac6bf0ea603646258075075102a60ad84d7054205542aa856301521304003803f0d6e2d5430f89a5133a25b45e5871f1b4a12fc16b40a98ea61ebc0568473016d006e0aa806507e226b461f80a880230044753801103c2008c83c801b067e1f5c4c58ec3179602f40ad80c902ae3e2493f401b80223b0c00881e120f2008c0758bc5003503ae2aa815b13162f2c0648bc501d605a46318da700e20562075c98b179630ac30f807101d607c413c8103953e49bc42a40eb85fe1724934407185fa1f3c2aa8d371f621b0433080d500e1032618b87750f0e200c31e8641007502f63818a87282a29fa052c70301b5006e6ff87d68023008c0ad801b00222a9454d8a9713f21dd418b8c928023006c19f87d7131a30dc5ff8023002204cc58a8065078a2d54567861f0e7e0b142ab81df015a0dec0a980030a3219fc4ee81a303660312008c01b067e1f5c4c58c7d1796056c11580230192029409c81b9022e065405e8011037e01d402c40a58192006c19f87d713162f2c4c68bff1856056c011806501d602941d48615014e) (ReplayFast.packedGroup 6 0xd400b801103ba024c0244035802200d429e85d5176100d602a91b30266005c01a802280ab02c402a80488163015400b801101260772053c9d714c22aa2049c02300a21554055405580aa005c0118671013101560118011002e01540c580230022005c02a80598ce2014a02ac6710a7a127c2c48689042e378c249801500b201540a481b502b205a42a281bb10c1015602a87d70c4a276c55585cb0836096c49b85530aa2085414e40559856189402a40598ea6438a02ac9db12962aaa029c6251da5009e6919024801b005c00886890046009c006815509a60f4c15080e505c601941de88d711de26b40648d0907e224542098781084e1ad413f867114ba126c45e85cd05aa01e42d4400d802e008c00681330e022b8401ac6711c9d003600681dd001a014c01380170022008c338814900aa19a42ea81af01fa1c0c06d85c700960d3c0948db50349003600b800d1eca008c3388178801b014c013817b002e004405380650b6a26b402c8035001a01e604686691276041c065405980ca26b4344849f00b2193c6ea405980ca26b405389851f66091c49c86250b95014e00b8011272e2a440588689004619c402980bc80ab045c1f8811a80a31c043128ad0804f005c0088689004e055426983d3054203941718065135a03241f884130d6a236c889849a806b1c040494027802e009c01a8f65236607749cb8065135a00366ea8701001900d60138f65004e46cc01381dd004e00449cb8065135a1c0401a93b51a1100d6380870303fa0142013c0230d9619c402a8035154a053c548924f004d00d602a8011004619c400b803502662b3c5788aff00ca01e201ac5ef004619c429e8689006a016405840358046041405e924f11de00d41f8905f0ea60df442e4055804619c400b8055013305e40a74055804619c400b805500fb393c0994055804600442ea8671002e014c02c806500aa26b435f862527624b7a02cc2e30ce214f40c481490762151402c931708520b3c0d386a30c7a399c0b4875306fa1a6202cc8f111da23145e586e71a11015600880170046014c9278065135a3b142ea853d0d46069c0d88c3300aa1f3c1548f1f12fa01ba02ac06511de347c2144053804619c405889d3157e151420d8703154e085c53c4045852e0a32013c3f1152e053c4e58a950c6e16ec812899f1316265c80f8859004e1b5c4b0402798fa2f2c0a781e7152e272c54a80270c6e22dc31c8ca71442160c7604035806a0194477898d135a1f5c30783f1262e10a4684877d18460b3c0ae877519e246c201ac9d3157e2b0403e8ac8802f0044011803500b20dfc00b815509a60f4c1508413008a126c2a1841b096e0bf402384c1000e00fc35b8b55134626944ce85a112da2f2c17290c51b02232c402811f04920fa413a83a5075a052c08640478d7e1d4c0668301202a16bc00a9267010e0be2022c01702aa15f415083d300b2004434485890cba15740a384c1000e00fc35b8b550016269447789ad12da03d440288030e3e0fe406c400b90da002c38f401780b200d40088023002e2bc409989fb154a0f140228aff1ada18dc2dd9025133e26344cb863910b2011c59186b70daa25fc138888505ce0274244892b207e063407740478e7e1b2c38886bf06020c8c80a896109aa137400a82750dae198c03783e9204e0022022caa50022008c32e855d008a235c4c687010fae1c0c57085b5151a14f402393951bc6012c55d8c33092637d403782db03f21e9c1668207059227546d482cb02a20fa40be40458aba19740998613019a2c8c02280ed2365011661b8aa5157606ac170857312fd005e02c80350022005c4e58a95029e011454b80270b7640944c58997179631f442c8639194e434451083c7133e1d2436b8a9f07d23e4c06680550131011600b8035152a016400880230cba15740a38c93153e011438087d70e062a4c2da8a750a7a011c9ca8de300960aec7c98c33092612446fa8d4b01d60c0c037812f075e07e40a88a250029011635b8589029e272c344898d1326262c436895f179618e486888051006318c1fd884d0e061414283871f0e4e30b436a81bd1151005e01a80110046014c022801680fb18dc2dd9025133e262c6158749116e1bdc42a4017802e05d40a48117035206840b4902518fe1adc4c9898b04e242744af8bcb05ca0b9c8688d8108ba01f43818c2d115604c200bc6890d96040c00b87d7030216d408580c0802f0f144c6898b132e2f4c5ff8bcb10b2049431c8b5521a203d4278813d002e08f411f87031186225c0d68a42827b183c57c8961116e04863cc85f082071a244ed8ae315d6040c3eb87030b6a29f48d6810b8a7a057c6f1804b0cbe147c6fa9395027e01ba081c3c5131a262c4cb8bff179621645aa8017119643446c084f100fa12bc461816706550116029804503220774008865d004614f42ea870301b6011c9ca804b036a05646fa82e100de04841bb40458aba004432e805300b20dfc01a802302e6011408187010fae2b6c1e286b71dae49a455489ad05c204f2081c55d0cba16243448ed7020501160118011006a0164029817302161f5c38183c50baa14f42ae865d008e4e5402280eb07ee05fc53b404593de011455a417f9bc6012c15d8493092237d46a5806f025e07e40a88153002a1b0c10d410b80221754011803500b2))) (q (q (ReplayFast.packedGroup 6 0xb468f8703009e015402eca7d0c5e2a0a02ac00103b6008a014c001067e1f5c4c6898b17fe2f2c35991d50e7e1dd43bb91f10d7e31bc014402d80461c0401680512496013a016c02d0001014625a8000808f000402385572491011e0008023008e1c0c5088a8c808f008c0238d1f009e2f14238833f0f5e1f5c4c58bcb2825013e0008701157a2b5c36483b7276a0cea023c0010046229c0ad8047067e1f5c4c58bcb23aa1dd43bb831723e1011e02e8022806b157435f803480833514000403b8112000201cceeb270500d694c80008047072ca0b800100461bec57b8f631aae00d43eb90250a522ba40488894806b47a44f58ac7131a262c4cb803117fe2f2c42c8cd710c21b5c278896080630fc480f402781ea013a011c027004616240e58d1f0df62c745638ab315d20edc1748f631aae00c458680350c4a03a201ac001005e1f5a018cdf100cd00be07c8de2805741ac2144027800205940e5860b00473d8c00ecd570037286400040178eba0512009c55d0cba05dc118400f880a073a002c2f9041e0052000c0010be600140b5803d04e60074007883103e60d8c260800701ca1adc888849b0a964c9c4ce8b54801f00042f98005007a0074139816b001e01fc0f9836109ae03942748065125a005c24e8013093604ac1c5401794da023c11d400f800a09cc01e816b000217cc0078e1d00fe07cc1b080c3005613a44d1812b1fa6126a002c0170036126c15083d302aa001400085f306660d84274802300aa12742438027082616e42a18c7f005e130400386b716aa268c4ce892f12ba16845e58c95185a0b941598860805f104c24e802f125a097c0238070805f05540328625008e0392013c02f004e02da017c753015a077c0ab80d521dd008e00d83d300020d842748017000a17cc00783a1004601da00dc01b002e001400085f31c4200bc02a8f64805f006c78340238bca020200dc3630001001600b80050bda126c26b82a107a60554000801b06c2056c27480bb03d601d4072401b802e00141d080770742003c2f6849b09ae0a841e98155000217cc2f483610afa13a422681190176039400d84c120f6505200dc61f0aae00ea00bc0010be6005c00d83d305420d840cc84e9004e093200dc017000217cc0cb8363005d005e00284d707a6055400085f30c3e135c0aa804d1d5e337c28e85d301fe0d4c33983611c4a13a4025816f18ae357a008c75306fa1e9a002c07f000300140aa857d000200f400384c104e600ac0b586b70022126c2a58fe0802300043e5800502aa09cc0b580111062025c88880e5096e01941f5862511ae319c340841280230004002837902a9003630f84d6800b006c0008273007a008c00280310e02047433881a10fad0016000816b000a0144000816b0036001402980170046003404b87b712fa17bc29e883107ae2fcc33581b10d51003600b85ef0a7a0034002801b000220c40b5805307ae19ac9b0400d800a006c00b8001007a05ac011801d00a601540608bd90c4a0042002c017004619c40008005012e1edc33d806d00d22fcc02440058082005c011801b000209cc01e8c3b000a19c401c40058ce20814006803500ca02ac46b87bd0a821f040ab81150e02077c0f782070dd61bbc56d873f03aa09240024041802e008c338801b000209cc01e801d049602ac0354035801a01944c6805e8037000400d80171062199c38092eb0239006e00080171062199c0b5801b25d6014200dc0010cce20c45ab911126c217643e580230aaa19c405084491a15005e0008273007a008c00d833f0fae005c018c16b022e05a42a586b70081005e19f87d7131a2ffc0b58031002e1634315809f0e921d1c0f88b7b0c4a08fc170887d006a154c4bf4035986e033c1aa401b806a029401a801a80bb2f140244035800209cc01e816b004601740b481390d6e00d40a4854500823b7202ec00100ba05ac031c6250c3e2b9a02ec023006b158c2e9816108e611ac03180df06ad006e01180490e062a0c5e2801a8063187c587401b8c5e3b4a00bc98d00ca044a008c01b152900368858abc8003005c0088023001a00040aa83d30542009c01a838b09a605541e982a10936152c20d84b70ea619c4018840d011a0bf42f281af01f6441406f81b3033a294403786870ab2137a018c49b0ce21274243854b0c9e1afc3a9901502aa0dfc1be801500621cd42808157097e136428c82210146099469a857b0f0224b447b883e806b1afc3a9901509a6055402e80350826151420d84b700fa024c2ec807881271f3c80a837d002a00c439a818f1ee2136485e407d8d7e1d4c3d7897d1a6e119452f818f09be0c8201ac4d302aa15542e68d3714c212da013c1550982001c01f86b716aa26944ce896d17961c7c2fc8da48003005c0088689004600d400081dd1eca009c060862501262bc2013d1b30d1201f4013805e8127009c3eb407d878a17943808ad30c9e029c055836f0f72055c0ef903d0e7e0fa46214027878a26344c5899717fe30dc5e588590c562d5421790eb21a22974314889102da02ca000c035002e00440118671013219c403e86710042024c0ba811703420524327811b18fe000401383f907f61224378828f013a4272049c67100a61894338802113b6106c55580558a7a17bc0af8de300960dbc28f8df5278201bc0d882a2806b) (ReplayFast.packedGroup 6 0xebc2254025800214f42f7865d0aba4e5411687b712fa1dc403740218002001425a86711da6000400284b50c5e3b0a00ec00112fa1dc47d2806f0296037440c92b0802f000427b897d038d000e00082f7019a00940014005800a3d8a009c0010aae4cca002c1cb002e0014000800f05ee225401040058396004c6ab4003810e000c00284d50245004e000802b001e0bdc00b889506ea012c2f7853d267a378c0fb84bd00de10f41f18013005e057c6f7801d001233040f6812d0652031c1d780010172012c2f7853d097a114400782f7112a14e401684430a8615e462287f0805f1974019402d8002003c17b88950a7200bc030401380020dd402581f7267a01bc00980cd003a057a015c0010276005a012c001019a009200bc0171aad009613589870d8e3e943ab838e802f000450c860a801f003c012802b008e00c436c80168057003c012802b1671009600080251422003c1a9801702d600b40288625230e003a012cf631aae072c0008017143205ac010c6250a71007632f84cd0285005e000800f06a6007459c8d1f054a005c012805303b631bc0fd8b4b16762e742228a71066200e45cd844102e20b7c23080212341009601b8000802f0004007805116720d4c01285d900a607ec5a58c0d14e20cc45ce873f075e06c400b8c42805f00bc0004025804a014a028c35d02b10096000800f00a2009459c835303b631bc0fd8b4b1b1e2cec2228a71173a0cc452f81c102e2118430d813680a70e1400740518002003c01bcb3914220d7a00ec00f003a00dc20480310002003c1a98f6303a201243818f850ee214f42f7897d14f201bc06e81b101ee1a8c8fd863d1b3e1cfc62d404786ce29f201bc001003a003c1a983a31aae00b63f48000803b003c00e802d00630d9c06d402d803a00ac381805c8057000400782f506a603845168fef053604048e78f630ce2017c81980370f72011c093401d800200ac0998139031200740a4802d022e35cc0dc86fb096a039a015c00105ea003c1a9801d005500b600082f5001e0d4c13784f7007100ae3058039245a07ec360818503361b940288474803b0004453801c8047150c05a40178c7a400a00ac0010a7a17bc25a8375009607dc25e84fd01e1003e00a80a5002e005400781dd003320c429e85ef12e9005e00a80a50002005409c800f02d6005c508861b0291005e0e580158002005400780171062008c015804903f628441ba8f43169629c437086df01a64e3419884410e7e1eec1d781c5003203044cf401980320b2a015c001001e005400b8023007a12d4338802b0e0629f453c8a8714ee29fc174919e804720c4014801f0091005e00a800f007a05ac016833f0fae2634011861f002d008e00082f509ee008c9c68048805b0004007816b223a00c43808053096a4e5c9418adb1552275c5688b3d07d600b200fc0011062007c05f405f80020dac17a8fef01c207d42518157008f161423591fa807342340004031826a0002015c5ef0a7a20c45f24029800217bc29e82f509ee0dac045839f0d55008e00084f706d61dc47c286250c3e099c573401795ea152c3464015801e00f400a88311ec6355c29e8d610cda1bec000853d106200f405c8ac719ae0edc4d3899f10b216d435481a708520e8c511401581723d8c6ab86fb00022b1c58683b7133e17140ec400f8002003c011818b0e0212d408e400f80020054011800f0e062a343128a1115e1003e0158d1f002a008c00780290062005c4ce88ed0c4a335c4ed8aab15d6473436b862b05d226b411391a08063000463780528053008c01590790456017c9cb400f800200ac68f8015004600c4014800f0fae005c2da899d19ae1cfc0568f0b010900a60148000806300040118a1120f100ae00a802300561c0c018862514f900c61fa80008057000401188a70ce20122007c3f1131a262c4cb803117fe2f2c42c8cd71f66218400789850dae13c45b240298ea61afc62586c8802b0004011804700520054567802b0e062a3438081db15c100b635b82e9076e26344c5901f17fe238c4bf8b5d19ae0e1c2a38e150f8e06f4432402b876e2bc44fd8689066600ac59186b7057e35b457f90250b7642744c9898b133e0bbc4af8c7d0c721f1c452894302221224495903f031a196c03d85090df21c0c10c402b800231bc0088048802b00040168d1f008e008c00a802b002e262c3eb80c1096a0604087402b800200b400a83a9008e008c63780270eea2e344d788d91856060401c402780021d4c35f839505f61f0c8608086802b00b468f8029008e162432e80150e021c0c00b88ed13161f5c01389ad00560bcc1618aa915a20ba496c402b9a3e008c2ea853d00be0edc015405f8002076c53c4027971a21843c08d77004d005e5e58b5d171a218437792e3022a2ad200ac001005219740168d1f00461afc3a98015135e30ac3eb86c90b6a0d9429e8017272a01ba00ac65d0aba16243448b8d198e308c3ba8781072a1cdc39a884d09aa136c0bd8015217e0974027c07300dd00b60008047009e1c0402f80c1272e1b24016405f8e06013c01480470046004402a8a7f14fa29e4939809a80ab0e8c0004011800214f435f8753002e1ebc1b2808b0dbe119403781f501ae021c1178141002a3544008404f857e00a2016d3b521421f5a014c047036e056c02380230052)) (q (ReplayFast.packedGroup 5 0xec00280090542003400e84c10d6e004c01184130b16002c0ff4013800a0024006800f015213a2006c00501ca010c01d8005054203941f883b700121afc3a98067006a13a425b835b067a16a410880f306ed002601d8005001a0e2c004400d8012006c00283a10dc600cc02f8005001a00ea004c00507421b8c002801b0026000c003804707420a8401f86fd093a1304024853d006600b402a815f1bc6012c2f78345002a162c02d808d0cbe147c21e87a7136a400400482cf10b2069c017842b075e0112024c0050936104c2a186af091a02ba001c005000607aa009c0050742004c03b4047800a0e84371803b000a011c00d803307421abc150805f00a6104c2c586250017001432e855d00061304003803f10c2002c4d64047800a00ec26b80690099006e00283a10dc6001401d80410036104c02382a101ca0fc41db83a10d5e012424d854300ae0cf42f3832f0b42267432b865511ca26bc66b8639070e2e3404a82b10525015e00283a100aa01da028ceed1ba90126002803b0036104c02383a10bb218942ae865d00ee14f402584bd07c61842023c005074207ac00d86e28087001401d82a1000e00fc67c401b800a0e8400d807680830014269403b800a055201cc5570b090096023805d186600ea011c7cf006615740b18fb10d8219840a980c501a230cc011806b00722fd402b402388c2010200ec7530d7e4054021400f806201b41b98c33008e0142002c005001e00cc0124005801e00cc0028021003a008c41880970f6e0124000c5ef0a7a000461981b10d55008e00e816b00c60014338800f0066008a000c08b000101b60e1800080d704240004069a23a0002033cc6f00010196538800080c32844000405f912a000202ec8ff00010166453800080a718ec0004051a3760002023c0e300010116194800080730c94000403786620002019c2f7000100c60fd8000805f07b4000402d86ea0002015c001012e1ee4924401d8002007400782f7004b001401080a4803b000400e800f05ee0014011c049004300041ba88d4803b000400e8005096a016200ec001000a12d47538001001e00140108025002e0ea429e85ef0d1212d459c867105ee00ac3eb898d1316265c0168bd31796216409286390046201440387750c7a009c9ca801d18661b0436187a702a6011416e82bd05720eb2015c001001e001401080250a7a17bc25a8017167219c40158703030229f2011c3f907f60fdc55688b70242008a015c001132e21644c58bcb001e2ce400282f700560532016c001132e21644c58bcb001e2ce400282f7155600ae1fb8c89100a18f43ba939518661e9c1678045084e) (ReplayFast.packedGroup 4 0x14007800302d6002c24d854b001220c401e84c1002212dc00384e903d2039404b87b700020892003c00500760034209800f0016000c01e84c10d6e001c0108031005a0b7c03280370b420ebc7ef4011800a003c00180091062007c01485e2801b001400684b7001e000c0b5800b0936152c004803d09821adc015806101ca3fb4274400d800a003c02c800c801f001400180090742020c00c80050dc5002e01d8005000600244188b5701ca0edc01e84c10d6e001c0b5806908261fc42a2899d2222179a004c00500760de4001c00500760024209862500050026002800b0012003c006c20b09d1002e002803b000600341c54003800a0024150800b0936004400984130a86000c2608007007e005c00a849d039200cc0104017800a00ec02086b7082600cc1bf82a1096e162c02d91a1135a18dc31c82eb17fe21b43f88721075e0f1c12480b3039a108200ac009002e0042009c0050022002400784e9044a11c401280388023001400482a101ca003402181eb00ce13a400987751a1226bc46c85a900220892009c00501ca003402180090ea61afc00581eb0826126c15080270e6a0e543dc83a909aa004424e91ab00a225cc714863d009d003600280e50012010c00286bf0ea6019c62585e28017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449783 : (runProg 6 (evenMask 217) (s2449783,get4 s2449783 0) p2449783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h46 h51 h52 h58 h59 h61 h64 h76 h115 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449783 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3231,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z3941,Z894,Z894⟩,Z1547,(R u46 Z2285 46)⟩,⟨⟨(R u71 Z302 71),Z3422,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z4039,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u51 Z1749 51),Z2431⟩,⟨⟨Z512,Z3635,Z512,Z512⟩,⟨(R u121 Z1258 121),Z4132,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1958,(R u52 (R u51 Z2655 51) 52)⟩,⟨⟨(R u7 Z694 7),Z3837,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1436,(R (R Z2166 u110 110) u122 122),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3260 u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z935,Z3961,Z935,Z935⟩,(R Z1585 u96 96),(R u46 Z2333 46)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3491,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z4060,Z1105,Z1105⟩,Z1800,(R Z2482 u110 110)⟩,⟨⟨(R u76 Z568 76),Z3707,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨Z1303,Z4160,Z1303,Z1303⟩,(R u71 Z2004 71),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3875,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,Z2209,(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3319,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1000 u116 116),Z3983,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u65 Z1675 65),Z2385⟩,⟨⟨(R u65 Z411 65),Z3548,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1148 71),Z4080,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1860,(R u121 Z2522 121)⟩,⟨⟨Z607,Z3749,Z607,Z607⟩,(R Z1348 u59 59),Z2064,Z2758⟩,⟨⟨(R u1 Z809 1),Z3900,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1492 32),Z2231,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3373,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z4001,Z1037,Z1037⟩,Z1718,Z2411⟩,⟨⟨(R u76 Z463 76),Z3589,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1220 57),Z4112,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1901 u69 69),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3792,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u32 Z1386 32),(R u121 Z2106 121),Z2787⟩,⟨⟨Z858,Z3920,Z858,Z858⟩,(R Z1529 u96 96),Z2260,(R (R Z3099 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3235 u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z900,Z3947,Z900,Z900⟩,Z1553,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3441,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z4045,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u51 Z1760 51),Z2435⟩,⟨⟨Z526,Z3645,Z526,Z526⟩,⟨Z1269,Z4138,Z1269,Z1269⟩,(R u7 Z1977 7),(R u52 Z2662 52)⟩,⟨⟨(R u7 Z701 7),Z3854,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1451 u61 61),Z2170,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z3292 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z950 u115 115),Z3965,(R Z950 u115 115),(R Z950 u115 115)⟩,(R (R u32 Z1610 32) u64 64),(R u46 Z2337 46)⟩,⟨⟨(R u1 Z376 1),Z3501,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),Z4065,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1829,Z2486⟩,⟨⟨(R u76 Z575 76),Z3713,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1317 u122 122),Z4167,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2022,Z2729⟩,⟨⟨(R u32 Z749 32),Z3880,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1478 u125 125),Z2217,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3323,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1004,Z3987,Z1004,Z1004⟩,(R u65 Z1682 65),Z2390⟩,⟨⟨Z431,Z3563,Z431,Z431⟩,⟨(R u71 Z1155 71),Z4085,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1874 u5 5),(R Z2537 u115 115)⟩,⟨⟨Z613,Z3756,Z613,Z613⟩,Z1370,(R u57 Z2074 57),Z2762⟩,⟨⟨(R u65 Z824 65),Z3906,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1497 32),Z2240,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3380,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z4009,Z1045,Z1045⟩,Z1725,Z2415⟩,⟨⟨Z486,Z3602,Z486,Z486⟩,⟨(R u57 Z1229 57),Z4116,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u46 (R u6 Z1914 6) 46),(R u52 (R u51 Z2597 51) 52)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3803,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1403,Z2117,(R u120 Z2792 120)⟩,⟨⟨Z868,Z3924,Z868,Z868⟩,Z1534,(R u76 Z2264 76),(R Z3103 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3244,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u51 Z907 51),Z3951,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1575,(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3469,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4049,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1774,Z2442⟩,⟨⟨(R u76 Z558 76),Z3663,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨Z1275,Z4144,Z1275,Z1275⟩,(R u71 Z1991 71),Z2700⟩,⟨⟨(R u71 Z714 71),Z3861,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1455,(R Z2193 u59 59),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z3298 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u52 Z960 52),Z3973,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1640,(R u46 Z2342 46)⟩,⟨⟨(R u1 Z383 1),Z3517,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1126 7),Z4069,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1838,(R u57 Z2493 57)⟩,⟨⟨(R u76 Z579 76),Z3721,(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1321 u122 122),Z2042,Z2742⟩,⟨⟨(R u76 Z778 76),Z3884,(R u76 Z778 76),(R u76 Z778 76)⟩,(R u32 Z1482 32),Z2221,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3331,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1017,Z3993,Z1017,Z1017⟩,Z1693,Z2396⟩,⟨⟨(R u76 Z448 76),Z3569,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u32 Z1168 32),Z4102,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1883,(R u52 Z2554 52)⟩,⟨⟨Z622,Z3762,Z622,Z622⟩,Z1374,(R u57 Z2081 57),(R Z2779 u56 56)⟩,⟨⟨(R u65 Z834 65),Z3910,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1512,Z2252,(R Z3050 u115 115)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3386,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1054 u69 69),Z4013,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1733,Z2420⟩,⟨⟨(R Z496 u12 12),Z3616,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u57 Z1235 57),Z4122,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u46 (R u6 Z1925 6) 46),(R u51 Z2606 51)⟩,⟨⟨(R u70 Z667 70),Z3810,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1410,(R u46 Z2122 46),Z2797⟩,⟨⟨Z876,Z3930,Z876,Z876⟩,(R u32 Z1538 32),(R u76 Z2268 76),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3255,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z3957,Z919,Z919⟩,(R Z1581 u96 96),(R Z2328 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3479,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z4054,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1796 u115 115),Z2469⟩,⟨⟨(R u76 Z563 76),Z3686,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨(R Z1294 u58 58),Z4150,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1999 71),Z2707⟩,⟨⟨(R u71 Z723 71),Z3866,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2197,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z3307 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,Z3977,Z980,Z980⟩,(R u1 Z1656 1),(R u46 Z2348 46)⟩,⟨⟨(R u65 Z403 65),Z3524,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1139 71),Z4075,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1849 u116 116),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z596,Z3729,Z596,Z596⟩,(R Z1344 u59 59),(R u120 Z2049 120),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3896,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2225,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3339,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),Z3997,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,Z2404⟩,⟨⟨Z454,Z3575,Z454,Z454⟩,⟨(R u120 Z1196 120),Z4106,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1890,Z2577⟩,⟨⟨(R Z630 u69 69),Z3780,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1379,(R u121 Z2098 121),(R u120 Z2783 120)⟩,⟨⟨Z847,Z3916,Z847,Z847⟩,Z1517,(R u76 Z2256 76),Z3084⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3413,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),Z4034,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1744,Z2425⟩,⟨⟨(R u76 Z504 76),Z3623,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R u121 Z1251 121),Z4127,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1944 70),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z682 u110 110),Z3823,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u76 Z1417 76),(R Z2141 u58 58),(R u51 Z2818 51)⟩,⟨⟨Z884,Z3936,Z884,Z884⟩,(R u32 Z1543 32),(R u46 Z2278 46),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z896,Z3942,Z896,Z896⟩,Z1549,Z2287⟩,⟨⟨(R u71 Z303 71),Z3424,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),Z4040,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1751,Z2432⟩,⟨⟨Z513,Z3637,Z513,Z513⟩,⟨(R u121 Z1260 121),Z4133,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1965 7),(R u52 (R u51 Z2656 51) 52)⟩,⟨⟨(R u7 Z695 7),Z3839,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1445,(R Z2167 u122 122),(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z35,(R Z3261 u125 125),Z35,Z35⟩,⟨(R Z947 u115 115),Z3962,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u32 Z1590 32),(R u46 Z2334 46)⟩,⟨⟨Z368,Z3495,Z368,Z368⟩,⟨Z1110,Z4061,Z1110,Z1110⟩,Z1821,(R Z2483 u110 110)⟩,⟨⟨(R u76 Z569 76),Z3708,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨Z1306,Z4161,Z1306,Z1306⟩,Z2005,Z2723⟩,⟨⟨(R u71 Z732 71),Z3876,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1475,Z2211,(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3320,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1001 u116 116),Z3984,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u65 Z1676 65),Z2387⟩,⟨⟨(R u65 Z412 65),Z3550,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1150 71),Z4081,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1864,(R u121 Z2523 121)⟩,⟨⟨Z609,Z3750,Z609,Z609⟩,Z1353,(R u57 Z2067 57),Z2759⟩,⟨⟨(R u1 Z811 1),Z3901,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1493 32),Z2234,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3375,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,Z4002,Z1039,Z1039⟩,Z1721,Z2412⟩,⟨⟨Z466,Z3591,Z466,Z466⟩,⟨(R u57 Z1223 57),Z4113,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1904 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3794,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1388 32),(R u121 Z2107 121),Z2788⟩,⟨⟨Z860,Z3921,Z860,Z860⟩,(R Z1530 u96 96),Z2261,(R (R Z3100 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3236 u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u51 Z902 51),Z3948,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1571,Z2315⟩,⟨⟨(R u71 Z311 71),Z3443,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1079,Z4046,Z1079,Z1079⟩,(R u51 Z1763 51),(R u46 Z2436 46)⟩,⟨⟨(R u76 Z554 76),Z3651,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1270,Z4139,Z1270,Z1270⟩,(R u7 Z1978 7),(R u52 Z2663 52)⟩,⟨⟨(R u7 Z703 7),Z3858,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1452 u61 61),Z2177,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3293,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z3966,Z951,Z951⟩,(R (R u32 Z1611 32) u64 64),(R u46 Z2339 46)⟩,⟨⟨(R u1 Z377 1),Z3505,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1120 7),Z4066,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1830,(R Z2487 u110 110)⟩,⟨⟨(R u76 Z576 76),Z3716,(R u76 Z576 76),(R u76 Z576 76)⟩,(R Z1318 u122 122),(R Z2034 u56 56),Z2730⟩,⟨⟨(R u32 Z755 32),Z3881,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1479 u125 125),Z2218,(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3325,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1006,Z3988,Z1006,Z1006⟩,(R u65 Z1684 65),Z2392⟩,⟨⟨Z440,Z3564,Z440,Z440⟩,⟨(R u71 Z1156 71),Z4087,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1876 u5 5),Z2541⟩,⟨⟨Z616,Z3757,Z616,Z616⟩,Z1371,(R u57 Z2076 57),Z2770⟩,⟨⟨(R u65 Z826 65),Z3907,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1499,(R Z2245 u12 12),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3382,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z4010,Z1048,Z1048⟩,Z1727,Z2416⟩,⟨⟨Z490,Z3613,Z490,Z490⟩,⟨(R u57 Z1231 57),Z4118,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1915 6),(R u52 (R u51 Z2598 51) 52)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3805,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u76 Z1404 76),(R u46 Z2118 46),(R u120 Z2793 120)⟩,⟨⟨Z872,Z3925,Z872,Z872⟩,(R u32 Z1535 32),(R u76 Z2265 76),(R (R Z3104 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3245,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z3952,Z909,Z909⟩,Z1576,(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3470,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z4051,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1777,(R u46 Z2448 46)⟩,⟨⟨(R u76 Z559 76),Z3665,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R Z1291 u58 58),Z4145,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1993 71),Z2701⟩,⟨⟨(R u71 Z717 71),Z3862,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,(R Z2194 u59 59),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z3301 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u52 Z964 52),Z3974,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u1 Z1644 1),(R u46 Z2343 46)⟩,⟨⟨(R u1 Z386 1),Z3519,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1127 7),Z4070,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1846 u116 116),(R u57 Z2496 57)⟩,⟨⟨Z580,Z3722,Z580,Z580⟩,Z1322,(R u120 Z2043 120),Z2745⟩,⟨⟨(R Z789 u96 96),Z3885,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1483 32),Z2222,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3333,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,Z3994,Z1019,Z1019⟩,Z1695,Z2398⟩,⟨⟨(R u76 Z450 76),Z3570,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u32 Z1174 32),Z4103,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1884,(R Z2566 u58 58)⟩,⟨⟨Z625,Z3763,Z625,Z625⟩,Z1375,(R u57 Z2083 57),(R u120 Z2780 120)⟩,⟨⟨(R u65 Z837 65),Z3911,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1513,(R u76 Z2253 76),Z3052⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3388,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1056 u69 69),Z4014,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1736,Z2421⟩,⟨⟨(R Z498 u12 12),Z3618,(R Z498 u12 12),(R Z498 u12 12)⟩,⟨Z1237,Z4123,Z1237,Z1237⟩,(R u70 Z1935 70),(R u51 Z2607 51)⟩,⟨⟨(R u70 Z670 70),Z3811,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u76 Z1411 76),(R u46 Z2124 46),Z2804⟩,⟨⟨Z878,Z3933,Z878,Z878⟩,(R u32 Z1539 32),(R u76 Z2269 76),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3257,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z3958,Z925,Z925⟩,(R Z1582 u96 96),(R u46 Z2330 46)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3486,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z4055,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1797 u115 115),Z2470⟩,⟨⟨(R u76 Z565 76),Z3689,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R Z1295 u58 58),Z4151,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2000 71),Z2710⟩,⟨⟨(R u71 Z726 71),Z3868,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,Z2198,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3313 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z3978,Z982,Z982⟩,Z1661,(R u46 Z2351 46)⟩,⟨⟨(R u65 Z405 65),Z3531,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z4076,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1850 u116 116),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z599,Z3735,Z599,Z599⟩,(R Z1345 u59 59),(R u120 Z2051 120),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z802 1),Z3897,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2226,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3341,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z3998,Z1032,Z1032⟩,Z1710,Z2406⟩,⟨⟨Z457,Z3577,Z457,Z457⟩,⟨(R u120 Z1202 120),Z4108,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1892,Z2586⟩,⟨⟨Z633,Z3786,Z633,Z633⟩,(R u32 Z1380 32),(R u121 Z2100 121),Z2784⟩,⟨⟨Z850,Z3917,Z850,Z850⟩,Z1525,Z2257,Z3085⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3415,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1065 6),Z4036,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,Z2427⟩,⟨⟨(R u76 Z506 76),Z3625,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R u121 Z1252 121),Z4129,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1947 70),(R u52 (R u51 Z2649 51) 52)⟩,⟨⟨Z686,Z3830,Z686,Z686⟩,(R u76 Z1421 76),Z2152,Z2820⟩,⟨⟨Z886,Z3937,Z886,Z886⟩,(R u32 Z1544 32),(R u46 Z2280 46),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z897,Z3945,Z897,Z897⟩,Z1550,Z2289⟩,⟨⟨(R u71 Z308 71),Z3425,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),Z4041,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u51 Z1752 51),Z2433⟩,⟨⟨Z516,Z3641,Z516,Z516⟩,⟨(R u121 Z1261 121),Z4135,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1973 7),(R u52 (R u51 Z2657 51) 52)⟩,⟨⟨(R u7 Z697 7),Z3840,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1449,(R (R Z2168 u110 110) u122 122),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3263 u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z948 u115 115),Z3963,(R Z948 u115 115),(R Z948 u115 115)⟩,(R u32 Z1601 32),(R u46 Z2335 46)⟩,⟨⟨(R u1 Z370 1),Z3498,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),Z4062,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1826,(R Z2484 u110 110)⟩,⟨⟨(R u76 Z570 76),Z3710,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨Z1307,Z4165,Z1307,Z1307⟩,Z2011,(R Z2724 u61 61)⟩,⟨⟨Z735,Z3877,Z735,Z735⟩,(R Z1476 u125 125),Z2214,(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3321,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1002 u116 116),Z3985,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u65 Z1679 65),Z2388⟩,⟨⟨Z417,Z3557,Z417,Z417⟩,⟨(R u71 Z1152 71),Z4082,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1866,(R u121 Z2531 121)⟩,⟨⟨Z610,Z3752,Z610,Z610⟩,Z1360,(R u57 Z2070 57),Z2760⟩,⟨⟨Z814,Z3902,Z814,Z814⟩,(R u32 Z1494 32),Z2235,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3376,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z4005,Z1041,Z1041⟩,Z1722,Z2413⟩,⟨⟨Z472,Z3593,Z472,Z472⟩,⟨(R u57 Z1225 57),Z4114,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1905,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3795,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1390,(R u121 Z2109 121),(R u120 Z2790 120)⟩,⟨⟨Z863,Z3922,Z863,Z863⟩,(R Z1531 u96 96),(R u76 Z2262 76),(R Z3101 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3237 u59 59) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z3949,Z903,Z903⟩,Z1572,Z2317⟩,⟨⟨(R u71 Z312 71),Z3445,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4047,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1768,(R u46 Z2437 46)⟩,⟨⟨(R u76 Z556 76),Z3656,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1271,Z4140,Z1271,Z1271⟩,Z1979,(R u52 Z2667 52)⟩,⟨⟨(R u7 Z704 7),Z3859,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1453 u61 61),Z2183,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z3295 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z3969,Z952,Z952⟩,(R (R u32 Z1612 32) u64 64),(R u46 Z2340 46)⟩,⟨⟨(R u1 Z379 1),Z3510,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),Z4067,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1832,Z2488⟩,⟨⟨(R u76 Z577 76),Z3718,(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1319 u122 122),Z2038,Z2736⟩,⟨⟨(R Z761 u12 12),Z3882,(R Z761 u12 12),(R Z761 u12 12)⟩,(R Z1480 u125 125),Z2219,(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨⟨Z190,Z3327,Z190,Z190⟩,⟨Z1011,Z3991,Z1011,Z1011⟩,(R u65 Z1685 65),Z2393⟩,⟨⟨(R Z442 u12 12),Z3566,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨Z1158,Z4088,Z1158,Z1158⟩,Z1880,Z2548⟩,⟨⟨Z618,Z3758,Z618,Z618⟩,Z1372,(R u57 Z2078 57),Z2771⟩,⟨⟨(R u65 Z830 65),Z3908,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2250,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3384,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z4011,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1730,Z2418⟩,⟨⟨Z493,Z3614,Z493,Z493⟩,⟨(R u57 Z1232 57),Z4120,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1921 6),(R u52 (R u51 Z2600 51) 52)⟩,⟨⟨(R u70 Z661 70),Z3806,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1405,Z2119,(R u120 Z2794 120)⟩,⟨⟨Z873,Z3926,Z873,Z873⟩,(R u32 Z1536 32),Z2266,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3247,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u51 Z913 51),Z3955,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1578,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3471,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z4052,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,(R u46 Z2450 46)⟩,⟨⟨(R u76 Z560 76),Z3670,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R Z1292 u58 58),Z4146,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1994 71),Z2703⟩,⟨⟨(R u71 Z720 71),Z3863,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,(R Z2195 u59 59),(R u120 Z2888 120)⟩⟩,⟨⟨⟨Z88,Z3302,Z88,Z88⟩,⟨Z972,Z3975,Z972,Z972⟩,(R u1 Z1647 1),(R u46 Z2345 46)⟩,⟨⟨(R u65 Z396 65),Z3521,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),Z4072,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1847,(R u57 Z2497 57)⟩,⟨⟨Z583,Z3724,Z583,Z583⟩,Z1334,(R u120 Z2045 120),(R Z2747 u125 125)⟩,⟨⟨Z792,Z3886,Z792,Z792⟩,(R u32 Z1484 32),Z2223,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3335,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z3995,Z1022,Z1022⟩,Z1696,Z2399⟩,⟨⟨(R u76 Z451 76),Z3572,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R Z1186 u56 56),Z4104,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1886,Z2573⟩,⟨⟨(R Z627 u69 69),Z3776,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1376 32),(R u121 Z2093 121),(R u120 Z2781 120)⟩,⟨⟨Z840,Z3912,Z840,Z840⟩,Z1514,Z2254,(R u52 Z3072 52)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3390,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z4032,Z1057,Z1057⟩,Z1741,Z2422⟩,⟨⟨(R u76 Z501 76),Z3619,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u121 Z1246 121),Z4124,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1938 70),(R u51 Z2610 51)⟩,⟨⟨(R u70 Z673 70),Z3816,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u76 Z1415 76),(R u46 Z2128 46),Z2806⟩,⟨⟨Z880,Z3934,Z880,Z880⟩,(R u32 Z1540 32),Z2270,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3258 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z3959,Z926,Z926⟩,(R Z1583 u96 96),(R u46 Z2331 46)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3488,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4056,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1798 u115 115),Z2471⟩,⟨⟨(R u76 Z566 76),Z3690,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1296,Z4152,Z1296,Z1296⟩,(R u71 Z2002 71),Z2713⟩,⟨⟨(R u71 Z727 71),Z3873,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,Z2201,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3317,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z988,Z3981,Z988,Z988⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨(R u65 Z408 65),Z3545,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1144 71),Z4078,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1851 u116 116),(R u57 Z2505 57)⟩,⟨⟨(R Z601 u5 5),Z3739,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1346 u59 59),(R u120 Z2054 120),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z804 1),Z3898,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,Z2228,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3352,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z3999,Z1034,Z1034⟩,Z1715,Z2409⟩,⟨⟨(R u76 Z459 76),Z3578,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R Z1210 u96 96),Z4110,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1895,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3787,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1382 32),(R u121 Z2102 121),Z2785⟩,⟨⟨Z854,Z3918,Z854,Z854⟩,Z1526,(R u76 Z2258 76),Z3088⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3417,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1067 6),Z4037,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1747,Z2429⟩,⟨⟨(R u76 Z507 76),Z3632,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R u121 Z1255 121),Z4130,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1950 70),(R u52 (R u51 Z2650 51) 52)⟩,⟨⟨(R u7 Z688 7),Z3833,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1423 u96 96),Z2158,Z2821⟩,⟨⟨Z889,Z3938,Z889,Z889⟩,Z1545,(R u46 Z2281 46),(R (R Z3210 u110 110) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z3946,Z898,Z898⟩,Z1552,Z2294⟩,⟨⟨(R u71 Z309 71),Z3427,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),Z4043,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u51 Z1754 51),Z2434⟩,⟨⟨Z519,Z3644,Z519,Z519⟩,⟨Z1263,Z4137,Z1263,Z1263⟩,(R u7 Z1976 7),(R u52 Z2661 52)⟩,⟨⟨(R u7 Z700 7),Z3841,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1450 u61 61),(R (R Z2169 u110 110) u122 122),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3291,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z949 u115 115),Z3964,(R Z949 u115 115),(R Z949 u115 115)⟩,(R (R u32 Z1609 32) u64 64),(R u46 Z2336 46)⟩,⟨⟨(R u1 Z373 1),Z3500,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z4063,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1827,(R Z2485 u110 110)⟩,⟨⟨(R u76 Z574 76),Z3712,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1312,Z4166,Z1312,Z1312⟩,Z2016,(R Z2726 u61 61)⟩,⟨⟨Z739,Z3879,Z739,Z739⟩,(R Z1477 u125 125),Z2216,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨Z141,Z3322,Z141,Z141⟩,⟨(R Z1003 u116 116),Z3986,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u65 Z1681 65),Z2389⟩,⟨⟨Z421,Z3559,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4083,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1869,(R u121 Z2532 121)⟩,⟨⟨Z612,Z3754,Z612,Z612⟩,Z1369,(R u57 Z2072 57),Z2761⟩,⟨⟨(R u65 Z821 65),Z3905,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1496 32),Z2237,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3378,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1043,Z4006,Z1043,Z1043⟩,Z1724,Z2414⟩,⟨⟨Z474,Z3596,Z474,Z474⟩,⟨(R u57 Z1226 57),Z4115,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1912 6),(R u52 (R u51 Z2595 51) 52)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3801,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R u32 Z1393 32),Z2112,(R u120 Z2791 120)⟩,⟨⟨Z866,Z3923,Z866,Z866⟩,(R Z1533 u96 96),Z2263,(R (R Z3102 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3243,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u51 Z905 51),Z3950,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1573,Z2320⟩,⟨⟨(R u71 Z313 71),Z3446,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4048,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1773,(R u46 Z2439 46)⟩,⟨⟨(R u76 Z557 76),Z3661,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨Z1272,Z4142,Z1272,Z1272⟩,(R u71 Z1988 71),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u7 Z706 7),Z3860,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1454 u61 61),(R Z2191 u59 59),Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3296,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u52 Z958 52),Z3970,(R u52 Z958 52),(R u52 Z958 52)⟩,(R (R u32 Z1613 32) u64 64),(R u46 Z2341 46)⟩,⟨⟨(R u1 Z382 1),Z3512,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1124 7),Z4068,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1836,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u76 Z578 76),Z3719,(R u76 Z578 76),(R u76 Z578 76)⟩,(R Z1320 u122 122),(R u120 Z2040 120),Z2739⟩,⟨⟨(R u76 Z772 76),Z3883,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1481,Z2220,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3328,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,Z3992,Z1013,Z1013⟩,Z1687,Z2394⟩,⟨⟨(R Z443 u12 12),Z3568,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨Z1163,Z4089,Z1163,Z1163⟩,Z1881,(R u52 Z2553 52)⟩,⟨⟨Z619,Z3760,Z619,Z619⟩,Z1373,(R u57 Z2080 57),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z832 65),Z3909,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1506,Z2251,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3385,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z4012,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,Z2419⟩,⟨⟨(R Z495 u12 12),Z3615,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u57 Z1234 57),Z4121,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u46 (R u6 Z1923 6) 46),(R u52 (R u51 Z2601 51) 52)⟩,⟨⟨(R u70 Z664 70),Z3809,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u76 Z1409 76),Z2121,Z2796⟩,⟨⟨Z875,Z3929,Z875,Z875⟩,(R u32 Z1537 32),(R u76 Z2267 76),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3254,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u51 Z916 51),Z3956,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1579,(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3472,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z4053,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1795 u115 115),(R Z2460 u64 64)⟩,⟨⟨(R u76 Z561 76),Z3684,(R u76 Z561 76),(R u76 Z561 76)⟩,⟨(R Z1293 u58 58),Z4148,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1997 71),Z2704⟩,⟨⟨(R u71 Z721 71),Z3864,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1459,(R Z2196 u59 59),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z3304 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z978,Z3976,Z978,Z978⟩,(R u1 Z1653 1),(R u46 Z2346 46)⟩,⟨⟨(R u65 Z399 65),Z3522,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),Z4074,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1848 u116 116),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z590,Z3725,Z590,Z590⟩,Z1336,Z2048,(R Z2748 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3895,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1485 32),Z2224,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3337,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z3996,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,Z2401⟩,⟨⟨Z453,Z3574,Z453,Z453⟩,⟨(R u120 Z1193 120),Z4105,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1889,Z2574⟩,⟨⟨(R Z628 u69 69),Z3778,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1377,(R u121 Z2096 121),(R u120 Z2782 120)⟩,⟨⟨Z845,Z3915,Z845,Z845⟩,Z1516,Z2255,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3412,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z4033,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1742,Z2424⟩,⟨⟨(R u76 Z503 76),Z3620,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u121 Z1249 121),Z4125,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1941 70),(R u51 Z2613 51)⟩,⟨⟨(R u70 Z676 70),Z3817,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,(R u46 Z2130 46),(R u51 Z2817 51)⟩,⟨⟨Z882,Z3935,Z882,Z882⟩,(R u32 Z1541 32),Z2276,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3259 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z3960,Z929,Z929⟩,(R Z1584 u96 96),(R u46 Z2332 46)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3489,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z4058,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1799,Z2481⟩,⟨⟨(R u76 Z567 76),Z3696,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨Z1300,Z4159,Z1300,Z1300⟩,(R u71 Z2003 71),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3874,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2204,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3318,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z999 u116 116),Z3982,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u65 Z1673 65),Z2383⟩,⟨⟨(R u65 Z409 65),Z3546,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1146 71),Z4079,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,(R u121 Z2519 121)⟩,⟨⟨(R Z602 u5 5),Z3746,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1347 u59 59),Z2059,Z2753⟩,⟨⟨(R u1 Z806 1),Z3899,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,Z2229,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3372,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4000,Z1035,Z1035⟩,Z1716,Z2410⟩,⟨⟨(R u76 Z460 76),Z3579,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1216,Z4111,Z1216,Z1216⟩,(R Z1900 u69 69),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3789,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1384,(R u121 Z2104 121),Z2786⟩,⟨⟨Z856,Z3919,Z856,Z856⟩,(R Z1528 u96 96),(R u76 Z2259 76),Z3097⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3418,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4038,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1748,Z2430⟩,⟨⟨(R u76 Z510 76),Z3633,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R u121 Z1257 121),Z4131,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1952 u110 110),(R u52 (R u51 Z2651 51) 52)⟩,⟨⟨(R u7 Z691 7),Z3835,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,(R (R Z2164 u110 110) u122 122),(R u51 Z2823 51)⟩,⟨⟨Z892,Z3939,Z892,Z892⟩,Z1546,(R u46 Z2283 46),Z3211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449783 ok2449783)
