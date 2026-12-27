import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 136902151184565) (lf 1071986469458493610) (lf 16107315312)) (node (lf 1712273) (lf 106115691323553) (lf 208915598770236) (lf 109964048269376)) (node (lf 12819095703) (lf 14027448523) (lf 3375413) (lf 12819095703)) (node (lf 11611234469) (lf 139103053766861) (lf 12483338298) (lf 11611234469))) (node (node (lf 1613957) (lf 1548349) (lf 132507192090855) (lf 138548666662936)) (node (lf 10256524826167014998022) (lf 109964384813188) (lf 140754602934462) (lf 123159932829786)) (node (lf 11476983971) (lf 132505178579145) (lf 3457353) (lf 11476983971)) (node (lf 12819243183) (lf 1008928926708908190) (lf 11274616839) (lf 12819243183))) (node (node (lf 368657) (lf 9298023808194401697964) (lf 8855513644349823500462) (lf 102266661453876)) (node (lf 1269787) (lf 128107132035269) (lf 141303956119745) (lf 16913318012)) (node (lf 100617059377319) (lf 6510288921) (lf 3473761) (lf 100617059377319)) (node (lf 7084346957107568115856) (lf 195720318353444) (lf 1916935) (lf 7084346957107568115856))) (node (node (lf 1433745) (lf 105015911309471) (lf 2072825) (lf 1884342)) (node (lf 12684861595) (lf 981897982156300482) (lf 3178765) (lf 12684861595)) (node (lf 128105521160359) (lf 999920078253801626) (lf 3187075) (lf 128105521160359)) (node (lf 104465886920854) (lf 132506789404873) (lf 1491089) (lf 104465886920854)))) (node (node (node (lf 1204359) (lf 9150449853405299277976) (lf 8389533805) (lf 16912621692)) (node (lf 10134659219) (lf 9445602264933595480224) (lf 17249050861) (lf 15705047104)) (node (lf 35736342749209) (lf 13893198023) (lf 3506485) (lf 35736342749209)) (node (lf 12685025453) (lf 1826911) (lf 15033475168) (lf 12685025453))) (node (node (lf 581639) (lf 35738221977645) (lf 140203907735783) (lf 102265856147496)) (node (lf 819742003734659206) (lf 12027628456416746422278) (lf 141304359002353) (lf 16644784218)) (node (lf 3557072931) (lf 8855378520966094717072) (lf 3391829) (lf 3557072931)) (node (lf 16040452267) (lf 12986944728738600517664) (lf 1490951) (lf 16040452267))) (node (node (lf 1679505) (lf 1564735) (lf 13577312605488510992464) (lf 123157382692916)) (node (lf 120407060603027) (lf 8560262142083443769480) (lf 3162371) (lf 16913350780)) (node (lf 127005875298467) (lf 136904298930329) (lf 3424613) (lf 127005875298467)) (node (lf 1482805) (lf 131407277777063) (lf 2031751) (lf 1482805))) (node (node (lf 1695879) (lf 140200551833775) (lf 17249018089) (lf 16912924796)) (node (lf 12684861589) (lf 14027432139) (lf 3211535) (lf 12684861589)) (node (lf 1400875) (lf 122060489179290) (lf 3441021) (lf 1400875)) (node (lf 31339638497305) (lf 128108608430249) (lf 12886089792) (lf 31339638497305)))) (node (node (node (lf 1597587) (lf 105016045559963) (lf 132507057873101) (lf 12215058456)) (node (lf 1220629) (lf 13624713411) (lf 16980353213) (lf 17047224384)) (node (lf 106113677910169) (lf 16040714439) (lf 3522875) (lf 106113677910169)) (node (lf 15906349229) (lf 6510338079) (lf 1917061) (lf 15906349229))) (node (node (lf 1630343) (lf 106115557187741) (lf 140203907735727) (lf 123156577386536)) (node (lf 84628054252196339615170568) (lf 127007486173379) (lf 141304358969569) (lf 15705309280)) (node (lf 3557138469) (lf 186922882859028) (lf 3539285) (lf 3557138469)) (node (lf 1450033) (lf 141302345441441) (lf 12886007872) (lf 1450033))) (node (node (lf 1679517) (lf 106115691405487) (lf 13577312604388730732592) (lf 16644472884)) (node (lf 120409073901723) (lf 129206509478091) (lf 3449251) (lf 17047617648)) (node (lf 1384489) (lf 136354476007576) (lf 3285391) (lf 1384489)) (node (lf 1387141674136010772) (lf 1071984270166769830) (lf 2080903) (lf 1387141674136010772))) (node (node (lf 927837191354318982) (lf 1581121) (lf 16712016057) (lf 119859250413626)) (node (lf 2214846487) (lf 14027432133) (lf 3277079) (lf 2214846487)) (node (lf 129205167038635) (lf 6241869901) (lf 3383707) (lf 129205167038635)) (node (lf 101717107974297) (lf 136904835670185) (lf 14630920282) (lf 101717107974297)))) (node (node (node (lf 303109) (lf 104466222637210) (lf 1135037413930401964) (lf 15436283928)) (node (lf 99516071190675) (lf 565315) (lf 141304358756543) (lf 131954818023496)) (node (lf 8264866511433774596240) (lf 62128917192783) (lf 3547567) (lf 8264866511433774596240)) (node (lf 7449468971) (lf 140202833862863) (lf 16912523388) (lf 7449468971))) (node (node (lf 6198790635083801870468) (lf 139100906021037) (lf 140203773485263) (lf 16644374568)) (node (lf 7969822190145161576596) (lf 99135754491495030974873608) (lf 141304358772929) (lf 17047486560)) (node (lf 810742502202318980) (lf 729161) (lf 3359067) (lf 810742502202318980)) (node (lf 106114751783085) (lf 9445746397715736690848) (lf 14630838362) (lf 106114751783085))) (node (node (lf 385041) (lf 140200686117047) (lf 9445818464107210014896) (lf 12886392896)) (node (lf 2214830107) (lf 120410416439491) (lf 3383707) (lf 2214830107)) (node (lf 89464347826474012186542088) (lf 122610379350171) (lf 3457393) (lf 89464347826474012186542088)) (node (lf 104465954168998) (lf 7584161865) (lf 11275477032) (lf 104465954168998))) (node (node (lf 663569) (lf 11806208975238779502624) (lf 141303956054201) (lf 131953878499386)) (node (lf 14966595743) (lf 15906480325) (lf 3408169) (lf 14966595743)) (node (lf 837765199746654370) (lf 6510321693) (lf 11275378728) (lf 837765199746654370)) (node (lf 136902151184567) (lf 131407546245323) (lf 1884305) (lf 136902151184567))))) (node (node (node (node (lf 1204357) (lf 136902151184553) (lf 129758144315562) (lf 2031633)) (node (lf 1204243) (lf 7121298999747529801888) (lf 208915598639164) (lf 119859653066816)) (node (lf 14966579351) (lf 14027448519) (lf 3391797) (lf 14966579351)) (node (lf 12684992683) (lf 139103053766813) (lf 12885991488) (lf 12684992683))) (node (node (lf 73735) (lf 35738222026805) (lf 140203907735787) (lf 17046896664)) (node (lf 100615582834835) (lf 112163408068740) (lf 1153061708313116862) (lf 15436824666)) (node (lf 93469629776035) (lf 132506252353741) (lf 3490121) (lf 93469629776035)) (node (lf 16040468655) (lf 1144037465621381278) (lf 11275395112) (lf 16040468655))) (node (node (lf 630801) (lf 9298023808194401697948) (lf 9372026984762365821102) (lf 105565196386356)) (node (lf 102815008792731) (lf 8560262142083443769540) (lf 141303419248833) (lf 2080998)) (node (lf 127005338443943) (lf 5973286937) (lf 3490145) (lf 127005338443943)) (node (lf 8855234388183685070992) (lf 195720049623076) (lf 1917063) (lf 8855234388183685070992))) (node (node (lf 1695889) (lf 140200551866551) (lf 2039989) (lf 1917110)) (node (lf 14832345243) (lf 1053955576194228418) (lf 3195149) (lf 14832345243)) (node (lf 8560118005452542083208) (lf 122060556427418) (lf 3375485) (lf 8560118005452542083208)) (node (lf 1515577) (lf 132506789404841) (lf 12482723857) (lf 1515577)))) (node (node (node (lf 1335431) (lf 11584834534455803985946) (lf 7584194637) (lf 2080913)) (node (lf 10403094675) (lf 9445602264933327044768) (lf 17249050845) (lf 131954281152576)) (node (lf 53330676293663) (lf 14966972619) (lf 3522869) (lf 53330676293663)) (node (lf 15906250925) (lf 6510338139) (lf 1884165) (lf 15906250925))) (node (node (lf 1122439) (lf 68723839311925) (lf 132507192058063) (lf 105564391079976)) (node (lf 1253401) (lf 113812943986883) (lf 141304359002337) (lf 138553095848026)) (node (lf 29140078370853) (lf 8855446076609906966672) (lf 3424597) (lf 29140078370853)) (node (lf 12819226791) (lf 12986944728738332016672) (lf 1491079) (lf 12819226791))) (node (node (lf 1286277) (lf 35738356244527) (lf 13577312605488510992432) (lf 15436513332)) (node (lf 120409073885339) (lf 8560262142083443753096) (lf 3219847) (lf 2081002)) (node (lf 127005875364007) (lf 136903761928345) (lf 3457381) (lf 127005875364007)) (node (lf 1387141674337476644) (lf 131407143297191) (lf 16912449543) (lf 1387141674337476644))) (node (node (lf 1433759) (lf 140200551833759) (lf 17249018073) (lf 2080950)) (node (lf 14832345237) (lf 13758980293) (lf 3260687) (lf 14832345237)) (node (lf 102816082665643) (lf 1810525) (lf 3473789) (lf 102816082665643)) (node (lf 35737953443865) (lf 136905372803273) (lf 13422362641) (lf 35737953443865)))) (node (node (node (lf 1597603) (lf 103916399583387) (lf 132507057873069) (lf 109961363914776)) (node (lf 3556941843) (lf 13624729795) (lf 1153060608667254972) (lf 123158724870216)) (node (lf 123708011454623) (lf 16040845519) (lf 3408193) (lf 123708011454623)) (node (lf 8707709976289488486564) (lf 123710025195727) (lf 16107217008) (lf 8707709976289488486564))) (node (node (lf 79790579942186610048679940) (lf 139101174472891) (lf 140203773485287) (lf 15436415016)) (node (lf 119307817394327) (lf 927851487757353094) (lf 141304358969537) (lf 131956428636256)) (node (lf 99517145063587) (lf 1540282755513368598) (lf 3359063) (lf 99517145063587)) (node (lf 62126769446959) (lf 9445746397716005191888) (lf 13422362631) (lf 62126769446959))) (node (node (lf 1679533) (lf 106115691405471) (lf 141303419363561) (lf 138550545711156)) (node (lf 120409073868947) (lf 120410282221763) (lf 3482023) (lf 16913465468)) (node (lf 89462576903014139050622984) (lf 1558297154291458122) (lf 3342703) (lf 89462576903014139050622984)) (node (lf 11363464596172608667668) (lf 127558852591782) (lf 10200743953) (lf 11363464596172608667668))) (node (node (lf 139273) (lf 96716463925156082222497824) (lf 16711884985) (lf 123157785346106)) (node (lf 10805829787) (lf 14832771277) (lf 3375385) (lf 10805829787)) (node (lf 102816082649251) (lf 8389369947) (lf 1106053) (lf 102816082649251)) (node (lf 136901614297269) (lf 1117024664621465768) (lf 15033171985) (lf 136901614297269)))) (node (node (node (lf 1122437) (lf 855787295844155546) (lf 1135039063399170220) (lf 15704719384)) (node (lf 810733704834072708) (lf 598085) (lf 140203773386943) (lf 16644636744)) (node (lf 8265006124671624773776) (lf 62128917192781) (lf 3211591) (lf 8265006124671624773776)) (node (lf 4228243495) (lf 140202833862815) (lf 2080901) (lf 4228243495))) (node (node (lf 7379382255801213173892) (lf 139101174472877) (lf 140203773485231) (lf 138549740404776)) (node (lf 7969822186296669536392) (lf 99135754527527676485861384) (lf 141304224686273) (lf 1917158)) (node (lf 1368103) (lf 729113) (lf 3391835) (lf 1368103)) (node (lf 132504104607919) (lf 9445746396616225063072) (lf 15033171975) (lf 132504104607919))) (node (node (lf 647185) (lf 140200686117039) (lf 8892402629997261095088) (lf 13423263816)) (node (lf 1946378261) (lf 129206509461699) (lf 3178761) (lf 1946378261)) (node (lf 89464347826477860678565896) (lf 121510733373595) (lf 3482023) (lf 89464347826477860678565896)) (node (lf 104465954168982) (lf 7584161833) (lf 12080021521) (lf 104465954168982))) (node (node (lf 1187977) (lf 11806208974138999439392) (lf 1153058409375531192) (lf 16644522042)) (node (lf 10671579287) (lf 15906611405) (lf 3457321) (lf 10671579287)) (node (lf 1053937981860438178) (lf 123709890977997) (lf 12080021509) (lf 1053937981860438178)) (node (lf 101717107875993) (lf 131407411765419) (lf 1916945) (lf 101717107875993))))) (node (node (node (node (lf 1335429) (lf 136902151184537) (lf 130857655943338) (lf 2031761)) (node (lf 1543675923) (lf 9445602264933595545776) (lf 1711436585126035516) (lf 123158187999296)) (node (lf 14966841503) (lf 14966989007) (lf 3424565) (lf 14966841503)) (node (lf 15906218155) (lf 1135028616763637916) (lf 13422862408) (lf 15906218155))) (node (node (lf 188423) (lf 68723839311931) (lf 132507192090831) (lf 98967321215016)) (node (lf 100615985504407) (lf 112163609419908) (lf 140203706269886) (lf 15705260122)) (node (lf 1351717) (lf 132506252353737) (lf 3440973) (lf 1351717)) (node (lf 11745452199) (lf 1843297) (lf 12080021511) (lf 11745452199))) (node (node (lf 9887797121271134814212) (lf 9298010295745849426076) (lf 9372026984762097385646) (lf 109963242962996)) (node (lf 120407194837147) (lf 8560226109437932765320) (lf 9482770504547611443392) (lf 16108044400)) (node (lf 127005875314855) (lf 136904298930377) (lf 3514795) (lf 127005875314855)) (node (lf 8855301943827497320592) (lf 1603340847951675428) (lf 16107233392) (lf 8855301943827497320592))) (node (node (lf 1302663) (lf 140200551866543) (lf 2072757) (lf 16107618416)) (node (lf 10805813397) (lf 5167996997) (lf 3244301) (lf 10805813397)) (node (lf 8560118009301034123400) (lf 999920078253801626) (lf 3391869) (lf 8560118009301034123400)) (node (lf 35737953542185) (lf 136904835915977) (lf 12483436602) (lf 35737953542185)))) (node (node (node (lf 1597575) (lf 1414164371881812010) (lf 7584194605) (lf 92369177608216)) (node (lf 10403111059) (lf 5033730115) (lf 17249050813) (lf 16644571200)) (node (lf 53330676293661) (lf 16040714443) (lf 3359035) (lf 53330676293661)) (node (lf 12684992677) (lf 53332690034767) (lf 1884293) (lf 12684992677))) (node (node (lf 1237127) (lf 106115557187765) (lf 132507192058031) (lf 109962437656616)) (node (lf 18143619768341) (lf 127007083520195) (lf 141304359002305) (lf 17047437402)) (node (lf 3020234789) (lf 186923151458372) (lf 3473749) (lf 3020234789)) (node (lf 16040452263) (lf 12986944727638820388896) (lf 12483354682) (lf 16040452263))) (node (node (lf 1417349) (lf 35738356244511) (lf 111225344864161882050265136) (lf 15704948788)) (node (lf 102815008776339) (lf 1663051) (lf 3350935) (lf 16644964464)) (node (lf 6715398561535624495238) (lf 136354476007624) (lf 3506533) (lf 6715398561535624495238)) (node (lf 1387141674337476628) (lf 130857454854342) (lf 16912539772) (lf 1387141674337476628))) (node (node (lf 1695903) (lf 7084410014100092207262) (lf 17249018041) (lf 105565599039546)) (node (lf 14832607389) (lf 14832738507) (lf 3326223) (lf 14832607389)) (node (lf 129204361732267) (lf 6510321755) (lf 3506557) (lf 129204361732267)) (node (lf 106115288719541) (lf 136905372803241) (lf 13422960712) (lf 106115288719541)))) (node (node (node (lf 873787397950718084) (lf 105015911211163) (lf 1135039063399416012) (lf 119856968712216)) (node (lf 3556974613) (lf 111063963566275) (lf 141304358887647) (lf 15436677192)) (node (lf 123708011454617) (lf 8781650092566125297862) (lf 3473729) (lf 123708011454617)) (node (lf 1433647) (lf 140202833862875) (lf 2031621) (lf 1433647))) (node (node (lf 79791760533807327459983364) (lf 103916399665325) (lf 131407411994831) (lf 15704850472)) (node (lf 6789122479188201341064) (lf 1646665) (lf 141304358904033) (lf 16644833376)) (node (lf 810740302977712260) (lf 1777753) (lf 3424599) (lf 810740302977712260)) (node (lf 62126769446957) (lf 9445746397716005191840) (lf 13422878792) (lf 62126769446957))) (node (node (lf 918828892453732484) (lf 140200686117051) (lf 141303419347177) (lf 17047126068)) (node (lf 837756402579759250) (lf 129206375243971) (lf 3514795) (lf 2081016)) (node (lf 89464347826477860678582308) (lf 1558297154291458074) (lf 3408241) (lf 89464347826477860678582308)) (node (lf 105015777091751) (lf 130857387475110) (lf 10201735192) (lf 105015777091751))) (node (node (lf 270353) (lf 11806208975238779568176) (lf 141303956185305) (lf 15436562490)) (node (lf 10805829783) (lf 15906513101) (lf 3408153) (lf 10805829783)) (node (lf 129205167055019) (lf 6241869853) (lf 1187973) (lf 129205167055019)) (node (lf 106115288719529) (lf 1080992019110232232) (lf 15033573472) (lf 106115288719529)))) (node (node (node (lf 1220741) (lf 103366643761306) (lf 1957999) (lf 131951596797976)) (node (lf 810733705035423876) (lf 630853) (lf 140754603065566) (lf 138551887888456)) (node (lf 11208532131) (lf 62128917192777) (lf 3375433) (lf 11208532131)) (node (lf 11879702699) (lf 140202699612367) (lf 10200743943) (lf 11879702699))) (node (node (lf 7379454313395251101828) (lf 139101174472861) (lf 140203773452495) (lf 17047027752)) (node (lf 7969822190145161576584) (lf 128106595147973) (lf 141303956250849) (lf 16108011632)) (node (lf 100616656707747) (lf 6510288921) (lf 3408225) (lf 100616656707747)) (node (lf 132504104607917) (lf 7315726405) (lf 1884167) (lf 132504104607917))) (node (node (lf 9961593105864873607174) (lf 140200686117023) (lf 9445818464107209818288) (lf 14631223386)) (node (lf 10805813403) (lf 129207314800843) (lf 3211529) (lf 10805813403)) (node (lf 101716705222823) (lf 122610245001371) (lf 3252619) (lf 101716705222823)) (node (lf 101167352037526) (lf 7047028777) (lf 12080783412) (lf 101167352037526))) (node (node (lf 1319057) (lf 106115691421873) (lf 2072701) (lf 138550948364346)) (node (lf 12819095707) (lf 1695823) (lf 3506473) (lf 12819095707)) (node (lf 1053944579064422562) (lf 139103322218715) (lf 12080685108) (lf 1053944579064422562)) (node (lf 136901614297257) (lf 130857723322570) (lf 1917073) (lf 136901614297257))))) (node (node (node (node (lf 1597573) (lf 136901614182553) (lf 1941613) (lf 16912449553)) (node (lf 1812111379) (lf 9445602264933595545760) (lf 1711436585126035516) (lf 15436611648)) (node (lf 1318945) (lf 16040730831) (lf 3473717) (lf 1318945)) (node (lf 11879686309) (lf 1135030266232406172) (lf 14630821978) (lf 11879686309))) (node (node (lf 319495) (lf 68723570860085) (lf 132507192090799) (lf 12215189544)) (node (lf 711652314142883974) (lf 1630279) (lf 141304359002361) (lf 131956025983066)) (node (lf 2751766563) (lf 8265082710607389065360) (lf 3375445) (lf 2751766563)) (node (lf 12819226795) (lf 12986944728738600517712) (lf 12080701492) (lf 12819226795))) (node (node (lf 1286289) (lf 9298023808193998979228) (lf 1974385) (lf 119858847760436)) (node (lf 102814874558611) (lf 8560262138234951729288) (lf 9482761497348356702400) (lf 2031850)) (node (lf 127005338427555) (lf 123709622395033) (lf 3391845) (lf 127005338427555)) (node (lf 8855301943827497287824) (lf 131407277777095) (lf 2031623) (lf 8855301943827497287824))) (node (node (lf 1433735) (lf 140200551866527) (lf 16913465524) (lf 2031798)) (node (lf 14832378013) (lf 100344827939109294114947140) (lf 3162383) (lf 14832378013)) (node (lf 8560118009301034107016) (lf 120960977551514) (lf 3416479) (lf 8560118009301034107016)) (node (lf 35737953542169) (lf 136904835915945) (lf 12885426193) (lf 35737953542169)))) (node (node (node (lf 1335443) (lf 1414164371881811994) (lf 139104396091627) (lf 98966247473176)) (node (lf 84672462880915) (lf 13356277955) (lf 141304224653533) (lf 138551351017536)) (node (lf 53330676293657) (lf 14966972615) (lf 3391803) (lf 53330676293657)) (node (lf 15906218149) (lf 53332690034719) (lf 1916933) (lf 15906218149))) (node (node (lf 1368199) (lf 106115557187757) (lf 140203907735759) (lf 119858042454056)) (node (lf 84628054252200188107210772) (lf 127007486189767) (lf 141304358969585) (lf 15436873824)) (node (lf 3557105701) (lf 186923151458324) (lf 3490133) (lf 3557105701)) (node (lf 16040583343) (lf 123710025113761) (lf 12885426183) (lf 16040583343))) (node (node (lf 1417373) (lf 106115691405495) (lf 13577312605488242360368) (lf 131953475846196)) (node (lf 120407194820755) (lf 120410416455883) (lf 3416479) (lf 138554572243056)) (node (lf 8486285992611741450374) (lf 123159866572952) (lf 3539301) (lf 8486285992611741450374)) (node (lf 1387139475112755220) (lf 130857454854310) (lf 2080775) (lf 1387139475112755220))) (node (node (lf 1695919) (lf 9371810785588483047582) (lf 16712016089) (lf 109963645616186)) (node (lf 2214846491) (lf 15906480331) (lf 3211543) (lf 2214846491)) (node (lf 102815948431523) (lf 68725987057755) (lf 3539325) (lf 102815948431523)) (node (lf 101717107974313) (lf 132506789159081) (lf 14630469649) (lf 101717107974313)))) (node (node (node (lf 73733) (lf 104466222637226) (lf 1135039063399415980) (lf 123155503644696)) (node (lf 3557007381) (lf 1613893) (lf 141304358887615) (lf 15705112648)) (node (lf 7084274890716363292816) (lf 1712209) (lf 3522881) (lf 7084274890716363292816)) (node (lf 3288719399) (lf 123710025195679) (lf 2031749) (lf 3288719399))) (node (node (lf 110512261243017) (lf 103916399665309) (lf 131407411994799) (lf 131952670539816)) (node (lf 7969714099905612644488) (lf 99135754527527676485877828) (lf 141304358904001) (lf 138553498501216)) (node (lf 810742502000967812) (lf 794713) (lf 3490135) (lf 810742502000967812)) (node (lf 62126769446953) (lf 9445746397716005126304) (lf 14630469639) (lf 62126769446953))) (node (node (lf 253969) (lf 106115691372703) (lf 9445818464107210014928) (lf 12483739706)) (node (lf 981871590655615122) (lf 129207314784459) (lf 3547567) (lf 17047715964)) (node (lf 89464347790445215167578120) (lf 122610379350219) (lf 3441009) (lf 89464347790445215167578120)) (node (lf 105015642742935) (lf 1908841) (lf 11274616849) (lf 105015642742935))) (node (node (lf 401425) (lf 11806208975238779568160) (lf 141303956185273) (lf 15704997946)) (node (lf 12819112095) (lf 14832738501) (lf 3375401) (lf 12819112095)) (node (lf 129205167022243) (lf 8389402717) (lf 10201636888) (lf 129205167022243)) (node (lf 106115288719513) (lf 1117024664621220008) (lf 1884177) (lf 106115288719513)))) (node (node (node (lf 1351813) (lf 104466155389082) (lf 201218077605934) (lf 16644243480)) (node (lf 1237015) (lf 112713432342723) (lf 140754603065534) (lf 17047289928)) (node (lf 11476967587) (lf 132506252353743) (lf 3408201) (lf 11476967587)) (node (lf 11879702695) (lf 140202699612319) (lf 10201653272) (lf 11879702695))) (node (node (lf 237585) (lf 7084401006900703232156) (lf 140203773452463) (lf 12215287860)) (node (lf 7969822190145161560200) (lf 119310502125705) (lf 141303956250817) (lf 2031846)) (node (lf 127004935774371) (lf 6510288969) (lf 3440993) (lf 127004935774371)) (node (lf 132504104607913) (lf 195720318353476) (lf 1884295) (lf 132504104607913))) (node (node (lf 1302673) (lf 105015911309487) (lf 9445818464106941382832) (lf 15033876576)) (node (lf 10537361557) (lf 129207314768067) (lf 3227913) (lf 10537361557)) (node (lf 97318121824393) (lf 122060556427466) (lf 3449251) (lf 97318121824393)) (node (lf 855785096552431766) (lf 136905372803303) (lf 1490961) (lf 855785096552431766))) (node (node (lf 1450129) (lf 106115691389105) (lf 208915598770268) (lf 17047175226)) (node (lf 14966579355) (lf 7449747535) (lf 3522857) (lf 14966579355)) (node (lf 11879686315) (lf 123709890977949) (lf 1491077) (lf 11879686315)) (node (lf 136901614297241) (lf 130857723322538) (lf 16107044881) (lf 136901614297241))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xae03d802a8ba3189c0f586108b9b070c0c585c982fe0ffa2e2c227081216c439584808b87014406a45bf806200bc1ea45b987fa061420d45b58c1e07fc31f45b1825e1c1a2d6c1e5025e072a2d5c2df052906161fe81850809169e08781eb04f5121619b8484802b164c00a45a38b0616c22cfc57f0b5516662cc85ac8b23165c2d345878b36168a2bac5910b3d15c62c285708acf15f42b3455d8aee15722a2c58d0a8914ee2bc853a8a73160429c45378b0e14da038c57500e1047e00f811e8ae706743c4402b803600aa01cc01b007100ee00d803a806b01cc01a403380e600ca01ac023006900ce011803280e315cc038400d801a01c2005c00b00e100260048070802b171400a45b18b6200522d5c5ab002916b62e680148b4f172400a45a38ba200522cfc5c3002915c62da80148acf169c00a455d8b3e00522a2c5bf002914ee2d180148a7316b400a45378b720052033c067002901960328014806300c400a402f805e0052034c069002900b6016801489bf157426f45258ace14ea287c5670a1d14662b885388a23146428844e58a8a14da173c52505cd011627280448a530f74294478f80621e3a381c2070f49095e0fb82568dc300c438142a989561b82050c0250141060601482a8806b005c01a4033802e00ca08fc181023d1e2603f87b88ebb02043c4474387ce1d72159c0210e850a8601882b2807b0084150402b805600f2193c081064d0cae040832a86530204194409b803a026a0e1c07f0385070603f81c0838f01fc0e3411780fa045a01cc02b007100ee015803a823301f408c46fb80621bea053c02d014d0536017814c815300b4054409d803a02720e2c07f038904e600f8138823701f408d414f805e053a151c02105450a9601082a4826f007c09b4135803e04d23d1c01d0f4513c617584f08487008412147b982fe07123dbc10f03ce09da3dac0ed070e1ece02982468abf0b7421a83fc8a0b157c28247b181ba0a1a3d7c0ff04311eb6208841300a9139e0b8821680bb139c02e47ab872a128217ac45905ea117a3d4c14307a51e9e11082168f4b0fc41a5847a8f47022c06f809a823f047c09b47a1806e02d23cfc121042d1e761b7847e8f3710cc252479982ee085a3cbc3f108f5112e22584810aca155220bc21f042e03842744415882a014c20b4795828a07623c9c3db0ec51e460a481e08f1f0acc181831108b508fe0288053047d1e3619b832c84af095c05281da8f1719dc11286888f130bd4193471f805e1c7a3b0c43104ca127a2b0c29b0d2d154619f876089cf158427344f185220b8a275c05d014213ac2a884f08a970cb42a583c28f0f098c0f04783894e12722fec1b708a101262fc8047009217f423083868bfb0e142fe87830c151e16204829b08fe1ca4196452b8abe14aa3c1c4b10efd1e0626883c08a93157c2a4477f886612723bec08d043113b625484ec8ef7020403f84070ef6116a2adc6050962182a2acc55b0ab11c3618e82b68a5f14bc38681cc8ef710842fe4779895a1cf22a1c5450a85145e00880d30a2d1dde259807f00fa09640fc828a8eeb089c241477384c6127a3b8c40708ba108c2fe476f84560ea424185650a791db61ef845e8ed30d043b44709867e0c741d34529825e072c3848704899f133c294476b88c617723b4c10f07510e160248047070a0e1c3b3c4610c090e163028049008e182c1ca846107091d9623186048ec706dc225476185360cb23afc395076d1d7603f807b03fa1c423adc14907a91d66171835e8a2f0b8c1b444d789ae145a3abc2e306cd12161bb832f0e521212268c4d10a911d5618e845089c7138c02e4753812a0cc2270c4e100891d4604a832e8e9f08ac241474d812a07323a5c12f0e921c241e04749812a04bc0f481ce84870a4417582a28483090c02782408e2305140b2423d847a1c423a3c42d0e8b051c1e7474385ee0a8a1c1c38307b20f6c3164741885a117a39fc3dd0d3d0e0e34c83dd0c6d0e061c183808e7b0964250473b855e0f3239cc3e1079d133e267853d075114862ad85208e6f04ec1ea473582760f3a29ac55f0a6914ce2b8853289db10a424e44cd80ba1334276473387160d52398c5290ace14f2397c40908fd1cb6069821e89ff135c27f472b89a21412394c4d10a551c9e12781da8e4b05141e7472384c60862390c43d09391c7e0d580708e3b144c281c5670a05151e2b385468e3707cc0ed44fb844a120a269c4d309f51c66214849e8acb159c2b24717828a0772373c2550dcd07b60f681da8e2b09640ef471385be0da2285c4d70a151c4611d805489ab1354297454b8a96156c296470f839e14bc386c5450a111c2e2b385288e131324283450d839e142426a852f0661136626c850c8a4713542914707844e072a382c29b07851bee18886fa8e0710fc18880708e0305dc20246ff827e0f9c1e946fd8842101237dc1af00e11be6257849c8def0bbc1b346f589521272379c0d306c51bc612982188993134c2a5413185f60ff2000c001026213221c0c38100a91bbe132821e89d30ffc202819105de0152271c4e90997011426584e28ddb0b7c20146eb8002132602284c90ac21382374c39d06bd1b9e11682188dcb1024371c22b09011b8623086b48dbf0a6c34942ab85561b7616c829489a313442b446db85220ff236cc3370d69) (q (ReplayFast.packedGroup 6 0x11ec19c857107d600542cd85c5009614e2059c4b10b3501c600d857f000e001400181ff0676157200ec4371081006e0018007000a15fc00e801b0aee07fc2c8404d8866127a00dc007000a000c00e857f003615f40f9859080430f6c40d401b803a15fc00380050006006c2d181f90b21006e1388095039202ac00e8071000e0014001804d02a204bc104801b0a62142c41f81d280370254198804d04e200740e480ab02a20824239809500e20134097858d04e200740e480ab02a208240038003000a0a6c2b883e50166155427c802100360b2c18b814f0b260c944188588829f04bc2c68071036e0f6c2278155083a1cd2059c503039d01362bc8007000a000c2bf801d03fa164200ec01d000e0014001804d0b3602cc2c880050afe09640ec84b303620f940a781ad093d06c6259857f04b2076c001886f0e0d02ce2bf801d0b3609640ed804d0006165c1f8885b0e061c1a026c007000a000c2c8804d0b0a007403880b30b120014001800708c6159c14d88130a760e942a684d503620cb21d2c3d7107106c61bb8850816716140038003000a213c2ae84630ace0254286801e809b161400e8071000e0014001859708c6159c409853b07ba013414d81b10b12213c2ae809506621c2c05941b18536000c002800708c216642318567102614ec09783dd01eb0ddc2a540b389f2147c29684c9016501360018005000e0074230859908c6159c409853b00e215fc02680150b1a171429c824f0e4e07640a581c301ea12cc2cd40f5800611ec14580f510c102ce0978007000a000c3f384070b1a15d421087e3079e0a9c09d82b702aa0c5c0d8845a803b001c0028003003a1642057c10f015d007600380050006214400e85890b0601c42cd80050006001c2318567045612c40258581109a11ec41680150b8a007a025c57f04c6127c0ec84a1035a20f200ec0050006001c23185670afe160c00e801b074a166c415857700960d2c0598585016a0a6c05284610b3208ac1bb878d0a5615a442b87750b2614e4257883b0ee520ae2cd80050006001c23185670afe160c0388095021e20ac0ed809f015e13d4385883190a20ddc3f047078e0e1282415c57f0492098c0e685808097012c00e801b106102ce2bf804b0166046c07b81da803f007c2bc4071800a000c00381e30b2e118c2b3857f0b3621b42d182590966076c415855d03d215e40388103094120ae2bf81e3000a001c001886d0b4609640ec84b3105601c424f80051086217a437c57f105609640ed84b3009a11ec059849f051620ec42440718afe078c0028007000621b42d1825903b212cc0a084a1093e0c4c038486d800a000c00384630ace0794409857890d70ddc196485b895e216a409c0070006001400fc5450afe006c00f83e7102521a61af886786260ff2432c1a10389218e13184a490c302cc053485f835a053a42ec1b70456112a42dc4b3106d066e25b8259093d065e0cd819704e920f61cc883c8fbb0dcc241404584521f72019c0450065210e21e884290b3144c2b2874e8ddf05d4377483f845621423dbc02100360fbc41f4341845602541bb83410f6d14be04a833b0a5e1d4242bc409090d21561bb878c909f0d2442747ed897e1fb2286c12f0a19214e0a683d490a311842cc484f840a203a426c007000a000c1a483450aba161414d8822901f007400d880e90970d2440743fb81a20da41fd821e9093068c0e1484789561272422c38b0e11210e21f8070908305d41ff483f864a0b2a41ec39b00e120ee218842f00e120e60978704906f013400d801f02c6059c0cf81c4906b134c0db8154906713243f34831817e02ec07a811a899f0cdc08784cf0ea120be12a84b3094120b6003800500060f7c2a2482b803a006c08880a5016920a607e826c904f03e408d441980a2013c20c482586da1f823a9c33b0ea5208e19d80950a5e0cc2410c3250591207e19d8750903b08640c1821e903704bc40cc5490781205e07c811682530d8c1b480ed05da0152000c129000120560f981d8902705140fe81629023002c006802c901f045405f445d88420f3a0dec1bd08b920360c481c28a2314442b7480b836609d23a6c1e70e99202614983090541143614d850c900f11843674385900e01f404083850775201e03e80810771201614e840b0fcd0dc61b8832c900707943464801852e1e3226fc40d008b137c02247ff86ee1dd20e6c1e703991ff61af80ff06cd1fee0a583d48ff30ba419345dd8bba0024006800b0acd1fde005853a8feb002c2c847f386ee1dd42b485050b611fc604b832e8127024c19747ef86960f9423d47ed87d611ea3f5c12102f1073611181cc8f6f14bc19743c585360f120e6c0950f6e1c740e647e9801a002401747e7825e0f123f2c30b09e11f8e21083cc8e1f025438787e186821d423efc5f70b7a138a3eec12b03951f6e362831d0d2d1f6619b83390d2517c603c8075075514de2f8800d0012002c29b47d788c21b5a3eac4610d551f4e1c586468fa3088c2d647cf8d720e2c356416d82da10023e6c6b506de1aa23e5c305061e0b223e4c62b07b61a2a3e3c177082d1f160d481ad02451f0e0a383d48f831eb41fe47bf80de0c2c202818502f11ef61f083cc8f771ac41b786a48f7303fc06a47a588121b123c4c06900ca0e8a229c45308aa0ff2383c103014d) (ReplayFast.packedGroup 6 0x1f4238848703b903d607a8508855307942e242098df20f7c18783cc81eb03d415483cd061e0abc24e86f90c5a0e0c25882090c6d0aa61eb83df08d20f9431b849d0c5a0e64104c3b70c6103d6115812f03ca14a40e585050ad21b9407a83cd07be0f9434c40f5861e0abc37c8698810301ec315812f010210f407a83cd061e0abc24e86f907061a04258868b076e1a1207ac43d00f60f5c23483e5093a1a041cc829b067203d43424081808e002c004800d0b4501ee2ad807b0102118423186c10ca60aa412c82090d1d0aa623081db03b2052c0a482a908661b22154c047093e12942348103079a0c3c20b420984d609a4131867d0446022431d81e50a521a741f2816103ab1cec2844161808e10f4370807d07a50226023814507ce0aa2040c04700f6156c35f86d308ca1944040869b01121a340b0824904d6098c33d81d502521b34104863907d20aa639286e107a50826111812f0fa20f6c2838501099213641e0820d0d8e101c0b4843307fd0756131867b04d61a3435f813b00fa0cd421e82af025e200c3e883cd0f7a141c1eb88350d9905862ad807b0d7e1b4c044868d08ca19440ec833510061232044c0470afa0964256877903b6076424f810302c1020602386d308ca194435f807b0ab6020409783dd0e0a153c27f850b0e92187c04482570afa096425681d9093e05860a4843d082d02262328651025e1a3440187d10cf6098c030852f027612a40aa81b70d99020602386d30536119432886bf00f6156c31c83350f2a0774030826b04b209a433d868d0446020430f80a3090e10f41ea830f0612127424483fd0d8d02060f3882280f7156c23986bf0da6119432880890d360ce4286822102c218e419a808103ea1a34111867b04c608640f080fb00f5058634d829b08ca1944097820907ba1c140fb854d0a8e1a342918555044619ec131852f09520aa4366831d036e0adc22782a7083a0582044c4650ca2165435f860303c60ad4245812f041202ac0fb868d091a092413181d50cf604a411187d10d9a141c280850307b606dc26484d309b2144c13983c1100a056c10780d9081a0222246c4650ca204bc35f852f095612a4244848d0db21b341ed81b70b36141c28084d30a660554363813b086607841ea84a5013e0a9c1c483328b371f4433d82190d8e007421984a507fa03fc185850884130544232820904b212b4297c04d0d8d122e02384650ca21afc0f18639066a02040fa83e90c3e1a341e983cf0dc209ac2cd81e109561254245848d01f61ad410c83630cf61aa4111836d0a5d14360f1829b0a52208c040861e8a13011c004800d0016074a239c04703c6156c23081f308da07f4239847103fe1b04329863b0c4200e419d8749012a142428684d50d3a0cc414b82c70b3609ac0ea86e1079d166e02384a1093e1b841e5810303c1156e33484610ccd0cd631c81450d7d02060ff81fb0c7101f6023871e80e3002c20b406386ee1c3a030c26303b1017e00880d48093089c24040478c16181402380710bf1011e3b386090c02181419a806300c2017c3b285dd00fa02042ea80490bea011c1bb8205040e17a42ec8015025e0f6c3c043358c0a02042ea80490bea0cd41a585ed06ee1e1203ec6050b36156c03e459b8c0a182c25384af0b3618222ccc17707fd165e385832c8b230ddc23f455b8c1610242c886008a6f0d7410c44cd884612dc20fc255093d02062fc86050ed6181404085d90e861782040c60b0c0a01c4300808107b61d2a1dbc29b06ee165a1c2c293054101c625780708367133420f4081810201f2094c4290e71022626584dd00690206204860107be1dea03ec4610c1101ee3be80a680930124305404780fa01ec02380bf017a022404d407f836604a2024c04909621812024c049070a0d243024071810201fc214876c809317543b38609010201f4030805f00c6156c30586050bc201243bb83b700e217a41c485990a6e1bac293852b0a3215a41aa87dd09f6030411087230bc91bae19d87510ed516fe112848084ef0b7c1af416187aa0f340b083f68213042413b459f81a608722cdc4090c011666030805f00c60ddc1b985f5072a14da2cbc4090b1b16341df459381a60d9a2c8c08100fe1dc22c6c4c90ad611fa2c4c0a9016d161605f80bd011202a22a9c1bf08b108de0bb8402846b08d411b8054899b13342a9458385f603b402a458182860f3a2bfc25d094115f62568579887e096c24f45778bc2002c004800d0b3d159e19284c30775157615680308a77107439b44e9866e025c2748731065d14c62ea800b001a00242ae44e9821a0de41d44129836a138a001c0030251121e0018810882f000c3f443a580061f1a033c00300cd0e060018788847b000c3e0406580060192016c003005901a60018068805f000c0174031800600c20e9c0030b7d073e00184168363000c3d6414f800608f2093c0030701015600180548167000c2744071810201f43af404b85d60b8200fc0e101a9006e0738118802b08ac2434001853a0a640004007825a049c3754005812a1432001c0150afa001c002800308c6164200ac01b066a001c0028003002a078c2cb833b0aee0ce419b85710b12203c2c181e50af21edc1f88836802b001c00280030b22006c003800500060cdc2c4801f00360cd40038005000601c423085990166))) (q (ReplayFast.packedGroup 6 0x234054424580a2014c1224159825e07940ac45878016161a019c10d021e00ca162c24305891d2609783c08e8709ac1cd84a48a2303fc10f8601030605ea107c22700921444107473b81821c8a39cc1f703bd1cde134826b0019183e21e860e8e6b0c3c252473183f600ac05b471f80f60f4a38ec24f0431161e004800d0b0d07be0f787948e1b10cc2ba444b836e112a383c16502c6061c0e2470386060a8237dc14b04d20762375c43d087e121a370c4c709390ec605d80b501ba046c1d8849c8d7b07dc393469584ba127a343c36306be032c16b805489cf10141ddc18501e9072e13a871d039508e611c84e687670eec40b83b28c9709a42f44633887e127a315c231045e01520b7c16f042d160e24f84a103520c4c0044047808e160a001c04700050e9602383a4847b011c11e400b808e002a004c04700110036023800c839f011c0e741b1808e06c20a7c047029d049e02381268073011c01c403b808e00ea312c0470df5015602380548167011c0594619808e085c10c817101960152307c2af07a1182e023807100120034005803107a11826023800d0fe9011602284ca876b0ed41dc82f3065108d602382348587011c1f282c505860d2c01c41dd808e00343fb4097808e07741e98097079d1816071848c8c0304143d7417988060ff40d481788a73011c0058009001a14e22fcc30905260b822fbc01305b605ea2fac3e7079d17b6035806f0542004405345e9887e1292246c0fb0919176610686508203040404745d586021fe2106c463041a17542ec84a50ca9179619c87848bc311bc23483b28bb3118c04086548bab118c326865508660082294c1fd0f29122e067879100c90836231864d041a0c4c29485dd091618fc2cdc1f90b69122e231848b0c7d14a621b864a8917118c321820d062610742cd84610ca614a43278409091615ac2ac87930c4a07f42da807b0bba06bc0ec45b5820604140ed4529841a118c32684230ca913961ef858a841b166c23184610ca6083432a85290042127c32484af08d2193c1e6840909ca11fa106c4630caa118c23086530a520084324858b07be0f94327820d0c89168e0a583ce8b37118c230865306ee14a4324458b820a0f3c1e6830f00f913962b6854309c914a623184610ca60e24294865509620e641cd8395093e17743238265034e096c1b986410c8613ec2b1851906a6193416684048af7051c091452988c614a432a8313073610fc2ee452f85be0a82294c4630c95139623184610ca60ddc26a878d0536191419b832f09ca0a9c29783a9066614a4056834b0c1d14be2318655071214ba2adc2ed05c514be231802101021284252863f08da0f2c0ec452981220ea41998107015a027c30785b50171143619b838b074d142e1b4835f01c60352280c04f070d13662048678891b023406a448b88fe1024327874f0d1512261ec829b067e1c32243c0470012121a242c37706e61a82239c173042d113e20b836906be038c1798386882f0c04174832a876f090c1b4835f01c60bdc1c340af812a079c0574341808e05d40e740e981d2091a17ec26903990ade21c849c839b10ec24f414188c21b22010c081004103be20383fd0f49025e08086fa80f706b4038c04700e10086231807b01de192c3308097093e129425984af08da1a1c35e81d903b61b9420481030ad203640a080210c65025e33084630c9603bc03d82b70942025c35e843101b20e6c08186af03b607fc0fc8619039a1a1a04bc07b01de198415b84a1083a118c3258409012e1abc1cd80d9035a07640fe81f90c661a1c1ed885c812f10242fb85bd0cc208341bb83370d2a11fc2b485490a560cbc04987e10f1a025c30c8001069607fc1e083d708f50ade231864b096212cc23686af0d0e07640ed81cd035a186405280d8841b0f641db40078032001a000c019000108262c587de839b079c1a0404583ca01120ccc3db1009058618987be825b10cc1ea40f5834a1faa077c0ef08c6192c040807b093e129425884b308d212bc235830f060a1abc34386bd06ee0cdc37287850ad21a54295880105850206231807b04920204330864b04d6096413482630d0e19d406c80f5025a1af437c84af07321abc1bb87ff039a15a430c852b0a0a1e343e8829b0c661c0c34a412d80f6020433080f504d609a406c84630c960964343822b04c619d412486e50ac613641068169025a127418584050d7504b604084630c96198412c868704c619d403d86e50ad214143e886330a5609ac13480d9049212c4234846b0d5e0ddc19b81cd0f0a1e3430c8695052e00dc1638303059503d6135826901b203be21c86ba81b3011c0058009001a1512040c08101b210cc33140d988c6020431f824900f60364077825d04ce03dc08281010cb2195c24e86f9045612c4236846b0cca197c20481cd090a184404880b881df142403e825b079e19641f383e50456189c32d81e50a51036603d82090cca036424e84b108d2197c1e68377066e0abc04440d987320c3c32f83cd06ee0cdc1f280898f0a196a040c24908c601ec135825904d2098c044816101b2020432140d98a12082417e846301ea193c312857b0b4a176c320840907b606dc11285bf089615a42b1856f0a92136426b83bf0782083c1068279053a04b40cc80d901de138a0b0c04704d209ac21e81610012) (q (ReplayFast.packedGroup 6 0xd5c15983f505821b2a108c03d003e0bdc1f582a483730e741cf8633001900f601e86c68233206c2b4403d807a007c1ab85f1058200341cf86d4807b0acc00fc03d052206e4230801f06bd029e0ff80a6803f084401e8291023206e4008805f052e091426887ab09e20e7c3dc801f009e037412183f107ca11cc23187b1055111ce25982891092127a121c4f104861ee2220c5650eee1b221fac393072e0032122c441007a0a441b380cb0ffa084408c81b900be0a5c26a84d1073a003412283f1041a1f64364875f08e61b8a122c29707ae09141fa829f88d218ca122c29f00aa09140b587a68a6f0f9401544d5807a0a443fe81190372017c268839d0966003431986ba89a300f414881190d950a1623482848923134417544738ad214ac2c64441807a0a4408c805f03721eac36542eb8c9a1f9c31a42bd8d2e18d4326861b05d60012108c1b908c20af40dc83eb007a0a4408c83ed052e0f5c23187d909aa0842175c3390676184a15ec1b900be1eac2e1424380a20a92057c64d0d121ac4057861a837300f414881190d8d05be117816b037104663fe86430582003201ec751023205bc12187e50ffa082c15e805f0f5a0bac1ce800b08e612442348441031a00f41f8813888e712bc3b042eb84861b2a0b7c2430232017c175877b02de1f02175c7e50b261ff4365839d0aea11cc005424385d6046412187c485d7046402f853705d60d7a29bc05f02321e6410585370b2612442a242eb85d618623e2c3670426100a3e0c35f06c60bac06580548f5b1f943d647bf81a2087a3c6c30f06260f52091c123028e002a220c4a1093e0e743e2844089ab153426a858c8edb019c03480650f110d860bb821e857b118c10542458ebe0efc264856b0eda1b22105c6bf0d8e017c15e820b0da9048e091800a814f0d84053411d8296076208cc11d007a0f94361811d048a0464248c3e500790916230811c8233017c08e87ab052e0a8c01e805100a60fac1f884910966118c250849f048a0e7c42482850512081408c44918f561244320c463055319d415486c10c8215a4295878c85530aa435944918f561242154c6b70c62192415486848f631ac41bb86c88923124436047ab89621eaa320c4830a9619043a7866c8db70294243408d811a00b21b0c10301f60d82321c2dd10d106e60dc81928be30b7443344f186c60d9c1ce84f081c303843d8458d8d9221ac35845678be217ca287c5090f86074a08ec6c70566090c08e835e89230ddc35742c187fa06a4201411d85660a8c121805100a604720b6c43b02d9082e3cd855f009a0e7c24a812d07fe069428441798a1e082a089c1130acd04761b387b9001e05e207fc35f06ce03fc045405f823a1efc24882c100be0bdc1b5829707ae0a941f584610b1906860d381a103250b0608e87bf0582124614884030dc21b6c10a8369020a190a160c2c10f7e0a3c148811d09221f0436182630ccd1f0636a8265001a0e7421e83148923041424847bf8566017a222c35707fa0c4c222473780220b7c39b47b786fe0152321c3130019047608e805f0f7e0d5c3db81050566004c0b0800c8a97089c1128642898b003406fc00b01bd124603680fd09e20da208ec05f052e090c1598011023a13141b4846107ae1b54082837d024e0dac1ce800d034e06842488193024a118436c854a898b017c17b82a505660af4121836b052e0f5c26286d507d616323c5c78b09051efe02f82b30486004439bc11d06d11636364875f0b191316008811d06d2041424d839d00fa1cdc1ea8660823b038c07e80d480bf047402f8243080608541b343c387d60f94222411d823a017c12184c50f6e0f0c0b0835e8787090c1e147b7835e0ff23bdc6f30ef60d7a3d7c0090616164a3d6c5930ae91e2622185088f0301bc136477b89e20a4403447778f161db209ec1350325017e02f811d02791dc61f38852827b04f436545c387be1b0a09ec243098a1ba411f405f80be099412f866a80bf047402f813c8787170c1b3413d848613143b88777078604f436a477784860d9a3b8c2430dd2170c1b2823e8b87003400485c3054508fe00680df801215d202fc24306ce037c1af877b00d6096c24c849308ca08fc070805f0545037e12183670ee21dda045c08b01bd1dde121877706cd1dee0d581af0ef51df6035806f07451dee15e83d50d851dde03583c304921b1c1f286c901821e94106820f0ce91dc603583c307d61b1a3b6c7a509011dae33e86530d1e1f4431d43c3807a0a9400885c285830b0417882a4857b0af4147803c824705cc091423784ca099c005411d87860474121823706be041400582650d951d7e3d286c88dc306bc0d383fe8787004c151824300a20f0c262c10501fa0d821e1c00f0785039613582690015037e06f80d4813702ec05e80e501350fce12c86e0823b04740368243001e004c1518051078703541b34365873a0d92108c3c30c9a04bc31a411d823a004c10883eb00790846121835f073a1b5208ec11d0ebe004c01e813d87ca1b0a099c8550d7104763af8013048600f415e835f06ce0e4c1898215042204740998493098a093c333413387e604f40998466827b048c09e866a823b1dac08e83d48ed7048c3b3c1490cd51d9619b833b0c2d1b8e371847f06ee1a123afc39d0ea3090c1af423d80aa0b5c11e474b81f6) (ReplayFast.packedGroup 6 0x32c07384bf0c56182422b40e787be05fc3c78463032102fe28883df017e084425f846107e214441ef8117005e070c10580e70ca6003415681bb085a1d7205fc51107be02fc108c74706b2002a05fc46107e214441ef8117005e070c05f829300be0da421680cb079e0e1c0cf82fb05e6116a017c02f00620f4a0e1c35f06c6034432982930061045e1f8850f084206c40e980cb0e2502fe230820b0a220f7c1e983cd085a01ec0bd80d108c6029e3da821a80371444053846107e202fc105822d00da01bc08b832b06ae0c441f383e503860844122801b040a0a121abc013056611843cf813f0c560bcc10882af05850cae288876d076e0aae15886dc845b1b2c05f851108c20fc42fd87f70a1e00741f287f8817f144405f83a50d950846364875f044208b41958561076102fe365836301a2029c379851104ee1a1c1178799005e00c40e9806707a60f0c3d7403d807a048a053c35700de01b428880bf07ca0abc0ea8307014e11841f8821100261bfc15982c284230edc15540a786ae144405f82af0de6084403480a70cd502fe1ab806f00da144423084630006032c3d1811b0af6045c10587b5042e05ec090831107ce11bc238802b017e07642e8457b86ae01b400180cb0236118c3d1846107e214441d2821106be01a4184861b0dfe029c23785d10056162208bc55f022e1fda1e2c3c50d2d0846037806d04220d7a2aec69f0caa18f40028622814f05243ad879103b20c3405343a58de610d413b83a500d10d5e288846108c60fc43fa858507ca0d5c3fb87b50a1e085c3c487db02e615721abc5110b0a0f9400180cb08c2118c3fa83f10f7e1e243ed8357055a00c410b803d0af5161623084630fea000c065811b0a221ea43fb87b50ffe085c3c481a5035217d42c283ce8f53118423187f50006032c08d83f10a221efc1af878906ae085c01e81230eda0a4c3ed87a90b0b11bc238802b023a16142e8450f87e217ec00e800d001600c428747ff87e214442fd801d0ff300343d747db87a60f340d684428f530f9c3d447bf87e214442fd82770f5e0f9428780310e3f0e9421b800a8a1f1c7c28747af8542143c3c3c4370b0d1d4e22187708e970f3c0a381210f7e182a2e8c6590ba20af2329c3d300f60f3230dc30d06120f32188c3cf06220f4a11fc237047d1776133826509c10fb625e83ed0fb51066029837b0d0d091e20c82468ae31d4c30d4531872e17ea0eec53103ba15c400285dc82ff07040bf8189042d04de0c78136888b0aa422243578de605cc0b5844500cd0456102811506ad17ee2e080d107e20d8403245c180d601b43fc458f80da1fd2271c58f0b8217ec27140e780da01ac068806500be05ec17680e685130a2410e46218c42194c31d80050d390cae3d8848285e315a43a742c785920b1c178832a8ab70da42ad83628def063c09c4247842e06460c882468ddf06442bb4131826201522bbc41b0f5e1bda270c071090e1e1c2bb44db903a05ea095c4db09c200d4095815a81771d2c05d45f184ce17c22a5c54b01a61bba2f8c0d106c201ac1cf85f10ff30b7c02f454b887605d42a582df08091fde10587ae81d3180440e80e9011d1fd603580d106c60da417687b504160e1c10e80eb02021fd4171801302f51fd616f817700c90d5e1a4858482db0d5c093848f02d91fb613485928fd7080c3cb475d88be1d7422c47e98e5211fa0e6c25b03991f96102834b0fd9164e25785928ae30024006800b0ae114463e086be806701d401944e9820a13a2248c433096212741ca8399093e041403e83d50a12069c20286e105de17e21d8c3830921022e04583b08203034c0804033802e00ca274c06b0a210de61bc84e8800b0d0c00247318e6202e2286c36d0a19152e21d854a8e730e6c39c47378e6e09da2fbc395108d0a4603785f680970a4402540478322011a13dc07500ee09ea1c8c3910fc3042c1d447df8eea1ca440f47db8692081c23d47c78ef612923e2c4c10692081423d400583d200123e0c0210d851ee63d180b48f6f07a430847af85f6106a3d6c29b0d3d1e9e259873c8f030dec167835e8c0b0d7c30283688ef701b43c0477784d2129231fc65f0c7e1f843084751895a127239cc4b90afd1b8e320864385520d7a320c2dd03090fce1f984a489b30b742dc42d788fe120c26c8409044a1a2a098c2d70261182617d835e8be3099c1f880648b870bb41b445938862127a2c6c269093d152e13283a500cd12062a584808a8b05c42cf450181a601a2144c1a7043108e63158251051104061f881010011077600481dc822f08e409340f3824e1a1a06ec0f301ba045a278c55908931b1435887db0891112e112844a805b028c01644d58c561c72268c2e30b2511ce3d786f2888b0d8c1af80cb05a601521f8c0d30de6207410c8369055203b4176838686b30344001c81d00060862155c2ab00d10b66004860885831a1c154c37b0f6d090e127873884230b64006420b80a6140201ec18d048d007e00f82f7007a0844105405f801a03441b4403d8d7e118401e805f0d7e1b0c3d583b684230f9415240e78c56086a01ec03d08c2090c02f803d0f56084400f835905ee0dac14b8387009e039c07682a507e20f9423982190c810a0e11586888487084401e801f05ee090c3be82a507ca11143654245851211dc1414243803e)))) (q (q (ReplayFast.packedGroup 6 0x19040a684050b9a15dc12781f904260a1205dc0bf074500f6288846308c20e4c01e83e707ca045c0158071090e07741218114807b0e4c07386530e3e0e4c05d804e8037000c288801b07be118405f803d00261d1c005839701a20414300836108c61ed413b8756807b1444001801b07be02fc230846301ba10843f1803d047a032c07b8397020103de07380bb0c1503762888003003613a41ef8463017e118407380dd005e0024074c03b0e5903761ef80bf01ce00341d1842d0076011c25e824708b102fe18783130799006e230801a803f1b441ec869e8037000c00f801b01a204141b086ca80371444001801b003e002c08b86ca803f1444231801b000602fc07b80dd022e161c06880e900ca0b7c3fe87f707fa007c1e385aa81bb037407bc5110036000c36580f7022f007421b8175080a0d74377828881ef0e5c2c340bf817e006c00183a301ee02fc288846300060344080c10501d200bc16f87fd0f6a0862074c103020a03a207bc0bf01bb000c3be85110036000c3c480d1020a136c10f40bf8a22006c00183970ca6039c02786cb017710dc0ba84050e5a0b7c018404f872e0fd4004802e808f068c0cf83ce807706940d483ce8037118428880030f1a1d9c288846300060c3c18983cd06160e4c037806d0036157c2dc87f705f211cc155838080370e4c037806d082a007c155838108e6082c3da817b0b3d000e00d8511000600ec1ef84bd08560c7c30d845f08ae062c321403b8006006c023803b06be0c042f0403b8006144402383e707ca0f5c00d8461041a118c01d804e808f144400180470ece0c42023c5110036000c01d806f08c2011c05d8415003e0aac3b680d307e20da4127830d045902ee288861b06be0da41bd80d300d20ac414a83cd060e0a9402fc7c509820d1416487eb0071011e288800308c6006c01d8461008e105400f82ab0eda14441f283e707ae118410686f3009f0dac3af86c908fe15a42a482eb078a0a6c097862c808f006c23085110006118c01d861b06be0da41b5837b01a601a41588295079a0a5c20e8307008e1b243af804f08fd011e1b58297041a0a941a282c9008e0a0c36b404f8ad215ac2a48559009e1b443c9863c809f1f241754047806e1b5c24185690a5615c201dc2dd086a1b8a001c01b0a2200ec1ef804f0006004c3a3800b01a2156a001c01b0a2200ec1ef804f022e00bc22280030176017c149804681770f7c035816b01ce085a023c0030a2200ec1ef865301a2040410c40038a2200ec1ef801b009e045c0e1802f088a12f40c4804708b210b400680d10202000a027c421058200f60b8841307fd00ee05d801300361184027851108c61d7c2ad80d10246049401d83d707ce0f9409c8053065217841b586c908fe15a42a483c48077004c2ad80d10016051c0b9812308c611843ed80e70e96068c10b803d031a13043e281390406059423d82bf007500f6009827705c60d7c1b4837f01a200f205dc01b08c2013c2888191082a0f9c2318117026a1db405d844500a605bc117878901a2135405f40bb8176064205fc1170eda0f9c231813508c210541b4836305260aa43a9816b0342086a05dc18f0a22118c1f283e70056013c00d846908de11c41da80bf01ee1e8c05d80dc81ef000c14480f70f1102fe05f81930005063e28883e500361184231827706520884027875f07ce0f5c2f0836b031d064e0ec811d01a201c205fc0bf04be03dc2844191809e006c23085110fb6045c01881c305260ab41b582a900be01ac07381910cd607840ec81ff0bd906460b58463033e050c3af8415026a0e0c0c98221031f1b2424185690a921584175409d8bca1a5a027c01b0a22013c04e83e508c20644160846908de0ed407b800b0246063c00e41918bf61c7a04ec04f0036118428882c1013a039c080c2610cd502762fd850f031e048a027c51103220f9400d846108320b04194804f013a1bcc2a28009008e007204ec78703a60b7c2dc404f8582013c231846100d617042988065020203dc04e846906920ee20c8c01b08c2144420c81af0a62094c0c841af81ce0fc401782df001a10dc2dc41918a22006c230841908c60b04027866b035e039c28781910c3106be1308530822f034c0d786f28037144408b83df0036094400780130e8e0844036842b062207541e6813f02920484381802b04de02a423184bf08be0a0413f827d08f608743dc834e84ef01443d942518a22045c1ef82110856186c1e6836905621402108c11708c2006c28883df042103b6105838702f603b42cf421585ba094208bc461022e08543654251886a1c02122c30d06121d6a116c3090ee10856288855f05ba1fdc1af41af8b86145a08bc01b022e06bc1298251001506be2308511042a0f9c08b822d0026144423181af024604e4029820b0eb108b6288821507ce045c230851108c606bc00581230dee007210ac01b08c21444108c0e704a606be23187f4822f006c288811704a6094407381af0f11045e08b86cb035f14441f28461003606bc06880d3042a1ebc13b87f70dd906be28883e508c2006c1b4836305da0b7c3fb83870dc203ac08080650f5d045e230801b0a22039c231858e81cf194c03e8625079d02fe0d784428037006c23083f10a220f7c05f806d00de10ac188861b03aa0f34158830300d204fc090879f043e) (q (ReplayFast.packedGroup 6 0x118c047809f03ae028c1e883e7022e13d405740098012156c045850a81931054001836306be022c03482cf019201540688463048202ea068c0030a220f9c06840bb838e02ea045c00901aa0b8a015c0f30006045425787d902361444018800b076e04043af80b5096609b424b82490542051c184860508c60494060811501e6000c288800b0e2e00ac045820d041e1882092c1e303fe07f415e411b8cf219f43c2866e816b1444018800b016a129208ac46101e7002c36380f30d6a14443cd8433093a046c16e855f0c82045420286090d9a03d41ea82a7055e1a6c20d82dd080a05a4124867b0ea21194247868d091219441b2851f044603040bc411b8d8e002c288803101ee199a08ac2dd0dfa190422980f5079d03fe090814c81ef1e6c219826b0a1103ce3638031001603cc07b813c81e703cc16c826707f605aa07bc43905ba1ba41b4820b019604c2079c439093a0b7437480f3091e05c420040f1885205ca068c4a504d6049437440b5887a1312053c1430d99025e36683d90d35020e14d869a806300c4288800b000601ac21f85e9093a09a412d8469026900c6018851080e3105c1624031801617a4134866680170e741cf8083016a01c4004800b0062029c28840858012002c07b4083822a021404b8083066e197a04bc51101e2013421d814b08d20f3a041c0ff071204542a580850a2203c42c9804d0966195c32c86650a22025c0ca865f06ee13ec2b4856d0a5614d42a188550ace0e4438483a707520a5c32d831706320b0c08783e5054e03441998083004a13aa07fc115010a1444078804d094e19a204bc3e7012d03c6288843b073e0e740d581a701ce04b420283e50a5d0216288811501fe04e436c843b032a0e2408d85c70c061ad436686d306ee199c3fd82a70e5e15a42b6852b0a6a150c1978333074e0ea404280f1015a0c642754139895a073207fc511022a10ec1cf839d01fe199c0a4814b02720f3a07fc11501fe131c17e866681ff045436680ff07ae025c0a1c3db0c7103fe36681150a9619ec34686b50c06165421d83890cce0bf40a5816d079e03fc31c83f7036e0ad4232865106f2088c40187d1025e141c28184c909a6144c0cc815b0b4e00d426f814281ff04540a5843b07aa0a9c1e782690a9619ec35a86d9073a0e240f7817b07d2194428f851d0a420d3434d82a10446140c2998541063a0b7c3a68333075603fc30f809f020e1cc20bdc09707d2122434d4115822a1b1c28884b30af1034621f874501a1045608a84310d8e14442728592822b1b1436380030a22118c33b86890c9a05ec08a863482f706dc111812f03ca17140e586c90492129c319411587ce04520a1c43f0e92050c31c4173896e12720b7c1450c1d051e0a3836882d7099c2524149829604a20a3c3090526156a06ac05105a6019406a414387d2160209ec5f105b104e6219813905be0a84096807d034a013422a83fe8273006c22981a7009904d625280df01cd0496252812504d20514305830907a1049608a826c82471b3c31d87630d1d046e25b8578822f140c2b2878b0ed5045621f858082030aac00640fd8c0a0b8c2ad8051091903b625280fd0ab60da414983cc802701ac25280fd0ab60da400982930ee103a61c1878b09e215aa06fc43d0f8d037621486f8816f02dc2aa8565002a1932069c2690c6502ee0be813c816f0e0c22440b5873a0e7c00640a9873a1c82017c3df005d026e259839f0afd025e21b8580809f10d426c403d828a07f404b8794803710dc20240038006006c1cf826706b100be214860a8037000c288809b007a00bc13180a9009e004406980dd0e5a08641ce858309c2129c37d854b03e6006a054c2630f2205243758061079e11dc24f404f8006026c01782630a22013c076839d09c21bec23b8632809f026c01780030a22013c1ce84e1087e168a04dc0030a2212cc12a882f0c6606e4026839d01bd00be001851101760e7401783e50152026c0048265053d02a6009800b054210fc3e1409b800602ec0548511005e0f941f3802b073a0404132854b0c6611d423b84630135029e0968574805f000c05d839d0a22029c017800904ca03a2053c00b046e10fc3a5402f800602ec1ce8511014e129c01782650c65029e01e800301760454054839d0a2200bc21f82650a96019c1e6849f05260f3c01d8463028600ac05380b50ba1029e0538366816b032c3d180b7104e02d208ac00301760e7428880d1005f003401740d1887e019c15683cc817700f4001851101a2037405d80ed001611a439040ed807a0374288800301a203b4080c00d01ef1c3428440ed8006144421e806905561e0c1db40dd8a22000c068800f01a61bcc0048369087a0b74167878301d9034613285e88177118c027800b0a22000c21e80a9062204fc0ea821501761c8205ac479016902de06587a3023602da05dc02b08d611b404dc09b0ba1013e0018511005e013c07385e90019013e21e82b1079900f60018511092212c41ca87ab0e42099411f401b84ee1ed42684003803600f405d8002807b006c288803d07be12fc00180bf074602fc068800b009d034621681bb0e820bd41d78238807b000c01e801b0177166c335403d8d9611840018511022e00f410a800a807b1444001801b0d96118401e80bb022e161c230811707ce1e3418583130abe) (ReplayFast.packedGroup 6 0x1a5c36580d30f76058435841a181a61b2a0cfc09f0419066e1f286ba83330fa438840ed871603b20cac3e90e4905e60a1817883271b5c34886d1013e18f2069c0d30326050c21f80208327020425884a0832310242df40d380421244258849d0286034c331418f87ce1c920bcc17909410146028832305ee0eca07dc6bb01f6198a0c6c4b50ec2062e0a1849c81f71b2c3d28407005e1b1a06ec3e3028a0f42017c3df095e034c21480dd0e32115c1358305005d02360a184a2802312dc214841e801f004407d800e8023023407d80108313108422e804f01e9046e1f181bf0aa6116c26185d4808f0c942618047023607520c2c04d04b2033a06ac1f901a90526185814882d70cfc1ec829b081a06d42cb85550ea90316062865708c2083433e867f001212c4338837302d606143f6814309421be4135842f0a710616336867d0cf2027c2f286290cde07f41a2879682d712c40fc816b04b216340d681d8818b195c0c2867b0ce6083433f86750012020404786710c52031433684b30f4e07e424f859b0dd6076a0a3c4b30f4e096424f859b028d061633e84610cf505f625580df05fa050c25040d7894e127a005c1e5001501a62198068819b10cc0ea40c788660ff2032c0c700c90266066806480df026403240118022035a007c00f01ad01ae1b687e0802701bc035806d002503de07780f682cf03bc30e414b8966073424e84a10872097400640f781ee1a2a06fc2fd04d6037a05bc0b70d7103a61c580e90da101a60c2806881df029401086d081d30024353407b840a12cc12c81d90942127c12b831300f502963688807014a124436240a5814a03a4345866504b2013436240e98d66199400486a706de03bc1a580e908c614ac178864e81df02940ff80090d4e0dbc231847b0c9e0f943a7872901d1029600486a70966129c258868b0d9e1acc1b781670cca07fc0308263014a0f240a281db07ae129431b84630116193c185874f01de0462052c06104c6052c0ed80a50dd6121c39a83cc82cf002435384a70d9e12cc34584b10d660dbc33c820d0e9e15a428287d10c6e023c33240e7820a039a062c36f00e308ac3a7872b0b59014e0b381630ae6067c0e280c500a6100c2fc8070815302a432f409d88c21b2436287b1013905ee00486ca82f3099c00641738da21b5c34f8161867e1e1204fc6e5013e15a2067c04d08661dfc082806d019e0584187875a82df12cc20f416d828e127a0b5c73d0e720e6400641698fa6002432a4149820a01b20a1c3990285051e189806c82870e6c006413d861e040c0064139884a109c006413587fe101417782e081d3154434c4069886603a4096406785de17e409a406580ca01a4033800c826b0fe41e641338f5a04ca098c4210822116c17483fc824b05141f1845c82470f7c20387e50d9610843f183fd08ae0a4c381411b885a10ac0064117885612dc3bf84cd06161e341dd86fc822b0abc3de410187b6183207ec3db0c5d03de353864f0c3a1acc367833d0716043c1b7876e81e712e42bc40ed8d22002434140eb84d209ac0b7800c81d303d420240e58a32158a06fc00d07320ada06cc20101ab130423d40d184d60032067c77b093e0c4c25040c988121e72062c18b038902161b6870e801b161c06c800d010902ee1a283eb104102de1bb86d68147028c19640b589820d143f540af8012197434186a70d4a108c0cd40a9871619ac004865c81470a6c34e4047808e1d0200fc6d50a560ad43d680a9003e1ae419683770fad007e05182b50f5a1524368801f08c21b5c20483be81530ad42a480af08c2007c05486d6815f0cfc05186b881530ad43d686d108121b0c3f3863d00630f9c01840a3856a1eb42a480a307da18f4097873f0e09028e2958623012a0d0c198409f825e0f6c204881881371214355836d0d6d022e081806d874200241d1403d83920832018c511007a19aa005c22b036e216413a40098012002c04087aa801700241ca86c7001610e42fb878100621272005c0090d8e0e54333800b0d7d013e20985c908b100c625a84d8802710ec3bb400b8f3609a407b400981e6000c018800b0a2200243cd8433093a12cc08a80dd009e20a400983e5079e0d8c10587f701ea0ffa027c0f705ba157c304804e802703cc0058511001210cc24e80030f361cdc00982a108d20f32009c0030a2202a425980de8013002c0098009094209ac33140138026125c045811501e612bc00480030a22002c1db844f0cc601b404d80fd0916156a04dc3e5055a00f4161408b8026125c07984af0012026c036811500061444018800b076e198c045836b06c61ff41c2809e8117045420e80f30012026c00185110d12022c22085550ebe028c1e98463028a02dc36440a38ebe0f5c1f380e90245027e20a80fb019e031438d87910482019414a80d500aa02ec047c3e70079022e07980090136107408a875f0d12144400583cb028e205407d81df03fe07f405b8620802703cc004800b094a09ac0368511002603b2004c0090a2200c400587210989002605a80f30a2200c424b800900570f940ea400981e6000c01880b5096609b424b84af022a144400583b7020200241b5835f01920914072400981e61444018811500160edc08084af089e1f6400180b5096609b424b802b0eb60324004831500d20b3c1ad838701d6))) (q (q (ReplayFast.packedGroup 6 0x1e6039863080ef01d40398389003e1dfc35740758d6201ce1c5801f00120052035c3ef06420b2a031c163030e0592020c7cb011601b407c80bc802b1f54106801f01a611f404d8015008203143ef861500f61972020c6a5003e00540b784330d45005600f80d308fa026c020868300d61a9c2048569002a0832020c06b0d4e102403180410c5e206c106406b8d4a010431784630c8e01ac34184610d56007c25780d30d42108c24f8073018a098c32e407383ca1fca035c01f088e09c40574063808203f4353801f095e0f5c03286a280831a8c02086a480bb127c0a483fc80b700fc364405984d20342027c10b009d015e07d847e80471ad436a838b00121aa2001c003004606ca029c0030255013e011800300fd01160018044800f008c00180068003008c00180008073000c011805c8053000c265402781da1a12012c42305fa037c04640238b8e009401480230a66015c2dd833700a5008e2de804f0b660f94011802509e6009c2d78059016a00e41a287c50b42169406a859d0f6e025419d80b080b3009c2d785270b7a013c2d985bb0b9e002423184b30b6e1694412859d00ab08143f740278b52015c2dd820d09ee158c29385bd004e008c04784610b42172c0ac837710aa0ef400a404f80aa013a02bc0d30b9d015614d8339004a00a423085cb10aa149c29980538666014c03185ce80a70e2c027c01f01a616ea021c1690c9100b60bb81710132030c16a8054800b118435f84bb081e010c21083fd009e124c17680050abe049c1be832703790016207842107fa12ec027849305da1184021811b0c720ffc34d84650ca217e41ea80050242069430f814d04ae0b6416d8301005a06f435e80f4809f010c210840f07fa0ffc119814f047603d416a82d105420f52021c42109760f842078553009d010600f803f87ce002406984330352063c1e7813f0082010c055820700a6059c2318057007e047c09b83fe80af0024069809b0fb202243344053895e068a021c3e7086601040c786690866063c004865d0086034c1f384330352063c05486590cbe0dbc087833d075214f42b2852506a60b343ce8407018d010e219818f0c2101061e6819b01ad00fe01b80528007015c02c804100b600fc02182090006175c035860280e312bc032c429034500ee25a818d0ec210bc0bc400f80ca0152001c05700b2010402d803f0086082402d805900ae010c01f804109c6000c23186028007044c303807700f2000c2ff840907b6114408986070bb6000c2ff83db0812206c2ab4003816601d42ed81130c0e03640a8845d007604ec090814d00e6000c2f3822b0195000e089860701b2117409d807309f201c42f1824f0e3a180c00181f9097e1c9c070800e8197134c28a81e504f502ce03a85db0306036422e80f501b2044c303822108ba04ec03984f90aca180c00187dd0bdd01d621085db0226181c06c80cb00ea038c0394075844201dc03a84f909a601c428a85e3039e02cc12482310bce079413940cb81b210842ed81130c0e046409d807309f201c42f1821d0dfa0ffc0d880cb00cd01ce097807700e6054c0ab81e503d20f742f386030ba61f942f5411981b21172089c4610c05038e09d845c809f108420783ff07fa116422b804f033a0c0417481c1001a053c02a849301c61bc40c440d98c060f5c03b807300f208341ef83e508c204bc2ff85eb0c0e102414d87e70a9a153c2a3852309fe155415c8157089a0a9c29d40318daa007e3618031003d02de25c81cd016d02ee25c8433014902de25c80a50e7210e400640a5893e127412d8142812312d439c8139039a062a038c5650eea140c1bb85f30c0614440388091012a174c1a485030aca072405285d70b621f440f185e70bbe212c29b80d4814b0f9c1f687c5014a102424040718a22089c0e8812f0bae01ae04785de80c700242db405f801219ac004801f011e1442028c319071a0e9a024c38f00d5011e08e86db03b500e61a280d8803f18f42318655003e00e434884610dae02dc0384039807218f42318655003e011c3f284610da21b5c05b83db0812046423f40478c7a118c32a812f003e1ae431181e908c2018c36b4039841a00e40e4855c8073007c31e8039009212fc02340498d72118405b8172808f118436b873f0f5a04cc29684c90d86118c09187e70ca900e6348801f08c21b5c05b84630caa08ac01c8569090500e60a08654803f007c36884bd008e1b0c1ef847b0072118c2ae81ff0cd5011e01c834908c6157200fc7d70812011c06280390d3e118c106801f0ad20122023c0390d3e102400186ad06e611fc2b48463003d00e63618039068a0f94230820d0cd603540c9403987ca0d1402883250fca017c01c8047055a0b2c159811280a30fac25e834508f601440ff80d30cd5014619284bd07d60d1401c80bb05960a3c02882a2803f007c32a4141803e1a7a04ec1a10d9605843e0809d033e1ac40a081ab02f608320d5c1610f8210740d6417b8012121407581c902f615a42b6852b0a86197431f8337065a14341a58037052e0c5c16540eb81d614a20cfc19f035506b60d48688833f18d40a0819f0d89039e0d185a303aa11b413585b50949035e3c180e701ad06ae34487c102c2107436581a98966068e24f858b0939066e187878282f71eec3a7416188c205ec0cd86c50d92) (ReplayFast.packedGroup 6 0x8612681088003000402a401f8002008200dc00100bd0066000804e802b000400d40098002013c01e8373032a179400a4005808e00062328511001200440028019000200c425680270afa00940fb8259003e044401f40098bb2006402c812f008200242ec801900b207a402b808500d500260048030800b00140004019800200940188511004e00040fa8779028a00aa004c0b7000300cc0268511006200cc02b803b08ca1764000805d004a016c0f380590022006401b800900810006018803308ca1764000801780a600c2000c03d00ae0db401d801d000213e4289853d004a008c1bc8845099e005c00a8011006e001a00bc057003a0db4028803b0092012c0118845099e14341d4801500220c6c017803700b204bc0ad801702aa00d401c819709ba08a40144001803a00f402b836d0076012c385850300da010c412806301260cb4008801500020a64012803700b2001c0db804509ba13bc28d80350046056c27b84fd0a66150c0248051014206041994033806200940be80408013002400e803d06da0054032806700c60c740b5852d0e1614ac290853d09120aec1d682a7006601a420582cd05cd01b61ba87f080c3092c405405d8bb2078c01281e500ba018201bc1fb006d01ae01e8030800b001402040538012010200cc4a90031005e00b8052803f096400f406386da154201bc03707d205140cc806310ca1e52003c007014d008e003802280cf001c04b4065800e020a02fc00707e50176003833480b7001c4014059800e18e2025c0070b2900ee003868c804b001c333401d800e1b3200dc007098d0056003869a8023001c30f400f800e0fda004c511000e005421180590b32003c00e80c7059a00ec00d80090022002c40483e3025a053439182210da61f3402a80e509050046003801500b200742118599018e0094138803b0036002408a812907c21ef406682ad0bba012c2fc805b094a04c413b82e9002204f407c815f02ba01ac1a8806f0f41002e00583cc80b3005406382cd0076006c012800700121b4c33d87cd00aa039427d4015804a09c400d80090826005428880cf08aa019c22e80f50df9015e00386b4802b001c01d86d300120054203801b004a1ad43ce85630a3215a428287cd0822199c35f8057024a088411a86390b5a194202bc0070012005401186670e760d52012c0070d1a009435f403b881e12a400d842300ba1bd2012c4b70036108c07881170d2a01b200dc423096a127c01d8423096a0244012877b0cc200243bf8105028601f40d3812d00360a4c09a4055800e002400a80230da61f341a94025896a0092008c01102fe116a026c0070db1003e00783fe8043001c02680210f35013e00386d2808f001c2334041800e1b1a01fc073051500f60048014805f0434027402d818a19ea015c259095a1c54081801e801f0ff40ba8171005a00341688291001d009e25c80f30e72029421e800c802b005435440218286131a003c0070041007e0b6873c803313b4214871901ba0c3c02c4017802e00640ad400b8c360e12003c00701a6007a003c00b000e1982005c00b0056001c00f803f01f6118c013805f06ee16442b4852b0c7d002e0158007003e017c038800b0cc900ae0138765000e017c1bb83df07ca02243324027803e00ac01e83e5069601c4013802f040e00dc02084a50bd210f438383cb058d00f62598054805f017c00f802b07ca01c40778007007e02741bb80fb00ae15ac2ac86270f261962015c027000e007c02f802b001603ba015c4af0e31002e1bb800a804f020400f400b8fb20222003c01f0f82001c00580270056098c24c818503460f7c0b0402b8016001c0ff87c1005611a405f80468057007c00381ff00ed009e0ff8495093601da005c7c1000e07fc00f800b087a0164023400b8f82007c01780590e42007c017825910c61f04325805f06ee12bc04782d70ada150c003801f095e03bc02f87c1004e0ddc384826b04b2092401586810c5a002c032402f894a007a003c03d00be0ddc00f87c1028e001c0178009002a11f406480f6805f11fc203802e800f007c0a3805f06ee009c2b685430f82007c003807500f1001e02f83770ada150c3b28027074e0c5c1d4801f001200542b4852b065e158c28c835501b60d4c196828d05ca0a5c04385350a921f0418e8007021e02b4340807b0665001e309840907ca03ac080860d000e0f0203dc2a707ca03ac161407982ce1da43454077894216d40b6406588c6191202fc06500be0f94357405f8d5e01dc359840900ca017c24280790696185c23186490fd2207a03cc01f00ee1acc032807908c603ac3248631013e1a140fc84b308f501e603286b1007f00fc03c40778d5e01941f580710d71019600f80650dbe1ac434986b307b2102402f84850d7208343ec86af065a00fc29688330c61019625780650d5d008623080210dad016e04c821880870a741b840218042016c02180770d9210cc0738079801210cc1e783cd055e0ab409a81a501fd01de02183e50041010e03b804300e2008203bc04307be1b0203ac4af00cb0f7c0324073901a0a1a021c69d01a61adc19f800901361b3c00a88450a7e14ac051402780ea0e24013814b003d009e02f87cf004e01cc03c8077095e01ec04f8463008501ee07486b280e701cc02f87cf007e01d2039c0730d5d)) (q (ReplayFast.packedGroup 3 0x10cc012801700ae00f43b980150e6603040024001802e144401884330012000400783cf0016139a000c0170a22006400e802d00621024004800700b2000405d803b03220894225856b0ade156426b85fd062e0bfc012800d002207ac01080610005003600e80170a2210cc3a1800900b202ec01d81b7068e008c37d801f0286003412482af062a0b6c13c812d0eb6041c0eb80290171000600e8019006200f402b80c90ac6146401280170a2210cc00d81850026000424c8015059a009c09e806880130074288803108660024012401d802e0072015c341003d00163738004805301bc002402783da0012011c1f10009) (ReplayFast.packedGroup 1 0x2080310006000413180248007005c2888031000602ec00084330055000e288801d00321024018803d00020dcc23f85630a32)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  intro h42 h43 h50 h53 h58 h59 h64 h106 h107 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R u59 (R u57 (R u43 Z3002 43) 57) 59)
  have u63 := (R u59 (R u57 (R u43 Z3011 43) 57) 59)
  have u51 := (R u59 (R u57 (R u43 Z3013 43) 57) 59)
  have u27 := (R u59 (R u57 (R u43 Z3015 43) 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1414,(R Z2750 u125 125),Z4008⟩,⟨(R u71 (R u70 Z345 70) 71),Z1621,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4090⟩,⟨(R u71 Z729 71),(R u71 Z1988 71),Z3563,(R u71 Z729 71)⟩,⟨(R u70 Z1089 70),Z2363,Z3912,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1481,Z2833,Z4030⟩,⟨(R Z495 u27 27),(R (R Z1743 u106 106) u114 114),(R (R Z3260 u123 123) u125 125),Z4132⟩,⟨(R u65 Z830 65),Z2049,Z3656,(R u65 Z830 65)⟩,⟨(R u71 Z1144 71),(R Z2430 u107 107),Z3945,(R u71 Z1144 71)⟩⟩,⟨⟨(R u6 Z256 6),Z1529,Z2855,Z4049⟩,⟨Z580,Z1837,Z3309,(R Z4156 u51 51)⟩,⟨Z929,(R u42 Z2236 42),Z3761,Z929⟩,⟨Z1210,(R (R u50 (R Z2563 u49 49) 50) u58 58),(R Z3969 u53 53),Z1210⟩⟩,⟨⟨(R u71 Z302 71),Z1572,(R u122 (R u121 Z2973 121) 122),(R (R Z4071 u27 27) u51 51)⟩,⟨(R u70 Z667 70),(R Z1900 u69 69),Z3372,(R u70 Z667 70)⟩,⟨Z986,(R Z2324 u105 105),Z3866,Z986⟩,⟨(R (R Z1374 u89 89) u123 123),Z2679,(R Z3986 u27 27),(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1427,(R u50 Z2764 50),Z4012⟩,⟨(R u65 Z396 65),Z1637,(R u122 Z3195 122),(R Z4097 u53 53)⟩,⟨Z745,(R u71 Z1997 71),Z3569,Z745⟩,⟨(R u70 Z1097 70),Z2382,Z3924,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1492,Z2837,Z4034⟩,⟨(R Z526 u107 107),(R Z1769 u51 51),Z3292,(R Z4137 u60 60)⟩,⟨(R u50 Z854 50),Z2060,Z3708,(R u50 Z854 50)⟩,⟨(R u71 Z1152 71),(R Z2458 u64 64),(R Z3949 u27 27),(R u71 Z1152 71)⟩⟩,⟨⟨(R u70 Z273 70),Z1534,(R Z2880 u64 64),Z4055⟩,⟨Z613,Z1850,Z3317,(R Z4160 u53 53)⟩,⟨Z939,Z2268,Z3778,Z939⟩,⟨Z1269,Z2627,(R Z3974 u60 60),Z1269⟩⟩,⟨⟨(R u71 Z310 71),Z1578,(R u122 Z3089 122),(R Z4075 u27 27)⟩,⟨(R u70 Z676 70),(R u70 Z1935 70),Z3384,(R u70 Z676 70)⟩,⟨Z1004,(R (R Z2328 u105 105) u125 125),Z3876,Z1004⟩,⟨Z1389,Z2683,Z3990,Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1457,Z2782,(R Z4017 u27 27)⟩,⟨Z421,(R u65 Z1673 65),(R u122 Z3203 122),(R Z4101 u63 63)⟩,⟨Z771,(R u71 Z2003 71),Z3596,Z771⟩,⟨(R u70 Z1103 70),(R u43 Z2389 43),(R Z3930 u53 53),(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1510,Z2841,Z4040⟩,⟨Z551,Z1784,Z3296,(R Z4142 u53 53)⟩,⟨(R u50 Z863 50),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3715,(R u50 Z863 50)⟩,⟨Z1163,Z2480,Z3954,Z1163⟩⟩,⟨⟨(R u70 Z278 70),Z1562,(R Z2885 u64 64),(R Z4060 u60 60)⟩,⟨Z622,Z1881,Z3333,(R Z4164 u63 63)⟩,⟨Z951,(R (R Z2272 u106 106) u107 107),Z3823,Z951⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z2643 u113 113),(R Z3978 u63 63),(R (R Z1294 u25 25) u58 58)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1587,(R u122 Z3093 122),Z4081⟩,⟨(R u7 Z691 7),(R u70 Z1944 70),Z3427,(R u7 Z691 7)⟩,⟨Z1039,(R u42 Z2334 42),Z3881,Z1039⟩,⟨Z1404,Z2693,Z3998,Z1404⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z1477 u89 89) u125 125),(R Z2804 u114 114),(R Z4026 u51 51)⟩,⟨Z450,(R u50 (R u42 Z1701 42) 50),Z3247,Z4109⟩,⟨Z787,Z2019,Z3620,Z787⟩,⟨(R u7 Z1126 7),Z2416,Z3936,(R u7 Z1126 7)⟩⟩,⟨⟨Z188,Z1516,Z2846,(R Z4045 u60 60)⟩,⟨Z576,Z1822,Z3300,(R Z4146 u63 63)⟩,⟨(R Z897 u114 114),(R u43 (R u42 Z2225 42) 43),Z3733,(R Z897 u114 114)⟩,⟨Z1191,Z2486,Z3962,Z1191⟩⟩,⟨⟨(R u7 Z286 7),Z1567,Z2907,(R Z4064 u27 27)⟩,⟨(R u6 Z635 6),Z1889,Z3341,(R u6 Z635 6)⟩,⟨Z975,Z2306,Z3829,Z975⟩,⟨(R (R Z1370 u89 89) u123 123),(R u50 Z2659 50),Z3982,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1611 u64 64),Z3097,Z4086⟩,⟨(R u71 Z721 71),(R u70 Z1950 70),Z3509,(R u71 Z721 71)⟩,⟨(R Z1051 u69 69),(R u42 Z2342 42),Z3906,(R Z1051 u69 69)⟩,⟨Z1408,Z2729,(R Z4004 u51 51),Z1408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1419,(R (R Z2751 u113 113) u125 125),(R Z4009 u60 60)⟩,⟨Z368,Z1634,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4093⟩,⟨(R u71 Z730 71),(R u71 Z1991 71),Z3564,(R u71 Z730 71)⟩,⟨(R u70 Z1091 70),Z2365,Z3914,(R u70 Z1091 70)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1482,Z2834,(R Z4031 u63 63)⟩,⟨Z503,(R (R Z1744 u106 106) u114 114),(R Z3261 u125 125),(R Z4134 u51 51)⟩,⟨(R (R Z840 u89 89) u113 113),Z2051,Z3658,(R (R Z840 u89 89) u113 113)⟩,⟨(R u71 Z1146 71),(R Z2433 u107 107),Z3946,(R u71 Z1146 71)⟩⟩,⟨⟨(R u6 Z257 6),Z1530,Z2856,Z4050⟩,⟨Z609,Z1846,Z3310,(R (R Z4157 u51 51) u63 63)⟩,⟨Z931,(R u42 Z2238 42),Z3762,Z931⟩,⟨Z1212,(R (R u50 (R Z2565 u49 49) 50) u58 58),(R Z3970 u53 53),Z1212⟩⟩,⟨⟨(R u71 Z303 71),Z1573,(R u122 (R u121 Z2976 121) 122),(R (R Z4072 u27 27) u53 53)⟩,⟨(R u70 Z668 70),(R Z1901 u69 69),Z3373,(R u70 Z668 70)⟩,⟨Z1001,(R (R Z2325 u105 105) u125 125),Z3873,Z1001⟩,⟨Z1375,Z2680,Z3987,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1449 u25 25),(R u50 Z2765 50),(R Z4014 u63 63)⟩,⟨(R u65 Z399 65),Z1638,(R u122 Z3196 122),Z4098⟩,⟨Z749,(R u71 Z1999 71),Z3570,Z749⟩,⟨(R u70 Z1099 70),(R u43 Z2383 43),(R Z3927 u51 51),(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1494,Z2838,Z4035⟩,⟨Z527,Z1773,Z3293,Z4138⟩,⟨Z856,Z2061,Z3710,Z856⟩,⟨(R u71 Z1153 71),(R Z2460 u64 64),(R Z3950 u27 27),(R u71 Z1153 71)⟩⟩,⟨⟨(R u70 Z274 70),Z1536,(R Z2881 u64 64),(R Z4057 u51 51)⟩,⟨Z616,Z1851,Z3320,(R (R Z4161 u53 53) u63 63)⟩,⟨Z942,Z2269,Z3780,Z942⟩,⟨(R (R Z1291 u25 25) u58 58),Z2639,Z3975,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u71 Z311 71),Z1579,(R u122 Z3090 122),(R (R Z4076 u27 27) u63 63)⟩,⟨(R u70 Z677 70),(R u70 Z1938 70),Z3386,(R u70 Z677 70)⟩,⟨Z1032,Z2329,Z3877,Z1032⟩,⟨Z1392,Z2690,Z3991,Z1392⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1462,Z2783,Z4020⟩,⟨(R u42 Z431 42),(R u65 Z1679 65),(R Z3208 u125 125),Z4105⟩,⟨Z775,(R u71 Z2004 71),Z3615,Z775⟩,⟨Z1105,Z2410,Z3932,Z1105⟩⟩,⟨⟨Z162,Z1511,Z2843,(R Z4042 u51 51)⟩,⟨Z560,(R Z1794 u107 107),Z3297,Z4143⟩,⟨Z873,(R u43 (R Z2192 u41 41) 43),Z3716,Z873⟩,⟨Z1172,Z2482,Z3955,Z1172⟩⟩,⟨⟨(R u70 Z279 70),Z1563,Z2890,Z4061⟩,⟨Z625,Z1883,Z3335,(R Z4165 u60 60)⟩,⟨Z972,(R (R Z2297 u41 41) u61 61),Z3825,Z972⟩,⟨(R Z1295 u58 58),(R (R Z2644 u113 113) u123 123),Z3979,(R Z1295 u58 58)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1608,(R u122 Z3094 122),Z4082⟩,⟨(R u71 Z714 71),(R u70 Z1946 70),Z3432,(R u71 Z714 71)⟩,⟨Z1041,(R u42 Z2335 42),Z3898,Z1041⟩,⟨Z1405,(R Z2695 u114 114),Z3999,Z1405⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1478 u125 125),(R Z2805 u114 114),(R Z4027 u53 53)⟩,⟨(R Z472 u106 106),(R u50 (R u42 Z1707 42) 50),Z3257,(R Z4110 u60 60)⟩,⟨Z789,Z2025,Z3644,Z789⟩,⟨(R u7 Z1127 7),Z2418,(R Z3938 u63 63),(R u7 Z1127 7)⟩⟩,⟨⟨Z189,Z1522,Z2847,Z4046⟩,⟨Z577,Z1825,Z3305,(R (R Z4153 u51 51) u53 53)⟩,⟨Z898,(R u43 (R u42 Z2227 42) 43),Z3735,Z898⟩,⟨Z1198,Z2487,Z3963,Z1198⟩⟩,⟨⟨(R u7 Z287 7),Z1569,Z2908,(R Z4065 u27 27)⟩,⟨(R u6 Z638 6),Z1890,Z3351,(R u6 Z638 6)⟩,⟨Z977,Z2311,Z3830,Z977⟩,⟨(R (R Z1371 u89 89) u123 123),(R u50 Z2660 50),Z3983,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1613 u64 64),(R Z3103 u123 123),(R Z4087 u60 60)⟩,⟨(R u71 Z723 71),(R u70 Z1951 70),Z3512,(R u71 Z723 71)⟩,⟨(R Z1053 u69 69),Z2357,Z3907,(R Z1053 u69 69)⟩,⟨Z1409,Z2742,(R Z4005 u53 53),Z1409⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1420,(R (R Z2752 u113 113) u125 125),(R Z4010 u60 60)⟩,⟨(R u1 Z370 1),Z1635,(R (R Z3183 u58 58) u61 61),Z4094⟩,⟨(R u71 Z732 71),(R u71 Z1993 71),Z3566,(R u71 Z732 71)⟩,⟨(R u70 Z1093 70),(R Z2380 u106 106),Z3916,(R u70 Z1093 70)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1485,Z2835,Z4032⟩,⟨Z506,(R (R Z1745 u106 106) u114 114),(R (R Z3263 u123 123) u125 125),(R Z4135 u53 53)⟩,⟨Z845,Z2054,Z3674,Z845⟩,⟨(R u71 Z1148 71),Z2435,Z3947,(R u71 Z1148 71)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1532,Z2857,Z4051⟩,⟨Z610,Z1848,Z3315,(R Z4158 u53 53)⟩,⟨Z933,Z2266,Z3763,Z933⟩,⟨Z1213,(R (R u50 Z2567 50) u58 58),Z3972,Z1213⟩⟩,⟨⟨(R u71 Z308 71),Z1575,(R u122 (R u121 Z2979 121) 122),(R Z4073 u27 27)⟩,⟨(R u70 Z670 70),(R u6 Z1912 6),Z3375,(R u70 Z670 70)⟩,⟨Z1002,(R Z2326 u125 125),Z3874,Z1002⟩,⟨Z1386,Z2681,Z3988,Z1386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1450 u25 25) u61 61),(R u50 Z2766 50),Z4015⟩,⟨(R u65 Z405 65),(R u1 Z1647 1),(R u122 Z3197 122),(R Z4099 u60 60)⟩,⟨Z755,(R u71 Z2000 71),Z3589,Z755⟩,⟨(R u70 Z1100 70),Z2384,(R Z3928 u51 51),(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1508,Z2839,Z4036⟩,⟨Z528,Z1775,Z3294,(R Z4139 u63 63)⟩,⟨(R u50 Z858 50),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3712,(R u50 Z858 50)⟩,⟨(R u71 Z1155 71),(R Z2461 u64 64),Z3952,(R u71 Z1155 71)⟩⟩,⟨⟨(R u70 Z275 70),Z1537,Z2882,(R Z4058 u53 53)⟩,⟨Z618,Z1852,Z3328,(R Z4162 u60 60)⟩,⟨Z945,(R (R Z2270 u106 106) u107 107),Z3782,Z945⟩,⟨(R (R Z1292 u25 25) u58 58),(R (R Z2641 u113 113) u123 123),Z3976,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u71 Z312 71),Z1581,(R u122 Z3091 122),Z4077⟩,⟨(R u70 Z679 70),(R u70 Z1940 70),Z3390,(R u70 Z679 70)⟩,⟨Z1034,(R u42 Z2330 42),Z3878,Z1034⟩,⟨Z1402,Z2691,Z3992,Z1402⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1468,(R Z2800 u114 114),Z4023⟩,⟨(R u42 Z437 42),(R (R Z1687 u105 105) u113 113),Z3245,(R Z4107 u51 51)⟩,⟨Z784,Z2005,Z3617,Z784⟩,⟨Z1110,Z2411,(R Z3933 u60 60),Z1110⟩⟩,⟨⟨Z163,Z1512,Z2844,(R Z4043 u53 53)⟩,⟨Z574,Z1799,Z3298,(R Z4144 u60 60)⟩,⟨(R Z895 u114 114),Z2223,Z3719,(R Z895 u114 114)⟩,⟨Z1178,Z2484,Z3956,Z1178⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1564,Z2896,(R Z4062 u63 63)⟩,⟨(R Z627 u69 69),Z1884,Z3337,(R (R Z4166 u60 60) u63 63)⟩,⟨Z973,(R (R Z2299 u41 41) u61 61),Z3827,Z973⟩,⟨Z1353,(R (R Z2646 u113 113) u123 123),Z3980,Z1353⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1609 u64 64),Z3095,(R Z4084 u51 51)⟩,⟨(R u71 Z717 71),(R u70 Z1947 70),Z3433,(R u71 Z717 71)⟩,⟨Z1045,(R u42 Z2336 42),Z3902,Z1045⟩,⟨Z1406,(R Z2696 u114 114),Z4000,Z1406⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1479 u89 89) u125 125),Z2806,Z4028⟩,⟨(R Z473 u106 106),(R u50 (R u42 Z1710 42) 50),(R (R Z3258 u123 123) u125 125),Z4111⟩,⟨(R u65 Z821 65),Z2028,Z3652,(R u65 Z821 65)⟩,⟨(R u71 Z1139 71),Z2422,Z3943,(R u71 Z1139 71)⟩⟩,⟨⟨Z190,Z1523,Z2849,(R Z4047 u63 63)⟩,⟨Z578,Z1828,Z3307,(R Z4154 u51 51)⟩,⟨Z926,(R u43 Z2230 43),Z3759,Z926⟩,⟨Z1204,(R u50 Z2553 50),(R Z3967 u51 51),Z1204⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1570,Z2909,(R Z4068 u27 27)⟩,⟨(R u70 Z661 70),Z1892,Z3352,(R u70 Z661 70)⟩,⟨Z982,Z2317,Z3854,Z982⟩,⟨(R (R Z1372 u89 89) u123 123),(R u50 Z2663 50),Z3984,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1615,Z3158,Z4088⟩,⟨(R u71 Z726 71),Z1958,Z3514,(R u71 Z726 71)⟩,⟨(R Z1056 u69 69),Z2358,Z3908,(R Z1056 u69 69)⟩,⟨Z1410,(R (R Z2747 u113 113) u125 125),(R Z4006 u53 53),Z1410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1421,Z2753,Z4011⟩,⟨(R u1 Z373 1),Z1636,(R (R Z3184 u58 58) u64 64),(R Z4096 u51 51)⟩,⟨Z739,(R u71 Z1994 71),Z3568,Z739⟩,⟨(R u70 Z1095 70),(R Z2381 u106 106),Z3922,(R u70 Z1095 70)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1488,Z2836,(R Z4033 u27 27)⟩,⟨(R Z522 u107 107),Z1746,Z3291,Z4136⟩,⟨(R u50 Z849 50),Z2059,Z3707,(R u50 Z849 50)⟩,⟨(R u71 Z1150 71),(R Z2456 u64 64),Z3948,(R u71 Z1150 71)⟩⟩,⟨⟨(R u70 Z271 70),Z1533,Z2859,Z4054⟩,⟨Z612,Z1849,Z3316,(R (R Z4159 u53 53) u60 60)⟩,⟨Z937,Z2267,Z3776,Z937⟩,⟨Z1214,Z2626,(R Z3973 u60 60),Z1214⟩⟩,⟨⟨(R u71 Z309 71),Z1576,(R u122 (R (R Z2998 u106 106) u114 114) 122),(R (R Z4074 u27 27) u60 60)⟩,⟨(R u70 Z674 70),Z1926,Z3382,(R u70 Z674 70)⟩,⟨Z1003,(R (R Z2327 u105 105) u125 125),Z3875,Z1003⟩,⟨Z1387,Z2682,Z3989,Z1387⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1451 u25 25) u61 61),Z2781,Z4016⟩,⟨(R (R Z417 u89 89) u105 105),(R u65 Z1670 65),Z3198,Z4100⟩,⟨Z758,(R u71 Z2002 71),Z3591,Z758⟩,⟨(R u70 Z1102 70),Z2386,(R Z3929 u53 53),(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1509,Z2840,Z4039⟩,⟨Z550,Z1778,Z3295,(R Z4141 u51 51)⟩,⟨(R u50 Z860 50),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3713,(R u50 Z860 50)⟩,⟨(R u71 Z1156 71),Z2470,Z3953,(R u71 Z1156 71)⟩⟩,⟨⟨(R u70 Z277 70),Z1561,(R Z2884 u64 64),Z4059⟩,⟨Z619,Z1880,Z3331,Z4163⟩,⟨Z947,(R (R Z2271 u106 106) u107 107),Z3783,Z947⟩,⟨(R (R Z1293 u25 25) u58 58),(R (R Z2642 u113 113) u123 123),(R Z3977 u63 63),(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u71 Z313 71),Z1585,(R u122 Z3092 122),Z4078⟩,⟨(R u7 Z688 7),(R u70 Z1941 70),Z3424,(R u7 Z688 7)⟩,⟨Z1035,Z2332,Z3879,Z1035⟩,⟨Z1403,Z2692,Z3997,Z1403⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z1476 u89 89) u125 125),(R Z2801 u114 114),Z4024⟩,⟨(R u42 Z440 42),Z1693,Z3246,(R Z4108 u53 53)⟩,⟨Z786,Z2011,Z3619,Z786⟩,⟨(R u7 Z1116 7),Z2412,(R Z3934 u60 60),(R u7 Z1116 7)⟩⟩,⟨⟨Z187,Z1513,Z2845,Z4044⟩,⟨Z575,Z1820,Z3299,Z4145⟩,⟨(R Z896 u114 114),(R u43 (R u42 Z2224 42) 43),Z3722,(R Z896 u114 114)⟩,⟨Z1181,Z2485,Z3961,Z1181⟩⟩,⟨⟨(R u7 Z285 7),Z1566,Z2906,(R Z4063 u27 27)⟩,⟨(R Z628 u69 69),Z1886,Z3339,(R Z4167 u63 63)⟩,⟨Z974,Z2304,Z3828,Z974⟩,⟨Z1365,Z2647,Z3981,Z1365⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1610 u64 64),Z3096,(R Z4085 u53 53)⟩,⟨(R u71 Z720 71),(R u70 Z1949 70),Z3508,(R u71 Z720 71)⟩,⟨Z1048,(R u42 Z2341 42),Z3904,Z1048⟩,⟨Z1407,(R Z2699 u114 114),(R Z4003 u51 51),Z1407⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1480 u89 89) u125 125),(R (R (R Z2832 u51 51) u53 53) u63 63),(R Z4029 u60 60)⟩,⟨Z474,Z1720,(R (R Z3259 u123 123) u125 125),(R Z4112 u63 63)⟩,⟨(R u65 Z824 65),Z2045,Z3653,(R u65 Z824 65)⟩,⟨(R u71 Z1142 71),Z2424,Z3944,(R u71 Z1142 71)⟩⟩,⟨⟨(R u6 Z255 6),Z1528,Z2850,(R Z4048 u27 27)⟩,⟨Z579,Z1834,Z3308,(R (R Z4155 u51 51) u60 60)⟩,⟨Z928,(R u42 Z2234 42),Z3760,Z928⟩,⟨Z1207,(R (R u50 (R Z2562 u49 49) 50) u58 58),(R Z3968 u51 51),Z1207⟩⟩,⟨⟨(R u71 Z301 71),Z1571,Z2910,(R Z4069 u27 27)⟩,⟨(R u70 Z664 70),Z1895,Z3353,(R u70 Z664 70)⟩,⟨Z983,(R (R Z2323 u105 105) u125 125),Z3861,Z983⟩,⟨(R Z1373 u123 123),Z2678,(R Z3985 u27 27),(R Z1373 u123 123)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1618,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4089 u63 63)⟩,⟨(R u71 Z727 71),(R u7 Z1968 7),Z3515,(R u71 Z727 71)⟩,⟨(R u70 Z1086 70),Z2359,(R Z3910 u27 27),(R u70 Z1086 70)⟩,⟨Z1411,(R (R Z2748 u113 113) u125 125),Z4007,Z1411⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
