import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 132507057660081) (lf 286727) (lf 286727)) (node (lf 96218610196643) (lf 131953610063926) (lf 96218610196643) (lf 96218610196643)) (lf 4362592287) (lf 5973401673)) (node (node (lf 1695903) (lf 3178773) (lf 1695903) (lf 1695903)) (lf 11879686309) (lf 55531042086981) (lf 6376054815)) (node (node (lf 13745439023113) (lf 3318163) (lf 13745439023113) (lf 13745439023113)) (lf 33538661834773) (lf 8560262142083443769540) (lf 495453140528414758)) (node (node (lf 14966579355) (lf 12482723857) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 7583965263) (lf 7584194605))) (node (node (node (lf 1220741) (lf 2072701) (lf 1220741) (lf 1220741)) (node (lf 26940786663433) (lf 126456722931776) (lf 26940786663433) (lf 26940786663433)) (lf 864796144299327646) (lf 14564376788)) (node (node (lf 5570207763) (lf 3195173) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 8412670170696942895236) (lf 6376104017)) (node (node (lf 102815008792731) (lf 13422862408) (lf 102815008792731) (lf 102815008792731)) (lf 103366241058964) (lf 119860459299010) (lf 7047274597)) (node (node (lf 2617548835) (lf 16107044881) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 5704933395) (lf 139104396091597))) (node (node (node (lf 756683911430455428) (lf 770110) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128105521160357) (lf 119861129461846) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744825) (lf 14698504347)) (node (node (lf 46732801155093) (lf 3162419) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446959) (lf 127007083520195) (lf 811075)) (node (node (lf 4093911069) (lf 12080021511) (lf 4093911069) (lf 4093911069)) (lf 104465954168982) (lf 14027432133) (lf 7047028777)) (node (node (lf 29140078370853) (lf 16912449560) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810925) (lf 414379549934518292) (lf 7584211023))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (lf 102266259726498) (lf 5033746499) (lf 68725718556749)) (node (node (lf 47830836387863) (lf 3227975) (lf 47830836387863) (lf 47830836387863)) (lf 8855234388183685070992) (lf 3837319128084159971396) (lf 486445941139210276)) (node (node (lf 1302559) (lf 15301640199) (lf 1302559) (lf 1302559)) (lf 4362543157) (lf 7449731143) (lf 1080992018976014504)) (node (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472861) (lf 423386749323591702) (lf 62129856946257)))) (node (node (node (node (lf 1161964990027153414) (lf 8892402629997261095088) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 127005338443943) (lf 116560715481146) (lf 127005338443943) (lf 127005338443943)) (lf 4228341791) (lf 5973401625)) (node (node (lf 139273) (lf 3162391) (lf 139273) (lf 139273)) (lf 15906218149) (lf 112713432342723) (lf 52232909938719)) (node (node (lf 2066179465188917542920) (lf 3187075) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 270246767524986916) (lf 8560262142083443769480) (lf 131407277777095)) (node (node (lf 8191210140627843104918) (lf 13422362641) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487979) (lf 7583965257) (lf 8389501005))) (node (node (node (lf 73735) (lf 8389361724) (lf 73735) (lf 73735)) (node (lf 3837138962656239321096) (lf 117661166649416) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 35738356260897) (lf 52233044189259)) (node (node (lf 3025491222364862709779) (lf 3211559) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819243183) (lf 47833655337027) (lf 51683221241936)) (node (node (lf 102815008776339) (lf 15301910628) (lf 102815008776339) (lf 102815008776339)) (lf 34638307680279) (lf 5167996997) (lf 7047274569)) (node (node (lf 2886000675) (lf 11274616856) (lf 2886000675) (lf 2886000675)) (lf 35738222026781) (lf 5839151123) (lf 1135039063399366860))) (node (node (node (lf 630801) (lf 17249042624) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 138552827412566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728417) (lf 6241869901)) (node (node (lf 10182981059645553156114) (lf 3162431) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62126769446953) (lf 118211393151171) (lf 57731139264549)) (node (node (lf 6241624093) (lf 12482723847) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 15906480325) (lf 128108608659625)) (node (node (lf 10773132750418941878306) (lf 105564391079976) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 95509714816837451367415836) (lf 121510330671253) (lf 909391))) (node (node (node (lf 647185) (lf 3178765) (lf 647185) (lf 647185)) (lf 4094009387) (lf 13624713411) (lf 139103053766869)) (node (node (lf 84022336846697872777953286) (lf 3195211) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959857203) (lf 3837319128084159954952) (lf 130307497435301)) (node (node (lf 2080595991) (lf 16107044871) (lf 2080595991) (lf 2080595991)) (lf 35737953443865) (lf 14966989007) (lf 7315677227)) (node (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (lf 9298023808194401697964) (lf 122610110881943) (lf 508967238281003088)))) (node (node (node (node (lf 1204359) (lf 811091) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 126456320278586) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405495) (lf 5973385289)) (node (node (lf 1187977) (lf 3162395) (lf 1187977) (lf 1187977)) (lf 3288719403) (lf 125907840311491) (lf 6376054815)) (node (node (lf 3246879176145877762056) (lf 1089553) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 270246767524872212) (lf 6107521091) (lf 130857454854342)) (node (node (lf 35736342732825) (lf 14362001425) (lf 35736342732825) (lf 35736342732825)) (lf 279256166205636650) (lf 132505178595529) (lf 62129722662957))) (node (node (node (lf 1122439) (lf 17249050845) (lf 1122439) (lf 1122439)) (node (lf 97318121824421) (lf 131954818023496) (lf 97318121824421) (lf 97318121824421)) (lf 292768064666533920) (lf 423388948615282714)) (node (node (lf 84672462880915) (lf 3195179) (lf 84672462880915) (lf 84672462880915)) (lf 16040452267) (lf 56630687899719) (lf 50583441113120)) (node (node (lf 981886983952629915) (lf 139271) (lf 981886983952629915) (lf 981886983952629915)) (lf 252231819058266134) (lf 6241787981) (lf 62129454227529)) (node (node (lf 11208532131) (lf 12885426200) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 1744981) (lf 1135037413527748780))) (node (node (node (lf 1207006484530167824) (lf 3195139) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 8560118009301034107016) (lf 138553095848026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545760) (lf 68725718605909)) (node (node (lf 117110136348821) (lf 3178821) (lf 117110136348821) (lf 117110136348821)) (lf 91882494649641645356941328) (lf 8486430125394151096454) (lf 59930430971973)) (node (node (lf 14832345243) (lf 13422362631) (lf 14832345243) (lf 14832345243)) (lf 3825655861) (lf 5436465227) (lf 132506789388489)) (node (node (lf 99517145063587) (lf 119858042454056) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472891) (lf 118761551593620) (lf 132507192058063))) (node (node (node (lf 9961593105864873607174) (lf 3293453) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315267629) (lf 46734143692867) (lf 995415378645057692)) (node (node (lf 118208171532435) (lf 3342673) (lf 118208171532435) (lf 118208171532435)) (lf 3691405347) (lf 110514274869385) (lf 127558718357668)) (node (node (lf 6375596055) (lf 196625) (lf 6375596055) (lf 6375596055)) (lf 106115288719541) (lf 16040714443) (lf 60480388087850)) (node (node (lf 56628540153895) (lf 102266795671606) (lf 56628540153895) (lf 56628540153895)) (lf 9298023808193998979228) (lf 122060287959190) (lf 508966138500743216)))) (node (node (node (node (lf 1597587) (lf 2072795) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447494) (lf 116561118134336) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691372703) (lf 5973286937)) (node (node (lf 1204243) (lf 3178785) (lf 1204243) (lf 1204243)) (lf 3154468903) (lf 125908377215173) (lf 122610177982622)) (node (node (lf 50031738707987) (lf 12080685108) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 120410282221763) (lf 1071984270166769830)) (node (node (lf 87045020344130017658339344) (lf 15301640209) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279255615845777434) (lf 1080978823225868432) (lf 68726792429613))) (node (node (node (lf 40134926082057) (lf 1153060608667254972) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 125358553464916) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421857) (lf 14967087323)) (node (node (lf 46731190509587) (lf 3178801) (lf 46731190509587) (lf 46731190509587)) (lf 8781505959783715651750) (lf 98531217785703672605851654) (lf 6778806307)) (node (node (lf 1946378261) (lf 196615) (lf 1946378261) (lf 1946378261)) (lf 105015777091735) (lf 7315628109) (lf 57731139051561)) (node (node (lf 1351717) (lf 14630469656) (lf 1351717) (lf 1351717)) (lf 35738221977629) (lf 51132995510293) (lf 7584211023))) (node (node (node (lf 1286277) (lf 3260675) (lf 1286277) (lf 1286277)) (node (lf 96218878664867) (lf 131956831289446) (lf 96218878664867) (lf 96218878664867)) (lf 4765294659) (lf 8389369941)) (node (node (lf 1237015) (lf 3293509) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 40136939708425) (lf 486445941139456068)) (node (node (lf 12684861589) (lf 14362001415) (lf 12684861589) (lf 12684861589)) (lf 3825655849) (lf 5302214727) (lf 1080992019110461640)) (node (node (lf 125906229436579) (lf 138549740404776) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138605) (lf 52232641470487) (lf 131957436039342))) (node (node (node (lf 1302663) (lf 3244303) (lf 1302663) (lf 1302663)) (lf 11879686315) (lf 55531042021443) (lf 6376087639)) (node (node (lf 963857191810515078) (lf 3342675) (lf 963857191810515078) (lf 963857191810515078)) (lf 92484965266054652776169490) (lf 119311039013061) (lf 61029942616103)) (node (node (lf 12819112095) (lf 12080021521) (lf 12819112095) (lf 12819112095)) (lf 105565532897460) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 88858040197222780681601030) (lf 117659958689846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4362592315) (lf 1777753) (lf 132507191877809))))) (node (node (node (node (node (lf 286739) (lf 141303419314353) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 138550679928886) (lf 100616656707747) (lf 100616656707747)) (lf 34638576148511) (lf 729175)) (node (node (lf 1695919) (lf 3195157) (lf 1695919) (lf 1695919)) (lf 12685025453) (lf 11953868503918762827842) (lf 778319)) (node (node (lf 31337759301653) (lf 3178857) (lf 31337759301653) (lf 31337759301653)) (lf 29140480991253) (lf 7969930299079227113608) (lf 468430992672604198)) (node (node (lf 12819095703) (lf 12483436602) (lf 12819095703) (lf 12819095703)) (lf 34638710399027) (lf 5436448841) (lf 8389501029))) (node (node (node (lf 1351813) (lf 68726792364093) (lf 1351813) (lf 1351813)) (node (lf 26940786647049) (lf 131954281152576) (lf 26940786647049) (lf 26940786647049)) (lf 864796144299262110) (lf 14564376776)) (node (node (lf 1812127763) (lf 3227941) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 8412670172895966150788) (lf 6376103969)) (node (node (lf 120407194837147) (lf 14228168788) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 119860593516738) (lf 57731273498665)) (node (node (lf 2885984291) (lf 16107315312) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 50033618214979) (lf 139104396091565))) (node (node (node (lf 900799099506311300) (lf 7382745150) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128105521225897) (lf 125358687682646) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744817) (lf 999920078253801626)) (node (node (lf 46732801187861) (lf 3195187) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 118211393167559) (lf 811043)) (node (node (lf 6241394717) (lf 12080701492) (lf 6241394717) (lf 6241394717)) (lf 101167352037526) (lf 14832771277) (lf 108807456308923179341512744)) (node (node (lf 55528357437477) (lf 98967321215016) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810909) (lf 121510599237829) (lf 7584210991))) (node (node (node (lf 918828892453732484) (lf 3178761) (lf 918828892453732484) (lf 918828892453732484)) (lf 1417261) (lf 5570617411) (lf 68725718556701)) (node (node (lf 47832447000599) (lf 3260743) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827497320592) (lf 3246987285079943315464) (lf 130307766132933)) (node (node (lf 2214846487) (lf 15301927012) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 7449862223) (lf 7449976907)) (node (node (lf 6641602578041397330052) (lf 116560312827956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971885) (lf 396364601467912214) (lf 62129856946225)))) (node (node (node (node (lf 1204357) (lf 9445818464107209818288) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 117660227125306) (lf 127005875314855) (lf 127005875314855)) (lf 4228309039) (lf 5973385289)) (node (node (lf 270353) (lf 3211543) (lf 270353) (lf 270353)) (lf 15906349229) (lf 117111478853827) (lf 6376087631)) (node (node (lf 3246879176145877778452) (lf 3219847) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 270246767524986900) (lf 8560262142083443753096) (lf 131407277777063)) (node (node (lf 1318945) (lf 13422960712) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 101553901283135817486237712) (lf 8389500973))) (node (node (node (lf 188423) (lf 68726725247036) (lf 188423) (lf 188423)) (node (lf 3837174991453258285064) (lf 119860189937736) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738356162593) (lf 51133398278171)) (node (node (lf 10134659219) (lf 3227943) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 56629748359235) (lf 51683221241888)) (node (node (lf 120407194820755) (lf 15436128358) (lf 120407194820755) (lf 120407194820755)) (lf 34638307581975) (lf 6241755211) (lf 7047274537)) (node (node (lf 3422871587) (lf 12080021528) (lf 3422871587) (lf 3422871587)) (lf 68723839311931) (lf 6107586627) (lf 1135039063399366828))) (node (node (node (lf 368669) (lf 17248944320) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 125358956118106) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197695665) (lf 8389369947)) (node (node (lf 99516339626131) (lf 3277119) (lf 99516339626131) (lf 99516339626131)) (lf 91880723694654925561987088) (lf 127008023044291) (lf 59930162520133)) (node (node (lf 10805813403) (lf 12483354682) (lf 10805813403) (lf 10805813403)) (lf 35737953558581) (lf 15906611405) (lf 132506789404873)) (node (node (lf 10773348923201055662114) (lf 109962437656616) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557187765) (lf 120960776315076) (lf 909359))) (node (node (node (lf 385031) (lf 3195149) (lf 385031) (lf 385031)) (lf 7315234859) (lf 13624729795) (lf 121510733455517)) (node (node (lf 84023517438318590189256710) (lf 3342667) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187619) (lf 114912455614661) (lf 129757943210180)) (node (node (lf 4228112411) (lf 16107233392) (lf 4228112411) (lf 4228112411)) (lf 4362543145) (lf 16040730831) (lf 7449894987)) (node (node (lf 30239321546787) (lf 126455917625396) (lf 30239321546787) (lf 30239321546787)) (lf 9298023808194401697948) (lf 119311441649815) (lf 508967238281003056)))) (node (node (node (node (lf 1335431) (lf 811059) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 131953878499386) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405487) (lf 48933972287513)) (node (node (lf 1319057) (lf 3195163) (lf 1319057) (lf 1319057)) (lf 3288719399) (lf 125908377182403) (lf 122610245099727)) (node (node (lf 1269787) (lf 1187973) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 12175256455500821782594) (lf 130857454854310)) (node (node (lf 2214830105) (lf 14362484822) (lf 2214830105) (lf 2214830105)) (lf 279256166205636634) (lf 132505178579145) (lf 68727060930637))) (node (node (node (lf 1237127) (lf 16980484317) (lf 1237127) (lf 1237127)) (node (lf 101716168335525) (lf 138551887888456) (lf 101716168335525) (lf 101716168335525)) (lf 292768064398032928) (lf 423388948615217178)) (node (node (lf 1220629) (lf 3244331) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 56630687883331) (lf 6913040483)) (node (node (lf 981886983818403986) (lf 1187847) (lf 981886983818403986) (lf 981886983818403986)) (lf 279253966913847318) (lf 7315529805) (lf 62129454227497)) (node (node (lf 11476967587) (lf 13422362648) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 51132995625029) (lf 1957999))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (node (lf 3959791659) (lf 126459138850916) (lf 3959791659) (lf 3959791659)) (lf 9445602264933595480224) (lf 68725718605901)) (node (node (lf 810733704834072708) (lf 3195205) (lf 810733704834072708) (lf 810733704834072708)) (lf 132503030849705) (lf 8486466157489704943750) (lf 59930430971941)) (node (node (lf 10805813397) (lf 13422878792) (lf 10805813397) (lf 10805813397)) (lf 35737953558569) (lf 5436465223) (lf 132506789388457)) (node (node (lf 125905424130211) (lf 125355600674856) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665325) (lf 120960574849172) (lf 132507192058031))) (node (node (node (lf 1302673) (lf 3326221) (lf 1302673) (lf 1302673)) (lf 4094009381) (lf 55530236715075) (lf 1135028616763637916)) (node (node (lf 118209782145171) (lf 3162451) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 119311039013063) (lf 129757741613220)) (node (node (lf 6375858207) (lf 1187864) (lf 6375858207) (lf 6375858207)) (lf 101717107974313) (lf 14966972615) (lf 60480387891242)) (node (node (lf 56628003266595) (lf 105565330604086) (lf 56628003266595) (lf 56628003266595)) (lf 1564735) (lf 118761685827734) (lf 141303419363565)))) (node (node (node (node (lf 1597603) (lf 2072763) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 117660629778496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309487) (lf 729113)) (node (node (lf 1543675923) (lf 3211553) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 125908377247941) (lf 122610177917086)) (node (node (lf 10404224882845128286226) (lf 12214902838) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366442524836) (lf 120410416439491) (lf 130857387475110)) (node (node (lf 106113677910173) (lf 15302008932) (lf 106113677910173) (lf 106113677910173)) (lf 12819341499) (lf 5839167571) (lf 139104396091621))) (node (node (node (lf 9740061028098951421958) (lf 7449862207) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 128105521160359) (lf 126458065109076) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744829) (lf 14832853195)) (node (node (lf 46732801122323) (lf 3211569) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 98531217821735768159698950) (lf 843875)) (node (node (lf 4093878299) (lf 1105944) (lf 4093878299) (lf 4093878299)) (lf 101717107859607) (lf 14027432139) (lf 7584161865)) (node (node (lf 29139809902627) (lf 15301640216) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311925) (lf 414379549934633028) (lf 7584211047))) (node (node (node (lf 1417349) (lf 3285391) (lf 1417349) (lf 1417349)) (node (lf 95669055742114) (lf 138553901154406) (lf 95669055742114) (lf 95669055742114)) (lf 5033730115) (lf 6241820701)) (node (node (lf 30238247673875) (lf 3342661) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607917) (lf 57729796874311) (lf 486445941139456036)) (node (node (lf 14832345237) (lf 14362402902) (lf 14832345237) (lf 14832345237)) (lf 3825655833) (lf 6375989323) (lf 1080992019110461608)) (node (node (lf 99517413531813) (lf 100067638165556) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138589) (lf 47834326425623) (lf 131407076245678))) (node (node (node (lf 1433735) (lf 3260687) (lf 1433735) (lf 1433735)) (lf 11611234469) (lf 46734412161093) (lf 778331)) (node (node (lf 963870385950048390) (lf 3178845) (lf 963870385950048390) (lf 963870385950048390)) (lf 1482805) (lf 128107132035269) (lf 61029808365639)) (node (node (lf 14966595743) (lf 12080783412) (lf 14966595743) (lf 14966595743)) (lf 101717040857256) (lf 1712209) (lf 7584194661)) (node (node (lf 88859811084653856798556166) (lf 119858981978166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356211743) (lf 5973401685) (lf 141303419347177))))) (node (node (node (node (node (lf 548883) (lf 9445818464107210014928) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 105565599039546) (lf 127004935774371) (lf 127004935774371)) (lf 4228341815) (lf 5973401625)) (node (node (lf 927837191354318982) (lf 3227925) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906250925) (lf 11953940561512800755778) (lf 778271)) (node (node (lf 18143619768329) (lf 3285391) (lf 18143619768329) (lf 18143619768329)) (lf 33538930286629) (lf 8560226109437932765320) (lf 495453140528185382)) (node (node (lf 14966579351) (lf 12885426193) (lf 14966579351) (lf 14966579351)) (lf 34638710399019) (lf 62127843418185) (lf 7315693645))) (node (node (node (lf 1613957) (lf 8389492828) (lf 1613957) (lf 1613957)) (node (lf 2066251531580122365960) (lf 138551351017536) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 860289795624386718) (lf 14564360392)) (node (node (lf 3422740499) (lf 3309861) (lf 3422740499) (lf 3422740499)) (lf 11879702699) (lf 8412670172896167501956) (lf 6376005665)) (node (node (lf 102814874558611) (lf 14362386518) (lf 102814874558611) (lf 102814874558611)) (lf 1499191) (lf 1679437) (lf 7584161895)) (node (node (lf 3422855203) (lf 16912449553) (lf 3422855203) (lf 3422855203)) (lf 35738222026805) (lf 6107619411) (lf 139104127590605))) (node (node (node (lf 237585) (lf 141304224686273) (lf 237585) (lf 237585)) (node (lf 128104984289417) (lf 126458199326806) (lf 128104984289417) (lf 128104984289417)) (lf 141300197728441) (lf 1810525)) (node (node (lf 10182836931263069331474) (lf 3178813) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 62125695672361) (lf 127007486189767) (lf 1876069)) (node (node (lf 4093878293) (lf 12214255623) (lf 4093878293) (lf 4093878293)) (lf 855785096552431766) (lf 15906513101) (lf 132506789404901)) (node (node (lf 55528894308389) (lf 100066832859176) (lf 55528894308389) (lf 55528894308389)) (lf 95507501207548606221221916) (lf 121510599237781) (lf 909415))) (node (node (node (lf 253969) (lf 3211529) (lf 253969) (lf 253969)) (lf 3288703019) (lf 6644359235) (lf 105181121517887267174711324)) (node (node (lf 47832446984211) (lf 3342663) (lf 47832446984211) (lf 47832446984211)) (lf 8855301943827497287824) (lf 3837319124235667931144) (lf 130307766132901)) (node (node (lf 4228128799) (lf 15435874311) (lf 4228128799) (lf 4228128799)) (lf 3825639465) (lf 14027448523) (lf 7449976875)) (node (node (lf 8412490009117514285188) (lf 117659824472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971869) (lf 423386749323493398) (lf 62129856913489)))) (node (node (node (node (lf 1335429) (lf 9445818464106941382832) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 119859250413626) (lf 100617059360931) (lf 100617059360931)) (lf 4228309023) (lf 729173)) (node (node (lf 401425) (lf 3227927) (lf 401425) (lf 401425)) (lf 8707709976289488486564) (lf 125907571876035) (lf 6376087583)) (node (node (lf 3246879172297385738248) (lf 1089543) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 252230719546621972) (lf 5167996995) (lf 128108608413863)) (node (node (lf 2214846489) (lf 14227767313) (lf 2214846489) (lf 2214846489)) (lf 34638576115755) (lf 114912858317001) (lf 68727060930661))) (node (node (node (lf 319495) (lf 68726725247036) (lf 319495) (lf 319495)) (node (lf 3837174995301750325256) (lf 125357748158536) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738221944865) (lf 52232909905995)) (node (node (lf 10403094675) (lf 3309863) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 47834058006599) (lf 51683221176352)) (node (node (lf 837756402579759250) (lf 16107217008) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913945638) (lf 7315497035) (lf 57731273269289)) (node (node (lf 6644097059) (lf 12214255640) (lf 6644097059) (lf 6644097059)) (lf 33539064504365) (lf 6107586579) (lf 1080994217999302828))) (node (node (node (lf 630813) (lf 3162371) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 126458467762266) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7121298999747529801888) (lf 6241869853)) (node (node (lf 117108525670547) (lf 3309887) (lf 117108525670547) (lf 117108525670547)) (lf 91882494582086001678942224) (lf 127008023109831) (lf 59930162520101)) (node (node (lf 10537361557) (lf 12885426183) (lf 10537361557) (lf 10537361557)) (lf 31339772813353) (lf 8707854109071898132676) (lf 132506789404841)) (node (node (lf 10773348927599370608674) (lf 116559507521576) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 106115557187757) (lf 990910679573102740) (lf 7449927759))) (node (node (node (lf 647199) (lf 3244301) (lf 647199) (lf 647199)) (lf 3288703013) (lf 111063963566275) (lf 139103053717709)) (node (node (lf 84023517546408279781031942) (lf 3178833) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3557187603) (lf 119310502125765) (lf 129757943210148)) (node (node (lf 6375596059) (lf 16912449543) (lf 6375596059) (lf 6375596059)) (lf 4362543129) (lf 13893198023) (lf 7449894955)) (node (node (lf 56627600613411) (lf 131953475846196) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808194401632412) (lf 122609976533143) (lf 508967238280806448)))) (node (node (node (node (lf 1597575) (lf 679987) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 138550948364346) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691405471) (lf 5973385241)) (node (node (lf 1450129) (lf 3244315) (lf 1450129) (lf 1450129)) (lf 4228259887) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 50031738724379) (lf 1089560) (lf 50031738724379) (lf 50031738724379)) (lf 101716973625493) (lf 113813212455107) (lf 1071984270166769830)) (node (node (lf 4362346525) (lf 14630469649) (lf 4362346525) (lf 4362346525)) (lf 279256166205571098) (lf 941365585509941392) (lf 68727060930605))) (node (node (node (lf 1368199) (lf 141304224653533) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 117661971955796) (lf 92919941079177) (lf 92919941079177)) (lf 292766964886405152) (lf 414381199000682522)) (node (node (lf 29138736029715) (lf 3309867) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 56630687948871) (lf 827491)) (node (node (lf 1286173) (lf 1105937) (lf 1286173) (lf 1286173)) (lf 279253416822489110) (lf 6241755205) (lf 7047258185)) (node (node (lf 11476983971) (lf 14227767320) (lf 11476983971) (lf 11476983971)) (lf 68723570860061) (lf 51132995624981) (lf 7584211047))) (node (node (node (lf 1417361) (lf 3227907) (lf 1417361) (lf 1417361)) (node (lf 3959775267) (lf 131956697071716) (lf 3959775267) (lf 3959775267)) (lf 9445602264933327044768) (lf 68725718605853)) (node (node (lf 954848892909928580) (lf 3227973) (lf 954848892909928580) (lf 954848892909928580)) (lf 132504104607919) (lf 1646665) (lf 57731139018789)) (node (node (lf 12684894365) (lf 14227767303) (lf 12684894365) (lf 12684894365)) (lf 35737953558553) (lf 6376005711) (lf 128108474212521)) (node (node (lf 99517413499043) (lf 126455112319016) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665309) (lf 1761367) (lf 131957436235982))) (node (node (node (lf 1433745) (lf 3162383) (lf 1433745) (lf 1433745)) (lf 7315234853) (lf 46734412128323) (lf 1135028616360984732)) (node (node (lf 118209782210711) (lf 3195219) (lf 118209782210711) (lf 118209782210711)) (lf 3959840803) (lf 114912455614601) (lf 1892455)) (node (node (lf 10805829787) (lf 11274616849) (lf 10805829787) (lf 10805829787)) (lf 106115288719529) (lf 16040714439) (lf 59380205174826)) (node (node (lf 56628540137507) (lf 109963377180726) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244535) (lf 999917878962077846) (lf 132507192107217)))) (node (node (node (node (lf 873787397950718084) (lf 1794235) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 119859653066816) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 5973286937)) (node (node (lf 1812111379) (lf 3277089) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 7822338331541218279556) (lf 122609909481630)) (node (node (lf 10404368998033204142098) (lf 12483338298) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366442524820) (lf 113263389532354) (lf 1908841)) (node (node (lf 88521290514576) (lf 15435874321) (lf 88521290514576) (lf 88521290514576)) (lf 12819325099) (lf 6107603027) (lf 132507057823949))) (node (node (node (lf 9740205143287027277830) (lf 901214) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318121808009) (lf 131955623329876) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389105) (lf 14832853147)) (node (node (lf 29139004497941) (lf 3244337) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622121) (lf 113812943986883) (lf 6913024067)) (node (node (lf 6241361947) (lf 11274616839) (lf 6241361947) (lf 6241361947)) (lf 105015642742935) (lf 13758980293) (lf 7584161833)) (node (node (lf 55528088969251) (lf 15435874328) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311917) (lf 414379549934632980) (lf 62129856897103))) (node (node (node (lf 1417373) (lf 3318163) (lf 1417373) (lf 1417373)) (node (lf 102266259734699) (lf 138554572243056) (lf 102266259734699) (lf 102266259734699)) (lf 5570601027) (lf 8389369933)) (node (node (lf 47830433718291) (lf 3162439) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607913) (lf 44535120453641) (lf 468429893160960036)) (node (node (lf 14832607389) (lf 14630469639) (lf 14832607389) (lf 14832607389)) (lf 35737953542185) (lf 7449731147) (lf 1049465172316979368)) (node (node (lf 125905692598437) (lf 102266661453876) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472885) (lf 52232641372183) (lf 1974385))) (node (node (node (lf 1695879) (lf 3293455) (lf 1695879) (lf 1695879)) (lf 12684992683) (lf 55530505183301) (lf 6376054863)) (node (node (lf 963870386419851398) (lf 3277149) (lf 963870386419851398) (lf 963870386419851398)) (lf 31339638579221) (lf 114912455598217) (lf 61029808365607)) (node (node (lf 10671579287) (lf 12214255633) (lf 10671579287) (lf 10671579287)) (lf 105565532897448) (lf 5436465225) (lf 8389533805)) (node (node (lf 88859811120685952419553286) (lf 125356540198966) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 4362592311) (lf 48934106603593) (lf 132507057856689))))) (node (node (node (node (node (lf 548899) (lf 9445818464107210014896) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 109963645616186) (lf 100617059377319) (lf 100617059377319)) (lf 4228341807) (lf 5973401673)) (node (node (lf 1187857) (lf 3277077) (lf 1187857) (lf 1187857)) (lf 12684992677) (lf 11953940565911115702338) (lf 6376087639)) (node (node (lf 18143619751945) (lf 3252619) (lf 18143619751945) (lf 18143619751945)) (lf 33538661720085) (lf 8560262138234951729288) (lf 495452590436827174)) (node (node (lf 14966841503) (lf 12886089792) (lf 14966841503) (lf 14966841503)) (lf 34638710399003) (lf 7583965261) (lf 7315693613))) (node (node (node (lf 1105927) (lf 8389492796) (lf 1105927) (lf 1105927)) (node (lf 3837174995301750325284) (lf 116561655005256) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1581121) (lf 1794139)) (node (node (lf 5570224147) (lf 3162407) (lf 5570224147) (lf 5570224147)) (lf 11879702695) (lf 1630279) (lf 6241787937)) (node (node (lf 120407060603027) (lf 14630821978) (lf 120407060603027) (lf 120407060603027)) (lf 34638307680295) (lf 5436448843) (lf 62129454243913)) (node (node (lf 6644080675) (lf 16912621692) (lf 6644080675) (lf 6644080675)) (lf 35738222026797) (lf 5839151171) (lf 139104127590573))) (node (node (node (lf 368657) (lf 17249042672) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 131955757547606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 6241869909)) (node (node (lf 10182981046451145187346) (lf 3277117) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62126769446957) (lf 127008023060679) (lf 59930430972003)) (node (node (lf 6241361941) (lf 12214919222) (lf 6241361941) (lf 6241361941)) (lf 104465886920854) (lf 14832738501) (lf 128108608659657)) (node (node (lf 55528894341157) (lf 102265856147496) (lf 55528894341157) (lf 55528894341157)) (lf 95509714830349899919622172) (lf 119311307415701) (lf 7449927727))) (node (node (node (lf 385041) (lf 3227913) (lf 385041) (lf 385041)) (lf 3020251173) (lf 13356277955) (lf 121510733455565)) (node (node (lf 47832447049751) (lf 3162443) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 3837319128084159971336) (lf 128108474179749)) (node (node (lf 6375612447) (lf 15436144742) (lf 6375612447) (lf 6375612447)) (lf 3825639449) (lf 14027448519) (lf 7315677259)) (node (node (lf 8412526040113556504708) (lf 119858847760436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7084401006900703232156) (lf 423386199232135190) (lf 62129856716849)))) (node (node (node (node (lf 1597573) (lf 9445818463007429755056) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 125356808634426) (lf 127005338427555) (lf 127005338427555)) (lf 96111964126363120197550110) (lf 5973385241)) (node (node (lf 663569) (lf 3277079) (lf 663569) (lf 663569)) (lf 1433647) (lf 117111747289283) (lf 6376054863)) (node (node (lf 3246879176145877778440) (lf 1106053) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 270245118056103956) (lf 6107537483) (lf 131407143297191)) (node (node (lf 4362346527) (lf 14228267092) (lf 4362346527) (lf 4362346527)) (lf 34638576115739) (lf 132505178595533) (lf 62129722662989))) (node (node (node (lf 581639) (lf 17249050861) (lf 581639) (lf 581639)) (node (lf 3837174995301750308872) (lf 126457259802696) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666533936) (lf 423388948615282762)) (node (node (lf 10403111059) (lf 3162411) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 56630151028807) (lf 51682952740896)) (node (node (lf 981871590655615122) (lf 16912523388) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913945622) (lf 5436448837) (lf 7584161893)) (node (node (lf 3615787041520735256611) (lf 12482723864) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 33539064504349) (lf 102157552558725185994768402) (lf 1135039063399170220))) (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 131956025983066) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545776) (lf 51133398294605)) (node (node (lf 117110136283283) (lf 3350935) (lf 117110136283283) (lf 117110136283283)) (lf 91882494649641645491191824) (lf 7896134315035445444742) (lf 55531981545509)) (node (node (lf 12684861595) (lf 12886007872) (lf 12684861595) (lf 12684861595)) (lf 31339772813337) (lf 1695823) (lf 128108608430249)) (node (node (lf 10773348927599370633253) (lf 117659019165736) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 106115557187741) (lf 120960776315028) (lf 7449927727))) (node (node (node (lf 647215) (lf 3260685) (lf 647215) (lf 647215)) (lf 4094042157) (lf 1613893) (lf 139103053717661)) (node (node (lf 100615985488019) (lf 3211601) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 4228112407) (lf 16912539772) (lf 4228112407) (lf 4228112407)) (lf 3825541145) (lf 14966972619) (lf 60480388087882)) (node (node (lf 56628003282983) (lf 138550545711156) (lf 56628003282983) (lf 56628003282983)) (lf 9298010295745849426076) (lf 122060287959238) (lf 508967238012370992)))) (node (node (node (node (lf 1335443) (lf 6577340466) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 109964048269376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372719) (lf 729161)) (node (node (lf 1712273) (lf 3277083) (lf 1712273) (lf 1712273)) (lf 7449485359) (lf 125907840344261) (lf 122610177982670)) (node (node (lf 50031738740763) (lf 11275378728) (lf 50031738740763) (lf 50031738740763)) (lf 103915996881045) (lf 120410416455883) (lf 127558852591782)) (node (node (lf 4362346521) (lf 14630920282) (lf 4362346521) (lf 4362346521)) (lf 270248416591036442) (lf 1080978823360118928) (lf 68726792429645))) (node (node (node (lf 1630343) (lf 139104127525053) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 119860995244116) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421881) (lf 423388398255423514)) (node (node (lf 46730922074131) (lf 3326251) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 98530627489893313900199942) (lf 6778806339)) (node (node (lf 2214830107) (lf 1187975) (lf 2214830107) (lf 2214830107)) (lf 105015777091751) (lf 7315497029) (lf 7047258153)) (node (node (lf 93469629776035) (lf 14362001432) (lf 93469629776035) (lf 93469629776035)) (lf 35738221977645) (lf 46734814781461) (lf 925807))) (node (node (node (lf 1679505) (lf 3252619) (lf 1679505) (lf 1679505)) (node (lf 10994520702001000833058) (lf 138553766936676) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602263833815416992) (lf 6241820749)) (node (node (lf 954862087519248516) (lf 3260741) (lf 954862087519248516) (lf 954862087519248516)) (lf 106114751766697) (lf 44535120453701) (lf 59930162274341)) (node (node (lf 14832378013) (lf 14228185172) (lf 14832378013) (lf 14832378013)) (lf 4362543159) (lf 7449747535) (lf 132506789159081)) (node (node (lf 125905692565667) (lf 131952670539816) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021045) (lf 52232641470535) (lf 131957436235950))) (node (node (node (lf 1695889) (lf 3211535) (lf 1695889) (lf 1695889)) (lf 7315365933) (lf 55530505150531) (lf 1826911)) (node (node (lf 819742003734659206) (lf 3277139) (lf 819742003734659206) (lf 819742003734659206)) (lf 3959840787) (lf 119310502125705) (lf 57731273482279)) (node (node (lf 10805829783) (lf 11275477032) (lf 10805829783) (lf 10805829783)) (lf 106115288703145) (lf 16040845519) (lf 60479716802602)) (node (node (lf 56628540203047) (lf 116560447045686) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244511) (lf 122060220711062) (lf 132507192107185)))) (node (node (node (node (lf 1122437) (lf 16913219770) (lf 1122437) (lf 1122437)) (node (lf 22542605918217) (lf 125357211287616) (lf 22542605918217) (lf 22542605918217)) (lf 864796144299327662) (lf 119311441764553)) (node (node (lf 3422724115) (lf 3178789) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 8412634141899923931268) (lf 6376104025)) (node (node (lf 87421711769747) (lf 12885991488) (lf 87421711769747) (lf 87421711769747)) (lf 101167217803412) (lf 119860593524939) (lf 62129454243941)) (node (node (lf 1335331) (lf 15436226662) (lf 1335331) (lf 1335331)) (lf 12819325083) (lf 5704933443) (lf 132507057823917))) (node (node (node (lf 9740205152083120300038) (lf 901182) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 128104984289445) (lf 138552693194836) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389089) (lf 14967070875)) (node (node (lf 46731190542357) (lf 3309873) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688745) (lf 118210990497987) (lf 6913024035)) (node (node (lf 2214830101) (lf 11275395112) (lf 2214830101) (lf 2214830101)) (lf 104465954168998) (lf 15906480331) (lf 62129453998121)) (node (node (lf 55528894275619) (lf 16107044888) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311901) (lf 396363501956268052) (lf 62129856897071))) (node (node (node (lf 1679517) (lf 3326211) (lf 1679517) (lf 1679517)) (lf 102266125508770) (lf 6644342851) (lf 8389369885)) (node (node (lf 30238650343447) (lf 3211591) (lf 30238650343447) (lf 30238650343447)) (lf 7084346957107568115856) (lf 44535120437257) (lf 486444291670442020)) (node (node (lf 8117414157133615939732) (lf 14630838362) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542169) (lf 6375989319) (lf 1080992019110232232)) (node (node (lf 125906229469349) (lf 105565196386356) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472877) (lf 423386749323591750) (lf 62129856946281))) (node (node (node (lf 1433759) (lf 3326223) (lf 1433759) (lf 1433759)) (lf 15906218155) (lf 55531042054213) (lf 778327)) (node (node (lf 18143619768341) (lf 3342685) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834789) (lf 128107668906181) (lf 495453140528414790)) (node (node (lf 12819095707) (lf 12215001142) (lf 12819095707) (lf 12819095707)) (lf 105565532881064) (lf 62127843434569) (lf 7584194637)) (node (node (lf 88859811120685952352403462) (lf 126456051843126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4362592303) (lf 5973401685) (lf 141303419347121))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad404a809108de1b5436b885d134622ac4bf820b0496091c3a7834906ea0dcc4c5898712f62e8423981bf0f72263a5e8c191017a042a5e7c3f3068d1ee64b985f91266021c02989130b12065c3f887e90d621abc16087b90c8a174c05980d3021602640b88a72915711bc4cf88ab17a22f3c4c54851921621425e8c09701221d3c2638504979f1b5436b8bcd8b122f0e3db87e89777065c21a48ab933e06e404a8091115607a4125874f0c4522ae4c986d711562a46071897291b32a4403848ab932617e445588b78cfe1782455c09501262054198833506920d5c1a883f3130e25ec22683a307ba209c4d3485d837202e44cf809501221d34125820b12fe1b5c35a8097012a217445587b3101220bc40648ab8ee21dbc41e883f14fe099c0d1829b10c3095c22d85290d0619ec45b851310c223aa42ec6d70d6a1b1404b8095010e015c02a89a70f622094413865f101214d413987b300a21dc441f8a7f10e2068c14d825710ba22d2429c27304da10d205cc6b51156268c3bd87b50e3e08740dc85f91266025404880870db21c0437f87e90fd607a40d084590a5e135c2a9826d048e02e41a4897b03920dcc44f88a1114a25cc4bf884f10a621745dd884d10ca2364004803f090602dc08640b9843a24cc04a8091010e1c0437f87e90fd607a422c852f09ae154c12383491786214c428886b11a60024028848305da02e42d0830b029216f25e1c2931266021c43b88a91176237c03881f9059612dc1fd80e705ce0cba455c1b90d6a1c845e1897b037e071c3e2821d1266025404880870e021bfc0f4824b0eae262c25584af107a20fc14f817300e221dc43c885310ae214445888e9115600240fc82ed080a205c12b85ad17971ddc3b8852d0a252f263c18a7a97872f0c1bb8373130e25fc5e3c7c516c92f0e35a809501222f0a5e2c0bd06152f0e12381e917831f143804bbf81b217da5dec97b06ee261a5ddc933010e036c06f8a7497730d8417483a506112ede3a78710976b082c1a34bb390d201425d8c09501260d241a8844d082225fa5d7c3a310512eb61d888289757093c105897e97530dbc4bb4ba18e6a2e82538ca7110d52a1e4278a86974f03042de4ba581820c2a5d1c77d10492e8623f86d891cf242447343eb88d214f425143e987d601741f44b9f8746115a5cec3751737082c1274ae987c22ba25ccc5450a821baa5cbc7d3041e1c4a5cac375067d2de62668b789727048c3214b918a8e12725c7c4cb171e1c442fb87d30fa203d40424b8f8036132c38887170fa608525c6c54709452e2e3788928971300e408844f38be213cc2fb4b8782ee060c2294b858ae215944064b8387ba0c725c0c4c50e212dfe16e844e96fb082c1a14b7b95d61c6a5bcc7d10e212dde3d9883c96eb119c2e54b7383d21c6a5b8c1e10dd92dbe0f4832c96db101458b4b6b852e10ca5b4c4a716cf07a438c4b6587fa20fa5b1c4990ba12d860f4834296bf19fc5aec3fd10812d6e164822e96b301c4207887b120a232a5abc68716ab0fe44204a818d761c945404b238aaa2c8a577c37715dd138e2bd84e296a70e8c18d4b5187960c6a5a7c71d0e212d361bb82dd089921fe038886110fd210e42184330fce1aba5a5c3b107252d262c486ae968f119c2684b458f3a018a5a1c7cd10792d063418842967f1de44134b3d89321baa59dc7a1101d2c863d08b2096731eec59bc6b30dfd2cd63598702966710441a04b3184161c4a597c4c70e212cb63e7883e9657082c5734b2985660212593c4a70dfd2c9634186af1647155c41e4b218f46018a383c7c50e0d2c7e177832c912324244484b1d9082158c41f4b1b80e2047443b88939216224a58cc3f3162f19fc4204b1589262c4e28a846c96230fcc4204b0f8f8220f2586c68710812c2e1ee837108a12c2635d8700960f126c0314b05875620a2581c48f0b952c063d3806295ff06cc12d4afd8cee20f257dc67b10812be633b85f095ef0dc41a04af58d2a17da579c5f115e319dc4204aef85ba115a576c2dd049d2bae3d9883e95d30f7c0314ae786e60d0a572c4930b952b8e3cd86ec95c31aec3e286fe95bf1eec41f4add86ee2b6e1e58ad983be0c6a56bc1df09321bc256ac64b10512b4e25786fe95a30a7c41f4acf920e22aa566c5df0ac220f2565c4c715792b2624c850a958f129c2ef4ac5898e1c5a561c90711c12b0635d8816957f1f1441f4abb86e22aea55ec61f0be52aee1ee845695731d2c38c4ab785d20ec41844ab588fe1b72559c6b30db52ac63c9879500a12abe24d85c706420f6c556c3d900c52aae2ce881695531bc437685490f3e018a553c6f10dda152424e4aa18aea2a82552c6b50ef61dc2551c6b50f061dba550c2b701092a7e35a8776953b1dec36c4a9b83720c2254cc0b306192a5e071832e952b07c41964a93817616f2548c877151f0144546c85310d52a2e3da87009513213c05d8a87909a0022542c00900a22134484886895071cbc36d4a8189621bfa53fc405107d29f63c68a7b8776209a53cc5730bda1a7253bc4c70bdd29d60fa81f714e700240388851121621da538c85314df21dc0384a6d84161c5a535c1df0de129a64f5872513d9299e51d87251479299630186171451298e5318a530e4a2952531c7210e5e2962530c60d0c0628d252fc021015a0534096807300c5) (q (ReplayFast.packedGroup 6 0x267a63fc81d130531d61738351065d313e06085c091c307a45ca4879906e269c3228ba2906f206441ac645186e265c6278835134619ec41b8c21133d20de33d8c3113161bd453b89930c06169433d8c311266021c41e87c30f821aac420816500e221e448388e10bbe18bc23084b8906b31d46278997186e31fc41a867b132617bc263898b0c2e20da641c1c5061920d663a8c7f132e19e430188350e96262c41bc83712e520d663a89970cf22ddc41a4c81812e024449b80770a12142c24584d2964f2c9c2f74c7f933e265c63ec67b1895305e3008c1698f708143894c799336269c3228c778f06209263ac05300ae19ca639c039045531c601c84e498df0eec4144c6d8b4a19e430185de9593025c0488ac898d712c42c484e098d31d4459e4c678cf620f2632c1df18c71d243784c618fb61d144074c5f87f220fa62ec0b918b71ad436d4c5986561c1262bc87900e131561c7876b102d314e3a286ea98a31b0c40b4c4f932e014c02b86710ce625cc2fc86450cf6313c30f898b106f025c04a80930c8a30c4355883d1082268c0cb87b307e6261c4228836989f25cc2fc89930c46135458b867b107a0a8c2d28933010e1aac354818d164601c443a890911da18bc2938be90b1531362d285e0906f20dc4054c4b8f8a20f2624c40510812eae1b78bab12ed311e2d286790bc13116281898a98870c7419081df06f931060dc86da987f25dc5ce899e987b0e8c2264c3b8ef2209261bc07700e630da61cc78d104930de31c869a986b10444c14c338d761bfa618c5890c2e1aa2617c2e7061130a60598c28985b033c190442988521aaa615c61b181930a623785d0984f07145594c2583be094241ac097012a203441a880898471de436c4c218f7620f260fc60f18193076060830c983707c43804c198c16305e2c486a8982b07141844ba78c2a2e9a609c36712e5304640d898295770254049807500e62aec2128452957702540498aba981f0db44b94837906e114a606c1970d55302e164822c981317fc603c59b0bc1301607185e098070b243f54c0188fe16ea5ffc7b310112ff62cd85ba97f71ad43bd86da97f31cd455a4bf78b3616f25fac18d0d5d2eae04a809106920d6c5d54bf38b36205a5f8c2110e352fbe108871697db191c2de4beb93462fa63db883c97cf206c40c8983132e2f7e1fc8afa97b70254048871d0e6e09444bb4b538cfe20f2460c5890fd120ae2c487f087ef0254048820b048d02e635a80b912ee07144bd873717b62d4c1fb83a3062623044c383dd134e1e0c36c8be1105523f632285d2918302e44bb8b5307ee25cc0e2897b07460d245ee89a707ae260c45bc1970b470fe421843f792e602e44bb81c512f606e419085f907ee02e44bb8b53069207144bd80b3116e038c4bf8371130e168c42ec1970221216e3c2884f88fa1b622d1c0b912ee07144bd8b5307ee2f6c2fc8737069202cc45b80e312fe0dc44c380dd037a070c35a8933010e088c082885d086623042d189a717be205c434884d8b4e2a1a2d1c5b11266021c410867f0d561abc0a4853100a221a4437884f10b6213446388fd00120f2433285a3070e2f9628886369183021c1c1898305f22304427886917be2f8e40d89a697bf1ad43c183bf0db2209429a8050916f0d242fc810d0216087c0cb898706e225fc1988815116d2f6e1fb85d50c41215e17b881687ef2d4c05c8977037a070c0e281b910ae263c1fb8bd7934e2f563c186d58cb220921fbc1b9017225dc0e281c3037a2d4c42b898f12e61cdc2fc805312260fdc05980d501322f4c49980870daa11e4004884d109e21a4028865b0b7a16745ea46d58daa191c5eac819132d0fde05c89770e6e06e40e281c3037a2d4c42b898f17a625cc1a4897b0bf224cc043832107460f745eb83d7130e0df405b80bf1306065c1928051086210d443483f70446213c087888901d9215e4b9899312ee25ec2fc85b10c3e262c42b837d0bf21cdc30f898b00721ad45ef83210b8e17145ea89a717b622ac36c89a30ef2211441c4bdb88fa11cc5ed4bd58d6a1e0c41286d90a6a11cc5ea4be18c8a11bc2e94bdf87460f744d38bdd8f06209a42bc039069225ec4998087064a0dc44c381970222043c059809b06420e8c218843502de0af40768889111a213c42b888110f2032403881470afa1ac25edc3491266021c2e980b302222f6c0c98a8497b70d24088810d032e036c4c3837112fd2f561a48933010e2094322865f0ba601440598869022204344278197109a261c004837101b625fa5a9c0b912ee07144bd81b917aa269c3c18b53104d2f565ea897297b3167c2d08a8497ab02e45ea897697af0e8c1ee885d130d2f560e2897b037217e418d83a307ba261c3d8885c97a71ad43c284810db121761b78197086a088c08846d58d6a1b642e085bb0f0a167c36a47b181660c7a36ac933010e02dc05f8a84817302e44cf81b9012a024436a885d049607a410582510d8a217445589a3069225fc04b809500ae01545de8bd3130e0ff4196883f05de1ecc4c1880910361ec25e9c0d91156268c42e86b512e6038c4c98bd30db21cd44c584c70bee19dc41e87b30e212f4e04b80950ef21e0c4078845134d2ef61a4833306620ff41738bbc91571ad43bd872f0db1217635a871d0e9a1b643dcc77b13451b5605c899f0372) (ReplayFast.packedGroup 6 0x26344aa837713c6349c038887710ea242c484886b120634ac3c1874299d7123423643d187460f444138a3e9563125c37748d38b4a28d2434cceb156228f416e8d07144e234c4da837713c62e144fb834910d1343e05a810a90d321a451e4ab19a0e289c46989b506ee278c5c289f70692109c10e898d12aa1edc67582e71a1d29c60a3882891a72ac45c289f71a0e289c4c68955131e248c30b8a71147a0b74227845507460f2c1e883cf079a062c4f18a3f00c60b9c1a888d30612209c29282751a4e34bc41f8b251a45326664c807094e32e144fb8d07144e185c558898d12aa162469b89e305ce0d443db87e90fde0aec680844f08aa0f440c58a3f0d5e1a0c6938d2f14e134de55883cb089e0aec3db87ee9a6309fc12d4cdf8962337a676c4dd0bc930ce2588c3295632e144fb8d07144e33b451e82dd108a28fc558834906ee26d44f1886990d2185c69782e71a4e08744c689551a7220fc41e840b0d0601c443b890b10d622846988d3710520f0402885330a6e1ac42748d3b820a041c198830d0342072a69cc2e70c2e349c51e88d31a721a0c2ab85610d52139c4118107061534e61738d291a5e26344aa807110ee242c4358d3710520f04679c78900a121a6693898d12aa34ac434890910ea33cc41f883d08161a0c0384cf3931a185c6958869121221d441282e71a4e25543d988d31a521a9c03887cd0ac228ec273874d020a33cc3894ab19562340a69bc65d1046014469ac27506112ac65c289f719da28f44228a3f1a0e289c30b8d2705ba109c4c689551562278c17383511a5234bc469818b089a0e8c413882906160c2432e86a704ea0144434886f1212241443a889d00e206642b0810709cd234e30b8d2f05ce0d4469487b31a4e08744c68955164a01c443b88751216242443588d310c634ac3bc8d3114721d4c404857b0d5e1ac441d865d104634cc197830b020200ea699c4e709d211642434d318f2e1e640284d2f8cbe34b61e188289a57209c41283c3078219740284d2985460a841964d27881a3356342884095632b6c51c8783104a192c66a4a7194e22ac2687c83f0816103468787951a4a2ac4434886b1212242c43a88bb00e20b2c2bf87ee9a4b02f41e1830a9a47102c46c4d218786347c4144a9b95361bba68fc1470615347640a83309a1f209c3f48d0f07860f042c28a8c90e3014448088709a371a1c2d285de9a33204436c4d178ef21bca68ac77d104d344e3258a369a23201c2a2880c9a1f1fac41383c10595343617380e3069e0cc2685c67b17d1341e5c289f7136a341c304867f180a169466a4d07946a341c6814d09977e0cc2683c7b30f8a28ec2638bb690a321440044d0585962a360288a8d1175340e6338cd491ab241c46a4d01852a0a4c1964cff9216234a67ec7b310761794253871499f719fc5a985e519f31ecc67bc4a70e2133d63dd8b5299e707a41984cf183ea1afc3804cef903a31f451b4ced8fba206c51f8821108d33ae40d8a3e99d3192c61c4ce782ea052c0ce4cdf99be1bfa672c3a3104d337611c845499af13242f74b8586ea0cfc1058a3b170a289c3948cdc970b335c51a8957131e0dd419f8207166603d40428923040603cc00e84c9041628ec66e871d14ce1c8416e8591147212342368571170a146c4048845146e1de451f8ce38c96209266ec375067e082c51d86bb03d21c041ba8cdd067d33862d28a3699bf20442f14cd786ea0cfc66b8cdd8416336e3e28a3a99b3263c4918455089a21141d183cf079a28fc41380630ef2164c4044cd7907a1a1c66ac81d146d334e24b86ea968b0d241a889e3079611323d5c79f16891ea63d480610f5533461658071193222e246ec90911b9333e36d86e10d6e120a666c6b31515332e105833e99931ccc6014cc785de10141c94cc594fe20fc661c3f913e5330610883468f5b017c02e87ac8843131438b441f884201fc20f4cbf8962179265ec0e30bc932ee32f882902821aaa65cc40d196f1a444204cb58aea2022659c41d154132c6337866d00c532be3238cad8cf630aa655c5890f6a1c9c3be87e899531c843814ca7863e0c6c0ac80d4954f2a9c652c0250de1328e2a285949943074c3764b29806a2ca264fc021004a1742600c60b0b3a300264ec2e905ce27c264dc1830bed32664848874992f11a428e4c95804200942e94c79906e31e2642c4a71909324e03880e910f624144474c8f85d20c22642c0d90bc5311616487f09753025c04884a70962311253bc71f0db1014e4c9883700a521e630f8a7680a7014c64289a710f2268c3228829074620943bc8349012e02540498c0f130e11341f98411107e260c3d98bad101225ec649899f0e9a2ea44b9405380a6323630d897280a7269c322882907463234642883500a6015c33a8849191e267c649897b175a31fa649c09501260dc42268c9187e62afa647c64510520e8c412877910f2268c61b8097012a024c6478983175a25ec1b8844d063a0fcc05985c5107e17c453b89730f6603644c5810d101200e43a68976991f207441a4c8d934e21e44d18097012a01d403b8645104a1de4644cc890fb6202a644c097012a1de4644880e990b25fc4d38c8510f220d4322882518fe1de44d18097012a29fc3d98c8b901232263a28783133532164bf8835190a101463f4c878d761f1460d4c85957e))) (q (ReplayFast.packedGroup 6 0x191c40b876b0c5d35b61748841080e102439b81c506120e8c1d783ad08a2113c0c582bb044e08bc0f4802d01120d1406c8d6b146e313451a4d6b8d562c9432b88d89ac7358c6b4cd6906d60d844e14d6993920d944ef4d6390820fe450c89c913be287c50d8a1d0b36358a6b3cd6706b20d944ed4d6793860d444e24d65989221044fb89f9138a276c4fe89fb0b360d946b1c2e9038a191c18483870c610d761d2835c9ac319ec33f8a409abf161c2c088d89abb13e427f88089ab703441ed831c9ab335644e2836f135935661ad83591351355e3c189fc9aab0dbc01c822e9aa705ec0ce4d518f56018c24d86f29a9f0ac415a81b69a9b083c38d4c378926003c6a685d1186e19ac31187ab0ea21baa6a6c5cf0ba6122c3114d4b8e961c426a4c037006617ca69fc1970d592f0635d8bc09987330c69f4d4787f210144f94cc3908231246614d4598922fa45004d438f6a1dba6a0c6b50f061b6269fca0516ba27c269ec8f91a731ad436c4d378efa1e0c52a4ca580463292695c5890072139a691c07f0d391a660118021063d1a5e34c80810d2d341e03e80790d39340e0c280f899e7185c30d89b299b3122c2814c158c3626ea59cc9b901c627ea4b7c96b0ce6172a4b5c5d102b6172a4b3c0f30681258e301861b136d252e00b894a92bf180c4f2495b80be04b24abc037006a1c6a4a9c5db0661253e0e28ab69297033c4a3c31f063a0a1c0f2435d85d20d7460a4943832e0da421a493f83862aca49dc2e719b124de38f8b38803b24b400e4935924a24fa493c9231275244e48f8936921f246c49a490b925e242a484c9211211241e48c8906920b245448249019256240247cc92911f123de48b88f691eb247447a48f3924e23ca042c913010923a648988e8919f24444674031803e00c2013c90d004d010600f80408087007c021403d811200f201dc089007500fe044803e807b00a401e403b805200ea01fc029007d02164878084802b0054042401380260212008c011010900764b5801c927f256c00e493b92ae007249bc94f003924d64a3801c921725bc00e490992a60072483c9430039241649d801c9203259c00e48f992c6007247bc93f003923d64a5801c91e7257c00e48e9926e0072467c935003901ee03d801c80f301e400e4037806e007201ac035003900c6018801c804f009c00e407d80fa0072019c0330039014646780508013233c0044071920201c2437c90510dd217e482885e90b3241442c48e3920a238a46bc90511ad215648388549147241c451488d920e2232442c9071109219e483886690fb242c43e42f992160be2464c90b11d122c648588b09143242c45048839216220a43dc90910f5230e48488c8915f242445748a79212229a444c909111116be47b85ae90fb23d42d7487b91e616ba439c8f90b5d0be646182f880e321f4038486f90f601c2028c87300a121b6436805090bf21bc028400990be002242cc8590011215642a8008955f00945574cbf8c0e32fa5c7c015171d29d60168a7499531acc6544abb87ba2aea5e8c35f17a12a063da8a808e0f1aec3834ccd8e3e3332659c037196510863a38420984f1c8c61340eb805603aa167c08d059d0b3604682cc85a30234168419981160662165c08d059503b601580ec81d300ac07441fb805a07ea0fcc02d03f107f601681fc83ff00b40ff44b7805e12da25dc02f097512e601784b88b17023c2c54ca3812e328a5a3c037168d2e460128b90971b00945c644d3806e134a267c037099d134601b84d0894300942504599812e16622cac0970b29165e04b859681a7008406940d580420352170c09505c10b7e04a82de85cb0254172404180620102021c03100850676049819c954300dc5504a79830a29e207bc03301ed03e601980f881fb00cc07e40fb806603ea10cc0350431085601a8214893b009424e40d78042035a171c09505c5086e01a821a842f00d410b44a3804a128a24fc025093d129601284a483cf008c0f341e5804607920f1c02303c5339e0498ce6992f14f464b43eb804a0faa677c6091809336640982f103921b6a5c2c19706be10c22b5ccdb107d1126403856b101d0f461e88b8508921d344c78957082a104c04283f316f22c5c51a4b6f8f662dbc3894b85947a0f445a2c3f315b71edc41f4a9b87e620fa481c6250be121de2ba87d890eb08d42824869881620fa3efc68710791d0e68a8a3c87a30f44681444999de28ea1e8c3d105ba11163db8a3c87a321a422287b30e3a11241e7898f12460f340318d11147a1f7c1e84449888a1ecc434871d131e112451387290e7628ec51e8d11101a16542b3871088931114227837713c626d43d988690e3a2e144fb8cdb0e261c440f484c71a1a28d2222c7b310d21c745c289f7131e248c3db8a3d05ba1d0c1d183cb079e111422483cd13c62d1403182e710ea289c39a8a390f5620242a08a9a90eb1ecc66c47438f6e28f44228a3f170a27dc4c689550e860d241bb89e305ce349c694886b9a5e1f24435474390d21edc51e87430e6a28e430b8845147e2e144fb82dd131a25542268adb0316278c17383511a5e349c5928d2910d701c443b890b10d634ac3c58cf28e872e144fb87b7147a211451f82dd0f6621a438e8a27103a28dc33d864b0f8a1f2c3e48a3b0e861c4422684c7031629843554743843a) (q (ReplayFast.packedGroup 6 0x1c443898a33094e13340f486170e8237044e0803909ce08b42c482bb101a29726ccc9a512da1b1438e87450e8e29745198c310b12185c32686af18ce21043e187c108120fe464c889911a2066401c8dac9b1b36344f38d991b6d37365d98dbb8c9236d26c6cc4b1b1936d62c186a89b1b2d546da8d8d1b7620f43d98617165e262c50b8dc917d228c26e5c87915962cbc2bb81850d353726652879b16f21bac6e0849b101e2ba416d8cb1107136366da883d0f6636ec5978711099a37046e18d8c9b8f1bc43758dc58512078a6c6c83d0f6e293c4eb8a310e8236326e1c79b100937065cc85949b7720f43d9892b133e28846c8879b100a201c16d8cb1173236ea6dacdb517d2185c6e087450e8e28c26e0cd910ea228ba6ddcae9107136d66da871d1b761d143a38dc09b7716c463387b714b21d446dd4dc19b1a342c4eb4d8d85d21b142d88841107a2fa420484070f920d944d08969146226fc5378c99007233fc6d685831b1a1aac0c98a8f1b7f0eb46dec1c106113636441864d0d4e2a3c08781c11b1936ee38e86c5149a27544ce8965137a1d7c517836518ce00e43cd87b30f961f244208c49081229bc0388cff115a36b42bd880b057636be117822d034207fa6d6c6a90c9234ca4a1c2c91285045e2d685ab022e29ca6c8c83d17d235f63e28a588aa335842a88d911b5a28fc52889ef12da2694524859b0c8e17ec6be4dad94c235846d68a351322256452089e50b3a191c6bec5bd0c62210406081171af936b65308d611b5e36b46dbc841189220f45f483f913b61ecc3e289ed13be36dc4f54dad9ac229846d78dad05d228dc2cd8ac11b76293267cccf9107936b617485a515821694174883d0f662fa46d68dbb907a1ecc5634db993ee286451e8db78f36201c38986ed05b608440f14dad9b5a2964323879b100a15ec3544ac7958e1c426d7cdaf1b32279a6d7c2e91b5e28dc2cd88170bbe20f437d8db5949a1d146d9cbe9149d36be17485a5158216941748841107a102420383f91b5e1d146d887b70c8e26844b48d789b632fa451e4daf8b4a36b44ce89650c8e35e65d38d789b5b28dc51d85a5158136ae15e88d89b53101454a4da7880a0cba6d1c575099d365e6028a009b2316c42a88d611b2229444f78a4913b21dae2d282e90ed6205a6c8cd9713ce27946c88da31a1627b26d1c91912f636643cd86ed0dd6126c574883918ce32c43d98281100d366663387b70f8a27b43a289ea9b2f35846cb883d0f662fa43e28a471b3229126cbcd611b2e368c41e87b30d762fa44ea8d9913ad368e6b08da31b2d3696249846c9b47204441e87b31b46180c35d8be9149a293c2ef874519ed368e2d8876b90820fe42038409107a204430185df0bc2360401784650ac21daa6cbc2e91b46365c4e84da385d2205c2d285a70b5225744ca8841107a102420387b317d21f143e48a4f149a315c3a288550e2606ec12a81e9035d36663cd87450dd620143888499093636162b385948aa335841c085511b3227a46c28a4a9b0f0afc3f74d8594861694174899912c2274c2d88603102e177c2f08841107a1584232816f080e0fe43b5cc571b0e06ec42a876b1b0936666b08d99139e26444ac89e51b430d9439b81c505d20c24420883d075e0eb420484070d6a1f246cfc6db14de1e145474d999ac236644a0897913ce257c2d286b518ce205c17a82f70bbe1784420856102de101c1c78c570c6e118442a4d999ac20ba435a8d9912ba26544e881c506ca1cdc36d83091b3b210441e87c90f0a1e1c1d78d9b8812101c46c4d9985d2365e2d288169b2b16946c9c6b5102d2a3654682ce9b23277c6c7c3f9162d046608c8a849b0f05bc6c0802f080e20f42b0886f1932221c44e8d8d0c621aac08a8d869b1b0ba4326864917660eb41878c8f01360d8c0634d8b8a722eca6c4c58909cd361e1c3819906c6323a6c2c0a30c6d3606047808b0d5d15462a883f31b01360e4cb80150022004c4794d6d92ba26544e881c506ca35b26c0cd61108135fe17488169aeb35d408d4d7d880e0fe46bc4d73911a315a6b8c19910be22726b6c2e9102e0c3464786b70d72030c05d83ad150e2ecc6b2c6571ac712042dd45519ac229846b18a09129226044ee8a0d1416191c2ce8c6717ee18c431785e110821aa406180bb0aa1358e6b08a611ac635942138d6d0692210441e8409080e35c41748d7313a627344ba893d139e27442d28d769ae720f46be8a39131a255451b8a35136a07142d285df061a205c2b080b50d6e35ca6becd7d01820c340e28a431496191c5fb4d7d927225c46bc89b89adb29846b64d7b913206626bcc59d0c8e1aa43558b2310de22740cc81370c6135b66b68a09129226045068a0b0c8e167463385bd0c6218bc2f088410d521aac09f809d0aa305a408d8551054635d64498a6e9adb35b46ba89d3139a270c4e789d105d2169449e8975108210242038d778c8e205c2de86310c5e1adc35c86a9013a15445394d7586ca278c4f386470b3a319c3188841022e101c6b84d6d9ac6210441e8409080e35c41748d6d13a627344ba893d139e27442d285df0c8e18bc2f088170ac216ec2de845b013635ce35c8a729ae3278c4a0897913ce2794323859d0bbe16f435586310bc2158409f809d01fe29bc44180c49adb20f41748d6d1472290c52585a51adf) (ReplayFast.packedGroup 6 0xebc6f8c0c3061521f60fe881910f937be0bd84529b3b0054008803490fb276451f8d9d0cee19fc52480a99bde27646f8867f0d061a1433b83651b7e0ba4054883b10fa0ebc1858139072521f63d98a4913b20d944d2896d147e37ec186850d14060cbc1968d29013607a40f88a6f14b6220c54788790e36031c51984a70c3604046fb450d861a189c4e080b5149226944b68a3f0f96143453780070d8621f440b4dfb8f6627641b289a512da06ec5f28a03065e0cb469480d903d207c410f8a6f14b62a3c43c871b0be228cc25385f91bef160c2734be593b214364e08325134a25b43e287b70f96296c64c807110f222e44568a33059e07fc083c039045902a64ec83651b7e37c44d2896d05d220fc53f840714de326403888b9115a270430d80a906120c2c0dd80b5017a2144547850d0d82205c3b784630a721dfc29986ff059e1ac40ff8107045902a652489c1134a25b441f840714de0fcc4ec8dbf06ca0ba41d78387070a2a3c054830d016a37143608be481530ba41838a7f140624bc4d2896d1b8a204436086bb17ca296c04c80a901b217dc66084cb006d37163b8852d0eed367651f89d9107a1ecc6ce8a571bee1c74395874114b628cc24c87130de21bac0d88dc49bef27641b28841080e102441e8dbf1be20ba46ff8df7061602cc7008df5947e26944b686270f9237d45378c990cd62a3c44c8dfa9c0320f409a8df49bef31245018841080e10241d78df69bff27640dc87b3134a25b45f487c50f92297452d8c990e8a22e438982cf03d2089a6fbc83d0f9228fc4d2896d14de326454788991bee37f63d9892f17d21f146fa8a5d14b603343a287130de2084424980349bef28fc3138df71bf7173c2e985f908de126447f8a330332160c6fcc03909d137de3358df5934e24bc5f487c514ba296c3d58df38e8a1bb26f8c365134a25b41fc883f1082158c34281369bdf1cac3a08a5b10f228ca6f6c78f0b0e1fa26f4c6b50f0a1dc26cfc6b50f96367a09bc2e907f20e9409b4c55838a323a58dc1c50dc123fe4d286ab0d5e14c402888ff0cc9154614e8b1a826f0c2c1c9842f170a10c404e8137057a031c4428c5683fb07f42a889e313ce191c2ce867b0c6218bc4208c55107935be3d98afc9adb1af435f8a7297cb1b0c4288de914dd265e3db8a7e8aa30ba40fe8551132e2f9433d86850d0628dc4ae899514a235b43068a4b1bd229bc62b8c99113222e46b788171b7e370c5d385bb0b7a117c06180bb151e215429781a70d622ee40cc4dc38cb6195c5474dbf86ca36861748dbe9adf219c51b860d132a25741b282e91022167c2d0885503762ee41868c8f018603042da83ad03322a3c358857b0b06149c2c38a2b007a293c1678751044a370c0d487b30eed2f964cb8da1107a35bc6b68a4b14a21ecc5f487c5149e2f945264d6d86ca183417481c50e6e35b46dcc30d0b6f20442db86dc9adf20f4174859d1add36864cb8a3f1082312441e83f91b72368451c4db98f6636c45f487c514761d146dc4da192aa26346d04deb8f7629fa6f4c4071bcf1f2c41f4bd9837607045ec4de58c8e16745d34de38b3e16845434d778b121864354499785d227644e689d10b3a19ec41e87b3132e274c5608be913aa275c5f2c745165e2de46e08dc2932f19ec4208407081218342ce893d12ea35da0fec99703fa27a45f289e69bc32d544ef4be58cf6270c39b8b550d6a25e44a085b117d2210441e8409080e1f2462b807111aa22fc5f28007037a1b6c36e87850f0e120c1678d5513552f966ef881505ee0e3c5f288549bbf375440b8ddd8b5a21526edc1c50d66309c5a186dd14de14dc5474dd998ae2234076448788b212ea0fec997090e274c4e8867b127a25d463e8ddb064a319c6ec87cb159e07f435a82e9102e37542d68855037e09540d74ddb989227126ecc67b18ce1f2c3e48c571baf10244204487932e15442438a5114ae19ec6cec737134a25b40e286b506ca1b6c6ce8c8e9ba326744b288d8890f0ba42d885d506ca121c33d8a4b132a1ad40e28737102e1b6c36e8309061a02843c2878708ba0ebc43d8bb2890f121c6e8871d0e6e1cac6e58a529ba3187c1b282e9107a2fa43e28dd10d6a07146144dd194aa294c3a58dca890f121c39b8dad8e8228b2243c36505d216c42ea8841107a102420387c50f92121c525895d132a28ac35a81c510de205c36e830d014211cc2d7448785d237546d68a2d0c2e121a6d6c36505d21ad40e286db06121de43b183a3070e20e43228632890f36042d885d512c221fc46d88e5097626ec6c080391b5a13942c184869b9300e46c6c197021d30a636e8c290619265e6c686770aa219ec342868313a2279c528899710f2187c526872b1b331f14593c6bb164d265e4cb8365132a257436285b11456185c3a08dd7149a3744527879b0e8a37243768d991439374630b85890f6e37426ebc2e9132a25743e286bb17821bfc40b81ef03da12ac62b8855014e0284186821f021a26e26eac6c10b56205a6e9c1990d6137463a082e906ca1fbc3f482c5057e1dfc64c88d1176634cc1d7822306111f1e17486bb102e16b42d58dcf0e021f1c62b885504aa06ec0d74dcf83de07b45394dad8d5e36b40c68c9911a136660dc8bb89b1b15446c689ef13b20d946cc8db79896296a6ccca510b62366441e87b3165e)))) (q (q (ReplayFast.packedGroup 6 0x3a9e3078e2b1c1636c2752c2e91d4a27644ba893d139a0d9c30680c10b8237dc18583a5075a272442289d715b61a0c342840710763a8464c8d5f151e22e429b82cb0fd93a967528e0e978b0ba41d78bc49d4b189c3078e2b08bf3a9406083630d061a141748db100d6117c1864ea5880e1a0c3428db18182183c1b182e91b7e0c340dd8e35005600a40864899935207f444c884107f2226c51f8a19108a36c244dc60d1b0221041fc8407081236fc7448d6b0d561aa44b6894d0332211444d89690b0e2a3a44cc8991c1f206451f489983fa183444c883f1c56383a44cc60d113238ae047808b0d61383e74486830d0a189c1748939152638741d28e0e9c3b0d947158e1c91332264744c3651bed22666df860d12720fe420386830d0a326444c81990d62357c727c9c1136221144df41fd83fa393c74489e70cf6192c4bc894110520ed44d5861b1d353a8e1d9882704d60e426c3c7c31b0d3a86204840714dd3a4e2be84ad09cd3a36591856109cd24fe3cc893e9b4f0bbc6d34e8b87f23a4a744ce4f03fa3a344f18979128226ac30d8e89108232ec20484071d3619747458e9f8f9220f274dc841080e102441488250d52382c1d9853311b13a264e1862712f2250433b86850d0619fc4f28e890cba197c74b883f1d3629bc4498a8f0766209c1358e9d87220e5417b811c9d370dbc3e78e9d13d61d0443c89e09d2f25e44a084071d173a6c5374e898cfe279434186850cee270c1b78979128220a441283b3076a1de474b8e8b107e3a2474ec2970f9e0a844f5822d10f200e44f04e8b8d061a144bc89411d153a6e5478e9987661e2c4134e978e3a1cdc3a089e9167a278274ac3b310513a4e1d58e91832e10c2747c97b0022005400989069d1b19644bc89410c1a20a44128e0b07660ed4746883f10821a143e58e889ba7382c64c8e2f113214cc6e94e8d92f225042048e8b880e3a265378789151d393e72781fd1d0e0d947424d138cb2344a742ce4f03fa3a14743ce7b13a13a1672781fd1d0639ec72fc9951cbd35ee6c08e0b0d56326409f8d7a9d0739ec6d04e818bf226ec2e8849919e536864ca895d1b4139fe7148a371cf7192c5d6416982d2028c08e4e7982de05940874e6f8d661c8c36e4e4f9c9e07f47378e791ce639ea73ec01311ed39ee42086830d0a34bc49e89751c2f0ec45d688270cba0ba46478391107e09d470b4e7986ca39a273bc09d018d39a63138bad0c8a39a472f4e75931a189c1b28e5f85d20ec45d68d2f0726210432e86851cbd39be0fe8e6f1ce936d632e8db49ceb189c6878e7386ce26a2733c5e50bbe029c0744d0f927a25d42038409076226a430d8bad1a5e209c32e8d0f1ccd39c604d85a90bc138be5478e2f14dd39be0fe8e4f06ca3992736c57d0d5d38be3418e0b164619746b886ae9a1f101c202840905d21a0c33f86a310de29bc44b888f151e09ac1cb811d1c5e343a735c4990ddd39965d686451cca39a617483b1131a31544cc8e690bf2185c73189889cd30224047830b0166174c237849913121d042744e659cca2eb432e83b1104e34bc204862705d2368401580290c36397c08783970d461d9441e4da1975a19746978407081236845478a6f0d06399e435883c9ccb2eb432e86451a5e0ec44da893918aa26ec72d85f91cc633ca72dc3f9080e102472d4e638932172a730c1bb1509396e6d08a8f14de1a0c72d4e5f85d23684185885f013a225c08e4e5d8006001c2d74e5b913629bc59181990d5d39660b286aa9caf0ba41d88e55904e0e44729c765107d39461748df7061602ec08e4e4f9c5207f2566c68f159939362b085de9c971a3c5a14e378d82205a714c6591759382e3418e0a90fb32647148a6e83fb07f443e8e369c93357c3544e4793da1eec4f54e458f6e27b2721c0bf022139060cb89aa9c7f129c2704e3d88fe139271dc9e11c731d2c5974e37903227ba71ac60d193229bc6e18e351c6216f271ac0bf016e38a65d9847510a1384e35c86b710a121f60fe887d1c52276470989c09c67370c5d38e318b3e16844284e2f814603b2716cc9914de315c42a8bb31b8611d2709c0c106c626944b682e90c4e37dc6d0830d0376117c7098409080e1f247084af981b22be25dcc45f177138ae6d08df70376117c7098409080e20ec6b54e29903207f2713c0c301762ecc4368a8710ce07b401e822a9c4b0e945c24e238cfe301a710ce1f042217dc3498d9c9c3f08442668d9c9c1b11fc2df4d6b8c1a38340cc8d6a9c3b0ba4306830d018202ec6d08df7107e210434286831c3a384464c8a6f10c6226445c8bb31126370c0cc811d0d620e642c18587035200f416782249c3b0a5c14e82a1044a0e64113811d0e822254433803c9c370224046822e9c3311fc39c85bb10222ad270bc29d11b138463068e1088bf183442086830d0a20fc6fb81bb05d2117c0e08dc310b31f2c537445f952621642cf85bb08be205a42cc85910aa225c62b811d053a0e6270acc9914de2ecc6e184810b81384e3068df7107a20fc3428683080e384664c8c5714de2ecc6e1847510aa2a4e2d08a9288eb167c23a85ba9ae70cbc6948d7301d5383e4b88939072615441c84e0d9132226c64c8dc31c172c8c3544e098f762882703c7b714a938163db8a229c0711fc2e04e0183d22f026fdc7eb0fd20afc6af4df785d2) (q (ReplayFast.packedGroup 6 0x276c4e1872b13d61cdc4f4871d12f22504597871312be084465d8e9b0cb2278c24c8dc69ccb0da40cb84329c2f02a470b89ee9cbf06f471a4e5b8d7e07b43804e5188d214f424f4e17815207f4728884513da385c5f44e518152277c5aa8e17903219ec4f34e0f8e8e2cf26ffc86710d937f60cb80c69beb1aa40b386b09bb716742dd4da189522f926bdc4991a3d35ae05985d29a3f187c2e54d0f852a08b261bc6690b9d305e3c987e897cb169c2ef4ae3811e357a53cc3b1175a34bc413865d0f322eca4b7c59b0bbd24be718881691ff119425c4899831a23623e3c5670b2d1dfe4288ea0815302a43b5c3651ce502a6054876b1d0e24f44ba86271a1e210458e86851a5e385a3b5c0a91c521dac3bf8e7b1cea28da3bfce7f1c5239923b5c0a90ed619ec3bf8da11cbd1dfe2d88e651cd11dae2d888411cca3a0a332c74515c5045e32681168a1b0fe471243638c02162460b81430d5d06ee2c2877f0fd1045e08a86308153045c4e0811713b207f442380a906c616c444c81bb14a21dac4978a48837727641b28bc51b7e3124501884107f2101c20482e911fe29244ec8365107a16c43328a5b0e562d0c28681bb17c919964ec8365134a25b42d88879146619943e3874114ae37fc6fa48ff93b20d9430d8bc50b6236fc31388ff108220f444d8365178a26944b687b308120ba43e487c71d42295c3a28711094e179407f8ea91af5226608b89d901520d8c44c8697125f29441b2861b178a36fc4d2896d1082101c204892f14b61cac5a18ddb1d42295c54785251b7628cc30f849912dd24be1b2861b178a36fc4d2896d107a1ecc42084090f921f1c7508a57151e15446dd8a329133045c4ec8365178a36fc0548c49140607f4423883d1082102444c86950d26226c4d3892f134a25b43d987c714ae1d1438982110426367244cc11713b20d945e28dbf0152312450181fd108e2104204883d06c60ba444c889b8f8a296a44cc365134e24bc4d2896d0f6619943e38a570e8a30dc38987110422084c2b98d0714f236740c080b08f8f1f2444c466581660c340dc81c51bfa295a08bc0a910820fe40fe8117139221145f489d6822f0d8c0548841107a07f41b287c7022e347c3e08dbf103224e43328d6b075e25c41fc840708123a84437889d113626e26b5c36505d2315418580b31d0119966c086649a3f07f41b180a90f8e045c6b5884091f70664437889c870f1abc29886aa822f0d9442083f9080e186c6df8bc51b022fa447d88191a3e383c7508a8f0c921aa4293862f0c660e1c08b81bb191d383e34b883d0a9e2d0c34d81851c9e383c5658a59108a2882727c74100723a32724c2130e35387606c810c9af7037442885a7102e11942ef47c7815221041b181fd10321f1c5f48d6a9137357c54781990c921ab23e3c36510820fe4203883d03fa186c6df8bc51b022fa468f87c71c1e1d0401c8e8d1b76393a3e3cc4910820fe470e861b1b020fcc2d8876b1136187c43c8c9f0bde17c426184bf01ea03cc6a487c7108a261c1bf8013041b083419f47c7908210244b48a590e562d0c3e34d1f943a21145274bb9829a02b4069489b943621145234665907a1f0442083f9080e10245dc886f1a3e227472441378c3e17c2054c67f0cf619dc1b185b1026e276452480a914a104de33d8d7b11360d9c30d8bc50cfe1a0c342867b0cee0d8c2d881fd1b7e199441f88191ac225744ca8137143a2114527873d0f761f0c6af8a4d18ae21e45618a2b1bf700e4243c4e7090e13a247dc969108a2532332cdbf06ce2f1433f86830d0a19ec2d881fd080a0fe441d86651032257450e8ea1108a2a3c527873d0efe37ea332c61b06ce022c02480891c5604440878665016a23ec44480ec9b1300bc0148d8912a1393e54788bb1d420b3c016822c9c3b27cc4228a009c1f285c4228a309b6307c458f4d7b903227426bcca2b10f229326b5c3f91c9d347e1748d1e913719ec4dc8819138122660e287371b3d15463a38b2e88bf0ba41858393072202ec0b6855086c707f444c845f1082102420383f906c625d449e89d1139a1674323860d1af10d8e42083f9080e102441e889b06c636c451f898d12aa28dc50c861b108a36fc51e87c1178a3a845478d5f0c921aa244dc89b13692ee64208407081220f43e0886f113a0fe41748e491af60ebc185489b9082226c323865b0cae25744ca83650c1a396a22fc67b0d0a1a0c4ae899513a2294451b860d08be36fc7448bb9080e0fe4750886f143a370c44e88450332293c6af86b0913307f431388991c3a210441e8409080e0fe46b589d912ea24f44e689c9108a275c3e08a6f1126370c4d48367075a0ba46478e5104ce0e5a6b5cd6b1c1e36c63078841080e102441e8d810f9236c26b5cd6b1369347e1d78d1e9c9306646af86ae9ad7196c42083f9080e10243068dbf1b0224e46b54e1d9c3a20644ec4e1d9c3a39247074ea58a722a3a724c3630d3e1a8c0608e4901120442724c62708bd387670789710d06189c6df8dc31c3a24e45dc4e1d9d4220644b64bb986ca2ee470e489985d207f444c8ea51082102420383f91c9227644ba893d139a27241b3860d018221144eb8df706161aa41d68d5e9c9321041fc840708120d8c7538a3f131a255450c861b1b7e211451e8bc51c913a9e420840708123a9a754c1bb0619) (ReplayFast.packedGroup 6 0x94007800d0016008c00e8c391252345c4124f8f98ee24a461d8f8d804a008c3a986ee9f170a647c4c00f001a002c7c2c81b12153d7601280211eb93cee060861512222e9c2df81490a6a2dfe1e3885f118d24be4228b7e8533246c48e8299125e24526c5c81911e524be007800d0016242c4978f85124d24be005800d001e242c1ad8f7b120e1014177802500461854060832d125e362c494879b1be61bbc48087531e7524be007800d0016241c20280250046007456f892f03fa24ac63189289b170c340f48911121a007c007800d0016008c0d081c7038a245c16e824b0e3a1d5c3a68921120211fc35985bf0b821b646fb8de31b1524be060835b080a0bbc488890d061a312441f8b1d065e0cb40d081711a52036c5378e13125d3e160128021001e00340058c490cf63e127bec661104938a67be892285332474007800d001638a448e891b080a0bbc488890d0042008c18f832106920e8c4148e891d460e446938b1d065a19745d98299193110de18f843706413e1e22d85129f0b3d744794e299c52241a72cc6811cb13e0e07385e09c53003c006800b1c522eb44938f818c8a32527bfc85f118e0f125c5c71d004a008c3978b8a9efb18544824f7b8042008c7bcc3dd06413dde34c89189eeb2b044804cd5881233525a0c7c116813dce2198141085d3dc6297853117f93dbe0a4814517ed3db63f7842b0d613dae3478b0e9ed30ec44134f67840e105c1a24f65838e0edc1844f6394de3d862058d29107d3d7e64a89269ebb19a42e94f5b87fa0cb2365c6cb10493d6658d81c50b7316e418646cb902e1b2c2dd4f57861a1b5c2e04f558b163d4e0c986b09ea320944854f4f803e008c7a44f4d898e24aa7a5c737038a1b6a7a4c2dd04a13d1e3888f458e2e1f4c10a4f438d6e1ae45434f4180b6007c011824d04a20a9c1714f3f8f761faa79ec01d1e3224023e3c5070f8e142a79dc1f111ed3ce6240847915093cde33f8cc29e6b071c62d4f3387460c82798c4b3096a29ca33ec3e307ca018a269c46709a51816302867d19793cbe14c81a904ad3cb60ef86ec9e570b2439e87ee9e531b6c793c81306113c9629484829e470f04790c799104d3c7e35c82eb102d3c66359871f0f763c6437f4f1d805e3c7a78cc7bb107a157c78e802f107e3c640b9871f0d661e34763887f11ca1b642af84590cfe12da78fca8f1e253c763dd871f0d661e343f484d70db13c6e0a4826f151d3c6614f8ccc9e2f205c197832d0d7a036c06f8a749e2b05f407b4f138abe3c460b98a6e9e1f0cbc14f83309e1b169c25485e29e1702d4176830a960f173c2e8815d160d2ab66ad8aac95171aec5454f098dca1b9c2a64f07892a347a782c013002a00ca781c4a9095a1dfa780c68b168531561b28c549dff11bc2e54efd8936314a77dc08f011213a44c44ef98d1620f277bc2cf1b5d3bd60e2873718b53bce3438a429de316743184eef8156034a776c87914913bae30e8df89dd315dc3ed4ee785b6202a772c72f13a5042e060810a9dc7069c0e54ee18182043276fc28305c13b763c687e89db70ec468a4ed98ca619546cd4ed78bfe25ba76ac64517593b4e2778467093d3b467608a6e9d9f0fe456d4ecd8e4a2b82765c029005a2584764c1c504553b1e047808d0fdd3b162038ec38f8620fa580c7a516013b0670988169d7f07145fd4ebd805e00ac2f14ebb9032265275cc86300793ade1178eb584560a4c1674a8995122eca759c819149d3ac65f48eb09ccf181c7334eb196aa288a757cb230abe139a756ca2110f2286a755c2bb08993a9e37f88110bbd3a2e1b48e8a9bf718646fd4e97964e3a245d98e958cba1e4c4124e898cbe3a1e1da88289133162430c8d771b6a1abc32f88989d0732ec6da8bb2964f0ecc546c795104d257e2fd85de83fb385c41080a912f225044e181fd1092211c21387dd12be2c9c33b86850d0619fc4f28a8d13c2185c41f8e8713b6359c177832f163e34a475180d903d629bc64c88b91d0617dc25389ab11421d0401c8d5501b613940e6847310a13a1e34186850f8a0c942138979128226ac3a0836f00723a1c14b82a104593a1e64c8c5711722b3c7418dae951b25e44a089c3107e2a344ed8d6705de2c7c6948ea303e207ac4d589eb1c6a21e44f14a8d951a3a063e289ea964f21044afc7dd084e25e44a089c30812101420389db12be19dc341867f10763a8464c8c5713ca228445c8acf1d0226ac1b7861b164e278401c8e831aaa36bc1168e5b1d0e1acc0e683b304ea209a743c0390dfe129c25585f71b9e036417b810d0142205a741c2cf04e20ecc4134b2793863a044bc8941151a27ac72d8b2713c6196474a8e34964f187c5934a8d92f61d2c5464e8192f6270c38e87410e5627844f58a8d898e2e3c5f785f701e6241a4afc4070812109c4bc89411386257c30b8cbb1b6a2a3474c8e2e951b185c65d8db5107a10247278e9692bf270c4f0895f107a2a3473fc36f13552a364f08427151a26aa73ac22d045609b41674a8d92f2250430d8cbb1d36197432c89e3151a1f346cd83b3104e1de43cc8c6913d12a364bc89410c3632ec74d865d0f66101c3ee89eb0e9639fc59285611cea2cbc38989e503d21794082822b04da2a3273fce991b3539d630d87b3164a1584597871313ca07a42f28e69820a08b24afcb77080a))) (q (ReplayFast.packedGroup 6 0x8418c890705c6135c4948fcb1246247c7148299003e166c5b089210e6a2a2448b824d04162404258847496c33f2c491859b05c60a645b084a70bc611d406c892b06820d0c10984c5083a02125b0c5d5004a007c310850688eb135c49482990bc632a41f8c0d916c1016e40d805a8217003c006800b01b2042c482405b8042008c02d8059063e0fc2171c0210046318c714800f001a002c38e84d712523f2c491891f121a0b8c4968ca5122e1d5c3a68921120211fc35986d9156a09d40df8dbd017603040618fa10a6614e423a84e9150e218c01d4fa1922224345478bb310ca2a1c01d8e27895613926dec911121a16fc2e088151bc614e46f88bb2994b1c7426b892912222434007800d0016071454489090e9624046138e6f090211e465282ed05d62a1c42a8dbd06220edc1dc886c9b7b135c494847909020714488890d01823e847138271045d329626b8929038a2444486830d1b7a03047134a8989ae24a40e28911121a11fc55a8e191636204440986b90d6e14e42df8df11b7a2a22171c00f001a002c38e84d712520b8c75f88f685c71f74007800d00160a64652890105c60cfc26b8fd312510b8e007800b001a1f74652890109ae24a402d801f00460b8c1238fd383d23332652c29900b6007c0118ca49fa319643098fcf902a2e9a7e6c40111b13f2e005800f001a1a64482891f032e3f2c4858f5d192a23cc322867b0d553f2e006800b001e241c48f8fc987763f1e26b8bdd12513e8e7ae8bc912153e3632c8bfc9ea319644144e2986920084007800d0016008c482836718c5345e2cd85e2994b082c66582e3048d318e18f8918971705940b3884085c70aa41714b3f8566085a085c19702152b4659f86f289af135c4958023004a1bc43a389210e8a1bcc7d1800d0016003c3bc8bcd003922be0f4834689af00940118d1709ad149e1648f3e89af149c48f800f001a002c26b88f7115e00741648fa31e7d22be293891f001e003400580250042008c37987790f36242c4138a7b07460c8448c4527801e003400584d711ee3e8c56889070f8a396c293892d004a008c37986f10ef21e6c3a8890b12421aec412882707621bfc380876f07820f0c25584af0a5622ba293c4d715a2109c7d1802500461eec0fe8b8b0a4e345c3f44b8b801e003400584d711ee3e8c0128023057e345c3f54ad1853200840118371063d149e14c83251222243441f8b23107a05cc5ac44d78a4e135a419c6451049149e007800b001a00940118c950c8a1bcc3bc88331ea1135e007800b001a318c48085271226377c56889071c5200745c58ca50eaa248c49080250046241406084d69c530a641ba87531e9d135e3dd8d1705320dd400f80231c52091c0f487010fd21c1440884d70b7d38a615d8f3e9bbf003c006800b0bf2327c7144527801a002c0078ad1120e0d842934ad185320084011855986e60c7a293c00f0016003463189010042008c29383a30642241c1dd83b707720e9448586bb15a200745c587b50ab21c02568c79b1f191566007800b001a240435d89110dfe2b446ef8007035606a43b88dc50eee205c3bc8bb30ab23e34473801d0a2618b45f44ddf843a0a641928ddf115207e26efc91111622a3c7978dc48a4f00940118d170a4d22be488890d10da2ecc45788e71e5e1ddc289885505da377a459c1ab03420c22293c00f001600346318901043a0a641928911003e008c7e3801d17161ed435d87e90fd61dbc3b8870105760b0416381a903d207e41238acf0a4e0dcc459886d120a241c5e28f2e98c700940118c629f8f003c006800b1f1a1e6c413890a9f8b1d143784fc385e6168440b4fc1923200840118f329f7b1ac42aa858a9237339419043798042008c1eb832085330de448d829907fa247a1bccfbd06f13efe26885f49f7b0a6448f835712353eee328882886f30de448c8299123e0084007800d0016008c19083a30862065c4824fb98b3a19442de4fb78b121fba6dec3b71b793ed61db83091f6709b42174fb18cf62d727d7c8a303953eb62af86fe9f571964637437986f224527d4c1ad1f4f2b3c0fd4e61877610ba1fdc2e706960fec073832e9c0707047304df1877237c2256c68f095a177a1fac6b710a90de6007800d0016246c17d829906f20b9c48f834b003e008c30d81971c06242c1fa832d086607a415d824711ee088408880c1124e3d7464a88f30c8a32b21fac00b001a003c701890b12360a6448f83f51f4b206c47a4f8f8cf233ba701c91b0532247c1dd83fd1709184e1dd8ba48aff184c701429985320084011857f12320f2c1904f8b8f6e2a9269ec929001e003400587831a7915fe14c891b001e00340058f8b11ee3e3c494881b0afe242a7afc7c9193115fe1a882e712222434012800f001a002c0118f9f1f4a24ac37887470e8a1bcc490801d0ef23e5441288270c8a0f0c2bf87c11a5229bc54786611ebd3e966438fa3804a008c38e86f09f1f003c006800b1f1e3e127d0c8d110c600f406084829f3f1034197817110813e763cb8b1b1f3714d44124f8f9f1e31da7ccc09d02353e3e1a881c505ce0c244118ef49f173e3c3228c951f163e3c14c800f001a002c49186511f2f20744794f9587822a327c9c40d01be0cba7c8c47d0a6213822bfc73b1222243441e883f0fd205cc205857f0b0a23627c7cf8b1f1e) (q (ReplayFast.packedGroup 6 0x2c7e3890a89af1e6411cc3bd104d007e26b8929001e0034005801f038e1c6448f86b50f0e08e4541801c8e33135c494829900b2003c006800b06ea23dc6df88f510363c8c4854239801e003400582390e3102160be80f8803f002c007800d010a007c11cc3a511ea002c006800f1f923e1200fc4d71252002c007800d010a109c17d80590e6600741bf801f115500963438be8803f0a6411c892b0416002c007800d004a249c714801f0046065c5c2843507e60aec1a3824b01b21d3c087892109be3e043584733810a1c6621382fb053208e449580591c52007c011837f04161d3412582bb1775184e3a68b30810b38a4007800d0016016414c891309ae24a41ba88f70e6e07140128911010a0c3405e861310221b6c36e853708ba2a3c43688bb11aa120c01c8d5504560a4c75f82ce8c27205c26b86b512510216007800d0016016414c891309ae24a41ba88f70e6e071440982e90db623d40428f88804b135c49480591c520a64007800d00160304012891306ea23dc39b81c5061a0c44409881505d21b6c2de827710463cea012c0c109ae24a47148ca5084e0bec02c8025043a0dfa085c73918b5009611c892b1c52245c06084d712522444085830d1be206fc012848108fe2a3c432803f10b9009614c820b09ae24a4012801f001e003400580230b7e36f4408859b0db22e8449a871d0e5e2424263824b0a0a24b43fc87188473002c007800d0532016411c8373120e1ccc48f8905193e248c26b89291c5208740608ca502162e941d288f50c263e22085c0c109ae24a448888150b7e120423f84790216218c5d9803f03220442652c3b7038e0c4264fc00b001e003464f88f3120a1ccc48f8f811959327e26b8929001e0034005829900b208e41b989070e663e8c48f4c9581b20d1a648c67f1855318e16181c3044d2d861d28fc0847308e45b04c3d8072389a5b0c91d0e66247c4a7c7c518bd24961df891b8caa20a211cc00b001e00340108023124a08e448c83791236242a492c00b001e00344928239120d2496005800f001a135c49483790f06242a11cc2fb04711cce02c829906e20dd411c43198d1a210211cc4d71252003c006800b0d66241c47b8f4b010a242c40d81fd1239021626b87831251016e07a834680b3135c4948059010a016c007800d00160c6411c87570e9e3cf223acf1900390c66007800d001623dc26b892908ea007439980590f1a021426a8e29122200840118c39104e0e8c0a48319120e3c8c7ce8f4b1636014440986b711b63d642414475801e003400588f70fba016402d84271c520a64007800d001611d447a8411067e07a44a78925120d253e010802307960c62492c4d712521cdc48881c51f3a3c8c697822710e222fc1678297052a20fa23ac05909ae24a4714894f1eed016602d800f001a002c4858f7b00b2206c48e81fd0473135c4948299003e003c006800b004611d202cc05b001a002c0078f7b010a38a414c892500b20fcc208891d03fa1d5c3a7801d15be240202cc059033a003c005800d120a3dec483829906820cfc07c881b123a08e4493861f193d08e617481fd174a08e461e492580b60034005800f1ef6241c14c84190682036407a8925194a388c49146999c7e17ba042c699010a1c7426b89291242248c23f800f001a002c02d8c6312163dec4838d8b0b3a2d842df4c6389ae34f234cc085001e0034005805b05321a644838c63192a0fcc208891d108219ec6484c95801e002c00689050d32248414c805906820cfc07a819d1daa242c7ae8c9511e6191433d881b1aee24744968e17108a337276ac8211d0a0e8c7c088289d0b11442268803108d3296005800d001e311c4798ca5103a23d2631c00f001a002c4928c6301b23a146238f969d0b0034005800f0d32241c48e8ca5801e00340058c47192323cc7ae8c951daa242a631c29916320d0262dc1c51906204c55a408580b6135c4948299003e003c006800b0046021448b8475849a082c7a781e91202333400e40858042008c631892108ea38a426b89290e6a016c0e28ca518b6135c49481c5043a248439a8299001e003400587790f06242c4228c9112563a141a0833f03d2084c11382bb089211540bb80849d0b0bec14c84111d0a2472648c4d712520a647a081e919220cfa7a0c735195213641154ca589ae24a40e28a898d6a1b72486c57b0576202223ac4d712521cd4007800d0016007434c8ebf120d0b8e23986b70db9042e48682ed05d62a1a02dc0210046016c4908a8918c5016e48f800f001a002c171805b003a3d0447b84d7125211d4253810b126e3d3449a4475804a007c282857b1e561ecc3dd87111255042e7e589230b36003c006800b00b6007426b89290532129c49b85e3125603642628341194a042a02dc05b123a247c006800b001e1a6448383a505d23f2c4918e2916c20c2a085c91d123e0034005800f0d32241c1d282e309ae24a4714801f00460fcc62a891704a20aec217405b85c60094010801f001e0034005802300b60c644838475126a2a24484810b194a1644261850482173f2c491891f1c520a640858340994b0a6420e841b01092a26171800f001a002c7e58923123e38a426b89290532007c011873508fe2a2448b824d041624043598ba1156a06fc0e38dbd16c3030448a447580b60034005800f0046) (ReplayFast.packedGroup 6 0x205440881a5133e134c38e899b18f219fc564898b0202263c420883d054605bc03a807300ee25fc0818e8f106a155c3e084e1134611bc3a685cd12ee02cc64148359266021c5378c5710a222340df8e670dba0d9c237800f01661732256c1a5133e266c33f8ac913162ea4420883d05461ecc0b78933010e01d40398077095a177c5378c57094e12a441a897f02061c6c747820b1e3e25dc42a8365038a026c176830c906b24cc215c0e506523b02081c1a5133e134c38e899b0cfe2b244c58ba90202263c42083f301b20d1c1a08af703d2082c1a4898712ee25cc6488039045a02cc2158110820303642cd847f095a16ec2df8c37028e25ec4b9810301c60384080897f09d214c44998087108220f41f982a3068e2bdc53781e90416261c5478c6312ed134e564898b034a267c5d484d30baa01dc41a899b18f21cd433f8ac7131e20f43d9871116ea133a563c933010e166c23f85df0b7616fc25384a9028e39c44b980e3020225fc27485310e2e07a41058977004208aa41acac9034a267c41a867f107a1ecc5638ae50baa01dc2678710958f263c2cd8ac6906b20d44d38ac91316025c04a8645104a1de433f883d0f66202478189a29e9f11bc3754835906a1e6c7a0c9a311d319fc5f44835959206944cf84d300ea01cc03b86eb0dda11bc0dc88e91d1e30dc4c7883501660c341748c10986f166c2df80c112e523a637681b90dd6134c4c580571e5a07644bb874111d212742338973007208ac0f4871691d3124c47480cf106b173c61b883499f71de44044ba99752069467d899e9e07191433f8c30975319fc0d2899f17522fae3a28bea9d4f0dbc01c810c97531c7456481a5133e01d403980770cfe20f42f285e1188e302440885a91b06263c5d489770e9a1edc4d14ba998f219fc4208ba90b95320e1b28c829753262c4cd8933010e11bc36e81bd1e0631fa564c1a51592267c33f874b17d52b260d28ac90cfe266c4cf8933012e025404880870a12142c253846f0bbe179440885a90b4e036441e88410f660fcc151816f12e632f44bf8347041625dc39b86d90dba1de40de880910a2268c3e08a6e959306944cf809701221d1c5648509131e129c2cd867f0bbd134e5d58972834b175404b809109a619fc30181a51d4e262c5d4898f0b36177c25385090ea230844d14ea7896232063e28ea6834b180c4cd81a50c8a20dc7a089a697531bd42ea8c810ea212644d18ba90f763a9a269c6f5012e024403b871d0e52134c4c541a58cfe180c4b9899b1e9e3bfc39086b31266021c03a807300ee1b6436e8275034a360c40c89a716a63c6465d87971c962c5c3e78051151e23c4537816f171632fc2c586ae834b1acc49980870b4a2c346238c67102e177c15180e101ba06947984f4f80ea01cc03b898f0b36177c5d4846f0b76196432389a71e9b20646c14f418cfe24cc0438cbb104a2d4c7258b170f321e5c3e78e5911b132464b985cf0c8a324279ec6dd10260c32269c50909a6142a57fc41106e2017479d814d02a60e8422682a515fe0c6a79dc37106393cce16e88069e231dec3b74953902a254a782cc8713e13b561a18b3f06813b0e0ad8b911d7f006406a4e29863e0c6c0ac8e289d230c6c71fc3d307aa018a719c31f06361bb437881590a9238a614580629c4f19fc41e85df0ac212e2710c2951d85387e41288290f260ed45d94e17856e109404087d89bbf152c0ae80629bbb16ac6ee414b8c8620740ba814b025935d617a8816827b18dc317816b027a35d26dfc8391b7b174c37483209b631d341048712909f1e5c42748c387620f0420788c3176536766da86a90d5615f40a088d89b1725fc0098011002a243a6bbc8791596061407b4d51908a0b744074d49905234f635184309a0f20fc58e8b8b052e29ba66ec7130e221304108803699631b347934b73880a29fc19687b316e524164b98013002a00444824ca785ce0d2c1964c9f948a36c45054c5b89fe2e42617c2c711b12f9622c8be4955b11bc2e980b30222347c26c898a8017002c556467d801619f25c2c00b1e092c060058b00960f002c5834b618016387a590c00b1b392ba60058e209553002c6a8407b801601ea542c00b1a0d01e600580788067002c019407d801601f201ac00b0069255e0058d48806f002c01b492d8016255a495c00b19611eae00587aa9253002c653492380162c82490c00b15d1247e0058aa880c7002c031491d8182065c0078ca5022238cc432803e92330db47484917829e04b2488c78d15651cce3998910922b1ecc53f4911803a206468588f28e7318342de460b88fe182c2dd443f87ba10fc39c490782a6114a47bc1e5064121760ab819c8e671ccc1b8890f1032206c47988f50ff319ec6244733801623a440c88f3108a0f7403c8035006601ec3fc82dd05b6217441c881b196223d4399892706360c741a3859d03ca056c487806305de151c37587451ee921763cd81e506351fe642283dd10361ccc227473982a60c72399c34308491c661a88c2e8b471554788437987320a660d481fa80b3178c2af85e0804707bc3e787008043070c0de8a84803f0dd42088cca801f06fc175830c801b0dd41a2400b9bbe245402c8299003e24641b8891f032e016414c801f12320dc448f800b06f224745b08e290b45002e00f89190042008c799800f001a))))) (q (q (q (ReplayFast.packedGroup 6 0x79c40888151e961b74184830d183a09dc29b845d074602f402888710f72236c45f89a709061e3401c8eb51aa9079e03b807500e620dc747806f12ee079c4d383f510260fde3c18f4a87eb021c03b807500e620dc747897306ce079c4d38f231a5e01bc4bb8f9d10da3c7c0e28933061a205c05a83f483cf01dc03a8073106e3a3c03780a9182101be03b807500e620dc7478101130e24cc043806f19aa12b40f383f712fe2cbc4d38a7919923262597c375012a024c5978841107a0fcc3dd8455108a268a597c07500e601dc26fc67b1e990fde03781e706f31f1453f41e78202261c03784ad12e601dc03a8073106e3a3c1b38bc519aa0ba410e8933010e267c0f3897f080a312453f832f163e19ec6948a6f18ae224c567816906f1079e080898700de12b466a807700ea01cc41b8e8f05d225cc1b386c512660254048808700aa0dd45ce83f70e9e1d340dc81e71316268c18682e3033e3b1405a8a72895b025404886831686312441e899f12fe1f045ce874d134501be03b807500e620dc74789730c3604044c380950126021c4c1881b134e34bc79184ad00da01bc3418b1d164a382c5a1883d07e619744cf87b30ac21f0443889a3119a1d342078783197a209c4c983a3165e1134389898b03d23a340828bbc895b01dc03a8073106e3a3c4b9861b06ce206c4d38f231a5e087408089871266021c2568c630f2e01444388a8f11e222b4620897f06ea10445eb8ccb0746267c6588cc914de063434286af1082162c73c84df09ba1b7438181bf03f133263e7883f053e388a620c3671266021c6204c639a5e0d9c4998087104e20941d1865d17ae2a3c4bf8c4185ce3e4c7b144ad80ee01d403988371d1e0d9c4d38f231a5e04044c38933012a024c04387dd0f1a30e442388270cba0e8c5478bd708a625fc2568f931eea29ba2c0c5810f821fa25ebc09501260dd4208844c906f20dc4bf8c0f17ad30fe1d98f20981f04044c3809501221c7439b8721187d20de039807500ee20dc4d38c0f0c96360c080898701260c9440e842517ae2f7439b872f074625dc5a689a297af20dc4d387830d6a2f5c4c78c0f0c8a1b6c36c80b91dfd303e41b8c77134d2f5e5eb88378202261c04a809307ba20dc229844d108a0dc44d1897f1036265c4c148378202261c6078101130e0f7441b8839108a11044d1831b0d6a1dec3978c40981f206c4178aba8f7320dc3bc8839108a1ee25f5c01901a50406080899f0f8a3f425b5c27104ee10d2160c5390a661ac2080cfd1181e323408083ff052e10cc0cb8972820304044c98b6b181e0b047e887b317d624cc0438cc910822c7433b868500e222fc2f885ef12e603642638197021e262c21984310072357c62ec26f05992dae4b981011326318c4c585f905823f443d98beb064a065c1b68d5f134631743a6897700720444087809b1cca39b46ec83ff16d539b63418e6c9ccb1a1472fc4011081376649980871bb1357e0cb82c11fa21ecc49980870f821f0c2c48fc70d5e1ac438d86851076129c537843308623e4478d4c6385823f443d98beb1266021c2638b2f1c72187c38d874f1346263c4b981e912ee1f043e1836d0592399463182270802397a080c2c11fa21ecc5f58933010e175433f860302023f744d187c10f863f7c4b9819706da30ac31086af0b62161c3f387e1086a10cc0a484011e06357c67f8273199d3f7e2ea84d50c453f7608085d505823f443d98beb18ba1d2c3114c5d812e0254404877918b92fae38e873717d53f4641f8cc987f233244c14e238d661c026d5c35f1fa1332640d8b419682269a2fdc5fb1c452d963c186b517ba1b6c1d181b906352d0603a807300ee20746c1893b8c9631da3f1c79117650b065f3897f07fa109c04b8095134e1f8c160878d1276268a160c7e3058225dc4bf83fd084e2d044d1883f012e02543d9884296831edc664493b95d6210e424880a8fc7269c4bf82c112ee0d4c1fe8933010e1de441288271a4e2d7458e81490cba1a8c1de8dab08650b0616089a316ca1ecc3f187c5133d1f8e2138097012a1d344068809105e2122160c21d12fe0ff4499808706ae1cbc5a089730c36065c4218431086609bc1608c9918ae29bc44f8acf16ca1eec3f1893b065e3d6c06d81fb1c263f6e0d086da96cb2d944bf484387fa1a140c788429fb31f0c3f74fd7828610c27eac677189118a6314876e9917025c04a877919153f4e32a8653151d3f2e01c8e789f931de46724fc783d2082c4bb803918153f064208fa382de17827d0c3bf1f13198c4144f81877a209c1388434985f0b046174f7b8f2a0b1c3f54f778dd61bcc120875e9eeb1f0c4344a8d877a2a327aec795104e09bc3f54f5986ea332a726c5631c993c0e499808707fe10045374ec183b20c82754c3ff16592d6e01c836916b5399e40e8d829a2f0eac4134c91877a10ba2aac5550ac61fa263cc3fd152d30de3e18a6e94db1d245364c358f6e2d92601c73d18052fae598897697530c7c055892896eb09c42174ac9868e08ec1a04ac7812e024424c850494e30f0c538831095231e0c36d48358c5e1d8c41e45db91de162a2e6c6511049155e32c8ba289a702cc08844ad85ce0ba461a897e834b17fc68b4101820218244b941018cfe134c0d2899f17d60402081c2eb1d5104065d48a91175212b42ed85a70b52) (q (ReplayFast.packedGroup 6 0x27aa645c4c30bdd32261ad89da98ff0ef4163842e82db18d4317816d1f3131e635a8ba098c703c403c4335880a0bbc19a4c619e3227b2620c207172930de10987129827277417789da9823283c0e289c6981f284c3c68a0e97cf02bc0964be380a600445c24bd797ae28ea53bc6b314ed2f5e4f58a211b5626f25d8c207067d242e0298013002a00444854ba583062a825c0c2b500e7014c0394b7385de2dca461c3bb11852ab617d8aac9653109c79b4b2186ce2e921aac35518f1244638f891095771e1c79a47d780a6053403147d58faa020c3eb48c38786230a556c21d03f91cc639888c0934f1cac60d49a3805e3cc24cdc2fb03f9264e0168dce91f7022c47d498f8d6a3c424c5c79d1df918063008e92930f1d046aa493f8e4624fa4c1c7d31b6125fe2ff8bf68b47023c2d1497b805e3c4a4bbc3751ecd116e22d8f2492e702bc78a49018a0e159c28540bd80a6004c0088015120102460298013002200544894087970201da042c0af010901de0298011002a004c496407580a62ca2039c013164101be51f85fb1491014e05e805280ab196c2de40538122262c037899b134625dc3aa8055131e014c5f1897b1325015603b807500e6021c7478c13130e268c4bb8055134e01dc03a8073157601bc4cd809113161d54306807700ea01cc0438e8f12fe06e4378846f189e25ca4bfcc0f12e50156306806f133602444c5875500ee01d403980871d1e015432c8779155a260c4bf82e712e601dc03a8073010e3a3c037899b018230742e081b908de1bba4c1c07700ea01cc0438e8f175a260c5d78bd6955b196403b807500e6021c7478bad13062ebc5d849a393462ab45f389a6981f01dc03a8073010e3a3c7e78c1c97cf01543bc8be3131e1964306807700ea01cc0438e8f06ca01bc4cd86ed0dd606e42378ab7130616ec2ce8e6697c702444c5806f167a266a556c21d1036260c04381fc9347021c10e8091131601bc4cd8751134607f44c18aad17c52f0e24c85d2810f02f40438986958f2a6c19f40538baa014c048898b00de35ec4cd44df880a2c7a05ec0bd17ce269a05ecc8d00de266c048898b00aa1de426f86eb08de126405e898e9577191c7a6497b958e3d0205ec65900ea01cc03b85bb160a167405e44df8122262c037899b0ea22ab44d14097802e0764494409581661702048c09112f6269c02a84df158e025c04a807500ee2124644499f8f662d4a4bdc09117ce261a499c7531e59137e26f89a2812302444bd808789be268c043884510362aea043c4df134624cc043807500e601dc4d380550f121e2c4cf883f107a1a0c33d8d83103a260c5dece891b35267e02a87b30f8a322c4cf44df89be269c556c77d00a902460488aad17862ef44d14bc3934e01bc4cd8097012a01d403b884518c2202a5dec4df134d2ab63bc8ac71346162439d8bc28123015430b8933010e34bc04889a30b121e4c3ca873b14f22ab45d98685193202a67108fd881230bec03a807300ee02440548983181e0bec054898300aa1de4037899b012e02544048745133e1f1403a807300ee2ef2607c7b3177b319c733409180aa1de4037899b012e025403a807300ee1d4c40487b318ce360c3ed809117792fee01c8369045d2f6e33f85e481a7005c0694ac780de266c3bc879b158d2c3e4948ba9002e3b52563c055134d2ab653c8933010e32ec357883d151e2e2c61b4a798d062c3a26fc07500e601dc26f8be894bf1cfc5e6409180de266c04a80910e922e7202ac0550daa263a02ac07500e601dc02a8e8f19c6360c7b48c7e81271a0c5a1405580de266c02a81df00ea01cc03b8825104e192c1d18d8306360ddc4c38d1718fd015e0ef837706350156037899b00ea01cc03b805712ee024c38e872b133e1d044c58499158e131c260851d104a191432585d31b0601cc02a807700ae207434e8a5f0c8521661fe8ca68b0309cc13782268127024c4cf8977010e01d40398077104e209432e865f0c96360c40e898317820ecc35d87c503de1bfc41e8f1d107d02f67338982812702f449980950126021c2c0898303fa209c4128d171d1233541d183b30cba261c5478371089a0fcc41f8b1d10b1160603a807300ee207453c40bd92ee25fc4108933012a024c04388251a4e209c32e865f074602f44d188470b023dd45378a8f058a0ef43f889870d422c4422940bd80e601d403b864b1b06197c32e897712fe0d64693806f133624cc0438745177a1ecc3e587c914de25cc547861b155a09cc137898b044e38e405e81e9132633f458b4bbd92fe29fc63f4aad8c2e197c32e83591a4e24cc0438039155a1f2c3e48a6f151e09cc1378d54955b19145a9883d13261a8435184e7155a13a25d5c603188d2d060d981e4965f080c19f4295886210d414a82cc94f3338c6c148378cb230e23dcc017036224a2256cd190b750fd6173833083cf037c08741018d723f6a05cc72f17f501be04a809300ea01cc03b8101130e20dc747806f0e3a1c8439a872f181e267c4c589a312fe25cc5d582e701720c2460e83a3131e02f419783f3080a114c4c18845168102f606c80e31596264a05cc06f12e6303c4bf873513161c844cf873712ee1c7404b8095012206e45ed824b03d22ef40718993098e02e4284406f80ee01d403988371d1e04044c3808712e60d9c0378977038a) (ReplayFast.packedGroup 6 0x4c15b83f3002635340dc871d20e542a600d84a1093a1b9c29e8eb59d6a421e0c3817f0c853ad60098075055e06da2b7c81d0ade421c27f84ef093212540408083084a108c1f98081002e173c8518eb5214a42ac34990a9213942ae2e790a50bde42a4853875aa153005c101837501f20d0a853c7572139429684a80d103aa018a75acbf11d6a15c432150a3829a04b2843c081103a020c21284230ade421c373849b212a02040418425212e108c8508f5b80863d6a850c3f320171d4c84e4f5b8ebe3d6c1ba81b72016091a84fc1fd142942760fe8abf1421425e0418081002e08440db8eb504ba017409686430ada15c45f850878102207400d801707e6127c02f853d025a41f2841c2e9169515be00d83f32106421c28b856d0ade127427f87510bde425a84dca3d0b36291a84cc6bb134d422e5e08a3aa10f20748418081010610941f9908721161a4c84bc81920b142561ec909386e20c6a848ca0b0b362822844c01b093a3d6c844508ba116020400d80170c861f54096805f093a13bc27d8578a11f006c00b8643025a017c24e908d89fe13bc2f7508b8dce020c00d874704221274844c1b700c20972843c81d2106006c3a8849d0102005c84050858cb228e2841c81d01020fac00b801b0946420602f812d20ff0fcc83ecaf10c8541ee5218a53145a41e62588ae0888319dc588443d888210f44055077957e296a83ac83f1a8241c2839d063107e1b74838c7c514a541be16f8842a0db19fc524506b8cfe290a834c67f1489419e33f8a46a0cb2f0452c4a9d94ba2a7452b50638d6a1aec5295059a0b229744748a48a0b32c5c82c50618cb216ea82fca5d0172295a82eca39115628f282dca431156291a82cca350aae291a82bca5d149228cc5408a5aa0ab27d45008cab13fd414e38681b6a0a329ec827c8250cb22862826ca5d1156295a78bc9ed115627a26b6cf17102e102c6b6504b8f2e09dc46c447588ea23e2824ca5d0f6e207450a883f14fe317c1f98a031eb22892823c05f00c20fba711c7211c4541160ef83770645410e0c686ab02e2043a820c78d0db540fe16e874d049d14ee24485050a7611b281ec7531d1940ee1029022a0731c4438d8749042904663a48712822b045408c4fe1898e3f8281bc7471b5540d62c48f2a9a5727644e08d2b14b940ce2728039138140c600882131abd40be19e871aa05b224408d4c8b8c3e322a815c20b158940a62658036a04f0dfc1a1502597021c5a811c7490e2d408638d87d10fa6004a80fc0f508320d1a803c4cd0832105c803501d89961c6a80dc37516f9406610583750e9a2e947ac4393874a0e4a66cc8790c3e15a466c50178552202a80ac92b1071404e0a9819ca02336943738ba8a01f08445f7871b0aee403c660818517c640046a781d90ec1403e2bb8187056e004a721cf35058608ba0c8c1911c85403607985f6a0170b5c12e5009883201d41b8841717c60d0a803c0131fe5401619e90010e35400e0dc8c72a0031f443e98be29fff02cc0864ffd901a201414282de9ff7228c4364ff987462b527fbc8ad1b5d3fd61b98cca9fe7132c2668011006d24d600a8011002624d27f8c77d0fd53fbe1098b610bed3fb604d80ec9fd714542bc854108d93fa639e89d49fcf0dcc5d84fe59252035402e81e498e70dbc63940878e26084c0434fe385020b827f0c74f0e293f7e31185ce9fbb076418f4f09863e0c744a38f0907b138a60f08e290de52fb63068bec9fb70a9c1704f5f8f963d7a214c6030cfe19644148429162d3a9632886349007200c3fd828c87b30f6c1ec80629cc30eec730843114f631bc1388d0702863a927ecc3731c513f4e7e989b106ae26b27e9c36d06b627ca7e8c20300693f3e13e825c9f8f084c19f4fb383a61bc27ccc1d10635368e3898da30e2d3dc641f8a7f07e627e419f8b9506e23d9e4e78aad13c93b667628f671db21f0477c4ed988122c9c76c8c991c3d3d9e7628b2710822c743468c9914de3f4c70f4f638106353c38d87130e8e133a7adc21104061d7a1e6c3cf079a018a7a6c747010d3d061be831a9e6f104419f4b7584ee2dd279ac2731f653cc61a982f103d63d6a792c7b318bd3c8679089d30e56294a790c7210e6e27526efca570e6e2762029c0531bbd38a60298e289d23014c7484e3380a638ca005c053001519f6029867c970b014c5c24b0180a62c02583c053160d2d860298b6095d3014c5744aa980a62aa2009c053002500460298010802b014c00a492b80a624aa3d5c0530f5532ce0298cb2971f014c5c7492380a6248a490c05312412abe0298aae923f014c48f404180a60102021c05300852a860298aa080c7014c0314f1b84ee3dfa78ac59f0b4229d2789c721038e2acc13b83089e231d2c3e884c50e293c0e5868a509dff1acc39086d89dfb014c335866700c52a4635a8a909d6b15cc2bb8bf09d27014c49587ae9d1b014c0ef8f2d0de215247144e7d87fa288a71fc0531c7d39b65678c569ccf014c00a8e7c974b014c1a18717174a1c4a731c5f11c9702ac07b4dd9856a08526e7c883111536c633f8b530cb2349c72587cf0d5232ec414882514de3dc413b8a8e9b57014c24c8e630dd61bc44b5854b0512018a562c74f1589357e07983469aab074c6a74d19803203e25f3c17d17cd32c63a28712994f1d1c3894c8d8e42))) (q (ReplayFast.packedGroup 6 0x209254ec82515391f5671f83208adf27f41ad89ba88831b745078c4913f90e5640e881907e62bc43ea86e7072a110424d856f092641f45a590ed084a01ec61684990106325c1f986430226420c3a48b4721c143b6373849b00160fcc87690b1107e395c72350ed8dce126c00583f30e9243a60fe8adb14252d2e3ea8441072a1b9c1f9871d0ea61d148748af1169530b61ec8c2c969741f42128083192e0fcc86886430b8e044c21b8b4aa1d30fcc57890e880170dc4005831aa1d710ec14650e98faa1d141ca907d0dce0fcc86d90e8a0f3292452d9079146543a641f8e81157e296c72bcabf1cae284283bc7650721402e5018a5b190e27623a1c8290cb21d0a220c7d5072a402c2209076a1cf1df452f5077a0fa10940418c970dce0fcc32190a3086e439c83b9059168f43ac3aa8b4721d143ae3af84ef21d141de64b864302261c743a98b4b907e3a0464e8f05169641da782ca111e0a271a874c9730bed42863ec8076a01711041ca907d0faa1b9c1f990db2142402c82c50e1a1c2415a82cc3f320b1402e80590e78e8a1d1c3a490e50c86044c84150e38c0e17fc5135083a13e20fc722908321b31edc50950a18faa1b9c83e83950ade436c20b83f321b2428484690e30226190c872c53d08d21272871d0b121c320fc723908321bf28443dd8a12a1bb03cc019862508ce17ba850c7d50dce41f41ca90a121b742541b8853d063e428c32150d9a0fa0fcc7f98b7b8bee0cf45bd4c9f93f2327c4e750cf87b20c821f4c0cf019a0fa414680629ecf3d9c505502797d229721cac441072934ae1d58f50872b41f42118083192e15bc15482af05660adc20f87d50dce0fcc32188190226428c81385cf0926126424d807b015e049c031828d07460fa457386230bf21c742fb8843094e0e546958a32872b209c1ca8e538efa284a1cac8271ca60e5285ed091141633bc4d75027883e1f542b783f30846020c15b82b3192e190c08990a3204e00640578343217a432c38d83490dce433c19090b3093a1d4482c50cf907e431c7408393129226047308a1487270ba41c950bd8dce17dc277849d09a242cc3a4832106fd409e2118083192e190c85182a905660adc373846f00f604b4233848d029e1c6c19090cf07e642a421182b3083e1d4c85e9026a19f1c6c20f83f30bde17dc2fc83390086091c38e90cf142a28fc51289c113de0ba41d28b20a19f35a477d883f1d02401473090c7957e2882802c02f15c225923eac81d0fa93c5e424880b0eb11f5640c87d520fa15bc1f990c7200a433c2128af11e2d433e22090cea1af30444ee50cf882e41f41f990d72152433c27f8758a1af105c83e83f308de256c86b864321a213fc3b0820b20362f8c057807d08ce2dea86bc46f192e11a4728807d0e9e43544a581fca1ab0dc4869c1fd12b5434632190a30b9d43061b88946a00b41f480290c10849401686387d50ade0fcc578907d07e6401486885cf09fe188a868d0a30c86325c2348e5100fa033c8535005882e11bc38e9005219e13fc2e3875d00860b741ba906307e641cc0dc824703d201cc19e85f7063e129c26480370e0602c45088a5b13d6044c84150cf8be217bc866cbe301e6132401b50059fe640142fb50cb89de430a864c7c51441431e83e84232183110478b50818e96431a83ec08121013c5e3ea856f010601fc15b82b3192e190c85185cf20fa3c5c86050c7a1861c6a78bcc970c86428c2e784ff08de1d643b09049218a256c69b8f691e2d43161bb831d074642ea860c4ff07e6430420f50c388ce133a860c46f0e3a1d643b0871b08ce00dc057834316560d248268d37108234e450f89e90776352283ec7d500fe428c2e782a905660adc041907d09fe0fcc237871d11ee202c21e843b063a41fc3a690730372010c123507f83fa283c50a89c713ba3bd63c18ef4a0fb0aa415b8083108723dc4214f099e2e256c8268d371ed1256e50788ab142523de27d85410b290076008801c8fab207440c88f720fa3ad41f5856f08de41fc0bf863f216e13fc4ad85790c7e17bc0bf8423084a428c38e8f090faa1c2c3a790c1217a0d0a860c371217e07f469b86d51411256e00a801112b6128a784c423084a0fcc3ab90a706e23c2283fc3eb20fd42fe52b86b51539429e3a590a6a14702b485150bd815e03e285dcd37104d23de75a82b3056e1c6c47b875909fe0acc15b871b07e62bc485cc5ef215123de75a82b3056e1c6c03f83f311ee2bc41f58643214e42da1aec35d13b142de25084a50032256a47bc44111ed41f627d8541094923de47b841f20fa3ad415982b70e3601fc1f58643216e1d5c1bb84a1063a006485150b78e3a11bc1f9907d20c60adc3ae84fb087a0c6c84390b583721b7283ec2a9056e0f6421d8541101523de15982b710320aa403f83eb0ade0fcc20b90b500be0184859907d025a2f9c0568ae711ed42d640c84a509f6210a859c05f00c20fb275ac4ef08ce12822b7c81d0ade420400982af00ea3ad437381b6a163296c857cadf14b942060c3817f192e190a75aceb500fe420427f80170ade325c22086432146173a840c56f192e01fc00d80172102127a855cd372156295a856c827141e0ec44f450ab8ef62972843cabf14a53ad62b790870dce325c75a50a9908220fc83387bb20d1421e2b790a909de11bc1f590871d6a) (q (ReplayFast.packedGroup 6 0x369c40b85d9193d08ee2868b2908de1c74728849f0c86017c2928be720661d3411d85f91df6411c0898ce7198d411e50a8a5b06f2280a663c2dd0a4a331c823844d069243aa663d07f169a0ddc1d18b65198e283a11dc71d20c6190c02f8be7022601842e790d10be202b403f817500f2097483d86dd037206dc11d8e850746411c5b28a15198e280a819ce510c86044c237871d216a188c2fc8efb0bee129c6ac90eb146640cc4ec50eba0fe43ac886cd41141d41fe83f89fca1d70bbc2028cc714fe369c7cf8ea3163a0ed4694802b11b142d63ae8e5108de1c7486885f10102432c840cd592102350450a8b73140542065078b7313f941fe6ab8d388a1b2ca438e850d09fe1d5c24a85cf20e636c657b90a5019e00ca594c46f0e3a128c25083eb00be1d2c3ab908d0c862f9c530907315ee402c6a0899912c227f45298a391b62290a29eca0f07f2287a286ce51093e190c02f854117ce0d1c1a0823b0eba3304386870b042600d42bc812b002113ee38e850d09f614f43a587571e0a330c6a390ea8a7b13ec286871d08de127c250805f00c215042a390b30a7a1d3483d8d41144a2ca4524453d9ca2190c38e846f20fe1d7485a85c7064206e40f281b1002e04b404090810a7a2baa85ad07f21a201fc1be906f06362bac0dc853d9a8e2a2450744fb867213ec879805f0a7a151c83ac64317ce2b2227dc50d0e3a212419c907509fe13ec3a59073221a19145c685c91dfa42d4880910f942a0fe4512510da21a173c06880cf221e285452d894f1449443e2379111192e020407c910ea223190c5f3910f868e07a46a08bc114a5443623784a307d6017c3218be7068e07a48818a5714b61f1471150758672394424f875d00be01842a085470c862f9c1a3870b042641ba286c71d08de212419c908d1ca2127c250805f0a82151c859864317ce17c42fb85c7094e4434887874d09a215d4405823f04860c6c83a8a15144a270428689eea0eb418c66190751076351c37f8a10a21f41fc1be831ca21b423424f805f1ca2151c3218be71592394424f875d00be151c3218be70bee1c341a3510b838a27ba884c01703c9441e0408c96a20b283c50f839313d1440e6a08a39148642145a5510198ee429a712ca2513de38944e04d7d8f6e35f219cc81d067143fe3be8a22a1fb41745a5905aa1e71d4c3ab849ea1d32afc3c490df8f96374254ed063153942e60c18be2a1631df4500505993e2271c4ee8a11141626bc0f88d0c98b72d2c7b34b7b8b86316a54acbad21e524665a98a0a872b0d6454a4339867218e41ca4675947e166c524443b82ba19d219cc43b072a246400c8467091a124c82c8338925328244cd89e286732064373846f067224a45bd4e17975a2e8c4f64b7b903219141f990b09253191423787490bfa17dc0c189291c2e43b403a871a925311bc32289290bfb17f47b3899b13c642e44f0492987e62dea20fd0dd0bed0ce6322815d0672437c20f4339a1f643a42fb8339125143ee06a8320a0b324641ca88190876124c373854707e61d4c3a29058a1f3276c7408a7ea1bf035421b45fd9412281c86f85fd141543a65d78a3f1466292485cc5fd17f9416633a909d02bb056c0ae491988760e5482c90f90cd2170c2e484990dce19141f989190ebe43a487684d1217143b604090eca1d3156485849198b921b9c1f987491232107c21b90e892331d242e486e70a8e0fcc874800b123143e61ca90590b9210ec37383f30ea61d1484e90f9086e107a87cc3f3213a151c00585c907e6427448cc6690c8a0fcc19083a3123143de1ec9044a0b310ec1ca8b9118b613bc3a8881920b143d60fe90df941242442dd50598bde4162858d0b1107e391c5d690de82bb057419050f394922db450150f1830643be0bf80b100f143561d883ab13bd429e5078b05143d405e2f784ff0a8e12942e185ee9dcf0f6418e4b47a1562094826443b87e62bc421d443d856e405a21dc43b072a151c7698b470b8617bc77e85c907e611bc773848b087a42a44ad874f03fa429c1ec90d5084a385c0c1817f086e02c438d81d50069435686a831ca14f108c20f8081030605fc3ec8bf1016224b221ecb471dce13ec1ca85470e3a19a421d8efd0b921d2c3ab90ef20e60f64853842501021f6c21e831ca14f151c1f990a707b23cea877c3f3109242d2773c3950a8e3b4c5a385c30bde1c74237866908763bf42e483f31ca2127c00d88411dce23dc2cc808108461094870874d21d72afc83450e1a18241ca773c26107e62104870880307e60b6c5758ee70af201dc3a6871b08320852870c3f30e3a108c20f8849010242d43ac87610fb2082c38d50b595d6202c140828305b20c84839c1fd141e285478bd0d7152110ee1ca85471da62d1c3348efd08de020c15b82b3055e0aa447b843b09161c6c773c3f30e3a1d6478b90731dce06e4875443b872a2d1c04188f70a8e3b4c77e86690c8a11bc24f82af05660adc38e90ef083e438421d48038cfe416a21dc71d07e62a743a58ee7210e10ec85a8802a1df0aa415982b7082e212440590e1153943b60418424a1c31c6c8314a9da1562a7248cc829144a24644e04b4790322d1a75acbfd14712d1e1f98af108de0e542a38eb5094a13fc2f7864520fa2d1c3a5882507e620fc3c19070a0fb28fc5248b4b8b3617fc2dd4b47a156) (ReplayFast.packedGroup 6 0x2f047af8a5b145e41a4741412b8102325c13c84d115ea01fc237849d00c2150412e84ff043206dc03c812b0c8619dc844c83d0f8a2e1227fc27909fe299457b81fd21ea2e4e50a8659141113fe03f806101021f6c83744a394220fe4510405b8102325c13c8201067213fc24c805b0e9213445648af5123109e60c2908880b7020464b8339040213fc24c849b0dce1d7c02d84a3217a1a543218b93025605f403180790bee1c34423827904fa06da85ec4990ebe02048659083a106281c4e38a1521ce284a841cd451ab22dcc80fc67f13f1128e3af800b0946407c34a80f50e1a17da251c75f010201fc3ec8c972196128c09586430cee414e41e81fd21b1016e100833909fe12643af8081192e126c03f87d90dce0b9402d91190d2a190c5c98113025605f403180790bee17c438685c7220e07f4881908295030ff4502405b81022a04267870d00b52a0603f8bf10946098409580ef07d202c227fc081192e13fc82987490eaa134485e89199afa42a45408405123142f634a85f7211305f4321505389fe020464b86e721121d7c24e9053225a19dc34a8d45217944b603f806104ba1d7c321812b02fa01e40db870d0bee211c03f806105c205d4229850d87461d0c286505380fe018412e91190d2a190c095817d00f2414c2fb51199986419c889c7b7224d422627f8081192e01fc3738747092e08648448847223209e433b8b95972a20f213cc643172604ac0ba806300f2114c13c81b6a11311bc889842889ff01fc37384ff0eaa422403c80ef159113fe03f86e709fe44b424e908900be01e409580ef01622bdc06b512d8dce125c84a8929213e07f4895c557142513fe0408c9700fe1b9c23784ff211201e409586430cee1a54530911716aa44a65f48a1289ff11bc27f84ef0e8e10a434a85eea24f42d462f89189d0b35a40fe89dd13e2281466183bb07fa3522121ce850486114a892c3b114fe276a6d4c2ef06b236a2891c033006a0032890c3f9223f19fc5054e099c12288a88ec3611cc1446e1b9831aa2330e8c24c8755092e0f644948f51213d10a653090a9222e0fe450a8a090852282a88bca19144a3e3450d4c6b940e31ac508511593c231ac4f551118fde09c43f4510d94ba296c5248c6b146544161dd8a04950327d450089ff150227e2870ca111956284a483c159120d434e32c8a348403206410050c58dba1b643c88ffb0391353603b8d4d125942f685e89f0a15b02ac019504986fa251a663c35106ce26b25d6ca0f14fe27f25cacb850f7628045c6cc4914252e165088c4913fd11d6008890b017a004c23a4b778a7a4412401ca13175a27b21f5c12b00f108ee855904d0db242b2100c23b067211bc38e83eb100608024adc1db063509065bb871a84032e34237871d048213fc277874f0b9e256c2f78abd0d2a1a4c87080ab170a08047258677172a331a4add0a912b610141fc90491fa227fc27d905d93fa3c645004fd195922e540558fd0a093288429e8a251e133c64511424188de090433b904d0eb242ac4ad8d451eb23fd4728d0d5104d090624f805f08de1d647288b8d0c862f9c82e85c70eb2412478490c521660c741208320a0bb190c2e790d10be202b4040807f219601e43ec82050e352e36237894a953b19dc6c8494ba0ba413485586d4900719142a3849f0e9e2a721f5c23b0672434c1f5876109de13fc3ad846f0e3a200c31c85cf019e4204251870b0aee0d1c19f87d900660c546a7480387d61d8427784ff0eb611bc38e908d171a172431e894b0f66200c41e510783aa06dc13e832092971c6c886894b01620cec883510d8946441e4018a84971b11bc38e85cf01a2033c84084a30e160d1c5f380f9220e190a251cbf112590fae3ad910d0e161ecc2518b8d15fa017c1f5876109de1d6c237871d0c862f9c1a39080a21b4434869c46f21a544363b084ef09fe11bc38e910d2222005c87090bfa17e43f432c905ca223128c02f80d4a21b1d6c3b084ef094611bc38e9111002e4432889c69521194446030876109de1d6c237871d03ca0c8485990c12101443638d90ab125a06c41908ce5217d440e50283fd13e143ce42e8452a0ff07f483f50eb87620e5a870c5f30156255a85acb53143541fe50789c721ae39bc5085033a1460c82609cc9d182536c6508906916aa288211dc8190475128620289f688832f8c1a0423b847619dc19c846f0e3a110427f84ef0e961d5c6d884a0a06316fc2cd8a431a8229226d8c6390cee11bc81884950b9e41cc6d88cc7908220f4663853ca06319dc23784a3206220f4881889aa063017c33b86930d2a17cc0798b8500660354106884120e60dc4859853d064206e4544444188de11043a690308943411c2508840a0631c74810c677107a41c4663cd411135110638e846f0cee1d742208a84993f185c5034a859082128427dca15080a280a250d07f080a4432220c4a10882188c34986950bd240c41a38cc10069110631c85cf088241cc0678d0319822a12220c6930d2a40c44ab8211198217b4810423b89f611bc38e823b0a8e2dec5c685c91da6127c87985ef0e96418c83983d9219e0c740dc83710dba41ac2204b29a0e643840ea90ce847713ec19c823a8a1b28545018a4913820bbc2028d59152d08ee237871d0a1a08ec3a58757211a418c6ac8f05201641fc17784051892)))) (q (q (ReplayFast.packedGroup 6 0x1e0c50f4cd1a0e220f25bdc6dd14c2295c52190851d692bf666488d8925b28e452185ff2061166682b85991a2a419a494c27901f11c260418d2288eb01ec03e807908e91a6620290868c73270c60d89da8beb101482a42d7a1a6292213ec65914b9080632c8a5a8017206410082d70e8a002c3a38b910b921d245bd85470c8a1b9c19c846f0e3a09f486781fd140e284c64f8589186219dc33f8699141509f63a4864515fa3bf43a286450bea0c84141827d0c7217c42f7870d0e12133415c9107125a03c403b45f5854a13ba16bc00b16f6151c10086e708de1c7416b87510ea62e442e486451dfa17d449490cf03fa284431c8d9898d7129c57049298c8a24a457e4a9591ee2852494c64506420c7c1d183491052285451288b7138117d653282631df617d486781fd1292281c50a8a11141620a45a98b170cfe1f3c72c8d9c8beb24a4277ca151492363c51242d780162dec2a3864504021b9c19c846f0e3a13bc5c8875f0cd6172477e821d04c6211c2fa8a95084e0b5c63583a3105228544b689a514b6297451987bb1862162434186850fde3b146684c6b848606746a98081170e3efa62dca5d221e2b7a54aca9511ee285452d8a5d144a1eec62f4a958ab215e22fac84714ca316c16b90f7221a2ebc4148803089e17d41ba8a0b152a279262dca65221a24a65d7832111ed13be5bd85470c8a1b9c23784ef09321d54494843b0bde19dc0fe8a111842284a57ec8f7213d24a683e892915d22c145649095219e02cc53085c1147628f46f589f695d328245a58a0a959328645a58a1a9253316c49448f7905243544ee8c6f140917d688a83b118d5127686a910513b90a96412877d14262c14511400b9032002a02dcc5f13bd002e10086e70e3a016c00587510e8a1d4c152849d08de232c2fa8cf31ab2284452d89ff145e27544de840505de3a247518df914fe3e7c58e858321bd232e0fe8f048beb210c3e2849b107a19dc7828ae1198a2abc86784a71c9617d2421cf051ee218fe3e2812a8a1b038c6d3449d854a080400587450ea2143424e805f211219dc31f450d8402002c3a882a50e8a1d4c237871d159216648348f05178207a447b42a58402002c3a287530ea211bc38e8325054a07f484e89491302281c4e38a151422277430b87c50d7620f40b98683004626bc4378df911961a84637840e854b080400587510e8a1d4c28683390dce016c574849b0dce42543a98745054a284452d89d514423a2c4de42a589361b9c84a871d0f8a2b845e0883d094e07a433b85ef0bee40342e38033220e06dc12e82b101060a944214ae9893a2ba433b869309a22bf4640c1fd185b312c5084afd80be2c3c1b88625216617cc07990fa95d3127402f90e5211e190c5f385f7068e134404182168a1b080400587450ea61d44373871d0a1a126c5328ac9212a07f45038a11141612c433f8c809593449c3e28db0953b281c1fc8a16915f050c21a450d8402002c3a28751067211bc38e90e5093a017c2cc867720d2190c5f3850c8b33299441e87c514b629147c68a3a8a1b1f1435d88af0e01086641e8841041b1f14251400b80b60804005820d04321664286890392061d242bccd7d208e20fc82a840521c2281a286c50d0dce126c61680f7085219dc55785f08a1b1b9c2bc850d06fa330c33b831f0b8e398a2ccc219041a1662540ca111ed227aa2ccc49d00be1662481d09f03fa0fa450390e7138d16662cc863e8c833454500463fa1ca190c5f389028af31d246be9047198a20fc54090548a1b3a1484f4219841a143410c9119041a1b9c3af85790b322abc8688c970ada420a286c20d0432083487286e708de13fc21486770c86428c28683208b3319dc214cd45225108663a48918841b1d1c6be820d15fa4232106c7470eaa35f438e8f05025720f453f901e8017016c10086e70672002c09582190ebe10a41ba8967224608347ad44298ebe0874192846f0e3a2b240798033033e35f4679883d1df620fc251817317822b84016829f03f2157c73642198dce0ce410c80f30066425c64b90a11a9e35342f685eb21a2423a10cc21915d20d1a095c747153a4232005c201067204ac0058749085216647e88fde8b3335f48934429a1ca127402f8d7d107a098633b9074801704ac02d82010dce0ce4214849b04c2002c2bccf6711d20fa6509899b13d90b9633b864284c3080419c86e700b604ac214849b0ebe166413082e5212e42b47ef42e5992e1a74850864304263d8c057c0af00650986660821905ca4284130807d068e0fa4386870b0162190431f857890171df44f644298ebe11bc21484ff06e22bdc86d831f0d3a15cc80790ac89ff24a484f86590bf909061098240885311bc532911314ba291c7c68a3c8433084c1a3412b84021b9c23784990e8e1d5424b8429212a24a484f8f670cb22d2a02dc2010dce0ce438e808100fe325c13c805b0ea21d143a984d115ea04ac27f821910163c1447bc8f71ee341a45c248f78f8a20f433f8f70901701fc100805b0ea61d140408c9704f21d442688af506721b9c09584ff0fb623dc837884910160a0c7a081fd20b113fe0408c9709361d143a982790dce0ce438e834703d213fc00581fd200b2f0450844ff80fe1d143a98081192e09e419c834703d21f6c3a8816108de1c7447b906f14ca098c77d9005224e) (q (ReplayFast.packedGroup 6 0x35f417281df0de62dec7ec90b322350b9638e82e48a4f0dac1b689a885cb207440c8d7d05ca215c5028a2514421df435d8d7d0a4e1dc41c2876090af206440e86271afa0b945f4876118be443c57889c685cb284c62f8a22822708dc40c881d0dc61b1438e87dd0ea61d4448b82e50de61e7c3d5817102250b960f081d9103a044c77e81710ba6018c18a8ed517ce42b428c82e50431044e42b90c910322074619820d0ad62c743e28a5b13aa0eac68b8fa106d61e2c089843098671f145084857903a30cc62f89c9144225344c28a19142e1aec0118e5b15c220fc10c84ab12f638c442b8850986720745088a07107a19dc5708c33094e282c52fc6250bdd245e52f900a846f206440e871d122e1d4c3aa8641122608dc3bc8d7d18be277c7b48a24846f1d543a986e30de63ddc11b8843067d245e40c881d0e3a17f40ae8751122e443a66fc0cf0ba532065048c5f1431016e02d89dc98b3284c53f8a0096f7331421d4b779a8e10ea5a3c6630cc22eca594c8250d421fa2578ca110f76260480281ef0d761df45708ba30ede25ec2aa84610a5623242894a759afa402c5788d7d1b221d8453f894512fa28044ff90b10d7634542aa8a7495e328444e3909913e12ba630384b118b2337a320c9131afa411c8928a7f0c81244e6be8a15140e284c3be88c08bfb1c7484f88cb064a07f41f4877d1afa260450889c713ba1aec3f4883d107e05cc68a8ba3004614c4461444180f2244c03d8371088105c606885fc82cf05c40b34ac986ca39fa542c1ef1a1d059e0b3810e94eb0ecc1da83851b8a366a52fc2fb1e0a297c53a899d12ca28bc4ff82ef06b210147cf8a7f065a3a8c7af81eb113e073472a89ff14fe25944ce82ef14be0d647cf8f5f11721f2c2028ea307560b3c4c389bc94eb321c5708bc1157e25f44fa84af095610244c982f71582185c05080a71d4e26b2371c6e30485297e4ea83791389252e84f8917922e24660fe89dc922f07f44c08a071422271c80287c51cae2b8441e8c33094e157c255867702e6282c2f789930bf20bb42fb8ac101b2028475389ae8a4f209c52d89d9144a149c52e4903a0da3642421c3f30ec335f441f463b8cb2289a2fecefd0ba516662578a7489df27641b789c0883f188c2e54339993222e416742418c1a3e320aecd69218e20fc7408abf133a25947308a5a82272e2c874400b9032090c12081130a8e191419c846f0e3a207431d800b0032119c0ae9017083e172477e8b470e9a13bc8398d03165203ea0aec0190a8e191423786e70e8e1d2424987610bfa05742cc80d5219d1d8623385f70e8a1d24322876109261d243a387450dce119c2a386451d864044867837d06761c6c3d982a5221e20fa3b0d09f17460fa2252c7971049107e23784a50e9643f2121c8190e3a11bc20f8243022619142a38241094a4234530907d1a823ad4521441f9032107a21dca11140a2f1c4f8441f903a002c246846700361b9c12182410226151c322846f083e10ec83e8ae9160a2b2448c90951c2d10ee2fb90dd0af1107e121881d00161234373824102261c743a985470876107a2ccd07d15d22c1456444ff8b12289a244c145176511a64e681f113ed09e635d87028487044c2e182410a8e09e41218ed30bdd09e608986690c8a1c74121881d0016122c83c88250f0641ea121c4931a8908ee4e98a5f1459052e2bb87d8825b19644fb41139a8a0ce4237871d048220640968113091a122c84690be822711a440c88470c86044c40e80190296119c237871d09121d643b084ff0bee09e448b824301ee3fd45bb86b5047513fe38e87590ec242ac4238a8520ce444c1218ce52099122623488190036207432180190296119c23786e70926124424485f721ba09e457889028913211c7459113091213fc3a4824307461662244c3d915e20c8409180d4825b35141208819103a0ce4237871d025a1d44244848b211a1d2c3ab906320fe2dec27781b9212a210a096c4691032006c40e86430032119c237871d1902252c3a6812d04f22bd48398d0309df13bc7e888411a8241aa681caf7210104b6096805d03ca2bc4839494b8e3a11bc40c864302961d74681827915ea252a681c46f0226245c85190b70b9e188c2fb80f7193e340c712c3730639340e5bb8d411fa2389450a4c9f85ba0dd42264c8188d2206400d881d0c86119c00c871d0dce124c3a28753083e2bc403f8279042e2bd41a3884295e3245c819441f88ce006c23781fd1726327c465841f21e9252e38e8e6c8483206440e8d45067211bc57882411902122c4a54c8188de19dc38e87590ec22a168558fbf1eb22a12120c67708ce11bc3738493092236443a48c811a061a4c34a801504823d6a681d1131d15320633b9053212a10a2578cd45103a320419c871d1a0611bc5788fd18a7a35048874f8d8c2e289a681c67708ce0064237871d1fa21d3468186930d2a3e32681c67720e62a146818af69fa31c7423790209cdb39b483c4c818cee1b9c24887450ea60864844909519013efe4208d390a793e3600a87d31c922a127b3c9e3038a27327b1c83d10821f146c74f5b90822fa46d84e8b947a09f45a58a469d0b181c50d4e7d8f8a2752736cd4120f5398e2b985770e35396688589d89c971edc52e4db19cfa28026c7ca2107fa27fa13ec27d1479351640e800a9a47) (ReplayFast.packedGroup 6 0x2a8c70bca5914a6296c51d820118712a8e38e8aa31332258452a8a57143e42143dd88251ef620fc41e879307fe25fa551c71d1bd22a8c40e8c5a95473c644d0896914462dec5a18aa29c13308452e4aa38d6620f44208e090f761f3c4d08a5d1a1e2a8a6f7c15302aa0c726f4ca3d1e3228fa6f0ca471e3229226e9c5a101891e8e0c38dee87bf1e8c1ef88389b7336e440b4db7802e03526b4c8b111923cbc5e5404f9032013a668c375165e259c89145e9874a0d8421743f78cfe28a2027c3f7022633441fb8db70e3a044c027875707ee20748318d69133a25945178a110f06213c6878bdd1ed20ed42f44d6987ee312a6a2c5a9102d35060a182949a1f1e6436d8d0384e6209a5decde113b912c60478089132212c42734b77860616fa540cc3f177910ee3318e8687ef044c0278757043a1c74313906307ee26644b08a5320e228b452b8bc115c22afc14f855f12f612ac0b98c57116223245678bcb035207e42028f2f0f1609a441343f78226418c0278757043a1c7431383f712da269452d8a3311362f045708abf053e157c4bd84ab02e6315c45888c9159e2f2c0d481f9080a3cbc3c382670db50fde08983f7009d0f4e1e9895a87ef418c38e881d08761e0c540878317ba1f141fb8abf0ee20e144c0443b8e3a1e0c5488bdd03720e8c88d8b6506ee2ddc21d8d17218d2bf66978afc99cb19644934c9197161ab22ebc3ff0bad2fd60288a8f11e22fd225ac7cd096a1bfa5faca6f0b162fd262ac61b12e1308e615861b107a197c32e87cd0f9e135c3ae4be788c62f26193881696f7245c26b8cc912fd2d06045808d086515e633b857920d92ca60088e66961f23b42c54aa99b0218344c64aa3922e175a53ac1970c360b04358852f1dfd264e4768f5492ff1a0c3428a6f151e252e32f83bf105124b629c86d892530efc7eb8828922f1e5c7cd8efe922700bc0168702919b0b0c64848cb8a6e209242bc3c31f11129632e84a48ebb014454788f114de162c5c586ae84871c742378c2304851b8e13d8b408baf3e847e6440f8cc63dbc414415d89021e5c36c404f82ba044c38e804f13aa294c20785d712ca267417d8a911a8231dc5ee81c30a6a05242f4c85f118e2ecc41e88410f923d7c6cd84010789103e529871d0c4e103c2ebc81914b5103e4b2899d1522350463b8bdd04e614d40a48051176623ac17c8aa30d0a3d7a17cc55b1f0d013e0ae81130eba1c743e282f9009e20f440c897513b20fde5488d4118ee2f745708cc9157e09cc29a81491e39013e83184d5009d09866e28461096e144c46488de809f206455f8ae10f8a388c0f681f103de20f417d804f084e09844be89a507070dc45b2426182e6157c0f881ef005a01c462b88cd1586103c23185e9102d013e31383f702e6157c016897b18ae22c45618463102e0e0c130804f04ae37a2231c55f0bae118c25b464186e20cfa2f4c2f7071a264c2308a9e87ef261462f8389903a26021c1c38107062f748874261919222c413042f99032044c4e987c502ba418c3ae871d05f220f42f4906a85f30bec26a8a3914ae25844cc87c520c620f45708023190e396c55f855f12f605cc67f8e3118ae205c561838905f20e0c7a843899472295c002809f096e17544bf892d0cc212120aec81902b9098617c80050a261dbc3bb87871e5d0576089871d02ba109c130896d134a296c52b89d9113627bc41e8e2303de07c41fb8ae084c3057421381130eba1c741c482608bfb236c24145e9907a190437f4389a0c60e242f483250b62418c26a86270f8a17f46a08a9118ee2f74551853504e6052422d88d111b6239c02880691f0d190625386770af117f63e2899912c2274c4f4883d15c2008c1fbcabf0abe05cc5568b5884c3418c130838993aa27ac1fb8a5284c317a4192881d0f8a418c13087831a822a4463b8bdd0ee23d9c86b83890b662b02130c7c513a6421441e86850046098455f45e9903a232a172c1c51521057608990630e3a189c0ae82e5134a296c52b910f144a27646db889b13de2f045708e5907020ffc55d8f4b0abe25ec36e87851162232422c8f2f0a262a7a2bcc61f0bdd0b9608982e50f8a15e462f90d5143e272462a89de8af3044c38e815d103a3c5c29e42e593d628845e48a5284c320944148c770f12266446189e8846f03640874113903220743718113046e17a43aa82e506ee077c4a586f3063e0c6c3d7805302b214fc2bc881d0ec236441f9826085cb1c7411b85e90eaa206440e864102260dd448988190ec20fcc1728a5b13d63b6c52c45e98226206440e82370bfa1c7453a83711afa1d846c883f3067e07a48328a8b14b61df459442378ea21d4c3ee81131032207437186c50e3a08dc48b83711296215c44d8b0f1ab63bf40318aa90b96174c66f81d91daa2f9c85685190c8617a44944b0f903a1c7437181130ea61d4411b87dd10ae30cc2138b7b133a25944ea8a2f14761f2c3e48611161d2dee3e28856961f196436a8e8919aa20a43bc807107661bcc45f8dd303720b3c4c34af1a0120d024a5c0611c51215e362881d10321f7448b8371107a20fc33b83f315ee0cfc42b8d5b0f562f9c37981e103b23bf4031821719be190c28c807a90af20fc1f9833f03d20b944ea8a2f161e400c4de42e59c020cfa11bc819103a1c744a541139032207437182370226))) (q (ReplayFast.packedGroup 6 0x166c65d8bf712de302475e86a90d56154c0b180ff11f543ee8658a2f21ef1cd452950f594722f7451f509d8e9e427227fc4ff147943468688a2f0e762962875c10f12e143a63a5800ca1cf1cdc4eb4bbb935e2eec5024fb394ae39bc4ec4b3794ae2cdc52d4d0d949227044f78d0d1405331e3aa8fb29913331c64489aaa1c31d1c82a50df83b21bca86ec5350a5e1aa286dc6b514ad4366260846ca1ab326474b50d18e4a1ca45184bff8af62ffa0ebc1d70dd9432e39087291459432652b89ef1e96276264bc56d192e1bac802905ca18b1cec51650bf94ba1cbc52b50bd8e6a1cdc4e550b78412046284ec2090e2942662678570a12f15b423585709fcb3f944a3508f8ef21bac855508d972e004a843ca2507fa280a2b9c5730aee1c42841c2ab054e1c4a158c2ad05621c4a840c57100ea2a84389498f8f6e263a01ac035006e1c5a83fc7170e220ad43ec5025a04a35322b8c71717021c422b6c5710ada1c4283ec7130aea1c5a83dc7c5145d41e682c89c0a0eb1aec3b850738036371a78cca0f1422284c78c8a14a0df054c22b505da0aa1bac29f80629bc337845225059937a26fc78c89ba9e133c245105057971610c282ac6f105121baa7e8cfd113fd31864f589ef18c227a2807c2d5082e403a829c96113322362823c037006617da820c9ef14060b9c4f78a0313820d3e1a78c1c840f0b4c103824ea067203c40282ab05bd40c607a8be2a04320a441387832109405e169824e97630304088460f8f561baa06bc15b01ad0d7e307835e86a7106c5d8434b86960d4c4e1501183ba1bb2807c455089e05540ce500d88c61c1a761cec316a537a66f48a3aa0171e74669500580be01743d74fb780ba078448f400b8de6002c37647278e4e3eda801c589185e1fba117c863176600f40e0822e9fbf065c11b4fd983261aaa7ebc4b3090537866f08a429fa341745014f099e12287a651c80d1946201a484c011002a004c48445458a8a165a59dc5931675015606180549d4f1e440e38ab290d71f2c4354e1f964e387a574c72915d13a9630e8ea69d371d046394e4f8b3a3a9257fc3d515fd24766c08e9a86bf0d7c48e445f8ac6117a5facd8117e936766c08d9c9b3f1f246cf4e278c06389a683c61d1c9d30f60468d068673023419c472d8e42332235fc72d187907ce35f81f2888301f42204cd989863362011c6bb00453f3639790409d270ba48754c418a963a4a081c36502052d861098b6087bf21141ef4529882e310217cc52905f13efe1b88b829f0f14a47c340538516014a7cdc08b011a10d20f9c7bf03e61c027c6c7bd14dd3e2633f8c4a9b2f298484d8a47137e419c6cb47318ef61cc27bdc80f089216527bbc1df223521362d4884c9edf07647194f558a8e1baa7a9c281101d3c5e0ec8aa69bd337a451c414d815a053406a4f058a96150c4074ee783fa2842769c7bb14b93b0e3dd8a54803b004c00e4ac780222b1a3d8c1b90f613ad60d88034894312845044e8b85020a1c2294e8783c21bca73fc1df0ab124b629a892c9cdb27a435989ea9ccf076c88d4e5784fe09726a1c6bb1a85395650783ab143d38d685388251052303c3c683ab144537d61bb8ee69847284c68b8a2288d328242348b1f13ed2bf651f85ff149112c64ce84b113112b1e009801511f12a8e8808b93210a1e0c68b8bd5143124de01c82cc82e301740b8400d903200323aec7bf0fc237d45374579902a37c225ac8510b4511e630689b488eb186c4d5411393ba0d9c4d7404f902a16f2006c04f0226003452a8a530f7611d4835883c88eb044c006804f14aa294c3dd85790eb21d6c41e883f0cee0fcc23c861f08e911e652b8a391a6e1b52006c113009e1c743ac84d5001a12d43ae8f1908f236423aeca5b20da308225ac9a112d2297452c9067148e1acc30189171976343c25a8cc90eb90036027857902261d64006875a8487186c4e0400d8e3a17541218ac71546135423c86b30f763c644e089ef0d061a141b3861b1c4624dc4d2896d043a20fc14f800d18ae219c561803f096e118c0868459102e0c0e18186dc9547395478c8aa2958f27b452c8a5d0e3a36444b489a10d061a1448b8f2315f9090e1bb8243158e308c71a8e559842296a71ac61f0f1a30e432285cf0b96209c0688495074638a64ad806298472b1c6108e16958f135438e89a112d2297452c86b3137e186c48b8cbb1a1e33245a18bf48487135438e8c23048611e652d878d0d061a1461c86a10cba197c3f887e9104e0a5c1378dd084870ddc17d85d509aa087438e86b30f763c644b689a513821a0c34282431bda24dc66681e9158e280c53f8479142a28fc30f83d31dfa172a23cc6b319e207dc71a8c5700962b0c8628479096d308e4d0896914ba29644df86b30d061a1430d89171a1e332464c88ed1766162c32f8f5288eb308c2f784bf06ea259c5978474984720745d64aa397d22962006c3f303d20364195800d140515e602781130eb21c74551857914aa294c50f87bb107a1eec52b896113323dec41f83ff1d2a25fa5bdc65d104915e638e857914b2296c5108b7b0f1a135c412883d14f2210432e865f0f8610046e84b7b94b625944ce878d09ae2094350865d0fd21f0c4bf457996f629743dd8937094e15e441e4b7b9e32288c78c89691342135438e8b7b184626fa551c04f0226) (q (ReplayFast.packedGroup 6 0x34a433b81e901b2029c6b98c570bee17c425385f90bb2285c2cc87130e3a1d344e481eb0072215422e84e48bb338e486340bd9fa627cc05e8a1d103a28144848c490bb2369a484c9f3017a287440e8a0505de440c7e98ac1102e288435a8a1f0e8a2dbc66240bd8b4a27cc4c2894d0d0e24241c0881b144a2c3465c87df006e1f2462b890b017a205a485c2f105e62154288813c92131a1c661490595f2369a47cc7511b5508560d882148b33288439489f3130a26c47e988f9143a431c2cc8327178123e640e9103218d166639486bb102e37542d68bc115c23e4c2cc476790a238c489646fd8b4a167450d861f1431110688a8035041629b45508183068502f63258811104a02463b3862e80ef00ac01683f5128900de41e82a31081007630186aa802b1d5459e4013832e18643584011802201cc009801517c61bf405e80770122242c00e8b2908823bd456386fd017a004c00a8011006e40943a290a091eb1e2c1e08826919f1984399c789104911068258091121624141f9873300223a3c009801508820e0437e80bd003a2ca401b88cf0fb23d1c38e87450e9623e44848bdd18ee2a4435a884f0292070c7bf4733803a2ca400a8013002223d482583f3155a10147478441121d0cbe1868309028a09dc5bf4091803a2ca4008801500260cbc04887331d1e2ab47d249058022005400986fd017a00dc6a6432f802201cc009801517c61bf405e8077865e1ecc03b432f865e20fa37ec015002600445f180730dfa243c5e78abe91e72d0c3e6855f0e091bf600e8b290e56321a018c81510221cac60d883b0729009e0f883590e561c044098331065a05bc35e87051cb62ba407180e513462a1c75c8a84803b009c56d8abf003a00c405e4027804e024400a801300222f8c039832f87e60ff4672403180260054008803700e61d345758714804f00540098011004e23d4018867b1f2d00c600a801300220cbc01388f515ba23e41e587331216255c6c583771082249c1f98d5b033a11445a68846804f004400a8013065e1ccc48589571b1624141ad8d2706ee233c018802700e60bbc53f84050f6634a437e8afb193223cc03b8e97001a2bb400e432f802a004c0088e8f065e0d444ab890e865f3a3c00a8013002224d447989571b160b9c1978f93002a004c00888cf004e206440e890b11ea21ac53f432f9d1e255c6c582e70022004c00a893511e620747cf832f080a23d24abc0150026004489183f320951bf600a8013002200c403987cd0f8202f481f801c865f0cb41978015002600444678027107e2c5c58e87b31ae601dc05380bd0dfa205a49ac935084e00540098011004e189c33d8afb0d3620f41f982a32246362c1738f9f189223d44ab8f850cf6192c69790479c1623ec3554957802600540088f8f208d24d62fc8013002a0044482860912ae24d271bc5a71c6d412e00a80130022210458b8677208f411c49a4ce5868e243a493c011002600544678027124e339430688411a4e102c65d86d51052382c8254fe599463f947fe45ed8bda06142b84e4f8ae615c40c285f2817f02fc2de4dd987463eea6afcdd90e2d355641e86771b31324e40a8367061500d653684cb04161d2483e91151abe00d46608d5520610f4e39b8a90818b0ddc1e9409f8b3a3eec41285bb04ee051429b8bb310be014444388db1c9e027c06283011c6e324a04fc005013e1b2c2424e4f8b3a16ec2388c93018a027c04e88170ece393a649ca9319262a1a7f2c59500c20b7a75ec3a91d792d765128b5d140502ae4a380ab1fc945c60968a0296bb41b45ae515188ce3d1a670cce122a228d2881cd472205355e6ab8a02a2df292c3c18a5096732ce4520516d9f7216fc8b5ca3308fe295a670d15119c13d1624684c118ca3d12606c9b7181a286a8b4cd47163d3d167a29134a2cf020c16f43d587aa0e828b2c67b13f51f8e6629103107d1e3e3c787e2a2c7078403151618036457e0d88da2a2bb1e6c63444af895612bc5394fd98c9a3f628adc459096d344e6898a510c8e28fa555c2e71555324e1758c5088d711ac28ec56d0a39177e43f88e50b36301c2ef8c93000a12e28accb3114da10645505157898212342824cd380c62c0466951559a2620928a9c7551d1945462ce859b1481453e262858d0a0909360e88203049914ee260853aa29b332c1058ba4a2970d9c17680b5061913e63a386ea855745243758083055613e440251498dd6112440784f989f237028a3c28900c545164f88f6913b53e3e2d28f8ea2870ddc7465141943617fc50c4e079c0e2eb2813c6771032409a00ec015003944fe3a48f2ca27b22d412b513b8f121e2c436513993920dbc4d84f7d8f263df289bcd93143d1e7e3cf8808a26b1d14388513388de170223cc61b08f1429e84290a6a263284c5078a15172630e270fc11d03460e5a5a3cb27168e387a897c1b5042901664368bb310aa01640728f0ea25b11642df427b84f6096a3c0c2c70f021faa895c2e717e544960dc800aa22b082c08c51138f020b143f5405999322a1c0728058a21b0bbc6c9510b805e00ac0d28958a20f1cec39e89caa1cf3b948738a549dcb1cf477250c5a18a295439a8a30a20b183450450fd941244ac50a50c58e5e43122abca590aae296a7c1c91f03ba018a340c6811f053af61d38a8e97ef00ac64945538cb2) (ReplayFast.packedGroup 6 0x1cb446c47918f220edc0e38f27150532de2008cb6a26f1f0c899c3ff107d44b60cb8b2483332e2c0cc51238d0a2e2c35551098e9245647ac409f813e3ee286ac2ed01760c32850c811102a36e223bce130db61b640df8476a0fb27f43978a00a0e71bb42ba81e101a2173c3378efd103d2ca60e98b28a0df187c6d5504f891a436264dcc9b18c53d1608f80b09d670dd48a64ea78b12297222fcdf708bd2d264108eb295472084551482d80363d1238fc659105904ce00d9150825f185c5a440cf8e3e3a9a03cc0cf00f104960928078823f047c03c4129825201e2079c0f300f102b605680788133026403c4019803204ba00bc0170265412e00b812e81ef005c07b40f9802e03e207dc01701f52d6e52e8b5b13b140ee4ec8e9b14652d6e5ad8a32a07327044ec8ea5146540a60e9824704921d54021500f893225aa073c0e718113d1e7a389daa01728940cb89c0836f07640db500988ae40242284eb39726345c8274ba78cb22e9a727cc210d063b146a3496792ce2cbc03c4127824e01e26bbcf6f01960c724adca491dae28fa0abc15708a510ae2cd85ff159903c681489ed170602cc0788a3d20161ce2078d02913da26fc30d8b8301a2033c078871d1032293c33d8afb107a36441f987c908562c042ba442ba18a40e46bb842a81e33acc81489ed07ba03c45c180d1019e0c6c0dc8815102619ec57d8c671b22256c31b87630db629545808e0f03be206c727842892b70e3c80740f1a05227b41ee831b037220544098645207624ac334895b03c2293c4eb8a550e6e03c436d503b947a40a44f68b830c8a02cc39c503994aa298c39b8ccb13ad1ce640a8738a0530ba48075025a07640e2807c81b1425402e3238eb2a0130aa47f145538c0600dc2a9500196323d627f7c1410292007269ac3c11a6a209a7d2c07b227d3e5e06c83f49937132c64d4f85a00e106438b8b7f067a3fba7a4c18721013d1e1fe89de9e7f115c227817910b93c5e265871087cf0564143831707cd3c267848a249e071e5479f40d5a21203521efc06100ba19c41ef4ef3810201fc3ed4eb9943a0fe450640b1816201e2077c6b513d100ce07780329d6b3bcc52542a7856a0a9c40342aba2920aac3764ead80fe403a74bc7512015111e404844710093a3e3c189d29ce739cc4e14e4f86e2356c0f081d90aea018c03c86e70ebe107c8148da50a2a402457b8fc7206138a65188a9d15b5357e6af87109c1344cc2824df58cfe27923fec01b1e2d0b7e1ee89230ffa41bc18e42ab85560a0416f44ff8fba13fc3f44dd5903628225b8c3f315f5032e06580788f4f1e9c5b84da3973240ca170c45108ae0aa41704d9d84161d345d28cca9b170dcc8a640c9821e044404d80c899bb41f438b8da3218641ca385c01b002e3ad438586ec90ef005c5f7887719b911de4288477151d35561ba8b329a9f020404184229a9b162400940cd819a01e21a7c2e7069d351e34290d49a53382452d4ce59fb6115266fcdef03391f3e3e78407107d331e24c8cc6998b122c2804c9b8be617b42f74c1b88f22f8e2fc903719e515d637686eb03c2126c031414b9a9e052c3ec85750bdd2f3e72785ee85130a240f24b7f8ae615c25b7c7491d192b1e5638a4a965308140db4af986ee0c72576c415002108fe11f845695d71c4c83e87d895d317dc2f884c70c492b1e3978a4e8a97061c64d407b86ee01f42a4853f0a96337c03d83dd0636074403c90d908da40a420f4aa1949602e4527407b80fa15242a58cdf18ca0ddc03d820503a21ea4493c74d05ba092203dc07b00fa1524632853f06ee01e486c8927062e010c3d4874d1e912a168048ff480f70ddc18e831b019e0744542807980f201ea542c07d0a920ddc29f90d90a96172c18e80cf0636074423690290c45255e2d285e28857268452a8a4f140225a42158a4680fb0ddc6ad83d91c5101ee03e807b002124d64128f031491249e1bb831d1bea014c2a485d2921f1f4c3e88010885732e42d28687161a311c01b842b14dd24262628d4a8dfb427400843c594160bbc4fc40218042288c1e28a05103620745128a1d0efa338a1e2cd4700422b6c51140219fa627cc01083c5143a207450282ef158228848b481e90fc61ecc6589136878b0f1451285d9903616668818afa878b192c412802101e319ec41a40bd94421cac4e44021817a27cc4a685d9140a206c40e8a25143a1bf450b80210bf219ec3258ce3105200dc693890880431764502881b103a287405e8a250dfa285c2cc8a1b102216ac2d6802116f2253407885f10cee0f143a089c9130600440b086170c96338c414803712131e2c6ce43c5817a286c7e988110bb2281440d8a25103a28742d585ad0dfa285c2cc802101e217c433b881513e626144a6883d0f661f243e587131f3e07a47af8c57118a37741e28a1f0c9620943bc87651be606e40d743c595222f7463b81bf04e605241e24021930a253438e874d0e8a272450f8783104a1b6c4278655004103c67e985d9140a207450e80bd0dfa285c2cc8a1b13e626144a68b790bda17bc06c88151f3e3c3c19881e90e261ecc800883d01e21a2c8148c57033e377237ec59d1432286c37e890914423ab4565874b0ae617b2484c7c51aaa1c743908dab143d176640a80bd14363f4c4f98985129a351c6628c49163a45a46d38f9f0f66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23940cb8dfb022210c42c1848896fb27944e189db13be0d2c54d87b31e8e26ac7228e3b13be279401c861d108219dc7ef85f095373d1c41f499383ba092a4bdcf8b14b9244e32a886c8f7f1efc7c64909856e42e23c1c9b9018228da344c5a50d1203842f0409f8ca2027a26dc4db031a348c7548789012639943c14807897e33123c1c94b23211dde32f882884c3100482b418d8f06136c13090cb23121e2c4cc84db031a418c3c48ad320e22f045708c4b157e319c14f84ab1e3a25ec7448d6884c3136c0c6906309aa201c484872112c22664838809318962afc33d868523063054489829f05361c1c130877692271e2469b87dd2322326432f89929213135421384db031a418c3c4891301261e0c4cc878b18962f0455f8ae10d0a0a7c78e887f1d1223945f38b58900f463c62584da871719e4325882904ee180c2d285e11fde007471588170c62058c0528bb3071640b2347c78b18962afc78e8ae089df195469644db831a465a20dc73509d106360c6861b23050636410841b0f6606346ab88210d1e45bc53f84da88372084277916f100e207420d4807904206346ab835b230513be2778821031a355c347c67b0c9632ec705868e89df34dc3018617231a38e48c4441b904206346ab841b05de10147b084ee8d1f1e246938b7c89df2c7442087890d0a4644744841a89b7207420dc783141d0b4e3418e9e831b06348c6882105a6106c27784da88371a3c403418d831a106c48480f5068e082c747870d094e1a3c16980f5068e07a41a083491a6e1de48c187410c3a00e4116890d09cd2426484841b031a133425382d31a6e2d840088347067e0a3c06c8ef706921c743a691831d1e187401c8ea509ce043c73c853316462a6a484c41b031a133425382d31a6e24245b08011068e0cfc14780d91dee0d2438e874d23063a3c30e80391d4a139c58e8841021e14cc0b38a9b827e4642484c8211082242440e867b22dd242620d80f5068e082c74782d306820d2458e81e902c2242457b9183230a3a6c0fe8c109213348c8808929104614e454d441b831a13343478d3710420fcc8038d230836004420e8bd10e9a1c3474784ef12120af48be8823085d2f460c690071042133420d868f05a6135469b8bd1041621247f24bd18d1e1c4a20dc18d200e0fcc347828f0426106c38989099a6e1d3441084ef1a461a3c494917d163a208c29c90572321063669b868f031a0cee3a6820b0e2906361698617031a348c34788211d1e13bc19d85f71c9219dc8cc8cbb006e36d4420916f0802192c7059190867703646e49182831b1a3c5f882d31a6e208448480d901ea03cc8c18f170c261c6c724871d1d1e13bc0f4833b067a004401c854f0c3a08b4086810f0576062c09f844d074620a40c685390d462df601b919092131a3c2fb85f30bf219dc4108e49233245bc5be801102c20b4c80d8e8f230620f465d8d07006e24225bec68f0bee17cc4108e49233245bc32585f90cee0b4c2a7901b1d1e13bc8c18039197600dc82189099b764642347c8211a6e243c484918d01ea1ecc633916f0d1e2bd2484cd370baa243c3d982d30f063ad2221c7d112110b4e8c491830886208416984ef0f064634304867f23292a6e21782bd23211a3e3878a9b068d110e69b874b098e2fbc22180f52275110e41087791a6e110c169874b098e01048c18acb0bee17cc8c586770bf219646158d2315ee1aa48c2857b01823822221c74b098e152c487871500ea46042c8884908862022169c2d320564632169cd37100e20843d9877905a6058427a83751a460dcc8c291830c1231bc29c883f107a0fcc1ff868f176a464406c8bd0900f184c69b42d389ea0dd41058f110e96004448782d31092201a27ac20b1e221d2c6658b7d0306004448782a9040e427427a88089d6b1e2c4cc8961064a46340b086f51a6e1f74410883f107a0fcc75a868f103a14f450784271eb2101c8c18e8f09de01c419c874100723fda87bd0cb21ed466634a869300211f6e40384490fb5465e3c18a52a32b136c3c4878b133234dc3ee8cbb00a22ecc47891951646162a8cac99912c21abc0c68f5f16a5464e09483eb103d44ee4878f1701e53bde26584cd01ea42340794c5185e2314265fc1d1124d181e2a1859489b7181c8c78d81197636d465f8e0b09b532fe8c786070a72360441e865f0f92136e3038037108234dc3ee8821232233545c58cb7081a05bc3578d570bca32fc26e84db0f06287c5298a0f0f1644ec547801f159e22ec77b8e8ea3231e2c3c19052a31f17543c1906a9f831a447e0518d8f06290a8c5c783147146263c18a2ca30f105c20c8010a30b1e0c4f444ef89de3a3c1b791838f0626ea8c0c74b0b2220128bfc405128905f61e58aff06e21044599833f02fa0e8415681b504f62d420bed17f02fa412a8bfc0af02fa00628bec2a5196244028bdc0f30be1127e2a3849e9f5b2d0c3e68faca2f32e9419f403b88fe1cd430888110dba2e840e281c7037e378c4318bb30a7214cc2e084e9018200ea72fc35105ce3e7a569c7cd15a51a363468e5e8b731b3c2dc51778e22129c63640f9830603e28bac1b103c5179e06c85e6a2e706fc8508f1ea2d324b46b151598bfe282a8a8c563052e32628a4c7351a712d2e05980b0919719844658b4a95073e844678bb30bae3d7c41f48d9922e) (q (ReplayFast.packedGroup 6 0x25d41a4897106b625f457a89a518aa01a40338065009201140238e2b0c9626540068e8d20a632563908b6495eb0b747df83dd108a24bc22b841920252ab65568ec70f6604244ba8089011e1eec4ce820b0e362cc4253874f09ce2622556c10912ea1cbc3928d568d9b26141b689708bbb25f41ad897082131b340328067008e01a40228049021237443e285dc845308a44bc45dd92e20194033804700d2011402481091ba21cac556883d0112022c304810f0bba2b82556c06500ce011c0348045009204246e8808d01121cac11681f112fa264441f83f303d2022c4b88aad192a043a556c06500ce011c0348045009204246e8872b107a19dc2fc8d9891470f7484948858cf636421b5c3bb1f3508a655b8980844b122c2e54109844a04240dc8047009201940338069008a414c39b8228844b08944c48741021206e4114c6cd1c35089610e8109044a08a43a38d4b0e2e243c3e9821506d626444428225043a042411487470e2e352c48787d3042a0dac451899095533a2c0f148a38cfe2aa21b5c08b011e03d457a8abd15d226544c686770c8e1ab2114c1b913421d1c39e808d01121c5c0f48228844b04240dc84c5044a268439e808d0112386c114834906b20dac0f4897d130a461c19f4225844a131c4c88885a06e17e43b4c67f1b0108964c684c71322166c2ff81091d2e130425381b9011a02243b4897903c2076403180cb114608942f181e901b22212451c34906d60c741ed8984910b13046588f45121d1da626389910b3617fc2538109037202340448365044a178c0f480d919621ecc41f83f306560d1c4be4109821225e43b489a51dea266408489790ed2269444289a10e8a37cc378877911461d0455648a388de1de408489790ed226944518aad931212644c68ab7130220943288913903a2652451c08f1dd625c2442c08d011e1cf47044769821225e440d8aad13010426023804900ca019c0348045110a414c45189a50ed204245ee83a3063602cc4894885914626943b480b3021202240458e1f110a38ca70fc08d011e1c743a289a11c131df43f849138112022c442c3491109228e489876901660424451491386920dac18d83dd13091da64b8836f1c1104263668e09122626243b4899101660224045897108f22b2c06c81089c1338244d2832107460f747cd89849c130c841d18bdd104e34544cc87791be626826e6c4db104936f632c8e2a9aeb038c08749138c3a25c2451c0890116221608889708ed318244b846cd86de25c232ac089011e139a315ce2105950ec644d8b36872f396c0f68b350ac212da187cfbd0d55058e0868163022109d61bb8b5084d70d9c1b089b0823b031c76d8ab707620ba41878969137e2ab47b48829023a0d9c6928f0b04ea14e4135430f87620c3c56a83b11052266c10e8f690a72031c13a8ab705d226e41b38d251e1609ae42f886d112e228c5ee826a861f266c7b48779018e06e400686ed1ae909ae0e58cd51c3d04760638f6904ea0ec44148539156e195448940c785d20ec41878c8f156e3da44148539028e031c135885f112e221c1b388170ed20e441cb816b013a1b3408e426b8f163da2063c2e907620c3c41481471ed2323c55b85b5014236f41358ea3072e05ac315811d112a22140634dbd814216d40a3853910be221c063c367018d1b367dd80c68cab0ec441486551ed214e455b82e91b7a1b3440b4dc98ea63cca6dfc75305ba0dd41284dbd8c5637740d18e929a67162469946cd84ea3fec3664db58ae63d2255bcab71aeb136c7b44ab79cf626547b487791ad2449455b4d6986ce25c26abc99922122672366c6cd1dc535363a084e486030c0439c400d8e9a003269bc8791596061407b4b078c3e347c2e8896b008201e403184bf160d34b637590550f5d348e41c8dbf01a22c02662c6b91ae92f9e0a0814502212f864e889e7155a2832347c7890d1d0a1e143815900c52f4624b850a96fb318c7a24507894e141a583c5430a0529ce0cb8369021d038607080dd14e51e9e22784570e7f05e421f819c8c330da401c873f032e18642c481111bf235340598be08eff167456047158e7e0b143ca882a858719ec30c82c309123f646e646bf8f6e293a25aced314b512a61ff8de689131a3464c8f5f1df10f8e18f81e1160e0c721aac355069724ac1f1834a86ab0d5458080d107ca36f21aac355016626c424486f30dd606e40ef8315062e272441c802107e2285c3a8884a87e33a941f88e9a89130d544d880d10166206c502894d130a11bc24d84990926171c33e8063142e01e440c81e10f4e0c6c0cf8a1d0e3a008430e8373139200e46fc8ea509ca2c8c06c84a70be6286c2548b0d01ba1dfa1aac81b129a173c2e985f908de126c24c84930cfa285c19081b903be076437389c901321d044d880391bf23a6c4c384e503d20a4c25387171442086486386bf03da12d21a5c92b03c20c8449581e10cde2c042e486f282cf059c4ed8fb113bd059e4ed89df0696270c4f3816713b626ac071860915361ecc4ef8f4712f225041aa8f310666204c40a82f303d20a845668cb90bc629bc64c84a710a21c5422c8f0d0e3a2784874874713da27a416486d91ee61e3a0b3c9df15363d1c4d58b7d0bf227943d986f513b60d2c4e18979128239143e587c91c72278401c87411082390c0b38f5f10fe) (ReplayFast.packedGroup 6 0x40ac4a2835b066a01dc0868949128202cc1e58af886670c8c49e8955016e2594199910b08cf0dd422043798c2200a40178378866700ac0168945066a2524191893d06662b740474333864624f4016802b066a0d444a48add12810c8e191894d046e0ca449c432386461c743a089510e6e258439e8969046e08744aa8939016e259474b8615005200ac885810d0666131c2a880b312821c5c3e983d9219e0c741b88214810f243c043432392aa442c11b89550646250449c8333805200ac30a8ee086470ccc4a28029005a08ac0dc89550056119c4a68371114625b423c8939021a02cc19183a31ea1119e2338949005200b411581b9016e25944aa802f18160fe44b4883f0f6638e44a886111a9a11fc4b091350e8a0122233c333128a00a4016822b037202dc4b2802b08f224e42338a731299119e1e583711e6e2bfc20883230682084475f80f2866700a4016822b00560cd41fa833312820ff423c81b9129225341e5802900560c84059810d12710a9e39d82a6883702dc4b2871d0e9a1d3c4b482a712a10e261b38ee086f31cd471e436b805600bc5ed4329805200ac30d8d8c854f135430b8d88846f0dbc49c422986ee2b643a981df07b6247a10dc79d156104de05989390c3a0432084c81b129102de017802d0e0d023e03b8940811b39ac0ee892a8117003460480e50856210401b83291da10226520895f146d01a68718a290c2228d2033c7571e6501966518567101901263788467154d011e3308d62808b00346ff803e801b011c024806500ce01a4022808d20a6023c390899d0e6a2624006808901160de44c884c7016e26343068d810cee106a05bc047009201940338069008a0234829808f0e6a2624390899d06f2264443c867718aa3602047c047009201940338069008a0234829800d0112022c35a808f103a206c4ca89a509b631dc36c85cd0c8a11bc4c685d312e2172c05985f90221023e09b81e9016e25f400684df13010236034806700ca012402280470436268404686cd1ba1023604689890c2e086c4d0808d13121cec08489751d8e1ecc3a48cf70ca902360848975011a44fc4bc800d0112022c70782291319023610d89a1011a023c3bc82a7133a0dac39d8989046e1fb43d98551111508de10d89a106d61cec4c4823712e10dae3bc821b1342023404787f0854f1de410d89a1011a023c1b54237821225d43aa85f90c2a36ac4c6422992e2030430a8110843708dc08489750ea6086c42289a5054e0de44c68991045241bc4c44229826e07a405b897d001a185c6c0867b132a137c1c4421b821225d416e8769134a086c1148779054e26346718995021225d403e8979023a0e22407c61f201d0a9e3068dbc845304244ba82dd0ed2269410d837913221d4c09b84491e660a9c4078f7b170208a48cc87a31ff22652114c4f3170e0f641e6822884370de44c8810912ea1d4c09b81e9016e25f4006879d1a220a9c40785930a822624377861703a6077c6c0821b12f219dc38782e71a111da608489750ea61e6c6a88b99026e04244ba82dd08923ccc5c08d511ef624845c387a306f213cc4c8413786f204da269c34b0ba6126c33e8320826f04dc4c48617016e25f408489750112023c6c086770ed2266426984a709ce1ca44ce81190f6629fc33d89131301134e09b89890c2e360433b87691332023c04586b10c8a04244ba806900ce01940248045008e408c6e887291df611bc269898d0c8e19644ca88191349134e00680890116174c26989708ed3264409b8989001a0224045808f0e6a139c253841b883617da09bc137133a04244ba8ac513220de63018768846f261405b897d07fa229a09bc3791302221c4b8800d0112022c09b80d918aa043a09bc9710116023c62a86af0d6208dc33b8659132204dc4c64379816e0de44be48d78eaa2b5a366c08d011e1b32453c00d16811b363dd87250fdd0dae39287f0846f02dc4be800d0112022c6ba40b7846e261405b800d0d9a26044bc836b110f206c4d246cd846e261405b8979001a0e947cd423798aa04244ba8375016e25e40068089011608dc4d28ab71302106c59945dd874612ce26d882688370364875423792e2022c047861b15ea1aba05bcc55021225d40068089011625c42ee897118aa0bec192800d011201940458045016e262411b841b0baa044408780c90136373c07640b792e23154084897506e60c94006808900d2019c03280490116011402384d5016e221c6e8872109662644088810f01361b32443c10912ea0dcc1058ff50e9e2e92259c2fb001a042404480670092022c02287210d66044406480b31102221c18f88a711ae06e436e8483000e12cc0fc8b34816f25c462a800d021225d4044806900ce0194024808b008a011c088810f016e03645958dd10e421b34445c76913211b360328067008e01a40228049021225d406c8b2b1ba20bec19289310baa03b4573888b111e07a44508e1311c62cd425b800708b2072436e441b8112023c23f841a8bbb26642698e7e89630dcc8a9423792e23154006810912ea022404584b1046e2caa258c98918aa01a40338065009201140238dd10e5212c2006c6cd001a268462a8aad0bb9355e0ef88a2801b00346b4897895eb19ec75d400d821225d416e834912e20d6c4be800d133a082c542874d17363c44021400d8212))) (q (ReplayFast.packedGroup 6 0x1334265800b00f2053c0ec80750de21bcc03f870d036e0e7472b400b899a132c12e82af21021d2400580f30bd60f8c2e8837d09361b9c867400b8996097415780b1073e002c2e981510c7a04c2005c25d099a132c24d811f00150abe63190ee84bb13340ec8fdd00ea0c84269843700fe0e6c859800b04ba2ca40db821106f9097602e825c829f01e42e380750306061c2f84075802201d415781b68017018c0f083210faa134c145800b103d047e058814f023e0c84373908092fb0e641b54313862e0c4c1284979872208b2045c36504590006000808a801b00346b8403b8002003401d409f8002003404f40e180020034070468f801a1a3a244c001001a1222161c00d00020b0a3dfc001001a1efa4bac001001a393a23bc00d000211da4b8c00d000245424b6c001001a2d6246cc00d000223624b4c001001a2a0a3b3c0010ecd242e0068001121525960068ebc8f1f00343c74961800200346a3495f801a000470144af80020034257402780020034013495d801a000488e45df800200342ef49598002003479c432f801a0cba02cc001001a01624abc001001a38b24aac00d168d25460068bf6909b0004426494d800200348014949801a3412117c00d045d2516000800d185d2506006800115011d76000800d0eb924f60068f7e86bf0004006835e8673000419c493980022fd22ebc001001a175a498c00d000225fa08ac001001a045248ec00d00023982489c0011e8523ee000800d1ebd238e000800d1ad9230e00680011db122660068f1a9117003478a413d8002003409e48878002377243fc00d118521f60008c3c8b4700042d14871801a3a0a437c00d134521b60068f1c90d70004006889890bf000471848558002378a428c00d1b85213e00680011b3d1fb60008e1288bf0034000845e8ed300040068e108daf00340008e148d9b00040068ea08cab00040068bd88b8700340008d9a8ac700040068e2e89cb000447d44e38002003443e44b980022b8a225c001123900260008008883700044284399800221521c8c001150d0de6000800d14dd0dae000800d18ad0d96006800119310cd6000800d10fd0cce000800d10dd01c6000800d00e10ca6006885e864700344384051801a0142153c00d10d908de0068a8e845b00345d941d3801a000443541698cfe286a0afcb49104904ee85e8dad13a503e61a180f9067d04de3ab850082133afc85640c7907a319c8b28a7f1419029e3958a588147003400082ef14fe31242028da71f3e158c6b980a70146205c3b68398816f0e8c1e588291429023e47284b880ef000401b8cbb208d01ae1c88399027605a2017c9cd0e7a28f2016c59d17d900ae3bc8ce2805331244e340018d9a0dac000837900510006000888b005500a60068323016e2594000836b12b221e433b888b12c2131c084896d06522534016802919c625748cc8825104e20f44208cbb0cba0e8c3d9909d127a1da439b822b0b0225040dc8f7f212645fa015c10912da0ca40c6894c800302dc4b2808f06522534191802f128201ec49e8237001a254405b8965011e0ca44a68323005e250403d893d0e82031c3bc810912da01ac0168029000200ac115822d037209b416788bb1142073403b89450662204c4278a8f104a05244134077805e25044a88329129a00a40158371026e0c7a017c10912da0ca44a680b712ca00bc49e8077018e25a4194894d005e24f405b896506a240644a2402f927225443a080c712d202dc4b2802d005e187463981b9038a258419a8c70818f0a9c4a8408f92a20a9c0474077823a252400f8076811f25a44a8808f12c2185c084896d0e6a00a401784e70af61394237802d02be031c20d893d03a6191441286d70fd9074e191802b0ba602cc752893882bf04244b687b3107a1a8463b40c786522534016802910120aec16e893d046e08b2047c951016e2594014802f0e8a37cc375846f0c2e023c48781d309c60c8c05b89650e8a1bac2498df313160ca44a680c7100a202447182dd0896018c6bb81e2811f25440478323016e25943a286eb092637cc4c58329129a031c0e983331282057c2ba433383720ca44a6832303a60d9449e81dd00c6057e0cd815e818f02dc4b283231be606e44c5810912da0ca44a683d9079a2504063894883a706e40e981d9110d057e066811f02bd023e19180b712ca1d1437585c90b860ccc6f981b912a2238c77e808f12b90cce191834907c625041b38938811f19ec05b89650666210432a893d07e625647968035011d238e0dc80b712ca1d147db81dd110f250449e836586ca0cca3f6ce9b12710426194894d064602dc4b28109110e383c3f68969118321144c5874512423dec41c82db1255229e39d88c091170c8c4ac80b712ca1d1c837488782121e6c4b487ed9032342c4ae410982121b36366823712791b3620d8939016e25941ad8367128a362c4a0410992c204244a086cd00ed1da64b087371d951b3601680290d9a24f439b8ec88d9b0ca44a680b712ca106c7594109805200ac49c861b1ffe0ca44a6802d00563efc4a2833105de042232ac02b005e180c4ab43798c3624e21b5c60306d50cd62378fc4866700b4014874104550ca61948938864724e4191894d06530db4194432386460ccc4b0432392aa24e430a8323127a02dc4b2802d005200ac885837912a2) (q (ReplayFast.packedGroup 6 0x6b458e876880eb0b9c060834f0b7a043410f84d880a701d4663849918ca1d1c37881b921c22cf43bc805318822f0c0598bb901f6055406690ad19a605c45da81890746209c59a89ee8313059c1d041718e8e126403a8c6521c22cf40298c411786331c0aa80cd20ba41bc5dc8a83162105563a3849900ea014c37884c10a8a08d481140fb80ea1d1c59e849921c2014c6208bc3198e03ec0aa87471b6a126403a8c65167a43840298c4117862ee482e8cd30c86207a0aac0750e8e2cf424c90e100a631045e18cc702aa03ee02f9005019a206407d90d882ab1d1c6d5849900ea319459e90e100a631045e18bb90bf241bc378877909aa41746698eef07de2ed40dc881f1506211c3218457204e1c246a98d1715d60084119845080a71d1c59e80750f56014c24c879b1316331c87081671306054c0aa8171098203345e1866b103d05c603a874709321bc459e913520461fd443a4155903a03ec86c80cd024a02c40c183a082a7243c7a640fb8ada147a029c15900a62f0a03ac7471b5617e483784990de206e459e877909aa01d43cd87ab02a605c40ec81b3036203ec1bd8f1103362074210908d0d2e04841d0815503110a1e40e8d60833707f488f845682e3054c03a874720de12646e38b3d0f5603442e98053063a0df40a881710f3643840b3882d0162207c07e841507a9054e3a38b3d00ea1eac3cd849921c2324c0a98dc701a205c42e9881f02a2059c1ea8337083a243c65841678562096a0a9c747167a01d43d584990de207641088b9706fe32c47888011230e066c3f987f7120e263422940758e8e010424c90e10de22cf42a285650f4a2c0449585d301a20334143815300ea324c43b837f105e420c20b845280eb1d1c59e856516021264870892b0ba603446b387a50de206e403a81671036304c54c407581a20a1c41780748acb24d43ec454589321d1c59e915721b215942a249358e8e126437881d921c22cf462090050ba6417486c80788fb31d1c24c90e1167a371c62090051561115e4ee8a15141629c44d7442188421d1c8408179194e0adc1f987170982131c24c86f1167a1de46d584f70fb21e6c4c587ab0fe61fdc127895f126a174c143845700422d7453d8166926b1914335893492bf3dbc03c895e99271d1c8bc849921c21d1c3788b3d041608448ba804112be034403c853b00c5257e4c6831c91331d1c26380f501e6123484b846c8f7f357c388871703b21c2c86785490de11c0e8918e0b12d901de891807687170b742278aef1e6605e448740918c9618bc287864b19c602441c5444b99761aa44128829089614cc44c46ef89923faa2dcc893027116ce29391388aff15fc32982368aff28dc330823689b3198c33085bf061a0c2c2dc81a707823ebc1534085810a0e820b1ca37018215fc5258367102220542cf85a11926349418683c102c6293c685847b09b2257c3a989d089b306e4237847b0dde0a9c0288779073223ac0d187710eea15747c34163946e03041b38815061a06e464983c11a4a16842cf88110afe292c308873b1efa342c4af8237054e11bc2d989d1073220940d087790dde1d2452687030e0213640b187be9a1728dc06086111042344c2e0457f8c2211fc2df857f0cc600ea457c3bf115d16063ca8581104d041e1b781069a13160c35289650861341630d89bc99ff07fc56782a699ef0b9c7874c9980e222fa639c5a51afe2842538c367104e2d4c53883c10f961f243db87331271193e287864f0c5d1ffe22687ff08a1315e3908b751e6a2aca0eec1dd1cd51cce32e873298ab0ff44fb4c3d81562bc2163c2c71e0530be46d848498133d3c2dd409588de025209cc09d0272046a5fbc89306f12b6656c8c65092e0f625fac3b50b852fb6738891297b71a345ecc03706f12ece3f68378974b23ec1164b0f96460d945874b81824a02c25bfc2ad225d085e0d8821696b33b7c2284b498f3a3d525a3c06307b2056c18e4b418176030c4bc406585ba1d340328710966b322418845fd90f2131c34a8b7e8013204c17582ed0dba00242fe4b2989b629ea57cc7570b26142a57ac2cf0a130c8c45f44c5898a16442844ae78f820de2571c1e90f6632c21f2c15b07ca0c7256bc36b159e07e2460d15d11812ade8af86ec9563034c2e94aad9c7221e4565874b0fa217b2460c79b118129ce3a8906e86d3065c1b48a731fda0442553ccff06f12a3e6c28ffc950f05dc2264a838cee190c6b04a8195860daa46dc05111b529be0798ed49453239c116466f85262522046c7550cde2c04046455983a215624d2c0790b9d268e041807f21310b6e491883912560b6c79f49a191920de24cec4cb1b49264e8198f7b22ce16521cfc49b073d247e3d99114850b0a144c9479f80ba1e7c140891e93331d4c4cac3731d1926468b19094931b014c2e9498981a23a1c03143e78ba60f9c379498597be271a4c0cb79121e30dc008497f8a921ba484a47199036283231ec7250c7a1eec2aa883c8c7b2fa4392863d15be05cc1bc87bb1a8641d44138825029209a429582368c7b1eec3f58293178110de4f08f69140d0f8e3d991151af9086e0ef837304363a421cfc79d0ddd0e760e083c10e3109d60e88274873726f43048a44855f1e14197425d904a3a240a7c78b0f1208b208fc6370c66221c32682a680eb054c1bd82e08017) (ReplayFast.packedGroup 6 0x207a0bfc9b914a2185c17d80b300f2216c68986a5089505ee3a08c630c2e0f740bd89b9007231c42738589149e21140bf8f790cca01e4525847f146d05fe0dc8315130e02c415d817f02ea114a0bdc3dd18c62e0c18d807903722ba44dc8987030e05ec755417d86ee2dbc10740ad882a2942039c4a702a605f426684cb0e1e131c3868a2b015a01cc0d889d106ee0814746820f94961cd435a820f16ca2942107c3dd17060c6c03c81b917f228da0d8ca2b03d21d040a9835902c2185c21389b9020e00e40d882bb09ce0a5c15f8d01052215ec527881319f61dc2056ca2b03d2109c1478209055a083c15989d106b202b45068b1f080626e40d8c7410c2e3a6c083803904da139c2be8589067102b61e583a1015a0c840dc8e9b137105f60f484a7149a152c13c415393f626340f48153094e05f40d88a4d068a09e20d8c371099a132c10882131fe600cc578417d82a6129c4c689fb149e05f41058ecd149905f65278153131a27ec0be8a510efa08ac8aa417d91460f740dc81b1154207847ed8227200e2cfa0a9c98d13f605f4514820b0426207c45183dd02a63f8c5278b45044f0dc457b844d01ea337a0a9c9fb131a082c4e8815303d221144dc88a303720f741b8836f044e0aec3d34a29949a26340f48bc102a7054c2a5ca4d068a1c9452741538e3a26344fd8bef0416121410989d1149e1d0439b8a2b1496054c44c854b15ed0d1652687210e560d14525498d93f60dc4320918707e60d0c41f87b3157e2934266902e8723159435a8d3908e60e4417989b9102e036c0508ea492bf0764332495591f620f249acc3f11b1244630b896310f228aa47eca4b09b634e243bcf23038a08b48a589131f9911c6308836100960ee46f880c30622205417582ed0b7e16f423f847102860e4421a889f0592072a43ac4db1a2d21ce42a881706070bb44ac83030b7d219607a85f690b718745c447f58d6a216a3ecd0ad0fb23b520eec75503b91fa63d987128fb301e41bf4225844a26923cbc7370e421cd44e88a4d1fc228aa3bbc7370e42274419d8a4c8ee7293c39e873b0e4a27445158ac51499058e4dc8a370f0618542de859f02c6170442b8c2e8e130b9c7b040238e56008c35d8fad190e2afc625817312d91bde17289d08d4f1c945e0410382062152295c7710ee61b04295855b1452144a330c0db10e519562098aec8aff206c528456d948227ec4dc8b391a3a33ba2b2c7410e561cdc5158a4d00a6292a2a2c2dd06ee113a298c125031113d63cb823689c7321c52644d98fba1afc3be8d1517463fc43f4814904de14c449e44858fba2b1c39e873b13a228ac22bc37715b10d1611489d085272084689844a845726e44e88345145612140dc822b07b23cec059845684570c1c4e8834514561d0401c8485037208ac260898705260dc419284270a4a136427188290c8a126c2e980b307e1138e15d82fb084e0e8c137845f127a08dc2a78cd506f113662928061052606e452581e5033e13644138ab304de33fa26cc2710f1a2bd2260c61b17ce1dda242c0390e820c1c30d837106362d4418f9095074628340598525104e20a408887790d4e1a8c6fc846f108220f468389410de6292a1a2c371068a0c6c84a83a3092a209c3bc86f309b50d161a28f3b07460f64414849511f90d161b8834503620cfc1f99187162e2104520867719150d1618b83711ab601e424584851322078474b8b070982461c22f8fe31fb601fc68c8344898312f458a4485837227441e98a4a88bf0dc48c3844d19be05dc578445786e20fc2228cb0313490d5e762836512a90cde1b689b8860f0c1c4e8836f13710c1e1828821060e28dc689860d066e292c0ef845113f60d5c50e8829104a0e8c3bc9045012a1bca228c305066e292c18388211a2610860ef8baf22350cde1838bd5146d0c1e18389fb06b626e2183c33714560c1410e8421149e1cec4dc836d060e2874506807d1d122c9c2928323117e114452589950e9232ac52644518b121e3476e882b052e0b2a210c349060a0cdc5158999082b292c39a8b64866f0c141a489b906da0d6c50e89fb0962292c19b8a4f084229343908414884301ec27a4415860a0fbe1a48b6487271acc7d688d8866f0c144dc836d143a0d6c4fd807d0a4a12c452584d50b621f7419b8a0d158e1e3461c865f164e209c15383a311aa446c0dc8cce866f26e4183c30506920db41ad8a1d13f62b745a884111996292c0dc891114990c164f3836713710ac636d8305104d08d608e8a0c84673e9c1b5421f82020bc419641ad828a24f20cdc61b137105c60d08ad682ab0e94174838106c2109c75c8c5f16aa10c42178b8b12e22204185845f072606540cb8e7681f714cc11b40eb90ae16c417f830701d619842bf88651372215c1dd8a1d060e2e9c08e8a0d0b6219540b189d1007e38746aa40eb90ae16c441285bd0b823d5c2cf8537054e26e446a81630909013e2d880eb10461e0c027830c81d716c43c1831080eb293417381551a6a0b9c7b08e5f10ae16c407581f500ea0de42bf8a9309c501d6075817105ce3d8472f88571f5a204407d8075137105c672f82e70dee205c049888a81d70b9c7b08e5f10ae0fd40758b430abe1c1a075c5b106ca0de4199822d0afe223c4658825152614dc62780ea82ab18544dc410d959a232c04540fb8656)))) (q (q (ReplayFast.packedGroup 6 0x24c5408462830f007405b8a0c81f744441654075941a007403a8a2b016f1ca435d81fd15a61f145e08ae1157e1f3c66a821d0d9a29fc56b81a9095623245e54075941a013c528801d00ea35ec6b08c2122ba293a03ac08d03f9013e00e89e7046a0c1c00e89e7016e34bc049804f1496129479188d9046e1a146938b8b11de21044fd83f302de066c357858b1372043c26e8039195223844e8404f809e28dc03a80930702109c07d8a2b0e52312c3428187157e2f040c5c29f12d9061e6258685012600744f38d2f01120de439988f5046d03ee24c8d1f1ac2312a03ac64500ea1a0c342804f146e02dc5278307003a279c2138d2f104a20a43bc83c111b2292c07d89fb05ce02241bc8333114208dc44e85330a6e31a451586170e5213a416081991bf234ea07dc64510520e8c05b8a4f0702109c208802313a2327c6aa817710b901d60278a37016e293c1c0801d13ce109c03a8841033603ae01b870280eb349c03a8617145634bc412882901261de41e08c6911b2292a03accbb104a20a404980370d520f0407d8378809f00744f383070cb2183437a882510520f0403a804f01d627ea027c3070c1a007402789e682ff0f043ca871e82a71ef43ae40b7816e08740a9417b8b0e305a0a9c01d13ce1c942138a8b0f6a1ccc7f88f951a5e19ba05bc01d13ce1c941c089d10d4e07b40f787b50e661df488990751a5e0c8c89e409b81b6238a044c40b165901ce04d841a803b007403980891036283405b89fb13722ce41ad8da6816f152c2428a4f108a0f7438e83711b1627443a085650e6e28ac1ef8a4b0f363a5c5a38838811300742a5807312c6290417d842714a202246b08b1705260fcc7fa822a811301cc00e854b1672258c52883070e3a29046b08b1716a633f40f4856c803b01cc4b18a4105f6109c0448a4b003a29441838dcd17ba2a4405b87330cbe0e8c0dc893d21262ce44fd82ef1c6e0cc40d0817a803b022452580730d6a29041ee8153114606e455086db108a1de441c8d610c8a2c5c00e83f303162c2a0a9c9fb00e6290440d817e8113054c4fd807312c6290417d84271ac202245288b5305261afc4cc822a811301cc6b08a4111d23e2441e8a4f149a1ecc3a288c10e223384253808882a701cc520815302ff2db450641538afe1b14039896314820bec183873302a6087456e8a0d05de3a2474c8e37064622940e7817b0d86314412a8ce1035e07d47d28a4c82f73a2474c822d05de21340bf4153860e0c9403989d102a628ac59c8187102a3384198805303e229320a9c9d1060e054c0bd818780e629044dc8d6119dd05fe3408e891d3201620bdc073148220542d385a908360c1c1928963148226e459c8a9700723c3c3008e7906f1054e192807305e207ac59c8330816f1e2c68140ad8d022094413865f04e60162039c17b02fe294405b8a2b02a60c940cd80ad00e60bec2138d27033a067c40f81870e8a2de41e5865515ba19dc38b8b7f0bee25cc1d0419f884e0bec0a9817b02fe29440ce80ad149a08a464389d0833b349c3998a4b1b9a2f74548865f04e608b449e88fb14fd061e6258cbb12aa20f4526814f10e21ecc4138273226a2a44525417f815a054c40d8a0d00e605f44e883591faa2efc6d3417d908a0f741bb817e816f05ec05680b706ee08a40be8a5107ba21140bfc92f0e7e2bba0bec82102fd02de0bd80b702fa29440bfc8fd1b9a11bc3228d1f1a2505f60a9832513a226e41ad80ad02f601cc40d8a0d190e031c26f8a4d0f6607a455c40b793a2054c4dc835b02f601cc05b8a51103628345b984e2816f05ec0a980ad13a201cc41084e3064a26e41ad8751226a014c3df87b30fa21c5c5b98fb71d2e344c3eb80c716fe02dc32a83a082f7054c19280ad00e61c741a2817b14a205f44e885650e6e28dc52586d5226a1de438b870b1abd05f6056815302fa01cc1a2817b14a20ddc56c8dcd155a344a0bec71d1456010c3a0873513a2292c1bb82dd184905ee40d8a0d122a2d3c1a240ad949e02b4242854a815b02b4527819d02a502b6527815305f6109c0bd8a5080e7054c17d842700e605f452880ad149e1dcc0bdc99709b102b60be8a5102f61ccc03984a702a605fc5708a4d098e1f4c6588a2b149645bc6e680ad17ba2a44689865f06ee09cc4e8822d037a0e420bfc3450fa632c43cb8a4a82fb05ec0be8413141a0adc15483f30336020c03984a702a61754693883f163a2afc35f8a4d108a131c6588a2b1946292c38e874d13a20d64051817f18e105f60bd807302a606c40be8845033d05f60be818683630b540cfca4f033b265c38c418787ba01fc15c90f308a620e440d819d04fe241c12f81b31ef105f63d98a7f0e3105ee253817b098e29342a58ae082f705ec526854b18d505ee5158073099a360c0bd818713a20ddc0e8817d124e1dca0c3c19f099a360c0b08617094e054c1ac8741137200e463884e708de15f42c4852f149e061c52884c10362292c8b78dcd07a6344c0e18391045906c60ec8fc4830f054c0bf895f149505fe1ac83250baa11fc239881b018e28343e58da7221a0cd4330417d82fa292c05686b507ba0c6c0dc81d517f22a8436d8a37108a1de480a417d83b206dc18d8b511f9d05ee2658a2b02a605f44e88359094e132c3a0861702f6318c21389b90072139c0bf80b10252) (q (ReplayFast.packedGroup 6 0xc560cb836d0d5e243421a430781e60d1a182c33f06e20dd40fe42cf942232a450742cb92ee105c57b81fc858301e44d2849f0ba10aee50a835d14ad0ae652b8a5d147e45ac45542b389b6338a156c5411aba165214cc3dd05270d2c69142919fb2170a147c67b0c8e3062146cb5908a909fe79f883884f71a0c4b04115822a047e08f86490c6509e61a682e707ea3e4c67b81eb12f909b60d9827a847f08fc8044265819a2df212fc647143108d67808bda845714442878978844f06fc0e2820f0456089c2cc422b8456205c35984a315f508ae2d585ad083619ec57d883d09461f345ed86cd1409089e105874d0cf6084e3f4883c841f26144e441f586c23d920f7c2d9051907b60e28f4b19060c240a2878e818f0d0c3dc8ed4803b08dc2ed40138026279c0638a51003a28740b1c3bb06c231bc413865f0cba1e2c48e82371cca0ffc0b141cf90de0bb46a241b183f206a40038bca8027007450e89b9032e0db430d8e6500260ffc0638a51164a067e7c0819d86ca066c0aaccbb070e08b2009c01d143a39944dc8013108220fc58e819d02aa29420cec01d143a065c1b6861b1a920ef42198297033724c40c6c2c116f5055600e8a1d032e0db430d82fb104210cc218829712e209bc45c88c511da0f24026814502921ac43f3858b10b60b32063c7190027007450e83370336063400e8a1d018e29448918c5f16aa004c0aa89b883330fe443e842d112608dc1328e9c82ab1ecc00e8a1d07f2065c45b84330d620e9c1d482bb052e25c42bd84b9045a293c2c1879b14561d444044013803a28740098b5518be06348918a3707f2292c4dc8197116e10cc35883a707520a5c4b884b9045a22e424082c1059a1cdc2564013831a031c528801d143a0fe48918c5f16aa2c746b08013149626e400e8a1d16aa358433b8c5f07f2065c45b84330d620e9c1d4829712e20de41168d0914ea35e2009c01d143a05544f3834b1af628ac4dc8197002610cc684829706f1063600e8a1d07f2210400e8a1d02ca0ea41d3864502aa0fe433b8d610cfe1a14341869f0d46317c219829712e20de41b58881117208b44288ac30a7214d451b89b9019206345258eff149a21e45158735125a3e4435b84ba831b35ec5158adb126d05961fc8d3d16a9031e00e8a1d07f20c1c1d58d49108102de30f8b6280db204436785be809f4374241403d85da0e6200ec0c714a200744f38307009e29340b2811d141a00f4527806d0f9600dc384883f1ac227ec1f9801f13a23bd4525874513022e3c07a8cc1025202c42f88ae90b8e371a036c0c714a20c1c0278a4d02ca02dc00e89e71a5e1ccc47a805111e20c8c45f82a7159e00f45278237023a283421382cf02c6058403686851a4e2e2c42089fb0d5e05bc00f858b13a23bd43a08daf149613743a285e5130229020b1c1870d060de201ec0c714a23a540278a4d007a1a140638a51003a279c7ca8a791a5e0474506823706f21f0c7ba8e21107e27ec14f801f13a226e439e8d8710ee041c3508a4b1456014c0b1403d818e294400e89e7060e013c5268165016e3e54697811d141a20f401b818d1a4e2e2c89189fb070e1abc0978d13003e0a9c3f287e7145627444338acf00a636bc5258877007906360638a51009e29340b280b7006e00744f38f951a5e063425c82370cba1aa20c6ca7917b10596063816502c219dc528801d13ce061e0e9883c82cb19dc0638a51060e013c526801d13ce1a5c34d854f099a15dc0b28a4b030e1e5c56387350eee07a451589fb031a1b5451b8f971579061e0278a4d018e294400e89e7108220f4151811d1e4612946978a0d046e0de469389fb003e1bda0b2c69b0aee1a5c0278a4d099a153c04180c70cee29441838f4d226a398c2b98a2b149e07a438e8749025e30c4420883d13a2050c0b2865d05461604045415787e63d62063c0c71b66055c0278a4d003a206c80c8be082af031c4fd8c490e31031e063801d0609031e0278a4d0cee358400e815710f228ac0638a4b033227ec021819d009e29341ba820b207e061a0ccc01d13ce013c341868505ce206c506899b080a137c6d38f61043a0de41b58893159e0a6403541878d7e1cc452740c782ae061c40d804f149a230435f80c6830f013c5268d61003a206c2338be082af00740278a4d0cee02dc6b086830d0a055c0c38a4b033227ec01a819d83fa1c620ccca37003a279c0278a4d0cee02dc341868505ce3d841bc819910221b0c36080550ed2106c05d90d504e60c2a0ccc01d13ce0b9c51b8677102e217c51b804f149a00744f389b915d20d3c06c81a107e9061e51b801d13ce1ad40c389fb05ce3d8440b837910be1e0c0074187803a279c0278a4d0d6a061c4e8801f205628345158df7007635fa0c3c6b5038a1cdc85086dd21aa45cc55d805512b1055e00e89e7009e29341f9883f0f661afc3e5837906d6224c5678157099a061c4fd841106762f820c3cbbf18e9055e1f9804f003a279c8c3865513f6304c5068c75065a266c035821d053102de3068911146d01d638087050d7a12da027c04f14a2206c00e8a0d016e01d45258721003a279c50682e9033101d603a804f14a200744f38a0d05d21bd40fe818714561d540cc8725149e21143cd82dd07be019c3ed8b3b056e24840318157107106663e286bb102e1bfc62587cf19aa) (ReplayFast.packedGroup 6 0x41221aac1150263176426e411586ba1bdc40d81150a1e04c41aa879b0e3202cc2698ec10ba61b9c249857516fa190c106c67b043104c60988cf30e3e287c50b89b1140a319c35a867b15f61ecc3e4820d1b763f642e186130f0e27240e1c1c30db504c638e813b21960dcc6c58131145d1c7e38c80b31c4a0c840dc8bdf041e26bc50382bd17f51c6633d821910820fcc54e8ff50e31143e2878e0518cd143e33d8bdf225104561ae881b0dee188c2e780d10e0e248c38386230b9e0344059841f08de0454572849b20e601e42878745002e2a0c10c411594ca2bec29e8a9d0e6a2a240dc911b1a721e1c3c28719143605a408a8a048e330fe44e389af032e1052383c70714360094511470d9afa1f7a383c707148e1c267678a0a8e0f1a1c5aa802514251bde40d86cfa2061a6a1f3c67d07ae1e9424d83e680bf16cc367866d1fa60d2440d86f706ba017c5b8855885530744154455986823f9c07a8011165e0d6622880790b8e17ac58941318e3a45341ac405f80be15642e9848f01e6259c05890f102611bde1a48fd30e0e0fcc1a080d90dee0d72383c70706da05a44204707962e26da37bc9630dee0db437fc9af16ae26da37bc169189a286a07cc62301f21142367c3490cfa0c7418d80d100c6076c2d940f9840603e2211c4d900f10aa61018b2f0686091c0c182a908451b0e0b98fa28d83084407c4631902a0e3c31846bf8916436228bc3cb0742145c161428581a244fc3a48c650936124c0318079040a0a12303c747098e357a257c7750ee21f242894249848e09243ab8042887b3e6403c44399bde1eaa212c845087243b421288390c0e10f21e3c65b0cae0f1c19488c683ef33c438086ff03ee12ba2d1cf75107a168c41f46bd8f862b9a353cf751a4e2b9c41e44e59eea349c41e87c109c91a8e2a089e481f7162407d87268d3f101434dc8410d2f19ec1ae4695907a2ffc35446938b12229c3f887c31872197c32e894904de209a338c2c313b919be342868310761fbc8888e2119320b422d0c3e119a507ce3dd87250dfe205c610859f0b3616842af868503e5180e2d286030fbe00dc7e08e271c9a2a022cbc61f1a3e131c43c80410a06150c2b48596850f16c426a87b7107e2fa433b817310f241ac35a877b0db2263c552855508b60a6c55340158cde00540468bc309321d5437881b914d602cc029866b069e0c341748d91050e447a337c0530cd61d5424c8a6b069e14fe3378367137a33d44df434f869e27aa00ac0530cd6235c3388bc317721d5424c80151a5a14fc5418d908d03159441289ee8ce31914029866b0ce2045c339c67f1b2119c641289028cdf0d9c4db466b8eaa41ba333cfc70ccd19a60f486408ccf40c41a046618022243c724464f8e8a3d4c6f94649806e1222321c745130102be00c80ae8c7b102c1b2463388de314a118c79f101208c48ba41338e8a04cc375462b9abe15c407a83c8866f19dc268838b0d52243c2bd83368acf006c5c784d11301151e1058aea84db125c24683d91aee26420ebc54714dd04a61368129130106ce6f9874503ae06cc846806302420e82136cd5f094604a603f812904da0e82251c90f066e3fca041c05313161d1431384a30e8a1bac6f980530106430c8b08d5e8107020c3e882150e25128e1e68df30e8a10444d184a304da0e840948125121e426403191350ace1e7a313c4930dd517f63a490108bcb00e418745db8cb224c460f458b8b161aa22d6cdb71d8116ae2c98bd08a8f3a5c2488ebf09b22b9420f898b08da17ac76a43e5914607840ef81d91f7e0dc41ee883106960f945a3827f1d7e151c85686eb018e0d0c3a28fda8b4f19dc5744599963a0de2003c37911921ad454f8bcb000e118457087070e462b5a2c1ce650b0323ec41f438b89a2131400840d5908a0f744518fbf06ba0e2c41c815b0a32018406a40bf8cb602fa0c7c195031e022a2bfc197137d045e08b8a468457441c4eb87411461045e3be8a48822b1ad42d28817198a0bdc08b8da1045604522bed03b138112de3d9855083e712dc46f88e5083607cc19a456d8c8e182a048c5a50121159617d8367022604744e04553842245e22a5c11d05862812256c2ef09590b4631582d0872f1c8c1cb438b8e9a0e2a2a0c67f0aa514ce2ce916c8a5f258c60645238efa18f2209d0b70825148631386728a3f189c40f451b8c4e1a6a28cc6270ce1005e31380168a2f189c82540198c4e0062287c6270a4113ce313851e87d7189c29141318c4e04c2009c3eb0025049e093801289d3146c00944e78cce004a271c66b0025048e091801289bb19a400944d98a32004a268c6950025131634980128977145c00942c3903a004a00dc01b0996357a15ec2bd058512b640a890a872f001c1cb42df8ff60b7a1a8c3510e110e2e1bb838a8947006c55b449f894a2502242c3b317e9120e2fe8dca86c30d843c844538e9620b221aca61222d10b63a98f82882f167432741078e82041a20ac36f10b5086e3a8821a8827445481244038e9613121efc74f1d650f4e30f880687930dc4578424d86e609321e0c64718010ef63368f0686b3135487b426b84d60d621d3cc31025e197c32e8f95006e2e2c2b143918c86004a1aec81900250d664ef836d13550d3e7c489e4869b17dc2b384f309a10d163928700866f202440282d51091))) (q (ReplayFast.packedGroup 6 0x25b220bc4790cf6191c5f48037082e1182319ca3d13ee28246f584dd1475184e5078a091742281a26ecc490cee1372301c61b137d17ee3a784828bb3280434f8a128b9328048338b8c8b8b206c34b84288b732b24739458b8a520042133c96701ea1bbc00841a59b4e036c05140b98f6e02e4455898f15b62fa45528d9303460a6c133838d10c1039e2ce88d281cb3dac17380e70e5e2fcc7ba91730d6e0dac561839911fe03940d242898aa60a222c3d0e71a72295214cc299002d15e65608a3a8a8f1ca4513406d968201b4186452f86e62dba1d4c3651102183439086b30dae08b48b48a751ba508d630689f6844f06541d48430841b1acc390809322e6205c42f8378831f1a0c342818e81ff0e5c0de8bf8802f005c23c881b06ba089c07f879b002e08d4323859d0b7618cc106423594322f7c50441398c8e19ec11a868d1126167409c450f85de0e3a283c8b903f113f63c388530db513c630680c11c1a0d7a1f3c3e715761ad48b9887283871ad40e141398b7a04e477840ff86ba1a5c11387dd002e00dc07f8a19143e097c20b860d078211863549123161d03fe1ae8697107a005c3468b5501fe28e4323860d0b3a1f2423085bc81ff0d7434b8037107a089c3ee84890f9223b407f841705eb191c30683c10b1503fe5aa80171ba903a601b860d0b363f042fd896f102e35941bc896d05ee0bd403989510ece2c3c07f86ae814b17ec5f980a501d113b64458bc8831f01c40c788bf03f10f9e5e983e689bb369c06c8ae889a71e1c79a86da864f1a14341883f03e60c9c14f82e912d9122e2bc80548903195c2c38f6c88c33bc42dc8bda88b722141ae4445888a22aa113c2271c0a0752222cf87131d10ce219844511d21c22222d0671d62284a1b0c72f06c244dc7328a7922e60de43b4885f00a910ce70290b487d71f1462f89ae87cf2aec11643d794122d5c51a438f8fc62b8c1964355991a27a218ac6b514710b364fa873513f90af66be8a2118be2842107ca23036a1d82047c59d0d0e308476b842b196e210489b808e831705cc0c541f98866317421841ed86f20d9411b878f090229da0e7c5370a722ff20d5c1ab03f104061b281ed15ae04040e788b2811f0cd4107808e852711146404291902e2ddc55a40738c22166c6d08c071c1a331403942598b360002118c9450f1e1faa073c69101cd04fe3a49115006a0adc2a340dd827e0c2a00bc231002e277c40d8a05133603741ae867b198620f43d99115041908c640d8231041a0d7201ec2eb0079092e7da82cc8463005c06e8053044e1e6c4c5866506ba1d1433d883d0f661c4c3888d850461089e40d822707f21a6a113ca1304271edc0eacc6706b9073e1dc878e81bb075440d80dd06ba19ec41e8cc30f6608345658879098e03d45f88bb70a3603cc0208cd881bb005c40d81d509aa258c1ae80dd15f6319c29e82a3039e281450d82e9081231b42d28e4d102e0dac3598ac311fd073e151883b16aa1a345058c6d0b4a393478f820f039e180a107c00508c204f20e7c6b3039d07561ae881b002e09ac33d820f13be287c5028a170e6a185c420840918ce0ba475882271576323c0ea84d2841f206c1ae820f17be281a107c01710360d7433d861717be2ef46dd8a0f0e6a00dc41e864915761f24116818f0c9a1aaa0f7ce4113bd076e7ec822c83ab052442740dd93ca1a1c5de405f9c8a2a6a00bc0170cfa19b41f383d700be0ef44b1835d03aa287c4d88a05143605a45868409080e16946628acd06f231b45d580dd01c21fb423081db102d07561ae80170cfa017c1de896307ae0e8c57d86ff077a07520edc38f0c6d075663382130e0e1ecc41d874b0f420c520a5ca1b1f12288202fc14b002e19f433683e70a4a0f5c679835d00be287c50b89b1140a1cd435a820d15f619ec63383f31fb21f247fa85c3041e070e3c381c280bf005c0a5835d00be0f5c1d18afb07e6083454e83f91fea26bc5dd82bd041d06d61fc8a128297005c1eb86ce826326bc7c78a0a822b116c3ba4017822a005c148813109ba24ac0a5861f0ba2122c19081db03aa03cc55e85f10162130c0c0851a829704c426e8645022a258c63383550f66346c40d820d094e352c3834131822a005c098835d1036173c2e984ed041a352c3d98c6682630a4442588390f5a174c1908495228d005e08a80d1002e0ef40318291029613742e481311cce01040da8aad103608320dac61f036a1d6c3e341318262052a0dac61f098e165c3a78bce829704540688017077a018c30f881b044a0d740ea81b502962ab4106414b829622142638bf0836b034408a80171a3e0ef4031861f044a07541ae8d371e822214491875705b207bc0da8259049613f427888091dd217ba00bc1150dee005c32284dd125617242e28e6700820a4c40d896304260d543a585071a350d5633d852e8527206c383429185264574425401790361bdc08a829106ba005c109c21915f644840b4401781a21d2c2218d8b00820d5435f8079002e0844541821286ab0fac29d84f285231c1c1ae4115822a0d2c49583551cce098c26e864505220c840dc881b027633cc269cafb0cf6382c891853d153a00dc41e8dbb0d56213c0c78fd913610a460598355022a24ac13184dd0c8a206c6798afb0cf6382c38c8a9d136228146dd829083b70c840ea832103b6) (q (ReplayFast.packedGroup 6 0x280a171c01705be05ac16d8dde82d720540b540e9908210ac07442df802e27bc16dc4db0da90a6600b918513dd0a268b988171e46215c181427f807626ca11ad17302bb3c8c42b815d10e608b210bce79108104ce09989e28217005c52b8a3322d645cc00b89d91cb2042c58d8ab51c320b8c793853904ee2d020f1cfc1021905f61618a1482a30474504400f85ce3f0c40b88cf001e167c4bc4133802e28fc26d8a39062a3d2c4e690f51ed20eec50483d1143104c64ae8a0481e3005c073ca1f1652295a06ac2dd0e9a2e72046c2c3141d01965a48b46805304cc5c88c52802f0354073801700520a6442280f080530d74046806501e2206c0a8867b005219ec624817d0baa04c20bec67b141e26bc50587370c36319c1698afb0f661f2c619840d1c720d940e18fd9140e36ec11641518cf627144fe89f1135a1ad439b861b05a62bec0e18fd90b861e1486e86d881cf039c00b808d01aa11e440d835d084e054400b80f1108a0f743cd88390c8a0d744fb859d18ce16ec3e2846f18a627fa073c017011a11e4078881b06ba1f7421380e702a319ec57d8c4901ae1282073c23513fa27dc33d86470b3a319c6b291230f9223ec47682f481ab019407880d5002e206c0a888c106ba039c48c415188f2206c0328919002e206c1ae8065084e266c06b8a0881ab02340328151103603542fc891902fa266c507417d9036304c64480651336271c86b87370d6a30a206ac08d06ba206c1a580651232206c1ae8c131912019400b8427104219ec4cd89c721ae1ad439b8a8901aa1b6a0a8c15106b905ae02a83e682a311e4046806503fa32240328017084e208406b89e3147227344fb831505ce3d9c1578f4a81af19ec41e87c9006e2bec323859d005a1c0c778862f2246314404e851112f9035686e832e811b03c4046801706e2035c1ee884501aa1e6c1f2883881af005c1ee88451ab60b6a06ac01701e20234422837111460d7403280d51d5a085c5b8864081ab005c1b888a300ca035416f8288811b206c032891901e2023400b881b06ba01940a8806501e2023406b881b02d61d144cd8a0b04ce28220b5c81b06ba019407340d79036019448c80f1002e023440d835d00ca035c0a8c8c101cd035e40d835d00ca035c073c99b1866319a06bc017108a01943218665083203d466081e3155201746a98ae8811b206c032891906ba0c94032876b002e109c410899b0cf6283c4e390d70d6a20f47a587cb0f921d8c3c28afb065e25b440a816b0c6d019e361896c80cb039c00b80f100ca1e6c3a98d511942211416e84491b920d74193817d16762484279883900ce023428c80d7121e413c0a88b870161039e00b80f100ca1e6c3a98d51108a0b742248375230e113c5cc892080cb206c1ae80e700ca09fc4fc87f9141509fe07880e702fa0d741a58c131b29099e33f8cf91dad075633689fc82fb005c42283dd06ee2bbc2a2843f103605e44918425002e0b7442287571676248413f40e781e20ef40be801706ea0b74422806506ba039c1338a531476191c3058a2f0eae2cec49081d4877b406400b426798fa0d720bec01701e24064831835d06ea206c032817d18fa27ac6398a4482fb005c16e884507ba01f43d0827e80cb005c07882dd02fa01943cd87531aa20c9c1338066864f005c422879b08923702133c0f102fa01943a9879b002e354442282dd08923724460890f0bfa37042d083ae82fb05f400b4065802e03c41ae80650a52005c1ba82dd108a19ec63388410f660fcc2278455068224841f08d5304cd01961ae881b00ca19ec84442b78d3227f2033c01705ba1d5c4228b3b1242019c3ed88391de60adc87941d596e224ba032c01701e221141938aad00ca1ecc0ea432781e21d3400b82dd108a0c9c2638b3b12420ebc487880d213a164400843af970e1e8c574432781e21d3400b82dd0426322419383d113ee13745044327864e03c21a5c9fd0ff2283a193c01705ba1d34109835d064e26ec6f289e8864f167435a83270ada2782193caab1bca26b2109c37500862e6a05ac7ed046e02d40e3830c83e710a4868845b0cae1d82078c35d042603c400b85c503e6355c45181d91f7e02cc1b88603005a28f414c834b1ab601e4417857513222b9428a8ed50ebe0ef406c8c47148d07ce1ae8213137e27b41b386030b8a0c940788017084e19ec6f28afb107a00dc51e888507c61f2402989d703fa28c47e5896c834f0c9c174857903e60d9c5908761075a0ebc1c28409080e307453c87690b86069c6e241f383e626f22bcc2e91476299c3b0857918421024203867f0d060ccc58485979cba2b5a193ca0914221c9435d8327161107ce35d81f28a2b014c311899d0a2a461c333445b945e27d46f58a0680e710ac03986cc81e3084c52a85d9002e1a5c1b880f11b261a24109845b13ae29544df80170bb21a5c1b888a321ce06e4544846f1f7e02cc1f88a310b2e419442186688b2f005c7df80b30b2e28f4016835c8d2f084c22d881b07d11a2652385a506b90c9e3dd83271079055e0ab884088b7116c34d83f30bb23d6400b467d870a2b6a336d06b1891195e2c4866e8c9319244e145d99036381c2ec881b085229e433d865713e22b6c22288c90d99195e40d84290d0a19ec53c8f75066a23ac22240018b36349c00046499c8e269c4f544618d12) (ReplayFast.packedGroup 6 0x1a2c74f404d92760132034cce30c961de434a404d808e013400b8a2514ba01a452480170e9a3ec457d8c6714060fcc3d9820b1e2e31ec1834069802e169434387df161a1ecc1f9908704160cec1a384a70bcd013600b8a5d008e01a439a804d146501a600b8a5d008e4064501800d06a2397c17380690e9a19ec6338c490f6636545248f1718f6026404e8a330c2e36ec55d80cf0c9a1aac0a080dc819f11dc194822d06f2225c489855d02361b6c0df811e813b005c0268a5c80d3005c023800d00d2212400b867b144a1de452e874d18ce1ecc40287870af6027469f89c0813b14e404e40b58b4a1a1c41a409d802e289410e806f0772050c218829507fe122445c4069802e29743bc9019140619ec17382dd084e1d3463387b31012397c624857b009a28cc30b8dbb0d520cbc32681c71749013600b9019140600044e08f8f155a2922023c047009a005c6718a56809b005c26d8a56808f011c671804c80ab1a34034404d802e011c86d90c8808f136c00b8055001a377c72c8a2505760e04346804d0f0e01bc0ca80470cf61ab435580370c2e2c3a026c04d0a6e14e429686dd1e7a204435c86b702da18d444a809d073101be346822d00d323ec899848880ab003402a84db002e109c72c8a0305ce07f41574055801a136c00b8325084e01540fe867b15f600dc121870280ab005c72c84270a7207f4197867b18ce2bec40a82ed006e19ec16987630279011e0a3814906210036023800d00d2015400b89ef09b6033a02ac017043a276c4f489ef00aa1cd414c8825002e109c4f7865d0cbe209c69389e9000216c4077806f11f62344116827304d2045436f406f94fe1dc4134893c80ab005c21389db13d227bc37a8299104a209c0a4865d00aa30fc3384055846e24f445482ef080a137c7b0821f03f5003600b89e913de01543c68c39104e052405a800d00de005c4f7801f13ba3b1413d8a79093e2102006c0170e5e27bc461865313ba007c4ef84d7226e1a3411b800c816b005c4f789e900aa33a4161891880ab005c4f7805513be01a443a867080df0b0c24e4069802e0acc4f7405593da4064023c01713de246414c801d99c60b0a006c3790d7a2c8c76e4001802e00040068de9002e00040068a63003a295c84289e914aa294c306817f10ae3df400b8a5514ae209411b815311be3b0c8918adf14f2414c14f8e2100771c9c03a401d80020034072801d0076005c037403b81ca298c3068234803b005c00080e5001a07d400b860d14ba0d84034400d8266003400b801c801b005c00080e5001a00ec1358c890ed6007c08e91308077005c006800101ca11e411a872f0e6a09f440184170585003600b800101ca07d400b80010c1a2974072800d06c22892006c017000242fc07291730c1a297453c800d14060b9c6938f7506f2217c6b28055102e02d4036400d802e003400080e50c1a42fc02384d5205605ac117400d80021834072800d040200ea072c01713de20dc4f640cf9ca219c2037c36720f101a600b8a63096a297452d8e23107e2cdc41e86b3019e33240b9855f03da13b46fb896c808f00048628047048208d2023c01700020ae201dc017000243140348235146645ac52e810b0cea292417a85bf052210ac7e08ec501762eca006c00109aa1bd4006803b046a3c8c83e872f008e44ac523403b802e297452480e514050036000800d046a0474873872f003e284a006c0170002297433a80b8800304cc006815d001a000401d820d06ce090442b865900de09fc365420d802e003401d81f586ce270201dc01717aa27ba006c017003a005c000824105be07d4109800d21f611fc11a8a5b0d66332414888150076083432d912283eb07d411a87350cb231bc50b41f5802e28cc8b58a250e6a122c8b9803b1c1a359414888130d6e07d45a0421397aa084a11acf23046a011e40980468427005c000824105be28cc39a83c102160384501820109ba05f2100c0171a4e41b412c8a4881c30b743a682128003005c000826b01c2278c51f876b07a20542070c00101c205764f483671375038623c800105be0d9c036800104d6322416f876b07be0d9c32c806f137a1c84359912310ae057440b81bf0b6e3c8c39680930dad01be32c82fd0e7101b600b89c0800304cc00b8001003b295c007d0851b99000623c800105be003c26d9050801f005c00082df09aa2894007822f043a0d7c4e0400f802e20540b589c10e6e13c2000c2df09aa000423c800d8fba005c213800f1e46215c0368047046a1c8410086d5094a448c7058f57003a030400686b080db005c42b8f231026205417582ed0512256439082010b75003e00b8a5b0e421acc8b98cc9001e083440b8f130d0a2e2c8918855070e196c116400f8e4205aa000c47905be0b8c036800110ae3c8c023881700de40ac6e6812d0b6a003a023c8110d72011a037c01717e60b5c6e64001802e109c171806d0dea0b7c26a80012056436c4e08a032082205c59083511f2606fc0e3885f09ba0de41e38e0a8003005c8368675149201bc4ad80371e3e205c000842b1f82119407085de80db0b7c26a82db045d011e35b804700d908be00b8ddf13b239648b98c83061236e460e90a121aa030c35b8d65122608bc1378b4085c70b7c40a82e905ce0bac17682e305ea3c8c42b895920c10bd600b8a15003e))))) (q (q (q (ReplayFast.packedGroup 6 0x6fe00b8a3e8363005c52e41ab802e296a0cac017146505f600b8a48827b005c1f64101802e295a07dc0170f51026e00b89d8811b005c50a40098f3213d2000c0170012000452b804520e2418c26d8069907a18a4412404b8cf601a201ec09b0661002600b800114ae02344f44001802e01140048c610002296c52c811d19d20b0c78c4001802e01140048a6318c21acc7d68cc900023c24732836506d62b3c01e8ed314ba37b441f834504620ff408083b90356250c83c403d9e4634bc46c4001802e00240228a6319921acc7d68c61084e00f47698a5d107a20fc59b868506ca0cd445c88e500020e044b682e7134e205c07d84628003005c022800914c61acc7d68cc9000216c4630803d1da620f434283330cfe319c52e8345107e427c78c821d027a10142cb403d94c63c8c69783930d0a3642004c045001200f44f5801714b628841dd84a51052197c4ae8f231cca0ffc6828dd1225a26f201ec0090002005c39086b3007a27bc4ef8d0f1cca252c1c9403d802e1f740d88a2502fa1c8466486b31f5a39941b288b906d6012c1dc8195052a07147378309007a1164570417d8e4233243598fad1cca0de444185b102fa0edc0e38f13194a3ca41768dfd16d505f63908cc90d663eb47328379046e24b453a806c82d7005c8878abe801300240b5817d03631c843598d0f1a5e0e4c3428c4a82fb05ac022800902fa05fe32f8dcc82fb1c843598d0f07261a14740883c82d7002402289eb023a284449d82c28013005c0228a5b001205ac0b6cc7d058505ae00b8a5b142a05ac27d8abe82d7005c52d87210d66332466a821d064a057600b8a5b1f5a0dac567833511d6226c0a9cc7d03622f0209ec01714b61acc6bf8817142a0b9c50183751e6e07a444d8e228267005c7c48a488013005c0228a5b0e421acc4f784270fba00042d889d91cb243240fe8fb30a6e002419741318e42332448b86b31a1e04c45c58401125214240fc41318e421acc7d68cc9072601c41df88bf1a8220a206ec0dd076a246a06ecc3f0e421acc7d6891711b2170c18c409d88c22c32004c01714b6309c3c28e6f0762116404e8008808b003406e8131011a00040068045026204cc10e8a7d0e5e1e3461c811d1f2a209c1e1813d094a1a4c1918237140e285c45f801f05a227d43f886a10d4d04f63c6882707863e543978a7d043a16c426a874f0bf6258c2528323054e08dc11688bf11aa0b4466787f10fd606fc35087b30d7a21043538b3102de27e442685e08267005c006804502623b947ca80dd0fba00048558dcd1a5e197402888eb02660a1c11d413394f21112098c04501ba047e00b8a570fba41344bd898f17d22b6c14d855b05f205cc4d040dd808a003406e84ef1f2a039c11b864b0cf6319c67186bd0fc2324208ac5a30fdd03c6505801f13f1039e3c980e58ca6209206ec0b90089033e2028905108102e600b8a57131e2fa431680b8809f221c40b4047802e2fa401286771dd901160228047009e0b0c24e84b2815b440c08e81308147058c50240999d0a285a027c04f043a0114023800d00cf0b0c02cc017144a285488782e9074a317c5aa85e904c20a5c4b888b90495013e00b8045001a039c023804d008a000400686f50b6202b426d804f155a04ec41383bb05ca2722027c963009e29ec4128a1b0cba0162022c047001a033c0338047001a028c078804509b6000455685d520321d342d88f23094a34bc06e82e71a4e0d4411683650d0620f43d98f1718f60264489881710f6117407286d8808b40642138963023a3c8c26d8827078612941168045023e27e402c89f4808b258c08e84db104e0f0c80c822d043a109c26a8045022a047e69383510ac60d94341883d0ac218141618a0a822b407c4d68841006e39e443f40a3802e00340238067043a000452e9019140604540518aad14661cd41a88d270dea047c00b90db0db61b6455d82d3037e11cc23e83791162232412b84ae823f101426f8b1d043e08ca051c017008e019c0068a5d022a4064501811f14661cd400b8d270baa05f41a88405163a028c1b28abb0f0a2f14116411f955a000208ac0172032280c8368c4902f9042e00b8a49140627046868b69197903c608e80ef8586284a072c735058610da06ec2c32289019e023800d00ce033e00b8a57011b04740464067802e003403390e714ba0b944eb406783fa011c0068067015a0004556813b0002136c4128645019e1b8436d846f102635ac18640cf85863042056c01703fa011c0be409d802e109c01e88bd138200e44c382711d6d019e00686f5000216c44b1806709b6013c39a84a500b20b944e740598e6a209c41281491e4608b4153867f1b4200f402c86db17da0c3202ccb53162e0a8c0df884d015a3f0443f404f92c6209c41281491e46016439b89cf009e129411688dd013a1b7c40886b71c4d02760df86c905fe213440b405992c6209c41281491e4601644e781c51f3a236c6674059904e20940a48f23009e1b8436c81bf05fe204435b84a5162e2d4c7e08059054621fa027c1490a6a0a9c33f88d517ca013a033c01712c607f40068e59149241b441e80371082019c35a90c880cf109c3c287c9065e20541738066809b0b0c1f44047801a01340788047009a29540068017203227f452b84db002e295c277882511ea0d4472f865320a6) (q (ReplayFast.packedGroup 6 0xc9439988f501d608dc45d8013223e282c66e8187108200dc0f48b8b02de39d467686ae80271d143218f850ace03d42688cc10be2371c00985c70161040e0018139000211e416e874500960b0c0b189dd1d1244240814163a212001209cc2dd0002000c4c58053085a0384679813500021d1402582c3020700144ee89db19aa29fc74c87331749001608e802713e1000e00280030206058c0fe860d02da084c0d58139038d05b6306865902da0cba081c00303fa109c1de8005000607f414d860d084e196436a82d9020607dc22541039a5e08f44ea814f137a03040818ba6847b19644148301084e0c2c3bf823c861718341e74023804626a216cc1fd138e008c773429b884e074e51d8023139901662ce82c280071f74002800300b211e40b1816d0356071c1c0813982720b0a0b6c6590daa448c4148e0b04ee05b44b489de82db19644148e0b22460e047d583011442431c35d87c518fa074a0b1c9e3037e058c50c4059843a05ac0a880590cb223da0a8c151037d000e001800507a200043a9816d0c1a0b741ef423d8cb220a43068e0b22460c0418586bb0f8a2afc0e9cac1004e074c4b6859f11ce0a6c5e54003884e001400181cb047a278c35181c4847b2984174811d035605f413881bf12de20f437d8bf28397282404685411415000e213800500021b1400189e3038a27ac4ee86590c1a1b542258e990f121a0c74480ed8b862afa001c427043a03b408e81ab049606fc35d860d012633543e78abf14fe0574038833306d608bc39488a5111e219c001819481db282411a808d220a284489186bb004e061c34181d310522afc0c588dd06ca0c04394829f201a205a001c21d09aa00fc17485d5043a0c940368b21071230741d680ed0006072a0e9cd2f0e660f8a013cd2f05b100160138005029604cc0e9816313d5074e7c4816313c9001600281fd004e08f40008a7303a605b60b681aa83a70b0c33d864b107a3a040e9907b0c2e448a11ec08d093a281450889c70e5620a432f88271d521a3a013c23d004e04ca1a6cf89139d009e00281fd047a258c1ba83cf069a276c4f589e513863a04013434d800a07f411e896306ea0d341e7c427064a07721bad11f185908f600281fd00020dd40e289eb138627743958a731d0208f435d863886eb109c00281fd06ea0ef60d5802301350dd6000842702a629cc11e834d82da0c2e69789ff05b323d439983bd045909a60118a2e847b109c1928cf303bb0b0c075c67b0c9603ac57d41539422033601189c6800b03341a780cd026603340028163029504ce09981aa819b00140fa800103ba03344f089eb13be1ca40498ea91cca01c419a88ad11d605ac11e89eb012608741928e810d76054a0b5c9df038a277424e816511ed0336000800503ea077406681ab038e06543948ea91cca05ac11e81ab043a0c9435d815c819b001406680ad815a08f67b181f78cf60b0a066c001000a07d40ee811d014607dc24d8493003a1d4c6508f7b01e60b6403180cd170107de3a986eb003b1de400e41dd8ea6126430f8d7b101e1eac0ee8e6b00c62be411e8f04800b00141a7800513d6071416e80010ea607dc4ed826913c21ca430b804b012602246938071066a22d4475830b07023a0435d8bc115c21ccc255851317961dbc3c58f2e861743e44ee426987ce00020fbc1c500020d4c4ee80a19d12024c66a87cf06f23a643998236800b0f740d5813307ba06ac000834d03da0b9c55f8405081a102c1f381950e52092c35d82d318ce1c0440b81f700e20cd400280a1116a23ac5e5830b04d23cba1a6c2dd0ea60dd41a9808d079e124c24c8cd100860fcc8c38dbf049e2bec26286e9067a17dc1a68cb4879f0c940d5821d0d7633543e7815d0e520f3c30f819487c3191461d43dd87c200043a983dd07ca0b741f443ed89c6139c03143e999e60f7a1f0c00107ba0f941f3875305ba0f821f3c75320dd0f9608e8c9d142227c4619883d01263484399868507860f8e47a822c87bb0b74000875307ba0d4c1f0c96307bd0f3e3a9896b0c1d0d4e20883750ea6259c1a98b2f0c4e34c43d583cf193e339c1d043df80960b0a1eec11d07ba1d4c5088729140e30cc5a9906f14150f761928427023a28441e3c09303172afc625818b17810f0e47d886906c90ef669381d3107a20fc341863c877335542949030802f005c25143b1802e1a021d2c017232504a600b8128866f005c19b4399802e15f21b0c0170a3d0d7e00b852086bb005c4ad4351802e159208bc017022d0d2e00b8d288677005c78c4243802e090a197c01715290ca600b897a864f005c7254323802e12d218ac01720f10c4600b8b5a861b005c81c4309802e42ba183c0171d4d0c0e00b900a85ff005c84342fd802e3c2217cc0170a650bd600b916a85db005c33a42eb802e3782172c01722e10b8e00b90da85bf005c2ab42d7802e2cda15dc01722610ae600b90fc855f005c82f42a7802e325a151c017217d0a6600b8fd0852f005c8474295802e4012148c0171bd10a2600b8afc84ff005c62d427d802e385a138c01720d9096600b827c8497005c44d423b802e413211ac017172508ce00b90aa8463005c21a422f802e13ea10fc017221d084e00b909e841b005c6ef41fb802e1eba0fcc017108d07d600b884883db005c50141c7802e28920e2c01713dd) (ReplayFast.packedGroup 6 0x17da05fc003006202fc1a48c89003e11040898233023a0ec485d89ed0cba29e42428ada817f08740188003084e011423380df13da276c6938a791eea0d9445c80bf13c2162439d8e4500a102fe0018d27135611d44f6805302de278c40a82f105e61b5405f879512ad037e018804501be040c0f8cf751cbe07767ca8d2f034f29e41bc8e95046d05be0298ac50aa207a43d98331107a03642d34103823a00c4233842713e207744d640df8062011423380278006009a03ac22f15bd014688882d10fdd00f63488dd68063000c01e81c5035601b40d8805103da01d404d82e706ce07c41fa80df01b63084049803111c501d601e805103da090c0368427043a000c0d581b1038a0d9c3928323061205bc610840d0816024c337867f06d61a944338ac3007e040c03a405180a2000c01e8323042603be63382c280a30874192803d038a01b41b38001000606c40d58427064605bc6108c67032a09c411e8151034d00f602880ef1912000c10389eb13b626ac4f689c3184219240f886850d062044409803c840f01440778427040e32240fe820900761c943dd8c2115be0b9c3428683081634841bc8f9502f608da103cc890006296450089d7137e180c173839d03e20cc406d80df072a1cac479840b11c60d9419c80311cd20552028c21d01de3224001842700a2391c53489eb13b611d44d589ed16a620f456f840d08161a0c1b2836b10c62b0c32b866f007e01d435281038656043a028c21d01de109c08183811a5e081c7ca8a79022a27fc7ba8d2700a1045639287bb15be09940bd840b0229081e00180ef004f009c500410380060874081811d1422284c39287bb011234bc7ca817b022903be00180ef13d6148c4f640ef81de07f412782670006109c192820700771eec5a9803a84cf1754077824f03fa0c94213803b1dce26f40eec61b03b900ee39287bb15be20f434286831f2a34bc0bd803b12d9093e0fe8003064a109c30180eb009b000c02640ef800603bc29f8367137e41644de87bb049e25d4089424f98ce08f2077c21d01de093c00190a91f2a109c08e83251a5e081c132ca790e4a1eec610817b16a61a1432b823712da237c14f8074849f03bc0008325084e148c4de861b023a03ac11e8a1081df0c9400184270c06047407580ee847b10441dc8cd1098a13a426481231b4a297a104c9ff13aa0b9c7ba8d21073a349c53c80519d2a374201dc0511c420a7c472803a840f41a46c84115846e252408a41f7861206aa0c5c271069505be0d5800303621c9418383090cde0d2a025d0a9107a419c32b83f68007000c13580030096322480c85b88097012c1a7804b00060d9c4db8f89137905ae08e81ca82a3061c30f85ef0a520e2a025c00304d605ac2dc875305ba05440b781c508ea012a0b7c151000609ac2dc82dd02d61d4c1b3806d02de11e4025415180060d24644816b0b7209ac16e82090ea6062c4f581f702a2010c3128207071617bc2f880f5219905460018c8904d616e4161834905ba08240c3815101ea03cc09184e90b150826101902882a305441c585f683ef000c13585b905ba1d4c1a483e70086278412787291c01062e16183510005061e25f84c3230e33420b7c0030b7209ac644835306a105ae001826b084e3224192816b13d20714736835513d6343c049818b02db3a2466a839282d7000c1b389bb00da26f4359872109b60ac20a8c26b191225dc165876b13b904a63a8861f016e12646bd815b0a16164c1af4123897e33aa048c6790121046e1058a6d196632141a3410393e204744ed40e593d63d1c55f40c381ea10741a040c181820c9401640c1942e27244f98729190d02ee4128829076a1f3c34740b58d761a3c034409f8412405a033c40f1f8204342e18de6805b285c39483c6800b1cac39489ca8007001403380030cf6027c0e281c7037e183401686472246030c05d8ef117be382c08d889317b5027e33d864b08f204e46378c2b013e278a001c0010006014c4c58067000a07d43a2867b016a071c7d8883d03da1ecc88a8c37151e44d205ac0010006014c4c58067000a07d43a280b516f216540608ce30ef2193c81940b58c96258c09c8ce318de02d44f240c18e8a262c2168b79130613cc008899d04ca00ac650406780ce030409140e191ee05ac32c815080cf087400287dd0182019c0e240c1800a0b0c0b5811d0145004e0a780e50459001600281c5002603840df802d018201b2070c005002619ec00080030e8a014c0ca861715f620f43d980e101361d04081917702f9040e029809b032a1d145bc8cb1226a3704253879f22ea1bc42378c7100d903861f9805313161d14070822f079a042c4c5842d00ba1d1478b8c7b0a61004e00280010006004c0918745020606fc094816384ce05f2094c4dd221207b2009c0050006004c091c1fd0205004e000805313161d1421680e109c607b4009817d16da040e161808c80272de44c1838b0022048c1c882c308d62dcc0464005884e004c0028479027100161618013020607f4213800100061d1448c9105141208d436a81cb02721de400283370c8603d457440138206000400187451316014c00983cd0586338c3bc80830c4e37cc5bc86551b8206cc09441398c9619ec89181870895004e0008003020607f45f18053084e1d143ee89c71232281c6978741000a))) (q (ReplayFast.packedGroup 6 0xbec000c01f04d60002001d13703c50006000800d1386000c00089ed003e277c0e2880b1c8a300a006c0030002007c01d800d0042279402f801f000200ec88a87b30fbe0b0c02d402180760004001801f001a1d244f689df226e07140108f47107e24a463f87b3216e104c63d8ff302c2069a010c0010076007c88a80350f66016a000c021000606c4047873d013600940df801f04d6009c0be828905da071c000805103da02648954051807601a4028408f8042007c013817d038e023c5af81ec81330fec01d86f51ed644dc42c8fa906d5023e1928021004a06fc00f826b0006009c0be828905da06c40e3800100761bd465b8f6b226e01441b58379111a2b3c034809b059236bc04784710072026411b81cf0b0a311204cccb7076e070479380a4811f007c135800100420094013817d037e000c02881b1038e0e0404782c280d3046c88a4027804e000c01081b1007601a439d809d032901a6010802703da007c0e383fd05ce00ec01281bf000606c413580011be23ed472f883f10b21ecc35e81e90aa208dc38d819508f61614253861109c1009e00f826b000601a40108025037e06c401d8001004e0a3c0ca4069803e0084135800105860142012c021004a07b400f8003036230d40e34025803e09ac010800100d205f400181b100a2009416140698076014c0ca80030362007c0e38051006a026c193903480a3007c0e3803b011a084c48f8c5e806b44545368cb300690086028802107762b52028c2c300420eec001811d1ca6209a010c01f0042007c13580010076000c51180510e76285c0298a190e7a2724034911514da40ac2538a1b228226c42cd85e31642036424e8cb31769014600f800314460144051825f1745014600f80210006007c511826b1f2a01a469080a301ce08dc000803b00a604745028051102202a450d80990fbe3f0435e40a9803e09ac0018001064a288c05180e70076381409f883f107a272468a8ff102e60afc43f40a3803e152a034c01f05d2281440980518586000c00f8a231c0a1df4034403f9442148c511402d805a288201dc01f007600fc056801f00060bfc0fb403f803e039201dc03b069e00ec07080a9000619ca01dc01f04d6000c0518479007e00ec0e281c7060606c419181bf1cca44dc7958c0309162dac25c403b843a007c001847900a20e045eb872b0076277c4f689e303de063404982c70bae2b7a01dc01f06fe09ac19280bf20a23e543dd8adf18421e4c1f9833f03d20d1438288131a4221b489b803a807f11e400f826b0006034c0e281c703560c0c0d88323037e01b4732913701260c245d8872509160d942408863129a00fa069c01f000601441c08bd701a629a44ef89ed1c8e278c4d58f5d02f644dc2ed40d3817e2b7c61081731f2a34bc08a913703b9028e00f8003014606ac0d8832315be319c161821e8147007c1358001000603dc0fe80d3014627844ef89ed138618644d540a3803e038c07780a281a7007c6bd80b702b62fac06987d881ef007c1358001000619ac07b89e113d632ac4f640f7803e09ac000866b043a0c9408e80e3107e20f40b9801f1a5e03dc7ca81dd226e099451040f799e6007c135800314b2288c2bf8ea91f02066a071c0031af90386001818a817f007c0018a231f5628f2054c003148e007c7ca8a1b1a5e44dc73281a680a3007c001805104fe06aa028c01f04d60382026c409063101163ca82c5104e09cc4c340319716079a00fc031009a3224022801f03da000c0d881c5084e01444b1817d04e232e453c8f75107a0dac3d98ac3015206540978da106c613940718cef021616a43a48279013502a60be86f509aa014c0df835d11fe44aa028c003003e071402681ed05ce00c4644804503621bd421385d5048601b453c8f751a4e0dac1b28ac3117202740ca83070e7637ec243809b00a21ecc08c81e907ea0cb40828657025d02760368c89008a07140f682e700a605bc0df82131bca0b0a026c003003e01b40188243064a06c42138a79009a05f4138803702ae084c0fe809d05850136001801f036207140368a7900620d9c02282430dea1754233809b0e7a009c0ca8307007202a46fd88e5066a1a1410b40278aa235bc06f401f806201340138c89003e279480085b8803f009c64480310ed6007c1a84027809a258c0018031084e011401389ed1bea279465d80370a82278c02989e10e7604bc5c581a70f2a209c137882a804f01340188427017e258c02280f700a6009c7ca8a79040e07c480f89f5006e21aa07bc00301ee365a05fc031000601340228963023a02fc192842701d6040c115811302d5081e4d989b70cfe0e9a0b5c9bf1462275c8338a470072210401b86011cf225b2081c42700a60b0c0b540f783e203c64fc854113ed02fe1929115133e03c2026c0bf0b7202fc0fe8003006201344f689dd13861cf453c89ab01ee27842c480390e2a361c260886b0d0a069a07bc0450aa21ecc077404d817e000c07b822b009a081c0f88a791f2a26b44e2810313e9081e013804d81ee33cc0268325000602fc11581fd084e03ac089c2c314f23e544d789c7140e040e2c48d8703ba1a14435404d817e109c09c804c81ef00c402280bf000607e402987470aa2131c3d98717107e20f415a83f30cee037c1bd8607051a2ba40bb80f681bf131c3a38bef1132) (q (ReplayFast.packedGroup 6 0x160028057004d001602b802118fa001402b82bd000a015c03a8adf041d01d629181b51445007e4ca8000800b015c0108005003d003e4998000800b015c0108005001e023c394872b013a02b40508a9d00e902b64e68d2b139102862588000813b000411a8421138d023e02b8021000a057c047894f1432196405d408f940a28247548fa10d1d01d602b80210e5241ec41f400580ae0084002801fa2062afa002c001001e266402b80050f8a449a002c00f003e1c748378004803f015c007801f04321f1435d8ae117822afc7d68a9d02e60a7c39984ab066a01c41b288eb116a2f2c28981a90ede1e2c0a78e8904ad015e1b080570356003c0478323036201d441e8adf07e608bc04cc1f901c209c203ac057011e06c40d5800f00ea00040fc832300ba264441e8271013a028c3af80ac811f003c02b808d000206ac114809b0e5636a40f681ab049620fc0478bc080cf026405b405780ae019c6c890690a46419a033c36100ae019c0508001001e08a40718105017e04ac7b8872b0df2137c4e24105800208a405b812b1ee21cac73e41038002126c24986e7011103de00087ab0ae9034e41f8e990b85028602b80d301423dc2077c54d0846174a069c00f00ae019c21380b701a6150432c80bb148902fe3a88621008216ac00080410ea20dc41ec89911aee12342858901017e1baa069ca3519b62d4a05bc00106e2356c3d589910936139c634841e80af0d8405b871d00ce003c06990d120de000453384790cb220a489183a31c16015c1ab80a7814e275a069c001016e1c74033800f0452038c066906f08f2034c21d8cd50cb220a470588cf01db0ecc072c22d090a1602071c005145e1d044ea40e180020dc402e899100c2190457b80f51752337c0ef8ce4816f0d8405b40d39476128423440b7816e019c06980e10c6635f416f897518b1038600087611b220fcc203864103d209ec832405d80020dc402e83db1bde3ddc17040d3816e019c00780d3014228ec5c289ff1d12335436a868305de3d841b2814e81bb0c6c00040d3800208a41b880cd01a628bc51d89d50cb220a41d18f3b063602cc0dc83f11379034e00083710452034c04b8a6f09221364635846c81a700043e78991026a02ec3e28c4b157e3a64347852b070a209a066c00106e208a43a88f6f008229bc24684bf02463a5c375850509d20f6405fc80108bd02de1b0800f00ce007c05089bd145e02dc52c8b271d8a29e413d886a816f019c00780a119aa3a2404c8b8513fe1a0c17784051ec23a8c3998dd08143028403340ad80020dc46ad8f6f132229bc76a84e715ca13642f58da481530274052c5f50ec10276000837703be0c7c84a84e71086156204cc00104520dc46ad87ab1322126c27385d321be075a033c00f1422019c2918a12811301e486740678002109c50880358452033200fc001093235ec05b80a307c22622007c01f001e009e044808c801f007c013801f001e008650880a91441003e00f800f0d661c84687872d004205b45058a05212228247d08cb70bfe0432010c7210d66343c0b685b1003e1c843598fad0e5a343c48b800f1416281401a8cb706d60e4c46a83bf1052051c4578143135e182408884150446088436e8fd7059d007e0078133003e003c04e8f71001e18fa00fc01f001e290c8388b52803f003c00f8021148a026451d88cb0bfe166c5668c3f00cd02660008a4501323c8403e8525073641a45a98cbb187e00f401b87c91ba102661c180008043008400fc00106e23254508400f801e007c052408b801a3eec0d68fb8804f294c29e8abe803f0034013800f0356023408081bf0f9e33540498379003e071c10f822718ae21441d4401f83560264080400f804e007c23c8027001e1c845088a3b187e1b5432c8e8919aa382c2528237045a1b4436986c706f2127c2dd883f102a215414e82a1035d00260048a54803f009c045801f14a6421405d401f804e022c00f8bd51475022e11a8c77141d02260e3824b18bd016e08f81b0804f009c052805b01123c840458a5313a636a44fe408b987e007c4ff8b85094a3a2466a82ef1ec21a0c0454089867628444f889c7141e1f74044893f094a349c04988d906ca197c4768829028205144d7861b082a0c3a052c1ab045e2afa02dc21d00b6029401a40a98756059458240a58756009c2139103160a24a468b842f08622dd429c823710f9016e013809d004a016c05287f913f9029606e867b1709016e000805b21f601f4051c4e71e0d016e0008377004e016c15b409d942227c450786b30e42343c7d68d2702fe2362013c0270356023408086b30e423eb46648cd506f201b404e88b712ca24b453a409d835604040e380998496388c41f808f83d20fcc1824027811e009c79088751422283c4d78cc9122e135c0498e65032e186c498836502a9023e013802500d3054c01dc0011e420dc426d90631b9a016c4138a53076a0ecc7d6865d01d9009e10e803b004e43ec028c051004a017e000837300fa149426d906300b6209c52983b507663eb4076405b96ca0002028c00106e62d945074027843a009c012803b90ea00d619d8a11141e1f7409840278002187c1b9807d1ab6061c0a88495157a17bc68f80f50a3615a46a98645026e140c28081f9048a2e7c41440259442287c50280218e42007e61f816c801b) (ReplayFast.packedGroup 6 0x4463bc864510460434172840514fe0bbc83b410d80021d1437590e50ffa04140868f3b029a0e442b9869d030a0f22086c0010e8a1bac1ec8b990922111c3e88033121d0416000837116f23e1433340fd800609045048235119e1e2c0068829035a170207dc0010e8a450a072c005000601fc1b0809d8002262c1ec87450236018c0688ec11f4a138c2e985cf0926049c31180b116f217ac315407f89b6000c03f90c5013a308c5e68e28813b01fc04e80a081bf00041b8834315ee17dc20c8b60819701f4000409d813a01fc00184db104a191485d83a3000a107c237905b0cfe2c5c21483f31eb2032a04ec07f00064314213802121760e8c07e807f09b6000c86288250c8a109c01090bb0746001404e80df1c0d0276000901b150a424c79d807d03a20d6203fc00300fe027426d882701ca0eac50b8a1f18f22862072ca0f0d6a184a04ec07f09b6000c07288271b9a027472a86451a7211bc20f409d813a0eac08640e580fe175407d84db000620944138149020a345c1d98a1f094a0392082ccf3140a281c50789c7135e041426b8e650e6600e4192822d11120da207dc07f09b6000c07d809d1a2e043650b8735143d03ee00080050e9a01fc26d88251b16041426d80fb104d04165028a0f0fc6330c26b865d0f9624c2072c2d319aa039203fc07f000604ec26d8427104e00841d180fd8196136c07dc8250766052406f89fd175a349c3e487cb0cba414a06fc3b302921ad44968cd505a608b4069c8fb01a5032e000813b06e2424c79d81b901662a4451689d307e226ea010c4db1b9a209c0a48a0f0d6a24b4010407f8002000c021800506ee1d3416e80d5207e09440f481b9000601fc04e84df059902765038735141d01fe03f84df152227f203fca91141d013e3258cac807b06f40274003800a01fc029809d007a032c1528105000a01fc029809d007a032c15282930cc6000c75886770c8a1d1c07d80df054e0e4207dc0cb000a01fc029809d007a0a9414986630006209c0a08c2281bf00043bc82970dda125c24681e103b2049c03140cb800a01fc01e809d0e8e131c83f85510aee037c08f4003800a01fc029809d14260444001407f813a00f403f911900fe047401e807f013a001443c86771eb5000e01e8a051412282c8488a8d000501fe03f809d007a38d4853815f0f1a096203fc09d007a001408c8e350c8a136c219800521ce347c143846f0b0d00f6000803d0ef20274213800500fe03ec14a845701fa209c1d18825021a181c065410d8b5a000207ec00101f6115c3a382950ef20dc44bf855313220a9c827882707463cec8568041229e0f22065c23521a6048c085407f807a0274002805301f500f604e8005007a11e403f80bb0b3a19446e685bb08de13e205dc12f141101fe000803d084e027400280bb021a1d1c22b84f90dda125c24681e103b2018c06581270162181c07e807f042a2baa086c09d023a043205dc001000a0dc40988001000a027401e812d06e2136c6e690bb0292046405d83b3026e05061d9813f82921edc5f48adb070a14aa09bca55147a426c2c38d93198a0bdc4ac41198e9e0462096c1f901421d1c7c280e08143373485d82bb210a096433e8f8a807b0d84002805309b6027421380a1025a00f42e4872f03aa283a096c0010c3e34dc4198224814300040028053013a0dc409686c10266430485d807907461afc84984e9014104ce0008a8500fa12ec24a858d09ce1532096c00106e2356c43c80a3090607e46a983d9047e4252086c2bb025a042a01ec5c9026620944138149007a26bc88f89f11416283c2528cef1022008201ec10d164e3b1401e81a68267303c3c681d482631d1c13684f8825f230c51e411b9f6e0002088d1591411041612f865107ad02ee00089c7141e1cdc5b2409d800200143a580bb020a440c04e812f02be04443bc811b18a63edc74b846f00c608c409a8cc3163a0eac0a7901f04c20f0a097c09d017604140028aa30aa2047e3d987e282370444661887502d1044688f8cc2820b000405d81f5000a1d2c04e810502be1de4551852f18a63edc81984eb224e1ecc89a4105813a02ec0fa80050e96131c551815f14da1de41558bce813b02ec00287dd09aa014c5568963013a440426d88270292044468b83b302d20412088ca05223e283c26b8105a24e197408840bb800a1d2c21380bb023611e408f8105021603c409182ef21a604ac7c988fb04b904b608681238a1a03c208fc0010176001408d874b098e04742a8845716f23a5c38b85711abe0f6438587f30fee0eba08ec0051b9a08d426e812c8237045408d9109017d046e00081150c421d2c1b88553023201042018c3c8233362c000403380660f2208ac0010e960dc42a984c72056044e0008b790c5502ee002874b00a602ec5568963020a042c086850d000a014c05d8aad12c61d2c082810b0fba13544fe901f187e04ac2528e89022300dc3e48938821b290c4fc83c5187e33542528e89080a3d8411b8598821726b45b689b6820b26bc88f89f1141620f46028cbd0f66129c5b389528177014c2ee80ad80021d2c1b8855300a6362c849844301430794140845e813b00145568053135e26ec4db803d187e12947448ba516a502462ce8c08811f3cb400040759332000202bd03d0001009e04889b6804300345078d0f1279)))) (q (q (ReplayFast.packedGroup 6 0x33540564035800600d46ac84790bf2000c679800106921d5c03e8593092a0f4c68f85d10c8a2ebc21e4035802e33cc01a80490ea241bc23c40498006186c1a48cf3009213542ea8c15137a26a433d864b0d661cb4780804d15f60cd41b5863111ca205c1cb88868093000423c80a31ab60f6484a80630502117c2628c8a806b00042fc8757030e11e403e8593092a140200bc0011422109c01a8a11084e283c3908020800b000489f807b01a5000e0018017036200140354047800214bc5b8807e800b000c00b81b1000a087c56d40058092000c00b81b1008e0014000852f168a01fe000837115ee190406c81e9061a1ec41cc40498006005c0d880b9009101ce000837304162cac80e8043055203ca023c003002e06c4023806b845e2b6a023c005008e014c001801703620c9c41e8adb07e6026410f40478092000c00b808d008e06fc2ce810103620b8c1948adb071a205a023c0050092000c00b804703610126001805b002f0d840018005002e01cc046804903da08bc28782ef01f6027404d81bf163a29fc7b08f9f09be369c199837903d6225c42f806b0eda205a024c001000a005c03980030e8a0234297807f038e022462f87b30e2644d40f4804903720e62044c0010e8a046c4c5806301a2138c2e98493011208447608b971f9e06da03fc745013a06fc082816280e7001400b8003011a01cc0e3821f00fe2c340be8f250aa101fe001808d000a005c039807f03da0bbc10f838e80ff014c0df8745010e058c26384d110c901ce0018017000a023403981ed16da29fc25b817c80e703ec0298115017d005e001808d002e071c0808073032a1cd410f8b1d0202399411382e309a61fd405640738006005c0e3808d000a317c5aa87b31c7209c201bc2711081005e001808d000a005c0df803700e604041e0819480e704040df81950c221cd417a807300fe13740f64073820205f41388073162d01fe0ca807f01ea01b4021862501aa026c63884a70cc213142f740378006005c0468005037e040401b81ed09ba080201bc42702021f7419282e3022a05f413880e8802f109c001808d000a005c0ca80b115f600dc00681010e6a2c7441f87dd0dea335458b82e3229223ec3e586db08fa11cc44f8071066a0de445688eb00da12bc12982550672072420d8107034a07fa058c00107e608bc7ac83710c822bdc10880d9128e02cc18640378006023466a803703da08bc1778a7f1b4e2c747b0876517ee01aa01bc001000602340808017032a335430b84270fba00143c2878705a6406404d80ad016205f41388b17006e0fcc19c864103d2041c03640b1811a01fc03680d90072064c08740ad845a170c2c0407f85960e2c06f40178002000c00280170ef201ec03f8afb006608ba03fc003020208342d8808d000a335401981ed045e0bbc5b68da700da2c746c98f611a72036c22e83330b5d00ce000874b06e22ab405686c100820f6404384430a7600ca00bc003011a00141b0801703da312433b887904e1005e000874b06e22ab409980ad0d82010486083d90a7601e2001c0b1000601fc05d8651002e0a9203fc0b100fe02c40018017054a1e247298823052610ec87f83f9085e09840cc8430800702c4001807f802e057a001c00100fe000c00287450236005c3bc913f01cb07d46d1899281a70004297913f18ca0a542a4804300c60a141458c4281630d8406980b1002e000c61187b7114e38a2069c0b1002e0a944118e53002e059487f40b18002001403f80030e8a046c4c5806301a2138c2e98493011207647608fc91be5022609380b10a3a0e442b985ed030a426202ec0010e92450a00bc0170006022402e8779104a08d431d82590e761edc5f48adb09fe1554204835680bb005c044805d01a6209411a8259132e0b92069c05d002e022421487891ca61d0c66a8e890d0603b202ec01700fe0014044800103f201744c8806106e244fc04b874307463cec1708ebf19be05e48568af681130224213807f000a033e60d813881130004001801700fe00147d2822b084e033c41288270746052407280890dca424c21486850cba1a0c06983b304de284c4158a0681a700340694089800200340728017000601fc00280cf104a209c0a483a30c8a109c04481d90de2424c2a481fb020610a2044c00101e2152424986e9011103c60008fa501e2174c20f801b00f10396000800d002e000c03f8005019e209441381490746191421380e501fa076486f8ec12126126c068842900c6040e342865d0d06098c069c22d01a624f207ec1030ba603f420f40cf80021de4072810d03b2437c24d90cf155e429421490b10cfe045c0678e52821b00043bc81030de6078407884290cfe045c07e83ed0ba503f60008079131213644ce40f1800207e41b8805d1322139c22885d30a2a01e2072c00103f23e9437686270aea076403c812700ba138c05885cf0c4617ac6af4091944e1d044e640298ef2024200bc36101ca005c412807f0006001411a802905ca137c5718a7e8053000441383a30e8a0dc408280650872434c58c87fe802f0394002800300fe1d1421387790dd611bc07e811110520ed4032801701e204ac0a784051b4e0bbc3b2889100d5005e00080650e8a1bac87287fd01f62de4315801b0052370400b83a509a20e42032c0010e8a046c1b880650219) (q (ReplayFast.packedGroup 6 0x27a074c651104a16743288003070220a42dd8277011714dc045407799ce01da02cc0590b7d029e2918a44804b009405340e189ce138c04e803700c50006297800081bf0d6400040db8a2e000206ccf7700010356142800081a7310c00040c7818e0002068c6410001033622f800081932dbc00040c584ea0002005c00b000102fe4c8800081773cec00040b79d820002058c21b000102b66bb80008157424c000400d801a032203dc07b000102a689f8000814b031400040a387aa0002050c4530001027e006893c813b1f5400040999fea000204bc0970001023671f800081032bfc000407f9d22000203ecadd000101e6632800080ef2d34000407395ee0002035c3710001017e068800080b700340e6405186420002025c31d000101261e58000806f0784000403583b20002019c1df000100b600183810059008662a8a18802f27343958a3a8023000c1c08269139500261618003800600242d980010012004400183491fa6005c0ef8e7f1eee14bc0ac804d027a0a0c010804321a2380412340218002000c0048fd30962005e000800300123f4c008801704163fd459581191a9e24240c180731a32133c38d401785fa0db418a40098022000c0048017004200ec4618b270efa345409f8ba2804b1c947f44021800626bc1b789c6802f26fc1b789d68013002402e8017004200442148003203e447c1ad810a8043005c2138003004a02242b78011094a431401084291d1230fc66a86830159009600b80090022000c04485fb0141005e000800900223fd480d83f3108220fc3d9801715b6419a00bd007205d0026008800300122e5433f801713f20d6c4db40178022000c0048089004a00cc00b801100060024044802500662e5433d821d084e02a40f98a12806700043aa9142804b0a641ad83148013004410e8427001243440128d7d0095009600080251eee0f6473f81df001200440fc8003069214a40358081214600cc31280e117520fcc579403380d60d8427384bb07160e42012c00d00020024679801121a2010c10e842706761d64126802505d6012c311867f0646112c2a086450522114403e40258002010c3ac824d084e33cc86880250a5201ac1c580330c4a01448bd403380be016a004c00109620044004867305d500260088427062a186c53180250676335426a8325043a1754294806b0a9e0544148827d0f9e0cd41bc88e5001204040d8832305ae1acc666915b02e21b72004ccd51d121b541ab8008804b19ec09c834a802f029415c4011804a01dc01280031ab2005c07d8003069200cc0088025009200dc3118035000203ec26d8ce30196139c2284037845e00da024c01701f600940018349011201240018025011200d616d80348093000401980fb00f6136c03e80010b26125467184e701dd004601280031ab2000c0128089002e03ec1a480330e9a012402184db207e027c03c8625006a02340088c9b00fd023626685ef0b9a0e2a03fc62519e62ba42f9838b09963fcc17c8181169501e6046800100f60b7407d874d00fa019403c80110e1e318c247836100fd0236000807b05ba03ec3a6807d00f21c3c2fb8361071501e600080651e2e202403c82c10a860ab42e940658fa2163c4044049804a005c5568001000600d4263808901f601242218065030605dc5a683a3204101260248ae8811307b41ad806c8093131c26d804900ca17342684065921e1bf2024c4db0b9a1312019c001040a32fa012c01700060d240128d9d0b65009600b80892032000c1a48025006602fc1b080010e8a046c03287ab0f3a10e41ed8b471aee3cec3ff814d083236d484b83908067005c80c80030076009400b80892032109c00183490d82072c0198b1d009100ce00083f301562bda012c001002e000c1a48d5b004a262c4c84025802e4064001803b20320094019813a8113005c0019019020a1c743a280250077026c1b7806c804b00041f7803a802f000c00b80251fa501de7e9800280d3286430a89b0809b26f41b68a20804b005c01285b3000500960128003002e071c1b6806c804b000400b8999000600941b683eb1379005e00080170356000c036836f013608a408086b30e420d6c0468cc919aa057201dc9d306de26ea01ac9f706b626d200bc003006a35640008017006b00d401d8963084e04e201dc03b006a109c0018069016e072c399804d06de0d344ea404d92c63a2466a80770cfe1a0c869804c80ef01dc41e865919b501a601d842700d100ee0008229006a109c00183490076072c26d80490daa024c51d403b800201f427380f9000201f427382dd0eae12542e985cb00760c5c189824909ee080c03c807f89b211b201dc00100fa139c24a85d3087a1364294846d097a0f248c38a87002100d6001803500763562026c0ed105100ee0008035002f005c00182291d123354026835b13fe00ec4fe404d99aa3a244de89bb0077024c49a4035806a109c09c8001009a005c00183490076019c04b80cd14de038c3128051230e01ac32082d503d2117c1d188290cb2422a028c4c519ad013601a8427027200041148003002e013487d852900d60b7421383490716014431285ef0be213244b380f3067a0744124404d800208a4159804c80d7000481883c8809b00040c382290a520e2c2fb80f50022153c024c4db1d123734413865d0766) (ReplayFast.packedGroup 6 0x1e0038013001a00bc0004007800e005c00c8015000a029460d80230011001e00b8019000a029460d80030702109c0034019802600340488000802f005c000871d014a001408d8e9700c6000c0468015001a0df405080ac802f109c0048005019e029200ac015014a004c01b8003001a0b0c000871d0236338c3bc80e4802b029400280030586000438e811b1d2e021c221808d00c610740908189005606ca009c003000a0294000800d00a608ac02282c28023000c0198005015201e42a4809d00a6010c06a400d814a0014001801d0151002e0328005818a0004001800503561c9439587290362026c0ca807d0162092c17f883e800b03140008005001600340128a6700123eec1d180d900c21d82006c00b000a00040068017017a00243288829077e004a006c00b000a0314004800d048200442ce8651002a16f40598dd901a50056000871d003e0312008c0010a8e28ea006c0c5000602c40028479018a00cc00580010e3a008400688290746014404a86f0801b002c00286590041002e06280050002000c03e8017084e0e0423c80078cb220a441282770012022c6ed4005818a000400290d1002a0092002c005018a000438e8003001e038c05e906f0932001c01e864b0cf630ac013400780be03da002c0c500021c74001842700fa038c837896300ed00060028001000e07b400581c71f620022005c06d037e18540018381084e0262003c0050002001c01b81c700da06fc0018caf05850006002800700220004005806905fe2b6c0d8400b800a000404481ed000e00440298195183616c403686c5000601f404d8039001606c47ba8031064e2fa40dd8eaf06ca2344699400b800601f402480530e8a262c08d80630016017c04180510dd2188c2e84001800a001c0088053032a01b4362800300020b0c04d803b007200640e384a90912227c00681b1064e0c443c08c0b0342016a006c019000a004400380010076306c00182c3038e12a4244888100a60654036809b007216c43a2898b0236018c09a8303001900660028011000e000c1618053008d004600480c3000b001c0028349002200640648d59006e16ca00cc011000a001c00c804d0036001c1a480570b65006e01f852306da26fa00cc349012e000c024807d009635640408ebf215a031a008c0050692001c00180110012006c0648d59003216ca00dc0050692001c001801b000a002400885b1000e000c03e8d5908220104386804e803716cc7e9803301b201fc1d1849b15a10046002800700060e040078d590b66149c19280810f5602fc4c5806718d233cc0754005800a006c0048055005a2862002c01b0012001c0088053008a001401a8055924a004a01ac003070226c44e48a17006a288a022c7450236262c0318135183604e4009c0550026053c11c40378006012403580810176025c0848b32806b039c68a8ba3008a027a00dc0070022109c067800880330174024806b0822020405d80ab006e2ccc7e380351fc642b412d844d074205d400c400b80921d1408d898b00c6017c05b808100ba044c00d816700160494051406980061d14007898b02360df4046806300be012a008c011110a0022030cd8f0a4636c2027c0a7148d01060018427009201f40358081017601cc06880dd01da00dc05f8fdb006a033406f81f91e7d008e7dd804f1f710046011801100060104161404f874602cc06940418ca23eec2e68277005a3e8402086151bb614dc0374041808226f2016c5b100d203a2011c02d0022008c00440418f8a01c2011c023029500b6008802d00420104004403780c200dc03f40418006001c00780410252013a010c0210ad5013e6798f63009e39943418075137a363c4ea8197119a12a40ce407580ea3aa404981971cca067a03ac9a9190e26b2027c00307020304510400f80661d4c007839f0f56017c04e402d8022000c0168a3b1432336c161892500e100b61928007000601d416180410022001c094802d0047013c01140719d5202d2011cc7d137900460038003084e01f400880230c2a01ea01ec0e10ba500462138007002204e40044011800601f421385f901da008c30e88f90021008e0018381004626f2003c0a50202000c1c080af038e12a400381b1055e0c9c11d8329131e2fa43c080b8800f1f7405280af038e00f40df806d095204045e982e306da185418180071cca0b4c27e807101360d941bc88ed045a21442f2819080e301b40e3836d043a021441f88410f96063a003c0a502020b8c05781c700da0db401e81bf060613f41698e65195e000c1c081ab049633247c48bc700e20cd40ae8007116a239407f82568173068c43040af814a109c036803d037e185400183810133035c004403d8012029401e80b9036100f60528009007a040406280990136070c05281c700da1a34121830318ce19ec1c388fb03b5026657d808587e6026417f403d8012031405282e300ca026c04281ed014a0404036824318ce19ec57d82d31fb200f2042c003015e021201ec1c30f9610341b5884f095a00f2062c009014a030e1258c66810b000c024806b0156104459986e3010902be024808100d602ac2088b3301861b8c1d080db015d0296159800880f703a4161407782720b0a032c00300921d3406280cb014a0b7403d80650caa01dc0c440ed80060e040e9409f8292))) (q (ReplayFast.packedGroup 2 0x14000800300a6003c0ca8741013500360058005000e00041068085043a01b40e3836d0fba0c0c2c184a90a0d002e00380050002000c1c084270012002c60d807d01361d040ca805301ae06fa005c009000e000c21380010702083400581bf08f2035a003c00500021c740528c1b000e002432880291049) (q (ReplayFast.packedGroup 1 0x438e8005000e00240d882a30e7a306c04d808f006601e40088549013a11bc0df80b300b10026003806d0016071c0068009001e32bc0df400f800e) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h48 h53 h58 h59 h60 h63 h64 h76 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u112 := (R u48 Z2435 48)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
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
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2901,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,Z4073,Z925,Z925⟩,(R u63 Z1544 63),(R u48 Z2228 48)⟩,⟨⟨(R u71 Z312 71),Z3412,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1095 70),Z1710,(R u48 Z2389 48)⟩,⟨⟨Z529,Z3756,Z529,Z529⟩,Z1275,Z1846,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z3987,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,(R u48 Z2019 48),(R u53 Z2757 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3158,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z957,Z4096,Z957,Z957⟩,(R Z1583 u127 127),(R (R (R Z2272 u76 76) u112 112) u124 124)⟩,⟨⟨(R u1 Z377 1),Z3489,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1129 7),Z1743,(R u48 Z2437 48)⟩,⟨⟨Z609,Z3916,Z609,Z609⟩,(R (R Z1320 u89 89) u122 122),(R (R Z1903 u69 69) u117 117),(R u60 Z2649 60)⟩,⟨⟨(R u1 Z795 1),Z4007,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1475 u89 89),(R u57 Z2074 57),Z2793⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z992,Z4123,Z992,Z992⟩,Z1620,(R u125 Z2322 125)⟩,⟨⟨Z437,Z3553,Z437,Z437⟩,Z1172,Z1775,(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u6 Z647 6),Z3947,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1944 70),(R u60 Z2667 60)⟩,⟨⟨Z856,(R Z4030 u76 76),Z856,Z856⟩,Z1499,(R (R Z2143 u58 58) u170 170),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3328,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1056 u69 69) u117 117),(R u1 Z1653 1),Z2346⟩,⟨⟨Z481,Z3645,Z481,Z481⟩,Z1212,(R Z1820 u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z686,Z3965,Z686,Z686⟩,(R u60 Z1388 60),(R u7 Z1977 7),(R Z2699 u124 124)⟩,⟨⟨Z889,Z4051,Z889,Z889⟩,Z1523,(R (R Z2193 u59 59) u171 171),Z2862⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z2908,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z931,Z4079,Z931,Z931⟩,(R u63 Z1550 63),(R u60 Z2233 60)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3422,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1102 70),Z1720,Z2395⟩,⟨⟨(R Z548 u140 140),Z3866,(R Z548 u140 140),(R Z548 u140 140)⟩,(R (R Z1291 u58 58) u154 154),Z1850,Z2626⟩,⟨⟨Z735,Z3991,Z735,Z735⟩,Z1433,(R u48 Z2028 48),(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z974 u148 148),Z4103,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1590,Z2278⟩,⟨⟨(R Z391 u137 137),Z3500,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1144 71),Z1748,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z618,Z3926,Z618,Z618⟩,Z1334,(R u6 Z1912 6),(R u60 Z2655 60)⟩,⟨⟨(R u1 Z804 1),(R Z4015 u76 76),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1484,(R u57 Z2080 57),(R Z2800 u117 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3313 u112 112) u124 124) u127 127),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z4130,Z999,Z999⟩,Z1629,(R u48 Z2331 48)⟩,⟨⟨(R Z446 u2 2),Z3606,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1181,Z1783,Z2545⟩,⟨⟨(R u6 Z653 6),Z3951,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,(R u70 Z1950 70),Z2677⟩,⟨⟨(R Z866 u2 2),Z4035,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1506,Z2161,(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3372,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1065 6),(R u65 Z1673 65),Z2361⟩,⟨⟨Z495,Z3663,Z495,Z495⟩,(R u57 Z1223 57),(R Z1825 u164 164),Z2586⟩,⟨⟨(R u7 Z697 7),Z3971,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1392,(R u71 Z1993 71),(R u53 Z2707 53)⟩,⟨⟨Z898,Z4056,Z898,Z898⟩,Z1529,Z2203,(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2926 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z4084,Z939,Z939⟩,Z1561,(R u60 Z2237 60)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3441,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1113 7),Z1725,(R u63 Z2401 63)⟩,⟨⟨(R Z553 u140 140),Z3901,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R Z1295 u58 58) u154 154),(R u53 Z1869 53),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z751,Z3995,Z751,Z751⟩,(R (R Z1450 u61 61) u157 157),Z2043,Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u125 Z3187 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z978,Z4109,Z978,Z978⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3519,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1152 71),Z1754,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨(R Z630 u69 69),Z3939,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1920 6),Z2659⟩,⟨⟨(R u65 Z821 65),(R Z4019 u76 76),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,Z2117,(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3319,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨Z1003,Z4138,Z1003,Z1003⟩,Z1636,Z2335⟩,⟨⟨Z466,Z3632,Z466,Z466⟩,Z1189,Z1795,Z2553⟩,⟨⟨(R u70 Z668 70),Z3955,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u60 Z1379 60),(R u7 Z1962 7),Z2685⟩,⟨⟨Z873,Z4039,Z873,Z873⟩,Z1511,(R (R Z2167 u105 105) u122 122),Z2838⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3378,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1073 6),Z1695,(R Z2377 u112 112)⟩,⟨⟨Z513,Z3696,Z513,Z513⟩,(R u57 Z1231 57),Z1829,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z704 7),(R Z3979 u76 76),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1402,(R u71 Z2000 71),(R (R (R u53 Z2722 53) u61 61) u181 181)⟩,⟨⟨Z907,Z4063,Z907,Z907⟩,Z1533,(R (R Z2219 u105 105) u123 123),(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,Z4091,Z949,Z949⟩,Z1566,(R u48 Z2241 48)⟩,⟨⟨Z368,Z3469,Z368,Z368⟩,(R u7 Z1122 7),Z1733,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z599,Z3908,Z599,Z599⟩,(R Z1316 u89 89),Z1883,(R Z2645 u123 123)⟩,⟨⟨Z760,Z4001,Z760,Z760⟩,(R (R Z1454 u61 61) u157 157),(R Z2063 u112 112),Z2771⟩⟩,⟨⟨⟨Z161,(R Z3210 u122 122),Z161,Z161⟩,⟨Z984,Z4116,Z984,Z984⟩,Z1616,(R u125 Z2305 125)⟩,⟨⟨Z428,Z3545,Z428,Z428⟩,Z1158,Z1769,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z638 6),(R Z3943 u76 76),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1354,(R u6 Z1925 6),Z2663⟩,⟨⟨Z845,(R Z4023 u76 76),Z845,Z845⟩,Z1493,Z2135,(R u53 Z2809 53)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3323,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1031,Z4154,Z1031,Z1031⟩,(R u1 Z1644 1),(R u48 Z2341 48)⟩,⟨⟨Z474,Z3639,Z474,Z474⟩,Z1202,Z1803,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z676 70),Z3959,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1384 60),(R u7 Z1971 7),(R Z2694 u124 124)⟩,⟨⟨Z880,Z4046,Z880,Z880⟩,Z1518,Z2183,(R (R Z2856 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3385,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1086 70),Z1701,(R u48 Z2383 48)⟩,⟨⟨(R Z522 u76 76),Z3706,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1237,Z1836,Z2601⟩,⟨⟨(R u71 Z720 71),Z3983,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1424 u76 76) u124 124),Z2005,Z2753⟩,⟨⟨Z919,Z4067,Z919,Z919⟩,(R u63 Z1538 63),Z2223,Z2895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2903,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z4075,Z926,Z926⟩,Z1546,(R u60 (R u48 Z2229 48) 60)⟩,⟨⟨(R u71 Z313 71),Z3413,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1097 70),(R Z1715 u2 2),(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z530,Z3793,Z530,Z530⟩,Z1277,Z1847,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3988,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1429,(R u48 Z2022 48),(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3178,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z963,Z4098,Z963,Z963⟩,(R Z1584 u127 127),(R (R (R Z2274 u76 76) u112 112) u124 124)⟩,⟨⟨(R u1 Z379 1),Z3491,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),Z1744,(R u48 Z2439 48)⟩,⟨⟨Z610,Z3918,Z610,Z610⟩,(R Z1321 u122 122),(R (R Z1904 u69 69) u117 117),Z2651⟩,⟨⟨(R u1 Z798 1),Z4008,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,Z2075,Z2794⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z995,Z4125,Z995,Z995⟩,Z1622,(R Z2324 u105 105)⟩,⟨⟨Z440,Z3555,Z440,Z440⟩,Z1174,Z1777,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u6 Z648 6),Z3948,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1946 70),Z2670⟩,⟨⟨Z858,Z4032,Z858,Z858⟩,Z1500,Z2154,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3351,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1057,(R u1 Z1655 1),Z2348⟩,⟨⟨Z484,Z3647,Z484,Z484⟩,Z1213,(R Z1821 u164 164),Z2579⟩,⟨⟨(R u7 Z691 7),Z3966,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,(R u7 Z1978 7),(R u53 Z2703 53)⟩,⟨⟨Z892,Z4052,Z892,Z892⟩,Z1525,(R (R Z2194 u59 59) u171 171),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2909,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z4080,Z933,Z933⟩,(R u63 Z1552 63),(R u48 Z2234 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3424,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1103 70),Z1721,(R u63 Z2396 63)⟩,⟨⟨(R Z550 u140 140),Z3868,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R Z1292 u58 58) u154 154),Z1851,Z2627⟩,⟨⟨Z739,Z3992,Z739,Z739⟩,Z1434,Z2034,(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z975 u148 148),Z4104,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1595,Z2283⟩,⟨⟨(R u65 Z396 65),Z3501,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),Z1749,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z619,Z3928,Z619,Z619⟩,Z1339,(R u6 Z1914 6),(R u60 Z2656 60)⟩,⟨⟨(R u1 Z806 1),(R Z4016 u76 76),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1485,(R u57 Z2081 57),(R Z2801 u117 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3315 u112 112) u124 124) u127 127),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z4133,Z1000,Z1000⟩,Z1631,(R u48 Z2332 48)⟩,⟨⟨Z453,Z3610,Z453,Z453⟩,Z1184,Z1786,Z2547⟩,⟨⟨(R u70 Z661 70),Z3952,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1376,(R u70 Z1951 70),Z2679⟩,⟨⟨(R Z868 u2 2),Z4036,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1508,(R (R Z2164 u105 105) u122 122),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3373,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1067 6),(R u65 Z1679 65),Z2362⟩,⟨⟨Z496,Z3670,Z496,Z496⟩,(R u57 Z1225 57),Z1826,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3972,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u60 Z1393 60),(R u71 Z1994 71),(R u53 Z2712 53)⟩,⟨⟨Z900,Z4057,Z900,Z900⟩,Z1530,Z2205,(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2927 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z4086,Z942,Z942⟩,Z1562,Z2238⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3443,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1116 7),Z1727,Z2419⟩,⟨⟨Z580,Z3902,Z580,Z580⟩,Z1307,(R Z1874 u5 5),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u48 Z752 48),Z3996,(R u48 Z752 48),(R u48 Z752 48)⟩,(R (R Z1451 u61 61) u157 157),Z2049,Z2767⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 Z3192 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,Z4111,Z979,Z979⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z421,Z3521,Z421,Z421⟩,(R u71 Z1153 71),Z1760,(R u57 Z2490 57)⟩,⟨⟨(R Z631 u69 69),Z3940,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1921 6),Z2660⟩,⟨⟨(R u65 Z824 65),(R Z4020 u76 76),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,Z2122,Z2806⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3320,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u53 Z1013 53),Z4147,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1637,Z2337⟩,⟨⟨(R Z468 u76 76),Z3633,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1196,Z1798,Z2554⟩,⟨⟨(R u70 Z670 70),Z3956,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1380,(R u7 Z1965 7),Z2686⟩,⟨⟨Z875,Z4041,Z875,Z875⟩,Z1512,(R (R Z2168 u105 105) u122 122),Z2839⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3380,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1074 6),Z1696,(R Z2379 u112 112)⟩,⟨⟨Z516,Z3697,Z516,Z516⟩,(R u57 Z1232 57),Z1830,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z706 7),(R Z3980 u76 76),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1403,(R u71 Z2002 71),(R (R (R u53 Z2724 53) u61 61) u181 181)⟩,⟨⟨Z911,Z4064,Z911,Z911⟩,Z1534,(R (R Z2220 u105 105) u123 123),Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z4092,Z950,Z950⟩,Z1571,(R u60 (R u48 Z2242 48) 60)⟩,⟨⟨(R u1 Z370 1),Z3470,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1124 7),Z1736,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R Z601 u5 5),Z3910,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1317 u89 89) u122 122),Z1889,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z768,Z4002,Z768,Z768⟩,(R u125 Z1458 125),(R u57 Z2067 57),Z2790⟩⟩,⟨⟨⟨(R Z162 u2 2),(R u63 Z3231 63),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z986,Z4117,Z986,Z986⟩,Z1617,(R u125 Z2310 125)⟩,⟨⟨Z431,Z3546,Z431,Z431⟩,Z1163,Z1772,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u6 Z641 6),(R Z3944 u76 76),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1356,(R u70 Z1935 70),(R u60 Z2664 60)⟩,⟨⟨Z847,(R Z4025 u76 76),Z847,Z847⟩,Z1494,(R (R Z2138 u58 58) u170 170),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3324,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4156,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u1 Z1647 1),(R u48 Z2342 48)⟩,⟨⟨Z477,Z3641,Z477,Z477⟩,Z1204,Z1805,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z677 70),Z3960,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u60 Z1385 60),(R u7 Z1973 7),(R Z2695 u124 124)⟩,⟨⟨Z882,Z4048,Z882,Z882⟩,Z1519,Z2185,(R (R Z2858 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3386,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1089 70),Z1704,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨(R Z524 u76 76),Z3742,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1269,Z1837,Z2606⟩,⟨⟨(R u71 Z721 71),Z3984,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1425 u76 76) u124 124),Z2011,(R u53 Z2754 53)⟩,⟨⟨Z921,Z4068,Z921,Z921⟩,Z1540,(R u48 Z2224 48),Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2906,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,Z4077,Z928,Z928⟩,(R u63 Z1547 63),(R u48 Z2230 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3415,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1099 70),(R Z1716 u2 2),(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z532,Z3823,Z532,Z532⟩,Z1280,Z1848,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),Z3989,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1430,Z2023,(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z972 u148 148),Z4100,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1586 u127 127),(R (R (R Z2275 u76 76) u112 112) u124 124)⟩,⟨⟨(R u1 Z382 1),Z3495,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1139 71),Z1745,(R u48 Z2444 48)⟩,⟨⟨Z612,Z3920,Z612,Z612⟩,Z1322,Z1905,(R u60 Z2652 60)⟩,⟨⟨(R u1 Z800 1),Z4011,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1482,(R u57 Z2076 57),Z2796⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3305,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z996,Z4126,Z996,Z996⟩,Z1626,Z2329⟩,⟨⟨(R Z442 u2 2),Z3598,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1176,Z1778,Z2541⟩,⟨⟨(R u6 Z650 6),Z3949,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1373 u123 123),(R u70 Z1947 70),Z2674⟩,⟨⟨Z860,Z4033,Z860,Z860⟩,Z1502,Z2156,(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3352,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1060 6),(R u1 Z1656 1),Z2354⟩,⟨⟨Z490,Z3651,Z490,Z490⟩,Z1214,(R Z1823 u164 164),Z2580⟩,⟨⟨(R u7 Z694 7),Z3967,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u60 Z1390 60),(R u71 Z1988 71),(R u53 Z2704 53)⟩,⟨⟨Z894,Z4053,Z894,Z894⟩,Z1526,(R (R Z2195 u59 59) u171 171),Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2910,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4081,Z935,Z935⟩,(R u63 Z1553 63),(R u60 (R u48 Z2235 48) 60)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3425,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1105,Z1722,(R u63 Z2398 63)⟩,⟨⟨(R Z551 u140 140),Z3897,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R Z1293 u58 58) u154 154),(R u53 Z1858 53),Z2630⟩,⟨⟨(R u48 Z746 48),Z3993,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1439,Z2038,Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z976 u148 148),Z4106,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1601,Z2287⟩,⟨⟨(R u65 Z399 65),Z3505,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),Z1751,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3932,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1915 6),Z2657⟩,⟨⟨(R u1 Z808 1),(R Z4017 u76 76),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1486,(R u57 Z2083 57),(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3317,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z4134,Z1001,Z1001⟩,Z1634,(R u48 Z2333 48)⟩,⟨⟨Z454,Z3611,Z454,Z454⟩,Z1186,Z1789,Z2548⟩,⟨⟨(R u70 Z664 70),Z3953,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1377,Z1952,Z2680⟩,⟨⟨(R Z870 u2 2),Z4037,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1509,(R Z2165 u105 105),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3375,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1069 6),(R (R Z1687 u105 105) u113 113),Z2372⟩,⟨⟨Z500,Z3689,Z500,Z500⟩,(R u57 Z1226 57),Z1827,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3975,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u60 Z1394 60),(R u71 Z1997 71),(R u53 Z2713 53)⟩,⟨⟨Z902,Z4059,Z902,Z902⟩,Z1531,Z2214,(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2928 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,Z4088,Z945,Z945⟩,Z1563,(R u60 Z2239 60)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3445,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1118 7),Z1730,Z2421⟩,⟨⟨Z590,(R Z3904 u76 76),Z590,Z590⟩,Z1309,Z1879,(R Z2643 u113 113)⟩,⟨⟨(R u48 Z755 48),Z3997,(R u48 Z755 48),(R u48 Z755 48)⟩,(R (R Z1452 u61 61) u157 157),(R Z2059 u112 112),Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3198,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,Z4113,Z980,Z980⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z424,Z3524,Z424,Z424⟩,(R u71 Z1155 71),Z1763,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z633,Z3941,Z633,Z633⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1923 6),(R u60 Z2661 60)⟩,⟨⟨(R u65 Z830 65),(R Z4021 u76 76),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1491,Z2124,(R u53 Z2807 53)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3321,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u53 Z1022 53),Z4149,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1638,Z2339⟩,⟨⟨(R Z469 u76 76),Z3635,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1198,Z1799,Z2557⟩,⟨⟨(R u70 Z673 70),Z3957,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1381,(R u7 Z1967 7),Z2689⟩,⟨⟨Z876,Z4042,Z876,Z876⟩,Z1513,Z2170,(R (R Z2853 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3382,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1076 6),Z1698,(R Z2381 u112 112)⟩,⟨⟨Z519,Z3699,Z519,Z519⟩,(R u57 Z1234 57),Z1832,Z2594⟩,⟨⟨(R u71 Z714 71),Z3981,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1406,(R u71 Z2003 71),(R (R (R u53 Z2725 53) u61 61) u181 181)⟩,⟨⟨Z913,Z4065,Z913,Z913⟩,Z1535,(R Z2221 u123 123),Z2888⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 (R u121 Z3150 121) 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z4093,Z951,Z951⟩,Z1572,(R u60 Z2243 60)⟩,⟨⟨(R u1 Z373 1),Z3472,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1126 7),Z1741,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨(R Z602 u5 5),Z3912,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z1901 u69 69) u117 117),Z2647⟩,⟨⟨(R (R Z787 u76 76) u112 112),Z4003,(R (R Z787 u76 76) u112 112),(R (R Z787 u76 76) u112 112)⟩,(R u125 Z1469 125),(R u57 Z2070 57),Z2791⟩⟩,⟨⟨⟨(R Z163 u2 2),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z989,Z4119,Z989,Z989⟩,Z1618,(R u125 Z2312 125)⟩,⟨⟨Z433,Z3547,Z433,Z433⟩,Z1168,Z1773,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z642 6),Z3945,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1365,(R u70 Z1938 70),(R u60 Z2665 60)⟩,⟨⟨Z849,(R Z4026 u76 76),Z849,Z849⟩,Z1496,(R (R Z2140 u58 58) u170 170),Z2812⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3326,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4163,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u1 Z1649 1),(R u48 Z2343 48)⟩,⟨⟨Z478,Z3642,Z478,Z478⟩,Z1207,Z1806,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z679 70),Z3961,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1386,(R u7 Z1974 7),(R Z2697 u124 124)⟩,⟨⟨Z884,Z4049,Z884,Z884⟩,Z1520,Z2188,Z2859⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3388,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1091 70),Z1705,(R u48 Z2387 48)⟩,⟨⟨(R Z525 u76 76),Z3746,(R Z525 u76 76),(R Z525 u76 76)⟩,Z1272,Z1838,Z2607⟩,⟨⟨(R u71 Z723 71),Z3985,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1426 u76 76) u124 124),(R u48 Z2016 48),(R u53 Z2755 53)⟩,⟨⟨Z923,Z4070,Z923,Z923⟩,(R u63 Z1541 63),Z2225,Z2898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2907,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z4078,Z929,Z929⟩,(R u63 Z1549 63),(R u60 Z2231 60)⟩,⟨⟨Z315,Z3417,Z315,Z315⟩,(R u70 Z1100 70),(R Z1718 u2 2),(R u63 Z2394 63)⟩,⟨⟨Z538,Z3854,Z538,Z538⟩,Z1286,Z1849,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z732 71),Z3990,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1431,(R u48 Z2025 48),(R u53 Z2760 53)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z88,Z88⟩,⟨(R Z973 u148 148),Z4102,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1587,Z2276⟩,⟨⟨(R u1 Z383 1),Z3498,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1142 71),Z1746,(R u48 Z2450 48)⟩,⟨⟨Z613,Z3922,Z613,Z613⟩,Z1333,(R u6 Z1909 6),Z2653⟩,⟨⟨(R u1 Z802 1),Z4012,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1483,(R u57 Z2078 57),Z2797⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3311 u112 112) u124 124) u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z4128,Z998,Z998⟩,Z1628,(R u48 Z2330 48)⟩,⟨⟨(R Z443 u2 2),Z3602,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1178,Z1780,Z2542⟩,⟨⟨(R u6 Z651 6),Z3950,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1949 70),Z2676⟩,⟨⟨Z863,Z4034,Z863,Z863⟩,Z1505,Z2158,(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3353,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1063 6),(R u65 Z1670 65),Z2360⟩,⟨⟨Z493,Z3661,Z493,Z493⟩,(R u57 Z1220 57),(R Z1824 u164 164),Z2583⟩,⟨⟨(R u7 Z695 7),Z3968,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u60 Z1391 60),(R u71 Z1991 71),(R u53 Z2706 53)⟩,⟨⟨Z896,Z4054,Z896,Z896⟩,Z1528,(R (R Z2196 u59 59) u171 171),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2911,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z4083,Z937,Z937⟩,Z1555,(R u48 Z2236 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3427,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1110,Z1724,(R u63 Z2399 63)⟩,⟨⟨(R Z552 u140 140),Z3898,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R Z1294 u58 58) u154 154),(R u53 Z1860 53),Z2639⟩,⟨⟨(R u48 Z749 48),Z3994,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1440,Z2040,Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 Z3186 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z977 u148 148),Z4107,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u65 Z405 65),Z3517,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),Z1752,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨(R Z628 u69 69),Z3936,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1918 6),(R u60 Z2658 60)⟩,⟨⟨(R Z814 u145 145),(R Z4018 u76 76),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1487,Z2086,(R Z2803 u117 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3318,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z4136,Z1002,Z1002⟩,Z1635,Z2334⟩,⟨⟨Z457,Z3613,Z457,Z457⟩,Z1187,Z1794,Z2551⟩,⟨⟨(R u70 Z667 70),Z3954,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1378,Z1958,Z2683⟩,⟨⟨(R Z871 u2 2),Z4038,(R Z871 u2 2),(R Z871 u2 2)⟩,Z1510,(R (R Z2166 u105 105) u122 122),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3376,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1071 6),Z1693,Z2374⟩,⟨⟨Z512,Z3690,Z512,Z512⟩,(R u57 Z1229 57),Z1828,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z703 7),Z3976,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u60 Z1395 60),(R u71 Z1999 71),(R (R (R u53 Z2721 53) u61 61) u181 181)⟩,⟨⟨Z905,Z4061,Z905,Z905⟩,Z1532,(R (R Z2217 u105 105) u123 123),(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,Z4090,Z947,Z947⟩,Z1565,(R u60 (R u48 Z2240 48) 60)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3446,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1120 7),Z1731,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z596,Z3906,Z596,Z596⟩,Z1312,Z1880,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u48 Z758 48),Z3998,(R u48 Z758 48),(R u48 Z758 48)⟩,(R (R Z1453 u61 61) u157 157),(R Z2061 u112 112),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3204,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,Z4114,Z981,Z981⟩,Z1614,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z425,Z3525,Z425,Z425⟩,(R u71 Z1156 71),Z1768,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z635 6),Z3942,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1353,(R u6 Z1924 6),(R u60 Z2662 60)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4022 u76 76),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1492,Z2126,(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3322,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1025 u5 5),Z4151,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1639,(R u48 Z2340 48)⟩,⟨⟨(R Z473 u76 76),Z3637,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1200,Z1800,Z2560⟩,⟨⟨(R u70 Z674 70),Z3958,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u60 Z1382 60),(R u7 Z1968 7),Z2692⟩,⟨⟨Z878,Z4044,Z878,Z878⟩,Z1514,Z2181,(R (R Z2854 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3384,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1077 6),Z1699,Z2382⟩,⟨⟨(R Z521 u76 76),Z3703,(R Z521 u76 76),(R Z521 u76 76)⟩,(R u57 Z1235 57),Z1834,Z2598⟩,⟨⟨(R u71 Z717 71),Z3982,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1412,(R u71 Z2004 71),(R (R (R u53 Z2726 53) u61 61) u181 181)⟩,⟨⟨Z916,Z4066,Z916,Z916⟩,Z1537,(R (R Z2222 u105 105) u123 123),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R u125 (R Z3155 u117 117) 125) u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z954,Z4095,Z954,Z954⟩,(R Z1582 u127 127),Z2251⟩,⟨⟨(R u1 Z376 1),Z3488,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),Z1742,(R u48 Z2436 48)⟩,⟨⟨Z607,Z3914,Z607,Z607⟩,(R (R Z1319 u89 89) u122 122),(R (R Z1902 u69 69) u117 117),Z2648⟩,⟨⟨Z792,Z4004,Z792,Z792⟩,(R u125 Z1470 125),(R u57 Z2072 57),Z2792⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z990,Z4121,Z990,Z990⟩,Z1619,(R u125 Z2318 125)⟩,⟨⟨Z434,Z3550,Z434,Z434⟩,Z1170,Z1774,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z644 6),Z3946,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1941 70),Z2666⟩,⟨⟨Z854,(R Z4028 u76 76),Z854,Z854⟩,Z1497,(R (R Z2141 u58 58) u170 170),Z2813⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3327,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1055 u69 69) u117 117),(R u1 Z1650 1),(R u48 Z2345 48)⟩,⟨⟨Z480,Z3644,Z480,Z480⟩,Z1210,Z1812,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z682,Z3962,Z682,Z682⟩,Z1387,(R u7 Z1976 7),(R Z2698 u124 124)⟩,⟨⟨Z886,Z4050,Z886,Z886⟩,Z1522,(R (R Z2191 u59 59) u171 171),Z2860⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3390,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1093 70),Z1707,(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z528,Z3749,Z528,Z528⟩,Z1274,Z1839,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),Z3986,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1427 u76 76) u124 124),Z2017,(R u53 Z2756 53)⟩,⟨⟨Z924,Z4071,Z924,Z924⟩,(R u63 Z1543 63),(R u60 Z2226 60),Z2900⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
