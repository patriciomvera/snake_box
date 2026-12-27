import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 109963242962996) (lf 11611185315) (lf 11611185315)) (lf 1441185969646010400) (lf 663585)) (node (node (lf 1433745) (lf 3440975) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 138553766936676) (lf 3288703013) (lf 3288703013)) (lf 8486466157489704943750) (lf 136904835915977)) (node (node (lf 84022336846697872777953286) (lf 3539321) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915996881045) (lf 1062963875027697860) (lf 61030076833839)) (node (node (lf 237589) (lf 12483354682) (lf 237589) (lf 237589)) (lf 4094124085) (lf 136903762043093) (lf 3195139))) (node (node (node (lf 1089541) (lf 3408183) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 126456051843126) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1663171) (lf 57731139018789)) (node (node (lf 1450129) (lf 3318163) (lf 1450129) (lf 1450129)) (lf 15906349229) (lf 119310502125705) (lf 13355938164705535279146)) (node (node (lf 18143619768341) (lf 3539327) (lf 18143619768341) (lf 18143619768341)) (lf 11437260579666835849238) (lf 16040714443) (lf 7449976913)) (node (node (lf 6375596059) (lf 16644104312) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 14967070923) (lf 3178761))) (node (node (node (lf 1368199) (lf 3309887) (lf 1368199) (lf 1368199)) (node (lf 15637733513) (lf 117661166649416) (lf 15637733513) (lf 15637733513)) (lf 117111747322053) (lf 1892455)) (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 58829979607107) (lf 68726792478821)) (node (node (lf 7969822190145161576596) (lf 12483338298) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119897) (lf 1761493) (lf 206716307046456)) (node (node (lf 1318945) (lf 14228267092) (lf 1318945) (lf 1318945)) (lf 4228309039) (lf 8389304349) (lf 3326223))) (node (node (node (lf 1679505) (lf 3342661) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 119861129461846) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630151012419) (lf 1071984270166769830)) (node (node (lf 117108525703317) (lf 3457393) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 1679437) (lf 1135037413930598604)) (node (node (lf 120409073885339) (lf 16644087928) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399003) (lf 119311307415701) (lf 210015244632126)) (node (node (lf 2886000675) (lf 17046839422) (lf 2886000675) (lf 2886000675)) (lf 140200551833759) (lf 69825364451359) (lf 3162395)))) (node (node (node (node (lf 548899) (lf 3260715) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 125356405981236) (lf 125906229436579) (lf 125906229436579)) (lf 1597507) (lf 6778806339)) (node (node (lf 1695879) (lf 3473749) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 138553901154406) (lf 7315234853) (lf 7315234853)) (lf 57729259986953) (lf 16712016101)) (node (node (lf 100615582834835) (lf 3391869) (lf 100615582834835) (lf 100615582834835)) (lf 103366241058964) (lf 5302214727) (lf 140203773485287)) (node (node (lf 12684861595) (lf 14228185172) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 136903762043033) (lf 3260675))) (node (node (node (lf 565253) (lf 3522871) (lf 565253) (lf 565253)) (node (lf 12282355879) (lf 139650191573046) (lf 12282355879) (lf 12282355879)) (lf 55531042021443) (lf 13134550210374361710628)) (node (node (lf 1812111379) (lf 3473761) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 119310502109321) (lf 131407546245291)) (node (node (lf 18143619751945) (lf 1106053) (lf 18143619751945) (lf 18143619751945)) (lf 101167352037526) (lf 8781650092566125297862) (lf 7315726385)) (node (node (lf 86441664369572614550798358) (lf 17046757502) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971885) (lf 745557) (lf 3326217))) (node (node (node (lf 9740205138888510980100) (lf 3440961) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 128656283091016) (lf 828759099600830600) (lf 828759099600830600)) (lf 7822338331541218279556) (lf 56631493189671)) (node (node (lf 46732801122323) (lf 3359083) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 120410416455883) (lf 8389501029)) (node (node (lf 1269787) (lf 14228168788) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 1794263) (lf 16712016089)) (node (node (lf 2214830105) (lf 14630920282) (lf 2214830105) (lf 2214830105)) (lf 8523341855) (lf 6376087631) (lf 3227925))) (node (node (node (lf 1417373) (lf 3293511) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 136353804124246) (lf 129204227498147) (lf 129204227498147)) (lf 98531217785703672605851654) (lf 66527500755045)) (node (node (lf 7822122132367603810436) (lf 3391859) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840787) (lf 7315497035) (lf 1135037413527748780)) (node (node (lf 120409073868947) (lf 17046741118) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 188022797295686) (lf 17114718431)) (node (node (lf 87650737709102135901454371) (lf 109961363914776) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1144019321196232862) (lf 140202699612367) (lf 3359007)))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 138550545711156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5033746499) (lf 6913024035)) (node (node (lf 927837191354318982) (lf 3408215) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 139653681234026) (lf 11611234469) (lf 11611234469)) (lf 12101532526851584983048) (lf 1925227)) (node (node (lf 100615985488019) (lf 3506557) (lf 100615985488019) (lf 100615985488019)) (lf 31339772698647) (lf 7449862223) (lf 140203773485231)) (node (node (lf 846764701413228692) (lf 14630838362) (lf 846764701413228692) (lf 846764701413228692)) (lf 4094074925) (lf 136903761928345) (lf 3326211))) (node (node (node (lf 1613957) (lf 3440955) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 119859250413626) (lf 127005338427555) (lf 127005338427555)) (lf 55531042086981) (lf 130307766132901)) (node (node (lf 3422773267) (lf 3375461) (lf 3422773267) (lf 3422773267)) (lf 7449468971) (lf 7969930299079227113608) (lf 130857723322538)) (node (node (lf 10330428900450345582600) (lf 1187973) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825655861) (lf 663631) (lf 1657385143260479536)) (node (node (lf 14966595743) (lf 12080783412) (lf 14966595743) (lf 14966595743)) (lf 1135011022429913244) (lf 8389353557) (lf 3260685))) (node (node (node (lf 368657) (lf 3547567) (lf 368657) (lf 368657)) (node (lf 1044936280432230536) (lf 117661971955796) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 8412670172896167501956) (lf 13208337187768711561254)) (node (node (lf 46732801187861) (lf 3309933) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 129207314784459) (lf 110016824868412175078228012)) (node (node (lf 50031738740763) (lf 14630821978) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297241) (lf 1794195) (lf 136904768684216)) (node (node (lf 88521290514576) (lf 15436226662) (lf 88521290514576) (lf 88521290514576)) (lf 69823216672799) (lf 8523604055) (lf 3227927))) (node (node (node (lf 253969) (lf 3424585) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 126458467762266) (lf 129205167055019) (lf 129205167055019)) (lf 127007486189767) (lf 66527500755017)) (node (node (lf 47830433718291) (lf 3539315) (lf 47830433718291) (lf 47830433718291)) (lf 31339638464533) (lf 7315497029) (lf 7449960527)) (node (node (lf 1286173) (lf 1187975) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 1540282755446259734) (lf 140203706269886)) (node (node (lf 93469629776035) (lf 125354526933016) (lf 93469629776035) (lf 93469629776035)) (lf 4228325425) (lf 1144036915530088654) (lf 3195173)))) (node (node (node (node (lf 1335443) (lf 3473717) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 116560447045686) (lf 56628540137507) (lf 56628540137507)) (lf 13624713411) (lf 59930430972003)) (node (node (lf 401425) (lf 3539287) (lf 401425) (lf 401425)) (lf 12685025453) (lf 128106595147973) (lf 61030076801067)) (node (node (lf 7896026202252887867526) (lf 3408255) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 34638307581975) (lf 14966989007) (lf 1144045712696983726)) (node (node (lf 4228128799) (lf 15436144742) (lf 4228128799) (lf 4228128799)) (lf 8389107741) (lf 1117012018962432152) (lf 3482023))) (node (node (node (lf 319495) (lf 3195197) (lf 319495) (lf 319495)) (node (lf 12416508069) (lf 136351925076026) (lf 12416508069) (lf 12416508069)) (lf 117111478853827) (lf 129757943210148)) (node (node (lf 1220755) (lf 3506533) (lf 1220755) (lf 1220755)) (lf 91277957943850287122169894) (lf 8560262142083443753096) (lf 7315742821)) (node (node (lf 101715094462601) (lf 12080685108) (lf 101715094462601) (lf 101715094462601)) (lf 8120639543) (lf 663625) (lf 811059)) (node (node (lf 12819095703) (lf 12483436602) (lf 12819095703) (lf 12819095703)) (lf 4228341815) (lf 696349) (lf 3211535))) (node (node (node (lf 630829) (lf 3490115) (lf 630829) (lf 630829)) (node (lf 58827831877675) (lf 128657088397396) (lf 58827831877675) (lf 58827831877675)) (lf 47834058006599) (lf 131407277777063)) (node (node (lf 99516071190675) (lf 3342703) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 981897982156300482) (lf 139104127639757)) (node (node (lf 10404369013426501156891) (lf 15436128358) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16711622809) (lf 186922681532436) (lf 16980484285)) (node (node (lf 2617548835) (lf 16644186232) (lf 2617548835) (lf 2617548835)) (lf 140200551866551) (lf 52232909938767) (lf 3424537))) (node (node (node (lf 647199) (lf 3162443) (lf 647199) (lf 647199)) (node (lf 1053944579064430763) (lf 139652607492186) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127008023109831) (lf 8121032777)) (node (node (lf 30238650327059) (lf 3424633) (lf 30238650327059) (lf 30238650327059)) (lf 11363446580124630417428) (lf 15906480331) (lf 7449927727)) (node (node (lf 2214830101) (lf 12080701492) (lf 2214830101) (lf 2214830101)) (lf 104466222637210) (lf 14967038151) (lf 2081016)) (node (node (lf 55528894275619) (lf 138548666662936) (lf 55528894275619) (lf 55528894275619)) (lf 4094107681) (lf 1144036915261587614) (lf 3162407))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 116560312827956) (lf 12148056227) (lf 12148056227)) (lf 1441185969645944864) (lf 193520355377184)) (node (node (lf 1695889) (lf 3375445) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 139653278580836) (lf 4094042157) (lf 4094042157)) (lf 1646665) (lf 16712016103)) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366442524836) (lf 1695823) (lf 69826438291535)) (node (node (lf 499741) (lf 13422362631) (lf 499741) (lf 499741)) (lf 4094124077) (lf 119311441764505) (lf 3219847))) (node (node (node (lf 73733) (lf 3424567) (lf 73733) (lf 73733)) (node (lf 11745419427) (lf 128655075131446) (lf 11745419427) (lf 11745419427)) (lf 1613893) (lf 59930162274341)) (node (node (lf 1712273) (lf 3375457) (lf 1712273) (lf 1712273)) (lf 1433647) (lf 128107132035269) (lf 13355929156955920744490)) (node (node (lf 13745439023113) (lf 57349) (lf 13745439023113) (lf 13745439023113)) (lf 105015642742935) (lf 14966972615) (lf 7449976881)) (node (node (lf 4228112407) (lf 16912449543) (lf 4228112407) (lf 4228112407)) (lf 139100906021045) (lf 14967070875) (lf 3211529))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 12416491657) (lf 119860189937736) (lf 12416491657) (lf 12416491657)) (lf 125907840344261) (lf 57731273252903)) (node (node (lf 29138736029715) (lf 3457383) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 12175256455500821782594) (lf 59930565189709)) (node (node (lf 7969822186296669536392) (lf 13422362629) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120639513) (lf 1794261) (lf 25233924152)) (node (node (lf 2214846489) (lf 14362001425) (lf 2214846489) (lf 2214846489)) (lf 4228309023) (lf 12839492371139302883356) (lf 3522835))) (node (node (node (lf 1286277) (lf 3162439) (lf 1286277) (lf 1286277)) (node (lf 10994736881380184383522) (lf 125358687682646) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 56630687883331) (lf 130857387475110)) (node (node (lf 117110136316053) (lf 3482023) (lf 117110136316053) (lf 117110136316053)) (lf 3691405347) (lf 5436448843) (lf 1135037413930598572)) (node (node (lf 102815008776339) (lf 16912449541) (lf 102815008776339) (lf 102815008776339)) (lf 34638576115755) (lf 118761551593620) (lf 210015244501054)) (node (node (lf 3422871587) (lf 98966247473176) (lf 3422871587) (lf 3422871587)) (lf 860289795624386718) (lf 69825364418639) (lf 3195163)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12148121765) (lf 126455917625396) (lf 12148121765) (lf 12148121765)) (lf 4765294659) (lf 6778806307)) (node (node (lf 1433759) (lf 3490133) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 139653412798566) (lf 7315365933) (lf 7315365933)) (lf 44535120437257) (lf 15638241481)) (node (node (lf 100615985504407) (lf 3416479) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163456660) (lf 6375989323) (lf 131407411994831)) (node (node (lf 10805813397) (lf 14362001415) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 136903762026697) (lf 3285391))) (node (node (node (lf 1122437) (lf 3178809) (lf 1122437) (lf 1122437)) (node (lf 15503581351) (lf 109963645616186) (lf 15503581351) (lf 15503581351)) (lf 46734412161093) (lf 13134568224772871192612)) (node (node (lf 3422724115) (lf 3490145) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 128106595131529) (lf 130307900137643)) (node (node (lf 10330428900450345598996) (lf 139269) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 855785096552431766) (lf 1712209) (lf 7315529777)) (node (node (lf 10805829787) (lf 10200743953) (lf 10805829787) (lf 10805829787)) (lf 139100905971869) (lf 745549) (lf 3178765))) (node (node (node (lf 13490135177) (lf 3473729) (lf 13490135177) (lf 13490135177)) (node (lf 1044936280432230564) (lf 136352864600136) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 8412634141899923931268) (lf 61029808136231)) (node (node (lf 29139004497941) (lf 3391851) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 129206509478091) (lf 7315693645)) (node (node (lf 17044376608787) (lf 14362001413) (lf 17044376608787) (lf 17044376608787)) (lf 136901614297269) (lf 1761475) (lf 16712016057)) (node (node (lf 2214830105) (lf 15301640209) (lf 2214830105) (lf 2214830105)) (lf 69823216705591) (lf 8523604059) (lf 3277077))) (node (node (node (lf 1679517) (lf 3342663) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 138552827412566) (lf 129205167038635) (lf 129205167038635)) (lf 98531217821735768159698950) (lf 57731273498697)) (node (node (lf 7822230220957683957892) (lf 3424627) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482805) (lf 5436448837) (lf 1957999)) (node (node (lf 837756402579759250) (lf 139271) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455803985946) (lf 1540282755446259734) (lf 17114718399)) (node (node (lf 11208532131) (lf 116558433779736) (lf 11208532131) (lf 11208532131)) (lf 1144019320927797406) (lf 140202699612319) (lf 3408159)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (lf 6644359235) (lf 7181459523)) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (node (lf 12684992683) (lf 138555109113976) (lf 12684992683) (lf 12684992683)) (lf 12101532530700077023240) (lf 61030211084387)) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (lf 34638307680295) (lf 100949364644900102929465414) (lf 140203773452495)) (node (node (lf 1302559) (lf 15301640199) (lf 1302559) (lf 1302559)) (lf 4094074909) (lf 1117012018962530504) (lf 3350935))) (node (node (node (lf 1105927) (lf 3473723) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 125356808634426) (lf 127005875298467) (lf 127005875298467)) (lf 97926090784102505085681668) (lf 128108474179749)) (node (node (lf 10109040946669330530323) (lf 3391845) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 4228243495) (lf 8560226109437932765320) (lf 129758144315562)) (node (node (lf 84122774184073) (lf 10200743941) (lf 84122774184073) (lf 84122774184073)) (lf 31339772813337) (lf 5436448841) (lf 1657385143260282928)) (node (node (lf 10671579287) (lf 12214255633) (lf 10671579287) (lf 10671579287)) (lf 1135011022429847708) (lf 8389353501) (lf 3293453))) (node (node (node (lf 630801) (lf 3391811) (lf 630801) (lf 630801)) (node (lf 1044936280432214152) (lf 119860995244116) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1630279) (lf 13208364209916567142438)) (node (node (lf 83417800140907063963435012) (lf 3342701) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 401455) (lf 129206509461699) (lf 139104127639781)) (node (node (lf 50031738707987) (lf 15301640197) (lf 50031738707987) (lf 50031738707987)) (lf 12416622745) (lf 981902380739608722) (lf 2072701)) (node (node (lf 88521290481808) (lf 15704342545) (lf 88521290481808) (lf 88521290481808)) (lf 96114251522628260181950494) (lf 6376054815) (lf 3277079))) (node (node (node (lf 385041) (lf 3457353) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 128657491050586) (lf 129205167022243) (lf 129205167022243)) (lf 127008023060679) (lf 8121032805)) (node (node (lf 30238650343447) (lf 3252619) (lf 30238650343447) (lf 30238650343447)) (lf 33538661720085) (lf 893005) (lf 7449960495)) (node (node (lf 1946378261) (lf 10200743943) (lf 1946378261) (lf 1946378261)) (lf 103916399583387) (lf 1540282755446259734) (lf 17114833145)) (node (node (lf 1351717) (lf 126454038577176) (lf 1351717) (lf 1351717)) (lf 4228325409) (lf 1004422578034032798) (lf 3227941)))) (node (node (node (node (lf 1597587) (lf 3506485) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 117659958689846) (lf 56628540203047) (lf 56628540203047)) (lf 1614019) (lf 57731139264549)) (node (node (lf 663569) (lf 3359067) (lf 663569) (lf 663569)) (lf 15906250925) (lf 110514274869385) (lf 13355938164705535475786)) (node (node (lf 7896026205551489900678) (lf 3441023) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11437260579666835947558) (lf 16040730831) (lf 1076488969238724782)) (node (node (lf 6375612447) (lf 15704342535) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 1794139) (lf 3514795))) (node (node (node (lf 581639) (lf 3277117) (lf 581639) (lf 581639)) (node (lf 15637733541) (lf 138550948364346) (lf 15637733541) (lf 15637733541)) (lf 125907571876035) (lf 127558718357668)) (node (node (lf 10403111059) (lf 3539301) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 1663051) (lf 8389501035)) (node (node (lf 119309428007063) (lf 12214255621) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136281) (lf 114912791199888) (lf 24831082546)) (node (node (lf 14966579351) (lf 13422362641) (lf 14966579351) (lf 14966579351)) (lf 4228341807) (lf 1024077) (lf 3244303))) (node (node (node (lf 9887797121271134814212) (lf 3178821) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 136353669906516) (lf 58827831894059) (lf 58827831894059)) (lf 56630151028807) (lf 130857454854342)) (node (node (lf 99516339626131) (lf 3375473) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 1053955576194228418) (lf 139104127639725)) (node (node (lf 102815008792731) (lf 15704342533) (lf 102815008792731) (lf 102815008792731)) (lf 1116994424628740248) (lf 14564368581) (lf 16980476092)) (node (node (lf 2885984291) (lf 16912449553) (lf 2885984291) (lf 2885984291)) (lf 140200551866543) (lf 69825364451415) (lf 3473689))) (node (node (node (lf 647215) (lf 3195211) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 126459138850916) (lf 3288703019) (lf 3288703019)) (lf 7896134315035445444742) (lf 136904835916005)) (node (node (lf 47830836371475) (lf 3449251) (lf 47830836371475) (lf 47830836371475)) (lf 11363464594523139899412) (lf 14027432133) (lf 8523735119)) (node (node (lf 4093911069) (lf 12214255623) (lf 4093911069) (lf 4093911069)) (lf 103366643761306) (lf 14430036119) (lf 2064632)) (node (node (lf 55528894341157) (lf 139648178307096) (lf 55528894341157) (lf 55528894341157)) (lf 4094042145) (lf 778321) (lf 3211559))))) (node (node (node (node (node (lf 286739) (lf 3195179) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 117659824472116) (lf 15369281699) (lf 15369281699)) (lf 1441185969377509408) (lf 6913040483)) (node (node (lf 1302663) (lf 3391829) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 128658296356966) (lf 7315267629) (lf 7315267629)) (lf 44535120453701) (lf 15638257865)) (node (node (lf 84023517546404981246148614) (lf 3219847) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 103366442524820) (lf 5436465223) (lf 69826438291503)) (node (node (lf 10805813403) (lf 13422878792) (lf 10805813403) (lf 10805813403)) (lf 4094124061) (lf 136903762043081) (lf 3227907))) (node (node (node (lf 172037) (lf 3473719) (lf 172037) (lf 172037)) (node (lf 12282290339) (lf 136351656640566) (lf 12282290339) (lf 12282290339)) (lf 55530236715075) (lf 13134568226422340206660)) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 114912455598217) (lf 13355938164155175485482)) (node (node (lf 31337759301653) (lf 1105925) (lf 31337759301653) (lf 31337759301653)) (lf 104465954168998) (lf 16040714439) (lf 7449944113)) (node (node (lf 6375596055) (lf 16912539772) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 14698504347) (lf 3227913))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 15637880997) (lf 125357748158536) (lf 15637880997) (lf 15637880997)) (lf 125908377215173) (lf 61029808365639)) (node (node (lf 46730922074131) (lf 3506535) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 12175328513094859710530) (lf 59930565189677)) (node (node (lf 7969822190145161576584) (lf 13422862408) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11511308765289750364184) (lf 1745091) (lf 206716307046456)) (node (node (lf 2214846489) (lf 14362484822) (lf 2214846489) (lf 2214846489)) (lf 8523341879) (lf 1826911) (lf 3178773))) (node (node (node (lf 1417349) (lf 3211591) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 126458199326806) (lf 129204361732267) (lf 129204361732267)) (lf 56630687948871) (lf 1908841)) (node (node (lf 117110136348821) (lf 3506545) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 5167996997) (lf 1067481769849749676)) (node (node (lf 120407194820755) (lf 16912523388) (lf 120407194820755) (lf 120407194820755)) (lf 94902964506261946789871642) (lf 1761367) (lf 1720444884026638398)) (node (node (lf 3422904355) (lf 100065759117336) (lf 3422904355) (lf 3422904355)) (lf 1144019321196298414) (lf 69825364418591) (lf 3244315)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 128654940913716) (lf 15369347237) (lf 15369347237)) (lf 5033730115) (lf 7181492323)) (node (node (lf 1695903) (lf 3539285) (lf 1695903) (lf 1695903)) (node (lf 90673421238059478307651620) (lf 136355146301546) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12101532530700077023300) (lf 16712016073)) (node (node (lf 118208171548823) (lf 3441021) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 6375989319) (lf 131407411994799)) (node (node (lf 12684894365) (lf 14362402902) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 119311307448473) (lf 3293443))) (node (node (node (lf 1220741) (lf 3359035) (lf 1220741) (lf 1220741)) (node (lf 15503646887) (lf 116560715481146) (lf 15503646887) (lf 15503646887)) (lf 55530505183301) (lf 13134568226422339960868)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 128107132035209) (lf 131407411765419)) (node (node (lf 10330428896601853558792) (lf 1187845) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 104465886920854) (lf 5436465229) (lf 7047094321)) (node (node (lf 10805829783) (lf 10201735192) (lf 10805829783) (lf 10805829783)) (lf 851282596235411612) (lf 1024091) (lf 3195149))) (node (node (node (lf 7379382255801213173892) (lf 3506497) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044931881714614408) (lf 138551887888456) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 8412670170696942895236) (lf 13208364209916567371846)) (node (node (lf 46731190542357) (lf 3441003) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 120410282221763) (lf 7315693613)) (node (node (lf 32437539397651) (lf 14362386518) (lf 32437539397651) (lf 32437539397651)) (lf 12416639129) (lf 1761427) (lf 16711884985)) (node (node (lf 270365) (lf 15302008932) (lf 270365) (lf 270365)) (lf 69823216705583) (lf 6376087583) (lf 3162391))) (node (node (node (lf 1679533) (lf 3375433) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 139652339056726) (lf 102816082649251) (lf 102816082649251)) (lf 118210990497987) (lf 8121032807)) (node (node (lf 1237015) (lf 3473779) (lf 1237015) (lf 1237015)) (lf 33538661834789) (lf 663629) (lf 7449960551)) (node (node (lf 981871590655615122) (lf 1187847) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584825526706189451290) (lf 188022797295638) (lf 17114587327)) (node (node (lf 11476967587) (lf 117657945423896) (lf 11476967587) (lf 11476967587)) (lf 4228358193) (lf 140202699579599) (lf 3457315)))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 102266795671606) (lf 30239724199971) (lf 30239724199971)) (lf 11880144576919061954627) (lf 7181459491)) (node (node (lf 139273) (lf 3473751) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 139654620758136) (lf 15906218155) (lf 15906218155)) (lf 12101532530700077006856) (lf 59930565173291)) (node (node (lf 118209782210711) (lf 3359103) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680279) (lf 14027448523) (lf 140203773452463)) (node (node (lf 2214846491) (lf 15301927012) (lf 2214846491) (lf 2214846491)) (lf 8389107765) (lf 977398781112287384) (lf 3416479))) (node (node (node (lf 73735) (lf 3522875) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 126456320278586) (lf 127005875364007) (lf 127005875364007)) (lf 97926681079912863791333380) (lf 130307497435301)) (node (node (lf 10134659219) (lf 3424613) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 8560262138234951729288) (lf 130857655943338)) (node (node (lf 119307280507029) (lf 10201636888) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136309) (lf 5436448841) (lf 1657385142991847472)) (node (node (lf 12819095707) (lf 12215001142) (lf 12819095707) (lf 12819095707)) (lf 1135011022027194524) (lf 696397) (lf 3326221))) (node (node (node (lf 237573) (lf 3424579) (lf 237573) (lf 237573)) (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (lf 47833655337027) (lf 13208364209366475784230)) (node (node (lf 83418980732527781374738436) (lf 3211631) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 401453) (lf 129207314800843) (lf 130307900350669)) (node (node (lf 10404224882845128286226) (lf 15301910628) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622837) (lf 1744981) (lf 8389500989)) (node (node (lf 88521156264080) (lf 15704662122) (lf 88521156264080) (lf 88521156264080)) (lf 105015911309487) (lf 8523604047) (lf 3375385))) (node (node (node (lf 647185) (lf 3490121) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 136354072559706) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486173379) (lf 7047258185)) (node (node (lf 47830836387863) (lf 3375481) (lf 47830836387863) (lf 47830836387863)) (lf 11363464596172608782372) (lf 14027432139) (lf 8523735143)) (node (node (lf 4093878299) (lf 10201653272) (lf 4093878299) (lf 4093878299)) (lf 105015911211163) (lf 14564384967) (lf 17047716088)) (node (node (lf 29140078338083) (lf 128653061865496) (lf 29140078338083) (lf 29140078338083)) (lf 4228259873) (lf 1144036915530088606) (lf 3309861)))) (node (node (node (node (lf 1597603) (lf 3522869) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 119858981978166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 13624729795) (lf 59930162520101)) (node (node (lf 1187977) (lf 3391835) (lf 1187977) (lf 1187977)) (lf 12684992677) (lf 114912455614601) (lf 13355938164705535475754)) (node (node (lf 7896026205551422750854) (lf 3473791) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579666835947542) (lf 13893198023) (lf 1144045712696787118)) (node (node (lf 2080595991) (lf 15704580202) (lf 2080595991) (lf 2080595991)) (lf 95509714816837451367415836) (lf 6376087627) (lf 3547567))) (node (node (node (lf 1122439) (lf 3244351) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 139650460008506) (lf 12416508041) (lf 12416508041)) (lf 125907840311491) (lf 129757741613220)) (node (node (lf 1237139) (lf 3359079) (lf 1237139) (lf 1237139)) (lf 11879702695) (lf 58829979623499) (lf 7315742797)) (node (node (lf 6789122479188201341064) (lf 12214902838) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639449) (lf 114912791167120) (lf 2039929)) (node (node (lf 14966841503) (lf 13422960712) (lf 14966841503) (lf 14966841503)) (lf 4228341791) (lf 1024029) (lf 3260687))) (node (node (node (lf 1286289) (lf 3195205) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 138552693194836) (lf 58827831861283) (lf 58827831861283)) (lf 56630687899719) (lf 130857454854310)) (node (node (lf 117110136283283) (lf 3408241) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 1053962173263995074) (lf 139104127590605)) (node (node (lf 120407194837147) (lf 15704563818) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 14564368533) (lf 2089087)) (node (node (lf 3422855203) (lf 16912621692) (lf 3422855203) (lf 3422855203)) (lf 140200551866527) (lf 52232909938719) (lf 3490073))) (node (node (node (lf 9961593105864873607174) (lf 3244363) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 128658162139236) (lf 3020251173) (lf 3020251173)) (lf 8486430125394151096454) (lf 128108608659657)) (node (node (lf 47832446984211) (lf 3473785) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608667668) (lf 15906513101) (lf 8523735087)) (node (node (lf 270365) (lf 12214919222) (lf 270365) (lf 270365)) (lf 104466155389082) (lf 122609976533143) (lf 3162371)) (node (node (lf 10773132750418740527108) (lf 100067638165556) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 3825606689) (lf 778273) (lf 3227943))))) (node (node (node (node (node (lf 548883) (lf 3244331) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 119858847760436) (lf 125905692565667) (lf 125905692565667)) (lf 1441184869865881632) (lf 7181475939)) (node (node (lf 1433735) (lf 3424597) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 136354877866086) (lf 4094009381) (lf 4094009381)) (lf 40136939708425) (lf 136904835899593)) (node (node (lf 84023517546408279781031942) (lf 3375485) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101167217803412) (lf 6376005711) (lf 110621361574202983892762670)) (node (node (lf 10537361557) (lf 14227767303) (lf 10537361557) (lf 10537361557)) (lf 8389107771) (lf 119311441666201) (lf 3252619))) (node (node (node (lf 303109) (lf 3506487) (lf 303109) (lf 303109)) (node (lf 15503515811) (lf 138550679928886) (lf 15503515811) (lf 15503515811)) (lf 55530505150531) (lf 13134568226422340206628)) (node (node (lf 1543675923) (lf 3440993) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 128107668906181) (lf 131407546245323)) (node (node (lf 31338296188951) (lf 1089543) (lf 31338296188951) (lf 31338296188951)) (lf 104465954168982) (lf 16040845519) (lf 7449747505)) (node (node (lf 6375858207) (lf 17046683655) (lf 6375858207) (lf 6375858207)) (lf 139100906021021) (lf 122060489179290) (lf 3260681))) (node (node (node (lf 9739988966106397196292) (lf 3408193) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637717129) (lf 126457259802696) (lf 15637717129) (lf 15637717129)) (lf 125908377247941) (lf 61029808365607)) (node (node (lf 46731190509587) (lf 3539303) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 12175328519692063703115) (lf 68726792478765)) (node (node (lf 7969822190145161560200) (lf 14227767301) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639157) (lf 1745043) (lf 206716307046456)) (node (node (lf 270367) (lf 14630469649) (lf 270367) (lf 270367)) (lf 8523341871) (lf 6376087639) (lf 3195157))) (node (node (node (lf 1679493) (lf 3227975) (lf 1679493) (lf 1679493)) (node (lf 102815948431523) (lf 128657222615126) (lf 102815948431523) (lf 102815948431523)) (lf 98530627489893313900199942) (lf 7047274597)) (node (node (lf 6641530511650192507012) (lf 3359091) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840803) (lf 630859) (lf 1135037413930401964)) (node (node (lf 120409073901723) (lf 17046683653) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 52232641372183) (lf 1720444884026638398)) (node (node (lf 6644129827) (lf 102264782405656) (lf 6644129827) (lf 6644129827)) (lf 1144019321196298398) (lf 140202699612375) (lf 3277083)))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 136351522422836) (lf 15369412773) (lf 15369412773)) (lf 6644342851) (lf 6913024067)) (node (node (lf 1695919) (lf 3359063) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 138554169589866) (lf 11879686315) (lf 11879686315)) (lf 12101424440460528091144) (lf 1117020816129425608)) (node (node (lf 118209782161559) (lf 3473789) (lf 118209782161559) (lf 118209782161559)) (lf 31339772796951) (lf 7449731143) (lf 140203773485263)) (node (node (lf 12684861589) (lf 14630469639) (lf 12684861589) (lf 12684861589)) (lf 68723570860061) (lf 136903762026649) (lf 3318163))) (node (node (node (lf 1351813) (lf 3391803) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 117660227125306) (lf 100617059360931) (lf 100617059360931)) (lf 55531042054213) (lf 130307766132933)) (node (node (lf 3422740499) (lf 3539297) (lf 3422740499) (lf 3422740499)) (lf 4228243499) (lf 8560262142083443769540) (lf 130857723322570)) (node (node (lf 10330428900450345598984) (lf 1089553) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1515577) (lf 5436465225) (lf 1657385143260479568)) (node (node (lf 12819112095) (lf 12080021521) (lf 12819112095) (lf 12819112095)) (lf 1135011022429913260) (lf 745501) (lf 3244301))) (node (node (node (lf 237585) (lf 3522881) (lf 237585) (lf 237585)) (node (lf 1044936279761125512) (lf 139651399532616) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 8412670172895966150788) (lf 13208364209916567371814)) (node (node (lf 46732801155093) (lf 3457387) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 129206375243971) (lf 8389500973)) (node (node (lf 50031738724379) (lf 14630469637) (lf 50031738724379) (lf 50031738724379)) (lf 16711622839) (lf 1794243) (lf 136904835801273)) (node (node (lf 270361) (lf 15435874321) (lf 270361) (lf 270361)) (lf 69823216705567) (lf 6376054863) (lf 3211543))) (node (node (node (lf 918828892453732484) (lf 3408201) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 125358956118106) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 7047274569)) (node (node (lf 30238247673875) (lf 3506547) (lf 30238247673875) (lf 30238247673875)) (lf 33538661834773) (lf 630853) (lf 8523735147)) (node (node (lf 981886983952621714) (lf 1105937) (lf 981886983952621714) (lf 981886983952621714)) (lf 11584834533905444192282) (lf 188022327394326) (lf 140203773386943)) (node (node (lf 11476983971) (lf 119856968712216) (lf 11476983971) (lf 11476983971)) (lf 4228358177) (lf 140202699579551) (lf 3178789)))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 109963377180726) (lf 56628003266595) (lf 56628003266595)) (lf 13356277955) (lf 1876069)) (node (node (lf 270353) (lf 3490135) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 139654889193596) (lf 11879686309) (lf 11879686309)) (lf 119310502125765) (lf 61030076801099)) (node (node (lf 7895918115861830975622) (lf 3383707) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 30239992635415) (lf 14027448519) (lf 1144045712696983758)) (node (node (lf 2214846487) (lf 15435874311) (lf 2214846487) (lf 2214846487)) (lf 8389107757) (lf 1117012018962530456) (lf 3449251))) (node (node (node (lf 188423) (lf 3178813) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 128655343566906) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97926681115943859833552900) (lf 129757943210180)) (node (node (lf 10403094675) (lf 3457381) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 119307817394327) (lf 12080021509) (lf 119307817394327) (lf 119307817394327)) (lf 3825655833) (lf 663629) (lf 1657384043480219696)) (node (node (lf 14966579355) (lf 12482723857) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 1024085) (lf 3162383))) (node (node (node (lf 368645) (lf 3457347) (lf 368645) (lf 368645)) (node (lf 32438747504683) (lf 126458065109076) (lf 32438747504683) (lf 32438747504683)) (lf 56629748359235) (lf 131407277777095)) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 97318457409680) (lf 129207314768067) (lf 130307900350637)) (node (node (lf 10404368998033204142098) (lf 15435874309) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280857) (lf 5704818709) (lf 208915598770236)) (node (node (lf 1335331) (lf 16643981329) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 8523603999) (lf 3408153))) (node (node (node (lf 385055) (lf 3539273) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 138553095848026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023044291) (lf 66527500738633)) (node (node (lf 47832447000599) (lf 3408249) (lf 47832447000599) (lf 47832447000599)) (lf 11363464596172608782356) (lf 13758980293) (lf 7449927759)) (node (node (lf 237595) (lf 12080021511) (lf 237595) (lf 237595)) (lf 104466222637226) (lf 14564384919) (lf 2081020)) (node (node (lf 55528357404707) (lf 136349643374616) (lf 55528357404707) (lf 55528357404707)) (lf 4094107697) (lf 1144036915530023070) (lf 3326245)))) (node (node (node (node (lf 873787397950718084) (lf 3359031) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 125356540198966) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1630403) (lf 55531981545509)) (node (node (lf 1319057) (lf 3342685) (lf 1319057) (lf 1319057)) (lf 15906218149) (lf 128107668906183) (lf 109411845445267746617638954)) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (lf 11437233557518980268054) (lf 14966972619) (lf 1144045712428351662)) (node (node (lf 4228112411) (lf 16643981319) (lf 4228112411) (lf 4228112411)) (lf 103916399665325) (lf 1558297154224209946) (lf 3383707))) (node (node (node (lf 1237127) (lf 3277119) (lf 1237127) (lf 1237127)) (node (lf 15637880999) (lf 116561655005256) (lf 15637880999) (lf 15637880999)) (lf 125908377182403) (lf 1062977070777794724)) (node (node (lf 1269907) (lf 3408231) (lf 1269907) (lf 1269907)) (lf 12819243183) (lf 58829979639883) (lf 7315742765)) (node (node (lf 7969714099905612644488) (lf 12482723845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639541) (lf 114912656949392) (lf 25233924200)) (node (node (lf 8191210140627843104918) (lf 14227767313) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341883) (lf 8389304397) (lf 3293455))) (node (node (node (lf 1417361) (lf 3293509) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 139652204838996) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 47834057990211) (lf 127558852591782)) (node (node (lf 99516339658901) (lf 3441009) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 1053962173398212802) (lf 139104127590573)) (node (node (lf 102814874558611) (lf 16643981317) (lf 102814874558611) (lf 102814874558611)) (lf 34638710399027) (lf 14295802005) (lf 210015244632158)) (node (node (lf 6644080675) (lf 17046683665) (lf 6644080675) (lf 6644080675)) (lf 140200551833775) (lf 69825364451407) (lf 3522841))) (node (node (node (lf 1302673) (lf 3342667) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 136354743648356) (lf 7315234859) (lf 7315234859)) (lf 8486466154191170060422) (lf 15638257893)) (node (node (lf 47832447049751) (lf 3506553) (lf 47832447049751) (lf 47832447049751)) (lf 103916265447573) (lf 15906480325) (lf 69826438324327)) (node (node (lf 4093878293) (lf 12482723847) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 999917878962077846) (lf 3187075)) (node (node (lf 10773348923200854310916) (lf 102266661453876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1441185969646010416) (lf 6376005665) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f6e0148023108a21b4201849105a219ac129820f12a52f661db83d912ce2e2c48a879f11062db44a38bd78b5a150c4a74bd397a62f5619e893697a70cbc3a88b2304c71994014802317261a0c4a1826312ad2f4645e891710d92eee5c480f701da24ec5dd874d039e008c01281310fb21e5c42487d50f3e245419383b708022e2c4b3877307b2258c1c3893e9777073c011802502621f643cb88490faa1e7c48a893b17a224dc5dd839512c61dcc4b385d10ec60edc5bd4bd196f22c8c1a583b70ea210041bf823b06052d3601480230a7219bc5a64baf90de2eba5e7c7030ebd2f3616c82f8971f2eb44a14b8992962e245c78946978317143014b8f8b5215244a74b898a82252a5c3c1cf02612cf65a288b0965b255c1198ab692572d5458d4003839e000c5e0895e8fc700a40138b3c80ab111431b4003839e2e3c07b893b01da000c1db8b7900aa24da1b0cabb102d01561db8149067a2eec1bf83611711000e5c780f71276073c0ce80ed000601544b3426384c6117459688c480ab2e1c496892500421dcc4b1833d126e2c8c5bc822d044a08a41f083d912ae024449f8503070e01543cf888f117a098c5a585b7128e162c4a1845d0ad22bb42e3894e80ab015449580011246211420182d300fa1ee43c187e30b5a055a001c0ed033a073c5c780f7000624ea5e5c6f50fc3181432642638cca084c116868d0d12255c4a1895308ba015e302865080072e1c19e893716462de45c5822d12ae084c49b832f00ae24ac0018923122a246448d879f0f2a1e5c42288a3105e230413187e10806174416986f50c0614c4396807d0c9e1ee439c860d0f060d9c4028260966b2db44a348378ea620263ae87768fc30dfc181820f12a61e2e30286f507ef199c3274263922a1e7c422805512560004491893f02aa2cd43f087e30fce140c3bf87830f1620dc3dc880900fa1c1413182d30805098e48e8799102224543cf88b1126e0cbc02b80550052009c001837f07ee0e7418182b9041e098c4a9860d0d8218aa5c3c025004604c43ea87d90f3e1e5c48a8849170d2f26116865c978f0f641bc4b8b8ba21d8a5c3c149080210145c389670ee6258c5c5838707b224fa5c3c0551256000449187630ec2178c2ed82ab170d2f160e78bc0978711cc32d4bc1868600940118ba8977f08b45ae4bbd968a228a5ddc027004a008c09882fd176f2ec43eb4b8f80aa06740008923171e0c3408387cf0f061f8c0ab8bb712952ee61648090976f15042d4894695e32bc448a4bb59762211a5d9c7dd0f3623fc3a14bb1921620525d7c029004619945d6c53909292eae48588b297531d0c09888ff174f22b43ee4ba595661bd45a44b8f971e252a5d1c4450c752e86239857e973f1bfc32a4b9d903e2e6e48b884497331e5c47c4b9792061f825cac8f911f621225c9c68d16952e3e49d8337039e00940118b8f02612e463b185110ec12e3e3eb8795110a2e3601480250ab215044a34b8b86fe0e1c5c4c379127d2e1e03e81570f722e1648287e297071b243338b18970315a4287875e96ff1e7c48a876296fb0e8c1bc4b7b869e0c9a5bcc34b064d2dde36f806e96eb242c4844b738b021d425b8c34f16df08b41944b6d805200942ac4b6b95aa204a5b4c8b30c9e1e5445f4b598c0a2d625b3c5cb0ec52d8e5b182f4903b1e7440e4b6196c222125b2c2f916c720545b0c79516bf23dc3a14b47968e1d0a5aec34706512d6e3cd888a96b300a4013862916af22c4473c79f11ce1cea5aac55916a722dc471888896a322b440d4b4f921622125a6c6f5092a1d845a2886c96970d543a84b498ec22d1e47a8b45922e24525a1cb1d11e92d0647c88fb11bd2cfe22d864c967b18143144b3b90e6238c47e4b3991e61ff259bc79f10592cd6496892507ae0f540484b3385b62cc6013802505f12cbe22284b8965b124443ac79b10e92cae23285690a221932594c89311f6246a433c8f310cd2c9e2ec8b2588ca15a2580cb0110292c8e1a5832896431f9c46b8808963f0b6c1c582f4963b245c45e4b1b885e18a258cc6050c4d2c5e16c891512361e7c3cb8813108a208c17b840102420c7258ac2a504bd2c4e43c890310b52c4631d863909fe1122583c525160d2c3e38a852501212c3613986b49617181c35c869c9613089c341865e9193245c4644b07859a0242582c21303e12c0e4598b01921623da57fc0ff01fa2b0257ec8251187238c4614afb91be1cba57cc3dd0bde1dc257bc799116d2bd607b831c95e71e040054af18f3e220a577c6890c6d2b6e00581fb15b52bb62a8854f003d2bae1d38ac895d31ac435a82a109f201ba573c1f303e12b963dc8ae380b61e0c3d64ae18dda193a56fc77d00152b760058adb80b61df456cc9030f552b5e3a2831b11ea2b5648b881e95a719cc3134ad1911e1e7c567c8f50e7d2b362298568959722f43264ac98db61b640374ac787961d82562c6c915870e543ab4ac18432086c55fc00b00fa1e0448287b8957b1ee403e4abb8f2e243255cc4190d5d2ade2a5854d003d2ad6113865e956719b43a04ab1845a197a557c6730e812ab62a2854701c6007c555c203060d2aa619c8742954f1d0c19c8a21154b19b439f4aa38cda282a550ca9b041e2a7254fc66d14ad2a76197830315370ce419f89fc95332a6453f8667150d2a66339866d14f5) (q (ReplayFast.packedGroup 6 0x1c9c5e08770985f1cc439b84070de213ac0e68ae595ca01f2616c37f072a1d6c4ee4c2b8142027c04e8253027a1a1406089bd0b2614e4071873713620fb417b431592da24b416c831517ee30a61438c2785020ffa576c9c5184e26b42b685c713922bb41978353063e0b644d84aed814202744b889310492089c5764c27938a1cf4051809d023e166434284b3184b114c2b74ad980b62b643fc4c0f81ee15ba5fbc1dd05c20b940fe87ef0efe1df4401800b081a1a6c5fb86a2981b0a1c14084068f5b03dc18f448593aa181c35c86ed09091e3e5e8848c890b199c45981f312da24b4050809d0126189460689d90e7e23d447c88ff0f3e1e5c3cd88bd11be1f74327864d0e5e1cc410981d9081613ac2428505050209243d6832f136207f41a983470fde1fc43fa89ad136a1dfc3c1878f181e1df43d1885f0016012421980c50259303621186670c8230344de842f138216044e28acb88ba14e439788db122e2b2a606c0a301420274041808112e21614346824d04a612cc1a78c0c8f5b20544b6892d01420274049873f11ea23e43cf8797103e22f446f864f0c9a1cbc3988213081613ac242850504920cbc61287830f021eb442e800b00b610cc16f80c703060bda612c2a712da024c3dc87fb10ca01f410e8467078603fc611c2d906393086352869d09d2130a60fc1c70786101260ec35504a5306e06582f69833033c2ac4c17839e180a60ac3810801304e4b6892d01260c6c19081dd05ca03cc55f4c11839e04ba607c96d125a024c07780f31581303611b801d0901302e3758c098426193a603c33f05b60e0417a4c058f56016a601c251045a26d2600c253065e1d0a5ffc67717fb10bc3124bfb955a18925fcc3410e852fde158825e96ab2d543124adf8efe2b7a5fac45d0ad12fce06782f690f3240c43c43b1883213dc22743af876201a41d74bf1845a09425f7ca630cce29925f6c63b12a92fae536858114bd2fa6473890697cf11c432d4be1867e1d0a556cb030e7d20ae111824e8f3300043cc882b17c122161128328905700043cc8aad128e2db4442879511ee1cfc415800101da2d74116866d12ad2f9648d8be397321cfa439c8e310e52ab60008799155a2f8619f893696932d2439f4aad865e000c499892500422ab2415c33912751e66000882b17c200043cc893716ca24ec076854112961d0c47a88f70f3e1e5448a8815166624fc19383b707b22e2c4b34be180021e6449b8b651276000c1a6893297af1adc31b4b8d8426198a491c92316d92da6119832896c3114c3314b5984260c6a59ac3cb17152cb6155840495e32d3c47b492391161d043cd88fe9057251c5b08b6c8f331e64000800312662494010874311ee1e544428b6d155a251a3e6c04b02851e66001835312650fce1e2876087e319441a2c21306510c3e3cf888f0ad104163ac863880032cb44af8001020a199434486830d1a254c4ab89430fc622cc45a87950f2e23744868ac512c61dcc4b386f50a721cd41f88798820b0cbc0018933020a252c3a8858f0b222cd44a38943110a1e5445285b712c61dcc4b3853915e217441f9860284c72d144834105800624cc2c48750800324dc596895f00020cbc5b4874901da041449d8b230e92098a082c66506221a243418b9312a6255c4a1860508ba1f8c5e286508003257c596832f126e2da4001800112460c3c08287cd0efe20ac1a2430f8cca0c3c344868312a62d644ab4b69800624cc3a8858916d2252a59ac58f16692d3635b8732965b257c5c68b2d126e000c4998027004a2d342c78591128e250c5b68be10b6e222c3ca89630f3622943b9881b12ce0bf429c8af10ba20fbc3014b4d97c62d3449d8bd7128e16dc4b1877317ca1d425ebcb4d12762f8c3a88bd70ee62f964b380ed064e0edc3cc4bd797ae258a5a6cbe3165a24dc013802505b20be440988170f3e1e5c48a890d171e259c3b989630ea22b145a64be380060d644994b8f8ba22f7a5c6c95f000624cc4a58589171a15044a38be10f2a21bc01480230ea219943468b8e97c300a401288850ab12e360018933165a24dc013802506a224ec16c82f910361e6c4458b8c97bf0f143b14bdd88ba2f6e2e88b8b17b32ca42b4489391f6224a5d7c917111d2cb65968b690e92199434486831726254c4ab89430fc62eac5d74b69800624cc1ab8bd912ce1dcc4b187510b1e2da25ecc00312660d5c0768bd90ea22bc62c7894716da2bc45c54bd9876e0f145bc893a965b252c59689670ee615044b18b698b6e251a5a6c68912a52cb64a5800312660d5c2c4875101da24940108b6912762de459183b70d1a250c5a68b2c96d3199434486830f32254c4ab83190c0a1bd45b487e2978b2c7445848b7978a255a3ccc6650d121a0c4a989570fc61bd445b87610f3224725e2c7e312a520fe3de88d7107d20e64828838977718343368b8988ba19325b2c027004a0b645b2400380062f144af47c18052008c33c8bac8f2701f43c987c0905b1d94093c4050e4e180a001cb8901ee24ec00180ed1776049c4164bd587160da2416c82d17a92f4e29c8602905b2f4c5bc8b2304260cbc08f822d12ae0edc41689630ee6259c5c58b4d122a250c3cf858b11062cd2416c3b70e9224b4492802117b224fc1c385b7128e162c026894308ba2f6c3cf882d117a0da439c866f0ca1) (ReplayFast.packedGroup 6 0x18e25dcc0411771348616d82d91429347e4d080909a3b169c21084da98d718143038a84890b12146358c5e8f6f240c3db4d1b8832136a68cca750b16290a68bc64d178a189268ac73b18d615a2689c67313b1342e09f84531a15344634284b28fa701f408087bd11ae1f4a687c3b70ee1343616d82f49a1703b42b74d0987b20cb2683c77313c1341616c8af49a072744332866f087226f2658c0a3013a114c22e8cb09a03199c3124cdd8b163372443c8fb110d22d647d88b499ff15244e247d991f61f6267dccfb123921c647d887099fb2434411831c905321444144cfb9186193267cc73d0ef533de393840499eb18143648bfc99e71bac3974cf181760de2677c3b7080933b622e8ceb8ad21934674c8c3112910e6051809d12e2020c25b84b908721202673ccd510953396341875099c704fc4d64ce18d06337e113865c99bb1a1c5974cdb8cca19e44de8b2f814602745974cd9923a335e39a8cd591c62382669c66f19a31174667c539091933363b9871c999715044e24cc9888a1a2c31b4cc7841e2d4633f863a9117222c5a882f6998b0efc3b04cc38dea330622e8cbf97b21d7a65ec0f7066e317c1e28c6d0639154e00c801d0aa52bb64ea86b915da32ee3038626997319fc31b4cb7863a2bfc18d47bb8f7601f265ac0f7196711742b748ab915a22aa658c4b1137932be1a88cad8d1a1d4264ec09f013a0d5c2c78c9c995703b42b64ca998c60de2653cbaf1145329639c864e994714e437a875f19431cbc48ac915193f245c46d4c9d81c6051a64dc6f50cda32665f2875e992f0d440a24c958dda324e306864c99230b6417a4c8f813e02741978339068626d44d6810f0b060512646c4230961322e375875e99131bd43af4c878b0a320a642c91b0ebd320e3468c81869e1d4263fc67b0e3d31f6051809d08e61a042c284b698f71a3463cc5850ea131de06782f898eb0f145ef831b18e7246c411c8fb104531c648d88c191f62302637c38106d131b644b88ad104d31ae448890b11d131a622984b098cf083c1834c65975e23d2631c07f00ba318605f816c98bf03dc2b64c5d80ba24c405c80ea98b3316417b4c5b814202741a78bf098b32ebc4094c578ee6277262ac6ef0ebd314e2a8816a98a30edc3b148b3869e0ca23cac6730c0e1cfc47b87951166313e35c8626989b0dfc3ad4c0381420274197833b1805312e5568626989319cc3a38b030c4d311e3b989d8988b08cc3314c438466197a620c1cf17a530fe1a18742987b0efc5b34c3b877e30e60e78400909f0d0c3a2479d8f3a213a61bc6ff0c9930d63778c2f8ba21d7a0a5c9d50c0e07cc0a58795117e2bb44ec8c2f15da1d344ec4c33885e2eb2618c2e1063930be050809d0492094c10986650d062b844e84abb957622d2616c34b060530ae29c872e982714e439b4c01814202745fbc34f04a52bb60a5879511ee2bb25e0c6690e7d2bce22e865095db07cc050809d0e7e19946004ab7885a189240ac42508aa12423f4c1cf02551f7607b87b987720c723d5c6b70eb51e7e36087568d87181c36184310c491e6e40f89170fa91216170873a829707cc050809d090a27440a589d90d061d34129414b82962754459877e8f2f1d641bb47838dd6196a3bfc6070d7219cc312414b890a274445981f313aa181c30b896d125a028404e809300c2017c31086230dca052c4da822d049a0924342832f068e0d344de8747136226b45ff842d084a23d447c88ff03f207ec4e0879f0f2e1e6c44788490fba15044e28783062a016c3d5877f0efa002c061856f090e04b23c1c96d125a024c07680f100161df43bf87ab00b607241c9840103970edc196414b8c46188421189d11166181c4b6892d0e7e23e43cb88df02961e0c3dc832f0fd226f45ff84250a72270439b872f0b06072c37989ad03b2087c07787fd80161fec3c0c9050f011fa6051809d0d0a11cc25941cb8502188439f88f90f2e237c45388f50f3e207c311860712da24b40498bff085a109429c89c10e5e160c37886ef0de626b44f08c1301e60edc03e87b70efe1eac02d81cb17811ee60f980a1013a25c44988249044e2ada3c1c6210e7e23fc3cd87dd11f21e5c46f884911ea1e7c40f862313a2232c45981f30c0e25b449680a1013a1e0c3dc82530d0a26f45ff853913821cdc2c18281135a0cec18f82d917ed1ee64b6892d065e0c7c16c89b117ee0d4c14382810f0f26b40e784068f07188c31089d103e625b449680a1013a024c10981d9049a0924342832f137a2ffc216853913821cdc397858305020aac4d6821f0ff21dfc3d587ef00b607f418ac0cb039604aa0a5c6210e7e23e43cb88df11ea1e7c3f4862313a207cc4b6892d0142027404989c5062a084c0ec824d0d0a26f421684250a721cdc397828105561bc410f87f90ff61ff43bf87830f0e1eac3c087bb00b6002c03e81cd01fa052c2e983c303510c564e286210e7e23d43cf888f103e108c39e81f30142027c04e8aed01da03dc4d68315065e0cd4129813d13621a140718592862b27140f984230c46188439f88f50f3e207c4478aed01ee26b407e80ff01da23e43cb88df114e212439e88cb102a181c4b6892d01260c5418d83b718560d4c4d881f903f60f141e089e1185a30bc1fa8bc10e5e14e429889bd00fa16343dc89c10f0610a45794bc18dd6))) (q (ReplayFast.packedGroup 6 0x22c2fc45f5805e00b418345f18bea02342f8497d811202142fc49798376045a220c441096125d60dd811c92e31aec3648a7c92df16b4537496593de03dc50e49518b5a21a21b0c3610ead24c6035816a9253010c0208662924b1abc47d86e8922f162c485c6810ea124162c589038d0e1d4247dc6af052a1ad2479c2d91b7123c63398aec91df199c5e5401f929a007a476c94911d923ae49e88ea91d3259447448e392c2238a46bc96911ad22b64ae88ac91432514450489d9272227244dc9351135225e4ac889691032554440487b928221ea434c95110d10246498809090b324c442c4857925e215a01ec02b007900ce49380329087008442142bb805e35c2147c2bb051d0136015804c808f02540234049812a0122023c035008d012601a8048812324a40484017802e024200ac0150121004e0098090803f263400f48ed9312007a475c97d003d23a64d2801e91c7268400f48d79352007a456c99d003d22864c2801e913b25e400f489b92ea007a44bc999003d22064ca801e90f7260400f48699322007a42cc971003d215e4b7801e810f021c00f4085810a007a021c043003d0106020801e807b00f400f40338066007a421c925003d0226044801e807f00fc00f405b9086016a005c84300151fde42187f68f53210c3d4407d914201f23c6c8a10f19215645088688f63235c3d8479191ae1e423c4c8d70f111ffe46b87fe8f4f235c3d3478591e61e123f9c8f30fe51f4647987d08f9323cc3e447a591e61e92429c90510f5201648288048fe324143f847c7920a1f1a401c90310051fe648187f88fdb23ec3f647bf91f61efa428c90b11d11f0e48587c2906b242c44e482f921620ba40fc917113502ce42880b29023214441a47df90a21f7a3dec8ad0f79203e4568896882b238c20a42b991c60ae2146c8e3051907a647181e88e7723c439d480d91de1cea3f6c8eb0e751fae476873a8a272204289441590ae10523e1c85308291efe42a84148f7b216420a42b990220ae23dac80f05710a36406828c83d31fb40f441a98fd606a2059c7c3016501f63df807c8f631ef403e405b8f6a016a3d7c7af00b51e463d8805a80171e44005478d8f1a002a3c4c78900151e163c2800a86770cec40f4b1786662c5a68bc6051a2d2bfe01b8afe958300e45604cf58cde33d23bec0270ef934ae3028d2a862b0cf418a4bbb8dda2eea5cfc60d173d358e1ac8d6296cb0cd45b24b0f80862c3a081c0370205035601280d481af009406b41fd804e07f20ffc02703fd041e01b8106820300dc080421f8072087a10ec0390439088601c822088cf00ec233446b807611aa234c03b08d110d60148434886700a421940478046011a024c0230091034e01280d298f31a1c63c4d71852235c2147c0a1051d316e3418c5a8a7b028c29e44818086120223dc04308f511fe021847e88fb010c23e444d8062113229fc0a30a7d14ee051853a81cf00b407340e9805a03a2075c02d01d5074e04f81d283ab027c0ea404d807a013258ac27b16292c1e0218b06822f00fc08b411b807e046a08cc03f0231047601f811c889300c422442d781420b5a0e8c09f03a108de0208236889f00c4227444b8062112a228c03108a1084601782109ae700b46b94d1b89ee346a1d8c0310761223e3448750903f03dc3a188f5122e207c4478321042630943304dbb8406082c13b477d8c0a183c308800b03fe1df448187ee9b731ce417181fd0c4d0a3e14782d69b6f073c19e84009b6b01b41da4db388f2198a6d8c4d50d5d36be32f8213063631cc3b04dad89aa1c2c35748f9923623ec47c8bc09b5713542944da9977a180a467c8e3119d369e02581469b4b114c32f481791f6205a6d1c6bb1b39232e48588ca9b43110c31f4d9f8daa1abc27b86369b3b1d0c48488f69b3706dc1bc4d9984d60dda3dbc7b700f9365e14a82769927117464944378926125420584369b2b0adc15a831a9b27175c3b147b380b622843d94d918bb615a26c7cbe311bd363635d87569b1716b45294d89884612326c3c0451b0b0b4412948e191c2238c4544d8385b203dc199831f18da15c26a4cd490e5d360610980ed063d35fe3028a54907f20fc03e4d7d8f461e063c0800a90bf228442f4d7b85520a9c18d4d7984e20dda6bbc37f06ed2176482885c9aeb1ae452c4d73816e061c0754d7183da08426b7c04b027935363648d4c9adb114c25b4d6b83de0dda6b4c27706ed359e3758d6588a6196a6b1c04b0b2205126b0c0f713d5357e109824a9abb2ca462f426384c61d5a484c90b12121d5a6adc6eb0ee132662e88c989ab30864308864e9aaf172c6aac6ff0ebd354e13983769aa30b4410982489a9f2d0c39f4d4d86fe1d5a64fc72f117b327c45e4d4b8e6235263ab8b7511b9351e22186369a8b0df41bb818915d1350e03e87b70f41350635b87368dc71b4c35846e18dc201b437148639206218a69fc22d064934f617083cb06d134ee119832c87cf01ac03486e487cb0f9c04583e497370cdc0e78c5f08022e6c4474d3999422b1a630c37706f60f5c6304d3796020bd2121c245048612e269ac5cf0c0634ce28285689a6301ac03683ac9a5f06f41f44d2d8a721bb433786bb0e5d34ae334874116861942694c3070606063c0744b11962200c431d4d2785c234961dc831a91d323a439d4d23840a) (q (ReplayFast.packedGroup 6 0xd861b082f69ec7117464a4c59819e316462f4f61828e050c0d681d09e231a0c7884f5f8ee623a27aec68108f53d6e3b989689eb310c42148adc9eaf04f43a6813e9eab074409e4f538ba2266265dc1fb19751b5636b86d500dd3d4607183049e9f0dfc1844f4d8ade33a43284bd197a2124a7a5c46308ca2afa7a4c3a9075601ba7a3c8290e753d162e285689117033c44585589e87105c2404f418b9e36fa79fc45308ba12d45274f3d86f20a4c1be4f3b8e5e3ce65a087409e6f0ab40f0825e9e6b0de41bd82c51b2d3cce107863899fb0f1416c8cfd15853cc65d588dc9e5f0c7478983c30f6d3cb645a88170c4e3cae39c82f49e530d2c5918325016a0f5c08b4f2787b20dda792c4e508653c8e5ab86249e3f083c36b86d506060c1c0c7806e9e37182c16e87ec95b707e456d4f178c160b7442843138d92181433386f51e361d84189864d117e23045ba88df0eae0fb439843138dea3c6c3b08f17076e1d7c33386050d923c7c46f88dd116a23045cc8b75163218943f1878b0eae084c2778183050e3c6439f87ed13ae0c4c17689b3135e3c861a583249e3300ec78c4f1f8dea3c6c3af86670d923c762fd872e9e371bd433386050d92246c48c891d116a23045ba8cd5163218943f1878b0eae3b7c14381d909de060c3d987f5158607f278ccae31e293c5e37a86670d920acc154878b117a1cc278ac50d034e2af2789c31d05660c7a788c22d069e093a787c0c305be0bda786c68b1e17012c25a4ae18c1a2b82784c015002e00fa783c02d0062158a782c09b012a12544dd4f03819e2fe4580cb0105ed3c060ed827d04c13bfe37d8459197d3bf60ef81fe9df719e439f4ef998ca1d0a77bc0c90f093bd63ef88989de71b243974ecb81923b2a778c81112253bbe0a9814f01a93bb616983fe97e70cf45f94eeb883a147423d4ee991262fd2773c75f18aa1bd45424ee586ce39043a04ee3884603042ac4ee199aa1cba76fc09b01321cd25bbc6dd16ed10ae215848c9dbb1b4c01780310c793b6e01d80370add3b6630688509daf1ae43124ed589de2b72769c7530eed3b4676785bd0b763012767c38d1d9b1b3c3ab4ecb820215b2764c1cf08093b1e36687309d8b11742464ec38d961b34760c7a50f5d3aae755848c89e314dc278872e9d7f184c3c24ebd88aa15a275dc0a702051a560f386949d73205c17b4eb78b22240a75ac5410a86372a67dc70308b633ec5e74eb38cca1d42758c54113853abe44985729d5b026c6e04eab975e21b2724c33d1c913aa60a1814503160742485c5911215325e0878589192d3a9e3e480d49d4b2a343038a7e9d4724843ce8ea1877e3a7e1c08db69d3b14e474dc17d0c053a6629a86bd0e5d3a5e12a83669d2b0dfc3d54e93906a167a748c4ed0c053a3e11a86629d1b08bc1924e899d121d0a6f8c03b006a37c44c14e8b8cfa2f0a744c8ff115637ba743c6d30eb53a162798ae29d071e742024e8186822fe406788f71762386260dc6d30c790e2616d83891835392616d8e489cff011c2494e7d84aa1ac273dc38d0eae09fc1b34e798a5e11642494e0585c2381273bc387187139d64d88013002e005444e496b8b6e362a262c4c510fe016c4b5800a833b067405681569ce7069c2e78abc9ce32e140ab4e6f802a238a5b2cb65127539b6053856c9cd71bfc5434e698a5e180a34ac69504c1000e0128023000604b2733c54914a13996056856c9cc72e5c6024e6191861faa5c0c5e31701397e28785689cbb178c5ec8bce9cb7181c5064e598dea282a72bc42f092139564298abc9ca7182c30487809ca317442b64e4f834a0c72726c1ef04e9392e3c2819d0fca055a724c3811c6d391e1dc8a289c8b103c4284e439c422af2720cb991061378618e8d951bc2040a71fc0c90ab138f6217862c9643055c59082609c77181c5334e398c261fb271bc0cf1b6e2ed417b4e3584d21ac2719c3811c63071c2004e2f85b60e24716c0d105ed38ae00b8013008113a634e84e90d4938a636b863c9c4f1b2c29b872e9c4b1f1c06a4e2390222482710c5b90b6a2b8a70fc8730fb538764e7899715c9386e30988509c330e0417b4e1783e6301a70ac10f064d384e431885a9c2314e45244e0f90f23012706c30f11e9382e594875e9c131e744904e078c1a33b2702c3cb0639380e30686ff10a2380648c875e9bff1f1406a4dfd8a4a11ea6fdc67b0cb537e635f8ae29bef03543c487ca9beb03b41934df382a62b726f8c539092537be04d80970c0537b63028607146a1c2451b49c99392005c009801510d137ae21a800b10c137a6302860714ae1c2452c4de78c0a181c538870914e5379616d88509b9f373c0aa4de38f0a1f926f0c7d10f75377e4c68ddd90a224626edc03b0a1211a4005886a9bb318144284dd790a218145324dd5940e171c5024dd394a6171c5284dd194ce1c245324dcf970a2af26e5cdcb1b9b172c2e88a609b9729b42e38a789b930b8418d4dc78b5a29d26e2c5ed0bde005a28cc5190a4612da6e1c2731a89370629b853115c936fe07b85709b7b06dc0b64db9888e18f26b8c2c7059607c25e5c2310cc52bb628c853c935316b45394999933226961df876293431bb434d499d98d61b04312499997be28524cac8ad110226463038624931b0f2c3b14989946a288417083cb06cd2616293871f1303) (ReplayFast.packedGroup 6 0xac7dec11d1ead3e5e175800d0022003c0d6887b00ce14cc5fc8935005a00ac7ab80671f6a2534175806500c63f647de453380ca018c0e881af03563f6a033c00d0022003c0338fe3001a004400788e3127a0cc43a188f515aa24043ce80671af614cc7f78fb5129a0034008800f035a21ec471893d06621d0c47a8ad512021e740338d7b076e14cc7e388ff11562ebc47b8bb117f224d416c892f124e018c016802b004203b409f81c103a206ac69a8379157a0dfc7f58e209af724f45fc893505b20cc4031802d00560c740768fc5027d14ce49e8bf9126a0b64198802d00560f046bd8f13080a03b47df40679f6a14cc2c9893d0022003c00688e306621d0c47a8ad505b2019c1e08f970635019e49e833105b23ed44a68011001e0034471874311ee2ec429989490b2623d456a8fc712021e740d6887b00ca00ac0178067063a0c6c07e8213184e3fb40ec821905ea25641bf8685049a0a3c16b8ff187b60dda7f6c74311ea2ebc49789270042390c2e785691e963e3622f87fd8ffa087a613c391184e0bd2033cfb50a66164c49e833105b22534008800f001a238c3a1894911ea2b547e38baf125e249c01083b71fde03f47f6856908a6019c44b8f4b0022003c00688e30e8623dc308885080cf00c40158011001e019c0068685096616a44348ff10bd617a47c680911fe708ac3304ff18ee21c4c29d4fed8e8624043ce88f7176224bc4938fec9fdf24f419882d91f6a25343a188f7176223d4480879d175e24bc493856d1fdb39cc49780210bfa38841c88feb981a0bd27e7c0c9016514ce49e8fb5129a0044007800d11c60cc43a188f515aa3f1c5d78bf9126a0b6449789270b1a25143d383c10a66001407e831f0ada15bc2e7845d1f833f3c3dd45338e8623fc45588f5175e23dc5d8892f124e14cc7398fc1157914ce2aa87c70a6607341f780d505ed14ce3e38555125e00440078021001a3fa406a82f707222b8c2a1853310d2171c3014fe98726060417b4fe78a8621a23d3c93d0022003c00688e3066239e43d34fc5838207440d781ab1eb539e61c981cd1f851e9e7da894d127a0b64198874311ea2b5418e80fd063615547e38baf125e249c008800f004200343d383910a8621a42e385ab0ad22b8c3d7845908aa2af410a87848f4f3ed44a6893d05b20cc43a188f515aa0c7407e831b1f8e24043ce88fd10e623dc5d88bf9125e249c17b87a707fd06b649e8fb5129a2fe449a82d9066224bc4938011001e00341dc8381035a23b47f3858f0b1a238c4a287431f8623dc47e88f5120207340e38bb110e62b543ce82f71b920c741ff80a70f4f3f146bd80d50f8a1f2c3db87a7008e39e27f3c00d0022003c0d68fe39e0e23b20d6cfb517f224d47f181ad1fce0d644b04fe785d60194031835d075a0e0449e83b91f6a25345fc8935066200b401587431f8623d40e08ad51f7a04fa7f1cfe317c22584008800f001a3f927f1c011001e00347f18fe58ee616dc4744fe3927a0cc41c088f7176234347da894d077223d456a8dc904263f1c16c89010f3a2ebc2aa892f124e00ac008800f00420034017859307fe0b441408d7b1c86173c12685690d0a119444b4fe18eb218f27ebc06500c60044007800d06fa0de413b83b50e121dcc7eb88969eb724f41988011001e00342008c1506fe3d6a7efc39105ed3f7655e83911c413f6e1bc8fd98ee60ed27ebcab311c53f5676080469fa71ebc7e8c7f303fd3da65fc8f689f1b1c4c7c64fcf9672087a7e6c2cd07d53f2e13883db06f93f261ca83fe9f8f0b6419883c301fe0c72716c3931c593f161688213005600bc332824c9f871d0c5ca84008bc7178c7e0c4590ad13efe0e0813e982b0cc41dc8c149f7b24f42b282d906620044007800d01da04740d9831d03720ee47adc37910f5186e30d8740835b00b4015800d0286051c0d6811c9d9b150400f4bf9801a003c008893d1eb6238c5fc88f5175e3ef44a48ecd0b523ec400f4fbd8022003c006854310d215044a68fbb8b8e317a7adc00d001e00447ad8fb991d23ea6008800f001a3ea44a84fb78b9e39a27adc00d0022003c7ad801f1f6b15044a48011001e00347d9c5a91f6315244344f5b927a0b64008800f001a3b34476854310d2171c65e8f5a9d9b24f407b81cf05b20cc44978021019e04ac3eb87d517622b545d782f7063a3c4c2b6856f0b6a16e41c88f1887a30f4418e81a50ec50e6e1cd8ecc9f5f0f44079831c9f5b10b4276848c9f571d0c632cc650add20ee3c8883a96d70c745b582f69f530044007800d0b6e150c4764fa7881a130a7d2c0ff0ad92fb63328031005e19cc5f64fa391ce23d27d0c3b71f3f17143b84e33877a38ca7bdc0ed021e3dea6c9c3cf1b2505ee202817b07fd3e761698d950e693e6e0c18f9982fa10027cbc21300ca00ac01782a304360b5c4ac868504993a5674a83fe9f2b1a2c31d4f938df617543af4f9185a636543984eff8bc63bfa7c7c3870ead3e3638a80909f1707ec1c882f49f130ad41448ae49f0f0d3449a4f85878a0c6a7c1c8e70c3e15627c0c55705f13dfe3a188e29efb03b40e0813c9ef715b44a64f79839e10044248b99187d3dde43a884c9eeb18243058ade9ee71d247b8c065005600bc7b7c24f04a60af416b4f6d8d1a22827b5c33d11353da61ac89349ecf16247b2c3590ea1)))) (q (q (ReplayFast.packedGroup 6 0x8416f82dd15bd00b60168f70826f0b441ff406581da0d12017c5db0ad900b6016802f00ca3ee2048cb4f0ab101964b08011001e00342fa88e30cca1d1c47a8baf11fa230c09b894909c6019c6bd88970d1e01947eb832509c625543028067001a084c114864f0f161bac4b487710b8a06ec7bd80910bda25e2032c011001a003c6bd889712021e7447e88c309c625540338065005a00ac01783b71dba092410983230f1625a41ec894105b60e047818401126a07046b74d7b80ce0194015802f1f8917d62fa8969001e003400881371fca25222fac5f5126a3dcc6bd45f59eaa25342e8813712920044007800d0bea22744b080cf039e16e47d986031fc604ac77a8e509fc70044006800f0a72228429585d10bea2274033896109c62554018802b01da03d41938329076e084c7ed8849112623042b4878b08a6256434084b29fb7073c49380211b6e10141c88fd985a63ab27d9c13712923d544a6800f001a00442fa889d039e033c0338961125e249c01088a7114622bc3ec8b450f3a04ac07680f5064e0edc6db840517220e447d4c2d31c853d56006800f002204dc7d98948826f0044007800d026e3ea44b48f55113615044a681cf0ba2150c4348fd90c0614e4783858b11413f6603388a71146224c5a2856d1f7e03b41db83269f530044006800f026e3ea47af4fbf8bb61d8a09bc011001a003c4718137113617d444e896100ce3efc3a189010f3a0c9c1db8e9f10f60f643bc4fbf801a00440078fbd9d9a3db6076800f001a00444b0874311ea2ebc7b64137801e003400885f5113a00b40158d7b0b0625345f088f5175e04dc09e80ed1edb3f9c7b5c5c70ad904de0338063026e07440d783269af7018c016802b1ec12586008800f001a0cbc4b088ed1ed6238c2fa8d7a9ed70cbc008800f001a17d444e8f6b1eab018c016802b0b1e3d824b0c32f0022003c00685f5113a3dac4b089691fb222447aa832f00ce018c016802b1fc63efa7aac32f00ce0c9c076810f1ca225324b0c00f001a00441978fbd12c217d444e833d126a3c4444b8f551fb63fb47b64f5580ce018c016802b07c23efc1918f549f7f0194015802f1f7d3fb627189550cd618140338327064a03b40878213129a3fae22e8f4c9fc70c8c09e81af03a13f667de8961065e3f647b84fdb865e3dc27ecc4e312aa0044006800f1e22225c3028b4f17560cbc332868d128a10bc58d85f5113a0bc42ac4f1180ce00ac0178f109faf0c9c0334fc5845a34fc7dfcedd04913ef6197802d005e0cfc7dcc30712713ed630786110f093e5e38785e90ee13d6e0cc819b0ec53b7615f82d69af70cfc44e4bed839e033c095495d917a1cd2271c4e312c2019c1a786891ee1138e007800d0022257444e833f09c52576033802d005e1e9e1a3830689c70044006800f0f4e225c016802f0e8623dc47e88f51196230c271837f061222741ca839107260e044748edd12ba18345f686ed0c9e0044006800f112e2574306887b168a3d6c6bd81e311cd35ee033830d1af63da63fd821c9eb7019c032800f05460acc13b87611e4e25a26bdc92f004220145718f3709d1138e018802f09c61adc31e4b2d85662cb25a8c1e303b20bd256ccad904392cb615383fe927b0d1c19244e38e8623f44618cd511ee232c5d88011001a003c3d3889700ce0c34497802b004200bc5f68d9d11d23b744ae86ed0c1a3cec398869b0d3a193c16882d305aa0784109821d04922ce4271834d068e201c3d7889b113a0e2479b47a7806200bc5a841ad85ca21420d5c42f0ab1019e008800f001a06ac47187a7127a06b40338939005a00ac0178aa911ea240456a879d165a0dfc1ff840105a207040e7893506a604f412480ed04260c823d3c00d0022003c49e83b910f6019c49c87a71f712fe63958406965b019c49c802d005e0c223d3c02d005e14ce1d18308835b019c49c832f0be906ae0338939005a00bc1aa830680cf24f40338969078a06ac0d68f6912421e746bd41ad9f6a253403389691f2e24f20d5cfb5129a019c4b485d1127a0f145fc893505b20cc44978927005a00ac01087a70a662f844b0858f0b2225244a281ab1042209c4118bb1101e212448d8f9b0ada178c2da8c270eca03b407f8ae3027a2af40e08b2c835724f416c8bf9126a1e9c0338969035a0f141988063005a00ac18e80ed027a07040e881ab1ed224843ce8f5a9ed324f47da894d00ce2e3c4b44533927a019c4b48fb50a6625323d3cfb5129a019c4b4893d06620044007800d1ed21e9a7cbc82312eb246c5c741ad835a06bc5fc8935005600b40dc813d1f6a253449e806712d20cc4008800f001a0d643d3c8e30e8614ce47a8b45171d06b67da806717f224d4031802d005600340e8811d07d604fc09e82bf059214cc3a68945127a019c4b483c51f6a06b2299cfb5129a019c4b485d1127a0f145fc893505b20cc40158011001e0034017859111c61d0c12688f50d0a2d1456a8baf112e1d9418d864b0ad106b63d3859280cf3ed45fc893505d600b40158011001e00340d6887b00ce14cc4ba83dd1f793d5e29c873492eb0bac0068011001e06b443d80670a662fe449a802d00563d5c7df808b1f2e20a4480800d0022003c0d6887b1f6a24f419882eb12ea06cc7eb87709f7f0bac0068011001e06b443d80670a663ed45fc8935005a) (q (ReplayFast.packedGroup 6 0x336e3a088f515aa23dc5d882d90142027c04e84e305ee07cc060824d1b0204fa310c083010201fc2b2830d203e0d4c73a82d9065e027c04e8fab01da04fc0608621138219cc66d89cc8c431d0c47b8b4f1762338c17c84230c4207cc31d89cca03f027c04e807f20353eae051809d065e19e44de84b708a63eaa80ec09f013a0d240a24ce3813e02742ac80c1019e338a80dc147028a02d408e501988ba0c3a80bc73d0eba1de280ac0610ad232c420d844ea027120420e86aea0230e8c1bb500f8d721a6a806c2730d6540161838303031e4012805c30320130e7c1d0806ea00f0c1c18186390c76063c27f9005854201ba46cc79311b1400e3418b4a97fb1ae45fe50018aa2153c4754dcf8b3e067c0bb8dce9fff08ac32e4ffd936a0054009801711d53fee2fe8fc29eb71d845c88f5b05562af27fcc029004e18b27fbc65d0cb611bc11980429feb06b417187849fdf18747954b8d955e2c0c3bf4ac787962b1c18d86eb17193fb606e80e502d93f9e05e89789fcb26b400a80170026226a7f1c2d906620c6a7edc325065206e408b4fd78dda28327e2c05f00ba0f641d64fbd860e02e4694474f81420274126874f04913ee61a181cf155e24043ce8fb3989a10027c3c96d012624b43ad837f1eff100420382a91ef70b545724f79881615a27b9c08100fe020c2a185690b8e272276ac74712021e740e78c0d11ea2ebc2aa896d0126020403f892d0106102c7b985470a8a150c42c89c903ae171c73681811da93dce205874711fe2e9c0e78131090e13bc21988610f5201227b8c6b70e463d263ad837f080d3d1619786650e8e23fc5d388f71762120c7aa89ad069a3dc44da47878c2e0cbc17580a1013a1e1c7a289d10c0a19a45e08d2b11ee23f41098bab1186093432681f305761bac58c86b70d6223c27a2c32f155e23dc47a8bab15aa2ebc4788709178619745e489c5042626d416c831b076e3d143b84787865e114c3c389d1155e23dc5d588f10e12196a3c3c09d0146114c25984230c2e0cbc05080610c0a19a45e088f711fa24045d588c30f3a189431486b703e6052c12682130c9e1bac3918ab9089e1d6c2c6837f0f0d00360068f489e1300347844b77801a2dda36ac00d0da93c7e0068f1e9c5700347154dc3801a370a043c00d010d25f6006897c810b0034042403f801a00fa044c00d011101060068040808700340214929801a24a26a2c00d1a8934a60068d2880df00340374ae9801a2ba2564c00d15912bae0068aea9ee32f8447a82d90d0a27447b6c60511cd3d56049892d1e23033c0e78869026238843d180489e0f1a144e84ecd89fe112a703c6ed1c0d35ee2ed875e9a73181c69bcfa30e7d2e1e342865e96cf163409f4af189ee13624b0c34d02790a6614c82d692b30d0c7bc4955831205aa4a6c6c916312516148827489c70cd416c8d370e81072600686d311020724471885915920eac4a284e3155d24e6384866289c7003447a8ad511fa335447b8bab0da622040e488e30ce6216456481710d6e00cc42b8843129223ac49c8f3b0e62389c29882d305aa30143d984e30fea23cc7974949801a010401f8b5c928b0cbc1a1830501be226a49cc00d0392238c369888110b22b2435b800d06722abc480879d11fe2e9c47b8bab0dd60eac3398041008600cc42b88430cc6225c58c86f703e60c2406080df01ca226c47681cf181a1be4497c12b01e6390a271c00d06722abc47e8cd50ce605c401f803d0066210c79d87310a720b544508ead01e603fc44d801f06a6037c2c3814283931dcc0e4434586aa0c120e4c00d007e010459188eb10b22b241d586db0d6e0214043803d11ae0fac16b8355060a061c5be825110f61994341868d112e228437a85391a71066e2f283c90ec90246218842915b5019e5958463098e1ef2016c56f0a1a15b2015c0f50ada066c0954021801a010401f82d905b623ac684887a802303dc095400f95e21562006c067005a3e1c0168067001a0d1c49c400d801a0044007802b12b22584048802080c706cc08b4021801a0044007802111da00b40e4837f070221ec5b3800d001e004401088ed0a86019c015895900c608b43bc83d9178e0cb40d9816c83930034008800f0056256478888e300ce00ac4ac822d10920034008800f004223b46db83b71f7a0cb2048cb991e223dfa010c0cf09c625544b0802110d22ec447b80908043258404888f711fe2e9c01040918022003c0068067005a0d3c47189610e85008606784e312aa24bc0108b4f176207247168345012100ae0068011001e019c0168347113a0d3c471834d113600ac4a484e312aa25845e088f7169e23fc5d38bb1019e21a40e48e2d0122138c4aa892f00420d16218842f15c61e8c0248b868393033c2718955125e00842ac8431085e10a41a287a1180a01240e4813090d30e440fd82fc8057138c4aa8011001e0034033802d069e238c5e088f5175e150c434802b128a15044a68d6f88ba00c62e3856880570044007800d1d9a0034008800f0a8621a40168067069a226c0e784e312aa0d3c4718bc112021e7447f88ab11ea2ebc1a3889d12c200c40158f6d1ed6171c07a85690c0616bc229852b096608fc0e58fda96cf1d34783483f907e0f4a4b4c0f50bba15b24a0c8f5168a2d9a49ac1150659249e4498e508beb1bfc3b04345924e) (ReplayFast.packedGroup 6 0x2abc47e8873091a10bc4e0808311b21adc357841d0a8211ea831c60b03b2189a46cc439189e26f411089b50a72141c45388df19e22764109848b0cc6114c19b8aaf11fa21cc79d82b51092123421688d48e0f236438348d58e6e27843488641012624b40e782d50c06171482487710e0e0edc46a9077080133c62458cf09f8310e44f086c918ad33c6109883d8d061972283c2130916197411089b5066e2e64557868313b1122e21c89e1044226d419b8c4f137a084c30b80830dd61c244ea85390c0e1ae439788df116a2e648128aaf1382276434185410cbe41ac00e847a844341d4041808100fe3f0473a843913c20d0c62789bd0cee0c34109864112da024c49681cf0e8e23dc47e88ff12022eac5d88cd510e62e9c455879d20c60cb4076812b025e0c540618cf1056608843fd88011672394c41e848b034e0f4c03e8c070a2214342838c0d091a13c4571448b8cee024c49686031d22122c3d781fb0c5133c621c89e120c6073c08f807f00ba3a7c20089b906fe0de4678816d0a92045a831c3b707b23a7c4dc4fc18686084c5ae834701da0c941db8aaf039e23fc4808ba70f3a04ac20080c106fe0c12627c213189e26d4646cc5b13b2418c21c89e118b6276455788f711ea24045d58baf0f3a323484480ed065a0edc1ec89b91d3e2d744d84c8d88722784051809d0cc61c244ea88f1191a1dfa627c213066e3f0462788271052203c4808aaf13b21a04844865e9f83084c07b908c989f10e44f083370426028c04e8fc105b226c462789d9155e23dc47a8bab175e4224331870913aa23c46468b8ca113114c239856f1389313e3408c4ea107108c25c4c4f814202746274fc184261904789831d076e42244ec9083155e23d45d78fc1211b27145c3c473170d422e35c87309f8307644b680930ada00b42e98fc0a11310e44f08c7d0d02271432e865f0e12114c4ea856f0c0e421e42888909ee73dcc4e25085975e3dca841c43913c22abc47a8baf0f2a275438487710cc6171422984731b7e2712840c0f7199541fe0f98c4a8897158c2a2844aa03f31c43b25017896e105c2274c998b5241ba21cd01f202e326437a8438a0fb0f245c5507b850a0a2c2034e698baa39a283cc3c90ec541de0c18ae2887310e480bd01713b110e680f8c5b0872199c4e8507598b6276264ccc5b13a12fb6076810f17da26b221cc43913b21cfc47a8b4519314056302864e9933020403f80831932405221cc439203e0edc83b891b112641d472880ed16f541de040807f010630bc80ac9c50a92405283ad077138940564e485cb0ebd2d262a189c8887341d44e886051692276483b89c50ba21d9448d87d9102e224c4608bf50c9e084c4de89c513a240544e0858b0d1a10e280ac9bd0ba2407c30b808100fe020c2aa8e5101da405459185911cea26b419e8f54a0ef020403f80830a9215044e485a9138141d680f8c5b16922762839c6c10c0e1e7c313837f03e60c0a838c6cd180920e641c8abca0df2724836c5510a9e2162835c0a1013a017c126825106aa0842833c0a1013a094c0f58250a0cb172c5ef447d883a11f280fc75d0ef21d74050809f013a020402f808320ca270480f9067135a0d642c48147016a2d2c5c987770cca1a0c4de89d10e3e1bd43028f310d6e1ae44ea86b10eb60c041d18e4d0491419e80f9065138226d4040807f0106419c2e585491391419e19b81cf078a024c4968bdf1236247c49088b5104622ac3ce85b90c06100420285370a620a0c39590550e5a1ebc7d787f311e520b61e2889911261e74453891b1059407e4da89c50ba2407c4d6897598be224c4ba501fa0ca27044e285d1136a0f14049892d023e0d6480f8591137a14e433a842f20d6228c46d886d20ce180c24a83fd008e1b3471087a2a0d717445a28baf0eca2fd42b486eb13a2114c834c6830cb5419e29c85d112da024c45188db108a21b47cd86030b6a125424681c7008e11643d090550f6e1bf439a5065936a41944de85390a82271483389ad0b1e0d6480f50678ba20f140e78b7f1146180a832c9b5078a028c04e808100fe020c2c58b930d1a39d425b875106620b642298359135a332c2e88af518da36fa831c6851805418606082f701c626c282fc2b5157941762ed8bf4a0b7020c03085430a8e151426c8b0d10b141660d1856c816b027c04e805d028e051405a80eaa0af0ce4190505592da024c4968f7b85a63dea829c6cf05aa1cc2828c0ed027d413e35b86ae8bcb03d42f2856c9cbf144472f4b81975e2d145c0504d84120c225ebc42317ad412e2a680e90611412628385110e5d411e0f98b18a08b0f1457a5043809204c2558c67f156141061d187aa87fb0ff46094bf997f2180a81fc7af0f4a012281ec307016a34a281dc343187140e614283fea06f1adc391875b06fe0ffa81ac32d047e0c9a819c73f160618a2818c213049940be051809d088a12ca6a7cd4f177540b634589bca0571cfc4ec5029975e00c2627c35504a1052e4ea814b189d409e1bf82fca04b19d45fe5023846e0932798c539085e1cbc7988624a04319bc6764fab90a2208457a4cdb9bba3efa310c083010201fc2b2830d203e0d4c73a832f0c42336c1ca89dd07260e441bf874111ea2b547e382d90f561d0447a8ad511fa33544b6892d1f223ab479d87370dd60fb46c0cb590cb9))) (q (q (ReplayFast.packedGroup 6 0x1cfc47a8ad511fa21cc66a88f717622eac07389ad12da024c5fe837f09c641844a688f10b0616344e289bd1f8e14e47ce8c030c46123424a84591863350c023494d813e027403f894d027d300e47e8cd51a26039c4d6858d137a14e439786eb20b52ff602f843913c21dec03086170eb61b945fe876b20b52ff62a18ca8969309cc358494d8a8e150408e48d5975603244b68093125a16d42ab862d0c4a07ec0fc860915b91d3e7c182f88af30894192450d877230c223ec307040641b2236c0e712da24b45ff81ab0c1618240a5c047019235f2073c0e715ee23f40a5843913c2185c2258773153240aa225c9dd0443020403f80830b6e16b45a489c0838b11947a0410781420274040868d1802408a073c14b020e27740e280830442052c4e88667020e2774364894d0c0a18943bd81c5138a108c0f9811f0146027423680e70426112c60084b3136a26f407b8fea8897108c30287490d1a32c44de8651085e231422589c088db047c050809d06aa094c12483070e92084c05c8cb10ca234a4462844b901e122a0e2c541034f16dc4e04107887227840838c4681cf185c050809d00ba0184126874f0d1a26f421789c10896151c07341078686052c4e88bc112021e7447e88c30cce18140e28107039e069c80a864d042611b435b875b06fe0e8c20089b9076e0ee449e89b488db052c4e88605163211b431241a7838a052c4e88bc112021e7447a8baf0cce18140e78f7116321894236848a820f052c4e88bc112021e74040807f010639d408381a7039e3dc20d3c083010201fc73a8107038a052c4e88bc111ea2ebc47e88c30cce181458c8625034e1944236ced51995069e0a589d10c96122a083c1c50aaa052c4e88bc111fe2e9c47e88c319aa199c302896d012624b480a864d1c4e041c58c86250e5e1cc483181fb081614e429882a70866216c43087f915be1edc02d821d01f20c52083c14b13a2199c5e088fd19aa389c46186050c9a4054480879d11fe22ac5d388f7176225b4049892d0d6e1b343ad837f1e1e2d440e78bf9165a36dc28681a71e321eec7a583150fa20c6408341c5810201fc04189c108da1bac23e8e75038a1adc2bc41c5829627443338bc111fa230c80a8cd50c0a2ffc39787310a620a9c0e24579829627445e088f717622d3c62680cf1832188c17e447d829627443338bc111fa335423686eb1c4e230c302864d202a2704480879d11fe22ac049892d05d611f435b86cd0eb60dfc0e78bf9165a3ee42dc8f1888fb052c4e88667178223f446186050c9a114c80a89c119aa1cf408f80a3013a2c645ff86250e5e1cc483189bd084610a4298828103fa12c43f7859710c61594233446d9382052c4e8873d0cce181408f80a3013a0174236847d136215e45fe8b190c4a07cc21184b10b2e23c446a875920952356040805f010601843ad86b10d5e0e8c13a801d11a92ff608f808100be1adc35c875b13aa0e8c35889b904ea3ee400c81ed077234a41a389b48af3052c4e8873d0c2e199c30280a1013a020402f89bd0d1e2ff45ff8b1b13aa1adc0f986b10eb60e8c726824c88fb27040a589d1178223dc5a780cf08fa06ac4de447d890627040a589d1178223fc5d388f717623d52236c9c1029627445e088fd1186199c302808100fe020c03084530ca2193410982b50dee1bb44ea8c0308fa120c23685791cea071435b88d50d5d07160a589d11782033c47f8ba712da024c4968b1903f6388472187a3038a410a23ec9d10c0a020c4de847d209e2ffa2bcc43913c2020403f808300c211b42a4854d0af615e426c885916ba1dc458683e29807020c110c41f0901052e0a589bd0d0a088246cc54d0a962162110cc5b13b208840a589bd0872278408f86170146027460188d90e12275455788f7175623c4841877e98b710e44f08221189f27043b985b713b92366051809d00c2196c5e1846f0b2e113c25c4839a02e12e2110c14b137a08841168c8c844308844ec808100fe020c4da9081107223d45d785410a8627147b589c890730cdc3a1450785b20c7a110c43913c2052c4de877313ba245c1978221010201fc0418c5b06aa26d473a9081158a0b644868823063d052e30b843913c2017c03084830cea14e428389d9039e1a0c62d89b5066e3f0441c89dd0dd223644ea86070b6e27042a089c501ee313c32d86eb0e5e237c45a87d9029604ac060844a989f020c2a2847a91b3020c03087090d5e196c20e847b11ab152426c48398a0e276421c8d068a0f10e44f08cf90a7219d40e783430e8e23fc48088ab0f3a180c2e285070d6e1ae44ea87090ee20edc7d945078a72073c33a83430e8e23fc45586030b8a24043ce88f515aa23f466a843913c233e43a9822112da024c397873720921bac16982d50ee20edc20081830a0e26d46e483211fc60e7407988388a0f14e40e7867506861d1c47f88ab0c06171421c89e119f223f466a872f0dd61dc41db873705a624043ce88730c2e017c030822d0cc6114c7dc8fad11aa1b92110cc4f137a19d4110448b8a823dca110c2130916198c2298221136a0cdc62789bd0c82024c49685390a0e237c67889d9155e23dc47e8bab176221cc246842d11b2275435c87951e761cdc8318281056a087c3fd87f115c623cc7f481fc91b3313c4de85390426122c3318453044226d419b8cf113b2) (ReplayFast.packedGroup 6 0x271423d8c5b1bf6340a631c41b0891317632d89d097fb1adc29c8f3a91b3363c397486981ce2734434863b17fa271407389cd040a2362623c58918670d5c3a84bfd890621a42b28bfd13a2039c4e68c4700be018431b8bcf0dce020c61980e7139a02040418ccd1bf5311e07389cd10d218dc29c8bfd13a2120c4ec8679188d316e4f086ef194230d2627c0830a8e151423d885903d6197a623c9d90d6e1594041873f11fa335439786eb0cb630ce20f847a97fb21a407389cd0c6e1adc5e789d5129b14e433786ed193e3d8a434c0e7139a21a44a64acf810201fc04185c720dd21a607389cd0cfe21a246ac42109b121a646a89c50cca039c4e689d110d22b3c58e8f6313aa18f45e7c0e7139a1b4c225486981ce2734107886911aa271433289d10106020403f80e7139a083c73a873f11ee2ec46a789d5048a08ec0f98bcf13c22ff44da8c1d180e26e260ec3d906492ff6041808100fe39d4271837f17fa0e544ee4bfd81ce3a1c4e64bcf8ba21d1c80c88f49363043c1a4832891ab039c4e688d5129b1a244ec48f18df2390a46ac66517c61cf43bc88d50d6e199407389cd010201fc02f805d010633e43ad863d06fe07cc2a488d918c608240f68e75075a138c1be8fc51369235646f85390cca088439789dd01ce2734375867f13a21bb44ea86d30d6218f40f688d890d3020c040807f067e39d21b0c38b06c120ee34481aa8f0f039c4e6868901420274236474f8baa2f3a2aec0e308fb0d4c183446d841e307221cc38b0ead0fb61c38d9c8357163c7b241a7878a3f8a073c3ed121e335448688b5035611f421c89e10ee627740d3861700be0184374846d01ce26b4050809d01020d643a886650d1a1a0c4de89d10a722c64696872f03e62754375824920b61e1a1f6c083010201fc07389ad035611f464e83ed1ce911f621c89e1189e06aa05ac3590169069e0d580e7135a163c0d3446d9f8206aa1f6c43913c21dcc56289dc835701fc040808301ce26b4236809f013a11f44ec8d130ef61cfc47a8baf027a03b41f689b5021e27147b589c9035639d419f89010f3a150c016856d1382174c2ae80d10e9e1adc36585fd1f0d1d3e041808100fe06ac73a80d113b2344c39f88d511ed157607389ad07da26d404f846d013a11f409e810f138a2764689877b0e7e23d45d780ed0ada174c03f808101063dac4e48543138200b40d58e75067e24043ce88fd19aa23dc5d8896d012624b44348e430b6a16e42fe85fb05a635047c3447d93b2020c040807f035611b4689873f11ea2ebc07389ad013e027462e847d0a8615040a289c9138a03b47b5447d8aba31720d5c43913c20fb44da846d13b2344c3bd873f11ea2ebc47b8b4f1756039c4d6808100fe017c04181ab0eb20e8c23e83070182038c4e08559084610bc2d489bd139215244e2874f203a0c9c19488f10ed61e1e72686b08e9f028c04e80ed026a31a42b7447d83560fb44da80e7135a27642368d130e7e23d45d7809f013a020403f8083060204f4076810f138a3dac23e89c883571dec21c89e107da26d407389ad13b211b4689873f11ea2ebc47b8b4f1756185c040807f00be020c03083050eb60c0c7a880c10d6e1b940f989c103562c642d489bd13a22724384906d04660ca433180ed21110fb63bd89d9067211b4689873f11ea2b5447b8bab0f0e26e43a7821307da0c6c7f1883b136207cc1d1830287db1e1c4dc846d0ef60edc1f689b10746253418143ed8ef60f0c1e0874f0426276419c846d1a261cfc47a8ad511fa335447b8bb101ce26b44b6809f013a024c49682d9063e03b409e80c110d20bdc1bf839307da37046a0875a8e9f1e1c4dc846d13b2344c39f88f71756185c050809d010201fc041824903e620ec3a783b7129a39d415d8d7709c52536236877b00fe01741d1820316fa0c1405b906d02d920ee3bd8d130e720b643139041136120e61d1875a8e9f0274050846d049207cc128878713721dec4ec83391a261cfc47a8ad511ee2ec45a78bab01ce26b404f831d01da04f406082f913620e8c071874e8f0f1dec4ec833908da344c39f88f515aa23dc5d88b4f1756039c4d680a1013e02741dc82e106360c7410980ed04a2092409e81f30182301c4d880e306021d3e3ad89c10d6e06ac58c8f07137911b64ec8d130e7e24043ce88f515aa23dc5d880e7135a028404f809d010201fc041832f0e9e26e441c89b505c20ee418d831d042603b41a98e75180e0e0460a81f303f20bdc59681cd049a0304053813f10761e1c23689bc9077039c4d68617138203542c687c50d1e1fe4320821e9073039c1a689ac8e9f039c4d6874f069a26d23a7c0e7135a1d3c1a989b0873b20ec1ce474f865e2764689873f11ee2ec45a788f50c2e0b644a689c11c5a2ff423689bd10721a144e88c3311aa1d3a619c60505b22764689873f11ee2ec471688f515aa23f44618b4f01ce26b44b6809f013a024c49686cb0d9a1d3c3d78c050182032409f80ed063e3cbc10c86f70f0a300e230864c9073028c04e8061107111b64ec88fd10e623dc5a78bab1a26039c049892d085e14e424a846d1d86011a5fec2d913b2344c39f88f717620cbc71688fd10e62d3c47a80e7012624b43a788d50d961b3457187a3008e1e1c61989bc8f0f10e44f0877b13b23d143c3494d861a0b6419789d91a26)) (q (ReplayFast.packedGroup 6 0x2734050809d00be18e408d8bcf180e26e408382f506fe1de4793827703de0932083c083010201fc2258e750e8624043ce88ff115623d45d788f7169e02d407389cd0c76108c2ac80cf01a20bbc2d485b5139215244e2906d020e3f0c31082f38ba64162049c0b500c226f407389cd03e618ec22289c1180227642dc80928237020c040807f089639d407389cd00c226f431d8445138202d4211881b17622d6c47b874313b22d1c60c89ac8127020c040807f01ce273403089bd03e618ec22289c10e8623dc5a784230b5227242a489c50ab2039c4e681f30c76108c041808100fe112c73a8061137a11144e0874311ee2d3c60c85a9139216d447a89010f3a2ebc05a8093125a41b40eb8107181a3f4a083c1d70106020403f844b1cea0324186896d125a071c2fe85691d96114c3e78c430f02118c4e840b584422774041808100fe112c73a8061137a039c4e680a1013a26d419882d9016a2764083874311ee23f447a88ff12022d3c5d88cd515aa2ebc455879d05f22704716811b0b0e27147e3835b0846125c2ac85b50af618e435b83ef05e61884300824d04263f8c1fa87370e6619b43758c5c8c4334d482a840687df020c040807f089639d4198874311ea2b547e382d911ee2ec447f88ab175e25b4050809d012624b417a83911c4209341098fe307820fbc69a8abc8af7020c040807f089639d407389cd03e618d4434435b8106020403f844b1cea26d419880b513b2041c3a188f515aa01844de82f91382046c2c389c51f8e0b6447b8bb11c5a24043ce8baf01ce27344b680a3013a024c496863b096607cc22982f50ad20e442da8e210b9e17f482a8abd0782101217cc083010201fc2258e75136a0cc405a89d90e8623d45d78061137a039c4e6902f08a6122a08dc44b016a0d6c4d68083010201fc73a89b5066227643a188f717620b64050809d18ee07cc1294107816a2764041808100fe112c73a89b5066201844de80e7139a028c04e84b9096e2cbc21189c10e8623dc5a7810708e62714310811b19c5041e05a80e7139a01844de8b2f0146027425c89b50106020403f844b1cea0cc44ec874311ee2ec425b82d90142027c02e8f4310b20d6c2bd813f018203ac17c801903e6408a05ac44b00c226f407389cd19ba041c05a89ac820f26d411089dd0106020403f844b1cea0cc4083882d1389041e07389cd136a313c0f9863904422774041808100fe112c73a8061137a33744e080a1013a31f408387730eb209340f789e107d60ddc1e28e491371313e07389cd0106020403f844b1cea01844de8cdd13820b6419885a91392313c4d680cf039e31dc40d8ba7025603dc67f4c4f8896039c4e68061137a337405ac59101692d1e03089bd01ce2734567c3511d6d216607389cd00c226f434580a1013a02041289067046d112e225832f00c226f407389cd01420274107868b04a51e1e1e58dc88897313c5a380e7139a01844de868b0896271403089bd014602743c384b90aea12ca3c3c44b138a01844de80e7139a11144e0808100fe020c647444b889621644e0444b9922112c4ec80e7139a01844de80a3013a1d0c47a8baf0f0e18ec259820908a62b3c2b44787889627643c389b50e8623d456a88f7169e08844ee8c9101ce2734040807f00be020c21185590b5203044e4906d041218e41848bcf074626e413c83b903e2084c6e4444b8f0e039c4e68061137a32644e28c9d1d6e112a64ec9c506ae112e4d6844b136a20b668380f7039e17444168e5099331e1c4da808100fe020c22585490ee6272483289e08f0f1e1c42cc0e7139a01844de84450a8e151442c82091f291e1e07389cd00c226f434587869923039c4e6806120591e1e4e0808100fe020c3c389c5191f1524634c5a913911e1e3c38347138227643a188f7169e23d45d78061137a039c4e680a3013e02746348c8f04122b3c2b4856d08a603b42598ee30279323e07389cd0c763b8c1834c699382039c4e68c69191b00641048d2898d3020403f80831931313e3c389d897fb0cc46484869989a0bd2030c0e7139a31a40308bfd09061de4434867b0c721504627486998d201844f0853910d2108c4e8866f0a822714631c5d108ba12345ddc30f10d90186434848300c2318c5fe8c8d13b21dcc07389cd17762754434805f00ba020c030843f0a86151c26c8859201a0ecc64e4c8d97fa2eec4ea8c8f13a214e443484230cf231a464689c508ba1234842886c993b020403f80830a8627243ad85ad13b9323e4348483010601843848ab90d5e11242a184d897772ff411089dd0eb62ff411089dd0ee6276433c80e7139a14e44348423010201fc041837f1776274433f86391e6607cc73a8be109c623f44da8873045a36942464bbb8a7221a42118bbb138a32362a08c6990d2120c0308c62977719e45dd4c5b8cfe18e25fec53910d2108c07389cd0d6e2f3c31789d518b6276433c8c69191a1cfc64788fd17fa21cc37586ed091a35944e84c8d81ce2734434843f0906020c4e2847b19192eee5dd845d0f1d323633c85391a9e1cfc4e888fd0cb633546794c6993b22f3c4ea80e7139a21a431786b710d201842418449082e19e429c8efb11fa335439786eb0dda317262dc06110d2120c6318bcf0102020c02f80610dce1dcc38e89d50d6e14e4434848301ce273421f85410ab6) (ReplayFast.packedGroup 6 0x15043398f311e9629ac78f89010f3a23d456a88fd19aa23dc41a8bb117563c3c2a38545003e270c4c5894b076e0f641ee83db143600542818c8f06fe0e9c1d183a508020ffc0378a0505aa138416c82f7063a05e40cb88f2991f0f6c2a085470a8a007c1ee80150a060f6450d86730c2e3c3c2a18a611386262c4a5837b0eb605240b683e70ed605c458684bb0b3e16ac2fd85cd191e1cda7a5c5410a863d162d68a609e6315042a18a611e6216b45354f318a82151c2a2801f04e6299c12a8f1f11ee232c58585410a8e151400f827314ce181c78f88f511ce3cc453681ef0dd63d2c50d82d91e8a28127a5c3d9183a1dc4196834d12f13d162a085470a8a007c133827314ce181c2a18a6103da095478f89010f3a23fc5d388f515aa23f466a88f711962eac78789c31316252c1d18303061220e41a383530182039435b8a1b13da01bc35181cf0f2a138425f8673181a04ac2d780f311e53cc62a085470a8a007c1398a671e3e23d45a286ef0eba3ad43af4f259746290278fcf0f0e853c5638987710a46198a787c5411e1e0ce450d4f0f8a823c3c19f8a049e1f0cbc2a085470a8a007c11283291fb6038c7304f09851640e202ec05d20093c1e02e900a9e070174803400d80ba0032771c05d1e112dde02e8b768dab017436a4ed580ba3c7a6e1c05d1b85005602e801480270174009401780ba005a6a2c05d1a892c3e02e8b0e809b01740264b0780ba2c1a037c05d00dd2ba602e8ae8959301745644aeb80ba2baa765cfa30e853b1e33481fb16320a2c17a4ec388e21982755c05d00be004c00b801500861982737c6050cd21892730c5450a8e0c1c101803e9c9b06347a84e2b867e2aca70ec2db067e376e7d18ab29b8b0a741084dc186fa06240b64d9b869a38526c7c33d1e1d35f602e80171cdd347e02e85e90bd6347a6bbc869065935b602e820f200d359639c831e9a9f01748044d4180ba2b243584d1380ba0e9c1d2837100de13442d3496180ba0ca432f89610cb9342e3a9877a9a0f0f6c1bb82c70ee134160de8d9a9a073aac2b74cff8eca31c480a4cfd8dea407c3c54cf3878a1d92678c5d11979338e02e8013002e072266ec6b30d5e0b1c13a4ccf85aa3b1a666c05d002a004c00b887a99970ee465dc339196d32c63e387ce99530b1413a4ca19186247437a8c2e89a71744661414d8a3a107426c40c7803a134c13b40b395c61e04063814d0165044e089832c993f1c543b84c9d8bae2af264cc67d0cb93246507833913f9323e16a88f298fb181c7d14c798a621cba630c1fd043a31763fc87ee98b308640fe48f3980a1ebc3db87f311e63e4262bc4af0966313e0258596986f0b847d14c01844e093a3b3c85112321d9a5f6c9a513fd2f9e7ae865c979f10bc22e866b1a2d2ee64ff82e113f91ee619887b896c7073c19b812e968f0cdc1dc8e76965f19d4563c42f199d278602e80131e1127763028d0093b33f5c505449d8936127428045158a2a13d429d49d58382358a4e8ce611929273611483248fd3033c19e87e88f9b07440e9818b0f99271662f89f89383345439d846508c620a465b49bd84aa1ad24dcc66708ba10bc29c8eab17e926d619882d901ee033c0e78af50f3604aa4d6c05d002a005c00988e8933b12d425b84fb089d25b615f825092c306e458349458096094a496c04b04a121a6165805f80ba017a42cc05d0bde371400a80131ffa010401f832c905b0b84563471986823c0a38bc33720890be616c82f88d8b1a444ce43338666341234ac6c5197518d602e818700dd188638b808f0e31161e39c8ff48af7033c76544978cea3cc2048c0270121122e01d8f4a889719c467643ef8ce2353a1adc33119f90be61998c5885df255c70e427f8c0e403a110c4111bb5046e3068c36820f19bc7b140e78c0e409205ac03b1e29028e2068f24814309fc34a409f8586393204ec1ed1289024e02e80150026005c44b408397ce0202031c0bb00c5020602e8013002e0054494407f845a2a1a030c05d1771017e00a8e2a80bb01844de80e7139a1a2c041808100fe112c73a80b500ba0cfc19e89d9168e26b202ec0b500c226f407389cd00be276402e89c5069e31e202ec09313c201844de80a3013a01745d785d1013e35b42b4409380be27641108c5680bb039c4e68061137a017c4ec8cdd13821594041808100fe112c73a80b5168e26b4067822113ba024c051809d1106204c2ac8c7705fa108c16d837f00ba18ec25989b91d0e006400e81ed09023c9c38e8ff6813f039c4e6822113ba017c4ec8083010201fc03089bd19ba270405a8b45175e1dcc3a689e1186a39444ea80ed0b522f3c4e4863905f20ca202fc083010201fc2258e7500c226f407389cd00be2704817845317c223d45d7848a80bf020c040807f089639d404980b5013e0274050810705b61d0c4dc88f711ea23fc5d88baf174e017c17e80c1019e26b408d89c505de2584040807f010603b409d8e511ed627844e48c1d05f307ac83642ef80c226f4051809f013a342c25b411b8106020403f844b1cea01844de809f013a2fb42c3813e820f020c040807f089639d40498b6300bf041c02ec0b50106020403f844b1cea0e044dc822113ba0dfc07389cd00be01748368c611d0e09da083c0a101ce08144e640a18106020403f844b1cea1cf404980b501ce))))) (q (q (q (ReplayFast.packedGroup 6 0x429c3bd86890a8600742f483b10ed6428a854c5b714a1429e85284c91ea942962d383710eb542868508a0ea147150c227844d09f6126429450a193fa283450483391719427e1d3806ea13b0cbc19a83291ff9426e560831aa1330c4c4405097837206cc1be5095836602ec08e509388ba123443a880ca12319a480a8b430e8140e600a903893a318344e84c0184063002847c2e911cd42363848770a11319fc32d50858e122f0a841c67f210308145884fd58846331a5ebccd510e61cbc5eb848c908307340e78fd487a721041e950779e72304a6f9c14f1be54016239900489670ec4259504f8bde17b402f504b81c21d640c84859a09e17b43b6876910b215f611a832d209615f45e5504f8a9a41dc3b8904f1a76152c020832ca0ef0f7c1f0876b203e02042a58088a0eb0c8c331506f921e2b0a778cef106d141b6114832ca0d70f7c1f08016a0cf08a41955055869a4152830c6851d85416e72489f2a0b30f84088832c9d871c4c761505587c2042c195504f822a3f22825c935065a044c7e48477007d24d61f08934a08b0e5420050438cfe197a820c8670f5d11de23b8662a073004c00b88d6a05f149c0de82cd00292b9e12a8ae6a05b1fcc3d7502b822a0f8469d854b0a9a0212812c4d719b9408e1a38d3ea03f08cc00a87131b65407600b8013002a007a80cc3851d59405e3968406a01f2c0c073500b84a2093c14b82d6a0131c3c3b85007868e2732802c6850cc1145e28b847a9fef08d41ef83249f931c4c38a89e09eb70f643b84c5d83b20ab413e8c5c885713b4215444b8dfe18342254c6598ca1cfa742c395165a0bd46138c5d843e31740ff417d872a2124486891b1f92100456182851eb605f47424ff590461fb43078cb69fd71ad447d809e9fd3153c2a888969faf0ffc5da82f49b330e946cc4fd38d1a162c6404fb9868e01727d9c343067227927cac34313e93c567ed822500813b960f88303052609e26fec3df193d375e102863a9ba3080c1814cf99876382483249418cba37f432f40b5816a33e230dc3b906cd177e1378014816b3ee42a080b514c619cc2ef8a2f0a8e151400f861b14da250450282db067e0e047ca8ee504aa07c24a0c5410bbe28bc30d8a6d077e3ee405a8a630ce6150c5308dd712821d0230dcfb90a8202d453185df145e151c2a2861b140a37446ebc5411f6537462a085450a8e177c51780b514c63ee430d8a050ce6007c3a088f711ea20bc56a8dd11e2a0ee46eb4f15842637246ebc225143537462a08a2f0a8e151400f854303e237441bf8f310eb60a545648279011e022c6b882c50be61dc26e8c5410a8e151400f81f104aa24f41b382e114360d1c18380e31fb524f61db83b9127a286a30dc673003e0b6c19f83811bae07c412a861b0e8220c447b836710a20edc302860714ca299c6e88f1512723f1632e8fc18d0a11ea7dcc541016a298c2ef8a2f03e63ee4502833f180e2ec447b8aae9f7315042a385450406007a6ebc2db0e8223dc1138dd69f670cbc1a1830701c627b230dcb99102e0b6c19f8c070c361fb205ac5410a8e151400f820501693e7647b8bb1180d376e3068dda816b15042ef8a2f1f0e281416d80b50eb61b4c5338f9d14ca18344738fad91ea2a927cec541016a1d6c36f85df0a8e151400f8f0f044e07c2787c1ef04f2023c6b88c8f8cc6197433e847a816b1d6405a41298c1a387205ac5410bbe28bc7c38a05191e3c3c19f806902e20dfc16d854314c2151c2a2801f03ae270c4c5894b0aaa18f431c8423088a29047ce81f104aa3b9453685390e8e23dc47e88ff176220bc43988ab05ee0d9c1b68495091a0eec0a98453016a115c53289390cc61c5413c40b595be1e043e280b501aa04a43014ee5877e3b92647c5411f0e28142ef8a2f0a8e151400f8b77191e18e414981f11f3b0cfc10986650e8e23d456a822514360ee47f14f95867e084c1df8741044a23d450d8ad51fc53e1e7c383a90756323a7c3cf3116ee1d6a7c1c37b036a05b2798c0e506113c7e1bb837b07ba05b22efc5430a82177c5d1cf4514d5177e2a085df14c63c7c47e8cd50a8e151400f82050a823cc42a38545003e07c47878ba31ee13dce33e80829ee318f42238f558eb63d2e1d383a500dd2e8e2a085470a8a007c35b86d31746299c376822714c93cc62a085470a8a007c13981ed04ce07bc5338c8f074e1d6c35b8f0f17461bac3768a651e4b19fc32e4ba38a821cbc29c8a410d162e8a787c5410cca19e47924db9897a2b92647c06f16ee36e22efcf1f11ea2d1447e8cd511ee232c1ae85410a8e151400f81d70a8629844e1898b0c2e3cc46478a6d0ce63c3c2ef8a671e961bac3b083b706fa06240b6808d011606cc38f8d3b100b0f1450d45df8c0e1ae462a86ef0d3a17842ef8731054a2af44028b149e972c343588aeb054213e43744f0f8a82150c53685470a8a007c1bd8377036a0edc0b6876100d61bac37786f514ce2994586814d0cc62f2c11983ea9b7b3ad43b14c8f8a823d2c5358f311e3e23f446185470a8a007c3398c8f0d6e1ae453386b10dd61c443878dd1002a40543b5821306ee0df480881f106fe06cc50281f3065a138c50d4c8f8a8219cc7988f4b14d63c7c47e8cd50a8629844c5894b0a8e323c1bb837d074e36f40b6877103261bac397873105aa0b4c2d78eac991f) (q (ReplayFast.packedGroup 6 0xec42a882ff0d5e1acc8958cdca25f0d1c88642ff8ef21dec2a183b10aa2113c035816b0b4e171422684ab094e1d6c1bf8b3d0a920dc421186650bd21da40e88d31226a42cc89c912f01d20bfc886901aa27328e453f8a8d1a3e1ae48038f2305c22892897c6650e7e23dc47a88ff12022eac5d788ab0f3a429c2b680ed027e40d487d8bab216644bc89bc2e110a144d60408bcb125144ce10d913181fa122a580cb010e8143ee87d8a14a25f3ecc5108a1f13ca39bc0e78bf8a25b1a14226512b82d6177c29385a6a2531abc16386b2a24f1bd451a898d1441426600989ad0126005484c9038955b2ab400989ad0126005444086c91cdd080610081f0a24b022c38f42658e22099435851238d9210e288ec97122393b8e77190e984520c94196834d21d1448638a822b0cc5447e1058302a23b42c439f88f71756128c31290c49a37148468d511b91ee44664178364a22f0f1450a511587160db2889c5df0d6105960d98165065a07bc0425111a1920c22887ca6b15122fd45264bb99a422ee27f3c32d064a0d247f3510d864e0c9401f822f13c143de23185689dc7004c771805f065943d619c90df13f943c61df8a32a15b0efc51a50a5877e28da720c73f1c820db271dc6f50dde2a126d5ce3b14c531fe2f4870f1b55225e0dc89e08eeb0b6c1b7476f86120c0c1a480e8899328bc07b89e688970d2418343718a86225c26483b70cca1dbc225855106e21a1c21d877486e3112c0de8371112e43843b784c9076e199488286af0a4e005c63f90a48edf0dc4225876f0b421aba225c44b06e2225c856868b2209225e2a18896a1970ce43a0489788960dc426483b7076243742a890ad21961abc3b78527002e1714332844d0112225c340871ea1970b3455c8086a15b169c1ba86b2a14b004c3ba444b8a860dc422584c90a9e1a2c3604c718aa20212360d1050d821122225c4c906e2150c1d890dd089643ac1d88017089e1b060368cdc88970b34357437189921b0487a90cb1dae0dc43ad83a5074e01bc27b8443087a15448528041007e17143b683eb06521d2c22543718a860dc23bac8d70b8a1dd21b8c6c10d120dc25f2cc710be90dc626486c106e2432a44bc8e3215a235a3bac76317ca238a1b8c6650c66185c1b88774889715242a888e30112441c46b801f115a2284225889686e343d41ed83710bd2005c0098e85a1ee26b21b8c3d907b643d41db84230aa243c487585a71ffa005c4d68d7d06e20ce447688ad0e7e23dc47a8901001e2ec456a879d01820c2473a82d9072a3f8c76c8b511d09442e2db8d8d14b144262db8a92a20f1c74040510589ee106422451038dea28d2865d0f50992432c76b83e8a20328e450782db06d143fe5488a4f14da381c545411b98e2046a87ec0031265432e2a1876d219543ee5178c5f13cd43e647490f78b6e23b287ac08d1a364372637c2db18dd3a0616d8e8096672ccc49f50cb8992432c2a785511dae02141f150f3811e0f8a865c6c109920f842a7855121e2432c2d346c18a861b02878cd1b08320222877ca29066a284a876c499082e11ea874c0bb022d265651b8a33171a28e2498c35306091b0649883b10d8242943b684c90a9e15242a8897c8d8343a426483b121ba108c33290eb002e004c4d6844d115a2204360899515ee23f439f868d1af9437e19f8331144924c61d890dd099243a41f483b121ba43ac49890dea1d7153c2a880889263005c0098931089d43a62648ed6a1cb07cc12450c9816e4322858d0b115253b5e2a78551010d128e5408ed7151d114625184fb08a139ae035806d07652cf624c8417089913262a184c892e325c48728a808993132400e8e6b167a18cc86d90e9002a059c0de85a71a36134413984490d6219f438f50e98592439e13681f0a1b70f6c1ee8014967b39ac264801d08460ec42268499167a1a3486d50e58d722a3a86dc1bd002a0f6c3bc4b3da01a0edc85285a702ce0dd400a8061059a0f6c0f88bcb03e61a3459e4e6b8992436c3458e6aa1c71d8c3b086f5216d438616682c50d6139ae264801d089e0ec486e806b003205ac2d390e10a9217e259ec66521662cf48198e6a967b2cf454a4e6b9cd62a0a870c01902d6437e3b685a6a1b7007422684490c6613dc86d90dd837a06d42d350db802a018486cc2c503e1435e1f083df00294356046808f07d143260c3816aa18f282c5028a131942428a696c20303e12bce5368a8b15e6293a264c54309912f5616d8bd4917b041c45e8d2ca147282c5028a0d020e2802264c01d218e428c26490c8801f003c39f50d3828605140c580eaa1a3183432750cf946a282c74f89f2a19b29643068a56a147428c047808d07d2431c851808d003a006486190cb82d601ac864c68b0891431e851808f011a007400c844f076201ac0b590c307d143162db8a54a18717a42d350c194fa298c53d8a4508ba046a59eca8d14fe2a1c54985f5167a1b12735d0b32182430c8198e6b1519430e53e86ff14f543063b0891b116a2e64314873f14fd428e2a190a29ba30d546e850bf86aa0c0a85ec5d114c542de2e88a64a147428c34490b6a177117453350b99942041a85bd0a3003a42d6346844ca16731ac53e860d14f542c62db8a5aa15f174453450ad97ca1d8a851d0a30ef142ae181830906a603a2853ca6914c61dfc53350a38bd2) (ReplayFast.packedGroup 6 0x13442804e3195c60e747188abca30b142c7d3507397562dd4839518381da04ba8c0cf9d1c5545fe743829d0da6082400684d119b945f6708872ea2f7233c48e517981da0ca22dfc5c10b7e301276ac20f1daa18f28bbc109007d45d606f830aa2e7183c3264e7f8f4a39fa8b8ca03066a28628b7cb85033945b61c582db06cd18be31780ea9dc314e4770489b8ec61d7c37a889a873f01a479e839f02d21dba8b5ca4d0b6e28fa8b4ca4d08ba29aa8b0c5d317e935f60098d7ca25b0de41bd82c504ed444614e83b4a1833d5c52750b58b9e2bfa852c3bf1c8d4276043871a8f1f14e451f447f8c4211fc2949039002a024c80e8e3b114222b4306878e9b4f18145c440eb8a9e03aa66cc5270e3931fe1a3830498ab255488847ad94321eb44f54bfb877228ca59ed0a50ebd2aee55d8a48955b31545564abb950a2fd45334aad97be288a469ccd90ebd222e5318a83194243023cfca85152229245338e3b0f1f32845c4437386e61aca362c225064a09140f844ab87821eda228c16706f9113e29185270cc50dc613381f081d7150c07590b50d1203aa17fc4d3149103ae17f84510eb644b42a184ab0762154407586af0d66457c3b4878e81d71de42118abb0aa212ac89682ff08a21b14859875b06fe150c227806b01d6113425383b106e219948b088d303a20df42d187710dd61e7c0f881f3048a30746d390a121be222c81984e3143d1e7e3328213047e08946d390a121be1e7c445ca5b13ee289416c888a8f3f42cc39f88fd1186193c53d8b8d15091b16471889d008200fc043888101120214456909d17191146896854309562cf41d884510aa22aec17f84230cca1b148af879e8d8b150c1d8855108461b14806912918fe2ab447146c5884642cc2a18bfb152629fc5078a8d072a1b125fdc97117f6459a896c4ab0a8644b23cfc79f22cd45960438089010a441a255c5490a8612ac2538592a2c73afc3dd49239246251a44dc3c5144112ae33f84aa8f1f0dcc2d34633872a3632255c4ab0aa2150c87c85490a8612ac8b1910505fe108c332900d21621cfc47e88732296455485485b714ae0fbc51f44ab8a862aec2a89163089201ac07584230cca12ac471803d11da227401f8085001e033c0e8813f113512ae8b186330a86441417f900d0a921d6c55d8551089201ac0758371084619943bc88d322c207441be81f10b46084c11f82410ee2051c375878f0e7e23dc47e8b4f10e6230c85184ab21a2295c60c89f2a2c70bfc2218f550ef54476139837c9577150c55d50e78406089c8734223802a088c8734abba2ca1134346916291a7059c2f588d28f3f4474303914a8d8b1b1455d879ea2cf43145404aad810a2ab28b2c68922c545861b9826d11a6430c8b0516385fe20e43bd50e7a1ce00528b0c5eb0029457e80680890d5e44a438f5147a28e28924c0c08f130142660438089010a426217fc54305fd45761dc8a2085ff0bfc85a868905fd456e8ab8a56a2b342a453551578b6e2a228a8c3a922a145565448a6b19a229328a9c387072a27fa8a8c5510edd0bfe17f8778a29f0efc515514b951e16dc52c50a58ec6452c852514d80be2784195514b8dfe42b25d6c551175902ee05d803ea25f21d44724e479c8e28f2893ca3b21f716dc51650bb837642ea857d0af152942ee0d985a69c0f449c3af4aa7867e284a32cc347060512ae5428a491c2242ec246447d86da0d9c0cf815685ff0bfc3bd875b0c660dc421186650a8615242a886590956255446985c50bd21da487691350d161124698912f08fa2a345258a871c0e29a223ecaa711ee23d45d7912b001e451c060847d21f60b8461c88510c1a346e5328c5f13e530e65338c5f13e92eb6196805f22820102469c7711a36169a255c54305fe0dc47cb868b0955196617f877b0a92150c2a8875b06fe18cc30b83710846199404585eb0cb2021414c87710d224234375868b089244142708d310d66169c12a81ef029205944698a3914962a1c5348a2505c214e422e83b9091a0d9459b886c91a72a9c47e88f511fe240466a8873175e2e9c3ce88d308fa0d4c0608249001e01145d68a3e91a70bac3a98fb321fa234c51789ed127a30e2469cf051d8a234c51f8a57196a27aa469c8d3050a14e42fd8c5f13d1234e00791390f22234c3e58c5f1cda034a142c735050a1cba469cedf227216d42fd805b0e5e234c368514986da0da415782609e1f1ab413485a702ba01ba3c7ca4b150e29a429c845d0f1e194a32cc5eb0116023431985430a9215443b880850e3619f432c844903e201b47875147942e288451183ef1435451659889369d8b285c50d85391d89450e50b8bf514413b1650b8ec514414506117832ca27f0b8468a512b94ae29445fa8a3e9ae335c476b46c1819e003a255d1050d8244a400a42ff8ef20bfc045877b0a860ec489586b3013a154404281ef04aa1abc227844d03ae12ac270875b06fe15241b884230cca17ac2d38d31053205240b282eb04920cbc1a9913f147229a44fb8a2505c20ee41b28af5104620c289fc73f11fe2e9c87e873f11ee2eac8a08e410e720b8450c8a1f136644fa8a0c73f11ee2eac4db8a33145a37b489fc5b920661894366913da05a07f289dc3b9143144e60c0800ea257150c22682ff0ef2022c04683710bd61dc4342871a85ff150c227806d00d6))) (q (q (ReplayFast.packedGroup 6 0x2fc0b5889d840648120b5c5510a9e43ac84e40bf8e7e23dc85980bf1772214205fc73f11ee232c47a90b3061a3da405f91a5141222745858795044a2b9a05fc73f12021e7447a8baf11fa230c47b8bb1175642cc53e8a8513a6266c4ad8a0d14b2299c16d8e41067e38cc59583bb1d8e390a014c5430a92154439f88fd118623dc465854f21661dc41db80bf129200a40b5885105c2288450f90010dda2b845858203238500a639f89010f3a23dc5d58a33146e2854908877f067230a40144949a3ea25241a38203044a3b9205fd0b3017e2ee487a40bf8e7e23dc465830d017e3da42d384bb23fe472a7b4cf6913fd47fe8ff873e9c830b6c39f89010f3a23d45d788fd118623dc5d890b3150a274c4cd895b14b2299c720833f184e2cac1698e331c853da639f88fd118623dc5d58a33127e28d44db8a2d146e1ae434a879515c238848e681f91ed148463ca8a32a3d30ce451151d58dda29926f6ca15145e47544f3495594c637b453240298e7e23d45d788fd118600a48598a3312fe28d44db8a2d146e285451786b9085247345708b2b1c862bfc2e9856c82d742cc8f440bfa11602fc4aa816b07ce1d6a65bca57130e26fc5288cb7143143d687a8ecaa1e7023487951ff91ea42cc8d251f587be1dc28e5ca09141a276413f508b87c21dc2731ca0913b2422a720d19d141937b6376827e927b0a740c4806e86d739d46038ccc84eb1dec33282750c5e1b4c714863d204a07cc10782050e7e23dc5d8855110f6301c44e42758ef209d4388870f0dd61a3c3bd86650a9e150c2a485510e7e23dc47e88f511fe20bc66a88c3175e2e9c731876b231a37b48e58193010a080c06d8ac9215603ac8c8837f07520a6426891870b4e1acc29584ad0292095404f8249065e0d4c87e8e410e720b841b58a1913660a141dd83b9127a28844bd8b2b1c85472e00a8ce30eb646441d584d118a537b63758a33127e28d44db8ded199a28bc43d8a15202a19340c981d7043606b4245518d8a920d1c8fa91ac9cc719943bc877b04ea1c3c38885430a921cfc47f8ba711fa230c47b85510a9e1bac34784830b36484c90b8bb921ea398c8c6875b23fe2b228c6cbb90e7e24043ce88f7105e2ec4348859b06fe21449088367242a3cac1b4827d2319398e39f88f717624514480879d11ea2b5447e8cd51cea00549078ffd2396215c44088ed1c5a389c61387b91cc6067290bc70f242e2b2435385a702ba1dac77152178e221c3c3ad876b1a6240d44f0803f1e1e1b12909cbb10dd628cc49f8a35136e28b46f689ff199a405419f885104263c44690905513cd472e3a088f7105e39d49078c6ea31b0bd458081db015205cc590c3ff08020a940ca8b209d2f193c53d42758ef21dec2a1868f0cca153c2a8877104ea26f456481c90406036a4ded1910b4b134435742758e7e23dc41783b704ea2ee487a920d137a1adc56487590b4926f63ad86b106fe3a5a36dc4ef231909d639f88f717560edc2a885490a9e0f7c1f082750d6e2b2436d875902e23b7490985a5065e0cfc8d68a091416012c30289bc8b4b05c439f89010f3a23dc5d588f5213e169439c82e705b628244bb8a03126e189c31285b51852472a2d2c82f10a2169490aca090c0a282a909ca3312fe28d44db8a2d13fe18148e2833f21cb0b7c76549bd94122274313822521c916961c08401160207040608191029216944de836484eb1d6c3588db10bbe0a4c13a5211a41a0ee4510920b143d483e1dc8ffca41b28cc51a920b8c0a3b2a904c349022d481e2a8852121d6169c1048c54a40b31546b885a70a421c6a901c08d01161c6a900ca35145628bc1f78a369b631c3c6d851ff8d4e05742d34e29841a38a28fec60f0c221e042458e730ad1268630689a0a3f7135447d492589aa24928fcc46523ef118c57f4ccb85c2332a8fad14d021640d28f9c1af037205128f8c06b18a547be87091ed8d62027431e51eb8ba62b0273ec38716ea20bc7c783670d6e39f28f4c73f146e30dc51151e7939e465c4dd51e5802a005c44051dfa3be29128f1ca63143e47544f851e1944e29ac8ea89f8a3af475c53351df94f62fd453151dda34a28028edca35145e2fd451551d994ae29446d38a3ea3af27d451191d5839e00428e9c3db1b86021a8e8cad50641473e1ee90db002e004c47651cd9186335437c9015054e1cc28e5c4292351019e0338adea3931fe43db8fc70439471e0648090a38b181458c80910c491ea63d48860a387095458242c3858607bc11b4e019bca38028e0c3c71d5946fe2e88cf2a37b181462543f3998a0fcc50a51bb95921d6a8dcc33f141546de2a491ac81b7153c035919107560c0c184823f01b6061c0e485a70d5607c28d9d1b30eb546d61d18839236724c48d8c0df159146be1db9010a35b153c2a88f14866b0cd4611418d84e607c20c5c18b031a0c128d5c31314d546a6602908fa11e2b7a23ec00505ce076c23e51a7858a0de28d2c2db11cd468e25d85a698a7314c2d351a1803203a28cfc6c1008d46761c0833f07fd466e51782db140946662e88a40a32f026c04a89c308ba124a8cac45d1b7d409600e9024a3271c0c232864ca31f0ba4245509f812e026420245058a0a19326ccd18f1b32427a8c8c00d0eb5463e1bc837702c2462a8c6c4f30c49462e135806ea31300ec01c8650a30f) (ReplayFast.packedGroup 6 0x222e5288ca123b1048e05f80290cca048c34683550a920c4451a8a57151629ec5108a4714ca42dc1e5842f0a722e2c48d891f110e21c444988ab0ab2125468d88779ca2180c06080451ef9048e01486650696222c51a8a57151629ec1df868d0a92291c53290b721c610bc29c891b123e221c43888931156156424a8e510c06030402280ed0246070409e89f286230c445228a83217a330c53143118c0a38d45368a4f14be28a4723842f08ba14e45638d0310de21b443b8bab163a1e743128af30c9a0c4481b4e358dea33d45178e35145533d637a8605198a246c45a8871112623048f391d90c9a193c3f18cf52332290450b8ec5a3f215b267ac871085e3b1417087ec911700a434686650a9233d43cfce292166222c3cf86b9225e2f940769047198a246c45a88931182476407391990ada2902897ca4f092e297a67ac54900521a342a7844d19ea3ee65228a8321e22f745314cf5817e00a41aa868d0cca33d47dc9047945e28b451590258ba226e267ac60514da293c52f842f08ba14e4681889d01da00341d58b7909a233d27dcc6050dea331448d88b51182193c1098b231e4206e41f4808f0a7a3cb435b86d9208e3ee2796d187232138d66508da699eb43746294afb923622d458c40bf8a86456c0148689017d2b6e8978492817f150c05f436188ba328447740bf8a9200a434686651c6a43148128afb0cca449c3028cf5070e1b245dc8947137e261c5018a19147e2b1419880bf121a3c8c7968361015205cc212842d15b540960148549204944960098880a04b1a34812509d877647f2812c665069e38d47f5d0c5215216dc4a44cf58d9218147c7890d120e22d467a91dc929325245164f69859208da787c6f515053bc604691249c6b2a044788a5c95f7150c57d4e299c761bb45484afb80521a2457d48bd94b228fc45e8a5097a32f443264be596462de410983b717ca2b826a8c89314a217445fa4c93807e2c8a57dc54915f52f8e4f08b2295f700a43328afb1502297434688f194d618144ed89a312c6293421789b922aa173c2e9886f10da2eac58e8b1b0c4a369c14488f095f700a4332868d224e2bec8624b6b8026479257dc355215216dc4a4ca3f0a721b2422e8f8f121a243c45a8871118233545c1849300ae304c0f980451aa124ae0f980c1060d22762178305060603040f9892a8dff07ac020411b948a046c22e8a62823729f408d8a7d21e217d206dca590dfe297a059c2e10c0a1fac39d8f23118610c4214864d0c9e3564232821b15fe02cc55e40298ef600a444e80db0c5e19943458a4b0a722bec4a44b578a722a1c376860d13ae267c4af8a69192611744608ceb11be174c2e78735050a3ea257dca87151a1bb42a4816b14d20814649863d11821adc57d49498052036c3458a4b0ef2227451c8a8d0c5e2a1c33285491ed229a4507845d05b6274244ec0db0c5e00a43bd86d30c7a38a41028207a04a154447140db840e00a453f8a39150e275c4cf895f0cca036c54692030a8615242a8816b14b629a4256889d141d12b635c860505b620448d289d107760ef44588465157a1a5471040db8052081c53f868f14722a1c3bc870f0e221dec2a785430a92154452d8a6911c62524101876b01b6463456490ab144a03ac8c8837f05320b841dc84d1230e1acc2d384ad04aa07bc0a4824906ca0cbc1a9883113ee208c57a494991c6075c53487110e1e35f40c986eb0c0a28e44eb899f12be199450782db0702485c51290df07722524362848b0c9a22fc4638bab176220a45fe8e2f1fc607cc8e282130d6e07c43ad8d311e1d2526169821b07fe405458e884490670ee47244207805229fc1038a8d0d722a1c3768a390c0a1de43328d0f0a9e15444718811141e25241018a2505c221443f588bf119e193c8e18b0a90230b6c39d87eb1022233c63789a10292468a318c0d1238d10563fb81fc84eb1cc446488da840f1a3c0148a870ef219943bd85430a9e15444718207137a080c06d8ac8840f1dc41db854f0aa2238c2a48a6914b629fc3028a3913ae267c4af8a0f05b60e0472489f7009618c413a8a2521be1b1420a8833040e2b22419c6c50c0a1d6c71a8d3100de081e0b88206882b075c302859b0d6e1b34365875b0d621abc71a91131a62095425d806f032605c43d78c05172e1e1421484148d8b03f40648b6a882b1e140ab84148c63023c26a91fb21e60b5c35a8feb069a0274124441586ca118c20a883284eb422c8fa8d7c840f2d5c8e240bf85c20e1c7c783b91de100a613a8029017e480c0b58207240e08246b8871a840f1dec3bc8275005218bc05f816b040e15242a7909d00d643d42d3814903121d6c3b586311ae209e4332868b0d8a2f8a103c6df040e18f205fc77b0ef209d4014862f017e3da63b885510a9e252410790f30c7a1b743ac8f691a3902fe3bc877b04ea1524332873f11fa230c47b8bb10ee20edc014862f0d1602fc90090a3213a0524603806b00d234740f9808f21d643cc13c822503e10d8e1b18ecaa3ff301c50651cb945a27fc3f489e6a1eb148426d4f698eb62ddc3188f68a13b2ddc3ad863d053a0eb27b4c18706113b965338af513e939060e789f497c748048a383b9017d2b9e10787a6817f1cfc5f188fd240220c44618c6f214500a613a877b0ef219942a885490a86153c01486eb2406)) (q (ReplayFast.packedGroup 6 0x29b454589a713be2a4452786ed0c1a19bc22e81070a7243fc5e888c10b9e174c46f90c105a630c24c4d22517362e0c091898906ae274471d89d5146a288466282e1123244bc8c6cf031fd144be859885093ab2e6c4c4835713aa3adc4ea81231312424e1078f3f8a9e2c426c3c3571aa23adc51f49d582462e0c9128b9b212626224e8c35714da2a2c54886ed0c1a27444ea88df041e4794527866f08ba14e48608d8717a127561ab88c1020e3adc52749d1947a28a41708a8b152218345368a830cce1ae4791831113a2108c2c8804b1e7d26269128bb9231a44bc912918d1c7648b48528cc50c2e246c48c8817104620bc4ea8a0b14420e047f18bfd18ba26224ead225231a38ec66289191772275476c8a6693ab2e6c912918d1c76331448d8bb9245a486486282fe8f73208c5dc8a03143235443dc8c15147e03b44ea518d977229b45458a3d12ce269c4ef8a911c8e28a4509860d066227048d288451abf17f460a4b9b8a9246b49128b9b231a28f25cdd225173642946af90e312421e7491580bf248a0dfc91fc20f217d48ae9128b83214a357c871891b1126208c5cd8123245648fc17087dd1c0627ca91fc5d12286083c1aa923d860636863ac8da1001948ae8528d5f21c6246c41189210f3a224c71d8bb9219e48e49158e030c1a0ccc511523993c627f407b8e509abf29b454589fb152228a4306923c9737152491c90471706489491c90b3024648fc71d918d198a2e6c48d806d1046464414f829b1abe287c4f887dd14c5357e662891b118224749218a650f160d546af52439126490a8c6ca2f13ce285451b85d11aba30d25cdd225216648fc71d90a5198a246c48e892111261e748c6837f248a2e6c921d243216e491e68d8a209737287c4f890bd1735490e66a86671dbe490a922ca1b13da0cdc61d5243918223bc01d8667116a1f8c449846508c61fb417082e705d2279451187810bca1ae48e68abca48329444f587dd143146365c192390eb646342d380b7068948fe5368a3d13f628a491ec2e124773d1c3ee52398a92489485992351c7648ac8d6c34f235944be51a912f145d48ae91a8bb9245633c28c6c4f90dc9424e1ab90930622199c8c650478696411a91bc9f313ca27c433391f7202948d652f922f147948ce3338c62a46329945f78c6314c548be5368967134e277c4fd9221142548b671d90b3177248ae6ee8cc4a453295c52f80db14aa199c44552278d72125a678ca2f147a279c6788a14a44b1dcc5c140bf817e2812911ce9f173a0cca90fcb9702ad35866b08a509d73297475c8a109b0b36142014b838a922e0a90ec4f90c6d3c0e1048f029c07380c4fa512f946e380e2e88e029e2b0cc419b89e29707048c5c18f15244648745358a3b225e289c912846d8772073c07b83370fba209c4118ba7109204bc202804505a211b290ed21d243d48968f289f8a4473c5451d8a1114ba29ac4ed89a312c62e0c0918eb90ea248844fc85910a9e2c442a8820511d148861c082db039e0cf47248bf3077a0eec409881b17622ebc45588471a6a101c55e82d51c41337631b8639220a08341028cdca43f16545a54f158b6e3c5290ec3571ad93c5678a8b830246153c90e8b10a25344a404e86b2a43b08142a888ec98671644619521b8b223d9290cc60d0fd9485e5288a5f1406484e4f583bf240b3a847048b8aa3cb0d5c75b4f159e2a449a7edc6ff069e3f6a897c34b1d6e411a78ad1e517063c541a789029e2b47942c885510a9e1d3478a510b870e4334897910aa3f343cc3b851e5970616dc8d151c3877227928d1ce77218b0d6475b4e77a27628644f5833714a228644f58e77173a1f7617083370fb92e0e5c18a5d218a3ae41aa8a109d7328ec75c8e4907720d3c51350c597062a0452e8a3b02461d448c389f9218a15248cc9047144d466619b83b905c22a240e7866713b6258c53588f115ea03dc2418ec1904e208c5d388490b6a04bc2008f9b00920e0c76051879512199c2c4859111e1431651d8a1107020b6c52e8e49019e0cf41db83b905ee289c40d8ba71bea1fa25c1d18706aa43145c185b702461d442c8858914ae29443338948970716dc5c14d298c0a1fb25c1d187145a295c1c386c90eae243445a8b8303e615446944e018b6e28b452a8a03158a0d3c1ac8913227638044f55187a30e456a8c6c66f1489461e2db8a2d14aa280c3028ac5225f0b6c5f450938b221d4275cc35913f105f675c817c9c6b38d44d2493d816e0c141838e6b1279411e2a8854f1fb61bfc69440b7816e061c0744fef93f6392450941238a8600a205fca2f14a239244f64029805202fc3b981229c031e7474f43cb94121ae4506412380521a242a48e0102462ee405f80290cca1a341888a3512ae265c4e78a57151629ec5108a0b14ca291c1e58b351dfe246c48e8921116a205c41187ed19aa1e741c083310b6a3e6c6138fc71fde23ca700c5491c013ee65198a09150629544f883bf1c913806014868d1c023ee453d4e0180521a341a781230cca380451a8a571516282c53290b7148e10bc29c90ad134a392448d891f13e621de4438871112622ac2ac887709293806332860518c628f45098a6d149e297c16d842f0a72424a631c6050dea222c7008ca1085e14e46318a2f1efb331471acde51231380650290251401328651591991c01) (ReplayFast.packedGroup 6 0x429660287af15be1fcc06481ff05f5188e1de8c6e841b046c543820d0c1a2a343028a3914b600a417586230b6e42921d6ce2105e31b340fd8b18841b046c52d85b702362a1c5348a3905d6188c525845d0b36296c4cf89d712be00a4549820d0cde1a44852842f165e21bc5d58b4f16361564064818105e20eb2852ca930f3e29fa420c097108115f61ef857c9b4f19ac6d34fcf85be3f3a84dc31d01fe03f484d48f39ff223ca788c33d1e2138c684f8e30996f251c65b509d80d24542849c08d240d38de19e8e369cbb119472e50838cce473283bc08b21d105960da81649083008c420457d8e2a15f282dc67920ed085e3088216975b153c5d65047803a420a813c34d0281338e00a8ce29cf30cfc73c4f5386ba3d4a812c71123a538a63208e289fb70b6c88a4fc38cd21d127d3c35d214913962729184818f023c0634af189ca3e9a20cc41915e13e265718c05157a085c56f4ec7980a390c56f85d321ed3b0627884349c5f0a041448c0d0bfe1cda711ce430f7607dc3c24d5d877a071c7e14c038cda3b1c8e281f90d96390c60286f718062b7a694c0970132101a640c6d30c71206e5f088f7219a3792311cc810236048c2cd895f133e275c5438a5b14d2283c5c182db070248844fb820d1a5216e431186050c1e184453f86d30c7218dc0f9842305ea204c40d8bb1166e2ebc5ad88470ab238cc06487890fce055c84e91009a53283c19790df00962044582c5510a9e238a408c579044a0f7c80542178df2085c32746238d22166c31186d30c7218dc21d8551040a238a311c38105b6296c5348a8713ae267c4af8a9914fe0eb406482f71032204c40d8bb115ee230c5d78b5b108e2cac2ac8e330c462c6436687bf1c85188e0fd8623239a390a1d6c381075a20644098bb115ee230c5d78847238a2cac2da8e330d9a30143db87bf8df22cb432743ad87020b6c17b8d0d03f607e48e385b507023014571887915be118c1d688491c6612b446286510c9a2cb43dec6f7157912b640787bd0ad2173c26343ad88c6224c46087bf1656131a106c11b14b6283c5348a8d095a166c08d8b83141e2c1486f832f151a2a1c306820d0d6e20441db8d0f0af205aa106cd29040a08343ad8d31075a06248758d1c895b2a1c4eb899f12be2a642568a7e960b046c52d8a69141e0b6c5468a870c1a1fac46191a5102622c43f688cd10921bb41c0859b1706275c4af8e3305ee38bc68680c903e6327469486b70d3a095412d825d1022122c6878655160a05aa694c1230c71327654389d7133e2a6453f86b92389320608d877a80cf03242da8ec703f2471c02d8c0510fe019a5cdc3c70e0a1d925c1c95f133e2a1c52d8a69141e2a5485782db07020efc4d2891b1232224c3f6882f1ca2183c30891010b7206747328de28e031c0410d90d0958f17446aa48778152452208dc54902350fc67108c9c8297453c5008e4913d1046e9128b830236048c1f88b9b0f3e052c5638a3514ae299485690b7148e29ec640853921c619d42178357123621dc48f4ac79706046c91283f11736048c3cf814b158e32042a791b3089a1d6400683ab1e5a1344629808d0a7933d6522866719e932065c1811b244a0fc45cd81230f3e052c39e90471a352b1e5168a2f14564094519414b958e047c9188c3312ae265c52b8a0b215a42dc5238a7b21c614e421786751236221c43888931e36156424a8ebd029530ce9189233217a330c5224ac78b2a3ee46408ac69737048c5cd8c3302462e0c08d8b9b18620fc4912873d208e346c51a8a2f13ce285437a85d11aba33ca68dd0a519ba438c85b8a211236224c68d4cdd8dea3314852891b1046490466e8a1b14c60b846944cdd8dea3314490879d123e22ac48d891d11263b6c46088230dea174472885b50b7237bc2b4800108ca118c91b81cf0fba17940788a1f0c0a199c3f682e709161e1416991cd0f5e0a2c2014b9b87e248945c1811b02462e6c90d8ca18da618dc31c81f30846337465092171cb21bd41df905a99bb28b44f389ff019e0cf460c888d103a409c7434ca18da618dc31c81f30876108c65085511fb5328690b8cc5214a246c05f8887102e224c91c8c1913ca318e1c08bfc9737048c90d83f1244a3ee48d68ac7977233c485290e3123624843f6879d0c0a433a1f8d22502362e0c0918a6d14be2a2c4b389a713be0fc46188a830c0a199c5cd8a4f0b7216d422e89b9085e2b1c2e785d310de21b45d58b1d163618945798f891b4d2e6e09183f1090630cc5cd4c318da645fc31c4b9ba44a27ec1f88a5f14da411c4c4c1cf13be259c51e8e4714521f7419b80f71d810fc69128b830236048c91a921b07e21e7e3698cdc87e348940918b83246a486c527853914da2a2c22e866f06b2297c54183110c0a10bc5638d0310da03b458e83f08237048c5cd8f671736047c912812313120d443a8859113a238ec08d909321661e7c53d8a57150a489c523479f986238ec85992290f3e299c531922714811e7e71d8cc51236230417f8107148a199c3cf411ba44a2e6c08f898906a2048c3a8859113a238ec863811b146a0b6c662891913aa44ba08dcb9b13120d4409187510b22489408f89d113aa046a618ca2f146e42e45154bd1877e33147118c6e93ab15442a78f3f0dfe081401f83288237431c71d90b3194219bc631811a93a3)))) (q (q (ReplayFast.packedGroup 6 0x299451a8a0b13a226045458d2f134a246c48c8893105e39442b485b50b7203b42098b79144203f41888cf514f50c463058f750f0a30143f28383033a34f2132c2ff0236171410386050c1a099451789ff146628dc1888a3d198628ac3438c31224d099617f860d0c0a046c2e2820704ca260469785190eee26243448c3114ce2a4459e891b112639440768b7919e926264c08d2f0b8a29545318a8321e226945ee891b148a224c72880ed16f2262228cc11b1426280c4e09215141a1a243cf8519194109965f78773023617ac2f485c522b2346c1328d89069615442a7910d00c20f7c5f14d898c1a16dc5138a8f1a8627e41ab91e5221e293444a845d0a7219bc439848d08463b52132c7b904ca297268dc60522cd33762db8a8097df280c236c5b70ee6284217fc11b0b8a081c17f8a65146a282c7be8981151634bc4d2891b1232224c72880ed16f244dc51042ff8236171410382ff145e27fc2368bef130228f469786f516f203b47058e5097df046c2f485eb12923332236ca2f0236171450a8311147a1bd41e287651236224c62f91db0a32279a188ca2d0ee616dc51d42ff8236171410382ff08da2604697831117de2814536834b1e422de41df89a50dea084c0dd89e1123633f44608a630c9e199478190ea97df11b408d89811a5e0d3c2bc8bef16f206ec87589e097df2604697834f0b8a284c5f6891b112637d47284927924e246a188c20705fe11b408d8d8919ba28145368cf517de346c28c831099bb081c08d82ff08da380c66e8cf586aa046c4c08689041e3c0c11b824b05320c0a66ec20702360bfc2368d8913120c443378cf5149d2626241851919ba26244fd4e038b8a284c5dc8ddd17d936263bb846d8ee611b26c3caff15c1350e62f8c6d0fb911b608d85eb0bd2171423685b7142225244d64d21869e1db44e6914c88db16dc53589db134628444d68a27054611b48878a4d112a2264449845d0a7219bc4398829114e33ac24986030fba1bdc02381c71a8511b6535868d172616444fc846d23322a024e0c5b714210bfe08d85c5040e280c17f898114be269448d8d51147e34bc4e08a551a420d2c5678b79041e40f2690c8231b0e49024e0c9811a5e297c1df85c519fa27041098f209383297c2e28617134a246c6a88a3f0a32346a17fd0ff023617ac2f487b905fe2954132c9c10e2209941a58b838d1235b2132ca512276286413282e10d12083c51f878f1cfa18ec22e866f10de36224e0c8bd1292468a17fc11b0bd617a43dc82ff12930f7c80342ff8cce294473b826506a62522132ce770b222e4a106c27f0d86130a103c2ff150e27043068a8d0c0a29fc51c8a5b041a0bac2cd8b830bd217ac68f871122121b4c8898265040d270617f8a39041a166c1758b831a3e171452d8a69150e28e44e082db101a203c2b680ed13ae257c4cf922113ee1db4657c34d20cd270616d899f13ae257c51290df077227024c2ca830da62a424bccbf313f512e65f989f085ff08342e2859b09721ce417f899714ae255c5328a3512f20e043b98a8b215a26942dc891b1232224c4178e510ad20da41b384131cca06740f38de292f3456c17fc9790c1a18142e282eb05fe28bc51e8a33146e34846618a2b0d0e2b3c650912685ff25e44c0860d0c0a261417f90a914c6299c535868918671b4c640809d0d610bfe4bc82eb195e183430287390b8a1ddc701851918661a243cf82ff152130ce6198a829c070bac9178fb9134a1a24661891b123e052c4438893115632845b68edb1bde48847014caf945a294452f9217077e14645ee8a3e92f31dcc4bc85eb0bd217148938caf0c0a0bac2db8eb9150243e48d64caf8b6e32ba4bcc6050b8a28b452a897921fe294487b878f147e44ac22e866f112222545ba88731586123435b842315dd25e63b9897914b912e610684b9146a17147be8e3515153df652b89d18b6e1dcc54447b98026005c87d44b9841a171417584b90f7228bc4e88f7d147a34841a88feb1d6e330c5154feb947a14646194d218dea26dc49f8d21142a0f141988cf31236208c4498fc706360c742b4821b043244c27bec7731475274625c8a3b0ee62744678c34f236d27466908cf08f7308343dc84b90b8a44547f58f7d0a32274471a8a6c93a33df408f8e35149e27444dc8a830d121e7a28cc59100961a3428c85f9037606c46b14f7d85d648bc37a8f7ca22b08343dc84b90b8a17a42f5911522a2474e3b98a6aa38f1bb49135151a2a2471c1a8877321f1473636991eea1f326b41ef8e8d0aa2153c87c51c78ee646b61c082db05d63ae45138eb706622934887866f112222545d8887305ee155c8aa51858026005c00a88a0a2a30bac3b98eb9150226e48c38cad1499445610684b90f721dcc657510b867a2792657c96313b629ac4d1922113f11ee62e282eb2216297c4d29217123624846a8879d147e1ee42c88caea21712e487fc77314b943ee00a88ec9bef0cc45fe82f703f237da809c6ed14b13fae71a8a96897343ec3a987770b6e17a416d85c505d629448858979097243dc51f8e0188ba345225cce0114aa1b243338feb1e461a342c8804b08461da425a84b9202613f429d49798bd617a473b855112f243fc00a90d7228143fe476801720d608a41a7832aa1ef2b3c8d150e99d5a180a85cc4631a2942de28386490add) (q (ReplayFast.packedGroup 6 0x119449b89af11262304728878b01da084c57f88b313f9128e6fa888b09462a0c53d90bd1e1e26e448d8cf30eca287c1db834f0af2153c2a888809373298c2dc89cb1326254c53d88231126477c72885690d1a03b423284631c46287c1a78751064e16441db89f10eca0cf40e785e5124216d47bd8e828947222c6fa84a31372252c4e1898b14ca29b430286670dea2d4c29c84970d6e1b2c3668f4d1f97237c39a82d31dea175c2ea8e429deb246c46f88a71dea180a7a6c42f0a72199c30288b5102e21c458d8b2f092a07e422b85b91c421d6c60287a306fe2b7c6c7804696a726e46fa888b14822d4c48d8f4d11be21242dc8a6d0baa175c53286670dea389c4c589c312963dec39a87310bfe1b347568d0b078e27b419e84049e9b29946448a6c96a72904346921b1386252c4e889ec9373222c6fa89b916a53ae60e3860296a72a2c2e885b9132e255c5a985390cea3ae445388df123616d430181c71dea1bf437d82ef05aa1b346094ef58eca0fd439a4eb9885e22d44438871112630642ac84951d7a032402387a11eea2b7c0fc8b1a96a72a2c2e88a471a1627cc76a80f701da3bd45104af396da2d4c3f149b98c0a222c33388f11bea3ae47a688a715e6174437a85b9137237bc4a1819a95e7181433388f112ce277c52789b91e3a173c2e9886f10da2eac58e83ad15e6417c6d34f4d8cce181445a8871112623043f191e716563c745278e5111de1e2c076846304262bfc4598a169e3b11745974eb98c0a222c33388f11bea1cf42418eb9114e237c6858f1d0ba21bd42dc8def0336000476a89329e3b181433388f112ce277c4fd80cf067a073c7a685cf0ba63c7437c8abd0f6e1e8402481310fae3d965d583ac9e3b181433388f11c4e3c7436685b90ba6173c60287b705a617ec39a4f1d8cce3c727a6c9fb1daa03b407b8a291deb22cc2a782250aa2010276ac7e91dea15b275cc4830cce22d444987e31a1639f42e88e510dea03b444986050cce2304595864d202a084c4598eb91bde238476f4eb99182274491b4e7d93be27444fd488b9bea1cf40148a5114ae295452f86670dea222c37a85d10cce18144df89470d1a380c48d87d91046230447791930f16118c1098e2314320d3c3a88325065216441ea80ed13d6402c19e8e65839e38d6022812e9c470b641e283312135380e679876514320edc1a7854f064e15e42a8803e9beb1dcc2514bc587863ab2062c0f7116a1f6444988c10c4a004462f802d202a10a406291ea93a31f6440b8f1093830b4c39848f1807600dc01c8f4c8947128c4e08a0289471ddc39e802906ba166c4e88a6b151229744b189a313b62a04302866711e23624547897109461bb446688df1c4e1cc439782d505a614c46ef85d30b7233ac3d9805b08c6202c43f84c30d3e097c79b80050c9e2f148e24ddf8b723ab26c4ccf509ae26b46c2c3dd1a5d128e46088170fb222d42418a811512199c30289db12c62a3c2518c9508463c44229868d13f2461c78544d789ae05a47e54d2f82ce447468d4d2187b6436c1ee8017224927462db89d09a37153c6384d0b8b2234063468f6493a31cf40148a5713a2295226bc71104e2409426b86b499eb13543878ccf961a43aa650c6670c0a19343278bdd08ca472442d4be387b6473a5eec6670c0a2e243268e2708c610ca4e8c6670c0a2b1448688c113a228641ec834f183a084c3278ae10dd629647ad8f970bd634820cdc6050cce33ac23288df123616d45cd819b0f6e333c60249d185b21fb24c4c3311046224c7e38fe3063a44cc2b448e38ec61d7c1db86eb1b851e6e8d58a628c7f03fc89845198d123cca188c6891695046e1708dde8053046c01487788603083c103cf0305fd00a608d8207141e2a1c01486050c1a29fc54690b104cb1b4c8bf8c31016718bc31e40298236081c5078a5b04ca2a4c0598301041e1964006875911c600a431f84431e7d0c061808665024618bc3458a4b15da2d5c54686d31e590c0651c8a2505c229a46188a8d060248ec4fb4301950e083c1a98f0305fe012c525866f16ad0bfe129824f057a08da13ac1cf066e1f743cd80108167046c1038a0f14b609945498a9914fe29a413a85c5005202cc1a3811b14b629a41038a0f14fe2a642e28029016628e428c8a9914fe296c54686b9150e1bb453485d30b9e267c4eb895f0bf61cbc46f88dd116a23043f688cb1a02189c57082e9161610a41568e228167174c51c8a87133e275c4af8a2505c20ee4406873b0fd62d6c414879d119e1f744fb835301662a3418880c101be156456485fd085e1d6c525837f0602012c6c240b38dda1ae45858259016509d608d8207141e296c51c8a9914fe2a1c4cf89d712be29a417f8a2504ea238e3b690071a3d09d62cd820702362a1c51c8a0f14b62a64534895f13ae267c53f82ff144a09d41a38a250a33153c18885192192169c2a884d511c6435c8864519960a0f842bc4311860e080c5824275941e296c534895f13ae267c53f82ff144a2a3437686b919d61194231834706220ba41738adf0f0a21f42dc85b5180a130c16a827504fd0c4640687eb101e230c2b6806515c10bfe170880d0fd642e468a880f15ee230c23285b50ada16e407f80fd15fe3e2480a86cd0df22c640fb848a84cb342c08dc11b0b8a081c2cd82ff04ca265c52b8957139e) (ReplayFast.packedGroup 6 0x117444f865311162fd42b785cf0632427c57f4c098b722db422e8bf317ef231443a880f232e10ac76d8bf50b9e174c396c5390e592fce22e8653042630744eac5b7144d1fde2dc8c2f08ba120c34487f71452275446288c710ea203c414842b17ea3f1c2e78bd793be269c4b38f7b218127564ef896708ba227c329888b17ea42d42b7488b912a14e45eb47f786b2120c34489d480071cf4014819b0196103c45388df1236000c25584a3894630bc5fb44a3a37e128a396cf7b0e6912ae3b990c522d5000e39687ad019e0cf40e784ab1106223458e8baf0fbe207444f8edb00061fa409880f100921e8456f861105ba193c0ec8c7689571eb40e7833d019e185c3fb88951132230c3ef889f09551fde5b686170f5a033c19e81cf183216d469a87f7118a2e9c098809500921ea43d18f79109738842fd82848fef073c19e80cf0c2e227c3d48435026221843eb87f71762212c6788edb145226cc2e885e517361e4a425c33d05b235645f98c77072207fa3d6c9fb0ba233cc445472d8ee61cb43d688988e5b1dcc396888d0f5b1f7c3d6472d8ee61cb44628ba70f5b16dc425472d8ee63b6c30b889f19e2170c19e85b7039e306442589db144e34d476087d505b203dc42d8ad51e5d170e2db89f8846f30640788236881f224c0cd87ad081e284c2e88e5117ea15a40768a0108a61a1c6048cf1247112ae60c81310b6a1ea2207c8930b8619bc33287ad0336103c1ac84ab17ee1744728856901da114c3968c0986b2012c2c88d631e1a12dc3e68443011a14ea5fbca4f159e28a2255c2d906622fdc251d0c5149d103e06585c30cde1eb446088930fb2221c0cd86170956222c067833d039e1fa460c81310b6a03b43d48463081e3de432a85d1094512ae4498edb05b20cc45fb89df095627ea5fbc893104617447c286430ad1227e23191728b87032c4438b6d0f5a230444988710b8611745fa8b891966465c32985cf0ba2183c076821315fe22cc51445c38336032c3d685c306b21a2444f8be3959e275244fc19b01961eb42e1889f1a16285a44fc88716da230443882d91ab243148f38a4f0ba20f144c445c39182224c3ec88870c2e227c067833d039e306400881310b6a170c3d48bf5137317446788a288f5301243d48434913f221c5b68893104627ec4d585d10ad211942318e23111733c44f247ad81961eb423644ab839e224c41187d91e2a03dc62f856f005a04bc2e9864300920c8425587a08f5b1cf4014819b0ee61f6406587ad111619bc52690c51095222e4ed89631182224c43887d910960d648628a4d221e455422e8cb30b9e170c3298aff04263074513484b93f2033c19e87e923c203b41ec8b7a8f5b16dc065472d93aa285a2e1c463081e1932251ca29042622ca11bc5b51bd5032e0cd873d0052295c50180cb1092229c46f890d123608dc37b86f514be1dcc2518a5d072a16f42dd872d0cde170c51f472d8b7616f41ca872d0b8743142e1472d930e26fc4a38a3f0f1e304c7bd81c70d9f174c30145c3930e26fc4a389eb19e20cf40e78db71432101c1e18f7a89471dcc3674237940630bc52f877314ba0e543198a59046e135c3378a3f218a27ac6db83b71f2e222a11bc7730d9e08dc4f5872f218a1e3a11bc1cf14060cf44c389470ee62974367863320a64114398872f0b7a29641db82d31d5a135c7cb81930f71032e0cd8a571406208c438889301961bd452f82370cde28fc86284a2846f1cf4014868914ae1bd452f86ed14b2135c2518359218a28fc3c7845d092612340228423201618ec0f589d5046d128e37589eb067a33c450c84a305b23e8457a44a393d6286416c8dbf0c961eb2065c73d0052066c52b84a30196295c52f85c312421e7448f88ab1aa228fc2e88a03130e251c3968d0b13d51cb619e81cf0c061cb4203840507220e4c1e491c08b87174470140cb83361cf40148a570946297c6a88a3f0eee280c68589eb039e0cf43a985d11182205c3ec89870b36212c44f89b90b860e4c18a80cb1b1e03b407b82fd14321df460488b28b8726fc4a385c2937337d4748489fa0f62f8c422484b93d6073c19e8d51147e1a1c40b87d910960e4c18a80cb16a603dc17e813105a228640f9804517ed212e3a985d1137e251c2cd89eb039e26e442583910b87016c44f85c29beb228c5f1cb451c05212e2e889eb039e26e419e8b5305aa212a4dcc5371d222384397484b8ba2185c67889b88947280c4c389bf128e1dcc52e86cf0946173c2e98be30cde28fc86289eb067a073c4258d4b8b7a16ec7bd484b872a101c4258cd50bf61cca5f1c5d30b9e261c4df894717c627ac34490c5147e1e3c22e8bd720dd2f8e2dd8395067a073c5a985bd1ef52d4e3988ce7080d128e3b986cf14ba0e54251866f147e43144f5833d039e2b0c488891311561e7480b8602937326fc4a387910f961ecc3fa88931046205c50c82d906622ff417b81ff1cda086406a811f0f591b3e52e86b70d7626e2251c89317ea1dcc52e83950d9e16f425149b994b2135c6d88be3111734bc3dc46cf85aa1b3c6a544a3872a16ec51f87d9137e251c30b8ae30f661e8c3fa8049094628641ec8acf069e27ac193833d039e460a251c8c1102e2ff46ac81fe833737d425189af12ee24dc5058a051406282490a8a130cce39642e88ceb111616e40cd488b88c6))) (q (q (ReplayFast.packedGroup 6 0x26e2667c60d0d39088e045808f1dae08141114cb385b23772652cd2321d5324e14c8252859f0954167426384c61d8a108c29f042131de617837c85f3297c5368a2914260be44fd4c2f8aa209b4611c54f010d30261a788b300c20c9a3cdc79b14c92fde05b83088dd301ac03486e881b7036c52b4bf392b6266c4e98ae497c7254c4c989cb15c914ee8d3837a89f712dc25a84fb0a752f5e3f781fe979f36dc4f54bc58d1a3d9a5dec605163218a435b84231e592ede4f5833714310c0634483550601052e0a58a2a96f728f47238fef14bd2d4e45e8a02969b0e044248e3307fe16d4592c5b91ef52c7602f900a95e7274448d49cd9c82384430149b987aa2732478c75b0a023d2a45ec3311845227650f86b9144517d63018bbd1aa9170e5db87e88007152400143b585820942150c2a1076913f6087888489cb00fc020832888ff0edc67f4003800611fc3b9915888db329418d439f89861394592400388fe000c39e802906aa11b41cf8dd109fa0f642bc446d80060d5445e85f508fe1dcc4b88a5714aa296452e85c30cce1bb43468b9320e616443eb88bf11ba27ac5708cf10e62073c1098a1905a209446b083371c690e7e0018355117a17d439e802908fe1dcc859839f09fa42fc182820b08da44b40358167212a02dc0e88d6319ba455c8b58667113913f600188bd0bea42cc23f877312e20dfc66e91572296199c3768bcf22d62e4c2c88af311e2199c2db85b913b6289c4fc8337039e2d4c06282d305aa212446f8401178a1cba1cfc73d00520f6480384fd04ee0a441cf44fd8e7a00a41ec8b7906fa425c8758ee288ff1ddc23f873d005226e4001447f8eee154400188bd0bea1cf401483a306aa42fc182820b08da44b441c84f9016e13f439e802902ce153c76b8fe90b4622043338d0b08fd22f639e8029117a135c3b98d8919ea2c7468d85b70f712c7626b801521b634ba45ec5f50e7a00a400188bd0eee26e61d18dd0917b1cf40148003117a153c2a89098917b22f41d18355060a46d405b8b7d0a9e3b5c63883ea917b15442a78041192517d60cd80028b87295c45e8a5c88db353c03781612259066e34483551ad903ae31e80eb0c71000e0018a5103361dcc2db8a6a8337000c8ac800314da066c5288a0514ca262c4e1894b0e7a00a41ae85c308da0f1416c83311372299c30685f5123624644908817104638e446581ad0f3a38b47f18c27043608643c288070f5e097c274446d800611b40cd457b8cde3d5a236c46d1435032e0eb90ea8007066c065800314163df42bd498589aa2c347f447ad8b9e174c3dd879310fe2bc4350869b03ce3afa2bdc73d00522a2c2bd915b0dd638ec36989850d5d15ee8ad8a8b0f5a15ec31089b98da6153c2a8915f130b13447aa47ad8ba216e48df83c505b20cc448d891d123e248440b882311263354455879d1f8e3f8c18e85b5184e03f43d687d185a627523d6c9cf12ae1ebc2b4899705de117c69a878513aa0fec5a8457b8ba216e44e7899712ae28843d68a85186a246c48e891f1242221c4498cd511561e7472885690b6a03b43e889851ef615ec1e389d513723fa24eac3ff080a0dfc3008b4d0eb526e61978884930b071c07a860313e614e45678a468fa3116469a8a47039e2b3c4f9457b8ad216e44e7899712ae0bbc7bd87bb0d7e1f4443387330af614e42ac8f7908d11eb636986b104e63fa2255c2d906623f1c47382f70f76183c3088ef680071cf4014819b0006170c06587ad0b6e12aa3fbc05f13c234247fe44ab9346276c4b18a110dd61bb437c86f7151e1fdc51382d9066212ac41188931f8e3fd43f6864523fa222e07e856e89572a3c3fb84ab144d220e1c88eac89572124508888313f20cc44d189db12c616d42dc8985114e12ac3378539111526162e285d30bfa1dc47bd8cee911711745fa8603112a071c444c8731cfe1eea441c0f7136a3e8476a47f787b215442a78dc311d11eb639e80290336000c3bb85c38ee61bac30b86ed0dea38a44c285c30d5e4414577465589aa333a2e1c6d30d0e128e31b84431ea911b6344834f17c633c2215cf3d04ed103e35b88a710921804004c75b06fe2fe2001c003019611b4004431987820b4c20240098006103c48d8c2f1425000e001866f0006032c0cd800909561dcc21583190b8510ae3b985b719e2289a004c003081e246c45388490196066c21587ad0632073c19e80cf0012220c4468baf0fbe3b6c69a87e9005604c4076809500921e843db82d3080a0edc1e38b7b14510c660e7833d019e03dc0088ed50faa2b545d783190add002630b89b90b6a30642dc8b6d039e0cf40678ed51bde00dc07884a302621ea40048ce91ef1128e3eb87d517622ebc7bc84351bd6218416e8fdf00b5002602487a90f421e8c00484630c1e1fe4571865507222cb410e442b8336103c48d84a28633190c2b385068007066c34480cb081e246c46f88a71092000c241842b0b2a1fdc3b9888f065e0d3c4448883111a2c743ef90fd063122263b9845d0d122db42dc8bf706330c644ea47f7985e1eb40e78fb7090616e42da8bd70a721b3a215c45d0d121cf401483590fee1dcc215888311122c745d7830f10e6227c3298bf30ade173c8cb800115fd10ae22e8b6d0b7230241988319118a231c43a880f1052465c2158edb17ea3f1c2e7872c8633) (ReplayFast.packedGroup 6 0x1ae47fc86c30d2a1dfc1ae88f5175e232c76d85690ada16e40488c0501f6200c43c8e4304be1bc463b516b930e294452a8a57067e1e545c686ed03f23282828d0511a2945468a88556a0a3114c7f9c6851fe5155e2a185e70b8a164c2d1916b005243e4900873f11fa23d447f887311862ebc45590a315760cfc1c082db1ec645fc58087190a7203042ab8603092a04a40e0804514ca27cc828856ca2ff291c30691dca2f719fc76a51738cca3b528b5c5e90bce17ac89acbcb1dad31de35091351321168e1ed85a318ed3d8e5288a3f1ec6295a60bc9eb0f1e305a133c08b011e099c8465167844a0cb2761c22d1d8545961ee87709e171634785515f809609328a0c3df22812d9e0258b6696072c0c39f515b95021f845444c91a1be32426ebc68b1bad41b61ef906ca21709d44fb4ff1a406442a617cc2f1fe13cf61ee81671e79455e12a86a0a2ab390450f8a7b19761bb444f4011839e0cdc00851518e2a3ffa8a5c3df06592c4e0518b1315e144d62848af0a267181c8d24fff8d0a3ffa896ca8f0c0e2a02892c67314114456698875aa2231bb45708731050231626c2cd851af944365158a331b4e28ba885c1b50ee144263f98c58a20f14e4142857b0c0a4244713864d054e301422d87b6a173183c85c50ff8eda0cb25ddc45d177543ee5058c6f146943e633690a8853b2ddc037875b053a18e287bc3db0ee143c6102863ca1cf1cfc47e887323ce23fc4558cd511ee2eac8598957132e291c5428a7b0a721ae474e88d90e6e180c36d86f12183071c7bd50b597822c0e5818e6ea1630d4c6b64b3b96761252854c679148d42665468a7f0d72292c5348a8d129a2a1a84acfb30e8541ce33c8a44a0df19d453f48d98d72236282fc5e90bd60202829d1c313cd405e7f5854f08f641a27fac1cf13e13fbe20e865a9fd71c4c8fc4fdf82ce04627d0c22d20153d0e7a184fa9efb018c1964f5d869e223a7abc5e90bd6005a6a5c013002e00f258ec539114a23747db86031826174c6a5496da41e33321dacb1d10d20ed2030d0f307c601844b649099212208275fca2707723afa7a6c58b17253c3e65386029d7f28ec51389f91422488c5354b9d863a2e74822470d8e1a3ffa492c70b1249377623d8ddc9c7308b41a7896192c234fa579cd89083a3772228c003037a114404685eb07ba059c84687730aa238e400e837906fa152457981ef07423c8408c8f0d19d138e60b383dd05f11146001868308a12f2e00e801508f61c545e54451837a38e42f4800308a2154475f4f0d86ae242a77bc3550941114600a90db0e2a114275fc1bd1c7217a40018ebf1dab1c547ff4ebf802e010271cc1bd000639fc2a886831c71062e0c581d09d07181c9134e7f87b6327a71cce39002a000c73ec2271aa138e60de80031c6b01046da8267193e005a6dac71308ea196a65ec683000525f641188bc85f3022c21541d58ad2286a0dec1d5000632f42a8897d003a15242d18db5011606f488e871d08a23d7417c497d8aa207542a7854912f937d61118a589b6b0054136837d04ce0b34340847b179510ae215837c9a9f0b0415e865c997b075400185230a4e41a2583ca0914c6287c19989f095e73474370c06b1b69080626a870b1619075610086e100060754047808d07d608cc3418d508dc343ac0eac1d50eed145e2a785510081099e6ee8061160e19720eac0030d06080400181d504ce1b8428b865c8dc30b3438e45178006089c0ea45018d3645ec3b042679a2609cc3ad837b02c22b220eac5510d06153c0204119823207540df40418082010c32f42239bea29f2100c5490402000c11184710aa2153c58480888447080411180030aa22bcc2a78089089a38d43708267197a145c28e85011a9e3742133c2230006080457986e10a9e11342a88089197a145c28e85010b4e0584037826706ee444411383709c6b000c1008551044602242268e350a2e147447886831c71390650482d9143d38e66a887591ad538d62a88201011232f6584800295e71544385854f1b860222100c2010eed0b2e32f865b05961c72496c6ef14b1114632e823103de114475542f98cc644d40f784508403000c7118deb09061a0c111855106e6153c8b28b09044e114c32e86eb0e3a022c63b8c2f0582439c0b08377040224b4037837f09c212841978e39197a38d457982d905f22812579ca1b145227f44d9893b144627945798c349c6b298c5418e03143d32f665e8e351c73294452f8e03143138d671a82f914da28144f683c51c6d0be62dc8e0312ce269c4ef82f91426174c2e785fd1cfa3dec42484069c0717447014e35943628a451185d10c0e345265eca63150642f450f8cbd13e112863a884a104a10dce6cc86d909a21d6c1b985a69c470d3c69f4deb9bd6000a708ca19142e288c50f8607092d380e5ec91be9beb2cbc5244deb8aa2153c6744ddd8cbe21a432d4ce98d0611ec5848ce88447152411187769a5f11ec6978b108447000c33d82231b7f354411390ea9b13148428e865a9aa31974292865e99ff411c8754223800619ec1118cfe8947346c0b08b770945088e6a88d1b02ce088c8834d518da63a1c31b84431e9534be37f865e9a37169c68e84f7243933fe0018cf18cf6411c2a8854f19d311ec020865e99bb3c54885492d8d1a0d644964c099372278460449b9869e)) (q (ReplayFast.packedGroup 6 0x1834107868b1b421d6c35b80908af716e429c85b50af6116c79745a397ba179c11885570b8a168c332866d0cf2291c4a48207841e288419c874311ea2ebc92383530096081a2d1c55717ba185c11882eb0a860a8c2e285a314b21cfc4cd89d3150a23d45d7856d0ad22fd42dc80ed08ca118c21a906d144510d639f88f5175e317c07f80fd157a1f1c42e80d3001e13bc21a45a397ba179c1188557054617147d6873f11ee23f447a88ff169e33545d788ab16da15b42b48edb1bde41042d1860d144203fc4a28ff2a0831cfc47a8baf0ada03b483645a38bce08c47d685c50e7e23d45d7856d11fe22ac6f7856911ee2d3c5b688fd118633545ee86170aae0bac15190510906410451085b91d82168c50a4ec188c61bb439f88f5175e3b6c47b8b4f16da23f466a885105d20b9c56f848b0f8a216c07a80d31d82003a820c73f11ea2ebc2b4856d11ee2d3c5b688fd118641044a2c4830e7e23d45d788fd19aa0bac92385b910ce14c4378873505a2083c34583531289219e39f88f5175e15b407e80ff18be3b6c2b48abd0f761f1c43380d308d23de400750519db615a42b6914701fe3fcc820cb2b23ee2b827f9c5b9148e16d422c90c10d7e0bba7d6c2310a86171452b8e639b0e1194231873f137e251c47e88f511862ebc57082130ada03b457f914b1431361e1878fac97bb179c11885430b8a2a64859873f11ee23f447f8bab19aa230c4558def17ba29944a58a5114ce475453190a7238e16e464a88d91c4e1ae421485310e62119c16a904097bb150c2e2823115321cfc47f88ab1bde23d45d788fd118623dc5a790b30aae0bac151841516da15a42b68edb17ba2a1453e85b9165616d40fb8949144507de23180ff01fa3e2424586cd03ee312a5eec2311532150c39f88f5175e17142ab82eb082a15b4076856911ee2d3c5b688ff115637bc47e88c321662f7453d8b2b08c62b8457f82132296287a5eec2311532150c39f88f5175e17142ab82eb082a15b407688f7169e2db447f88ab1bde23f44618bab2166166c36186b90efe10a42d1906d073f3b6c4658ad910a20ba417082e70016288443f839f13412b6651a8a151656361a20ac73f11fa230c66a88f71756296452b8a550d721e543bf86ed15c22f74398906310c20b5420a4abb8e7e23fc4558def11ea2ebc47e88c319aa23dc5d590b323be439c55d87e31ec615a42b685b90d862cac23186b90dda2b84398906315fe0b5456c42318aae179c2e287150b4608c451c8a8d22f629fc73186070cea292c7f9845321f629a489f8a249cc7150c11885e70aae168c51c8a8d14fe181c53487150b8a398c525905112922892828c2e120a1398e5468a7f0d72296c53489d7133e257c07388b111722eac2da85b9175e22ac46e90c10ad108c68b985570b461c542f385eb0bd2398c5179151046244d28a8c73f11ee36ac89b8a1b21f70f7c8114e638b8a398a860c53908b2304c797d0c10c05398e39f88f5175e38fe2b48453224108c664c82311dad155e2a185e722a2155c70cc5a300513276231846506623cbc10c8fc710b6122c7608e3e98ef1bb43068ceb08c611944eb895f112222fc2b68ae101da084c57f832d1449206e53f86b9150e1bb44eb895f1756232c64e86950d86001402d87b310fe202c12f8c768aaf179c8a885a30aae29945338a2f025228122abc5430bce45442d182cf0b3617142ab848300ce185c40d8aa30cda255c4e78997150a46e451a838117c2357416d922111ee23d4480885117622ebc3ce86130c2a3cac17b856d01922b7c3c087ef0f9e07fc08083b9184d206e2d191510a860b3c2e2873f11ee23f447a88ff169e20bc4618baf11562db42b4856d1db637bc076881b141a2764505889f21a211941098aff229627f240dc5c5175e15b456a82a30b72206c5428a37067e0e04232846305b648846ae8b01199603243e9481b8b8a2ebc2b680ed0b36206c3068ae108ca118c8d2821315fe452c50a481ba37228d41c08d5d05b646949108b010826185406487810f0a1f3c3f28101033a0ee487d42cf9406206c51640918e621a7416882ce80cf0a8c54c91870e7e23fc4558def11fa230c66a88f7175623d48598067140628344bb893713b20f2c4ff8a0b14122814731864f1c4e227c2dc82d520c646a2033c73f11fe22ac6f788f5175e23f446188f717622eac859809114b2256c4cd8a6714fa2a1451b91ff0b720cfc1c082db00ce2c02048c73f11fe22ac6f788f515aa23f44618cd5216645ac04891a51465024639f88fd118623dc5d88bab11ea1ae43ca877f0d2a3fe4048898b145e18c416d833f1c3102460fc8baf1db615b42dc91a51c42024451a87fb01fa0874570518785460f6c5f9c73f11fe22ac6f788f5175e23f44618cd511ee2eac8598bf3140628344bb893713b20f2c5058a09140a398c3278e27113e0c3c2dc84650ada0b547bd9063180a03ec56f4bf38e7e23fc4558def11ea2ebc47b8bab230e29644ad899b14ce29f454285b90ad215b417884650b6a118c6028bf301f63c5c56f51878e7e23fc4558def11ea2ebc56a88fd118633548b5918312a6298c53d85690ada2b84232846301da2bfc109832d143d460e39f88fd118623dc5d586b90efe1a543618ff9085245fc53291d5192a23642dc8531180a218c233517f8f2a07e439f88f71756) (ReplayFast.packedGroup 6 0x328451680b30122048c60185cf14ae261c4df894714b62a7c1628d1f14b232bc37683df1956286268fc543145a1c446188c8123ea280c0f98a190702138a657c54314b62a7c5168a57130e26fc4a38a59059e1bb46559007143132ae19c874711fa23d44618ad5113e332a40ac6ed0e7e23dc47e88cb1186325444f8c2110a209748c742c58a86296c0598a9f194228b404881231806173c4df82a3130e174c3dd87a514ae251c2b2808f14aa1cfc58188fd11ea1c444398ad523ea286492087dd1996011c2048815090228fc02584b30ee20b1435a44b38a2a12ca650c2a30a8602cc52b8a5b0122135c581854309ae296404783ef147e308e34584a29607295c52c86ed14b62a7c4c389bf14aa1cfc20a87950d7223f447a81f9160633544618ad51941300e60180b30a86295c52d85650546024454f823523ea1c447318a58980702cc2a18a5714b62a7c26b8a591b0e0f6c4df894714b61cfc47e88f511862ebc57082131d8a28645eeccab0659219e480879d0b6a1f4e7cd863e8bd7173c2e983390e8623dc47a8901169e20bc5d7879d16da3b6c7cd909f0f622af43db87e702ae17ac17086490b6a3012324c38307fe09ec1b2463fa13e3dec571838307fd17ae3a189010f3a23f466a8a330ce616d47298ae31c5e1b3462545e987062b8a059c091193e15941648715011e198c2a78fff08f502462a185e90bd602447ab8013002a3a143b985eb0bd2024400a8f570026150c0598e848bcf0b6c5f0833f070223dc47a89011aba1c645d88baf0f3a0bdc2b68569019211943e9810107761f3c0fbcc271c4102ce0488d1f016617a42f580930bd217ac0fb89e100be43fa2d2cb5d1ce907de2f485eb1ffa3d5c2f585e90026005433685430f722a9447e88c310ae210c2f3901d0b8a23d45d7856d01fa15a4232846301fe2b0457088ad15aa00cc2dc8ccb199a07dc5b586d30eb63d2c3b485a483ef03f4232846301fe2b0455288fd118619b430285b503ee1be480a40b381221da482f4091812202cc2a180030b431a0c3864435954a23d45d7856908c623f4461866d165615b40fb84348aaf23dc47a8851175e18442b4863f0ad902ce059877a846b294454f830f145908be232846319963832059c091046a1c442f585e901662a640eac6d322263b5a059c557046a168404881d5045e150c2e284d70bce00a439f88ff115637bc480879d11fa230c47b8bb117560a8c324803b10ce29944a580b290cf00ec1ef873f11fe22ac6f789010f3a23d45d788f7169e2db42b680ed2282219c2328bdd18060cbc8334c038b720c341518c231c66300a611cabd0fa6073c2da8e211ef60e0c2034c0381da03d465789e297bb029461148678e7e23d45d7856d01da23dc5a78b6d0076282c9108caf13e5192639f88ff115637bc480879d11ea2ebc47e88c311ee2ec45d5856914ca252c4c580b3940a16e419f838105b6301c7198b0103e603243248a630da602cc64046498c0a300a2d0c0910a86179c11a855703aa171426b80290e7e23d45d78a2f0ada03b48a0854f0aa221ea0eac1d50a8617142f382a30122135c014873f11ea2ebc47f88ab1bde168c480879d15aa23dc5d587110b4229944a58a1b0b720ce41dc8dc90432192470e8a0504ca298c4de86b717b9168601d85430b8a179c151809109ae00a439f88f5175e23fc4558def0b462b5447b8b4f0e2217ac2f48b6d10ce11942318ccb2002177c2d086b49c1b15b45dc8a9b13fa0e0438c82f71c6639b43e948678e7e23fc45585c50b7223d45d7856d11ee2d3c5b6803b12021e7456a88fd19aa2ec438882a314420ce41dc82e11b9203f407f8945141626f42da86b72182219c298850f1e75251601d8381184e2d447c68e4283ab150c2e285e70546024426b80290e7e23d45d788ff115637bc2d189010f3a2b5447e88c311ee2ec45d5856903aa29944a5898b06720ee41708dc9063a16e410c8945140a099453186050c9a40dc5eecb1913ba30a4277913c928b0b841dc833907022ff417b8e33184e029c721877d0dee19322d1c93f146a28bc50a85690ada0ce407e80ff091618441718eca8aaf024426b85e70a8608d40148a57153e150c2e282a30bce294426b8a2d061e08bc39f88f711ea24042d18bb1175e1e742ab422f87be1c442f389bd1fce15442a7822f0391155e22e8a3f137e251c501833f07020b6c60382f71c6607cc736848b03f229543458c80861f26fc4a38a1922760ce4170874711ea2b546e4831d043203f407f848b061d08d611a80910a86296c2f387110b8a155c436912108a61c341158f250d0a29fc5978a4a8aaf2ebc71f8a68846b024411a8e0d0e7d08d64a288fd10e602442f3871109ae17a45ee8a2f1c32286c11a85570cc538662f388f515aa23f443985e906720ee46e482131272155e32e855708a6298c597868514812f7647a8baf0b8a38fa4a2c5430122383426b8a2d0e7e23d456a8bdd08a62512706c6650e192f7638889391d1e084c50c913b067237224a2c5430bce168e52885c51c19155e64c854f08f508c65168e7714b902462a1809100061a0c76a40918bce150c1188e190bce08c42ab85430b8a2f742d18a651296270c4c58a5114ce4754552866d11fa23fc66a88c311562b8464a82130af645643b687691482299455288fd19aa23dc465866d14ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ebc76d88f7169e2db447e88c319aa19b430686ed07de04a464a8b2b1dbe212c2b685b91d8117ae2a1856501660b140148aa511ea2ebc76d88f7169e2db447e88c319aa19b415189b7146e18343768ae11656227c109884b0ada03b48a58ad8876b048c1518957132e2a1451a85eb0cf2291c1da820f1b42196451083390a1e1d0a1dac997139e255c151808b011e46e450587432442143c4f98a21069a012c1da91f48bd72a144cb89570aca0a8c045808f0e7e23dc47e88f512022ec466a879d045e143c5ab8a208a1f23d456a88f706720ee41708d25063a214407e86130c2a1ff2117c997139e255c8dc8a0b05b60e0471991a5180e2c04309861503e603243c08639157a1adc29886f10e5d019e2a8886680c3150c2b280b3095600a454c809100ce1c448fa873f12021e7447e8cd500c2026c04c8edf136626dc39b8339077240da030c59b0546150c2b280b3058a12ac048812300522a64033871123ea1a4411784350e7e23d45d78edb11ee2d3c5b689010f3a2b5447e887311fe022c28785d30b9e1e4c3dd887f095a168c50f85b51e3a285c3b883b7075a0cbc7d9804b00c1168e2e783b91996001c2f544ad969e2db45198a150c0a16d419c920d035a0b8c2c3848b085212b2287c2a30a86159405982c50052024438891f50e7e23d45d78edb11ee2d3c5b688ff11562b5447e8cd51756048c2b685690b72168c229846308ca332c50f91430c0a16d42878abd1ef62b8c36686250e6e108c2958c568a1f071c07a860313ca14ac5de81f306a6012c41582fe886b1cfc47a8baf1db624043ce8ad511fa335447b8b4f139e28d451085b506720ee417087dd1a4a0c744f9821301fe03f42f58569075a14c422c850f0e6a291c168804b06a609421d6cb6d0fa62af2117c73f11ee2d3c5b689010f3a23fc45588f5175e2b545d8839f045e0eb404b89af136630544db43ad8b9e174c54d8bb90e7e23d45d78edb11ee2d3c5b68abd241a0eb421a89fc875b1cfc480879d11fa335447b8bb1180e38bc721422f9db615946f78569045e168a1cfca9b1772273c51a8a2114160ee46928fc707021b142f589450ad1019e05990b30a86159416284ab00522a6439f88f5175e3b6c47e88c310e60a8c045808f0122166c3d68b2b073e274c51b8a7d0b6a3c7403383ad0ba62af440a8b57a3ea154443483df10cf0c94904832c902b23dc5a78b6d23d2288c21ac3b910cd0eb617589d311ea2ebc76d88f7169e2db4151808b011e15b42dc843501da288c8fa83df1aed019e2b28a990e7e23f446190b311ea2ebc5958edb11ee2d3c5b68bab05460eb4033439f858a150c2b280b3095600a454c873f11fa230c85988f5175e166c04887ad16563b6c47b8b4f16da33545d582a30dda2b8476f8b5705d60e7c2e9807d0f261fd4400887f102a28cc90886b920c6444410e439f8e7e23f466a86ed1dbe230c64a846315c242cc47b8b4f16da23d45d78bab0ada4104762889d143e1894361839e96af159454c873f11fa33543768edf1186041c85988f5175e2cac76d88f7169e2db415180670ba61e4c55e887f102a28cc7b289fe8f5b1cfc47a8baf1db623dc5a78b6d11962eac15189cf150a28d453d877f0d7244bc17082e9144247d482086eb0f5912ae16280b30546023c048859b09ae0f6c2558a87151a2aec507881b16ae19bc5c44b5789ae15940478a8d18462d5c5254b899846292a40dca870dda275c4cf895f153229fc35c881b0ba6173c55e8f6511ba1cbc39882d51bbd206e54c8a870c1a1bb41ae8ceb103631da55dc3a3185d206e54c85b9103512ae26b80b3011e024455d84ab0cda19e470644ab9576024487b82c70dd60b1426b80b30e7e23dc47e88f5169e33545d78b6d1db632bc70c873f11ea2ebc76d88f7169e2db447e8cd517620f6c80884d70aca0a8c045808f1dbe38fc2e985cf171228347ee84aa9c7f1cfc47e8cd51dbe230c47a8baf1db623dc5a78b6d05461834595884b8ba6212c55e4e19811e273c54285d30b9e16e46c38e0d9846291a6c3ce990e5932be05982c50e7e23d45d78edb11ee2d3c5b688ff11562b5447e88c315760f6c04890f7058e404437584d7054615b42b48def01da361c6578e0d144628347e38d59226138362b282c50e7e23fc45580b309ae0f6c47b88fd11862d3c5b688f5175e15b42b48def01222aec87b808f058e404476d80ed1b0e32bc66a82a30c1a308c8284caf8e7e23fc4558def11ea2b545058a211f8e32ba6c3c08b011e2eb2657c73f11fe22ac54288f7169e2db447e8cd50546023c6118ff295770b141ed84d70aca02cc2a182a30116023c2cd8a9921661cfc47b88fd11ea2eac5a788c3175e2db476d8caf0dd60b1c8088abb18062cac1d6856717133b8c1be43ad93a629f450685d3075a2af22b3d0b30e7e23f446188f717562d3c5b688f5175e3b6c601864f1712193459585d315361cfc47a8baf1db623dc5a78b6d11fa33545d58edf00fa2af43dd87f50ace287c1d689fc8acf1cfc47e8cd51dbe159c461889f11ea2ebc76d88f7169e2db456a8d590b0e347c64e8a089a3f1cfc480879d11fa335447b8bab0f2a0eb471781fc9807273c5428a7b0d86300a657c3db194302443b844ab95aa288c2558a0c98072a1453d8a0b0ba6173c34a85b915c92aee2b282a31576120c8c342c58a86) (q (ReplayFast.packedGroup 6 0x2902494c74312021e743ca8c2911ee2eac33986b91ff21b0c84f88f5175e23f466a8f9b136a2b8c3798e5f1579128e7fe8013002e00546668b6b05c20ce43a18c7d11590be65168a5914322954133c2e1067231f455742238a8602447f5864100c2166c54d874311ea099c25186eb0446144c0c982f90d0a24a217cca9b177223dc5d8914511ea2b5447e8cd5140a27fc1e58a0d12ee27f489282f892532a6c5dc874311ee2ec48a289010f3a23d456a88fd19aa2eac7168929184e277451b8a231dca47fc8ce8dc9009607cc168903093bb24043ce8abb0ce6298c519899313b92aee480879d11fa335438a89b514c628cc4eeca1f233a0b4c28749b58d7223647ec873092531a7c33987150bd628dc1dc8a228e2b00ec01b8c6513151a7e5fd8a1e8bd71ae446c86950e620aa475645138026005c00a8ccd16d639d489988ac8447099c54d874311ee2eac38a81d50326088c1dc82c7858e28da251c54300c202442cd8771076e0f8c0c982a304450be67c8850e85471a1466f85168447099c3228223140242842178a0884472a6c3a188fd10e637c4480879d11ee2d3c84f82a314ce28dc1118a49233a11642da82d307590a8e54d874311ee2ec45dc8e2d12021e7484f8c2711fa21cc6f89145105e2eac16385eb233a0e0460382d306ce0bdc756825d0192390c0ab86f10fca23647e8426795361d0c47a8a2d14b229548998a02823b02442a18061023a0c347ad83d90dd61c4c3fb819302ce2df45e3837d08563d2c3ac825503da07bc69d85a709c213dc60e80ed021618f419784bb04ce120c342894508a60a8c4af89d714b62a3453f8a0f13ee1ae44e888cd0d410a8e3a188f711ea23fc5d88baf174e15bc87e89c314a2298c5028f1113d9099e32282671576191413385130e8d0476030854305f20f7408e876b01023dcc67f411d85f20f74030811d05461c4c00989dc85470be41ee82a3023910b635e86bf07390a8e03086850105047617c83dd00c2150c08e86eb0e26075600981d4848b210424a411d823a018417c83dd1b7e3aaa08ec5430b260be41ee80610cca04741d1842d048a0dec6dd853306060304197835309461cfc5468a7f0546181c35c8b54894723dc47f8bab174e475c8f180e71482285c00889e8848b05840b481d1215609141238305203602da216c3a314b6294452c8a1914aa1cfc3ca88ff03e62e9c0a0c533060603041a9801113d5047604886650a86164c17c83dd076e0184216854f0aa2020408e8929044e198c229851d0b4e05846b9837503a207c40f982450282128c5348a25141e26d44fb44a38e7e23f447a887315aa37d43ca8b06885b296c4a389bf130e29443dc8a591432295451f917114061cfc28186b9171a39e447a905b085a2b547e38f7a85f302443b887130d3e0be433e84a285f31a7c2a880910ee201844ee816705f23cf41be837905ae07b40f783a71fbe1a148af469f8aa2153c04887710e2601842a1869f1a5e18bc3fe816705f20df41bc81ed1fc11a7e04887710e26153c23d85510dd6150c03081d502ce0be42d3837d0976136c12a81ef09c2197c33282670d3e2aee5468a4b1d0629fa34fc26703261cfc289c8f711fa2e645d588cb19aa21cc6f885b91dbe1a7c5318953148a14e439685cf08b2144a34fc7c11492181c35c869e8f833b7c3e0842f165e1cb422c90a693bb1c4c3758d7d161e005c00a87f716d6352c19c88ad0d722e343398f3b084614ac68847fd802e19fc6ee46458c8a41bc5254715913a3842151ca4b085e29fa133ca5b14b21e3c46c8a5483ab1ee400b8015230a2dac74188ac80c31524048854300c2000c64f82c90a86000c38a808b011e3b5c32e86811795019e2298b2e80c3019c030854914d1019e3bd85490122099c151806703aa2a642a1871123ea01845288a2f1436298c532873f05c20ee419c88f711ea24045d58ad50f3a0c6c3fe8ed6928b0ec428a84b3189e12ba3fec3b90c0a0ce44e1894b0116023c2ef91131a821adc0b889dd189610c46148e1d22121eba133c09100ce1c4464f82670592153c33185490ff920ae5008b2f141120565168a33165e28aa3fec08f1f81019e2a480668c8b19cc83945eb95361d0c47b8bab105e0b1c63784d79402039c50442c79456039c519406785460184045809114ce28bc1638a65154a19b447e88c315c2084c26b83df0252019c50244d794ca299c55288f70c1a44dc50d42c7945e023c64f871507be0b2450d854f06720b8464787431b563e8a151c77b07b602441518f5b058e0df42a49076854715240488abb153617ac0308e7f0c8a1d0c47f88ab11ea2b5447e88c319aa23dc5d884d70546023c2cd894b1386262c5338a05143618348ea866d05b2193471687d314c6308c52085390af63a6422d82851e32393c6c347d38cda1d0c47b8bab01ce23642fd91828c8b024473f80610a9229922f5c54300c2399a255c5cf0cda183c308878101fa3194322884a85171cfc47b8b4f16da060c602828b050e312a1dac84b1d890b162e98fa480c301843bd40b38e7e23d45d78edb11ee2d3c5b68bab139e2a1453d8a0b180645fa030c06101660756045808f0e220752059c5430aca02cc16284ab0052018430b809105460ed455288f7176217ac3d687d303e6083c8ff47d381223b5c6b88771059243623d6caa511ea) (ReplayFast.packedGroup 6 0x2d3c30b8cd506ba01843ae811d0a0607dc3c980ca876b3254570821b0769032e3a188f7169e24043ce8f9b11fa335476f850316da23d45d7883f14421ff43a188f7169e24043ce8f9b0a062db447f88ab11ea2ebc03b85d3038e15b4748840501f60b540658ec6907f3e6c76f8b6d058a1ff614e86bd0f833dec4ea479396da159c2dc85128bd7227c5608ae08acf3b7c5108ae10566212c2b681a3107d144e76f8b6d058a0f04276cabd053a1af46fc429d9dbe2db4398872f09da3dea0fbc09100c2019c54d874311ee2d3c47e8cd5118623d456a8baf0166185c0848363023a140c5b689010f3a2ec437586ed0de627644e78a2105b23f1c55e8771076e07da13ccca502c22dda08ecb6d0e3645947fe80150026005c0498e7510ae00841f786ed0c1a325444f8ae11656086c28941099536150c52b8a1914062a7c3768c95113e0b647b18465196e0edc3458c23194a2ddc3ac816106f102ce2a18a9b0e8623f44618067153204242a18a9b0e8623d45d783630b36248c56a88fd1186335447b8b4f17561d4c0308091023a140c13c83b701663b7c14e8a7b143e390450483ef192a227c57083c10a272bfc64e429d95361d0c47e8cd511ee2eac35c80e70e620b4c2b38bf281670adc37680b284f31d0c480879d11ea2b5447e88c3213e4554111c74312021e7484f88f71f362eac1ae87950d8624a461480770ba645fc718411d8e3645947fe8b6b012639d416286950dda16e44da41099532295c50c8a5516061bb4080c21b2029019e111811d012204045348a8d00ce09e414e406780c229fc0338a0f20460f8428940679472150c52d864100c2024403f85eb065e0cf44fb90551afa1c4c435854f1496039c5b788b9021200fc43a8067188917ae4eb899f12be08b42f58d7d20aa48844fb45eb93ae267c4af85030e2621ac6878a4b01ce22d45a644b991fe22ac47a8baf0ba615b40cb8602853b2ac40998525053a2c3a080c101097209e61118551023a0244030854f04f243ac042879284f3150c119820903e2427413c44d7956208b40999055161d12e60808223023a024403084b9011a0a7225cc7930e2604ce1168f248203088c030809102020d0c19f84b907c204cc2898a0c8267150c09984d70a272efc58389e089af39d4504912510d61cfc8078a0089730cbc3b88713229a408c2f589e282672954501879503e604ca080c5430446047404880610b361d0c47b88fd11ea2eac66a8baf09ae144c0c983e10ee21bac3e087fd06c60404592874312021e7484f88f5175e0d8c0c988f7119612e43398b8d11b209fc585853115e2096c72a44b987c21d0c47b8bb10972408c50444b985b60e042f584b882031d0c47a8baf06c60f840c98101164b299c592902314192c964e9895b244227d42f5c22d20a904063a188f5175e0d8c3b886eb061a408c0804363807600dc2b7898a82031d0c47e8cd511ee2ec45d581011296298c502867305b638b42f5410187761d0c47a8baf11ee232c5d88b4f16da0d8c4e58a0905b60e0491091a505ee184c30a80c90f0a1e043dd87cf020200b21b1c60706c62c2a3e0ca2d127e25fc4db8a37146619cc35c86c311b21cc42988b2489af150c111811d0122190403085030e261dc41db87c10ffa135c583c54302662b6610190ea89af1d0c480879d213e140c47b8bb109ae256c4cd8a0d05b638cc6138fa92339135e3a188f7175623d426b8a631b56039c43591dc89af140c3a189010f3a23d45d788f7105e2d3c5d58b6d1db6135c435c22d20c1135e32284d7101b427c16d83811c6631bc8ce91a5160202a416986130c2a2afa3fec74311ea296452a879503e644cc5018133977e08b43d38659068e40f4099829904911f063a189010f3a427c47a8baf11ee2eac516893f12fe28bc51b8a33132a48442da8f9b1252039c2148c2900b6174c43584690ad1144e3a188f500be27845ae85128e771edc56f80fd0059088e08e8223012201847f5873b0f27004c00a8e350cfa1ff239dc29d0cfe3ccc39d8d1a853b19fc68d815d16ee445414e473b82ba2dda251cc5d06cd088e2a1811d01223fac32080610446257c4cf89d71afa296c5348a8d144a29fc51c819305c2181c35c873b0fd620a457b87dd0b6a039c4fb8a4b09460cbc86f8a0f00961a14600851689470b843f688cd101a203c5ad873b0f3a20a41dc831d157603f434e869b04b6097411083ad05f3173c2b442238a8604740488feb00c2088c17c84a303261e4c4cd89d314ce28dc5118a7d23d20ee417086730e8623dc47e88f512022eac5a78cd510e62b545d7879d0b6a0c6c7728f9b04262aec3e08a4900961a141a9900a95770b841dc8d951cbe0eb24eec6731a711e4e11180610f260cbc7d98339113a287c33986070f2a1cfc0f988f717562ffc50b830300961a14649479380c202447f584a30326088c17586410b361d0c47b88f5120220bc56a879d13ba1bac3c98a631466264c50f89530d3e2aea3c9c74311fa335447b88cb0ce61ae43ca8b8d11b23b7c38a87310a620a0416987bb0f261fcc43f81fd15e2076c35049dd8e8624043ce88f515aa23dc417806101223fac25186410b361dc41db89dd14c628cc4c98a1f12a62aee7cd82e1063a0c6c2878ecb01fa096c10a86131c960dba4eec3b70e8623dc5d581930ce6039c38a89290546))) (q (ReplayFast.packedGroup 6 0x150c52b8a852372031418782f882d30e8c8088b7d02c205a4433876f03de0a4413b430f8cf22a640d28a4685f31d0c47b8b4f0b7223f466a8b99132e273c4ab829d0d7a3dec39a82238bf6103a0d2c68b107d03163a189010f3a23d45d783d90ba6071c2b680ed034643ac196840106fe35aa059c0670a8602cc014806101220564062832f21be283c1d18ad906050316048806100ce02cc2a1802902b2140c5348a87144a2a344eb899f12be03143eb8821108e224445f88dd058a069450783a3061e0e8c3768c950e02356444f8223091605c405282e52156426c6dd91ae834b2a34543854314b60b14048806102b2140c4eb899f12be0b640d2888d103a38b41118665153220fc1db8fe3184e086c72142238dda04243808ead157a1cbc35e8ae2834b0b142818091034a199454c883f076e3f8c10d8e4305aa0e441ff41a58b720b6416286ed0a26088a062c5030a8600a45438a6917562d3c0d28a0f07460be444a88991126230c3ef879d114e0314187ca99041e14cc18180c106a600444fb40c586ba150c52d899f12be1d4c06287010ba6071c1e185b90f250be650783a30a862a1c16280c51532083c299830301820d4c4fb80b701ee00445be856f0faa0edc32191d0818b1bb42a18a5b13ae267c4af80c5104a335446181090e02390a103c20f06a60c0a062ca0f06ba150c52d89d7133e257c3a980c514fe081c1db85b90dda088c17285eb118e23043ce88df1251088e376909b0636227c10d8e431182237c084420796fa05845bb8838818b0e8c376860d13ae267c4af86b90c4e07cc181835313ee16e40e780c511be0a720d2ca8705b23b620acc71b22ca35f208ec5b902b23f3a059c0670166299c51191e9150a1d0c47a8baf023a050623282f8823b150c52c874311ea2b5447e88c3150a19b40a08d59113e047410d83c108d9047647a8baf058a23f466a88f7150a274c4cd895b157a1eec3c08587023a06b20a0c54314b21d0c47a8baf058a23dc542866d13a6266c4ad80910dd61be455e87bb0f8e05043b883b70446192c323856f062e21420a0c74311fa335416c8ecb023b12ac2ab40b380ce150c048859b0166048c08e8a2f1436299417083391bb5047608e81410cda255c4cb8a351442457417083391d961d0c309861511ee23d4480850f105e2b543ce807704b63c4c7cd836f01fa378c0ab41418e7e1c5447b88fd11ea2eac5a788cb11862ebc5b681410dda183444f8b2b034a285442882e905ce1e1443e820d1842096c3d641a58e7e23f466a86ed1dbe183447a8baf11862cac44f8ae111ee2d3c5b6821b15fe212c2b641418e7e23dc5a78b6d12021e7447a8baf11fa33544178715139e28d4510850f22ba0b8419c82c500f61bcc16983191f36203489787350bfe361c5058207148d04764a389bf130e295c5168a19153e1bb4655807b0b9e0c3a059c0670a86018404880b31296270c4c58a511436475453283390cda2a9447b88fd11fe2eac66a88c3174e32545708213043604240a08503023a28141d181a5041e14cc18180c106a627b40e7892e834b19b464a8a63214e1ae43ca80e70852444423388550fe904768ea8a650cda150c5288aa511fa335408483391316270c4a580610b361f4c721811d14c5050638d9165203904762a18a51154a24043ce88ff115623d456a88fd19aa0ce44c589c31296064c1e18c1f203a0cd416880f3034a27b42bd8a410d16457c10290ea82130b5435f87308167019c05983a302122a643368aa114421d0c10788ff0a660c0c5d380c106a600444f941098166019c084871507462a842a189230e8e23dc47e88c311ea2ebc47f8ba7028224043ce8cd5169e0bac1ae87530eba0474376860d16563b7c1da85671f3613b403b87bf085a0a72276c74711ee2d3c480879d1f3623f466a8edf11fe22ac4258793038e13b23c9ce91080a0b54718411d87462a842a189230e8e23dc47e88f5175e23fc5d3814112021e7466a8b4f05d60d743a980610122273c510811d058a140c3c987d11f3624a614e86bd0d7e0e747bd83fe8fa30e8c1db851316fa05c40b4820f21551e4e3a388f5175e0b144e78ad50a86248c1d182eb01221bac3798abd0f761f1c59c8771076e088c10f820f05c60c0c57a835313e5088e3a388f712021e747cd88f5175e0b1456a88fd19aa0c6c19082e50b0e03dc069800f0b6a3de481b8f7b0bf61cda0a0c3a31432083c0a041098166019c38a854305d6105485983a30212140c1118339153a227483f8a1e84471cfc47b8b4f16da23d45d788fd118633545d590b305d6088c3768ae1076a227450f8c4921061cc483182d518c10ed63768edf0769088e39f88f7169e2db42cd83a30ea629ec3ca822303e60edc2998b7d030e05a485541098e7e23dc5a78b6d11ea2ebc47e88c319aa166c859875300c2024438d811d22ca1bb464a8ae116563ff45b58edf1d8a0ce46ac821b044639cc065c7f11a3d02ce0338a9b01221d0c47e88c311ea2b540598109175e0d8c47b8b4f16da24043ce8cd51762018406586650cda2a8c51082c505b204742818793107e0edc61387d1139e390a41fc7710a4209e613c85a68f27140c4e780910dd61bcc3b887bb076e2ce47f1821f03ef075c7f4411d8e36459404940cb80ce2a6c048874311fa230c47a8ad5016604245d7836311ee) (q (ReplayFast.packedGroup 6 0x69619c874311ea2b540d282e11a4a084c7e08662834b0ce43a188f515aa3f0449c82131fc60c844ff80f702d300344f385510dfe1d6c8d88308825302440058ca100c2039c1f190dd0976064c2a783b70a86251c4df8987145a286419c82e102d2048c2408a57153e1d1c47b88f515aa349418e821b043203f411a848b0b9e32ac57f86470f86108c8e6812882d71b4c8f7862f186505a62a18a19145a0b8419c874311ea2b540b3cd2504263f14331416186721cfc47a8baf028223dc5a78b6d15aa23fc0ac8dc91956086c32585a30ad105661dc83c1157a1eec42984ac826b2d3c5b689cf146a28848ae8a7b06722d3c7cd882f0b6a2aec09a860908521f0c4ea845f1ef504d6170831d01fa1e2406587e702ae1922094ca55128a109451f411d9ffa33343dc8013002a024c421803310ae0ce4554866d11ee23d44808b4f15aa2ebc3ce8141058a32ac2da8aba81cf002c03080e719ea3612073c77b0016018404880e7061a0f647cb8d990fee13440b385a681cf024400580e70ed60dca073c0910016039c3b88d131d0d039e0489165001601840738a990e7e23d43b8811d0caa024468980611a423ff430288e705b239d4671875a823b459407389850125039e846870907ba020410090ea81971ebc60287850e7603f478940c582ae0db2059c0d915cd019e1f0906b00261392005c77b00ce018404885430166002c0148f5b02b21484062866504f22a62062c00b0a8601840598067005202447ad920307b205a450781590a3614843758a5b14d22a1c2cd80c502d6169c0b08b7711e21d6c211862f1e9618e422181eb14960cb422e853901da340a062c3d9150e2a3453489d712be426453f881b09061ae416990830e621f6c40c88df1e2223044fb8ae1069a084c60e400b81660c34033854300c202442cd80c50246032c5288a6723aa29945178aa5025219b447b88fd11ea28145d588cb11862b840738503034a299c306898b1296298c85384290015039e38d908b2039032e2a1806701660314065830d0122018409180e70a0608bc08e8a37026a069405985430122019c18680c50246032c03080e70a0608bc08e8a37026a2a9447e88c310e619b438a808d216629f42a88f1d0b6a292416783b705f2193c109828b065e3e54187c04b20150a2e55288fd118619b444f88f7169e16d44e98b6d12021e7466a8f9b0f82088e47b8b4f0b6a2db447a8baf17562e642e98d5d097215b4145822301f6418c56f42f993a62a9428186f902760cbc09c8f94859f1dc46058866826b274c55288f7169e2db4480879d0cda1c54506833f0702179c2dc8e330b6a17f47bf411d8b360c342818aa511ee2d3c5b688fd1186232c5d588f50cda1c5404881230c1a1bb464a8ae1113e114c109800b240204741068543146648442a8877f11b207cc211852b0cb21e9c5ae84af075604d4074411d8b360c34281866d0e2a2a9447a88f711962d3c5b6860d0dda23f44618ae1113e002c08e89fe8017002c473411d8a062a9447e88c30cda2b8410986ed19aa3b7c47b8b4f16da24043ce8715067e04a42dc811d076e1ff447a8baf0ba615b407680f506520d344f3411d82522a9447e88c30cda2b8410986ed11ee2d3c5b688f5175e140c2cd82cf065a03b408e42cf8ba62f72117c54300ce02cc06280cb0122048c33682cf05d610540d2c20f041a3cfa005c2e905ce1e0400587fb10fe308412d821c81cf1c6c3b883e121ae41ac66680131a96010c45683ef0252228473a84fb09ca0d242cb40cb8122048c0308a350196039c33c8a99148e0694505820d841e368432c41a5932e150c52b89cf12ae48844f9834d0273012c40890ea81cf140c2a18a57150a28d44cb89cf12ae048c2cd873f11ee23f447a8901169e33545d7879d0272282c07385b5034a083408490930ee20edc7cd8ae30f2221943e5822f053a3dec74a422f8e7e23d45d785d3097215b42b4853901f603d423480d30816003a106c6eb0de61dc41db813a834b0cbc8c6413b92021e7447b8b4f075a24043ce81c719ee12e2073c8cb17562a144cb89cf12ae29ec897877f01ce0ba417384290f02002c3c2886510fe11a410685690de6174c3dd4139905e2ec4542899712ae0bac19f82db101a44bc1dd822e81971c6c8458092818b02cc03380610122150c7ad83d90dd6480c0b480c5140a29445338a651c5619b447e88ff11862e9c8688213183a0cb407687e9069a27b2062c54300ce02cc03083d901223d6c901816905f21bac3368aa511fa230c44f8cd51dbe23dc5a7871b0a06146c29080cb14b2256c4cd8a0d067e16e4062829d0d6e04e43ad88f11e961384221872d149104e655288f70b72266c4ad88fd11862eac33690b314fa0bc42da90e51f11032e2a18067016601841ec80911eb6480c0b482f90dd619b455288fd1186335476f88f5175e1c6c281851b0a4a0d742cd8ae104263074196832f01da248c09c80c50ada047485181a50cda2a9447e88c30c1a46245708cd51dbe23dc5d583cb1412420c83180cb157904763368aa511fa230c306918919aa042444f8edf11ee2d3c48085b9053a1af47c48c05172e047209cc543154a23d456a88fd118619b47b18a030276154409c81168277230c66a916b14aa1ae48414139827204ec25b862f09610be603080911eb61c6c28186eb07b2) (ReplayFast.packedGroup 6 0x9541db8a390a86296c09c8141165e283c861886f05b60e040a491188253002c07380910a86007c01480610ef60474512908d1afa06d40d7854f076e1c2451c8a690a86296c86e84bb09a204e409a8129141d04d600689bd1592064406080df221504a651282e114d2437c1c085b902521b1409a413982d629fa09ac38117620bd417b89d7133e257c2da81fb03f218c46028b0515be3dd41138b610f8504a6170882102cd048e76785be82031be4080401f8ef6002c00f81230da636c2091c09100c2002c073801f02821c3c3b890f30a8604a40918a99026a04e45178a63140a29943028e1c82731c5403081410a06057404880610a061c3c3b883b702821cfc47b8b4f12021e740ac8b6d11fa21cc5d8812321e605844d78a09242a3c74500813b065e0d0c09c89e282771c3c3b883b70a0604ec35b8db0827723dc5a785b512021e7447e88c31756420c737813b075a10a4111901482c30cfc16d8e33233a309c84f8fa882b32db44e791b9141616d47cd8e3302b1057639f88f7169e2db447a8baf11fa230c5d58715136e28d451989ff0b6a0cfc17885b9180a483478b82df1d8e2b7c37c889e82530244030800b01ce007c0a0870f09aa1dc41db81290d6a28bc5318a0504aa430c339833f05b61d141c081492235050626a870f011a1ad42a8809d18aa430a09aca2d15321cfc480879d11ee2ec41db8a03028201ec19f82db070246740f9834d05ee1004168824b04a603040e083230096164c81341298a86002c00f870f0122039c26a877121e60edc04680611b5a47ec35a8ac904aa32a404e809f0aa2430c6228c550cba0524864818508a611c433285930e7e23dc47e88f5120220bc4398baf0f3a15bc0769027102a01ec3ba882a80f7280c74f89ea803f002c04880e700c201ec517801f023a048c5328aa511ee2ec409482651902385c50241298a8601ec528800b0122018400f811d14ca2a9447f8ba711fa230c336901d07c21dc43758a63202a084c196832501da042c4f687e9068e281200fc07b01ce28bc005809114360b8400f83390e8623dc47a8bb115aa34941098129024609946408a0503e6318a094c7090a9e323a00fc0e700f628bc50d82e100c240740c9854314a2002c048898b1386252c53186730e7e23f447a8cd510e6230c56a81290246299400f854f09020ce469281351482251486e401f80f6298c048800b01ce018480e8a1b0a8619cc39f88fd19aa23d456a812914ca181409188c310e623dc4178a2f05c2064c528898b1386252c19c83b91a4a084c2a78481026a290470e8945140a1dc42a8801f040607c42d382550d5205246268364826b19cc597842f0c9644e48834129945e0b84384854f0672059a03dc00b0122039c030807b023a048c0948265190207cc0ae866d0a8604741328123190207cc369879f0c6e10ec39f88f7176204d41b5415d946a46e45058f9d0e8505065168a572302280a094c00b01ce01ec094876b028105667bd919c8283002c048806100f6047454c873f11ee2d3c0ac8b6d0e2a23fc5d388fd11862ec40738129024605842a7848102ca05a451989cb03261cfc47a8baf028223f446186eb113e23dc5a78b6d12021e7466a8bb1061a057426886a718e2075c8c8875b14120dfc19f82db0b72301c2f3829d1c5e13cc85241698dd6150c6d39015042641641968325010a03b4085859702d242ec28a84d10d5a1a9c1d881f1095e07cc6039191140105a61a391ca82cb01844f08bac82c30244030811d0126153c0ae84d10d4e31c48c88a35139e282c2bc9221069a27ca0aec5a702ba059456486b282b3150c005809100c201ec08e8a990e7e23fc5d388fd1186039c09486eb02461ee452b8a5507c240546f491d904261934229854f065a0c94076810b065e165c4f58e65133904a60488061023a048c2a187710a9e435c1f0848101262a9447e8873025230cc00987b91a9622042598f1d230904a635a88fb19510476846870907c2020203dc00b0122039c2a1806102521c24091807b0da632043cf86370876047409ac551040a021203dc00b012204a43848a9900c2039c0b487150e7e23d45d788fd1186048c37586910b3601ec5108a151ffa287c0a08da7202a285c109813507760a9c0ac832f061e3eca0acc9010f3a23f466a89d4826b064c4d987150f762ce410e81d7200101ee39f88f7169e2db40ac82e111ea2ebc16289010f3a2b5447e8cd517620ce41dc8d25213e3e6c0b08a7b0b6a080403d821503ee04d2100c435073d07de5b6829d098e1b3470741598e7e23d45d782c515aa23f446188ff11ee26dc51a8a330282227c80a815915820b9465d41698a861cfc47e88c30e121bac4a389bf130e28b450c8a5714aa37a43268465195504a6073800b00c20244650854f025205a409184811866039c048812300c20f8c86e854315321cfc47e887303ee288450f8f1d128a285a0fbc59b0a86039c0058091153201841f1873f11ee24043ce88f5175e2b5447e887319aa1c5409190dd0976064c1db86910672427c100816100c20f8c0c9859b03ee04d2100ca3514663c744a28a2a82d3002c650806101ce0f8c86e84d10a9e0edc0b482010cba089c80042019942153c7e0800b00c2039c1f1854f127206961138c7082d30ce43a188f515aa069432e833b04263f8c6e4816913fd)))) (q (q (ReplayFast.packedGroup 6 0x4ec6be80150026005c0d4873f12021e7411b88ed007a278473a806106fe0e147f2835301c6062c09e4385827635f4034903a80c339d41d482d7027635f400a8013002e072c81c81a90e7e24043ce88f515aa23dc5d5823711da185c034800b10ae00f4421805f0eb61adc67180611b2e0f9c37287951e3e13840f9887b0aba092432c8fe5065e3ff40e78c291b921004831838522790ea609d8d7d002a004c00b81cb207206a439f88f5175e08dc476800b1392082c1d4855d0cb23f947fe8fbb016901a603483a1827635f400a8017002608dc05a88ec846f072c81c800b18d107265bb86df0da60e9c6b44069876e072c81c800b002e0054009823711d20e84034813912d901a673a8017002a004c03481c910710e860e59039002a005c00983a110f61fdc1e083c3039640e400b80150026008409d8d7d067e12cc04984e51d9512ce0e590390fee005c00a8013004204ec6be833f0016272442b884300661d0c47b88f510a22b545d7860f0c222c9c55e878101fa42da1d0c3b713c2017c196920e846f072c11b903880d300540098e75085605b403483a11ad1072e09d8d7d098e23d45a284b3002e005400989e100be2f7c3b181cb11d512ce00b8015002617442e584b289cb005400b80130086017c49c865f00c219fc3038880835304ec6be8015002e004c021805f0cca19b432f8092826b05440e183bd0bba03d409a81a889b700bc2ed8e0a89ab176c661413b89ca04ea11bc00b002e005400989508277136c8c280150026005c81c813b01261bd40098015002e136c8c2813b012608dc33384ed16d508de26a901d207217443af891b1182135480e889f0ba2136c00a8013002e215c42189e100be1d7c72e891b110e224c2b682370c9e2bfc45988ea89db005400b8013008600f434384fb0b1623b40018c68846f461426a901d002a005c0098043007a210c01989e100be18143088b6b0d0e13ec2c8858b1fca23b462f823711d62c8c73a44db89aa407426d809309ca134c81c44e5802a004c00b800b12a23d7a26dc013002e120c67484d5802a005c0098549139215042d488ec898f005c00a80130e862aa425cc33f027223aa25bc5db0dea234a259cfb1203912c660f83191106101a1f8ce69078a10042028283063214e41f886028297293c2aa814b037a16a452144af86ae325c70a81af031512b61aa8c7a895728a453689fb1a8628f2243c9c70016277a23ec5d10b8e28a40058a1c88db3eec4f84467870a17a221ac14d0d5d10b60768bbe8083153c2a88041044e2502212ca2f082b17444ba440f943227ac52f8a2d19f2294a1f7c37b06ee06d47e643b59c8e3e9c88b43219b92132419043b192ca29821d6c3c514390eae7d38dc8873f2f7c1e2897d12350dce2e58a1c86cb3d2c1bc433b946623bc51a432b93fa27947508a148647382474f430f8d9641c2185c00302d10be64498cb4859f0e4419e8c0d05fa033c52f8fd317fa28a2153c45708b62afa151cb190e62418c140913c848f091c52a428b92d629dc2d48a5c848f16a4537423b8c2a21420bec39502f9051e1a880e30b1e15743a8823b048e0c941458146853f1a0c71c429d81da2dba145d1f3031509e6495855884cb362426d4235837608ba118c06f16ee351a02bc66917822d0c02b422f8be6002c2fc4223950e2b8454642158f3629b2100c203044a093a0fbc5450a8e235a0eac0e506ae163c7268146834b0d3c0bf835506b206f45bd41859fa6000c0bfca5f02d316a453c416782ce03b45098a3d07020b6c4fd800314be2dec71b83b7045a0caa0b3ca13147a0e0416d81670a86297a0b3c9fb0b8625e2024ca2913f60cdc0e780f713be269c4b3816902ce28f43ee82751a86208441388230182173c2e98bab174e203c424812f0ade0c6420087bb157a0dfc0bf87a506aa18fc024830b09e6122424381f3041e18b4541416b860a3c1c072829f00dd05a672381678a8606f20b2c21f0ff620043c0807d0b9e117c2b441618332065c18e415d80161de20acc33713ed04e64f0805f0b49047638891f4823342341ef811c812319fc799408188fa07fa030c01700260054456400b8a860244030800b0006020438481191bf6056408e813882b3150c001847102b104e62a1800b00060204384811908a20244846854f00c20f8c33d8160823315242a1800b08a20184048800301024234384813902ba0f8c2a781190d0205860d2865c82bb423408e83e109aa47c449241198a86002c048800301021c2422890168103152408c85430016000c040867b0272145c11382051bae18e40f884ff052a1b9a08cc081001604640acc543000619ec6da8d511622154437f41198a86002c0018cf1010315240058543000605643408e390aa205743b581590272002c040854308a2000c04881191a16449c11885b71d7d0466786811906aa24f208cc08d023201ac68e415d8016150c00182a302b3002c040808d0a8637aa0a0c41d08f502062a1800b08a201840a083e30ed6000c2a7855101020224119883c8283002c2a1800300c202443b886eb0e2607540098017002a04ee340804082731dcc0054135905e31ba094cb531431039e89d807a80534574867401f861a2162005c54900c202442a1800b01ce007c014908d0e1204a426a91fb0d6a027c331845308e2292c3bd84d50d6a) (q (ReplayFast.packedGroup 6 0x7c41b88c810c762c4431c8255051e09b463d85850462110c35b8759049a1dcc0d284dd093612943108e3b0d56004c29485c51dce246446586ad0d8a333c36fc5a914e51b162d48a708d5b295c6678a588d57056c6828379037215fa353d0470cc3089c5c346558caa2c240b340e7940628b41c080e7176a343232ac4730a82411c0b346498b5228b225fc4bf1b71019e86b80668c7f172c5294323876a28bc4f68a0514360c8c5ef440f945a0e042074631877e28c2195c32b1451044672d8a08807f044401f462f94ca176c5384485945a294450c90cd090918b61dd83bd070640622ffca051baa17440058a128bf3249c61a45f5809a0a6e1aa820f0122094c14d820f1edd17ce107809116ee1d648ba45eb81be0d2418245e988a6410a2f3c7730515170e2298ab08b7f073c2ce86028b47295c4f5800314a61e3c0e785a30b9617d22d2c6831ecd168e3b98a5e8a47148c0dd80128b3300744a041f7947a15040fb8a6d107608144fd8c810c7218ec54b86b70ab60e2c2cc8f5d121a28a441187dc8b331d5c54b459784e618dc2bd84192019164e1978a8310760d3c4fd8a290a8207dc5368273040a03dc640863903e22a5c35b8213072a242428340d7825e04c405380d68a0b199c37b85050e5d024e046809286b725941ad8a1c884f1e042138ae28b0f0b847a38dc88af71ac429086b28a371c2c6d944ab8a961524185c6b10d6a13e426c42cf99662f7a0b3c54d0a350126346816714be162c3a880491426059c52f8fd3145215041ac89fb0a86073c53680f706620b644d3896714f2372c7dd88911132224c2d78bb110521e744538f131f8e0b3c87441678aaa06942aa80490616000c0de890b02cd0c2e63d8dcb0af501260248f4d14bd01261aa8c7b14da00f42aa830b1b96000c485856700910c2e1aa855509560c2a2bdc5550af60c2a2c1c59100961a348698d6300361f34046848109f515ee2aa890b095616a453c81bd02cd12ae4858c7b007a12ac2b3cf0d0d1a2efc811822d207a06e410583e91dba0b3477b86608547199c17886cd054514fe1db8e2287d731ec026437b86f60ddc0da83ea8a771bd46bd452b87ba0f6c009452594022fd4502451b8a960212289c27306f5143e38283cd0ec113fe307885089db480451c44e58a8e151404284c7888a375a25cc9fb0dde27d2259c67f1ad912be3398a6e87533fe44a943a18aa2153c042408794de1e545394085810a021a044c6450e7d021e044808700250e162b185410b310dae52d85b114e90d1651a8a210fba27ca148c67314a909de51782e1143509261a48e14846f1bac6d742119f7e2ca401741d38bb62f647df41cb87be0f84761801283531a2c858418b8bde17b40094185943e199c510413987c2004a06cc16f03a60642049c08f07d500f601e80b907460d12030cb7f1145010e20a8a1c807b1dcc02183a310721adc01e845100c20d54181830501d202dc03583e706f60de435482730d560edc04980d907ae30242a5841f1e5217c42948213045a14fc09c816b94e216a452b41399b96061467e824681b30edc0f9845102721d242a5841f0cb6036209cc1f319ca152c06cc0d90272298450d8a6d14c6199c57d9064827303646e5817f0272294c50c8d610dea136a09cc139027f16a450e4139882a27c44f78cfd0c0a336c37a831709b503664f98a8b14ca1054510403d9072150c01e406993e63104523404387460d5c18280df1ea2114406c8043060607b4148877300d204e40458277159220e209cc16d0a760fac1bc40938112021c042813a80870e8c021406987460d5c18280df06063d4422880d900d20a440f689b9236609da034c3a320220dec1eb816c80c30e8c91f405f9a1628fa021cf83202100f61d183551ba2447c182816b01ba039436c8f3502da022c0da8277202100ce4a0841f0cbd008662384af048226c200bca450d72292200acd7514a9004e00a80170026010c02f806116d6410c049803d00d204fc0e59039002e00540098021027635f43a189010f3a23dc5d88c27105e0bac01983a102721fdc43d836b070231bc42882f701521df209cc8f515aa00f409d8d7d00d23f8c10c821b066a2ebc0e59039002e0054009800b1392215c4218fc701fa122c018403d80be005400b8013008601845b59043012604e47fe8e75041e08dc476813b1afa131c47a8baf007a1a2c8c2855d1fca32d405a403d92021e740308b6b1cea083c09f8015002e004c034803d00be093c126835305a23b247f2413f827635f400b801500260ce425c4061839640e400589c900c216b44d64061827635f430b8015002e004c03481cb2072002c4e48857007a210c019805f03521cfc47b88fd11ea24045d58cd515aa2ebc3ce806105d60cfc010813f0eb61adc108818b04920e842e38f6b00620e147f2834d1ffa3f8c7c88fc701fa418c7628164870b01a40e590390016272400b801500263a7c7dd87f710f5062e14d82d6827f072c81c8017002a004c0308021027635f419f82eb03521cfc480879d11ea2ebc56a88f71762185c034803d00be0dfc6e2829905ee0ffc20082f5049a092406082d303f204fc6db8fe4827f07040e59039002e00540098021027635f419f823711da01a442b803d108600cc4f0834d16ce04fc7fe868f0b063f8c19a81610c82407407e816480c3) (ReplayFast.packedGroup 6 0x3ae89480ea8a6b163c3a844cd8b5a28ea25aca2b1ade28ba19dca35147a144451884cd1236230437a8a3306761e2c2298213096a150432444b586b228d4886804b0b221a3425a8f43011e402a288c543000513362e5871c88d71504517444d845a0cb2163c51105561eda044ca3101121eb451c40899456022447e8873058e27fc5198675085e24fc4bf9139001e1b04064844d0c4a38f47ba81fb0f4211ac02385350929113651986cb0d9a11aa163ca31058e28ec2aa87b90d6e153c22684cc8f730b1c51d8a31145628cc33a8e3d03e6153c2aa844d145628cc21784cd0eb20c24060800f217e28e23d6c55509a3000c341804088d728ac4db893f0a7228c40058a3d15c61e8c1638a3b146619d4217855512fe1cfc47e88f5001e21cc5a28baf08d6125431286b70a9e1134266919f13fd13368c88f2d00d61344266446b8c0a182460288631eea2cbc7c980a71ca211aa3d3cf8704121ab23cdc6cd072207ec7958ad28f2f200410f47939ca6189c31281f9084d1e2635086a30de61bc48b147758442185434e42a3a3123e2202cc05905450c8e3ae83228acf3f4c2b34029805228d23b7c2d917391b9e2b286e68a0b1814282473b8cde2b2a044c73d01110fde30283f687570c341d5470f836e3fc2380c67311b117be28b815c8083152402042f18cce0bc2080c667020105b638486ae81bb002c6f3408581ba02120afc15f0109058e0b18084817302e404240bd817a0212052c0a50109006e00d816c803300640b6416f803205ba08bc019022d02ce05980848a9b059c2a688848aef18bc2bd454d82ce153400581150aee0f6460e81ef1b8235aa2bbc57702ce15040878c8d0c2e17bc2a08a2d00161b5e2d48a308bdf045408781670af2059c0eb8541076e0f7c80f85ef001627bc2d489ea8bdf002c2f78e810b52281a2f7ca0307020b6c19f8987128e295c54f8ab31c3a2c0447b89010c1e030c5d8879d15be34346138bd68aef15dc0b38541021e32342f78a5b001616a453a45ef92060fc2164c57f0bde17b41644655922a30aa317c4d30da61dea08ec08f011608bc08e45938b8e27ba2a3ca770b8e29aa269c6d30c42036414544c98b8e1b9c44988a7075e1bfc52643af8b8e14e430185ad0e1907de53c8a711486134c53040d989ca1a240cd86210dae1b5436986b70a82151c2a2883b010a081431d84230ab6157c7ae888f065e07dc06c8a89144e29344fc8a6b0a72117433780f71a05036606c82d78b5a281a06cc04d0b260ebc8a980d90eae022c486891305ae208c449879d049a084c317850709920c845a391c28c5f288450b8a1b08fa2fd22c9c70104e61c3c6a281f1076e084c561890d10463f8c1adc5ad143907de34485470a8a0214102863b0ab6223c7ae883b0a8213940cd86210da61adc30b865506b6284c2c981f686b70d6c5028a1b078a18ba1adc73b0bb60d6c503473b9136246c44986e68e3b1d7c4d291028c5f2b0c1ca890704c62d143b085410c5d1c6e0d781908e03006400e90250276436c380470d839e27e2382cbf514851c060ad911c8dff16b452146e7a48e450c2b68bf501ee27a236fcd8b14b91ab62a3854501091aae2ed88048cab2a5c5358a8914ee1354526462f8dea18ba041c70d0105188636984f88b4f28f451584d3145d07de0fb8a128107004c38580828897038c22541d19d5e246a0a2c327028a050c8f980e103a108de3408473046e2f0a2d1c10f16d2059a2a8c8610b5e016a2a5c9e3082a281223ec47d143514f62c7835919c9145e07484f980161dda24dc5a5000503a607485430006169407485430006342c3418040884b279c132c425142906f61a78ce481d315440748543000619ec00585170cf6007484082051cfa089c5848dd7107a126c38e8d4f049903a62a1800301d2002c0de83e70eb606242d385490a9e26040428cd919c106f6074854300061a0c00581bd0a92099428b8e7d044e1c7441e44cd8a7a2bb40468c5284cb002c045898118a503a62a18003001606f427c875b0a96099403584cd1a6203a4042857586aa2aaa2a5c543197913e62a18003001613e434182658a963fbc132454b8a421c7487a808b15e514a67748ef489bb180c6538c5e87e304140b3835109f90dce0b38b090aea3392082c5410a92041450382478b52280a082c14b0a8215240b3810502fe1294123837313d61e3c529863f039e180c4518b4520ca28641a78c510af10dce2d4842f129e263c4e389ef0a720cf40e780cf0ab222345a787df0f3a22943f483f10c0603b41b98225116512962a48541081f039c14543eb9e2a33744fe437b93f2289c5088a5d106628ea164c1670bbe12aa0d2c70f0e22004a0a5c5410a92179a089d0d708f23112082c14b147d039e2a581a50226195434483eb0eba103c63d823901ce0f941648f6903de04141bd40e7822631ec11c81a50d12059c0f780e70f2e18e2207c6890a8242040b343eb8caa1504001877302fd0696089822502cd044e34481a51ece0d3c63d804d04a2402c15f8e8d022602120d2c1a502ce039e32a83eb01ce2ee42a080030d1208146408b110dbe09b471d83f312361fb430686c487d71a247b3830106aa0faa073c6891ece15045db86550006280c073840f03e61d74640826d0b462962136c773009106962a0865500061a242a68085040a))) (q (q (ReplayFast.packedGroup 6 0x3244288157033e2032062cb7507161d8421c84f3073636343fb882f17620b6c1758d0d05f60cbc1a0802503021e443d987af0fce1f2c40585dd0192214440683b70142269c8778d3f1f6a2a2a050c3cd079e0284062480da2da2f5440680a086d72dd41c5855b087213cc1cd8d8d0fee20bc5d882db0b3616c42d9836b128e1e443d987cb1016209c68682fb06821772413cb750b66206e21c84f30fee0b6c40d482587160b6c1b48fdb055e3c0240dc81110a120563028a628ec316b4005855b1b8e0cfc005854f16ea16f44a7838b087213cc3fb8bb1163e0a246028b970f661fd4417808084bb0974351455b8ec2156c5ba84390d9225ba408c289205a1f4a3b0c00b0ab61d845418b752245156e3e0881116ea1d4c21c86b70516156c577481197622dd43448751065e10e458f86b703e618e2406c07702ad1d865ba882f077e2f540bb8ac309e645b416d8e7b0fee2ec41c58761004a02a43d987af180a1fd440587c9172e2b144068d0d067a03542d8815700ee0284428480d83b607fa3b0c2fb004e076c3d98ac50ec11fde41b87dd8b5a121a3e9c61d1df91ee6005898e80c70d3403147b58e7e2d0439b446988d2384c21947898c160b9c47347018a621bc438047618fea07fa370c9010f3a2e641698b2d07761bcc12d87b48daf007424446ab8ebe1d8435583ac8887320436991290c6e1064221843b011e0274244446b88a2000c23580e8886b15143568273091215ec21a44b9836a0062244c6b10d66148426c44358dc20f521ebc6eb097210d432d43d586ee0f5c1ea801282d3145c7698a9702d22a442448a8b0c1a03a452f82d7009215045278a6d1b964082244c48914bd185607a80f1157d122634180e90092150429e8a4f009a29b46e589fb0a72073c26e8a29069e0b0636b8bf105823e8216bc7dd09720b5c53691d30fba0b5c25c8a6d06af002c7a242d78c2a1d4c3bb861505ae1f4c1ab800b0d320d6c1ab87d30c2a1e241aa84b9001626a42d68487129e263c2448a068f131f4c16b800b0c2a245c4b546998396388a34bc08f011608bc73f461585ae12e434b86150d321dcc7e9828a8dff072c811469989720b5c0248a968d2f002c0748a968c2b185416b84b904d9185637583570fa60b5c30a8c990516111435681eb0c7518563ee854705ae44b41458a270c2a0b644288d0b1122271230acf4d142114d668589f885af1f743fb877300160b5c5d144898d761bac31982d9121a243c3f688231126233c30a86970d323f1c32d878908a6222a16bc7d30fee002c3b982d70a7a0a2a16bc7f7001614d43ee877309120b5c1454489949a289c2a389f90e1a1ee216bc04d06ae1f4c3ee87f70a6a1dcc00584b90dfe122431982d706aa201660086ac8913002c48888ab075e243444987d916ea121c4a7898f14e628744f783b10d76303c19b81cf025e122458e45358fa61bac36b435186a214d23fbc7f70972293c3ee85390fa61bac29e89fb039e1b5c5148517100329b46e584dc8fef12e43bb80e902fd1f763e983570dd6337c0b347d389721f743fb87730fa51fde25c87dd001626a42d686ed14e118ce31989a88ddf3a8c61e45e5a0fa2ca42f244b990121bbc71d875d0dd6200440284b90dae288c20a87f6900b38ec29e880181d220042d4892c86af0d5c3418e3a90031bbc539427997562d3c13c86288bdf281c4f189fd1f7631b457a43578bde1dcc1ab47fd94f61bb453e45ef8d061f721abc6830bdd02ee1ab80ba8fbb38a454545ef8bde1f4c3ee86ed13511fde2a08a668fbb1f4c3edc5ad14e11f5e52386ed14911f4e54486ed151d1f4633d86368f9b1bbc13f47c78cda2b445fa47c38d0a2fc23e0c00b1da5177606a800510ed17662ec85dd0f751ef6331832d0e2604e23dcc53909b91eb637c87bc859b0b3444b470393de033c52946d78d062f2215ac651056a1932360c3491ea1192681488f48bc331cc59a423b85c608ea2d1c34d0b45075655a81668177038c2c781d51ec1006e00d81b30031006e05d81b30035169e3818b3e8a9f2dd456244cd8bc241e2212c61f1f010cee1a8890a84cb1ab41a58233064a2c8c0dcc1b9022d02262668a3d011228b419d8a2b084a279c7e9854104c90cee0448a2d067614f40448a2d0a72120c19d89e7009a073c3418541145e174420a8603142a228c1a78b451f4230d42d08a36884b0224516853d0675022619d893f136e25fc2aa85a90b6a16e42db91271462002c0748a3d084a28ac29c846b1466022445888b9175622d445588dd0a9e28bc2c884c91cd2073c24d89e68b23175c75c44c98cea14e47bd872d0e6e1bf4264454f8cea2ebc29c85d1170215a477a860321821bf40e384c98f6e0c3a235c67b0f3d1096685800b147a0cec2a4829f08490cee19d854e80ab1a1c02a433b88d6164419d835913ce285420a84cd14790cee19d868916e628bc19d89050b2215942d3800b0ee628c441d84c88b4f15942d38a348b230cec3448f5d069e3f4c41d8581145628bc2c88581145e28f42e88a351456117419d8065146e03642ad863680cb355448d8893118215c40328b9e8b2328d4005877314620ebc6538d6e86770cec266c00b14621dcc266433b86761444518433b947a172c51a86f50ebe246c46088930a9e0cec4f38541145e443462f8fd31429153e51680030dad) (ReplayFast.packedGroup 6 0x269c6e581d10a75057600589a70ba205740b1c893123632220aec00b134e174401b803b0ae1048e5688eda813716a4528409987ba0de40ad91ba80df09cc135816302b6133c03740978d5611441f940958ee601d6005828a80e71a0c38487730cba089c00586ad051501c62e38d8280a701b404f4023809e008c81f4051809e008c01a8ae4809f025c0bb804f0a86271a027c12313ae057404d89ab02ee048c4eb822b138601c4039805100ea013c029809505de13542ed80991376199c2c58fd3139626cc18880f7073e26ba04dc1770246275c1ac858f0136277c75980988137048c3b989d6813308ac4e1807100e6014403a804f00a602541778099013612da115c54102ef025409189d7137e000c2d489c6819f0cc43b74095812a025e4048176812b05dc09189d7013201d4039807100a6025c02780510456033c4df8095135e00f44db83bf0582270c0738c7b053e16945f189bb136626ac2178675066e3c147bb84048583025c04d85a11b522e2a04ac12313ae08ac06789bf19ca05dc04b809b012a0cf419889ab1366342c2c4822d1376270c2d08603114e22a444983cd0ad219d424389ca819f05dc09189d70d0614f42a089171356270c0268415058226ca04ac22b02ee025c04d80951386168430188a7115e224c3ce8e51213e03b41e28b6f1365025609189d7012a01d4039807100a6025c027805101ce31ec2d28be3137626ac2178675019e3c1470f8130845705dc09189d70132025404b832f06aa0d641a789af135626cc1e282d9080a21243ec88230e2e17044e141778246275c4ef87dd0ee6276a091c43900a2014c038807300ea013c0918be302ee19a42ee89ce82ef05dc028805300e201cc03a804f02462f8c3a089010f3a1fdc375874d139e08ac2ad89de845710e411581770132025c67784390ee2413c40041238872048c0bb807500e601c4029804f00a2134433882ef0cda1ccc4e98ab311fa335476f86eb05861ac2399c07100e6014403a804f00a619c4177866d0872084c04c809b0dda25745704671887217761138167100113460bb809901361adc2ee89cf09a219e44dd874311fa335439986eb1d162002268c6b702ee026404d84d08bbb1adc0bb8099013617722d9c66d0dda3cea2adc123136605dc04c8097078a1012243c45308ba410c4e744398ab6201c4dd8177012a026c3a188fd10e610e42298679092510e640389bb0872272c03a807300e2014c027805120860bbc75889bf0b5219c424344399386201c4dd84390b65201e3a689cf170e20062ad89c28fef05dc3398aaf16823b7a3e9c6730d723cea3a6c66d024626cc0bb809901361d3455983b7078a23f447f89df19aa22ac39a86eb0ee217146f7474d824626cc0bb874c8ce305dc04c809b0ce21d1c47e86f519ad1d368658b95213d1d160af806e8bbb19b4268cf390e6d018e19280630659048e09189af02ee026404a80970e86134447f89010b422e9c3ce89c3080a0edc6cd89ab0b8304c406785b38a8226fa2adc5a109a305dc7444123824605dc2688099012e026c47f890111561e743018d29080a0dfc1db86c1049226fc4e185a90ab516862e3855b8ba2121a268c1770e8510e60bb8095013610bc33b8b3b0e89048e4d58177012a025c09189cb15ce03045d44123935605dc04a8097024603b41e7cbb3025d048e4d5834702ee025403a807300e2014c04b804f00a22efc1778fc311fe2e9c09880c1060a05dc7e189010f3a048a0bbc33f135e0ce44d98343135601d4039807100a6013c0288177079e10e44e143cf879e0cfc4d7833913660cbc04b809b0ba2180c45483cd0cf219cc4dd838b13950f3e0bb833913660cfc4d7807500e601c40298097009e026c028848709a2270c2e38603114e224c7b580ed177e0f3a268c177067e26bc19c89b3068626ac03a807300e2014c0278051087326c411683cf954a0bba0bbc097013623fc4558603079e121c2d485c702ed0f3e04b809b11fe22ac30188fd067226cc1a189ab079a174433689c30b46273a1e6ccd510e63b7c375809501361bd44e7822d0cc62f242298685092626ea1c5c68b1ad90dae2ae81bd84061ab20bbceb1137d05a6673840482bb1dcc4ef412386fe34a2062cc810da618dc89484f72321012609180c502ba14f40de89fb0a8228a43bb81cf0092293c29c817682bb03140b4815d15061a240cfc0d90c7205fe10286ac82bb05fc54580c50c0a199c3bb8049149e150c536845d0a72269c4ef8a791b9605746b78ceb038e073c44a86f90dee22220bfc5410189048e3a6812302d21684062858b149e14e42c789fb039e1a0c02685811f4228a40bbc5431001048e062858f13f6073c545858b149e15545f585810246057653c8dcb1ade329c5e941238a86031606280490eed0316268817e8143156c3fb882f17622dd41c582db087236341cd84f301421554062859b0b66048c68682fb004a1e443d987cb101617741a08dc6824703145ba839b087213cc3fb85b3004e1ecc3fa82db0fa62142062c0c50ab6057453a40a196ea1fdc2ad817712be1d8452d812310062e5c2e08a9506d60e2c21c882f17620b6c1e682fb0192067c42880a106d105de1b580c596ea10e4364839b0716363441780c5079a05dc7ed882503b63f4440343cd804e2dd440d419f96ea170421c882f05b6)) (q (ReplayFast.packedGroup 6 0x16062c08f5c8da321e40e843e99de20fa2188c31111a21b42412c8e118551a060e681c70d01206e1de84be8cab19546ab45bf8a7216fa40ac3d91efa2f1a408c9ed18822902236ca6f08da287a2a5c54b13f9203e2d189d48287038c1a9858d009639840a1480d88ce0f32403c6ad0a8208cc019480181c60d4c63347f78b321ab23f4d06518e63e122ccc2270b311586107900306aa331c2b0830682730f7c09c47dd91be229c33c8bd30f76304a3eacbed1425038607081908c5b25a41a181cf0b46101431684068f77071c2d147b9871603ee07d83ce88ff0ca4193821308fd1ede37c89c08f6729a485785c7001629d23d8c1cd038e487c0e847af9ab2122c3f045838092372c44d891b11261eb42b680ed0b0644ac2d487058e0a29c23d6c09b14c1160e1ac8582868b0d14532417582ea29023c9c3931f311e466bf8a568f1b20545324785879e07423c0c42f16361894144872c8efb0e2c0e846298c86316431445d98c0a336a027c04f102100d601a804f0bb1185601a804f0c291dbe01a804f0f5915460278550897f013c01a84be899300d402784c88e9b013c01a8792858f013c01a82c680b3013c02c4467809e119a316c0350c590c3e027830e884f013c01a8426854f00d402782a68e0f013c01a8706896300d42584733806a013c7ac4165806a013c0b2417d806a013c0be4557809e155a396c04f22791c5e0278ec4819700d402780ca8e2b013c01a90c08dc700d40278caa8d0300d40278d868cef013c01a8b1c8ce3013c4c44653806a013c85245f9806a013c39645dd806a37da151c04f0545176e02780351f95170602789d08b63013c01a92208b4700d40278f7a8b4300d48474589809e00d48e24573809e3c422b8c035009e37ca2adc0351ee91526027803511e50e76027839c8a7700d40278dce89fb013c768448b809e122a26ac04f1e3113460278e20896f00d40278e42892300d4756448f806a013c6f04487806a013c7394473806a1e3221cc0350f010fce01a8784879f00d456f43cd806a013c55e439f806a013c3dd438b809e00d43db4363806a013c3d8407d806a013c03e433b809e1e42188c04f0f65016e027805a8587013c3d742c1809e2b8a0e8c04f180906e601a877c833b013c57f4185809e2b020bbd17d150a19bc5244175882a27a20b7c8c1112646546d389f082c724ec50f8185009e00d430286f50a76246c48e88b511821fb478d8cd505e2227c16f8e2715b905760da816e825b0ca40dc8324822f2c8c79083e1022d020e35a851f0615015e342808280730d9c1b78175033900de33c8c2a806b00d40ae899f006e0cfc1a1897706d625ca01bc03502ba267c05a8ef91db500d60ae899f006a25cc1a1812c806b058c01a89a702ba267c02b8997007200dc47a8ad5175e0d8c2d1897b078a415a0b1c15d133e015c4cb8efb130600ec38a87430ce6264c197815d133e0cfc1c58976806b00d40bb898a80771a140ea403582ba267c01a897b067215940ae899f1df20d8a01ac56502ba267c1b1880f11fe1d0c4c3832f02ba267c02b899706860cfc4b98977006a408c4c18ff710d6019a01ac56502ba267c1b1889510e6015c4cb80350076135c4c986771cad05760ae8baf02ee0d8a0aec7d502ba260c0bb898b00ae265c01c803703a225ec16089731e1a25dc16c8331063e208c48d8163171e269a160c035006e2d8a0e8c057132e05744c1868103a225dc1a586990eee00f42b341d183a2261c3ea815d1306015c4cb80370fd20cec4b941d182ba3f4c4c1415d83a2015c4cb815d0a7a25ca0aec2c1134e05dc4c585d102ee262c2418037007615c444a8873058625dc6f8867502ba264a161c03b02ee262c01c8d8312f600ec0bb898b0582269c01b85711126246c44a88730906015c4cb8df10cea264c6458132858307442418177131600d401b803b0016263c2e3856b112a226443987df1be219d44c9815d107625dc4b9833d182107464c382c103a2264a160c057132e05dc4c58987006a00dc01d85390582123c21187d1012a269c3bb85f90da6266a160c03710da2ebc72885a90f72269a0e8c42f02ee262c01a803b0cea12444368baf1db505de0bb85a903a1075623981d4845701cc3bb41d18a82261a0bbc549131d057602b8997006a00ec29c8fd5091d04b601a8037039e0f3a091c34d09f9015e0ae899f0cda05744cf805712f60ce40e840578246262c0bb897700ae264c160897315ce03040ae822b133e00d401b812d174e23fc61f42c1868e13f40b3422b865e15343bc405782ba267c01c803b00ad07460ae899f007200dc3a088fd11ea230c56a8d65231105de0ae899f0cda05dc4d3800b131e048c4c5815d133e00e401d833f1a561d044c988fd10e6230c8c486530c1a1bac4cd854102ce261c2d889a30dc607b4640868b1be105de3ae877902bb048c4c58039007605744c98163134e05dc3c588c5118e21d441481a712f615041a7898718f62cbc4c1417792ee058c4d3815d132600e418986f50f16268c461803d123a33144bf416380161dcc0bb898e82bb048c4c580e713463b4c091898b01ce268c00585ad131d048e0ae898f02c6269c091877302ed048e4cf866d0245058e01d815d131e00dc2ed81630ae5048e0ae898f024605de2d689a28247048c4cf815d131e159401b803b0ee6) (ReplayFast.packedGroup 6 0x1c3418f834180161504145431f8a8e023c535429b949a02ec18f8a810cea27e429c800b00860a6c54782d712e21cbc46e88e5119622ac2df827e853701cc54440bb80160a2c2a08a4d06822a2433785390016010c2a38a6b22d2023c6b781cd038e224444a8bab10e6230c24985ab008a02ec508831f1512258c540915b05e20a6a1a0c53d149a297418f807315022a3c16b8e82863f002c1458689063e002c2a08a6b0a8e293434481ab221e224c453800b075e010a18fc6ad208e15042cc40eb8c4203aa17fc18900350be616f88e6857f1f0402185c70f823d1215ec3b706cd0ae62d1840681a303240688784852f093c532425188e61e5a127c5d10b8e01240058042842b2f0447e90b5210613bc21987b910b507de4f78a3106820e220ecc34d22ee0ca20b4ca6b06ae0852067c6ed1342389c2a880a280b3093c14b825080ab0e5c83d8d9c8087016414f80550092010c5218d0b13de01643418a1d082a075453040558ee6033a021c0cf0ee6016414f80590d0607647b389ef039e01240218a530b6a16e402a8a6f129e28741d6833703ee17542eb85a302d213220fbc049075a016434181d91ece27bc0e7804314a614e402a8a6f0c06229c4518871168a2cbc6b3876483b301240218a530a72015453785b50b720164341894f14c2372c0fb83ad03b2228c46d85911dfe13220fbc29f00b107665a28baf0eca359c2b4405994e2033c0ec8773019e290c68589ef0086294c02a8a6f129e012437a8059116222e445d8b45174e20746628573011200f45034059819e012437a804314a6290c68589ef0b72015453786670c0a253c0fb8a0706aa00f463d80890c62372c6628cfd0ece246448e82e705d2335413c80590e6507de37a85b50b72199c2e082f11236176c0e885310bf61d8c5cd83c907150766067804314a616d42dc82b900aa29bc53886670c0a253c29c877300920d8437a8a61092e3d9c35b86cd061e27bc3ad85db06fe22d440b887111822c6c597878b03b2115c0fb42b9819e01545378a710cce18140218a53129e1a34521842f0a7216e42da877300921bd424b86b70d9a0c3c3ad85db05860dfc45a881710e223043d28b1b165e12543c581d908ae011c0fbc7811b1e0f3a067c28b0087010c4f7853d14e20d6415c805514de033c02483610579033e02189ef00aa29bc29e8a710c0a0d6415c877314ee1b24067873b0579033e02189ef03560154537877314ee1b242de85bb06b20ae429c86650a7a29c44a786f90dee033c2a08a6108ba07dc2e9838b0b461e84609804715b507de29c845d0c062eec24981c7022f011c3d2839e819f015453786c9129e229c454889319aa304c2d1854122c22982021c11f019e281c1aa8f4d009a010c08b868320462fc415f8fa0822f033c5038117038b15d43564117819e281c08f8f4d008615040fb8545010a089408b4043857a015453780cf140e0d5415c81c514e219ac50e894f008629dc2dd85bd039e0be429c86c9114e237c7db8c130d9e168a021c773008601220e2c11f019e281c7a6804d06aa1a0c40240cf819e29c414f854114c2287416c805514de1054024877300e629dc53986330c0e2fa2067c54114c20154537894f0cce010c024877314ee16ec2de86c9039e033c1a782b90a9e19da067c395067a073c3338a61023e253c50e83b1019e0f041e181c51092237c20382d50b46124437b8ef2838b22d43ec889305e204bc0e2805080870154537836114863f4c02142bd8a82298215cc73d14863464656429b85821dba117c7731b95067e080848a83371a1c5c98355041e3d346468253095218ea02ac0550336281a08ec68900e6067a06cc6eb1f3d015602a89ef045e01243b9883b0515015606c8a1d045e01243b98a77129e047c0e785b714a6047453083b1019e0f041e1829b07362b0c2de85bb09221adc1608055090e0f34521860308b2229c4498f40853708bc02481cf05b20cc43b98a77072a243448987d9102e208c3ce812f17fa0c7c203804503e6084c16886890499047611780490ee629dc2db854114a5036611780490ee6036453085810515036614d8a53023a111415c829b14a604742228a4308460bac11780490ee629dc538866f19a221bc5ba87610c66022406c8434857319ec403411d8536294c11780490ee629dc08e867b0fa20d4435b89ef15860cf40e789130f3a14fc822411d8536294c2b282eb045e01243b98a71023a0ae4521834f12090ae633782b8823b1bac16b811d01b210d48f642b9845e012429c877314ee0e546a486b715dd0a6e11780490ee616dc53b4253841e1a241aa824f04a60af414d8299185a0bfa117c809045e00f431880e714c22e2c48d88c10d120d54107923d0d12083c6408a7306aa2984521810714e217cc2fa422f81ce08bc538867b05721bac16b8d9f0da60f5a15cc22f14e21d746e58a61140e0ae450e83ad05b20cc46798e031236114c4118b5920850ae633d8e38845f281c39e86f514c21d746e58617045e28747ae82b9190a27bc19e81cf110e1f644498ee91a32294c3818c19026216d47bc87a8857308bc50e86f514c21d746e58acf1982290a117c6f50c821d746e58a61082a33cc4f7891b218a224c382408f9e1e2fd2045c08f011608ba0f2c1e303ca0ae2415c39f1672087212dc25b04b212fa413c2271e49))))) (q (q (q (ReplayFast.packedGroup 6 0x18c453c83b9143a119c1dd83bd076e010c53a833f034223dc5d882f7180e23fc455894f01020b540bc85c507a61dc453086eb032a124409181f6832b010c53a8f3b129e13cc0c0804f10a1020616d838106ba02a43188a790772287423381a112021e740218a75067e101c2fe808082f30fd416a81568103068447b819501520ee450e835d0c6229e41dd83bd008629d45d88c07067e0b6c1c082f712021e7447e8cd5105e101c0e789ef02f2185c4a784d714e20204144827d0e620db41e0876e8103124439a873709a62e143f88080832b02a41dd83bd008629d419f82db0702068447b8bb105ee301c47f88ab11fa33544a78a6f03f6055c0bc83f509221cdc30e885082af253c05dc181017502a61c0804314ea0cfc0d089010f3a100416d88f717620bdc0bc83ff184e301c417894f06ce31bc0ed819501520a9459081570fca1f9c3f9833b06c607fc29686f10fa506860218be114e905ce1c082db1092211c40b882f05ee0d9c63782b1034202a40b9835688cf010c53a866d0cf212bc5388a4309ca135c529871913dd0f4e2b285c514620e040218a75067e372c5f08d5d0b9e23dc4808bb1105e1e741e983b70776121c3b886eb08ce17f4203446794620eec0218a75067e0b6c1c08be111ee2ec417b88fd19aa357416a8181008629d44a78491058213cc26880371e76294c52184e5095d0f4e0218a75067e0b6c1c082f70f26309c1ff8e9f05a60f4c0548c6e87a70e2c3e2894f096e03521e0c0a91ce10dee021874314e90d6e2aa896a868323d45d788fd19aa397c8248d331e75034e2ac913901a50cae36f85b706f509fe2a180b50e8623d45d785690ade03dc2c941d58d661ac4778852110d103c623e800b143628740ea89e500e628940058a1d175e3dac0788969006223242418a230eba24ec1a19095039e23fc48085af0b5622ac3ce8d350c06168c3168405080e0dfc3ad86b700fa1bcc1578ccf0eea1a8203ec07d07a508f642882e903c9058e72f813f8de60f32090c6b70daa36740728f4e817712443014073868227940398a1b08fa058c341835b144e0cac50b812101763d342c5877313fa28a409f8543143a09fc02b808d047a114c6c888930d5a246c471423d89f608f432f427f86b6289c1958a1702421dcc5148163068227940398a1b1e9a27f42a18a1d09ca287c23e86411276288c16b8aad09b6246c48c80f111263c6c4658d91044209fa09fca29142a0ed49024121868227940b1835b144e073c0398a1b08fa1a0c49d8a19078227f401e8773142a0ed45148f530bca246c48e891f1242224c455879d1ca23a442dc8d35027e168c074840318620e0c2338121143d0f0650c807314360d044f2893b027e11442d88a1486570d044f2816306b6289c0e7807308fa120c29c8603115e1e742358a190b2a400c3b983c1065511ae0b1868300e6120c3fb407388d628a40058a1d00e607562d68a2680e7058c2358a2900e6075416b8a17144615040738a191d06287a235c75d02c611ac1b989fc88d70d044f28541143204fc2288a15076a39221e0c451027d058e1e0849b08d63d340b18a2706b70d6c769416393fa139450d8a210ee628a42a18a1d0b5e058a235c34113ca126c0e78a21142e14e4235449b8a820f02235c47d011e286a1a0c49b0e9611ac2c786890176339450f8a1714420d0451387730a8228a41b08a1a893706ac235c3c1143204fc1ac8a190b6e242c50b8a270ee611ac50f8451142a126c5148a190a7224ec50d8f531dfe247448f85b50b72335445584f98b221322235c359143216dc5138eb708d604fa1e0ca19000604fa1a0c7530b5a0d021adc00b06b5086e10d83c106350586480879d11ea2b541e181610801137655989010f3a23f446188f7176219b427182f51e560b743df821d0c9d134e391876f03330ffc0cc840689630aa4203433586720b6447b8bb105ee24043ce88f515aa309c19a8db70586029c75341838c02101c0c184b08953134c28c44978cd23c2461491bc88db0fcc43e41419b12050218ec0a70639115e1028166886b11b4531437386aa0dca0eac68303a90f5e2be818a878f1c2484681138226059a091c12302cd0b2616487690afd03ae001845101d50d5e0ab8b85079903ae31080eb220a1f421a0c4f900850c7e076847e83cb2324473869b0d3a0b9c092c4c1097a09643c2412183a2221c2f280f10b460f342ad86fd078e1fb40f287330ab204940908404825f178470240bb8b1632b203ac093061501c63bb800b017601c4272828a80e302ec0388fd300e901c605d800b07ae0d5c038831f0016010c3a8832f1696284403a85410e1a27e451389630a8e29ac7dd85af09ba2264393879d096101c605d8535086a0d045138a8100e22a24333800b008629ac7dd80f71122225444c8bab19aa1f7c71385af0516047c5408071151202ec2418f4d14220fac38682f1004604ba21ac435190602ea21ac00b01760f5e2c5828a875f199c302839b90a21fac79188dd119e042406743579a1602ea038c0bb1a1602ec0388f4d00e901c61a089f914d60d5c384807086af02ec005828b008629ac50889f906ae289c7dd82d909ca2244896885086af02ec18f869880e302ec508831f0016010c32e865b0426114c0388699144d0c7e34680ba85370f646e140bb8536293405d85390016) (q (ReplayFast.packedGroup 6 0x3860218a75011629dc0fb874311ea020c05a8a7314f23ad4083408b808629d405a808314e6038453c8eb5020e23d40454107968a2ebc56387630ada29c41db83ad01da34ea070c0e111fe2e9c47b8bab008629d405a808314e615540838a070f4e29bc25780870d721c043bf81f302ba29c40168a1d02f214cc06080e3002227ba0bcca73008629d41338a30820f010c53a80e111ea2ebc56a88fd19aa23dc5d88bab016a020c539855501020cfc51881070eb60dfc7a584e102f229bc25780870d721c043bf879b03e60574538802d143a0b641628b01030215220bcc04314ea020451880e1020e1d6c1d283a706fe3dc411881f303da07ac2718a1d07b2070a083c04314ea23f44618cd5016a020c53981790d6e063c5388107098e290a0c7c04314ea139452180370dd6209a0bcc04314ea0204518833f11ea2ebc56a88fd19aa23dc5d88bab016a020c5398555129e29bc25780870d721c043bf879b03e60574538802d044e28741b882d9058a3e44372838b09c207441c981811601057647e88c311ee232c37690d1020e084c589915703e10386021808b14e9020e0218a750106022e3a18be102f2281a041c8f501c2020c0458a7102ba281c0408a3104e6436c1ec8577143a29bc16c8f6c82bb04840218a7501060edc1b589ef12b20dfc101815d0eb505e60218a7506860dac4f7415d95921d64798412180861dea070c083076e022c538804314ea29e40708a7703ee2e92070ca7901060edc07088f5168a36f2070c0e1011629c40218a7517821cfc53786650da6165a070c08b14e2010c53a8a3102ba29bc47c8083076e29e40218a75171602d2041c04314ea0384537808b14e219a40418a7703ee1d0447b8b750d9205e43ab4083813a06bc0c88121140e063c51880e114de022c538804314ea15045e089010f3a23d45d788fd1186298404186050cd2075c4a790090ee2177c37586a91656064c80a86e30eb60dfc3df882a835f0cbc1528579143906460908a0701c229bc0458a710106010c53a8bc111fa230c33487710dd640541098d2c831f09cc8084121811629c40708a6f0c0a010c53a866903ae253c040833f1c5628c447e88f51202370c6a988c30f3a150437581a506fe1f8453081930f7e0be424540e1811629c40c88a310102281c07082090a82298409086d3031d04860218a7514ee07dc09087430c7a23f4211844510e633445214191803a354c88e81890daa09ac22390f082bb29e4045815d14ee18bc1ab818f841246442238c1a82bb010c53a81f716be07dc0218a75011629c44a78b7501c21d0447a8b451b261d3c287838b09f903860458a71008619b453a40838106022c3b485271de217da041c01d010607b46e18a3101c2147c357815d15921d64798835682bb1adc518804314ea29dc0fb83ec81c303842a085f081c3370c518801d010607bc137801303760cb450e82e1036e06c40c981ed0b8a062c53080e10d5e106426c806b02ba46ec6988d430aba27ba0aec08b14e2010c53a8a7703ee1d0c47b863d1bb229ba070ca3105c2022c53881d7008629d44a786b701c229dc0fb87431b3a42e447a838f071a2b545d785bb0195038613486d915921d640c781908117007404e870901c2423404181ef04de24e432e844f031611ec876808a81c3010c3bd809d0e1215040ec82b90d6a09bc586815d02da114c0168a1d008629d41528ac90eb20f8c13f81af01c10ae604e8709003a1474185847b083207bc32e808b8116127c2b141d980ce027602187788117022c518802d143a03040218a750102281c07189ef04ea02d2045c7091b862c3486d851d00cf089c49c402d805a0f5c0458067045a0cb40dd85231f92198a033c76d005b08b40218a75005a28c40408a07013a0cbc1a1835b1bfa0ca403389ef021e1c4c1e081d90406112c2a9409d805a28c40218081140e0dec15c877107be0f0409c831512721dec28e816d0d6a1d6404e8658878341ac23a8662862b00b45188081140e23d44808baf0f3a0ae43b883b7062a27bc4d8834914c20ca40769177184a311218ac04314ea020450381cf08020dfc099865903e6021a15cc081140e1c4c09c9022805b010c53a894f1cfe0f647ad87130026064c8158a61045a3074196832f01da06cc0858bc713de0dfc3bd81cf07463d2c50384e10e8623d447f8901175e2e9c3ce802d062a0ae20e1c0a9065903ce0e180f3025508c60218a750cca19e41188a42830f061c29943578102281a0c7c635031e0394289835687331ab42a282270cba198c2278fc086b7010c53a8339067e28748118a0685ff0f5417f837c86af281c0408a30855f010c53a86790cda290c5c38a7084d7462c24440c7855e0c4a037c27104d601bc00984cb018e1d12189c69d0d42184c273850b0da2130a152c043067229d20fbc96b0626290c0218a751df623dc5ba82a503ee0cbc4008f511a9a29ba189c1f7008629d40a182a5868627ba0fbc04314ea0cfc50341db81fa122a0d0d06305c60c6a0bcc04314ea19b43028c4b03e60e54503838714620e5c1cc831314f218140218a7506fe19b45e088f711fa23fc5d58cd51186420c5d3850502f206561ad8a5282f30c0c184832f0182038c4f781cf026204ac0bc819301e63fb45e38a1c82f31b6c02840a986ee0df41d3801a81030b6c1c0835d0152) (ReplayFast.packedGroup 6 0xac52985b50b721d0c47a894f073a07443c48803172e010c53a874311ea2b5447e8cd511ee20bc5d5894f00721894054c4290b4100e639c86050c0e29c40168a1d077214347c882610071020e4988a06805700ac35640818d961b340e687b1061e0dbc0f083ce80fb13bc219400794f2010c53a894f067e01f4538802d143a0b640038081155e294c47a88e70c0e0642040c33f0e8623dc5d88bab0ce61e6c78b8bb110a216d4304842501a2003a003ca7900fa29c40ae8a77008629d419f8a6f06f623f466a8007010602040c785530152198452140a98906411a040c6ad14de1b4c539804314ea0cfc0408a3106f624043ce88f7176200b450e82d914a616d40548c27020e0edc34b81c88153010c0a68a74810701f45388a6f14f2057453b8083015213840d183910301068e0218a75067e0dec47b8bb1005a28745fe81f318b502a60408f551461020e53c804314ea057453b807d14e200b4537808314e6001c19f837b11fa335447b8bb1143a0b644a781d7031e154c52988510c26041c2da80a8820f010c53a833f05aa416c0834007808629d419f807d14e229bc53c815d14ee0dec47b8bb1005a287416c894f0d6e001c0418a730d7e1af40c081d70056214452986131c5a1e120c0c04314ea020c539814d867e0dec47a8baf15aa23dc5d8802d143a0b640218a75067e253c0b386ad14c208ec5298e1b1f8e38b406540838e1205b4844814d0cfe367a003c6b7010228c4537800714e61c240b686b104e6029420e9088800f29bc35b802d143a0b640218a75067e253c35f86bd06f623dc5d8800714a6020c01580a4800f001c00280a9867e38b46268652810710fc65c407d82ba29dc0218a75067e29e403e860d010619b455986ed0d7a23dc47e88cb1186325457082131bb60204518894f05ba0b7c16c8a1d07b20cb405482550d4a1424208846d0985020e0218a75067e253c0c082df010506060218a75067e376a041c60d0cda2acc37685b311ee23f429b85311196230c4d0869d192a2b8420884c303c211b203ec04314ea0204518833f14f2253c0c0866d156623dc47e88f512022ec466a8ad50f3a1edc03e83b707b21e4c50e82d9117a3f8c6138219010621443078647079e1cbc29b81d081072acc47a866d01f2239c24886471e7501f653c804314ea057453b8a730cda060419f8ab311ee2eac03e8083189a1b4c53786050c4e0bb44284083836e010c53a8081146219b419f8ab311fa33543db89010f3a23d45d7894f01060b7416f82d9143a3d6c02a85c514c215a42b6848b038e068c2004083836e010c53a833f156623dc5d5866d160206bc0418a530192162453786d3036106be0b891ba80fb29e40218a75010228c40ae8a7714e619b40c0833f156623f466a87b712021e7446188f717622eac4a7837f1e9613840d786eb034a00dc3978731032614c416a85a3079a0e7c3c987f110ba2ce403e84dd05b235640ff8e2d0c0a18947228432835f020451883a71e962bac53c804314ea02045188dc309c20dfc336833f156623f466a87b711ea2ebc46188f71762253c57486af04aa09c426584cf002602940c98af914c21dc42e28083068215a4529848b08c616e416e861116a207a40fa82a28303057453c804314ea0204518833f129e19b455988f512022b543ce81af03020edc1ed83dd07b236dc3c983ff08023c244e48a1d05a6071c28182d9117a0f3425b8b01014e38920c0c1af008629d419f8ab312021e7447e88c30cda29cc53b894f0f56060437581a5032606ec39c82dd05be0b643df864f0c9a2874109848b126a29820ddc04314ea02045188a771e96138447b8bb114e60cfc4a782f50376020c52941bb851223dc5d888f51c5a3db4188418194ee29cc0d787ab03761dc40d7804314ea0cfc55988f717620bd4144866d160202045188a771e96138447a8baf14e6253c2e281c314c242e4736818105860c440fc83f28387020451883a7031609c46a041bb808629d40408a31067e2acc480879d11fe22ac47a8baf11fa230c336873905ba0b7c16c87bf143a3d6c2e281bb031617b413882ff20d906ee4a78a610ad22fe40e3848a8363020451881b106ed06de0408a31013206920d8c6af008629d40408a3104e2354c19f8ab311ea2b544a7806f178e1dc450e85c50316086c2ab8a60835f0dfc35b875b14ed05760ae896b0323020c539417985be0fca0aec395008629d419f80431b4629d2083c03b1485038638584790a36196c109866515ad020e04186ac818f11e483a408b82ce09cc2bd40559e4e3d6c138818a8057020c53981d7008629d44a780b5011629dc0fb874311ee23d447f8b7511962ebc5d385bd0b7601542b68569018e1d5c561837f072e281c0e882c310061fcc0838f8f14de413407080c101c6097c4f7815d00560e2a0aec5091cbe1a82083cbab129e181c42880af079e102c0fe862a81c3010c53a8541011629dc0fb874311ee2dd404180c71586281c3ab837f016a23d45d7894f03ae29cc02a856d01c223f466a904d0412157c071863b0762199401687b714e1031e0418a7301161aec53b40558e8623dc5ba85cf0ba6041c3a189010f3a23dc46585bd0b7617f402a81d110060e2c0ae8755018e10141638b150625031e15b80c682bb12c47fd41078b7a0e1c7c78ffb0b761b1c1dd82c1090d))) (q (q (ReplayFast.packedGroup 6 0x472036c5430d5a09cc08386d7201a2d24870857b00da13dc27a90db1dba1c7c2a0801d1612089c341847b094206342c58242820f1ab42898aeb0d6e0dfc2a08107076e0a84087811d823a1ba2087c071057e098c02441078a86001c079c03d01bd03660d28fcc800b03642a18007000a037e2d68070800b1dcc06c86ad01b208940028541069e20ec0964005844a03647698071000e15047e9834f025a0d44332800481b3034c3b980d901bb114406640d9853e295c069803d14060d3c22880490c7e1bd43af891b123a24844608cd50f3a03644478751190629543328a3f07ee11fc6158da704261adc52883250eb6043c1db837f179d036631f8a570dea1d7c48f88ab069e1d2406c8c7b1ece305a06cc63f14ae1bd4003875f12421e7448f88ab123a335448d8893128e0d3c8958a511a162c9c26d89eb01da03d40e7833d0b5e0c9c74883b7101d034e228828a81a3232c66a80ce819b16a400340b392a6199c3f14025804a009c17e4005819a1adc3ad837f09e61cf43b980ab0b3600f414f85411b96001437a86fb0dfa396453d8a4714ca16bc36680b305de115426680d312350016279875f123623042d78005148a250c5008a41148e0c3c302889f0fda3c6c16f83ce800b1d7c48d891d19aa224c18685550a721cd40028a7b141629941698eff1d7a034a002c75f123a335429c8735050a24843ce891b1182205c7748a051296298c3c682d303a20cec1fb8cfb0ff20e2c3e5821d0792001416e81f91b6e035417d40cd8ee61cf4055859b007a0a7c2a08dcb019a29046518a64819b033406886f50df61bf472c895714f6291c2d785ab08aa034c45388df0e29034e1a7895711263c6c2b680ed0c2a22cc4f983510b1e09040a240d18ebe247466a872f0a72291452384db069e0c7a066ccbf01671bd437d895714f6291c2d785ab0a72364444a889319aa229c27c40ad811228e2055c049152902a626084bd0f0902762fe859e810f0cfc7c540838de62702021ce9b0db6074201cc66d0dee31e2016c38b1bfd003e055831c800f001c3ae809c800f04840038a07001e29bc0168a310072003436e84e106fe010c53a894f010627bc1a181cf06f62404054879d143a10041db87a7041e3ccc1a3903d2069020e53c8007140e003c537802d146200e4041800d09c20dfc0218a75129e1e9c0438a1d06722aa4054c2e1077223dc47a8901105e2b543ce850d06ce0da420083ff04f602b43d84087869215342a980b28107003436e843d041e18f201cc039008629d44a78343039e083c18486591d0e030450e8a7304ea0ee4530837b11fa23d447f890111862b545d3879d1a4e143409880f30632101410980ef008a0b44157824d0cfe1a2c5388a4304320a9c64a402d800e281c0078a6f14f20e8c3d3802d178e006c05b8ae6805b001c503800f14de0e8c0168039840e27ba016c04314ea003c5378007140e0e8c3d38a53143a2aa4480879d15420d743a9894f023e073c01c802d050610141db8379016e083c2994039839e047c0218a75143a2aa4480879d154210041db8379041e2fda016c5b90b6a0e72007c1210056294c0218a75007227bc61f89010f3a23fc4558ba711fa230c0e78343000e281c53c894f001e0dfc1d1800d080e100451884e105520edc1de83b9143a00b453886690c0a0b541a38327064a03b4109812b0ca2055c06684d4801f185c0218a75095e1eac0158a53008629d401c89ef187e24043ce88f71756073c1a18007140e253c04181f3181a0c24060800f0c4a10c442881dd0b721cb2007c61f001d020e0158a53008629d401c89ef187e23d456a88f717560d0c30b8a79237a38f4625808714e2290c39c80dd005a287434280571b0202641dc8a30807300ac5298007140e16dc53b803914620e8c1a9804314ea185c182830301be07cc8dd808680370d241ec85eb178e006c1934039807200ac529804314ea020c05480070e7e24043ce88f5175e2b5447e88c319aa23dc4178bab14f2253c0688a1d005a29c43028e6f237a14143db84310852048c530878910a216e439682e905aa10e439b83cd0c020bcc20140d186720b841dc850d08020ffc1b4836703420734056827b16421b0c3d840a9808619cc53a40838056001c5038a79008629d435b80830cd21864538802d143a0ce476582e1051620e4518408394f2001c50386b70072010c53a802b0e7e23dc41780830e72181430380dd14e229cc145802d107228743588a3104aa186a041c0830056010c53a8a530e7e24043ce88f5175e23f446188f7169e00e408f8007140e29e44a785b510a202a450e81ad05c61b342dc82c30e661f2406940a9808629d42da894f005a0d2453880a914c226c41248213076e04e4848840107fe3c2428181c7039a0aac3be40a9805a29c40218a750b6a253c59580a901a20edc193832501da084c2b680d9212103461ff8f091f3607441c58b2d05564242054c1c705e61002041ca79008629d419c8a1d005a29c43028007140e07dc53b832f0056294c39f88f711ea1adc4a785b9107228c418782790f1202a201cc04314ea00ac0038a0714f20dfc0ca8a7700720ce450e802d0cb229c40f986690f5646f201cc0070056065453b8a0706fe010c53a86170eb600e414380832362021a01cc04314ea185c53c8a77000e0dfc257875b0d6e) (ReplayFast.packedGroup 6 0xaa01ec69d04b61a6a015c02b007a0014044894b06aa1dcc02480d914a20104786856713da01cc13b833701ba37342ea85d701d2015c04680930b6a03ca049c073009200140448849108a208c5a283ab012e20b410986eb08de024a079c337039e0c644068c3a81bb0cdc0e78bdf1236247c490882311561e747d786031d220c6461d85311019010601580d90d06026c020800681b31a0c7a687f680eb01c42db86de807b01c43bb8033801601d2015c02b007a0a2c0158033049e001404480d901ba27ac6a1807306961dcc2b340dd807a033206cc565005600cc2ca9002806700ac786803d000e093c00280890e7a1dcc024829f00e60ed44d2811b03a6084448d8919123e104c229800101fa03fc411882f1156034c341865f04261e1c01982cb0a060fe42d582e11a7a0d9c0f383f30ae2095c1cf40339e1a00f40038773009200ac2b28005053e0ed410880ed049e02244d2891f1156034c3418919105e246c41181d308a601cc1f285f10382001404480330cb6084c38588690f0e06fc0a483f91a79034e30185a90f1d00f6127800b0092001404489a51236224c1d0856908a62c22015c5430ac200f40398007000a14f42b2808900561dcc0248b35123624744498cd5086a3eec2d789331e9a05d42d585e3058a1322015c22b005500f629e856504c900ae29e802b01da2efc015800700e603dc2d680710f4e0014044807305c23d34087402b800e1cf47b5889312360b5c6bd815d01550016002810501b900160828451000e036430b810300560014039894714b2295c069803d05ae280c00a82d901e60eba069c10501a503ce241810508a2001c06c86170b5203ca082c15701b2185c01582d7020a0514333814d02be04845208c2b02d2236a090c03d028a162c680812082d300140a2815f0056145c16b873d168a1aac083415f828a053406c8617020605a20a6c02b0a2e001c06f803d01b2185c0158517000e055c16b81050aaa040c635800500e61cec0af8d0b149228044a1814c82bf00f40a2812082af036430b802b12e204140a2873d0d72299c0ab8106820b1cf40af80ab0016040c3ed810482bf040c0a2829701b200ac54286b905ae299400280731dce105448e89f319aa342c0d58a470cca30aa0aec77301bd036639e80d902b702ac098c00b0ee604c206cc103000a051401580730eba0f1441b807101d200f48718dcb1236224c0ad87ad0ada05742c180d90d8a35820aec15b106e01c401e800500e60b6406e8a0282b70514081802b106e001403983c500e2438c490879d1236208c074800705ae1cf40ad8fe3117a0004198815d14ca298c53382190c1a1e4c41d89ed1b6e03bc1bf839101521eac280415d800a01cc41b807102b6051408183c521c6246c411833302ba040c53d883b13e505760028073005620dc0388103028a0f14871891902b60b6448e8cd505ae055c76c8a7d09ca05da0adc03d00561d740a28103218e13945044157807a00ac3ae81450206055c1e584e5218d055e01580e9028a040c0028073078a438c48d88230eba372c39e82d91fc622f410c80010ce105162a080dd028a29540818a57005629644a38451000e001403982d7002a03cc24185851726280c0a6c2d9075d03ce2288007029a03cc501414d800a01cc16c8a550206295c51f866b005642cc16b878f002a1cbc3f688de828b1504228840e82770b642ee41038056040c01e80710a2e01d2081c02b0a2e040c098c07500e1040e081853d0d06150409084e50fed0486002807307d61dcc024802b05ae03a4355891b1046152c16c8f8512421e7448c88cb1126205c003843502423eec3f6860713e9048616c8b3114ce27b458587cd078a309c3c98faf055a12fa08eca6714c6290440886b90cea2092087c2d713e227d44f486070d7219d477087ea820703742288007005600140398a59020601c401e82d714060b64198810f009218fc3f48213023a295430382ce823b039c8218a5108a6380a087c103020b1dcc038410388a201d62d6800680d7280c19881290f26003c6db80d51962040a015c06b0056034a035c06b02ce01d401e802b08a20014082875b06fe1dcc003809b00e601245ef891b1126208c2b680fd01fe1cf400089210f3a205c2d48a0305b22ff419882cf034e03640ef8b2d02c9041e3b980aa820b00ac228822e81b3190402480d909fe246444d409397ce120203ac77315d6001403a86a907dd01d60358aeb1592059c3b9803d005611440028075012604140af837880eb2b24575806b005601d4138813b02b6041c1bc80b90e35041e3b9803d08a200140b38105881201240038073020a036416c8246820b01cc834845301360f140e940d99b960124039858311360fac48d87d91046224c0b590fd0f5a3e142b68e5d033901d601584510616108435a406b80561144002801d04e601ac5758ac91aa6144c0ad877301b201d2035c02b08a2001c3b980490b9600ac228800704e61dcc024900d097615ec5a48553007a238c48c88350b3e052488e90e1205e0b3438f85a5020a16145d0402b800a01ac08386eb0a82150c01586ad1aa644740c48149021e1dcc56480491d6a403435584bb1d262462087c0710a8616b4015410780d6370c356406da10e15b2035c6ad00da0dd42a18545097201ac24481b5000a036418580930ee6)) (q (ReplayFast.packedGroup 6 0x2241c083b9000600845dc8a63217a254c20a8b35025e31d44f8891b1232248407f80fd112620bc3ce8367165a07846858a451dd20592000c02f00e6001404483b9000201744c6804912350176001875d004200146e580750a8603ac68580be809300bc0398041066200840028bb910463e141098817000202241c083b900062634191892100921e7409b4001805e01cc0208331000a02241c083b900422ee439e824f166a04bc48c800118ea20bc1b381e100532cd4490879d06620e04596891b112604bc07e80ff077200a2024c689000a02241ac824b03e63432020c02f00e6008400280411e2a01746858a090d1220ec50185b700e21e7c07480cc808300bc0398021000628142ff800501120ee45dc80411412019402487d50a9631d448d8d0b0426224c29285690bd2282a032c02100062814002802f1772002c2f7883b17dd017601780730042000c50285ff000a3c546858a010a7219d409880490faa0d8448d891d123e282c4388cd5115614f43018a0307fa10bc2da86cd0489010639e815b005e01cc0108003140a17fc49b800501120ee45dc854b17da31d40978d0b1236246448e891f01fa2804449882f19aa22ac29c83610cea3af474e8603141614f450185a917b616d40408714805319c40b24003894a052c0028541005219040018007005e00845dc80490b96266448d808d0fd900a62a08041000a0224010802f00e62ee40148541029601241da805d00e216941f5806501ce3ee403489371402278c06e85b90b6a17542eb84c919ce03ca034c005011200840178073177200a42a0814b00920ed402e80710b4a0fac03280e71f720e042d480070a2e1a44034891b1232248440b882f1e2e1e7417b8e2d184e31bc1b380c9164101a601780730b5200140448cc5134a2e440b98d5e80cb280c4a38a3f00f627ac1c0884d039e03743778b17115639a402fc1731989017601780730092001404483b50a8215940108bb90b6e454c5018947066202840be8821108e24641e8806a805300a400580070eba09b406f40298a8200bc0028021178a017400180290656039c7dc405d805e0084002807300922f141f583b5177208da014c005004200bc02483b51772000c00385cb1c0e24843ce80290dea18143b3402f805e321c017802107e100be017829f000601740328a511ba6017c52b80030e7a0a2c661810680cb00bc14f809a80bb00bc0028089053e000c003805d00d201242d4806480d300bc14f80030bcd01969098a5080bb00bc0108a030b6e01c43b980210bfe28140178a03000a022402489a51236224c72880ed16e2026a017c0211fa60a7c017805d140a17fc500866f0a7204c40248e590a510176002808905b600bc14f8fd300ba06ac41d8665026201242a180071b9a269448d891d116a224c4608cd5016601946b7914f0bb22912032c6f514821e345318bd10b4e389c0a8814f09910176098802f053e3f4c02e8543000d017600280890092172c04286ef13d100be14f802114163f4c39e802f053e056c002808914ca27cc8569204805f0014044853d1076255c14b8a65148e29ec29c813100920efc4d28543123a247c0038cd51156074c2d585af0b221164264402b8ae2167a010c02f1a16008416b802f0056017400180070b520a2c52b8a3f14b243343378065188e1dcc02486550d120052032ca3f14a2374c676405d86d600be0328541005600bc032805d0042145c2f3405d8a820172032c021005604c4002804900ea2cf448f88ab1236224c01782d70a2e001c04a8069148e291452080170cce0192034c11d20ba01a204ac355005e01343448f0304a501d615f8dcd01d201c2032d0b305d60014044824f19d6117423189e91286292452285af00ca0b9c174847303ca1fd445888db0c4e04240fe406580da1fb407a88cd007901860058006805f066c015802f1e9a0106001816a805f010400380cd005d01060158f4d000500be017834b0b360084015800501123d3463d8a5914aa0a2c3b98a511ba6012406d84db00ca0efc67e80ed0c862f92017c59b004200ac00283551e9a31ec4f58dd3090900860158005011200840208003005e01cc170807500c2025404b809f13d644ec3c88fab095a294204fc02b0082026e00180cc812f00ac0208003004200bc00385a9176d00be01780618056010400180210bce01760018007000a022402485cb0b5227ac1df81cf00c2034a017c34b000a00ac0208003000e0084145805d0ee601246e5871d005e03b45ae8b79045243541f48fbd0416027c0ea86d911aa1ad2017c91b112600bc04d4095800a1a1c221405d869631ea020cf4d0a8200140208773009200840158eb50e3a247c455806900560104010877300ba0014024835517063ad4042914f148a33f4109812d0d59021638e891b123e3ba4455881080bb0014024804d005601cc18083b502ea438c48d891d123e24844118cd511561e741a286f50cde01740b7881080bb0014044824f0baa175c85e894b13da389c07940418eee0d540de83070606039400580051cd60ecc2a2805d05261b5c0424021808202540104093839a1eea010c021005612a2010c005011201240158511000e172c01080730082046c046c5a90f21010607181c4804300ac28880071a1600840a380490b96001438e891b112616a4895402b86e6) (ReplayFast.packedGroup 6 0xcc49b80610b5214e45018541016a1ab42ff8f6b03ae053475e815d015e0f3c0ad82b70e690366003807101a6050447b80b10e12018436986af028a16a450185410cfe0122058ca0d006601c406980070c82018405880d90d6e1af435f815f02c605a60a28a0082c701c449b86790a723bec2d785a911fa23d447f89010eb60b045018cd5175e22ac3ce837f016a05340cc81630e69057e030811b82d217fa06cc03300e224dc03085ab0b5e16a450184e50a8228042ff8efb17321f72058c8cb1756283439c8071126e282406f83cb155e2e3431388fd11ea23fc66a8baf1156020c2d585af0b52280c05886a30b3a0574081854100622812058c1dd04fa009a019c033141201c403085a91406139405a8a011df6116432440338a62018439c807101a62abc33988f711fa2eac66a803318921cdc0ee82d50db605ba019c06100e2034c55788f711ea2ebc41a86170b9201e400389370d6e0f2c36586cd02da12ec2cf85af0b5202c41878a03172e055405a82e70056117c018400780e2282c06c8a090cd2001c55788fd118600cc37b816b0fc100ce0af80d9141201c40038aaf12021e7447e8cd511ee2eac0198753141619a490a893700c2046c0ba8c490c4a1cdc2758601080a101c606817282eb046c06c8a0900e2001c55788fd19aa282c33489370d961b340ba81cd0582071c3b786010e6905d606c8a090d9a1b2c0af8071000e2abc480879d00661d4c49b8061080a101c0b9c35f0b5e0e7208dc15f01b228240388007155e23f446188f71756282c3349215126e018416a82d302e61b2c391872b012642443f081e302ea0e7c41587f305ca0614205811a82eb03645048071000e2abc47f88ab00c21734301417385aa01c455788f71756312431281dd09de05be2d7802682b705ec0ad415d8a722f4c0a68e9b038e057203ec6f90dee19a43b7838b10ba01f473786cd0e42010a0b5ca0b00c2119450281698a82091a0afc0d9141201c40038aaf11ee4854428415d8716056e1878c1282b33e8c557403380662842003c00700e1055e0b3808b0a56354a0a7c8f7047a23d2028c5390e5e1cd4028845b029a17340a5c4f3028f16bc2d140518a721cd4169828509261234278884100a1036606c807101a6051c500874711fe22ac47e887319aa14e4030814f092612340a582850e6a13c442082d300a32f4c2e685c90b5e01420a7c061028e280450580d900e2034c3a388f5175e35bc50288ff115623f466a845b029e052e4ec862f0295053e29c8937050a1cd4169814d0b9a15041e684d11405053629c86030b56024a0a5c061028e280450580d900e2034c3a388f5175e35bc50286eb13b2052c22b863c82971abc05a9104828f01840a2c4e5048d047664a8d17117e230446588df0d362c2c7138731023a028a066c213019905063a18070827b021405680bf0b0d04de1198960826300bc8f1412f805e37b2010cb49004100662cd80188247166c2a941218b36136208fc59b09bd010639c8040823b09ec2a8411b8c0a18a2087cff90e9903fe07f81da80370cfc3cd400b8016006a083c3d7078d041633491bc8207102c2344027804e1cb207ac541073103ce34286fe809f009c02740eb868e0802074c6850395039e5b2808c81c70a4403940dfa24a01c206ecf950111036e54f807281b32a8c03840d3867e001a02cc04b00b1001e000832f0686278c06c85ff01a628040258007154e016464d91b880b31a1402c400781a62804000832f000e282c34281cb1a7d001e06c8001140a001c2ff832f154a23d45d791790ad9034e06c80d3140903661a189e302460002069c5650bfe1f1c50580d311ea3bea069c001065e2ebc14e856c800f15942ff8001045a46e400387c71401001e000822d237215942ff800719362a9a003c00b000e0004116834313c6012c8dc832f154a23d45d78f6b01da0c9c1f08ea90b1a091a02cc22d0f86016476e8d3e819b19b4327400180023242065c0010f6503260008384817f000475240b3800213b2050c0010445027e00086448137000488040978002265204ac001214d01fe000807e811b00044af408980022a32042c001144902060008a9280f700045254075800229a2039c00114b501c60008a0e80df00044fb406980022a1a032c0010d1d017e0008a7e80bb000454c40498282196a022c18b0eda35e2020c6090c16032a017c0011f6605645124029883618f2012c1010f5d0086358806f0d5d0016000877a80071de4000c73d02b600bc0398041000a02241c083b9000600845dc80011062212448d83671d42438c5c58cc504aa27b434186eb05ae1e0c1ac890b02821ad2000c041005e01cc198800501120e041dc8003005200042e585d5004a27b46db8b1700bd009600180010eba372c2eb85d50b9600a40178073000a02241dc882300820cc40108bb90702205c17b800f1c0a047c2a1848f1d7629445e887cf1c5a45ba000c003005200bc0398041066200840028bb910463e1410980891c0a03b40008381102e34340fc81fb03e60ee417b800f01820094438898d0646248458b83590f3a38cc3c98c1507fe2cb475d849103820b4468587cf027a092c5208427008a199424a4029808200040178073066200140448381102e34340fc882300422ee47c28025049e00a2000c001005e01cc0208331000a)))) (q (q (ReplayFast.packedGroup 6 0x298c3398dab1a6d023e29c8d6f08ba1814047889119d616ac5d586f90dee0bc405740259f8e03f403e802481631b2c55b40ab8e8223d45d788f700c215540188f6b0b5e3c5c42882df012a291c051cb2708c6014c10a409580c21d0447f88ab0b5e23d45d78f6b006223f466a87c700b301842d58bd30162116438a819701bd01361a68058806719941a68136805f13dc7a5400d86d6150400683470259004629785c90c050036008800d0f4e13841d1837f015600bc00180610a8201348299095039e23d447f8901175e2e9c455879d21fa101c0198a1b12d234d409f404da12a23d447f890115aa2ebc5d3879d21fa0ffc20082d5039e071c0e68ff513ca27b407d80410ce60c8418b8d3680670ee44f38fbb145d004600891bb01ca0512008c04d028605142a0875b0222000c02680ab0f4e03240788483005e155404a80c101921adc859805d0e8e23dc47e88ff120233545d3879d0262312c008812f05c20562008c061018242cc02e86b717560ea45d780110c4a2b5446482eb01d60edc29581a10a0630a40fe87f510be028c4aa86a30d360ac401940eb8d6e0304175901106f20a5431a84e1002208ec06c401193ea004453340d98b5e009c1408c0d0c021cda04ac6850d5a02541138da4819323d484a409584fe03c2026c04d23763a1c3ad80e506d60322032ca4514c635bc53d404d812a1b042a087a7009a1ab406c806501d50366356801d04660d1c06c40958a82000c3ad87a700c202ac017836b0d6e027c3a388f717560ea447f8ba711ea2ebc5cc8555019203040988095016a0d042e380310dce13bc2d786410fba040a04ac09f0e8e23fc45588f71756264404a85c7139900864a48020815702ac088c347027101260b6870900910326064841b1d9902ae1b5811101560184042806f0a8201d40658fbb1132350c3ef80ad00220e8c0608145837a0c22096c12d0d5900be017832f02731504356836b025b0894096402f86d600ba099c6050dee2cfa06ac00f01a904962e683cc823b0cfc480879d0f260cd208dd0b3011a017c044802b00d21bb408e41198d2200ac046869b024a1a72068c4ef020501ce0398a550f22312a038c2710e221ac2029c3cf061d00fe39f8795216a23dc47e81fb01a100ae35b802b00be01c401f8cc900f500fe038803f0232014a040c54100e9014e04480690c1a1504241805280e304440a280aa80a7032c03d8e0100e900fe015805f022202ac35b80530cfe348c099822d156218dc3898417161e04e401f832c80a7044405580530102046c015805f00c2046404486b7010a00040a3807109ca0502038c6b70cfe01c431b80ad0772108c31c81f30d7a1afc03d853907023f5c686872910322ec44398847092a2104200414ba22a11220a3c67f0c6e01843ad8f4b088e050208ac4e1022a13a208cc119000505160a0806082330184015805f0d6e04640a0c5a900e50466002811902431ab41028f70823302b416d87a700e1045612a8f4b06ed044e2d4806082231d7400140dd8b52018400140c787462df405b8c7e815f07340e3877c806b05441e6402b8c2e046200bc01700b6001c02e8111015e00d41a3802a806b04643a3884f006a27c2057c11900ba0d2439f802b80ba42cc03088f711fa23d44618baf1ed603b43cc8329064e084c09c83d90a0600ac3fe8e9680572ebc0188f6b106a171c35c86cd0d9621445428a37015e118c3c485af098a00aa02dc0071292001c00286b7004201842a085a9002900d635c80dc804300840d2876b022a0d1c193402183161dc409c80350d5d005e02d800700421adc00b80910236031c0308a7d0ce6044439f88f5175e03ce2168f6a818f04e43898112802f001c010805b02721c4c28180610d7203cc5df8133013e005c07689530242031c53141218a72171c7b58895112633544538603038e037a08dc0890d6e1ae4048805e8233022435c805e8223299c35c8a6281f73dac4f640d9825a02f4194405ba046001a029c6bb0111008600386b70e12014c1ec802116fa0012029c7090d6205b40308005020e108402d8139023204840298fe680b705b401ac4cb232100ce3f787f3071600d42b68f7901f5001e003805b14021a1406c803300e2034c3a188f702360444428411b800e016c500807101a6018438490850282196c50288f508a640a206cc06102d2016e02d86b700c20364506807101a624dc3a188fd11fe2e6466a88ab023616ac29c8e9b028d046e038806100b61adc06989370b9a17240a2405b81b2283403880d3126e018433c85390e8e23f447f8b9919aa21cc455811b0b562f4c74d85a9039e051c35c86bf0582016c3d18861008e10da0a3c7dd0de200da08dc071126e17342e4811b028b416c09fc5ab028d046e2e485cd00e219e43a389010f3a23f466a85ad142224dc06f814b1e91037e35f86bd039a1a04160813e81b3018408d800500e2034c00386910c8224dc03085a9140602d4058c6790e8e23fc4558bd3038e14e474d80610b5624043ce88f5175e23f466a875d0062116438a85f90e0e0adc81b4033800a01841238033000e01c4069814111ee02c438488f5175e20d4320893700c2150405a86ad0bfe3dac01881d7015e114c1108c450b3e2ee40a48b4915d6144a019c0d901be282403880d3028224043ce88ff115623d45d788fd19aa) (q (ReplayFast.packedGroup 6 0x54c637881b0b3d00d6044802b011a0464054810f0de200d42cf4037801a000c003801900be002405682db07022ec417a81f903f620bc030808d010a0ee404d80370c12010201bc00d0006001c00c80091bca02b200cc009001a000c00380610aaa034c00c8037146629ec16d838100ba1d0458088f711fa23d44808bb1105e33545d7879d180e38cc70e804b18523034144827d0776073c01c836d06c61f2c777404b980e01842a08a630b8e39b40dc40378032003406980090006001c03080370d2201743a088f711ea2eac5d8882f175e22dc03282db070201b404382f70c16012c0538f6b0a821e32032c00d0006001c00480d3003201743a088f7175622dc47a8baf146a019404140678c0a019a041c74111ee376451a406580c2155416e82df0a820192033c0510df2019a032ca2f00623dac2d78d6f014500de00390b300ca23dc5d88b33006e01b66f28006806f01842aa8a37146a19a43a088f711fa2eac4658cd50d2a19a451b80970d721bb401b80ce80cf14e405881330201019602e874080971824239880b00824522008c539039e0c6400880a080330064006800301a61d0c47a8baf00c21ab405a803108a6019a020c5ab0ae100662a08018804b0e043a185ab0239006600680d300061d0c47a8baf00321ab405a801d80c200c47b5845301da45040474019801a000c00380d300121d0c47b8bb1166623d45d78ad50c8201842aa8bb90032298c519869f14fa287c1c08f6b1fc61b8411d8e1b01fa094200cc6730e8623dc5d88b3311ea2ebc00c8d3713ba18242e38f6b146e288c62f80fd0b5e0e0409d40198182286a004c00d0006001c03085410d5a019400c8009011a017c03a80cb003a0174034802500020214302827303ae01042b48ceb1122225444c86eb0dee2eac66a88291a822d241788fc702e21adc2d5854880830b6407d860501fe01b200ec7091b860f7402b400980321ab40eb800300c2003406980b50e8623dc47a8bab106a2b545d7801d00ba22dc012800914f6287c7208f6b0062086c07f402587b20a6c88e81a50366459a004c003016a0034069874311ea2ebc0308031001a1ab400c800300ca02d42a080d30e8623dc5d58835003a017445b800700c21d0c480879d11fe22ac47a8baf11fa230c66a88f717622eac24181d70aaa006c2e38f6b004a28843028b2700fa118c71382150d6e00243ad80af06fe1efa012c74303ae23dc47e88c311ea2b542d78baf1ed6171c5d88bab0036114c7e380fd033e491c01280338b560102012c58d0096009435b900d0eb614542208f4a804b1d0c47a8ad511fa335447b8bab068218942778548803b09cc03087091a822c341d384bb0a2605242e3859e803301942418541000600340038555003201d4041800300c2006405f854101960194356801d001a001c34b80250cca39f4113811f0cbe114c04986650d5a089c32f8e7d002614ac2a0800d006634ec0318815212e0d9414c82bb012900962a080030d2e018400c80bf0056032c02f80650d5a00740068007004a114c238852b023e004c04982331a76148c08581b3212e3d6c40a836505760a3c32b80958eb21274126409380ea021416c8d14804b00943428c42804b01d404282d900da3c8c07b84230d0a3c2c03740198d5a000c030800d01a602d43a188f5175e00c422980190cca2ad402e40198a820034069874311ea2ebc05a800300c21ab47b5879901da00c447f88ab15aa23f446188f71756019424180070aaa024c00c802514f629f47208ed8804b42cc01280e4803301841ec832d03de35ac1be83a70e1e0062012c5c705b2277454284630049024e069874311ea2ebc030803108a63dac3cc80ed0b8e2b5447b848306ba001c3208697011e024c53e85af01bd024e030800701a61d0c47a8baf0062114c2e380930b1a012c3428e7d09f5024e5d780f105b2277461c408f84661ef2032c6ad0a82000c006800700c2027c0498065011a017c03a80cb00f6023c034870900ce3bac58640658d5a024c2a08003013e003403080d3016a1d0447a8baf0062114c03380650e8223d45d780611ed61e6407680310b8e155404a8a470c0a01f484882130e2e342450b40938a82000c04f800d000e018404980ab011a017c03a80cb00f6023c03440ab812642cc2a08003013e0034003806101a602d43a088f711ea2eac5d788b700ca171c05540938a82000c04f86ad001a001c030869701a2023403a80cb00f600ac04480bf0a72089c08888a711be16ac3018c1318561bc4049411180c2224c3f68f6b0ad20b6407684530f7a0212068c003013e018400680d3016a03444a981111489034600680d30006027c3a088f5175e02d432080610aaa171c7b580310f3202545248b8d0e02034208dc0610223171c04a4101815e028207dc10115fa086a050c5af0c060b04092408380be01a4302805d00c20234015808902361bb4231839b011201a4376802b0c0a023416c82dd05be02141e7843907b2216c3fd80fb117e23740508083043903ee5d588cb1322045421940098d6e0022075c6730e8624043ce88ff115623dc5d590330c4a0bb45fc407d8e8623d45d7856908c624043ce88ff115623dc5d5807d05e6071c09340e580ba288c44e803f1441037e41a8a1f1c823f1c07e80c98476386c11083f30b3e1f940aa40c185b2) (ReplayFast.packedGroup 6 0xbac3c48027020e016c0108a57020a1d640f98303065e0362013c01700160004516800301c61cfc47a80610f122ebc47e88c311ee251c52885c700623dac0138a570f221f1c595846310a208541748052804f03cc0304017800601840008043002e000c0068061000216a4030894701c6286451685ab0e7e0ce41dc82e111ee23f447a920b105e21cc56a8baf14ae009438482131272114c0188a5101c24014255878f147e0954246878906ce0dbc72283830ae1005e00180610002010c06e80011432000400680e30e7e23d45d7801710721adc1d1800d2376000400180610b5616bc071873f12021e7447a8ad511ee2eac19c8099034a0bac0228d070ee2004c1db81a10092295c0398497004d01261d1851b02ce07ac0c38512802f0e8c000800300c229442e38c5f236627aa006c00300020034005806100860bac089801714b2038c516873f11ee2eac3bf87010c0e1cfc47f88ab11ea2ebc47e8cd5128e01842d785ab029e1bb452b801f14a200c42e387150205002e001800107460f6400580c6801b000c0308001001a010e2d48a54801b000c03085a9000219cc39f8a591432181c3ca81f3001a30dc516400d907200041f3800c80830b84041836902a6094201dc9eb035228fa01cc2d91d9500de01d8a3e806b039c49b402b8d160832006c3a30a660c0c1a9800c804b0ce4693400da34202dc79a4001800213942a0800d0002000c012803500d21b4c01540358da60122015c07b00ea032c5fa889510e6334c211817f0c7900960068089005601ec01a8069129a0202006c00109ca010c0068003000e034c0008041004a43e43a088f5175e01342a090f90e8223dc5d88b3312021e7447a8baf105e018402e8381180e00dc0418b0103e6306c2118039148e29042e380311cda016442840398e8224043ce88fd10e6018429c804b092a1234532845b0072045a02ec4b514690136003806105b6150451a8a2b1ade466a024c5410cfe0122020c043001a000c00380d3004a150487c874111ee2ec459989010f3a23fc45588f5175e23f466a882f00c202cc16d8381006e020c580804d0b8e01040188e6d10a2291c02cc6110915013687c8a4114ca1d0447f88ab11fa21cc66a8061009601443768a66804b010c0068003000e034c00086170c82150435680b517c223d45d7801d17721d0c47b8bb1166623d456a882f00c21554026804b1456009450b404d945e286c1c08c070772128c6e4402587720092025c6790235010e00084e500020034001800700c2010c369804b0ed61ab405a82730d6644745f085c70976052474988f680971b4c5a486ac8087000c00680d3000200d40218120808301842d7804080870d740038b7702e2010c3a180b511fa23d447f8cd5175e22ac02040438d6e250c5238a490cda38ac3eb860d0b6623dc47e8537119633544618109007a2b82020c0611ade42a403085c71ade3dac018895700b100d60008541006a1ab201ec6b716ee1a740b88f371006074201ac67f0b31006606180ef0255002616e81788003006402f800100d218140068003000e0024056838105b60184046805d0a8201d442887ed0fd622fc46e883115ee16bc01b82f1006a0eec15a86f9042e026c2318e270ae100d63028851117e00d201cc1cf027e101a01bc1510c4500d624880350d960c3c160838b0ede11943f040358c0a214446e88bf0a0a04fc39b4001801a000c0038019001202b41c080610c8200dc1978001067a150403f806f00ea032c026809f00f600d402589391062114c449829d0ad500d629c805f005602fc01a88a511ba0ff43014035811200ac0468bab105e20d446586270d2a16bc01c81f9006900de00180090032017c00680371042211c448803d017e182c30480410a82032c03a864100fe2b3449c4041815a001c1c080830c820234042850d1a4e094407e8080807b00640068003000e00240568037108e38cc46e88a5070200f42a08083008620644098b37103e0104025c7090a82001c16d822d1792012c49c868505763bac35a4041919e2bdc1c0805f0056022402081fb05aa09641464041811200ac03085af011a010425f825c808702b41c080830a82032c719864105b6017c046806105ea01fc0f981fb00da0194384804b12722f2441886650d0a22d420f847b0086140c1c5408387763bb2032c05f05b60e0417a81fb05ee032c719808d00da019404f804d00de073c05d4065811200ac046806480db023429c849100f60e24026806e80cb1cdc39786f1027d00f600c800d0006001c00480ad006e211c719889110420e0416d8061010a0ee460a8db707fe1e4c0e0806f05a600f4384806510262cdc04d836702920954358904b1a81019632082db00be155417b82f503f202142c380d5043e1ffc3e5403d85a60b54056808507720e0402f808d00560224032881910262bdc4678b37007a026c378872502a6043c1e640658c8202b41c082db00be0bdc17a81f90a8202b404283b9011a01d409e800f02c900de320800d0006001c00c8009015a0e0416d805f17562ec4417883511960bd40f981fb03f200dc2a0807f009602fc020404b8e121ab407a81f1211a095415e404180c201d406585af00be02340158089007200d404f804d01d221ac037844d026a08d46ad803c807301dc379803c806b02242d7808d006a))) (q (q (ReplayFast.packedGroup 5 0x21443a189010f3a23f466a813f03061ed43498734801f073c00c831907e610e41cf80210a62180a006c0030016001c16c8001128e0cfc3a188f5175e2b5447b8835001219040308a510b8e16bc0258fc71ed615a451f80fd08a619f432d865f0e12084c52c802501910026001800d01ba000c03085af0002000c005800701a6003c008874311ee23f466a88c311ea2ebc47f88ab14aa01845d58873128e295c3348bb10036019c0048a51002a1e44480879d106a3c5c01588511c3a0b7c00e819300ee01e42e681c7034a03ac748805503a20dfc1e78401081a14ea00ec8f71e2e16ac480879d11fa230c47b883503a20b045cb83cf0ede055480a87e108c210442d1838b013a0acc202400997622eac52a801b14ae19a43c8894700c2171c01885af00fa118c71382c30012008a00aca550cd2251c52c8015007d004606e8001001e2954000800b01a6000c3a188f5175e0184008822d1272114c018810714a100465d7800714b2181c8d28a2d003e0f641168a510d2e018c00e842a801f002c00180010072034c0038061001e16a43a188f714321e4416c8850801f01842d480d3006a286452a80e3000e0b64320874312021e7447a8ad511ee20bc03088511e2e182400780271459003e03080070e8623d456a8baf11ee2ec416c8087006629443848af900ae16bc3a188f515aa2ebc47f88ab11ee2ec416c808700662944480879d11fa21cc3c78a3f0b560b6404381d1058600442ad87a50076003c05383b70a0e370c1098477014900ee5e680470c3e1252019cfc70b5e00ca01cc00b01a6000c0038061000216a452c8a1914aa181c01c402b8f22295c70e8a2c804f0e041dc80411a4d008e3c8885080431724092400b8016005e001800d80c200040a0400b80060184000800b001a005c369802102462b9c10780290171005e00b8027000601842d488ff115623f44398cd500060034005801700c200044a38a5701b6404c0288022804f0034005873f005643e2011c02b147d005e006800b068e12ca006c0dd0002000c00580170da6024403089471432036c52b8339156623f447a88ff19aa21cc56a88ab001a008c0628a2d004a083c3458c1b0f1e28fc211848d0c960142011c3a302ad005e00180610b52002c001800100c20bac4a38a59143216bc2d583390e8623f447f8cd510e62e9c455800d002e036c52b86ed0212014401182c3147e1f240d489eb039e035a00bc0010d4e059a006c0010016000c0308a1906721d0c47a8baf128e29447dd804b0075002e00180610002010c00180610b520004001800d01c61cfc480879d11fa335447a8061002e002c51685ab0b5e) (ReplayFast.packedGroup 4 0x23d45d78ad511fa21cc66a800900c2286410d801314b21b4c00c8b0105ea05840f98c81003a077c60d860f001e27ac00d806b003e0ee40388a2c803716bc00d401f94320184528806b03160edc3b886eb034a01440868a3f0932129c164401d8002003400880db1a6d006e2e38b271f7639b4016401980120004001800b000e003419f874311ee00440098a59002b0dfc74340139db2295a008c00b0006001c19f874311fe22ac47a8baf11fa230c4398cd511ee232c00680610b52000c005800705b60b6439c800900c2000452b80db143228b41ec801314b21b4c038801114a23dac076832d064e08e411f8c808027000c005800705b2000450c82db145a0f644a3873900120184376810915c204540288213007a28fc19680ed1ed629440b3868b1a4500460b3808b0536004c37580cd1269003600180610b5200040058003000e0cfc3a188f5175e0024030800d003e29442e385c30ad10036000800b0006018450c800d002a29642d78010802b002400180010da61c240b68e8b220a32e2008c00700c2286416c833f0e8623dc70d894711ea2b54320823b002201dc1e18129063603e41284011928e004433c803680231d0c47b82d910a223fc45588fd19aa2ec400885c90b5614c437886031e761cd402783fb05e900463a188f705b2)) (q (ReplayFast.packedGroup 2 0x240308a5701b6003c00986d3002a0bd40f98c1b1902006400d868b0295006e55c843b0dd6014451f40198012320460d86d300060f6401480191aa600bc8064019817a40d200ac0150011004e0008a571db22962007c00d0002036c52b800b0006001c19f874311ee2ec4008914512021e7447f88ab174e) (ReplayFast.packedGroup 1 0xa005c00180610b52002c0008003000e0cfc3a188f7176200448a288ff115623f44398cd5001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h48 h56 h58 h59 h61 h84 h105 h120 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z872 84),Z4051,(R u84 Z872 84),(R u84 Z872 84)⟩,(R (R u32 Z1610 32) u64 64),(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨(R u71 Z302 71),Z3683,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),Z4151,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1798,Z2681⟩,⟨⟨Z495,Z3864,Z495,Z495⟩,Z1312,(R Z1952 u110 110),Z2819⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3952,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u32 Z1482 32),Z2252,Z3319⟩⟩,⟨⟨⟨Z35,Z3574,Z35,Z35⟩,⟨(R Z923 u20 20),Z4071,(R Z923 u20 20),(R Z923 u20 20)⟩,(R u105 (R u65 Z1684 65) 105),Z2557⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3756,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1103 70),Z1834,(R Z2724 u61 61)⟩,⟨⟨Z528,Z3886,Z528,Z528⟩,(R Z1347 u59 59),(R u71 Z2000 71),(R u56 Z2862 56)⟩,⟨⟨(R u7 Z701 7),Z3974,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1513,(R u105 Z2313 105),Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3611,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z987 84),Z4103,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1730,Z2594⟩,⟨⟨Z421,Z3787,Z421,Z421⟩,(R u71 Z1146 71),Z1869,Z2758⟩,⟨⟨Z576,Z3912,Z576,Z576⟩,Z1391,(R u121 (R u105 Z2093 105) 121),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z739,Z3994,Z739,Z739⟩,(R u32 Z1539 32),(R u46 Z2348 46),Z3390⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3641,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),Z4123,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1758,(R Z2645 u123 123)⟩,⟨⟨Z460,Z3829,Z460,Z460⟩,(R u57 Z1229 57),Z1905,(R Z2800 u120 120)⟩,⟨⟨Z616,Z3934,Z616,Z616⟩,Z1431,Z2158,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4014,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1579,Z2398,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3522,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z4056,Z880,Z880⟩,Z1640,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z310 71),Z3712,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),Z4156,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1809,(R u84 Z2688 84)⟩,⟨⟨Z503,Z3874,Z503,Z503⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1971 7),Z2843⟩,⟨⟨(R u70 Z667 70),Z3958,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1487,Z2259,Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3579,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z929 84),Z4076,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1701,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z373 1),Z3761,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),Z1840,Z2730⟩,⟨⟨Z538,Z3898,Z538,Z538⟩,(R (R Z1372 u89 89) u123 123),Z2005,(R u56 Z2872 56)⟩,⟨⟨Z709,Z3978,Z709,Z709⟩,Z1525,(R u48 (R u46 Z2330 46) 48),Z3359⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3616,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z998 84),Z4108,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1741,Z2610⟩,⟨⟨Z431,Z3801,Z431,Z431⟩,(R u71 Z1153 71),Z1880,(R u56 Z2764 56)⟩,⟨⟨Z580,Z3918,Z580,Z580⟩,Z1404,(R u121 (R u105 Z2102 105) 121),(R u128 Z3095 128)⟩,⟨⟨(R u32 Z751 32),Z3998,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1544 32),(R u48 Z2384 48),Z3415⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3649,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4129,Z1037,Z1037⟩,Z1769,Z2649⟩,⟨⟨Z469,Z3835,Z469,Z469⟩,(R u57 Z1235 57),(R u6 Z1915 6),(R Z2805 u120 120)⟩,⟨⟨Z625,Z3938,Z625,Z625⟩,(R Z1451 u61 61),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u128 Z3245 128)⟩,⟨⟨Z814,Z4020,Z814,Z814⟩,(R Z1584 u96 96),Z2422,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z4061,Z896,Z896⟩,(R u1 Z1653 1),(R u57 Z2503 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3718,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z4161,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1823 u44 44),Z2700⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,Z1330,(R u7 Z1978 7),Z2847⟩,⟨⟨(R Z682 u110 110),Z3962,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u32 Z1492 32),Z2269,Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3593,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z4081,Z937,Z937⟩,Z1710,Z2580⟩,⟨⟨(R u1 Z385 1),Z3775,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1126 7),Z1847,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z553 u44 44),Z3902,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1376 32),(R u56 (R u48 Z2019 48) 56),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3984,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1530 u96 96),(R u46 Z2335 46),Z3376⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3620,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z1002 84),Z4113,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1745,(R Z2618 u59 59)⟩,⟨⟨Z440,Z3816,Z440,Z440⟩,Z1163,Z1886,Z2778⟩,⟨⟨Z596,Z3922,Z596,Z596⟩,Z1411,(R u121 (R u105 Z2109 105) 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4004,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1553,(R u48 Z2388 48),Z3425⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3654,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,Z4134,Z1045,Z1045⟩,Z1778,Z2655⟩,⟨⟨Z478,Z3841,Z478,Z478⟩,Z1283,(R u6 Z1924 6),(R u56 Z2809 56)⟩,⟨⟨Z633,Z3942,Z633,Z633⟩,Z1457,(R (R Z2195 u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4025,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1592 32),(R Z2429 u112 112),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3568,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z4066,Z913,Z913⟩,(R u65 Z1673 65),Z2542⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3724,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1097 70),Z1828,Z2713⟩,⟨⟨Z524,Z3882,Z524,Z524⟩,Z1339,(R u71 Z1993 71),(R Z2854 u120 120)⟩,⟨⟨(R u7 Z694 7),Z3968,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1497 32),(R Z2274 u112 112),Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3599,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z979 84),Z4087,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1721,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3782,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1132,Z1851,(R u56 Z2754 56)⟩,⟨⟨Z561,Z3908,Z561,Z561⟩,(R u32 Z1382 32),(R u56 (R u48 Z2028 48) 56),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z729 71),Z3988,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1535 32),(R u48 (R u46 Z2342 46) 48),Z3384⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3629,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1013,Z4118,Z1013,Z1013⟩,Z1751,Z2627⟩,⟨⟨Z450,Z3825,Z450,Z450⟩,(R u57 Z1220 57),(R Z1900 u69 69),Z2787⟩,⟨⟨(R Z604 u5 5),Z3928,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u84 Z1421 84),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u128 Z3199 128)⟩,⟨⟨(R u1 Z795 1),Z4010,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1573,Z2393,Z3434⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3661,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1054 u69 69),Z4139,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1789,(R u56 Z2664 56)⟩,⟨⟨Z486,Z3860,Z486,Z486⟩,(R Z1293 u58 58),(R u70 Z1941 70),(R u56 Z2813 56)⟩,⟨⟨(R u6 Z644 6),Z3948,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2207 105),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z854,Z4030,Z854,Z854⟩,(R u32 Z1599 32),(R Z2433 u112 112),Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z873 84),Z4052,(R u84 Z873 84),(R u84 Z873 84)⟩,(R (R u32 Z1611 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z303 71),Z3707,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),Z4152,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1799,(R u84 Z2682 84)⟩,⟨⟨Z496,Z3866,Z496,Z496⟩,(R (R Z1317 u89 89) u122 122),Z1958,Z2823⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3955,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u32 Z1483 32),Z2253,Z3320⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3575,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z925 84),Z4072,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1693,Z2560⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3758,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1110,Z1837,(R Z2725 u61 61)⟩,⟨⟨Z529,Z3895,Z529,Z529⟩,Z1365,(R u71 Z2002 71),(R u56 Z2863 56)⟩,⟨⟨(R u7 Z703 7),Z3975,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1514,(R u105 Z2315 105),Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z991 84),Z4104,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1731,Z2604⟩,⟨⟨Z424,Z3789,Z424,Z424⟩,(R u71 Z1148 71),(R Z1874 u5 5),Z2759⟩,⟨⟨Z577,Z3915,Z577,Z577⟩,(R u32 Z1394 32),(R u121 (R u105 Z2096 105) 121),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u32 Z745 32),Z3995,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1540 32),(R u46 Z2354 46),Z3410⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3642,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1029 u5 5),Z4125,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1760,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z463,Z3830,Z463,Z463⟩,(R u57 Z1231 57),(R u6 Z1909 6),(R Z2801 u120 120)⟩,⟨⟨Z618,Z3935,Z618,Z618⟩,Z1439,(R (R Z2169 u110 110) u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4016,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1581 u96 96),Z2399,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z882 84),Z4057,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u1 Z1644 1),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z311 71),Z3713,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4157,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1812,(R u84 Z2689 84)⟩,⟨⟨Z506,Z3875,Z506,Z506⟩,(R Z1321 u122 122),(R u7 Z1973 7),Z2844⟩,⟨⟨(R u70 Z670 70),Z3959,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,Z2263,Z3324⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3581,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z931 84),Z4078,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1704,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z376 1),Z3762,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1120 7),Z1841,Z2736⟩,⟨⟨(R Z550 u44 44),Z3899,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1373 u123 123),Z2011,(R u56 Z2875 56)⟩,⟨⟨(R u71 Z714 71),Z3979,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1526,(R u48 (R u46 Z2331 46) 48),Z3372⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3617,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z999 84),Z4110,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1742,Z2613⟩,⟨⟨Z433,Z3803,Z433,Z433⟩,(R u71 Z1155 71),Z1881,(R u56 Z2765 56)⟩,⟨⟨Z581,Z3919,Z581,Z581⟩,Z1405,(R u121 (R u105 Z2104 105) 121),(R u128 Z3096 128)⟩,⟨⟨(R u48 Z752 48),Z4001,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1547,(R u48 Z2385 48),Z3417⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3651,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4130,Z1039,Z1039⟩,Z1772,Z2650⟩,⟨⟨Z472,Z3837,Z472,Z472⟩,Z1269,(R u6 Z1918 6),Z2806⟩,⟨⟨(R Z627 u69 69),Z3939,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1452 u61 61),(R (R Z2192 u41 41) u44 44),(R u128 Z3246 128)⟩,⟨⟨(R u65 Z821 65),Z4021,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1585 u96 96),Z2424,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4062,Z898,Z898⟩,(R u1 Z1656 1),(R u57 Z2505 57)⟩,⟨⟨Z315,Z3719,Z315,Z315⟩,⟨(R u70 Z1091 70),Z4165,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1824 u44 44),Z2701⟩,⟨⟨Z516,Z3879,Z516,Z516⟩,Z1333,Z1979,Z2849⟩,⟨⟨Z686,Z3965,Z686,Z686⟩,(R u32 Z1493 32),(R Z2270 u112 112),Z3328⟩⟩,⟨⟨⟨Z88,Z3594,Z88,Z88⟩,⟨Z939,Z4083,Z939,Z939⟩,Z1715,Z2583⟩,⟨⟨(R Z391 u41 41),Z3776,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u7 Z1127 7),Z1848,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z555,Z3903,Z555,Z555⟩,Z1378,(R u48 Z2022 48),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3985,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1531 u96 96),(R u46 Z2339 46),Z3378⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3623,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z1003 84),Z4114,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1746,(R Z2619 u59 59)⟩,⟨⟨Z442,Z3817,Z442,Z442⟩,(R u56 (R u32 Z1172 32) 56),Z1890,Z2784⟩,⟨⟨Z599,Z3925,Z599,Z599⟩,(R u84 Z1415 84),(R u105 Z2112 105),Z3158⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4005,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1560,(R u48 Z2389 48),Z3427⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3656,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z4135,Z1048,Z1048⟩,Z1780,(R u56 Z2658 56)⟩,⟨⟨Z480,Z3854,Z480,Z480⟩,Z1286,(R u46 (R u6 Z1925 6) 46),(R u56 Z2810 56)⟩,⟨⟨(R u6 Z638 6),Z3943,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1462,(R (R Z2196 u41 41) u59 59),(R u128 Z3291 128)⟩,⟨⟨Z845,Z4026,Z845,Z845⟩,(R u32 Z1593 32),(R Z2430 u112 112),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3569,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z4067,Z916,Z916⟩,(R u105 (R u65 Z1675 65) 105),Z2545⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3733,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1099 70),Z1829,(R Z2721 u61 61)⟩,⟨⟨Z525,Z3883,Z525,Z525⟩,(R Z1344 u59 59),(R u71 Z1994 71),(R Z2855 u120 120)⟩,⟨⟨(R u7 Z695 7),Z3969,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,Z2276,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3602,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z981 84),Z4088,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1722,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3783,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),Z1852,(R u56 Z2755 56)⟩,⟨⟨Z563,Z3909,Z563,Z563⟩,Z1385,(R (R Z2061 u112 112) u120 120),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z730 71),Z3991,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1536 32),(R u48 (R u46 Z2343 46) 48),Z3385⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3632,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z4120,Z1019,Z1019⟩,Z1752,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z453,Z3826,Z453,Z453⟩,(R u57 Z1223 57),(R Z1901 u69 69),Z2788⟩,⟨⟨Z609,Z3929,Z609,Z609⟩,(R Z1424 u96 96),(R u105 Z2145 105),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4011,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1575,Z2394,Z3436⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3663,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4147,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1794,Z2675⟩,⟨⟨Z487,Z3861,Z487,Z487⟩,(R Z1294 u58 58),(R u70 Z1944 70),(R u56 Z2814 56)⟩,⟨⟨(R u6 Z647 6),Z3949,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1479 u89 89) u125 125),(R u105 Z2211 105),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z863,Z4031,Z863,Z863⟩,(R u32 Z1601 32),(R u48 (R u46 Z2437 46) 48),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z875 84),Z4053,(R u84 Z875 84),(R u84 Z875 84)⟩,(R (R u32 Z1612 32) u64 64),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z308 71),Z3708,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),Z4153,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1800,(R u84 Z2683 84)⟩,⟨⟨Z498,Z3868,Z498,Z498⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1965 7),Z2824⟩,⟨⟨(R u70 Z661 70),Z3956,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1484 32),Z2257,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3577,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z926 84),Z4074,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1696,(R Z2562 u58 58)⟩,⟨⟨Z368,Z3759,Z368,Z368⟩,(R u7 Z1113 7),Z1838,(R Z2726 u61 61)⟩,⟨⟨Z530,Z3896,Z530,Z530⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2003 71),(R u56 Z2866 56)⟩,⟨⟨(R u7 Z704 7),Z3976,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1516,(R u105 Z2320 105),Z3353⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨(R u84 Z992 84),Z4106,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1733,Z2606⟩,⟨⟨Z425,Z3791,Z425,Z425⟩,(R u71 Z1150 71),(R Z1875 u5 5),Z2760⟩,⟨⟨Z578,Z3916,Z578,Z578⟩,(R Z1399 u20 20),(R u121 (R u105 Z2098 105) 121),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u48 Z746 48),Z3996,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1541 32),Z2382,Z3412⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3644,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z4126,Z1034,Z1034⟩,Z1763,Z2647⟩,⟨⟨Z466,Z3831,Z466,Z466⟩,(R u57 Z1232 57),(R u6 Z1912 6),(R Z2802 u120 120)⟩,⟨⟨Z619,Z3936,Z619,Z619⟩,Z1449,Z2170,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z809 1),Z4017,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1582 u96 96),Z2401,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z884 84),Z4058,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u1 Z1647 1),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z312 71),Z3715,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1079,Z4159,Z1079,Z1079⟩,(R Z1820 u44 44),(R u84 Z2693 84)⟩,⟨⟨Z507,Z3876,Z507,Z507⟩,Z1322,(R u7 Z1976 7),Z2845⟩,⟨⟨(R u70 Z673 70),Z3960,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,Z2264,Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3589,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z933 84),Z4079,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1705,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3763,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1122 7),Z1844,Z2742⟩,⟨⟨(R Z551 u44 44),Z3900,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1374 u89 89) u123 123),(R u56 Z2014 56),(R u56 Z2878 56)⟩,⟨⟨(R u71 Z717 71),Z3980,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1528 u96 96),(R u48 (R u46 Z2332 46) 48),Z3373⟩⟩,⟨⟨⟨Z189,Z3618,Z189,Z189⟩,⟨(R u84 Z1000 84),Z4111,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1743,(R Z2615 u59 59)⟩,⟨⟨Z434,Z3805,Z434,Z434⟩,(R u71 Z1156 71),Z1883,(R u56 Z2766 56)⟩,⟨⟨Z586,Z3920,Z586,Z586⟩,(R u84 Z1409 84),(R u121 (R u105 Z2106 105) 121),(R u128 Z3097 128)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4002,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1549,(R u48 Z2386 48),Z3422⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3652,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4131,Z1041,Z1041⟩,Z1774,(R u56 Z2652 56)⟩,⟨⟨Z474,Z3839,Z474,Z474⟩,Z1274,(R u46 (R u6 Z1920 6) 46),(R u56 Z2807 56)⟩,⟨⟨(R Z628 u69 69),Z3940,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1453 u61 61),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u128 Z3247 128)⟩,⟨⟨(R u65 Z824 65),Z4022,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1589 32),Z2425,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z4063,Z909,Z909⟩,(R Z1661 u41 41),(R u57 Z2506 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3721,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z4166,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1825 u44 44),Z2707⟩,⟨⟨Z519,Z3880,Z519,Z519⟩,Z1334,(R u71 Z1988 71),Z2850⟩,⟨⟨(R u7 Z688 7),Z3966,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1494 32),(R Z2271 u112 112),Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3596,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z4084,Z942,Z942⟩,Z1716,Z2586⟩,⟨⟨(R u65 Z396 65),Z3778,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),Z1849,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z557,Z3904,Z557,Z557⟩,Z1379,(R u56 Z2023 56),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3986,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1533 u96 96),(R u48 (R u46 Z2340 46) 48),Z3380⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3625,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1004,Z4116,Z1004,Z1004⟩,Z1748,(R Z2620 u59 59)⟩,⟨⟨Z443,Z3820,Z443,Z443⟩,(R u56 (R u32 Z1178 32) 56),Z1892,Z2785⟩,⟨⟨(R Z601 u5 5),Z3926,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u84 Z1416 84),Z2117,(R u46 Z3178 46)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4006,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1571,(R u48 Z2390 48),Z3432⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3658,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z4137,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1784,(R u56 Z2659 56)⟩,⟨⟨Z481,Z3858,Z481,Z481⟩,(R Z1291 u58 58),(R u70 Z1935 70),(R u56 Z2811 56)⟩,⟨⟨(R u6 Z641 6),Z3944,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1468,(R u105 Z2198 105),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩,⟨⟨Z850,Z4027,Z850,Z850⟩,(R u32 Z1595 32),(R Z2431 u112 112),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z919 u20 20),Z4068,(R Z919 u20 20),(R Z919 u20 20)⟩,(R u65 Z1679 65),Z2548⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3735,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1100 70),Z1832,(R Z2722 u61 61)⟩,⟨⟨Z526,Z3884,Z526,Z526⟩,(R Z1345 u59 59),(R u71 Z1997 71),(R Z2856 u120 120)⟩,⟨⟨(R u7 Z697 7),Z3970,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1506,(R u46 Z2278 46),Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3609,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z985 84),Z4089,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1725,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3784,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u71 Z1142 71),Z1860,(R u56 Z2756 56)⟩,⟨⟨Z574,Z3910,Z574,Z574⟩,(R u32 Z1387 32),(R (R Z2062 u112 112) u120 120),Z3052⟩,⟨⟨(R u71 Z732 71),Z3992,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1537 32),(R u48 (R u46 Z2345 46) 48),Z3386⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3633,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,Z4121,Z1022,Z1022⟩,Z1754,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z457,Z3827,Z457,Z457⟩,(R u57 Z1225 57),(R Z1903 u69 69),Z2796⟩,⟨⟨Z610,Z3930,Z610,Z610⟩,Z1428,(R u105 Z2147 105),Z3211⟩,⟨⟨(R u1 Z800 1),Z4012,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1576,Z2395,Z3437⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3665,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4148,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1795,Z2676⟩,⟨⟨Z490,Z3862,Z490,Z490⟩,(R Z1295 u58 58),(R u70 Z1947 70),(R u56 Z2815 56)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3950,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R (R Z1480 u89 89) u125 125),Z2214,Z3317⟩,⟨⟨(R Z866 u20 20),Z4048,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u32 Z1604 32),(R u48 (R u46 Z2439 46) 48),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3521,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z4054,Z878,Z878⟩,(R (R u32 Z1613 32) u64 64),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z309 71),Z3710,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),Z4155,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1803,Z2687⟩,⟨⟨Z500,Z3873,Z500,Z500⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1967 7),Z2832⟩,⟨⟨(R u70 Z664 70),Z3957,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1485 32),Z2258,Z3322⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3578,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z928 84),Z4075,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1699,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z370 1),Z3760,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),Z1839,Z2729⟩,⟨⟨Z533,Z3897,Z533,Z533⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2004 71),(R u56 Z2869 56)⟩,⟨⟨(R u7 Z706 7),Z3977,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1517,(R (R Z2326 u110 110) u125 125),Z3355⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3615,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z993 84),Z4107,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1736,Z2607⟩,⟨⟨Z428,Z3792,Z428,Z428⟩,(R u71 Z1152 71),(R Z1876 u5 5),Z2762⟩,⟨⟨Z579,Z3917,Z579,Z579⟩,(R u84 Z1403 84),(R u121 (R u105 Z2100 105) 121),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3997,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1543 32),(R u48 Z2383 48),Z3413⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3645,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1035,Z4127,Z1035,Z1035⟩,Z1768,(R u56 Z2648 56)⟩,⟨⟨Z468,Z3833,Z468,Z468⟩,(R u57 Z1234 57),(R u46 (R u6 Z1914 6) 46),(R Z2803 u120 120)⟩,⟨⟨Z622,Z3937,Z622,Z622⟩,(R Z1450 u61 61),Z2188,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z811 1),Z4018,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1583 u96 96),Z2420,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z886 84),Z4060,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u1 Z1650 1),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z313 71),Z3716,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4160,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1821 u44 44),(R Z2694 u120 120)⟩,⟨⟨Z510,Z3877,Z510,Z510⟩,Z1325,(R u7 Z1977 7),Z2846⟩,⟨⟨(R u70 Z676 70),Z3961,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1491,Z2265,Z3326⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3591,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z935,Z4080,Z935,Z935⟩,Z1707,Z2579⟩,⟨⟨(R u1 Z382 1),Z3764,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1124 7),Z1846,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z552 u44 44),Z3901,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1375,(R u48 Z2016 48),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3983,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1529 u96 96),(R u48 (R u46 Z2333 46) 48),Z3375⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3619,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z1001 84),Z4112,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1744,(R Z2616 u59 59)⟩,⟨⟨Z437,Z3806,Z437,Z437⟩,Z1158,Z1884,(R u56 Z2768 56)⟩,⟨⟨Z590,Z3921,Z590,Z590⟩,(R u84 Z1410 84),(R u121 (R u105 Z2107 105) 121),Z3098⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4003,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1550,(R u48 Z2387 48),Z3424⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3653,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z4133,Z1043,Z1043⟩,Z1775,(R u56 Z2653 56)⟩,⟨⟨Z477,Z3840,Z477,Z477⟩,Z1275,(R u46 (R u6 Z1923 6) 46),(R u56 Z2808 56)⟩,⟨⟨(R Z632 u69 69),Z3941,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1454 u61 61),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3257⟩,⟨⟨(R u65 Z830 65),Z4023,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1590 32),Z2427,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z4065,Z911,Z911⟩,(R u65 Z1670 65),Z2541⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3722,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z4167,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1827,Z2712⟩,⟨⟨Z522,Z3881,Z522,Z522⟩,Z1336,(R u71 Z1991 71),(R Z2853 u120 120)⟩,⟨⟨(R u7 Z691 7),Z3967,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1496 32),(R Z2272 u112 112),Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3598,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,Z4085,Z950,Z950⟩,Z1718,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z399 65),Z3780,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),Z1850,Z2753⟩,⟨⟨Z560,Z3907,Z560,Z560⟩,(R u32 Z1381 32),(R u56 (R u48 Z2025 48) 56),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3987,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,(R u48 (R u46 Z2341 46) 48),Z3382⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3627,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1006,Z4117,Z1006,Z1006⟩,Z1749,Z2626⟩,⟨⟨Z446,Z3823,Z446,Z446⟩,(R (R Z1213 u96 96) u120 120),Z1895,Z2786⟩,⟨⟨(R Z602 u5 5),Z3927,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1417,(R u46 Z2135 46),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z792,Z4009,Z792,Z792⟩,Z1572,(R u48 Z2392 48),Z3433⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3660,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),Z4138,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1786,Z2661⟩,⟨⟨Z484,Z3859,Z484,Z484⟩,(R Z1292 u58 58),(R u70 Z1938 70),(R u56 Z2812 56)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3947,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2200 105),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z852,Z4029,Z852,Z852⟩,(R u32 Z1598 32),(R Z2432 u112 112),Z3496⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3572,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z921 u20 20),Z4070,(R Z921 u20 20),(R Z921 u20 20)⟩,(R u105 (R u65 Z1681 65) 105),Z2551⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3749,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1102 70),Z1833,Z2723⟩,⟨⟨Z527,Z3885,Z527,Z527⟩,(R Z1346 u59 59),(R u71 Z1999 71),(R Z2857 u120 120)⟩,⟨⟨(R u7 Z700 7),Z3973,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1512,(R (R Z2302 u41 41) u61 61),Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3610,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z986 84),Z4102,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1727,(R Z2593 u122 122)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3786,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u71 Z1144 71),Z1866,(R u56 Z2757 56)⟩,⟨⟨Z575,Z3911,Z575,Z575⟩,(R u32 Z1388 32),(R (R Z2063 u112 112) u120 120),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z735,Z3993,Z735,Z735⟩,(R u32 Z1538 32),(R u46 Z2346 46),Z3388⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3639,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z4122,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1757,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z459,Z3828,Z459,Z459⟩,(R u57 Z1226 57),(R Z1904 u69 69),Z2797⟩,⟨⟨Z612,Z3933,Z612,Z612⟩,Z1429,(R u105 Z2152 105),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4013,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1578,Z2396,Z3439⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3670,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z4150,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1796,(R u84 Z2677 84)⟩,⟨⟨Z493,Z3863,Z493,Z493⟩,Z1307,(R u70 Z1950 70),Z2817⟩,⟨⟨(R u6 Z650 6),Z3951,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,(R Z2221 u123 123),Z3318⟩,⟨⟨(R Z868 u20 20),Z4049,(R Z868 u20 20),(R Z868 u20 20)⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2444 48),Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
