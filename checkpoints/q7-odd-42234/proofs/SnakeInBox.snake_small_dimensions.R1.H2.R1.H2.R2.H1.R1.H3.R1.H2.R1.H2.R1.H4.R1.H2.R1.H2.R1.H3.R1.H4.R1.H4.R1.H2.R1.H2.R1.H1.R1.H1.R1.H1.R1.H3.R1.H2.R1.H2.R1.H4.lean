import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8389615707) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 15301910628) (lf 11611185315) (lf 11611185315)) (lf 8523341871) (lf 123710025195727)) (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (node (lf 4094009387) (lf 15436226662) (lf 4094009387) (lf 4094009387)) (lf 56630687883331) (lf 61029942616103)) (node (node (lf 47832446984211) (lf 3473717) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550856883) (lf 125358553464916) (lf 12550856883) (lf 12550856883)) (lf 6375989319) (lf 1941613)) (node (node (lf 1548445) (lf 3457383) (lf 1548445) (lf 1548445)) (lf 12416622745) (lf 8120885333) (lf 9372022478413690945710))) (node (node (node (lf 1597603) (lf 2089087) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 10201653272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1144019321196298398) (lf 141302345490641)) (node (node (lf 1712273) (lf 3293455) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 119856968712216) (lf 15906349229) (lf 15906349229)) (lf 15637979273) (lf 135805726941383)) (node (node (lf 3825410071) (lf 3375425) (lf 3825410071) (lf 3825410071)) (node (lf 11363464594523139899412) (lf 123159932829786) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 62127843434573) (lf 130307900350637)) (node (node (lf 14966595743) (lf 3473779) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 14967070931) (lf 141303419363561))) (node (node (node (lf 1237127) (lf 1153061708850118878) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 15301927012) (lf 12416508041) (lf 12416508041)) (lf 6644342851) (lf 15369789603)) (node (node (lf 12013723795) (lf 3277083) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 126455917625396) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 136904835916005)) (node (node (lf 50031738724379) (lf 3342667) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835947542) (lf 15705342052) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5704933443) (lf 1957999)) (node (node (lf 123705863954589) (lf 3441021) (lf 123705863954589) (lf 123705863954589)) (lf 33539064504349) (lf 16980336845) (lf 811091))) (node (node (node (lf 1679505) (lf 1157564759124410592) (lf 1679505) (lf 1679505)) (node (lf 1342097980676988962) (lf 12080783412) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 55531042021443) (lf 13134550210374361710628)) (node (node (lf 99516071190675) (lf 3309863) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080961229026328720) (lf 138550679928886) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1679563) (lf 16712081641)) (node (node (lf 1286173) (lf 3440987) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 139654083887216) (lf 1515577) (lf 1515577)) (lf 1531270608053633044) (lf 132507192058063)) (node (node (lf 87650737709102135901454371) (lf 10201636888) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021021) (lf 53332690034775) (lf 16577781943)))) (node (node (node (node (lf 286739) (lf 8255135803) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 1917061) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 140202833862815)) (node (node (lf 1695879) (lf 3211529) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 16107315312) (lf 4094009381) (lf 4094009381)) (lf 15503777987) (lf 56631493189671)) (node (node (lf 87421443301523) (lf 3408183) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824083) (lf 136353669906516) (lf 12550824083) (lf 12550824083)) (lf 14027448523) (lf 68727060930637)) (node (node (lf 4228128799) (lf 3342701) (lf 4228128799) (lf 4228128799)) (lf 1116994424628740248) (lf 8120885273) (lf 62129856716849))) (node (node (node (lf 172037) (lf 1720444884026638398) (lf 172037) (lf 172037)) (node (lf 12282355879) (lf 12214919222) (lf 12282355879) (lf 12282355879)) (lf 4228358193) (lf 17248821409)) (node (node (lf 3422724115) (lf 3522835) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 15704719384) (lf 3288719399) (lf 3288719399)) (lf 127556637982856) (lf 9076870068535266394278)) (node (node (lf 101715094462601) (lf 3547567) (lf 101715094462601) (lf 101715094462601)) (node (lf 103915996881045) (lf 131956025983066) (lf 103915996881045) (lf 103915996881045)) (lf 12396716465226540220432) (lf 132507057823949)) (node (node (lf 12819095703) (lf 3375481) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 14698569883) (lf 141303419347121))) (node (node (node (lf 1188959098322862084) (lf 1148553160883421374) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637815461) (lf 1917063) (lf 15637815461) (lf 15637815461)) (lf 13356277955) (lf 15772442819)) (node (node (lf 7748434236364146507923) (lf 3211553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 138550545711156) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 16175145191)) (node (node (lf 10404368998033204142098) (lf 3211601) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015777091763) (lf 139653278580836) (lf 105015777091763) (lf 105015777091763)) (lf 5839151123) (lf 69826572574799)) (node (node (lf 1008894837821505680) (lf 3359103) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4094074925) (lf 15101239453) (lf 2023651))) (node (node (node (lf 1417373) (lf 3162371) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 12483436602) (lf 129204361732267) (lf 129204361732267)) (lf 14295802051) (lf 128108474425509)) (node (node (lf 99516339658901) (lf 3244331) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 119859250413626) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 131407546245291)) (node (node (lf 2214830101) (lf 3375457) (lf 2214830101) (lf 2214830101)) (lf 3825655833) (lf 117112082825364) (lf 140203773485287)) (node (node (lf 11476983971) (lf 12214902838) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913260) (lf 53332690001999) (lf 206716307046456)))) (node (node (node (node (lf 1204357) (lf 1711436586065690684) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 16644087928) (lf 15369412773) (lf 15369412773)) (lf 105015911309471) (lf 1144037465621381278)) (node (node (lf 927837191354318982) (lf 3244301) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 16912621692) (lf 11611234469) (lf 11611234469)) (lf 14027382981) (lf 13208337187768711561254)) (node (node (lf 711652314142883974) (lf 3522871) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339638579237) (lf 15033172054) (lf 31339638579237) (lf 31339638579237)) (lf 13893198023) (lf 13429734148748914294828)) (node (node (lf 6375596059) (lf 3375473) (lf 6375596059) (lf 6375596059)) (lf 94902964506261946789871642) (lf 8120967193) (lf 13577312605488510992464))) (node (node (node (lf 1220741) (lf 141304358953151) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 14228185172) (lf 127005338427555) (lf 127005338427555)) (lf 1441185969646010400) (lf 6913040483)) (node (node (lf 3422773267) (lf 3162391) (lf 3422773267) (lf 3422773267)) (node (lf 4228243499) (lf 139648178307096) (lf 4228243499) (lf 4228243499)) (lf 50033081294923) (lf 9076870067985174806694)) (node (node (lf 828750302635278484) (lf 3490115) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 846776247694688404) (lf 125359358771296) (lf 846776247694688404) (lf 846776247694688404)) (lf 132506252353743) (lf 139104127590605)) (node (node (lf 1318945) (lf 3473785) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 999919527894007962) (lf 9445818464107210014896))) (node (node (node (lf 630801) (lf 141304358969585) (lf 630801) (lf 630801)) (node (lf 15637881009) (lf 16644104312) (lf 15637881009) (lf 15637881009)) (lf 13624729795) (lf 59930430972003)) (node (node (lf 46731190509587) (lf 3178789) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 12214517814) (lf 1450033) (lf 1450033)) (lf 5167996997) (lf 1908967)) (node (node (lf 120409073885339) (lf 3424597) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841239) (lf 138553901154406) (lf 105015642841239) (lf 105015642841239)) (lf 14295916739) (lf 13503521126143398363182)) (node (node (lf 2617548835) (lf 3473791) (lf 2617548835) (lf 2617548835)) (lf 8389107741) (lf 16980287645) (lf 1859763))) (node (node (node (lf 253969) (lf 3227907) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 1187926) (lf 102816082649251) (lf 102816082649251)) (lf 125908377182403) (lf 1062977070778040516)) (node (node (lf 6641530511650192507012) (lf 3211569) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691405331) (lf 15704997946) (lf 3691405331) (lf 3691405331)) (lf 1695823) (lf 131407411962027)) (node (node (lf 10805813403) (lf 3539297) (lf 10805813403) (lf 10805813403)) (lf 8120639513) (lf 6376054855) (lf 140203773485231)) (node (node (lf 15235113123) (lf 14228168788) (lf 15235113123) (lf 15235113123)) (lf 1564735) (lf 52232909938767) (lf 141303956185273)))) (node (node (node (node (lf 1335431) (lf 17249050861) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 17046741118) (lf 56628003266595) (lf 56628003266595)) (lf 140200551833775) (lf 6510338081)) (node (node (lf 663569) (lf 3162383) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 100065759117336) (lf 12685025453) (lf 12685025453)) (lf 14027382921) (lf 131407277777095)) (node (node (lf 1253401) (lf 3440955) (lf 1253401) (lf 1253401)) (node (lf 33538661720085) (lf 16107044950) (lf 33538661720085) (lf 33538661720085)) (lf 16040714439) (lf 132507057873101)) (node (node (lf 86441664369572614550798358) (lf 3482023) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178115550791936065562) (lf 12765570287405265141786) (lf 13577312604388730732592))) (node (node (node (lf 188423) (lf 140204310388959) (lf 188423) (lf 188423)) (node (lf 11879637157) (lf 14630838362) (lf 11879637157) (lf 11879637157)) (lf 1597507) (lf 6913024035)) (node (node (lf 10403094675) (lf 3490073) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 12080300084) (lf 7449600047) (lf 7449600047)) (lf 113813212455107) (lf 66528037642343)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (node (lf 34638441930775) (lf 136354475212896) (lf 34638441930775) (lf 34638441930775)) (lf 8855446076609906966672) (lf 8855504637150434525356)) (node (node (lf 2214830105) (lf 3219847) (lf 2214830105) (lf 2214830105)) (lf 1548349) (lf 15101288605) (lf 9445818463007429755056))) (node (node (node (lf 630829) (lf 141304224751841) (lf 630829) (lf 630829)) (node (lf 1044936279761125512) (lf 17046757502) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 15235375299) (lf 59930430971941)) (node (node (lf 46732801187861) (lf 3162407) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 126456051843126) (lf 11879702701) (lf 11879702701)) (lf 7315497029) (lf 16712016101)) (node (node (lf 120409073868947) (lf 3473751) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925142) (lf 16913350780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 981901281160872082) (lf 140203907735787)) (node (node (lf 2886000675) (lf 1105925) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 1135030266031079580) (lf 16712130791))) (node (node (node (lf 385055) (lf 3326211) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 15033573472) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377247941) (lf 1062977070777794724)) (node (node (lf 1237015) (lf 3277107) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 139650460008506) (lf 12282405043) (lf 12282405043)) (lf 7449747535) (lf 1071986469458690218)) (node (node (lf 10805813397) (lf 3457381) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 52232641470487) (lf 9372026984762366017710)) (node (node (lf 55528894275619) (lf 14630821978) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 69825364451359) (lf 136905708339384))))) (node (node (node (node (node (lf 155655) (lf 8389615675) (lf 155655) (lf 155655)) (node (lf 12148056227) (lf 15435874309) (lf 12148056227) (lf 12148056227)) (lf 8523341855) (lf 140202833862875)) (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 1916945) (lf 3288703013) (lf 3288703013)) (lf 56630687948871) (lf 57731273252903)) (node (node (lf 47832447049751) (lf 3506485) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 126458065109076) (lf 12282388643) (lf 12282388643)) (lf 7449731143) (lf 68727060930661)) (node (node (lf 1302559) (lf 3506535) (lf 1302559) (lf 1302559)) (lf 16711622837) (lf 5839167513) (lf 1974385))) (node (node (node (lf 873787397950718084) (lf 1720444884832075870) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 12080021511) (lf 11745419427) (lf 11745419427)) (lf 1144019321196232862) (lf 141302345490593)) (node (node (lf 1204243) (lf 3326223) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 123155503644696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127557309087940) (lf 135805726941351)) (node (node (lf 2214797333) (lf 3408193) (lf 2214797333) (lf 2214797333)) (node (lf 11363464596172608667668) (lf 125358956118106) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 62128917192783) (lf 139104127639757)) (node (node (lf 10671579287) (lf 3506547) (lf 10671579287) (lf 10671579287)) (lf 103916399648939) (lf 14967070923) (lf 141303419363537))) (node (node (node (lf 1368199) (lf 1153061708850118846) (lf 1368199) (lf 1368199)) (node (lf 15637880999) (lf 15435874311) (lf 15637880999) (lf 15637880999)) (lf 5570617411) (lf 15772475619)) (node (node (lf 14161207443) (lf 3522845) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 15704948788) (lf 11745452199) (lf 11745452199)) (lf 120410416439491) (lf 15638257893)) (node (node (lf 50031738740763) (lf 3391821) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437233557518980268054) (lf 131956697071716) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5704933395) (lf 69826572574823)) (node (node (lf 123705863954585) (lf 3473789) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860085) (lf 16980336797) (lf 811059))) (node (node (node (lf 1286277) (lf 1157564759124345056) (lf 1286277) (lf 1286277)) (node (lf 1342104577880981547) (lf 12214255633) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 55531042086981) (lf 13134568224772871192612)) (node (node (lf 117108257235091) (lf 3326247) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 139650191573046) (lf 1466419) (lf 1466419)) (lf 15906480331) (lf 1974505)) (node (node (lf 2214830107) (lf 3490139) (lf 2214830107) (lf 2214830107)) (node (lf 3825655861) (lf 138555109113976) (lf 3825655861) (lf 3825655861)) (lf 14295916741) (lf 132507192058031)) (node (node (lf 11208532131) (lf 12080021509) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 53332690034767) (lf 1144050661371723958)))) (node (node (node (node (lf 548883) (lf 2072701) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 16107044869) (lf 125906229436579) (lf 125906229436579)) (lf 69823216672815) (lf 140202699612367)) (node (node (lf 1433759) (lf 3227913) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 16643981329) (lf 7315234853) (lf 7315234853)) (lf 15503843527) (lf 13208364209916567371846)) (node (node (lf 100615582834835) (lf 3424567) (lf 100615582834835) (lf 100615582834835)) (node (lf 6863008549520194945170) (lf 138552693194836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14027448519) (lf 68727060930605)) (node (node (lf 6375612447) (lf 3285391) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 8120967253) (lf 62129722695761))) (node (node (node (lf 303109) (lf 14093884496544365527102) (lf 303109) (lf 303109)) (node (lf 15503581351) (lf 12482723847) (lf 15503581351) (lf 15503581351)) (lf 4228325425) (lf 141302345375905)) (node (node (lf 5570207763) (lf 3178773) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 131951596797976) (lf 4228259887) (lf 4228259887)) (lf 127557309087880) (lf 8781695141208057757862)) (node (node (lf 101715094446217) (lf 3359043) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163571364) (lf 136354072559706) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027448525) (lf 132507057823917)) (node (node (lf 14966579351) (lf 3408249) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 14698504347) (lf 132507057660081))) (node (node (node (lf 1253513) (lf 141304359002361) (lf 1253513) (lf 1253513)) (node (lf 12416491657) (lf 16107044871) (lf 12416491657) (lf 12416491657)) (lf 13624713411) (lf 15772442787)) (node (node (lf 1220629) (lf 3244321) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 139650057355316) (lf 16040452263) (lf 16040452263)) (lf 981897982156300482) (lf 16175145191)) (node (node (lf 102815008792731) (lf 3342673) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107957927) (lf 15705358438) (lf 101717107957927) (lf 101717107957927)) (lf 6107586627) (lf 69826572574767)) (node (node (lf 1008894837821472912) (lf 3383707) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4094074909) (lf 16980385997) (lf 2023635))) (node (node (node (lf 1679517) (lf 3187075) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 14227767313) (lf 102815948431523) (lf 102815948431523)) (lf 15369543875) (lf 130307766132933)) (node (node (lf 117108525703317) (lf 3260715) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 123157785346106) (lf 3557187603) (lf 3557187603)) (lf 1679557) (lf 130307900334251)) (node (node (lf 4093911069) (lf 3408225) (lf 4093911069) (lf 4093911069)) (lf 8120639543) (lf 6376054867) (lf 131407411994831)) (node (node (lf 12013854883) (lf 12482723845) (lf 12013854883) (lf 12013854883)) (lf 1135011022429913244) (lf 69825498701911) (lf 141303956300009)))) (node (node (node (node (lf 1335429) (lf 208915598884924) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 16912449541) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866551) (lf 1144036915530023070)) (node (node (lf 139273) (lf 3260685) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 17046683665) (lf 12684992683) (lf 12684992683)) (lf 15637995717) (lf 13208364209916567142438)) (node (node (lf 819738705199775878) (lf 3178809) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 33538661834789) (lf 15301640278) (lf 33538661834789) (lf 33538661834789)) (lf 14966972619) (lf 13429788193594314162220)) (node (node (lf 4228112407) (lf 3408241) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550665770) (lf 1794139) (lf 13577312605488510992432))) (node (node (node (lf 1351813) (lf 141304358887647) (lf 1351813) (lf 1351813)) (node (lf 127005875298467) (lf 704519) (lf 127005875298467) (lf 127005875298467)) (lf 1441185969645944864) (lf 6778806339)) (node (node (lf 5570256915) (lf 3211543) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 100067638165556) (lf 7449468971) (lf 7449468971)) (lf 50032947060803) (lf 1908841)) (node (node (lf 828746454143238280) (lf 3178821) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 846777897163456660) (lf 126458870415456) (lf 846777897163456660) (lf 846777897163456660)) (lf 15101206733) (lf 139104127590573)) (node (node (lf 2214846493) (lf 3506553) (lf 2214846493) (lf 2214846493)) (lf 855787295844155546) (lf 15101288661) (lf 8892402629997261095088))) (node (node (node (lf 368645) (lf 141304358969569) (lf 368645) (lf 368645)) (node (lf 828759099600830600) (lf 16912449543) (lf 828759099600830600) (lf 828759099600830600)) (lf 14161600707) (lf 57731139264549)) (node (node (lf 46732801122323) (lf 3195173) (lf 46732801122323) (lf 46732801122323)) (node (lf 7583703087) (lf 119858981978166) (lf 7583703087) (lf 7583703087)) (lf 7315497035) (lf 136905372803301)) (node (node (lf 102815008776339) (lf 3359063) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 139653412798566) (lf 105015642742935) (lf 105015642742935)) (lf 14295916691) (lf 13503584177088541343790)) (node (node (lf 2885984291) (lf 3506559) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 1135030266031145164) (lf 1728691))) (node (node (node (lf 385041) (lf 3260675) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 14630469649) (lf 129204361715875) (lf 129204361715875)) (lf 14295867589) (lf 1062977070778040484)) (node (node (lf 7822122132367603810436) (lf 3244337) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959840803) (lf 131953878499386) (lf 3959840803) (lf 3959840803)) (lf 5436465227) (lf 131407411765419)) (node (node (lf 10537361557) (lf 3375461) (lf 10537361557) (lf 10537361557)) (lf 11511308765289750364184) (lf 6376054807) (lf 140203773452495)) (node (node (lf 8338730055520019054755) (lf 704517) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228341815) (lf 69825364451415) (lf 140754200477928)))) (node (node (node (node (lf 1597575) (lf 17249050813) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 139271) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833759) (lf 53332689952801)) (node (node (lf 1187977) (lf 3211535) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 102264782405656) (lf 15906250925) (lf 15906250925)) (lf 15637995657) (lf 131407277777063)) (node (node (lf 18143619768341) (lf 3522875) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464596172608782372) (lf 16643981398) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040845519) (lf 132507057873069)) (node (node (lf 10805829787) (lf 3359091) (lf 10805829787) (lf 10805829787)) (lf 94905178124557991190806554) (lf 12765696389844703002650) (lf 132507192107241))) (node (node (node (lf 319495) (lf 140204310388927) (lf 319495) (lf 319495)) (node (lf 12416508069) (lf 15033171975) (lf 12416508069) (lf 12416508069)) (lf 4765294659) (lf 15504023779)) (node (node (lf 12013707411) (lf 3162395) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 119858847760436) (lf 11879702699) (lf 11879702699)) (lf 120410416455883) (lf 66528037642341)) (node (node (lf 50029859676187) (lf 3342663) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638307581975) (lf 138553498501216) (lf 34638307581975) (lf 34638307581975)) (lf 1728595) (lf 9298240007368015970476)) (node (node (lf 6509830173) (lf 3375485) (lf 6509830173) (lf 6509830173)) (lf 4094124085) (lf 14698586317) (lf 1007715))) (node (node (node (lf 9887797121271134814212) (lf 141304224686305) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044936280432230536) (lf 10200743953) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 8338874188302428700867) (lf 57731139018789)) (node (node (lf 83417800140907063963435012) (lf 3211559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 15704965174) (lf 132503030849709) (lf 132503030849709)) (lf 12249124497688531386436) (lf 16712016101)) (node (node (lf 837756402579759250) (lf 3490135) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076626847213796245654) (lf 17047568510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1744981) (lf 132507192090831)) (node (node (lf 3422871587) (lf 1187845) (lf 3422871587) (lf 3422871587)) (lf 103916399665309) (lf 1135026967093543068) (lf 16712130743))) (node (node (node (lf 647215) (lf 3350935) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 15301640209) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172895966150788) (lf 1892455)) (node (node (lf 30238650343447) (lf 3375413) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550840499) (lf 14227783764) (lf 12550840499) (lf 12550840499)) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 1319069) (lf 3359079) (lf 1319069) (lf 1319069)) (lf 12416639129) (lf 52232641372183) (lf 8855513644349823500462)) (node (node (lf 55528894341157) (lf 15033171973) (lf 55528894341157) (lf 55528894341157)) (lf 4228309039) (lf 69825364418639) (lf 1153058410315186360))))) (node (node (node (node (node (lf 286727) (lf 8523833435) (lf 286727) (lf 286727)) (node (lf 15369281699) (lf 15436128358) (lf 15369281699) (lf 15369281699)) (lf 69823216705591) (lf 123710025195679)) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 1917073) (lf 4094042157) (lf 4094042157)) (lf 12027664488512300269574) (lf 61029808365639)) (node (node (lf 84022336846697872777953286) (lf 3522869) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 15705210964) (lf 12282388627) (lf 12282388627)) (lf 7449862223) (lf 62129722662989)) (node (node (lf 2214846491) (lf 3211625) (lf 2214846491) (lf 2214846491)) (lf 136901614280857) (lf 8120967255) (lf 62129856946225))) (node (node (node (lf 1089541) (lf 1720444884832075838) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 12080701492) (lf 12282290339) (lf 12282290339)) (lf 1144019320927797406) (lf 17248821457)) (node (node (lf 1543675923) (lf 3358995) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 125354526933016) (lf 1433647) (lf 1433647)) (lf 114362498449544) (lf 131407143297191)) (node (node (lf 84626873552489231146975240) (lf 3440961) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101716973740197) (lf 126458467762266) (lf 101716973740197) (lf 101716973740197)) (lf 62128917192781) (lf 139104127639725)) (node (node (lf 12819095707) (lf 3539315) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 14967070875) (lf 141303419363505))) (node (node (node (lf 1630343) (lf 1153061708849987774) (lf 1630343) (lf 1630343)) (node (lf 12416589989) (lf 15436144742) (lf 12416589989) (lf 12416589989)) (lf 6644392003) (lf 15504007363)) (node (node (lf 12013756563) (lf 3522847) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 131953475846196) (lf 12819226795) (lf 12819226795)) (lf 129206509461699) (lf 15638257893)) (node (node (lf 50031738707987) (lf 3490127) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835849238) (lf 136354743648356) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6107619411) (lf 62129856897103)) (node (node (lf 123705863938201) (lf 3506557) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860077) (lf 15101239501) (lf 679987))) (node (node (node (lf 1417349) (lf 1157564758855909600) (lf 1417349) (lf 1417349)) (node (lf 96218878664867) (lf 12215001142) (lf 96218878664867) (lf 96218878664867)) (lf 11953868503918561476612) (lf 13134568226422339960868)) (node (node (lf 99516339626131) (lf 3162411) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 116560715481146) (lf 3691421747) (lf 3691421747)) (lf 14027432133) (lf 2040041)) (node (node (lf 1946378261) (lf 3318163) (lf 1946378261) (lf 1946378261)) (node (lf 31339772813337) (lf 139654620758136) (lf 31339772813337) (lf 31339772813337)) (lf 14295916693) (lf 140203907735759)) (node (node (lf 11476967587) (lf 12080685108) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 69825498701915) (lf 2039929)))) (node (node (node (node (lf 548899) (lf 68727732019261) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 16107217008) (lf 12148121765) (lf 12148121765)) (lf 69823216672799) (lf 140202699612319)) (node (node (lf 1695903) (lf 3178765) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 16644186232) (lf 7315365933) (lf 7315365933)) (lf 127007486173379) (lf 13208364209916567371814)) (node (node (lf 100615985504407) (lf 3473719) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 139652204838996) (lf 1482805) (lf 1482805)) (lf 14966989007) (lf 68726792429645)) (node (node (lf 2080595991) (lf 3309935) (lf 2080595991) (lf 2080595991)) (lf 34638710399027) (lf 6510256153) (lf 62129722695729))) (node (node (node (lf 565253) (lf 141304358953199) (lf 565253) (lf 565253)) (node (lf 15503646887) (lf 12483354682) (lf 15503646887) (lf 15503646887)) (lf 4228325409) (lf 1153045214564843680)) (node (node (lf 1812127763) (lf 3227925) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 136349643374616) (lf 7449485359) (lf 7449485359)) (lf 127557309071496) (lf 9076843046387410583718)) (node (node (lf 101715631349897) (lf 3391811) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163571348) (lf 138553095848026) (lf 846777897163571348) (lf 846777897163571348)) (lf 15101206735) (lf 139104396091597)) (node (node (lf 14966841503) (lf 3424633) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 122610245066907) (lf 141303419117745))) (node (node (node (lf 237585) (lf 141304359002353) (lf 237585) (lf 237585)) (node (lf 15637880997) (lf 16107233392) (lf 15637880997) (lf 15637880997)) (lf 14161584323) (lf 8634112179769926238370)) (node (node (lf 29138736029715) (lf 3277089) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 102266795671606) (lf 16040583343) (lf 16040583343)) (lf 1053955576194228418) (lf 16712016103)) (node (node (lf 120407194837147) (lf 3375445) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091751) (lf 131956831289446) (lf 105015777091751) (lf 105015777091751)) (lf 6107586579) (lf 69826438291535)) (node (node (lf 1008894837687255184) (lf 3408255) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8389107765) (lf 16980385949) (lf 2023603))) (node (node (node (lf 1679533) (lf 3195139) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 14228267092) (lf 129204227498147) (lf 129204227498147)) (lf 117111747289283) (lf 128108474179749)) (node (node (lf 117110136316053) (lf 3309867) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 125356808634426) (lf 3959873587) (lf 3959873587)) (lf 15906480325) (lf 130307900137643)) (node (node (lf 4093878293) (lf 3490145) (lf 4093878293) (lf 4093878293)) (lf 3825639449) (lf 5839151175) (lf 131407411994799)) (node (node (lf 15235080355) (lf 12483338298) (lf 15235080355) (lf 15235080355)) (lf 1135011022429847708) (lf 69825498701903) (lf 141303956299961)))) (node (node (node (node (lf 1597573) (lf 1711436586065690684) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 16912523388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866543) (lf 1843297)) (node (node (lf 270353) (lf 3293453) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 17046839422) (lf 15906218155) (lf 15906218155)) (lf 13356277897) (lf 13208364209366475784230)) (node (node (lf 819742003801809030) (lf 3359035) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 33538661834773) (lf 15435874390) (lf 33538661834773) (lf 33538661834773)) (lf 16040714443) (lf 132507057873125)) (node (node (lf 6375596055) (lf 3441009) (lf 6375596055) (lf 6375596055)) (lf 94905178124558541550665754) (lf 52232909905947) (lf 13577312605488510795824))) (node (node (node (lf 1613957) (lf 141304358887615) (lf 1613957) (lf 1613957)) (node (lf 127005875364007) (lf 1106006) (lf 127005875364007) (lf 127005875364007)) (lf 1441185969377509408) (lf 6778806307)) (node (node (lf 82814444134824463330082835) (lf 3227927) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (lf 1486230763086635074) (lf 62129454243941)) (node (node (lf 828750302635278472) (lf 3293509) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1499191) (lf 15705309280) (lf 1499191) (lf 1499191)) (lf 16174948557) (lf 9298240007368016167116)) (node (node (lf 2214846489) (lf 3539321) (lf 2214846489) (lf 2214846489)) (lf 846779546229620890) (lf 15101288653) (lf 9445818464107209818288))) (node (node (node (lf 368669) (lf 141304358904033) (lf 368669) (lf 368669)) (node (lf 1044936280432230564) (lf 16912539772) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 15235342531) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3227941) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583703085) (lf 123157516910646) (lf 7583703085) (lf 7583703085)) (lf 5436448837) (lf 16175145189)) (node (node (lf 120407194820755) (lf 3408215) (lf 120407194820755) (lf 120407194820755)) (node (lf 7010591510958326464662) (lf 16108044400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14698569923) (lf 13503584176538181550126)) (node (node (lf 3422855203) (lf 3539327) (lf 3422855203) (lf 3422855203)) (lf 68723570810909) (lf 1008926177527169180) (lf 135255098540210))) (node (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 14630920282) (lf 129205167055019) (lf 129205167055019)) (lf 15369609413) (lf 1044961022799544484)) (node (node (lf 7822230220957683957892) (lf 3309873) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840787) (lf 136351925076026) (lf 3959840787) (lf 3959840787)) (lf 5436465223) (lf 129207851638955)) (node (node (lf 12684861595) (lf 3391845) (lf 12684861595) (lf 12684861595)) (lf 12416639157) (lf 5839052823) (lf 140203773452463)) (node (node (lf 1351717) (lf 1089622) (lf 1351717) (lf 1351717)) (lf 4228341807) (lf 52232909938719) (lf 1153058410315186360)))) (node (node (node (node (lf 1335443) (lf 16980484285) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 1187975) (lf 56628540203047) (lf 56628540203047)) (lf 860289795624386718) (lf 1585320401457250336)) (node (node (lf 1319057) (lf 3244303) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 116558433779736) (lf 12684992677) (lf 12684992677)) (lf 15638077637) (lf 131407143526599)) (node (node (lf 1677910037) (lf 3277117) (lf 1677910037) (lf 1677910037)) (node (lf 11363464596172608782356) (lf 16912449622) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8781650092566125297862) (lf 139104127639781)) (node (node (lf 10805829783) (lf 3391859) (lf 10805829783) (lf 10805829783)) (lf 105016045559987) (lf 12765696389844702937114) (lf 141303419363565))) (node (node (node (lf 581639) (lf 140204310257855) (lf 581639) (lf 581639)) (node (lf 12416589991) (lf 15033491552) (lf 12416589991) (lf 12416589991)) (lf 5033730115) (lf 15772459235)) (node (node (lf 14161191059) (lf 3195163) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 123157382692916) (lf 11879702695) (lf 11879702695)) (lf 129206509478091) (lf 1621357445551800420)) (node (node (lf 32437539397651) (lf 3162443) (lf 32437539397651) (lf 32437539397651)) (node (lf 93694038668630720082395158) (lf 139653010145376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 5839167571) (lf 9298226494919463764140)) (node (node (lf 6509830169) (lf 3391869) (lf 6509830169) (lf 6509830169)) (lf 4094124077) (lf 16980336853) (lf 1007699))) (node (node (node (lf 1286289) (lf 141303956250849) (lf 1286289) (lf 1286289)) (node (lf 1044936280432214152) (lf 10201735192) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1613893) (lf 13134568226422340206660)) (node (node (lf 83418980732527781374738436) (lf 3227943) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686383) (lf 131953610063926) (lf 16174686383) (lf 16174686383)) (lf 14027432139) (lf 1908965)) (node (node (lf 981871590655615122) (lf 3359067) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076653869361651826838) (lf 136355548954736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5704933445) (lf 132507192090799)) (node (node (lf 6644097059) (lf 1187973) (lf 6644097059) (lf 6644097059)) (lf 139100906021045) (lf 1135030265628426396) (lf 17114783975))) (node (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 15302008932) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 57731273482279)) (node (node (lf 47830836387863) (lf 3391797) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 119860995244116) (lf 12148170915) (lf 12148170915)) (lf 6375989323) (lf 1062978719843958954)) (node (node (lf 12684861589) (lf 3408231) (lf 12684861589) (lf 12684861589)) (lf 16711622839) (lf 12617996332616565440534) (lf 9372026984762365821102)) (node (node (lf 10773132750418740527108) (lf 15033475168) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 4228309023) (lf 69825364418591) (lf 140754200363192))))) (node (node (node (node (node (lf 548871) (lf 8523833403) (lf 548871) (lf 548871)) (node (lf 99517413499043) (lf 1916933) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 140202833862863)) (node (node (lf 1433735) (lf 3178761) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 16107044881) (lf 7315267629) (lf 7315267629)) (lf 13893165251) (lf 61029808365607)) (node (node (lf 84023517438318590189256710) (lf 3359031) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 131955623329876) (lf 12550824099) (lf 12550824099)) (lf 100949364644900102929465414) (lf 62129722662957)) (node (node (lf 2214846487) (lf 3309933) (lf 2214846487) (lf 2214846487)) (lf 16711622809) (lf 6510272537) (lf 62129856913457))) (node (node (node (lf 73733) (lf 1720444884831944766) (lf 73733) (lf 73733)) (node (lf 15503515811) (lf 12214255623) (lf 15503515811) (lf 15503515811)) (lf 9371806279240076607646) (lf 15101206689)) (node (node (lf 1812111379) (lf 3391763) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 126454038577176) (lf 3288719403) (lf 3288719403)) (lf 1044949476048404616) (lf 9076870068535266394310)) (node (node (lf 101715094462613) (lf 3522881) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973625493) (lf 15705260122) (lf 101716973625493) (lf 101716973625493)) (lf 12396644407632502292496) (lf 139104396091621)) (node (node (lf 14966579355) (lf 3252619) (lf 14966579355) (lf 14966579355)) (lf 105015911276715) (lf 14698569931) (lf 141303419347177))) (node (node (node (lf 1122313) (lf 1153061708313116862) (lf 1122313) (lf 1122313)) (node (lf 11879620745) (lf 1916935) (lf 11879620745) (lf 11879620745)) (lf 97322144410151951708749891) (lf 15504007331)) (node (node (lf 14161240211) (lf 3178785) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 136351522422836) (lf 16040452267) (lf 16040452267)) (lf 129207314800843) (lf 136905372803303)) (node (node (lf 10404224882845128286226) (lf 3178833) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579116744491030) (lf 138553766936676) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5839151171) (lf 62129856897071)) (node (node (lf 725166411895472272) (lf 3539325) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570860061) (lf 16980386005) (lf 1666398938913718322))) (node (node (node (lf 1679493) (lf 1157563659344281824) (lf 1679493) (lf 1679493)) (node (lf 102816082665643) (lf 12482723857) (lf 102816082665643) (lf 102816082665643)) (lf 13758931139) (lf 128108474425541)) (node (node (lf 117110136283283) (lf 3195179) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 12482953274) (lf 3959857203) (lf 3959857203)) (lf 1712333) (lf 131407546245323)) (node (node (lf 4093878299) (lf 3342687) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136309) (lf 139654889193596) (lf 66524279136309) (lf 66524279136309)) (lf 14295802005) (lf 140203907735727)) (node (node (lf 12013838499) (lf 12214255621) (lf 12013838499) (lf 12013838499)) (lf 851282596235411612) (lf 53332690034719) (lf 8121032761)))) (node (node (node (node (lf 9518817198302440767492) (lf 208915598884972) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15369347237) (lf 16643981317) (lf 15369347237) (lf 15369347237)) (lf 105015911309487) (lf 1008928926708908190)) (node (node (lf 1695919) (lf 3195149) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 16912449553) (lf 11879686315) (lf 11879686315)) (lf 1035941177349128326) (lf 108202919607636519910162470)) (node (node (lf 100615985488019) (lf 3506487) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538930286643) (lf 14630469718) (lf 33538930286643) (lf 33538930286643)) (lf 16040730831) (lf 68726792429613)) (node (node (lf 4228112411) (lf 3342703) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 8120868889) (lf 62129722499121))) (node (node (node (lf 1122437) (lf 141304358953183) (lf 1122437) (lf 1122437)) (node (lf 100617059360931) (lf 14227767303) (lf 100617059360931) (lf 100617059360931)) (lf 1441185969646010416) (lf 1859683)) (node (node (lf 5570224147) (lf 3277077) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 138548666662936) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 9076870068535266164902)) (node (node (lf 720660063086346376) (lf 3457347) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 828761849185206420) (lf 139652607492186) (lf 828761849185206420) (lf 828761849185206420)) (lf 16174948559) (lf 139104396091565)) (node (node (lf 8191210140627843104918) (lf 3449251) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221098) (lf 122610245001371) (lf 9445818464107210014928))) (node (node (node (lf 368657) (lf 141304359002337) (lf 368657) (lf 368657)) (node (lf 12416589961) (lf 16643981319) (lf 12416589961) (lf 12416589961)) (lf 15235326147) (lf 1876069)) (node (node (lf 29139004465171) (lf 3424547) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 116560447045686) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1679437) (lf 16712016103)) (node (node (lf 102814874558611) (lf 3391829) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091735) (lf 136354877866086) (lf 105015777091735) (lf 105015777091735)) (lf 14698586323) (lf 69826438291503)) (node (node (lf 1335331) (lf 3441023) (lf 1335331) (lf 1335331)) (lf 8389107757) (lf 16980287693) (lf 1859795))) (node (node (node (lf 918828892453732484) (lf 3219847) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167038635) (lf 704529) (lf 129205167038635) (lf 129205167038635)) (lf 125907840311491) (lf 130307497435301)) (node (node (lf 117110136348821) (lf 3178801) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 126456320278586) (lf 3691405347) (lf 3691405347)) (lf 1941709) (lf 131407411962059)) (node (node (lf 10478020867438799962132) (lf 3514795) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 8120639541) (lf 5839151127) (lf 140203773485263)) (node (node (lf 12013887651) (lf 14227767301) (lf 12013887651) (lf 12013887651)) (lf 1135011022027194524) (lf 69825498701855) (lf 136905775456441)))) (node (node (node (node (lf 1204359) (lf 208915598770236) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 17046683653) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 6510338129)) (node (node (lf 401425) (lf 3326221) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 98966247473176) (lf 11879686309) (lf 11879686309)) (lf 15638077639) (lf 135805726957799)) (node (node (lf 819742003734659206) (lf 3391803) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 29140480991253) (lf 1917014) (lf 29140480991253) (lf 29140480991253)) (lf 14966972615) (lf 139104396091627)) (node (node (lf 6375858207) (lf 3457393) (lf 6375858207) (lf 6375858207)) (lf 94905178124558541550600218) (lf 12765696389844703002698) (lf 13577312605488242360368))) (node (node (node (lf 73735) (lf 141304358756543) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 14630469639) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1441184869865881632) (lf 6913024067)) (node (node (lf 10134659219) (lf 3277079) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 116560312827956) (lf 7449468967) (lf 7449468967)) (lf 1486237360290627659) (lf 66527500755045)) (node (node (lf 828750302635262088) (lf 3342661) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 31339772796967) (lf 131956428636256) (lf 31339772796967) (lf 31339772796967)) (lf 16175079633) (lf 9298240007368016167084)) (node (node (lf 6509830175) (lf 3187075) (lf 6509830175) (lf 6509830175)) (lf 855786745484361882) (lf 16980386011) (lf 9445818464106941382832))) (node (node (node (lf 630813) (lf 141304224751857) (lf 630813) (lf 630813)) (node (lf 1044931881714614408) (lf 17046683655) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14161633475) (lf 55531981545509)) (node (node (lf 46732801155093) (lf 3309861) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 125356540198966) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7315529805) (lf 16175145189)) (node (node (lf 120409073901723) (lf 3424599) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925158) (lf 16644915320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14698569875) (lf 132507192090855)) (node (node (lf 6644080675) (lf 57349) (lf 6644080675) (lf 6644080675)) (lf 95509714816837451367415836) (lf 1135030266031145116) (lf 17114800375))) (node (node (node (lf 647175) (lf 3293443) (lf 647175) (lf 647175)) (node (lf 129205167022243) (lf 15033171985) (lf 129205167022243) (lf 129205167022243)) (lf 15369674949) (lf 1062975421309026468)) (node (node (lf 7822230220957885309060) (lf 3162419) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 92484965266054652776169490) (lf 138550948364346) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6376005711) (lf 1071986469458690250)) (node (node (lf 1286299) (lf 3424613) (lf 1286299) (lf 1286299)) (lf 101717107974297) (lf 52232641470535) (lf 9372026984762366017742)) (node (node (lf 55528357404707) (lf 14630469637) (lf 55528357404707) (lf 55528357404707)) (lf 4228341791) (lf 69825364451407) (lf 140754200477880)))) (node (node (node (node (lf 1597587) (lf 140754468831420) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 10200743943) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1144019321196298414) (lf 17248821471)) (node (node (lf 1450129) (lf 3260687) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 10201251864) (lf 15906218149) (lf 15906218149)) (lf 14027366537) (lf 131407143526567)) (node (node (lf 2214797335) (lf 3350935) (lf 2214797335) (lf 2214797335)) (node (lf 11363446580124630417428) (lf 17046683734) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1712209) (lf 130307900350669)) (node (node (lf 12819112095) (lf 3424627) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 12765696388194831515674) (lf 132507192107185))) (node (node (node (lf 1122439) (lf 140203773386943) (lf 1122439) (lf 1122439)) (node (lf 11879637129) (lf 15301640199) (lf 11879637129) (lf 11879637129)) (lf 5570601027) (lf 15369789635)) (node (node (lf 10403111059) (lf 3244315) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 125356405981236) (lf 12819243183) (lf 12819243183)) (lf 129206375243971) (lf 132506789404901)) (node (node (lf 50029725442067) (lf 3244363) (lf 50029725442067) (lf 50029725442067)) (node (lf 11437260579666835947558) (lf 126459138850916) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6107603027) (lf 9298240007367613317292)) (node (node (lf 87046200935750735069642768) (lf 3416479) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8389107771) (lf 14698586269) (lf 1007667))) (node (node (node (lf 1417361) (lf 1157564759124410608) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 12080021521) (lf 1400875) (lf 1400875)) (lf 55530505150531) (lf 13134568226422340206628)) (node (node (lf 86321931657363) (lf 3260711) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686381) (lf 136351656640566) (lf 16174686381) (lf 16174686381)) (lf 13758980293) (lf 16712081641)) (node (node (lf 981886983818403986) (lf 3391835) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653868811560468630) (lf 138554572243056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 5704933397) (lf 140203907735783)) (node (node (lf 3422904355) (lf 10200743941) (lf 3422904355) (lf 3422904355)) (lf 139100906021037) (lf 1826911) (lf 17114783927))) (node (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 15435874321) (lf 3020251173) (lf 3020251173)) (lf 56630151012419) (lf 61029942616135)) (node (node (lf 47832447000599) (lf 3424565) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 123159530176596) (lf 12148170899) (lf 12148170899)) (lf 7449731147) (lf 1071985919098699946)) (node (node (lf 1286293) (lf 3424615) (lf 1286293) (lf 1286293)) (lf 136901614297241) (lf 6510272597) (lf 9372026984762097385646)) (node (node (lf 10773348923200854310916) (lf 15301640197) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8523341879) (lf 105784551419033653416149022) (lf 8523849851))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17444208bdf8fae2da25eecbdb147a29e42cc886f177e16c45908805167a200459d826f0f7e27f437b881f0f921f443218bad109a212c4248b33166e2ce41f8841315aa0dac5c289a9110a241c1a080f9019205fc03785cf16d12f6e51e8a790b3221bc5df85b11642201459e8801167609dc13787bb13fa1d0437886e9176e1d643b48417166e2ccc1d8830105f60c2440f8ad5157a008c4258b3906c61ae45c289a9110a25ec345847d08b613ac03785d116d12f6637587d4977f21bc2cc827504de2efc590880510022cf459d8bdb17b21ba4419881e97b71f44375881f106e0ec25ecc6f710322f641d3883d0fa92f661d887cd10852efe53c8a3d13fa2efc59e87ff16762f5e2e08bb38b8601ba437c59904ea09dc53c8a3d13fa0e945d98b3d10de2cec4008b21114a16c45dfc60d0c160242437cbb3167a16641cf83a3077209dc1378a7913fa0f841ee8bc300de2af45df886e97a321f447e831c90df2f4459b8bd5166621bc3eb884b0faa1bc44214bd58fba2f4e32187d497a321343ac884311371f2437b486f96720dbc1dc87bf0d721fa44d489ab110a21f44bd88fd06360c7443787410dee1f245e8486f8f7629e451e8a77147627ec346868b03a22f443e487df0dee2c4456a8bb70906120410e818300fa173c44d8aff10de034c436800e97a31f54378881b10852efe2678abd14f228f43e587cf0dee1d045db87590ed2060c59b8b33177e173c5e7cb6917931b943f94bc78db619c25e2c3870fed2efe4fe8a3d16221f2c3df87bb14ee28ec4fd884b16722dec35c836f135226ac442887d12f623f4346868b06360c7410b8483090207445df80230146030c007835f10da2b54437821d171d2efe0fa87cf14ee28ec4fd8551089a2bfc33b80d901a62cc45d4c00f03f62ea25d9c59904de29e44fe87ff100a2cec59083e1177922962ab85550045166653c89fd0b3222943e883b517662cf43ff880516762c841f083df177b17040374bb39766166445287d1076a0edc3e78a79147a27f420b8415176e024437d8bc316762004590860b0b612ece2cc88a50fa20ed41db8a79147a27f45d98b3d082e105404884bd098e2ef2452c59914f228f44fe88a5167a2f145db86ff177e0ed41d9830706122f240114bbf947a29e44528b3d178a2edc37f86f90b3227f45e18bbf1676200459084c7012210545dd83b6978b229459e859914f228f44fe841707660edc3e983070612008c5df86fd17862cec4008b210c1a16c25e1c3e117412efe53c89fd099212fc5decb2110022cec1f083df00dd22962cc8a79147a27f43ff880516762c8445284c917660ed45ddc3070612008a5d9c7ff16760f845de48a58dfa170c5d0459994f228f44fe859902ea22940ab8159175a24ac5db8b3d0ffe2ef459d8ba1177524ae37c86ff0542138c03748a58b3205d453c89fd16422f0c4008bb28b3304e43df87bd0f7629e451e89fd14ee28ec4fd88a50146056418480c7029e02e40a98b21075e201440083f1178a2cf459d8413082a2e8456a809117761be427884bd095e190c40f8b3316221754426884b166e2ce41b58b7b13522214483892b12ba0cfc1a0859904360874081857b00fa226c437886d001e111c5dcc45d0ad1229653c8a3d13fa2eb4452815702a22ee40118307075e2f1437c86ff1742131c59d80910ffe2f1a452cbcb1642200459d8805167a2efc59c89fd147a2eb409c87bf0f7a1eec53c8a77147627ec0c1814b082e2e841d78bbb0df21f4c180830705f612bc3a087590ed22b540118abd166e2ccc270843908960d9c35c85d50fd22c444d48885114a25744bd85990d1a1a2c2f8857b0436087403e889b10de21b400780b5179b032c2b44bbf93fa28f45d68bcd0f9a0c1c1d4802317722c845e588051002069c59e8bbf16752ee653c8a3d13fa055c0a88baf09922e8437f8b3b0ffe2ee25e6c9fd147a2eb453c83af034a2f1437c86ff09c62f240118bcb02a2131c0378091053e0b240f94bcb82ee05725e4ca79147a13242628b21012220145e3c41516792f160d28a79147a27f416680910ede145459e8bbb0ffe201459d8b2102a22e825e1cb2110022cec5dd8a7913fa05d41ef84e100dd2f063eb8bbf909621125deca7913fa1ffc4028b3b16420f7c260806e977729e451e89fd0dfa1bec324864b004605640a98b21100a2ee659e8bb78ee21dbc0484bb59136223e02d886f111d2ece5d08b3a976321a40074baf8c92132437e4bad8c92192c0114bab801e2ea602d8869136e22325d3c33f13522e964e5890697471aec32f4ba18e4a1c8c0374b9f8fa21f345c14b9d880a20925cdc70317330f344084b97890e2e56261845a9727086c10e8b91801e01f443689b911352e3e44d807c971b203c5c5c87f13812e26227844b0ded2e1e1bd8134970b1ae43f44b83845a1ab25c0c6bb0fd12dfe23b867496f72dec1b0836b06e20dbc56a8aa3157a0be45b480ed10360cb25bdc7e90d661aec5bd8b3116d211dc40c867096fb03b42b44b7b8d721aec599863b16612de6108867496ef2b0435c8ac496eb2dbc1088b7096e72c0c35c8b0696e30d841958b6f86d60dbc5594b6d96da2d145a786b516b92db65b68b3f0d722d0a5b6c6b70d762d325b5cb130b0a2cc25b4cb6916d62bec2c28afe96d7162c2c08b1096d32c2458d857f1671) (q (ReplayFast.packedGroup 6 0x283a62ac6b30db21b34656433b941e315419d89e3023e277c0158029070e33043ed87d913ce280c172831f120222044bc87fd0d663074661c6d913fd330608f8bc513bd32be3ac8bea98af14dc3ab87ae98ab283c19d89e301f227cc65e8caf13f6216442e88531426282c50b8c5507e20ffc1fc89e713d61f6c62b4cbf910a272463f4caf997a32bc65e833b13c600ac01482e5063e23ec44289c91976285c3eb8c34997b047c1c389de997717ac65c4c2998520c8a65cc3ff104d32de4d78956996b272c4a9433b8676285c659c7d718c132c637287fc8677047c4ef8385067632be4f387db186b1b943fc433b93e615cc1ff8827139222144b9894d19620cec505494d929a15bc08f89df070a00b401487f918e230163e689db004a03b4602832d053a0cba19dc6b30db61b3c65789ff14060cec3188743186a3072658c6b30d8e1b4c656ccad140532be35986db0d9e27fc5018c1d0e8625e4412888113a132b660e89fe99571f2410886d70ce532a629b8c12994f18f43ea4c6f84221b5c31e87150ce5259e27b8c6e9147259c43dc07d10f6228a652c3c307292f7e191831f07720f341dd82e30f86284c4f589db005a00ac0128bdf103e05dc38084ef00de198c39989fe994715142f0859a992f1f4437c412186f21fe208fc11f13e603fc09085890b0e325c4f34ca182b20eda64fc72900dd32763a6882299370f341918c999926204a64bca0f13f6306c6414c1d805a00ac60e4c9588ee19c2634c72d18d1324e5c588fe99231d0c647c6310d1532363188690991718c43a186b50d19322611686a8990f0c0420983b098ff17ac413412181fe279c07c85890b0e15cc0908a0f13f61f6c641885318fe285c1f883f913d63216180837d06b1320e3ed8c8186fa1fda63fc85910a6284c50b8827139222144908431079a31844f14c7d8ee621024b4c823184625a263dc2c9012131e636387f298ef11f43454c7586f21fda639cc6d124531c62b089ee98df13e44114c6d937e23f2635c9bf12e931a6397806e917325bc45c4c27970a1d0c6134c678dbe1fca483c90713962482632c87f1359318e47788bb936e22ea630c6e51855317e4138505104922f64dc88bc98bb1c0c35a8c0098b71d244114c5987ba0ec262bc30106b131560158029079a0c8c47d88fd11fe221443e887f1392248c4e08825085e1e144084bdf93b600945ef4c538422314636e8672989f11e40374c4d8fb60be41bc835898970efc4094c498f8e23ec4e5899a988f1d7c3d84c458e6601ba621c8fb110a27244114c418ebe210a61fc813187b26ac61dc9bf137930e661188fa986f21443f94c3592ea1a3443e897c986717944134c318a6e18b2617c4c90b6124164418904985b0be41ba835a929f26fc4a74c2b87061fe2614cbe91201309e4128c259352308e4e589c89843301c4d44c1f8f2e26564d689af132921d643a8148983b18c43304c1b90a6216460cca170ffe284a5efc3b5103e17342778bde982f0c14181802291bb269c46e4915910a245260ac02b00520c7a609c4770959304636087f297671c7440f4939934e24e2475cbb311f921d6460887511d60982607c2f90fb60de41ad4c0d90ba1fca605c98b11d5302617383c30635301e4e5897a980b1f343e58569065a0604601c4eb00dd3006318865e97ff06042ec84e109de1bf25fec7d710a61fda5fdc2e51392273c442887f11f62484485831d0862046c1a04bf98cea19cc276872b00dd2fb628c8bec97ef1dd428c809097eb09dc37f4bf38d9e1ab25f8c7570dfd2fbe3ec87d497db0b340484beb8fae21444204be18c8e008a5efc29500dd16662cc8b3497bb099c1d94bdb8eca2efe4268840976f25d45d9c9bf13552dee08181011725260655180d715792436486886f933226022cccbb3167a16645df8bde8b332ecc59e8a79147a166413a8bdb0122105c43786f3177e2dec5db8b3a97b72dec59d8bbf17662cf42cc886f0dda09bc53c89fd097a01bc1f08bdc979f03043ea4bbf96f62cec437859904de29e44fe84e10ba201ba5d9cb7b167621bc2cc826f14f227f44028b2109822eca5dbcbdb10852dee437859904ea09dc1378a79147a27f43ff8801167a2c8426484c70982008c048806f02b20c2420b8181076121be2cc827504ee29e451e89fd10de2efc3e587cf0fa62294590880510022cf459d8bb70dee1c045d0871d0e2e2cc459b8be10762105c209809115aa2dec011855310022cec4028b3d17b62f3a5f4c88112f12dee0b08b110f9610e42a8845315fe2dec5e74be781fe0d025bdc3f10f7e1eec53b8a3b13f620dc425851d1672147c35d836b16f626a44d589ad110a21f443f890712ea26541a0833f0cba197c3cc810103a2118c16a8baa97c327f451e859904ee2efc4528b2110022cec3e78bb70dee29e45d080c702962f2a5dbc9fd147a166413b8bbf114a2c844008b3b100a2cf43e9886f14f21ba45db881f082e212c1d880c7004615445b44bbf8b3209bc53c89fd177e2f8459e87ff100a2cec590815117792f865df859904de29e451e89fd17c22cec4008b2102ae05640a88bb7175a01bc5f2c4ef0ded2f865f08bbe97c7207c41687d497c316641378a7913fa05dc03785cf174221bc5eec81f17b7212c5b44bbf97b629e45df85b11642201459e8801167627f45ee8ba11032) (ReplayFast.packedGroup 6 0x1fa25e9c743150a2f4c540496b987625aa6a4c64b17e9351e172831a9a1311f46844bb981962ee26a2c0e70661350e68987d49a831bc41db4d3f94d2299418083b09a7b028404f87b710321eca69dc3b114d134e6380865c9a6f0ffc65c8d35867e34ce4e78d31935e242a697c9cf1a5b26bc4bf4d2b8e3a1bda694c7170f01349e402895d133627242cb87c7104612bc31787410dee2a12692c74315022a14691c6430ded344e00e801f0c992f8650e89dd0c8a2f82688c09d01360d841b8813514b934365368a711a1a29b404d8d13013a344409a8a5d0b0629c2688cd1314e229b4050809d0136020c50e805d13ba347430f8d110b06297409780f5003e348c3f987d9091e12aa691c0a10136020c50e806113ba1b6423d86cd091e1292688c3851a21348622e8d1f88fa129268eca6d1a3629c2689ca7114da344c68dc57f14f1344e5368a711a1a29b430f8d1314e2344404e809b00ba277468d810b06fe03d409b4d1b813a026c03f8a1d022e02dc68cc387026d344e04e809b00fe28746898d17151a31d408a8385026d345e2c08a709a2b027404d807f143a044408b8377026d344e538807f143a02dc08b8d0d18eb1f6c63a4d118b062972687c07f00ba031c0ae4d0d8b022a32685c08100fe0f7463a841c9a131d043454d0787061fd25dbcbb70cbd341611986b09a0713342d84d01909a207a493c64d0fa9220e441892699ff17ac4114cfd85da0d025c5cb8b12ed33ee1bc82f9065533e62a3886a99ef03fc67ac3f3068121b64dc886c976b2ed403e4cf385120a0c21b4cf185ca0d02677c1b707fa10d2676c3bb086133ae1b782e707760c6a5d8c6d10d4d2236446805a971b2e344d6486b90d62ec2674c3cd1025339e06b831c931b01f43a888a112ca263222bc7d508ae169c66b43eb8896137c23d43e987d601a41f44ce5903e17446344ce38c622d3c3ab8b5699c31ffc40989bb110a27245ce4cdf845a096a66ec4e909ca19c266dc76319b308c43544cd789c2132a66ac4ef00de173439e4ccf89d611ea661c7630f6d315658986b51629306631d867497bf1d9429787b693b7122c35349d98f9e15a24bac6c90d510cee4d887e8823f2014413402593e60ce4665811f13be012c60c833b13c60ce40158029004a276462a87e9135621f447e897517bd276619c8cd713e500964f98cd90d66047c4ef80f90096306419d89e313e6335409980e3026a0ce40e18ccf1406330c4ed89d9004a122c2448091004608ac323825b05821aa266cc33919af16144fd4cd58672047c4ef802b00520d841bd89e705ca0c7c47e887d135616144fd858113de1fa4359811f13be012c19c8cd5198712ac254853708ee330a66ac339023e277c0258ccf14061acc4ed89d9091633540e1809119ae282c35d89ff08ee189c2564cd78a6e1d8c16e87b699ab0ce408f89df0096333c50184890d6603e44ed89d9004a04bc07180eb0046191c66984910a6e14cc505806f0d76080433a89fe99a7159c2564ccf8d72333c29b8a0a99a3201465c4ccd8f720b043d74ccb8b0227ba661ca0b0d7627fa60cc3391986306408f89df009631561b08339023e277c07c813301da0dbc4f14c198672330c665833918aa278c01580290f7e0c7c47e887d13561fa4359811f13be03e44ec802513e616144fd8c190096282c5c286bb140627fc23b863b095a12a433a862b0912081409780e30045332e62a89e30672047c4ef80f913b6276401289f30b0216142ba85730ade27bc4fd804b199a04d40998179038618ac0718ccb14061b4425684ab089211cc245802300de024411382d904b5332e19c80f9005600a466787e9135226ac442887d12f623f418f82e30f860b946654ccf8d661adc256847713fd333619c811f13be00ac014837b13ce0b9418f88fb11fa23fc442887d10fe266c4e489ab13821f1c65c87e90c5e285c3598855109e282c50986bb079a27fc40884770e0219c219dc339023e277c07c89f30b0227bc076833b198f012c0994c1990b6215460c4cc393de16044f94cc1842e0cfa65ec40518fd315619d8339023e277c07c89f30b0a16044fd89ef01da18a40984bbd853a01ba4bcc3ff1049220631787eb842e1aa219dc11f0702277a19cc7eb06c20ce4507811f13be276c012833b0f9a1f6c3eb89e7142e0d8c40387ff100a278c4f58a1313ee0f74196832b01d208345de433b941e1b9419d47eb86721efc507811f13be00ac01487eb178a1f343eb8a17100e1ffc4f58a13140e32f44f1831f120222044bc838718aa1ff265ec9db004a0e141ee881f065a05fc5d04c1b870a1fda4a6c3850fe91fae19c87bf141e00ac0148c1b13f632f43ed87d90fae1fac4f389f31406285c3ff83ff0bd6284c42b8a0b0e8620a44e4888511f60c7c4a689e2997b283c19c87bf0f7600b4015802906761acc66089e3063e240444089790cc2330a19dca0f06761fe2602c6430d4d0cee65e8a0e8673283c19d8c05198e33343ed89e706721f5c50b87d9140627cc2b986df18aa282c4b98743110a27244154ccd86c21fda665c9e70d22085c1ad4cc786c21ff2602c33b141e301466387db06c6279a663c6e5198d3326662880e998f0d843fc4cc5984626ea602c33b06c2047c4ef89e3198a30144f789f306c2047c4ef80f90afe27ec0258629026933164f18cc198c2))) (q (q (ReplayFast.packedGroup 6 0x32046b888390142027404d808100ba020c0308d6710321c74316877b0baa11dc36184ac9ae30204041863d0c761dea6b3cd67150235c46bccd1714d935c63618c949a2334445304d67990220e4050809d0102017404180610cf61dfc6b385d51adf213c3164d678b8e23f26b2c08300c200840f28d5789961bf2640c8390142027402e80610e4e2a1431e8bf50baa31de36a8c9497eb216c3164be18c7608443628674979b0fe44124559803a00842ac4bad86822dec19f489d913a01f25bac6bf0ce124f64db893d096925b63ab8a8490ff25bc4b6487d90fe104c53288351062020c030805d15222dd453a85d90bb620044298855151a2a241b58d6314fa35c44d5887d137a203c6748a850e02298431e86f705f6132c2a887d496eb2a4443f841314ca20d44188b7510a621545468a8906d62f345d689bd10fa26ac5c28b811ade2a025d6c7d10f9e20e450e89dd150a2eb431e815914fa16c438186f5102e0ee41da4bcd943a27745e685a7114a2fd45424bcd907228744ee8bcc96eb21fc4188839143a018402e89dd0bba153c5ba8bcd8faa2eec1d48d6696eb29e443f841314ca20d41f8883916ea2fac68c4b758fa2017403085dd0a9e29e45488839143a017c4ee8a8910ce2a145d6863d02b229f42d887030dea0ed41dc83ef102e355c4de8a5d10fa0da40de8953924610c2442c01f02b2340a43fc83900c201746b28885109621443eb8853109217642ee8a850a9e2a4441c8a1d00c2017c4ee8953075e0b8c1808bbb05f629946bb8a6106c61c0439f83cd08e2205c4e0887f11fe2f3418e4953943a277437886e90faa35dc5dd4885951a221442a88fd990229e2442ca85110a1f7c6b287cd07622a343e4882d075e2a243ee8a810d7223f42d58a710dee20645468d7510cd23f6041808100fe018402f805d14ea057400e801f04f6132c37b870110322a4439f880116ea352a442cd651072020403f805f00ba212444283af076223f40ae8d0f003a254c3ea48fd8b5205645f087d4910b20e44248a89151a3594180830705f60c245328a6106ce22144278a91079a23f454282fb14c20c045328367143a27745dd88390ed235dc5408701170a30f440b48fd810201fc02f805d14ea057440083b319d209ec4de876910fa2a044d58b84910b2a3417d8a61060229941b38309060e28744ee8bbb0fa61f44171883910921d045448d65010201fc030805f00ba31dc40c8d790baa05741d9827b0de61da45408b85135226ac442887d12f623f46bd84710cee07d45e6831e9af72a345448a810d7229f4318868b08fa11a422d4d79943a27745dd8839150a35de3e984c9175e0eb42d84c7785f629841808a6506ce28744ee8bbb0fa61f443a08a891072018402f805d152217742ec8a850ed2132454085b10d722e141d689a913562ebc442887d0e021cfc4bd89bd08e2203c22d87bb18ed359602f805d1036359417d83ee9acf16c42648a849acb206c02f805d07de206c54883b91aca214c42a8a8d1512359c3ef87dd14ca29c4540836b170a26ac43e89bd1026200453a8d758b6616045364d679072020c030805d109235d42ed8d6700c201742ed8a1d13ba22942d483b704ee2a126baca91151a2a242d98a751002204c4de887d135634446b84d6f8c7629f26b4c7030cb9359640d88390106018402e85dd0bb2153c6b288510fae21246b3c7d517c2007c0ac85b1076e1bcc2664be18106020450e89dd17c22eb43bd4d6594f234665468c818b0a29c24a9c6f104f520e64a98a651aca20e454687d714e2346453c861f190134662c38a5d1a1b0dfc61a49539a1a20e45468d6715223594538809d0136020c03f805f00ba254c30f8837106629e430785a30b4a161c52e8d5714c20fbc1e682e506c635a44e0887f11fe0c740658d189aaf027404d83851aad35a66258d6f102d254e41c8a8d1aca1f5c3f987f712a634861c38a5c92a71acc5388839151a35a45448d67152234342ef80a1013603fc2c38a790d9a1b642d98a8114fa29d438186310a8a200440789bb1382221443f895312ee15f4690865c9ad7200c1e18812907335a45448d0d107226f443e89ab1ad629841b78d71970235c26b5ca711aca35ac41c89bd10fa26ac6b38a911ad22a246868a75100234446b18d718fd229f468ac6b3182534461b583711a22299452e810b01da345241ccd67152235a45448d651a1a020c03f806100ba312c5348d71101e33a440987010e0629841dc8a7d150a0bec31e8d7310721bdc265801f0aa205743ea883d1ab120e617d8839107e1f546878d589ae7153c2d187d510721bda6b8cd651ace2a446b48a891a1a027404d880114ea180c53c859114ba35c440b83cd14c203b41c081369ae3028404d870314fa11dc36e84ac9ad335945388d690c3e214453c85851519312e4018c4a9adf1c045428a690dee1f441d84c138142026c6094d6d8826210a6b4cd650142027c6b486e30f6d35ae301858514f135a63ac8a849acf3434041807f0b7a171c3074d659a1a020c03f86110b66184a6b1cb810e062e326b0cc071375357e4e38905063535764e48991939626426adca65152a1ffc040807f084a32e44e488851376204c1dc83cd077e29845348d5985f60ec26abc0ed026d355666288129aa7203c6a8ccc51045353e050809b1a9b1acc2564d4b971a) (ReplayFast.packedGroup 6 0x33fe0d6842298f71adc3f48c210d2131e61df8af0986f0bb460bc3f3067d304e3708d06933b26743e34bbb840a19ca548c04318f52a363b3841510852a1616e87670f6d2a0601880350ad129f6369867894e3106c4224a6d85ce0b945664a1d94a202424eec7d7163525de3188b4a913326dc44c49518896133243ec36b06810e76433884080bb01745468a71073a21f46ba8a7890fb017468c44578b6e2da21a4c07d020a227c4c588b6864b0b9c18d409b88260d7a040c84b010101761ce805d0b7a29b453885b71a35020e3eb8c3680ff1ffc67f405f8ffe203a02ec05f00ba1b9463c40618d6a197202eca911072028404e805d00c2177403f862c81031f5c420407f80be2a04050809b143a020c429885d152a2a243ff807f14fa18c438186b51a56203c23e89c1094a26bc22e89770cb901fe36c84ad095611ac247405f873a017c2de83251a39017e040832514f21b345428643073a1f64538883900ba277450e8061152217742a787d500be2eec60b8d250ff201fc54a85eb1ab5017e321805f00c213242d88d25075a35dc5f8873e81030c9453c839d14e2020454885bd0afe29b2040c32500ba01844058c130bb901fe1ce8a850fb2190c02e8061064a17742a787d51072020403f87691082212443e834908390c963668a850c860e743ec8a711072028404e809b13ba01842db85b3152229b429e8d4f152a1ffc25584ad091218b422e847b10ba2a243fc832506c227044d789510ac2160c0658a5d025e0dfc07c845714c90c964ee8a1d101e33a43808a61064a19ca6b2c9af12a1353e3ec88531a7f1da442048a5935e25da192c325041622943ea4d3d87fe34ee1728ce906c634a2695c7ff0e0632446b0880e9a5327046988340922324a44884d27803e02fc6814d2580fe0174690c0c502b5305e4ee8a1d182d345e17c87d49a2b0c043ea4c818e821be24b6c3f108690e7641c80a1013a0174030839d14da17542ed8c811a2e2a321cec96d0b8e29e41ce8d189a1f21343af87dd108131e6050809b143a020c25584ad08d2123a633cc2510452f66693882692af0c2c3ea439d92ae0e7454a88fd8fae2f221cec96d0b8e29e44108957073a23f454489c90dc2028404f8081010634f469487b894d31f6c63349c98fb231e247eca750bca201447e83b9190629941ff8cb91392272c4908cb106c210c40de8d2091fb1e0c53a85e5100a29f402f8061103e1ce468a83f107fe0fe447e8a6514d2343c3ed830117b20eba68ac0a10136334c5408bd308fa3452669c7d90d9a1fca4abc95714e12f4e35a8c911a5e209a4abc96d0b8e29e453a884b152a179442b8a891036028404e809b0a8a2f4c4e789af12ae349423e857d01f2161c52e8135025e1fc46694bd394ea17944028c7f1976208c1fc88fd14ca29a468787db06022f4a692c0a10136345637284aa9a231f644bfc6cd0ff125b61ce8a751072028404e805d00c21764316896d12fe2a324b6ca71013a25b41b0809b0b12297409b80ed06de29824b6c8390142027402e80610bb218b41ce8a7512fe25b4546497f9a2229c24b6c97f0d6620e4050809d00ba01842ec862d14ea2a44400839d14fa026c6a78d630d6e159c5448a810956215423e8a9514e217cc2a2896d101e27044d789570afa162407c812f14b925b6050809f0e0225b43d9497f9072028404e805d00c217643168a75152220041ce8a7d14e2344454687e91ac626ac54489bf10aa26f454a880f10261c041dc897e9a231514548880114fa017c030885d10a62a2439f8a950e0617cc40789bb139625744e48597104612bc3a08d24935b089c354490b989619a661e87e888af26ec4e589c9138226bc48583ff068a209410b87410e862a14540863d0d821aa21cec8390142027402e8061073a176431685db1522115c54a885310fa2a345348d15189627044d789ad0fd20dbc688445794ea0174030839d0bb619a422b4c138db2304a334c3b914e217cc5488801102626ec4e589c91046304c36186d515021d0c544445794e229d42f988210a8a20e4050809d00ba01841ce85d90c5a176c548880108ae27344df89bd12be166c09c8d5b189629a41808ce914c219a442f86e3182519a63ed83790ff20cb419585650cd21f5247ec3f107fe0fe469f4457904229d45488801010201fc02f805d01060184413882319720fc41fc874114ca29a418083af07620574687801d003e09ec265863d0dee1f5438a87db10bd0e761ce845715121b5469e445788ae2a3447e85c71af1349e61287e892ff17cc2a289ab135a26a44df89af1396257c4e78d2691fb23f454a839d14ea01740308a790baa304c35986c312fe2a0247ec457151a20e4050809d1ade23f2693c8051a4e166c41382e302720fc41c78d3a92ff1d0c050809b100a179441189cf139a26bc4df897f12be11dc252847d0d1618bc3e08597150a12bc6954457873a115c5424d0b93a21e5c4cbc999132d320642c862c88af020c030871d0c7a1bdc265844b178d0e7641c808100be01744ee8a1d010601846408d711ace2a346bd8d7d073a1dfc3ec86c10ce219cc3f98d6510b21754238856309961f5437e8bbb04f10e7602f805d0106212c3eb881f108a342c1f3839f073a115c37e4d7d8102020c3be877b0fba212c6084d7b8102020c40c871d0efa1dec3ee8c109acf)) (q (ReplayFast.packedGroup 6 0x144c6fbc6ff133e09e26fac6c90d4d37ce4018af09be306ac08a4def837a18726f6c517038d37ae4008b269bcf379c6f4c3f9104d379e65c8acc947b28f45aa4de5880a209a6b3c51b0efe022c3084d43806600c41974c918c96296617e87d494ab0224042861094a3200c3ff8af8949b154432487d4949306ac0884a1588d212924dfca15137d29160d58116948319143534a3d8e062d0251ccb310b222a9251acaa101fe2b4a50aca15162216245514a318c92192c0114a2d8bb228a60bf856893470bfc2a987d4907320e42dd89a2944b20044018ae894430a3c37c4a158b0a164454f4a0d92be16144c549f9889611b44d749ed900635ac40789cb8e062afa4dfcb391636161c55649b9957a2ae42c28ac6936f011402186b0935f1bdc4cf873e934f1bdc4cf89a589de1cfa4d1c5a30b7e267c03749a18992116a4cfc6f7052a1bfa4cec907085d266e1728de893331ad46484023941a008a4c5c9f5133925be4f8899a92cb27a44cc4963942a262a4afc9fd12dd2576508896492b728644b149459412257a4a1c9e512b924c64f0895a923f28144a245399402250a15dc9ed1261027e4fc891e81271f846b3403f805e00fa048c0330a7100de15d809e804f024c01b80268037006c04840198032024200bc0170121008e5268022933b28d4011499b9462008a4ccca290045262e52a802292df28f4011496594a2008a4b1ca590045257e524802292bb2894011495b9442008a4a2ca450045250e5208022926328b4011491f9472008a043c087004502160428022808b011401140438086008a01fc03f00450226044802280830104011405b923e016a007c91f001d238e48f88e280fb259403e487792ca21da449c98b112521e64c5887890e7262c43948df9316237a438c9a710e123564d388d4916b269c45a48ad934e22b2445c9a71115239e4dc88e691a726e4469489f936e227a472c9b711c923664db88d8916326dc45848c5935e23120f0c9af03c124be4df899c89b726fc26d48a7937e229a05ac9bf016924b64df895e922f26fc48b48c39396230a494c9cb12b90666494819882df24a40b748979252225a48dc9291235141e4b78506914325bc45048f992de258a47bc96f12b5111e4cc84468f8f26943e348cf93461f1a462c99f0f8d230e4cd87c6915326843e34507928a141a26dc94309b5111e4978446914f24b422348a19262111a17bc8f905ed227e47b82f683c3233c0f04199918a06620b7c8c302dd02d645380b4912f22a405a407d914201f2449c89f00f9016e44b805a9123224402d48799126016a007c879001d21de43b800e90e721cc007487190e2003a544c6b915122834359821108ee19d431f8a4d0c82008c07387d10662060433c82a109de01ba695c6b51a552fee1b28bfa96f700e45bd4b9380762e4a062c0c51a85349e2ab8d26910b155c4424869805621a263dc63118f532f64038cbc99630e1c6584c418fba31026a7c0451a9d359e1818d669b3f0e1c6cf4d718fc2379266dc7e11ae1316617d8c5897ef191c66d4bf1808a2fda083c039020d2e763218bf085af025c16b41bf812a06fa06ec02901b914a64038b9c83fb00ac0fe41ff805607fa082c0390209088601d8220843f00ec10f4485807a1212232c02d08c9149e04c8526809302642944027804e012206dc02901b5368e3ff8b98999f1ffc41245398522368a04fc09f1bcd123e01a8cce838f011424740a1814214e2078c03101e103ce01880f281eb00c407a409d813a071a0e5c09d0395073604e81cc97db01145f641118082044208ac0410229044e0208112822f010408b40f7806203da170c09f05c1072604e81c8846f010c11b447b806a11ea10ac033042936960188da492a3137c4a843eb806a0faa434c6310c6e18e400781ff10d226dc4684de98f860bbc0fe865e9bcf0a3c1704de5860235c26f1c1bd06da10c26f0c1810bba377e03683ee9bbb131c37e4ddb8db61ff26ecc4c70ded375e3d8850f0f71375626386430ed61bda6e9c04b09553746263851c9b9f0d945f34dcd809604da6e5c31b11ff26bc47f4dc98be62bf26e3c20f0ce51fee3ec87fa9b8b1f5c4214dc38e3e11d433c4dc1834e0ec26dfc54515f536f638c871b00dd36ee5d0881e9b7309bc1d74899913201f26dbc29504f536d61ea88129b670ae415b833e9b6310346d7c5ef104d36b606a83d50639225602d8965112935ee6bd87909b571ffc4084da98c622c02436c86d001d24d64b28934992f325c1d74da787720eba6d2c0b902e603d26d1c1e5042936860f581e9075d367e02581349b3b20044074d9b8dba1fe26ccc0ff1539365e02584ac9b2b122435349bd937e26f44084d9385220eba6c8c7411091363e10d86390d19363613783b29b1709dc1d74d8985f60eba6c3c45d0cc1361657d8589153926463818d7c92f726444bd47fb8dca1fea6c1c54515f9360629b87b69aff1c6437b4d7d8f2635ee4088d799876264a6bac4750ce1327e1db83af02ea24aa39bc72b193d1cd639a806d0e6d350e0638d429ae308b41ab4d6f85da10141ca4d6784660d7a210c06b00d21ce220fc48b0d590d76210808b083d0d561ae87cd06a932263f08c889ab717f44134d4f88222fb2692c8eb063534762e885cf00dd346e2e585cd00dd3466126824b0959341e035806d07cd) (ReplayFast.packedGroup 6 0x3e4e17283f307763e461a08bd197a224227c6c7cb15623e0458f87db15c603fc172830d06c22d9c7c688fb0b062e9458683410ad228a41f88ed91f1e0fcc57c4f8f8f9a0ec41db829307dd3e363ed8ae305ca0d847c5c3cd06393e262b48ed91a3a3e1e1d88293076d3dee3ed8ae305ca1f645a986b50c621f2c1b0838715620f347bd865d08ba3e047c2c31d11fe3e0e4e08f7e9f03032c06b856916193dfe1e688169efb160c5864f7b97d2270c40b4d2981fe34a27bccd59076a0b146db4f77842219ca7bac3ff05ca34a46d14f7386823d641fe88989ee3229447f865f1edf1f0c18d4f6d88260eba7b5c4d108c93da62cc880915d53c96792865c9ecf200c7b0c59915d529e653c8019002e257a7afc63505d223125d4c1f917513a163218e849ebb0f4c38788109a5718d4174892e927734ac3ff870312763d744c9497b86f20d5a49dc7ff0e863d7c4118501007a20944bd81970d6a18c43818c450f22226443d894712763d847b2c65d1ec72fa44e1880e9ec3140421d84d5090a17ac2934f5f8ffe1c0c6644f5d9876203a4bdc7430d6a1c0c15a82ab191625ec3c94f5b8c8a191c4a24f5986820ad41a14f57819a0bac18e4c4f8ad206046274f558dba3d4e02584a89bef1f446fb4f518032006c0204f4f8bee32727a6c7570d513d2e2c48b129e931f843ea4b7588f22dd27a3c5f316253d1629f859a9e872cb42f98b1c9e8326ac3f44f3f8b8e16cc5964f3d9d7e0e4a475c8eb0639075e0eb81fe9e77034c4384f398c6e231279bc7030f211c4644a87109e6b07d423b86769e6726ec49485969e6316045174f2f9236271a673c2d3085d228e1b68ce68bff228c2ff4f2d8be62c5a795ce21104930463ec8c109e53208c3a18b4a9d3b0e4c74e87e89e4f251c2934f2597d222a2622c099012e1e5a203c807080e1d2c41247318e623112791c63d0e3a00cc01a86769e43171c4f84f1f8b022c1a78ec52d0c593ace17383c11d653c6e5838f198b022c6278bc58916313c562c48b1c9e271f6436387f89e230f1c4094f0f878a3c3638588109e1715fc55b4751931e1d4264ac6c3192925ae4b5861c9e13032c4ecc6d908ee276433a4f07837a03724b8c88312e13c1605281069db73b6c0df4f0391fe0c72780cc3b12113bfe36c86729927324c6b54efd99260c7277dc54f1c213be63ed8ef786fe3bd636f87f8930f32dc2be45238132148a388c9870e213bce3ec87db15b13a561b68e949cd339a45854ef193aa220c7724eef8a160282776c34115c13bae38a86709dd322b406e4e7f8aae39fa773c54516353b961fc8ee38776378a770c3031dbf192c3ea4de9900e37a276ec1410b350416082857c9db7224c4664ed982e602e40784e9585ce3a5276bc25f0df13b562c38ab89cab0bb472a4ba7974e1fa2769c3bf037a10c2530ca61002e006c00c89429da3161c58f4c958c763252767c47718313b360bd81369d972cac2c28b0e9d9333144134ec796061d0c5834a1b896a250402d8a1b001d3b160c680ad02910ac615882609d8722f40a44ec18032257271fce3f01b93afe0e9827f04c13af65c588109d7716145374eb988ee19e275bc585149d3a867508b3c9d6b034c1904eb381b20c82758c7d90d613abe40f873317ad3ab631a863310d93aae31e8b349d5315042a1886c9d4f18f43394ea583d209e274ac3bb1d293a8e29e8b1e9d4315fc58f4e9f87e62b8a220c441125d3a7663289189c4b0d046d98e25020d186630c84309d371c7458b4e998db21fca74bc63d14113a5606b8de318e731cc18e4e938c9609b437c4e91877606dc2184e8f8a7a2312746c0d906393a2e00d801700853a2631d86bf0ce53a1e38285250f213a163ab86a69d071b043698b330e862cda740c58d156139fe18287d49cfb16345504e7b8e8614a273cc5410a8621aa4c4c54d10e11c4e389805b131139de53f8a4317692ee66358c6d0cc22ee418f4e758a9624ba633cc670fd139ce1b787e89cdf39bc68e4e718a9a152c0a18b909cdf1ccc31e881f053a0a4c33b86f90dfa11c428a8cd69cdb2c2c735cb3b1cd315fc58e4e67967a2c7c2bf8b0c9ccb2c14731c57f1669398631e871d103e19c427581810ba9397e43988b69cbb31fc6f18e5b9106275272ccb5b0c7a1c74339881f053a347272bc7db0fe5395620283409ca724bc4e688229ca318ec36087d90d4d393e5b28b3d0b0a2c7a726cb3b16c6161458e4e4b8812101c5da4e498fa20d62723c0dd10e622ba722c6c70fe9390e3ed837f0fed39060a28baa9c7f22b44484e3d96622c4c2f08b2294eb29d400d80170032027a49ece27160124ce49e89329c771da45934e398ed22b0a71bc2e7125d38d62bf8b309c671f5c4224e3195d638be572857f15cd385e70b81469c5b21c445f4e2b956e2af42bf8ab89c53201c4048b2e9c4f2cc42bf8b129c4b22d444e4e239bca388649789cc9c3f15fc5874e1d925e18c458a4e1b9576178455c4e19962e1da458a4e17917a2e3a70ac807100a2ba2709c8071bcd38467088e13164217cc5884e138bca17ac5874e11967a2c7c2f08b2e9c1f0bb419f4e0d84d21bea705c50d0a2e12aa704c3f3077e10ba703c277193d148e2928523176938160d3815c9c071cdc03784790ced380616382cb03e537fe11886b09bfb09dc6de86f89bf736f437b4df9811e)))) (q (q (ReplayFast.packedGroup 6 0x24ba702c03500663e8a4f4c3dd066125fe4bf89e51eb200c40198e0513d22842702cf59006200cc4bf89e5065e00540098011070228667e6893093e3200440949e987060cba4e4c85d139125fe4f489f114320ffc7f0897f13aa220c702497f93d227d44f88a1912fe27f400a8013002232ec3ff88051f1a258a7f0c9f512fe27f44f88a1913d2005400980111a623fc44e78963197620147c6c09f0b7a3e32702c9e912fe38144f082e506c6018c018802f068203e47f0812ea0030f2418d8fff850610ba7fec0d3112d3f860d881c9033e066c7f049f1802200540098ffd12de27d44bf89fd13e239662c2895c93e325fc70289e100c600c401780110fae3f5c4258e5913e13ff64fa897f0afe27f27f0c9e906c63d6400a8013002210c467683b91fc13fee4008ce89ff309d41db4ff78a021a2a7fac9231fe730ec6744ff192123fbe61d8fae92ff004400a801312fe262a7f6c8dd04413f06166842492ff38144f0897f070e3f027f5c275082a0eda7f4c7ff0be63b247d74fe7900a17cc69b4fe5879a10ba4f8c12f022e29140d4884492ff25fc4f88015002600442c0895c9fc70b941b183fd02060d02746c3cb1d1933b61b183f319d93f861d882ba950300d401786e31f5925fe00a80130022156c79089630b66027c400854512fe2a027efc6530fd13f06018802f002204cc09b819d022d28164e0881292ff27a41b182e51f8228443e587cf1c0a278467489c1118a3f7c5008631140a0e1c4bf4fdf806a00cc36d86749f831f3c1e68035006633a44e088ff18ca231418d87e90d66194c7e04fcf904e317c2ff4e05802a004c0088e051f9e2572702c011002a004c702898a9fbb0b1c1db4e059c0a161c4fe4e0593ea38142c18f209c0b0044009801512c60194031830d07de27a44fa80ff1eb200d4018858312de15a42d987cb013e200469d83f107e60ffc15d8a190762214c70288449fb71c0c40b4fd98afe262a7ebc063006a00c403385690a9e17627eac7c90fe53f4e77e8810881b10341a08195104d3f4605381469e1b0f4c7864fcf802a004c0088fcd8b12262a7e5c6790e7618f433a4fc9806a00cc36b86789f8f179440288270b360fc409c83b0923b21e448e4fc58b2224c27e1c7cb10813f0633a8a009f7f1fa47dec8c313513a461fb8e908813201c2048dae82d710d40b5842e9f77213c4204fb985a636cc3c94fb78c0621127dac1fb07920c6a205c40b1b6620927d9c2750df13ec6506895c9f4b0ffc19f4bcd900e2f327acc015002600443e98f591f493ebe3ff8ce89f5b14dc2564bb7976e1fa27d5c1ad034e0eca72ccbbd1cb207227acc015002600447ac8fa992ba3e9e2c0898a9f4b2a044b74fa38e2a19da7d0c8d103f93e6e319863510d53e66032802f0066096412e82bd05c13e5600a80130022214c42e8a19004624ec3678a049afb1ffc3a18d7c9eb30054009801113ea3d644f88f9b070e3e540098011002a3e644b187cd0fee2ff43fc885d1432008c36d86cf140224ec48f4f9f93ea160c1c389e09f3b17cc6684f9b8b0624c27cccf9510b21f345e44f97826e04cc0ce81c89ddf12a477784ac9f2b27d44fe8f591f193e4e36686a89f1b15fc4f84f898e06008a7c0c46308c22eaa7bec8c313753dee0d2841c9eb31f4c5404e59833e2112601c84b0fed2ef60d081c8952b1c3c1e7881692071c8438f806e92030e1445cc0ed0659228603580690e79222e36f84ac88a7114c28581c6911312042418b90910f0f8c1f2806e808f207c1f183e51805009e0138046824b207c33981811779009e01387d916a61f6c5718b1f0fde1fb41b080ff05ca04947be8b490c622a5450c85bd165e15144438af91112207c68e872516b522261ef8d1c910f0fcc7148341088f24443e34125952a28642c18e59161903562c18ab0804f2c7c7c08027169211dc5868583008f0e1c558402796ce3e0422e87db15c60b943ec8b53163e1fbc3f683611526295c1c38ab1079a03fc44481fb01aa0c7447d8ba5088e2d840928027008e221c7b984f10b0e06e459e84b78a6e12aa013c0270249111e3818f7a837311240e341258fb62b8c1b087d9163e3e041c38ab101fe0b941e6831d11f62e941a083fd1eb223fc4e0890311721fbc3f68a9314ae285c0dc8f7f0e021c0c3868b61111e04942788b8e81ab07ec0fc80ff079a18c41728a9314ae285c06b80d5019a2c3425b89c5121e260c40b8f5906821c3432c83fd1122223c4388b8f0a8e120434584ff0a0a111c4ac857c896f03fc3188a9314ae285c25b88171382161c59e85b3165e200427ec545118912de47b86310e1a016c448888d128221c42a384810afa228427e8f73096e2424400892e91132c7c07f8b67079a2d4c318845d05ca0d845498a57142e0c6c48088fb120631b45f48ba5196a22e449186630cc20d0c7ac83410e021c0c387870d0d06086c1fe8b611112009c0dc888f111a2e3c2788125019a21ac2a3844709fa15f2092cb1f06c204940de8583167a2c3429b84690f72071c12784aa837303540dc812491130f34444888b111e23cc0dc82d7086d3e067c083871f193e063ed8ae3163e1fb43e687cb06c20e1c172830d152a286455880ff1f023e4c57c8f9512120d041f88f891ef93e565588f81061a2a5450c8c6d063a0ee440f8f7d0ad2347476c82950769) (q (ReplayFast.packedGroup 6 0x202476e4df98a3637e2856c803215940663b190189e9f20147a74dff8c8e37fa6f2c8071bc935be4038d6ea07f192c81f49f58ed227d27b5c43d1ed53db61808f6c804f1f5c0134ea585863a9250cc1e514313d6e3218f5aa1ab12a428584aca1a7017400c80170036247a4edc9db219d434602e877317e22a443565007817e401a867c05d002e006c00c89b6a19b06ac1af50cb845a2d3a864c0e301912a4602e8a909d17006474550c78fb60dfc6cd50c58f76208a861c1f508ba19e2860c4051c1d42fe10b8e0ea17b0f346a3c3631a8d42ee18387d4a1731f7c180841306ad42de3ff8cba8d0b1a1403f50b590060f0c7e950b381ae0d9418e50b18bda3272857c0ed07020cba6afc3cd1abd42b61e18810a1571f743ea50a987fe3ea2853c301194d42961c38c34923b11446fb43d7923a0f5a851c2770df14286112835699fb0fcc67e509f870203b46e6509d8fae26fa155c431086e0aac16b509b85ca0d0a84cc84b0fe5425e31a81d10cbd40ce819875492eb1f743af8974a12b1d3c66782b5210d424e635865c9b9f0b946e75091803e03c2847cd551049423644581b90955422e14282d6a1130ddc19541218fb60482843c6310d1925ee17c897aa10b0de478950838e0e2232840ccd120ff331402f4cd18bca334283ec6e1185541ee11b8252a0f302ec3ea507785f61f5283ac3cd20e70b9418e49f988e227e2838c77f0df141be1bf87f8a0db0dac1a2404785a6011a835c70b05aa1e4a834c1e9076d419e6078424a0cb15543ea506386d2035c1e682e517a24172830c0d70645417e40183bf102113de27b85050f2141761ff8be697071b145c1445588aa071a82dc287085d090e1af824306b141660ac83b49ecb1c0c7b250579a5a1a2a82ace970861414e227847aa0a324bc4848be6979f15147108d428187030c5e7504f8a9e1f52826c3cd1fa50bde43982f6a09704dc09a80b7022d1abe3e486aea09319843e1831ea08f12ac0dc84aca08b071c22a84510ded410e470821e88df1c7c23786f70a32116a820c3bf1599404636290109b130f746c450098fba402281fc2770df940d6197832b02fa40d281ec2fb065640ee1ec83db00dd40e617e8641206f0cbc19586730cea05f42769035854201ba819c87b131d40c6183830912c940be13a83af059a1be2816c6cf185540ae40788130e120f1c44650298f9a0ec41db8181052601ba813c8f913a5409631e864315ae24ec56c502389de060403749898a962622810c2fb1171407e2e68d1b18d240761ef881ea037229447f8f6f0cc14066365901784561aa2532ca650032005c00d8964a02b204c4e388830c31404e4128c5f00ca0ab45c750118d961cfa807c02d00561992806cf8d05de21c27ebc6551edd29760618a489263297400c801b002e24c27d4c2e506c60cfa7cfc7d30f960d5c1ad81a90221114e256845309513e56404892e808f0b545da40118022011a443c011110d3d460088f508e63004439849038022240a6ddc0111b7504960088124989f00446274eaf80223aba745c0111d15380e0088e029cdf00447374dfd802237f2703c0111c0d021e00880869bf700446fd4839802220e2042c0110109010600880408113004404440438022010a022c011008926de00889b69a3b004468e473780221cda68dc0111a35327e0088c9e9b7b00446de4ce58022339266ac01119a931a60088c6897af00445eb4bf980222fe2037c01100dd24ae008892a974300445d04bc380222f0a790c18102ee0eca692c8050be6208a5d4c4df09952a0614c82e094ab004452a4a19852209e24f2c01113c928461b382e51a4a1fa2500c01108ba147c022803f094927f632187e10d6127d632187dd0d6127963a08743136e247a4f0c383065925fe05084a48f570764110419d8bfa100c414403388c611845d4402f8c861d5c35540158022010c02082e305ca0b9c4b282bb0fbe026a009c1f905d20c7a008c97f002a004c008802f13ca00cc1bc837714322572019c7ab005f00bc1b0836f14220db40ce89e0805f00540098011005e3ea401789f5006627f24fac015002600447ec403393ea25fc3ed80331402005400980110ff21fdc42c8f9512c527d67cf802f92fe0054009801112de27d40178a1106fa25fc3ed8f210fed00be0088013002a25bc017896313ea16cc04f8801006628045408d630045324e3708c0c95032a044facfd7005f005400980110b8e28344fa802f142130266498c08805f25fc4fe858713c20dfc017500b8c861db47d950098ed2210a803c1a3022140160d1815ca0071b2c6444fcb90b21fca0ccc14307ee06627e4c3d110253e662fc88269eb324ec01147ab8f562792031c2d1085d00c623e8c7a805f018c018802f1f2d3c864bf87db0026004400a855b0066280479089631f2a1fe2791c4031769350e40285f3104d28264268844833b25fc0318031005e390c09b8133033a18a40e447ab9eb2350a0c5c51b0ded019e3b7860b109101960c4818b104d00d615f82e080673c8c3d58a1114121b6c032803500ce00cc7e54e979876248a702c21706bd282674b8e0514111eae0098011002a25fc3d5837b14311eae01a802f00663e647e486d704ba1eac2564f998dba3e627f0c8db043d3e8e15a8fa29f9b076c0e8831a9f470aa42174f239e4628227c6c2f10a86) (ReplayFast.packedGroup 6 0x1ac46ff8233084946de3bc8b1f0a9e2c3c8da91ab1352308c4d58c3b0aa61f4c6d38b1d236e0ee45e551b7900a204a6d3cb1f0a9e2c3c40285530aa2262c3e987cf203e2c447088c3310460fc43a08e07162d1de63bc8b1d1b4e3396426918d19c9369e8da85530aa2262c2a787cf1b4e1c0458b86f9207e1dbc66b4da7a36a1f4c3bc8b1d1b4e0ebc8c6c3df1a39369e58c86bb236a1de458e91ab136a220c4d48ba51362265c4d58c6d18d646342a98551131629bc51989f307e2104c20b841515a200642788da707720f841ee83df086210bc0378ab905aa133c172831d068205a40c391369b4f154c3e9854f17951de68da91ab135630ec2a985511316153c58788010ef22c64381880e8ef32c3c40087d3236e1d943b387790032204420b8da6a36f2c3c3e78b170df21c046ce51b58aa615448d7898aa03f216c80f51aba31a1f2c3e791ab0d6646b458a91b10d5246d45898b8116321d5c58b51b5a3561acc5bfc7cf0aa2154c5bf898aa367081433a51b1a35a2c542a98551044e262a8d7c277162d46b635985530aa2262c3e786b716262dfe1028b7ea3571fa48c6d18d06d62b428c6d18d23530dbc55c518d86c2154c2a8898b0fa61f2c112835b1f3e03b48c6498d904a317c4c6505b851a416a7ffc2891ffd469e0ae806f034a0f7c13583aea34b0eac8ad51a38eb61d7400b51a18b26408e512881280bb0174811502980ba40a281ac05d206940f602e903ca03f017480f503980ba40e2008c05d0021221e02e88868e630174398490380ba240a6ddc05d1b75049602e8124989f01746274eaf80ba3aba701c05d1c0539be02e8e6e9bfb01746fe4e0780ba381a6fdc05d1bf5006602e8018802f017400b401b80ba006a68ec05d1a391cde02e87369a9f01746a74d1b80ba346a64fc05d193d36f602e8dbc99cb01746724cd580ba3352634c05d18d12f5e02e8bd697e301745f84bf980ba2fe25f6c05d17d901be02e806e925701744954ba180ba2e825e1c05d17852f2e1da8bcb075d467e00e81e5076a2f2e0d28bcaa33b15042a18b92a3371adc0fd8c01051a0c6a8ccc6c90ec2465e24586aaa32b017474580170036006402286aaa32718c435b865ca3231c5c37d518f80ba16fc2dd806ea31b1f4c2a88553065e080c020518b86de2e127dec2e706de3ef45c2517781da45da8c4c36d1ead461e02e8887103e461614f83309d83017400d8ec0943b0174305860d1439460e421905d06bd460602e8d1d0e7540de02e8211206d45fe2c08b1ea2fb0ffc5b0517b8f921f2c8a8517986d6242a81dc05d207545de45c832f22eb0a748b9c18107d945c6150829f066545be74b905ea2db1b34251516b80ba2e8437c50d980ba1f841ad86ad21b21aa26bccd790f2145a60bb90f89b8306b46e0516780ba17142e4806e91131efc4445165905234bc843516387fe20a28b0d15916ce200459751598ffe20145964c1b96be1ffc5b0481d80ba458440e8ba102fe17442e68c1b05f627845b44bb78d762eda60dc05d22c22e842e685d122b2455c60d516180ba45648ab881f07c60f7468e8d1b183738545728aeb18362be28afc6fd0dee0b1c13c4c1b8b1615fc2c68af513ba306c54d42bb80ba006400b801b0575457637b915d0df520ee3e4883b0ded2eb61b58baca2b301748ab880922b20f8c68d8b211a3a387c57e515d8c96456e1628278a2b3017440491571b76173459085d115fa38a42c58b2b0fae1fdc40483851cf9455e02e85c10b86221c6dd515582fe0cb28a9c05d0e4e35d4092515180ba11dc3388675145213bc14f806ea29f144422884caa29b0084262827aa297017426085b900dd225e3ec8f92827b223c43680d1027a225a8a4c775109143e60d190f8a28f1b0c354514582a20ed28a1c26f0df1450637190d6a27f2364468513d843607f289dc3cf05aa10ba89cc9ab18760f4440b5137911a224444c88d513363ee289ac1fd10ee235a899c9ab226330ec6254fd18b3e165c0c88fd0a25f1d94420512d8dc61ee2895c04b094944a612f82a2a24f06a40645125838618b2846c24f2119448e1c38dcca24310141768346a23f04240424d538ffe354a88ec7ff00be331465c511b92762b1288cc93b1581445e5e69115998a417a889c22704b1444649789cd1055077e0ef8260a21f12bc37f510da0be442e6628de8a2132ad41768ab2a20f1384266510586c633d2881cf7d101d44060d4841ca1ff16c40bb815aa1fb01a42ee49cb93962b1287dcaf30e062bb287cc0bf02b543de5598a97156a43d61b483f31da53d4602e80171ea143c68788b02a1e718c403050f19666163455350ef8a12137405050ed87d616c40bb84eb0bb943ae0d88d9e998f08a41ab41cb8392072c0bc8cc6a1d305f41f750e588324392873c76f108143963b88842a1c70b343bd4bd197a22f9a870c05d0032006c00b8962a1bf12a425584e508f5437674a8aaea1b70afc12d50d983522fb286bc04b04b541761658e8aa01b163454c4f758b1a2a7a745c05d1d151de63818b170eb22c62237c64908dd1dde1b4905c8d5f01740b9806e8d571abc35545d78eee023c3bc45d38ba601ac2eb48898f864032019c02b006512e601e888888df12e42374f1186c63dd24fcc44f13f139de5018e769c270e2c7094b7590063c42394c72916e93c3e4018f0e9dbb))) (q (q (ReplayFast.packedGroup 6 0xe72926c53d162d492e573853d15c949263ff8b58a427484c5865247963a161459d477987061de2922c3830655490e5b38b1d0bd62cea918d2311625490659985eb162948fe5b08b190bd62cda91ec64717dd48ee4bb8b40a4532294914523992762afa91bc7ff16b548d658d85eb167148ce5b58b44a46317ac598522f8c022da2916c32b06620e04079522ba45648b454e858715fd48b62bf8583154548ae5888f7515f548a632e8b40a44f09441514c7d8fba31f24f2c9e50e863d6c48f522586c20d9c1ad8a64a4472e4c19f4f599eb214e2910c06f098237ea90fc2fb0df21c646de9145a076451290ec1a903460eda90dc2c9084948660d180bf022d485e35b9087242b30843f452138b162cf2908c309076d478600c91e0a41f0f8c397881e93d30bec4f4520d8eb61d747a8520b8dae1eba889c203222548262c28ad0a40f0bd446152058ed22122901c7d1065d480631d86c50d4d47fe1068332a28f18ec8a34e41828239028ddc63b237547f620d8609109147ee31d86c322a147e60d38301076e3704149827aa3ef3cbc1ca51f5911a22ec0a351f384520d7a8f8c4190836006a078c569145203c25cfc6d109122e7a8f7c6071f75465e3b99196a3db106c8f5c10d06a947a626486f6a3cf0f3421851e5a0ba1ab25c1c63b1705478e2578596a3c3005c00d895aa3bf1d843b18f50a3bb235444851db8e6e1eca8ecc4c922bd475e17c837519b5262e00d80170032262a8eac2f906ea47128e9c8671089369e1df8ed31b4e248a8e8c25b04b20a5c17051cf85f20dd466351cd882621227efc75d055f0b743d9427f83a20abc13f8fde92d325a430e51cb83d6079c12b51c985fe0bf44ad51c781d20cb28e2c22d0fc20d6a8e1c5811625470639a82a2a27f0f347d1831b20023f7e110913f03fd1a1e3ff83ff0d0e3f7a8dfc7ff237327046744db987be36e28dac6e523630df43fc503586ea0be481a51af86e20dac54c51ab86e22aa27cfcf9f044a010a7f9c6df01053f7e4128e9d9fe6273274dc7e10832452270ec1c3083604340d74e1996321d0c58a4da7987646823bcc20306551ca68d589ab18761de458e87291867312c573427384e600623bcce9d1d362c4c6198b190d76153c587872915ce20242a9855113161f4c3e78e19163e387455c82e706de0eec3bc8da704be07ca70ec72915ce386458f8e9d1d362c4c6198b190d763f7c3f489a9184637a42e38efa9c333a7474d8b1318662c642a78b0f0e522b9c40485530aa2386455c8e1d1fbf1f4c7ef4e1d8aa2154c3948ae70a9e2c3c4048e9b162630cc58c8e9d1c322ae435d898b0fd226ac4d48917174a38748d883f3235d46c610b8e0f235f089456851ad836210c270ecae70fa638741dc8565066138762a9855113161f3c3e981f304be153c58788090f9638741c982ed15a20dd419780ed1f3d38761f883f315a20dd41ab4e198d76262c3e5853b0f9e0b9c1b78e1d0fd226ac4978631162a3864802c6d10d513a7674d8b1318662c643948ae703ea3a7455c836f19d631b44d58b809d3b154c2a88203131530ce6198717162d30ce74d8b130a9e2c3c3948ae71012154c2a8898b0fa614ec3e78d1d0b8e1594588900515720dbc6198b1f1a020a4c14e81f32362387617387e91356089c70e4c3390120fe46198e9d139d40163e9820707c60cc27efc36106e20cbc0768a9e9d3b319447f82e706de33ac7ef88c49c071dd44214da787f23a723bcc36f042e0fe43f4822513522b445d28fa88e5346ac4d589a918461de458991b50e522c7c70183b90a9e2c3c4028c3b1b4e204c58e4e038aa615444c5854f0fa61f3c80291ad075e07941358e02a35b46bc8cfc3b5034a0572802c54f161e2c7c4028069200a0fc441391671df540162a9855113161f4c8df47298aa615444c587d3200a46fc3bc8b13236a1ca43e9854f0aa615444c59005238e01bc8d589a907e2104c568919f174a154c2a8898b0fa61f3c8d783b503e605cc10b91c8a00b1de458991b50e52154c2a8854f0f9e06044c5873723811ca62a985511316153c3e987cb0f9e01ac03687291c062c540fa81e303ca082c8d691c515720ee45088ad108260d7c80283b6a36b1de458991ab13522e944d58c3b0aa615444c5854f161e1f4c3e791b523722c74400820523861c0440883b9238e472c38f8b16a39701bc39d827703e60ebc1da8f6d042e0fc40b98ad123930cc47d48ab8a38f01a413591c5875e0ed420b815ca387153c2a9855113161de458991b5040a1f3c33b847923832c5c13b86f9207e1dbc26551bfa35e0eba8dcc77916263a6e2a985511316081474d91b8a3771b0c4ed51b98f9e158c33b51b787c20f7c03751b5962e2c7c2a78b0f100a2c643bc8b13235626a461185530aa2262c3e987cb0f9e09dc8da83f1104a1d043a18d490df22c5438f914f044e1ac28dac98b04ee0ebc1db8c9f077205d40ae8903011a022c0d1903f0efe2ea404986770ce22b440fa820b0d66284455c4779a35626a461185530aa2262c2a78b0f0fa6193c8da8779163e20148db91b9162e46ec3a0882507e20edc0ba815d011a022c0d1877f012646f61ff8ad0a3771f3c6a486f917860a84271873ea3732c642a78b0f163e20142a9855113161f4c3e587cf076a0ebc0d283f102ba209403587410e862c5c58a8d49229e) (ReplayFast.packedGroup 6 0x1f446b484250352055c96f4d6987e248a404582cd1c1a021c0e485ab019203e408a8dcd06c235a495187e9250d35a64d589a918d6308c5d28d6924821efc3ff8eec9ad32d245b08d6916cd48a691b9228a41b16cc2df920ca50f4a1c5a253058bd62cd2977c42525c306b497052dd85f640ec9668291040e0ed40ab8159010e109296ad237245d483620892dc9bbb3d4490684c70df509369808477049928c658e8ac915c2373c557424da60216cc21385bf082e07248c785bd0ace13ac22e849309421274518824d25dd28c62098417082a1acc96692d50dc61b44981826f1bba08dc6e880171ea243840978a3112b93746305876f1ba128c63e8862f071249b412989ab150231ac1da81590a7235a451852d5882e104c20a86b30dc61b44981826f1bba1be43b792d49cb3262c72c8a78a6072b0c94d923b16ae49c43f489ab21262d02966c2fb25994c0636e848ea5ff09ac4a252fda4ce09bc37c86fd098e1dfa97dc0890efd4be65eb83df1d5d4bde2d186f70a361dfa97ac07f15cd4bce2d1883f0ded109e36e8426a5e32bd46b58ac6a5b3155496c52ed8fbe345a96cc01f09924b62740ce8116194b962dc806ea5b70e1491552c7a2fe2d92960c087258d4a9e0bf818106614a961ba92a6a4f32b0c6b58af0a4df2b9c07f8a9a9f8b0b3442049578b1e160454f4697a4de2c22213c9570d2e06b42d192c1084e2e2441dc51b0035109e4ab86970b464b040d6883b231e37742b385bf0b6616942d0845d0d66128421384230b7a06b441f860b1072005c15d90e10c5e14e401188031ec9109e0d68ddd0dbe3f14308842714aa4b94064810b137d3f160d6860b1f8a107241dc4eb091e414c0108df900351a5e4ab84a125b6153c2d985bf0ace16f48c7846910761b8c1ae869725ba4bc474984230fb6499c960808724f24a9234bc08d01164bb4181864b1d261a5c3ea52f1859a108a6eec26d0032192c6ee52ef826e26fa976c1a9034a0214975c305019120ee4ab92db08d2159c24e84a109261174371883aa5ab005c7d8483ba31e16f42df85b325aa1b9441d52e7878635ac4018f2f07254a963e885ab019120ee8c785bd0b66153c433883b059a4a9241dce9310821f243e6883b24ce16ac20e910125bf032404252d58d66106c20c92df0d9a4b9c3b7926125a94b9e6e88e9325ab438400b82bb21a6008c29c92ab900618c47b252a5883a4404973509d98962bb27e2c41b083249840e4801714f23b049558fc492af4a940d6909d12ae16cc96a52a5a54a255c2a7909d25c2108a973c19f25c704bc4df52a592ae16cc24e8493213a16f422e86e525221acc1ae82bf05920b341f888610f6a48bc95287e125c542764ab85bd252216cc22e86b3213a06b441f883d0c16124c548849d25c61b94305883f106e06b497392e980364a5600c9294a5cf0afc3da922ea5c718bc358923aa13b255c2a792e10ace16fc2d984a1213a1b9497152e586060c14044522fa4e248bc5b5865d17d2270c4079246a5a349c496852e3a5be1072970c08d034a25442d852df88364b760e492ab137d42764ab84a10b7a159c2df85b30a9e023c04582cd12a207242d8815b017e04bc84e8841018a1b343648866a45f2d145b18f6516b9255e27583eb091e414c00f8555259e48bc2db85b1035a255c96ac611011e108a4abc5550042007c41b883d0c1647c440f888712ad48be27584a1091e12741f5845d0d664a4496a92db035a4b7c00d92dd245d4b7e9488b59057e0b3404781ad0bbe0fc4308861f0f6a49c44078ec916b54b6e1f592db091d4b7636f86cd24514b6e2aa801f25b34b3c2d84c7998f2204a914cb5924e248ec91452d796162c742c08b62a453203c91489c0a5ab4a4400f92cf0aaa1acc2d881ad106e20fc3058603003647c42ee82bf022e05fc0bd87b5025e1b949388b5724da4b4e4d592d19876203c5ac52cf82ee06940ad46978d2e1dfa966d03b06614b2e371885ea5930dac3f452c7802e4aec76052c5802e2832961cb4516ca4a1e5b19287169d4b061668e0d22b93e9e4ae8fa712dd4afe7e6913ea5472d9495187e8a57b2d2c3a18b549a8b0bfc6a252bb96d2180400d80172573262c95bc58112dd4ad63be90cea5672bbc3a18af2a5632bd456382e707294abe573858915354ab617383bb07294aae097834f026d4aa6047841ca54f0be419752a5a4762d5c5ad9241139e22945ac8a3d0cba2daa951cae306ce2b2a950c0bf02214a7e1c0832ca53b005c0114d158fb6345294dc36f06c62b7a94cc5550aae022294bc01b252b005c4a2529396b6201c578525f8172497a948cdf316b14a3e598857f16014a3632e8f2517d2492c4e1905ea51715542ab8086a513022c0478610a50f24ec5ae52859616162c59d528396164a062c08b1ca4ff1604582527d80d601b41f6527b879a2afa93cc34f24ef218c3fb527584e207ca939c415082e0062938ca3d16b149be58d8583155949b68d787e8a4cb49645825237a46e4992935ca51100e2bda920c827104a48fc3a19240a4d3163c54d5267859a0b1437c5265a4922d9a931d17f1619498620d84190031497e0b9815a994b0b9c652525d8fba1ac40f587d4a4b72c145ab92598b022c5a92bc133026a05e407a525596662bbc5608ee3154d494e5798ac5166e3a545555251960e14f458c524f8fbe)) (q (ReplayFast.packedGroup 6 0x4d4c34b52cb89d619b436e847b0aaa168487685b907d616c400f849d24b6056c0cd92cb0c59496e33684eb0dba414c1f5847b0aaa168487685b924b54eae1e68ac6a7430fe474f5365a6ca2d92981c7d30b523e1a92dc06f1ad2496a96ad2bd16b54ae600c92b8a0e330ec7d8cb5b1f5e2b0a336c6e50cd9295696682fb05224e82336c5b30b7a1684275824d08ba1acc83884770dc611a452a866d1f62219c98187df10893ec62d9918f25aa1f443258f8702b23ec296ac5b30b7a463c6b485ab2052474a838c5b30b7a093422e86b30dc611dc2348a5520e248ec96a52c184464cda838c5bd231e3e9c3e8864b1f0e05649c14fa79ad209bc2d584c725763e1c83883b297bb0a4c37e491f966a2c14333c57f162d168637285a08b5f0f7c5ee45a18b5e496c2d0844f0b46359c9d38b690b5f11a42d0c5a50b4213ac1268a550cda40a42d7891f25462f5c2de866725760c247d3491f89d6169481485a10bbe1acc9d5847b0cce1b543618309060e247c04292c0a75716948c792bb1f0e0c244a252bb860e09ac1db45af849a29542d185af27561f4418486fd1ace2574042826f231e4aea9d5c4eb0b4a40a42d083b70cce09bc8c7848e92f71f6c4bd53a98a361df29d3c6010c0a006a9d2cb071632160c5554e038fba380a9d1c3f315d94c863ee9320a74340ec1d7539f87fe2b7a97fccb915ad362e11482ce9a17143428d87b492cb342c41146678cce1f524adc7d710a22a322d7d03f0b5e364a4a1c3071b15247e4ae8943123e008c4ad896312ca1d0c97f507186120e8c0439070a73b05f40644d93860e364a4b2c04100860d841b3835512c94e6e0ab83b6a7330c243ea539784d607ca9cac7cd060e4e4e0438089010a4ad28bed17d15b94e461ff8ad89b2709dc1db466d94aa093417d866d09d6159c8c7903b1b264b329c7c3ff15b54e3665c8ada8cdb295412684eb091e40ec6ac81590cd93f664b78fd912bd4e2e58193898b022c529c3d1c3160149d693a8018a5ff1ffc633483b82ae20ea357c6f71ace1dfa336c66d05f611d481d92cd075e3564357826f25fd4e162bf8b14a707021c04480851eb14e0649d8aeca6ff08d41ab537d9a660d1a9bdd24d16094de659d9377963a4dd62c38aae97172e2c32e4f019e02312a9b9c3f315b14dc61f98ada94ab1b9452a536f86fe0d629b6c33106560e140794fb78fae214c7db536b8b7a2da29b4c5bd08ad442e8858c4aa6cf2944409536595ea4d8e6258cc517994d863a18bcca6bf294440983bf15f23ebc55a535da6a22b929adc813077e33a455a5359877e0f3455a535785fe25729aac10d1ea14d4e1b08134a6a31604573412786ae049c1af534f9d163d441aa534d817e010274fce9f15f14d2e1fc8aeea46b48d45b2534998464c245ad4ea39d462c32962d2c510454bd65e68af725ea2baa0c5c4c703154d1e1b78acaa68b0aec6f491e09b0b0be41ba832a850f1e5c14387908d2f1a5c4abc9571b090ac61cc82b107294c36401930ca6874c9c0374c15982a278a52ac6dd14a94d0607f8aa2a583182c960533fa3ba07f299ec3f3159d29569518a54a65f0bb456f4dffa19e37fc4db48eb91d61fa2996c0b70081295652a854f091d29569148a54a6332ae4917c589152d35ce58093191615359e37b82c70df9295691786e30da24cb46b9848f1ace022c0d581a7265e295497b87d1219226fa997c64b25ed359e371922f0da24cb46b9848f08ba1acc6b38611011e131c37b86fb0c5e1f443258a1904f2295414985672586491c52885df066216940648e4f137e48cc4dc810b1eca4cbc5798add139a3792962d2c50e862b746f28af2a58b2bbc6f28ad89eb3005c87090d300323d648f04d73a45e1b443718493265a183424e8dd108ba1acc5b492ab1ae61f448c785a3264e4c2c962533b803228326b9d22f265a124c24e8dd116d218348c78d730b46192c96293398ee23832998c01721c2434c00c853900461c0c8c9532d8dc61b4499890ed08ba1acc2b3918f26724cb417e82ff1f614ce69619247246626e499789ab1ce548269048ad4a66f08040f95335839204ba999c08b0efd4cc637186d121da093422e86b30ace463c95591d30f9a1f7c9969247255648cc4dc932f13564a6c3f4532f98d630ec9948d6b0e06464c577532d841a0cbc1c089bea657205c409880321f54ca65798d6b15894c9e3b882690df14c960aa8084a5572bd45a28b63169e4aac5ae52058fba4812991cb8b21594a86114835706be0dec95053218eea08ac358522f8dc648ba98fc20d06554c7656b893b15b94c6e8568abca6332c1c49d8b02a62f2b3c2c58ad4a45f4a4422e86b324521b4491d922ea62b14544a8531385260cc2988c86710854c3e1ff8acca61b0f0c1cc42738c9609cc37c530b8c9609b437e414d829a05540378e93010944265369108a6132c5c59a92dd18fd4c1e59c8aad0b1a2c22980c36b25362aca96fc3f915ed4b761fc8af0a54716f42475287802e056a914c5b3091d43de87b8abca41b180428e483b80322512126c6e50499109e16282bf05450936213824d107611a492d483b889e112c2aa86fd24ce2e241d585b1035a20ea776cad706ce2afa6b4c26f0df9093698084772602093427586e30ace109c22e86b309421b442de85b3231e16fc2a7920d25ba48a497e864b0c5e) (ReplayFast.packedGroup 6 0x52d43e487cd0fbe52ac3f4926d06c24c04a2994b90656083497254b992560a4c1f654b795da45e456b54b5a86a529c6e8849b0dc61acc42494ab0fd21a5c1b0804b0c5252cea588135209610647a854b1833e06a409a54ab935652ac61d94a8a95f1c0c82f54ad85763e2482f54ab90064d7243ec9ab135230ec5d2887d2953203c40983bf21f521f63df880310fa2b327c4c01700323e2429c54a79ba22da2a48d25129222b725f2c4c117c952963f493d7137248261b39208a94344ac34b4d1f8096347a24dcdd1093649926e8c6e32941126ea1a84c70ede1b8ca5384ef135e5284433852d1ba2126c0468867098e1f3c2d885b90c5243e492f94a4a94f1b8ca5084c7286a1dbc047808d0dee1bec3e7864b04f216c403490fd0c4a43e492f920d0c52126ca52c12f0d2d528e5858583163952862d98866a93f105c04294038aae500aa4ec63d276105c60cd8171250d526e27085b0a7a3200c9e8549997ae1cbc80e51e9943a1d9c20a91e9292f0c24a455057a0ae2702a27c4c7289d52566de93b09daf0efc4018c3b122e417c1c987011dad524e20c8ec0a9230bb4497548f8032006c29c548d8e824732a45c5a5275d47363ef91cca9132f6c3ef9487811a023c3b2841d108d340e943801b1a05521620d90e0a9074a4463c5481802e006c99d547f882a381c04350e58fbe4392631c14918c60b5aa3ec0b90ad151ee3e6832ca8f31f7c421912f24c126862aa89a0986730cc58e5477882e49cc00d9475802e25ba8d2c837234a16c2154c86f132e1d1c84382a90f2500ce0698032a8e7061c0df54718c623004019865ca8df2a9c2c78b02a8db43bc050850f0ded51ae1379058a8d317048db881ea8cf0b0c0f48236a8cb05640444e37900e38daa31c5c31741518614e829904a5517e8c5945d956e516e2c08ab8a8b30dbc5605457966e162c58354558e4a00dc16c916b0dfa14543bf5435a86a4dac2db9434a8a70e0407481c51b99513e4cf918ea86b50d4a278e4ea8a345c48c7544f8dc650d436e92c3163e16042d98b0c849b03b45be824d231d513649d8b36a8972a9c2c48b14a89316045814f9f8aaa155c7cf544786ce33c2a22c58f1555510613b81f2a86b1b8c36e92c3286a48cca2094439666161458a5441a886510459d544392762cdca20c585240d50fe32581f2a86b16cca1a543d8fd250ee63291bea8730dbc54b54358dc61b74961943527154d865af936115ed50d637186dd25864e1c36e86e3258650d4a1bcb0712762c2aa1ac581240f2c6449d8b1c849b45c41264e799cf2481c43554338e324ed2a18c217242d4e5e18393968733002417981d307260e641fb8148a85f0c1c1da542d858a0ec2a15c267075d29e600d8a78a85336f43ae8e0ca84f007407954259a264e62a11c2e72843231429e8b1aa83f0f7c1378d690fa20ed2a0ec3bb06de10baa0dcae705ce2ae2a0ccaeb05ce2af2850c303214147a68f494178e36463aa0acde91569504e1c08aaca7f30f149fc42b5a10e0ad441254058e365012a08c3d9041a0bec19543c58e1e0f146d5540f81121332a06c64b2762503400c51d9804219248ec540d8eba09caa05c20104da0a8aa04c6490992267aa03cc4b15dd4ed6260903ea24f0c249da9127002d45168a284c10df945568aa806ea28b0bec8a2806ea80b0f6416f826f041a0a8a8f4ce0712ba19248f44e078c960c1c703540386124ed22bbc4010aed50063a684830d154ffe843821706ad4ff6208840f1d814fee04a8097086913d627a868aa7f32dd472553f7928e01229fad03b05f64fce1d883af02a24fa29f8d3f116053d864038f60a7e3162c59953ef8e1e0f3c6d549a18c9226829f6ca6b0b1629da9f5c7ff0bda17bc5c78fc9111d4fa6137806ea7cf26ac61d8fc8a7cb30ec9f1c70d00bd3c8e01e803b0d2134e6359845d1a7209322bbcfc91e45110e2808577088612129f0c19b02e2027281ad03524fa36129efcbcd15c94f762c08b0ca7b716c40bb8902a7b3042c02053d796d22df44df53d58c6e1a2a5bec54f16f94f4e48c89cf07262094640c25f19014f461e182e707254f3e564836715c14f369e58c1b0ffe2d44570874322c54f2e413882322fa1d0c9c853c9a57a20929cfd39f16c94f1e6988fa8a25f182c89753c58752130c2d84fa78c7a4bf47d353c38822103c00c53c182ae006282cc30920b14efe1098bd6a77b132422d86f70a321aba9ddd03f04ee07cc26386f905961dfa664ccc910494ece8c793b2a7732cd49dbc585162d4ed60ac8f87076216c48c792e5030213842ee4b97972e02229d9d2e516d13b0600b8ec0a0630c048184fb38eba3eca972c5b525c94ec6263875b0ded4ebe7c3918ea75b0a748c753538986006a87ec06d21f94b2e6ac83b5058a09ea92dc87111d1414e14e83ee978318fc32080408cdb155400d81570b611686368824c88af2b442c08ace849b1684126925b08ae2f0492d84570b4219b427586dd08f6155436f83eb0b6216dc2e1801f20a64b2c0ad808d0d5e247a965c5a10cda13ac36e847b0aaa115c92d85b707d616c42e18bd70942414c1ef81571a2a207c0e492190fe204d491544578cda115c92dc6e50cda1b74275847b0aaa007c250849d07d6168422e86b321da16c42dc92cb24b643e40ad819b0c5a215496b92ab26ba312c4e08c650fd2))))) (q (q (q (ReplayFast.packedGroup 6 0x3df45cd4247804a091c3eb87f8a907091c9bdc025010524f6a4189c126f62312123c247127a5132747ce8f139d513659d8b311666513459e493d927a4e14581493d9cd2091c49e8e66a9bf50dc58054dd918a46faa6dd1bf1a624412a6cc36d01ae3c0e78191bea9af4c246629482a9ab14f4a69cde91c6e27326e8d4cf065a0cbc93e8dd0a9a301ec16b5349a69226eaa67c0b902e603ca8b9c3870ff1091e123922aa0df1f6c8374247870e533487e80250ff21f2c87682470096222c254852f0f5a071c12e80210429091e3e687cb0f9243f48b9802528f60cac0bf85dd09de138427380b30b62497c046808b0336286409a86fd0f02091c3d950dd96ce4b7c86e4f75a6b62704462853d1ee9533601287fd29970e1c91554c98afe2b42a63c5eb2215531601287fca9872b9c57d8b111d2a2a7aa60c8831dc5031606294bea4a7494c58354bf803e155c98085b0a97b3abc2e08886a6d34da457354bb8afe2b3aa5bc857241e2f5aa5ac57f166552b65819385166526764ce8fa8849b21043b7824ca9573d4400b9256a94f160c55754a58c6214f4462857f2831528e1648236a9272d7c3a18b66a91f2d0c3a18b48a0f70244134803720f54cce0469332a90b2bdc5858b6716762abc56492df1d29517ea518aaea8472c34a03c0d5163d4ffe0428089010e340a012c6e5004925fe022808912fd4a7600c929ca7b701046075381852e0a64198499185aa26426bccd79101d4dc69988af88ccf199c59a536b802e523a9b4c57f15d54cc69c08af2927b24f4903943712764c2e2bf8b36a2d327046d551358a2202ca5bdc19f0c5904f617686310a7a22a43e38f2510de118c230868b0d1a363c241821d16f604f45c740b3a2d216c2012c6dd004a02cc5ab480d97ae169c392930a81674da4012880d286a1dc43b78ec1169e2d1431886e315ea2d743598b6310061c0c82f83bf138226ec9a788a5122a317432e80b30fbe106c42288670b6650d43b8876f1d82106c3ef8b4f168a34b43a08af50d6644d41ba82f927fd44d65848b6310062d3c5a2863128462b1a406c025101a2d5a019c0d900653e4608080d31f213f0e48c8394901b4da40128b4f168a18c43718b5d286a2d8c38191350f9e14ec7e18af516c6200c433905f101a270492d932f11894aae5f289aea3ef0bb440183bf20be0fcc8fb525b8fbe493c8fe9493109144d60128b450dc62d745b1870315ea200c359880f255627044dd891526622d8c5a28b4f16ba229462e8af5100618c4a1a86b3077e4d3c89a92ed0167293c5078adf05da0fcc1ca8393118a074c75f843f0166496a89ac30d16c62d145a78b5d114a317457a88030c62293c50794350f92192c324884112ba219c2d980a325ca2c2413e846128420bcc89a533196c62d145a786e316ba200c381880f138218c456382e7266216cca108b08a69f0b4c3a38990a6632d8c5a28b4f0dc62d744018703101e27044528c5d158e07e40fd82e70c6250d42c98b39249e231456f8ac70786271c44189bb122a200c94d83f308624ab49e881bb016621d2995d37115e14c0628a84cca5732c5c5f38aa8a5532cd40de8aa8a45b084495251d986d62b6a8e0c08d255144a63ef84191091130e046801f0986056c2d84dd1853a05d40374025804a16dc6e84875885e10c4153818510e9403656a900d159d3e2655f8631158137661738ceb077650740fa839305a244a26e8d36b004934e661d92789a4f0234045877a940316e4481487d8036005c95c480d8ede127605b92e489371dbc6ec40bf817e526c6934497a1fa13249ed91d8804b1b7401240f58416021205bc4c7133d009601285b3250650d4371849b004a16cc359880d0e8221f46e887e927163c6c34b83610b6a012c5008d39108a1f243e68f890116070c3bd92e50c5a04dc09a8069093a125c05b89a1008203d4100826d245a07cc1dc8217265652dc6b0cd61210d3e263f483611e36417482581c528be52d40378771058e0b04a30820d238134e616694b1083928063a087df1a7221144e089c3059a47c4930841b114a265c00b8f89266228043c84dd18b6652aa69cc7df108a0b348f8841b295921f62d9876f0a1e146439a85a129412036a1a86e3093600942d986b3108e21043e6880d271652ac3f48f1b0d2e0d842da804b296652c40e28a9100de517c106946106552036a1a849b10821f2437180250b6649942da882c849b1f7c42282cd290900969238b69286a00943ef824d286a00943ef887d0e821b8c35994b713522e944d8886f132e26ac61d8c6b265652a4a0387bb0f7e200c4068f23183a464c3458af314ce2b9c566848308761e4c2148bac90fb50d437180250fbe126c423887d049b1acc3f4926d06c20934980487d93522e944d58c3b18d60fc435994b7265652a43dd87bf1006203469c8ae7159a3dfc1b58be7156a2df454d482d898e26ba012cb69286a1b8c24d884510820b343a083f10d66153c41690e32902069420d85b10dce1684a5294b7135626c443e8c3b10de0094a0394a9210e18c4401868b14ce2b9c566848309022dea416c54f0ede14542d880c5259d126e24d8dd12505126e6e8938b24ca50d46e8849b0dc61acca538771106a20b4a5587e906c23c6c34b945f269e4b2422b54b5a59229929a7d34f021a0be412154a7a86a529c6e886e30d66) (q (ReplayFast.packedGroup 6 0x1f2483d871d0ce6083c5eb507b870e1fe43ed87c9009632c42e085c317ae206c40c9455281651b483d84ad07d61bf2875cd3122122adc567910519da03e487554db8afe2af2a66cafb153a33dc56753d3963e2be45588ea315c60bb42238cf6a6f7091c9bd8859123d4d8628884aa9d1f0fe45e68e8f26c1494e1fc9252a6f7091c2db94cc97a34934123802510ae2f449bd8a691cad4dee31e91c89caf215c65888570e2e207c5eb8293175e4a8ca5b91090b6e0a646eb81c7053a0ee42e180f724524e843f987c90dfa16ac3e687cb0f922ebc3fe8361095209040f9803f019203e4a11880727a634c41a0900c97a3091c42b80251cae091c42b8cb1048e52dc884924d24524e84a5b8bd098d353b491d85c317ae31a416f881f0f62375c1dc829d0e821e04165825506c24deca61cab9157a53062c38a96a6f7508c41289cf11fe231418e853d01ae2a7a914d22915c94d86a618ab8a6933b8c4838dcea49b091c01287d721312f4656d8b0515860eec5e88b16a393170439381249b33366457d50398422361267cc54919f1345e31e8d169d2b082c81c46898d120d1a670c211206e19d423591c897a32aa424bc0d706ca2f42126d4b51605091e1238025092e338457b8b51163a0934a608b671d2a524c5e689cf1a62536c7c8ccf726922aba126cce116a22c745858af7092e009456482e7077653cc7c8906f155e228c47d8c23049a4d845b3424d8fb6214c1268b589f232bdc56483bb05ce2c2c29e8b5114a62b84a6083f306c63e445b3926b26c2273c4ea88ff118a220c192900110d133860128ce10242091c6708025249a53d4578524d804a091c24b8ce129824dec92694f58c7a0e0c81b87cd18c14936582924d14a22d6c95e8bcd222e273c3808adb05da23143178f76a16b0e143fe4ce1804a520c6704d398b062a5a06ac0d516193386a7994f514a2125c12391091a723384577924b15f22ad456683ff29f133861df863d004a42d46708b1915a22ae458f8743222e46fc38088ff29c319cc0fa8d46a16b0efc31e910916062b045a98ad9294a0d8c5538dd1237e0e1c07c88ff1a8e0c740fa80cb0ce604c40e2890299c3338456294fd15953386670853d2212294485a83f929c253f63a19362a9c353e456e50b5804a44242c98ce10a7a18f41df8a5116c22b8c74f83631f2242d43808673041e4b9285ac363077e417c85a91f7138226ec4e380d9118a2454441863929c20e4aa7bca5129ee0fe48b994fb953253e68df8d31118a1a1c7d454f7a2e62ac2670c3bf161a2b3c583874319c134e657894f329ea4b545ad8bcd1a722732a7ad4c1092d53ce24b824726f700949bd8e94a9e3442457d8ae715722c7c1df94d925b62a7aa77c36306d22a5a74ac85d0a6e1fcc3fe862d0f923a540e292e517f21cdca73c2970f71125e24b8e6ca98f1d043cb535b9ace286437e4497804a091c24b922b26930e143fc87c90f9a40da24bd4e714a20094718849710c632c4a768e57298e44242c694ee892f539c123802524560e1c0258cb10ff21f243e593490e2a125ca4e8673038e083c25587a30f5a1be47529140a69329449a4935aa9df0efc55e94d91679531e5518a9f298e2ac2a76caff15f62c3455b8a9d07f23b9472d8c7ea9d70e146cd54e986f2366aa73c7d7048e532ea658d9aa9cb470442454e387e62a62a70d13b10e95316769933d870e366a769d33d159e2a741b48aff15f62b3c54e8ed31117241c67b424791162c2c58e853d16a22d1c3188af7048e0094a628b6724d604b49b089cf139a231471b82ed1592536e0908ae0825b21743fe812d1d29531612394c1804a50da8dcc3850ff1374617694da911737445898b3f15da222c12391b910a62d24a479362a37300943fe837d06c22bb44018ad705da4e8c1c38383154a2afc5f38d31237137464458247004a3744577943726e143c63ed83790fe937466e88247004a530402586258c4a43c425654c19ba2009496dc3870ff93746123880325b6222c0128dd1169a2c545538703077e20444e08d3119ee3bcc56c8e5710a62d4ca528c2b158152961df82e729b133de176836919ed37460128dd129071f6c8d84dd1848e222c0128dd1240e2c7ca1bc7d710a61fca6e8c631048e4b6c44580251ba2520c42987ed185650daa41c63125b6222c0128383286e1f5c3f94dd1848e4b6c44580250ffa214ca1b87f9004a1f2c3e68dd10b6218941f584a308a214440e354378a7a200c88488c51382417c3818b6115562b748318ac4a5b7222c123802515ca2c0c5808b07286e200c35a86310e062c341df87d710a6210440887411382270c4528d2d132e1974345879108ba11f428f84a2a4532b9c846c583153527b658985831549222e12389ed004a4234096c85d0a6e30c4096888b21e312ac2249228a11b00940418e9590ba14dc316817b25ca0274046808b211a1ee43db871b0f0127b6123885d2989091e4f68b0b048e3a541c18ac89d2b2cec57b8e95070e2aba74ace9507e60df457049ed93da4b6c12349eda906091c4f6838721e127b6a6089ed29c22cc24f6d4c113da2c4c2c18387154927b6a6083870c62538c5628ab5157227b440194a51381538e2c68a9b10060b9c7ba54c195ca2c0457f8ab7160e200c5cd837d070e271c99e94c1153953867b38b3728322c4455e86310a7a) (ReplayFast.packedGroup 6 0x208a06ac5b70c06177c06a8b5322162d4206ac6310bbe180c27487c30f821eec30280d50c3e1b9418687fd19620df49d0933129e22c72998d4a70b0653ea06acb1f16ce2d2436c80d50b06431ca7b802719624bce025862320954a3642e86df0ffa14dc3dc82450ce51a1e3438fa4a4971c546664c6999020c8430185df18d22c0c58a8aef29aa2d4a846c6e125b531a664083210c06180430285df18d22b9c92582bb15f22b942db8af724d60c349468af326621d0c36c8823139e2314884906f21194a3657b926b061a217466686df0e021ff46d189c1118a44241bf908c98d30c842db8c68a1d71b94718ce310fe5320e64194cc98d3320419086030c0218142ef84e918d22c7c8858b1c9c63009c3fe4c698a7a0b9c63483c31006230c49789bb11f6273482f93450e023334a698b5b16c21c0c4518b491562431c36c863d29c22b8a666c85d0dbe14dc6664d0d91462a92619c2dd28e913a6586910b16150c8664084e9295a3b4c306860b0fae18c431790eb0642212c6868b13162e30cc4c54d0d90961f5c318862f24a615fc5988b3518671c743b8926710850c868758e310fae18e431b86310f861eec2c9922b251a27cc5198b1118660eec4e089bb138e343447f8d31122a220c5688d471ffa33b41f983631ffe06ec1909362a51b48ac3eb86310afe4cf459852538afe29e2875c60d0c161f5c318862f15ca2c14580855d0ee248ac9298b0b10961c7487552538fae51e2274c4e9295949464e68de8a1d74bcc4214ed3a1d648aa747ca791c8f15fc4c5455d802e006c72344e99c6232042ae8ed309d23a3c875c04b0dca382c30881ab0342367a747c30d1d42494c3a18e8e89d3320476984e9245643ac72b8b1ca393212c74c50eb9cae15fc59d50dd86da2a62769c5df061a3b4c58688071bd253b44e789d5110643ac7bac7db1a193b4e2748b0b2456395e4258cb09c8f00644b74c5586c6351c18e81f91c8d15767188c810aba13a42ef8ff318aa31a442b8cb098d32c74a6a8b6698ab0b9c1868c55127a215c53493a10dc2395c9498c6898ab437459d455d89d22c2c49e8ff30ab924f642b86d31faa47222aec8570dc229a472b8b0489d338c449e880b09d2218c7698f750aba0e1c6ed44e9927a1f5c2748f75267a157640182e7293a494429e8b1318aa1c0c2ae928c89d3182c3eb880305ce24f4582922b28f213a2822c01f00420c2a274cb0716021c0c35a928d0dca32c4025845d106612a4256904509d20282a3cd0c7298924f671885df127a3b4ca3c853d293951e68858b1e9da7177c8858b0c927b24f4305860d1da621446588f74a8eb1b843d84f7590060b9c186949d0a7a3dd45884ed390a21f5c3ac884328ea32c476954758eb24394a3c91f128e924f640182e7101624f2640d4f30b6e3202861c9cd179932061238b4f29f22d5c3188b450c7218dc3178af516c6200ca798b1b161214f401286971902540ca7f816101b23f2448189c11aca23fc2b090c31d65540e13e92e4a9ff2d745b183bb05ce293c5458a0f29fe2d943a19117179a1c244e788ff2a0153fe5ab8b4516c6200c1dd82e7149e283c2c98ce9138226ec47f8d31122a0c84474936305623ff409c8adf1c3a53fc500849aa9ff496c3b88ec0864323541908870a6c722fc4748ec5056132061238b4f29f22d5c3188b450c5e2d8c57a94f3004a1c54a7f8b6507f24d8c6408df29ba714dc6e95501911a224443588d50643034c0ff8320a9ff1c54a7ec8550eb214dc3d754f9848e2bd45b1880305ce2c6c584853d29eb230c4dd8c4a87ef0fdc95654f3848e2da2a6cc70703f63002a44c3cd29b140ae787902aa66b012c99a5241904249026d3c38b1b4d469e00e91a6a44b3d449124bcf900a2f3a24bc2e5092d4e561849394a3f306b48fc51538daa454aa0fc725283d2dfe36e8b7e8b3f14fc2cf4e6f85d639ba96ac78325a934163f08d04a5cf216c9078d1a9d631da43eb88531082180c3218607108606b45488eb1219e0b1437f926709c6453a911c341020604049115137a01e44da2bbc7ff0aed40ae401902aa24f05648935013812e404a4cec363133925fe01f897e9be70b9c9734c799be631e28d3d1a702bd48967459224a3071f7c8c1499ba01e266a9a7c6b5269d0aa635a82a8a72b1f449ca52cb85f64b2a950c08b25413d6600d8f58a4bb191c92e51f9811647e28c3c06d230d425635b90949ef30bec7bc42198c72086293ac84d29112e5e94c8b9694ab01b452a5105860e49d22cfc8010b3d43463ee90d09ffb0b948824e6f8a863ff2730ce6f1cc150a60349428a8ff1dc4a3f52d58cf64b529bfc7e126fd4c36173930c994b200c652477985fa1de28fec7df23f938763048e1c9a0b191c682518189de4602864c553219145263ee91489bfb192c6fe53a187164e825c1c7e1170546d63ed91b4a29b023c8a6526b904249aa5d4c44b17510176150805ca93b0b9c4018f7d1ad551ee04a8097086d3a9e38e8ea6a8ab1f7c85082250832474210cc74704321a32a05c7471f461a329bdc745171d4bee200874f1051493616b843297a31c54a4e4247848e16dc9bd8bd1249a091c012940b22ae48ac1c287f917ae206c40c87c90f9a51ec19580e10522081c5d786f9010e4beaa05d24d048e4dec5e8802520f648aa747c80705ce3a3a83dc3870ff2))) (q (q (ReplayFast.packedGroup 6 0x230c18e889d0c6e18e479d4bd18e821d0c7418eab166e2cd438a8bd10ce63ecc37b86f914f20a440ab931d2442155c18491271b8206ac9ce409b9d16006c7a88a652062026a8d2d1cd15b941ee1e485229f3f24f4a41907b16c23e7c95e507ba90624f47cf92d49f4f352437f929923493e7e38e863d29061b64338846b1f4e2f5a5e0d07b139e270405794ad157a1f94634859917822cf4a418b3b296e2e625e0c7e518d2166441283ff15aa0fc43ed933d06fa531411483010fb60d648508f9f2922401c6538bc12422534e7c3827aa9970fec1698434a98b1f6c1808356a93f2d9c9219162a0f73be4a6d8ef9293e1e0ca6280af295a2cf4698853d28c62b5417286870eee2cec551907b1cc54f5624093d4a98b523c05754b78e022cd431e9385093651fc53c54a78fb60df46cd549f9df2536ca53949ea95b15fc77c54a79df215fc7f98b36a93f02bc6988ef90a7a48ac2bf8b3d166e24f459d8687218e2b52343c2e506c61a1c9e9549d8c1a526620b8844a16b0b944624ef98fca31a405790b51df22c0c3a1948f16193be605787e518d242d4a478ef90f0648ac83d8b049df32c3457f8ab71df22c2aa48cd1506fa3e7aa47c7d72995520e42592f8a16b2adc583893d161635cc58691bf160e24f458583cd0da623fc85a8741160a18f438a8bd11f6619cc37b86f90aba07d498e8d470aae345456750b5a16a2bfaa31d0c7245542d6583893d161635cc5868ef9a16a01fa6b9c7d712b621448978d730aba183471940af9c56518c0578e2689d3220c21a40af815e520c77c84e9245641ec58b5483a8c652d4a3180af1df21f94634948f167a16643729491139e49041ff9482a9231b942cc86310a7a23141729483a9062b52a47c57f28c541ee372907aa8c702bc77c84e90fca31a457d8b0315fe2c045868b070e8617ac35a863114d627bc3728b0528c6273c6988d2d13325004240946929062b3aa34c2e507fe0d8c9115463a2c620a456783f1060236e45eb4ef989d21f94634884b28d2518c48f4d139a2639fa734c2d30f2513a605787e518d213a45608abf15922b1449d8acb0fae2b0c9c2923128fe2982274c0af1df251342748e68a8ff105ca3c5385a70a0c240ac8feaa8f3055c6c9947781161834a4f9475899219b29c2c77104ea51fc324936f89921bfa918c60b00ce131c3b78d49253216c487e89a507561bea77cc7d70dca45cc9154d73882a51da274d44d1cce1ffc6b98ef9167e48c4a4784e89df34e142bf92069def43f44d24e9d9a5a34c41728fe3118a151c2a484b910e21a2c3a2889c815f1f9463480af190b215ca4c40af9c5639b47f98e670ffe32145378a33015e2bea642cff31cce3bdc6424cbf898e1d6c8328d49011132167f98e670ffe32143f28c6915fe2c1497984c70eb61f6c1808d4920ca02240ac8de119d20ec44dd83f1197d321671587e518d23fcc74e8611035606b42ef8c851cd938d61848dc11f0e43a40644c859cce1ffc6428afb162233a44dd8c230b1a32e454f8ad10fb60c049b74c859df238d4a5a853d0c6215fc9e98c8515a93be69798c858fb6321274ece2b1cda3fcc73387ff1d3a51d45378a33015f2c545888b1319d218c44e089bb1a62308c2c68a9f015e3be456840af8ffe0b941ff836327a636c41a0882518be02bc71254759d3a3fcc7338ef79c6a52d429e86310afe4f4c56a87db0b063bdc55153d38ffe0b94a6e4e9d9fe6399c3ff87e518d22bec57f8b0525e61f6c18090651d3a1ffc63f807f07e21d04a018e0712dd419632490649d931ffc7648b98a6c30b948814e8f9d1e1572893c08b02ae16c42708de121fa17741da817f224e4c74266802104f54c76264827701094bce57d8aff16162b3c58690b7216b33147d74f91a40e2c4a641d31d15c11f0ea6f8b0c848f091c30287c3156a2b9464193d315ce1b642c18a9b070a4bcc85a4c83848e180c2db8aef15ee4dc4619c6df1e511f0e9b087c318662164a5e4c33a7a6091c2ef8c831bd2273461d8c3318962c72619c5df1bd2273c69886d918663e4457053d38fb653a2794c85d19c30e0c3fe4c83848e180c5ad863d07061b6c67047c38f86320c2db8b509907091c3018b531867177c88547c3a6c216dc12386030c0218142ef87c3163e2c74589898b221a481c380885d162e1d7461947c3848e180c63a85df0f8618c45a3910b169131d6401880716cd1f0e641853d048e180c2ef8c751e521f0a9b1c7970e0a149a794c7db18c11f0e3e18f291c462b8449d8ad69e532d9c5a48ae3077e1c0c1768ccd9efa204263acc83048e180c30086050bbe217463a8f290a7a388c5328ccd15c13ca642e93d30dc242d2641c2470c06177c586880726c652dc42c8b0722ae3ca44e78d311962320a9b1c2470c0a18042ae8603161a177c58594df199b44343808ccca6c3091c30185df159616dc8858ac898d331a45b44e23900e0bb4711535784221b7433a8e95206e11ac9ab534584223a547755331a1de4d82775c25d04b20af411b4cb38c7a3baa634c32118d232cc715524b8706366a640c2f9206d31a676982468f872d8440393cb292227323e0d0f5153d0c8606a8c810642180c57a85df0b6e2d948858b6286432da406acc810bbe0c8430286010c0631a43dd80d515de0aec3188aed15e216dc57b8af924962bcc3a184e99d3a) (ReplayFast.packedGroup 6 0x4bbe31f864101112eee5dd924ca4a71cec24d524d972e11ac0444f8f8b6e1b640e0c60502ae500c08981af03823e3c31487f2950348c45409062a463181476f4ca186123282540c4c70b7242ec9724623a18e1b64057804b25b60e1c42c8a810116412c3119403022e495a540d1d1046e08146d08a8104b9487e3ff8827198a36aa908c7cd0f9209d464f520782a2126a847c7ff211d468e14c83aea33b36647885157853e08528aac08b011e0b1c82e83b7075e095c0a89052a28b0a5424d83b4a25f009c565511b963a2c2c5648497155d441e15f87b6a0c743844c5855d23c22994498906314c1437e2c19066a17718f413789030df942ce3ff8cc8a0fb419c2c18f919f222c52838c2e52165419e5538aab12762a92832c4c925ca01746b4503180ca10c27ecd2fd04de01741da4fb38cea0a7c3384979a57a25e27d3cae319062b627c6c2e506c6043a775cacf0b062a6276fced302ae500c6c980849da7022c04694749d572b045658ac922362afa747c06b00d21cfa741ca07148e2a0c5da4e6593fe28fc53d8bb49cc70b74114825a9bbb190485d4dc7a85a0ed26d8d071139935ce1838ede9a6b08547754cf185ca5222272c4ab095213940504cc787fe0d0265fc6db07064d1262cc7ed156d303e74591d097cb09ec1d94bc1a20e16c20f6c1ed06bd27a6254844f21bd257e180840f198d256e1f887ed86c633c207bc17d01ed17be1728ac28bdb170c5eb87311b8d150e40587ff1aaa4f322a0c2c104b5126e15083ee80830104021835a83c32f046b4418b9a6a2092087cefd102502be3f28c69015e062c08781e1162e126c3eb938518b248c479d94771315126e3eb895b10a244bca4e898a83c3062c3f28c69021e1f5c057895f0935043e0c58b1703162c7c58a80af0fca31a43f68b1d13d22c4c90386eb021e2b441ff8b15162618c43ff8afb162228cc53789f305f60e2c1c186e103c2017c88e89c1137617bc2f688a51a62308c412874f113a22d42a088c505e20bbc91588710096118477581f50cc515061ff87c50a8646741a38fa504c70da408341e1927618c43ff870d0e1e2f944e789cd1aca30ec7c688131f920ee4448888d13c20cac47280cb03ea07842b088c508c222220f0c8b51a620ffc3e2854110e2086c1a38fa503c20da41318079020d2f961ff87ff104a317c6d88cb90e9e4fac5c7807d138e223c47a888303760f44926410f8fca31a437582fb021e3aaa4f4c7e518d23a0c05747ed93d21fb43248be486530bc4438418b9cca1f9463480af03161bac19487d7270a35cc4288caf225e183492946eb85f6192c13b8ed3243e1d6c00c8157076a50cc81d4329815e062c73187c920f908e641187ff1d1d043e32487c90fca31a417d8cbf021e103c8e7410f821e468c1c1864905f6005c2638239248a480c02e932d0df60e7c6264239821e005c0ac87cf098e16c428691a30dc20e0c32482fb0652416419686eb265a1ecc11c8c0e8653043c00b8159098e16c428691a30dc20bec194805d019237743d9839f047225ea087c411021e3132731c7e518d202bc0c58ed305f63aac731855702b23e9c7cf922a9f4f05642128017076201749d84f9f81c204240644e638fca31a4057818b1da60bec7558e631fb13b4e3ae8275243d398e26480af03161f946348e63011a3b4c3364e8fa93e2b82731c01b084a525403593f4997f32fc04380851d1d062e73187e518d202bc0c587d7270a31649188f3b28ee29e42bf855c9e774e1400c927328f13be61c186e523a1316642591568317398c3f28c69015e062c324864b17ca51342bf87c297cb0bec1ee8bd728d636e40218087010a0104833418b9cc61f9463480af05f6062c5f293bb0fca31a417d805d24891f0e3e18b0297cb02bc7318203031527a61ee877883171f9463480af05f63aac3f68c5903160cac1988385299e0ed46ac826f04ea10944f4808d010a1dfc0728be500dd062e81d83d9098227a49c1855702b226942d8818b0d5d31663f28c6905f60e0c10689e9270626948a28c59031618443578dc1098240ea62cc1590aae0beca0185b1073e13048aa49e9934a155426493bd1ace4bdc87647ed85f63aac1ee91571df227a419583850fda533c3ea906518b2155c945808508493be61068bd69d571f6c73f906500864f6a731c7e518d202bc7418b050fca31a40578e831cc51cee03580690e753a0e17d863d17a31b6c1c1903692bf0beca5e83dd2906257c5e888190b82170c5eb93bf26da40f42ab815920b21fc462c826725de19e25e8c3dd05f60de49df832a92bf18f438e93bf127b19dc2d08672815f1f9463480af12be24f43eb948309372c5c31e938517a2105c4c5860b0936131c3b788410e423e9a5e8d38500ce51e44c5493d92be2bec55c8b11162a02bc58f893d163a3ebc1e689c111fe163454f8bd1162e1d0c31e8b190da61c5433981f5218e351c5684bd1963a3ebc4dd8c230ffe20941ff946315a124f64af80af0fca31a449e8b170c7a1c7497c881b17ae09bc6b492fd178316ac1d9495f9df252d477c80af0fca31a45e087411f3e52b455e8bd1167a1f5c4af8b3712b621445f5912f0c1a29e24afcb3b079a29dc51d89fb0b321d04a5b87470e8a2cd45cc863d138226ec47f8d311d062b5418084131cfe4194703895e9d0714f417283631fc6)) (q (ReplayFast.packedGroup 6 0x22142d890fd011e12ec2e1488582b222126efc9cd1876204c73645a98b52247a30cc06b1bbd16a68938307046632146d886c70b520fc43ec86eb0eae09dc6fe90630d521be40a893c3042e1c041da83b91cce441478983611cd61ffc407921f1382271c69888830c322b547d48abca24f36c411986c70fb241f489387611e521a9c2d8848d28c9449e1198c850b5236c43ec86c7101a06a45cb9127061203dc91545dda1fa170e2ee827b03024162119c5c304661f3c6d886470c8a02240ac85b10a221454047808d0b52109436692498fb21aac1a687f8a0c7131c831520d860e48f46d850638ed63522119c5a9241a36c43ec85c3011e0234212823320c548e628a85111a0948c613583b4a41b16a42e18db10fb24a647ec87d5278a0222442d49b1109170e6d886cd0b86481e6d887d923cb218c3f951279b622e5c89350ed8d9a36c283ec5550aae4462406cf8f15222fb435445c39b6241f46d886cd0b5236c42e18307247a203488d87d921da1aa288dc2cd0ef943b66d885a9044e170e3ec8fd90d9e170a7ecc5572731170e3ec91190aaa1f541d485c30b623f6422890de8b5316a464294031b621b1c3ec8f5b21da0234047876113b543b664294031b621b1c3ec90ed060e2fdc00c81571f0e0ec41db81e903020fbc4bd8ef5070a441e08981cd035d43b664294031b621b1c3ec91072232155487684510cda16c43b181510d52177415e84ef09ce1eca88cc043008a1ab2883d4031dbe435c3ab8dbd219e26dc0a8928b185d43b664290fd1b621b1c3ec86ad0d4e010c3b1905d0aaa09ec0ab8b971bc20eca831c6cd083d3f76245916c972b12345ca4bd78912437a5cbc2fb17dd17b6183923c8b5336c42d485ed0fa21914323808902b2500c7c38bd68bdb16a4047808d0bda36c43ec86cd0916276c2878fdd28062e5c010848f22d92e5e94c90ed172d3f766d885a90fb202343668f290b862f5c0e4930320c616c490c8d9f245516be55f82e515ad16a66d885af28063d6c2d794030bda36c43ec8ef70d9a435c86f8489272a4e4c3ea90650b523f743be50d7a8063b7c805801b0032011486b5105a5e62ada86fc6ad0d4e0b2c3be50dd9c0e1db400c50d7a3ca37fa83ec6430b8222147ad50658d5208c40f4939b232916be2f68db10d9e16bc32286470c86170495180a1110a011401f84a68b5f36c436787d917ae4c0c3ea81e1272a12242d786ad045619b20f0c5c1236e2f5c2e18ba104de0782831c37d1ae116be5eb84510b561a9c2d7877c9fb32e846bb4f8f8d5a417435345ed8bda218c6088db09e53145428886a68bdb36c436085ec9dd74e543ea45ed8c7617b26d8c0d5015e2dee3eb885317912a0693992968c4753bc86e42c98dca0e1c86b424790ba42320e0c511094503de025838724ad035605787e501ee0354123412da0ce2aba07bc0af01ee217436f85370fe61f6c0e08f2902590706311860516f504b60e080af01ee1b7c42e87f30fb61f343e487fd203e14dc164812d0c02181482386df1962093c83187b70f720b1c450897989360eba164d28d0e564b920e0c0af01ee1b7c42e87f30fb61f2429b82c9038204b430286239f82441c21242c9815e03dc36f885d0fe61f6c3e487fd203e14dc91881c1025a180482386df1962093c831875d0f6d070638a928c81ef03dc17d80af0dca31848da83830f921ff45e888590f8625e40e082c916b241f45ad42c985f6188c54082cd057e0b2416282550dfe0834260873e950310940ab8fd925c925e607b80af236a2a044bc8b5b0dca0e0c3fe8859246e0bec63087c917a249c47d383ff20fe4f224bcc979015d2a0637283830ffa21645ac89798b6a4fd207bc0af01ee46d40e08979236a03dc1f880af0b6e517c7108a8124f60f3488c8ac492f302bc2db91b501ee0fc40e0945f12f248dc6d88e21961a2c7c5718acb15620f3424b4db19b624f22694cdc720b20c1c04349798c7a02bc07b8a010c4518ae7758ad08c474bf497241c180960e1ca588425011e18aa07bd1b501ee02bc31185b71f4e1f0ca038f910a7a070491d90df24922b244bc862585ca38820e0c0f7236a188c05785b70f86501c54083b91f221b940e082750c4a177c4a19059279a4e0c4e68baf18761c042c18f8f155d189605786230b6e500c0e08275236a03dc54083b912860ebc9c182e30f9a35dc3fc870106c21894a2f4a819f223e9c3e1906520ce0ffc24b8ac524722b02315c6e500964b6c1c390470c56412a2ebc8591961070637280af0c4616dc8da80f71502175c0e08f590c02500c6949383060e44141d7826b25c9441691b927124763e9c1dc91051d462d9c9b08acaa20b3e9c95e906507fe423a832c3ff223534a6296848726a648320e0c5b703812a0605786230b6e03dc9188f590c02131ca018a812706250c6c99207207d2a0626380af0b6e46d407b864920ca16d497293f31ad20b8c3e687010ff20d84a2f94230c4b3e9c7c8906707fe34a402f462381ee02bc372804b0c4a4b6a07bc623015e1b648da8a810116045488285570612056406480f71b8d4416882924d8c7e190404351058116023c926808704460814882524d88d63ecc9724f8f9b4634e669c8ab8977732840434a81815e46d431185b70db22a047c790630c02500c977924d1776081439d92530cea368423a939700dd) (ReplayFast.packedGroup 6 0x29c43a4f8b8d6a3d92030c8fd1096214c9bc8f8b11fa2144429888b00c226f27c5c623004a23f442888530fae153c23b8f8f22a216ec2b4808d238218f4977925f297e2122030c8fd10a621447c58623004a1f5c3fc83610a9e222c6308f931fb20fcc56c8ad70c6201827c9cf932212435a2a0cc0f20ba150286bcae7159a2a6c55a80ff037a377a84ed1c1083a2a4486d46238fae4294311506581c615a25bec0ed070a51441c28b7d0b421fe2311c8fd10a621443eb884b1066188c832863d107141969bc854f1f16222c4de8fd91f2726f47c98aa715322a943188c6129de01827c9cf931fbb161c568488b9f1643ec3818b31154a2c4c4458ad6937b2c4456a8aeb1ece2a8c67b83bf137a24227eccae71f6f161c54d4f93a2de43d2311c8fd1096188c5ac4f8f8a9e11dc8a885bb08aa0284251462391fa214c3eb8c6122122bc4561862315b60fcc5548b17255203fc6ef4e0395ee2b841f98e3480c3417c4e089c71c06229444180cb0ad211740308aa521ea2b5a7c5caab15ba2cdc58c8af31117222c87a4eeba13a4ca43818e009a1b44244e089c711fe220c68690f69d633f9487b4e3595ee2cec5708aaf15924d2458e4e219c02380e88489c1138e23fc4418f8b21ed380682f8f7f156937861c194109bbf0d0448391e69b83153c0784d55879a043a686c3cd06352fbe17f8bee990b1db480b4be58ed620b25ddc22d06fa2a0686c8cda93971f6436791b092f7155426490fe8efb1db437f45dd808a010c04391190d56190c3be44bb8b6205dc26142339b621f640f082330c1a105c0ab949d240a3edc425940309760c1c1d883b71bc207a41ed897b13d2441a25dc157082e022c73582fb1bc243f45f242339b621b34119441f93962afa119c1e1083e182c1198db10fb2177425d830902b2005c6e384151c06212c6f0922b13d30e1468845dd8c8e0c1c00c92730eea419225dc1e1083e182c6d887d9097618ec88c8f8f00362fc480b44bb83c2107c3058db10fb212ec00d9119008a00fc4f444bb8eea021c2448a40883f08cc0f08db10b5a12ec366841e897736c40f085ad003a155c0ac80170b621dcc26384bb010217722d6c4152291107e20f80191b621f6432381e10ee6276a20fc1e11b621f647ad841e891b139c050441fa232107c40691490035107e3b9848d0d4d08ce0f08db11d62214c3018fb718fa105454041e19b6208cc0f086450c8e190c20f8157035a16a220fcbbb0b5a107c6d886c70466184428b851b17ef08b435545ad977636c42d681e0977736c44e4841fa1da107a2d6cf5b02b2190c32387d104664a242d64b979a621fb22d6c4251cd5107e119841f0b5a145c30845ad9b62078432186470c8a1f4411985ad011e146c04481591cd6492421245ad8b5a2a4488d86aa8b5b16b48ca86ab010e0b0c65045ada7520b1c5dd441f9b621f6420f82328b53022c04283091cd5092e3ff8d551045078611985df1b621f640f086c7190a092c2d4830717ee00643028157035a06ac6e08d9320ca024c1dc874116b648dc6ef82388b5336c43ec823303c21b1c1258c8520fa2e5c2d487571d0a169c91081510b5a38d4244911897af0ffc57045ad901a3bac8ca45a99b621f640f086c720fa2e5c64282330b52022c30290fd1bc209ec7d545a98fb21b1c125880d0b52446400b8d0d194116a63ec86c70496006c30887631c42217470087b68497145c28d86a683c308cc6d887d904960784183923d0b5a435c04581ad1b261df4366906483c336c42d4824b04663e4c0d681e10d9a16a41258f931b621f647ec8bd701093e4e11985b70c2116a612582331b621f647ee87d30b5a16a486b808b035a0edc6c981e90efa3e4a86bc7d9003209c41db86cd10193f766d885ed0b5336c436685a9240d38d60d581ad1c693ca6409870324f539aea6983b68b5336c412582330fb218147c7880d1cd616a4775c76d04ea1bfc65084c9008939ae30293a7002e4462710c2c1057a1aa2700c6210fe5343616182c70d5116a61198db10c0a1f6412592b5101a3e3c1158897058e32842d4441f8c3e1fca125c2331b621f6428b851b0d9e1a9a119c2331b62092c321863b0c8a1f3c20f8db1091e343220fc8851eb5092e1198db10496107c363885d0ec214c43db87af05364b922e1cb1f15962b8c6e78ab0883f36c436685c31b62092c3ec8227083d34362968fdc8b8736c412592990466170c2db87d91a1a1b0439a85a1172a3baa686cdb104964a643ec841f1e5216c40ac8089091a1a9c28787d9095609043fc49cb960216bc68645c38ed61272125cdb10fb2092c3638c0d0465169e137871b0df1092e6d886cd1b621f6411985c30b4e1fe42db8383060e089c44b877d0582380488d824b22a9170e6d886cd0b4e36c43ec907d21be22142d4c4890089169e6d886cd1b6208cc2db85a91cd609dc18387d90b8620342088157076a0ee486b87410b4e272c02e93b52075272e6d887d9101a067c0d483f10ff20d841138d9f03e6517c0fa8e210ffe20944e789cd11fe30ec6d589cb063616bc172870315b9169e50085a7207d435e2d38d489cd73b7c86e45c3a41a16a66d886cd046616dc6d887d90b6a4b942d4880d2806435c88c87210992006c3b689ae8b5336c43ec907d1da64e6404242339b6208cc64285a90f9e191c3218f5b02b2)))) (q (q (ReplayFast.packedGroup 6 0x50aa40bc7c910891dee03093d7069b109c3bd8477231e153c1a6881702b216c487785110dba128a1a6c77b069a3ac636e917a92ff006c4bf434d884e1dec03085bd069a0e7487191d2902f11dc97786dd1f650d3623b86c306991dee0308b570b7a109c03088170ef626fa40bc7df0826474a3bdc061084e16f43bd87350b4248245b6856708d249c42df854f16b2205c758808d00964cd490c93310b613ac6213854f110a4b4a40bc08f0116446c44289c1010e3ac440b520980c2153c3ee85ad073a4c543b985b127824ad23bdc0610ef626fa895c061137d2fc65aa86bb16811dee2de842700c2153c2b48bf125764824927912b0ef54c464338846a2571464287912aa5a701842de85bb084e153c3bd839d0cda16c48148bc1082e4d4a336c5ab02ae19b499d52bb884e2fc42de8061082a48243ef924f06020b2c09352098b7a01845b6927116b2446c4e0880f276e166288dcc6516de1fa25f8c5bd0b7601843ee839d0ee602845f8886729392fc62d68bf10032435c252442780c2109c4df50ab8c1a182c883801912fd3886209911a884f109c306860b25d211dc2a7856901c64934650c6dd22a120fe31d90aa884f01845ab860d0c16388403084270b7a20fc3ba8b6d19424aec234920925224b444d587e906c226fc8bb82ff05fa283295dd2eb1941482617d948a994301842138775058e16f439a860b107e1d0465085a11ce74c6c0dc4df18b4a463c95d883299432db491d85bd24e232844dc8e7325224b4a650c5a30b4a463c2a78ca12916446c95d83b30fa22dbc04383b90fd2116c4d589b108fa30ec43788170d162d42213c60d0c16388490480610b7a16942a7842726260bfc07380c9262237c41c09176a62716f42139291241201849388735231e4c4c23485670b42021c17e820719b20cbc5b6836125a61fa2989d20925d701849eb52098b7a1cd430585bb014216948c7860d00c2153c989801d003e005c41992090b424c744df89b905b208ac025825b04ae0d840fa8af118122d62904c9bf01c6482408592eaa627183430586230b7a1cd430585bb01420184213931308d216840438cd9263b411c98dc04b137d33663ee92f919b14c4e4df920926231f7c20c9310a6074be497e5209a52249c44dc804b095a1acc96992090fd1109e2d285bb00c21054213902910854bf6244845aa5f319143238086a5ef1b4412a52f3a8fe3b026fbc5a7231d12ee749854f011e131c25d80890df637dc0738a1926254b6e31e8fb2a1b71dbc2638d4921b54a563e28394a47b2d4457791f715b1026e04d87df14c946c637d828f0f653a5e7878e97227546061bb835897270ff45c94eb187723ac28a4cadf19ee504a87bc2df041a097280bc159110a52fc2d885090f660a3c14c90588413190410486729dd70b7c12e829f0f653ac6183801904e249cc1d74e9b870240da311c0190c45388688392949c0705545e04ddd8ed21f744208061084d29063ee808d148134365af86bb168d32963228647010919ae33585a0972b1f743ba839c937b4c6c57549458fba182c30690ce911719145ca801a90671054a4b80868c47441c4a244278b7a219a1a5c63b08e237741a587d4869b18ec3388fb323010d2e184911883d70f3447541e78456451a030c7d700c21b343f9884b10a6153c8fd8d1106c23fcc2c9862303ce190c3b48bd50d4e1aa4244848b069607ac02180bb134603042b48495231e20e413e920507e22a440cf812f1c6a222c71089bd1dd626ec4e38d0d122a220c87b83cd1bc6329454d41e78c46018468886cd0fae20cc0f387732442465c1a6884883cf20cc030854f23f61f5c36687f310963fcc938862310a634441b092db08d2159c5e090f9231e079c0aa801720ba1dd474d914915221aac24a812f18c20fc439a83e91c6a109c93c81f51a19079e2a786cd1a2247ec93892db0ace463c2348bc121f2254439a8361252e43fc323923d03de46c40f381eb03360bf435683e9092a0a8c09782d1166a380c93c89c7110643dc75883cd086e06f4a718a9a906701842a791fb0fae1b343f9884b1fe649c431188531a22182c3068833232a4b6c2349017010e191c91e81eb0d51405e2a786cd1a2247ec93892db0ace16948da86cd202e1f4406490a51be1405e80b9194a5b70d842a785690b76032c05084ad07060df40958e211c054ad62a78885252f4a5c234803f008a139294bc5bb12fe0284946c489094543e605984cd178201ac87c528b84561aaa929c1bb086149260738f5aa4730bec96683d905220ed2520c849034a2f042d88451148148863b994e49c8b1f5c4288e44a41b1d7c5f55207a0ba412a8f6c54f0b7a03c4a459402a3630c0c91e469b9d361a6c424841b21fe340c9a99239281d1a6e74d87730d3647b46814061a36a01820dcc1b909c945562a785690b7620e4071864912fd449e803835ea2370c04a4551078c16183400d50df879a3e3277ec3cd1efe0b941b18efc80c30184311c8fd10a2212c42987d70a9e437c9c28d730c46436c00b801b21ae011437284e4a1b7153c86d51058b0e24c286fd0a521bd43d64528c5ca1bf2cd486ecaa90b0e2c5a86dc60b0ede131ca2785b10c92519286bc017003600fa82ec17b0391188e046947680c3018431180250fae45ca7c9c63d22a132961e691e727a232940dd8f8f83a6) (q (ReplayFast.packedGroup 6 0x12a423e8230818b01844df80c50c1a417484f40c580c226fc2df8bbd012616f4062801d0c16183400b801f10664a448c782db0446159c23b845d0ece0184371854f061648ec326897f266a03e406087d5105e20f43db87b1093e1c0414a904b059e0d8410b8427158e2bd45b18adf07e634ea213d10916e20e76919834d8d6e510a185c2db04560994355829f09221eca132c22b045f012c12b4223818a01842a78772818b183430592e9044611a4062809300c21d9c04382fd0ace16fc8c782db04ca344c11785a10f662ef4522849f25c5088e97580c58c1a182c97480c508d201840498767010e16fc8c7856705b609941178bbd044626fa117c419045e0b3a139c7df083208bc181835e84472914085c04b025d0316306860b0c46024c2a780c50daa49348a840c58a9e024c2d180610dc6463c2df860b177a09cc5ab822305b61d9c18587df08320cec114810b149202441328295018a095c04387b30fa2126422d430b861626fa19dc37b0096398a185cb6f1682012c254847d1bda11541188021042e0c2c12b87d5012220f41674223a5f2088a139c093231e0b6c2d185a50ece01842a784151c42099ca458df1148a0ecc16787d12606116c02e82170dc611f43d9849901e204d41b08b4116ae08c663d8b4a84474bf44ba8231010d042e16e8d8a812716cc04980610a9e109c23b84730216088c13982ff0b7a0cec1a6839d094205547cf89be8943005c3b784bb231d0e76213847708e6042c1398093044616f41a680610ee20e746ee434d89421cfa139c061084e042c2348273010a463c17e8207215e26fa139c4270216088c1398061012611a466c933b1d8109ce049846908e616f466c847701161dc4043827305fa1cfc150829f0ace0cc2111c10b0126182c306822305fe039c00b877106991286150829f1a890d368c785a31a263832111c60d0c16109c234806104464cec50e42238126109c2348473021616f4306860b08ee1dc40438273069a1cfa085c061084e042c4a285bd0126088c19d802509421dbc73944a1894216f403084270216088c4df847300c216fc0378dff073b1f241ce4dff88e611dc0498061016e26bc00b85ab021243243e6839c8943018425089be9bbb4c9c8c744a1884e024c23985bd0216023c050894504460cec012897a86774e1439a410b80c226fc030842708ee16f4049860b0446183400b8771270a11cc22e85bf00de16942d18839267218bc3e487d10c861c0402e829f21922db419d80f9021644242504b718fd226ac4d48c6b174a19741a18ad68943219c5b888430fd20fc44d589a918d62e9432e834115ad088e0498223094233662a790db14b1128603089bf0126109c66c85bd28fe088c4a284a086772d745a28b630e060cea66cd12b084e01842de8223128a11a404984a1270a3cec72c44a1804a12824a2cddd0125088e111912a89271834305864b00321dc441c42238126109c23484930c16088c250c04b0371088e21384730b7e01bc030809308ba11dc23484930b7a2514306860b0b421284380829f0536088c19dcb5d158e2bd45a28b63169e4c8c879422396da48cc50694430032088c8c9825317d20d8419d49458c164e1479d8a0d1439124e306860b0fba190c3b48dff128a26dc2498cd89a2701748c24427a5d6109a652c7030c62415c4074b95968e323c5a8497f8fbe39fa213c0610a9e109c3b9d065137d1cd686d947f002d109e2a780f1084e1cd40498ddd0b7a16ec2a7877312fe296604684c721fd25fe01280a112f7012c82347738126436c79d947f12fd1cd60498ddd0b76023c9c280a1004a1cd400f869e8e6b024c047808b270a1cd46e043898712095239ac0250a9e15a425180e312f6071a34fc1c70945109e213912a89874a6c5b78ac6884f16ec049854f0ad2038c85587711072192c8aa434d810e09a432582fd258104ae36e91b2818b10648f940938b6601845ab8093069a109c09580c500c204ac23b8427069a024c34f8b6d0b7a4a443e692d113561fa44df836122ed031634f847708e616f42a784c3262a349c06290fe8d3f16f42a787dd0e6a0be43ea85bf0d3d1cd603085bd172a1f7423485bf0e6a48844a847358fba153c2d8873502aa329452c80848e6b153c2d887dd24424a1a34fc061249e1f7c2a78b950ee6191434f8bc121f20d7c0d29286898701841ce412ba5d6024e0308b57025611dc22e834d084e01842a785bd012648ec5b684c30fbe493c6898d27262a43fa261d29125a226ac3f4927116b23bb45c59278812716fc2de812b08e611a41a6842700c2153c5ca84c3249e1dcc6818bc121f24b840aa809327fd130e21380610b7a2e543ee812b0b7e0d34239854f09861dcc68192e123a5130e030812b08ee16f41a68427172a1f7439a85a10a9e290420e884882570d34213854f0256009426190ef0b56128c34dc51108a22f02261c4270a9e16c4a3e854f069a109c2d88061025616f487f92cf1a4e4c42095c4270a9e48242d880610b7a1f742dd84c3025652fc1ce44c380421334980851124b904ae213854f241216c487787dd069a16ec2df940f0986191424487d5061615a450a80f1252e04ac34d52098a9e51f421387dd069a16f403092cf23a51dee69381a510910d360308b57069a1dec2348473231e159c91c92cd02b2081c506511b882a) (ReplayFast.packedGroup 6 0x21d241dd35114910536030845700c2024c111884f10aa21f40a692828fd71b147bb414d80c20534176935c829b0dac0498603240a0fc432187690fba05342c08ae71dae45e448486b30fd6383a0a6c36b0126180c90283f10c861da40308ae5029a3b5c41d8909217d21f6030938528fe21f25e0d223085e1e149ea4163830a058c76d4bbd8fbe104c4224b938b022e1458a4b718e12203a5b7c581131522064978881067d1dd63ee8775108129c62db809294b30ba40ff832294932b945678b7322f118363458c212591088e1118b568b833df482f4223962e018493f414d95ca2b3c5838b010d7645e2084c7df0c1a29c2049c061044605340498db102121da45248e5114b220cc2e04a5980c2122c6d845c180c2024c6d881090ed229241198223240a4b640a687d7083a190c36086a9042e0fc42e090a5044e021483e8bef21fa3a9437c87011c6a442480694ef067e242461d8e00949301840498233044636c408487d70ed2170490686430d9a1aa487e8ef71d4a1be234cc643106637542778be48b8301840498db110961a64360863b1d5e170402e81248d331a6403080931b62088c4258c7d1a1e29242aa85c1254602848b64a498446024c4258e331492069434c80611b6202043b48d0f25c216c4877916c949301840498db1044602043b4884b18fa0534974469980c2024c6d882230102212c3eb86990fe529160ab8bc094831cac3d94a1d98b22b3a4bfc22712e925169b9925484f3131c3e487cb016e1bfc52c801d04f119363a3864c90771f743b4914690671f7c90287690c86106c867409b866a1f7c20980671dbe026a417c1e3046d1dce3ef841b23e2005c02047358836182a34dc29104f519b61c0832a8c9b0874843460b85f2182a311c22d228d182e08691808b47160451944bba7462b5a249cb03159e2c0435b92c8884f2bac1f98ad487d3012c9a2439d96960d2635b8b408617083c0374223829a182c306822314f109a66168a6084470184305860d1c8e15720a6c0610212024c6d887d7029905c601c8348829b190c3678c848213199c0308b04817f15243e2836b1726488a059c6d12515024e5b480618b66463c04980b30eb216fc6de8e93281205c405f85bb0b7a153c0308109044602140a682ff01ce03240d488490f9252e437c8a191a890426030809301661d64371918f0b7e36f41ce8e93281205c42dd85bd28fe1cd418590d7008a159c2544061a31e024c05987590b7e36f4749940902e202fc03086e30b7609a41118085029a0424424819f083644044df80e3021504263e689bf02124322111c0b300c2024c37181710eb2463c2df8dbd04460e7629784c7236109a68c780930eb216fc6de8e930b7a436c6fb947f04de1f4474590d70df616ac1da82df20a6095a111d4811d8105c605f806101261b8c05985bb0eb216f42a7808b270a44a40f685bf231e36f40e48171281250a413482db281a1f243e8863d0b56021c42483f10446039c064909f0229088e1f482a303ea26fc07190c91b9a03e41b08223073a2b1c57a8c0916c50e761ce87e8844744244d589a918762e941a08ae1156635ac56641ed8116023c3ee92050c8620320b8cdbd268502fe306860b01261b8c0598759017e16fc8c784930b4636f4a1486fb1d16435c50c80c5851e095a05fc60b00c2024c05985bd23d24e1479d8735220e2832059c0bf018a024c371854f0b7e463c2dd822308ee11a42b3830b02e21f7c17c92ed1a264e04213875f262a1d9432680b324c207b2213c7df0126153c89488490f664b842978d0282e301844df80c5017e463c2dd82230ace0c2c049854f084e4c543b387650b6205c484f44a1a2922bd2213c0c5017e463c2dd82230ace0c2c04986e3084e14bc8e088490f9a344c9c087b2884f031405f918f0b76088c23485670616024c371854f1782109c0cd909e884f153c23490f91782159c2dd918f0b7e07246908d03025e344c16d849f0f650c2e10692cc84474bac05fd12b017e16fc111856708d2031404986e30a9e012c185808d0a5e4cd489a84aa8617153c5e090f9266a066c0974223817e11a406280930a9e088c98a87670eca16c4442883a844702fc23980610126031437185bf231e159c111830b239a024c2de854f2432045c1849145202d02fe05f912a82b708b48cb40bf8b7616fc21380bf018a024c371854f02b61f7c2508d0308362124422875f0f4625ea0adc0930dc6056c3af87650975056e2dd85bf084e02fc06280930dc6153c0ad808d148212ee7a9804b0975169634d85b08977024c8c780610b7a109c16f9109017e1b8c2a781c7004215a411b80cb04b6095c5ab836103ea491c63c89c111fe0c7c4dc415b8126153c681815b20ca43fa213c0930dc6031425d84271b8112ee049854f0975168613d8f6c884f031404986e30a9e16ec25d842702ae105c11185b12052211434d87a3094512ee442815902b616c2213c0c50126018437180bf0a9e109c250c52f1b2d109e00d8ec10cda2f02111c157082e0706814884882b714bc0e040bf80c203142a7808f011616fc111815b003e02fc5e0925f06174cd44df415b80c2024c371808b018a153c11190ff0b7e056c34d82319ea626fa111c093231e0b6c062876700c21b8c2d68415239a099c42482cf0f921f3410b8fb323da2d5c5b7804b2466))) (q (q (ReplayFast.packedGroup 6 0x3c3e823808d1c163c0e316817b013930fe61f87e897bb01740c0864917b93bde02e81810c9219dc5eec4eb08962f740374eed88e2017433b4edf94e600945494ed790023b5a76dc5eb0bc23b5e571802515a53abe7b891689d473f7454c4e9f80d21762742cc2319713a062c38aa89cff26ec6118de69ce72d9c2f28b2c9cb33a143ab914f0ded39468cc8f509c8f2b545518cf715d538d63638c2b8fb230aa710c7a3095538365878e018b0e2a826ffcea31bef009441d4dab8e0236aa6f8cd312571360e8208ae09077360c41d8afa9bdb3a7c9d0930e9bbb383c93783449b8328d45874d9787fe2b4a6c1c83b1b05362e514806e9aeb4e847074c7385ca31ca6a2cf8721d20ec269fccb907fe2e5c4e74d2195962b8c83a8b6698e70eec6398cec9a2f2bcc576899915dd33d667a8ad49a13371c2124d03979a4c3c4124cf595662a647728acc99b32af456a83ff0fd933364028b26998b0c1c9184c59a63e01ba616ce5b1dc530864d08d09281113f6597916109f9305e382908297cb1c9468d4bbba14a2ac25bfc11928452dbe6008793212e0a0c99f4a7190b20f7e40f83df1a3528861e68f0293bb206c48049b78c861b3c5dd49918356183a4abc06f0e6235d2308c7d10fa6116a307c60f004a184243ec025286920ee29f853d161d20b67c88b1e9007080c1128258822f007c08b47738e063af462e473583ea4d6c31786608d33143c28d862c8c071b648bd44a18a7e2cba24ec859103e10762e58886872f0e1c6884395872a34446d8439586fa0e540f08e9f07062b2c5718b0d070e2ac457c83bb092e2c7a1cac3831596009c586837d15c60e1c55880d71d022cf47e58b6722c2437a190cb7f1f2509e631e8b5a84d3161c55842239596170c5588d31124a378a0efcde7198a4d7a0eccff10eed061e31e89030cee084c105915f027b138403740f58312061c1a04093804a2d6a033c02524c501869648c2522c500960308093286e0092030c06121da0096049860300c2088c0338a0f149e2c24012808f0ede131c13485b704f2212457a85b516c621041f8880310aa2d7458d83bf189614f44e089bb114a245407a8b4f093a2d144168b6d0c621c0c9a78c5d0f9e197446281d50b62118417a92e5027221dc13e839711da077a07ac223004a09a4049876f0b6e180c047827910822124046841d10aa188c34c402580ce024c301822303b2026c030813d14e203d41908ac70fbe2b7c57a82ed16c6200c01287cd0f922c2458d853d169e44c448484a1206e2d1431894f4827b019c0ec80930c06088c04d8b1b00c22c2442088450ee21d647608417083629c457a802506422b7c5b1813d158d076603080671612024c3018855109e2d745b180f515ea200c1df81d90f921f343ee87df13ba2d3c012832115be14f456382ed226224242509037168a18c43818ccc83b3019c049884f01ea018442a82230c06076492d8395106620d47608321158e182c34b41ed86d22ab20ecc09310aa019c42780f516c607b4301802503b23b0457a8adf00c22c241118b1b06422b1c09e88492262067c4848cf709422ab42aec04b296504f60c183bf10062d743a0855d168a2db44c8813c8abb28041ccc63d1eed04f65a7880316ba2a2c5278a0f168a2db4381813c83db019c049884f01ea2bd45b18adf04460fcc3b491311212076430192051ef64b643218ec1163633dc55686d10d52085c1138fa920fa26dc56382ff1f3d07660338093109e03d457a8b6300c2088c301808b0ee22124898890903b2009456f8af516360c8467b8ac7155a1284025909c83b3024c11186030da207b207ac06704464e1497940678446024c301806701ea023c3b7826904f2210207ac22300ce03d40498603013620ec01280611e361d6442087c925ca1c6c51087b081eb088c03380f48213084c33940f594e220ec39a80930c06026c012878300c2164c0ec87df21ca04249ae88450aba006486980f505c60b9c3b98361073120ee538887c81371f7469f40678446024c427809b10aa20ec13480930c060094047876f04f2019c96c85b500c2255c24e847b149314b46cb483b811e09a404680930c061dbc13c8067083a46ec34c473580c24a0a24ec0930ede18f424e4269898e1dbc04986031a924a6497285b12812519204dc0610126215404d8f1a829b006c94e409b8126180c111814d1066213c04d8395004a1f7c030935d10762f9460b80f505c60b9c1cc836104d2106c1ac810d0d2d09a67a88e8b04d10e665c289ab1876417c38087030b02262c55c8a49162503d660b80930c0620cc3ef80f506de0dc42c0898b15721cd454f42b19eee297a07ac6b9182e0efc40180930c0620cc3ef8593170a26ac4da8c3b18da245c441905f1e1e3f24a3d87010e062dbc0c1858113e62c4c815863d1176239407a8ab911d60c6c069839902920ac260bc0930c0620cc3ef80610aba106c5f7836f06e22adc3058a9c97df44cc5c24be58126180c1ca80612715292631e80f490770184049884f250503d668b85550aae03d433948338ee244a21cad205083220ca04dc0930c064e1404d414d80c2024c42a8223029a3c6c0498855109e21f4030859303b34a0c22b8a4903b20bb49a841d994920dac5c989b5110626a45d289ab122e20ec40183bf07e63a5c60b8cf527ce0e4c1ca81d9015a) (ReplayFast.packedGroup 6 0x360416f8b65163e433e2c09167161935d670489071ae9360636587571b0102460488256a193452c8a750bf8fc208b43658f4ca1571d8c3b08014a13b122c6fa4f4d8c863d32841c80710122c7c83ec025161d41ee5778ad919ee2a9a832c6431bf5415e5b1824b16c9414e58c8aab0b0e2cda820cb010d762c1a1c4c22f0711113e227802100da13b48af502b95ce0bb4568457998462e946f285791ca900fe025803ea04314fc8814f598ad213ac0c085d89c7f07e40048013063605b471f415b8832106c0ad80149ea324a44dd4f2b8702012c36e82111d363a549a28c190f9a0bfc23591189d83009476086f90dee456c036914e9d83009438f8721229e456c37f4e8b807200ec84d8a268573208c15c88269c43005430390e69b1338dc55943df87be35be2e68730997f2b8c6928ad098730e0c25b4a6d94da340c61c831a981f18f438e8bcb8ce213ac0924a7995ba2b5c35a8ad894cb0df456d48a394b632c4545402790b227941dc804514da228c47d8c230ab6334c6d88a6510b2334c37287f30ffa38c401383f90c622c946a18b1494cb156c6698db114da2bbc57486310a7e230c70a90ea941b106c00a49e58b9a36ea013c859008a1f243ed87d90fae37b42e38db1107627940138a6d1c2a173468d8dbb17420a4c37c87411e5527963ec8db110b201143eb87db1bda173468d8dbb07c644bc8848abb179e2ae24c5c6fb12561ed422c8531099525be37c86fb0b9619242654963a382210c28d8844926334741c1931e8fe3023c212435590521fc4413408986f20cb2043c35510b2022404383dd126125761348b3c926348ac17d80e713c11fc640287431651108e04784ca81e703bc4f04089810e0bec1ee80891bc23472044c08901e627821aac42306aa1fbe01285638b7a0782211c3dd103e13bc17d801d011236ec0378f790172461a1aac3dd103e13bc17d8bcb052a01bc044c17f13c1021e17d83dd070a4084195832d046603a40708355052201bc04384ef103d021e17d83dd070a0cb40749021046603841aa832b03ca0a444258f75010e022c13d8ba1010a1924037808d10ae12fc37b8d110efd021e17d815d1b8e10946ac40858112021c042801486ab0bec1ee919f1b110a0617d83dd103e2ecc398873302ee4a9c10592ca83b31c0c6ce414d8bca37a204fcc9d0e9a1404349404597ca0f7a020c39b1ade0a04130403f8a6e1b8c255402f8d9600ba011c6df214a1f647cf401985ca076200bc8c3137633a200acf51003600647458017002a158c0a68023126200fc3ed8e4306fe01041aa88510602108a01fc563029a005401f8ff323c100fe00a802312620e1c53280231262027c00d8019002e00fc7a8813502661fbc0bc89630b8e0722011c563029a005c00c801b002a262c022803f0b0e008c53c47ef813e006c00c8017007e3d4409980ed01962984313c36305ca28822eed0bb00dd158e3c1809f002a006400d8017008a00fc2b186270fde1fc425484e51f9611dc42985dd1eb11fbe3c185630c4e2f2400a4627813e005400c801b002e011401f86030fb21fbc3eb84e50b8e3d622b1c0150f06006c00c8017007e1b9460744b78c06366a07bc9250869027e00a80190036005c022803f1d1625bc4c5857f0b0629e44988023013e3be4a55409f8032005c00d801512de262c2c183871261008e36f84b6802b027c3e987cb0032005c00d895d00463b0407b803f1ea2262c2c0858912de24c42a78a75002a47842f989e5100a208c4e78c650fd20d84912813301da298229cc0eb038a04ba00acec10032005c00d809f141a262c2c0896f0b1224c401f80450fa61f2c07b8f510ac612942e390e1002a189c09740158036006400b80cb01da2984912801503d5027e7608cbf0032005c00d895d0046262c50685810b1225bc4988539013e298229cc01b0032005c2d980ed0b8e29d42b490e1100211dc6b18538813f41045328ec11316162449880190036005c2c0896f141a32fc4ae802301ee00fc7a882e50fd226ac4da8c3b110640ac29c8e21025e06c42e390e123ce2e6c1ff880123c2009404f4e21819607ac71050419d82262c2c4893106f64102815c01b0032005c81550419d82262c2c489310032006c00b858112de283465f80f7007e3d44745813502660d540d880ed07e229843f489b51106479c710c5c712c532fe00c801b002e00fc7a8836106de0dc453089310266262c07692b692bb1b8c76080190036005c022803f095614dc50640f78032006c00b8045007e1acc4ae90d301ee3b0435b86b920a503de4ae90d30d66006400d8017008a00fc7a88e2100461ad49b584a9236a11dc65f896f01ee24c42c1898a9c43006400d8017008a00fc359895d236a12ac29b8a7913163e7c882495d8d66006400d8017008a00fc74586ab208225743ec87f31c421f64359801b002e006402287f3007e177442984e4a083005c00c801b008a1acc4c5803f20821604254802312de1aec23b936aa0a705349b584a9095611dc29b896f0b1629e2820c0190036005c022803f141a14dc36484aaa05711dc022803f0dba12a24b2c8050be61d0c4b2501780d209bc8b5500d8f921c848a14cef99de532c83d84368fef1fdc3fc86e110c53e7e0258cb1070e481c046808b208e1eb48a0882f905e09727c8c091006e094a79dd16f1c11)) (q (ReplayFast.packedGroup 6 0xa644c548579bda2b9c5888a9f15722b446168cb88f03023404587808feb0fe457445d59a862ae2064c0c90109128642181ad108107be0bb8f21076207bc13d424595e2202459340d589422c32057c0af0e5e3474122871701a9127e3ec8ac105ca3bca06accd5123d02be42b881f030233743fa87d70fb21f6c05784eb00de0a4c14e82990f721ec46eb80d50b7a29f424f825681ab13ac06a85370ba902be42b881f015e01b42e585cf19c206040bc83e6815f1fd442b881f03020ee40378887236e0a643dc8537015d355e58a85f316492f2e7a38b2294fb0af411b87810042355a057c8570f621d043ed91090fae37b43e580af0baa38443fe856906c244bc0658e151056273c4ea88ff1a62220c0118cf5063a2a5c3bb8ab8815f1f642de80ae8feb215c3f942cb9bba33d2122c8570da61c9c1658bcb0f921fd440f8181053201bc275824514f92f2e39386d310ae2f2a66ec8571fa90b2e42b86d31faa1c9c42b86d30f72337409242bd85960af43d84f498c863d22895cd69202e14545d4449d93ca017424e4e1b9572386c2f58025159544a63eb91c89d9b03a47664eff967a2f345754957a04e165a084c6d929d61f243e6810912ae0f9477f5119835a183a17fc859093a35bc1f2873085fb0bf417f8084850310744278d6e830f03a41bb832c80230a0438e8bb3002206040c34d6f9ade207a072c0e50109042639981088c13181c3045115909638cc4218d27220f146c3074f138f921f345e84eff870a471a718c63d0e3a2ecc0c0806f053a3bfa4abc6d912ad182630480149a5334a46e381ef06130c2404242238d964e8471a8acb1c620eec11183871e25088e1118b3ca20b145c880c1ab002943fe11686cb19b647140d490d923be191c11686cb0d56466400a82dd1cc64bdc24c91570f6543f61bd91ea9c632174718475d8eb61d7400a4e4390b2390a27ac6b50e8a13d43c84e0f8c6218d411047f1811a1fc251acabb15962acc55c85f322391e7e51a8f1115a51e76436845f111d1e6e37183888cd31c5438b870107e21d043ae86e90eb61d5c3cd879d0f3e1b9c3ac8015034a06b402e86691c1e2d1c5a8835d076a1f4c3e685b122c21fcc87f50f185f60ed2707c7590eae1c5c38a875d0eb600543348e0f06ba1c5c38a875d0dd21d5c3cd879d0f3e1d643ad8015034a017433490d7076a08dc17d9157159638c41c44e0f8e821c041f890b299930bb42238e0e8cd30fc438087410f361e743cf8411220233248828b530cd22d22664c41119922be2334c63108220fc438087410f361e743cf9101220a19a48788b6520be1adc87e89c08cd329a45b2905f0d6e4d1c3345105882229443a0870107e244544124cc9882229443a0870107e23322880cb67168e2d449358a6921ff18c45b38b63104a1adc4e790fd914a34b46328c010d1a1fa40fa90f9842e0d8412a50ed938226ec6988c231056170a870c7cf20c31be428a86fc9ff31be437f84e3099518963128cb89fcf21044218a8d1da306b400a4ea1879a41824aec4eb0ad112362078ff883971b940e58acb1eea46d471888571d4234444ae804b240e0234246495d8dca072c5658b1f1eea2572750c1cb15961b947ba838709cb2ac47688b3c83971b941c187fd03962c3463087cd103624c20e5c8591d41071e02586e524ae367c00f81cb011a071c2724f7590b238c272fd0f30e0a12d25b7c6b529b21c1c5b74e2d883a2792715c3170ac105e691582330ba6021c0bc8e2a9c3f0ed41d781a508491236246904682f33dd40bc4d358e8634920bcc387046620ec2e990e71096384440c80871c3e2bfc57e8acf161a2c144028cd11a7e273407c892d0b2e166c2578139207e507c68886e5214a012c6cf8d350f9204cc0bc89569c3f08cc2e990e7109620ec42b838b1c5a53241c5823321ce174c42b884b107638b470f838b0466439c2e98857109620ec71681191cbe27342bf8cd1163d397e17282330ba6439c425883b1c2224b47f389f314662c7c1b188051a7e24bc7a285971a6e02b40c68107088a077472f4fe7871608cc87385d310ae212c41d857f1c5b384451d89fb16423da456a8b3716222cf469f82e506c63f9c87083ff179e32e4081810103ba23ec4e68e8d125a3d142cb8147088a38b2875c417082a0052873ccb12455438617283ff18462e9446188251f5218bc3a08743042e225c59950db8b7e36c26d2cda51a8930be2aa8c2ea1af09dca174f339e66367273ac6371ce9434e8e8808b0a8104ae2a98551010a1f3c23b812a818b08040629336a19f122423484a29e2f4d945b14ecf9e2e2aaa105c6c30d2e082c8fd44798ce619c4109847900dd082e2a98551010a082c76747ad8d8a1eb26bacd7516451ea632184e3229e1ea2864cb491662179459150298f9a0caa72cc22703e537562ab85550109360670a88229aeb1aec59447ad8c7640da3d4c6e70d4d00be0178e4e894f1d5c32187190f66137437b402f8a6e2c7c5b28d81005e1b2c3ab87b30e36433a017c85b0f5a1ea416f87570c8600bc037804389c21bda017c2df0d961d5c321806b0086023437b802f047e43248a58ba9094d00be864802e80870b7416890bf15c60dac5b3801500862be46ba82172331010e16e80151baa42fc212806b0d961d5c3218e071cb21bdc8a784c5005e010c0a790289b03) (ReplayFast.packedGroup 6 0x7600e815c822300740885011840a1b7412a4c11a2c22d9ca498bd7104926f638e82e116c626f49234b87811e022c3078832937b1c741708b6312061724941462b80962e1a170c61712061c8438e87150e021c7c7e890111b4e45841708ac9165a2c745b385f3294e2b8469f945f01f207146cf42e18db618ac1c3906f038a012c170482f95c60b941b189bc85c3412c04582e1105e4742315d161294e33c451a904d280e30443a18b991376308c41283ff0c554136586919d159d369e38a871d1fa2369c808502d9616200457e5011a91e404280ec2cb20a5404643190e69fe30c246534fd18db63e4e0958f929f1b208c6f492b29eb70b2c5554bd797ae2d9a7a3c155156533c65af8b6105962b145558add19e22c1a77fd4990029044e9ba8b3a8187030c0894ed59daa2a5a710d0e5083638826d3c6d9286d35ee1f98da69a43289440749a3934629340424c698be646f2608cb5115b2355c88e471f9e26492a360c2cb2749185e4818d2121b634843ec86c1004a1c7438a8a0123c90e56390918f140231a41ca93070e3a280401287150c2e218c608439598d2185c38e87210e3e40441ca8b630fb245ca1cac71f0e421c7480880251af60e545b24d7b8e021c7460d802518ea280438a880f1376308c38f8721202219ec31e839715ea012c6bd8de515be1f841bd90cb190a47426bdc0252469276e64289da98d31f945008b688c2f009438e87151402306c3908c69231e515c9f89213250a31d438087430d724d644088d7b1376308c41186171dfd31a6390918f1402306c6344ef98b0229aa63acc7514a22bda60dcd21183608ca690c72125ca2da460dc721231d0c261838308941711ac94649db802a1dac4ed49878c2a17844c3923e93bb2d7c4008c1b130f00945944885930e273a165c8850dca012c6588387072e0cd41658b2913ba4cf49a284b70fae2b145838b1916c245f469049dd85962ca419a804b13ba0e5c5a68b430c62282c56290a516321f243e687d716c245f45e785f305da44742a193710e0228f41dc902f0ef23b6e11b8ef894170e5c5a68b430c6227741658b291002292c50583cd05ca0d8c6748f8d193227044e380cb03f607e44628883224626240d888f391e60aaa165ccb113ba202c1cb8025059636c2258c4b11fa1380e7f88fa893bb2c645af8e03158a32c442c8b370afe2c1c4ee87cd2149380e7018b070afe175c59b4e03a36a380c6584ed9a31a17446dd4ec9900a1892701cadd05ca0e5c5a68e03168618c44258b6122fa2f3c2de8b289c07180c99e4dcb8ae6209a6afce3f19f134867f48b5f10b24c2a64ccc9906352df68df83cd1b9526f66af8ce8901b06b44064885a36a2b723d2c0ed1f2d1d863b0838721b91d8604986e10ff2024c3ed802321b9088e1c18b7d01da1f3494f93ad065d024e37281e10b66158c048802504460df47d383831d560e1c096927126f220b407f80928bdb161c09640939e22024a111c7fd004a158c11188628b530ffc764455788e640ea24ad4ef15320db4559415587fe2b2a078cad51db62b42048c1e10d9e1f642b180250fe602440788155059716cc43141558ec61d840aa40f181221b3c3ec87f30ac60094688822310c61e8c07882410d4a12aa078c6cf03c202443ec87f30ac6009411188630f46433c3d290ab072e1fec35682cb0a9e1f542ab808501e212548e542cb8d9e078404887d90fe6158c0128d1110c61e8c86790ab06fa0e5c9bc87410ff6153c04e85df035a069c16585ed0b510b2e6f690ed26bd088e2d981e081230784688837d06c2158c3fd86cf0fb21fcc1cb80250122088c0aa86a90d4e085c113823d091216cc04280250fe6158c9bc8863110a12443d987011142126c6db9059059626f482f8fd8859737b44e089c71a62220c16585c2910b02142a790790ad10b3e1ae81ae8447122c3558241095614b4297886282ab00542d981548123078436787d90fe634441be83610ff60e5c2a78563004a0274047822b0166225c3e88f5b0b664de4431928905ba22141ae8223059e125404842238ad2032c76c8d4526be27044dd88ff18464c2469041559eb6191c3e88563004a1b3c3ec87f31a22218c1be839726f21fec04e81550aae177c0d68e6b03be088c57c41e19e8e158c80e8fd51c0636c401281e1013a2724a6b94849c0740746d8802503c2158c04e89cb24e22aa45ac8b0522122b0c06b836d2099155e2ab801f011a380a80ec7fb1b613f566d886cf1eeb00941ca45638ac616f47a3c3971b611fee3ec902c8ac716f49158db110b2334a04ec09d004a48dc2b192928eeb0e1c3fd409d9bf210844258cd301391a667198c7d0eea105c00a44219bd62d6204ecdf9225237e43eb80af048a212c7ba8a71214a10847a38417082a027400a869923dd3dd67ba8b051faa2c5a7bac2451bf2212c3eb85c70b322f1486e4f47848a02bc6fc884b1e8e38cc421851b1a4e0054163805d1e4205741d94f47848a37e44258f47010e33345618b05162e3f543728f749fab09142bf85989e8f154ca1287339a3a1ccc80e4df9999a2d6a6eec85907bd04b60968ab09afb1c2c1e78d7c9baf1dbc3b880149a0b052c1db4ce18c8640243b4809b035a183c4b18df90a2e341266ec3f3199130b62ad922a815f1b7c0574a7d95a21514569498ba4760914497491f8526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e49f392c90d6614dc58b8581160a12643a087b305a205ac4908c231a86463224cc3d1211d01e6898938f15b6465c4e789d518ca220c96486b317fa126403c93b7166a28f429b8a0722622b6c1b593fb230a416c44788c90e022aa40df843523ce0b4456187b30702374c352914097fb28f48cf81832156281c898938f15b60dac8cb89d511064fec8c2905b111e232444688d9139e319496486b31a624edc59a867b0e0214dc3d982d117fa10d4a3980f520da0bbc110519f940e44c49c78adb06d6465c4ea888327f6461482d888f11e223249db8a3d0f062c5c2c481bf233b0b5c21a5197a2624e3c9db8b35162e16046a18b05231b16cc59351878a8a2c5a8c2c70d16812fde3658bf6a3031264554516f93922d5a8b6cb170b0e2cd28afc52f095544c658b8a3d0e0202cc1be8b5706f6400e2c48aa88933162458b40b3845a466418286c919b647140d4801521560afc73180b309321eca4cec99d16b644c458b499d947a214437083c305ce0e2c58b8025164e46844e08a3d0e0209142a288c50c5e48ec3af89750f62400c10b82d115b64cac4ce51318c2a4c14885511596821c3c74150fb96821c3c5418bb51695431e30488469fef3fdc0d1801c9fef4d340d1815c9c931f247244fd985be44b27dbc72b18ed19964468c1703f619923a6cc9d0e9a3fda77ad0d906ad3a56368887c9c871b1443e4e3183aa07f22fcc5f90806209a717c63118d630ec4978c5d06270c4c4084dad8a4e1e6268bc8591c59316e095915093b307d44ec4bfd87fa06d421a485383520442041c08313962ff40418acd18b621644298af715f237b468b8ab5237e34c43f6839724dd345e3fd8082992332440424c5b99a6020a5fecaeb1fb20e5c0414a9b877210ca4dbc305136d0dfe2fd8c5a81072a6c041878317f9020e1bf8d171b622ba457980af01062bdc54d90c71fe62b3457c911d03be1c0465594ea95372a6c88a8d1786fe3f445784c0d81f215f2369c6d31819300e3018e988b9732049168e950c7e02121bfc5cb18062b34573837f015e2bdc57c8d1715d6217437082470ffa2a6c1c180191569345e601837f0dbe18545738f9f1f6d300e3ed837f015e29a442e85cd86fa1fda1bfcaef26e22bdc1bf85cd1fb22baa1bfc5c72452172c5778ae515ce300c566837f0fb63bd49b88af71c864da2601caef15da2b946d88ae90b962be42f98e150a7e18c43128ab5070a300c2e68af698074dc42bf86df15d623f642e87fc8b9723f43eb8aed18c22ad47f985ca91fb212c47e4bfd870e2ff42e687d718052ff65fe8af918af1f5c8524bfd97fa0e1c577882118ad17365fe8aeb070e173425b8e2e8b9b2bbc57c8dad15d22ff457580af0b9a273c6968af315da345c645847d042e2ff41c3804b0dca12a40dc808f23a12ff66d68ae915de2ff42eb8af697fb202c1238af715e6009c1c38bfd15f24dc43a194a7267a340c5668f13139e2b9c55a8d310a8a1a1a6d6c387004a36c45f285630b662bdc57c8aeb0fee1f6c57385eb03bd315e57b88631bb64dc25f2c2231b61173670a85e51f19172e5778af30c9e2bdc15d90fb26e20f345cd87d7269e27044e189c7114a23fc696899711062dec57590a51aee0f3418686b513d6299c5158a9b06da378c7ab91b5159a44241fe8dad09ea41e45c7447f8a6e11fa092c731024911fe3718a84804f0aec0138245a262091215dcaf718ea00945124027a2be2be4427896f103a2ad415d8af50fae172c2e38e3115ca2bb40138bc515350aee8af8af9109e00945f28d1b0b960aec576863d17661734149829d0ede1bf477b84ca8577171c572915f15f2213c48f8af3103a2ad44b78acd06c61efc3dd89eb14ce28ac62b8b81135626c44da8c6b18da21bc4418e8d13ca17341dc87410ed21dc43b78a1111d62bbc15d81f901a61a2ca38940b0306305c44c847f10d54456572858315cd25be3ef91148b9b00945128af713ca01744f280251a361734149896f22d61f248f7491f804a1c5c3ac85cd1a36172c48f89e498af1acc35d86b715e62bbc42d871718ad45a6935915f8b6e38528add0970441455e11687e1060a0d7a8aac505055a2262041c6df15ce020c2f98af8a297083c68d5149819603228a1c74f22852ed69f2909517692e8e38383c903f63dbc5d14d5b8806356a8a2c74b22871004412513586de2e0461e8b9aa2630094949512385d6034c18f5115909e388487290ed8c122112873cd0f0d96182429b8a84a15b238411050799d5a197c32e81f90f39419656b86bb15b93cbe3228647265911e648184789b8b42b479793d09783212c6e24b6f82be1f52528d47b1781016602c8b6e83bf29440ef48579042215a05fc547017d150e4108542928b25145774ddf85ca377a11cc8210471416641093ca89eb18c427a5053815e4452011c247004531ce1b18c728ef7069c3bd4ea186da3a82826ccd316d135de35a94d8830f0be40c34d238eae4192326c6b50c99222e2aa888a973f35dc184448d860212322a9c7691a450c165cf80e682bf154418240e78606057a042c0e70109053e0a7808482a7054c04240df81be0212071c0e301090386070808482b3056404240bb81760212063c0c7010903060608084817b02f404243058aa6021205cc0b90109057e18280848147028c042401f803e057a0aec01f02b9) (q (ReplayFast.packedGroup 6 0xbc4177846308c2270c4388997127e445427a84b51e6503567ba80d4a25f139442e86e10fe644bc3fe47f792e626ec32f881103ea0ee492244e583961fdc27288631961088e1c380ed1172088c7ac47f789ca02bc3708397070e1fdc3ed8f9ea26318f463b4f838b022c3a773cb070e062c026b5cee716552e463188b12933f293c5078b9090730a2c8ee81d68cab461c49745cd8c8644c2220c7db0b9910fe31e8e82859f1c547414269987635aa0ebc65503ad030621f8440816f009413c8b49236a2b8c05b8b611faa153c2de8b670e060304111839715962d4c13488a521e611742b480cb1df909a60128279169202dc5b08fd50182088c56585bd16ce1c0c7c140c1804a3f542d984e4816f1b847ba80250dc246d413c854f231e16fc2d9826901221d5c1cb87d90e363a4c321899f016e20e4a0481cd190a1f542d385ab002a03041674269a36a16cc13451ed88d242442b44269804a2cf43708b1f1f3e09a2897c383225d401e1bd90069ccf0efc61f427984f200948f6427984f224f410792e5231e399a8f8d1f116c9399e0128e6684f3009413c51f3a5ca393a8f8c7e5004a47c458685b31c9d47c6012917ea3db185c5ad4501932a1e6227dc48509f614042cb51eb8c6a47a617988c2a3cb1f849bf935506b147860718568a3bf008432591969cff39fca544d5790460c9c4124bcb905a2f2c6ab85f3239724ec59650c98e06017a7adc5831eb539cea2690c923961794739893b1649474e8b0823318e9472e59485e5166d31a62c18ad0864f31a46cb40e58c7a0c9c07289030ce547262998475095937266e48afaa38f146428784aaa37b241c61b4a198c7a3a9c38e935b0ce22ea423a846b011e28648cb50f5a1ea07628dcc3090fa946ce24483088aaf03b445c85570ad143d687a89c09f633ec457151b1834a00728cfc2fb134609dc49590d6a32f1be437e8515099546362f9824aa30b0ebc208840f002945b6047808b0c253ec617288c29807218c60147899856463458b8789166a1f648528e8098331f6460c9146978311f42be45ad811e022c30785ac901b056c8eb40818fb202044068bc0983347ec23b815f03c630620cccb1115aa2c8455e819915453bc628b80808f1330ac5aa91850f121f5c372909916b11e2604e8c2b16aa46145bd8b351de21f5c3c490a515513bc66158b55230a1f5c3728ef123722aa2778cc2b16aa46145bd916c8f132b0c674836d138a271c43f88830e820f340de91e7086e0fc43c488490bbe18720a6cef1029930ae95e839710422aa48cb8b59257a1f64372809d0ff20d846158ac31f62271c4418a6507fe189c69d811b23cd30ae3728c2b2579467620181b523cd465e37292bd0fb23f2c59a90dd072e4af20ccc54506ca0b9482840fd81fa06628c6cb7b16b5461696a8b52a2df524c5a8514190b20112898c7570df144b63f286b7005e2d4a776c6d119bd0cce1978eed066544562f885f5113934be69a8d2f191543ee3d186aaa0db1b44644504f84661f64827505b900a1d242fb8c6681130be40444eed8fa23bb417e5055808a2b0a77fc6091dfd03168e58227018940c60b98ff69fcf458469f49278e8e4dea063c0c7124d3f662a290509e47210c42084150c113c3e4e088c50a8a2c4a71acaa101ae2bf26d7c6cf191135766ae8d24947b28f43d28b571b5e2aa471a83350f4a2d5c6d78aa9004628f271ac6df20de2b6a6d7ca3d0f4a2d5c03c885d22d901e63d28b57147a046403c870122da267636f85370f721ff4127c24f1e1d253621b82d10f691e969dc8a3d0dc60d245ad87010a6e21545428fd90f5e18243b29167002a2c141a48b5b147a215429b858f0c5a070c554469987021e921a4c7e50d3201e491d87ff133a26ac4d889a9187621bc61183490d6621f43a68b270bf23f244a643499b5e2cd41a483711c6a2aa26d7c6990ffe26744d48c23228626ac61d91852162281c7e49114940f100c6d743498d320d2434c87ff133a26a461189b110de01e491d874d1e461a643ff899d1352308c8a189b51106281c8c28a3d0f064fec9f3905b111e4454478806523393c8e4ce89a9184626c443787ff00f248ec34c874d2286461420191151c8b0f4461f499d933a499271aca3d06c20dac1b78adb1586200e02588030a6e374c256844901c24f64099499d933a28f43f4836106e20dbc3718aa91586427c02580ed02f643dc8b38f96856f1a4415b868a9af7100c8184c79a0aa204a3b0c761166931260718132933b0d2434c494d80f248ec34c8f23140e43ea363c53722591a6603c8b4a89330b94624907080f344c456d8a3d09321d7c5ad874100f22d5c04e83ff104a1a6456183cd17f60e5c5544699947a01e471a8b56893301e45ab809d22622b6c51e849916b61b1c42e8b35129a2c9c66889cd187633a434c494d80f202445ab46c780f2334c5ab46999c6a2b0a24cca3d00f22d5c36387d90e0200944288b270f5e126459a8699010626745618e45129a31e4554469990a21f6434c850d1fcd31e61b091311af62b6a24cca3d22de01e651e93b7166a01e45ad875f0fba2ff48988adb093231e44914499947a2cd45fe836b09321acc3f489ab18f330ec63c4bfd90aa2a343048840893328f442a87010f621ebc16885311c123f9c5784079a76e2cd48988adb06d628f438087ff271e) (ReplayFast.packedGroup 6 0x1c40398075009a078c73287e9136a220c4d8886f132e025c04c89950f321d04380870315062a3c15e8a7f059e0c865008a92859f488404b80950fba25b4421884f1d750af6027805100e201cc03a804d03c639944ca87410f0603dc10b82150cf6322c54994670df21f2432594a31086213c75841e381ee0854910807500e601c4028804d009e078c54382bd059e39dc35c8a830c7a2e144d88997188a1d04a3386f8857b0af453f82cf873229ba15ec70103c62a1c910809701321ae42808b8483c701d4039807100a2013402782cf06421b5c07b8217042a298c9108097012a0af454981e307e210d44928d31186e3ea45338a5f19562a3215ec6d700ea01cc0388051009a013c6ae8a5f087e3dda0f1c855057a431c304875f102e078c11b4d5d81ee085c10a8a6314020ffc9e38924864329dc36b807500e601c4028804d009e162c2c28a6b06423a0a64ac477025628a20f1c1e30ce5280610a8a632442025c04a83ff086903de75d807500e601c4028804d009e03dc74143998b0229ac158c12b23f503de1cc8a8701ee1d044ca8a7b056229fc04b80990ed22a4c5378c9514021c045398d5d0f29265691086bb170226546224c95992a3be207bc2b114fe1b4407b807500e601c4028804d009e48a43544399809e01d40288073009a01c41588a7f0da203dc7a68e82856303dc75d83990dc6085453182b1151e216c6ef8a9307fe13a435b8a7b181e2a0a6efc3990dc60ac4547885b00ea01cc0388051009a013c6ef42b1a44238244928923124234c46328c3b18461fa41588a93151a312c53342b18d6e29ec10a8a6307fe333c54186810e2a18f47d482b0951b21545fe8a8d0eca3bfa704c21514c6488404b8095086a38241f883ff14ce2a4c42a8a8d21d90e66910809701322a1c35c8e85200e2a3c5c289b1136a265c4418799225e1c04381839914bd401e35c821514c6488404b809909d22e141f983ff1362299c5498997109e1e5c3a08f229d0b3a145478eb1950e1ae410a8a632442025c04c84e9170a0fc41f989b1136a299c4cb88830f2e1e64a3d87410e020ee45418c9704de34749f64e85950e1ae410a8a6324421f9404b80991016219c2748b8507e20ffc4d88a93132e531c4214c1f8bbe187453b4399950629ec36e839881ef01d4039807100a2013402780f7183e39dc7428edf14ce20245378545042a298c176922107e64fec4928d3118ca30dc3f4867d11893a1607b8a67183e01c4039804f00ea01340288e77042a298c910840527f613a449289211a62308c61b86810a51377e48f8e82983f085453180f714ce1f74549840514de48849fd8925124234c46118e550ae637a2274c21514c648848ee40f7a442025c03a807300e2014404a804d009e461c2748e7701ee401c60f8a870dc61f2410a9221012a31943f486b714f645ec535858b0b1e29dc52d901f1e562a3c52f87ff079a31e260fd221012e026460f44e9a30e29bc6ef8a872442025c03a807300e2014404a804d009e16045358eb11cca13a45c04ddf94de1f7454991870f9a08545319221012a16142c4858114ee296c535901f241a2a3c52f91e71bbe1ffc49085731d0947768ee92c8983f1d0c35c8c1f1709461e10a8a6307fe401e3e6821514c6488403a807300e20144026804f15263b7c3ee8a6f1cee16142c485810a8a29dc52d8a6b241a297c1728eb11cca1adc31885c7151e20047df4cdf876232a60a7806e95030d5c803835e842b488453785890b02296c535837b042a1f3c3e587d302be089485083f127f6249463287e90d6632a486c8a7e842b29bc2c08a6b1d76461c52f9221042a26d4441912f0b8e2a3a10aca6f0b12296c025837b0b0229ac8c392210fd21acc6548a7f045a47ec66f8259052e08543238305150132a63598a6f0b12296c025858114d63aec8c38a5f0d6e462c53d8ca9150d48a63218e82a4270dd436e85caa30f484c8c38a5aa4270be453785850b02484c53b5221a4423aea48ec91d01cd489636e8c80a15f42bc101815ea4430dc41b5836f14b6298c52f82f914de1604909ca6b241b42bc904c20d22cd477604a809709d313a44da51878b1229ba897c3cd28f544b61e68a5e9fab296c2c38a6e9f6315fc5354ebb9d7629da7bac2931a35383e42c89e4977711a42b44b7f946e34945194a17a25a1aec5b0482f81aa393a033d18f00cd139632484c91ad24b920e5c813101e0f44386889482432c3496380d58dca072c5b38121079a13947ea80d523a62cbc5ad89f1137613f43e487db0fb220bc7d88b5303ea18c45a482e10ce513f62728b7f1775139627281cb16ce04841e6830d142e295c89791b516c22d6c5718fd105ca0d8c5a487031eea4294558918717323f4c4e080cd1a6216cc58f85c301fe13f41fd83431d5a236c70751878396461c2724f75839613947ba91878b6645827bad12f16b63f445a487d916a618c458f81cb16ce2d8438184e5024246d457182e5173227042d984fc8243072c5b384e50dca2b2c1c18c6102421fec3fe87cd1e262b8c5a98b1f10ba2d243188b610e061ad47ba91672822083457c8c75215e1fdc5588ba519ed3dd627286e515960e0c3fe885d0ff62d4c6308f1316922d8435a81cb16ce1c0c3188b1f02422b8c3e68a1714ae2a4c5868fd501aa474c59787f7180e230c7b2880f0c9a))) (q (q (ReplayFast.packedGroup 6 0x165c2cd828d09a6059c38848b99002478c37b48858be6178406a8b7b14751e962748a4f110a1e945234885815e292c47e8a370a8a00e401e88591096295c70888851a691e962748a4f11fa28dc2a288a3007600e401e8c0f147e32344c188f70fe615f43eb85f314ad13a647e8a370a8a228c01c803d0b4628bc2c285891476287c4b2897d130621bc47b89b10afa17cc52b84e9147e18c43d285c714a6200461d87e906c2204449783b9061e0b8c45c8a228f4b1e942e38a528f4b1c0451f87030f4a53f452544e99146193c23b84e909fa45424b2c8a3007600f46468691147e18bc23b84e922a123f647e8a4f12ca161451d496591fa293c2d98f3091fb19ec6d885b3004a295c4518a3b0bd623f44ac8cb710de273c34a8a4b12ca161c50f4965815e294c83790b7144d1a5601d803d0e86431434a48fd804a295c51d85eb114600e401e857d0f7a1f142c38a1f20de289c52b803b007232e41ff937c9147228c3728a4e91471acc01d803d1146288c36e8a3f191a21bc4d886e32316292a451c5810b0a16245178a3b143e045e076909f241a012c1c081c305fa0be408b81328a031f3c27ec6410c7e4782274c7cb0f9e28fc33a84e902be28bc2c08583149e429450f44e9840a28fa194c2ef06510afe3648cc3057e310221fc269124626ac3f4941d0d660b443db43218afe2bf2167c2f9045a475c1ba91d521b23cbc19642bd944a202459642239c362af210ac41707620ebc0a58ba1103e213c425826f1a3a2da20f1c27704de054c0a584bf00dd03de045808d230a387a04bcb29015e2caa04acf2900bd02066ab82331a0501d635290d280a30e5c36786430ed201d45bd809500a20202039c587161d014604a8b7b0ed2190c6d7805100e33f7456a4051812a2dec36787690c861f643548217044e01d4012807306d2025c58880ff00e21fec5b78abd00a2426c041809984d2242204bc09516f61b3c3b4864300ea00940398587037a0da436787d90d52089c353922b0ff62dbc55c8489079a31e418483f3010502565bd86cf0ed2190c6d787d90d4e1aa41138075004a01cc54c8aaf0ff62a5c86f922b0196057c2b48fd11fe6122424584730996269a039c07315422004557407380e6020658e8587167501d63ec86a71de20202039c8011c1a3d9a038caff0d9e1f643fd9099157a2cec86f83971301014632187d90d9e0c2402884fd0ed23652028cb1100a23d8419a8cb9139e34c40388397268101c63fd8cd880a3190c4108e110466413c1cb82fb06022a8c2de8abd15aa006459d404f98c23aaa026c0f71516078c0268a731b6216cc10a832114dd013610a8a6f064203dc5458b7b1526025c1118a6b009a2a1c42e88fd14d20e0c04a404d81ee2a2c5bd8a9301322a3c4008a6f00e201cc0278075009a01440f18e771a6a10fc4e68383187633a452f409781ee2a2c35986e1012d088e15e821581322a3c0388073009e01d4026805103c639dc53780f71516296c1c382231b6229cc10a8a930be60b3c53b8247150e24ec3a18a7b0496366c789912c859f29bc52d82231f61085652d822314d603dc5458a6f16f60852111c0f71516088c62b8a92844703dc545838701320b3c21f8a870dc221743fc87cb0f9a1f6c111809594c6025452f443f81322a3c0388073009e01d4026805103c639dc07b843f15150b3e16780f715160e1c3fe908d0d66025e04b8a86887f24ec25b8a7a859f078c07b8a8b14e62f9452f8edf012a46d4531409581322a3c1e687ff012a0d8c1ff8c78813303dc54580990ac629ca04cca6f01ee2a2c04c8a5b059e2a4c5bd8320859f026452d82cf01ee2a2c0578a8714de01c4039804f00ea013402881e31cee20142f980970d661ad48da8a7b14c645ec92580ff1a7e297a04cc2cf01ee2a2c0578a8700e201cc0278075009a01440f18e77070e026454980970d661ad43fc860314f5026607b8e571515025e537807100e6013c03a804d00a2078c73b809701322592190c58714ed0b3e5358a6f059e085407b8a8b10b2228a167ca6b057b160c53742158afe29da0f1c0f7151634440f180f71516025c04a836107060e1c1be8a5f14b6298c1ff82e5086a2494698877714dd078e07b8a8b15262dec53b81e3151e212c3ba8fd483c73b7c40081e301ee2a2c1b0838314be3fd489741e381ee344454540f79d760c84547804f00a201c40398075009a078c73282bd0d762a1c29b86b714fe1acc10a8a632442025c16780f7152621541cc87af14ce1c0479d40f786422a3c07b8217042a298c9108a0107fe1ffc49289211a62308c1a28cb90ae629ba1ccc7dd15190c86027805100e201cc03a804d03c6399415e86bb150e407c027805100e201cc03a804d03c6399415e86bb150e216c35b8a7f01ee085c10a8a632442299c8738c37152634c44928a00859f013c028807100e601d402681e31cca0af435d8a870d6e29fc3ab8e82857b013c028807100e601d40268e83009e0144038807300ea01340f18e65244203dc10b82cf1cee485c3a0821528ce0af454387e9136a220c4d48ba514c630dca3d84e914ce0ee41f883af192e0bec38b8a5f225e2a3a167c2bd150e48843f489b5110626cc43f89a9174a03dc10b821514c6025404c8757059e30dc50084e914ce2a4c1f88a8d183e2122167c7dd06410af6910804f00a2) (ReplayFast.packedGroup 6 0x3ce0578a712282377439c407f8fb62b6c3ed800715c201fc2b18a7d15a21f5c06a8ad30be6201477980af15ba34d44e6892d0b3604e48a0941f15aa01bc2bf85cf159d01fe3ed800715c202bc56e8ef30fae0354257856315a22b4c53e88050be6255c69a40078fb62b4477987d701aa1f2c3e487ff103a214c56e88a315aa03c447b8ad715b618c4003818f15a629f407984af1752165c4b0892d11f223144e689c518fe01fc409838d0e82020c2d38a29027903ce02687db11462b540c78ad314fa001c77988f715ae18c44298add15b61f5c06a80f10ffe2b444f387c903be020c1c7826f04ea00540c180f31bf601bc3a084cf00fe092c4e789cd118a30ec4968d9d0b361c3c058816723e903ce3ed881d03be020c3eb80d50ffe1f3447e881307720f340798ab291fb1f6c4518ad5031e2b4c53e87d701aa1f344dd8c23125206047e3438f8f9a1f2437e86ff1b7a19a4682875c83bf1f6c45187d701aa03c4885418f8fb6207456d87d701aa228c56a87ff10162b443e4818f03be1d0403f89cd18760e3c37e918f102609bc6c1438f8fb62b6c0ef86f315a21d044518ad50fae035403f89cd18761ffc40587cd0b56204c1dc83b51b05077e0c787db103a2b6c3eb80d5114603c43e687c90df21bdc26084c9071e01bc7498291052609bc47e833103bd23f604180d5010a038c5598269124633d21c7c5bf1039063e3ed881d10a62b74a0b8ada800f1f6c40e885315ba2b6c3e480070b7e5252003c04d00061f6c4298add11ee2b6c3ad84f11de62b5c31887d701aa228c56a80f10ffe2b443e48ad314fa001c6fd86f702c21c0402f91031376308c4948c7f0572166c1c780b1031e385a003c003009a1f6c4518ad515a629f44298add11ee2b6c3ad84f115ae1f5c06a80f10ffe2b444f387cd0f9212bc26284bd0b2e3ccc49688f90e1a27344e28c7f10260fc49fc83b90106169c0038cde91ef180c40e48a391461f6c4298add103a2b6c45cc5c91b79228e3ed885315ba21743ec8885848e2672429c81d10161f6c77987d701aa1e0c3018c82903b1f5c06a880b0fb62b4477987d90f9a1f246d88ad30be620746418add0e862f4412583cd156520763ed8ad1159e15fc2c18ad5048e2a623d2c51b0c251c462d98db085ef000c17b4695a07e13848ef469382f618b22d1c35b10a60d5a29dc7df0eb2439471090c68a534cbc57a450596ca2bd45a78b4515be18c471144e98dfe144c7fc443f900e4b1215ec6d10c86276a15dc2bd057501060268003122e0bb42948de5080a3954205840d0a0a389403e80ad11da01021cdc81d19990d0e1c9839b02ce3b1203bc7ff1dad00f60d6861280770bf43e980ed177500e638084af0df5000e0018077149e1a5450f400380ee293c2d18a2706d613a401d80390006288c01e8a53087e28ec90682e305f60d0c7808a2a887f1c44519403d80ee293c27485c71476161451940038006295c2d18a2707fe01dc527836b1d1634c44e78ba509d228cc6a18693146e16f45294003807a14ec5258077149e168c513836b09d2000c521875f0f4a08ac51985851476171c1cc8855218e14dc5298a2b07e210fa3d2c00314861f743658f4d148d14ee03b8a4f0b46289c1b58e8b122226d4274800314862e048fd8a3e807b01dc52785a3144e0dac2748003148600e401e87cf0a761f4c394815f0a9e42bc1138a3714463a2c487891111ee26d42be85f314ae25d40958a4b170228fa388c0771d6d1a562c48a328b47000c521822d0da20c142d1848b09121a543888a1f06f647949ec864721b11c4651980770b12293a34aca330006290c1828077149e47141bd8589143d168e0018a430da208b43f086ad0c86291a274ca2f00ee168c527407789d232d45198039007a01dc52b8025146e1514442857c80ef000c5218d1106c201dc51d84e9196a2e943668a33007600e401e85eb0afa161c3e28a1f068641bc51340778006290c36687d916f63f2c52b8a531392292c34a8a3f0e0601da34ac00314861a545bd8a5709d2308c36685b318321d045bf469594662dec52b8003148613a45d2803b145e160c50f89e9144642a44e58a2689d326ec5198003148600ec01c803d236a289c2748a3b0b0e287c4f48a2305ca0d8c1a1890f1a6223dc4e78cd30d2a295c2f58cbb0f7a15f234ac025109628dc7fd8a5289d3000c52186cd0fb22dec7e58a5714a613a4349c9bb1f5d01de0018a430072272c3fd8a271e22288a001c0031465001e3ad8e06800700e401e88fd146e15140018a57000e22143eb857d12aa30ec03b884b14a6200467484e998c2288a03bc0070006295c3eb88a30fe5001e2748a4f0d6e28fc35c8a4b000e1c54523400789d21adc51f88a30b0228bc75c820f0b0a459c51d40059d72083c68e400389d2291c0018a4f0d721adc5258a3f0c7a1c5463b8f30800700f447e8a370a8a00e42f9857d12b221bc65b89cf12aa24b461d880500ee001c002800313ae1a5452580af14a6165c2cd86931b3a204c387870d02ce286a349c8fd146e151401c803d0be615f465b89cf12b221bc34a8a4b015e294c4aa892d1876275c388424f8a6e091c3fe824f0f6d13a647e8a370a8a19ec01d8039007a13a452787a514a622142be895512b224b44378c8d0d221a4c51f862f0e82291c17088b88e2301344008d9d1026)) (q (ReplayFast.packedGroup 6 0x1f9412380970bae1d0c42c83291076001c3ed87d905fe021c24e839b0106340c176898b1399091e3eb80d500fe175c194883b000e1f343e48b2d046e2aec6198b2912762f445914237a37e34c434341cb800e1f5c06a83ff0fae035440285d7065201fc00387db0fb21f343e4841f046e30cc5e8824703961b0449d8e7f223a150c3809271077227b43bc902f00963b6a123cb470c62284c06a8f43163a201441d8b5f18222f4c5e789cf139a517c372804b08fa120424188a5125a12a4444859708ba24fc72f4237883e1f5c06a88050bae0ca403f80070fb61f6411b824f163a517c2ab8247139e3042127c237083e175c19487d701aa1f6416487410e861b0442e86df049d0b2606a90b3211e1c041e68eab10ba221211bc41f0bae0ca43eb80d50fb208dc42e8247133a0b8451542378db21f5c06a8805000e1f6c3ec87cd0f9233c43a18825139a30ec16482e522122ae4564805f13e21c045618583077219cc54b902f040a0e1c025823723a10b263eb80d50fb633c43a18805104a275444189cd1876273c69888ff0db201fc41d87d90f92231473a863914560b84338867308ea11ac10782050146465c0379467006e05841648495146244ec60a8b71145f1fbc1974a2b96b22c5c7f48ac2883f1f5c06a88050bae001c3ed80af10b2288c5138743083e209436c8ddd1bb6273c6078cb122120d846f84a279eb62c6220fca2310b21f5c06a88050bae01fc194883b000e1f6c3ec8743104a273c47f8a27008a383c88483b9118a32c4318841e944f1d0c4028825139e20ec91d85ef8bde2312511c859015e1f5c06a880500fe0ca441d80070fb20bfc043849d01061e2491d82ed1e5a44422ebc3290fae03543ed87d916064e445118aa7048e175c3eb80d50fb22c5403f8b251606288c55382cb1a86273461d87cd0f922d448648fe9167e2f445604a238fb2160c58a4a1f953a006455b4a018e720cba1b2c1b108690ca6301832918660ca41238329015e1f5c00380d50fb20d945a88b1515820064553436586520d9405780070fae03543ec8a010c623e245a38019154928063ed9167065202bc3eb807f22c2001c06a87d9015e21745008abb159217cc16f911d0e021b1a500c3ff05ca28045e78dc094030ffc69e8a0086cb02bc3eb807f22c2001c06a8b1d15722a7c1b283ff143234f41e6811b18f1286658e862715711a0e341913d0cc128065a88b47165a2b24318854505ca111c3f6455796a22d1c5968ac90c62151485a432980fe001c3eb80d50fb61f6430185c7105a072c9e689cd18760ca43eb85c70fb203543ed807f0c06072c9e689cf1a6220b4003916714020e163e687cb070a155c8bb4a01825a33dc6f0808286530ffc75582e51f5e2d445a38b2d0c622f3a0e5c82d0be62f2c594400380060ca2026c04d0395267e026899e9073013441c49e98006013488a4665809a19924edc003009a3f3a493c003009a249a4ebc04d000641e24d3c04d000645524cac04d00062ed202cc04d00b126360268c168f3b0134001879c9313013471f4983809a000c8194981800633ba4b6c003009a3e020b1c003009a058a4b2c04d267d02fe02680be92c301349114171809a05c24acc00319f124c6001804d2a01243e0018c548e27013438948fd809a51a247bc003009a3a72023c003009a011a451c0031cf100ce026800300652276026800328e12266001804d175917fe02680030bfd15de001804d0aed225602680031319224e001804d1c8122460018f9a911f0134001913687af01341eb488d80062622444c003111121ee001901290f301340018f728973013425c487780063aa2439c0031d5921c602680031c95148e001852290db000c0268e2490d7000c43b400f8006003a434c00310e5214e001886c903b000c0268e708ffb000c43847ef800621aa3d1c003009a2e3a3b0c003009a227239cc04d00062262388c003009a21ea34fc003009a224a03ec003009a01f22f6c04d10f110fe026889480b7013402d43e3809a22421c7c04d111d0cbe026888c831f000c434407f8fb21c4403f40f3a89a17b4416407f8fb236c403f80f30b7a1f5c3e687c90dca0e0c3fe886321b6463ca4a8dbd1bc24c7c10694b905260cbc3d18baf0ace1a7a079c7d91b6216f43ec8db10c061f5c079944d10c620b465885ec81e71f643ed87d71b62180c07986e51f3e4de424a80070fae03540c78b1100322a8a0c7c3cd000e1f5c06a83ff0ffe180c2ad87d9031e2a7c0de8c78831f013400183cd07fe1ffc1728cbb0bd6161c4e789cd243e277c5528aa711fe34c461d870d0e1e1a1c6da8d5f111903ce3728ab9157a3aac7cf94c080ff1f646d886030ec1001e3ed800715c2158c3ed807f000e2b8407986d914322b6a079c7db000e2b840578ad10fae035456985f30fb201fc041843f139a29f47798ad70c6236243ed800715c203cc56a8d1715b503ce3ed800715c202bc56887d701aa2b4c2f987d900fe020c21f89cd125a29f47798edd01e6063c55994bb0fb6001c570838d8f9a24c40efc3e31a3903ce3ed81df15a101fe3eb80d51de61f6c568800715c202bc03f87ef15a61f640438ab302c201ac03480f315aa29f40c781df8c0652ea0c7cadd13ce2b5c53c804d000618c43a188051a6a273c4e888a51a5a23147af89971aee4f541758e871755) (ReplayFast.packedGroup 6 0x273461d80f684832d6407bca3d101d03ce0988241025d01fe0ab918f004a0c247c3828504de03dc14e805d082201fc07987c90df209340f986a30fc509361428157231e09bc01283091f0e03dc02e80f30f921be43a0807f0b7a0ee42d981a907e2153c06480e3004a4de48478e4e81e7055c12685bd0b660c248c78f87004a01fc430828504de03dc14c805d0352153c2d881c71ae61f5406486430dde038c43e87b101e501fe0ab85bd231e00941848f87050a09bc07b83d9077216cc20881a907e2153c03f80d51ae6032406580e326f21ffc40989bb1846209c0788a1921be32ec55e424d86120932142c54f06120234522824d835a522a0e3c157038e09341428309275d0e165d782ff84de463a142c4710c7e071c8c78e431f65071e8c7807f02ae153c0e3847106123fc49708f86838f055c0e38f870fa21b6c7d941c78a9e06b436c81c6849b153c126856902ae463c0d4854f0cd64b842388c1b06120824064424d835a463c2a785671c86071e0468fb325b618fc52241098e8e39a206dc6eb207609bc0ac90f0812f14a4461404996722c6c91a85e1004a2caa011cd8f0972323a003c0970212008c736810900461f6404b8b3b009201fc3eb80d522c2001c65d89cf049a180c2ab40238092025c03f80070fae03543ec802316422ccc2a280db049a08dc55e40db80fe025c08485d280470a1402487d7021201fc8b0800701aa1f6c85b89cd1876036c1268ce90046071a126c28502120e1206dc0070fae035402490b7139a30ec04b810900fe4584708910b223a204c67483cf07a20c8404b87d7021201fc8b089cd1876204c1dc8083107624b44e78d65050a046470887db0f9a166c2cb813909a60ec46e38425030609340a388bf118222b42f680db005a31c2126c07f021220ec4e680490fae458400387d905e20404497857f049a2c0a142c0972456025c0849379050a025c3eb810926f2012403f91611c22001c06a87d90f922a845538aa313be15141ff90b7139a30ec49686030b36165c8338aa5095e18c49f79081179e442c4098e810e021c3417883d10dee0cbc3ae88bb0306051a142c0490fae001c03f809705fe04248b08e1101aa1f6430182848653161c59842ff8b0e2c82142c0ff0a8a161c4fd8b3316620ffc65c911d0c621c3438789cf139a2f3c65b8c3b125a0bbc178857d1026165c241848107a2286a024c0970fae042403f91611c22001c06a89f316222c741ff8cb9139a274c4ea8c3b10fe220c6748ab906522a7c17f8369037a37bc9158783086a10c414283d10c062c4c02f804d0e1a23d41c7894929a20122194c109163a1f5c03f9161012e384406a80071972273461d8ce915721f343e58329120203b47ac432982122c743eb807f22c2025c70880d5000e32e44e68c3b125a2c3c3ed87cd1076312c409859b01060ee409c83b11b8e10940d4819f1b3d0bfe08487d70fb21f343e48bd1105909362a287d700fe025c70880d5049a25544e686850af909362a287d700fe04248b080971c22001c06a87cd187624b4409859b077204e47e383b1139e0fc46988cb7083d071e04b87d702121f6455e8eab18063c2a084c00702120bb4041808705ca2ae404b8abd1e16001c08482ed0106021c17287d700fe025c24f8abd157203540578ac50fb61b9455d8587152e012c1c38603240e2afc0458d2f042e4742084c0af0fae01fc04b8e11000e03543ed87d9021238544028087164a2c3c55d8b290e86071c6cb9163139e34c469686030fda2c8c2ba8998838f01fc3eb80d502122014587809706423d82084c0af0fae01fc04b8e11000e03543ed87d920b2273c17f883b118a042491580d51c2241644e78d31049a071c66c857f07fe2872126c0d516222bec55c858d07fe1fb454f81c781f20e1c0e34109815e1f640438329049a04240e5424d812e1f6412680af010e0ca404b863102124a3a194c08300fe1f6c3eb80971c2203543ec9059139e34c43e687c9065253343188bd113d90bfe1c682fe865341ec58a42ff8fb602bc3eb807f012e384406a87d920b2273c00382ff118a0ca430181ca86531f5c06a800707fe1f6c3eb807f012e384406a87d920b2273c00382ff118a156c4ea88831a6223fc4e6832913f62ccc55e8cd908ea373c1b18101115640040c78d47063e0f2c06e4329918a1f5c04b807f1c22001c06a87e507360ca419c8d3e8653231469888ff0fae025c03f8e11000e1f6419484750fda04044488603167d11d665b8d310c7218dc3f78101083f1a242be439b8fb2180c7c4432986c6373c2ad892d067e0d040ee8103020222ac80082e101ba0c7418f83bb031e2c942cd8597028e111443488c085ff41644ea888313a621fc4e78d3111fe273416482ff0a8a365c2b787ec85ff27cc5888b0f162a2c6473a854d07fe42a43f683630e86086c80087ef10d222dc170832f0a4a25a46f781b7020d0b861e5925285932ae42a28aba849f36a458142478db239820e5cb911629025e03f83291076001c3eb80d50f9a1f242eb809703962c2c11b8ab718662f44a6f41cb8fae0354194807f012e2bf4402800707fe372442c8a23156e34fc6588d98812f175c194807f000e1f5c06a87db0fca072c5878d97048e216404b8743049e2aec1728cb115421ddc24b8d310772273c707809d0101093e3eb80d500fe)))) (q (q (ReplayFast.packedGroup 6 0x1c1458e8d1d079619941f1888d026624bc895908315cd04ce4f988b107720b943e8864b01461fbc73a908315ce04cc083830312b60eba099c2e50bce03d430e878f1301031639480c50f921f4458b8a4d0c964782062cad1024e2c4c39485690196012c51481331ea612b486a84e700de028416f82a30d6e2c5424480c523c10a8e16f804b06ce0b943f488eb135626a41dc8c6d174a0c7c0fa8257042e0f348548b1d163e1cbc68041338dc61acc394856901962b441728367024e2c4c3f28b190fd223ac4d58c3b18da0c7c0fa8e95161e076458e8d1d02661c9458b41338da20ee4186813305460c241dd8ae68547012c82283030546094416c848529620eca242c19b034604d2181c26f162d04ce1dc87d50fc62f8c1dd8ae7202e2c5a093c72908ee13f465040318fca26fc5b4837b009600c437186d10dba2c6458a8b13024e060ca58810d21fa04cc10b822501da038c4dc843906de485c63d87450e8e168c242412790d21f945b487290ad221a401886dd0dc61b4458a888510b21f945b489bf01da26e40768b1316322c3c02581c9231618ac4d589b51fee30ec63689171106076458e85cf1a3a049c9ec8b170e4a1924a3684a5090e453c6b3801485b30b6414d8015090e2854284850f0df62c5a093c37b06060894100825328c23e4414d81f323be1f24662812715ce09141f88dd890d3221442c87e5137e012c1bd8b6908e611a4037886901c608941008253051e0a6c8ef8b1690d30dec7cb4031910a1f945b489bf006221a2442c7e5137e2da4075817b0fb521a6025837b0a560054114829700de11cc27384ac80631f944df804b06f62da4a58810d22ae43f40998b1508a6085c11280ed1626038c4dc846906de00c425448598fca26fc025837b16d216fc74a88690a56216400a810d0c5514ae025837b0a5601bc86a8469052e08949ec8c48852f096414b825a8a5711cc29584ac90d308a412d82d9231d21663f28b690b7e07243f289bf06f6012c0128b1f16d216fc03f810d02661a642de80cb1372506c58e836f144120ee70589910c1e068409a48038d6e2c4a3edc37b1b991f6629b804b0dc6374c2568449091d1f5e37188028f6301cc595879f9f062bf2199d16108423c8c1998779a422431a38fc0d5013a45848a08e1486431d243d1407386422c8c003807315422f141cb8753164a1b84594871f16422dec42c91cb01a901ce039811906422c8c5908b7b01aa1b7c42e885916522cb48b0870312762c943fd89cb15762b4c6cb83cd0f3e3c445fd80fb228a276a3a9c00722e51c7e587858715421bae1c3800718690c86003832118c22aea190c71f01aa2dec590800706422bf499e8e7c86430c847e8809c86432c3c38f80d516f62c8419086eb0e3e03544258b2d079a529c5698753138223fc6a381f506c63c2483a47538dd61c7c06a884b19d22cb238fc753165a001c8528aa10e3e2aec1b694a715a60b943138b7d0196276471a4753961e001c99e86eb10b2380459046eb800e3a6236fc00717910cce40591610842289420b8415002a1dbc278880108262b4c1f889f722b21efc3dd87c9000e1f744188b2b164a2c3c36f8b230dd6277419987318b0240b2375c7150dae1bdc28487ae866720043dd87bf101645644fb83f122c228942098ad3082e105400a84f1000e2cac3ee8b25161e1b7c591836b170a26ac4d489b518da2e944418341067e44ec6e081030436087419987a31576234c1e681ff06351b7e1b586b7259226ac4d889a9136a31ac4378ba511060d0419f88990202040c10e93d50f461c44469898f0ea61c0c5db913b2272275c89e46d990921f2464f46c18c220c22351c08f0116183a20ec41d1b751a263b088dd043d1a160e1911f025d168e49c87608a170c0c2d1445388ee12a4256850b08aa114c8a8466b800e0bec13b8b6e8a3b11c441a88370a39188e0038b7b20a6212c057857521c61282002c6dd192a1cc4002460380da3a7a23cc63d08f1175e1c091fe8ba7104c8938c868b970a8c68e45a5930e2c622c6caa316222b5407f8cd88aeb001c30780151f8a38ca2b7c64525f9155e3e990ae866703b41c082110665150e03e88f505ad134e00386d2893f33446998fa4893b11dc27784e71a323ae224bc06914820a5c5fc44758dae0dd42e544718832283222cc7fd13d1107e31e935b0ced0e6e36a8eb8871b505456542858c961bf2126c78916ad090631f864101c108c63f08622838f3d2c552407f8a9e009404581570b66071c03f8021071a090417d8e6b035a1044970918f0b6216942de85bb07b2116491b923921e21f540768291000e40a41b09379147a08c45b28adf00924472120c5bd071a01fc01081c7004a09341cd85df23f20a144e68c3b246e0902142c025050a03521cdc157071a09342d981c700fe02342a785b112a2116468a8b59004a48dc07b89bb184628f406a854f0ad2032c1cd80f1143232ec77e8abc873700949c680d4849b09341c6c07f1da61324324918f04de35a41508faa849b01fc01081570116093418084111cd5093601292370b66071c03f802102ae022c2a784c316ae093473581ad25c216949238231947a352c3598230849b00942d981c70986055c046854f05c609342ef92430b62254472789b90ad2032c510424d96ae491c91b824d1c9e0a1691b938c849b) (q (ReplayFast.packedGroup 6 0x33ec95287f7077205f44618811269e27044e18761114a265c46a8c5d068e38c2099c30d09fa0c7c318864f01b601cc40086df1c22214440585df16222c642f385e302661c0c35a90f51382270c4dd88a51a5a265c48a892902121d8446a893904c603c467d92a5077205f41a381fd001a075484b81d308661d04347844309f510ce00391cd1092020c1f88392868f202c13e906b291a0fb2131c0db00e62c442f185e70dbe38444288b190e0613f418f86b50c9e202c09989c3132e04243b088d5116a271c44189c11a5a34c445290f50c62001c2ef85010e8221241f88263079e0a0c3cc861b0865098e0fe899b227a00241a38263067d1406346906b227913f606d8e1100a20b6206dc6df1016009443186e1236a03c406d808301aa1d4c148822304d22424491858d05461f0206dc02501aa1ffc36f880b10c6001c11982d90a9e01fc2ef918f0eba35cc036871b04de50245cf86fb01b6056426382231f0e33a400a83f11382123469880f10fda437c07c914889cf417c8fb89c10b2a231218fcb3305462c5218cc86b21590b6659a8b17054717ac2f080d5004a01ca148c00718c108be1c38e46842b26ac4d48e75174a25820f5ce291c2a2be20e4c5c7006106e62e78d1d0b7a46dc8d38cc4834311dc2808c7681d71b8c29a84ac818b0dec9ec835a806300c42c287e516d226fc075837b15aa06840dc85bd16423da42a28005166203144dc82e506c2072448c892503d6230c4d492c917021acc35b8b3716660b7c397862b1c9e384431241eb96423da4034806d009618bc3188b33166a1b445d081eb166e3bbc5c08469225626ac8cb8aeb084e31b41498dd883d71b4402583030eae37ec5d4914f1ea5072617288ff18ca23149648b810c5e18c43298b3716662cd467587570b4e2baa0dcc0310b0a1f9406289b9248e180c7b3802519d2393c4dd83ff1a7a308c6e541a18fca03144dc80310b0a26fc075837b15aa0b941b08b69231e347459092470a8a3da41e68ce9187e32644e086b3118a18bc3298c5b166103ae3f28b69137e03ac02580c5137200c42c2836f1f2e032c2b28567034206e409a81c9033e121410a86e303d63d4c107829104020a7459883b323c25064575848907762ccc35b88ea842b023403687e5166e3bbc05086b30dba1b4474a84a50fd22cc45998b210c0611f44d589b10c6215147b48c7b10de24bc10b899905c65064a308b35042a2cf20dcc7e5137e012c5b480eb1f2e159c0d0806d019603144dc80310b0a0dbc07c81b903d62cdc77786b30dba1b4474a87e916622ccc5908ff70c0626ac4d889a90c6215147b4886f174a24bc11782e328320a6401b83b4845f0dbc12e82530da2085c5998c8b213618c47de8b3d15aa2bac8db8c8683d71b8c16f825c837303e43f280c513720dbc0188585137e2da40fa820f05220a7c14e8b310372491c2de8ff703d60c7c17183b5283107ae2de8b210a8a23ec6368cb513562e0459b86e31a023d4c7088bc083730dbc7b38c9a83431f9406289b9006216141b78b69231e34740378b21248e139c7b483cd1a9a30fa075c0eb02f63732062c7e5137e064c5b440318fca26fc5b48031018a26e40c9c04b07023b3434c4127887e23d2062c127018904ce58e8b13163220b40ec907c824f2b441b38127162604cc0c98b19170226ac635845d03422c548c98703163a06e468e4133819604ca0c9c6e308ba2b441b38127162604640d08b1503961adc3f489ab18d619840fa81330632064c10b822f05be34748c78b1d161e200461f419386ce1adc3f489a9174a26c443782e50d22485c19f909b1b66140c0c98f05116a1d820d0c6d1009611cc5688367024e2c4c0d0806f1a3a463c0bd8b1d161e042c40080f91ac634f458c8d3b163e0c0c1f887dd0ebe264442441a18da2012c5688127162601a40d081b916320b7c12b829f0522173458b41b988d22b441b38b81135226d45d2888303d6042c07c92190fda3ff41f881b883d701a40d881c9033e066c67681b995ce0c247c341a1809611a41728367024e2c4c394821703722c645c08b1713522e940d041b98456089c10b86d100960c0c00a911f025e06c40cd80c906122b9c8de8cec8267012c234847308ba2c4456882e506ce049c5898119026606e458a82d916321aec5c082a311d62c5c4d589a900de190c6358c6d174a41240fa856703d6085c0d0c33f21360fc407c9335025e06849028fa5163d07ae117829b03d60eec58e8ae7254644aa16cc47315a20b941b382a300de0b7c0dc8b1502322c440938133009611a439482d90e5e4a8c58784fd0922168c18e88fb1846334458f862b909a311a2d1c2e50772340458f849f103e085c87d44fd95a20d9c18687e50f6612ac3a086a10ebe1d5c34e86a50faa2c7c6fc8389061207d457383bb14d90c0e245915e85b30c34301802514322c7a151c5bf161e174458e88011aa906e608c8b1105ca0d9c093813308e62c4c35b81b9054601bc2e881eb163906e658882e506ce049c58986b70cf60464099804b08ba27cc58c81b9011a13c43f488eb135626a46358ba523261c143818b1d0ba2159c99a83cb01f221e4332413388d21174589836705ca27cc3f286b30dc61b4474a8b19162a072c5878b8511d62c5c4d589a9136626d46358c3b18da2e9443f88832336464c0ec80130e02) (ReplayFast.packedGroup 6 0x216c48f8b268ea701cc765472f8c2a00c2332c7df141249d423841a788261f7c1808765220e26440d3866486670ccc512466d877207d40398b2b0b1e2a843368ad305f24222336c07316561aec2c78aa122f22ba417d83b903ea19b2392c07316561fa4964836f06e22b4c55d8aa106021c92092c02500e62cac8bc8ad3024a26ac3f4836f06e22aec55082f90e4b48343cf4125804a208461d8269295e2aec593812506ea18f491246d38b022bf2366c589154104965918025169103ce183944081770ac405d86cd056248aa05dc0bb0fba4cf4361863b21a2009441a81a9033e012c07982b116d103ce15886c30c764724097817f024a176a05dc63b0d861f7415891470d4e079c8dd8227091206a40cf80bb017a03cc36940bb8fba079c8dd819f03521b0c31d86a7228e0ac436987dd0912089c31d87d5017603ca369d22b0d9b2dec34b45c3938226ec6988c23104e170a1a9c35321b109963ab87b284af012c12b8265044e0054352c0e30d091a8617e89a28d3b18c464682b70d11188e4b1862280e31bac54c80710ad71a7421987fb15662dec57186eb153234441b089c915ba01dc3508ad71736271c441919d1376308c568914506fe1e8c219869d01022b3c4e48add0ff62acc367800700ee1a8456b8b9b1376308c5bd8ae30d4a1e2481286eb15321d043538489112e089c0af91b91bce442456883cd138223fc8c489e710e615ac46246a58b66355a350c69d086602041588ace8d3b001c34e8ad508662dec27f880b1f4e492c2b28ab28d3b1bac75146998dc21d4a01cc8090f8e233c462891b11f227041c98597102a097c01c468f9a1649d2339c417082a00543b287170d1e2f6c28986730df51a3e38b87c90df219ce1cf881e8ccb47e4834835e8c5711c4422461b9a1e1d7c6208bf70a2e11c22f5c21d07f60cfa07ac9b5110626a45d283fd01ea10c22f3c0731f062caa2f1c785124e06262178189086d0cce40591611bd621543ac83328483090490145e18aca10ca2e6c20f22cd1696295833b002903a6074824117f1168e8a58ea68acf083c75c456596f603542b28007101613fc8da90a51f4e419c00c882c8acb0f345bd80d5080e1ffc00384d3267a529c6cd8fd114ca4e3c5548bfb279113f61ff8e02887717e47a78738880f2dec040880b080e193c27f87c2880f02045808b7b01aa3ebc4dd8c23160636c457e80070da62c1c69a8afa872b0b546be423ba0fe350a0f0c0a5068104d60e1810d02690206405855b08762dec8e980d5000e07846cd86d3236a4294148840700e636c41198083047602044e789cd1a6209a455c8a9719ee2aca11dc63b000e1d046159147072a08ec49e4407901610ec5bd80070ab60a448da80d5214a474c69c8407153e2a641ff8fe8880f035c86f8c6883c310ec0038c931016156c21d8b7b052213f404180d5000e101c7558abf158a2ae43668703295e1fe488b910d13820d843a08c2b0be634c432180730d52078410b90c11565101e14884fd0106001c85285650ab609a44e6892308762dec06a880b23a618542b39067154a272c38183f9092a2a6420391f718be058c8f3456788762deca5280d48acb10ec5bd80d50596529455544fd9016156c21d8b7b09fe0a4411991d301aa001c5138095138226ec47f8c230aca429427e80728acb289c21d8b7b10163aac55f89cb0e0628d227ec43b16f6202c1e684fd105a2a7c4e5907115a113f6405855b08762dec8e980d50be6160c27e8cb920ce26dc54c44ff800e324a279c4f309fe35e229ac1b10261140e00387f88a03029c0b2814689fb1e246a880f689f7052445e87a28887014459a443b800e4294616443381e2001c3728fca868f054c1d840f181e2001c852945e863f001c3a08c050f110b662fc82b90f4507866d889b703c1088e11181be81e303c400382d919262cea16cc6eb26ed098e4b3873927ed088e34f88cc81e3098c58e82230dd62abc0788b670ff6272c5648ae117ae373c69889cf1a863cfa141c52700b6252a111c0f1050601cc1118b4716a218c45b38007236a013c5708bd705ca2f3c58e42838b66098e37593788447529c00390a515c22c7455780ff01e22d9c9bc945f187216cc5648f431fcd075626586fa826733b44838cfc81e31bac07841138826381a078cb1d16f6044a06dc5a5166d02260ba8ff68007036c0018e3d0db601cc4008e1101120b6431e8da71eee088c67489c111fe42f4a5380f08113036c70880031c7a1b6c0fa82d90c7a369c339400389fa0c7c06d807310021b7c70888510c62000c80e82230e061ad45cd83cd1382270c4dd934f114a34b44cb90f318ba307427b81f901122c442f387610f46223409990b5063e1a243484133900210ec42982eb1185022669685450bea23dc462868905d612e4348400389fa0c7c06d807310021b7c7088851000607d409980f1011207542f08773166d075687a8b1881130ee41df80890106104c6439031189904ce00181f5061a13f418f80db00e6200436f8e1110a2098c2f08b370e063d8c62e4003870613f418f80db00e6200436f8e1110a2177c09985e10a8a17d42f889fb166e0754078800307720efc19582fb0105000e35a87030c6220449a789c113861d8439c88a5118a265c46a8003128e43cc62e899b08be0a0c6d641d58d6a1c0c186863105f2))) (q (q (ReplayFast.packedGroup 6 0x34b457480a5157638544108b230b4a2b4c8eb82f906ea2c9435b908718ce085c1b884f906ae2a843ec879e8b4b01cc59580a515764b249738d74814f01cc595861f0e82177c0538ad31b2e0dac41489cf18ca1e943598b27102a2cb4607879b16461d5c2d248158d66177c3a08073165620a44ea8883139e319447f8815164a1d5c6ba8073165619ec1b5864f0c761f8c55d820b05f63a6a3f1c3cd1c060b9495f47a580e64b2459540a780e62cac41087410bbe0c043f1915907d2208c63389cf18ca029c3ed88350f021e9241ac22d0fc2433485540a7902a2c943f080a6902b0fa40398b2b170a1adc59487f785ae2c8a3f1c61f008a2c9a3edd16d27511e7e3f093330f491e6e0398b2b0fd21acc2d18d748f1f0b3476847718c121dc459347858a9224ba3b9d3e9232d1d561668753835a146c00a466d85ca102a332c5372415078e13a826f03c6005425e914d195119060398b2b07d21e0c5c2864104562c92320c07316562ca45c287e9164a35d43ee91468bd332cc59345a58d6e2c9227dc70d071d0fa61f485430bce2bf427cc07316560dac1b88ad315420be490644d58c621d344ca43e987d22aea214c6e30b490fa6039836f1655090636e82110482320479542d780e62cac58785810b120b5c57e8aa10e56068216bc07316562c3c2c08031054f459c57e41f78c1200c20f5c101097103ee0398b2b06d627dc35d870303d6017c07d8b8117d2265c437821b05de26ac4d491931802363c61d8ba503ee0cfc1fe89271fb60f44214838f09aa1e620f5c07316561aec4d889c3295e2ba4392854281f701cc59586bb0e064b244d58c6b00be30044d8899710de13d415489a9174a30ec1b58335054e0b5c3cc82d51fb63dfc2a18429157607f40f5834111a22a8407d873885af01cc59586bb0e064b244d58c6b00be30048c98c3b13ee13547ed8a951efe0f444b241cf87fa1e8a02fc07316561aec96489ab18761c0c1f487bb0c821e0c0398b2b0d761c0c8bc8ae9164a4b244d8899700be1e4c0e782a705a641ac4d48ba5135631ac1b5880b0cbe0fa46f591610ed217a20e7c07316564b244d48ba5135631ac1b5880b0c6a425c17782d70cbe3e941f881f9165e2aec59382fb0c861da427d920480bf2c940398b2b0d764b244d58c6b22f22ba4381805f0e922c9c59786430fba13e40e786350cbe07e455d879f05f6268a27cc07316561aec96489b1132e1c0c02f84f90f320b548bc8749165e2c9c03d8741164a26a45d289ab187631ac574836b10161e0c15383e90f76197c2f486419efe2aea2f4c7dd0c860c3417d81fd11a22364110833f07e2212427dcc9f201209d421fc60910cd0fa60398b2b06d6358a153c07316560dac3df8d6280bf01cc59586bb259226ac61d870300be0a9a1c8cfed0ec10b5e84b82ef067d0a9e35d92c913522e944d88997135631ac1b587031ac61efc7dc87551306263c1fe88e322b60cfa0f5c07316561aec569917915d20bec336920d15f906161c086dd07d1058e36e8f92829318bc3188b230dba316a07ad3d5031e1a3434581d10972214c7f18fe0819b02241d740a78a3608b43b6910106bd02961c58163135609a459680a50fea0fcc5978ad30a8625bc59340a580e62cac0b189ab18da33ac0fa8269165a0dbc17383bb063a26d444189a9174a245c63580f507164004218842f03d60b4c3dd8245014a2c8c36e8ea6814b06c40b483bb05ce01cc59589f703f21aec0528ebf072206140538149117e230445d87fd0bda263422f865c814b01cc59586bb01960dbc4fb88ed11d2239421f898d0cba117c3fe80a5019a33f455087db15a507ae1dd807316560dbc0b189b5110610c417389ab18da0c740b4900119d6245c1c98f8f2559058e07a807316560dbc5c0918b16462c94099c2b10f3d03d60398b2b01ea2cbc1c581eb0fea04cc5e683bb06de37a462f82a702c610c2153c3bb05ce249449188ff122e0c741c992ad05660644053816509f5058e0398b2b01ea2cbc1c587f503d604cc62f8de9179a0eec1b780650ea6058c491842f134e0ab446388ef13b60b5c2c48055037d058e1dd82e718da245c18e8393255a048c159816282670eec173836f139e27344ea88ff122e220c18e8393255a10c4800842f02d20a9c0c280a718c503d6594838b00e62cac1b781330ea62c843048b0f01ea1fa435982dd0bd104ce594813303621d4c5908855186104ce1dd838b00e62cac1b787730fd21acc0998665165a09a4491843705a217a4587413380e62cac1b787730fd21acc1c5830d15a633b46398133124a248c06580f911fe34c41348ceb186e2cb40fa8217109a343c59286b716461c9c33c91530f3611ac3e787d10c82205c16e8f7b01911dce1c589ab136a09a44418b2d19da199456945e980e62cac2c28b210b122154550853717be1edc3b38609224a00522a1c07300622caa067c009019e07fc29186bb131a1e4207acae9135609a459689b5110626a45d28c6d077601cc595836f05ce1e0c3c285df0f1e1994687877315a62c9459083f301ea17ac2f490010a8610ba3e0c8ef05ad1e3e0398b2b06de2ba417383bb135631b418e89b5110626a46118917165e07ac3fa85fd085e10c4956816910f6029c761477395d226ac134877316591e1657489ab04d22cb44d48c230ea637a45908b2f0ee7) (ReplayFast.packedGroup 6 0x3fc41ed857b07e203c42d085a50016035440280030332170c6748ed48b4b0c240af91b501c6032430181a90a8634222d0c5a101e10f6e2bd800b010e03c4400800707e246d42d287cf02be19ac86b83b907b6467c3a085d1082e035441289cd18761a546d580f08b4b001c17d8a4d236a35cc83b8c91019206a42d285d10bce0e7c4f045e7a1e21bec277903a8ba3375c7e045a58dea43c4270903a8af701fc01283f1236a10947e0857a8b43159427f8eaa8af7009406a85bd01e21ffc2d9918f281234a41dc88131376308c00188268acf01a40ba85a08a8706041f745179a4e06ac8e6451583d202246d040f38c9603ca1bcc379210a49da26cc2e7028623147e14423836e100c2184029805200ac19143e981062bd21f0c0d516c90d5681786fd0df2387c28a918486930dbc7da434387960c72199c71522610a9e32590a283c312e41758784830f136438940a981520782020c2f9110e061c62c400998be0bb4020800910d90a0617d87df06ee104c0c38c871fee0d620f3c0ed253d06e6323897e82d33b6440c8149992e09bc68e41339086138444d41258eb2213438b8d010ce6210c8db83e10f9203ee2708dfa814b0bac3fe407982d20c72039c7ab068501862e881b880bf05d400e400b8016150a02dc26f1a3500f61068d1a8017179c00540118fbe3884422400b95fa01cc595803d164a002c569836b00b62ca42e38b2d066600445978d970c2626ac4d48c651876308c8df8ccf15762c9c3a085c522ce204c625871b07722ba417d826f0b4e387c37d86490845004600885c7165a0ccc0398537165621548b3862d00be1d9c3b28759002a067c0e1881715423edc03c8b230d6e352a02fc01110aa18b40d88333108e0fc40cf8c791e060efc1e68ae915760bec07693811a261ed202dc07316562b4c1b58b8513522e9402d8b2f00c22c3c02f8ae9014a33dc55d81171541017e3a08b27002203ec7dd805f165903ee2e39167165a403407d8b22818321243e686d904de459a030c14900e62cac35c836b170a26c443789a9174a26ac4fb860d0d1a2c3c2418061017e24bc172813280c3171c596842100bf03ec0b18b2280b701cc5958ad306d62e144d48ba50d72365c3a18c2700c21eec3df860d068215ec587400b807a2bf4005805b164e2c945948b2322ce3cfc0398b2b0d7200441f4893b165e1f7c0928ae906024734209826f0e821dbc0538e05242d016e57e805b054e1c84593405ba2ce003636e856680172bf40058b230daa11dc2f4400b95fa171c596833307d201cc595803d164a1adc61f807315fa171c5968333165600f459286b70c620fa43f489ab18d60cd44fb83b9077e0f441e783cd1576352c386832f00b624dc02f866108ca002c006889f0181017e0fa8d84807b00f402f90bf164d017e01e8afd056201cc5958b291aea017c2e3807316562ca41588b23165a45641f48d6280bf0044597805f165a04945748e3b2399017e3f0884f18fa18aa01ec6d115fa017c57e85370b8e2cb401e8b2f10aa1d7c3d7916705361eda02fcb2905622c8c569867b00be3cfa01ecad31b2e00f2099cabb022e1b3201ec03d00e62cac58785890ae62a8408b8abb172e46fa01ec2b1164603ec594833300e6202c595836b161e32e414089cd18761624550811715760b945be86591b4500460398b2b0bbe00f4587801103ce2cbc8b683550a6e169459286c9026616042c48afd1542045c6e9804b1576145c88284ad079a455c29c8ba91b2e348c1a4921e826701cc0998b2a8b4b00441aa81e7165e177c2d286408c270fa40398b2b0c261fa2320c3e9101601cc5958d970502184e35b87f68b4b169455d801100e62cac58783750fae1b322d2c01106aa0ccc1f4807316562c3c1e6858115fa16945918163164d169635b8c3e89f31c443a8435580e62cac1aa8b0e83cf004442a847f0c11004659381e7165e0044304861f21c9107613a863d193d00465948ad3083a2cb407d8b2303ce2cbc30480110c8244cc574803d0f62187c8b38843201a2c9a20ecb0f00e62cac2c085c715f90d5679f86d284631f2c3e7815f044e40120f3c1e704622cb216bc643202e346a118c07316562c3c2c081c915f9079e0398b2b16522c3c1f481e70b021fa45c28afd1aea0ac459241e78ffe01cc5958b29161e00f400885df1352308c6f4882710462ba45938d970e860c047038b250fc2190c3ea815f0da5029e1809185011302241db403d835a08c40478613007a2ca41188011107a20dc20c841515a62ba405382d71645029e0398b2b03ce029c5928b2d0d72049216bc07316562ba40528abb06d62c3c07d8b81165a26a45d28cf71542514c20e8b26807b08c401e883708fd00f6118808f00790a060398b2b22b22f62118c1ad07e200443048a7519fe109428b823116520b5c5918281165e177c39289a91846209c80f9160850301cc59586b717ee2c92118c073165600442ef878307d20a046ba86b904622c92140c78300e62cac59787e91352308c1aa8b27164a08b44fe40118a361e3c0088771165d029e14083df15760294574401180e62cac30f87410bbe029c5748d810fea273c4ea8c651106004459683e90fd20efc88b842f0e020b443c686c7165100460538ae9014a2aec410861f09f2004497387da89f31d040398b2b0bbe029c6c089cf18ca)) (q (ReplayFast.packedGroup 6 0x8e46ab89cd187608cc07b80f0847316cc0cc409184661b3c0cc8043000e08e4012854f00fe0244431834b0c764064827888b061108e61cb8239298646d40388397046603c4021809d001628f46ce82cb042e270465b80030d9e001c17282ff0a8a231431786ad08fa0a342be42ff80862c5a165c043236a01c4078800b147a36744e08495298634c484d828d851a4d04588428d947a3a0454f811d1df908e61588198846706641cb85c719a606968da884b01aa010c05787890ac602746ab89cf1a6243742c64199831a02dc04080f1109610cc826418d816e020407891b500e2035402180870466002c29f838b0fca06342f280ad1585063605b80810866010c59a40b7960a010e02180b7031a10cc0408b7b01aa46d4038800705224cf450f8afa831b02dc219808122822dec0218007031a1f0c203885d18262ada0c6d1b500e202dc5bd80d50866020402183ff04661c7c00386430d9e1fec55b8e03042e225c3a08f4d104a2c1c4e68c3b012905e638084af1e6505a6321827520161ea43be41678f3a1e8a056c80505ca0d8c65c8d3f1d9234dc4e789cd0672077447f892d0b36165c056818d088a1ff445f85010686051a05bc04302f101ae0808872808701ac021815f0a9e127c4a1404380861d0403580071ae6059c05b83091fe246e40a780b902b2054c32186f11bae0ebc0b485c722ce29542d041698772035470881690b9e092c0784169a36e176205bc16700d6001c52683ad1e42059c0038a4d075a192405b86fd097e12bc1c2813902d2002c02187410bb2179c06a8e11100a1674813882282d3059c0038a4d075a192405b86fd08960bec2b480cb034a424205bc167000e29341d680430e8201ac8da87011e4213bc5d080f1016e2dec2d980d51aa60c9c85940b781e2000c2ec8d53016d059e021806b02ce1ba402e83b282cf001c035804302aa29340b481670ad211b408a806e82cf001c035804302aa0e140058169149a0bec171864908721d048da8071019642440d281d501e2000c0cc880105fe09bc379806f099e11b43608bc708fa059c3ac87690596437c55f8ac10d6a32920b3c47d0e820354038854501e220043f28239139e27346a9824b196e2314496828d24f615f42cd8635067204040b38a2e85ff19245ff83b28333001c52682fb157201ac0ea80f1236a01c40cc800a83ab3b6440d8d8d1a3906960038a4d05f6010c3a091b500e22dec2e384e501aa286400585c716f6458406a85f31886001c2e38b7b05f646d403881d506c606920eacb7b000e171c21982fb236a01c483a81a5872e13fc99e8eaa82d3001c035804302aa11a45144155861235048dc41158fa20c242258d68808704540aa83090fa201ac703826f02be010c37b8b89097e362a021c11502aa0e8c035816902aa0c240d28449022a1f440358e0705fe09bc0af91670085069608a86ed02aa0c242348610808728b4277804282ab01ac0aa83b11c0e057c08a826f030201bc2758569022a001c0358e0704de34740aa815f149a32446a24155822a001c0358e0702be2934137814f01722574037411580d6381c003811502aa1f449b7830882ab29340ac83b6822b0454065800b00d646d40388f21034a01bc0ea82a117420ebc07885d90fa20bec5bd86ff01aa06640aa85a483ab381c64b86f9207646dc3e886490172351208ac115034b13bc27086fa822b01ac790806b1c0e057c003806f022a46e48b585a713f215a208ac06b00de29543e886430c7a36e42ec8b7b0b4101ae8da8007022a0ea41d581a5149a01ac0ac814f0ba20f6c2f38ba10b9e1fc40ea43db822a0eac0358007075229348da81a50ba2053c0ac83db0fe22dec2ec84bd09de1bea1edd1b5022a0eac00383a9149a01ac0af81590172053c0d285d107b603c45b78643194e0e8403890eb01aa335c37d870109de01bc14f83310b423aac73985a887b736f437d8cd70fe2144c5f5406b822a0eac0038d730a9e0ea4526864b236201ac8cb81a5236a17447fc84e90fe232bc2f38602822b001c2bd83db022a35cc325827721ae170c8ef903f054e499c87084df09ba49cc30c80af0efe001c11386cf0ff2346407945c3822a435c5e18701077209dc325802107b615ec1f8849b0b8617a4939876f09d232bc301cda71d1d17a60788003243e03522e1c11521ae2f0c1ed849b0af609dc3258021236a2dec3f88ff90ba219a499982b11d1d127e13b805d0d2904560038115149a0e9c171864907b615ec00583f1236a01c42e180af0b8e3b642f38e1101aa1fc44028827139a24b440c92670df21bf43bf84af08a2165c2a282c916220d8c24f821717e5170e0038115149a0e9c32483f1236a03c42e186ff0dfa1d042e88701082e42cc06a45c381e204540af83db0af60fc48da80710896131487580d50ad2032c2d2c4af001620040cc8ab9059217cc4ab8d428333200486f411582be0f6c2bd83f1236a001c1848ff12372190c0cc86f5076a170c2d28619082e132c2898caf0229170e40d8ed88333001c0af91b90c863fc418483db0af60fc48da85c3082e179c36f8851022b002c078880116f618bc03881150196038c86f8ed50331045600580f110022dec317815f00e2032407c901d022a478422e8d3b15823e2c55f45e790963b622e1c5a5283e34722d2d1b5000e057c8dc86430c5e) (ReplayFast.packedGroup 6 0x197422e8c208123000c0128c75010e05640418b6302ae1d746868741168e19242d581510f761dac28c8b5110fa268422e84eb00de35a414d829f0e0219744b98be9180e26c434690f90fd1021e00185ab004a31d40ab815116ce1eec5b1830704ee192c6a482850eba1c04277805d0c2e2d7c03793f3168e343414f939717da085c54890630a1e2d4443e8c8b12fa31ac32e845d0945020e0ab81510aaa13243248c1b2176359c037846f0029020600192d680e33c54557406380961b8c1bd80250a6e182409a862d095a05ec27584290bb501460018b56808708b43f083050c763bd2003c2ed088e33f2001c6eb00a2021c0218083236a1f9400183e101260eec03883f3000e2a7c6f1892304d206640784051a36a01c404983630086020c0318d3101320a4404087e500060f84012901d00160fcc88480d5000e373c2a28341020201443758aa70dca42640788e971812063c4624051872e1f9400183e100a20272031c043010646d404087e500060f84012800b00e2024c1dd8925138233b48d080f11096018c02887752551018e3f2800307c2010c043809301060eec012800b01320a448da8081203a27048d080f11096001c4b1857509421d0403883f3124a3b8c031854506c610bc16980d512324ab40a28e91221202440578aa513be251431886b5125e25f401140af8fca000c1f080430126020c1dd8025001627048d08e5701e1018e72b8a9e800746d403880930086020c1f98099010e020406a8003124a273c772924118fe0e5c54f40038102018c00180f11042158c708406380c646d4038809306c60a4402191091a62020c72a80f9077623fc18e80cb010203546f2885713aa0e1c441853519d9018e0498063236a01c41b1804301060eec47f83f31a620a44884831d015200a40438081015e32f44e689d511060b84095922b0ab6243c2a386331c6d04ae8da807101260d8c0218083010e0eec65e89d5110633b40d888ff1a620a448848e5501f20c7406583870261018e0318081000e2c4c19490a51549018e8da80710086020c0958de500c6273a095c8210102000c708856301e1018e8da807101260d8c1488043221234c47d2821711fe063404183bb07e6020406a8de510ae2754095888300c506368da8071010e024c1b1804301060eec1f982912212020406a82a3197a273c4e689d51a6e23fc1348883042e03c421782d102560014915412b8db6010c041838704aa07d419240d58086020c3f28809100e0352049c291010e001c8528ed4812300948da80810126024206ac00b004a0f82057c80707f2397204cc0af01e23fcc06a869902560a4404380810086020c0018ed50132384a095c0810881030e1349250816f0094005409d9d02021e043809c813309a44e64087813202bc07880811622010c041837d0706021c117409d81321b842814099a36a02740408b11013204640218083084e391c69889cf016e03544039240816f026408c804301022c447238909013a030c05b80f08187010c041800704d2318455e40b78086020c012800b1012020404c807106d20bb42138b331622212c0488247166218c47ec409d8102110c0408b11013204640218083000e035404e80f1000637a44e789cd1a6209a47238379157902760408b1101aa010c04188070132046404e9309139e34c44e58e46813b02bc0408b1101aa010c04183f90d9e026408c80070c8626dc15e835d1c8e030c69889cf1a862f346f4800b0e820c7c2ef86a90912089c99281af02f6073204cc081000e429455140939096091a040c4330102024c04c8ab70ff610cc040880b16f6001c27f924b0f85026621980810126178404c839715390266219804301062dec06a8fef124624241df83f906da10c404c89cb0ad502661b68e550236189a049c0071926010c5bd80070132027404994a7267a01c46f68495016d024e04c809d00862dec04991b51a220e5c0388ded06c202de219804326b2202c5bd80d501062ae454f8a191fde374408d8952813b10cc4058b7b000e1fec925882c8133001c6308b7b01aa10cc021809d012646d4688839700e237b48848361013102765bd80d50866010c00394a7267a01c46f69109092a02662d9800b1a86273c4e68d311fde2f9c54b40938866202c5bd85651d55024602180071096188a043c0991579013e0f2869a8087013c05b808716f6010c3334087831a013e02780af01e2021c00180430256193c51e91b500e23fcc88e80d4810f13fc027c12b0c9e0244003808716f610cc2e38565009d021e0218b170256193c02180930466002c0488977236a02740388007010e03c463085451b3a17bc4e04087800e42940438007034a2f22119c12b0c9e010c938870114e2001c3f28b17051a0f840ccc84b179104ae3f2819907c200945bd8239059608cc36d84b708ee04ac24e8a2c8597010c4258733168108e63f2819907c22dec05b8e27010244a4078419980862c5c3f2838b236a01c411c80f10ac6002c21988211c221514056808703310a3604380431586158c0058545236a01c44108e1107161f940564239a36a01c41ff8043013a08e44e68c3b052233a40cc4239812246d4021809d27924e345a084d3000508ce0218b408333010c56140f785ca243a048c7fb0d9e001c3f98199056246d40488b7b01aa010c4e48789013a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec2898cd681231be40f186f680ef000c00d800b100203545a3808300422d8c50982bb22c21efc3de87bb239a2b8406087c90fa2192432188491082028c5a883f1082a105c35b801509e20dac03b92c9043608744d589b1135226d44378ba511060d0406f814f07420eac05c86fb095e12f40378b1d04fa22645f38091020607ac4538aaf0f464a7c3ce83cb1591037e001801b001620048b082bb239a2b8406087c910920fc45b1836b0f7e03545a3864316a21adc96489a9174a0d0407c86490fa21f3c01080c901be2c7451880e30e61037e001801b0016200406087c916c619243e7802101c23244557858f20590306001801b001620045b180310006006c005880122c2037c15d8b6301824a0a048c003001620045b186b7142645843df833f068208740818101004616147b4885513ba1d14528809081bf000c04186f900360aec01086f703c609d4005880122c2473457080d5168e2d8c1f88417074e005426284bd06d61dcc06f87cb0fba2c745a886b701e224444da92c881e31efc1a08be701f204ac55740df8006006c04186f705761be413a9161082e005425e84c50ee6002c40091cd15c22d8c1b5851109e20e9c1f8802103c612bc06a8b4714261efc3de87bb10822c7407889ab13522e9419f834117ce085c07c8103155e27d406f8b51019217ac44c821b03d6057c4538461205903c6001800b10022d8c8b08b8113ba215492340d58036458415d80d5010618f437c80210dee078c07884df0382006c041863d0dee03c426f82bb08961dcc5d4850922c203548e686f90042078c0b4816718a105a6001801b0042020c31e86f70576002c40080f108960c240b48b6281e3000c00d80830c7a1bdc15d86f904ea45840788417002a12f426287730a120e9c005880101aa473401081e316c619dc0b38169994e057c941416780060aec1d383f1001620045b18ae106d645843df87cb0fba20c45a8920b13ba2e144d48ba504220d0451880f90257037c06440f18006006c005880116c6458415d80d5239a2b84041863d0df2008437b81e310921f3433b8671076207d435983b91422084456440d58006006c005880116c60aec8b080830c7a1be4049c27503ed020e00d91610016200404189bd0e2a0aec04987dd0d6605a405d80ae8127006c005880122c20aec0418715137a1f7404980d50d8605a206ac003001620045b18ae122c21f7405783f100ee085c8a340938602104c20e80ae8107000c00d82bb22c2020c04991cd010e187c433409381aa006c00588010e02020c57080930576458405787c90f9a327c13789a481ab006c00588010e02020c57080930576458490888431092187c35140af8006210c21f8848813b000c804843f2409024e001801b001620045b18d0d13ba2d1c01082bb22c21efc3dd83f1082a105c00a84f106d64b245db8077136226a40e88997174a3ee41a08b1d02060e44048c0030f7e2d8c1b592c913522e941a080f90f762edc4da88831ffe26c44cb8fb9135631ac32e807714262f9c44c8103155e10e4230845f0e722c2c44788d101c644f408583cb2359021e3ef8d6c8107000c00d800b10022d8c15d916101061f7c5fe80308107000c00d800b10022d8c15d916101060e6492340838036002c4008b47010e006c15d916107e2020a043c0030036002c4008b6316a21adc5708dbd02c21c0450982bb22c21efc3dd836b259201dc4d589a9136a087410d8c6b174a220c32f865d06823ffc0438415082e00542788b1d020604040b3408780360aec8b080838106000c033408390aa1de4546407f8006393203bc7bf06d62e9a010c0030036002c4008b63057645843df82770c96044c6a482a71c0e2b8427183f106d601dc86b83b9125640ec5648021168e3a3c0dc8b510d6e4b2450889a903ea2e9466080f28043006c01082bb04ee192c7fc8d4922c2002c40082a70a2201fa03bc01b057601dc703407f937a1f749004077803605dc8d8406780162004726401b8006009400d80830ffe47c200dc02518ea01dc04387ff07c2019c61784c9003501de001802518ea0c2403b83b504de4eca03bc003004a31d404987ff01aa009463a809101261ffc1f083b9159602746a482a7015e131c30b807700fe2d240fa8a17142102766ea802501261ffc5658c75012203c41f083b906121efc2a1805d04f202741378f871692032c37d83f1142e032426387e901f248744d48015174a1234a23807681e3009404987ff07c24d1c001802501261ffc63a80d587b247ca057cd491b26131c9e1407f804a31d46c980f300fe2a42049c00316c64a0c2d992468123009463a83090122131c37786f30dce0edc933801500ff01fc049409d804a0f8413c8acb1692285c47540938006009496b87ff024102460128c75012216c46ea8277050a017486b40918006009463a830901221d042ef92e50eaa0ec41dc803120ad02461378f87076a0b3415086fd0f9e1d4c2d84087804a31d42648c2f010e006e00d9408810f000c5b192e5231e4a1200dc51b0c9209bc6b482a107663eac166801a8107009463a81510b56021c0ac8649010602446fd92aa8123000c0128c75010e05640418b470c9216ac0ab8b630eba3434048801b0eda0b346b38b510e0213bc39f809300ba4fcc9fa80998fd20c049e740938f7626ac4d88c6b10de) (q (ReplayFast.packedGroup 6 0x6c58e836b1ccd022e00191af03da2b7a043c75900422154303948710821f242d3901f0a62459c3498086811326ac33d82e5042a072c49740878eb2009407d85da809f013c42a87590e2a1992027c003137e000c0278b6880ef000c012800b16361514024801b0b2d01760018025001620241c5875900421f7c58d804916d215140278b4500ba2efc424884116c611c41df91a10a5e27044dd89290b2e12bc28e848b169e18c446282e703262b1a02ec0210045013e38a81a080470dec371804b1075008642a853a801b003420983010fbe0094010808b00460d7c13982c3046a0ebc1db80c702ea0572011c021004a023c20980a7058e4734351861f0116023c2098301004a021c8c182c7014d008618080250826008402787df004607c43ea84130fbe42841bd80250ab201448018728809f39ac02e80cc8043003420983010fbe00941af822d044a39ac010877b018e159c0ae40218602104c00687df06b20dd41af8225009e08f41218a8d004247e40d380890c1d013e4508db712f100863ef8a8d0602104c1ac837b06be08b41b0800d004a002c8e68021147a36744e08c6500a21fa41a68a3880432d1c03b8b50801b008418084130fbe0d7c0068da11eda0b0c6db804f06b2090c1bd867908ee019a044c50d0f65003618084130fbe00841af800d03d20b0c1d28e6a801b0c0420987df076e05d4006802106b20dd424d400d8602104c1db81750fbe00841ac837506f60fbc006806780061a5a010c413060200940108089075d008600187df06020094209802100ba0b1c1618067076242e48e68267239e0dec6a28a5d189e1a5a033c021004a0c04209805d0fbe4a8202fc63f089a19da02ece6b04f601a47fb402188260c04012802304e20082011d21d004500860018301004a104c28a90b90fbe0174546802106ee017c105851680bf0c0401284130a2a42e401083770221008613580250826017c086802080bf09ac1808025082614543ef85430ba501761808413004a145485c805d239a2ef400189bf16d204a415884530f42219a02ec301004a104c28a90b90fbe06ac00a9107022204a405786d51c15008e1d7805f076d00862a181ef003a321a00dc01b0842009491b401b8036002c400806722c2008415d8dd7082e01740118b4708d6006c005880122c200843b482bb1bae105c02e8023168e26f433b801b0016200415d802122c2375c20b805d00462d1c10780030036002c400809280cf000c00d800b10020aec8b080211bae105c03383091f0e024e5b1928300e3459c018406780360aec005880122c200843b48dd7082e01740118b47137a054c13b869480bb1f243e7864b0c92054c0aa40238036458401082bb1bae105c01186e900ce01741d7406780060084373870100ce006c005880122c21da45a88b630eb2277435c82bb0f76026436089ab08ba424a011c0030036002c400916100421da45a88b630eb2277435c82bb1bae105c0c1874114261efc3de87bb0046250c04180710fa60bec18080991592130c57089ab136226d490b860d10de086c10e80930de60ecc09c81a30296066c58e81eb01be39bc05a8b0b0196042c8f640938006006c00588010576008c03891610042375c20b89430106019c5b186c108d24a0a038c01b057645840108dd7082e250c041806700e1020e184834680e30ebc13786f30125008e06a80230036458401082bb1bae4874379826f00e240ec2a1407180e2019c0414023800602e4060801b22c200843ac8769001620045a88b6313ba1ae46eb81830e82284c15d87bb163a2e0490b860d135626c410e8483132e21bc0118739019e2b2481d84cf0b0a0342067c00311a202e400d916100421d644ee800b10022d8c5c089b1132e26ac63680c10ed22d443a09217043a0ee435c8dd70306284c15d87bf1a8e0d2447580f1019e1662068cc6b043a086c3df87bd0f76037c0f5848309021c4439c8937129623442938791050e2634341813f08ca034405a40f181963d5c55781c30215035605c80c10772006c8b080210016200415d876f0f7e1f4c17d83a301322b2437e89ab13622ea4636886f063a006c8b080210eb2277400588010ed22d446eb81830e82000c0658b630d72284c58e80df01a615a458540c18036002c40082bb15c20c0406040b980360aec005880101722b8418080d480cf000c327801b001620048b080210ed22d445b1875913ba1ae43a0847d172a21bc4d8809901aa000c00d800b10024584010876916a22d8c3ac89dd0d72193c3a0847d00cd0266001801b001620048b080210ed22d445b1875913ba1ae415d82fb013101c6001801b05760c24005880122c200845b18dd7243a09dc88f807081bf193401140c18036002c400916100421da45a882bb1bae105c57080770006006c8b0800b10022b840108b630182375a06ac0030036002c400916100422d8c15d8dd7082e0d8405c8ae10fbe0d64060c10d00e102e6001836b16c5024e00d916100420aec6eb84170762052c03780838006006c005880116c6119c22d8551250501de001874116c61f7c1ac835f06c250c2033d21517290086001801b22c20aec03b80830042192437c82750c12019a010c003004201dc00d800b10022d8c15d916106123fac0fb40218006006c005880116c60aec01080830122192403b91610126) (ReplayFast.packedGroup 6 0x2a17fc60500150b66300800a859b16e400542cb8b6e002a164c5b500150b1e2d9800a858b131c00542c38992002a15dc4c100150a966ea800a8547153c00542a19016006c5cd42919016006c6da428d9016006c409428b9016006c6b140599016006c674405380a60162000c00113110a1e1b3866c8503201416c427ba01e275a13cc8011e6509de402843a81fb17d407e427586de2e8a139c63d1d8109c624980c0804b0094140426b86a20d4a062c0e70189099e40285f884930ddc3eb4247805a25b2121c06d247101061bb804084831b24181423f8da2203211ec375244900ae015883884730c048c242358d86282a0adc6d102b508ce1ba8c80845f137c227421b8c86321205ac0b5007108561c08240838f071c0434061860e0182105d44b014507de22b80d483af0a2c0eb41f1a0ca0352017c021005d07be82080c083db18ec3f541eba3b201420f4cccb01d507969a383e083c746ac02841cd96e603020e0cb77017106f6435904282e7012c09a8172835b42ac0dc4173845a012c0b9403580961b4401a4173860a1b448e280351cc63942098c5b1001500d611683051dda0a5c01a8cda803f007c0018371152e2b0c0d6801b28b20d8401287df0016008430491cd16ee2b148fe935914c213c455a82c915720cd4025852d204627044dd88a5196e34b42c08ab702c62afc7c4870321e647ac462845d05c6129423e8c8d0d3a085c2fa8c0d06b5007e0018371152e0d8400f804b037a04d48e38a60803f2b0c1b88a9700060d8401287df1bae106c08681c31c3a0d6418080e7003e05cc09841bd8dc61b7475540638dc60cec42a806283731b2c11687e1228e32243e890fe835b2b241b780cc83571ae434641a7900e209a001c003098501260018048812f000c04b41a5800614a20d1c003133d068600185048337000c78b419980060e22017c003005d0636001905682f7000c105417980064d5a0bbc003294105a600193fc82cf000ca10416180064e7a0aac0032755054e0019232829f000c94d414b80064b0a09fc003256104ce00192f08257000c8654129800626e2092c003137d04460018ce281f7000c42f40f180062ce2075c003141d037e001886481ab000c56f40d180062d72067c00310c103360018b628193000c43340c780062c6a060c003161102e60018ac6814f000c55640a380062d3a043c0031689013e0018b6c8073000c5b44023940e0ae439c4021800600845b48003004226fc00180b9004a002c02780210146008c053801b0eb21e0c01c8b3916c62d1458d93ab158e18c42a288131382271c462888305ce021c1f4837b0dc6012c41d91cc8173008405ac003032626fa053c00300622d3a043c0032756204c4e088ff158e2d3c3188a0f15be130c1728d47118a07e40fd80a7111a06ec479402380461d642a986430fba009484e89750d9237d45d4914f094e08fc075405d80062d8c57a80771ea2312a011c021004a1c6c011805d0fba026c3d387a91e9a3a945ce405d800600844df8003004a002c027802101461c04011808700620172043c0310006006c5b18b45169e2c6c29486310a8a440a02ec05d15e9020e3298f6e804700e4001871b009e2d1405a80230c5e18c45a78003004a002c3ac80a300362d8c0108049010e1f7404182fb13462da205ac003004a35aa053c00315be152c2a6853f0f8a283c9d58ac7098642f448781f903f606f444688f2804700843ac80a7239a000c01189be8107000c0418b68814f000c0518b630e02008400d910305c61c6456f82e5158e40ec0018b1b1672161c556800303ce2da2051c7171a0221340518717024a1d64012818107ce0a64149868f22d6192466b919081471c5c42681250eb2483c40f8887026613848ae409b8fba3382041c15f0fba42743648df50b5a43ac8ca84891092054c0d58083061243a406440879a9205e41534039806200863ac80390042215423f90c68073215448f4021810e1d64010804f00722a341cc87c90b4e026c0518003162a2d3c2c091670925028e5a8801b1719026e00180250016021c3ac885500720e6458a8545151a1f242d390eb0a622d3c0278b3f00422b645a88a0300361c04387870d054e1be437b87b50f5e0e7c26284bd04a2092435980a300de40a49648161158226ac19782e5112224ba01cc8550042470401c8609002a067c6184039810e1d6442a80212382023c5778ad905da013c59f8b1516a2280c00d802500160a9401c85df0be217d442087a30f92499c380923d09ce05144394039810e1d6442a80212382023c56c8aef16a20efc012800b162a151417683f1013618bc01c409b858a009400580870eb22c542a28b510036499c0bc86fe811f0094321809b035a182454882c513ea1df42288ff8810f000c42a8021009e0094005867b010e43ac48f801b0a6e023c56f852916362bd45a285450c6224bc4848cf701262ab2047c759009e008442a808721d6247c29b808f0d661adc3d787b7168e2bb456b870105a20dac79d408f8eb2008442a808721d6247c29b8025011e2bdc56692c9135630ec690870101331b8c3d7408f8042215448f8099011e2b4204cc04f004221541f8808721d6247c012800b0a8a19ec04c82ed0a6e006c33d836b1cce2d1c318905101262aba04cc53700362b846c18c3f0116024e371897a811f))) (q (q (ReplayFast.packedGroup 6 0x2a41fa82b70e8e086409f84811d0e224a054c6310a8a24bc4be80a881ef20240a183f68153148c0548705131a0e3c39c89270906323a054c631119e23e4497899312fa3c9427a8799008e13442cb40a18076037c07381c90142000c1b680a7065200d2050c0df00c20724043803b0142242449180a90c5e014431a863301ee1da483640f787d2039c1dd802101a2042c33d80eb01aa33f461b83190202031a054c0df03920d4c2e381c901be018406880a900a208b407b414180a21da408ac64320d9042e1fa8ce68153171c0e480f10076037c073806107d20284491890907760b9c05b880901aa0fcc6f1842f05c20b4c028809b0ed2190c05488fb122a0e4c12f88190df102a633d82e7010e156c18e831b03f2035440480c70a8a3324054822111be22ba050c67b01be072403085c7014204ac02880f78fba1da43218b8713ea08c41cb40a18076037c07381c9010e01841f482e7077631b418d81f903f6245c05b88090b8e03c407580d507e604fc1c9825f0142034407b862f00a218cc7eb86570ed2224c37f8525095e136a07bc9170076037c07381c900c20fa41dd80b710120b9c06a83f3027e31b42e380f1010e03ac2ad892f028205141f983bb0a96165444980f70a4a3b8c4b88dee81431f744268c411a1e258c88c4061814201840af40e38c9a24342f540a181be339401d80e70b8e0724043839b024a086c051804f00a23b6440c881b1a3a173c030826f1eda028406a81d5121225f40718149075e1d0408a8d1f191d038e1f890eb082e1fb4830905d01f21924071810a83ab00ec0738ed9103634741378f6d01aa0b942e78ce5103202840518631177207d42e5804b060605240ea8dd7053e09442424303809643ac20b9061240e0e0c181421b81be072410d439b80060c04209839f00a1086e028821b23662f52181c2510955086e3ee87690c862ec20a6c3cb1319037e06f85c7105d037e06f803b0b8e156c18187cb0546057c77d8805006203ac05c808707d203c402880c71bd20fe41dd82e7029a273c4e68bcf014e23fc48b821b0c6218cc95680a3028a1b4411380f71e9a00d406a43038076072405c80df07d20eec1fc880705ce171c078808701d6156c02480c71bd239744e789cd11fe245c09f830300a22f3c10d81450c6218cc05180f701aa0d8e1828f4882230b0c1b140df8b8e20bc2e381c9010e00ec05c80c700920e6c76c830301be20142a283a1139a24b408880d506023b6468e881b0b3609bc09c83b4822318943178111202e34721d0c303100a209c1f8816106020e7e6dc8d1c8737072402843979dc224743ea435f86be055c3ae438d957217cc1c6439186e250e21c4c1f51b0d00d61bd8034870f3b3c5c081c6835f10440d743859012009a097c0f9038604ba1becf470ba9077e93681c70d763b3a01dc1df0075079e11f804e80770df401d81e68707115428883828143028487783838ede1bea1bec5c702490de632f865d03fa235c49a8f6b0b2e15342a5886a86d32934648833084d70be466d91c524921b44135436784b2094c371803681bb089428540a9815203720e7c3fb039d0d8e234856e84ab1b8c12a435f82a20d7c6fe800a86bf0b0c32486f686bb191c4d6435b82c60d1a162c88d1e721ff2102c205044e03ca034c2c500d20b6a190c74b06410d5e4b5829086a700840284103820604040d14351a2061514063434f8c621d0c729434d82b226ba0bfc17f1b990d2e384838e868f01448c083438dba0ac40258452813314dc04c433b87e23fa219cc6bf29ce3a22196d1e911450b6e16482cd00dd0a7e2558519208d0a3e14782db1c3d095e108833084531b1431d876304560b7435587b3092219c20ddc0b901aa000c83941b7837606dc50041b981720d840dc814e843724b448b8edd02824a52073c01f1c7206a4562801f01ce19141968abd0fba02e410d86b10d4e4c84900822d0d66182455f80031f7608a400d8d4b1591086e0738489003d039e0738256813b1f7410d809c81cf039c55f80b9003e056e158945c81cf039c1968abd01722ae42c08ab70516171c56440e7803e0d8400180e702b6336a114c32d157a007c56187031592023e3b487dd109e47bc0479008803f04a45618021158a0ce455f80b904522e044d5801f1f1202dc4b7833b156a44247ca829f016d0cee00f884f20a908a600f8ac30172000c4b78030803f02e45618021158a0ce47c48abf016e006c564870306860d84001803106761f7c008801f106e257c1148ab906ae2ad42a282e30b810d0e19c80b9157e2b0c0108ac505162b221a0c5cd22ce1cac1cd401180224394304433b8172000c419801e86732ae456180b902c6160455b432d8e5e02e214fc5451571095e56281a980422b0a059c53f1efa27c2021c6c905f21f841ad8357233209ac0d48f2f002a0cb420780b300861cb493e42398f26135c3cb404386ea42fc02180b322e201bc39e83e5059d080601f848b009614dc86782df04ae0a7c10087b301c61a1485541b5809612947aa85330a5a3e448db823880a70154029404d90020132000c2e9000103f60da80fc81230a9c0484329909a186a135c34f04d50c9e08b819280d301a485d401d8b2600720aec59302b905662c984ca80170564005431f8b76002a183c5bf001505460a8800a82af055c00543038b7a) (ReplayFast.packedGroup 6 0xffc04440ad815a09c2080c009000a1b2429b8067009600fc2568489091d037e9738008815b1fa42c088031695029680f800880f74af441289cf18ca1fa40e6858f274a309c553406b86de5172004c00900d6014400481c900d71b742d1405b800a2c12029c52d0955010621a908b086100260028009024100f61698fa30796047a004c1d50c2a001401e91690012030406383e90a7a01045e689cf00d60d8402d833501a22f344e88997139e34b445289cd010e03ac03a804f014618c464593d500a650044978e3705e60bd43f7886b11a2251c47081fd043e3004169936280eb190c3f086d1045a0c1477a405b86c2021c00281a50006022c462805b009618bc3188ba101461b4403d86f90dfa0fac254906100e901ee01b825b04ba0834752406b8012034401e83e900822f344ea888313a2265c0638005018214f404380eb22d2185403580a500f6042c12883b907761acc02782cf0171029619a80d1179a273c69689cd018e030429e808701d6086c02780a30c62322c9ea8231125d01ae1f48bcd13aa220c4e78d3107f203ac0d280d503162314663877703ba18c4319810110e6232418c82d3299605aca3940418012031c04380d1007a45a40ea87410e861d243a580a30c8601ac4e7804120da190c0a180b906c234c400280c10a7a0fa48b481a501aa022c02d88c500961b448b586350c6600dc081825b042e4482020c643018e0014060853d010e41b469881a501aa23146638635008101ae1f483f91a860b2a02dd453011501063198102801300f40ea8009000a4e1c8b4800500d6013c78d805b15ce2c541fc8bcd184e273c1b0836f06e20dac4528d2d15722a7c5688c8f1916012c020847d042e14cc391817708ba0fac1178735254a0d9c14280e080b745a400281e900b6273c4e888a51a5a31944cb8b810b020dbc572824f160609c40338ab703561a2c9ea804100a611f42b8856d0a660d3c0bb82f305ea11743f78fa10cc101ae0358b1915f62b9c35d8bcd139e31945c0858f25920d8454f817315a101ae035805b8b024f7a004c005270e002470c80050b023b1a004c741007a0754002864300b62c6457d80a51702309400440a586d602b2004cae707f21d048b48b81135626a45d280a50b1e0024056d06d15a1029683680a480b7001402d806b939e319405685890b024b2403540ad8b0207ba02dc00503aa3c7c2c080df064245a40028ae500b60dc41b5806b953a00d4567405b83d2190c3a08b81135626a41708ba505da15e467e806b125d00f60ea803d01d6034404380c700b6076c05c8329139e27344e889d5114a34c46968997110602b402780a30c62323c64593d5280211f410b88fd01aa06f405c8087000a0d841b680a7009606d47c8845d07d6198432e81f50e0203cc37e87c90c9203120dec0eb018e34b405193d5017234c4318940111fa03540688c8b042e323c23e88a51aee23fc00280c10c2a06f43df8e8d023e0b44033837b009606d41c48252837b03ac69680c7014618c4a00825127aa34c447e8c8b0a7a34ac0b382eb037902b601e80c703b602e400280c10a7a0e2c16585f300ce00d405680d4829f0db40a78035014d094620082d302d61e4c383811f8472047a0edc05b000a00f406080c70a7a021c06880eb0716075418682cb072e011440285f3139e27344e889d5114a34b449689971106094402780a319164f541a7805303b60b5c19b828285af322c06385f3100a14f41a781db0c624f54647830d01d6202c18182d70306160c053838305070a0c17b4383866a0e04025862920950c0e20082d3281605ac11c83d685af12e4141c0b10b3509461418044828741b40a7405b83aa00f43a080d10e860b5c051403d8606470c01e830300b609441c189ab1352308c2c08ab906de050c4f98825228a100c636894f0d760b2c29f905b0f461d841cd88732246034c32b8560873714fc4a78c6b125e02842308e2b0cc100f6181805b04a207541cb89cf18ca470c1ee82fb007a2e021cbc2cb100a0bec41283f11b72346a181c05b04a200145808afb06062adc1b78b811352308c194cd25059505365c089ab18da31ac39c8689212e05347e64303800a2bec0f7805b05f60f7416588050be6319c01ec361007a0caa02dc25103aa1d043a1805b0606470c1c189a91846050c19443838b0246a45c043298e864e243a587490e861d0432182cb0a7e099c03e88e10b022ae41b78b81135626a46958ba520da08848548ad0860700145808afb156e2c0c1b7864305962e0440285f31352308c65c82e1a0da2b3a02dc2510e860b840ea80451032016c321938885c30754022800516060a0e321881900b509460028f1a84630bcc17a81bc843700d403342198a7a231417280d5006a160c05341d580a207260029264808f251c023405b85f60f7402d835482930dac61b4143900a0b2a08fc2830f2d009e30a85ff004e276a023c98d0a4e011c3cc40df8bfa356c013cde9004d029606f836b0149037e5688acd0153201c6ad40a58b022b9c8158807081900eea1394cf1ef10016002803a80f30b9c1e0807881430ba4052406196a64e4408f403b81be07241a981c9010e028405186310076037c073806107d20eec17380b71012171c07880eb009e034406380490a8a24bc46788c5115225f44c988f912322fa476e80f71aee)) (q (ReplayFast.packedGroup 6 0x359410e81e98036451411781e8843b21dc10e80d902d61584175846110a508be00d8d7a843b0e3c13d846301a615820fec3d303f63dc20f4c01b0f460c844b38f3683b700140e58087019a000406880b918760a820e5c005003600040e58ab716022c2c89a8b068397072c8e141d58c72087a0e5c00128b6020400d91351e31044600d84d4802f001494040018072001400d8017000600040438111014618c406080b9019a072c1b680a700c6059c8df83e08397001429b801700060d8400080870222028c31880b906220c3c1b680a70dc6012c256829f08ba3bac0ed806307c207540e541db800a006c0668ebd0cc5072e0028087014618c4066866117d20b6c4e189f0802f00041a981110002021c05186310182072c002801b017203340aa810f0036157c00b41cb8002044404381cb0d6614dc033804b007e024c2568487091d075600286b305ca035417383e90a6e0334380805100ce012c01f837b018e024c14f84870a220a9c77586f727b20b6c19d8e48839714dc0ea845d00ce1b8c0e541d5800a02e4051863103aa0b9406a80cd00ce05540ed8c290cc1076e00283e1014618c406681f50dc6012c01f837b04b211f410b86911a5a46fa0eac01b000a033418b8315203628120e5ca49012505ae00d83d501b2043a09ec3d303f63aba022c01b0e9e0ad2000c13d156e044412781cb16022c0c000804516190006002801b0d6e2c2c4f787e9135630ec63693e51eba07540b5832f15f61624000895883ab006c35b87e91352308c4d8886f0e9a26ac49782e505d6001400d86b716161fa44d58d2b136221bc4d48c23212a2bec00d89ef1ab612e434e41cb86de2ada0b5c01b07aa30fa09ec0050036044409e80b7004248ec0b58b47147a40840dec00501ce16bc173800d15d905ae088816b027a06f400d8021147a039c1b78d4a839300845a541bd800a04f40d6c02116b1062e0a88dbd06bd06262af8626827b470ca2d836f0222020409e816b8d6e4e2209ed43d22fd020600280808223044403386c90a6e04f402841118222059642a875f00421b2429b87b70f5e050e14d8cd48223044403386c90a6e2c1409ec6430eae012c01f84ad09120fac6bf847a8223001400d858128b60dbc932808116262c7c85f81f714320b941e691bf0abe32644628653187d038e1bd8172817b00145ac4099800a006c5a38a3d1731023e7c382da8037001400d4073900e39ec8608e5505da1014039405b85460442004c7cd061212245d840078a7e36fa002c0050072002405e8007016e213c6b7808f1a0e016c0ea408f8012001c42783de80b71c7431e80991a361dbc149816a808b008458240098012001c02d804512de0142022c007016e001402d80c10a7e021c07580bd01ce035400182e5027a0084047804501a2013c05183e9070a038c31888c3118a0fcc1dd897311f6246418e832507263a340698ebf113a23944c6413d80b60142080c1fb0792351a02dc007017a039c05b8821000a016c0e48021008a0e146ff81010b022b9c58a81cb1f7a2c62080c24f16062c1c7de8ae4808b213c022405b800e016c2c0808f162d016e003808f00b502f60038005017a0402081c7df0c0e182423891ce820301440038005039202f601c884f1c59017e916821100be02f2055c2f906ea1eb2023c461048e1fbc16a83bd0312011a052c36b262d026638e8bb3030218f437c86f7052604f2003c0070013001401c4007800a002400383e1018202ac08080870286029497380b907d20b9c1fc9169014618c438b885b018e059c4e78099059502ae0288007800a498c0048007039202ac0b2858125ce1c5c42d800503162ae41b781028317002400381c90156059405282cb22d24b9c3c189ab135226d463689171846220c133818b22863d3c3d188e7071a4d441fc81ac836b09bc1aa41ad85ce0eec79e8cea83174d2c5778ac1112a2094156941c82cb00240a181c8815704049738005156e0dbc58090bf1606093c35b87e9135626a44da8c6d122e308c441901f22d22b941fc82e7077633ac71b8de9255a3ffc1c9831d03f202ac2ca816510e904fe23087fd112627a47a2411f8b022c4c35b8b1481130d841c891c5021a06b2003c00901120f840b0811f000e040608082ca800f035497380b905ca000c38b80050182216c0438143014618c480f83e922d20eec165853f118a1f1c66e80070932136448c89cf120a087409f839301320c940a281071d7e302c45b4099900a17cc41587410131047e044805082034b9c38b885b203e18f45d9811f1a0e040468d416b8dfa056414e8ef682871c5c3ab86430df2047e42d8f7513c902b66118ba504ce102c44a40898012216c056871725ce022480f863d1766341c68d82cb0526040614e90610dfa3bdc0ac4089801202b497380030e2e216c002810102060294931800925ce26ac63680050006442460a8ded1352308c8b48c5f05960e346a18afb15a22c5429f808882071fa403386b30a6e012c14f87ae815b002408180ad16b5040e9738002815b040c00480ad203e09146f6872710b614dc36a86650f721d043c082d10582340c00a89d50a36220c1b28bf482070024056872710b614dc19c8d1a81bf0d8481b8002815b2d6c00280df0006040405682cb100a000c4d48c23271a0df42f985f713e62bec5688b150a7e) (ReplayFast.packedGroup 6 0x15149ea80a11f7e00ac18d4045800a006c0098b4700122cfc0208b43170a26ac61d809516910106002801b0012004c55f8b47008202dc01081bd247628f47878b988083006c0098b1300622d240048001008225544e681c70a6e00fc025809308fa023416385f30a8a4bfc2be842901f214e2020c00500262d1c55f803d98760162009c0310036002400980b701ce010435b80450fd226ac6358c3b195a00f46da828b1eba01345cc88e10e1a0f8c0328b18807b002400980e70082011400d80050d6e1fa44d58c6b18da2d7c13a8cad136a220c4d8886f132e18c405b8615163a15147de892f017a34ac57b82e305ca2b843ef841300c218240578d911bae06ac5ca8183090600f405f406188261f7c9508fea808b002400980e7008200840228a3d00421adc07380b71e82006c31886b718d630ec600865500360c4a022c005035a004a020c00500362d440e48060802700140048013008a013c75587e9135631ac6568099051601045b04061a26a2d32022c0130012018435b87e9135631ac61d8cad008a0164565406580361adc3f489b110de26ac31885451a5624bc17280a1090231ec15b821e808b1e0c020c01b0d6e1fa44d48c23136221bc02289ab27ca18c46358c3b02ca26d4441816d00ca100c9f38127008105b600d86b71c8a0442030c001058e00240098b5302da26ac3f486b3139a000429b8b53162a082c2f9809300c2061e2e4852a82db00247f78ac082cb006c38788110512197a0a6c01b0d6e1fa44d48c23136221bc4d5814d078e30fa0a6c01b18760f1435b86310e9a4f944ca88711f31004e002801b00122d4431886b716ce2b2450987e9136226a44378c23008a1d340098b5f22de309c6458c67032e0ffc0a64013800a1adc3f489ab18da31ac5648a130f06004c58e801b0c621adc3f489a9184626c4437874d008a356c05f4013800a18c435b8a1305d207e4009834906363004330816d030d02fe00d86b70fd226a45d289b110de26ac31881e118f61a7417280bf125d026604c8b4c8253006c3f489a9184609dc722832e801300c409480090fba00040b286430ed206cc3f486b3038e0d7435382bd0096122435241b3800a2d1c01080e7135609a40ca8aec82cb2d04094c01b0012039c094913502c9065600287dd0da20af420b809c82cb04a45c089ab13522e943c1800901ce02f4002801b0ed2190c3ee80b70da241b404e8b1d15c20fc42a282e5110104a60188005025200243ee80b700020654359816516aa190c3b482bd0d4e023424485c5069905960b28008832b006c07380b70fd226ac61d8c6d04d206545aa8af30ed20f345cc8b191fae1c042a2900b125e182417291a4832b00841cc8af08253001400481ad16bd0026002801b010600240948b67226a2d22094c129006101fe002807e82df001458e4129800204a4163413b80361c246a541298012020c0948099003649ec4ff80090f06020c33d8b130be604ec1c3803515ae4bfc8df83ff13aa23fc44187e28277006c2f989ab135230ec6118db51e1a20441bf834b050104a60028009168e2e044d48c2316b2190c58e80051a4a350c3a0906d17ad026600d91348013002404c80308247308c00d83ff1972209462f81950ae621b204cc2c7000100be1ff87e280530b0c37f4009810600245a48031000a2d1c93d8b43162615142f980290fd2071c0028b470cf61af44c280e311a62b5c2d783ff27a6487c0eb8b7c8053006c4d589a91876308c04c90bf25fd00260048b61005e2d6a004c03102761fa409480830012006c1e68b191d9e15142f9803522fa2b7490f86510c49002600d813b0fd21acc0948083000214dc8678029173226ec6118123217e1d5c45c80088247006c58b85f30b124e340718aa88053006c094808302761fa435983cd0002433c2ad8701147a1c3c3868659217e1d5c13282d1001226ec49088fb1b6a10dc014831b06460f8c17581231dd1002600d867b18462e9413380091a8622541438ad080130014321867b07e237b41ff84010012024465f84f907621bdc278861902b104ee094943b010504a6002808300022d7c03f800500361b2c58e85f30b122abc071804b04022b840948d3f08e603e429c806e82531b247d64083800a2b2455f828b00022b140948ab9245e1b2c1009166806714dc36487ae8003001400081cb010e02e406880830296013c0198005003603340608087014618c4381880f1382229462e831102cd00ce06880050036033406080b7014618c438180b91eca203c23089c11386271c4528d2d132e31740fc803302aa04247e982eb09ea22740d181b3027605ba041c083039600040a780b88107001400d81cb010e033400080d10e06030405c8083016e203c4e08d6511fe06ec12280a7006a035406390bd0ca608620ddc0050036072c06680870172000406887030182020c05b880f138207f44dd89291386265c69888ff1aca229429f867b01d63d7c10e88db00a2190c3b4815520da03540dd82e51f7203640699021044222443198c371f520cbc3fe81cf117e12c2041c005003600040e580d103b6030405c8087019a08c44e088ff02aa031c0418218848b14fc06b8ea10cb61582118c005054203320edc00503960f8404380cd0002034438180c1017203ac0ed8923132627340aa82a11d5e27040fc81fb114a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e406381611fd1001e0718127022a00640c6801700ce19ec064864f000e07dc2c083ff06262ae40eb80cb0332012c0974007800e2adc57d8acf237e0b942f984fd27a60ffc47f81bd03ba396c89f41578c7632245c1837b1a9e35c2071c12701c6019a098c2511a8605ba071c18d01c60452093c0c90562045600c80c9024e033405c83e102aa014431e8715018e17cc2a2918d1ff61d044dd81150ded049e00c818d01920d04a2e834124c60d04040834127160d0400381271ff6270403385811a62023c3438ad0824f0d040038237159e019c047c6d50a6e024c01f804b06f614648e48eeb00de07140bf4019831a0324093818b019a02e41f0819b0262070c06380a7011a055c00c80d50602023a0cdc18b01720324093818d019a0fa4134892307c21afc29b82db03360fe47f2874105a229020e1d0ab0d7e18ec29b81ca826306640ab82ff011a1afc29b8235059a0c2439b82c905b63e1c20881c304ca133409882090549072e24b82da83870a6414741998a6e42ac35f863b191200fc025848b095a0054115822905ba19bc0cc418b831a049c0c580c8834f0ac4033418b8d7e14dc15892650e2a099416f82da824f063406481a7024e070c06680b907c2028c06080c70a7a08dc06a80510602062c034808f82d2023a0e1c1a724ca06340648127034e072a0d7c48d002a0bfc0e1810d035d072e0348067012714dc0494127834e04840d3818d0c2a049c05c80a301820fa40ddc0cd04d2273449183c305ce05aca5283f9179a08bc21882010e9e088a093c1a7031a032429b86d50376005e00b8126837751749ac80c926ba09a449189cd07f22f34217874105a20b348ed41b7868203220d3c0c9068206320c4c189046d063601c8031019205c61998050827b0c1c18f806e819300241a980c8819f00241f080c90296000400480870172008c066815501a21c0c75781f9054226ec61189c71106270c4cb81e9027a239c06780510c860fa406382c722ce46342f9854504f209bc3a0910e819f0b0c1fc82611b89032600483e1019a021c05c81550f06032406780c70046000416385f30a8a0fa40669167051a063438d826f13761d0437d8115925212bc0d640cf80120142064c2e704d20fe449189cd034e3f940d98b7d045e269c15681fb0f81026e27b831904f101de0c881ac804700240438023019e00042ad80510192034403b80a3032a026a03bc0b7019a07644dd89291386265c4e08d2d114a1c0c87984f500ee134421e89331ed5033e004835300470024043802302960f8406680b901a20a844dd8c23009206f40dd80d50e82045412640238012033405c83490002002404383e1019e072c0118049037a06dc06a40238f0603340aa80f1017203ac2ad8023139e27344ea88ff1876220c10e93e30522010419c85ed0cb223c4457831b06460aac1758f068047028c31880cd02aa03c405c80eb05d20b5c02480c7037a37a40d5829f0376008c06a83e907e2014433f8f7f138226ec65b89290302151419281e10afa02c42c3817083030c0418f818b1f0e0ec40c0806e8397033c00480cd02aa0f8407880b9010e03ac02480c70676072c1a4c03d1399072e05180c700920f8407881cb1bd20fc40b083e91ae20dec092433b8c620cec4e789cd13aa34b461d888328020ce421187a308021d3c7d19164867718c417482d7037a0a7c01187611efe3abc4e081f91a5a1a7424084b90142152412741b7a17e0142011c70d0e1e1c0416b82e925f606ec01181b70f461d04197833906ae271c28f888312990ce610e93e3027f0a441c7401b803604fa056c01b015901ee00d807a866f006c810432d80360de2194c01b06590b1600d82c4864b006c651406380360d42002c00500c50276002809c8167006c05940238036008a02ec00500b901de0028076801b001400640af800a02ba190c0050a85098e00d82628633006c279431780360dfa18ac0051d1d025e00d80968627001450c4311803647aa187c01b1a950c0e00d8c2685ef006c3a642e9803642c2171c01b1c5d0b86002917485af006c50342d380363262165c01b1ab50b0e00d91448583006c7c6412d800a04b215cc00517ad0ade0028da4833700140cd418d800a063204fc01b013d0ad600d8c3e853f006c15c429d800a20b214dc01b1a050a4e00d8b70821f006c087428b800a1862144c01b21bd0a1e0028eaa850b001439d4283800a1f0a140c01b1af109de00d934e82cf006c0b34275803652a2138c01b25fd099e00d93e684b7001481a4259800a490a0a5c0050295094e00292f484a3001496f424f8036440a123c01b1f91091600d8f648463006c80a421f80363c3210ec01b1eb9086600d8f448403006c62f41e1803623120edc01b1185075e00d8d3a8397006c63f41c9803632720dec01b197106ee00d88228367006c41240fb800a03ea0d6c01b0b2d06ae00d8826819f00140674197800a2b82066c0050199032600280c882db00145574127800a2c2a07cc00516bd039e0028b50817f00145b3409980360e4a04ac00507d90196002873c80b3001439f404d800a2d1a022c01b101d010600d88108057001457b40138e1e13ea004c0050036002400989ff168e2afc59f80411686013c5c289ab136226d461d8c6d10de220c7868045016e04ec6da83e3071e49ec5cc85e31626) (ReplayFast.packedGroup 6 0x6003802f016e007c008800300ae0334075815501a2028c06a82e5006e0004060864f1ff602cc0b589c11386271c14482d30c6e18e469889971106034c06b82c50fde214c46588d11166014c33e818f067e426c67983fd020e15fca3940538c7207fc89d906b0e8a073a01bc057005e02dc066801f000e004406880a301aa0b940638545006e0d6c04340378c6201a41504011805e007c05b800700ae033406880a3018e151402e803706c20db4053809f07d20b9c0358091010e1acc025834328aa00e4008813500a6181c310904680a7375c3ef8833109200541398052812300bc00f805700ba00dc1b0836d014e027c1f482e7018e028c00380d1019a055405b809b018202cc7fd86370c7227044dd89c711fe245449480f7012202840a28e6f0ae60862050c0cd000e0344134899320d618e431b80eb0fde063c759832f0e12042414085210345024617387470e8a024475a81a2813f1f7c0038413060201841ac80af021a375a04dc057005e007c01b836d014e02dc06385450146001c06880cd07d20b9c0358343010d00de017805d00ae031c00387df006e013c04d8007006e0d6c027403780ba015c063802f0fbe00dc000809b8182160c053809b07d2104c180809f1bae04341bd8358813f001c20e80ae813700bc05b8057019a031c00f80071ff627042c189c7110626ec48a8cb70a8a028c068815501d60cd4173810f01ee042c05980d30c6e18e416284b910a627a4459810480bb015c0284037805e02dc02b80c70a8a028c00380d1019a055407587df003e01742098301006e021c3188703054209dc17189c1121225f403081e11ee207f405782eb0e8203d202ec057019a001c06880a3005e02dc063854507d2007c173806b010e18f402e81990e42459a048c0cd0e8a249c0d188e7028a3afc986406b8c6252bc034c1db1375017601780b700ae031c2a280a3000e03440668155003e03c40118037026601441f4805d1382270c4dd89c70c7a0b9c60484af132e2454494888308ee07840fa80f7064a042c20f86750c6e18e40a287010d66026c0d1405780ae020402b938b000e00bc00f8f1b079a0dbc04f4057805e06ac00f40378602003420987df016e293408a815f0226250c6c9876f051605d40ac85dc805f001c01780cd02aa034405183e10e8600dc0b0908e806f00bc1f0800701a2028c3a1814b017206a402b836106da029c03580c701421acc02591c9026a01a44dd8c23179a06cc1f483f106020adc09b81c500de083c12e8037234501a60668155231a001c06880b901d60104097870100a2048c31e89cd04d20fa403481af0a820242050c02f018e01ac060805707c2001c06880a30e8606a430a8189138626ec4cb8c23058606740d9831708561ce411c8f270f2d015e01783e1000e03440518743019a24ec0a58155017203ac0d4861500d603040dd83e90602031c05086b3031a27044e189bb138e23fc4cb8c2311060b0c0ce81b3062e048c1f88739056e231c4a380d9099e015c2c180a7037e012c1bd8437026e0b440e2830b04b9036629380d90e160b543ca40d991a60e3c74680d914b1063601783e10352185405180b9018206ec1f4800701a21d0c0668155231a052c0758041043e0a4c097870100a21e343c5812300d218f435789d313aa12bc4418fe50aee120c2fd8506814300bc06383e1000e03440518743019a055405c80eb031227044dd88ff1a5a308c9ea82c3033a0c5c3b080a102ce0c7431c80d30ff9062601780cd0146001c06883e1072a031c3a1893b02aa02e40758247052604bc1f18123139e23fc69693d50142059c31c893082470b0c0ce83170f4501ae0c6802f800e01ac001802f017e2b2c5a981b716c1023e1e682b4805f06240d6806b0006023c0cd80090c9e06e45818ad927220b948df86270b1e23fc69880d3005e1fb40918920831306b40358003011e066c0038b4d160e062456e41b9879a000c04f406b80d62d4c0f2800716c22b2c05f81b7879a027e35c82b480d706b400b81ad00d606b419a80070316027c3f48b930399027e04f803d1355027e00389e303822b0456287e9072a0c0c20089ab136226a461d886f18460a4c123857707c60bdc04f88dd03a906b600381ab06b60a1a0d5c36f06b600220d4c82f0062028c00380d10e8603340aa80490495023e00382b9011d066e0038ac11e8e0c0c5624199819a02e41f48f3518110636003835b0295043e17383c3021d062e0038f1a830f074411041818b1205ba0bfc581058e2c0a0b8cb1f27ba04fe1638030825f087c149813e824f0d6ca37412186b64e9208ac7df214e0032047c0e701130c0c07c4007800e023c08a80070006023c1828088822b06e4061c75700a1023e003808f004206a41b78050811f001c06180b9011e0db405340c3811e045498c408f8186001c001808f000e030c001800101261b8c0c3411586de001a061c031018605c401c40c38062028c04380010092031c07883e1017203ac06680c307d201441a48631000e000c3c182d725f606ac0e487a30ec20fc42168181067215144e089bb138a0784494887f014206b430e84b304c5038e1129010803330ec5ba84090221001e00c8353000d03263af88550a6e02ec15f90c68033032400c8006819306dc018401980424992003c1270242038c00c8007019a)) (q (ReplayFast.packedGroup 6 0x4365945300ae36f4032402f807a00240178069809a01a4004807b86d607da034c001011648342ab80ed00a70bf48b385690bae2f740f5404d816a0002017c001006200240178371049205b2017c02f00ce00041248030805f000401882f90012483423a802b005e1adc021c371154900be000800905f200c4906802b000200241b0847505f248340e380070dc614dc8b3832b04b60b7c1dc82550f664d9c10b87411ac100ae1b88aa6802f14bc3ad87b28013005c0178009017a010c0404017805e002400b802b005e014c07c804d170226a46118131017d00ae017805301f201345c089a9174a308c05f802b00d2065c6f28e550ae605ba034c02f001202f404082a306c5005e158801680a700bc00b802f001201fc02980bc806707b4000402f80020024017821502f500be0198069005e01e63f48f1b03de2e048e14069800201a40198327005e077a034c0690066086c004407580020dd403a406980ba0022031cecf0e06071a02ec00106ea1b4413592a505c20b3a021c0010da21f74321876917620d7424486a08067002436480310a6e010c010875f10aa032401981430f6d010e021803100121b2402e806300ce01960008537042a0e0402590f7095a13b403240638002017402180311b7a514c033405d808600c4004806700af000429b86c90702012c01f91130482122402b80e10d09010e0008009006214dc36490cf05fa0ac4021920d00a628f402e80630e82459c10682df0f660a5468992491cb20212031c29b16b501764e68c3b20be4aba02bd0ab055e0052029c0010a6e1b2486782fd00a602148b393811a260992029c0010c860bf4113820303e609b48b34043801200f6000822d06ea010a004c009003e00240408037864e0002004c03700ce000410a8008806f0d6c004c009009e1fa4017c9ab187609d2011c00106ea037200ccc53000100260048021017a00c40118001042a0062011c0190682019a00cc0010012008451e802310aa00643598537150a182401786b715de417c1df89c7110618b40d8843126e60924105402f800214dc42a8021147a2bb482f83bf138e220c31681b1086212ec12481c68033002401080188047000400c8b6b0d6e2ccc2c585911606064c5534019947a0c3a004c00901ce02fc1288089001200640404009805e00245a98af917de2d82004c0010012008c10a8126804700040178023001200dc1fc830312162a2410a93a4806f27ac57986b9060604ec1ca8401025100be0008009007a1e0c01180371bda00bc5778ad9077e0bb44f880ad137500be01b80230012014c1df802722661fa401789bb13e1014e000800918de2bc201bc009006e014c89987e90d660004108922d01d2019a029c001001200dc5728211245a1b5c0749268806f000423a8008804705c40008009004600dc5a58163030a51ba01bc001006e008c6f6800906062bcc4858a89039a0614a22402380a6008c0bf8b1480a7000401b800900a64b741818af312162a2410a807a80a700dc004863d00a601743f489a91846015c485935080bb0004359823280af3b1c9ef40538002002401b8a890fd226a461182c1058e036c3a18252807b31bc5ad4037827e49940008c6f001100be6118ba505361a04578814915b5009e637800080472bbc9a58b33077e08c4885401f830205b200cc009068200c2008c06d22cd002600480e7005602fc02686b70fd226a46118de90262096416380808013002458f93dd0012000458f8589064e2ac2004c00100122c4c2c081c702a6045c580400980222c54a2480090001004635b87e91352308c31889b110de0bdc84a89ab18d630ec0b28cad136a220c008814d0032007c05482670221007e58883bf07f208bc01340118d6e1fa44d48c230c6226c443789ab18d630ec0b28cad15ce0b2c08883d105690026193820a800f48240004003861a00060038001000602e40a7800300120f84003801100460002008c01f0c9e000c00880d5000202e4066867b07d209a41f98909181237cc13f8fa8803f000c000800907c2001c00f83e900470654028401f8006033400880d50172001c06880870542270447f90bd0e060b9400483e1016e007c3298062803f000c00483e1016e033400380d1010e1c0c00880d523ee051405c82a1138223fc4e3888319da01e40aa810b1376245407b83f3020234c445282e51f0a008c30a80010cf609ec46488db037e456c08d833c8023000c000800902820f82004c009002200243278003104202e406680010cf603540b091bf11fe1f8c01e89228023000431d80030d8a32243a0801f07d2055c0088066803f000c05c80cd04d2430a004c003018e001c06880b9019a000433d8023010e0a844e089bb11fe308c165831705861d8446e800907d2007c06a84fd030e42f200fc003000e034405c80cd010e0a844dd8c23018e208407d80010cf600d4095801f07e205a42088d4305b214b4781401f80020c143f08a8107623e1c19040098006001c06880b9019a021c15089c711061c0c41080cf07f200dc88b40038002001c0048003006a0e42004c0090002056c0414009801206ac00b400986de00240008007035600bc00f86b324c602ec04e9264805f06ac017836f0316007c01e8923139a07dc1ff8ccf006f1e1c7f2402f83560004003821a803f0dbc04740118562) (ReplayFast.packedGroup 6 0x13c400d891300aa000c02340258fbe106405a40218026001406840138042019c01280570025009601c8021800a0d4c0028037014e004c1f08025004203540458161018e17cc2a280ff1f3a273c6988cb70d920d142be821708fa030c3554025800a005c0128005001200dc05383e9004203540638f0119ed008601e8012802f00dc0924013800a0d4c0098027003d004e0048011000a00b404380c707c200842f980c1003e00e4051853700260e2c31886e3002e46346928d5307720f3c1e889cf139a1c0438685ed02ce24b47ef88c1043204e405880a1028e060c03380e70849005e016874100ce001406383e1004217cc01686e3003e00e40098089006a039c049803f0096033c06a8161011a29242248dbd1bfa06f4825801701c227540d882d1017a220c54d402d800a004c02880c922ce0132010c005002600b40288021007100b60028013004a001400980c7005a029c2c380f0806300245c5905e802700c403380050012004401880c1009a0f841f483f9077e028c0438631018e14f407381a5012e06840b389bb0bfa17ec48c89cf20be091c04c829b00260acc3d14031801200141f483e10062031c2f9910a80630b1c026402b812a03b4077916701ba15a45ee80f6804b0084028401f800a0142008c00501d500260668005803e0024012800501120044018802b00be00cc04f8061107e13b422680a90172018c142803a805700940338011008600c40848009000a00940348a3d005500c60048025034e00c2031c00500be0024019809f09da02e404480fb00861acc10280e480c30ac400440318022010c5f8802500ce0024008804300ea009401881df1352308c76786bb00c100c60028009002201d401280630057035c0ef4011804a019c00480430d66001404480310a6e433c0089167000e023c07c8085044e4e5a008c07b00090026008802b00860024012938b0d720482015c009004e49640048027160a00460048347002200260158009008500ae015839d008501860578b488057010c015804e808701840368347008501b60218011800a0224018807b020a026c00880e3120601bc03f826f244e01b203dc011015101e631e80f480e302a404480a1075e05449f4406d80da01fc05240438086007e012801e80d31f7405b80890c8601ec3b48103062a381c074841700390196321808900ba089ca2040638c860224380831f060e02a40da806e8087010c030c02500cd010e0218063004a0182031c00500a60314038406181160c3a021c02500861e0c0314043804a3b3c51e802b800a03240384025804a036c0404025800a022403080430d660194012810b01b6010c015806900f2035e61e804480cb18ec06b40438216036c0218581004a0192021c0250216010a06dc031000a022407740af962617cc138407b8fba02243218769054e040a021c04315a10196567804386d60c3a012c061006a05cc018400d8112010c00684130fbe0d6406d8dd7022602bc9ec848d004a05d40ae4061821a042c0188005011203bc030807b061d018601580050112019400684130fbe018406d8dd7015d01960178031000a0224077802b00c90436015802f009d042e01780310056001404480ef1dce042c38191c2821700ac78d40ab806a03ea000c0ab000100ee01d80008213079c000410786d20002082c2570001040e4d18000804b0094000410196f2000207dc7ad000103e6924800081ef175c00040f5847a0002077d20d000103b62ab800081cb039400040e9a33e0002073c2490001038e23c8000810b021400040e181c2000206ec2fd0001036e305800081b3090c00040d79d360002069c1790001033ea2980008193501400040c5a822000205fd31f000102f694f800081774a9400040b9a59a000205ad1cf000102ce8898000815b475c00040a9a0760002052d03d000102866ac8000813f2f84000409b81de000204ac0ed0001024617c80008007000c1b9408f86620002044c2fb0001020e1ec800080ff084c000405f8422000202ec2030001014e1ba800080870ddc000403587020002017c215000100ae0008215005500b600080ed054615a4183831f08d201bc96682070016090a015c0310002001417d920d0fb10086000940505b5002608f8034800b00040048361005e001404582f90fbe0084108922d2072096c0be80950532038c02f8ca703c5008600280670002000c00487e7000a022c1b0855b00a60084021802f0fbe02dc11f802b01ba00c495780631d9e18c40039167254a09f413a8245010a27044e189bb005a10e445282a912520dc454f8545049e0c4417a84590659014e002800906e205b2010c02f004200240f1800580020854004800500a601ec08b800080a7000400481930149001600082f9006248340408001005e00c4002823f009e0be4906935d189627044528d2d270e000417c920d005e08fc9c580051e3600241b087030c62317487981f508ba4994000804b026a040c17c920d0fbe20cc00a852d02ee11f42438691042e03141b3943e806b2c0c35b8b00805f00d40338001001200d40459213001200d4045802f00ba0dc4096403580a6002401a807a80d30dac0f840538002002401a80ed0aae0134029920c806b00bc01a8001042a01a400082f9241a00c2034c02f00cb0a742c08282805f0024017806880af))) (q (q (ReplayFast.packedGroup 4 0x370c38080a708ba003c6fb80451382359469885610196047405c8cfd07d1003e0108009000a000c05183e102c21d0c859400d800a01440b180078026004400280090042000c06a80a3010e052c02787030c6202dc00380c1066e091402282f105de118423189c1138626ec0078d2d132e0aa4494894109ea068c25a80090a7e01dc2cf4007800a01440098005002e005405180870c62013c0a5800702be0174079821700361d04346897d1876003200dc01302be1f2c3e780b71c0e0a9c20b8315003a03a2003c02b0112459c003826f0106041c88d83b5075e18249f090eb10623c7200ac013000a00240108011029602dc0438703009e000c06a80a307d20694a5783bf07e647dc03589c1138626ec13b88a51a5a265c48a8c0109ea02640e9881c80070014001807900a1003600280210012021c38180448007000c033801300120014010814b0fbe01340018023014e02dc063854500a6028c04386310e0602448b38007017e031405d8045049e0ee41f480851382270c4e382f505e609dc07e84391a5a265c27a81a28007004c0048005004200440a580b7009a031c2a280250c2a014c05180870c621c0c0278091066a046400680ef00960fa402280c1026a0efc018806b138626ec4e3801504ee118423182f505e6265c49483291106) (ReplayFast.packedGroup 3 0x2304470825f00e600a406e80de801700141f0800b000a002406385f3001e0354003911c801f000c0048005000e02b41f8800d8476031a005c003000a01d41f08161001a01940058067000601d4032800b0da2012c01a803905920b6c03882972962486a005c00300b6021400580d9027900360108009000a000c0098075018e03543688087000e190c1f481a5295e0efc88b910d138226ec3a080491a6224543bb8099014e097c0258035019e1bfc014892b0df202cc15d80e101ee0162003c0210012000c00287010e0600cc0434003800a01440048005000e18f400680c10006035402f80d30dba006401783610202)) (q (ReplayFast.packedGroup 2 0x41b406a87dd0da20af435480c7011a085c04e8cf7186e067c05383610ab90006001800b0002022405581a6800300240028003001600040b083e1000e003400180050012008400583e9077e00040d2816101aa1b141f080070c86010488b91f7221a27044dd87410e961d240c88d311846245434f807d0132) (ReplayFast.packedGroup 1 0x1f0006004c00081950012001400383e9008a270469880030026001400087690c86)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h53 h58 h59 h64 h84 h96 h100 h107 h110 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3111 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z872 84),Z3926,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u32 Z1543 32),Z2410⟩,⟨⟨(R u71 Z302 71),Z3335,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1065 6),Z4004,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1760,Z2601⟩,⟨⟨Z490,Z3568,Z490,Z490⟩,⟨(R u121 Z1255 121),Z4116,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1976 7),Z2753⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3789,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u84 Z1415 84),(R u44 Z2226 44),Z2858⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z921 u20 20),Z3944,(R Z921 u20 20),(R Z921 u20 20)⟩,(R Z1583 u96 96),Z2469⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3388,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4023,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1841 100),Z2637⟩,⟨⟨(R u44 Z537 44),Z3614,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R Z1294 u58 58),Z4132,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2014,Z2786⟩,⟨⟨(R u71 Z721 71),Z3839,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,(R u110 Z2303 110),Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3258 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z985 84),Z3966,(R u84 Z985 84),(R u84 Z985 84)⟩,(R u1 Z1650 1),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z408 65),Z3446,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1146 71),Z4057,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,Z2675⟩,⟨⟨Z590,Z3670,Z590,Z590⟩,⟨(R Z1345 u59 59),(R Z4148 u53 53),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u57 Z2072 57),Z2806⟩,⟨⟨Z769,Z3876,Z769,Z769⟩,Z1487,(R u110 Z2363 110),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3313 u96 96),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3984,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1701,(R Z2565 u58 58)⟩,⟨⟨Z450,Z3505,Z450,Z450⟩,⟨(R Z1213 u96 96),Z4075,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u110 (R u70 Z1940 70) 110),(R u84 Z2691 84)⟩,⟨⟨Z633,Z3737,Z633,Z633⟩,⟨Z1375,Z4164,Z1375,Z1375⟩,(R (R Z2142 u46 46) u58 58),Z2838⟩,⟨⟨Z814,Z3904,Z814,Z814⟩,Z1517,Z2383,(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3124 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,(R Z3930 u53 53),Z878,Z878⟩,Z1550,Z2418⟩,⟨⟨(R u71 Z310 71),Z3352,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z4008,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1775 100),Z2610⟩,⟨⟨Z501,Z3574,Z501,Z501⟩,⟨(R u121 Z1261 121),Z4120,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1988 71),Z2767⟩,⟨⟨(R u7 Z694 7),Z3817,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1424 u96 96),(R u44 Z2233 44),Z2869⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z929 84),Z3950,(R u84 Z929 84),(R u84 Z929 84)⟩,(R u32 Z1589 32),(R u110 Z2477 110)⟩,⟨⟨(R u1 Z376 1),Z3410,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1116 7),(R Z4027 u53 53),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R u100 Z1849 100) u108 108),Z2642⟩,⟨⟨Z561,Z3620,Z561,Z561⟩,⟨Z1312,Z4136,Z1312,Z1312⟩,(R Z2034 u36 36),Z2791⟩,⟨⟨(R u71 Z729 71),Z3858,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,(R u110 Z2309 110),Z2900⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3263 u125 125),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z990 84),(R Z3970 u53 53),(R u84 Z990 84),(R u84 Z990 84)⟩,(R u65 Z1670 65),(R u121 Z2531 121)⟩,⟨⟨Z417,Z3470,Z417,Z417⟩,⟨(R u71 Z1153 71),Z4061,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,(R u100 Z2679 100)⟩,⟨⟨(R Z602 u5 5),Z3690,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1349,Z4152,Z1349,Z1349⟩,(R u57 Z2080 57),Z2814⟩,⟨⟨(R Z789 u96 96),Z3880,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1492 32),(R u110 Z2368 110),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3317,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z3988,Z1034,Z1034⟩,(R u100 Z1721 100),Z2571⟩,⟨⟨Z459,Z3521,Z459,Z459⟩,⟨(R u57 Z1225 57),Z4081,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),Z2730⟩,⟨⟨(R u6 Z644 6),Z3758,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1381 32),(R (R Z2167 u108 108) u122 122),Z2843⟩,⟨⟨(R u65 Z830 65),Z3910,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1529 u96 96),Z2387,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3180 u58 58) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z886 84),Z3934,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1572,(R Z2433 u107 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3375,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z4012,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1826 100),(R Z2618 u59 59)⟩,⟨⟨(R Z522 u107 107),Z3579,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1271,(R Z4124 u107 107),Z1271,Z1271⟩,(R u71 Z1997 71),(R Z2776 u53 53)⟩,⟨⟨(R u7 Z701 7),Z3826,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1449,(R u44 Z2242 44),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3244,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z3958,Z937,Z937⟩,(R (R u32 Z1610 32) u64 64),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z385 1),Z3422,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1124 7),Z4031,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1854,Z2646⟩,⟨⟨(R Z576 u108 108),Z3629,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1320 u122 122),Z4140,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2045,Z2796⟩,⟨⟨Z739,Z3862,Z739,Z739⟩,(R Z1477 u125 125),(R Z2328 u125 125),Z2907⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3295,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z995 84),Z3974,(R u84 Z995 84),(R u84 Z995 84)⟩,(R u65 Z1679 65),Z2542⟩,⟨⟨Z428,Z3488,Z428,Z428⟩,⟨Z1163,(R Z4067 u107 107),Z1163,Z1163⟩,(R u6 Z1912 6),(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨Z616,Z3710,Z616,Z616⟩,⟨Z1360,Z4156,Z1360,Z1360⟩,(R u121 Z2098 121),(R Z2829 u53 53)⟩,⟨⟨(R u1 Z795 1),Z3884,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1497 32),(R u110 Z2374 110),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3321,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,(R Z3996 u107 107),Z1041,Z1041⟩,Z1727,(R Z2588 u122 122)⟩,⟨⟨Z468,Z3546,Z468,Z468⟩,⟨(R u57 Z1232 57),(R Z4085 u53 53),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1958,Z2739⟩,⟨⟨(R u70 Z661 70),Z3764,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1394 32),(R u44 Z2175 44),Z2847⟩,⟨⟨(R u65 Z837 65),Z3918,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1534,Z2393,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u110 Z3198 110),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z3938,Z911,Z911⟩,Z1578,(R u44 Z2442 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3382,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4017,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1832 100),Z2626⟩,⟨⟨Z527,Z3593,Z527,Z527⟩,⟨Z1286,(R Z4128 u107 107),Z1286,Z1286⟩,(R u71 Z2003 71),Z2782⟩,⟨⟨Z709,Z3830,Z709,Z709⟩,Z1453,(R Z2298 u46 46),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3254,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z978 84),Z3962,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1640,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z399 65),Z3437,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),(R Z4053 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1879,Z2652⟩,⟨⟨Z580,Z3645,Z580,Z580⟩,⟨Z1328,Z4144,Z1328,Z1328⟩,Z2061,Z2802⟩,⟨⟨(R u32 Z751 32),Z3868,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1481,(R u110 Z2359 110),Z2911⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3302,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z1001 84),Z3978,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u65 Z1685 65),Z2554⟩,⟨⟨Z440,Z3498,Z440,Z440⟩,⟨(R u84 Z1190 84),Z4071,(R u84 Z1190 84),(R u84 Z1190 84)⟩,(R u6 Z1924 6),(R u100 Z2687 100)⟩,⟨⟨Z625,Z3721,Z625,Z625⟩,⟨Z1371,(R Z4160 u53 53),Z1371,Z1371⟩,(R Z2112 u107 107),Z2834⟩,⟨⟨(R u1 Z804 1),Z3896,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,(R u110 Z2379 110),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3327,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4000,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1736,(R Z2593 u122 122)⟩,⟨⟨Z474,Z3559,Z474,Z474⟩,⟨(R u121 Z1246 121),Z4089,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1968 7),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3780,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,Z2183,Z2854⟩,⟨⟨Z854,Z3922,Z854,Z854⟩,(R u32 Z1538 32),Z2398,(R (R Z3102 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3112 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z873 84),Z3927,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u32 Z1544 32),Z2411⟩,⟨⟨(R u71 Z303 71),Z3339,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),(R Z4005 u53 53),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1763,Z2604⟩,⟨⟨Z493,Z3569,Z493,Z493⟩,⟨(R u121 Z1257 121),Z4117,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1977 7),Z2764⟩,⟨⟨Z686,Z3791,Z686,Z686⟩,(R u84 Z1416 84),(R u44 Z2227 44),Z2859⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3232 u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z925 84),Z3947,(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z1584 u96 96),Z2471⟩,⟨⟨Z368,Z3390,Z368,Z368⟩,⟨Z1105,Z4024,Z1105,Z1105⟩,(R (R u100 Z1846 100) u108 108),Z2638⟩,⟨⟨(R u44 Z540 44),Z3615,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R Z1295 u58 58),Z4133,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2019,Z2787⟩,⟨⟨(R u71 Z723 71),Z3840,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1459,(R u110 Z2304 110),Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3259 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z986 84),Z3967,(R u84 Z986 84),(R u84 Z986 84)⟩,(R u1 Z1655 1),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z409 65),Z3458,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1148 71),(R Z4058 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1889,(R u100 Z2676 100)⟩,⟨⟨Z596,Z3672,Z596,Z596⟩,⟨(R Z1346 u59 59),Z4149,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2074 57),Z2811⟩,⟨⟨Z772,Z3877,Z772,Z772⟩,Z1488,(R u110 Z2365 110),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3314 u96 96),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3985,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1710,(R Z2566 u58 58)⟩,⟨⟨Z451,Z3506,Z451,Z451⟩,⟨Z1216,Z4076,Z1216,Z1216⟩,(R u70 Z1941 70),(R u100 (R u84 Z2692 84) 100)⟩,⟨⟨(R u6 Z635 6),Z3739,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u32 Z1376 32),Z4165,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u110 Z2148 110),Z2839⟩,⟨⟨(R u65 Z821 65),Z3907,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1525,Z2384,(R Z3050 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3158,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z880,Z3931,Z880,Z880⟩,Z1552,Z2422⟩,⟨⟨(R u71 Z311 71),Z3353,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4009,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1778 100),(R Z2615 u59 59)⟩,⟨⟨Z503,Z3575,Z503,Z503⟩,⟨Z1263,Z4121,Z1263,Z1263⟩,(R u71 Z1991 71),Z2768⟩,⟨⟨(R u7 Z695 7),Z3823,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R u44 Z2235 44),Z2871⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3237 u59 59),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z931 84),Z3951,(R u84 Z931 84),(R u84 Z931 84)⟩,(R u32 Z1592 32),Z2481⟩,⟨⟨(R u1 Z377 1),Z3412,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1118 7),Z4028,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R u100 Z1850 100) u108 108),Z2643⟩,⟨⟨Z567,Z3621,Z567,Z567⟩,⟨(R Z1317 u122 122),Z4137,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u100 Z2038 100),Z2792⟩,⟨⟨(R u71 Z730 71),Z3859,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,(R u110 Z2311 110),Z2901⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3291,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z991 84),Z3971,(R u84 Z991 84),(R u84 Z991 84)⟩,(R u65 Z1673 65),(R u121 Z2532 121)⟩,⟨⟨Z421,Z3471,Z421,Z421⟩,⟨(R u71 Z1155 71),Z4062,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1900 u69 69),(R u84 Z2680 84)⟩,⟨⟨Z609,Z3696,Z609,Z609⟩,⟨Z1350,(R Z4153 u53 53),Z1350,Z1350⟩,(R u57 Z2081 57),Z2815⟩,⟨⟨(R Z790 u96 96),Z3881,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1493 32),(R u110 Z2369 110),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3318,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z3993,Z1035,Z1035⟩,(R u100 Z1722 100),Z2579⟩,⟨⟨Z460,Z3522,Z460,Z460⟩,⟨(R u57 Z1226 57),Z4082,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u110 (R u70 Z1949 70) 110),Z2733⟩,⟨⟨(R u6 Z647 6),Z3759,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1382 32),(R u44 Z2171 44),Z2844⟩,⟨⟨(R u65 Z832 65),Z3911,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1530 u96 96),Z2388,Z3083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3181 u46 46) u58 58) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,Z3935,Z889,Z889⟩,Z1573,(R Z2434 u107 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3376,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4013,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1828 100),(R Z2619 u59 59)⟩,⟨⟨(R Z524 u107 107),Z3581,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1274,(R Z4125 u107 107),Z1274,Z1274⟩,(R u71 Z1999 71),(R Z2777 u53 53)⟩,⟨⟨(R u7 Z703 7),Z3827,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1450,Z2276,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3245,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z939,(R Z3959 u107 107),Z939,Z939⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z386 1),Z3424,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1126 7),Z4048,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1857,Z2647⟩,⟨⟨(R Z577 u108 108),Z3632,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1321 u122 122),Z4141,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u100 Z2048 100),Z2797⟩,⟨⟨(R u32 Z742 32),Z3863,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1478 u125 125),(R u110 Z2356 110),Z2908⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3296,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u84 Z998 84),Z3975,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u65 Z1681 65),Z2545⟩,⟨⟨Z431,Z3489,Z431,Z431⟩,⟨(R u32 Z1172 32),Z4068,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1915 6),Z2684⟩,⟨⟨Z618,Z3716,Z618,Z618⟩,⟨Z1365,Z4157,Z1365,Z1365⟩,(R u121 Z2100 121),(R Z2830 u53 53)⟩,⟨⟨(R u1 Z798 1),Z3885,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,(R u110 Z2376 110),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3323,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1043,Z3997,Z1043,Z1043⟩,(R u100 Z1730 100),(R Z2589 u122 122)⟩,⟨⟨Z469,Z3547,Z469,Z469⟩,⟨(R u57 Z1234 57),Z4086,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1962 7),Z2742⟩,⟨⟨(R u70 Z664 70),Z3775,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1399 u20 20),(R u44 Z2177 44),Z2849⟩,⟨⟨Z840,(R Z3919 u107 107),Z840,Z840⟩,(R u32 Z1535 32),Z2394,(R (R Z3099 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u110 Z3200 110),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3939,Z913,Z913⟩,Z1579,Z2444⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3384,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4018,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1835 100),Z2627⟩,⟨⟨Z528,Z3596,Z528,Z528⟩,⟨(R Z1291 u58 58),(R Z4129 u107 107),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2004 71),Z2783⟩,⟨⟨(R u71 Z714 71),Z3833,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1454,(R Z2299 u46 46),Z2886⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3255,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z979 84),Z3963,(R u84 Z979 84),(R u84 Z979 84)⟩,(R u1 Z1644 1),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z402 65),Z3441,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1139 71),Z4054,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1880,Z2658⟩,⟨⟨Z584,Z3651,Z584,Z584⟩,⟨Z1339,Z4145,Z1339,Z1339⟩,Z2064,Z2803⟩,⟨⟨(R u32 Z755 32),Z3873,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1482 32),(R u110 Z2360 110),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3304,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z1002 84),Z3979,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1687,Z2557⟩,⟨⟨Z442,Z3500,Z442,Z442⟩,⟨Z1193,(R Z4072 u53 53),Z1193,Z1193⟩,(R Z1926 u46 46),(R u84 Z2688 84)⟩,⟨⟨(R Z627 u69 69),Z3722,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1372,(R Z4161 u53 53),Z1372,Z1372⟩,Z2117,Z2835⟩,⟨⟨(R u1 Z806 1),Z3900,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1513,(R u110 Z2380 110),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3328,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z4001,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1744,Z2594⟩,⟨⟨Z480,Z3563,Z480,Z480⟩,⟨(R u121 Z1249 121),(R Z4113 u107 107),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1971 7),(R Z2750 u125 125)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3784,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u84 Z1409 84),Z2188,Z2855⟩,⟨⟨Z863,Z3923,Z863,Z863⟩,(R u32 Z1539 32),Z2399,(R Z3103 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z3117 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z875 84),Z3928,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1547,Z2412⟩,⟨⟨(R u71 Z308 71),Z3341,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),(R Z4006 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1768 u36 36),Z2606⟩,⟨⟨Z495,Z3570,Z495,Z495⟩,⟨(R u121 Z1258 121),(R Z4118 u53 53),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1978 7),Z2765⟩,⟨⟨(R u7 Z688 7),Z3794,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1417,(R u44 Z2229 44),Z2863⟩⟩,⟨⟨⟨Z35,(R (R Z3233 u59 59) u64 64),Z35,Z35⟩,⟨(R u84 Z926 84),Z3948,(R u84 Z926 84),(R u84 Z926 84)⟩,(R Z1585 u96 96),(R u110 Z2475 110)⟩,⟨⟨(R u1 Z370 1),Z3401,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4025,Z1110,Z1110⟩,(R (R u100 Z1847 100) u108 108),Z2639⟩,⟨⟨Z548,Z3616,Z548,Z548⟩,⟨Z1297,Z4134,Z1297,Z1297⟩,Z2025,Z2788⟩,⟨⟨(R u71 Z726 71),Z3841,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,(R u110 Z2306 110),Z2894⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3260 u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z988 84),Z3968,(R u84 Z988 84),(R u84 Z988 84)⟩,(R u1 Z1659 1),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z411 65),Z3467,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1150 71),Z4059,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1890,(R u84 Z2677 84)⟩,⟨⟨Z599,Z3686,Z599,Z599⟩,⟨(R Z1347 u59 59),Z4150,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u57 Z2076 57),Z2812⟩,⟨⟨Z778,Z3878,Z778,Z778⟩,Z1490,(R u110 Z2366 110),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3315 u96 96),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1031,Z3986,Z1031,Z1031⟩,(R Z1715 u36 36),(R Z2567 u58 58)⟩,⟨⟨Z453,Z3517,Z453,Z453⟩,⟨(R u57 Z1220 57),Z4079,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1944 70),(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨(R u6 Z638 6),Z3756,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1378,Z4166,Z1378,Z1378⟩,(R u110 Z2150 110),Z2840⟩,⟨⟨(R u65 Z824 65),Z3908,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1526,Z2385,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3167,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z882 84),Z3932,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1553,Z2424⟩,⟨⟨(R u71 Z312 71),Z3372,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z4010,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1784,(R Z2616 u59 59)⟩,⟨⟨Z506,Z3577,Z506,Z506⟩,⟨Z1269,Z4122,Z1269,Z1269⟩,(R u71 Z1993 71),Z2770⟩,⟨⟨(R u7 Z697 7),Z3824,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1429,(R u44 Z2236 44),Z2872⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3242,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z933 84),Z3952,(R u84 Z933 84),(R u84 Z933 84)⟩,(R u32 Z1593 32),(R Z2486 u108 108)⟩,⟨⟨(R u1 Z379 1),Z3415,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4029,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R u100 Z1851 100) u108 108),Z2644⟩,⟨⟨Z570,Z3623,Z570,Z570⟩,⟨(R Z1318 u122 122),Z4138,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u100 Z2042 100),Z2793⟩,⟨⟨(R u71 Z732 71),Z3860,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,Z2315,Z2905⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3292,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z992 84),Z3972,(R u84 Z992 84),(R u84 Z992 84)⟩,(R u65 Z1675 65),Z2537⟩,⟨⟨Z424,Z3472,Z424,Z424⟩,⟨(R u71 Z1156 71),Z4063,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1901 u69 69),(R u100 Z2681 100)⟩,⟨⟨Z610,Z3707,Z610,Z610⟩,⟨Z1353,Z4154,Z1353,Z1353⟩,(R u57 Z2083 57),Z2823⟩,⟨⟨(R Z791 u96 96),Z3882,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1494 32),(R u110 Z2371 110),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3319,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z3994,Z1037,Z1037⟩,Z1724,Z2583⟩,⟨⟨Z463,Z3524,Z463,Z463⟩,⟨(R u57 Z1229 57),Z4083,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1950 70),Z2736⟩,⟨⟨(R u6 Z650 6),Z3762,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1387 32),(R u44 Z2172 44),Z2845⟩,⟨⟨(R u65 Z834 65),Z3912,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1531 u96 96),Z2390,Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3183 u46 46) u58 58),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z3936,Z896,Z896⟩,Z1575,Z2435⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3378,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z4014,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1829 100),(R Z2620 u59 59)⟩,⟨⟨(R Z525 u107 107),Z3589,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1275,(R Z4126 u107 107),Z1275,Z1275⟩,(R u71 Z2000 71),Z2780⟩,⟨⟨(R u7 Z704 7),Z3828,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1451,Z2289,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3246,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z942,(R Z3960 u107 107),Z942,Z942⟩,(R (R u32 Z1612 32) u64 64),(R u57 Z2497 57)⟩,⟨⟨Z391,Z3425,Z391,Z391⟩,⟨(R u7 Z1127 7),Z4049,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1875 u5 5) u53 53),Z2648⟩,⟨⟨(R Z578 u108 108),Z3639,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1322,(R Z4142 u53 53),Z1322,Z1322⟩,(R u100 Z2049 100),Z2800⟩,⟨⟨(R u32 Z745 32),Z3864,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1479 u125 125),(R u110 Z2357 110),Z2909⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3298,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z999 84),Z3976,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u65 Z1682 65),Z2548⟩,⟨⟨Z433,Z3491,Z433,Z433⟩,⟨(R u32 Z1178 32),Z4069,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u6 Z1918 6),(R u100 Z2685 100)⟩,⟨⟨Z619,Z3718,Z619,Z619⟩,⟨Z1369,(R Z4158 u53 53),Z1369,Z1369⟩,(R u121 Z2107 121),(R Z2832 u53 53)⟩,⟨⟨(R u1 Z800 1),Z3886,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1500,(R u110 Z2377 110),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3324,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1045,Z3998,Z1045,Z1045⟩,(R u100 Z1731 100),(R Z2591 u122 122)⟩,⟨⟨Z472,Z3550,Z472,Z472⟩,⟨(R u57 Z1235 57),Z4087,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1965 7),Z2745⟩,⟨⟨(R u70 Z667 70),Z3776,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u84 Z1403 84),(R u44 Z2179 44),Z2850⟩,⟨⟨Z845,(R Z3920 u107 107),Z845,Z845⟩,(R u32 Z1536 32),Z2395,(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u110 Z3204 110),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3942,Z916,Z916⟩,(R Z1581 u96 96),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3385,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4021,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1837 100),Z2632⟩,⟨⟨(R u44 Z531 44),Z3602,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1292 u58 58),(R Z4130 u107 107),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2005,Z2784⟩,⟨⟨(R u71 Z717 71),Z3835,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1455,(R Z2300 u46 46),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3256,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z982 84),Z3964,(R u84 Z982 84),(R u84 Z982 84)⟩,(R u1 Z1647 1),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z403 65),Z3443,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1142 71),Z4055,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1881,(R (R Z2670 u20 20) u36 36)⟩,⟨⟨Z586,Z3661,Z586,Z586⟩,⟨Z1343,Z4146,Z1343,Z1343⟩,(R u57 Z2067 57),Z2804⟩,⟨⟨(R u32 Z758 32),Z3874,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1483 32),(R u110 Z2361 110),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3307,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z1003 84),Z3980,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1693,(R Z2562 u58 58)⟩,⟨⟨Z443,Z3501,Z443,Z443⟩,⟨(R u84 Z1196 84),Z4073,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R u70 Z1935 70),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨(R Z628 u69 69),Z3733,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1373,Z4162,Z1373,Z1373⟩,(R u44 Z2119 44),Z2836⟩,⟨⟨(R u1 Z808 1),Z3902,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1514,(R u110 Z2381 110),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3331,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4002,Z1057,Z1057⟩,Z1746,Z2598⟩,⟨⟨Z481,Z3564,Z481,Z481⟩,⟨(R u121 Z1251 121),Z4114,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1973 7),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3786,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u84 Z1410 84),(R Z2196 u59 59),Z2856⟩,⟨⟨(R Z866 u20 20),Z3924,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u32 Z1540 32),Z2401,(R (R Z3104 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z3118 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z876,(R Z3929 u53 53),Z876,Z876⟩,Z1549,Z2416⟩,⟨⟨(R u71 Z309 71),Z3351,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z4007,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1773 100),Z2607⟩,⟨⟨Z496,Z3572,Z496,Z496⟩,⟨(R u121 Z1260 121),Z4119,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1979,Z2766⟩,⟨⟨(R u7 Z691 7),Z3816,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u84 Z1421 84),(R u44 Z2230 44),Z2866⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3234 u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z928 84),Z3949,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1586,(R u110 Z2476 110)⟩,⟨⟨(R u1 Z373 1),Z3403,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z4026,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1848 100),Z2641⟩,⟨⟨Z556,Z3619,Z556,Z556⟩,⟨Z1309,(R Z4135 u53 53),Z1309,Z1309⟩,(R Z2033 u36 36),Z2790⟩,⟨⟨(R u71 Z727 71),Z3854,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1465,(R u110 Z2307 110),Z2896⟩⟩,⟨⟨⟨Z141,(R Z3261 u125 125),Z141,Z141⟩,⟨(R u84 Z989 84),(R Z3969 u53 53),(R u84 Z989 84),(R u84 Z989 84)⟩,Z1661,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z412 65),Z3469,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1152 71),Z4060,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1892,Z2678⟩,⟨⟨(R Z601 u5 5),Z3689,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1348 u59 59),Z4151,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2078 57),Z2813⟩,⟨⟨(R Z786 u96 96),Z3879,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1491,(R u110 Z2367 110),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3316 u96 96),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1032,Z3987,Z1032,Z1032⟩,(R u100 Z1720 100),Z2570⟩,⟨⟨Z457,Z3519,Z457,Z457⟩,⟨(R u57 Z1223 57),(R Z4080 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u110 (R u70 Z1946 70) 110),Z2729⟩,⟨⟨(R u6 Z641 6),Z3757,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1379,Z4167,Z1379,Z1379⟩,(R u110 Z2161 110),Z2841⟩,⟨⟨(R u65 Z826 65),Z3909,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1528 u96 96),Z2386,(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z884 84),Z3933,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1571,(R Z2430 u107 107)⟩,⟨⟨(R u71 Z313 71),Z3373,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4011,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1798 u107 107),Z2617⟩,⟨⟨Z512,Z3578,Z512,Z512⟩,⟨Z1270,(R Z4123 u107 107),Z1270,Z1270⟩,(R u71 Z1994 71),Z2771⟩,⟨⟨(R u7 Z700 7),Z3825,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,(R u44 Z2239 44),Z2875⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3243,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z935,Z3957,Z935,Z935⟩,(R (R u32 Z1609 32) u64 64),Z2488⟩,⟨⟨(R u1 Z383 1),Z3417,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1122 7),Z4030,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,Z2645⟩,⟨⟨(R Z575 u108 108),Z3627,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1319 u122 122),Z4139,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u100 Z2043 100),Z2794⟩,⟨⟨Z735,Z3861,Z735,Z735⟩,(R Z1476 u125 125),Z2317,Z2906⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3293,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z994 84),Z3973,(R u84 Z994 84),(R u84 Z994 84)⟩,(R u65 Z1676 65),Z2541⟩,⟨⟨Z427,Z3481,Z427,Z427⟩,⟨Z1158,Z4066,Z1158,Z1158⟩,Z1905,(R u84 Z2682 84)⟩,⟨⟨Z612,Z3708,Z612,Z612⟩,⟨Z1354,Z4155,Z1354,Z1354⟩,(R u121 Z2096 121),Z2824⟩,⟨⟨Z792,Z3883,Z792,Z792⟩,(R u32 Z1496 32),(R u110 Z2372 110),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3320,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1039,(R Z3995 u107 107),Z1039,Z1039⟩,Z1725,Z2586⟩,⟨⟨Z466,Z3545,Z466,Z466⟩,⟨(R u57 Z1231 57),Z4084,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u110 (R u70 Z1951 70) 110),Z2738⟩,⟨⟨(R Z656 u46 46),Z3763,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u32 Z1388 32),(R u44 Z2174 44),Z2846⟩,⟨⟨(R u65 Z835 65),Z3917,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1533 u96 96),Z2392,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z3937,Z898,Z898⟩,Z1576,(R u44 Z2440 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3380,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4016,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1831 100),Z2625⟩,⟨⟨(R Z526 u107 107),Z3591,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1277,(R (R Z4127 u53 53) u107 107),Z1277,Z1277⟩,(R u71 Z2002 71),Z2781⟩,⟨⟨(R u7 Z706 7),Z3829,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1452,(R Z2297 u46 46),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3247,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,Z3961,Z950,Z950⟩,(R (R u32 Z1613 32) u64 64),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z396 65),Z3427,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),Z4052,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1876 u5 5) u53 53),Z2649⟩,⟨⟨(R Z579 u108 108),Z3641,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1324,Z4143,Z1324,Z1324⟩,(R u100 Z2054 100),Z2801⟩,⟨⟨(R u32 Z749 32),Z3866,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1480 u125 125),(R u110 Z2358 110),Z2910⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3301,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z1000 84),Z3977,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u65 Z1684 65),Z2551⟩,⟨⟨Z437,Z3495,Z437,Z437⟩,⟨(R Z1186 u20 20),Z4070,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u6 Z1921 6),(R u84 Z2686 84)⟩,⟨⟨Z622,Z3719,Z622,Z622⟩,⟨Z1370,(R Z4159 u53 53),Z1370,Z1370⟩,(R u121 Z2109 121),Z2833⟩,⟨⟨(R u1 Z802 1),Z3895,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1506,(R u110 Z2378 110),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3325,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1048,Z3999,Z1048,Z1048⟩,(R u100 Z1733 100),(R Z2592 u122 122)⟩,⟨⟨Z473,Z3553,Z473,Z473⟩,⟨Z1237,Z4088,Z1237,Z1237⟩,(R u7 Z1967 7),(R Z2747 u125 125)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3778,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1404,Z2181,Z2853⟩,⟨⟨Z852,Z3921,Z852,Z852⟩,(R u32 Z1537 32),Z2396,(R (R Z3101 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3206 u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z919 u20 20),Z3943,(R Z919 u20 20),(R Z919 u20 20)⟩,(R Z1582 u96 96),(R u110 Z2464 110)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3386,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),(R Z4022 u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1838 100),Z2633⟩,⟨⟨(R u44 Z534 44),Z3613,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R Z1293 u58 58),(R Z4131 u107 107),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2011,Z2785⟩,⟨⟨(R u71 Z720 71),Z3837,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,(R Z2301 u46 46),Z2889⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3257,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z983 84),Z3965,(R u84 Z983 84),(R u84 Z983 84)⟩,(R u1 Z1649 1),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z405 65),Z3445,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),Z4056,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1884,Z2674⟩,⟨⟨Z587,Z3665,Z587,Z587⟩,⟨(R Z1344 u59 59),Z4147,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u57 Z2070 57),Z2805⟩,⟨⟨Z761,Z3875,Z761,Z761⟩,(R u32 Z1485 32),(R u110 Z2362 110),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3312 u96 96),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z3983,Z1004,Z1004⟩,Z1699,(R Z2563 u58 58)⟩,⟨⟨Z448,Z3503,Z448,Z448⟩,⟨(R u84 Z1202 84),Z4074,(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R u70 Z1938 70),(R u100 Z2690 100)⟩,⟨⟨(R Z631 u69 69),Z3735,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1374,Z4163,Z1374,Z1374⟩,(R u44 Z2121 44),Z2837⟩,⟨⟨(R u1 Z809 1),Z3903,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1516,Z2382,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3333,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z4003,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1758,Z2600⟩,⟨⟨Z484,Z3566,Z484,Z484⟩,⟨(R u121 Z1252 121),Z4115,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1974 7),(R Z2752 u125 125)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3787,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1411,(R u44 Z2224 44),Z2857⟩,⟨⟨(R Z868 u20 20),Z3925,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u32 Z1541 32),Z2404,(R u57 Z3106 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
