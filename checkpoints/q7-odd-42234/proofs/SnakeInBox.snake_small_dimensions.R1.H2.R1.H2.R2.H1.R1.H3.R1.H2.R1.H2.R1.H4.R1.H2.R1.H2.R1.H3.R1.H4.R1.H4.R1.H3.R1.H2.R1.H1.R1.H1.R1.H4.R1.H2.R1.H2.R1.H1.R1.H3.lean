import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2476676 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3293515) (lf 548869) (lf 548869)) (node (lf 100616656707747) (lf 138553095848026) (lf 100616656707747) (lf 100616656707747)) (lf 4765294659) (lf 15638241477)) (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (lf 15906218149) (lf 936859236700815496) (lf 68726792478821)) (node (node (lf 7896026205551422750854) (lf 15435874311) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772796967) (lf 14027432137) (lf 16712007864)) (node (node (lf 10805829787) (lf 136350717116456) (lf 10805829787) (lf 10805829787)) (lf 4094124077) (lf 68725718605853) (lf 3277083))) (node (node (node (lf 73733) (lf 3277151) (lf 73733) (lf 73733)) (node (lf 89464347826477860678565896) (lf 139654889193596) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042054213) (lf 131407143297191)) (node (node (lf 1450129) (lf 11275378728) (lf 1450129) (lf 1450129)) (lf 12819243183) (lf 129207314800843) (lf 139104127590573)) (node (node (lf 1269787) (lf 12214255633) (lf 1269787) (lf 1269787)) (lf 31339772813337) (lf 6241820693) (lf 1720444884026638398)) (node (node (lf 10805813401) (lf 109963377180726) (lf 10805813401) (lf 10805813401)) (lf 103916399665325) (lf 69825364451407) (lf 3309863))) (node (node (node (lf 1122313) (lf 3441003) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 56630687899719) (lf 8121032777)) (node (node (lf 29138736029715) (lf 15301910628) (lf 29138736029715) (lf 29138736029715)) (lf 401449) (lf 14832738507) (lf 69826438324327)) (node (node (lf 981871590655615122) (lf 15704342545) (lf 981871590655615122) (lf 981871590655615122)) (lf 94300641405253634983526424) (lf 5839167561) (lf 3293443)) (node (node (lf 29139809902627) (lf 128655343566906) (lf 29139809902627) (lf 29139809902627)) (lf 4228309023) (lf 140202699612375) (lf 3473717))) (node (node (node (lf 1286289) (lf 3473779) (lf 1286289) (lf 1286289)) (lf 3020251173) (lf 8486430125394151096454) (lf 1117020815994978472)) (node (node (lf 47832447049751) (lf 12080021511) (lf 47832447049751) (lf 47832447049751)) (lf 33538661834789) (lf 7449862223) (lf 1144045712696787118)) (node (node (lf 12684894365) (lf 125354526933016) (lf 12684894365) (lf 12684894365)) (lf 33539064487979) (lf 12765570287955625000986) (lf 3326221)) (node (node (lf 125906229469349) (lf 15435874388) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833759) (lf 1876163) (lf 3408193)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244369) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875314855) (lf 136354743648356) (lf 127005875314855) (lf 127005875314855)) (lf 5570617411) (lf 128108474179749)) (node (node (lf 1433735) (lf 3441023) (lf 1433735) (lf 1433735)) (lf 3288719403) (lf 1044949476249731208) (lf 68726792478765)) (node (node (lf 2214797333) (lf 16643981319) (lf 2214797333) (lf 2214797333)) (lf 11437260579666835947542) (lf 5704933443) (lf 208915598770236)) (node (node (lf 12819095707) (lf 102266661453876) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 14832853197) (lf 3211553))) (node (node (node (lf 1122437) (lf 3375461) (lf 1122437) (lf 1122437)) (lf 128105521160359) (lf 112713432342723) (lf 66527500755045)) (node (node (lf 1812111379) (lf 12214902838) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 1053962173398212802) (lf 1135037413930401964)) (node (node (lf 50031738724379) (lf 13422362641) (lf 50031738724379) (lf 50031738724379)) (lf 8120639543) (lf 5839151175) (lf 140203773386943)) (node (node (lf 2885984291) (lf 125356540198966) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 12913148743045081579550) (lf 3424553))) (node (node (node (lf 110512261243017) (lf 3211631) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 98531217785703672605851654) (lf 128108608659657)) (node (node (lf 46732801187861) (lf 15704563818) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 14832738501) (lf 69826438324271)) (node (node (lf 6241361947) (lf 16912449553) (lf 6241361947) (lf 6241361947)) (lf 101717107875993) (lf 5839069209) (lf 3449251)) (node (node (lf 29140078370853) (lf 13422461000) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 140202699579599) (lf 3424567))) (node (node (node (lf 1417349) (lf 3408249) (lf 1417349) (lf 1417349)) (lf 4094042157) (lf 5436416071) (lf 1630362445917274154)) (node (node (lf 118207768879251) (lf 12482723847) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608782356) (lf 13893198023) (lf 7315726385)) (node (node (lf 8117414157133615939732) (lf 138548666662936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051482) (lf 121510733373595) (lf 3260687)) (node (node (lf 8412526040113556504708) (lf 17046683732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019321196232862) (lf 1892515) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 136354877866086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1614019) (lf 1612349146718330918)) (node (node (lf 1695919) (lf 57349) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 58829979607107) (lf 8389501005)) (node (node (lf 101715631349911) (lf 17046683655) (lf 101715631349911) (lf 101715631349911)) (lf 104465954168998) (lf 5839151123) (lf 16980353213)) (node (node (lf 14966841503) (lf 119858847760436) (lf 14966841503) (lf 14966841503)) (lf 4094074925) (lf 139103053766813) (lf 3178789))) (node (node (node (lf 73735) (lf 3539301) (lf 73735) (lf 73735)) (lf 128105521225897) (lf 918844288368394372) (lf 7047274569)) (node (node (lf 3422773267) (lf 13422862408) (lf 3422773267) (lf 3422773267)) (lf 8781505959783715651750) (lf 7315497035) (lf 8523735147)) (node (node (lf 10404368998033204142098) (lf 14362001425) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639449) (lf 52232641470535) (lf 2072825)) (node (node (lf 3422904355) (lf 138550679928886) (lf 3422904355) (lf 3422904355)) (lf 1135011022429847708) (lf 17114587355) (lf 3195179))) (node (node (node (lf 237585) (lf 3408241) (lf 237585) (lf 237585)) (lf 129205167038635) (lf 127007083520195) (lf 136904835899593)) (node (node (lf 99516339658901) (lf 16912523388) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 1695823) (lf 140203773485287)) (node (node (lf 6241361941) (lf 92369177608216) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 8120868889) (lf 3178761)) (node (node (lf 88253503491431971867082756) (lf 126457259802696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672799) (lf 14966988961) (lf 3359035))) (node (node (node (lf 1679533) (lf 3539321) (lf 1679533) (lf 1679533)) (lf 7315365933) (lf 128106595147973) (lf 131407411765419)) (node (node (lf 100615985488019) (lf 688135) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447573) (lf 16040714439) (lf 1657385143260282928)) (node (node (lf 4228128799) (lf 102265856147496) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 999920078253801626) (lf 3227925)) (node (node (lf 56628540153895) (lf 128657222615126) (lf 56628540153895) (lf 56628540153895)) (lf 4228259873) (lf 1876069) (lf 3162439)))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 138554169589866) (lf 26940786663461) (lf 26940786663461)) (lf 1613893) (lf 15638257863)) (node (node (lf 401425) (lf 1187973) (lf 401425) (lf 401425)) (lf 7449468967) (lf 120410416455883) (lf 139104127639781)) (node (node (lf 828750302635278484) (lf 11274616849) (lf 828750302635278484) (lf 828750302635278484)) (lf 104465886920854) (lf 51132995625029) (lf 210015244632158)) (node (node (lf 2214846489) (lf 136351522422836) (lf 2214846489) (lf 2214846489)) (lf 8389107741) (lf 1826911) (lf 3326245))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (lf 8560118005452542083208) (lf 1026932878649892996) (lf 8121032805)) (node (node (lf 10403094675) (lf 14362386518) (lf 10403094675) (lf 10403094675)) (lf 401455) (lf 6241755205) (lf 7449927759)) (node (node (lf 120407194820755) (lf 15301640209) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 14899929238) (lf 3195139)) (node (node (lf 11476983971) (lf 117660227125306) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 14967038111) (lf 3277107))) (node (node (node (lf 368669) (lf 3539313) (lf 368669) (lf 368669)) (lf 837765199746654370) (lf 118211393151171) (lf 1117020816129425608)) (node (node (lf 1237015) (lf 10200743943) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 7449747535) (lf 140203773452463)) (node (node (lf 10537361557) (lf 109961363914776) (lf 10537361557) (lf 10537361557)) (lf 1116994424628641944) (lf 52233044189211) (lf 3195149)) (node (node (lf 125905424130211) (lf 139651399532616) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866551) (lf 1712289) (lf 3277117))) (node (node (node (lf 647185) (lf 3391869) (lf 647185) (lf 647185)) (lf 15906218155) (lf 128107132035269) (lf 7315742821)) (node (node (lf 6715326495144419672198) (lf 14630469639) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101167217803412) (lf 5436465225) (lf 24830951474)) (node (node (lf 6375596059) (lf 119858042454056) (lf 6375596059) (lf 6375596059)) (lf 103366643761306) (lf 51133398294605) (lf 3424537)) (node (node (lf 88858040197222780681601030) (lf 125358956118106) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1441185969646010400) (lf 1603338648727093284) (lf 3342663))))) (node (node (node (node (node (lf 286727) (lf 3342667) (lf 286727) (lf 286727)) (node (lf 127004935774371) (lf 139652607492186) (lf 127004935774371) (lf 127004935774371)) (lf 5033730115) (lf 15638241445)) (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (lf 15906349229) (lf 8560226109437932765320) (lf 59930565189709)) (node (node (lf 1253401) (lf 15436144742) (lf 1253401) (lf 1253401)) (lf 34638441930791) (lf 941365585509941392) (lf 2072701)) (node (node (lf 10805829783) (lf 138549740404776) (lf 10805829783) (lf 10805829783)) (lf 4094124061) (lf 68725718556749) (lf 3522845))) (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (lf 92919941079177) (lf 55531042086981) (lf 1071984270166769830)) (node (node (lf 1712273) (lf 12080021509) (lf 1712273) (lf 1712273)) (lf 16040468655) (lf 129207314768067) (lf 1135037413930598604)) (node (node (lf 32437673631771) (lf 12215001142) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136309) (lf 5704818709) (lf 1720444884026638398)) (node (node (lf 725166411895472272) (lf 12214501430) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399665309) (lf 69825364451359) (lf 3326247))) (node (node (node (lf 40134926082057) (lf 3457387) (lf 40134926082057) (lf 40134926082057)) (lf 58827831894059) (lf 56630687883331) (lf 8121032745)) (node (node (lf 46731190509587) (lf 15435874309) (lf 46731190509587) (lf 46731190509587)) (lf 97318524526761) (lf 15906480331) (lf 61030076833871)) (node (node (lf 1286173) (lf 15704662122) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 8120885333) (lf 3326211)) (node (node (lf 55528088969251) (lf 136351925076026) (lf 55528088969251) (lf 55528088969251)) (lf 8523341879) (lf 122610245099679) (lf 3522869))) (node (node (node (lf 1417361) (lf 3539315) (lf 1417361) (lf 1417361)) (lf 4094009387) (lf 8486466157489704943750) (lf 1925227)) (node (node (lf 84023517438318590189256710) (lf 12080701492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661834773) (lf 14027448523) (lf 1144045712428351662)) (node (node (lf 12684861589) (lf 126454038577176) (lf 12684861589) (lf 12684861589)) (lf 34638576115755) (lf 12765561280206010400794) (lf 3162383)) (node (node (lf 125906229502117) (lf 15704342612) (lf 125906229502117) (lf 125906229502117)) (lf 860289795624386718) (lf 1876131) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 138553766936676) (lf 100617059360931) (lf 100617059360931)) (lf 11880072519325024026691) (lf 1062977070777794724)) (node (node (lf 1695879) (lf 3473791) (lf 1695879) (lf 1695879)) (lf 3288719399) (lf 1663051) (lf 8389501029)) (node (node (lf 84626873552489231146975240) (lf 16644104312) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11437233557518980268054) (lf 5704933395) (lf 208915598639164)) (node (node (lf 14966579355) (lf 109963242962996) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 16980353243) (lf 3244321))) (node (node (node (lf 1220741) (lf 3391845) (lf 1220741) (lf 1220741)) (lf 128104447402121) (lf 125907571876035) (lf 57731273498697)) (node (node (lf 3422724115) (lf 12482723845) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 1679437) (lf 1135037413527748780)) (node (node (lf 50031738740763) (lf 13422960712) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136297) (lf 5839151127) (lf 140203706269886)) (node (node (lf 3422855203) (lf 126456051843126) (lf 3422855203) (lf 3422855203)) (lf 139100905971885) (lf 12913288357382309134366) (lf 3457321))) (node (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102816082665643) (lf 98531217821735768226848774) (lf 136904835915977)) (node (node (lf 83418980732527781374738436) (lf 16643981317) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 15906480325) (lf 69826438291535)) (node (node (lf 4093911069) (lf 16912621692) (lf 4093911069) (lf 4093911069)) (lf 136901614297257) (lf 8120885273) (lf 3482023)) (node (node (lf 55528357437477) (lf 117661166649416) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 140202699579551) (lf 3473719))) (node (node (node (lf 1679493) (lf 3424633) (lf 1679493) (lf 1679493)) (lf 7315267629) (lf 5436416069) (lf 1630363545428901930)) (node (node (lf 100615985504407) (lf 12483354682) (lf 100615985504407) (lf 100615985504407)) (lf 11363446580124630417428) (lf 14966972619) (lf 1657385143260479568)) (node (node (lf 1302559) (lf 139648178307096) (lf 1302559) (lf 1302559)) (lf 11584834534455803985946) (lf 122610245001371) (lf 3293455)) (node (node (lf 1368103) (lf 119861129461846) (lf 1368103) (lf 1368103)) (lf 1144019320927797406) (lf 1925315) (lf 3391811)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 138553901154406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13624729795) (lf 1612345848116068390)) (node (node (lf 927837191354318982) (lf 1089543) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243499) (lf 12175256455500821782594) (lf 8389500973)) (node (node (lf 101715094462601) (lf 17046757502) (lf 101715094462601) (lf 101715094462601)) (lf 104465954168982) (lf 6107586627) (lf 139104060407996)) (node (node (lf 8191210140627843104918) (lf 125356405981236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074909) (lf 16980353229) (lf 3195173))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (lf 6789194545579406164104) (lf 8412634141899923931268) (lf 7047274537)) (node (node (lf 5570256915) (lf 688133) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 5436448837) (lf 7449960527)) (node (node (lf 120407194837147) (lf 14362484822) (lf 120407194837147) (lf 120407194837147)) (lf 8120639541) (lf 12617996332616565440534) (lf 17047716088)) (node (node (lf 11208532131) (lf 139650191573046) (lf 11208532131) (lf 11208532131)) (lf 1135011022027194524) (lf 14967070879) (lf 3244331))) (node (node (node (lf 368657) (lf 3441009) (lf 368657) (lf 368657)) (lf 102816082649251) (lf 118211393167559) (lf 136904835899561)) (node (node (lf 702645114753925252) (lf 17046683653) (lf 702645114753925252) (lf 702645114753925252)) (lf 3691405347) (lf 5436465227) (lf 140203773485263)) (node (node (lf 6241624093) (lf 98966247473176) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 8120770585) (lf 3211529)) (node (node (lf 88255274378863047984037892) (lf 128656283091016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96114251522628260181950494) (lf 1826977) (lf 3391803))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686315) (lf 110514274869385) (lf 15772246187)) (node (node (lf 118208171532435) (lf 1106004) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 16040845519) (lf 1657385142991847472)) (node (node (lf 6375612447) (lf 109962437656616) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 120960977551514) (lf 3277077)) (node (node (lf 56628003266595) (lf 136353804124246) (lf 56628003266595) (lf 56628003266595)) (lf 4094107697) (lf 57731139018789) (lf 3211591)))) (node (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 31339370061863) (lf 139653681234026) (lf 31339370061863) (lf 31339370061863)) (lf 55530505150531) (lf 15638257831)) (node (node (lf 663569) (lf 10200743941) (lf 663569) (lf 663569)) (lf 7449600047) (lf 120410282221763) (lf 139104127639757)) (node (node (lf 828746454143238280) (lf 11275477032) (lf 828746454143238280) (lf 828746454143238280)) (lf 1515577) (lf 51132995624981) (lf 210015244632126)) (node (node (lf 2214830105) (lf 138550545711156) (lf 2214830105) (lf 2214830105)) (lf 68723570810925) (lf 52232909938767) (lf 3162407))) (node (node (node (lf 1237127) (lf 3539303) (lf 1237127) (lf 1237127)) (lf 8560118009301034123400) (lf 1630279) (lf 7047258185)) (node (node (lf 10403111059) (lf 14630469637) (lf 10403111059) (lf 10403111059)) (lf 3288703017) (lf 7315497029) (lf 7449927727)) (node (node (lf 120409073901723) (lf 15302008932) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 14430027926) (lf 3219847)) (node (node (lf 1368227) (lf 119859250413626) (lf 1368227) (lf 1368227)) (lf 4228341791) (lf 17114587343) (lf 3375413))) (node (node (node (lf 630813) (lf 3359091) (lf 630813) (lf 630813)) (lf 1053937981860438178) (lf 127008023044291) (lf 1117020816129425576)) (node (node (lf 30238650343447) (lf 10201653272) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 5302214727) (lf 1144045712696983758)) (node (node (lf 12684861595) (lf 10201235480) (lf 12684861595) (lf 12684861595)) (lf 1116994424494424216) (lf 51133398278171) (lf 3244301)) (node (node (lf 99517413499043) (lf 14362001492) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866543) (lf 122060556337312) (lf 3162431))) (node (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (lf 11879686309) (lf 128106595131529) (lf 8389501035)) (node (node (lf 7895918115861830975622) (lf 14630838362) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366241058964) (lf 5436448841) (lf 2039929)) (node (node (lf 6375596055) (lf 125355600674856) (lf 6375596055) (lf 6375596055)) (lf 104466155389082) (lf 68725718605909) (lf 3162395)) (node (node (lf 88859811084653856798556166) (lf 126458467762266) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1441185969645944864) (lf 1603340847750348836) (lf 3162443))))) (node (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 126459138850916) (lf 100617059377319) (lf 100617059377319)) (lf 5570601027) (lf 130307766132933)) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (lf 8707709976289488486564) (lf 1044945627757707400) (lf 59930565189677)) (node (node (lf 18143619768341) (lf 15704342535) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680295) (lf 5839167571) (lf 68726792364093)) (node (node (lf 12819112095) (lf 139649252048936) (lf 12819112095) (lf 12819112095)) (lf 8389107771) (lf 68725718556701) (lf 3522847))) (node (node (node (lf 303109) (lf 3342687) (lf 303109) (lf 303109)) (lf 128104447402149) (lf 97926090784102505085681668) (lf 1908841)) (node (node (lf 1204243) (lf 12080685108) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 981897982156300482) (lf 1135037413930598572)) (node (node (lf 50029859676187) (lf 12482723857) (lf 50029859676187) (lf 50029859676187)) (lf 3825655849) (lf 12544200348022960848916) (lf 17114718399)) (node (node (lf 1335331) (lf 117659958689846) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 69825364418639) (lf 3375401))) (node (node (node (lf 79791760533807327459983364) (lf 3506539) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 58827831861283) (lf 56630687948871) (lf 7047028777)) (node (node (lf 46732801122323) (lf 15436128358) (lf 46732801122323) (lf 46732801122323)) (lf 97318457409680) (lf 14027432133) (lf 61030076833839)) (node (node (lf 2214830107) (lf 16643981329) (lf 2214830107) (lf 2214830107)) (lf 101717107974297) (lf 5839167513) (lf 3350935)) (node (node (lf 55528357404707) (lf 138550948364346) (lf 55528357404707) (lf 55528357404707)) (lf 8523341871) (lf 140202699612367) (lf 3359031))) (node (node (node (lf 1679505) (lf 3252619) (lf 1679505) (lf 1679505)) (lf 7315234859) (lf 1646665) (lf 1630363545496281162)) (node (node (lf 84023517546408279781031942) (lf 12214255623) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 29140480991253) (lf 14027448519) (lf 7449976913)) (node (node (lf 14832345237) (lf 128653061865496) (lf 14832345237) (lf 14832345237)) (lf 32439015923739) (lf 12765570287405265141786) (lf 3211535)) (node (node (lf 6641602578041397330052) (lf 16643981396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019321196298414) (lf 1925351) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 139653278580836) (lf 127005875298467) (lf 127005875298467)) (lf 13356277955) (lf 1892455)) (node (node (lf 1433759) (lf 3506559) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 58829979623499) (lf 7315693645)) (node (node (lf 88520954929301) (lf 16912449543) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579666835849238) (lf 6107619411) (lf 1711436585126035516)) (node (node (lf 12819095703) (lf 12080283700) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 14832853149) (lf 3277089))) (node (node (node (lf 1351813) (lf 3424613) (lf 1351813) (lf 1351813)) (lf 101716168319113) (lf 125907840311491) (lf 57731273498665)) (node (node (lf 1812127763) (lf 12483338298) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 5167996997) (lf 1957999)) (node (node (lf 50031738707987) (lf 688145) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136281) (lf 6376054855) (lf 2089213)) (node (node (lf 2886000675) (lf 128655075131446) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 14967070935) (lf 3522857))) (node (node (node (lf 7379382255801213173892) (lf 3342703) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204361732267) (lf 113812943986883) (lf 136904835915945)) (node (node (lf 99516071190675) (lf 16644087928) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 15906611405) (lf 69826438291503)) (node (node (lf 6241394717) (lf 17046683665) (lf 6241394717) (lf 6241394717)) (lf 136901614297241) (lf 8120868937) (lf 3547567)) (node (node (lf 55528894308389) (lf 119860189937736) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 1827037) (lf 3522871))) (node (node (node (lf 1417373) (lf 3449251) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 44535120437257) (lf 16040943819)) (node (node (lf 118208171548823) (lf 13422362631) (lf 118208171548823) (lf 118208171548823)) (lf 11363464594523139899412) (lf 16040714443) (lf 1657385143260479536)) (node (node (lf 2214846491) (lf 98967321215016) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 122060556427466) (lf 3326223)) (node (node (lf 56627600613411) (lf 125358687682646) (lf 56627600613411) (lf 56627600613411)) (lf 4228358193) (lf 1925283) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 139653412798566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1630403) (lf 13208364209916567142438)) (node (node (lf 139273) (lf 1106053) (lf 139273) (lf 139273)) (lf 7449468971) (lf 12175328513094859710530) (lf 68726792429645)) (node (node (lf 101715631349909) (lf 10200743953) (lf 101715631349909) (lf 101715631349909)) (lf 101167352037526) (lf 6107586579) (lf 2089087)) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (lf 8389107765) (lf 16980353181) (lf 3227941))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (lf 8560118009301034123428) (lf 1026930679425286276) (lf 66527500754985)) (node (node (lf 82814444134824463330082835) (lf 1089620) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719401) (lf 6241787981) (lf 7449960495)) (node (node (lf 120407060603027) (lf 14630469649) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119913) (lf 122609976533143) (lf 3162371)) (node (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 14967038159) (lf 3260715))) (node (node (node (lf 630801) (lf 3457393) (lf 630801) (lf 630801)) (lf 129205167055019) (lf 127007486189767) (lf 128108474212521)) (node (node (lf 810733704834072708) (lf 17046741118) (lf 810733704834072708) (lf 810733704834072708)) (lf 3691405331) (lf 5436465223) (lf 140203773485231)) (node (node (lf 85837127663781805736280084) (lf 100065759117336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614182553) (lf 1794139) (lf 3227913)) (node (node (lf 88255274414894044026257412) (lf 136352864600136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105015911309487) (lf 1810641) (lf 3440955))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (lf 11611234469) (lf 128107132035271) (lf 1071986469458493610)) (node (node (lf 118209782145171) (lf 14362001415) (lf 118209782145171) (lf 118209782145171)) (lf 103366442524836) (lf 8781650092566125297862) (lf 1657384043480219696)) (node (node (lf 2080595991) (lf 11274977320) (lf 2080595991) (lf 2080595991)) (lf 104466222637226) (lf 122060489179290) (lf 3227927)) (node (node (lf 56628540137507) (lf 138552827412566) (lf 56628540137507) (lf 56628540137507)) (lf 3825606689) (lf 1603340847951945796) (lf 3227975)))) (node (node (node (node (lf 873787397950718084) (lf 3490139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 138555109113976) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55531042021443) (lf 16040911047)) (node (node (lf 1187977) (lf 10201636888) (lf 1187977) (lf 1187977)) (lf 11879702699) (lf 129207314784459) (lf 139104127639725)) (node (node (lf 828750302635278472) (lf 12080021521) (lf 828750302635278472) (lf 828750302635278472)) (lf 3825655861) (lf 46734814781461) (lf 210015244501054)) (node (node (lf 10625473221738958618640) (lf 139650057355316) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570810909) (lf 69825364451415) (lf 3211559))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (lf 8560118009301034107016) (lf 56629748359235) (lf 7047258153)) (node (node (lf 84672462880915) (lf 14630821978) (lf 84672462880915) (lf 84672462880915)) (lf 3288703017) (lf 7315628109) (lf 8523735119)) (node (node (lf 120409073868947) (lf 15435874321) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 122060220711062) (lf 3227907)) (node (node (lf 1400995) (lf 125356808634426) (lf 1400995) (lf 1400995)) (lf 8523341883) (lf 17114587295) (lf 3391797))) (node (node (node (lf 630829) (lf 3391859) (lf 630829) (lf 630829)) (lf 1417261) (lf 127008023109831) (lf 1049465172316979368)) (node (node (lf 47832447000599) (lf 11274616839) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 6375989323) (lf 1144045712696983726)) (node (node (lf 14832345243) (lf 117657945423896) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 50033349713947) (lf 3260685)) (node (node (lf 125906229436579) (lf 14630469716) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866527) (lf 1892581) (lf 3350935))) (node (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (lf 12685025453) (lf 128107132035209) (lf 7315742797)) (node (node (lf 7896026202252887867526) (lf 15301640199) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 846777897163456660) (lf 12396576851988690042896) (lf 206716307046456)) (node (node (lf 6375858207) (lf 126455112319016) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 51133398294557) (lf 3195163)) (node (node (lf 88859811120685952352403462) (lf 128657491050586) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1441185969377509408) (lf 13134568226422339960868) (lf 3195211))))) (node (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 128658162139236) (lf 127005338443943) (lf 127005338443943)) (lf 5033746499) (lf 130307766132901)) (node (node (lf 1302663) (lf 3408255) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 1044949476249747592) (lf 68726792478797)) (node (node (lf 2214797335) (lf 15704580202) (lf 2214797335) (lf 2214797335)) (lf 11437260579666835947558) (lf 6107603027) (lf 208915598770268)) (node (node (lf 10671579287) (lf 100067638165556) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 12839352759550854397980) (lf 3178785))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (lf 101716168335497) (lf 97926681079912863791333380) (lf 7047274597)) (node (node (lf 1543675923) (lf 12214255621) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 1053955576194228418) (lf 1067481769849749676)) (node (node (lf 32437539397651) (lf 12483436602) (lf 32437539397651) (lf 32437539397651)) (lf 3825655833) (lf 1761367) (lf 17114587327)) (node (node (lf 2617548835) (lf 119858981978166) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 69825364418591) (lf 3408169))) (node (node (node (lf 79791760605864921497911300) (lf 3162479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994520702001000833058) (lf 98530627489893313900199942) (lf 136904835916005)) (node (node (lf 46732801155093) (lf 15704342533) (lf 46732801155093) (lf 46732801155093)) (lf 97318323159184) (lf 15906513101) (lf 69826438324303)) (node (node (lf 1946378261) (lf 16644186232) (lf 1946378261) (lf 1946378261)) (lf 136901614297269) (lf 8120885321) (lf 3416479)) (node (node (lf 55528894275619) (lf 139650460008506) (lf 55528894275619) (lf 55528894275619)) (lf 8523341855) (lf 140202699612319) (lf 3408183))) (node (node (node (lf 1286277) (lf 3375481) (lf 1286277) (lf 1286277)) (lf 3288703013) (lf 44535120453701) (lf 1630363545496281130)) (node (node (lf 100615582834835) (lf 12214919222) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608782372) (lf 16040730831) (lf 7449976881)) (node (node (lf 14832607389) (lf 136349643374616) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051498) (lf 122610379350171) (lf 3244303)) (node (node (lf 8412490009117514285188) (lf 16912449620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019321196298398) (lf 1892547) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 128658296356966) (lf 127005875364007) (lf 127005875364007)) (lf 13624713411) (lf 1612349146718330950)) (node (node (lf 1695903) (lf 3539327) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 58829979639883) (lf 7315693613)) (node (node (lf 101715094462613) (lf 16912539772) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091751) (lf 5839151171) (lf 16980484285)) (node (node (lf 14966579351) (lf 117659824472116) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 139103053766861) (lf 3293473))) (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (lf 128104447385737) (lf 125907840344261) (lf 8121032807)) (node (node (lf 5570224147) (lf 13422362629) (lf 5570224147) (lf 5570224147)) (lf 16040583343) (lf 6241755211) (lf 7449960551)) (node (node (lf 10404224882845128286226) (lf 1187924) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639465) (lf 5839052823) (lf 2089209)) (node (node (lf 3422871587) (lf 136351656640566) (lf 3422871587) (lf 3422871587)) (lf 851282596235411612) (lf 14967070927) (lf 3162411))) (node (node (node (lf 7379454313395251101828) (lf 3375473) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102815948431523) (lf 118210990497987) (lf 128108608430249)) (node (node (lf 99516339626131) (lf 16912449541) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 8707854109071898132676) (lf 110621361574202983892762670)) (node (node (lf 4093878293) (lf 17046839422) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 5704851481) (lf 3383707)) (node (node (lf 55528894341157) (lf 125357748158536) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 1827025) (lf 3178809))) (node (node (node (lf 1679517) (lf 3473785) (lf 1679517) (lf 1679517)) (lf 7315234853) (lf 5436416009) (lf 16040943787)) (node (node (lf 118209782161559) (lf 13422878792) (lf 118209782161559) (lf 118209782161559)) (lf 11363464596172608667668) (lf 14966972615) (lf 13577299093589848621104)) (node (node (lf 2214846487) (lf 100066832859176) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 122060556427418) (lf 3522835)) (node (node (lf 56628003282983) (lf 126458199326806) (lf 56628003282983) (lf 56628003282983)) (lf 4228325425) (lf 1053968771944300706) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 136355146301546) (lf 1384489) (lf 1384489)) (lf 1663171) (lf 1612349146650951718)) (node (node (lf 270353) (lf 1089553) (lf 270353) (lf 270353)) (lf 4228243495) (lf 12175328519692063703115) (lf 68726792429613)) (node (node (lf 720660063086346376) (lf 10201735192) (lf 720660063086346376) (lf 720660063086346376)) (lf 855785096552431766) (lf 5704933445) (lf 69826438225983)) (node (node (lf 2214846493) (lf 128654940913716) (lf 2214846493) (lf 2214846493)) (lf 8389107757) (lf 1135028616763637916) (lf 3309861))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (lf 8560081976655523119240) (lf 1026932878448541828) (lf 57731273269289)) (node (node (lf 10134659219) (lf 14362001413) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 7315529805) (lf 8523735143)) (node (node (lf 120409073885339) (lf 14630920282) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119897) (lf 14899929286) (lf 3187075)) (node (node (lf 1351843) (lf 12482936890) (lf 1351843) (lf 1351843)) (lf 4228341815) (lf 17114587351) (lf 3309867))) (node (node (node (lf 368645) (lf 3482023) (lf 368645) (lf 368645)) (lf 129205167022243) (lf 127008023060679) (lf 136904835670185)) (node (node (lf 810733705035423876) (lf 1187975) (lf 810733705035423876) (lf 810733705035423876)) (lf 3959840803) (lf 6376005711) (lf 140203773452495)) (node (node (lf 10805813403) (lf 102264782405656) (lf 10805813403) (lf 10805813403)) (lf 833265998702641304) (lf 52233044189259) (lf 3178765)) (node (node (lf 99517145063587) (lf 138551887888456) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309471) (lf 1810593) (lf 3522875))) (node (node (node (lf 385041) (lf 3375485) (lf 385041) (lf 385041)) (lf 12684992683) (lf 128106595147913) (lf 1941613)) (node (node (lf 118209782210711) (lf 14362402902) (lf 118209782210711) (lf 118209782210711)) (lf 103366442524820) (lf 1712209) (lf 679987)) (node (node (lf 4228112411) (lf 117659019165736) (lf 4228112411) (lf 4228112411)) (lf 104466222637210) (lf 1810525) (lf 3277079)) (node (node (lf 56628540203047) (lf 139652339056726) (lf 56628540203047) (lf 56628540203047)) (lf 1441185969646010416) (lf 1603340847951945764) (lf 3293511)))) (node (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 139654620758136) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55530505183301) (lf 16040911015)) (node (node (lf 1319057) (lf 11274616837) (lf 1319057) (lf 1319057)) (lf 11879702695) (lf 120410416439491) (lf 139104127590605)) (node (node (lf 828750302635262088) (lf 12080783412) (lf 828750302635262088) (lf 828750302635262088)) (lf 31339772813353) (lf 6241820741) (lf 1720444884026638398)) (node (node (lf 10805829785) (lf 102266795671606) (lf 10805829785) (lf 10805829785)) (lf 95509714816837451367415836) (lf 52232909938719) (lf 3227943))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 56630151028807) (lf 66527500738601)) (node (node (lf 1220629) (lf 15301640197) (lf 1220629) (lf 1220629)) (lf 401453) (lf 13758980293) (lf 8523735087)) (node (node (lf 837756402579759250) (lf 15436226662) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 122060220711062) (lf 3260675)) (node (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (lf 4228309039) (lf 122610245099727) (lf 3424565))) (node (node (node (lf 9887797121271134814212) (lf 3424627) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288703019) (lf 7896134315035445444742) (lf 1117020816129196200)) (node (node (lf 47832446984211) (lf 11275395112) (lf 47832446984211) (lf 47832446984211)) (lf 31339638579237) (lf 6375989319) (lf 1076488969238724782)) (node (node (lf 10805813397) (lf 119856968712216) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 12765570287955625001034) (lf 3293453)) (node (node (lf 99517413531813) (lf 15301640276) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833775) (lf 1925349) (lf 3375425))) (node (node (node (lf 9961593105864873607174) (lf 3473789) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992677) (lf 1044949476249747652) (lf 7315742765)) (node (node (lf 7896026205551489900678) (lf 15301927012) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1499191) (lf 14027448521) (lf 16712016057)) (node (node (lf 86441664369572614550798358) (lf 128654135607336) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124085) (lf 68725718605901) (lf 3244315)) (node (node (lf 96218610196643) (lf 136354072559706) (lf 96218610196643) (lf 96218610196643)) (lf 1441184869865881632) (lf 15906709733) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p2476676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c444886d10d6154437e891706360ca45b3811f16d6248a5e3caa10e312f165b98718977701840328bbb0b2d2f0e55f8bc1956e1bf25dec8790e0d2eee3888731128e24dc2e68577177624ac396894f125e150c283893316fe2ecc5de86490caa24fc48d86b706761c6c5dfcaa10df92ef6051809f013a121c2448457083224fc35b8551122e1c6c444886d101e21ac2928a33017e0c6c08f4b7f81460274312862f16fe121a5ddc7311773251c5dbc54d125d2ece1da8bb2976b116c29b4bb3810201841de892706ee050405d85389763222c3798baf90ae21525d6c3bd0e352dd633c85f68ecf1d9c03f474796ea0c22338c06500c2165c4a5867107b2248c397894706522eb443c874710d228cc5188ba7127d2eb62e6857711ae22645d5894314be177c09e893b0aea1a2c339870d06fa0de25d5c67b0e0d2e9600c813d0fcd1d263a480bf0f7e0ba253dca7b0ccd2e8e4998ba9128d19c633885cd0106020403180610e560dd41bb8ba50282005c5d14ba5827a2e92338c7110ce12ea62a1892e8ce31734042806500c21cac3388596974f177449d4671974a006409e857506f619c42534ba5810a020c46b889914f2297c36f4ba38cde096a5d0c38b0e152e7e518868b14752e7654388769737220c5ccc885109d2e5e583870a972b2c1c38c4b9394761bf25c8cad710f92e3e04f809d171b03bc1a6811c97171abc3074b8985920b9a5c3c1cd0bed2e160e685f8970708643764b818cee17d25bfc457127d2df606382ea96f707c43084aaf83e21be43088aaf10b92de61e18b0516ef0c1c5bac8890f9321b43e44b7391122dc6436883696df1adc358893f0bca250a5b6c0ef02392dae030889901de03d40694b69802e00642f74a7991ae22642f38a7896cf027c04e831b067a047448b4b6583e22d8e160821e96c310645afc43b09012d76243892a96b70b043764b59814202741a58b2096af1ac438c4b5586960c525a9ca730bed1f9e25385748e9b1d343f34b518d82183a5a7c2d1061128e651c882c969b0d1c17a4b4b8882184a5a4c6c10c212d1e3568610968b107c2fa4b438b3215b25a0c0dd167f0edc1844b3d8d021c2259dca5706111a0e34184230be92ce633c86390be91ce643a87388eb31d6403f4b3785920c2259ac66b0cce12c42494b338d822c3a598c37f07f12cbe19982cb06fe0b9a596c2cb124d1d5e3ab805e947728ec4354b2b884217d239bc2cf0e6b1cdc39a4b29872a1c2a593c0c705d12c9612082450ac2157c094812d0922123452e471f877a1c7a3fdc8730ff52c8e20784bf086d2c86104823a963f13242184b1d899210da58dcb1b12e618f44e74b1b8c8a18ec4bd4b19918a17744604b1784020c5258ac5b51627114c29e4b118ba60472587c3c30e352c3645b8b0b8a8622ca584c707160f2a7c43b4b0587861c72409c86d10252046442881096070d4c380482f950e20a23a5c82f0e361d2c4454b0195e222fa57fc1eb0c292b86220860e904b135c570476d904a1d1603f87450ed92bf61c5836895f71b2c38c4af9868e1c0257bc13d06f51eb63a687ac8f5321b43d44af5953e20a2579caef0e152bc601380250bf12bbe51c87be95db1adc3074aeb8d6e2ba6313861095cf0f641bb4ae590561e9a571c2ab01252b8626c87188f7b21ec3de4adf95a61c6256ec5ad0a7120ae43d882a95b728cc35b8aa28c2f1b0430b4ad98f8a22143ef4ad794662b563a4886a95a72a84519477b90e61dea568c65715492b3e0c883ea959b1c74270871a8ecb01fc09887650efb21d43be4acb85820882564c68b0c4e17da563c6bd0e312b161d283768f571eac1fb874b0fc92b0e4378a6d0c212b061a38312957f0e143854abd8e961eaa55dc5bf094215d2350c6a100e52ae63858ab790d22ad643d887895671adc38d4ab194aa1eea557c74710692ab62cc853895272a4c3d547c38e9a1f0a555c86910f61ef41754aa986860c52553c747105617e2406c87b10192a961a887008f83299c3e04aa38e362a864338a9f910a220a54ec68b117d2a6e5438866953321ac4368852952f170429f4a95887e183a549c85710dd1e7e432879e8fa30d9c3a7c74f0fa12a46012802305d51fd643287f4951f10ec3074a7194e21ef2546c34706292a2e22b853a8f6b1e0442587b495130b2c1c582e6950f22144194a85884217e2541c2c9110622243a787490f761f7c3e482e907f204141844a818512091a53fc6790ccd29f6340866494f721dc41ec885107929e62f4801c94ef130c13c807294eb20cc44287a494e720ac538c87b10d129be07080df14811f2e3e58a6d90ae20e2535c3dd0b961caa534c13d0add299e3a5882e94cb03741844a5b8012073c52d4a638752293a3acc7650e77017c39d875894c31abc30847358e6a002252fc5eb0bda007252ec00914b7017c39a88730ead29661838a5790ce295644287c494a718e42fb4a518ec621cc4024a4f8d3a1a6c0394a4d8942292e2e2856c94930f2438d4a478d1629161ca87089487115c29b4a4183ea07dc51fc00900fe1ce443a8764947b1d9403f4a3b8e0e28e63a4887c946f0d2408e4a3581de14ea519c62f0df928c631c86fc945f18bc4ca4a2d867625ba515c62f13c128a64d085471349289e18d82f5144b0ca419989869447288c50486271421288e31c862f1409) (ReplayFast.packedGroup 6 0x236c00e481d9206007240cc8ff0039205e46f801c900323ac00e47fd91f600723eec8d700390226044801c810f021c00e403f807e007201ec03d003900e601c801c8117022c00e403b8076007202fc7dd00bd00263ee80088f331f743cc47a38fba1e8a03fc82300fd1d0641187408fef208c40047eb90461fda3c7c8230f1d1d76425875c8e87212c3a1473f90961cfa39ec8650e791e5643287948eeb21943ba477190ca1dc23aac8650ea91fa643a87fc8f6321d43d8479390ea1e4a3edc8730fb51ebe43987ae8f3721cc3cd476b90da1daa3ebc87b10b9102e43d840a8fa721ec40c47b990f61f4a3b4c8850ed11e16442881682ff1fa40bf41558fd2055205ac7e901691e0e3f487d68edf209c40e46f990c61be23b5c85f0df11da642d86f88ec3218437c440b8fd6102a16dc7b905b505fe3c2817e82ab1e0c0aa40b58ede02d203fc76b00fd1d763b4807e80bf1d8402f475b8eb6017a3a1c75d00bd00263a180088e831d04004473f8e7e002239ec73d00112a0e1908a8294df00cc5374a41806a2902338c6310ce12e1e3168b8681c700cc071419d812e0672065c0230195075601281d483a300940e841d3804a074a072c03301c907ee01a81fa83f300d40fc41fd806a07f2223c037088d112e01b844a889300dc2244427804e109a212c027084913f604d84fc808b008402240478042011a58fc6510e0109ce13a8c02814302841394b1d805e2c7a540c02f1639118e01f846288bf00fc22f4461807e118221ac02f0869013e01c804e8a07028c28140d38056034a06ac02b01a90b1e05082c68347027c0d1404b8072012a026c0390099097e12f8a8081f300ec07c40fb807603ea07fc03b01fd03f601d80fc820300ec0804431805e10c206bc02b01ad0b1605082c4842700f41094215807a0852108c03d042110de0178436886700bc2194439805e10e20f4c02d03d1079e01681e683cb00b40f24c05805630125dbc4bf176d2c8e0178b22985f0b4c0e885f684e709cc1624c2d80e20eca615cb9b0e35119e23386ea985330344e44c27894213d242bc6530e01210e42b8842984b16642ed4c238092047a3dfc86d0f7d30862ce89dc983f21a441fc87b107d307622b847e983710bc305487990f221a260cc18b06ed305e28689da982b09441ba47638ec601fa609c27904b5304614d8299060d303e0a882e88ebf017c411875e981b151c4ed4c0b8cf61c22604c37d17c52f865f086ea8e731ce400447ed90ea1fb2603c67913c5301605c815901a9300e0da81e8980306e41ba4bff97361bb25fec04909112fee1be887990f621e43844bf983ea18425fbc6c10e312946528807e97eb19ec4f14bf3889e14da5f8c5f70dda18440df8bec97df17043954bed856607ac1194b9988762e625f5c54713912fa62a5895a973313dc2404833973220ca5f3c50d13b92f9627b848697c71bb45f0c7090d4b2ad442846a38d4601c435247f190e61fc25efc20906212f7631e8b5a97b7083418c43e780de01b435343e587ce02341f24bd98b4e1c725ebc615106f20dc43688890e352f5616083bd07ed2f4e154825a97a3164c2ca8072979f0be417a816301a52f361c289c097970c945e4c2d1177b0edc183485d90ba1be2571c03d15c52eee16582c9133d1f060e687c1170d1d8e43987628f831f041734bb7881e129a417c60f105e17d25d3c32906110cb65d4832c908f21cc4234b5985960b9a2cbc3d9063110ae2cb858b0855246e1648a6491071a04383485585821bd2416c6270be910ae4a5892f065a215449f85270146027446b80850aee1cbc4a78883125610ac49d868b0c4e2edc383843b10fa12044368419105a17d2215c6510912121c21584629107150419648558bca2152407c86d101d21562cb894310aa191c325893b1256162c33c894b0c4a15dc383887d10da20b42fa8421125d21564a18b7f129619ec2bb87070e5e21fc43b894f10ae2214358885511061c6c1e1892316b2246c16086ed0c7a2e9a5c7c86d10591de64368778865b165c2c5832c96d70f0c5b34a5f8ce615d2196c32d128e297c491894b0aee1cbc4a783c316de1c6c443887b10f22eac38389430d16177c49d4b6785922ca418e883894bf24cc19689470b9a15dc49785390a6e2e3c39780f516d6245c4a7843b1296226446b8b67123e0d1c17c870114f2297c20a8603036e17ba5b3c0a3013a0e540638331165221f4436880f0f7e20dc17486f70a4a153c20c892b091218945b34bb78d162bb45ce8706865b0cb449947118106018c44c88d70e212ece3608b7a907321f43e483088f9b1fa43e647e7803202ec3f347c58ce60dea388c1bd14be096a338c68b16550cb62e6832d0a7203bc5dd432d8b9a0cb449f853708ae2edc495432d92462ecc06c8b7f12961c442e685770a6e0cb44a783290dfa219c41c88850d5a1f1439583b506120b443388926907310ec43788571072183a5ddc9170aa224ba196c9230d6e0cb4435c86b10da2224587432d8d6e10ec050809d1132235c37e831b06560cb4191892f1236245c48f854d01d224ac227801d03ae08cc11e81eb0caa185449d88350d1621ec5de4bb38b9a14e25bfc58b0b2d2d9e53c8aed127d1c463208b7f1255165e2e6809f013a01840328bbb127624bc2cb872d0e621c444a789470c72150c4998bb316de)) (q (ReplayFast.packedGroup 6 0x25d266ec63912f5328e2d68c68917b0424001ccdd077a0cbc00147d18292161a001c8bd19c21f4466f80030f763412001cba10b0a33542c1875f0f6e0e2c384867b0af60b2c3a78a9f19460d9c1e58003049134163e88d0517411f4666f88bd0fa1337e1658a910f7a1f8466f48bd917a24e468485dd1279342631986b7185633ba3e8c7d119c3338444047d18fa223c42d185a107160b2c5d08cd50ab215fc2c083690e761e0c51e888f0795328e1c582cb0e9e2a7c1b483cb159a05e46514d078d161baa682c2cb0716340e29082e89a0327fc2bd89e499ff21dc3c2855e99fb242467dc54311e107063c18880821304240e0873113052c9e1988b26838304241658cdd0e6224344a483bd06fe0cbc0e04b758a82275a3b6c63d16e916a63b685a896eb07345ba43878e322d5c35b8a0e82130e1c4c08c43077a04243c7c71b0d621adc4bf85e512f904261bf82cb1112221c44787bf15aa1ee43a68b2f05d228c41b3836907f206a4130814702da04240e9819d0f1e1e5a67cc80509f933de2dc85b518fd33d659c8af516ad07060e08cd899e70d7c38d4cf194ce1d82677c09b01321bca1e5c3cb19db1afc38d46a18d3e1a82675cc93039a24e2674cb8f0bed339e27e805f101504b62b2855f025a04a42bc8a5c99cb108c3468c7699c719e42fa438785960cbc66e8ce3121225141de838699c7235c4388ce18e9a337e1de8cd899bb0cbc1de8cd919b7316438e4c63893a140a1c3cc6306fe07063f187e10fbe1efc3dc8a9f070e2d641b481c106cd33661bf8c6099af15444f34c6386fe318a66ac38d19a71a4c3844b8395d61a2c5c185f699a307b43084433881e12fc2194cbf90e61cea1dcc3b9077628fa65dccbf03390a563df82e883832b3438d81c102f20a5451e86b119752bbe57782e8999f2ad45564ccd857a1a4c3764ccb8c8e1c02664c3bd18af0dfc62b4913922615ca663c4e9094d3306660856c998b1ebc12444fb89f619f43754cc38ac212bc2b24cc1831615ca65fc75d0f19303e105831087130b2c1c4476585960ba41b48367018a05e43b243898712303a65ec4bd0e7532ee3d88248997321bc5368614996f0e34384826506cd32d634b887298a70b44629491f923e004400a8013104532ce583871c99631adc4f0481f8c5a17e23e8c2cb07162e8438484bd0fa2161c0a4815106d20ba43df87d48b0f161c3a1881e995f004c4004cad802621723e8c2cb0fa132ae3608a10995303bc08d4ca796b20e1c652c1c114b9328e165838b0eba1d8c3c08ca317421c242c185850eae1f461c382650fa21eea651c2cb10fa21dc3df874f06d20b2c64182e9018a04c2650ca6d0ec1327e35b8994993b1ac44cb474781b21d1a64dc5090a161ce2556c7c7110e0c2438e80d91559326628289f6992f0edc4d94c95841a117463f4c93812a02641104c91824215ba647c37d0eeb04841b440e3861230443ba80e2991b10842fe47b582621ed41244c8b8d62281a644c1eb1691321e284876a990b14143b54c8385960e24640c0c905d131fe00a8011007931f6021821e98f7199c258866a98f307ac10e4c77839a17f23b2c2950ec931d62758bb698e71e0c447438785960e1a28ec2eb0a3a17e2638c6b7149131be21d886498db142428587348a2b145439e4c6b927a24043ac4c6981de14e2633c5130fad31960f781ed147d2f1e5e386fc98c7315c4c04c6185820fda62fc0ef06250e1e1c381c905cd07f6110821f034e07f262ec5150a2604ac51f4c5b85821bca62cc74d111d315e160832f07ed3156323865113a1314e1e4830898a31b04627c7d7110e1c62626c3cd07961d6249bc12d14b921ee49b80150022004c3ee47ef858221ea213c42700121fba625c2cb0fad1dd63ba8766989323fc623c7d7110d112601b84db089200243fc4c458e7a1ffa621c33b066625b2620c2d1060d09361268674987f17242e58014987b30e420a853a987727041db8368987300fc01d853a986f063c07f4c3592ae23fc4aa4c3389de118a483c90718630ef438e490f921e286c3408a0c985f23fc5ab89ac9807286c50a8aed8d5e1992489c18b027d243e2fa8a0c92171a042fa4907960a267a481c5f5102d23fe1e4871c91f726fc4d582d107920d9a47bc02d00560be2479c63d0c862822477c1b705e9013e04e804e91d7239c4b7832712a1239e19c832512a9238e33d868b140d237e07a8312917b0e2c34588bd15de1c2246dc06f027d235e32186fc91a3254c1a68986917b073454448ad93520d344b0489985f20bdc13f81e6912b192c3804885876e0c941fb487b85a20edc19281f1060e21d656c83f690e7072c2fb486d859230ba3e0c62d0f8121963138aec803b22e400e4863916a2192430c8a910c5217e468886090bb233442f485b91aa2172425c8c910b5209e458884a90472294413481d913a208a40cc8c51039205e46088189003228440b47fd915a20023eec8bd0ff9024e44c8092853b22643ee4039805200e2139c02d04e5028614e80a0809f00a4027404b8052012a026c0290099011604a8044808f0254023404580620112023c031008d024e44a8092802b005404940138026024a008c0110125007647b801c90cb23cc00e486391ce0072430c90f0039217e485801c90bb244c00e485b920e0072425c8ef0039209e471801c9047) (q (ReplayFast.packedGroup 6 0x362444e834f10021bf431f83d1118122c645483070612036403388a50056003c006800b005a0be41a88353100220740f880dd118a007454588b10a9e22d26d9c57b0e15041e454830900ce2294015802d05f60df40834b6785f20bec1a8837d18c2200258cc3db06e922e613383f68e8f09541bd41838f2a074a049c4df0c1d019e034806705ba1d1c1d98b1911aa002c007800d030600742db88b9113a36cc5b388a900d2003c006800b076a0edc3fe837501261caa6d9c02b0052067c07681169a071cbc4664b6791520b2418e800b001a003c3a3885f072a22e444e8183003a36cc06c830916ce1f1c3de8d03116936ce1ca802b0052003c006800b022e2b740ca88b50fba0fe42bd8dad8fc22ad45944b1980160034007874710be0e5445c889d030622a4164831d112e224c015802907862c6418480d9022e06541fc87e30fbe1efc54f82e90e362b340bd80a701c52c661ca88971126007c3e387c9156a1ef43f18889148a2ca41738dab07f21c7438d8acd04de12f40a6828f02e61d623a3c8b9113a22a4164831d005600a439688d507862c642cc85d3160a1d1c08b4b1991521cb446a83c30016003c0068183003a0b2418e873110ba2c6437e886714aa0c2406c85389b531e7c0fd4d9d855e0faa0c1cda9030636726d1c25507b60dea0c1c00f001a002c45c889d1b52149c0c18355100222d4454831d05ba01a403383c31b5a217c1d98db10e36368c3e387c9156a1f8c52286e71b55368e45c889d11520f0c1ca850505920c7401580291b46045c0ca83f90ed61f8a6d8c39507860b2418e8889111e1efc3e4874d05ce0c1c6d7c2191b5532ce2bd859d19662ca26d6c7311b5136ae1ca83f69b5322d4007800d0016150c42e4da785920c741e080e1061132960e48ca499030e4c6404b31863a0edc59840938552024c369825a9b4b1ac438d4da39152149c164831d001e003400580d90202061c184818d076e0ddc3fe4183805600a4005811b023e060c0804da18c9a1c026cdc71d159a16a245cc00f001a002c45c8d8910b922e6398800b001a003c42f83951152366c45c80dd05920c7445a80c705d21eec52a83091b3f0f0c6cec72f11a9366e45a80c711520b2418e8d9905d21ef439788d507862ab26ccc00f001a002c1ca8d669b2f0b2418e80c71b2b0ba43df887d1651364e345870c9ab7192c6ad4d9195de1c226c7c6b114fd1b1e363876287a318d46c1417b87a20c240bd871c9b1b0a9412d439b8736334a3ecc7430fb1362e005800f001a218a6c4c5511169361e2c1870695632ac41744d858806124a58cc6390c5e2c626c1c5dd118936062a188629aff29b44378a329afb1bf46bdc76910cd2b0e0f8832b1586235a6bcc54d116935de47b88a49aeb1bac234860e955f1abc5574107820e0fe20a5c3fd02960fda608c2b918221bb26b9c3850e1135c62a88862820f065406c802b0052041c08b889c9adf0f0c1834d6d8c7e07345a9cb530df935ae654801c9ad31e440e84d678e62217a6b2c069005200b411c823d053e0b126b1c625001e0034005872f11aa107c3458a45118a21f43268d371001358635b8be2995300ac0148ca89abf0c6c3804d5d832a176a442c2c11109356e20f88189ab311045c54d57839a18f41608ce90fc60fda6aac6570e01354e211841d14b935463b488769a9f073c2fb4d4d8886111451f43ab87560eb40394d4b881a118a6a4c1cd1309351e1bb827706f5351616483950f81350e1c287ee9a831bac54c86fc9a7f06042ed4d3d852206b41234d3b86ee0de41538c129a730b0432186f29a6f0734674483987860b2441c8a449a5b18f434582c1110e222c55a8baf1a5a1bd269ac63d0d6217d4699cbdd1a6320ac4284cbf89fa32fc4034d2f8732066c1ff4d2d8d161c241cb8399070a1c1c69584b500fa134c26a84d909ae161c3ab8bdd0a1a1dec429885110261f4c2b2812f015a14ca695c7090e0e0e641cb84b519cd34a61a38a8d062202dc1eb80fa9a4f0f641ba4cf18842141c5c1ccf10be9296e166876a8fdb071c52d446787361a5c3844425859a1f5a20fc68b0c4e1adc233871b083e183c41a8b71156a214c38483ed0dd9107e35b84670e32189c345841f09be2e0c4298851171e2ad42fa8707080210943f9852d088d109625c87ed0a3e1092692c3470621348601b8d2497071adc233871909be107c01b871b1a4205f4313868b19de1bac3b18805170617d4533887f0e0e348e25a84fc9707137c25984fc88cf1adc313868b1112221c4458b8f16e22ad45d785f70bea2bc45758b830e0e1c24677826d034e12e40a9875f0f2e29140e8441f8d6e189c345841f0e3222244458b8f175e119c2fa441f8d6e348c35b86270d16107c23486ea883f00dc35b86270d16214c428884f171e2ad454f85f70bea2bc438387090e3609b420f81531a42349639d8d169a47189c6778853171e19c44964d218d6e189c3458297051a2bac41986ec9a3f172468ec6d70e55346e0c380f89a33179c2f4884a9a2f137c68ac17d1479344e104834b0471030606082cf05d1344631f86fc9a1f004c00a803a9a1b168457d4d0b8b421c62682c59d13d91e3e28385608213042445e83bd1a0a1e3a684c5070ed534161c58887156a1c24345867b12f6177c4bf4a7194e20ba2670c1a904c2092266fc9770a86) (ReplayFast.packedGroup 6 0x24bc6e2892b0912120420a86190b6e30ca6e2c29d0a9a251a5aec5b716b936f63458dbd0be92d760328dcb053a251c4998411014602742ee86011866151c5ae442b8af61c1a14ec92f053a24ec6e28dc9125618ec21085f510522a7c21580a3013e176c3978b6f8b322dbc4a74dc980ca0a746e5893b08563094397894e984b30946e48a6d11162dba6e5c411086d3726051809d0912120430c843b10ca24fa28ac63b0a292dbe5b787189b8b0a7449d868b1b890a762f185e1053a019404285df094e250c21580a3013e020c0408731129619ec2ed872f0b32253c5ab8887156a1c1c384857b070a21ec4938dc7827a15ca6e2c7311295370e4288ab5175536f6533887f0e0d36661688ca08e7f14346238d7085b71cfc16d4d8b823e047405b8100984b028c04f8c249a97121c6a584889aef01fc6b5c7a103f1359e1c2899e9acb0e941ba4d638cf219926a2c99f138e2ecc4e04d15862a041c1894d0f8032034a67bc2f507470e841d1807299db1d144264ca987b61b54395428d851a33b264ac64d154931fe383870b0d220e3c3ab4c3d86a20d4c025488d86ea0de41da81210e461e3c3b7888c96570b0446b8a990dd9145633c8b2a899b13340b380728a27144c28a49239246004c008801510c130e62f085e310c10a3e38d8acd11920a3c51e4bd1804e00942fe4bcf946229cc59c481d922e004c00a8011103929de164831d060d298e357899687570afc3ac400b80160eaa527c00b19ed23360058d0e8d43002c35048c580163252460c00b18fd02260058088810f002c043403b801600ea045c00b011500f6005803c916b002c61c403f801600fa458c00b187922960058bd09143002c5e7489d801629da039c00b00e5225e0058a4e9127002c5314831863e35123f6c547104d1a662ce87188ba309f416245a782b604fa033c4d71a2900be396800b053a293c1d6873110ba1a642d3881710b628c401780668b4f0c6c19e82f701a22072033c00b00ce218433b8699102e00f401d886f175e2f74554880080cf1cc442e885b0d32205c194806707862a8c51840678e5a216c017c6b70bca2062016c5a7078e1c82015c3950e1900a6211841d0fd9007e0e581c314b9003e0e382cd05d5003607b83128017019c007800d0016007c4528029068e0d14458885c805335dc00fc00f001a002c00f831b0666233445a8893104e0cbc41888a0803f019c017802b0052003c006800b1b16007c42e854d0aa2150c413889d003a03bc08b802d118a115c29e85d1090100b601688c1001e0034005801f10ba362c2a8889d00ce150c00e8ca90692200431f81cd0dfa21a441588970a46207a00fcd8b00ce003c006800b003e22841a58893104e20c632b8d64803f007c418489380ce003c006800b0a9e15046b5889c906300b4460800f001a002c38087311ac6217a00fc02d118207346c58067001e0034005834d103a153c2a280c7104e00746de88190c5a20c440f851f003e1efc43e8d991b26359a418c8310f86224a6e0c18701f536fe2ce8b569b7b192c017802908ae121200fc02d118236ec2fb82ef003e0baa6ddc391039e0bba44bc02d1182073441587bd170e207c17782eb04e2007e1c9801e8f830dfc16587c091273664177401f805a230444b801f0976107444987569b7303dc18c4db58b4a2bea6c4c6c10e35224e449801f059e0b3439a4d83878e1d626b8c59d0e39344e3268d1297f71b4c2e2872a919305c40b9871c87a30a84162410785560842016c02d07a21cc446640698c220dd45fd8834805b003c005800d07a223340348647103218946b8880110be041c01688230bbe23246bcc6af00d70b041ca8be2805b019c015802d068e0be2034c069005e01ac016860b0bbe1aa26b8c0670696194c6b24d0387ee2d9e38488f7956a1f821e8cd83001e003400588f71002340c1e886fb005e00a4016860d05821bf44378baf14da2d9c33b860b0bbe197c46486af0de62e643074b67801e003400588f710020b0468183d111ae21bc2ef8baf16cd340e18d83351aed2d9e46486af0dd923de006800b001e019c47b8349116123de006800b001e35e46b28655104d22a614b88a891ab06bc0d382e691530a2c1fb47dd85aa1f3628587d6820f003c006800b16cd019e005800d001e019c45288a9020e0b443fe8db510be00ac01682f905f60df43e68b670e111f3645487dd11aa0f0c3e68067114a21f44408ad50e9a36241fb88cd05820d4445047dd820e002c006800f00ce229445482d10ffa36d442f8d710aee22d4681857b0fba36ec1be87cd0e5e21746c488710e9a23dc00785b10f9a01ac6dc83f9118206542ed85df0ada138c2534dbb80ce2294015802d05f536e6005800d001e019c45288a905a21ff46da885f1b6f1a2c3844db5805600b46cfc3a505f535c603388a5005600b4681870b06fa0bea681c7cd10fa2b546c48d02820f22a408383c311aa002c007800d0e5a217c47bc00f001a002c47b8b678cf61a2c42585df118123de007800d001623dc42e87cd1b1221a455a8067114a00ac01682fb06fa1c2247bcd9f1151041e08387cd80ce229418d88f6820f019c452802b001e0034005802d020e1f243e687e310e236245b388cc916335c440e4107801e003400581070fc62b54458885d1b13019c452802b001e0034005802d05f2)))) (q (q (ReplayFast.packedGroup 6 0xedc6624ea78d421c4a752c3a9074e01ca751c48d0eb134762dd8d1c9d430cec4bb422984e208a245cc26d11713a7e12783749d3b1ac43a54e9b8dfa3a665508bac899b13344bd863514091336314863f12f9018603084cc987b018461e4cf780c233da005c0610015293e0308a4e919b018446646a180c21a82462c0611189004e030801280230184008401580c20052452c06111492276030889c80970184025404d80c20132039c06100e5225e0308896912701844494a598c6a07c452c86fc9d2f18a40e785f704e20b9a74ac4550c453a4e03088c100220054009803f0c453a4631485f496db0d245b64e8f866628ca746c2cb06663a2e6bd8a329d131d6c09187669d0f0d2462f40c186620302742c5e90bce2172741c5e10bc62172740c28105f532b60308015195930fe0308c3f0b9617240084c3f80c2172c2e48013187e217273fc54313ed39f629a8c36998b0ca466286fc874701841d140c3900a201c40487630e7607cc061873c9cf7179c2f488009cf30edc6624caf80c200546574e778d4a1baa73ac4ed1ce715d454b856d02ba384a738c0b701f139be1ed837505521caa60cc191183139b600b8a8d068e02dc44c4e6b87861c825a9c63916a51ff60308011002a00ba12cc0610026004400a87fc826719d42f682a704b1049e030849d00e61634099856e816b1cec39c80c3024e02d2734c0f50631399e36c872a9c27061c7094e658a9a262a731c67b132d39860c88e5f831215ba72ec13706f1395e72b89529cb7063429c4e5988a614da72bc551131939564cc8329130d394e4c5854d131939461c28db29c9f1e6c3c84e4d8a0e1f5a725c57b13193916722898a9c93263c2a1898c9c8f0e5c15f83f68e1b21c43a68869156a0e645ae870c9c8b151c4c74e4383a21d043cb4cc590e21d344338a5510d21ee455a838505a22afc6b98cd518820da41b384bd029219ec3ab88a9035a3312720c049090138fe0c680bc9c7b1f5c5564e3b975e1bb271cc707160e2c1271bc0b1025d38d62108dbc9c672eb45838d728407080c11c482f884220ba718c7d7110e1c8a717c1b1049138b6397899c9c57107c4ca4e299ae6389e5838c30905f18ac4174e2593120b444c34e238982129a710c31d167d387e6a887069c3b26f40e689709c370c74197896e9c3315d42b6815d027d385e34589bc9c2b031c6f44e13817604fa708c98d132a19c44c54e0f80c200444664a6394c62652706c25306e932866508b8a9c1708141884ab1855e1b7a532cab114c938260308013002a004442f4e07890a121c26284369c0b0a8411d4e0388321212700c049047537fe15688c09bfb03dc29c48c180c22302418c68b10612abe3198aae917b085c45e4d358cf234d204fc327013d246e190891a8d0b1a146a746dd80c2056403946db8db6024436e4cbf813632fa096c5070259355e1978d569bf71a2c5f1401f804a007a014c02500512b0e31a8ac29a9b00dc6a6410985ba0422632c03518c920e618e88389adb0cd46b64c6b918631aa6fcc35d120d1f0619787c099cb18f467248738c5a21ca224c407089132d63168cb49ab318c46ac40678136019a68bc0371a2d2dbe2748b6e9a3702ec68d4d198bca3462272c48509ca12226fbc0610026004400a88189b8302ec6e04ae380c22b8a460c013118137d61a68b1e9be7005c0ee88a09be30e545c4c31d171137be1ec83109bdb03bc1a283149bd7228405180171a2937a61c58d909bcf031c19082e89bcb0e144424de3869e0be26f0c38b0e11377e1e18a7684d309b4134821c9bbb0e146b988f71109376e0da81e68fb30e94389439f8fb20e7a6ecca8f0901375e06c8a969bab299c43786fc9ba708041884dd1876e2d3a6e7c017036622826e6c2c9061537260d385f699db33b43674dc5972e1c6a3a9c753008930ce3408b3d0bee0df40df82f4985706cc0f34c2586763442602c68f0ead2ee61e1862d175307c45d1c8370c212dfe3588c2b17b92dbe209846096bb05341fc4b2d872a0b241744acb873229e62c2870a929f0d34380494b86520c321d5c2b90755251e34982bf0dd9250e2db85da927f0c9c063839505922ac404f493b8d7e0f3c38d4933818e0bba497c1dd05f524ae322892780860ce45654917872e0fda446c4d709c21baa14ec6b11759027e1e18a64810b128c2b6406585820ffa031c64316b5018614e8085127601946e5806112962dfc04f85b7129e309403140a385f202dc450409f80c2252c5bf80a3013e176a388c41508c10a7614e8ba2865b1054231422984d60fda04ec31904520c4a042c08511120a744a380611296028c04f832d0bb61cb45b740858bba24fc2ef8943014602745b880850c4a18040318711090102165b885dd127e177c4a180a3013a021403184870e2310ec5c540858bba24fc14e862f128d018614e8947065a0182041c13d06f10186051809f00c2176a040c6810bed0186030806392560a745dc406198660a744a38b5d129e2ea449985990106020404285ad10f60a744a38943125e141c2bd8551122e018453c8711127e1b0438c8887156a1c2c55f837d111a249a030c943053a251c5d489330e06027c04e80830102018c0308085002e096c0748117019a2a2c602891f076624fc1bc8b2d18a130ce5ae894f0bca177c49f841f12752d765ae80a3013a) (ReplayFast.packedGroup 6 0x28643608a129aaf0e546ab4f95938226f45e789c28e4f0d3c17b45a78b4e1cc4591856d0e4e16647ca891308323ccc2b687270b323d5c2d685af1f3a3e3a2d3cf950b4e244c7cc8f9f16463d5c7d085af00293e8621a864b0bdd3e7e591856c9ab710d442f885b1ab6205a7cccf9916463d5c20c856d0b3216bc76e8f9d802a0044656884b19ea205a7cdc5431da13e665918f571ef2106431283d91496248c00a80111c1e382421a88631096205c54b86811da2240c4148a870a8632b43258657195e37dc7cbc1f114c13e562d38b23122615cc09e8f93882202227c8c9f10a8a25927bdc333063a26ba7baca1b1efa27dc50a89d910522a1c6ac4f318a8615344e545a78b4e2c8c7ab83e91646292c46d85b10ae1236e00a801111b610da2d3cb230ae63dd40468f7b1e62192c5b485a70e253cc6591856d0e4e16641da84190c4a3ccc2d68ce39f1e1c744448b8f1e62150c5048ce3142d3e3e4fb8543143d3e360ad8e129f13283450d8b39143d3d5605c8f549eeb2c8c2b9856d0e4e02347bd847b0b320aac1da84190c4a0f94399864b0cae3d642d6871d1112221c5c78ab51f0e3e147ba837d068e2a3473682f701f604347c44f8b85a214145574f89817603ec7aa811e9f0f282c6718a189f0b238c3844f83947235ca7c0c9e70a8627d27bfc9d30a9a278a7bec90f14413dee21a84390032236a262c479098a10e21d8c06f00e20ec27bcc471081a10d27bac8e31eea1c744448887171e2ad42fa87091eef0e544c94f75941a26744878a39148d3dce37f88ee9ee30ca45df415f933e26b44b7838502bd3d864ec854713ed3c9e4718f711415244e2f1891295eb0f6c1ee80129227244c793801b076a10643128b23086a17b42b6819100260f6c1ea85e915ea195c7b585991ec23d9c38e8889171e17d44718f718cf2286257ac19100260f541ed8f6b15e93dbe2a289669edb3abc37e4f6b8e260dbc2b94af58bda16641da862515ea3ccc792871d11122e3c2a185ad1e613c965068a1b1e4a26ca7b4c31b05e93d9e4bd8a05140e26a47b2cd8916e62eca7b1cd35141d3d864c28a21142a286c4d9890f03e220a45438a609ebf30944bb49138036005c3008437164601bc489856c9ebb15444ab4f5b870a302a7acc9851442283450a89c714360b0435783851bf53c3e78789e895eb2bd450f4f57832206242b84f5582b204fa5a5c9f7142a2d2c4ec4f5385962bf27a8c995131e265c6ac898a9e4f178c7934f4f9422260450b8a1d02bf0b04357867b17c5035608d811d02be03527a6ca1d1432260c4d88a131e971abc5614f49937214144db4f279e4e023c5918017003610dc037813f0b5e15c27a3ca0713da28144e7844116a12bd650b8a09142228746c48af5121532ae6558a169e8b281c3608a049d570d447554f4386a20bd2418c985141a28544ce883113653c9e2f18f269e5f3cbc4fb4f3d93ae27d42a489689e5f27642a4896a9e4f3cbc793801b086e2c8c21a84c508e2192c2d78f3c9e83107c4c94f3f93ea279c2a289689e7b17b436d84f49e772bd42fa4f2f8b5e3c9c79787329e7316bc2b64f3785ea0bec1a780d29e6b288450e8a1919ea282a799c9df13d2278c67a89e49e6327cc4f68b3913e13cbe2b684991e5b3a943894f278bc63c9a795c98f1332151c4c54f2985922962793c5c500361c945918437086a131423884f49e4b0ca45e74f23875201ca790c6b70d62346440c4f1f86360c8c18a89229e3b04dc0b183789e3729041834f19883e205a72ec3a31cb93c5e0c6818706f53c560c380bb02013c4e509857b13f53c46314861115361bf2787c5430b5a27da786c83f106913be29d853909de1c42785c1ef0d8a184276ec0131db9080e0eb8202978318e41998bc1148d3c264d2854313453c1e2a189a49e0b0b643b446d18da21caa781c67b0cc93c0629b853908ba03b47074937825224da630c33b18c13aee22b8eba9dff172c2e488c09dfb039c1ad4efb87c216f43954ef98cf601aa77bc76d0cf234ca13bc18b06f6306413b825a9dcb083c7724ef5807a0c62779c38b1bc207060e083689de30e2c6054eef840a0c62776c205062d3bae3278e949dd30f7c1028e689dcf0f8407883189d2b1b5c74a445b88b600fa772c3191cd23af2771c5510a9a25626dcc3e11b713b861ca83f89dbf03d475e4edd8022005442d4edb8cf234cc2fb4ed981ea14fa76bc7950eb518862e580f70c4214fa76ac34317bd3b4e1608be282c305840d14ed1802a0044009801c9d9f0d0c75a4ecd90de38ee33d8e3a9d97190c4be4ec9957e0da4648c57719213b1e70783df1bfe1caa762c23b047209ec1624ec38686382a75fcebf02ca034a75fc0d300de057c75f4ec1876201bc0b081671d7f140c2ed4ebd8bd2179c01d4ebb8c9e188a75cc6d70db2383a75bcbaf0de91b261ec872a824f16cc093428f834e0a44130828e8d8f1b243634eb584120c525b6c6fd0a8615344f689cf16da0cec4bd4b6d80920ca44d48b6d1bda03bc0cf8205162a2302727c57b0ac536ae2658072997b15bc2b68137093a01ca147c1fb1c9e074a135c3950fc621f44448dab07f22914594826b051e053465e4c15874e3052759c6571d630d2c3804eaf867a0ca44aa4bc58d822f145a44ead956a2afa755c1d705e93aa64448887107e1dac1b08666998b)) (q (ReplayFast.packedGroup 6 0x260c4d890918d6e2ee2847c41f137942368438a20a11704244c95085976e34523e0c9850f82267283dd085027e180421a8657086e01bc5918a8120f604cc20c8625211a2eec8458fe920ca29642b685050b321dac4448906a11b1bfc1898e130ae5421609f8601086a195c21b807116462a041d89085036e079a845ca0d138e28844d9868b05a2419464c8b82a03b2eec4e28a131306266c4d8901d03e21adc524831f16ed42264d68a0f0fde25fa843c9c7142a26146a189b2a10b409417d5083947217d2840c97b1a8626a283fc34705f206dc44c47c18d161f0283ec2c11bf541ee397813ea0f30bec17a835301a5389e7138abea0ef2afc5838baca0eb1adc5d650738e160e145948988a0e3406c4db4bcb83e22f2a837c38520db0e544c4506b8e161c1c33d8bcca0d31bf4833c33b19bd21ae4358372a0cb16b42b6506390ce21c454f874d175a25c44cf83c318c141864da85471371417e5d6901b8a8626e27c5cf8b16e6406a5a5c9c7142a26144d98c9905a207c45a58760a0bb0ef44da505b829a0ffa3f6c01300221fb282ac71d20aa404a82cc8c11c1e0c5a82bc3451bf141563609016a03f19ec3764c2f985e2d5c4e04f659386407c7b25053943e3d2e50d8a15130a3d2c4d95051943e413e4f4854d13b141364e08109132d412e05d803a9e9f3d3c4e18385143941262d98570992f325c4e34b4b94da2d2a823c3bd138541160c38adca077271c5108fb71ae5326664c89e8a0530ccc4ce502386860bd27c6c5ad0ade3e3429e500fa052170c2b74fe78b6640a42b74f3989423ce27cfc36702ee04c26fccdf917d33f9c5f489da9edf0db41b48293049130ee1c28c0b187504fe300813e9e67270c4c08a111a8626ba76bced703a134fe1db89a288f30b044bd443385a226ba09fca81027e330421984790b6634fc2b74a7194e21bf209fc13f201e2a040998625086e10d459185e500de11ec2b68573204a196c70985990b5e16b446685d3022e169e2d38df993e6338e7b789e48b4f169c4338f6c8b4f2a7c7d88df90b4d2ede05b803a827f40ec5408133083218947cf85990b6216bc2d68bb70ae64094799813f0cb623347c78ce320860f244e189bd19ea270209fc437086a01bc038847b0c9e04fc70980170e26408c2e983af022e0d6444c5043935226b467a89aea08326f452489a89e3300447048df700263c6476e503f802238246fb8013102e1a2c74848cd919a3e76102831106320d247ce50398e5640e42b6503d883e26a281dd00f0e6540e62768bb6a06f16bc00950358786267a819c38b06d940a609c90289dfb0c641888efd007540c65b98baca05f14ec816c0f5205717b401d50258ada40942b950298bda021a712cf5505f52eee5dd8e24a04f0c4c188803b0416383a787cf0f143d40960c58f54a047186c18c48cd802223344608318a0430ca47bd8986a03f0f244d7501d938a0f244d84f7d941a286c5108f7d1472220a80dc9c5142628644d886c1149140661de89bca02f0ef44df5015877a2712809c3bd138140460e6899aa01f2a045918fa4a01b3f8c38588831799402e35b86b1141d40267a88b9d1ff1401e2d784f4850b0a9c15082849fbf0fac0c88fde9e53283c4bf8f291359309e2e286d3184d40162e085369ecb287c50b898114223d944d750038cf626b2800cab51fff2ca47fc4fc78cf635e2099c601026529667e389f686570cac52c47298032128c3944ffb8b1a01ca7dccffb1f721c1a7fec9e70a0a27d27f8c9e31fe227a27fdcba11ff32eac4cb4ff78a82262a7fac54113a93fce2a089b89fe336244f0416582ca059c17d4fef86860be27f6ca1913ae27d46ac8a129fd7162c3994fe9936e27a4084898c9fcf15442a1895c9fcb0d1417a4133826613246e54fe3957e26f27f0ce130ae91ca639485749fbf023c0c48bb70ae93f765048dbd14393d8e4be8f6314093f464f18f938a8627c2489c9e713ea150c50e472982ba062409f41338c0204ca371c3a305f5169e4fb854b12d50dce19486fc826704cc2d3891316463d5c6e3856d1f260dcc39484f3002a10d404586e30b5a3f42371c64b0dc50dce33a83730ae504ce30081329fb714f47e841338266169a7ecc29511113f5e4e38a15133a28cc1658a7091b7282450f8a1d083e2842099cb231eae3f5c46d856d09e6372c038813291b72c8c46d85729faf0abc12681329fab2dcc6c44fd394d23e8c2b644eb802213ac6e347ed8fda00727e8c85d10c6150c00e4ef19386285c50e8ef113313efe2828fbe9f1728644d88a131766260a557caaf1f16263a557cbbb021227047a4899f137e2abc4b84f8b9312261c4cb898d12da3e2c4ca4fcf937e35144b84d819b023b42614cf3118513f267e489c4993b3f044f44431993a2672207c4bf081e10c27d0c5391f4214da2d3c6010b4d3f3662186fc9f9727145108fc98212266a7e3c9b90212263a7e2c9e716eb2dd44fa4fc393a615044f84fc193b215044fb4fbf8cf627c273fce7f13d13ef605183149f77287c50b89d513e628446c4844116e62d427dcc67b13813ede33d8a1a9f6b276c7d9c9c90a9315244ad4fb19372152c4ab4faf870a0da27d6c2cb06fe0da27d5cc471b113ea67c789e89f4f02441f14fa58b6215b27d1cbb7081e022a70ece1d13113e8607a8459007d3e7605d80fa9f33) (q (ReplayFast.packedGroup 6 0x26da1c6c19b0eb10d7e1c6838f06be31ec62647ed8bc2178c301908505f11f2e4d0854d1345181630281328ad71c7438c86b7181113ae805871a893f3e9450f43a989d629a218bc49f149504fe2ef813f062e0e9e32a9050862f178c09f85e110b604f4399858b0fb21c4c53483a70b5e16cc82990e91b1904fe3998625201617842f183171422285c74183a90caa27542c58a690b3216b409f8b568753285c508858b0fb226644c0858b14d216642d785b3065e2f1400887cb03d626bc1ea8efc862f15ac32a85e10e6618942c587d90e260ea41d38073062e0dbc7b58e610ade12642cc85ad0fda0f5453943178caa189418b8a690b3216b453990e301390c5e2f185e110460c5c808859908e115ae39981330c4a197c2f185e12016162c3ec871307520e9c7e6807310ce140454f84cf21aa16642b58a2d0e420ed46c650d594d215bc1b790d4a1d70f5c1ea80129e53162c3894d8d86f6363477e4a2d988628b48578f28a023212c8088818a1d30f5476e47cb83e22ecc16487cb1add439e1bd82b10276004a794cf29132d2c26584871aa1cb1fdc3db50e381ce37e2866c13d219a29a2870cfff1fd911c62f185e12186022c01f80870112209c29f8470a1bf436433250dd8ade15b409b849b00e5436e5c58a18a1b315dc245856ca1ab435474150d7827a29a46a38ffaa1ab178c2f090c3103200f44008319158630e268bc7b11a2d434e55a8c0a995b00446564ffb8b123fea867ced9219d127e24f808aa1a3127c00a50cfa18614fa866c57509820e8c865c37706f20a9c12d50c98e7a1eca863c941120a231c1358a18a18b15d409e824f049600fc22c90bea18717842f1803aa18328445a88a16a17f005409d8574a17b150c4ef46018aa22572099c133099218046e550bb872a266285cc3bd192d42c64e089c7137e2ccc4cf50998dbe1caa82ac97713de2dec4d2504993e2411e2a089e2a07f0e8c83c50398026360281bc97503e2268a7edcb29132d240e371827512053f4e01f803b0a793d8650a8985143626cc4e38f970f962f2a79aca3901013c7e69b887c826710440994f1589e61b8274fcd5b1c1b272c2a7895c9ab715042a2895899eb273c4ef854f12c133068099017169229b44378fcd208d32a682a871894e729cc84c8a1e94e740847bf8f61145b1bf44338a9f178e1c743608c0892070e8c1ba45c596ae059223dc329145907fe7b18a0a82cb2c144d6413f93e622245b88ae0826704cc23d856c826707fc398813f026629cc63a8573026e05943008c2d086d04ce53981ff027e059409987130b8a3f4c74f90b08b8b106463a8dc7198232a42e289031c1a004a481c6251096208c42f867b19ea240c533887f148933d6425867b0c4a191c32988191af22002654cca9037a0dd2654cc751b8e18046ad4a7383fe1cc40ff872f027e17b4300847b1b8e179484a447b8c022c8a0ffccf5026604fc0ff847b0bda16640b286250f8a371c2d88a728f8b15ac3e24a7390ba208c40c885b062e243e35b8bc688f707fc67a813f02ca10642b6856f1fb612843008a6908f617b484a447b827632a46568df7123e0ccc81f8a73146508c609b83b283ff33d43009039027e412409986251e3e31d4660890f0e2604fc099816519ea180482490391e3e31d42b9865919820dc423d86db0cb6005c2d785ad002623340ff8f15056208c406a8df8921f166420c8f35121e3e141be837504a640da487c87d10ee2e3c54f8387121d3c7e78f90b0a07304cc2d89038a16f285c50e890b14113de67bc89e2a16b27a4859c55112d542c62b6856f097e04dc03950af878626b2856cc43178d412667a813f02ca04cc3128fd30b3231d46e3885d1046206442583170b62216c808c6c1178d0c5e01d803d06360c8c18b88609fb704fc65e83a70e253e8e5918dc699eb179467a4bff96ae1ac45ff4f1f849e0dd41d3873299eb180409f816508322c8c6e38cc10ada166478f85e919e93de62a8896499eb217440b884b19ea216a78fc5c50bd22174411803d0076022478f88169ecf151400e4a7b8cf629ec6054f1f90963c7c5e74f63a022260a787c6b1144130261e189aa963b20fc3334609872a302a032c06512fd159e12b837a898b26a41e18f6688e3151c7684165827e04cc26284c915022c741d1860908e219441ba837705f60bd40b2813d0ace1b74069810f049e3f6a262c13f02663e8c20c86250c0210dc21a84c51ef201c460486570c96371c3ec872f209242542f686db200e3c64129837506fa427c163900b1ec60ac40f5820b0c22424c41a8ab51f09302630084351e1e193c09f87d902663e8c3128733086e01c4604490b921628e459e50ab942e30944bf4fa5878626ba787c13f02663e8c82486010fb23de42628dc70832189432d8fa5212a17b479386db200e3c6412981ff06ea0ac42b6837d05663c3c2cc900b17c63cd2824c13b209142a64f090a78a8627ba852c9df2147150c4f650a190fa2dc4530509f9442427650a898514363edc68ec6af1da530266e385b11a3a15c4368872b1cce04ec3568013195e3824425825b058219ec6048374a13727442a389eea13326bc1e18fbaa12f279c83dc54d13ad28a651489ae9f4712fc59183a30c120dd41bb86e3027a1b74128824f1f4504fe09f873120f54256044808b010e3c62849ca131416) (ReplayFast.packedGroup 6 0xbec06785ed005d1ff62c5806f213601b47918e5d197a0a9c12b85af0b661ff2303c625069e01246118dab0016181c00585010092162c24091310e1e133a898c4990936118a6d5c58b0e2619dc17a81df1b5606fc0ef85f700e620a42808a87090231bc854512f8b16225c099912f0e25308e1a780d10342308a897c58b00161c3c88fc501122d42c6389872701a2225a44ec7330186196c31285ad0b1615bc83290b1026a2274450c3430a6e2da420a85ef036e228209ac5ad0b1615bc83285eb093a002c84d869d112e1b7409a82fb03ae3f4a204c40917ed42c62d6858b0ade4194651911f11393dc60ef8072913b402c2458f711ac6210c445871b21620ed46b287d9026e22727b8d0af135a3dc4275511f8b5a447a896cab50e122b2c3eb83970eb606ac3ca81d0a25733644ef512989ee1baa893c55112c5449666b89689aef1c6c3eb8297035e35da891c323166d44861998952a0eb41d44e2511f8bd617b48834f3792ae2afc4b44f1d9e6e3c7417d511d883e279a782c41f13e931b66368f050e69446e0f58f1086db001416b81a906ce0db41dd8130a2330a9c1bb511785961da288ac24b06e9147641587bd0a3a1f5a889c01701a544462a6892ca21f371c431510d8a9a273a885c34f12cd119e3428a3908cd442604584a6a20f3f4c0748538a20b05e42d45103957e0e3a880c9cf0a9a277a71fd0d71c7e004272ece5d00e543fe3fa8446a1fb10ec8604abb827a435c55d837b0b8609540084bbf878a2efa87cc6cb088a183a871c3d707aa32b286ac36b1c5e0da2869c09701320ff2657c011195d42b626a860e9e473a2460a8f22a137002c3895063925a150c4984e8986ee0dd409b8e88a02326c4634896883df07bc7e7c6cd0c213eee25e85f49f4b328c754c55112d13a2612880729cc316242674b5d90e21d344348ab507322d743854e3b806e00d43094ddb8d9a360e1e2871a922f127426742bb8576245a66cc55112c129e61ce8a789703189420c8b81026532a613a8dda977f2b2c6c14aa988461a542fa4a7d89ba3612204c6c10dfa3c44434886f10ce29b454f8b511b122ccc26f83c502fa01fc3b387a10fea07e420481af0fad102626f85310812111a303c4cb02651816536886f16d906060c0815782ae068a2ffc97b16f626a22c8c83f156a220c86c8a7c8b1f221c75490d2874f03d4227803e85232eb41608e3b111509966f08f50827f3b8c4ad85531391046619d833d12a1030e2ef8119074e046450d8625018604fc7b085ff023228543578985027e271c32f8465143e24444a687330c4a3ca41be800b095630344378871175e29b43a68d391e162e2c63084d509fa0eec528413f8232287c399813f0d421a7c30386e313d2034485940c3823226141608a1f0676197c2328a1514361abc48888d3129a1ccc312899d1d1e21bc4388baf14da1d3469c86ed1716298425b84d50cee19fc09f8f29138e0df474682cb19b2102453883bb09fa030c4f441198bbe099450b90f9138628442c882ff201618941de8bad1112221c445888f16e21ee45d7874d21822d240f58291133204640f08fef0bc62aa42f08bb682331ccc302862513020b0437686f30cee13dc794837d00160fdc1fd858f099e0c6c19c8195093642144b381dd05e60464073885c8523251448488cb0c4a0b2c7d6837f18ae0d9c4c08291035a090432a81f913aa1e7c27d843f1d1109962c890f90e662efc132834303c20be4811800b0b1e17842f19025176e126404e8aa91cc22b8a132c591177e09944448ad5181b189460642658bfe43e427590131952197c5df859120161ccc3028f290016163c28084cf0916099268bcbad136d099680b862504ca303637e831b0fd909960be85990aaa21a4437883f14da199433590e316a22d241328293035a137c87485310fae0d8c4928d17048d2efe5df865521f23e944448c0c9f4b3e947b2cad516e2426c7478f50981b30345df4cc1975a2622606d0f909d6195482e8fa50a9a30325dfd0f90c4a197c232900b1f9a42b44378867175e29b454f8cef09d62eb40be8cc1202e0a5c47489710c1e0b0469c84df0dda12dc3b18cf88b23402c87c87330c4a2efc50889c31eca285c4d782d10792195452489d51f762224443888b16e21ee441f8baf218218445fc84fb087a10fc0fb8fcf0cee1a843328591091641927e7c9451212232c2aa8e83014a1cf43ff84930cca19fc744836906fa3ca2520c2d11f5a38840ba80ad14812efe87c8625177e195480590b111122b548084bbf977e43e439986251f9e1a8430383ad201642c44448ad50dfa3db418d90d49f9f402c2c5871306fa418c7e790b1077a223c3a6837321f731844b74bbfa1f2402c3129021177e42c65d690b0a1f317fc09f50f78b6615ba87ac48b0cc943ce421888a9f9f3f3c5b990b0a1e3286c7db86af1da543be2c285830ead0d7e55a883f06be302a769c3851da543b6073803aa1d324c447a85a8a10b0be42f085e32109438e54790cea1ab034417e5053911a137c4298b7116a141464df89711586267a808c6fd0f970ca43e5438f871e26d27d2c5ad1ed714dc29c8b6f1b1b15b42ba858d1c2531365b7853694e715dc8324a4b8dfa29cc2a68a4a94e7262c19189a09497263419189a286570b441954a2d87160b2c1b3482392a215444ba438f8a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x219c0e384b3175e29b452a86ed17160ae4200827e875b285450d86af0b16283450f8fa920ca16b41d6848b1142358c60f8f6c875b0d3c2c590650b4e130c00541a394361abc33c8911129a1194312813313d2068c4ce90291d1e2d4c5e78f111a8221bc43381c7084610745d78a6d14aa1bb45c582b904ff135427e88050f361fc43b181f91b4e111a0d1c9e914361abc2c587d921361c4c28084cf0916358c4208b711716150c21d8f8d13ed055e01780c3141a285450f8911129a1ccc32c862502ae19dc44b8143034626747478869105627a45a182cf0f99068e39980c30cb200bc50f865b075a42d20abc58b0266447c4f4909b133a40a40d1896b02ae031c4e3837f1fad068e50a858b0266447c84d899d1d1e21c43a6886714aa21a43de882b205227a4506891111a62534312810302ae271c165837f19063a5c7eb80c516861a3439d87890a8627dc65189b31662388408fc16f033900be39980c30cb2196c0178a09140a1adc47e8939042e18942aa811f140e09fc4b081a313260cdc37e8bc710d221bc4338a6d153e2d445308d8909be05f414b85a90a62227474541a3867a1bf4437886714da2a7c5308b3303d626a41a181a284ff1adc47e8939042e18942aa827f13263a3c199886910de219c5e38a6d153e2d445308d891666137c0be83c51aee14c42d4427f8c4a0d3c4ef860514c207ac0d1888915aa2db20d1cd8916660ed418889a8823f189408f89930346258419b86fd10ce2a7c2c58a050d6e2eb44de81570d3a32f42cc87188347281408f89930b161adc0248e8f10ce2a7c5d689bd02ae1a6c44b869d1126068465e85990b5a16bc2d98e6b0ffa0d244d441578b1604cc88f8f2c823f44bc611912a805f09fc0ab811f005e2664399862512ce27940638a110d6e0cc40d189c305960dfc7ec8bac8347162c50b8a110d6e37e42d681a3026e15ba0d1c67920ca16b4245856f1ac604ec41f81a310a244a42ed4b438bee00a42fa44099686258a13fc11f005e030c32d82170cb218940ab900b1fd610244ca8963141e0cdc13f86fc8813119472b8e8f201621bc4338baf14da2a7c6778e3b17020cdc2a8840913c52e064b2833308112d0e2a889e082af047c0ab8df8913b0b246bb4157818619647f5811f0bd616b47f3856f02ae176c23a85368eeb09440414765854a06e410a43af96e6219213fc86910ce20fc54f8d6316ae122c5a14273847e29fa0b4c13d0115047e0b4811f142e19e4508900b0186196432d8049005e1ccc312858b04fe2eb46c489c3076a127c651834904e60dd475285010e1e04cc2679131090109ce11f80a104e629fc119884103d62dc45a4427f8c4a0eba0b4c62501861964232802f023e402c2aa8169132a283c19986790ec905a6061865902d2196c017811f201601243998dab0cf2265c747886910de219c4158a6d153e22745d685011d4a27020b4c62501861964232802f023e402c2aa81690cee09fc4ca8a0f06661d965e786fd1a822f1c43484b309ae20fc27e8665100a1fec6c2427f8cee36aa08fc02f0e66030c32c811f1422266413f870f0b161adc099911f1d4a27944e182cb175a22245b8876b10ca141421d8f8d13e509fe08f8a110d6e030c32c865b00921ccc312858b02d219dc44b869d04fe270c5d683af9112222c5c78b71175e2fc213fc137197a16bc2d98cad04aa0de20b4cf290e65047e0b4837d005e1ccc3128555023e19dc4498dab0ec9047e061865902d20df47f5865b009200bc39986250aaa04cc88f8ea50eca1adc13f83af0342058c08f811706360d2406c86fd10ce2a7c52a8bad13121dd44cf4765927a24044ca89e1202e26fc19982cb0dfa29c4434886701921ef43dc8a9f175a1c74566876484ff397435b827d04fe21a4437886710562ebc5368a9f14aa2bc46778aeb10ca07ac21d82331f1a0d245d689891372267c87c8443078629bc89147758786448a0b4cfeb005e1ccc06186590cb6189409a81a10e2619dc5c08dab132a405c4df833306fe0b2c37e8a7110d202fc3dc877502d136ae06186590cb6012401786251b56397637e8dd9194640826ecce8f1c9136ae35b862510d221bc4158baf14da2fc637584f711392e060d0806d00de01243128cbd0b5a16bc2d985cf0ffa0c6c37e886910de20ac53690a9113b189435b8b811bb11ff608e8d8b1c1e0f547444607975a2c3c4cf4135912e1c4a067c333132900be061865b0aaa189410b82dd019e22744b3802f0c0e0d0c399858b142e19e450886b7026a0e944e18bad1112221c5c7883f0bee19940df848b204a0be209ac0c30cb604d48114607942e19e450886b7135e127c1938d891112221c445888f171e2dc441f8baf0e9a17d42fb90c117f2199437584b3117213540e88d850fee1e5a09ac0c30e661c4c1f38a170cf2196432d8625045e181a017c0cf113a284435b87330186196432d86250b1644bc03787fd2136270c33b8bad11122e3c2fb8135037e00ba44ec0c30cb2196c024834f019e284435b87330c4a0eb450b86791fd622741d289c3175a22244458b8f16e22ebc5f8489d942e19e4024834f0e260f9c17a8607837e077c2fb8073105214042658a8721fa12022d3d06509861a9c0ef82f4875b308c89740cf8e66227406186590cb6181c6fc402f875a189481185a70b320214037909b075a) (ReplayFast.packedGroup 6 0x338420280b32191055e16e8a1d141228445c78ac9037e1f244e1865b042e196448488cb005e17b42f5872b10ba0ed40528ffb13ca097420e8157181a0b5c721415790ba00bc72c853901e6055c77480d9014626bc18d8b4e8c0b28745048a110d1615dc383887d171e2b2443b874f0cb200bc4cc82cb038e279420e8c0d1cb218146568287174d303664289f2979b0ae435d8dfa974f198c48488cb0bda17ac395885d076a0294516873d0f66338259dc9bf13821abc598cb5b12e12bf67aa8574956307847f74a4b8a0a27b2514c3b716751f9e19489ac8f9b1abc4f747b5811e3e9a32fc445171518163028bee822f045c132c72d005d03ce29c826501e6383a144c3f707f20a240b687b484cb17ac7e9409d8cda3f8404e423389723eea08bc6250fce099432f8465022e233c4868949142627144c18a190d5e0cec16086fd10de21c45d78a6d0e9a34e43768b8b1e1612dc33f84d509fa201440387630e760eec0a54117822e099432f87e70f9a08cc5144475868a03ea119c2330c4a11d45258afc88eb11c460685e110d22ad483584750aee13b459883b18762129a514c7cd022e09943f38625145211c47e68869156a1ee47dc85770ada15bc2768121156237fc5d38d73177630ec8014ba78bc2178c77e4afda0d221a455a8f5b0fab2f3484447cd805e045c3f382650cbe1f5411986250e560ed45258afd20d221a455a87b920d615dc2b6856f0916048434d87cd0cf62fc257ec02f022e1f9c132865f0faa292c30190572109292e72c853908ee430a119c625046626fc4b889c10d5e30341608ecc8fab1894514872b076a0e147e68869156a1f546058996945326fc4b889c11f8e26223eac2cb156a1ee47dc8c9115f9099608b865504ca425a36fcaf1171509963f38a2904ca11c6047808d0dbd09963f381170caa00bc5148471174e41842f086250faa3f441328a4b09da32f2525c6030c4a11d42ba887d1eaa2b546f18f6c84cb292c434886f156a29b433d82648fab045c3f3865508e2180c51487d51fde0d0c05b8f55062615d42768ab08fab00bc08b87e70caa28a42388ba720c23d943ea887d076a11d404e84ed08ed2e9e23e84770e2214fa514c1170caa28a484b4af188764012514c1170caa00bc3958af1022e0ed43f385e108e21c4423b853f20c21f5451481891cbe15d42c484a6945317841da802f00220f7c51482d1174e32f6253858907622cc25d3c4750aea21dc090874f1f5d2bc61da808f01220f8c08b86550fce178c30184711f4241843ea8fef019a37e23eacf651e560e143ea887d0e1632447a947e78bbe045a28cc7890339130600a80112071049e7fd81270ad911f62788e7488ef02ec3f38575098215ba23ac6030aea15b47aa85770e160df417d8fb8846741444df86af1381068622990048267437c38341178c4a04cc4f381171f0215441b99010822f04cc01789c5022e3e044338a5510de29b45098625200a14e421d80d90c1e1ab439583b50c0a38241ef89b105a22e9a099c1170c4a2bc428c86a31e4e04cc312802f0cb6196471286fd06362bc40d0872b0d5a1b7c151808d055a08cc8028c1f1bb237e423e85d91d86362a119c625087611dc3078233106a06fc4158ab515923e141c289bc8343189437e831b005e06848388fd11bf21abc6b980491b5621fc2eb884321ea15b20d0c6250dfa0c6c0178605200a14e465e8ae308ee11d415083df034208cc81081df1ff538965788869156a2fc486c906a95e324f446189e1137e33144d590a90aa2328c4b14519805e045c32d862515e21b5439285190dfa0c6c65e8df91c4a0dcc7844e25a0b203ac04e4cbd8a72383c07b80ed1ed9146610b86250aaa21a44378ab514da146436a86ad0c4a18440f585eb197a0274773902a8a33320c28c8868990722fc49c89bd198a26a228ccab510561462578c02f022e196c10b86590c4a1cac6418af10dfa37e418d80491b56175c2ec80850ada118c5918c1e9b57369c08e8d8b07be383a6d3c185031a0472578c72b10d22ad457888bf127226f47f18cc50aee26a40428efb07be32f2578cab51056155428ccaf11aee2ad46138a470a3135de3458d728a332ad441589251c2e2b2438485191d2132f612c8b5f1ae5320e32c865b005e18942f586050a7240145718e0f08ee11d415083df034215dc62686fd1eda0c6c810815703ae08ca626c869156a309a0d0c56f0bb6384c0d08d1a984f1c1c38583851c2d2d7e00880130d16205a08bc6591cb213fc08b86a30266196c3128f8116be15b42748c1f9c8237e25f8cab5107e1c245768bcc96bf15dc806887d16e23f448548df9171601245af4117805e196427f8c2708ee114c04784a1149a15d42c685d71c263d5408b4b8186360c5208bc1171bf1297e52f8a1096db0f7486b80868d3726fc4d583850d352cce24c80729663180c712856e94bf2f2c4d748a187be32b228cc4b904da054c2c38519225922760708758912703846a647fd8026005440b47f1989a15b23e6cbcd135a1a6e16883688c0b170472d45a78bda02221d6c13d14be020a13fca550619068e074803a82af170488340c394da2ebc35d861105161bb2014c0c5005100be061802f141a285450f8911129a1ccc32c84650cb6085c3128157143619e435781a3075a26748148e8f16a62f3c7888d4110de)) (q (ReplayFast.packedGroup 6 0xe144854a4181e226fc50a8a1301e6283c805867b0c4a2286769897c81e703c44f0802f01e6194462a87c19ed615044f740f381e203cc4d589bf005e1f0432b88a11ed627ba450c0f113c200bc4df80f3135622843e0ca13140a1a2c6ee897c81e703c44f0802f01e627bc3e088a18cae21d62a089d08f8300bc2ef8c90842713dc6ae40f38bbe084c07940f1805e1cbc07846739df227c2336c87514ed049e707801101a903c6093802f01e219447b54127824e00bc07886510ca63fa452c8ff70ad2194c3288109193915a62a089b488c70edc52040f19d1203c221cc41f06be27a441789d881e310e4017866d0cae15a42c480f0887300bc33686570c4a10e479384630a6e10ec3398a0b13ce275c161882e8ce739046b98877153e350c5d38a0c88c73f147208f2709f6402c20f8a07139e33cc4f64439805e19b432b84631cba03c621c80f08cdb049c1154569824e1fc47e28bbb0c4a15a420f868b13d2276464c84211705118e017865708c63f147208d430ad3277c4e7854113d9118e042856d16de17b429f8ed9007508ae7e58e4104561f0450640f181e2118a27dce771419118e2bb8f27024e00bc23186571ed622845ba8e4120120b2c7208e1f1a86292a231c6251eb23f24720822b883e422a078c46301e2049c2bb802f0cae3dac11582b11cbe0b0e35b8a2085631adc506422b9f8a39048398877153e350c27d40f1805e118c32b8577024e0d2c7fd8f6b0b1a17ac2f690950456035c5a584a10ad219b433980bd01e23c6410282c305620ed47e28e4120e621f443b8b8f153e2cec165876b156632625a5cd8d0aea0c4c18a8139040a0fa2115c34b01ce0c542eb822b02392cee708899288c700bc37f8462966327a43eac9f70b1f15144b54463824e118c846901d083e163a231c65d0baa17ac2f68d15212a039c6c6804b0942120407a84628b1f42044de44fba08228321afd00b0d5e286a093ce89024d099665e89b6824f00bc09386530c4a30ec1328a2106be3e2a1d8c54f12d109961328c3b005e049c329862506be3d84805853708760ec433d8b8b14da2dc44458853175a2cea1d8c7d513810d7e0178265024e194c328834718d20ec46f981e31a2a03d463483471f423b0475f82f684cb00bc09386511f8a30ec01781270ca61944312855506be2d2c27d8265139513ee80584fb138225c46a2867b16e2214c59844fba01613ec2c789f120aa2dcc74b458f99e61f5227dc67b0fa90d7e1af89c721e226121afd00b09f622bc4768929139226d44e589d30a0a19ec2c7871b1b6a0ed41af8d25106a322227dd00b1c4a39d44dc88b711ea276c4bb89f11d2e2224443888b0b1e2dc441f8baf0a1614245a88cd115da13ec39e843f0ffe124a74bc7190e360f2c82983cd21d139d673a8541136d39d68238cf39ab220d45368ab5107e222c6058cf30ccd389633d90489877177c09344618d6e38ca1d8c3471875049e093802f0762195c7b543b1805e197429c85371b1a114c22786ff07ca17b41d88f7287cb2edc44c42c788422762109c02f0bda195c2f590951db203d45b78461151a15d404782251eaa3fba079c65d005e14dc22784530a7232442f68d8d01e6084c5db866d0ce60f9415882c704f609f417d4127805e049c4f389f50e5e282c0178a210a82275c32b89831c4a3c9c50c901516fd3896510802f1922424a093ce251e4e3a247208e75141a049c7194e898e5e00ba73ace25005e189473a8657083e39de4f489d908423dd273ace250c4a107c7ac4e259c4a277c4f6802f1cea195c2a089ce9ceb26f4017897b070a1fbc64889a89c4b00bc3978e249cd70afc6fd4e25805e389432b8e5f9c82350e345841f13d2350c4ec4e5d893a396e2c4856c9c4b00bc3978e249c8739dc3834e259c4a00ba720d08f138d38966488d99883e42323fec0110ff9350e7c18670997b25d46a189a28a9315042a44ca1836600f2648c3470bda41fc68a85eb176d32164158ab5186530ee6348dea974f281c80c8d8894df21f438448a193ce26dc4f189df13d2045c3408e3284cb25cc4e989c9136a26842828d991765055e4fb86c113e1049e7a28a0c822f278c36089e8816b162424c856c813b0b4428287610df22e0c5368423083a183c3088bf9088a07dc53780b5147900be3128117005e02744e18a1704ca049c32a89d502ae285c50e867b14221abc4e18d7310fe210c332848b080b363456e4157943a19ec50886af13e62b842208835156a20fc3338a1d13ca141460583611941049e08b809d04ca18947a7409d8bbe00be32d8217022e270c01786250aaa2284132811702ae198c5088a090cb6270c3128a1d0d1635cc1c2887d10ee2f345c7874f159217d4202802f0daa1b4c65683e1024e01b404e4157822e055c4e1865b042e00bc312855511431cb44504029819200a25a7c83d109d22865048a170cf2284435789451212232c50e8d73070a37ec43e887f216e29ec5e682bf171e2ebc421824515921bac57684b30806134c6c288030f32017c3a2800903a20eec09182cf1de5055e13281568cb310cc3b54157822e282450e868b138600bc0ab8a4d0ade048430289af03830b441c28d73076e0702302cefb11421caa0abc1171412287434589c30c4a15dc3838fdd10fa055c30244059212232c4d782d1076e0da41b3876b0352) (q (ReplayFast.packedGroup 6 0x389c1de8e29186212f44438ab50f721f4278dc011002a3c6a791c011002a004c4134f1b8026218a78cc6af13c53bee4fa8cbd14410db61b680dd138627cc4f2850514221cb450f8c4b0d6e221c5d647838eae1d6c39a8795018a0ba4176832f03a50db606e89c3143a0dfc16589f313ca14144a288cb0aaa1da437c88770f761e0c3848abf159612f429082e905da0cbc13787430eb61e043ca836d0d16074a6a7c68f1a9d31fe66a8c7e85231ac41484ec781ee3b1a5bfc67916fd2cae19d8b2a86430b241904a41802e2902772c3df1dc909de0c882769de718cc7cb4e4f8a0e393a774c30901c2037c78d4cbf97a232fa695c09b1a5538fe09e8e3e8cdb0c743364b2b8c7a2caa436cbd110d92f363138bcc8fdb17743f640c38c4e030a773c08d1f393b3600a8f1884ef023413b48bd85ba22f20f7c62d03dd240e03889029ce717047394de9859637a2710c2c91c410d7e306835e8e530b2c81940858e520212462c20f11893b061ae90b894fb12b453e4d85895a3612030c28300c13afe04b809907fd07ce35d81f30c213a5e35d88a90c2139de35c8a3c8d8b1b1473ac1f70c2138960548f6e81bb1cc406e4c73877a2eb46398fac9c2b28547b08633130923ee14788fa98371c3c60d800a9a8b105c2f74b4b93b6256c5a089a29217130c35343a78a720e9c29b422b9372057e2a2895681bb00bc11580dd0a6e1cbc21d87010a720c6c06c890b068e0d442ef908d201635145d688890f92314c5a589b1135618cc0af4d45937e267c4b883c303e218cc5eb490b81ba08ac29c890b179703d4861490b81ba14e406c822b005e1c0439785df17760c6c4858355211a3f2c8268d450cf6262441c899e92172f2c4e28a131336288480a89691362242c83a4bcb97762f2c6a28989133e270433d88389a8b402c5d68e971c6622246a29002979727a44ce89c712d63edc70a4a658c6218cc4b9446183c2408a190c0c70642299206ec02f01ba271450984610e5e28841618bad11121f245e58af913612f2e5e58aa51305118606e89f5138a266c16589e70a0a284c3978a21188e41d206ec02f01ba2be4115872f08c226fc4db89b91e92271c6ccc99f0bbe36626dac63316f536661e186b70e36221c55a8acb107e22245b888e9124a22ac83589c10b0619ec60587d70cce0e5c16a82d30ebe1d5c3db87351a7a110c30b446184561cbc2ef8e771d12366464c8fbf08c136662c7900b175a38cc4448d992005163e4d9903b05a2354206ec02f0e5e03744a78e250b1e255c2a289b68b1f1cbc01780dd129e38942c7898d155f15144a9458f929e2abc2c789e8955f3ac408440dd8456177c5dd872f01ba22ac49288e91e92271c4c4899f02af0f0c18e8db481bb1cbc5578e8901ba27dc0ab8e7513e103760178ba701b93a5e4ce8a631cea265a744ca15141e402c73a4e7793c227a44f181171ceb19ec7194aaf955e423272fc95312ca3be44a84e2593b626e445b893111ea263c4fb8d3112b9037606e8d5d1346229c49088e5133e26cc4c389551a630ef46984d5d863a0c9c4a940dd977603744db89c71312267c49f895681bb0e1406e8d5d114e248447289b3130e38944aa4d5d876e14146ae8b410fae1f1a6aec95312d6226c46c89151b690376459892d11e227a44c689a31a7e256c06e8d5c9c230d4c58f4b5f868e2c7a43ac7b50e5510361aa8b1e845708ac206872f0a6e10ec5058a13138a1a6e51082c320622192206c22b13ce27d42828a13138a00bc3978a2120ea221c625899b1c221c02115c40d0e5e21d411588bf140a24e44ef8385141a0ac480c90771c662eb42bb85850b06238c33d8693110e021479c875f0f72403c5af856f0f6e0a1c09090d4845710347b5840d0a7214dc2938555089e08ac3458d7310ee2a7c3a7872f142a1a6c07a88191c6617b4805469b942a405c49e89010ad61a6c1e58acd220908ae206853901b200bc397822b083e1a2c84389b31ae62a94168887d1a8a26726aec2d1063a3572206ca81081a27b42828a05137a00bc3978a0d0562406438d88891b3208ac4d44d9985a21daa206c40d10eb26fc3978e40881b2a042068d9910ea27ba206c02f1cbe36644a7868b1ae622043a689ab03823794090897d009215bc2ea840d0911397e540802f1b32230c480893d13de258c34583850e1221f443b87c9153e2d044d5872f142a405c5d6900b1a6226545528c909a630e141658d3096830b441938b409b3300bc6cc872f04571c041a58347045536666cc8f050e5e27da6ccca81005e1cbc72f8aa51b31397e2828bbb1cbb1dac43e8d76950327844ef911d0e5e27a2206c487081a2a02712c3bd1a611f4665b87d106d138461a383512125377688e89de9b6b1dac1354d5d84d635163e48e209a630cc40638295852a09aa04fc2d10fae1f1c04f4cf3863a2ab265ec505191330c461dcc4b110d034e05c815901a52e9e1aa870096972614629896e9567006c0f44a59932619e44cb4a4b93262f744b640f1868e37aa017c02f0e6203c2520c0f51a29242e1bf8a8291430b0433c8bfe8f833b6c50d40f39a6217da078ce8901e22784079899501e2285407889bf005e042432b87c113a103ce0788a13142a26fc017862501e6283c805867b1216194c450490b805e03c44df8a1301e6283c4f08625140a290432b89d10842) (ReplayFast.packedGroup 6 0x178c2f0801c897f40f41da88190b1215dc39885df0bc6178400e813d0aea122c25f8f8b09d628544fb89d9143628847db8c031e1a35627c5c889110e2dc455a90e0897f0d1c7c584bea07b177c86b85e31dea40f2830c87d1eae2dc44d28d5913414146805871b1112221c5b88ab51fda212e5228f50904f0d346e0481994d2177c2f190511dea1784220c3b5003b212c4138819003a216c22090598c623f52828c5df0bc629a481ec5e11096209c40c801d10b621843e0c4410c621f0277ac5e30bc2430c77a503991920fe206bc731204a04ec81e8f4f208e2dd406b88e309f63d5c38385770add3d5e43b8a9f1b3113ee50a84fb0c4e28326ccd00b161d318e09d90f681af40f4047808d0e62366463190390b1216347fd85ed04a242540418e3f0746035a631c7310ace366481e8f4f16ea4094823808f011a318c2bb8ffb0bda094484a80831c7e03341be80bf2091318e0c2808f1eae318c2ed50498e1621f45c790411675411e4d98f5b13554106164831d1b29159e6cc813b21ae159c0434d99811a023c6cc503d8bbe04ec04790390b1215d42f084a6a07304ec2b7503394d216245d25031a1ae30da815c35510ad409609d83d71a8e3fec87b502180de0eca7e4cf271f9140763458a0c9fbb26544ce8f411335045e08b89e08eb3231c48289410eb139f645f88fd12721d622e1c0ef069a3f7462f42f18bda00fc09e8af50b8639f400880bd05e23f7e88c83789f4f14e407490c29483105429b46759f4e19d2179cfdf068e29046f581b70076178483f8ca901a60bca807c95b13ce26341ca8a829fc714dc29c8fe308a6403a14fc65306a20a7a80aca8d15c62b02808c8c11d892996532897d0c8a2742807cd1b1c4715d4711856ea01b28644cd8ef713051f061e18fd481e32854506898514360d7c3138ef70f8226740df80f0a01312142088e069c170f547054fd59faa2d427fbc97d1fd719e45ee4bb9941e2ee44bf4fe7863a0c944b64bf78e26133c7524b37863a2cda0b1c16301ad1c863908c090e422fdc8574fe38a6e14e42098d1b0ae93f861ea83d71d990a0e14183b2962f03bc58b4fdf98d203bc1a68c5f0b7e43ac68a4fdd95c60c5201dc03b007a0c527eccc6901de16fc388853a96ef2ddc38d4fd783c23d0a7e4ca0512f6282c5038d1d8c6634727ddc3d91ba53ee616a873c9f2f3e5c50a42f385e60de27d7c9df13d2278c5bf8974898b2814506897b0c661312390d00b0e412bd609e83ad1f4e15d22e3cd3700262bd42e34fad86a2195c7624f4f9e9e27827d4d09314413e9e24e83a298731abc7c64c378bc6178461c884b10be200461b88189f3b01bc03686a8986f1abc33d8f8c8993433409e8c3721960bc405e44bf874633dc17b81e301a6432a216c4bf085a13248874f979442286c4d989851f6e0d7c7c6c6331de620cc5ad4f8b86a60e8c67b82f703c603440394f839fbe182a2cbc8c11c1e165c4914f759a8e096a7b9c3bf05720ff27b2c9b11bea275a7acc9d91bea26ca7aac4430c1d3d161a588569e5b25d419789a3206e0b246b74f058e9a0ff2699cd33170d3ba616483c3063a3ba2744c2b90dd938a61ee85c69a6f2d7c09e8da28b8f04ec2b385c696db34dc4be45c7811a171c6cc8b6c9c4f195c5d34d99894642fa5afc5eb0b4d055e16481568b1f0b2470f44458b22221a132c0dd0b6209944dc89bf13123d244db89c7088a1cc44e28541136a2d7c6cc89b8888b03742d88731137e39044e2426581ba16c47a284450e62099450985df1d1109962c780dd0b3230c4444888716e22ad41328347163e389c71485411e0938a64eb83851816177c4e94e2793b6389c4e4426581ba16642c78c31110e2ad41328e291e0b27d41c28c0b0bbe27c2714c5df0a0a30c44438ab5189226c48018d7284cb279c79582648b1f03742d88c990b1e0d1c58f8c9c8b1f177c2c74445888a38a43988a129c53281406e85b1142a16643458e28888b3d1439880dd0b6211144fb8d439e0a27b2222cf550a0a03742d885af0b6616647ac8d4318622224445876b175e150416c82d71e5a233c4868a0b13ae0b0c34d8627088a110c56887391306201c1608bdd1ec31bcc34684fc9e5b30c44438ab5068e3b341c28f851e5a17ac1558a8d0bda42541f280e715a2356a6a1c0dd0b62288450683851a86189c5688c91213d3d667ac8c491eb740f44d84f59944228344d983850d160b446a887089eab1cc406e85b11e9f37744f44f4581ba16c44ce898f0b323d144c685051892261c2a0898b1bea2aba7a2c0dd0b6226744ca8993083e1cc44cd4c4985a2312214fc1e10bc608f411c829f04293cb67618313181e17ac1f24f2b86a2215a644c1eb1a490db63e8836d0b62270c4f289f30a0a16646448a1e9ddb0d247764efb8a82274a65ec5d31b151f461b685b10b321f444f089ef137e32f450a47d186da16c42cc87d113723d244e389b70e623bea713c6b71c4d3bee2b489c505ba423c35b86510e3222243b58bbb02bf253c0af47d18e621f42713c63115c11f461b685b10b320b2c2aa87d11df624c44fb88b711ea27d471383bd06fe160c2c28c311112221c3df876b156a1ee428585090a3632dc1b382ed0eb606a439e4f29964e25aa77dc50505963bec3b488771ae632247db868b0bbe28323e8c2cb125a22cc4f489e706fe)))) (q (q (ReplayFast.packedGroup 6 0x58602483551b4e0fac0488160830301a41da801d07ae0f5475984170e62060476685af097e07640784181803a105c3988eb3009601a41ea83d7076a19442ef8917030228544ce89851f6e0d7c2ec4181809613ac4438ab5127e1c1c2bb83a90faa16bc27f84870bb613a40c085708fab00543ea493f8cf63e444f149179426288450c8e09130613fc319848708763f523eac91f1bee004c6578f210bb318cc0354417803a3acc03483d507ae0ed46fa894f0e62189476685af097e3c9c0ec8a15144226744c2835f00d50766793900b01fa040638d888711162ad45d78709072a292a07eca131416266c699898280d301a408081d90e62411c7a787d5104e141407e84170a8a1f0220bc99b1b320eb61648c4681fb04040ec87311e9e1f540ec873101fa0954034810104ca0df41ba4265904e411c7a783ad0f820f0c1908f411329076607e808d012201a4080801d0e623d3c82381611f5220c41e188270a0a105c2cc81d904c9105e8238fa90786105c345841f0f8a0e544ca4417917e23f449c81571325076686b8b5e82c3195c02483551a9617646c540fd803a105c39880690202076436d80fd1d9a16bc27f90d70b4e42540b0837706ea06041278ffb0bb50586793904706fa05842ed8577122e3264510858f1339245e823900b075a0f0c6e243ad87860eb22d3c4ff089a434480341d98e6204040ec441780d2040400e87311e9e411c7138fa910620f0c413850503b20996793900b09d62224445876b175e0b2452541d983b23b342d790d703cb17b420b40698202007475981e5011a09940258731050603c4805806916d203ea034c2831e4e0244759831903d60a94196837520120df431280691f910a0e12a85eb06f604f42d34265929e0d34398862506220c4c60781eb054a039c84a83750bd60df47938fc9213e402c034d00d00d22654035897c83cb3acc1328731204a3b342d790d701f6079418c42659d660d3418881e583760842080c01d0ca21cc408082830096099404885df1a9617542e78a6903ca30da132c28302021cc42ef891701fa09942d79030922f409477a90d70b5e0042141c101003a3acc141808d01fe23bc09e80bd02c63f7a477c5e10bc60222466caaf131d17464ca8609141d15ce57b80888507007475981010e6203f413285af21ae17842f1808a83273e7414140fd8b6604ec86b80fd0326175c87b41d98b66159a080c731003a37d408081d90122177c61b8019027a3f7c6a3837b076601bc10acffb094e15ca0eccdf50e62076410a85af21ae177c61b4215923e3b746fb8923195e386c1e182c903e21adc5bb41d98b66159c81841019bea1944024835503b202346c585d321ae040406a41d99d8a08540ec8c010ba208f22b9c3710ae5212e1bb8375026e04f465490788fa32784796898c8f8b1c74583870888830a0481f443593da22fc47e8939132614140ab442d93ce0ec44eb440f9ff643721d6c9f513ce266c1908968849729a4129824b21ba0222132ce091da23c6c76e8923103a24fc48f41e5a1ae3bd200ec6fb003a035e3e88264803b035c2e6801c81af00742d785b30b3207942168435193a1cc47668f4f1e4e035c413840f075a0df47ef8545026e04f43e0907906a61c042e9865d045e362a21ac01d0b32079421687311e9e2dd47e08441104e15143e083530b6617ac21a85cf0ba61c046c5865d045e3d0c67b837d122e19dc1d64441a08e3d3c2b58827111214145c78b3b05921daa216c1e5003a16cc2d78599088232743988ecd1e9e3f84793882716ea0e1c2078889110e0d1c7618b8f16e22ad4532842d18663d1a301c34b16aa2b8c189444183ca00742d785eb0e623f843e285ed1b8e4252216cefb13c50eb62b58887156a1c247e241e58e6200742cc88cd009a07942ef8fb51e5e402c1c3888916e20eb414f8a651ab641521d6cf2f070e221c55a8f3d1f6a0eb4207870518163e42207c3871112221c5b88ab5109507967a288cd03ca0d1c6f586030e01079600e87310bbe16647a28a65193a0e1c4448b711fda221c55a900b119a16cc2d78f511cbe291433b88ef0dfe00747a285af0bc617840f284a71b8e110477a41e580e20794305840f085a371c7b348ef8bc634542f08dc11c1e15cc1ea8fdf094e351c81048cd8e6200742d985990bbe40ac02788cd193a035c39088ef06a632f2477c887156a22245b88f51148a18248018db112fd23361a685d3023a039c86148279a8627ba40cc2c91bcd1f064b1841f12c113ee0f1903e875b035c7c584eb181242bc8308baa81af27d45098a2113ae28643e089b0803b1cc400e8f4f16ea035c82383ad1e4e13ec7ab8f850e0e0df42bb83c320a229a42b7856d026e41e40db8d44875b411c7a78b750bda105c09e90d714d20ed42bb83ad15ea0df482480bf017a0364385887d171e1f2459b8b3a882f17ac84a40d790321cc400e84fb20163c9c7a78b7501ae105c1da83d520a21c6c1a38887156a3e14383837d0aee23bc2b690d10bdd105e40c801d16d21cc427d86db1e9e2dd406b8417212a06f40dd837b0632209c1884417a0163c9c20a84170aea15b42bb870710fa21fc5b88baf119a29945ad8f47083e25f2466c8cd0baa401a40cc731003a12fe2f585ed212a04f486b857509423f8200ec8190b12177c06b903d097e0fac0488ba5076a) (q (ReplayFast.packedGroup 6 0x386486885e922111a8e1ef872a8ceb0f841ef90108cdb0cbc4a8461d872a4102015c39500560b2418e8aee8c373ddc7e4460395de00aa2d9c63d1b790f8e3da83e315c638122d3c30915b23b822c8c6b11f8500f601f803d0112188c2f286e08b1b0d4c44a457387b6399a22fc47907ed085639781d9803a07642f485e5042a04ec0c8858c8227177422b90090a761c04089804a854f1f2459b4215803a117c30d864d0c4a17742f285e703b216642d782a70ae604f40088fdf027a0044736873107aa0c3c57b8d4704290a9e0ec85af003a117c325864d0c4a16642b9813d00223f7c0ec801d0bba17942cc837d0e623c9c15345738bba17a42f38d191cf6216c450881688bf00742f285e90bce07642d685af0b22117c2b98ae304fa188a2b9c5731d26188c04482a515ed15ce78a82a90ae5164600e81d90b9e17342d785dd0bca17a42f387010e62164430e803f1d2604f46e38fdf18ea129c2448c3d061d1646243847f1f4600e22c6c08d097d13ee5cb871889db0f0c4d844c9941a18ec4ec42a7886a0a9c38444c58e161a2c7bb44bf9eea0dea153c87d10ee2e3c54f85c503ff27a450d8a0d0a2a27620ecc01d0bca17743988f270bd2179c0ec90331a320224043885f10b6205c3708f211d261644312864d10a22d6c65741d98e6200742f285dd1e4e17a42f3808f0122022c09e90d714d215d41da83eb0aee13b427482a70c4a1934325861b1cda076426284bf0e0e07fa262c1d9086210e42628d48897f21dc54f887f175e3c9c25f41d982c213ec21c84311e4e07646ab898483b313ec2188f270992291443e8b8f03b113ee27d8589a01a282a27dcf2709f62674035898489f71c6c4448887171e2ad47c28f77099202044cb44c99e4e0372262c4391f5e3c9c0b0870710fa21dc5c78a9f0bea076421081cd12e512fe38d8445930a2f745064441971e17ec172876a83b33ebc38d84390102076221aca21086a26c221ccc8b141910d61e18160882f2ad46db430f80de30b2179cdb10e350a9e311830f0e010a0e127837884fb0abc37042798d6219e4118c66521e61c6a0f2c01500263f4a0edc45d0a6d076664689d28303264c16489a8820327a44ec80fd8a9e25aa07cc6b113c503c61e18b7681cf0d2c5ef401d8e5e007206bc0d71c1e180a06ec887156a291206bc34b1c15035643e8a46817b01241aa80d48077107c4e8401d803a16b406e85390a6e1cc401d8415017a114c56882f301ae411c7d480e71f2e13148058d99088a2ee2073c5ed15ea425206bc5df08ee30da05ec5ad01ba14dc3f88b6f0b1216347fd8575074604f483c81db007d00ee00e85ad01ba1cc429c853701ae3d3c7ee803b08a6113c07386db16d200fc0de81bb1e2e383c07883b507aa03e471380bc81e3439c1ba837b04fa08c2073c0d90bda12fc84a8bb7208e2aec09e80e91c7e0c7416483b51fbe0c241be87c70f7a20640348f28807700742d680dd0e62035c7a7853708761fc42bb81011e4e00ec1da80e7082e076201dc01d0b5a037439885370876035c3f88577020206047ec8f2716de15d409e8ffb218a3f7401d837501e229941be900b1f9203f4383887d08722db20c0cf271e9e411c073818103b3285421c8a0c83030f0c20b40e794423e64073403b8696374c20a803a820300742d680dd0a6e2dbc2ba813d0e62035c2f68a412129039e4eb8a13105e282a06bc5ad0bc6035c7d383a70bbe3f8a06bc5ad0a6e14e45b78575027a430a00ec6fb003a035a034c7c112d10076034810101ce07641da81e5003a1cc40868f97208e131480584eb11162ee45d7841f1fed007603480e703b20794080801d0e620a0c7ce818107461aa427d82790105060600e80690202039c0ec81e5050616242618dc703010a0e39886510bc630dc7088b1f027a13241d081e31fbe3e0a0f2c7310bbe0a0c0f283a30d5601b43ba84408507177c2f685eb212a04f457a85af0b663b346ce82a70cea3f7a0ecc0e7020201a40ec884b06fa0e941d190471f5207947c28877153e36647cb41e58b1212746e381e483b3039c0808069003a177c0ec42658c662d6a0ecce11163e060400b813d1a8e13220c0c731186d04365098a21130626c450c8d9916e63bca073c10100d200743988347204a2c7c380862501ce0ed41ea8fe10b5e13fc64886db1e4e169c0b0810d142a28344c28a1b06be2f746428850821b0d1c2758887156a3e14383837d0aee0bd417b83a90bb63284694810d151905865108a0b13062dfc50c40e7803a0d1c58f873106220c4c42583a3074216242808c2b01460be4073810d0bb616bc7669027050610a424d86a31cc104060348ad1003902f60b181d9106101a600e8069030209940b080bd076a1cc48238f4f02c620c44138505086a040464f8a450592354221ac68b0869099605e818100d20ed43988f3f0faa09947bb83951c5502f60c08069076a1cc405e81630cda177c20b84eb0aee22244438c630f922ad41f587d1054e23bc384837d010630da477d0031cc619ec7df88c7120a25040ab466d942a26cc4ce8985072a0b040f8866c82c7284c51089b11336260c1618fe7059203fe0f88b76817b1cc400e818100d20ed40b08f3f0bbe1f5420b857718c60fac07f82a711de04f4041816301791f564f489f7136626744b583950641105e2759001110d) (ReplayFast.packedGroup 6 0x11f423a824b0dbe1154194833b0a86134433d8555116624b447889b7134625d46b9887d10fe21dc4408b7110861d3438689e114561abc5308b8b1eaa14a41b0470d981e2faa22ac24b08ea11f436f85430cf626dc6b9887d0a8e2b544e48a3311ae27844ba8c0f08a91b7e36f8333067a0ca42a18f1b131a256c59989a28dbf19ec2a189b71ae621f456a8a33146227842ee89de88fb11f47e8465f8d22361a23ec6df08fa134423a865f116e276c4f787cd0a9a18bc33d885b06360ca44d283d90e19197e26887030a86151c45989e11456197c357867b07b2216c18d870d9bde07ac850870c90b735045198ab71a551c362d890d71756302c2bb837d18020c5a36fc47d08ea16c436b86c91fa2115622a89db134a0ca42ee89ed179e147c5cf44558dae16c439583b50aaa150c2a388b3125a268c4e4867b0652115427f85dd200e277c5918a31179e2e7c60f88710e1a12e44ba874d0576161a36ccd2b10a917460ce83fc88fb092c2608c6314be3fea1dccffb0ada0ee42b74475849616c439689e70ba23e043398a8d1c1211d47d2847c88eb16c46488af108e9174639689e70b62174415643a388ba4012156c72d1f010a8e33d85b1156a20fc5d590d915d9092e04685b10e5a0e8c1518a17143a19ec33981210496270c6b981c110fe26bc42183df0d46399c1568a111cd22bb42458e188ce716c4555424b85461cb450e8a17074616c41ed857317de2844802843b049621f45b88b8b0c622e5c4ea42a3874602342d882a307be1a8c1568e6916de1cb41d182a30b620f7c73386a3055a37bc18d86d91cd2328c7bc824b10fa04fc56a9005089e1bf4339803e8db3328c89242a387461cb415186d910b61b7c4638941138226b43f38a0f1cf228ca47bc0d915b91b7e33d88f70c5e29cc41a86de94e72ad45f8906b091629ca47bc5b111ee048458c900495eb22cc49689b7134628ac662485b812216c45da885a95370e144c446d9943227144d882d1076e0ca436c8a130c5e2db451946d993ce16c42e8ca4320f50a8e1d185b107b615cc5f786ad200a10ec15189ad141e18bc207c60f15360dca151c72d0b6215cc1d19005087611d4151862f1716346441a42a38e5a16c42b983a307b6435c802843b08ea2fbc15682a313c226ac2e88e6f04960e8443e840f15aa02241b986738bc6288a2e8c329132a17441ca855110fa258c3df8ad50a9a2e241b988d713a206fc3128af512f911d650c89b1142618bc1b98a9b17150e8e39686d9074611d43398b6906da26625b4cb691fa2337633d90a91bb221a455a8d7320da302a5b4c9e713ea2714509899b0a0a3a32339c5b10d460ab41ef808d01222da223ac5b107461a8c15682a90d5a0f7c36c872d011a435c1bd84751dce19cc50b8a11143a26644c0867b0bb119ce7c08cdd13de263c4bb862f0ce533762a189e313c228ac4c68fc712e90e8e3968cf713ca285c4f989af143a141433d83a319ba270a1d1c6d919ee284450b86af0e5a287433d89af13ca16c41258e6f10fa21fc6068843059219944cc848b1cb60e8a67bc6d90e5a33dc650cca1116e24c44dc89f5134a27bc3178cc499ef1b643968cf713e227d44d289ef0c5e0dcc4348d19956a092a67bc6d90e5a32862a1865e849716c45d58c0b0aee0df4125465f9166279c4f189a313c228ac33d83290dfa151c357886910de350455a8a6d0cbe34aa36cc72d0b6215cc36c86a30bba3c9c65089e513e626bc4e18a1d0a0a33761688d511ae532867c08cbd0a8622dc49889b913da32844d24cbd916624b44db89a313be328631c8cc48c4318846dc45c1811e11742e084991ce511f623e87b517dd324636484f10a6d32360c6818916322a5a0f2c01103c931fe66a90ef18fd165e35d8e748acf0bfc1ec8bfb0ace165a63ac62f0c212cce1f088a0913317a444c43b9826e2cca1b0c76905b20b5c1dc82d905ae1ce4004879d10062cd4121836118c207e261bc1e11836408a13ac27504b530ce0f08c2d869e0bd23f5c7eb0f2d30ae15f867f0dd92d3e33c86b504862d6c5a78a7e914303ac4504c0f84123baa15ec67f057a1bb2147c28f06cd300e2a188f4977306fc05f8d9e909723cc66e8980905f212c41789d4974b27542108a08972f2fcc35680912066022429b843b0bc6288c3074aab8aea2aac29b4b6f9c322dbc20985368c5327844d189df0c520dca5bacab50f720e147644b6f81221dd4105808896db21bc4338a6d14aa2e2c184843b1bad212e31c884a96d311d423b831888eb0c4423a831896bf35cc4db401f883a18f400f80808dc3193c3704b55899a1bf243ac87513852cee1048e9496332aac2ba4af784b6349a57ac049046d082e1ef820b06312bbe505881f130501860308e8095b3183c5094abb9ef63952557c3df1ddd2aae27484131c452a3623881890e55092e1258b1894d32aac37e4a5f87ba04ec6a34a41a136002c740493f932e302c4cd49179c5232b247bca13137e07044d548ef99aa23dc72348a1868a0c4a43ac9af14be2d0488589808d5318bc35446ab87be3bb2354c64113a117062e0809108ba1aac76c86a890bf282c4cd8d6d1305216e3ba8538909719044e7482f8c7628223f8c63914151f565ad89828fa329a42f483168eeb36342538e2300de384a370c2070c451aae36b88748c070b241ca86028d53))) (q (ReplayFast.packedGroup 6 0x1247fa40ad810a020c69b8916810b020c05684a1026602140b4c5b10809021604180ad02d217940d08235010a21a455a80b5957e15dc52640858c5e04cc2d8802f17f6021405a906917d2177c21b8c2909fe2ff211ac083015a04cc83841a1846a020a0b4c1330bca06841564133894216c42f685750bd605a2056c083015a04cc0f2c5b102762b7407b81e48267020c056813320e20ab411a82590b6204ec1448333067a150c768898f16662572144c259146621a455a8d730d16150c2ef89ec84b316c409d8f1b07c20964199833d131a22844ad4259946621a455a8d730d16177c4ef42358bca42a209dc6d50d4504ce2d88d370acd02b604181390e5a04cc2d8802f0aaa02b456e8d8d094604ec4d8899f13560e1431782591c1e1b545f783b515c60a8411a8ab5157e15dc2b785ed0176218211ac7e110d243ec11a8a3284b316c407681871eda15bc43485771d5908d618d8a251d5e08ec11a80e903ae00e209dc5550e5a04cc0568add01b20ca409d825905a20edc59f84590f8d096639681330aaa02b456e80d902762bd419488ab124a26fc3178a3310d221bc433887110562ad45368a550e9a096416482d30cbe2b2c144830d1c8e07c476b8ac90bbe320a144c3b5060a2d1c5f742598652036418483b517de1b5412c80ed1eb904ee1948a13138a28cc1688a28815b198c7c08f0915ea02b4168901a815b2bd4194836110e21d344338a5510d21ee409d8385076e23bc5de8b3f16ba0d9c1b481ad015a0a2209dd01b15e904e62f28082826734dc2e38e291e3600547078011007e2a5c7cd408381060acc50b872d143a04e480283a30876114c50889d5054618c441a8b8a81070acc50b872d143a19ec09d8a110d5e020c4d78133130218cc16082651da62f8c42889c306fa20fc693824b847e199a099c2b3010626bc46589e5142e04e43968a1d13e604ec50881330d5e19ec268808f121216c42aa824b10fa21fc5c78b7110862bb4333848b03620aec4e1836d05b226642218a0915fa2ac215dc2b313ca285c09c872d143a27cc09d8a11026619ec3578083135e092c43f88430cce06c443e8aed171e13442d8855506ba0f6486b82bb1d06282215dcbaf0c4e20b406189471b0a4394123424b85661cb450e8a170cf604e4047824b0c122eac6b989990aee270c1a183a91f760c5a041c2b3142e04ec50886af0e5a287433d80831f1a2602041c2b31196279450b81390e5a28744f9813b142204cc164899905a2270c16982d50d5e19ec26889090aaa0aec43e887f171e2dc44218aed0cce08fc2218a0903c2020c1d083b88107020c78e44758f6e091a221c627105a3d546228d8485770acc465894513ca285c09c872d143a27cc09d8a1102660b444e182d305aa023c484824b1756302c32f8acb0aee0e5c1d487570f5e1cd422182bb1d06288a15dc6af0cf62e2c41a8b71107e214c333825f203d04ce35785050cf61dac420887d026504ee1598a170e5a287433d813909a227944a289090b621b5c39583b502760f644e183851ae621f443b8881171e1d3c3a6847d13020b041fb83fb067211fc16c84750cf635cc43f8baf10fa2e3c31e8855169e0aea23fc36906ce090c0a2447d981e177423e44758bba282215dc515003e1a0c27e819714a105160b68145197504ee09d85e90272179c2d886d70e561ed4159872d143a285c4f2885d07721f4409e80710aee175458c8bab0bba372c43e8a0908fe2e3c23a413b856626bc2d881390dae1cac1da89e513e61cb450e8a17128a2424312813b13020c9416082bb05aa0b4c330887d11022e3c3a6814b0b82007e33d8683003e17d2330c2b313020b0409c89e5142e1cb450e84d1128a24244658c0b0cbe2b2c1cb875b0e7a1704312867b0be2107433085f508ca20ac695864990a21bd215dc2b3135e260431285b102721b5c39583b5142e1cb450e867b09a227944a2890911960aea2e0ca090c923fd2274c4f710a90aee19285050ed61f5c70f87e310a61f1c2c2858305760c24608889c82770acc4f289f30c9e3fd209cc24b056632b450b85b10e5a287433d84e90ce632340908a8d030e04e409d8a971386116c0e08bdb135d13a6159872d143a285c33d84e9138635cc43b89e513e614141258cad0b82445c15983e10cb326644508df88b830acc3968a1d142e19ec6b9887d13ca27cc282865889d313a412582b3195a0f742d8909889d30acc1258cad0b620f7486b8e8488fb282423ac51513a911662d88b74877316c41dc41338b6204ca1b0c543146627ba159c475049616c4159867306c211642e085b114863dfa22cc9e30ce616c409e813b03ca0e8c23e8a0f200a1f9c22c8453007e28cc4e98869105619c42f18a0686c30acc12583610ce616c427485c1951a07940d0c5b103423daa274c6730b62170482281e486c30acc2d8824b0ce604ec0f2847d07460d8423a447d8b6232421b0d005087613a422990650aee2eac43e8b7115aa0d842a689d10c5e2e2a1b0c9a314560dca159cfd108fa11d438185b106c2276c4dc83850cf6302c43e887f16e22b545d785510a9a25744e58675005e328466e89ef0f9a0d143178a6104ca407c66f81eb0566380233ac9db0a9a272c2a8895d0dbe0c6c19983290676263c4d289771daa303c024864f0ce91b7e51885dd13d9115627e86ea86c3) (q (ReplayFast.packedGroup 6 0x28e638c871b0b320f0c6348f5a94532e3c40785f90a4a06fc05f8de28077275c01d89ce92473554026491f971e203c3b58a85116b0b94292486186f20dd40c483ea8f8b1adc34c43e5971627f2116c3dd07b60042113c98b044715044c7418f84ae0de205dc96b0d62259205bcdf9124614ec29b85ad1d7a04fc05b864f1bf2248c29d80f50032005c29d85dd06b20f9205bc9231bf204fc29b853b031e006405b80bb01ea17742cc8e070bca012c113822d04460bdc75d837d09e63ae4008827d05520dec43088b50016159c793891f0f8922d64308eaf1169218651c89c2844f00644918df9027e14dc29d818f0bba381c02585e5016e02ec07a859901460bec18d822706fa3aec35684f31d72004413e82a906f6159c45a800b1e4e1f1448f8a1d1a02218248fc551197a279a3e2c96b0f8a25a245ac501183a10647ca88b514723db47928801123e28a48214a3993ca287c4ff89af1453141c6244a258502079a491cdf908ae04fe09f896713ca153c4ea491f8c7227e248bc707144123de5e888be918307ec18348b590d2219c4158a9f185e3e22458c57b13d122764f4857b140521ee527853e90eb16745004695956a18fc51e873b0d2a1c1c431c4b510a9218650e84fb143d21764fc863d12f1216e505863d130520761a58da0902f20042a1863913d9200631c89de8ffb26e416889a48fa30d1462f47cd8b7200423dac5071c3d1e9e1ef83e1167600423ccc5cb0b920042392c71905361c72386c9b30d32269236fc6e707fd1b0e1f08010811702441f5408993e22dfc4bb40878116022404380108983369c1f54295935a14544d44127939e19e44e940bd980e277a01fc65f0e7500f616682cf0e7a31947e7876680731abc132401583e221bc53686350c21004e1e1831d05920a52008c0bd0026005400880391c1e230443184c11da215042a28f23103a00f408e8127032a40547d6858d124600743978caf058221ec76e83250b3a0f0c5828c5907f900f60098011002a02f443184c11da215047918545103a00f418d834d06a60d54491891f195e0b24160803f0ca2192c40b8df7039a07c410e851d0f4d00fe05e8013002a004443184c11da2151440e834d12460d4c48f82c906aa32bc18d8039007e15047918e070bba00746fb887b03e21b0c3978edc8d8716745bc44c1802a004400988b4817b004c0088015116a1304656403d807a37dc05e862f195902f601e8df70c4a004c00a8011007e00e470786270c6218cc3fe8f231002121c759829f10c602f440e85451da2173c7e9403d8026005400886c310ba189400a801100261cbc01e46c38022004c707801511623602287c50f0fad1a8e22b90088ceb0eb458246739dbe3b3a330c48f0d86199232ccab90df9181649a802f129917563838a3918ed17466748a6e8b8f21dc54f89068b83085450145b1993200bc15d45759ace26c2221c3b506ea159a15dc4430576276a2b3cc971d8240d2250c9f914021a044fe447f93ae1084505447d8af63df222cc3c3134d110e15d8be6886f064429c4405931637a44da4401872a36421f1cb0507860a9c44443b9937a21944df43a393d20e8c2a68a1e87531a3460243a388ca2e3c39884c9144227a42a7896b08ca02b450686710d16285463b82a113090e360e6863d0d1633a21b6c7bf101e0cc408189e910322c9c06389b30dee0b2c17789c703b2280c75989850096073450686510e6228842bd8b310a4a106424485cf0bc60e9a184c43d087e28fa133c401088d08662fb86ed1b92099c10c8ed6836703bc1a283a50fb237b417b82f50b9a03340d9830886431ef43eb842505de0b3c39a83930ead0a561ca8294862f10ec70142b587ee0fe415a838c861314f42278fd2858f28445308a168577141c28289ea8567209c4fb42ad837e17e2055c0ab029e2972151c50714050a861aa8da0851308d412ccda1003908d61a5825903b2325c1a8899d136627a41aa896b138e0dfc190823513ed09661a8899d13d20d2c4d9835512d6031c501873114420e542bd9040846b26744d982c912d627a40ec89c706fe2c9c3dd8a5511ee38820f2c72f138d06861ca82c11b5a0fda0b4c39507862ca413588810f7e1f243a682e71b5e35ba09cc7c904d504ce0b8816f061103b6160814b0ba102d627e81d10f32202a056c9e9058e283204ecba513c9021633c8f3b16ad00be397802e810735cc769887d12fe25ec4b98b8f0a2900be2d880830cc60214465890913ca00bc36984a102661cb439589c3143a0ed40b489f3070a02d4282887d10ee2e3c3a781391422177c5048a230d162f3456485f50ed606ac79c8575083a0b647fd81210e8209741b587b71c5d00be04280ad010616c401786050bca04ec0f28725195a0db432c402f810a1cb450e80ad138626bc1db82d1005e32b404e8add08b2036407687c7167e06161938966813b021439680ad143a04e479985b1005e32b44e189af05a20edc4f2808313e60db44cc809d0e5611640c287c7168221d44b389f3034236aa04ec16b070a1ab42ef8a09144639ac50889451212232c5048a230d160272017c0850e5a02b44e189af05a20edc50e80830b62023436a872b08b21f1c3f08de5130204e4017823515ba036459f831b064e0f8c4b380491ed508d64d789c313ca27cc1b68b411332259c43a83e30343) (ReplayFast.packedGroup 6 0x255c5fe8971009e1cbc160832f138e0ffc3e28195171a26e2078cc0717fa25c4160899f064a26fc0f889b50c6e040c00e89bb136e22ac49288e90e5e1cc44e38567138a1adc0788b7516662f5c16a82d31596197c3ab843d0e69163e4ab89bf13121cc4397858f20de2712603c957136a153c4db40ff8d6e03fa2c7c99f138e159c35b858e980b26fc3978e4117e12ff64df8bf10e5e40ac72040ff865e0b241e180fe97f73c7c522451d838e14742124b0f8d6e2c3a527cded18d2081452746a395a2012c32586a297e31cc44e24bef8c8621aa5ecc68f039e294a5cbc3c717b12e2635f8d828a3b1bdc28e4b478f4207ea0c4c5f70bea071c0c44a8d8c7226a2541c5e70bd22eda30cc6190e2124ce57685570e0d0ad619c82b48433017410c4139863a04e22d3c2c90b4d02ae01180aa8c371c0c30d49278c5e249a0d0c32f0341237e0c58a8c8c0718cc6bc4597866224ca0a0c6271a9d03d63138596810f03d404340cd819a021a09ec13d010d02960528086803300640a04017802e050207dc01701f5172e30185cb0b922b8c18988df2185180e3018a831d8e0c4a541c3e115c5180e3018df31f4128e651c89788c071f440778ded07be3bfc29c4327864e031c3014a3794420b0c276871a8bb3012451b458f95061c6a18fc991021226ea151cdf512d628844f4857b0e0e0e541b6887c82d32994151816302d226745018985136627a418f8b4682d3058c0b489a7130e25bc4d18e1b168d05a67f3858f193e1adc1648901127a230c4be8bdb02d1163e5848bdb17122e5a151c2a309db13b451042a384b20a8c2c78c0884b309644c340a7814e37322c7c6b7078617644b742a3933a280c4d982a313d215ec2c74beb8b3a0f0c4d24be7930625d4215897897b73c4c4f04bb58c6625e2579c543125929de2cc8386912715946618494827304e453b45c39ae21cfc44482d305aa1f245b8830d1126184a29ac34d01de1f4468a8b1521d503a654580e91d79132657982e688ef2ed430c80e90a75116e1a68c69146a117422d81910b85116e46f845b0a6a2f6a202c64b0225100650d8a0d1442132479a8b3c83b319341a581d8851335744aa8331130d09661e1899c813f027c1aa825883d319341a58d550bd201340eccd13164209ec0f4409f97ce007401781d90e6211dc20283eb05123c9c5f7809f08022fc204fc9c51ffa27d404f89b088032eec5f580c7066210025f7cbef12d1101623b87311e4e2f9c01781d91e7e2fac5f8840517dd2fc64f489b701f238ca5f7c96b017638cc4ab4405818e153c198840497d710c44ce8e33131111de5f5801d0b5a2b740ed847697d72ed400e4be7992a00725dec02f05112ed62f385e9010d01be03783e7213503c635b80f0972f18344b6899d193e0f0c5d44b8985920bfc3068e1b0786058c5bb8395206e07c46e2857b12f1035651089d9074603545064b75878621dc4408a9f0e9a2c14566871b07fa052c2d186bf1975175632284210ba92dbe3978a1496db0b245b4c32f02d10e36523838d10f9175634585d4969f41d45094b478af6068254dca9b12da41f44c94b3f8a9e00ea034c06912d52cee4c6854f13152cce34983971ac12cc61ca8b2705962c8e2a789b48cdb29343368952949b0cc419c896c8dab0e546cb46d38da61b540084923949a264a14fc653174e0a7c1a889229633123c7514afd93f6141c4f04af193f2141c4ef4ab992f2141c4ba4aab93462a5e4aa854f134129ce1de89ba82bb05741bb4a6f938e0b2c4ce42a3854627a252fc9ef0b3a27ea52ecd0513f1294631e867916b6214c56a8c251dee26644c48a5d14a2264252ecef716fe0f141e388e1123a18f433c8b5b10a220fc53f8d63091e28f43d88edb0396070c1234a518e2a0762526c98b0a2a26323fbc4dd048e1edc3fb807f0b4629f251cc57b12e928964e9905d1b49249e31286330c1607844c047ab89a6339a2e9cb8d01de174c29c45bd8aee158225dc0d1068a0bda21bc5bb086d12961a98cca888b191419c82c1070a0ef43d58926886f16f400842eb9b760bac00782ef059e0e4c6a94321865e0734316882b0f7a2e1c2fc8dbb05d612ec20e86f70641106e67f870687d7193c75842f18c4e1ae485686ea855f17c4222898509b218f442a403f8fc621f47238acb007d095e38d8dc5110e15ec55a8db713f1022e047808a849b26444ce8987131e26342ce857b1c71062639c841b0e7502e605c82551fbe0dd41ea82af1a36062417d82f7012217b429d81e7144a17ac1788071094a09320c4c0d31fbd02e605c8a3905e902e61a381891952095c17d85eb010e2edc05c837707d610dc00843eb811e29341f5418986ea0de443081891a360044526c5c90a7128e665482f701a60de2499c39512651d1e1ea8746843b0b0431e821c9453023c04883e88fff1074211802716e2141c57586b710ca1dac71d8719035e221c44587d3107e2ebc3c7855f19de02c426d873d0f661ffc24a867917fe29fc592825e923f06bc31385790afa08643ad8d530f3e17e476b82e1123d08663138d4f0d1e086248fc1af1dae0b2416f8e9703f11cde6d085070c76108410b85f10e5e1cc451082b3119e2524486896914261adc51c8889171e2dc43b585f50bf22b640d5868f0d1a10f448f857d07521cdc76b491f884217c448f8a291fb9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x269c4fe901f10662eca0abc15712de26ac4d690031b8600e20abc3c3201613ac58488890cf62dc45078db512fd03fe06b8b030c4a1cc439780ff042a055c326845b0bca10d414a89e9015a11f4501429582ae116c06b8b030c9a1cbc07f810308020a544d183c30bca3eba14ac215052a28e42bd845916fe18662f289fc852b1a2c10a870710fa2e3c30c89a10bca0a5230cc70710ee2a7c1e18da50bca25fc4fe8941120a0b041928b7488030854081893911fa11e44bd89a913be27e4192857b16ea1c1c2f288e282af03fc10a80d716061894398835302061cbc32e8f4f087e411c231803b078610040ab8a0513f20ac42bd825716120df44718eab0e4e17ac0664157842a2c0c312841f02ad118e5108a0d015a280c0b1c57b1b7903fe06b8b030c4a1cc41a9872f005603fc32e801d1e9e10fc82382d102c6288450689d914061a2c678416380561cbc07f80d70e620d4c581865d1e9e007431281030076058c200443f962e293a200c7310a4e282c39b8a0082c70ef41c282570d6e28140abcbdb1c6903fe06b84771605035e39880ff02d21cbc200864d1fba03540b4872f01fe10043268fdd02c6035c82382c9063a0f0c556816901fe1004326872f02c6035c82383c31fba0c740ab853901b22cdc3e488891b4a431c2f685eb0345055e3979047063a1ef41648a91156a0f0c2cc856b1112223c5bc843f0e9a00d4869815681af1a0463485b501ad055e59481570026146c7a7443f96e21f245058a1310ca10ec29d8a3501b2411c2768b3682c705a439780ff080219347ee802b02c6288450588cf1292275c5098b4f0d362224443843b087e10f43e48b710f7228d45758463208d058e0b4872f01fe10043268fdd20de058c8238a3518d216d430c416380560bfc2b387cd063a058c3458a050562007412b89de8f9b28344ec8d77074621f2200c0ff02d211dc32e4161871a261207fc1690e5e1cc45d3894f01fe288427690930bca058207fc72f020605a43988701129e2e9c07f88ad16360c6c2008b110f9910064ce898510620e540e685e508012c4620f8b11132a25b412c85e516fe265a588c0ff02c70b240b148ad863628344568993141606040b1c3c3199e291207fcf270bca3f7482381630d1620c44bd80ff140905a6588902b129e1774398872f02d12c46815804f0e621bfc58880ef17e31cbc3238169803a05a42ef8bf082c713b40b14bf1821a3e5c73190030cf625fc07f8a0e96232c4429c46038cf6180a5ebc6bb1ced2f564d3857b13452e6e33d8038971b257c06389dc966308fc1bc4449889214ca591c215131a10ac4c84a9b93261a2c54d8d7295f726445608e64953721f456a899312da18f454d8fcd13312a6e440874d12da2a6c6f28986953722043a6835d0e2a3f744b6845b20de19b45ea4a4d80561c547e5908b0d1635cc015908b0212263c4b6863d123a238443b8881153e1d3c3a683cb20de2a6c1de82c1172e1af41fb83fb0ec628f4526814505221e1c3d8836906d6067402c8e2e936b2d6c468cb9b0d311f36081835506a625bc5fd88d08d97273c4b98bfb13151a062dc8dfc8ce70f1c81c458f8b6a1f322b4c2d30fad132634486811cf9061e2648187002d13268258187003111064f1842b13f9024e57d86cb01250c9e3658a948457168c1e3871c83cb0cf44ab415f872a36ca078c02b0652270a015c731138a057c1158e170e0e21f43df80f10056267c0f2832712ae192c4db8eb315f2262470e8596864f0d3444a422b8bba03c20f4c67303d107964db89b50ad200ac4cf89b701e2116c7f9402b97e203c401589b70c9626d432389bd084218940af8dbc805700ac0788731138a07942ee8957136e057c0788e17064e26243518b2283cb26dc115802b96622fc416482dd136e057c49288e903ca26f470b906f063a291c01584c910fa2ad4014858f1e9211022c7c31d05920bfc39789c70ace2ab20f2d02b12e2057c455892511d22db40f242a7878206641fe415f936e03c40af82a70b1a1cc44ab89c50af626ec560854513710a9e4da80f102be0a9c4de84a50ad3153c4ab42a7936a1084078815f192a25c439789c71a6a17944e0415f81e2057c32389bd0c9a25c44c4838d17e1057e4c480f111562494474815f13721cbc39885e7138e27142bd89bb15ba03642b4899f0ace0c74153826a8ad303c42f4808682bf15a40788731138a15ec4dd8ac11372057c2c74ac78b4a2b1a560c4570b5a14da2c7c57b137600bc4e3898911562494474899f0ace2eec18e801304d6146c3b540f1936e00744dd8ac1180a03c432889bf0e5e271c35b858f15f2267c303888916e236d455289708b1f3014078872f138e26fc35b8b8d12ae22ac492898906622c7c398858f138a0d2c8378b2912e213ec6e2887d110218cc160806b078a2dc43a68d2f16661a44690860e971b2ff44b880f1180a37d44cf8651137e1cbc4e380ff16632c0c4c440f1803a26ec4db80f1158315ec5f840f1803a26ec4db8b31158203c41be8db317e103c60788b31068e26d44db8c05169a3f5c0ee8d150a9e255c0778ff29583079443b8a9f10fa1ea40788347136a00744dd8c05137e1adc3e2871b13720ed456087d11e8a028c4ab8971125706fc4954b3181e226dc00e89bb137e262439889c520de2ca443e887711021efc54f874d1662) (ReplayFast.packedGroup 6 0x119446980a514ce20ac43f8851055e1b62052c3eb142a10c439880ff133a2444469894d130a11945068a21014a198c091868b0c5a2b2465a85f5037e10640a1870906fa0bd437f8353187a139424280b90659050e4c282c114421a2c0528a150c5a2534469891110fe22045d7874d16b61bd415786bb096613f440288070ec61cec0b58143032e0e641ff83fb06360ce419283b505f225ac4d98d250bda0334108801d00321d1a091c2c10d1618b401583851ae63b4c5e6887d10fe21dc35c8b8f175e1d3c5648cb50bea1bd40e184b309fa201440387af0ec61cec12483bb02460daa218c5df01490fae2f280a486db2344379416986ea0f5c1ea801082cb05a40b2836d02d205946fa840d0bba0e8e00e8295176a27ea1b6ca01003a08542c68e271f9505a64f38169014908d61e18609160e1c6a0b4c01f1bea268c4f1867b078638cc38d802b110e2ad45228e111645059605281650af617746fa8e2702ad059670880a50a0e007c6fa84651eca266c16484ed188e1c6a07ec10d0af6055a052c73102ca2674052887f175e21f45b88a1b003e288433d80fd13ee0db41d18d59142a05a411a8cca82d305a44c2436d93b203f40b2899d1442029443e839506da25ac1f580ff1eb20b2448243eb814a21f40b2899d14420e54151c36d1c4e25aa0b4c64516b503f650d8a210cf605944ce80a510fa2e3c1f58a0301fa27640b48431141a40ac15185dd1f2d10c63b68e27130905a6510899d12d60e541b640fd93d2267423283a302d203f21f5c9e9133a1efc00e8215158200ac53789d907160e8c0b48f2882cb029443f8baf1436007c0b2898507d63fac50643eb803e286c052887f175e05944c283eb13b21cc43228a210cf62d6a1f5c65102ca2614052887d16e2286c2ee8a151de62be44d941659e560d44052887d171e286c5068d5513b214544f440a593d210c450d867b0e06029200fc03f0e5e286c46387030cf627a400f80a58b82245a00fc72f007e2dbc0b28a1b118e0fac590899d003e32544c2401f8e5e00fc4f488c707d622043a68325058221f45c78b6f02ca286c590899d13ee253448885dd0bd2179c21c80a50a8218f44ec801f0b1a34bc4b54b218c120b2443e89058b621daa1f5c72f007e26cc4638a1b02ca2dbc22083eb15f226722e0d03b0af617021f5c72f13661c0c304839510fa241423283eb01fe3d641b6896a920b1cbc64e48c7807e1cbc218c73114410a9e3d38ed482cb1104380872f088200fc5b78235022600fc080873106a60d545b780e9007e1cbc4ce816901fd02ee3ae8b190f0204bc2b1403f81f200fc35887311432402c38a80bb12fe05941538ccb071a10e2153c6b10e62286405d803f02ca0b7482682150b2215ec4bf834d215e06820b2c71508822c0c21840bb807e11045d3403f8d62402c590803f192a25fa01fc44116422be4358871501760ce407c87311432250446389050d7a1afc4d690af007e1f2415387e10fbe2ad454f8acb0cbe05945a788b10eb12d3e2d180db13fa314c2e942a7a0161ac459089ad0d7e1af43988a190e2a02ec07c90af06720b041538de51a5e391c0158759042a1a442c185911c72153c2ce89d313e21774351403f86720b043f1803f054e28f2590c71508621ac43988a1920162c841c685dd19152c8607c871501761ac43988a19201625fc0638941118e2414009881d135922c61cb8cd291070f1c0cc8ee08b231ac44fe44418e6211040178b210d6211040178b4f143603e44418965009e1642441c54f13a511065b786470c9a2d3c312872f08823c3c5b786470e5e10e43128b4f0c9a110479386b1130a280c441872f16ea2762441c72f1162220a220c72f08723c9c50c897f088221f443f8b8f175e21542fa846b13a52dd643e887f171e2ebc2fa846b10a90d7e1af8a1496df2dd48058b6e96eb1cbc1af4b4f8c96402c5a7872f14352d3e325900b0d5e2dba59dca130d5e2862590c35f142a191c21c864b164227645108a1b13d214542bd8a67140621fc10a903a96430d7c50a86470c9618940568f7c85870b0c5094b17935a2e2c4d541e98bba07a2588c41d0bf12ae63588d62949f193c59046c784561d8c3638d0a915b18c45d58b9d1715227e06580051c49166e2cd859f0ecd20ce3e28b7315d520c635e85a1178d1f36396899a8e6f36cc4c645c38b86395c4cc45d3842a00aa2e1c3570b86254c44a8b3a8b870d5c2e185d3163e262a2e9c9530a9e26322e1c995130e25b44c990911c5911f631681f103de170a032c39500ca1cdc60540658c1a0e5416e89e313fa25fc4a089050ba636cc197838d03420b04319887f10ee220432c861b175e2a7c3a68a1700ca06540b887cd06be427413286f3171213ec2ce8d0d0d2213dc2cc89f10ec620142ed84fd08ca11f23e6c9e30ba625fc19783950c6619643978a168e6f21f456a8e8f10fe210c43b867b0c062bb444f891911ba25e455c8981091e124439b872f13091cde54f8b890ed208ac16782cd147d174e51c857b0c0627f223ec731009e11f41ab8bf10e0111f62e68435979614e2200c5e1010d058620f838d12f903fe51081611419035e6c78a18809f035c07f902b009e12948158b030c4a1cc439785d3003a177c08682959f2e402c0ab8a3917b60b0414a857b134640dc4f183c3178a19ec2ab8230852b)) (q (ReplayFast.packedGroup 6 0x1d6432185dd00f201dc03a805500a2014c73e8ceb15ca1db215ec151055e2474029807900aa01dc02880750bca1d6415e82ec860b085449a42ed872a0cbc5b38ebe857b01e403b807500aa01442ee84c8855f0abc4a282ed122a179415e88590e9a0ce475f90d306fa2d3449083c306d50af6029807900aa01dc02880750eb2007c04c809b0de219e415e42ed8bca0abc4a2805300f2015403b805100ea1d6404c809b06a62254494892d003e19143798853171e145415ec5dd12710abe19d86fb00a601e402a807700a201d404c80950bba39f431f8d1110d221bc4388abd0e9a087c05b81eb222224a457989310132025c6f6892d12422b0449a85070fae0c141fe42a3855e235a137c6fd1526324a0e9c731128905463988948829323e434c88f481ab0d3c85940b393d23e3c052c0b3014a1cc451080d5072a27a45de8a031b660a8c43e40d5814a02cc568899c816710c439880b301aa2672059c0a5192a28344ec8a150c5600744f4873108c5001655a8257000a09bc4f28a79143e0af41c5870b0f7a0b2c45e80b3062e0bb2002c2bd156a09bc6f0868b07360e2c605870b0f72054400289e9117a02cc0a4872908be06a40c187b28167009455a8de10d160e2c38584bd0736302c19187b905961d0c3af87810f2e1edc3eb81d308be02cc1c4400582a2009455a8de10d160e2c38584bd0736302c19187b90f7a0b2c53c8c7f0ebe1dec3d7879708be0cdc174833503a600141c4c1a91f3d0cde55a838b0e160b2c18b4151956a0e2c3858de1097a0e6c60583230f721ef41658b5905da0cdc01181510e861d7c3b987b7062e227a15ecab50716095c3858de1097a0e6c60583230f721ef416585551b66160468088b311e21d0c3af875b0ee61edc15e8b5905da0cdc44f42bd956a0e2c38587b905960af43eb426f86461ee43de8ab507160b2c6f0870b097a0fec1998a9115120ba41c4826f0e861d7c3c087b71816117c05483bb0262156c3eb43bb80f60eec6708a2c88bf0e2c16583690e520a4c67043fb956a0e2c12b870b005e34021f5c68b13bd0e9e4ef857b13f10e8e48488cb147d0af62ad851303521ca212bc25701962ad41c5872f140636cc4f44257857a032e55a8b290f720ef47a98149148a12f451682cb196e0c8c3de838b04ae008c054875f0eb61d5c3cb87b70ee21dec52383a316b20cc418b80ca874706a40e98b2902920ef43048c5719c21f7c03d86bf153e04c42ac871e84af0ba4176832f004a06a43af8a4704ad0c8e191892c86d71cbc4a64323956a2e843de857b126a1814191894506d6031c48a83a3127240ac08443a3956a35da1b5c01d00f201dc03a805500a2014c1c582cb05d20bb418d8ccb1cfa073448c832d8bca027a191c57b126a1ef41c582cb0aa2245462585050a3624c41748ca30646248218bc51b0fad041e6f6810718bd0af60178bbd01490abe54c86f4852b0b5c3b442578f2e074a0e4c75f0eb61edc39e84031ac619a435a8246836f03bc18c820f0d020042060c5c7184d02e605c80a5018203f62f2803e818302e4032858d0d46192c57c8465014a3cfc060817701fa24b4459897513b634b44ef41778e320abc38d40fd910e222c55a8baf01fa1a2c5ee8be681fb25842a289ec8183029479f88eb042a00ac2b38607110e223c55a874d1aee0e1422f40b980ca1194052801d1e9e02e406087191112221c4458b71156a1f4c5d780fd119e24344a4898314162804509885b15b20b045ad81770de61a3434784d509fa201440387630e7615f4092878e81fb2b2c32f80fd127227e4502897b117e11e4578857b0c662ccc37987ab0abd03067a786b105861adc57e8f1312fa27ec49e8901140a1a2c06080fc82ef07bc36683c5106d02e62cc80651e9e029400e846501fe05dc05c8f1312fa27ec49e8901140a18f42d185a10d1603f443f8baf16b6215435f8763100a13f421185b2817301947a780a5003a1adc20f89f912f615ec31980b9208e0f0c38d888916e217fa05cd077005600741a383a70a6a373c69283b504ae2c241be80b91e4d05de03280a51426424c1a383a702ee00ac29a81b71bd505de505869b020310ec29b40ff8566297452f859d083e280207ec41f0d163c4c38340c1883621dc3c280bb8ac21a2c3838877153e1c6438e87250d7a05dc51e87e90b6612b420e8494810b02143ff888880cb177c39880fd024619b4025865108ca029401f85dd003a0a5403288cf121a25244c18a0113ce25a450c8a130582141c063863301fe03045b880bb21b63c2c2be857908761d5c24386c709ee2ec2060c9830c660b044a4890d10a6222408087d48177203c5b88525062e436a032c66d0182072405d806513c1072603289fa8183019450740bb8af62eac440874d10ee1e1454f887f175e21f43df867b0a0e0e540328ebf12fa258c46189010582068466485970182220c69786f1078a072441280ba852b266c4b6898d1322398c4cb899508561a9401c40fd81fa04362ee801c81fb02942ef86510e622be42ee829501fa0e8c0864295821a25d44f0863305290abe5f58458849327f42bd89e282cb14042178488828730844ed41238e62177c0b241018de634345c486c7096e33e207fc2bd0722072442987bf05dd02960528c9d014a013c08080a5886228343988a210d160fac50a89850c5a) (q (ReplayFast.packedGroup 6 0x27d45b689a4855f0144018898b13ae22bc4b98b6d134106060288031132626a40c088bf12f62da4505427f8e3a0f0c4b7426f80620b6a114c5991c61038e21989c2815f014401882d1149223fc1e48c5302f6138407180af0fad052606682f68177190c4bb4037806e235c4bb40378a861bf4321897480670144018857b0a0e1a2c20d870710ee2a7c3c28b57017500c6018890911e200dc4788031121200cc0a4890111e200c448480e9180500de2a888d8806b16dc52140338a9a23b2018c03111ea1cbc4888149120209bc47682291022295401a8033006e23c428285330a8a167446c88f90b1a085447088e91bbe239440e8108845309fc472826f11da00c439787311222243411488e105472b4405c422980a20f0c47a87bb0fbe21dc019889107c62ca452282c9063a0e54157859d029a08a425e82e90a42161a13fc8770292240413788ed0c961cbc3988af9103a24344708065148a1a2c47e426f806223d42a088f0806309bc47e814912021cbc3988911121a1a2c13f88dd0c7a00c4325804f11da23c42a788d884ff05244808033103a3254472883911c100c613788fd006a00c4019838d11c22c0c57c88e711ca2d8c1e1827f0f4909be0a485dd1201074e19e8a3282a316d4634414983a623840a88909029223d4151826f02a2242437e886f14da38ea137c15104dd0a8e18d833d06760ca446c88dd087e23920e9c151121218bc0e98911005e23e40a8890906661bf44348ab511e2057c15141d382a224241998151121200d401b862f0d6e32e451941518e5e24440e9815111f9074e191830503a6238446e832f006a00c401b86b70c66185453a8b62860b0c14191c72f12210c160e988dd029223d401a8031006e1adc3198615107629b43d6888b16c61c6c19c8325076a23643e888e483a7074c79588e083a71cc4486872f12221834478801d11f215ec398890d00662dac7a288e482930524488872f03a609be3178908829300dc13788f90a1a00cc2ce85331026222429386b70291074e13788f90a1a00d4019803719f624240e98533102a29b430a872f0d6e2442151c72d121909be67e860d0039074e2ce81778e5e02920a8c41f0e62243204cc2d31f71025e1a18ecf15060bda04ac6c11faa101c118408f811a023c0b4886080f321d44fa405580aa221c55a82570ba601de03a8a47074d01d6262870680ab05dc10a860680a71e647804051813225140a88095123202644a2805106a224741a5892105920d5448a831b072a0cdc3f187bf164e24b2028c099128a01d403b805300f2014402a809718d6025448c872f0e6225344a48857083e39f204bc095123202644a2864d012e2a9448e4097812a246404c8945012e2074490409784de0a8c49881d3129202644a2809707860c7477087e10fbe032c54f89251ae20c12151c92d04de02644a2809512322074490864d154a24740e989490e2a025c151857b126a2b7410a80d90ace0abe18e85a6854702644a2809512321934552891d103a24840e9894905421b5448a41d38132074a137c94d01321cbc4a240f38c5e1abc6a0409b8c7219e46a0409981e624f4157809900f201dc03a805500a2026c02985dd1cfa179431c8a310eb221bc33c8eb681e70abc04c809b0c5e03cc4a48a3310de2ebc37986f50d5e1a2c13740f38c5e0a8c49080f307860c8a079c2a312420abc07983728547418c15182af012a2464077868118d216642db85b5129a004477683b519b6434a1b5c1d10bf10bb61a1843e855f0c6c04a8919067a0ca419989151242247421f9062812b0bb44a2833b01290a8e48a8551125903ce04b80991e0a21c204ac09500ea01dc029807900a201540798c6b05da251431a86b719de2b5c429409585da25141918949012a247419a82af054609be49c85df1281025616e82ed128a0c8c4a4807500ee014c03c805100aa03cc63586350132025404b809b067628cc137886f10e22ebc55e874d10aa087c75f83fd0d1607b40f8838503aa0f4c3ed879086471cb44a642ed82a20bb4498807500ee014c03c805100aa03cc635863300ea01dc029807900a20154635809901361cbc4a686b706da007449a42ed85da247403a807700a601e4028805501e631ac3198099012a0c8c3d4836b0e5e253435b841f19de24e44278b1f153e013c38d8915076a0f0c19c89211912087a1b5c2ed123a01d403b805300f2014402a80f318d618cc04c809506360d1c10f81f112410c8e03a807700a601e4028805501e631ac31980990136214c37986b706d50bb61918929071224b402782ec87130c8c49489150a9e24b2191c2af127201d403b805300f2014402a80f318d618cc19188590e9a2c7c18d8337872a3afa191c09901361bcc18bc5df003d0abe03a807700a601e4028805501e631ac31980990136073434582af15910bb62a08930855f20ac32440f38bba03cc4a282af037e014c02a807500ee01e40288e7d0c7e0bb2079c5e500a6015403a807700f201442ee8e7d055e06fc079863d00a601e402a807700a201d43ac80990136324c3d48853003e19e437740f380a601e402a807700a201d42f287590bba39f415781bf0132026c6af8625003e19e407986ee85db0cec13742bd8e5e0192151c0990136190c33d82a2855f0af44a282af123a0cd4029807900aa01dc02880750bca) (ReplayFast.packedGroup 6 0x2e44cd82f314163d8c42d898313ce01e41a580e70a0e119451088cf14260b0c0f7882b084a2bbc0a08ce5083a119c19041ef906a2144443809303de1c642d183fb17ba0b044028f6080f301e43978a21081a0bcc10a832d0172293203cc72f1442039c4fa840d13ce0bcc50588cf0c6e22244438b8f16e215144b48079142620cc43281eb087616244c180b91ec6266c40f85230641162632b8ad100920d5411c823b1566381a03cc72f144201e44fa89e70a8a25a47fe840d0b1a266c2c4881d0cea26c22c4c40d0b1a0bcc2f285888c6f1cbc0738a210d320b0c216c5e5118d0cb6196801c875f0ebc0ce440d93ae279c2a089f5009e10b21d8c76b0c6d0ebe1e9878c80bf13f402f880a86a331a451a859908760ebc38c419183222b8a179c35113ea0bcc4eb854113cd0d464f382f313ae013c1d842f3881a0bcc1a5cac100390bce328840d0e021cbc032834b13620d444cd82c91442279c276831b05e6141c71e440d8e5e01942068f3e8e872ac468a4589803e16223a0ca1d142e28443578a7a8e7b11ec01b44af8f6210c2250c67b108221f4499449382b6061a233c0c501920e8a19ac487168d0c7e5068bcf143509ee19a827a862f0d24876831484f718fc0e68a68847708e413d823a856f1adc6da41c98a8627aa0bbc72f01cf072405280e7063e05dc4af8731056d05de0e480e7014a00ac4bc817713f229cc398833914020e14182c68b0582340a0e4c17703921cc450080a513f2179418b42b793ba039c05c804f060a27320acc2f705ea32a41bc808f01a6056400b80190199072615b899102ee27e44fe8731094228041ae80a501ce25e445d801f10ba0b0469a8bdd1bf6214c428839707322e3c55a883f190a02043838347038608cc4d384ad0fba072215bc9fd02ee27e43988a0106ba0294073897911762174358876d08ce20a4533882b107a21fc4288a7f15722eac605901f1a0e12bc1ce82b709a60db43d787fb048e001c249464d8d7a10c20ecc5e903b1039e398873d13f6039c64a899081cf1cf44fd864d174e05dc4fc8a010e5e291c440874d10ee2a7c43e87bf072a1cf44fd80a513ba257c19888191106269c073854517120ed4316473d8e5e02945008177083e27e218bc41f13f505de1798176860b15044f542f38e7a25e418b82f313f618cc39e897905e627ec3ab8b710e821d0c6fa89cd009e0c144f542f38e821cf44bc87311402191c252894f1322269c22c82f28eaf1cc439e897905822804429887d11121bcc5ad8ccd096e1cc450088bb0e36209428d89dc8e8b0e24033474393f61adc4bc8633134e11645d447418e7a257c38a89dd00ca153c4e6473da056277439e89cd0a9e257a39ec731140222ec7138f2b13221cf44d38b8d00251cf61a58b1e8e7715344e647398b6e1caa39ac41b0f3e07e2120c24304821822394c0871a291c9635b89b4811302244f64285850a4452361c7e908611a564b6864513150fce1ef86c284370fec67c40018c5e0c0c35b821b07e62d5c0008841107e2dc44288d7487e718bc444888b16e22ebc6ba43038d6e414c38c8889110e2dc441f860f09b62bb210dc62f0d6e1c943948b570002210c41f887f10a21c1c69186ea800318bc34a83f302fa106c3cf83e3100610c435b8aed0cce000443e887f16e22b545d78b490dfa1bb418181ad043607e2000c7090e0e054c13184af0aae0e2400084928e5318bc443888b156a20fc5d7870715da1bac25784fc8e4b0fcc3178695100a0f1c1fd43f38c5e1adc38d8adb110e222c55a8baf0e120fcc37646958d6e1c944458da5051a0a4c34a901e8e4b1adc5d78a6d0dda0a2c5a4471f8d6e21bc4338baf153e0a3437646ab803e1aaa37fc5e10bc60332377c3430a8615444f8843f12c91b564b0854b13d912b60a984ac84972c24857824b088513362668b928d8f238c38346c1943e28347888a148d571ac450b46a381de1aac61f469b8d763a2234acb1d10a119264c7850d132118de4448a36874710cc1b6409987f60db2018c0310131014602883a28393014401881c88b3700c4028859a8c5b00c40288d9a88fb014423e462b806201445eb460980a200c458c418980a200c40c441398062014409c4605806201443fb421980a208622ffc03100a2247a1d4c0510751174e028803119490c86018805106410c26018805106110bae028803105d5171e01880510d2902ae0188051015500f6028803100791706028803119d916ce01880511aa5004e018805100250ad60188051056905160188051028916a60288ed68b4f00c40288782884f00c4213458780a23ba21d5c03100a20eaa2adc03100a234c22acc03118d900a60288031005114d602880311685148602880310b51146e0188051177d144e0188051126d09ae028803104d513960288cc4873f01441cf40678062019a096c03100a204b2270c0511a9913260188c9a898b01440188ca6895b01442c3448780621d02004c03100111216018873888c700c40288c5c88bf00c439e443380621cd2218c03100a228f220dc03100a21d9a1fdc05100621d8a1f1c03100a21d121e9c03100a21d7203fc03100a201fa1e4c0510e850eee028875e80bf014402f438b80a21d6a1c4c0510e750db60288756866f00c40288b24864725f420f897a860b18dc57042db80a200c445b898f12ee)))) (q (q (ReplayFast.packedGroup 6 0x29741d8404d81fa01d40268177042a179c2f28e9f00aa2b742d68774809b039c03a85e511c603f4026842a80eb039c03a40ff857e2cca073c0fd00663cac07385dd0bc2178c07f83470e52383207fc5dd0105039e07e8d5a809b21f443f8881101e2ebc3a68cf501fa00cc39780a50a0e15ec0268c95163610b4073895912e61a2c160833917ba215469786bf0d7a058c21184fd100a201c1fd8389078e391a073c4210af618ec6de40c180660d4c380862501fa05dc2bd80c113da38d44e540c182ee15ec01983530e021cbc07e80a50b3a030407388871ae215041e189a081cf15ec55a87d31b661e3c1be812102b20bd47ef8377045e1302041c72f003a05dc2bd80331e5602942ef815680ef067c075811c80ab16d40ed403382c203f439780a500662c6c03b8055042a00ac2f288e3007e020a02ac16101fa00cc58d8055139e1a2c365405582ee15ec019805502c203f467a854f12a617544a8407780aa058403ac0fd0e5e0294026c70300e900ce07e8055009a00cc0b0872f014a1c0c0ec8075967e1f0202ac03302c203f4381872f014a013c02a881d00761504413405581fa00cc027894f02c21cbc05287030cba09fc526403380ea01540b080fd0e061cbc05280e7009e042410a817700ee00cc43b8355153e368407f856a821303f40b0805500ea039c02787030e5e0294015824d04ae0d544438da1120e007407f40e781ce179400e40e781fa1cbc052817700ee051455a8523152d01d607e898b049603f44c5804f044501560b0872f00aa096407e872f014a00fc073405580ea058407e872f014a013c01f805480eb058439780a500ea0514084407582c21cbc05280750af604260bb8215013e00ac08485c280eb03f403a887d171e064c491899683271cbc0528075156a03f42918aaa82c303f439780a5021a05dc2bd81610326013c14485dd0bbe00fc7ff8877153e1c842758599181242bc12c8537061e10ec45689588327064c0b0810d02ee15ec07e87030e5e0294380814506aa068416d419382c204340bb857b01fa1cbc05287030ca6064c0d0c541055d064e0bb857b0e061cbc16d80a482c303f415182270e5e0c8c32382a30ca61894086817701fa02940c98161069a057c43b8a9f0342272c3e28c548343057c43f8baf10fa2dc42bd854112ee27bc0d082c10d6e0ed4379831108d22bfa0c9c10303250a8e1918653021a05dc07e804f0cda0a8c0af88810e9a21fc5d783950ca618942bd80fd0e5e02942ef8441128e0d2c0d082c100d60f141e3901f0de60ffc34889d312ca13e40cd875886970c3c4a842a381fa013c1514323821a05dc2bd80fd1e8a0c8c4b686950582177c39780a5007e265c7fc86a5203d0c8e397870106363d144a780fd014a177c01f830f12a225644b286451df10c3e2bd8507018e0e540af8d951b8a13ec43e887f059e0b341e283c70b42203c4218431085a1494242854f08063c0c4e942a39316092e2a78952832703f474f416192ba15244ac40fd81fa0584086817682c31c0c39780fd054615ec0b08bab0bbe3f6a0b0c72f014a1c0c07e80651d660a8c2bd8e27028a058418783c30e5e03f40328e27014a1c0c75982a3028a19442bd816110fa1efc43f8843101e141c4aa80c70b2e14940df84190c16177c33b801f0326092a187c877153e21f43df871d0e36166435b8a431356258c1ca881882c309640b08877153e1c7438d85991486327a0b0c5df1ff10516466814512ba25541e18cb2828b15ec063861d0a8a269207ec72f02c200ac0528145021205840a280fd069605dc381872f054641bc6d98877153e21f43df840500560b2c39780a5148603a440e8599164e30d20a2c0fd069605dc381872f0546058483780a51b662ad40158a9b1fba0a8440e83bd05122eec556898681fb1c0c39782a302c200ac05281451fba264c34580fd1c650516381872f05460584015824d1c4e095c44387e10e5e029418787c112c2207434583bd051225541e581c1159a0514770430f8e5e02942ad8545116d093652680a482c31c0c397830f054608540bb857b02c201d443e87bf049a389c1918176849b1cbc3818fdd13262074345824c86471cbc381839506460acc4ae881d10322692191c57b0e5e02942ce8545076217943e041618e5e029438182a3042a05dc2bd846502c21cbc381830f054609fe39780a5042a05dc2bd81810b3a17941d84181931e27b41c68976806715ec03a8877153e1c0c16d81810b3a00cc13f430f8e06116c10a81770af61cbc191830f1fba2ca41ca887d0f7e1012291c2c9078633ca202ceb31c4e411c40c8068861f195c22d845701d214ec521881d1a36173c2da85b9183a00446e5830f1fbd0c8e381845b042a05dc2bd84650e5e0294202870302c33f745948877153e21fc5d78323058205840d08a0505620f1c1e2863304ca34341fd86f30d2233e222dc72f054510b601380230a491036772879883d3116c0f440a98152051c09743b1803e2e54363432d879618b2179c73100f108a61658bad18e62224443876b107e141c2ae8ab913c5039e4cb874b124501e620682f31d6601e2007c6270fae1da441a88870f76024c5758b890456003c39a4079881a01e41798ad11336279c397834b01ce141c51089b109da0b241d88a13148610b411442f380f21034202840d0e5e) (q (ReplayFast.packedGroup 6 0xc1e0c182e982ee27fc4ee824d14861cea0bac3c70a4104c61db837f059221a443387bd0f7229546408e2117920ba446a8369018a05d409887d70efe142422f42f988760f9216dc17713fe269c194845915b5025e1d28096855f0d1456280d31b3d09360bb89ff049a16642db8a03055e219c54f8b570e3227f435b85e513f50abe0e2817713fe0a5c37e416982d20a66249837a852f05dc4ff862f053109fe28887d684670ed46d241fb852e148208ec11d12bd072616b8558838b27740e2817713fe0cf44af827f039107164c88177066627fa084c1e10211060e0bb824d13fd05ee0bb89ff065222ec31c868b03f605ec1198a3114ce2ebc53681f505a621a44338e910bee2fe455a8a55038a0c1c1e0862b055e060c6c942af87320fb41c484b30de907ee0bb89ff0c7221bc612825712f1064e1e0843082f705dc4ff86390d1627ec1b9886f175e05ec37681931a0e0ca45cf84b503f5064e0bb89ff06e6219c52a8869156a20ac194830d07da2cf430c417b82ee27fc31c837310ce29544378baf10d22ad441583290d1605ec26c86f504660c341da83ed0326364a119c17713fe0ca45cf81fb0b0627720fdc8bb02ee27fc31c837310d22ad43458a450e120e5c1948b9f02a620ac17c85f682f705dc4ff863906e6219c52a8a9f10de2ebc434883f156a20ac45d84e506520bfc34582af07320e5c11981fb17121164186817b05b617da0bdc329060e05ec2e3830f9b52106a186cdc905a60c1a119c68b175602042fa86b509720db43d787fb1b0a19a40d4824683f70ca45cf863906520dcc157839707320e544338a5510de2ebc434882b0d1607ec16985f704660be601085a883f71a2c60886cf0b82212442683c107121e8c18381a11b9207ea16dc17713fe28c4434882b04da1a2c31c88bb03560b545cf85f50b6608cc25642af882e21a2151c49306e90a6e3968a02853327ec32089cd13ba150c2a889eb01d2257a144c55112bd09fe0bb89ff06360cec1948979087e269a134c41d00621da212bc17713fe1bf41b9831b06660cf44d3899112be10fc126c1c913b9092e1c2817713fe190c19d80210cb109264fc802f141908be4f9860113b5089e85d8740844b1c0c17942238d6e18f4444888b171e1ea45b88baf0bf2088443286f3083201045cc41fd8846107441583210282119a0f6c9a303b700cc17941d99c9a27920cfc5830711060e0c1817713fe21e451941958bbe27e20c1c68b13f219ec2ef824882e31b9c315816187ee05c41ff4133928e18441c581a7030504760bb89ff0aa2277203ec33b0c6a07c437e8a571295008619d864311ae0b04437886710e22ebc55e8a9f0e9a00840d0816100fa0fdc72383fd02660df43828395070a0e245ea8b5b10aa1e2440386ad09b213f40cf88c90332227408e8195131a26dc1a286c91a4e0f6418882a5086d06562bd8543137627ac0a2c5b70d9101f619d82c111ae21c43a681610c8621bc5d781a1157a008403e8ccd1a722d6c1c487050f120ffc0b8819d032a201c03384d7052e051427e419586760b0446b88710e9a21bc5d7864302c201f45ad870507fe05c40d08abd004233341c48789033a040c0ca8d39178e22745f484f70aee250a0b0c39920b501f614d83b50c860cec46b886f175e06841608abd004221c43a68869156a058403e8171078e0f041ff889d0e0a0e5c1ca88550db20db41c5879b0f2a11bc356833b11ae21bc55e886910560b043218b63044207f40f6854703aa19c439c89da83431a44431402180420094110416185360ed419d88d710d22ad40b0819307f622c41b6419393ba1c0c35c86bd0d662f6c44e854304921b442db89ea82c30cec46b88710e9a21bc5d78869156a190c381857b02c2064c08188550d2619ec1b6838904920fec315883117b6227436885b717d104ce19d88d710e21d344338a55153e21bc5d788690fa62ad4160864307ee391c0a583fd0e0a2d6c42a84b509b2068445989dd0db20db41c4838b108e1e240cf807b119205bc0b9816d02660c3437b803103e2159424886ce83430cec46b886f175e190c438874d05820fdc3828b5b10aa13644348ab50af622ec2a686d8833f0cec46b886f157a21a455a82c10c8606740c982990289058645989dd0afe16040b0819310aa1c1434986df071214620c9c6e509b21c241fd839706d905861608ccd16b60e24382878902b306741ff41578d2609a43844145867e31f209cc5810afe1f1435b8889110e222c5b88ab50f721f4c5d78f5519a233541b685130f5e1fec219856505b231447b784950e0a134c375411d92b615ec4af41098dfe0be207ec04d05e5030624685790abd01d65368b71111612841c3404d806627840268074813f0f0c09c404d809a00cc4ba86030107177c4f1404d80661cbc05286530d6e013401982dd0e060f0c38d8ba7201d01d60198703150101561158d0d07f501367a289a2807f265c0638964806703f4019804d06a6013c3808055007e17b42f585e5019a007432e82f90182089418b4055809a00cc1a987010bba3cac3f68082807f1cbc052803f006601341a988e300aa01d400e809f01cf17a42f380cd113101d6026803306a61c0431280fd009e1cbc05281770af610ac7218dbd10ee11ac54f869913950156471872f014a00fc07e804d009e38cc0158215074e) (ReplayFast.packedGroup 6 0xaa41bd40dd805e061c036815b17a6349a065c0030d5a28741ec8319062607ac6ff831b0dae284c6bf8c7480d702941ec802f017206e4035831881730dd40bb837a80d700bc1ec806b1bde029412782a9002202e407d83450222059c06e815d002e2b9a05cc0ef000625a466b8a1c814b029407580f71e7d02961ec8319014a1b2413b818b03720dea052c4710c42010a041c0030d5a287418983190636446a03cc5b71f0101d615f84fd0de9013e21b872a8087000c489403380061cca015c02f0145007e33382410cc900763f1888902960ff4566822b075d000e1798033000600744c68c9505e600cc381872f1e563d3a00ec00305e600cc45980fd003a0a844ad401d85e6007c015872f014a032c3f087c7070a0ef419883f9003a20740f6401d8662314c08280128007007c015872f014a0bcc0198975003a000c4c6401d85e600cc4ba801f00560e1439780a5077a22cc38182dd003a116c4e4804f12b60ce40218305058223bc322844513be0fdc3f187e10fca1ea455a8baf16c62afc0d081a703aa04343cb80a30b020eea00ec2f3006625d4459801f00561cbc05289db00ea0c9419c81ed12b6253c312829113c6179400e89e10146050c15d807880eb0bcc01989db12ea1cbc381807503da020c05c8fb281070bcc019872f003e00ac1c280a5077a253c31283050522020c4ef407585e600cc397801f00560e1405283bd00ea0c143f789df094a278203ac2d105fe276c1c283bd11662d2c4ad87c70f922ad43dc87e3111235cc55f8cb7159a2e5c03a40798d6e04e483b4075897a0ad2032c1b504e901362578246803f1bec15b82f3003e07a40198bf4803f01940f683c3009a007c0f484ea809b221c55a803300ca07b41e18715003e01340f487070e12054c1cb8215022e277445989e313b608c42bf84910e7e00c41c5404d809a007c0ed872f05e61c0c7a7404d842a028c00f81e900ca07b403c804d0e5e0bcc052803313c627844ba811714ca01d45bd404d803e01940264079803e0194091804d8e620a7c026807882472c7c091806506ae1cc422d41238e5e048c027401f83b60bcc39780a500ca07b41e182bd03d2278c00f871b0cf608d4445898d175e32545ad8974857b01940f682bd131a07a44f186fb003e08d415b42bd857a32544ba42bd842e191431e89c9057a277a15bc72f052d0136019804c83d3177c179803303d208962f289e083d30bcc019872f014a1cc46ee416789e6139c2ed411380da056c57b40dd82ce0eca035c1b905323002032c72f00ca089403c803300d6177c7a7406b8bca019639781e9044a01e40198975014a0374035806502263d3a026c04d131901ae01989c913c603e4027867b0c8a0b044ad8b5b00d62f8c429898d06fa1ea41a3892b05e9037610a81e9044a01e401980a50286278c4ba80dd131a02e416089c90cf619145ff40dd842a028c1128079014a00cc4ed89e30cf603746df41e9844a3d1403c80330e5e20747a741138c9607a4089402380460094177429b8056270a14bc0a5143d0a26248848d074509ee35a8e88829f07346b6827b05ce053c1d4427f89c20b3c13f41ad83f206b40038b3484af002c25d8f7105e909562f185dd0dfe43b41a28742849b1f441f980ef0b922c4a125c34507b212ec57381870625068e167845e832b0f4c410418397e6068a0bdcd270d9209543cc417782b6005a051c18305d2028a08ec57300a5028e0bb89ff014626440ca829706661bf44378a6d13f604744d3872d140205ec17c89f8823b060c1268c69023906560bb89ff049a060c4ee8195134e31a414441c58d6e0b341678b890612183a0caca0305fe0c1c16d89fa814705dc4ff80a312f20cec46b886f14da07144d3824b13f6065415b8a02832b092c05181c502ee27fc4bc833b11ae21bc53689a713f63bcc4fe872d140205ec0ca424b838a269c0bb89ff014625e419d88d710d22ad42f289fd0496280c3968a0100422eaa125c29702ee27fc2c8886a838b05dc4ff80a312f20cec46b8869156a07145008021175627f42f2817713fe27744bc833b11ae21a455a8021175627f412589bb052e093445d89fb04ae280c364829b06fa196214dc66f1a4d095e19d88d710ce2a7c4378baf10d22ad407f86b70cbe2b2c38d871917121d1469c41c582ee27fc05189790676235c4378a6d038a27e419181c50bba27e20e2c0a312f21cb4501817713fe0cec46b886f175e07144fd85e513fa16447f541c5814625e439681c5074a280c0bb89ff0676235c4378a6d175e060c35b886517ba10ec33b867906961f644fe8379011e165400c902e838b26ec0bb89ff0676235c438874d10ce2a7c16081830a4e280c539832d11920ff2051c183049a095c0f081c5068631a40518538838b0c1c4fd81c50e5a0b6c5014257838a0c1c4fd829702ee27fc4fc825713760d3414d89a6869b060c0bb89ff049a31a4396895f14060cf45398ada85370dcc4338a9f18e20a6a12bc1c5052e05dc4ff89dd074a095c434882b067e0bd41a78288869719dc33c87d913fa0944452433f837e077c52988a50cee1f620e2c30713f60a5c0bb89ff049a28040e286fd10d22ad419f89f902f635dc20f89a71376280c1a186c91bde1ab488d433f852e05dc4ff81c50dfa21bc5368307064727ec17cc297030609342ef82f90a6d))) (q (ReplayFast.packedGroup 6 0xdd463d43d186fa0e5438981428307060c29c4375847e3a941ba43cb85920a6c0108144876719fc33e836c80cb0de47ef806487630234032808e875f0e946b28ac501a60bdc17d834319510e9e3e983a70922157a1d3c7d30fae1e3c16b8512874708240a1438f87e6103422e8edf0a7d0b860ae8679020909ee4f8867913d909162bd87051816278a073c5e90bce0d148768eb501cd082633d815c83e7238c6b940f3800203cc2ee899281e7044c2f8863901e60914518886910de20ac55a8baf03e625b4525885509b2082439688a31a56266a104c46b0be907ce0898245146221a455a80f30002085c0f98987041216dc5218e52841303cc08988a30056263c28687cd146221a455a882b0c722e7c384857f0b020e5c1dd879710da1f5a0f9c001022608240f983110692254c2a9854b131600d44c741f387b207ca122c00102260c6c1208c43067a2f7c4a982e104b639120f9c9890e5a35cc4cd40f38d161f32035c4470fe61fe424281f307c5000639683a30002264c4cd81130056392c5cf4001932a044c4518291071e1cb44cd82451312177c4cb800100d6398c1d38a3301e6261c5c98399072e21a443784b5107e2ebc53683bb0cce09ec5fc8474848b1cb44cd8113052200ac4c6857b048a2f0a1d3c99b022626543318c0b00022e421d1c24502250e3e2ef8a62871b31a412043718a0e35446d9432588f60514192816881cf177407343698dda12dc37943658b1e396400842ab9bda0aac3e841fd8b1e31a20e2c6310389009e01381fc80af016402b40eb8dee03aa1adc6330e490d6615b8f8680e301c452042558bc2095200bc555002d00662aa801886af155425440a38ada028a1aac56f014504f609e80a2826f04dc05143538936028a1a6c5af01450d2e2d680a2868f162c051432d8b7e028a191c49901450c7625180a2826712740514025804a04ca10cc6270ffd015e02b82188047008c262418997a20622175c02705d50c563588a50861318a408b430799060412125cb0d02cd00be017824a8183141c0604107868a041a182c0250ba50be601385b285e700942d442ef804e109a174cf5f0245095e1a28256854f193c15342e7863a2cb2170c64f0f4d096e1a4825a82130d3c08442db8daa041205dc0bb02450b1e7848144857b2a340a242bb9002045a067c0cf02190ade3f88142856b1f9c0ae42a59616059a151c38f05350a867bf815c853f40a414b42999456045a148ca2f02250a2e2438d6a84b703bc75a423b809208ea0c8ce870322096a13bc571014508ee3278209149e08ec1e88bde848b0904621833d12a605fc7244001867a254c6218241000205fe634858f040a096a000c27714c6263c13a80cf18860904051864900022674010906f02fe20d455a873682ff00044ce80211312085c17f8997145e24fc7318be10c1e18445f18a7b10fa220426a828b07de0fd4122876b0e6a0d942cf852f02fd00064cb8e63000109de19e89530482328c724427593360ccc0a1425b81de0d2418a4253821a05a4319820a8007000c655422f800608ba0ecc00303b109060018aba846b000c425422780061b0210ac0030d45038e00180e280a3000c02842118006249a107c003105d04fe001813e816f000c05b420b80060b1a04ec003013908060018ba483db000c60f41e98006438a0edc00318190756001849e8377000c85d41b980063dea0dac00311b506860018ef08317000c855418780063d320c2c00311e50606001835882ef000c1ad4169800626020b3c003119505760018a16828b000c4d741438006287209cc00313a9048e00189f2822f000c4f2411380062662088c00312cd04360018a10820b000c50440fd8006196a07dc003144503ae2af856302f238da052c50d1c3d02460018eaf030a26ba03cc003143a286450589e708fe2f3a036c00316e22b5437e82c6804301ac1ec802f00da0234010831904160a94107837506f617bc0ad8018804301b404883d9005e05a415486c90b6e000c036802f01220f640b48253054a08fc0108a1d13e601e411385e721da338a03cc00320ae37ba010c00300da00bc04883d902d20a946f79057000601b4017809107b205a41528def01d6000c036806b005e02441ec81691e4e0a946f7831b04a608fc051884b1dfa217c37e85e70c36060443480fb16a614343eb8a6305c20082036c02f07b201e403681bd014903ee5aa8869107e199c06ec97f140e35b44cb406d897e01b4151407980d60f64017831900f2082410084bf11be17bc089801880f30f6418c81bb0422187c03c40b98a02120a035c3d901ba0c640358c011a4e0a9407d80dd07b20c640358d27054a2b9c05c831280d70f6406e831900d606e41528371097d01ae1ec837b01ba0c4c18c806b155e02e6104834911be013c00884f309e214fc065406b80060f641be80dd06260c6c035802f017217740108a171302284433d8d1c81f7177410840b987b20dec18c802f01fa02e407d80911a3e084207ec8df0c4229aa07dc3d9063237fc0a240dd87b200bc06e829906e9037601783d90bc601b415486c90b6e0372075c3491bf1037606585e121d9008601b8869156a008438540cb800637e2010c021147101b625f825b00da061a052cf17017101e621b86c880d701ac364800300f22872035c0a507b201ac06580dd097e) (q (ReplayFast.packedGroup 6 0x1ac4056806f082e11142a6898b066621ac37e8bc710d221bc4338599107e2ebc5368a9f1b4a2e242ee83b502fa274422780930c22015428387d706ea06bc39a880508a713f469c444f868e109c38980a31d4a0d4c2f183a6888b1ac44c6886b0666268c37e8bc710de166453685dd13c22e2c21d90ce815b01bc222829f01591116107806f082e0d7435883a30a9a262c199886b178e26842cc8c691dc50e8e05e89df131a049e19986fd16a621a44378867039e071c41f8baf153e0132037c41700de049c210904f074a1ac41d1886b134211844b9833b0883235c215c2c110622f1c43788670b462ebc54f83691a722e2410d43a38a9a1ac41d2886b134611844ba833b11ae0b044378867175e2a7c3768da50cee0ed43ec87d106ee22940698902824f413c10784170d6210ac2a689cf024e21ac4d0831106760e8c1768972887f1f441d7442b8d6202f44ef886b13460c4419d833d12ea0bb44ad4311874a1bf45a98867037e2a7c17a8233055d01be1d2841706960d1c14280a306aa130c20f86a700e20a0403782f482ef0c440778176884f1a84387813706ed10862ee86a8883f0b84142441798520f42026cb571b4a1ac4446817d009902b6056831e822b444c0698d3a80df01bc1d28713082e04542ed84c70a06138c10244179a1e444c1d3428f937226941bf8b2f076e3104442828e83470b340d14195832a16aa209c393075110363468b448807109413f43f9867a44821fac34904750b8609b86a085b73db431c82da809b013453f4283846a0a9c07d419987ee0fe40cc82e0849f37542fe408f849e0a0c047801687cb0efc1d943cf8dee158a1e6c3cd13e20a744dc43cd9ae236fc809408d803634ec00c808d1826023a1dfc59d0b890ece4f889a507863692139c851076a20fc1398d6487470cf44ac43578676261219bc4870f410c8e35c8a9485c3066c1d54193877e064a00fc1170a0e198c00581670ec21dac718884310360f34333801f0afa0cda146c57b0f6907de1e786cd03ee2e8a13ac6bf0c99029605281228487038406f805083d30b243eb87690ec22e0c42888871052210c3768b57149217dc342866715720a340e38604836f1adc627415188660ea2096c6330c5e05a203dc9b100422712009c143142609d456f400b822e19dc00982e10412050c0ae867f02a2048c03d812d0e5a0a5c08686af0cfa0bfc0b381b703d20a6c201800b0e2506de33b801305c208240a1815d02a2048c096872d052e0434357867d05fe06dc1a3871300160a6c75283f5085e1404267848b06a6084411f866b0bc6210c1d3888b14ed08461bd85e30279002e08686af024614140b38bad1112221c4458b7103b620fc6258baf1ab20b6416b81130272002c21785010422133c5a48f5521f2122c00484870cd6202c3d0824309fa316c0fc41b78cee0b84104814302ba19fc0a881230a0a01ec096872d052e043435781670b3a1a646288889110e2dc43e98541027206dc38983230536312c1d182d905ae044c2be800b076610bc21982111ea90c8e752842f0a02133c2f08356836f059c2bb859307461e3c14d81211d4a0dda096c5dd05c101ee17085dd07ca0a5c355815d02a206dc17082090286004c08686db025a01ea097c45f101101ee27f81230a0a01ec2bb83470b9a175c2ce86991112221c4098b710fa6157c24584f508762d442998633019603642ec816880f70a6c282867f02ce19dc38987d91d4a044c2178bf709160c8c2ce869918a2221c16682cf0fa620fc2af85650cd615f41d9877b0f5e04bc03d8246825b057408683e5052e1aac0a881b709fe048c282867f0412050c17081670cee10345d68889110e2dc40ed87d318960b5c089909b085e08442678f5509160c8c2ce812c881b05741f282970d560544091867f0412050c0b384038aee0d1c2ce83a287cb08243968142836f05440db42538a82048a102c347014506de1fa812282a30b8400981b70b6a433c2298151027d06de17082090286004c1f28403040a06dc38842058e5a0a5c0ae845717961a0418c8539002207ac2cc820504a62dcc5ab41b7836e04fa1f2c0130412050c0ae82e107ca100a202c1e106863ef2201c2e100262f2c29d43e58e5a07a414d83b5052e10ec2018457089e04347ea8d890c661ba4444888f02d22dc43a685e307ca185c04383f703d62e02201c43b0e5a0ed414b813920b20fb62ee810c87a3048c09c8541022d0e9e09e83548747141c1de8723110e1f4c06083a685f7141c0b387d3074e1e3c14d812106f1078e2a2811083930a542ac409f90fa21dc0e4876a80270b840a282fb02260b2412081e3005607540ae8297022e059c33b85f10026050c1a383d10d56369433f867d16ee22243df8c8719020fb2009c1130592059c3448687037609ac04f80130f7e321c46a80c90b4d0bee0f182fb0cee0a141d142878f5e0a1c1234285868e1f620f1c2fb022e05140ae86770412050c170872d052e075420181130fb20e9445285930b9a078c371828510c2093c2f086ff176e14e406544039b4a141c1d643f58a8204e21f7c413198d0fb646a85a685f7051414d83b701c6045c0ae86770412050c39682971b4a222444387b903b2076c1a3834b0e26323c1aa418185ee0bec0f08180820f178c08343e586fa0dfc2308112809b0a4c02643758956) (ReplayFast.packedGroup 6 0x44c18a83030a0a01fc444888711162e3c0448baf0d06202422a407f82ba141435581e9021a0c0c0b38699005a2e24218807f08361fa43d08089106a082c39a81ad14b62102044c82b0fae17d420e81a280e339fc07d900b00e227c44ed89ed13de263c18183331d1e022456d8bc70e3e141c0ba407181f601c2042c35d010a057414b8117020a048c089831502d2023c4448da5011a0752047c5050ed60b240a283f503c502361fa80ca811321a44378867105620fc2128baf153e1a1402640859cfe02144f889ed131e18e40934085a17a18e4038c54300c30e8c4f14039811203ec046800b02ba0a5c08b86ab020a048c086803902d201843ec82850aee1674042869880c30f9c030807080732dfc139803880e30f9c07d80711216023c0df85f710522a7c1c3869908b5023e1d280b880e30e94140808f00e10236044808d0fb20a144528e7f01f6402c1d2809713e209ec4f6886b134a0c4418d833b05ea077c4bb40978b3a2f1c18d82f50a86077c04b408d811a39fa05ccd9f011f0bd41a78114811b0224037900b0cee03ec1d2808d13e227b44f7886b134a0c4418d833b067a0bd44bb895d067e095c4148501099607b45438c6e811b402c33b808f076a359411f8543074a278c4ef8121038a29fc811808d1081023e2a183a513be04840e28ff120462224046cb8f067d02261d2808d0fb20a142bb88a504ba02240ae8297022e1aac08281231b7e167444387d3107e030453f823f05f5022673f83a5011e02241da83c31aca32a417a82af1e0e0482044c0890a86025e05e81c4811f0e940ef82f5069e032a046c3a500de023414b8105011e0ed40ea8d651daa0ebc6548fe4811f05741d28b7f02d202e4065408d9cfe19dc1d2806f012e08041da83c31aca32a417a82af215e26a44b786b1165501861d288a5068e0184047808d019a0452100c67700de025c0448543038b03e44ef8b2b12e904f640283aa812f0f9c1d2809701720b6c08a88671b3e2a7c03281d707660efc2f3813c8173193c1a7872700920bd410180650502033436e8451085202e2090c0f9057621ac4d1406f80de177c0e2829700de0414102812103aa179408686b706a204fa090c205038a041408b8201041e0a5c09c816700de0c3c08686b704a2044c172834706960d540908c7303fe0a6a172c6b70a0e1c6c444888b111e2e3c4078b710ed62ebc3a68a8515d20b3c17281cd0bfe1492128c1c5020a0c3c08682970d6e081408b8201041e04e40b3806f04a20a6c38d8889111e2e3c5b8874d105a2a142068ae910ca0c8c33b868f037e069c0f5843d0266141c3b580e305b237b47de845f02220c6c1c58383033109461d28327050a1f641b788a504a20de42f5904b09dd0c9e35b86770e9620b2187c5e500dd0a8654f8a55159a2e24115830f1bbd08161e881c5838a413a099c34706ea04cc84d41c580de177c20b83bd00de08141518c29041e0f0c1e283c7076a071409f854d139e11144d0886f02fe03bc3e88abd12e6310c18c898b0582073463c41c593460a84434886f10ce305441587bd14da2a7c452844f131a0ccc2f289df17b22724459820f13c20c9c57481c5081a10c41fd814f07121cd41c988d4889f0e941d784bb0269105e03785df082d111637e837308b1105e1028445221a08142228c291546105a02fc05f0de511161078c290e36222456a83730542268a202c33b067a0ca44bd896102fe26a2102c06f080a081220bc20f0a9a0dcc612813f12e605fc4d043ab875213f41d586f4880b1adc2a685e513a10fb64ba817f12b50a864ef8c25027e05fc4ba42058d6e08920c7c347040a04cc18e8ea500e60e9c09b818e83ff0d2c1a3837506aa04cc09b8ea5026901be150806f209e0a5a056c3470e2501be20b806f015a1ac40ff813905362eb4444888711162dc45d7844f0536002c5ad816907da1774086820b171607640f5843b059628d4202811287db002c07183ed03b320fc0ec8aed0843122c1ba41ff88421ac40ff8a2510d622244d08ad50dfa04fc19d8333088907fe358886b0a9a345c4d1888915aa1bf409f833b066607fc4ba445b8b320812056c06f041e02b400582970536045c1008105077a3a742fa40ad815a413c614813f041e1bf435882330a9a21ac22cc33b06662684222c97305da262a119c6fd13be3094435833312ea268c0ffc2ed131902b6434882b03fe219c54f8869105628943588da52032145468b406f882e01bc005815d02720a5c3558233015a1114227811302ba0a5c09c816708b2116c4298851109e2dc454f822b0bba04340e281d888b71aac00586eb16b605a42ee810d02720574355845b1112119e5b884691715116e38d83b51d0e04fa22cc113052e07540a28da505920764443444582721114227c63107d911161d2829702721114230816916b6214c42787a9153e1c6c1da83770fa2034c088892b1b3d111614b81d51b4a222c5d78b5b02d230cc09f423380de0a5c355811702ba002c20b835d041e080408285f5105220ac41e8851157230ac245823302260dd428385f510562144414883d153e2e0c166804c86eb0d2c102423380de057408282970d56002c1078117040217d4414883d14fe08fc54f82331ac901be150806f209d0dbe38988a50b2a023a056c34b068e113c1aa836f026e3a9a037c0ad0842))))) (q (q (q (ReplayFast.packedGroup 6 0x263a00fc6b7003e003c2f290a6807318e42838a3110d221bc415880d175e23dc09e84230af2093c5dc8524803f08940074017874a0d1c14281350d3a04dc0c78fdf18320d34008400f80de003c00b803902ba0a5c35581050536007c08983bd04f208a4210401f80de003c00b8039052e0a6c1de81050d56045c0ae800b08ca0b7413c8b7f007e122c0b480fb148601041ba859901c6007a020ced500da28a413e403f877a2eb413c8b7f1112221c4458b8f107e2ebc34180710bed00e601c8a1b13d228344e386790c72010401f8a6f133a0a7c1bf831f16a600a4538403f85ba01845068a1b0a4e119418f803f1462026c20c886f09ee2ebc60e8feb0c9e2612020ca1b08ca1ab41af86b300da26141ab8a0d0c72286c33c88d3063e28c45a9841d084621bc4338baf0386010442a406d88ae01fa01cc06d0072277c80c89930666154456d896101d2281201cc6390071010627e8559100900e601c80850082265c03989c08083021423286790082222456a8a3101ba03a41fc40418cf22e246608da506660f1c02040858d5a402c3588457209a01fe370858f148501ce1998e9a80db01b44ef8439137a2eb44448ad50aa2258403980e901f501ce43586fd13520cec176897a80db18e4232803900da2704809807310ce2a7c61884eb0b32290a036c2dd0d6219e40368889110e222c5c78ad5107e2ebc3418a53184a2ae4038ca7f0dd630ac26981a9016901b633c86b117122eb43038da5076a0f1c3e881e5008100e607c8d1711122b545188233067a256a00bc00f00de00e40598017022e1aac091811305362eb42828c3a802f205c8528fd108ca19e400b80678666392201cc0b3001e01bc01c80fb2016019c0b3800b02ba045c082810d05360ef45d68b7f012a22244458b7103b6030c10582d105ae0b641454067a14a402c07d806713823a64039406781f6402c2328679002e0cec19e806700da22244458b8f16e22ebc59c85430dd610644bb89ef09ee2a3c0f6406da016417a033c679201603ec68b89b713c204844ba895b11120ef40248257171e3f542808b61105900e6007806f0072057408b86ab020a048c14d8505077a2eb45bf888902d21dac04680e2807300e403f827a8073003c03788171fa242943588465002e21ac19d833d19be00e42a189a507ea257201cc12107ea256a00bc6b10dfa2f1c5e78d4110d2219c26b84b309fa20fc54f880515720f343fd8a7c801f01bc23280390a4e003c14b8a1b13d2283431c8679002e267414f8d6d0dfa0c7c4c2886f0846021c5d78a6d06be2854375860f05e2021200bc00f052e00e4293806f08ca0b7400b803f00c30d5c19e832912d60bb44d9403f942a0d7c50d8a0d0cf20a5c31c86fd16a60c7c113886910de069c4158baf14da015c7f5860f05e207443f58266801f01bc01c852708ca01c401f80fb2016003c00580bd14b20ccc37e886f10ce29b454f8061140e283c4328b0f087626b42a88a3512c9018637e886910562c044338a9f10de29b45d7867910d62f1c38d80b9171228141e382170c22024c290841b0e6a141c3eb80070345003e037803900e200fc07d835d08ca025c03081050226003c18d83310372044470581fc801f0574086811702ce085c0078889110e222c5c7806d03b2147406185f505920b3c0fc841d066d003e0ae810d0606059c10b900b0a4e1c6c5ab8b8903aa0f1c1e185990a42106c6348507022202240638835001e082c166873480c3025c10b900b01f6149c0308067140e283c4cb83331d1e2d4c788886910de219c0e3882b175e29b40618a9f0bea21941788b0f083a111c0fc87a30ff1019e80580fb01ba28144c983331d1e35045e38adb10d221bc38f8067107e2ebc53687b10cce30ac69e861081bb402c06e888915aa1bf41fc80cf06a2090206ed00b0e360e1c5c483c70b3201041c683f8808335045e788250846086a01fc35d08ca115c0438235012e002c05e8a591f9a310c434886f10ce20ac3de8baf157a2a7c05c8a0712fe0b040e6821d044207ac020803f0d5a34e427b8481083217e201fca070c4617e423b803f05d502e635886790cfa36945c48479078e1bcc412821a812f08d404b815d020a0c540b440979f9a310c030886910de219c5d78a9f01ba20fc3588a4b0dda0afc23c804d8a3a0132043c457148617a42dc858f0bce14ec370904b010e0aa46ce837a80e301bc01c83a5002e01c433b87d9050a0dbc2e6809680e301bc01c801720161b6c07d852706ba1194038815d021a0c0c05c8da51faa025444488871116111c5b8883f175e1fcc105866718561ec469e40b9876a10fc0ea40718a4e119403889e3140e283c039886910de20ac5d78a6d0bea1bac43282f10846021613384fd0fea2022039c9e30dfa062c37782b480e301c4502886b010a26a2038c3a500e236944448b8f15aa294c37e81bf1ed101c61d283b51aca10fc11f8c090cce21045c78ad50bee28cc0df8a26802f0e9403883e7002e367c17a8115021e2a2a00bc07107ce0e940328281076201cc485850109960dd460e80170c9e079a04bc537082a17ba042c43f076a0f541eb82311faa163c008848b087613fc27a40718fb21734521403980de00e4038827b007201bc038800b00ff150c05e407186ba119404280fb00e2059c0ae8297022e1aac0828123021a) (ReplayFast.packedGroup 6 0xe402d89c7136637444f480d9138e0b4443487d70a0e0d2c29c405b8072003c00b805b012e1bf44338a9f10de29b40578bad0e32345c2cc85e5077210ec29e80ef1eb902be04b86fd10ce2a7c5c48ad50d6e17946589017015e154400e8963058202f60bf897c815f26fc4338a9f18621664042c3750a720c74816405b812e1bf44338a9f0ace181c56d80970dfa219c54f8a5510d2149c2f289bf196226ac2a880ae807301bc0078017012e1bf44378a6d007227a40588a1500b6021430780b3887628d48594085942a28344f481ff012e119404d899d00fb1aec28388d30dfa21c43a688690a4e1f5c28e82cf008215444b5817f130a0b0419082e302c1016e01c8a0d01622854007801703fe27a404b86fd10de29b44d9805b16f62614434882b0a0e1f5c1648551133a25ac1d2833f1859016e01c8a0d00de003c00b8097016228544d989e903fe149c23286fd10de29b407a850711a621c43a688690fae1f7416482d3133a01041e0805b130a0b0403e816f07f9016e1d2886910560cfc06a82f480831ae4283886f175e21a43e9880d105618ac0ca805d090a15f420e8561028e149201cc00f002e07fc03780970dfa21bc536866308ca02c401c804113be28141588adb0c220ed40f5831901de3362020c2ff0dfa21a44158b0110ce2a7c5c4883104560fec402841b0f3e21bc5368baf0a4e119402087190e360ed421f805b0a0e02cc0428aea80b71bf4434882b1602106c3fa879f10de29b44f0898d18ea21940388267170a01fa020c6fd10d220ac580883110ce2a7c5c4822b08621fa41ae886f175e1f4c40684650d6e32c428380b30082016c2be85610abe051c24a80b5883a1492059c59918d2449a04dc43f07ae0f541b240398dfa219c54f8527007226a45878a0480731bf44338a9f0ad621a44158b01171220c411583fb100a106c3cf886f14da2ebc01c871b078630244d18aeb0a0e021602e809b0fad00e637e886910562c044188867153e2e24115841b0fea1adc658844b135600e4042899480731c5c35b86fd10d220ac5808867153e2e24418822b07f621c43a680b312fa0b040a583a9007102ce38b86b710621bf44338a9f171208ac20d879f08621e4c52a886910562b5410b8551003a1b9c15f830d10da230204bc5e501f5005e00b80b280bb0fec04b805d027902260ef88a4803f0ae4454839300bd005e007806f08ca005c00f8167022e048c14d850501122eb4444888711162dc45d780b5017a08d40b482c10de60da42f2810d1eaa334487c87d709fa0b6409740bd85fe2eb44458baf11122dc45c78887020a059c23282170bca03ec0868aeb1eaa015c87c87d718960b5c16c8433090e1e4440287a103a207e42fb82b91ec102e614d8bad111202d6071876a81530ae47b9814b023d022600f8088812b0ce4088403f8122308c192401f802e003c037801f214a00fc07d8095137227bc1de8bad15b62224199833b067a0ca45c78b71131e25dc4ae89a50c1e095c21d850103da106420882ad1fde17b40664095854a0254444888b171e2dc456a8baf184a28c42a18333136e278418489750196263463a860f1eaa095c02b843b0a5a14a428081b703da0b5c16c8419086635a42fc409b80fe016c229403f807e276c4dc8639175a222456a82e9146215441b9831b12ba08ec4d2403f807e02562a18d16807f222456a8c25012a152c2a18373007d02562a182ba807f25d44ad83f51345005e007806f08ca00fc0b38117020a048c2828095002e044c04d8889110e222c44787c916e22ebc3a680b101f604345758f5521f207ac2c38145016a02a421281db059e12143ce81f90582073411140b582260cc4197811102d217b42f58316816317940074073866206e41978073022102a61e282b902961bb4347805e8137044c08b8105001e179407d85e5021a059c331806080bf0da402f409788620fec1c483a9084620b2030c02d0d321c645c48ac700c220d4296860e80c310c43f4841b0a0a20ac21287d704fe068c20e840b0bea12c424b4017812a00fc08b81230a0a04140b3835d001e01bc16e83a5002e01842ce8889110e222c4478b8f16e21f4c5d7874d0bca03ec0868aeb1eaa06dc02b81af012e0c6c18082f504de06fc05885f90a3e158204bcaeb0246167428281b7035e43e47aa860f05ba059c33187030136025c0b583c70a8a0444054814504de12ec05885bd026902a6091816705fe11f40b490b1069e01242eb8d8a81370f1415c8e9702960da41cf409789c210c405887e91125025601f8089801e021e35b85e5021901ce1fa816880831afc35e827507f61df409e84230af2330c0548524807f010485180730082007c007803f10d221bc4338a6d153e150c4c78333105618e438d8b890a3a0f1c1e185e513de3c440498735039a009c40f40858a0e203441587d70346107420585f90aae22d203fc1af03f101ce020801f001e01844448b8f15aa428c1d2854314620ba418d833f05e9018600b871b076a0f0c60a870d114a113a020c01f001e22cc15d89df13b601044c68333146221a4437886714da2a7c01685e513c201843074071946221a43de882b07f6053c39a8dc908262352030c719171214c4201404193b6277c15d801f001e0e9400b86990b3a22245e38b8f06360cec17a833f12e900fe2a18a310666)) (q (ReplayFast.packedGroup 6 0x59475280410f8a1674443888b18a21f4c41f8baf059a030457686670cc2124402f4041808202b444386a1107e04dc598866680cb002c1d2805d05ea05a4032835b083d01ae00f801b001e019c02bc31b074a017417b82f50232034403281dd0762052400c841e803f003c00f80570bbe01aa042cc4b022501ae14b829b077a045c0918505001605743558da5110e222c5d785dd021a09946258169022604240654057801e177c1ae801f022e048c282829702ce006c007806f08ca002c0ae86ab0bba043402b859d0d320d6c6288887111605a43e9883f175e01740608aed0cce198408984910362017e1678433090e20143db805b89fa097c378405782ba1aac2ee810d00160104443888b107e2ebc3338265047e05a432a80cb0092059475280ad05c20de200fce7f001e177c00d801f00de015c4f889b90d620ef45d68adb111227bc56a803707ea08ba02bc01b003e01bc2a180f9136e345c1de888915b62b544f0808d006d007e00d800f00de119400f80570a8627c4358805b00be222456a808d06c1017e10b86b10a0e150c17f822b17121c642d0841b0f3e17741b089ef10d221bc31787d714da01fc308405d874a118202dc0bb12ee10ac01b405780de003c00d801f0bba0d844338a9f008317741a3838709d616641da8427015a3a94280842f099e0d4c1d381bd0421007e4f180f913b6007c4c685dd01f222cc4f0829914662b6c5e3886f078e0f142d28a6d0836183c7aa81a30a623a2a00fc9db074a118401b897510de219c32182c1175e2a7c3768dbf0cee0a1200dc00f0036090404881090649006e007801b052e045c09181d5028a015c14d80e30082007c0ae40418a0a059c6d280411112221c44781130f92321c2b4874d1ba22d0407080df022210cc084878701da05a202bc00f0bbe0d740a281d5022e0a5c0b3800f0e06002c0ae86ab1b4a221c44787d3107e1d340208113002e16740608545022204240b482c102960fdc1cf82630ccd01066d285050759006e00f801a805b150c4d289ef07862b6a00fc5df001d006e007802d1cfe159c00f8adb0082006c30340418be22224443888f0f7e1f2456a87b90e9a00dc2a180cb0ffa0a3c084898e803f278c07c89b71346369456d886b1112007c32187c912ea04245a5402d9cfe003c0138039214e00b400b8ad307c900b68058039214e18bc519886f10ce29b454f83b3005a1c8415285051eaa169401fca3310ce2a7c56d8b8904b2106c0d18e8a8073402c4d1829910d5005e1a383a5083e0a141bb8fdf002e34ea013c5dd001d007e45989db131a268c16483c310d62ddc38d86431112221c44787c90a1e1d3448d912301be14ac2b4833508be1e2c054401b81f21ac47c940178d3e2b3c045801b094e09da007c06f08ca003c00b8527012e00e40b38297022e041400f803f05fe179408686b70082044c042809b0a0e0a6c5d6888911162e3c5b8876b175e2bac0f580571bda0254013404186620cbc088817f02d100fe00f831b0072045c14b8017001e01bc1208091064a00fc0748897021a04cc02086b70a0e02e200fc039020a045c14b816700de003c00b80970a4e119403582ff0bca043435b801f05362eb4444888711162e3c5b88baf10ca2bac21d81eb00ae03342838c4b0ed6044c6f68027042e0b0407e804b17ca1bca013c2d90a0e1adc5d6888916e22bac432888f0e9a222c5d788870fa62e3c2ff805a803f04142f2810d022e059c04b846503fe141c04d8113003e1dac0db876910a622242d085a310521eec5c48c8100b9007e35b82cd003e07bc01381cd154d007e16782cd0a0e0bfc0b3816902fe0444063801f15d620d45368b71105620344458853045634345c4805d00a215f405a401f859e0b3428386b700fa2224443888b111e2e3c4078b710fa62ebc3a6814110ca17fc02f8525003e1cd42d1821880fb08ac6868b890e6901ae01c8105022e0a5c00b800f028a01ac14d80e30bca043463888890f922dc43b58dd110ca141c06c843b069614f2035c039028a07540828117052e059c037800f002e025c293846503fe141c03e871b1112221c445888f171e2dc43e98baf0e9a02c4086909103ee21945758bf90ed61f742ff80570592017c03585a30abe1e3c10c8407024a05442fa406b87f601ac3c8841d06d501f60438296807300e40378017001e101419d833d0652022405e808500fa0d5c0bf896a80fb0fb428385e5015e025c29384650d6e026c06a8bad1112221c445888f171e2dc43b587d3175e1d34580807c81ab25c40bf8956817b0fe40bf8c42815f02f44b1408980720ca419d800f002e101418d806f012e149c23289b30482024419289a3114e00fc0748897135604cc35b85070082181c4cf8889110e222c4478b8f16e21dac3e98baf0e9a01f64328aeb05b217fc02b805b80be016c2d1812b0f1d017e2d084db0abd016e16c82d70e6a01ac15c840700be04a41e74041874a1f6404482f48073003c00b80970dfa21bc536803900b627a405785e5142a0104113860f087601f4066c34b0a6d01f60f588690a0e1f5c5378ded2165010602d806f001e005c05785e5142a00e450689e9012e119404285070d76271c46986fd10ce21a4293807d052a1f5c4ce82d9008205ac2a8896b0fa20aac1f4408586960212057c00f002e025c37e886714aa) (q (ReplayFast.packedGroup 6 0x4c45f8a0b13263ddc199801701f6281432c86fd0b0615ec434886f10ce2b541248ab514da2a7c13580ff0126146a00bc0170c8215442a18046802f1bf44348ab50bca0152009c06b01f6004c01580f306661bf44348ab502be001c37e88670056141c5098e8d0ed227141648551008626c44b485b707b203bc04186c88027001c7ee8bc1000e03ec7ee83330dfa21a44158b0110ce2a7c4378a6d0a3a0b0c5108a13175a004c788871b002e376c04983c3078e0184290807100fa085c01e406b80d603cc5e080070a9a010c01a89d680d701ac5e0800700d628840038333056e1bf403785e5143101be4338a9f053a005a035c06b063609041fc8c430476096c798406b800e266c5cf857b0a862bec4c74047808e27b2033c00705960f2a032c39d0b0a03246ca405f800e010a01ec007119e260c7b18b11007901760038ea880af0d2c5214055800e282c4718a44804f009c4d1404d81e2267a00bc869105619e43428016808f258407489ce8083141c60b403f8b7610dc1f98ec2807330e4086402793c225d478c8ac280470d0c0f085cb1bda3ef200fc41d05f210cc15f838102c204f2003c72d000d006e0ea871a802f219c54f886f175e21a441f804c801f107417c845f0a2615f42cd878e800f01bc007801b000e0a5c00b85df0bba043435b811702ce1194005815d0046044c00f829b0072009c2838169025a0b045ad830317fe214c42885a316e21dac41f803d09222bb200fc3bd0596007a013c21702ba002c35b82ff022e059c293835d007200fc0888027078e0f1402b82cd059e0104443883f15da1984248805080830f141e386b71a1a01541e9841b0ea220143c08777008e010202bc3310a0e1dac37c88410f86199c5768c8116fa09843044041818e0cc416781a301ca12445768841108a20fc3bc876f10a2042c1f8819b0de203ac2bc84fc804f0cc40ae800b0d6e059c00f8da504620b34167888f091e12343a6819907260e44144402382ba002c35b805f02d204b45ad8851109e20fc54f86670e362eb411f83b51aca0a6a00bc007052e006c00781d5028a009c086801702260b242ef801f801605746d281d9110d005e00785df000e009c086814503aa0a5c037801b001e002c0ae8da51112221c5b881d91de6038c00f8168800f003c2ef800f00361774003801700823fa46218057142a26144e3835f14de26747478e8d0c5e0b041bf8a7110d221bc284850b01921ef45d783690045015e621900b209a015c3178a33178e01744374041800e006c0208017001e17740838119216a402c02b862f14662b6c5e3886f202601762cc8a6d02022e2a02bd01712fa13ac19d8aa111ad001e02080170036003c037805f0bbe01742ee800713d228545378e8b0aa2141c4b5834b18d1001e02e8465000e015a02ec3f901de31a458a8190800f18bc805852715b628cc5e3817d10de219c2cc8a6d153e31a463a8093000e07ea02bd00b202e26fc4ca80cf175a01741bf82cb111203bc1a480490e92046a020c00f0bbe005c2b3800f0be21774020821700ae2eec120806511a627a44d98a15138e26747458a330a0e04c2032c2411776402c38d8889110e1efc56a87b90dfa0a4456d89ab137e2ddc597837f11f501062b38e15064a402c38d888915aa28cc020405780de003c00d85dd002e159c084809100ae01744f489b3142a271c28382d11d150176805871b11122b5437e82990aa22b6c4b1405783c2042432a834706960d540698c1b0301005e00785df002d01064be8c091546235a00bc00f002e010402e805718850176020800f003601bc00b80390bba019402e89e914362854519862f10de29b40598b8a80bb1194805805d146618bc56d886f076a29b430881eb02ee0c62032c041001e006c037801700721774232806513d228544c2835f146621bc5d782650cee06cc8594065874a402c02e862f15b62f1c1da85990fa22b14069892f080214e202ec97d0c861102020c00f003601bc00b80390bba119402e803f000f0fe485a821705fe149c8058409146618bc56d886f10620f1c1e28a6d07c61fe43088735000e111c307403f9d0e0f540fe4039869610d200bc06f0036003c01380170482007c1924017804e005c7a58017004e01bc232900b008228cc317886f10ce2ebc5368a9f0e422c3c4d6896f162e3c2c6d28d390582137c1e383690435005e00b8027003600e44f489b3142a0d7c4ce8a330c5e0b242078869087639340664039804e402c10b801700de006c293800f00720194519862f10de219c5368a9f0e422c3c45389ad162e29846d284df17120f1c29087350a0e001c01f40658caa26ac4ca8c0905921c6c44487c9166e154406c896300920594684834b06ea0fbc29e401780de006c293800f08ca0e9400b85dd003e3d2c8058041146618bc56d886910de20c48578443078e0f1441f8a6d171608fc20d866b080e43fa020c9ab17de25f200fc3a50caa04240f0818101a62b141bc8fdf01162b3c0508765002208dc0c6853d08e6178c69d860a8037003c037801b003e01042ef8065052e045c09186ab053614145d68887010a017c0b4833904aa0442032c06720ce017e32a8c368083003c2ef835d003e0c6c00d800f00de11940358167052e045c091800b02ba1aac28285dd021a01940898331065e04440b480490caa) (ReplayFast.packedGroup 6 0xcf44b04071867a258a032c33b00d5015e05085dd014e01bc518886900ca028402b807101120b4441585e5012e1f5c28b8082811702dc0004071811601cc038800100e60e3c3e880c0811700d402f4057814e031405085dd00ae029c0378a3110ce2a7c434807b00ca028404185070bca20fc037808b017a36941b187d680af029c050805700bd029e05385dd01410346068870681cb08ac04c40a7814e001410786fd10d22ad4613857b01ae0a8a05aca9d11ed029e05085dd014200cc01580a7057603b42bd8c4d01c1029e05380e511c600cc01580d5172602d42bd88b301d503b600080e9016d029e00080e50066028414182a70dfa21a40768345014d03b600080e511c600cc14186fd10d22ad46b98033014200d47d840eb89ca26da072c5e50141038637e82bb1462428a06ec235172503661968c68814f2ad44718d73014d03462bd8b5e814f00044e08971137a18fc64240a181420174050805f0142031401980a100fa019401580bb01120b440418a330a0e35ea050c0a1027e028461480a10d5200cc01586fd10d22ad4053857b2205033e00082ed020d029e00080330b6e028435486fd10e21d344378baf10d22ad457a80d105da25d2050c0a701960004019802b014e0364050802315ea15ec067887d15aa28cc89340cf8bbe41aa050c0330b6e00ac41180cf10d221bc4388ab5175e1d34068857b0aa20282068c0330056190c01489e1116626dc6b9838505822f0c66a80d107fe15dc1098d38814f000423280d9006600ac081810901ba00dc4348ab5014e037e12a800081bb000406c810902061194019802b0176033c4348ab5014f037472880a713c10376067886f157a21a455a89bf115626dc4cf89710c5e2b2c32f8b6503e2055c06dc3890ea50366019802b01f61bf44348ab5184e15ec4db80d79aee277a06ac6fd156e3e1205dc24d0001029e4ba89a31a7e0caa033cb1515c5010e16e8000804b16dc08e401397120262000c0010bba004a002c02b00650006019802b000200140128087037605141648066804b00cc009802500fa00ac041850700023a3c2ef8042804b0014019800100560e5401289e113560b241b84025806600041ca80050482004c2f8802b0c5e3a3c014865910d221bc43388710af6160455a87bd175e29b452a874d1166268c1cd8a451be20b9c16480d1004a319c18281f1014d024e357867b0cce1b145fc824680cf0dc408b4005800a177c0094005806600ac00280bb0246143400080670042354404940bb800a021c0dd8033000200ac009811702be21f43df85b718d2044459385df00cd0016002805f0066001403e862f00023a3c01580830a0e010c2db886f14da004c06a80650d9202ec06b40d58066001403e80010056020c2838e8c808700cc0218000800b001485480330056000438a85b1072a0ccc3178e8f00521964434886f10e215ec2c08ab514da1d344ed88b3073629141c580d11eaa068c3eb40058066001406a8408800b00cc0008395066600ac3178e8f00521964434886f10e215ec55a800514da1d34459839b148a0f6401085b701a21cac06bc6d31b7203dc0f58615087614ea06ac5b718d1034636f8171029a0e2204cc83100520262067c8d7146625f205dc5df017503362ef8020819307d45fc830b01b618aa002cab51b6600144c640c787ae0032062c0730a9a020a060c5530109017602e808280e3151c0384005810600144db407982f2157a003c00700f100860038020817b001c06b40bb800e2cea034c00700d102e600384ec8077001c01d40b5800e15d2059c007056502c600387d4815f001c15b40ad800e411a054c0071e9d02860038f368137001c0da4097800e0d6204ac0071e4d024e00381a0811f001c0c3408d800e233a019c0070065022e0038a188113001c4d84087800e050a042c00712d1020e00389e680fb001c509407b800e2882039c00713ad01c600389f480df001c505406b800e260a032c007138901860b0815880ab0f647738da2808f1a5c384826d0bed010e003886910ce1f5c88b82c900f500f60038a0b14320d6406b8ab916ae369414984dd14fa05f436140298d2215fc5c94017973e1a2c5188869156a1c240a98867153e24ec4378baf0c7215fc00b8389045600f200bc68b04da2d4a009c007002604140898017036a03ec0148241000e050c08b802b0af60414086868b0e0e21f45c78ac9170e0b7c0b481db0662044410a8c688053001c0a18117005615ec086868b022636f4383841d10fa21fc4408b8f16e22ebc56481c7005206ec34d8d91059e0bc429a8051032e04940aa4017802e0904009811702260cbc039833102d204e4088825b04a5005e003801302860414089868b022e005c015857b0e0e21dc28385e500ce1da200bc013002e06141078235022e044c082804310fa21dc0238057011e048a023c0070f7e203c14b860d0286141c52d804702220fd40a281d50541011e2bd8507018e165c2f985248087001c5238142802f001c0098297020a050c34581170226059c00b87e110a2221c0dd8a470ba221f40e381cf171e203c0218b890ce600f2021c4c90086161406480650a4a0b3c20e84848087067c1c4818908460314292403d886209d44128d06802f001c00981050286044c55a8a468027001c009898d13be2f044f34013800e)))) (q (q (ReplayFast.packedGroup 6 0x40c01f8527004e00742db872b076a0f6c00b805300f9005e439882d0966005a00ec07b01722e2400e4027811200ac03d80b917122c141fe88c90a41005e00982c1011a00fc1ae8c61029603b2003c01300be009400b82170026005405386fd10e21d344378a6d175e219c434806f011202340418507004e01f407485e5000d009e41582f10bee20b43b487dd083a0b4c24384850f2e064c45c80d6804b0094009805e804b025400a8013014e1bf400b80250026020c2a6809900e500964338a9f15aa004c053810300f602e45c4871b0dce007200bc013002a029c37e8869107e219c54f882b005601ec01e80b915b6179403e40158026017c009803f002e006403d807f01e2317c0778107018e0ed400a806515b6019c03e40178026017c03f803f01e2317c06380d915c50056009817f00bd004e00a85dd004a005c013800500260aec075857b14760382013c017004a009c2a182a513460dcc434886f156a2ebc384837d005a277c080897500c6215426c85471a5500b60028017004e150c01289a306522e4c2c082a500520dcc4348ab50e120e5c1c5879510de2ebc4158013008200b4031885509b2151c65f402d86e621a455a8709072e20ac194886d1af9009e0128017000a004c4d280b513b5005e00a85dd002d00960738015802600fc0118025004e001401688b30142276c4ba89e100e200dc00c886910de268c55a8baf002a151c35c86d8805b00140138023004a004c2bd85431d422e4a00cc07f00420f6418980f50da617b402790ed0e8e00bc0ad8018804f008c0128013042e03e4013802d015a02f45c9402d81f20112013c013007e009c01083d900aa03d4369804e804f03e400980268047008c07d40258026040c030809708f61cf4434886f156a2af412586910d26337c01282c721521534565803a804b018404b847b005a009432c80130e7a21bc55e810313b6151c02b402d8026018404b873d08f600ac66f8e7f002600b44d189e11962005204bc0df002d01c600980a113b627844f4859d121d018607c8016808b004c0158027818202ca00bc01307d61a2c8514013802e177400b8013004703e40624013802e033c009802308f62e4c002857b0bbe009a009c0130bba005a009c023018a005c2f180130bc216dc8834013802e033c011847b0dfa219c54f80130a9a268c4f08b0f13d1004e00b80cf000a040c011847b004a196437e886f157a015c2838869101a10b4438874d0fa609c4348801307320e2c1e487550f1a01140388f7300c228545b2898480c31bf44338a9f01c9004e37e8867153e26cc1cc822b0025015e13888b3134625d44f083990d2200ee06d8b64804b11ec081857b0afe160438288b3134625d414c83730d260b0443883c90e9a1e34030402381f2005e02b8023007603a410780170f962e4a00bc005004600ec01f857b1166268c4ef8329002e00944f440578046179404a40238076001407d8057012e11ec01186fd0af602b4434886f1166277c4f082c110562ad45d78abd14da21542fa903705e2087c2368d2a812f015c07d803b000a085c056870710fa2b54184854d012e0dcc4d04097800a00ec02b8217015a03ec5c980a90b6e01240c18329012e03ec383887d10fe2ebc5b88b9300ea26ac2f682b50d5e18445f6901e815b03ec2bd857f0b0222cc4d189df06122784194886910de219c5a9882b156a2ebc5368a55008e0bc41c4804303260c32054c0fb015202b405ac57b01b9015e05a809500ae02662db8098816b1a2c88040998bda060a02bd01d000a02a42bd803b015a03ec1e1837306522d7443488670cb220ac54f8271016a08ac49d8098807700fc03f805701e2317c0778107018e0f64571858f0a7a117401d80a881bb0ca45c9402388f60372000c0230001042e141800082130604000410785560002073c0e7000104066198000805f00bc00040f98212000207bc2a70001010e02182f281eb228400040f39d860002078cded000103b6021839e81af010c0e840b780860d02051c2fd0001027e1d08000812f075c00040858686000203fc345000101d61a7800080e306740b9816d0f1d019e10688c510f5015e00083451bda317c07780c700cd01361a580a2807f000402b8033007e0464048804d0046032a026c0010086013402b803f0232085c019802b012e18e434580d1027e02dc43e887f10ee119419e8071171e2dc45d7889b12ae256c5548ac9105a0bc4283841d052a027c03a404d807e015c19e8084807f00cc02b804d000204240198057007e013623d80a10a9a419c05d833b12e500fe02b803f0f96015c01f80a7042e00cc015846501d60c1c34580d110fa21fc43b8b8f16e22b545d788f7017a03a42db83090306141c0d2804d00fe0ca44d5407f80861a2c564882d05e22aa420e81c900eb1e44402807503a100fe00082ed18520004176805f000200cc15380fb05da00ac83880d710fa21fc43b8b8f16e2210c58090a500020bb4838838500660a9c854802b00820bfc10b805706360a5472e868b105a2f3416c8419007e3f445308aed00fe124419b403f8002012403b82ed007e04ec00884ff03da10ec226861303d617b418b40d79ca2035a075c329057903163178eca8183150c054403b8a9a00ec4ec406980d2154405440bd86520b1a053c3290111028619d8974812f) (q (ReplayFast.packedGroup 5 0x40a2810d0536038c6bb8385076e070472e887d10fe21dc5e68b8f16e22ebc3a785f705e20d9c0d484628003002c01980cd0026001c019802b001a04e4005810d0536045c728887d10fe2dc45d7802502ba35645cd8123000205a2006c0070026005c01581170af6007c383887f175e002c086802502ba2e6c0b480f9001a032a012c5df0015005e00980070016043414b86b7022e007c719829b002e05a41328851109e2ad454f812d00260054003810d0d6e1c6c32f800b01fe146c18185df02b9005e07c80170195007e0038013001600662ef82088017001c04d80fb0056002c008c0070026041408b809d02c5002e00f80cb00260054003809b0056007c091850d002205a408681050d1603ec00c829b1aee0e140058e5d10fa21fc43b8bcd05b20b5c5c78baf0f0a32d442a84b3001e045a00fc007002600440b480fd013600ac082868b01f602ec02581170af61c1c6de887f08322ebc27484888023001c04d800d0196004c0038015013600ac00681230a1a0094042821708ca0434082868b01f60bfc081801900920a6c068811700ee0e140058e5d10fe21dc4408011179a107421182d905ae2ebc3c281c90e9a134400787cf00b202dc00f400d804a02141b283e1001900961ef80f28047001c009829b01c635440f9401d800e004c00a811706ba0a5c0a281d500362c247d588870b0616141698ab5107e1c24333837d072e08fc1b6828710c1005e04286811c160d92005c013210635ca001c00700260a5c00580031c65005600381668027021c003c013000e022a009c0130c5e0072009c00700ba00fc019802b0026001c00a80211eda21a455a801706fa0424069837707ba08b473880cb162a04fa00bc70b048a1c2200ac5df0027001c02e8007011600540158013000e04645aa886910de20ac55a8baf14da2c0400b84cd0af6256c4ef89e112ea0bc42a986d8802f1a2c00b401d800e102200bc0072255004e003803f06ba0054015801311c6008404880d51eda2e4c0a9886910de15ec2bf883f14da22cc4f089e313460e5c1dd87b70125004e00a802b000e005c2bd80cb000e004c2a88091173e258200bc0150056085c003803f1166256c1f589df13c2074c19e8029173e2d4c434886f10ce16044158ab5175e29b40618a550e12011c178837d06da0e2402183fb035605ac3b480c90da601040bd89a2802b001c0344013807e021470580c7000e0d9409f40078026001c05785dd0045001e0098017000e00542ee85df011d005e07c80078026005405386fd10d221bc433887115aa20ac5d78a9f0e9a001c03580250162215435684d900be004c160806f014e) (ReplayFast.packedGroup 4 0x1b411a400f802e0024009800b0066001c00280150006041408b857b1b7a1074363887d171e02043418515027221dc3c288130a0e1ad4359828d03560064091800f0042051413482d50486106c006c59b08920032007c03300020054002800703560a6c07182d901ee003c0e58168803300140098017001600cc0008007022e15ec363887d171e041428a80350271005e005800702b90046107801080171794000400980260004003868b0bba0412001c60d000300242ef80070026002c0868001027218c408b815d00061abc015857b0e0e390c233887c8017004c0038019001100060038013002a045c00485f1000205140868465002e08240ae800b02d203e40888091000600ac283857b051a1c1c16a82d310fa21fc440880f10861d343308aed0922123424282ef0326149472380ab0331000e0098007021a05743578209022e000414b81d50006006c5848231053622242bb857b0916013400e86f703b5005e2ef80088017004c003815d0412000401c8144801300540038013000205140868105013603ec345802b00160d7408b857b051a36f438382d505a61074211887d10fe21dc243800916e22ebc42180c30f0a1edc40182f100a2003424a86af1856024a006c0130af6141c03c8e4e8017001c0098015013600ac082868b01f6))) (q (ReplayFast.packedGroup 3 0x108c24780310f66202402d400d800a004c00b800b0066001c00a8019024614340018105022e15ec3638dbd10fa21fc43b8b8f175e210c040901f14fe06a4006835d0042097c0a282690f65003600280090026001c019800100160064091850d00060a6c769816901ee008a001c00b002e00cc0048013000e001400a8003020a1ab435986b5022e141c2bd86c710fa21dc5c7880f10261e1428a8139001e189411a810b028a006c09180a501c60b4c16a801d083a090c018800d00a100760098017000e00240028001022e041428a81390af6141c2fd8525037e022c05f80750092028c11c823d013e081c162401b8002) (q (ReplayFast.packedGroup 1 0x2c0098007002e0054004800500060414232800d0c4a08d40858145022e15ec14686c701c60b44169887d10fe2e3c4078baf1086007453f8d63083a) (ReplayFast.packedGroup 0 0x2177400280110066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476676 : (runProg 6 (evenMask 217) (s2476676,get4 s2476676 0) p2476676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h106 h112 h113 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u49 := (R u113 Z2488 113)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476676 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,Z4138,Z926,Z926⟩,(R u1 Z1644 1),(R u113 Z2570 113)⟩,⟨⟨(R u71 Z301 71),Z3879,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1102 70),(R Z1847 u108 108),Z2758⟩,⟨⟨Z526,Z3967,Z526,Z526⟩,Z1324,(R u112 Z2048 112),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),Z4045,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1483 32),Z2339,Z3446⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3754,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z977,Z4167,Z977,Z977⟩,Z1707,Z2639⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3906,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1144 71),Z1892,Z2797⟩,⟨⟨Z580,Z3985,Z580,Z580⟩,Z1378,(R u44 Z2130 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u112 Z778 112),Z4065,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1512,Z2396,Z3505⟩⟩,⟨⟨⟨Z141,Z3805,Z141,Z141⟩,Z1013,Z1754,(R u56 Z2664 56)⟩,⟨⟨Z424,Z3926,Z424,Z424⟩,(R u56 (R u32 Z1181 32) 56),(R u70 Z1940 70),Z2817⟩,⟨⟨(R Z628 u69 69),Z4005,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1399,(R u44 Z2225 44),Z3325⟩,⟨⟨Z847,Z4085,Z847,Z847⟩,(R u32 Z1540 32),Z2420,Z3568⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3839,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1063 6),Z1795,(R Z2699 u120 120)⟩,⟨⟨Z493,Z3947,Z493,Z493⟩,Z1274,(R u7 Z1978 7),(R Z2856 u120 120)⟩,⟨⟨(R u70 Z673 70),Z4025,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1433,(R Z2299 u61 61),Z3380⟩,⟨⟨Z886,(R Z4117 u106 106),Z886,Z886⟩,Z1579,(R u121 (R u113 Z2522 113) 121),Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3691,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z4150,Z933,Z933⟩,(R u1 Z1655 1),Z2583⟩,⟨⟨(R u71 Z309 71),Z3883,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1113 7),(R Z1851 u108 108),Z2762⟩,⟨⟨(R u44 Z540 44),Z3973,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1345 u59 59),(R u57 Z2072 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4049,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,(R u112 Z2357 112),Z3470⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3775,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z986,Z1720,Z2649⟩,⟨⟨(R u1 Z373 1),Z3910,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1152 71),(R Z1904 u69 69),(R Z2803 u120 120)⟩,⟨⟨Z590,Z3991,Z590,Z590⟩,(R u32 Z1382 32),(R u44 Z2172 44),Z3257⟩,⟨⟨(R u1 Z798 1),Z4070,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,(R Z2404 u48 48),Z3510⟩⟩,⟨⟨⟨Z187,Z3820,Z187,Z187⟩,(R Z1027 u5 5),Z1769,Z2676⟩,⟨⟨Z440,Z3930,Z440,Z440⟩,(R u57 Z1220 57),(R u70 Z1949 70),Z2821⟩,⟨⟨(R u6 Z642 6),Z4011,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1409,(R u44 Z2232 44),Z3333⟩,⟨⟨Z856,(R Z4102 u106 106),Z856,Z856⟩,Z1547,Z2425,Z3575⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3859,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1071 6),(R u44 Z1804 44),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z504,Z3951,Z504,Z504⟩,(R Z1292 u58 58),(R u71 Z1997 71),(R u56 Z2872 56)⟩,⟨⟨Z682,Z4030,Z682,Z682⟩,(R Z1451 u61 61),Z2311,Z3386⟩,⟨⟨Z896,(R Z4122 u106 106),Z896,Z896⟩,(R Z1584 u96 96),(R u121 (R u113 Z2529 113) 121),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,Z4155,Z947,Z947⟩,(R u113 (R u65 Z1676 65) 113),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3895,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1122 7),Z1869,(R u56 Z2767 56)⟩,⟨⟨Z559,Z3977,Z559,Z559⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2080 57),(R u128 Z3200 128)⟩,⟨⟨(R u71 Z732 71),Z4054,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1492 32),Z2365,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z995,(R Z1741 u106 106),(R u56 Z2653 56)⟩,⟨⟨(R u1 Z385 1),Z3916,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1158,(R u6 Z1915 6),(R u56 Z2808 56)⟩,⟨⟨(R Z602 u5 5),Z3995,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1387 32),Z2181,(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨(R u1 Z809 1),Z4075,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1531 u96 96),(R u112 Z2411 112),Z3519⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3827,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1039,Z1775,Z2687⟩,⟨⟨Z459,Z3936,Z459,Z459⟩,(R u57 Z1229 57),Z1958,Z2843⟩,⟨⟨(R u6 Z651 6),Z4015,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,(R u44 Z2239 44),Z3351⟩,⟨⟨Z866,Z4107,Z866,Z866⟩,Z1553,(R u112 Z2470 112),Z3589⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3864,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1077 6),Z1828,Z2742⟩,⟨⟨Z512,(R Z3957 u106 106),Z512,Z512⟩,Z1307,(R u71 Z2003 71),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4034,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,(R Z2326 u125 125),Z3415⟩,⟨⟨Z907,Z4127,Z907,Z907⟩,(R u32 Z1595 32),Z2541,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z4160,Z952,Z952⟩,Z1693,(R u113 Z2623 113)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3902,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1129 7),Z1880,Z2784⟩,⟨⟨(R Z576 u108 108),Z3981,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R Z1374 u89 89) u123 123),Z2122,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u32 Z745 32),Z4060,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1497 32),Z2382,Z3496⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1001,(R Z1745 u106 106),(R u56 Z2658 56)⟩,⟨⟨(R u65 Z399 65),Z3920,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u56 (R u32 Z1172 32) 56),(R u6 Z1923 6),(R u56 Z2812 56)⟩,⟨⟨Z619,Z4001,Z619,Z619⟩,(R u32 Z1392 32),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3319⟩,⟨⟨(R u65 Z830 65),Z4080,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1536 32),(R u112 Z2415 112),Z3559⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3832,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1051 u69 69),Z1783,(R Z2694 u120 120)⟩,⟨⟨Z474,Z3943,Z474,Z474⟩,(R u57 Z1235 57),(R u7 Z1968 7),Z2850⟩,⟨⟨(R u70 Z664 70),Z4020,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1426 u96 96),Z2280,Z3373⟩,⟨⟨Z875,Z4112,Z875,Z875⟩,Z1573,(R u128 (R u112 Z2481 112) 128),Z3602⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3874,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1093 70),Z1837,(R u56 Z2754 56)⟩,⟨⟨Z521,Z3961,Z521,Z521⟩,(R (R Z1319 u89 89) u122 122),(R u56 Z2017 56),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z701 7),Z4039,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1479 u89 89) u125 125),Z2334,Z3434⟩,⟨⟨Z919,Z4133,Z919,Z919⟩,(R (R u32 Z1610 32) u64 64),(R (R Z2565 u49 49) u58 58),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3670,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z928,Z4139,Z928,Z928⟩,(R u1 Z1647 1),(R u113 Z2571 113)⟩,⟨⟨(R u71 Z302 71),Z3880,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1103 70),Z1848,Z2759⟩,⟨⟨Z527,Z3968,Z527,Z527⟩,Z1327,(R Z2060 u120 120),Z3158⟩,⟨⟨(R u71 Z717 71),Z4046,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1484 32),Z2346,Z3458⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3756,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z980,Z1710,(R Z2645 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3907,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1146 71),Z1895,(R Z2800 u120 120)⟩,⟨⟨Z583,Z3986,Z583,Z583⟩,Z1379,(R u44 Z2132 44),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z786 u96 96),(R Z4066 u106 106),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1513,Z2398,Z3506⟩⟩,⟨⟨⟨Z161,Z3806,Z161,Z161⟩,Z1019,Z1760,(R u56 Z2665 56)⟩,⟨⟨Z428,Z3927,Z428,Z428⟩,Z1190,(R u70 Z1941 70),Z2818⟩,⟨⟨Z633,Z4006,Z633,Z633⟩,Z1403,(R u44 Z2226 44),Z3327⟩,⟨⟨Z849,Z4087,Z849,Z849⟩,(R u32 Z1541 32),Z2421,Z3570⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3841,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1065 6),Z1798,Z2700⟩,⟨⟨Z496,Z3948,Z496,Z496⟩,Z1275,(R u71 Z1988 71),(R Z2857 u120 120)⟩,⟨⟨(R u70 Z676 70),Z4026,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1439,(R Z2301 u61 61),Z3382⟩,⟨⟨Z889,(R Z4118 u106 106),Z889,Z889⟩,(R Z1581 u96 96),(R u121 (R u113 Z2523 113) 121),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z4151,Z935,Z935⟩,(R Z1661 u49 49),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z310 71),Z3884,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1116 7),Z1852,(R u56 Z2764 56)⟩,⟨⟨Z548,Z3974,Z548,Z548⟩,(R Z1346 u59 59),(R u57 Z2074 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4051,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,(R u112 Z2358 112),Z3471⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3776,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z987,Z1722,Z2650⟩,⟨⟨(R u1 Z376 1),Z3911,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1153 71),Z1905,(R Z2805 u120 120)⟩,⟨⟨Z596,Z3992,Z596,Z596⟩,Z1384,(R u44 Z2174 44),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z800 1),Z4071,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1525,(R Z2407 u48 48),Z3512⟩⟩,⟨⟨⟨Z188,Z3823,Z188,Z188⟩,Z1032,Z1771,Z2681⟩,⟨⟨Z443,Z3933,Z443,Z443⟩,(R u57 Z1223 57),(R u70 Z1950 70),Z2823⟩,⟨⟨(R u6 Z647 6),Z4012,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1410,(R u44 Z2233 44),Z3335⟩,⟨⟨Z858,Z4103,Z858,Z858⟩,Z1549,Z2427,Z3577⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3860,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1073 6),(R u44 Z1810 44),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z506,Z3952,Z506,Z506⟩,(R Z1293 u58 58),(R u71 Z1999 71),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z686,Z4031,Z686,Z686⟩,(R Z1452 u61 61),Z2317,Z3388⟩,⟨⟨Z898,Z4123,Z898,Z898⟩,(R Z1585 u96 96),(R u121 (R u113 Z2531 113) 121),Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,Z4156,Z948,Z948⟩,(R u65 Z1679 65),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3897,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1124 7),(R Z1874 u5 5),(R u56 Z2768 56)⟩,⟨⟨Z561,Z3978,Z561,Z561⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2081 57),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z735,Z4056,Z735,Z735⟩,(R u32 Z1493 32),(R u112 Z2369 112),Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z998,Z1742,(R u56 Z2654 56)⟩,⟨⟨(R u1 Z386 1),(R Z3917 u106 106),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1163,(R u6 Z1918 6),(R u56 Z2809 56)⟩,⟨⟨Z610,Z3996,Z610,Z610⟩,(R u32 Z1388 32),(R Z2196 u59 59),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩,⟨⟨(R u65 Z821 65),Z4076,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1533 u96 96),(R u112 Z2412 112),Z3521⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3828,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1041,Z1777,Z2688⟩,⟨⟨(R Z469 u106 106),Z3937,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u57 Z1231 57),(R u7 Z1962 7),Z2846⟩,⟨⟨(R u6 Z653 6),Z4016,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R u44 Z2243 44),Z3352⟩,⟨⟨Z868,Z4108,Z868,Z868⟩,Z1560,(R u128 (R u112 Z2471 112) 128),Z3591⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3866,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1086 70),Z1829,(R u113 Z2745 113)⟩,⟨⟨Z513,(R Z3958 u106 106),Z513,Z513⟩,Z1312,(R u71 Z2004 71),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4036,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R (R Z2327 u105 105) u125 125),Z3417⟩,⟨⟨Z911,Z4129,Z911,Z911⟩,(R u32 Z1598 32),Z2557,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,Z4161,Z956,Z956⟩,Z1699,(R u113 Z2624 113)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3903,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1130 7),Z1883,Z2787⟩,⟨⟨(R Z577 u108 108),Z3982,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1375,Z2124,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u32 Z751 32),Z4061,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1499,Z2393,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1002,Z1746,(R u56 Z2659 56)⟩,⟨⟨(R u65 Z405 65),Z3921,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1174 32),(R u6 Z1924 6),(R u56 Z2813 56)⟩,⟨⟨Z622,Z4002,Z622,Z622⟩,(R u32 Z1393 32),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3320⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4081,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R u32 Z1537 32),(R u112 Z2416 112),Z3563⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3833,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1053 u69 69),Z1786,(R Z2695 u120 120)⟩,⟨⟨Z480,Z3944,Z480,Z480⟩,Z1237,(R u7 Z1971 7),(R Z2853 u120 120)⟩,⟨⟨(R u70 Z667 70),(R Z4021 u106 106),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1427 u96 96),Z2283,Z3375⟩,⟨⟨Z876,(R Z4113 u106 106),Z876,Z876⟩,Z1575,(R u112 (R Z2483 u108 108) 112),Z3606⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3875,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),Z1841,(R u56 Z2755 56)⟩,⟨⟨Z522,Z3962,Z522,Z522⟩,(R (R Z1320 u89 89) u122 122),(R u56 Z2023 56),Z3052⟩,⟨⟨(R u7 Z704 7),Z4041,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1480 u89 89) u125 125),Z2335,Z3441⟩,⟨⟨Z921,Z4134,Z921,Z921⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2566 u49 49) u58 58),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z929,Z4147,Z929,Z929⟩,(R u1 Z1649 1),Z2579⟩,⟨⟨(R u71 Z303 71),Z3881,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1105,(R Z1849 u108 108),Z2760⟩,⟨⟨Z528,Z3969,Z528,Z528⟩,Z1333,(R u57 Z2067 57),Z3178⟩,⟨⟨(R u71 Z720 71),Z4047,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1485 32),Z2348,Z3467⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3757,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z981,Z1715,Z2647⟩,⟨⟨Z368,Z3908,Z368,Z368⟩,(R u71 Z1148 71),(R Z1900 u69 69),(R Z2801 u120 120)⟩,⟨⟨Z584,Z3987,Z584,Z584⟩,(R u32 Z1380 32),(R Z2142 u58 58),(R u128 Z3246 128)⟩,⟨⟨Z792,Z4067,Z792,Z792⟩,Z1514,Z2399,Z3508⟩⟩,⟨⟨⟨Z163,Z3808,Z163,Z163⟩,Z1022,Z1763,(R u56 Z2666 56)⟩,⟨⟨Z431,Z3928,Z431,Z431⟩,(R (R Z1213 u96 96) u120 120),(R u70 Z1944 70),Z2819⟩,⟨⟨(R u6 Z635 6),Z4009,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1404,(R u44 Z2227 44),Z3328⟩,⟨⟨Z852,Z4088,Z852,Z852⟩,(R u32 Z1543 32),Z2422,Z3572⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3854,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1067 6),Z1799,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z500,Z3949,Z500,Z500⟩,Z1277,(R u71 Z1991 71),(R u56 Z2862 56)⟩,⟨⟨(R u70 Z677 70),Z4027,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1445,(R Z2302 u61 61),Z3384⟩,⟨⟨Z892,(R Z4120 u106 106),Z892,Z892⟩,(R Z1582 u96 96),(R u121 (R u113 Z2525 113) 121),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z939,Z4152,Z939,Z939⟩,(R u65 Z1670 65),Z2594⟩,⟨⟨(R u71 Z311 71),Z3885,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),Z1860,(R u56 Z2765 56)⟩,⟨⟨Z554,Z3975,Z554,Z554⟩,(R Z1347 u59 59),(R u57 Z2076 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z729 71),(R Z4052 u106 106),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,(R u112 Z2359 112),Z3472⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3778,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z991,Z1725,Z2651⟩,⟨⟨(R u1 Z379 1),Z3912,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1155 71),(R u6 Z1912 6),Z2806⟩,⟨⟨Z599,(R Z3993 u106 106),Z599,Z599⟩,Z1385,(R u44 Z2175 44),(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R u1 Z804 1),Z4072,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,(R u112 Z2409 112),Z3515⟩⟩,⟨⟨⟨Z189,Z3825,Z189,Z189⟩,Z1034,Z1773,Z2682⟩,⟨⟨Z450,Z3934,Z450,Z450⟩,(R u57 Z1225 57),(R u70 Z1951 70),Z2824⟩,⟨⟨(R u6 Z648 6),Z4013,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1411,(R u44 Z2237 44),Z3339⟩,⟨⟨Z860,Z4104,Z860,Z860⟩,Z1550,(R u128 (R u112 Z2464 112) 128),Z3579⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3861,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),Z1812,(R u113 Z2738 113)⟩,⟨⟨Z507,Z3955,Z507,Z507⟩,(R Z1294 u58 58),(R u71 Z2000 71),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4032,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),(R (R Z2323 u105 105) u125 125),Z3390⟩,⟨⟨Z902,Z4125,Z902,Z902⟩,(R u32 Z1589 32),(R u121 (R u113 Z2532 113) 121),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z4157,Z950,Z950⟩,(R u113 (R u65 Z1682 65) 113),(R Z2619 u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3898,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1126 7),(R Z1875 u5 5),Z2770⟩,⟨⟨Z565,Z3979,Z565,Z565⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2083 57),Z3211⟩,⟨⟨Z739,Z4057,Z739,Z739⟩,(R u32 Z1494 32),(R u112 Z2371 112),Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z999,(R Z1743 u106 106),Z2656⟩,⟨⟨Z391,(R Z3918 u106 106),Z391,Z391⟩,(R u32 Z1168 32),(R u6 Z1920 6),(R u56 Z2810 56)⟩,⟨⟨Z613,Z3997,Z613,Z613⟩,Z1390,Z2214,Z3317⟩,⟨⟨(R u65 Z824 65),Z4078,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,(R u112 Z2413 112),Z3522⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3829,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1045,Z1778,Z2689⟩,⟨⟨(R Z472 u106 106),Z3938,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u57 Z1232 57),(R u7 Z1965 7),Z2847⟩,⟨⟨Z656,Z4017,Z656,Z656⟩,Z1421,Z2276,Z3353⟩,⟨⟨Z870,Z4110,Z870,Z870⟩,Z1571,(R u128 (R u112 Z2475 112) 128),Z3593⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3868,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1089 70),Z1831,(R Z2750 u125 125)⟩,⟨⟨Z516,Z3959,Z516,Z516⟩,(R (R Z1317 u89 89) u122 122),Z2005,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u7 Z697 7),(R Z4037 u106 106),(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3425⟩,⟨⟨Z913,Z4130,Z913,Z913⟩,(R u32 Z1604 32),(R (R Z2562 u49 49) u58 58),Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3739,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,Z4165,Z973,Z973⟩,Z1701,(R u113 Z2632 113)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3904,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1139 71),Z1886,Z2788⟩,⟨⟨(R Z578 u108 108),Z3983,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u32 Z1376 32),Z2126,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z761 u48 48),Z4062,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1500,Z2394,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1003,Z1749,(R u56 Z2660 56)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3922,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u56 Z1176 56),(R u6 Z1925 6),(R u56 Z2814 56)⟩,⟨⟨Z625,Z4003,Z625,Z625⟩,(R u32 Z1394 32),(R (R Z2221 u108 108) u123 123),Z3321⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4083,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R u32 Z1538 32),(R u112 Z2418 112),Z3564⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3835,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1057,Z1789,(R Z2696 u120 120)⟩,⟨⟨Z484,Z3945,Z484,Z484⟩,Z1269,(R u7 Z1973 7),(R Z2854 u120 120)⟩,⟨⟨(R u70 Z668 70),Z4022,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,Z2294,Z3376⟩,⟨⟨Z880,(R Z4114 u106 106),Z880,Z880⟩,Z1576,(R u121 (R u113 Z2516 113) 121),Z3613⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3876,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1097 70),Z1844,(R u56 Z2756 56)⟩,⟨⟨Z524,Z3965,Z524,Z524⟩,(R Z1321 u122 122),(R Z2033 u48 48),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4042,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2336,Z3443⟩,⟨⟨Z924,Z4135,Z924,Z924⟩,(R (R u32 Z1612 32) u64 64),(R Z2567 u58 58),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z931,Z4148,Z931,Z931⟩,(R u1 Z1653 1),Z2580⟩,⟨⟨(R u71 Z308 71),Z3882,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1110,(R Z1850 u108 108),Z2761⟩,⟨⟨(R u44 Z534 44),Z3970,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1344 u59 59),(R u57 Z2070 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4048,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,(R Z2351 u48 48),Z3469⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3763,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z985,Z1716,(R u56 Z2648 56)⟩,⟨⟨(R u1 Z370 1),Z3909,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1150 71),(R Z1901 u69 69),(R Z2802 u120 120)⟩,⟨⟨Z586,Z3988,Z586,Z586⟩,(R u32 Z1381 32),Z2170,(R u128 Z3247 128)⟩,⟨⟨(R u1 Z795 1),Z4068,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2401,Z3509⟩⟩,⟨⟨⟨Z164,Z3818,Z164,Z164⟩,(R Z1025 u5 5),Z1768,Z2675⟩,⟨⟨Z437,Z3929,Z437,Z437⟩,(R (R Z1215 u96 96) u120 120),(R u70 Z1947 70),Z2820⟩,⟨⟨(R u6 Z638 6),Z4010,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1405,(R u44 Z2231 44),Z3331⟩,⟨⟨Z854,Z4089,Z854,Z854⟩,(R u32 Z1544 32),Z2424,Z3574⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3858,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1069 6),Z1800,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z503,Z3950,Z503,Z503⟩,(R Z1291 u58 58),(R u71 Z1994 71),(R u56 Z2863 56)⟩,⟨⟨(R u70 Z679 70),Z4029,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1450 u61 61),Z2306,Z3385⟩,⟨⟨Z894,(R Z4121 u106 106),Z894,Z894⟩,(R Z1583 u96 96),(R u121 (R u113 Z2528 113) 121),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z4153,Z942,Z942⟩,(R u65 Z1673 65),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z312 71),Z3886,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),Z1866,(R u56 Z2766 56)⟩,⟨⟨Z556,Z3976,Z556,Z556⟩,Z1353,(R u57 Z2078 57),(R u128 Z3199 128)⟩,⟨⟨(R u71 Z730 71),Z4053,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,Z2363,Z3473⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3780,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z993,Z1731,(R u56 Z2652 56)⟩,⟨⟨(R u1 Z383 1),Z3915,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1156 71),(R u6 Z1914 6),(R u56 Z2807 56)⟩,⟨⟨(R Z601 u5 5),(R Z3994 u106 106),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1386 32),(R u44 Z2179 44),(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨(R u1 Z806 1),Z4074,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1528 u96 96),(R u112 Z2410 112),Z3517⟩⟩,⟨⟨⟨Z190,Z3826,Z190,Z190⟩,Z1035,Z1774,Z2683⟩,⟨⟨Z453,Z3935,Z453,Z453⟩,(R u57 Z1226 57),Z1952,Z2832⟩,⟨⟨(R u6 Z650 6),Z4014,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,(R u44 Z2238 44),Z3341⟩,⟨⟨Z863,Z4106,Z863,Z863⟩,Z1552,(R u128 (R u112 Z2469 112) 128),Z3581⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3862,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1076 6),(R u44 Z1817 44),(R u113 Z2739 113)⟩,⟨⟨Z510,Z3956,Z510,Z510⟩,(R Z1295 u58 58),(R u71 Z2002 71),(R u56 Z2882 56)⟩,⟨⟨(R u7 Z691 7),Z4033,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,(R (R Z2325 u105 105) u125 125),Z3410⟩,⟨⟨Z905,Z4126,Z905,Z905⟩,(R u32 Z1592 32),(R u113 Z2537 113),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z4159,Z951,Z951⟩,(R u113 (R u65 Z1685 65) 113),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3901,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1127 7),(R Z1876 u5 5),Z2771⟩,⟨⟨(R Z575 u108 108),Z3980,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1373 u123 123),(R u44 Z2119 44),Z3231⟩,⟨⟨(R u32 Z742 32),Z4058,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1496 32),(R Z2380 u106 106),Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1000,(R Z1744 u106 106),Z2657⟩,⟨⟨(R u65 Z396 65),Z3919,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u56 Z1170 56),(R u6 Z1921 6),(R u56 Z2811 56)⟩,⟨⟨Z616,Z3998,Z616,Z616⟩,Z1391,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3318⟩,⟨⟨(R u113 (R u65 Z828 65) 113),(R Z4079 u106 106),(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R u32 Z1535 32),(R u112 Z2414 112),Z3524⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3830,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1048,Z1780,Z2693⟩,⟨⟨(R Z473 u106 106),Z3942,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u57 Z1234 57),(R u7 Z1967 7),Z2849⟩,⟨⟨(R u70 Z661 70),Z4018,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1422 u96 96),Z2278,Z3372⟩,⟨⟨Z873,Z4111,Z873,Z873⟩,Z1572,(R u128 (R u112 Z2477 112) 128),Z3596⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3873,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1091 70),Z1835,Z2753⟩,⟨⟨Z519,Z3960,Z519,Z519⟩,(R (R Z1318 u89 89) u122 122),Z2011,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z700 7),Z4038,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1477 u89 89) u125 125),Z2329,Z3427⟩,⟨⟨Z916,Z4131,Z916,Z916⟩,(R (R u32 Z1609 32) u64 64),(R (R Z2563 u49 49) u58 58),Z3649⟩⟩⟩,⟨⟨⟨⟨Z35,Z3746,Z35,Z35⟩,⟨Z976,Z4166,Z976,Z976⟩,Z1705,(R u113 Z2633 113)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3905,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1142 71),Z1889,Z2796⟩,⟨⟨(R Z579 u108 108),Z3984,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1377,(R u44 Z2128 44),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u112 Z772 112),Z4063,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1506,Z2395,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1004,Z1752,Z2662⟩,⟨⟨Z421,Z3925,Z421,Z421⟩,(R u56 (R u32 Z1178 32) 56),(R u70 Z1938 70),(R u56 Z2815 56)⟩,⟨⟨(R Z627 u69 69),Z4004,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R (R Z2222 u105 105) u123 123),Z3323⟩,⟨⟨Z845,Z4084,Z845,Z845⟩,(R u32 Z1539 32),Z2419,Z3566⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3837,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1060 6),Z1794,(R Z2698 u120 120)⟩,⟨⟨Z490,Z3946,Z490,Z490⟩,Z1271,(R u7 Z1976 7),(R Z2855 u120 120)⟩,⟨⟨(R u70 Z670 70),Z4023,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,(R Z2297 u61 61),Z3378⟩,⟨⟨Z882,(R Z4116 u106 106),Z882,Z882⟩,Z1578,(R u121 (R u113 Z2519 113) 121),Z3614⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3877,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1100 70),(R Z1846 u108 108),(R u56 Z2757 56)⟩,⟨⟨Z525,Z3966,Z525,Z525⟩,Z1322,(R u112 Z2042 112),(R u128 Z3096 128)⟩,⟨⟨Z709,Z4043,Z709,Z709⟩,(R u32 Z1482 32),Z2337,Z3445⟩,⟨⟨Z925,Z4137,Z925,Z925⟩,(R (R u32 Z1613 32) u64 64),(R u113 Z2568 113),Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476676 ok2476676)
