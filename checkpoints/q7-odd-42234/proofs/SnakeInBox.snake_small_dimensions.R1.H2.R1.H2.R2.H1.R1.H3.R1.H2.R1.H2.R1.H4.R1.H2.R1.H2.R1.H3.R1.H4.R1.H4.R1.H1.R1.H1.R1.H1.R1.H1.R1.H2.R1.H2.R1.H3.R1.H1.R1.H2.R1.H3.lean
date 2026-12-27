import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2473926 : Store4 := (node (node (node (node (node (lf 286739) (lf 3288719403) (lf 14027448519) (lf 7382745150)) (node (lf 118208171532435) (lf 12416639129) (lf 52232909905947) (lf 3227955)) (node (lf 6375612447) (lf 35738356260897) (lf 123709890961569) (lf 3506533)) (node (lf 100617059377319) (lf 1477224663142154248) (lf 7584194605) (lf 100617059377319))) (node (node (lf 147339658756124) (lf 16040583343) (lf 12396716465226540220488) (lf 3514795)) (node (lf 119307817394325) (lf 105016045559963) (lf 6241869853) (lf 3522881)) (node (lf 35736342749209) (lf 1597507) (lf 7315677221) (lf 3457393)) (node (lf 97318121824421) (lf 58829979623499) (lf 7449927759) (lf 97318121824421))) (node (node (lf 3422740499) (lf 132504104607913) (lf 679955) (lf 3178773)) (node (lf 102814874558611) (lf 12953559227) (lf 53332690001999) (lf 3244363)) (node (lf 123708011454617) (lf 630853) (lf 1071984270166769830) (lf 3506557)) (node (lf 58827831894059) (lf 1053955576194228418) (lf 62129856946257) (lf 58827831894059))) (node (node (lf 1237015) (lf 11437260579666835849238) (lf 119311441649815) (lf 3178789)) (node (lf 4093878293) (lf 4228341791) (lf 122610245099727) (lf 3490135)) (node (lf 1315075283132653602) (lf 12027736550504854511682) (lf 130307900137643) (lf 1572928)) (node (lf 3020251173) (lf 15906513101) (lf 8892402629997261095088) (lf 3020251173)))) (node (node (node (lf 1335443) (lf 7449468971) (lf 14966972619) (lf 17248944320)) (node (lf 963857191877664914) (lf 12953526441) (lf 122610379350171) (lf 3473719)) (node (lf 6375596055) (lf 11806208975238511067168) (lf 9445746397716005191840) (lf 3424615)) (node (lf 127005338427555) (lf 128107668906183) (lf 132507057873069) (lf 127005338427555))) (node (node (lf 13691617436) (lf 35737416605737) (lf 132505178595529) (lf 3178765)) (node (lf 7969822190145161576596) (lf 104466222637210) (lf 6510321693) (lf 3490115)) (node (lf 53328528777241) (lf 5570617411) (lf 1603340847549022244) (lf 3424627)) (node (lf 128104447402121) (lf 12175328513094859710530) (lf 132507192090831) (lf 128104447402121))) (node (node (lf 10403111059) (lf 3691405347) (lf 6107586627) (lf 3408153)) (node (lf 120407194820755) (lf 12685107357) (lf 6510338079) (lf 3244369)) (node (lf 2617548835) (lf 13691822274) (lf 132506789404841) (lf 1376296)) (node (lf 102816082665643) (lf 7315497035) (lf 1657386792527724592) (lf 102816082665643))) (node (node (lf 47832447000599) (lf 104465954168982) (lf 118761685827734) (lf 3309863)) (node (lf 10537361557) (lf 106115691405487) (lf 53332690051153) (lf 3490139)) (node (lf 94569275629730) (lf 118211393167559) (lf 129758144315562) (lf 123159664394326)) (node (lf 7315365933) (lf 8707854109071898132676) (lf 811091) (lf 7315365933)))) (node (node (node (lf 40134926082057) (lf 11879702699) (lf 16040845519) (lf 3195139)) (node (lf 10330428900450345598996) (lf 1531963) (lf 122060556427418) (lf 3391803)) (node (lf 10671579287) (lf 141300197728417) (lf 843875) (lf 3441003)) (node (lf 1035923583082487970) (lf 128107668971721) (lf 7584211051) (lf 1035923583082487970))) (node (node (lf 1433759) (lf 106114751783085) (lf 132506252353737) (lf 3293453)) (node (lf 1269787) (lf 1548349) (lf 761885) (lf 3375433)) (node (lf 10625756950164884652056) (lf 13624729795) (lf 1612349146651181094) (lf 3449251)) (node (lf 6789194545579406164104) (lf 129206509478091) (lf 131407411994831) (lf 6789194545579406164104))) (node (node (lf 1946329107) (lf 11289668611578869858322) (lf 186922480205844) (lf 3195163)) (node (lf 981886983952629915) (lf 35738356244535) (lf 6376054863) (lf 3424597)) (node (lf 3422904355) (lf 56629748359235) (lf 128108541313192) (lf 1490998)) (node (lf 102816082649251) (lf 6241755205) (lf 141303419363561) (lf 102816082649251))) (node (node (lf 10256777031044749778962) (lf 1515577) (lf 123709622509721) (lf 3522857)) (node (lf 12684894365) (lf 105015911309487) (lf 12986944728738600452128) (lf 3408225)) (node (lf 56628540153895) (lf 127008023044291) (lf 7584194667) (lf 1785946)) (node (lf 12684992683) (lf 7449747535) (lf 25502253148) (lf 12684992683)))) (node (node (node (lf 13423018121) (lf 12819226795) (lf 53331750395977) (lf 3350935)) (node (lf 88520954929301) (lf 11584834534455804051498) (lf 6510321755) (lf 3277117)) (node (lf 14966579351) (lf 9445602264933595545760) (lf 7181492323) (lf 3309935)) (node (lf 31339370061863) (lf 8560262138234951729288) (lf 7449960551) (lf 31339370061863))) (node (node (lf 1543675923) (lf 132504104607919) (lf 1080987069898670280) (lf 3244303)) (node (lf 10404224882845128286226) (lf 4094124061) (lf 123160135041180) (lf 3490121)) (node (lf 123708011454623) (lf 565315) (lf 128108608413863) (lf 3391869)) (node (lf 8560118009301034123400) (lf 129206509461699) (lf 1080995317913600174) (lf 8560118009301034123400))) (node (node (lf 10268876947) (lf 103366442385556) (lf 52232641470535) (lf 3522845)) (node (lf 4093878299) (lf 4362592303) (lf 123710025195727) (lf 3359063)) (node (lf 93469629776035) (lf 56630687883331) (lf 13355938164705535475754) (lf 128655343566906)) (node (lf 837765199746654370) (lf 14832738507) (lf 141303419314385) (lf 837765199746654370))) (node (node (lf 100615985504407) (lf 35737953443865) (lf 119311374549144) (lf 3309867)) (node (lf 8117414157133615939732) (lf 864796144299262110) (lf 141302345490641) (lf 3375461)) (node (lf 10847144907794660253730) (lf 1035945575865442498) (lf 7315742797) (lf 1884262)) (node (lf 15906218149) (lf 6375989319) (lf 7449862207) (lf 15906218149))))) (node (node (node (node (lf 548883) (lf 4228259887) (lf 14966989007) (lf 7382745150)) (node (lf 118209782145171) (lf 106115288719529) (lf 12765570287955625001034) (lf 3359031)) (node (lf 4228112411) (lf 11806208975238779568176) (lf 123709890896033) (lf 3539301)) (node (lf 127005338443943) (lf 1477224663142137864) (lf 893005) (lf 127005338443943))) (node (node (lf 1417373) (lf 8781505959783715651750) (lf 12396716473473078771788) (lf 3547567)) (node (lf 119307280490633) (lf 103916399583387) (lf 6241869853) (lf 3547567)) (node (lf 53328528793625) (lf 4765294659) (lf 195720318304324) (lf 3482023)) (node (lf 128104447402149) (lf 58829979639883) (lf 7449927727) (lf 128104447402149))) (node (node (lf 3422773267) (lf 864788446912544936) (lf 6107619411) (lf 3277077)) (node (lf 120407060603027) (lf 106115557187757) (lf 6510338135) (lf 3342667)) (node (lf 864779649745649816) (lf 112713432342723) (lf 127558852591782) (lf 3539325)) (node (lf 58827831861283) (lf 1679437) (lf 1657386792662171728) (lf 58827831861283))) (node (node (lf 47830433718291) (lf 11437260579116744491030) (lf 122609976533143) (lf 3195173)) (node (lf 6241624093) (lf 4228309039) (lf 122610245099679) (lf 3359067)) (node (lf 11342749859) (lf 113812943986883) (lf 130857723322570) (lf 119860189937736)) (node (lf 4094042157) (lf 14832738501) (lf 9445818464107209818288) (lf 4094042157)))) (node (node (node (lf 1597587) (lf 4228243495) (lf 16040714443) (lf 17248813248)) (node (lf 963870386419851410) (lf 12953526425) (lf 121510733373595) (lf 3506487)) (node (lf 6375858207) (lf 106115691421857) (lf 9445746397716005126304) (lf 3457383)) (node (lf 127005875298467) (lf 128107132035269) (lf 130307833036972) (lf 127005875298467))) (node (node (lf 385055) (lf 62126769446953) (lf 132506252353743) (lf 3195149)) (node (lf 7969822186296669536392) (lf 855787295844155546) (lf 6510321741) (lf 3211591)) (node (lf 53330676293661) (lf 97322144410151951708749891) (lf 195720318058532) (lf 3473779)) (node (lf 97318121808009) (lf 12175328519692063703115) (lf 132507192090799) (lf 97318121808009))) (node (node (lf 84672462880915) (lf 3691405331) (lf 6107586579) (lf 3490073)) (node (lf 120409073901723) (lf 12953559213) (lf 6376087639) (lf 3342673)) (node (lf 2885984291) (lf 13691846853) (lf 128108608430249) (lf 102266795671606)) (node (lf 129204361732267) (lf 5436448837) (lf 132507192107241) (lf 129204361732267))) (node (node (lf 47832446984211) (lf 101167352037526) (lf 999917878962077846) (lf 3408169)) (node (lf 12684861595) (lf 106115691405471) (lf 53332689952801) (lf 3318163)) (node (lf 1368103) (lf 127007486189767) (lf 130857655943338) (lf 1753174)) (node (lf 90673421238059478307651620) (lf 1695823) (lf 811059) (lf 90673421238059478307651620)))) (node (node (node (lf 145138219417609) (lf 11879702695) (lf 8781650092566125297862) (lf 3219847)) (node (lf 10330428896601853558792) (lf 34638710399027) (lf 120960977551514) (lf 3440955)) (node (lf 12819095707) (lf 106115288670369) (lf 876643) (lf 3457387)) (node (lf 1035927981531652258) (lf 8560262142083443769540) (lf 7584211047) (lf 1035927981531652258))) (node (node (lf 1695903) (lf 132503030849709) (lf 1008921229322191048) (lf 3326221)) (node (lf 50031738724379) (lf 35738222026797) (lf 123709890977997) (lf 3408201)) (node (lf 88521357631641) (lf 111063963566275) (lf 1612345298024710182) (lf 3187075)) (node (lf 8560118009301034123428) (lf 129206375243971) (lf 131407411994799) (lf 8560118009301034123428))) (node (node (lf 1946361877) (lf 12684927125) (lf 1531274456344330260) (lf 3244315)) (node (lf 1286173) (lf 35738356244511) (lf 6376054815) (lf 3473749)) (node (lf 11208532131) (lf 47834058006599) (lf 131957033337000) (lf 105565599039546)) (node (lf 129204361715875) (lf 7315497029) (lf 141303419347177) (lf 129204361715875))) (node (node (lf 87421443301523) (lf 35737953558569) (lf 119311441666201) (lf 3162411)) (node (lf 14832378013) (lf 105015911309471) (lf 1585320401323032608) (lf 3440993)) (node (lf 56628540137507) (lf 127008023109831) (lf 893035) (lf 1835104)) (node (lf 15906218155) (lf 5302214727) (lf 25502253116) (lf 15906218155)))) (node (node (node (lf 13423149193) (lf 16040452267) (lf 62127843418185) (lf 3416479)) (node (lf 119307280507029) (lf 11584834534455804051482) (lf 6510321755) (lf 3350935)) (node (lf 14966841503) (lf 9445602264933595480224) (lf 6913024067) (lf 3375473)) (node (lf 10920724719606218145828) (lf 8560262142083443769480) (lf 61030076833839) (lf 10920724719606218145828))) (node (node (lf 1812111379) (lf 106114751766697) (lf 712787) (lf 3260687)) (node (lf 10404368998033204142098) (lf 4362575917) (lf 1826911) (lf 3539273)) (node (lf 106113677893785) (lf 5167980613) (lf 131407143297191) (lf 3416479)) (node (lf 8560118009301034107016) (lf 129207314800843) (lf 1080995317645164718) (lf 8560118009301034107016))) (node (node (lf 10537312403) (lf 1499191) (lf 1540282755446358086) (lf 3178785)) (node (lf 2214830101) (lf 4362592287) (lf 123710025195679) (lf 3408215)) (node (lf 1351717) (lf 56630687948871) (lf 13355938164155175485482) (lf 131953878499386)) (node (lf 1053937981860438178) (lf 15906480331) (lf 141303419314353) (lf 1053937981860438178))) (node (node (lf 118208171548823) (lf 1405158271937216536) (lf 123159866572952) (lf 3457325)) (node (lf 1302559) (lf 864796144030826654) (lf 123710025113761) (lf 3391845)) (node (lf 96218610196643) (lf 1646665) (lf 925805) (lf 131957099724906)) (node (lf 15906349229) (lf 7449731143) (lf 901214) (lf 15906349229))))) (node (node (node (node (lf 548899) (lf 7449485359) (lf 16040730831) (lf 141303419248833)) (node (lf 118209782210711) (lf 106115288719513) (lf 12765570287955625000986) (lf 3408183)) (node (lf 6375596059) (lf 11806208975238779568160) (lf 9445746397716005191888) (lf 3359079)) (node (lf 127005875314855) (lf 119310502125765) (lf 892973) (lf 127005875314855))) (node (node (lf 1679517) (lf 1450033) (lf 114912858317001) (lf 3383707)) (node (lf 6789122479188201341064) (lf 105015911211163) (lf 6510321741) (lf 3424579)) (node (lf 53330676293663) (lf 5033730115) (lf 195720318304292) (lf 3359091)) (node (lf 128104984289447) (lf 58829979607107) (lf 110620845065368920025317422) (lf 128104984289447))) (node (node (lf 10134659219) (lf 1080961229026328744) (lf 5839151171) (lf 3227927)) (node (lf 120409073885339) (lf 106115557187741) (lf 53332690001951) (lf 3178833)) (node (lf 1008911880453062808) (lf 112163609419970) (lf 130857387475110) (lf 3383707)) (node (lf 10994520702001000833058) (lf 5436448843) (lf 1657386792662171696) (lf 10994520702001000833058))) (node (node (lf 30238650343447) (lf 105015642742935) (lf 122060287959238) (lf 3227941)) (node (lf 85837127663781805736280084) (lf 4228309023) (lf 1008928926440472734) (lf 3391835)) (node (lf 11611185315) (lf 118210990497987) (lf 130857723322538) (lf 1638472)) (node (lf 4094009381) (lf 15906480325) (lf 9445818464106941382832) (lf 4094009381)))) (node (node (node (lf 1597603) (lf 7449468967) (lf 14966972615) (lf 3162371)) (node (lf 1253401) (lf 12416524441) (lf 122060556427466) (lf 3178809)) (node (lf 10805829787) (lf 141300197744801) (lf 9445746397715736690848) (lf 3359083)) (node (lf 127005875364007) (lf 128107668906181) (lf 131957301805228) (lf 127005875364007))) (node (node (lf 647199) (lf 11215908654132681343016) (lf 132505178579145) (lf 3244301)) (node (lf 7969822190145161576584) (lf 103366643761306) (lf 6510321693) (lf 3227975)) (node (lf 53330676293657) (lf 13356277955) (lf 1892455) (lf 3506547)) (node (lf 128104984289445) (lf 113813212455107) (lf 132507192058063) (lf 128104984289445))) (node (node (lf 1220629) (lf 3959840803) (lf 186923151409220) (lf 3522841)) (node (lf 120409073868947) (lf 12953559197) (lf 6376087631) (lf 3375445)) (node (lf 3422855203) (lf 1630279) (lf 132506789159081) (lf 105565330604086)) (node (lf 129204227498147) (lf 6241787981) (lf 141303419363565) (lf 129204227498147))) (node (node (lf 47832447049751) (lf 855785096552431766) (lf 122060220711062) (lf 3424553)) (node (lf 14832345243) (lf 106115691372719) (lf 1585320401457348688) (lf 3342687)) (node (lf 56627600613411) (lf 127008023060679) (lf 1941613) (lf 123159932829786)) (node (lf 11879686315) (lf 5436465223) (lf 679987) (lf 11879686315)))) (node (node (node (lf 110512261243017) (lf 12819243183) (lf 1712209) (lf 3227907)) (node (lf 10330428900450345598984) (lf 34638576115755) (lf 122060489179290) (lf 3522875)) (node (lf 14966579355) (lf 7121298999747529801888) (lf 811075) (lf 3162479)) (node (lf 1384489) (lf 7969930299079227113608) (lf 7584211023) (lf 1384489))) (node (node (lf 1695919) (lf 106114751783081) (lf 1080978823360118984) (lf 3162383)) (node (lf 50031738740763) (lf 4362575931) (lf 123709890977949) (lf 3424585)) (node (lf 106113677910169) (lf 1613893) (lf 13208364209366475784230) (lf 3219847)) (node (lf 8560081976655523119240) (lf 129207314784459) (lf 1080995317913796814) (lf 8560081976655523119240))) (node (node (lf 1243008891927830546) (lf 1548453) (lf 186923151294484) (lf 3277083)) (node (lf 2214830107) (lf 4362592315) (lf 105784551419033653416149022) (lf 3490133)) (node (lf 11476967587) (lf 56630151028807) (lf 1925227) (lf 117660227125306)) (node (lf 129205167055019) (lf 14027432139) (lf 132507057856721) (lf 129205167055019))) (node (node (lf 100615582834835) (lf 35737953558553) (lf 123709622395033) (lf 3195179)) (node (lf 14832345237) (lf 864796144299327662) (lf 123710025212113) (lf 3490145)) (node (lf 56628540203047) (lf 963883583378350274) (lf 7315742797) (lf 128658296356966)) (node (lf 11879686309) (lf 6375989323) (lf 25502122044) (lf 11879686309)))) (node (node (node (lf 630813) (lf 12819226791) (lf 62128917192781) (lf 3449251)) (node (lf 119307817394327) (lf 11584834534455803985946) (lf 53332555816989) (lf 3408193)) (node (lf 8191210140627843104918) (lf 9445602264933327044768) (lf 6913024035) (lf 3408241)) (node (lf 10920724719606218145800) (lf 8560262142083443753096) (lf 7449960527) (lf 10920724719606218145800))) (node (node (lf 3422724115) (lf 132503030833321) (lf 745555) (lf 3293455)) (node (lf 102815008792731) (lf 4362575901) (lf 53332690034775) (lf 3162443)) (node (lf 123705863938201) (lf 5167980613) (lf 130857454854342) (lf 3441021)) (node (lf 1400875) (lf 129207314768067) (lf 1076488969238724782) (lf 1400875))) (node (node (lf 10537345173) (lf 11437260579666835947558) (lf 1540282755446358038) (lf 3211553)) (node (lf 4093911069) (lf 4228341815) (lf 123710025162959) (lf 3424599)) (node (lf 2751766563) (lf 12027664488512367419458) (lf 131407546245323) (lf 1523770)) (node (lf 1417261) (lf 14027432133) (lf 9445818464107210014928) (lf 1417261))) (node (node (lf 118209782161559) (lf 12953526455) (lf 1794139) (lf 3178801)) (node (lf 2214846491) (lf 860289795624386718) (lf 141302345490593) (lf 3424613)) (node (lf 100616656707747) (lf 44535120453701) (lf 7584194605) (lf 1917034)) (node (lf 8707709976289488486564) (lf 7449862223) (lf 901182) (lf 8707709976289488486564))))) (node (node (node (node (lf 141841429446674) (lf 3154468903) (lf 13893198023) (lf 17248944352)) (node (lf 819742003801809042) (lf 101717107875993) (lf 12765561280206010400794) (lf 3424567)) (node (lf 4228112407) (lf 11806208975238779502624) (lf 8302034753247350751392) (lf 3408231)) (node (lf 100617059360931) (lf 128106595147973) (lf 132507057873101) (lf 100617059360931))) (node (node (lf 1679533) (lf 35737416622121) (lf 123709085573321) (lf 3178761)) (node (lf 7969714099905612644488) (lf 104466222637226) (lf 794717) (lf 3457347)) (node (lf 35736342732825) (lf 5033746499) (lf 195719646969892) (lf 3391859)) (node (lf 128105521160359) (lf 12175256455500821782594) (lf 132507192090855) (lf 128105521160359))) (node (node (lf 10403094675) (lf 3959873587) (lf 5839151123) (lf 3277079)) (node (lf 102815008776339) (lf 12685107373) (lf 6510338127) (lf 3211601)) (node (lf 1335331) (lf 13423386818) (lf 132506789404873) (lf 1245208)) (node (lf 10994736874783114616866) (lf 5167996997) (lf 1657386792661942320) (lf 10994736874783114616866))) (node (node (lf 47830836387863) (lf 104465954168998) (lf 122060287959190) (lf 3227943)) (node (lf 10805813403) (lf 106115691405495) (lf 1843297) (lf 3440987)) (node (lf 11611218085) (lf 127007083520195) (lf 1071986469458493610) (lf 119861129461846)) (node (lf 7315234853) (lf 15906611405) (lf 9445818463007429755056) (lf 7315234853)))) (node (node (node (lf 13020446866) (lf 7449600047) (lf 16040714439) (lf 3187075)) (node (lf 18143619768341) (lf 106115288604825) (lf 999920078253801626) (lf 3359035)) (node (lf 12819112095) (lf 106115557105825) (lf 9445746396616225063072) (lf 3391851)) (node (lf 819750800968704162) (lf 128106595131529) (lf 1957999) (lf 819750800968704162))) (node (node (lf 148439304618014) (lf 11216124826914795126824) (lf 132506252353741) (lf 3260685)) (node (lf 7969822190145161560200) (lf 104466155389082) (lf 761933) (lf 3342663)) (node (lf 10625612834976808796184) (lf 13624713411) (lf 1612349146651181126) (lf 3252619)) (node (lf 128104984289417) (lf 120410416455883) (lf 132507192058031) (lf 128104984289417))) (node (node (lf 1677893651) (lf 3959840787) (lf 186923151409172) (lf 3162395)) (node (lf 837756402579759250) (lf 1564735) (lf 6376087583) (lf 3391829)) (node (lf 2886000675) (lf 47833655337027) (lf 131957033582760) (lf 123157516910646)) (node (lf 129205167038635) (lf 7315529805) (lf 132507192107217) (lf 129205167038635))) (node (node (lf 10256632915856673923090) (lf 104465886920854) (lf 123709622509769) (lf 3457321)) (node (lf 10805813397) (lf 106115691372703) (lf 1585320401457348640) (lf 3375457)) (node (lf 56628003282983) (lf 127007486173379) (lf 7584194667) (lf 131956025983066)) (node (lf 11611234469) (lf 6376005711) (lf 203416228479026) (lf 11611234469)))) (node (node (node (lf 11275534473) (lf 11745452199) (lf 62128917192783) (lf 3326211)) (node (lf 10330428900450345582600) (lf 34638576115739) (lf 1810525) (lf 3195197)) (node (lf 12819095703) (lf 9445602264933595545776) (lf 811043) (lf 3285391)) (node (lf 31338833174565) (lf 8560226109437932765320) (lf 7584210991) (lf 31338833174565))) (node (node (lf 13825851550) (lf 132503030849705) (lf 1080987069898670284) (lf 3211535)) (node (lf 50031738707987) (lf 4094124077) (lf 121510666272924) (lf 3457353)) (node (lf 123705863954585) (lf 5167947843) (lf 131407277777095) (lf 3375485)) (node (lf 8560118005452542083208) (lf 120410416439491) (lf 1080995317913796782) (lf 8560118005452542083208))) (node (node (lf 86321931657363) (lf 1351829) (lf 1761367) (lf 3490077)) (node (lf 1946378261) (lf 4362592311) (lf 123710025195735) (lf 3539285)) (node (lf 11476983971) (lf 56630687899719) (lf 13355938164705535475786) (lf 123157785346106)) (node (lf 129205167022243) (lf 13758980293) (lf 132507057856689) (lf 129205167022243))) (node (node (lf 118207768879251) (lf 31339772715033) (lf 123159866687640) (lf 3244331)) (node (lf 14832607389) (lf 864796144299327646) (lf 141302345490653) (lf 3514795)) (node (lf 10846928735012546469922) (lf 1035941177416278210) (lf 7315742765) (lf 131956831289446)) (node (lf 15906250925) (lf 7449731147) (lf 208914457788476) (lf 15906250925)))) (node (node (node (lf 630829) (lf 16040452263) (lf 12396644407632502292552) (lf 3482023)) (node (lf 88520954912905) (lf 11584834533905444192282) (lf 761947) (lf 3440961)) (node (lf 1318945) (lf 9445602263833815416992) (lf 7315677253) (lf 3441009)) (node (lf 10920724719606218129416) (lf 1663051) (lf 7449960495) (lf 10920724719606218129416))) (node (node (lf 1812127763) (lf 132504104607917) (lf 680003) (lf 3326223)) (node (lf 120407194837147) (lf 11658630518499585654812) (lf 6510338139) (lf 3195211)) (node (lf 123708011454621) (lf 598085) (lf 130857454854310) (lf 3473789)) (node (lf 58827831877675) (lf 981897982156300482) (lf 1974385) (lf 58827831877675))) (node (node (lf 85772108734610) (lf 11437260579666835947542) (lf 1540278906820018198) (lf 3277089)) (node (lf 6241394717) (lf 4228341807) (lf 123710025162911) (lf 3473751)) (node (lf 3020234789) (lf 12027736546106405347394) (lf 131407546245291) (lf 123158187999296)) (node (lf 3288703019) (lf 14832771277) (lf 9445818464107210014896) (lf 3288703019))) (node (node (lf 100615985488019) (lf 12416639145) (lf 51133398278171) (lf 3211569)) (node (lf 4228128799) (lf 1581121) (lf 123709890961617) (lf 3457381)) (node (lf 127004935774371) (lf 1477220814650114056) (lf 7584194637) (lf 1966192)) (node (lf 1433647) (lf 14027448523) (lf 770110) (lf 1433647))))))
set_option maxRecDepth 524288 in
private def p2473926 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ec0f540e58cb20392319c65701c900be31e802e8c5f18ec01740218c660082316c62d0041185e3178020800f185c00346158c2a001a457c511115d1ece14288b883bf077c3d948b187ae22c247ec015015923ee1b985448f7b142c282814108f11c9e39d87270f7923e609d831e91ef0eec24648f5802a0e6a389c7230e2523ce1b6846c91e30b8c2fe48ef802a02ba387c73b0e1d23b62c38589005118d631a802e91d70ec42b148e983e6076a473c20f041a0972472c2e511c713242ff463180421bac31848e18996237e221845a919b17a4291467f8bbe0f842f24613919a170a308c611000d08b611680210c2619fa46ec0150149236e0ab82a691b3126c2f847398e761ce42f9417382e6147429848d78b3217ea46ac4bf0bf5233e25d84648e3715ec46747058e361c12469c3b90665234630284310bc9233e2e288cd8be61f5c38e48cb82d6018413648c9855e0a9c0758796918f061413348c5830a20d2461c24705ba0a6a3a6c78b0bfa0bde16a874c85eb0bdc01882f491831cf437984ad0bea037427748bf85ca22f626985fe9177046c17c48b985de01e413448438a22210a45bc273116b091c168825c91671c9c2f747a78a321e9a43ac43d10e91ed619f87b50a461e84395487d8a22144c3ba485990b221f443c46358e6618d2458c32f078122be29787c90a451c562f7887d08b5191e399871480df00bc037863b0e2e191a37fc44d0dfe149a456c08f10d522ae2b985f0915308ac2e448a58af62292368c7310da1229e2bd843b114b0cfc3c1c783089922562e188950e39222637f85228dfb1cc437e47ff8af61ffc44485f08d6b1cc435a48a38a32166443f48118b1e2042450c2dd04bd227e19f8454913b0a3c18a48958e76225244dc3571133116c29786df8e161b7a44bc17f0a7d225639c85f08e431c8c390489385aa17f2345c68b04bd18e631c802e9123163c2f1488f85ba17fa37ac6f70de922362b885f08f571eac2ac488b888621e2444c7bb0e6d1c6e3a2871a910f13bc2fa88858fae1bc2180c30109dd220e40f85e2910304b4277487f82e214c230dc1710bde14c430d87268d0f1cc434347098e621c22345c6e10dee1a2a43ec6db0e761c9a3ccc43b06ae0cfc22d8799089921ee15885f4900f201c435487980d2117243bc22b0b8921d619f844c90e7163c2f0487188761132437c5910bf521b626184ec90d710ec227486983161512350c18b0a85188e31186a090cf1644432c4c30bf5218e42d861d8c3a1bf2430c27d063d217e19e852290bb129c2f845758a2615d41a0852290b715cc2f94859848e17ba42bc58f0a792156289856f0a45184639a86108c6f18dc017455b8ab615641e483a690a7166440548518b3214c2426c56f109918a63148020909f0b3c2fe484d867e148a307c7c50a451836307860c90970d5c22d47838f061b42424c33f108f148c422c7830df9210e19f85230dfe113238cc02f0b4a18f43758718908306fc0e18485090602cc05b83a507421e3a35ec7330d7920fe19783d7069120f628885130ef2169c3be483b850620e60c281b8906f16bc0c4853e906b0a0c133481586e62052419c3e70b1520be1b8882f0a7a11b42d785ad1063021401b482f801a0dc429e85430b5e063a416c3e3069120ae20583ff0bc920a614781410159209e23a850c904b0dac29e482389ba1412410c4bb103f163c2fd481d82c6206e0bd81b690330da423446b78e461ada40bc36908d520562d6853c90270db4234481182d61512407c18b04d5203616e87e290170b5c2fe480985ae17fa36ec7310db9201e3cc845a8db31d1436c47c98f761be234bc7350d2d0fc61f783f08ddb0a243e4463f8dda186601786190c7d201616782688d9f1b3c39d86f08f9b01843e646718c4619c2401c5a10bf519b6398866c9003187436847ff8b261ff6288852e8ff7144429947f98a22164c29847f785ce09a23fac1850a7d1fce2d185fc8fe30db429e47ef843a00da1f8c3f10bf51fb626b84668df71cec37d464b8dee192a3f5c36d08d51fa615882a88c9f1ccc32747e78bfe0ff42fe46518e6a19423f2c2cf0fc7130c2ff47e1859e17fa3efc5950bf51f76120831c8cdf0ad42fa461f8c3e19ba3edc4e1077612523ecc37108d91f5e39d87388fab0614135461b8c361c1a3e9c4bb08cd1f4613e82688f9f138c23647cd88ce1f2e25d85fe8f93090418f47c78b1e17f236ac3bd0929188631086d48f8b114437fc6ff0e461b4a3e1c73b0d9d1a3e28c85990a5d199e39786668c4b189434747c188b60fec2fd46b98c421ae23dfc36d0a851ab639786ac8f7b14642f747bb8e8a1c123dcc33f0a4d1ede28885248f6b10f42f747b3840207123d4c40f0f511ec60eb856a8f5f144c2b785588f5b144c2b985568f571cdc386c7450e191ea611080368f4f097429886890e171c8c385417582e605d43c3c787000d1e9606684908f470ce429147a18c3e1bfa3cfc06904bd1e760b8825c8f331e6436c479b8c361b3c22747998c4a1b323cbc5650ad607ec1ed80288f2b11cc2344793843a056231bc6370c570084309c6130c55183630680068f230ef42b4478f800e008430687330c511a0e3a286828f1b0b04154478b85ba17f23c4c36d08c91e1e01786110e6a18da3c2c637005d1e0e2f8861d8c3a1cf23c0c32f0ac5) (ReplayFast.packedGroup 6 0x17ea1f7c3ef130527562188547072d1a6e3db869b13a9276603384d308b9275e0af89d582ba1e3a4e9c28305ce231a4e8c08504d119862d98660939f1b1c4e6c01112320fb41bf49cb8b0a0aec2f949c98b4e158a4e3c11101112716265886e8b9f173c285419b8452057c0cd49b9802226e24e1c2b11351270639e86dd125d26fe18c83150bb6181a4dec16b04ce0b3c4ddc5990bf9189e21585dc8027189c00949b986a20dfa402c061100926de16d8636936b110c25e845c9367129c43849b1877616a42b14101891a10442b140ff81fe04042ff4191843a06424d7c3030be61a763eb869c935b0a140a083149357092c22086a887db0fb421149a9893e17d24d3c43d093e113a4d2c3f90a5d268e33381789343088417d499f899617fa1a9c4d106a6116a4cec3390c29266e2ff87e709a926662ce8634932f0b94032825e932b12fc2ff8485059e02c41544993895e17c24c8c325074d263e036845c8d33185c34c82be931b0b0415348e385c2238a448c4cb1239038e18480dd0605037e071830501be036c43540e381c6038443547df89a21f7a330c1d50ac9147e3eb85f10f861aa428f844c8c3f24443308160833b14440b888ff0d0a1a2437d861f0d6e1c2c291819d070614c42b68225082a22424c5c5150a2e18324c4c4cb1011261e36784ee930b0d0419c878e92d7196439b48e9804a008c2c547ff86b20d6c3c347f9865a0de238fc6a90d0913a607682ac83e30aa40f882ae87a3043428343cd85520ab410c88e886fb144c2c8852310ee1bec38e433d92d6148a191c5850be5080e2bd85110b2617ec101852f115e1ffc383870907a21bec3eb871f0f6e17cc2e180e303ca00841f884e90d960cfc20f42038b2617f410185fb0a2215ec191871f0e3a1bf43eb87b70a4617c42f983d101c6079438243238b2617ec1fc833d0bfa080c08585110af6170c31a86190d8a1abc19185230f421cfc2f883cd09d2107a191c3f906460f2c1ae84c3083d0cf62c985fb06fa164c288857b0e3e1c7437e87d70f6e148c2f885f30bfa079419e80e304061c16315898486fb164c288857b0b86171420d837d0a461e8439f85fd0be217cc101898501c6078c31542038b2615ec10582030ff21c142e240878222021a4c2c3f91307042c3c24445888a0d3c22f4981899a200a4bfc5a70a7d208e215882292fb10bc287497b887a12124bcc23f0bc525de0a581e1038d25d62bd85c292e71cdc35184828d2b1a543a149718c4217ba31fc387065a0d1226ac63f09a925be198840706e925b626f84dd006d25ae3d0865692cb0b7c4b249698b2217f24b3c47112191e262378788928309e44a049658b2e17f24b1c4ad12c30ae42fa44198de6230420c862892bf0adc2c085f2915b1b7436888ad12390836102820d03392576239890c8a3b14740b6853087af0cbc1eb83448cbf10f422641318cbe04c24adc43b08b5256635186ee92a325442464955893a25524abc5130ef92556059848492a700441bf4951822a124a4a7c12f0cbf18bc32f494d831a15124a5c18704cd2526348869c928f0b8416f8784928b161434d48a1848e22824a0c2d51281250e2ff82df05c217d42f884ed12460adc1e7863688670f542194941856a04b4182493f8e821bd4277441989561062223c61d0be500e601c844708b924f62cc8778807f111c01f845c9277195405d47c189a21f0249cc4d11005248e2638922866f18d419b8784926f014c04b49358a8e1fc219bc629066e1842499c36d0a8924c628b85150c2124be261891c925b10fc22086109257055c0ec47cd8d0a1f3412f47d380c21f4a494c6590df21492493c07d102711cc409492586e600da322c33f089a17a43dc4337887e0cdc226407184be239c322807092470fc42764921867e14aa48fc1cd0ac9247621d845c923710ec33d491980220e0a48bc36d0a8e24562d3853c922716443c54911887e1104306444b88961852487c2e10bfd243603e8466921705bc0b68786883310642764909850a241e03e82688803100421942b385c20b7c31b41eb82be0acc11481bf03d515de351870d108215620f5c57703d519163228638894b1294482c3410899240e16a85fe920310f422e476992021db42658768920312fc261876691ff091c12e48b9880610341cd48b385a20ad4181485183ae232220ec41d082e18da3a2c21b043e056239dc1890a891cd63a8888f0eb91cce0eb88ed0ac91cc647685628e5f151c29e47298a32214217bc7290bfe223c17b472d822a033a395c87d0ae6148a394c75310121d2a392c5130a451c8e2bd85730ef51c5e2e885d30ac51bde04182688dd707b42b246e98ac61b842c646e585a209cc18146e3877a0cca370c56303e615aa34dc15f0f6d008634d8020800f1a6c003402f8dd600ba317c7170c5d185e38b861684a31cbc12846158e5e1852332c72f0cc9191639786448d7f1cd435f46758e6a19d2331c7350cc519ce39986728cf71cc433d463d8e6218f2354c73b11651a9e39d86e48d231cec34846598e8a1962351c7450dc5039635180e48d2b1a8c34a464d8d46193231dc6f70c7518ce37b86328d4b1bdc37446818dee1b82195c723065507ae39181ea8bdf1cb42f7467b8e5217ba32cc7250bdd195e39585ee86571a9c195463d8d4a0caa31dc6a906550946340825083d7)) (q (ReplayFast.packedGroup 6 0x1c8a289c77d0a2623da391c723113614aa553c2cf05e200dc3e38aa6961b1c8c44d85229617073c2b448538efa1de43a888530ec12c2654083e30696151c4338b07065e0b3c5188495054a1e4457048b1823622c2583c82d15012c1608b8036960712d40144afb80662bea580c411006d2bfe08b811315fb012c0074abb84422aea57dc03505f922c601981131162125247bc9f70efd226e380862110e21daa433c2cf0f962a0441f882d001612540768113019d1d6e47b80368eb300dc20489f08eaf10ec44d47558eb21d543ab88670eb52be641f848c95c7011c57147838ed610ec3c14af78092021c57180ae95eb1c8c2f94af38ef2080c3bf4af187160f741a54aef87ba178a576c387065a0d1a575c16503f92ba60e8815895cf088410c856495cb18142f14ae381d2033a298c5190a612b862fe893d927a1df256fc2430c16178a3c1c77f0efa1e0c3b94add8ed6130c3b94a81907e2a023c1c4a70f052b6e1f3856294ff15942c388ed13c629fa53dc21d05f504263028a7a812b042404a4ad982de166c298497d8c0a25f256bc2ed06392b56120854903712b4e1a1839707aa0cca2bac1630ae9209e218882695a3093c32c4acf82ce096220ec41d06112b3610e818e959720fc1cb46958d2a0a6a564c23503612b1e1de8562958b0dc40074ac385de0bb44924ac186e2151255fc2e705512af60c282830a92290c4624abb842a178a49bc127126d2ae617782ed006d2ade2d985b1006d2ad62d685af006d2ace332862c95630ef40ec48af915e0a9a557c27f118d2ab613f87d487db0634492846c875b0eb420983dd06650e0e1bf83ed07052aae13f8a4c955314fc0c68824954f109c209883f07292a9611b85e08e2b10ec38a4aa3842609124ccc59f13312a8614287f69137166428c889a953f0c043f14a9d893e121a54dc2cd059600a254cc491091a03141da80288f1f0a7c14e824d049e0ae415b878e83a7074c01b45d98bb2142254bc2c5058600a254ac3a10c6d1eae289885b0ae61eaa549c2e704cd2a461528a84951f16a42d5803683d307a434c4175887e11040ba4a8d854e0aa40e780c500512a2e2a385ad06d615024fdc51313f521262b98848951307ec0fc82588d3b1a7450345cf894e22aa2e6c5cd0b9d290e1358543148614fa543c21f031d07662b4856304360762542c21903b10ee600683b903b52a0e25a80bf09211efe2a587be94af044452b49df86e610ac4ef4a81859e1f2c2464a7f818a0ab240cc07d1031292626e8a48947f153451f4a7d8c0a27a253dc1410a1929e62a685e694ef0c64167860294eb132c30140818102003a117c73d0dfa1b44117443387fe10ca345c2dd048e1a2a131c2dd048e098a539c9f714e317a44524a6f80e6003a536c1ed048513ee27d813f14d723b42f14a69830220d2533c0430171299645684ee883b049420e48af837a1562423c6d10cbd18ce2b98513094e211a2e1c73d0dfa148a2bac17f036d13ae19f88ae882f063429f420185ba180a0efc4a711561cfc38987af0f5a1cdc35187210e7a1bf43a085730a2627dc2ba85250b86171419c814b03c2105c100841d0f0a19d435f892d0c22077c1d380b700a2255415c84eb0c65298e0a881c687ef1a8c2ff85fb0906083c1fb871894c30cfc52fc357115d297621d8a5b92d617c252cc0230971295e02480ce94ab129c24f876c94a70f7c25c4a5187fe0f5421b4a4f907e125424680ed07c612e2526c18104cd292e0ea88c894930da42324a4786f229161cc839b07ba0d22521c1170f51290600a81ba947f00540dc4a3d843e00da3cfc08508cd0976123825c86fb15bc1be472b84ea1e7a2dbc5550e5516d62da80350b6d2126288884893cf144c4f3484d8a2621324eec5af13b924ae10b892a942b101c50a40878092021a51dc335072520964128036938f01244e34a398c9a1b5a260c4c108b528de16e88fe946b258c1594a3380fa0a041354a3189761f82517c4c7100527be28889ee945b05540b44a2b83ae1592514c17d04cd289e0068348944b0cfc25389f69447019404a4a218a2e052429248cd8b4617f41058a1a86470adc191422f919a11320f1c1e3045d287e2648a1d85b617fa50dc5110a6128660a98168942f12fc4044a1586620dda509c009019d28462ff8107820e1172507c2bd096217d219dc4af06761132506c59711e116062c085f303c617123e0c6d90f81282e16c87f2941320842f14a07856a17ca502c2bb06051e7e16b879e94070ef42464a01873e1232091c12309dd069e13781a704d127fe090830493fb033415649fb8ae614924fcc5830be127de2bd88468f0715c43c149f5893e17c24f9c69d06092236253888c93e3033424949ef894e21224f6c6a90d0a1e7a3fcc39b0ff20e724f5c2e713d603a43c649eb80460b9c13e825904ce0a9c154815701ce05a40d0831493d309042ef49e78ade155a0c8c26b032209a24a4c00b00bd1b9616882470dca252414c49e583ae15a24f1c2c7059200a23c9c55d03f21e4c46449e18be217d42bf82b90c51112e1f380f700511126224844a93bf16b426e84128cab1a9c241897b0bfe0fdc081803b01ae083c31786390f0a195430a89310172093435449dd8a92276e0c1853e90bf160c42f481188621814287425d85ba1e2c408825c81d703ac06749838996) (q (ReplayFast.packedGroup 6 0x144c28247cf85ce0a9a2dec70f0fae22ac2de87ac8f7b0d940074781957209a23bdc42f00511d6625884af0c511d5637b8aa68a5f1e2c3a8451b80ea003a1e5c51b0a5d0e26236838908cd0e06061849086ff1864365837e812b03fc04a437f86fe0e041e584228e9f134c301472d824e18da391c3c300511c5e16788ca8c7f124c2b082ac85870b0c0f982a68bb7181c18f45d98eb21e922e8cae7023600da2e2c365066516f624b8a008b7703343d281f10552125428980f70b6b0f6425c43918a26142c1c885088a4f2a64289c4b3160513de238810889eb26c41c680370196125450a846508da01ec23d438d95ce0e32244ca1508d90e362d58a4a83930ba40e443478b4618d2197c5a30a5d0a860138a5884df03343c641878ef21a3c3be40eb806e032c24a40cf8912061c07583e3054213d4137800b065e12540768a57019e043427b8781068e163c578834b149e0e3428686090fa21d443c5875c89ef0f8c31f832f092a03b452b800b019e1f3c24b83350696151c39144f581d60f8c2448187092e0cd441f834b0a8e293c25a80291616144a244c0eb07c60d240c38a4f096a20fc24a800b06960e34578863f092e0cd424480cf08ca00cc086850d09ea1c5c2dd44f590fa2c34302877a8913122407583e3107e061c52784b500522c2c24b8335113613d2244c0eb07c6061c1a5838d0c7e1192201c75d0467224c3b04187830e03ac24b83350a2603ac1f18233097203dc079818709120a8427b84e30696151c15484030ef513de07583e3030e125c19a834b1136151c27ac5b70ef908ce19a80eb092e135c11981870e4508ce07583e3096a00a4293823309ee13d45044187830e20843c0452789b2136c01b42a3854e084418b41c984720c6a075c187065e03ac24641018bb2141a075c187065e040425d82a30542061c0e4832f0202124c005872d01ce254407584030a4e151c3bd4527830e0724197849300161cb4012834a880712ec20189bf04fa1cd2201c60509b20c6c1e8c239006d07260c3832f0202072425d82a38efa21bc3bf41c9830e0cbc080895109260a840e485d10bb60f4420182a30582182c26c8037044606341eb87ca88070f442a385d1065a003415082a70696009c3a781da87af1d4416b876087a30cd429382a1054e06f443e83350efa1de42db85730b321be43868558848710ec42541c9830e0cbc0808493018a254419682a1039215241e889e3058e0b041ee82430b5e178c1098544848700dc121840287a30a9c1e8821107ad0f4600681db0b6a00da0e4c187065e124c4a88101018a0a841e883430052278c15381c903da100c01b43d189760a842a883d1006e08dc1eb82a713c60f7444145b58806153e0f682a68807100c20885e287af072410d8aef005104064a881010eaa00da1e8c4bb09c217121a3c5470a920f5a152cae9031200da12ac6050f7907460eb82ae830f20b40c3838d068d061e576834704de0a8441f89f1066a061c2a38255001e2794152878308ca13840e842a5806600c406585b9055e055c2a24255868e061c13782a1107e27c45838255001e0b041538b0711b605541e88ae884ab151c30488b109b2003c0e8c037031207445748255054d061e13782a1107e27c419a8187001e2794152848d12a2138401b81d1054e149e158877d10c616da152c9f1001e27943bc876b0efa1dcc2cc8864830f0d24013826f068e0a8441f89f1066a0a942a6854f030e21f40ad816902aa0a9c15885270f421cfc42d877c830f09bc150883f13e20d24152834715e2153c012818710221814160814111620a9c02f84d904b20c4c572821b0b79061e58389f1091a1364007803715d2061c429454f93ca003a152c26f107e2c1c5768af113e2153c00789e502c616d41528af8960f032c26d848e95f32ba40bd803695d32ba401b45bb8ac61d542dd4ae3831a099a45bc171116d2ace03c80368eaf01a445045c58ef21df43b287570ed515c62b885c493930124007475f82321d7a433c2d70ea51d7e088848e8e971d2c2fe410187760402118c1cb046207f22c9c3bb07a31364246438b956605821a2c2470ea10116022800e84df164c416826f09b60d14248838d07160f42137c26f0b26219c26c8037107e1d562b1821b0ad11d3e10b85448b2709bc527882d069220fc012802715f10e1e064800e84df2724416826f10ce12ec1a3854b0b2617ea137c9c90aa60e1c1c6854f05420cd41a4883f004a1234249895114ae12ec234874f09b200dc13787348e9f1d5439185ff1206129c16e875f0fa21d3a540c43b06791d2e16b874a939320b45718a81151e27245404b0183a6159257cc4930e5a00240ec4ae3907e25424e4c83f0ac50456246811509250f5e1eb89c90aa12a9e133800f030e00da08ac11515c52a0643383470a8e12ec518c77d11ae1de247bc88f0ea109be0c6826e91630e341c5850490cf20b457c434587ae0d1442ac3e309191dee3ae87610eef0b5457047758472178a2c9c7770b2616443ba47778eee16643bd42a589b2104a150c867160e0a84197856915ce1e04152849502362c02391c89b0efa21543bf438f8f8621c2150c867160e22c454083e306960e3c1c68af116120cb41978497066a28c452784b50052125415082a5059e2a9c232872305d200dc3e384128e470bec10a81fd02b6) (ReplayFast.packedGroup 6 0x207c137876083bb217c2f4833a819f033c0a44187864628d20a4c2410512181454d8316819f10bc4df40c98122153423e876501921de43be85990ae60cfc4f784eb15c216dc52f83f902161be426a87bb04161ca2064c1870eba02442a687650ef212ec0ca847d02921dcc1c0847d012206543bc854d0eca061c3ae81490ee612ec064863f019d052619f8511145a129c4f78585068e1cf439b86fd0da21c2431287b902921132067c0cf0a2607f2064c187097602442a6802301922b741508488819307743ae80910a9a1d9419f87790a2212ec0ca847d01921cf439b86fd0da21c24312885f0f720524226867b096209341c541498c3e10fc0a4814b143617e41fe878f020a18ba064c23d0eba164c50182310ec20324007891f0b1e224a1c0c5d30baa162438288ec830f02442a687650ef212ec0c383810ada27bc2938772870302442a684bb071213d456e41878b12061a1a3c4c70992258c51a8629068e17f20fec1fd00521a6c1c0800e8b27125c43d866f0b261d82382c5130a16039c248469b95061a6a317c5ed0882187c0a4814b143617e42d1829f053218bc06c893a8d3726c431ec63d006d18fe0068ab08c7b16ac58045cb8c0a1bb22c9c6050a061bb2244c491091a295c244423182ce009c54d85cb04621d6a064c4910b26032401b8a8f0397072c2b245038272140c5478ae48c630a3c0a0831e8ba30ef437045cb8c0a04e437645bd876a2792278c3b501ea00a225cc0f504b10e3606284948713061c29341fd885e21f20c3c2c7047a073c0b381fc812302441c4875d030e172c2eb85d30ada1d243bc855106f616fc476858701a60e3448187610b7a1dcc25c811f0a2221742538a2d0eea1d0431586f50d8e13c440184208b7b1d744818761027e12e63ae82cd10c223da1c6c0d30e9212ec3ae851106f60e343b984c3098e13245168775056612e21c6c4bb0eba22c43b087910c6218f21c4c091030e16fc2c488ed0b0e15443bc87490712034c2b6851106f60e343b9885d094e28b43ba873d0e8218ac38486f50d8e05bc40185d0871b031428989e30c7d0e26069856d0a2212ec2938773098e132442e8a2d0eea1cf4315870902de1e120c3c38d012328c43a4855101221d8425d87790efa061c3a8859904fa16f438389bd0e51061e2b9851111461c1c37d87d7135616dc42588ab067212c434d40918efa1de42cc88930eba1de43be859910161d443c884bb0a220a44393876b10a616f41c487730c921c1c030807d145a061c56c89bb0e8e1c14096827900a60242393c7790efa16643c8851109a2134c21d8ae105b21e1433a8821038a14740a887270e0d20862b985590f561c4415e86fd1041214e3bc877d0b3211bc2de84650e0e0d340c3481f90a22b1c00747ed819a16ec3ed82af09c6075401b45d18f0a108407f84f08b8b0b6442d438d8ef21d242a885c5071a17443ae87ed06f616fc40187730eea14443b98a2d094e17ec2ff85a3146a1cf43a086fd0dea28123f6c7790e92154428885c5071a1dcc3ba85d10eba28b41bd84bb15ba130c26384c90fda12e401283b5092a295c1c447ed898e0b3c2fc8a3505ba1cf43a8870904fa286c0b58266897314443f987850c721ab425c4775928a16144fe44b98cea155431580d312c60ae425c873d0e6e124438486250162214c0e3829c8ba30b042e8878d054e032c0ea89b1006d17464d8852f85d20e461758036871b10c41c686050eba0e4426d84d9006e16ac3ba4391886226fc54d8605072222c411f858f0b5216ac01b813910c214ba2e2c7490ec217142e8860b92061d722e8c38d0fc2232c01383b5085a207c30589f8871b10c44df88cb071a13642e845c5819e12ec3f683b5085a0fa44df849715ba171424a80b1149e1d7416a82b50cde224c39b858f0c4a159c0de829c949f27944a0c0cd001d1fb625d8791019e14443f6877315ba129c26384c90b8a28b4527875d0cde1cf43a186870c4622dc4a0875112ba1d1a527c8cb109e163c2d187850c56034c01484b9123e1e963d2800e945b160c42589fd8c3a21723f6c4bb0f220e343ae863d096218c6257862b056a0b5425d85550fce17f42d186310f0a1a1426988b70ed61fb43a84791928a18744e546318df61a444a286310c5619e43c28105053a298c14d463d8eba0ad425d85550a2211f42fa88930e7a1cdc1fe85a30dfa1a1c42588b70ea21fb43b584d308761e1432c86bf049e09341d586110ffe0ce431e438d93c61e443d28a03091a003c1dd81d7071a0ab406580368f23144c0e7879113fa0ab4007848b13c928260e68aea8b8b0ef42e24a0589de13b407f86350d8a10841a083cf0a452806362842092c312c44b049f995be178c108856693e316ac11c82e909f60c6a4dfc587019e21f2410c84b0c551fb6218846f0fda021454789bf0b12174c410475584fa0da41b28ab90ea926fe2328467136f0da41b280831602003a4bcc4c709921e1431584ad057a17d20b7c16f0b46286a465c9e3151922c621886050722226e2c48978872300a409f83909107073c014487d8b0e0ed425983e8845308a45024865895627e2431c1ef1459216e50789b690a700140b6835d0a65212e1a085830a4511661fa899086530fe422c832906b9209e13e8266828718140a08826821b043407381428a0b10c423785049043)))) (q (q (ReplayFast.packedGroup 6 0x1d9a005c04900160054022803300f601cc0068a4680e7002c1478045026a23bc0248079002a095c10940458092002c1478015008a2904039803706d20d8c4af800900ea064c4c781b880e7002c5208049051e005411a881f0372058c0c0837900ee1ef2022c04900160a3c00a805900ba026404d804500e60e641b18365006e022c11a891a813700340b1881b006e257c1b48a4480e701141a18a9b005208ec52c404980160a3c00a854b14c6012401b836b14820e6c02c84050fea1fc404540498a960a3c00a8575001601cc08b8135001e23bc1b3805d07360e641ee8a9b0b7a00a2005c28f002a20742a58575001600cc52e8a5f1535002e00a828f103a152c531809b013a11cc23a803706d6012454d800b136a0962005ca9b0a96298c01b836b1076022c0058349063e0e5c2148606809320742a580150092176a531c183046a06e252fc073001e0d9c5694a5d813620742a5828f002a15d404e825914a200dc0398117001e0c541b389b58342150a2edc36b070b10941cb4049813620742a5828f002a15d404e847308ea0d0c1c283e3001e214c02489b504b2294401b840f0a7a06842d685da936b20fc15880610926297439e86dd0ee21dac4da877294bb29542fa481d95e6027414780150482153451f881f02a6296454d816314ba003c1a18af3002a1534216881d072d2976147801500ea2bcc2a6842d103a058c1cb83e515e609042f081b9043e064a52cca5103720c54132819294a300d4018823503721fbc18a4a41851e0054477839b073204ec1ee899395362b3c014481d851e00544c9807706d20d9403d800f103a00da4c9c28f002a263c0dc881f02a60de43d98075030200dc1b1895e86f3064c01a803106f1263e1208af292bf003c045878382c605f40db41d9866a20fc1f281d90bce1e0a1bcc3790016022a260c7510ef21dac260877290a701cc09a88dc8eb301dc56285448dd7119c03d80368d0305ac2a0427584ea1d1a098c5890dd6177a07ec1bd12e1035607e80d5026115fe2bf899286eb0cc41ba463f8d02117a20ec95f0eb2214a0abc157031d07be40f81530325038e071841c83b707bc0ed45cf80f22902262c33f0ec913063be85190876129c51685cf0c7e1cf412582490dba22c426286390ffe1302262c4c5131d29365288aca912b0a2411a8183149908961128894944b152c51248fd851e23f252bc3670665293e00b8396949b152c0d94a41850209a251dc23d02ce06ea51ac08708d9227609a889c945b15cc3be4a258306150239cc2b50e721a124edc5b313b5231e52188c6940b267419889b093fb16cc2b54837906e00da4fcc1ed03b527ae20684110a79278610b821b0a7d26fe0e785890ac9101e205840710d11ea64d887ef0f5214fa4dec2210b7126c62a18a3d0a79267620584070a79103e29f840f0a85264642781d092e314642ac4963887621e244ac1bd0445106e2bf841b112916ee07f830483a303ac06585bb03a2003a075c031006603aa49dc0250046163248fc237123706040dc426f84de0ab2488c61d0a5123de10b821d054d10de1cd839907ba10da433c25f1142219a47ac2f1149915be2b78876916f0f941a548b18da219ec43ec44d049609244ce45d3849618521a3c1d70ba629fc2d4803701960ab41a389e2900f10ec403485180b201cc02545d38b56075453f44a58ba600a21e5c3590795108609484ee81d70ef4075438d85421c9a1c4c5ff0bf60b3c2c7885084070eec1c68388830f1de4288875d15ba1de43b5843b12721dcc2538203034e17ec47185ff0b4618d436281870de221b45168420830f1f0c3eb84a5030d084e0dd81b70426064a0a7c14f04c521ee389865690b711d421888f48cab10f432a485392be27823c9c43d15390b2616489ea85470ba4151411182222bda27ec1d70f25090e27e824283fb08ec0fe481988e62062410c18d124911661e38458877300d41dc444b878e26420fdc1fb0895207e1478a408fdb0d3451d405f8876017a3c7c2470e3e22da074ca711449017e12386a90d0a1caa023c04701d2017a3a9c511067e1d2a3a6c3e707be179a3a5c97108991bfe19f86fe8e4f0f9c2c6470587fe0f5421a46f78d0217ba34dc153001d067600882dd04ee0672211c3c50d8a108a34ac42f153518fe2538a5c85a3091c15a8a0705a21a52317c91b0ed5187e087811701591756144816304b1174e1da8ada8b7b08ec18a44558b7a1de21c4c8ed1361052e28884a70bea1cf437e884b0e6e1894368833f0f7227bc22684550b0a17b421f829b0532035c0a583888b7b22dc3a84599827e142a2c9c077001d144e08c84e489f71d343a5875289eb11d4146805d027a23ba0bdc17b159112260eb81588123024457943898c520e064888ad10c190d1e2c385bc84df08641544243847216ac27d42318e1a1be2105c00900bd07f614481670361069e56e87990ed5033e14180c994521bdc0074091819228c406480910ef215343b281fd0eba082c36d82430bfe240c447876b059e1d843a880cf034e1dcc555808513de00dc2b689b0841714443ae88030df61f5c42583230bfe240c1678a350ec2033c3b941fd8a9a1d940fe86db0bf617fc2c782cf1196161c40f82430fda1daa0fec54d0eca1444401833f0df61f5c3dc884b0a46079c2b685fb0bfe163c2d182cf10b6) (ReplayFast.packedGroup 6 0x1dbc1098762813f01ec09a8467015a046c0d7809e8147012c12b807706de0cc41b8804b0512060c2c785b30a6e14ec01b81b7036604d4051823b0b1a1c9c1f089510bf612ec283876883070a2403b836f06620dc4006804b0016060c374856b0dc20f9c1c8809f046a068401b418380ee0dbc0c1803706620dc400586e907ce06864a8804480ef012c02c800b116e01dc2d8854502fe234c00740778096016400588b7051201dc29e8545030605fc0d281a9001e161c01b861f0dc604d418f860708e2011203bc04b001622dc2ae855f00b2095c199800f02fe0562025c28904b2012c09a8077156e068a03bc04b026a050408f82891276264c1ed8a890e4e01dc01a8373081a1d6c0f740778baa0a2401b8655046a181c18b404b851224ec4c983db04b22a24393800b116e012c11a81ad034206ac2a1840f014a02bc01b875f08c20112025c2890baa002c18a85bd0c1e195401a85b10ad62a1454885d9009601dc022c04508d5068e29e81a30a8911ae3bf846b0d3722943b24655872227f401b460f822621422dec289062a0b3c2ea800f06660dbc1c887c70ad50e4654282190721027e18a809f0361161e0c181a5113a00da2bcc46d08ce0db423d44e58b221dfa260c4cb111d0f562d385870bc20f542b144bd8b0e10bc2ee431b952e0bac18d449d830a15244bf446b893e1dc2231c50b0a1210c423c443792da11b2216c9470e9e1e12122c36b0e5d07b60f68244884b0a0448344218fa622821b1c475002a0d8a1fac43d14b5026e1b2809a841f17ec10785fe87bf0a3c3ee43dd806a0bea1e4c6cf089d0f063518994873312bc2bc85f0870b01941304379929e13ba1b1c4310a9a0e6a1afc2410a9a23421a4c43107290c4623787ea813711cc00a828d00f601dc04d800e861b01ec03b8837001d0c2e23181191361094e029844e843f0ce432a85fa84271db452a80e883b31a744594193950e150a0c3c813126a01ec55a4003800600ec3c9897b07ea0ea20bdc2ad054e044c4d04133867e183a068c0790266017405240cd8be217d41e480d903d102760c287be813312742104091921a09ac13484df09ba1fba045c99d078101d61818305044e1cb2039c6190d5e10ec48e845b00de000c1af400b851e0054005821300e6152c5318575012200a403a824115aa207c0458037026a029402c809d06ce1a6a045c42d0bb616b41f285e080eb084c0488029002a01cc2a5828f14c6022c02c8853006e176c1f1807508ea0dac526847313d614f4246858f0ed217ea045c213012200a4039828f002a152c2ba808b01320d9c007409980e60a3c00a854b0aea003c03a801500e6152c23a8a4d14ad0246039854b02f501ce03a8473042611d4005828f00e6013446e811f026a02640488af3048228fc0ec804b019a03443fb88f70325033606681868133002c1478073009a237408f807508e611d404c80918a9a02440f7c7730efe1dc43b5857b14aa12f449f88d88133002c1478073009a237409a82131326005404c816303de06e411a800f0686087c01b41ef80160a3c039804d11ba04d41098993002a003c1a181ef0fde087e1b1838483df01d423a800b051e01cc026809903420764109899308e61f4418b81930c0e07fc10f842d0bc2161c26041d980e6013404c81a100160a3c46e821313260c2c18887d10326087c33f8af28133002c14788dd04b20c3c40f4073801600541478073023e029402c8099069a2bcc109828f0482153451f809d103e003434d409980ea11cc23a809880e701d4239847500e60d3404cc76b0ee62b74253880680e701d40ec80a100b2084c0f78099006a11cc23a828f002a01cc4c781b90326207c0a98253013a181c43041d9842607bc04c803500ea11cc23a800b051e00544c988dd00e6263c01384250372064c40f83970fa22a840a9830d03b1084e005828f00ba04ec46e41ef801600541478135014a00c403a847308ea01cc4c7881f0326094c177889c83270a3c00a81ef0371026603a847308ea0a3c00a809900b200dc4c98235032601ce0488072832706e451e8af3085a17841f28396813302640c98091006e002c00a828f014a08d45288253103d064e03a847308ea01ca04ec28f002a28ec04e802881330054147809900ea11cc23a80a1132601cc23a847309ca0054048809d149a003c1a1848d07be0e5a04ec015085a0e5c045c343001d01d6005828f002a02ac414807511fa013402c811f026a022c04e80990326084c1bc807301220d221bcc09d001623f409a8015051e152c531803686931fe41cc843707ba28ec01442138016005414780ab00b2022c47e8135013a02640c9811f009a01d4414800f06ce0cc40398091091a294c3fc41938f7a11aa04ec08b0016205c0c9808b002a01d404e8091042608ec0148425075e21541ce42138326002c00a828f0156024402c80750372207c0a9800f02ce0d8c5698028832701d400a854b06d60e6c212802902f7059c11d881e813b002c47e811f002a0a3c055804d105201ce3b987710ed6295403984bd130d022e00a808b117215342a58af28117002c47e8135002a0a3c05580591052139404c87bd002a002c47e81351052022a04cc16302f600da045c46909c901d6147805d027623ba024c1fd0051002e00580490a9a2bca039c04514aa113a022c43d0876)) (q (ReplayFast.packedGroup 6 0x1bde22186f708b922d63eb88d8916723ac01448179302205a2f0c185035e13e655c88c487730b8c3f943b186e614da1bfc08508d9004e31a801306fd091e2ef84f90bc1089612382b5116a22cc14c816b044902f62be84d4801f158c0ea81cf017a00dc1d883b9001d22de1208289062d22762c1862a886f099421b488b89761e2220ec9650c6a1072379c24107b90386070869886270c3c1898258879f169c2f041e98a221fec1978176821f1bcc39e88c109da17c42fa8943079e07a2024c42b085e18140a48a9b0dda043c09f87ef009121b6237886c862b050414082c105ce0c64302831490db0db42a386a1022a020c23441a5868e0692147c28f11f1218613e842f08562ae42cc4631848218c242dc2db137515862b089810c69215616e89ec90a7185436048518ba61b221bac99d06e9211629d84d302be18da41dc0370856137427b433f867e1c92414c4cb02052096351897a903f22c431c481d874a174a40dc43d093e22920a2c2b9056503be0778144843f1b6c3e18871043e113a044c0890551205e2b0820f0f09204e4cc862890070fc431a8a00804300843654157842e055a3e2c33f0f8a24820fac36b08520e6a0dcc80306b906de0db81f50371146e2a6851a86372b94215842f063600da408c57b045626ba333c5950f0905de31c866702ed029e09b8a6f014d1e7613b879c813325544ac8098900f07040df83a290071ab431c4191810606423fac8630ad51fc61468ace8fd716c42b540d581aa0c123eec9e304dd1f5651685f089cb13943be47d3868a19623e3c6670c7102e607d80b88f7f073401440cd8dce1cf42428483111e03320f3c33f0f72148c0f3838a8f1f24e4265849f0bfe235c10785610c321b0c3c7880712b60e3c10f86da8f1f1444265849f06b21d141d482c30906161435287410b89099e3bc851104cd175e23a8a4e84cf1e3c3bc42238bae088a004c26b0012099a1b7c44309960dba3c7c75d0ec21d243c78750868b0d143ae40f38a9603ca084c14108e6042440847bd85d20aaa0b4ca2702d11ea602e875a842301642c980a883db08440f64103893e10f42bd82c30be21cdc351886f0205042621881090ebe25b22dec1410b791e963d9879f956a2aa23cdc54b0f270db4239860e8ba709242e94325864a1afc2b983a8843306b417c822104311e0e0618afc87671a9c4bd40bd83ae073c04480bd076600a23b7c4af1209003e00780288edb09fc0c28aaf0a96290a1fdc085156d05b628e816d0ff60fec1ae476985160f723b3c0a5015211d400d476381062bf22a0c9eb0a811d7e11c860502820f7418e81fb15751d6e0b4825887f3198401b43f387e60fe4241474f8a2e093432c40dd95c62acc134409781ba038404b47458b06211442543c7824e0af43244103890a15ec2f8873d0da217ec2ff820f0b2a040c3c286bf0e8a0f1c19c83a88e8b27dc229803b12611b8e26589028a7f1b8c2b2431b82720c6a0bdc2a702f606ac10e853e8e5b0a9c2e0c2f305e200da031c06700c61e1a1c7c95b071e1b6a261c4c310da13bc2e088ad0e7a2172393c34d11c11c7e55c8ae3006d1ba62c889e68dc7278453685e08d3b132c445468b84422c12340c57b140d19a609c80368a3700543c1843108ea216c1ce832d00b2146c055465589be1e7a2ddc2db0b7519264f985f48c7f1814120843114f109961328544848b16b4122462789c6138401b46218c0a2ad43138ab5006e08e42ef45d9850e1762307c46908ca01ec03b430d86e20dcc18645d980fa1f522dec475102116962698a108b33181454d8319062e04fc11f80288b0f151c21485dc8afb200c2d089a48ad3290c133428588e20a12219c549048227a42f08605086515862678a1c87bf050430283de850b0a1401640a386da028a2afc4bb0a1915760c288c50506290a004c1170011024e031804f08a228e4049454f8e021884438440f87fa081431a43778afa057c49041a185b622f20bcc0ff025d048e264812281e319a40bc40a388de028a03ac27900e9031e029840e8183169c398400f8182003a044c0c7001d020e041800e80af015c007405980b2003a004c0090111039e07880e7034103ce4ed80f28187030c00741f788ce11b4237837681e700dc2d8882481230f9c18c831701e607dc014402d80fa0242015c02b005a16921bcc4c30d9a1f0c36887c10de2230445f820f06f10fb656182ef0a8601dc13283ec8a83046c3d4453b888e14aa29bcab50a8111ae1b8853c881f24dc250879b0c9110360bf87be87470e8c54a4219843225341ba89fc88170d3434043e181da0aa203fc07f001d0f760a08605063d06a61f381fb03510c5618a854f1546099a1edc23915ad0e460a084750a1d064e0c9853c86df01a413b868b10f1016e02d800e8663103408c8036861718fc2f742fb830a152446342c392e617c2109c5110a2e05e20fcc03307b907ce123871f11fd07be2b2840b0ad106be2d888fa835b00cc01a82f883570ab4153811305f506a615482c301da00a20d2ca030f4906860eb82ac8313126c4b988d8830718142cc413583121d1429f411586e2028e23284dd08d20c2c232409f83f205a203bc9eb1361012e25f888e808b002c144804b00b201dc051800f02fe058c0ac81f30ac2075c2af853f0e4e0454022837303a6027c238846b087a) (q (ReplayFast.packedGroup 6 0x1e24206854b09be25b408a8469144a2724041821b13420aba21bc2f10b8216c41b98436880f123401b4405806e032c24843cd955e2ab408b8218873727643a3420b8416011c1e642e1880e1faa10ac3b7080905f60b1817d145209ac0d88117042a0be2139c2730ec1041e08581068013062c00442978bda0a5c24241db887a155451686570cf6180c38986e705c215640ed84a110810806100875081830db423785af0a8e10c42358a250e760e6c0608016877f29d43b542c5945a1df43b284c50a9e0cfa073c42b0e661ec40eb80e7058a1024274850a801b003439987b1004a0efa0dcca2d0efa1de449e88d70a3214c4347857d0aae25c42648207064e06e2281c3bd0ff22a6c11f85890a060c7a0d9c1b10366153400c43f5893e0fd22dcc9bd0b72086c4c6478385821e0a460c37913650806100875c90bf0e4c2b1461d90ca187442f44018c5623943c243d5922a0f5420083ce901b20343ae47838d9219842d8852f0f051bae23886ea891312c431543ef941a17ec1f785fc82ff05fc24446c98cc228ac2b183bb07260e242978037152e0222333c5970ccd12062d886c8816f04143c2899b016e1204498867a8dd725b437548bd81962a3c00741e58a4614ac28b81e5071522e6074877280db01b4035878690a7214c225460f861a183a43cc3bb04490dd61ba86e10ff208922b3c7f9086b0eec202c3f704490ffe283843507fe10142b3487587120892364c3bb0ac515a630a86c8889b1284059856908991f8657187e0904b0d341aa846508de1d92407c4950921009e01b8ab51299008e013802308f90cce1b883328ff30ef41e980288fc3274401b47db82722ad23d2c3af04491e56065848d09211e3e21583f70a151e0e2708036838b07fc0e24781953610bc27b47718ee622043b046ef8906256427746d5832626c4042829c8117069424883d90115194601b883713c2194220bc347082e20ba367c3d70bf91a2e0de898c896b12d42264651892a0aba2f7c5ed0ed62b74352845c8baf12fc0874587873e08922b4c8250d99149e17382a715260a8c18b88db13f1146e25d857882ab0ab4137815489e326ec3be44e3933217f2270c0cb0551105e25485af082d136e5578aad0a9206140d680850d1620dc56080828953123c1da8036879310f424c83c91101094e254825289b302d426bc0b30c6d12de1ac8339071d013e0278984896b1b3c440426584ca11b2259ca2d140d129621e896b135109ce3a882730e910ec62a38568865f062c2b4421d8a9206141d8417784d200da09eca33043a1092037c13d07a6141a000c533065e05dc000806e843f132c10f44878bda121a007ca2b001d034614080d088fb11f425b43bf88fa0efa249c4930ee112462488770870f0e1c3b8449592821dc2061c0c30ee10ede1db87708917122c3b840bf817e1dc2062c0c50ee1032e0658770891f138c3b8448d89b61dc21fbc4d90ee10f8626b877087a712d43b843bd89661dc21ddc3bb0ee10ed62708770875f0ebc3b84393877a1dc21c4c3b50ee10d1e0068371032501062558040843f110c10f416d800a05b2063c43d018d000e24f8002828b0adc0a243258a8e1e92049c441012503de07b83e086070f4c19243018bae0e4a176c2810a350a861768a6883eb151c0fa429d84fa1e0214dc5ad0b0d02460fd8090850f0a244c9402d88e200b2136c49910e909a62378a48844b12343b84203891e1dc20d2c4950ee1051e0be826c82570bcc13441258a4e1dc2075c96712da060403e828704d503a625380e88183164c3ca40578b26015a05dc0c10ee60bfc09284bb097e1dc405d858f151e264420140bb85fe1dcc0608125097e1dc426484c70976129c075873d0e6e1d0c36886870c4a188c095875d08060b5415a820301621f6c24a8491034a0ed415081470052034c05d878503fe168c1028209006e1de4181829904e20d14042880e8177194449680bb0076113a101c75d05360a742f6824f049a08240e8c44d06721e1a0d2c75d05aa0bfc3ed84950daa12441da82a10052016c3c180810b26020c01b875104ea0bd4112412b834a0d1c15081d1092a0ed446589e30255074606284a5128104ae3ed826f0daa13c401b40eb8ee612fc3b884bb0182129c33785f50eba0aec0d28347054221944bc81ff040600dc0e880cb01d613c2092c4a712061d7440485fb0bfe0e243a8858f059e0c04092812b07860fdc1588a8d0ee210f402043f7894e0fda095c8090ea217fc167812b0c520aec1fbc887025a10943a3430192461bc43eb85f10bea15b42f740c18ee6129c3b58add0256240c3ae83010ee200e415d83f7004a0f0c1da862901821de449c8125943e083c31a40398876129c2fa88870e7a1cdc09681250da21b743e0844f08ba00e440486a5841e01ba1fbc7e111950c0621d84a70aaa16fc50f85ff0d4a0fdc39b86ef060217d2352c43b0f1d17be00787e8890f120c243810514cd04ae15e812b110d01062c188b503121bc41e284ec807f24042218041007e17bc352848486eb0dd429e47ab8a9a005423a87f884eb1d4413a87608c4f1d443b5875d10b21d1a2e8c7ab0ef9003e007856480af015c57e44a58ba21292278c11b022e12542788afc8407189c101480790f21daa0edc559100e155a0aac15503b50aae0ab8acd0555101620884050a0d) (ReplayFast.packedGroup 6 0x1e043794499854210e44b68285004a140424b83bd0932227a280c0250f4a0a1c023849089471814281843488cf06942338224891f0ed4235c3bb034a21e4233c0ed0e6110e6418829c87ff16a41fe4111822217842a9437f84fe061455685d9158200640be8082841b0db4247837e812b004404a820d13350fb631482b309c509963eb896081f305041f0847101f2141c3828202847708ec13243758946219a03bc27d0fa22b8c4e38491091a01da157c27d04d61f4423682ef10410a3e302828b0ed2050411c823f0f1e0c6401b8117091a029412a805d0ef5099613e886104aa12341fb871e84770f84302827d10c2142c09c8ab5046a1f842cc83af13bd08d65618264822309f419783ed0fa21f8404185b108d503e614584710282044405640bf890202fc1f086eb08e2050424888750b66072c1ff40bf8c0e10e41578a9b039a0a3c09d805d046a03e405f8036839b2a6c01482870476282402c41cb90be0dd401481cb039a0e1c01b437590be02fc58080c2823b1094519818b0fde016457f40ef8b4e15241ba40a18a92169c29e846b13ba225c49284a901020e1c233811d15fa1244050850101dd103654d828b04b2016402e87be855709f408c848105c1016e2d3854913ba225c48a846b09522494040838715fa069402d82aa87cb1e6c206411984fa120455c829d104e2b8c3f089c7031600dc03f81190b3507d62188475051a005451d839d07ca162a053c4310a8e11d4146801506c615d40fa83670c42016405343cf879e08f42d38565125625fa310cab5154a00da2edc54712fe062c3cf891506ce01fc1d8848d070e14fc2488afd01ea23b21d8c18504fe0ec22aec547156a188446888e9047208fc014803707ca176a289c60502721234231433186be1f6c2e540c18f1203044b64077866201da23bc815064a1b5423b85470faa28b424b89f50aba005c0fa829d138e144c24848158a8e09f41978915048a1e7c1b3807f05391b562a3827d065e0db404e86d48d1f245c34746d5902a1b52433c2b90bed0b4e16989fe815b0504145847101590f4e01983f71426080a012c60504fa009409f83d30b321e3c55c40e1935203844d3456982ba26e42b489cc90830f843028141051611c4281850888271ef413e841290730c2441c850f07a623b241cc46f0caa0c1439d8a8f136d16ee2dd8074906f2184302827d063a178e2b68a2d151e178a3dec46f0caa1d5418244138a0616d21fec3bb082508161fe820509a9175e24d85d6824b0f840924089811207543de45818c56199a07fc0ff14450fbe506858107dd146e030851a8fd32ae448447b3949623243d5c651039e1fe2328c795086a00da31ec4d3121d0fbe315822d07dd183e3d98a8e819f0d941b48ab9019d137e4cf876a8257021409541c98c0a050c0a081c912d90bae09c86050862137c237850c83e30bac0f843f988e20fe22c3c7d70e1e17c42ab84970b0d177e21887aa8b6b0f8421a8225142a0e4c23680850c7a020a20bc0cb0fd103de4ee84a901ed00c640a84170a5e1944018848f01ef205429780370196069424880f70b690c6e4df88b2806b00d42d4831a804f123401344e98e1a13a2219c99911e218d2155c8ed0865022655f82ab0a8a06bc56089250a5e02221eac2410a920f522eec5851139171e3b182a904de14bc25483bb03490f463028a8f0bba177c21583d08ab70f842ad43ef87de171a210c68305ba10842ff43f98c1e1cea123c48107f103ce3ca80f2846f08dc1234805872615aa364c56d0d9228b21eac56d07aa28b23f6c6d90886132c4c187c10b4a083c38c47eb8a9215b451685a714f91ec630289f112d914fe2d384310a8e14fa3d7c4310a8e177229ac7850cce0fc44ba435d86ba14d201cc77315ba00e43b5477188762302364c5a70d91111e22385288e8b12bc3a24763818a23b445e450f87c211bc21885050a0e1244302810c848711bc21885050a1e090c4b6471588761c543f6874a8e770f842334733906e125237bc2250726203a377c39306651ba61f08788826318142d385470862234425e8131047200a43fc813f03061e3c20341f181961e540f887f88a4b16cc0e545198a5e00dc09c831884631494118859083b71df43bc893d0a32076a347c2450a8e0db44d884170d42123c1c3808a8d17255c33ec4c5150113b626586f6863b04e4177831c85070a0c2ec8019107102be145813b00ba02ba206c40d0a960db42478076803b248c27684ef100600744a745af95721f8204fc09f05c32ae406e409f90c607bc170809e893301341434405895210121e0c43d09320f022c8c9690b220b3c34587ae881b103447980f3010e02042cdc3930349101643c84048afb18e451089a28ab7119450a82248a9f24c4291453189962244402860283ef021c0fb40a38a96028a274c86f0dd212ec2c3406b80d6224225ac87b0ab112862f6887c83c719f40f143c98ee6126421e8761025a0f243b884b50dde01343788335098a0e7c35383330a8e0db44bd86a101621d8a234c2d913750fee19f876486230d643ff86150382166c360855a86130f844b3430587c2119210dc21b060a16cc4b6430584360fec188421b86da253410d41e38612078c18243e98d0e0d143a8867b10ce145c28a806c87371dac21d839a855f0e241f4421b92da1e2208ac36d08de))))) (q (q (q (ReplayFast.packedGroup 6 0x175c02087470da219ec0098099134e197c127824d0672013c30a82a10b0a1b0421c818907d60ea2073c26d0da2175a067c75d097e126c2d080cf0b0a160c2ff82b3028a04a444340cf8b46168425f849b0a22236439e87370dfa1a8c47185ff0f6e0a5c073863880271dcc25f849b0a221dac22185d712721b7433d88df007e09341ac8611128e1f8a003c7790a22033c00981650efa28b449e80fd0ea2052c3a488a30e0e1bec38789ab13f616dc2ab855902ba0ce40de8007131a1b0c16784590c05052e0b2893d145a1df416086050ef20a2412085cb0c6222dc151813f0a5e08840a5876b14c21d942a6863f1056082c11283bd050d052e3bc851104d2131400c85b70df21eec38687290aae05ac1cf81fd0ff204d207ec1650582181413e85268027033c30287790a221d7407e8751068a0b74009874902e2052c3b5843b0d52186c0f98707127a09c413b85330a061d1c1ab85bd0ec9052e3bc817105ba052c3be8a2d127a228c3d3870704e209dc37d8747067e04243b2414b85ba181428888410e8e1e74344870b10fe163c0a58765098a06720a5c6050862090c44d87f880271d7407e875105ba0d143bc8511032a004c3be8a2d127a052c3b5862f08761c443e984b50c06155c37c81bf03860704268842d0cc61afc0b0844b0a51052e009893d145a1df414480fd068a1d4406787790a2214041f0814b0eca131400c84eb00920cf42db835506a2110437c87bb0e1a1ca40b9855702d618540fe86c10ff20e9c0c1872282970f84302835f0a0a0ef40a44013851203f41a28751019e181427387790a2216fc281814b0ed610ec3e986a90d621b6c38380130e8e144c0348a8f06160d7c1ab8764802710ec0ca808d00161d941ab8353119a22fc009414b8c0a0a24281850107c204d42518491072607da07ec75d019e1de428885bf04fa0f6c07e877d145a24f40a5874902ea1dac21d83af09a61344187870702de1ca41e5842d12161afc127862f067a1c4422c87ac82eb1d1c27385110f7a0f843b284c509d60cfc41283510df21c043dd870d0d7214743d689190702108a0a5c27d07b61d74120814b0ed610ec0d9414b8a221ef43b284c51112126207ec27d07b6218401286050a0623b420985130622090410140cf8ee6033c25382c101fa1d8c07c878d0fca1daa07ec7790efa28b449e87d513761cfc167871301fa0a9a067c7730ef21d740678751068a05d416e85110eca27bc517861d02960ee42c282b9080105d61bd8174834f21940c841758a221d141dc82dd11c628bc2ff86350c321abc0c8873d0e1219ec0ba83290ff506464b083230c51033e3ae877305fe1de4288825b094e033c3a4877503221dac56e843b021e19ec49c88e3041e1b4436e824f049a0cdc12985ee83231de40678773094e115c0c8877d0faa1cf439f87090e2621240dc419184fa0a4c21c8ab90b56209c4a58217100a0642067c773094e1d743bc80cf0eca27bc51681a7054210e4149c5a9091d033e3b984a705fe1de4288800b0e8e033c3b58add0876043c33d85ff115a0a4c44340cf86f609f43b987790a22115c06782a1095210e41f5842907fe24f43ea85fb0bfa1cf426482cf05be1c2406488350c320c840b586af06b90ab62c7840a82f706844cc40f1849203c2062c9e305520a9c062888280af1ba40928553058e073c02b872d02f507d616381cf0dc2122c156416582ca0b1c0fa40f78a9203da0d4c2e90f0619440d487f900ae14ba01ac60505d20b04144803481cf05742248658801b039c006417f82c605fa1a1c44b0aad0bce2a483e1026a1e545028ab5112e203a044c2c1001e28ac04442a584fa08d2065c0cb0a8e2a2c29b82a506ce125201ac6ed0482146409f88ed00690ba617481d513190b9626782e50bfd0bbe4f2805882cb1fe40b242838ada14fc51641f58ec609bc3d582ac82cb1d8c0b241cd8a8e1e7c17985ce835b15241fc4165892619441c487dc826b0f8411240f98582171a07ac5af09ba1ba42a98111055e0cbc3ea8083092e0852076c47101f20c143fc837302ca04d437540bf8ace015e2d883bb0dc101161f0800b008a0ef443a404595360d2c02286ef017e073407a80ed0baa015a053c54909ea029c47681f482371814120854900160f7c3798a9b085e19fc3a68ab502360952054c05914de02a209ec3f708d50476483813d035a22ec03e87d9023900ce40a855d00660bbc14e859900fe0d0c1b389d4846b16bc2d6837309ba21a4157823501060eb42cc409d8a920274120828280df12ec03740018e160002188ca8f14d506ce28883af09a2134c18787070ffa286c0b581b302b624a43db824f049a1be43868310861f1bec3d1830e875f144444c835b06b20c3c36d870708ba286c38b8602861f1bec38786a90a46155c127824d10a507be54d859908fa2ae402e81ef10c60962147c239047e08843fc828f0d2a0952101c3db004a181411c823f04421fe401484630a260c3c01b83af04060f4c023875a87b72184302814107b6088428583bd0ff22a6c11f876884430fdc2034149953605242e58afb044219a20b4c285002e11bc17587550692141c01183e3153611f40b484b88a0f11bc1758755050a005c1a486050a0a208c4b68ab9129616641a181908a0311c40a083df0de6140408d82fd153610bc3af897c8a03) (ReplayFast.packedGroup 6 0xee431c87850cca02ac2e189f4815716142ee8a0f057a1cf425286fd049205843dc409b851a11c4218854d06c6005427a839d01360d94476883f05de02aa048c0eb10121d4203ac77902ca13c202fc4bf017628c2027c773000e1d8405d877d127a28c4319880b097613144ae875080270f5c05d8ae08003001c3b0875d05aa004c3b5899f002600043a4800700bd004e0008749000e1d84027874704f21de4505801309ce1d7416a82b508ae01d43a8845504ce1a1434387d70d221a7c33788c305a611fc4cd4075809e1d1c3bc80070ec200043a487910eba0b5415a85110e8a02444d4840312061d0c2d084cf0c4601d2048c779000e1d843ae8777002600043a4804f08ae1d1c13c8a0b09ce0b5415a851110721314033856d0b6a125c20180b51205019e2e18a06809f00043a4801309ce1d740038761011a013c020876b0dc6017e3b5843b0ef214443a2876114161d743bb855500be100c481866f0b42134c39e873f0e6e1864317874f0d86093c3ff878707560ce4195405f8ef214443a2876b14161e44258862b1206134c2688784809f1d843bc874914160b5415a875104e6115440586850d0e1684348869f01aa230a020c281005900063ae80070ec21de428880010e8e013c3a8804100be1daa020c0070002013c13a87510ec21d743bb87790e8e010400984e705aa0ad422b82f700ce0ee40488497080602d632485a102421352048c3e1026a124450a8a3480cf10c4287854d0169013e3bc80070002010400987610eba1ddc027876b120612ec04884c5003211e403384970cde2004438406784fe10d41128491072604344e3810100ce247c01b40918862153404880b58ff2100c2c4823d10e5024613f8435044a12441c989c700ce00dc0c0826a80cf09fc0898147070d013e13f80010ef2001c020801309ce1d843ae877708ae20e400c817d009e019c3fc84030b12059c11e858f0b42168c0d8885f09aa060406480fb05f1019e41c83e1026a16d42488393018623b2027c0070c161d82020c7610eba0ad428884a5093e10f44d4824f049a100c481873d0b42168c26786d103a1000600980070ec21d7416a82b50ef21444020876b087600041a287d30e6a18bc39b84d309a21a4c5038a0f053213ec2ee82090f09000621d808d032a144412d82ed0eca0d5c3a289391206134c000824d03d2013c13287068003144432b80010615013e28881e70f9207a2020c01309ce001c3b0875d056a1de4288845701d611c43a88345094a0f8402083b905ee013c24b84030cde168439b84d50c4a0414461404f88e2156a020c4310a9a0d8c00a839d065a00d641f882d0449004e00387610eba02ec3bb40078ef2001c0098605008200d43a4804f0ed6132c048877d127a02d43a380670ea2228c36f8962816b0b04145814114ed02463b584cb093e1e643b2860500ce1d440488747043e258a048c2e908620b04302828b0722050c28c80230822102400687a90e61019e160827d05ce0c543e78abf062e0c6443180470625013e003843d093e1de40098041006a019c0278a2d007d013e2a884c50eca10f424f87790e92139c28885bf01221d440598747007e026437f865f0b06092c02786d281670b043d882e90c0a0a2c27b842b0a31024613e82c9025623b41e84067887a1de43a482c10522144421882eb039211bc00b80670efa28b449e80910ea2228c30d870704921bec38789450b6e156419a8339072a174c1b48677038a00da048c27d02d1019e23782eb08620b0430282e90f62090c01b850d00460da409f802907c60d2201ac2c10c0a1de401a88b7145a24f4167852f093e10f401f8269077d010600980070ef214443ae849f087a01043a480b30ed6132c3cc8765019e019c04883450fa6080431786f90b42168c3738945109613644bd40678ed6132c3bc843d093e14443a384b700ce22641ad8109016a195c276870b0a3a018a084c2df0c01019e3bc876b0996127c25b843d0a2216842d180b50c5e1964276874b0dce1be4033834112f6251426b40b58996127c127824d00c61e1c44880b507661b6a048c4310c0a0e440488142819f1de421e849f0a221df451681db127a15dc127824d0df21cdc4a285b706ea2612048c60f04fa181406788ed012207ec02e8ab904b210243fa40cf84fa07bc1ec8562816701043a48007087a1d7400987790a2202cc3a8834505ba05c435481f30d0a09c413b82630e8e0184084801b015902ce3bc8749087a127c27385110b7e09f40b482850eca13143a380990dfe197c421824f0da6160c027c6b70ad10106003843d093e1d7400986050ef21444144824100821dac2658799009e1d9441b831d06be163c54784b70efa076c2bb824f049a1b3439b86150ede17dc1ba82b70c59010621e849f0c0a01041a2804f097602641af863f0a0a0f9c0a440998ea61d92027c43d0a220d1433d86e7093e1d74100897b0b1e16842d180b3016a0d7c3c287650bba1ed2020c2410512181441b831d054205dc01fc8430ec9004e00382ff0ee6004c14882c107821b3439b885d10ca16140704013800e1dcc24d84bf1462155417f87790a221d7439a888f01ce1d940098749009e0234020876b043e24e4497803f11c61a92027c773097e1d1c06785fa808320643f4401385fe1dcc0738765087a12fc24d85110016)) (q (ReplayFast.packedGroup 6 0x1d441eb86cf04ea10cc2cf81e2807f1dcc253876b15ba2a7c01c4031804a1d8405d87730efa00040c384c50c65009600085bf004a1d4401884e7007e1dac020874700d2013c3b284c50032016c3a4807102ca1b243be8957058a0cfc33e84af0df21c0436c86b9088a21444e640718ea209dc0088093087616fc3ae834505ba1d5c4f686850d12262c37d87c30d6e1b140ee89cc80b718140008549051209040248a3b0bca1fe42898ab4809f01043a3803f0ed610ec01880250ea200040988957009e1d2400b82770aba07c43ae834510a9013e01880010262010401f833106be18fc1658ab51066144a020c03f0ed600c4302802500020a2c08d804100360a3c3b482c1059a2a6c1a2842f077a095424685e306221a2a020c28b0862050c2de875f044100fe018800101821d9401f874700821d2400880250ea209dc26284e70b7e013c3be8a2d12ae0cfc3a287010c961ae407f8919139a0fc421986c4809f01043a48001007e03043b283e109ce169c0d4846707760e4c1c48a9b008612443fc823f0b1214945048ae5006e13fc040873a80871d443ae82dd068a1d1c008827708ae02c4043846d069a254c35986b10d761a44341864d053e03fc4cd8207146d010600080c1007e00641f086050a920a2412080491476179c2f287f9156a04e42e6403f87c21814145814108e213dc284842f0ff22a6c11f83dc80630bfc3b984a70062131401f876b15ba21c4368810e807f00c401f847b0e8e1dcc3b284c5094e00943a880410e9209dc319877d01f21d741a282dd08421f3437c86cd0e6e147c32281a7087e11040ae860c808300c401f8019098a1dcc0008549051209041ea805b037621744ab815b122100fe3b98031098a129c012875105fe023401f87710ed500fe145808d006213143b98001007e006c319877d0b4e01042a28ac10086013c057813b08c20292027c0010b4e23b439885650712218c20640438002169c02e825700b21cc40ac83890819010600085a7051600940ab856b0aca0e2447685891536017450c8258807f115c3b98031094e00943a882ff000206541ea805b10ba1df44ab80f70e7a1d043ae83450d0e1bd416e878b14b62394491899908821a3413d807080631dcc25380250ea20bfc01f874700621dac56e89630dba043a018c025007e1d1c00085470ee6129c3a889170faa1cf434380410e9209dc02180310eb9010e000888f0a362282020c02500021d441b6854701ee1d7442b878a807f00042a38773094e1d4417f808d0516002c3c9876b15ba10ec08783790dba21ac22d804d069a00cc16082590a86054c0c94033901a1d42012c00104fa00fc30280fd004a08d443083db0ed62af40048203002e0c741888033058a125c11d403f80021dcc253803f098a0104319877d023215b4117885c808300fc262877304fa000455e86330efa0aac476809f00ba0b3412c403f8ee6129c0008477064a1cf43a087470dea00fc3b58add14c900fe000809d0d1d004e000827f05f5001e302828b028202b4030807b04c620ec34282390fae270c18f400590ba17f439f82cf0e2622ba000c7790a22001c3b080010522004c3b58041099628c42aa803f0e921e4450587451302127c3b584cb08861de440481a1133e205c31c85c50d7e1cf439b862f0d4625ec241804307520014128403f80261dac0208983000e004c3b580410996127c518855508861d843bc85110b1e16842d1804f0e8e068425b86190d861d141d4899f0586161401f404f80261dac02084cb0ef2127c3cc8765000e1d8451880bb0002177c27a88ed063501063bc800700261d8400080410efa24f43b581a11272013c2348784809f24e4516877d0a221afc02780530faa1cf439f86d10e260d0c4384053895e1222027ca2d0efa1d8428889cb05761cfc2e8871303c2155c46b8459088d01060b280ba8027000414880070ec21de4288845700821d1c02780130e921e445058279093e1d1402982d700e9014e288843d093e26043a2827914161e440298075878e158431440538f22144416d85c50f0a18e439e87430c561ab436887090cf60af4093805301ca227c021816d04a100fe16d849f087a17143c2873d0e6e177436886a300a6114c18184828027013c00980410002001c3bc81950e8e1d84288803f00be1d4413a83d71012133c26687f3093e0f1c21e86390f0a177405589f480bf11bc13f865511ea05da01fc49f087a14443b284c5007e026432f86ff0b0a160c368814d0e7a283c1c5404f8026139c22b8001000e1d843bc851107c2059403a877d145a24f416d82d90b0e1c1c05e88d68027001c3b0877300be001c3b080130e921de450587910ee602ec3bc877d10b624f4516877d0ef2144402787d514621cf439f84c70dfa1c4c3c285b70aae1afc225404f895a12ac3158785098e235a009c0070ec21dcc02f80070ec2004c00080070ec201043a38773025a1de428885bf04fe23d425480bb094e1df4516893d0faa28c442485fd0b0e1cfc26482d90de21c4c2798557078a200a020c0070ec21de402780910e921e44505809b00821d4440585a1093e10f428887451012133c31c87850c56283c055c8b10e79026e0278001000e0c241eb80748123013c00080070ec21de40ca80eb0ea20f5c03a8091099e1334055809b09e102ae2888765098a) (q (ReplayFast.packedGroup 6 0x1314018802b004900c651680bb09ce160c009849f0b7e1d1c13c80110cbe031c36985dd0d6e273a015c281084a10dc08e40218042004c24f85f10e7a00ac018876480571b44015877d0dfa008419f4031893e17c439e86dd04fa0004018876b11c214c41a6858f0e5d00c613e8001048a16ba015c013093e000440a8027898a197a010c001145a205426285730026127c29685bf004200963b588710fda1b32010c001145a20542628765093a1d242d385830b0a15cc2b6827d05fe004c24f843d0a5a16fc15285af01121dcc1f5875d04da12fc36686d30f861b4422684190d461adc37885dd05661af43238601090613bc32e802b075204bc1938952802700943b08031006a1d1c010876b00261d441eb827500d2009c3b284c5007a1df4516808700821d24037833e808310ec000854900aa014a01ec7650ed6139c0b2804f00e21d22013c0210ed600d43a380130ea201a401282750ec2000421d80310a8e009c01e875d02ca1df4020805587ae1d4439e86870dba098422f82ad0d9d014e3b0804180ea016a01ec7390ead009e01884310002151c012856d145a0a0c0b283ce802700843b580350e8e00c427380250ec216fc0098749004e1df4516803d0eca13141628011067e12bc38087a10d721cfc1c189cb00a61b1a01ec0270efa00d43a380250ec20084009874904f21dac0d080550682010401e873d0e861b4431180df0bfa08a4409403d804a1d84000803500421dac3a381a10062004c3a48279004e00f43ae84310a8e015419a830106d617041b38a2d0be60ac415484e10e6501060128031006a008400984310002151c02a833506020d3419c802712ae28b43be876b08761d1c3b082d900821cf439f87370dba19ec38987c108b6117c2fc806302a2156202ac0250ec200d4010876b0e8e10ec0d080130e9209e4013877d00aa138c02d873d0e861b4431180df0ede08a4314405b9396283c1cc862880ab009c4ab8a2d004a008400987490ec21dac21d81a105b2010439e87370dfa1b443e0852910e21e140af805280830b3c0128761000200d4010876b0e8e0684009874904f2009c01e875d145a1df44e585f30732171415883eb0e5a0aa427088630196063401b403d8efa10ec25982d511261cf439f87430b3a1b440f5862301be1dbc1f64027806a1d1c012876100620084009874904f21dac00081650bb61d743b284c5056a004404980270ada23b450380670a76034c39e85150dfa1b440ee89d6804f1d9400085a70ac612044b780270081008600080350e8e00c427380250ec2115c3748765098a00843a883d704ea01543a4803d0efa28b419f87010e06192c33886cf012a202201ec7490ea20004374876507c2115c3a384e702ca1d7415a803d00b501560128035004209d41eb875100620004374801908ae1d1c27387610a9201543be8a2d00b61d7417984970ff21f542fe8167047a1cf42cf81b50d0e266c0b5838480b70b440ec89031126041410240558002059417a80a0804300c400086e9098a1d941f080350e8e139c01287610b7e01043be8a2d12ae01543a4827900220cfc3a287010f42192c35c873f126e27344e5802080ab00045568aaf09b6021410e85c08083139c000849d02ca1d243ae8279056a0b5401e8a0700ce14ec39e87430bd2057c368862306761f9c2dd403d84f200042d3846707120eec2df856d0b0615940e58491092e17d41e3873d0bba1ad44e74035806200943b080010a5a16fc04680350ed610ec02084c5007a1d441eb80550aaa169c0b2804f0eba1d24139805b037a15942b682d11206224c08284d104121c6202dc7610eba0ad41a287510dca0a6411386930fce0fa202ac3d70ea210ec3b0877d12ae021c25784b100b6272c39e86d10cf6114412580750c82015202dc0750c51013e3a8876b000214b42df855502ca1d741a282b5009e15b41688a071206224c082873709a21c6431282090531013e00085a70a9203bc11b8220807b00d43b580410eca131421d808d006200943b0804f0efa28b44ab82c5067e0cf43a2813309621e8401e80550e7e190c4e58616809f000414085a7093a059409e801b01ba086403c813701a21d9c13588ed0316217c02c4041806a1dac21d8031004a1d8400080a7050601043a883d7009e1df44ab805b0102021e4ab877d08761f542fe88090e7a167c2ce84d3103d02061398749086200042a3876b0876125c25784b101021e5419a833906020dac01b81ff07ae1d443b087e7034201d431c86290ba625ac4e5408180de148a03ac76102f61b3a037c3d70ed61d8438186230d9e1f9c0d082290b3e014c3c2405b92ae1d741a2896b0965013e00080a708ea10c43b081650a7e1d74476806f12050106000854708ea0a040e6832f0f3e1d7409b80a911260d9c42b4035806200943b08001030e0c240d68471098a1d441eb82730e920c1439d834d06e60dc403d830d0b261bac29c80350efa28b44ab87250e8a1c0438187a10df6188c39f87cd0452283c3ea85ed0c5a125c2e98135073e18ea01ac001156a059458081d305ea088a018c0250ec21dcc05d84a70efa28b43ea873d0dfa0fec3b98001004a1d8405d84a70faa1d0437a803f00621d1c09684f3082a220426384bb02461d0c311877d0a8e0db40208017105e00d41cb40418ec200042df81950762) (ReplayFast.packedGroup 6 0xdc0d2839300fd004600380110ed610ec2bd877315ba129c42e810f0e6e1d0436886dd0f821bd4227892f0b4a13bc0478072802b001c006857b00061d24374836d0ee6217439e8687002a1d44447825d119e09dc2398746802b0034000827d055616bc1c683b510f1000e0038013032a155400a801900421d4421e849f13ea1cf439f87370dfa1b4439086a3141a0b940118765098a2484007853508a6145c33186bf0a9e058400f80028047003400a801900421d440118761142e26243b981150ed5008e006801313ea1cf436e873700421d44160800b07821d1c3b980a30d3a1daa010c00d155e061401082cf035e137a00cc007002a004c2aa875d087a127c4fa873d0e6e189400c8751068a0b7402584c1141a1e2c447874f05ca1f9c33380b70cea230c14f82b7038d0066003800d0eda1a6a00ac007001a00543b2801901d21dcc0d4801d00420f5c2fe800d000e03a43b9817f0b1e008c3b583e1024a07d437b4023801a001c0bf88a7092e1f2c37b4021801a1704557401d817e003200cc007002a1d94009875d00321d441a280e90f16165c2ca801d00421d8448182d1020a1352010c00d0002001c144876501d21dcc26280130b2e165400e876b07c201143a380210dfa1b44490852302b617a44528451092e013443a8a9b04b1008600382dd002606542aa86930e7a15fc0c88961064617cc20e888f0ce6079403281050df20a7c341814f038d007600380110b2a165c0098195087619f400b85150a2e1bf434386dd00da117413184d30af90066003800d002a1d945568aaf022e03a455b877300320dfc1e64019801a02fc27c4015801a1db400c83d70bfa003400380110eda00641eb801d0ec20f943b58751032a165c2ca80210d0e1b7400a839b0e8e09d401780690e5603c41304015801a1db40bf876107ca1d442a58015051a008c3a086f5101200fc25d84750dee0ef43fc80c5036e187c53d4023801a004c42e85f10ee6125c0794021800e1cf450789cb0afe22fc2c0401d800e003400080190ec21db41f2876b0ea2152c3ae83450d020ad444989030e7a1cdc2c78add0d0e189439582990e8e06f400a828d09ea15ac40287970aca15d41c480590fe2163200cc00d0eda0f943b587510026002c3a38069003206a43b989c110b90066006876d0ea20f9400581950eba0d143c580070ed610ec3a380690b2e165400b86870dba19ec131839b0f8e084a00bc0070e7a22fc20e40138af6001a008c52d0019003e00384c5093e27da006c00115e5001e3bf8001800e1d840108751002600044c4876a8003001c01083d70026127c000800d0be217f439e858f126a1b44013400d8002001c01083d7001a1d843a88013093e14b42df856d145a15cc2c285830b4e245c40484c5099a133c32f86cd0da21a0c351873d0bfa19bc2fa8a0f0e321d74158862903fe003c327856305520e7c0fc84870dd609d4473400d800e1d8401087510026285c3b94007803a0084008876b000e1d44009849f087a132c0068765098a197c1c786cd0da20d3c36c86a30e7a201c48e806b090a17dc3a3806105620364145814100320f743b38749047e013402e87c500520f0c4eb400d802600443b584cb003a00843a8849f087a0004006895700461d1c313896300d2216416086db09da0cc43e186a71356005c4d384a1090a157406b86530171008e0068957003a10c40008547002600443b584cb0c0a008424f828b0b7a11d4011875f0e2a20cc1a2829b05821462006c0010a8e004c008876b0996007430280210ea2127c21e85a706be23443a48239004a1d1c4b1836f0db61d74353800d090a063c0588a8b0a5e1e32012c6050002169c2a384bd0516050c2a08598803b004456e877300421dac00382ff0ea2004c24f843d0b7e267c073821f116a041c17189630de20072008c013093e000401280c1098a197c36987a1000e1d94368873d0bee0ac400c87490a46145441e852b02be0cfc3be86d70c9a1adc36686a30d06115c17f80210ea210f4296802b0e8e09dc0088953012e0d341f9854506c205ac3558a370d2e0afa015c0010182006400d860505160f740a080ad016608e418c807b05f9006630280010a920a2412086f30dda006409c8049156a1792012c00700261dcc012802b0ec900963b9800700421d44009849f087a000448b877d12ae0fd425f88d504960924161859f0b3a0e944728786800f000451685a70ada0bfc01286050f5e131401087510026127c21e80070ed6132c32f86d10199001e0008a2d0b4e15b417f80250c0a1ebc3b287eb0e92131401085830ea2004c24f843d01121d741a280070e8e09dc008865f0e96147c36885210cd61a1439e80cd033e265c3c5840f0321001e516800105fe00943f585a70ada02243ae86050f5e006c0108751002602b4003807b02d606bc5808758804b008451685830b0a15cc3a88013093e10f4000852d0b7e1dcc25f80e7019a1d9436889170ed600cc3f682910e6e0382010c013004a0084262849f0be2211c39e402b93ea20041364021804a0084009802b0ed600041d885470ec2127c2f8873d0e821b4436e86f510e20cd401f84310e4e0c02015c02100020ec42a38013124e21b41b687470d420f2425d8579105e020a012c0210ec2004c24f80010a5a16fc5168573093a02ec3a482830eca)))) (q (q (ReplayFast.packedGroup 5 0x1f7c31e8969083a1cf439f867b0e260a542ac400f8006004c000800d000e002413e82ff12ae13942d783b506e60abc232807d001e1d9423d84c5109a1d144fb86f90f421bec258870d0e7e1c742ac80f5064615c40e081950459003e001800d0002001c004827d0b5e0ed4157807d0e8e1394374877303be22342538885024500263be8003800e000c007881b0ec9000e000800d000e003c3b2800900061d2400881a90ec2015c00b876b059e229c24b801d0b8209cc32888110562006a008c007001e22e43b2400f800e003400780110ee6040c25d84cb0f121daa008c015000d003e003800900061d2400787610022005c167801904e62044158801b044206ac0e781d70ff21bda00dc00d0b660034000866103aa09bc402856b092a0e2427e858c8033003417885c104420dac2d8842707f9005e006800700061d2411587b30b1e2adc20b871a8023003400380030e92003c3b0822b001215ec3b9885d0e7a1cfc3a087430cda1c8437a862310ee22a401f858f0b2e24cc0b5801107ae09cc0cd80e280230034000836d041a2534123838d0809003e0068001000e00242bd82ff03520ba43c18773071a129c42e84050e7a1d043b58add0da21b7437a843b0b4a083c2fd844f124613bc31a84c301b6196c0bc4009800e15ec00187490aaa1d740048765098a004421e849f13ea003c39e87370bd6145428b810312ca1bf43688625099a133c1bb892108a618d40178787007601443148679083625dc2fc829e8023000400380090eca03a43b980030aa613143ae857b0e9200443b588a70fbe259424b84af0962005c00c8761056a21144814017800e1d74001857b0e9225943b287df0ea20d1416e80170cfa1bf434385150a2e24840368263032e097a00cc00d04fa02fc55c82e100ed0046003876501d21dcc001875d0e9200443b082d5056a2044138827304f200b43a3401180020034003876501d21dcc1f080030aa6006c262874902220d1c00880430922125c5394011801a00042388141051603b41084009800e0044004801910521daa00cc00d002200243ae80190ea2012c447888b0ee50066006800704361dcc00ac4bf020500460008007001a1d742bd80030e921d8430482d50d020ad4115873f0e862044390862304e609e445483070e8e105408f89270072240c23a855e80130dec3ae80150ed600243a883450022139c00382dd000615ec3a48965087622fc3ef8635083a005c362873f0e6e1bf4343867b0e421d3c28a806d04c6097c0cc81970b9214ac1a0841e80231dac01987728013001c006875d12ca0bfc12d827d002202fc55c82e1053a2b8c00489c70442) (ReplayFast.packedGroup 4 0x152c160889504b2088402381a50f1a022c1db852e802b000c00680010026002400380110eba0b042728957000a1dcc3748765098a21344fb86f9092e13a2008c0070012003c4898750801f00040018013001a001c004800f09ca00443b08015002e2abc16789f5133e1cf43b586fd109a18043b284bf00be1dca00bc0030002002400384e50e9208ac2b789690e361c7416c82db05760af438783a313cd005600180010012001c008876112ae139400a876b002e1d2411589690e8a1c6c43782d902160aec15e84d10c6d005e0018001001a139400b40158002000c00680110ec2139400a8749002f213c55740158002000c0068007001213942b7837d0e3a13143eb86e9111a1dca008c0010006004c0038009001a255c00784e504fa2a4c3fb818b0022127c4fa89f70e7e0cd438989e7138a0e7c3b58333010500460068003000209f40078a9303160b9c16482c113a61f3c55f852703da218c24a8607135a252412c400f8002000c3ae84e50466000c004800d0002004c003875d001e00444ab84e504fa16bc1f5843d093e27d439e873f0e6e1bf43898577109a15644f384cf097e07040df83a10746186415c86cb083e184a008c009000e27143b5400f800600043ae84e512ae004400782328023000400180070012004c272876b0876)) (q (ReplayFast.packedGroup 2 0x8c40af800b0e7e1c4c2c8400b8012000c00088ab15ea12c434c40058006004c0008009000e00543b580110eba0b0400784e512ae00143b982ff0ea206540058765109a229c3a287a10df612c439f871d07dd002e006800100060b04005816702c605543fc8495042a0d9c2dc81a28017003400182890016) (q (ReplayFast.packedGroup 1 0x13942fd84cd0ea217f417184cf0c7227d439f871312ae279c40e83f4800b000c000800f09ca1b3c00180130012001c008875d12ae0bfc00287490e8a) (ReplayFast.packedGroup 0 0x8003000e004c0048005001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473926 : (runProg 6 (evenMask 217) (s2473926,get4 s2473926 0) p2473926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h42 h44 h50 h52 h58 h59 h61 h63 h64 h90 h122 h127 h188 h191
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2473926 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1113 7),(R u71 Z1991 71),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z513,(R u90 Z1404 90),Z2289,Z3557⟩,⟨(R u7 Z695 7),Z1590,Z2474,Z3782⟩,⟨Z929,(R (R Z1824 u44 44) u52 52),(R u62 Z2768 62),Z929⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u71 Z1156 71),(R Z2034 u8 8),Z3337⟩,⟨Z566,Z1457,(R u42 Z2336 42),Z3619⟩,⟨Z745,Z1640,(R u50 Z2548 50),Z3829⟩,⟨Z978,Z1860,(R u63 Z2823 63),Z978⟩⟩,⟨⟨(R u1 Z382 1),Z1207,(R u57 (R u42 Z2074 42) 57),Z3412⟩,⟨Z612,(R u90 Z1508 90),Z2387,Z3665⟩,⟨Z784,(R u50 (R u42 Z1710 42) 50),(R Z2643 u113 113),Z3878⟩,⟨Z1019,(R Z1901 u69 69),Z2862,Z1019⟩⟩,⟨⟨Z474,(R Z1347 u59 59),Z2205,Z3488⟩,⟨(R u6 Z650 6),(R u63 Z1550 63),Z2419,Z3722⟩,⟨(R (R Z866 u2 2) u26 26),(R Z1772 u3 3),Z2736,(R (R Z4099 u60 60) u124 124)⟩,⟨(R u6 Z1063 6),(R u70 Z1947 70),Z2908,(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1126 7),(R u71 Z1999 71),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨(R Z522 u67 67),(R u90 Z1412 90),Z2306,Z3577⟩,⟨(R u7 Z704 7),(R Z1612 u64 64),Z2484,Z3787⟩,⟨Z937,Z1833,Z2783,Z937⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1174,Z2043,Z3372⟩,⟨Z576,(R (R Z1477 u89 89) u125 125),(R u42 Z2342 42),Z3629⟩,⟨Z752,(R u1 Z1655 1),(R (R u50 Z2566 50) u58 58),Z3837⟩,⟨Z987,(R Z1875 u5 5),Z2835,Z987⟩⟩,⟨⟨(R u65 Z405 65),(R u57 Z1231 57),(R u57 Z2081 57),Z3433⟩,⟨Z619,(R u90 Z1513 90),(R u63 Z2392 63),Z3691⟩,⟨(R u1 Z795 1),(R (R (R Z1744 u66 66) u106 106) u114 114),Z2680,(R (R Z4045 u60 60) u124 124)⟩,⟨Z1032,(R u6 Z1915 6),(R (R Z2885 u52 52) u64 64),Z1032⟩⟩,⟨⟨Z484,(R (R Z1371 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),Z3505⟩,⟨(R u70 Z664 70),Z1562,Z2437,Z3739⟩,⟨(R (R Z894 u66 66) u114 114),Z1777,(R (R Z2751 u113 113) u125 125),Z4124⟩,⟨(R u6 Z1077 6),Z1952,(R u57 Z2926 57),(R u6 Z1077 6)⟩⟩⟩,⟨⟨⟨Z161,(R u71 Z1139 71),(R u71 Z2004 71),Z3319⟩,⟨(R Z550 u44 44),Z1428,(R (R Z2325 u105 105) u125 125),Z3591⟩,⟨(R u71 Z723 71),Z1629,(R u57 (R u50 Z2490 50) 57),Z3805⟩,⟨(R Z947 u67 67),Z1842,(R u63 Z2808 63),(R Z947 u67 67)⟩⟩,⟨⟨(R u71 Z311 71),Z1191,Z2054,Z3378⟩,⟨Z580,Z1481,(R u62 (R u42 Z2348 42) 62),Z3652⟩,⟨(R Z761 u8 8),(R u65 Z1679 65),(R (R Z2616 u52 52) u59 59),Z3861⟩,⟨Z998,Z1881,Z2844,Z998⟩⟩,⟨⟨(R u42 Z428 42),(R Z1237 u26 26),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3443⟩,⟨(R Z630 u69 69),Z1535,(R u63 Z2399 63),Z3710⟩,⟨(R u1 Z809 1),Z1749,(R (R Z2697 u114 114) u124 124),(R (R Z4074 u60 60) u124 124)⟩,⟨Z1041,(R u6 Z1923 6),Z2890,Z1041⟩⟩,⟨⟨(R Z496 u3 3),Z1375,Z2256,Z3515⟩,⟨(R u70 Z673 70),Z1571,(R Z2459 u64 64),Z3759⟩,⟨Z907,Z1786,(R u62 Z2755 62),(R (R Z4137 u60 60) u124 124)⟩,⟨(R u70 Z1091 70),(R u7 Z1968 7),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u71 Z1150 71),Z2022,Z3328⟩,⟨Z554,(R Z1450 u61 61),(R u42 Z2330 42),Z3602⟩,⟨(R u71 Z730 71),Z1636,(R u57 Z2499 57),Z3824⟩,⟨Z956,Z1849,(R u63 Z2817 63),Z956⟩⟩,⟨⟨(R u1 Z370 1),Z1198,(R Z2062 u72 72),Z3385⟩,⟨(R Z601 u5 5),(R u62 Z1491 62),(R (R Z2381 u106 106) u126 126),Z3658⟩,⟨Z775,(R u50 (R u42 Z1701 42) 50),Z2630,Z3874⟩,⟨Z1002,Z1890,(R Z2856 u127 127),Z1002⟩⟩,⟨⟨(R u90 Z450 90),(R u90 (R Z1316 u89 89) 90),Z2181,Z3458⟩,⟨(R u6 Z641 6),(R u63 Z1543 63),Z2410,Z3716⟩,⟨(R (R Z840 u89 89) u113 113),Z1760,(R Z2722 u61 61),Z4085⟩,⟨(R Z1051 u69 69),(R u70 Z1940 70),Z2902,(R Z1051 u69 69)⟩⟩,⟨⟨Z506,Z1392,(R (R Z2273 u106 106) u124 124),Z3524⟩,⟨Z682,(R Z1584 u127 127),Z2469,Z3775⟩,⟨(R Z921 u3 3),(R Z1798 u67 67),(R u62 Z2761 62),(R (R Z4155 u60 60) u124 124)⟩,⟨(R u70 Z1102 70),(R u7 Z1976 7),(R u63 Z3231 63),(R u70 Z1102 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u7 Z1118 7),(R u71 Z1993 71),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨Z516,Z1406,(R Z2297 u61 61),Z3572⟩,⟨(R u7 Z700 7),(R Z1609 u64 64),Z2476,Z3783⟩,⟨Z931,(R (R Z1825 u44 44) u52 52),(R u62 (R u50 Z2770 50) 62),Z931⟩⟩,⟨⟨(R u70 Z277 70),Z1158,(R Z2035 u8 8),Z3339⟩,⟨Z568,Z1462,(R u62 Z2339 62),Z3620⟩,⟨Z746,(R u1 Z1644 1),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3830⟩,⟨Z981,Z1866,(R u63 Z2824 63),Z981⟩⟩,⟨⟨(R u1 Z385 1),(R Z1210 u72 72),(R u57 Z2076 57),Z3417⟩,⟨Z613,Z1509,(R u63 Z2388 63),Z3670⟩,⟨(R Z786 u72 72),Z1720,(R (R Z2644 u113 113) u123 123),Z3879⟩,⟨Z1022,Z1905,(R (R Z2880 u52 52) u64 64),Z1022⟩⟩,⟨⟨Z478,(R Z1348 u59 59),Z2214,Z3489⟩,⟨(R u6 Z653 6),(R u63 Z1552 63),Z2421,Z3733⟩,⟨(R u90 Z873 90),Z1773,(R (R Z2747 u113 113) u125 125),Z4104⟩,⟨(R u6 Z1071 6),(R u70 Z1949 70),Z2909,(R u6 Z1071 6)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1127 7),(R u71 Z2000 71),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨(R Z526 u67 67),(R u90 Z1413 90),Z2311,Z3578⟩,⟨(R u7 Z706 7),Z1616,Z2485,Z3789⟩,⟨Z939,Z1837,(R (R Z2804 u114 114) u126 126),Z939⟩⟩,⟨⟨(R u7 Z295 7),Z1181,Z2045,Z3373⟩,⟨Z577,(R Z1478 u125 125),(R u62 Z2343 62),Z3644⟩,⟨Z755,Z1661,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3839⟩,⟨Z989,(R Z1876 u5 5),Z2836,Z989⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u57 Z1232 57),(R u57 Z2083 57),Z3437⟩,⟨Z622,(R u90 Z1518 90),(R u63 Z2394 63),Z3696⟩,⟨(R u1 Z798 1),(R (R (R Z1745 u66 66) u106 106) u114 114),Z2683,Z4063⟩,⟨Z1034,(R u6 Z1918 6),Z2886,Z1034⟩⟩,⟨⟨Z490,(R (R Z1372 u89 89) u123 123),(R Z2221 u123 123),Z3509⟩,⟨(R u70 Z667 70),Z1563,Z2444,Z3756⟩,⟨Z898,Z1778,(R (R Z2752 u113 113) u125 125),(R (R Z4129 u60 60) u124 124)⟩,⟨Z1079,Z1958,(R u57 Z2927 57),Z1079⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u71 Z1142 71),Z2005,Z3320⟩,⟨(R Z551 u44 44),Z1429,(R (R Z2327 u105 105) u125 125),Z3593⟩,⟨(R u71 Z726 71),Z1630,(R u57 (R u50 Z2493 50) 57),Z3806⟩,⟨(R Z950 u67 67),Z1846,(R u63 Z2811 63),(R Z950 u67 67)⟩⟩,⟨⟨(R u71 Z312 71),Z1193,(R Z2059 u72 72),Z3380⟩,⟨Z590,Z1483,Z2357,Z3653⟩,⟨Z766,(R (R Z1687 u105 105) u113 113),(R (R Z2618 u52 52) u59 59),Z3866⟩,⟨Z999,Z1884,Z2845,Z999⟩⟩,⟨⟨(R u42 Z434 42),(R u90 Z1312 90),(R (R u42 Z2142 42) u58 58),Z3445⟩,⟨Z633,Z1537,(R u63 Z2401 63),Z3712⟩,⟨(R u65 Z821 65),Z1751,(R (R Z2699 u114 114) u124 124),Z4077⟩,⟨Z1043,(R u6 Z1924 6),Z2896,Z1043⟩⟩,⟨⟨Z501,Z1380,Z2258,Z3517⟩,⟨(R u70 Z674 70),Z1572,(R (R Z2461 u44 44) u64 64),Z3760⟩,⟨Z913,Z1789,(R u62 (R u50 Z2758 50) 62),(R (R Z4144 u60 60) u124 124)⟩,⟨(R u70 Z1093 70),(R u7 Z1971 7),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u71 Z1152 71),Z2023,Z3331⟩,⟨Z557,(R Z1451 u61 61),(R u62 Z2332 62),Z3613⟩,⟨(R u71 Z732 71),Z1637,(R u57 Z2502 57),Z3826⟩,⟨(R Z973 u52 52),Z1850,Z2819,(R Z973 u52 52)⟩⟩,⟨⟨(R u1 Z373 1),Z1200,(R u57 (R u42 Z2067 42) 57),Z3386⟩,⟨(R Z602 u5 5),(R u62 Z1496 62),Z2382,Z3660⟩,⟨Z777,(R u42 Z1704 42),Z2639,Z3875⟩,⟨Z1003,Z1892,(R Z2857 u127 127),Z1003⟩⟩,⟨⟨(R u90 Z453 90),Z1322,(R (R Z2191 u44 44) u59 59),Z3469⟩,⟨(R u6 Z644 6),(R u63 Z1544 63),Z2412,Z3718⟩,⟨Z845,Z1763,(R Z2726 u61 61),Z4086⟩,⟨(R Z1053 u69 69),(R u70 Z1941 70),Z2903,(R Z1053 u69 69)⟩⟩,⟨⟨Z507,(R (R Z1401 u26 26) u60 60),(R (R Z2275 u106 106) u124 124),Z3531⟩,⟨Z686,(R Z1585 u127 127),Z2470,Z3776⟩,⟨Z925,Z1799,(R u62 (R u50 Z2764 50) 62),Z4158⟩,⟨(R u70 Z1103 70),(R u7 Z1977 7),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z1103 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u7 Z1120 7),(R u71 Z1994 71),Z3310⟩,⟨Z519,Z1407,(R Z2299 u61 61),Z3574⟩,⟨(R u7 Z701 7),(R Z1610 u64 64),Z2482,Z3784⟩,⟨Z933,Z1827,(R u62 (R u50 Z2771 50) 62),Z933⟩⟩,⟨⟨(R u70 Z278 70),Z1163,Z2038,Z3341⟩,⟨Z574,Z1468,(R u42 Z2340 42),Z3625⟩,⟨Z749,(R u1 Z1647 1),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3833⟩,⟨Z984,Z1869,Z2829,Z984⟩⟩,⟨⟨(R u65 Z396 65),(R Z1212 u72 72),(R u57 Z2078 57),Z3425⟩,⟨Z616,Z1510,Z2389,Z3689⟩,⟨(R Z791 u72 72),(R (R Z1742 u66 66) u114 114),(R (R Z2646 u113 113) u123 123),Z3881⟩,⟨(R Z1025 u5 5),(R u6 Z1909 6),(R (R Z2881 u52 52) u64 64),(R Z1025 u5 5)⟩⟩,⟨⟨Z480,Z1365,(R (R Z2217 u105 105) u123 123),Z3491⟩,⟨Z656,(R u63 Z1553 63),(R Z2433 u127 127),Z3735⟩,⟨(R u90 Z876 90),Z1774,(R (R Z2748 u113 113) u125 125),(R (R Z4110 u60 60) u124 124)⟩,⟨(R u6 Z1074 6),(R u70 Z1950 70),Z2910,(R u6 Z1074 6)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1129 7),(R u71 Z2002 71),Z3317⟩,⟨Z527,(R u90 Z1415 90),(R (R Z2323 u105 105) u125 125),Z3581⟩,⟨(R u71 Z714 71),Z1623,Z2486,Z3801⟩,⟨Z942,Z1839,(R (R Z2805 u114 114) u126 126),Z942⟩⟩,⟨⟨(R u7 Z296 7),(R Z1184 u8 8),Z2049,Z3375⟩,⟨Z578,(R (R Z1479 u89 89) u125 125),(R u62 Z2345 62),Z3645⟩,⟨Z758,(R u65 Z1670 65),Z2594,Z3840⟩,⟨Z990,Z1879,Z2838,Z990⟩⟩,⟨⟨Z421,(R u57 Z1234 57),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3439⟩,⟨Z625,(R u90 Z1519 90),(R u63 Z2396 63),Z3707⟩,⟨(R u1 Z800 1),Z1746,Z2692,Z4064⟩,⟨Z1037,(R u6 Z1920 6),Z2887,Z1037⟩⟩,⟨⟨Z493,(R Z1373 u123 123),(R (R Z2222 u105 105) u123 123),Z3510⟩,⟨(R u70 Z668 70),Z1565,(R (R Z2456 u44 44) u64 64),Z3757⟩,⟨Z902,Z1780,Z2753,Z4132⟩,⟨(R u70 Z1086 70),(R u7 Z1965 7),(R u57 Z2928 57),(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨Z187,(R u71 Z1144 71),Z2011,Z3321⟩,⟨(R Z552 u44 44),Z1439,(R (R Z2328 u105 105) u125 125),Z3596⟩,⟨(R u71 Z727 71),Z1634,(R u57 (R u50 Z2496 50) 57),Z3818⟩,⟨Z951,Z1847,(R u63 Z2814 63),Z951⟩⟩,⟨⟨(R u71 Z313 71),Z1194,(R Z2060 u72 72),Z3382⟩,⟨Z596,(R u62 Z1485 62),Z2359,Z3654⟩,⟨Z771,Z1693,(R Z2620 u59 59),Z3868⟩,⟨Z1000,Z1886,(R Z2853 u127 127),Z1000⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R u122 (R u90 Z1313 90) 122),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3446⟩,⟨(R u6 Z635 6),(R u63 Z1538 63),Z2404,Z3713⟩,⟨(R u65 Z824 65),Z1752,Z2700,Z4080⟩,⟨Z1045,(R u70 Z1935 70),Z2897,Z1045⟩⟩,⟨⟨Z503,Z1381,Z2267,Z3519⟩,⟨(R u70 Z677 70),(R Z1582 u127 127),Z2463,Z3762⟩,⟨Z916,(R Z1794 u67 67),(R u50 Z2759 50),Z4153⟩,⟨(R u70 Z1095 70),(R u7 Z1973 7),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u71 Z1153 71),Z2025,Z3333⟩,⟨Z560,(R Z1452 u61 61),Z2333,Z3615⟩,⟨Z735,Z1638,(R u57 Z2503 57),Z3827⟩,⟨(R Z976 u52 52),Z1851,(R u63 Z2820 63),(R Z976 u52 52)⟩⟩,⟨⟨(R u1 Z376 1),Z1202,(R u57 (R u42 Z2070 42) 57),Z3388⟩,⟨Z609,(R u62 Z1497 62),Z2383,Z3661⟩,⟨Z778,(R u50 Z1705 50),(R (R Z2641 u113 113) u123 123),Z3876⟩,⟨Z1004,Z1895,(R Z2858 u127 127),Z1004⟩⟩,⟨⟨(R u90 Z459 90),(R Z1344 u59 59),(R (R Z2193 u44 44) u59 59),Z3470⟩,⟨(R u6 Z647 6),(R u63 Z1547 63),Z2413,Z3719⟩,⟨(R u50 Z849 50),(R Z1768 u3 3),Z2729,(R (R Z4087 u60 60) u124 124)⟩,⟨Z1057,(R u70 Z1944 70),Z2906,Z1057⟩⟩,⟨⟨Z510,(R u90 Z1402 90),Z2276,Z3545⟩,⟨(R u7 Z688 7),(R Z1586 u127 127),Z2471,Z3778⟩,⟨Z926,Z1800,(R u50 Z2766 50),(R (R Z4159 u60 60) u124 124)⟩,⟨Z1105,(R u7 Z1978 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z1105⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u7 Z1122 7),(R u71 Z1997 71),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨(R Z521 u67 67),Z1409,(R Z2301 u61 61),Z3575⟩,⟨(R u7 Z703 7),(R Z1611 u64 64),Z2483,Z3786⟩,⟨Z935,Z1828,Z2782,Z935⟩⟩,⟨⟨(R u70 Z279 70),Z1168,Z2042,Z3351⟩,⟨Z575,(R (R Z1476 u89 89) u125 125),(R u62 (R u42 Z2341 42) 62),Z3627⟩,⟨Z751,(R u1 Z1653 1),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3835⟩,⟨Z986,(R Z1874 u5 5),Z2833,Z986⟩⟩,⟨⟨(R u65 Z399 65),(R u57 Z1229 57),(R u57 Z2080 57),Z3427⟩,⟨Z618,(R u90 Z1512 90),(R u63 Z2390 63),Z3690⟩,⟨Z792,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2679,(R (R Z4029 u60 60) u124 124)⟩,⟨(R Z1027 u5 5),(R u6 Z1912 6),(R (R Z2884 u52 52) u64 64),(R Z1027 u5 5)⟩⟩,⟨⟨Z481,(R (R Z1370 u89 89) u123 123),(R (R Z2219 u105 105) u123 123),Z3501⟩,⟨(R u70 Z661 70),Z1561,Z2435,Z3737⟩,⟨(R u90 Z882 90),Z1775,(R Z2750 u125 125),Z4123⟩,⟨(R u6 Z1076 6),(R u70 Z1951 70),Z2911,(R u6 Z1076 6)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u7 Z1130 7),(R u71 Z2003 71),Z3318⟩,⟨Z528,Z1418,(R Z2324 u105 105),Z3589⟩,⟨(R u71 Z720 71),Z1627,Z2487,Z3803⟩,⟨(R Z945 u67 67),Z1841,Z2806,(R Z945 u67 67)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1186 u8 8),Z2051,Z3376⟩,⟨Z579,(R (R Z1480 u89 89) u125 125),(R u62 (R u42 Z2346 42) 62),Z3651⟩,⟨(R Z760 u8 8),(R u65 Z1673 65),(R (R Z2615 u52 52) u59 59),Z3854⟩,⟨Z996,Z1880,Z2839,Z996⟩⟩,⟨⟨(R u42 Z425 42),(R u57 Z1235 57),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3441⟩,⟨(R Z627 u69 69),Z1534,(R u63 Z2398 63),Z3708⟩,⟨(R u1 Z804 1),Z1748,(R (R Z2695 u114 114) u124 124),Z4069⟩,⟨Z1039,(R u6 Z1921 6),Z2888,Z1039⟩⟩,⟨⟨(R Z495 u3 3),(R (R Z1374 u89 89) u123 123),Z2254,Z3512⟩,⟨(R u70 Z670 70),Z1566,(R (R Z2458 u44 44) u64 64),Z3758⟩,⟨Z905,Z1784,(R u50 Z2754 50),Z4136⟩,⟨(R u70 Z1089 70),(R u7 Z1967 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u71 Z1148 71),Z2019,Z3327⟩,⟨(R Z553 u44 44),Z1440,Z2329,Z3599⟩,⟨(R u71 Z729 71),Z1635,(R u57 (R u50 Z2497 50) 57),Z3823⟩,⟨Z953,Z1848,(R u63 Z2815 63),Z953⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1196,(R Z2061 u72 72),Z3384⟩,⟨Z599,(R u62 Z1490 62),(R (R Z2380 u106 106) u126 126),Z3656⟩,⟨Z772,(R u42 Z1698 42),Z2626,Z3873⟩,⟨Z1001,Z1889,(R Z2854 u127 127),Z1001⟩⟩,⟨⟨Z448,(R u122 (R u90 Z1315 90) 122),Z2170,Z3456⟩,⟨(R u6 Z638 6),(R u63 Z1541 63),Z2409,Z3715⟩,⟨(R u65 Z830 65),Z1754,(R Z2721 u61 61),Z4082⟩,⟨Z1048,(R u70 Z1938 70),Z2898,Z1048⟩⟩,⟨⟨Z504,Z1383,(R (R Z2272 u106 106) u124 124),Z3521⟩,⟨(R u70 Z679 70),(R Z1583 u127 127),Z2464,Z3763⟩,⟨(R Z919 u3 3),(R Z1795 u67 67),(R u50 Z2760 50),Z4154⟩,⟨(R u70 Z1099 70),(R u7 Z1974 7),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u71 Z1155 71),(R Z2033 u8 8),Z3335⟩,⟨Z564,(R Z1454 u61 61),(R u62 (R u42 Z2335 42) 62),Z3616⟩,⟨Z739,Z1639,(R u50 Z2547 50),Z3828⟩,⟨(R Z977 u52 52),Z1852,(R u63 Z2821 63),(R Z977 u52 52)⟩⟩,⟨⟨(R u1 Z379 1),Z1204,(R u57 (R u42 Z2072 42) 57),Z3390⟩,⟨Z610,(R Z1502 u26 26),(R u63 Z2385 63),Z3663⟩,⟨Z781,(R u50 (R u42 Z1707 42) 50),(R (R Z2642 u113 113) u123 123),Z3877⟩,⟨Z1013,(R Z1900 u69 69),Z2859,Z1013⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R Z1345 u59 59),(R (R Z2194 u44 44) u59 59),Z3472⟩,⟨(R u6 Z648 6),(R u63 Z1549 63),Z2415,Z3721⟩,⟨(R u50 Z858 50),(R Z1769 u3 3),Z2730,Z4094⟩,⟨(R u6 Z1060 6),(R u70 Z1946 70),Z2907,(R u6 Z1060 6)⟩⟩,⟨⟨Z512,(R u90 Z1403 90),Z2283,Z3546⟩,⟨(R u7 Z694 7),Z1587,Z2472,Z3780⟩,⟨Z928,(R (R Z1823 u44 44) u52 52),(R u62 Z2767 62),(R (R Z4162 u60 60) u124 124)⟩,⟨Z1110,(R u71 Z1988 71),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z1110⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473926 ok2473926)
