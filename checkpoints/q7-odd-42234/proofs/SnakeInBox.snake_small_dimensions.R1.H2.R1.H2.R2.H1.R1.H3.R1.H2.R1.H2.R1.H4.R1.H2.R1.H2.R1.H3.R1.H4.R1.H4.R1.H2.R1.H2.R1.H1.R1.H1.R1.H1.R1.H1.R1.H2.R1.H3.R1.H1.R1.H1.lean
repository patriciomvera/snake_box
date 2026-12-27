import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2465318 : Store4 := (node (node (node (node (node (lf 286739) (lf 16040452267) (lf 14027448523) (lf 1711436586065690684)) (node (lf 5838725143) (lf 106115288703129) (lf 123709622509781) (lf 3309867)) (node (lf 4228128799) (lf 4362592315) (lf 123709890928797) (lf 3375481)) (node (lf 6912598055) (lf 47833655337027) (lf 130857387475110) (lf 125357211287616))) (node (node (lf 1417373) (lf 1466419) (lf 123709085556937) (lf 141304157634784)) (node (lf 119307280507029) (lf 94905178115550791936065562) (lf 136904298930377) (lf 3277117)) (node (lf 1318945) (lf 11806208974138999439392) (lf 52232909938719) (lf 98966247473176)) (node (lf 97318121824393) (lf 44535120453701) (lf 598057) (lf 125358553464916))) (node (node (lf 12013707411) (lf 101716973625493) (lf 14430134419) (lf 3227913)) (node (lf 50031738707987) (lf 33539064504349) (lf 122610245066907) (lf 3162443)) (node (lf 6644129827) (lf 5570601027) (lf 141302345490649) (lf 117659019165736)) (node (lf 11745452195) (lf 1486230763086635074) (lf 15906676941) (lf 1785946))) (node (node (lf 99516339626131) (lf 4362543145) (lf 990910679573217428) (lf 3490073)) (node (lf 4093878293) (lf 139100906021045) (lf 53332555767837) (lf 3277149)) (node (lf 99517145063587) (lf 11953940561512800755778) (lf 1876069) (lf 1474612)) (node (lf 12685025453) (lf 14027432139) (lf 1728691) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 1450033) (lf 13893198023) (lf 141304224653533)) (node (lf 118208171532435) (lf 136901614280857) (lf 123709622509769) (lf 3473717)) (node (lf 4228112407) (lf 4362592287) (lf 139103053717661) (lf 3506553)) (node (lf 127005338443943) (lf 113812943986883) (lf 991335) (lf 1572928))) (node (node (lf 385055) (lf 12550840499) (lf 5839167571) (lf 3162371)) (node (lf 101715631349909) (lf 105015911276715) (lf 8265118743802991411352) (lf 3440961)) (node (lf 106113677910173) (lf 106115557105825) (lf 123710025162959) (lf 117657945423896)) (node (lf 101716705222793) (lf 114912455614661) (lf 15906463915) (lf 1736788))) (node (node (lf 14161207443) (lf 828761849185206420) (lf 51132995624981) (lf 3260685)) (node (lf 102814874558611) (lf 35738221977645) (lf 999920078253801626) (lf 3424597)) (node (lf 11476983971) (lf 13356277955) (lf 141302345474257) (lf 136350717116456)) (node (lf 1417261) (lf 14698520779) (lf 139104127590605) (lf 138553498501216))) (node (node (lf 117108525703317) (lf 8120639529) (lf 1761367) (lf 3277083)) (node (lf 10537361557) (lf 106115557138589) (lf 68725718556701) (lf 3440993)) (node (lf 125906229436579) (lf 125907571876035) (lf 15839568068) (lf 117660227125306)) (node (lf 15906349229) (lf 14027432133) (lf 141303956054201) (lf 15906349229)))) (node (node (node (lf 1122313) (lf 4362477613) (lf 16040714439) (lf 140754468831452)) (node (lf 117658348609682) (lf 136901614182553) (lf 119311441666201) (lf 3408183)) (node (lf 14966595743) (lf 105565935583406) (lf 9298167940976811278492) (lf 3375485)) (node (lf 1384489) (lf 127007486189767) (lf 6912811049) (lf 125357748158536))) (node (node (lf 1695919) (lf 12550824083) (lf 6107619411) (lf 3227907)) (node (lf 6789122479188201341064) (lf 855787295844221082) (lf 51133398278171) (lf 3227973)) (node (lf 123705863938201) (lf 9445602264933595545776) (lf 1008928926708908190) (lf 136349643374616)) (node (lf 828759099802173576) (lf 114912455614601) (lf 130857723052202) (lf 126458199326806))) (node (node (lf 29138736029715) (lf 1396149973103820838) (lf 1531274456545656852) (lf 3211535)) (node (lf 120409073901723) (lf 68723570810909) (lf 53332555817045) (lf 3408215)) (node (lf 1351717) (lf 14161600707) (lf 9445746397716005191840) (lf 105565196386356)) (node (lf 4094009381) (lf 981897982156300482) (lf 16040911023) (lf 138553766936676))) (node (node (lf 954848893111279762) (lf 66524816023605) (lf 1540278906820018198) (lf 3227941)) (node (lf 12684894365) (lf 139100905971885) (lf 139103322218715) (lf 3285391)) (node (lf 125906229502117) (lf 125907840344261) (lf 129757741613220) (lf 126456320278586)) (node (lf 4228243499) (lf 15906480325) (lf 16711876792) (lf 4228243499)))) (node (node (node (lf 11275534473) (lf 106114751783081) (lf 53331750395977) (lf 141304224751841)) (node (lf 10330428896601853558792) (lf 1531963) (lf 123709622493337) (lf 3359035)) (node (lf 12819095703) (lf 35738356162593) (lf 53332690034719) (lf 3506557)) (node (lf 97318121824421) (lf 963883583378350274) (lf 8120999977) (lf 1638472))) (node (node (lf 1812127763) (lf 11363464596172608782356) (lf 14295916739) (lf 3449251)) (node (lf 7969822190145161576584) (lf 1548349) (lf 122610379350219) (lf 3227975)) (node (lf 1008894837821505688) (lf 9445602263833815416992) (lf 1585320401457348688) (lf 102265856147496)) (node (lf 11745468587) (lf 972888033719779464) (lf 8389501029) (lf 123159932829786))) (node (node (lf 46732801155093) (lf 4362543157) (lf 121510599237829) (lf 3227925)) (node (lf 1286173) (lf 106115557187741) (lf 68725718605909) (lf 3359067)) (node (lf 55528894308389) (lf 55531042021443) (lf 6778806339) (lf 125356405981236)) (node (lf 11611234469) (lf 5436448837) (lf 1007667) (lf 1884262))) (node (node (lf 1237015) (lf 35737953443865) (lf 999917878962176150) (lf 3227943)) (node (lf 14832607389) (lf 9298023808194401697948) (lf 121510733455517) (lf 3424627)) (node (lf 1368103) (lf 1026932878649893058) (lf 15973802182) (lf 109964048269376)) (node (lf 12819243183) (lf 5436465227) (lf 8389615675) (lf 12819243183))))) (node (node (node (node (lf 548883) (lf 12819226791) (lf 14027448519) (lf 1711436586065559612)) (node (lf 87421443301523) (lf 136902151184565) (lf 119311441764553) (lf 3375413)) (node (lf 6375612447) (lf 35738356244527) (lf 139103322218701) (lf 3408249)) (node (lf 10847144907794660253730) (lf 47834058006599) (lf 843877) (lf 126456722931776))) (node (node (lf 1679517) (lf 434227) (lf 114912791199944) (lf 141304157634752)) (node (lf 119307817394327) (lf 105016045559963) (lf 123709622395033) (lf 3350935)) (node (lf 53330676293663) (lf 141300197744825) (lf 123710025195735) (lf 102264782405656)) (node (lf 101716168335497) (lf 40136939708425) (lf 8120770601) (lf 126458065109076))) (node (node (lf 14161191059) (lf 103915996881045) (lf 14698569923) (lf 3178765)) (node (lf 10404224882845128286226) (lf 68723570860085) (lf 120410684874907) (lf 3260747)) (node (lf 11208532131) (lf 6644342851) (lf 123710025179297) (lf 123156577386536)) (node (lf 12550791339) (lf 113813212455107) (lf 15906676909) (lf 125359358771296))) (node (node (lf 117108525670547) (lf 4362543129) (lf 972894631594852500) (lf 3522841)) (node (lf 6241361941) (lf 139100906021037) (lf 68725987057741) (lf 3318163)) (node (lf 125905424130211) (lf 11953940565911115702338) (lf 59930162520101) (lf 105565599039546)) (node (lf 15906250925) (lf 13758980293) (lf 1720498) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 35737416622121) (lf 14966972619) (lf 141304224653501)) (node (lf 86871620378770) (lf 106115288604825) (lf 136904298930391) (lf 3506485)) (node (lf 6375858207) (lf 4228341807) (lf 9298167940976811344076) (lf 3539321)) (node (lf 127005338427555) (lf 118210990497987) (lf 843849) (lf 116561655005256))) (node (node (lf 148439304618014) (lf 12148170915) (lf 6107603027) (lf 3187075)) (node (lf 119307817394325) (lf 105015911276699) (lf 9150593986187843141784) (lf 3522881)) (node (lf 123705863954589) (lf 141300197728417) (lf 123710025162911) (lf 123155503644696)) (node (lf 6789194545579406164104) (lf 119310502125765) (lf 16040681643) (lf 119861129461846))) (node (node (lf 12013756563) (lf 846776247694688404) (lf 1531274456545771588) (lf 3293453)) (node (lf 120407060603027) (lf 35738221977629) (lf 990912328639266970) (lf 3490133)) (node (lf 12013854883) (lf 13624713411) (lf 141302345375905) (lf 138549740404776)) (node (lf 3020251173) (lf 120410416439491) (lf 139104127590573) (lf 1835104))) (node (node (lf 117110136316053) (lf 8120639513) (lf 52232641372183) (lf 3178785)) (node (lf 12684861595) (lf 139101174472885) (lf 105180088500219139439820828) (lf 3490145)) (node (lf 99517413531813) (lf 125907840311491) (lf 15839568036) (lf 119859250413626)) (node (lf 8707709976289488486564) (lf 14832771277) (lf 17181909208) (lf 8707709976289488486564)))) (node (node (node (lf 40134926082057) (lf 4362477609) (lf 16040845519) (lf 140754468831420)) (node (lf 1253401) (lf 864792845361676440) (lf 136903762043033) (lf 3424567)) (node (lf 10671579287) (lf 105565935583390) (lf 9298167940976408625308) (lf 3391869)) (node (lf 26940786663461) (lf 127008023060679) (lf 991333) (lf 126457259802696))) (node (node (lf 13825851550) (lf 837768498751226002) (lf 5839151171) (lf 3285391)) (node (lf 7969714099905612644488) (lf 855787295844155546) (lf 104576584825608357357961290) (lf 3342661)) (node (lf 123708011454621) (lf 9445602264933595545760) (lf 1008928926440472734) (lf 138548666662936)) (node (lf 828759099802157192) (lf 119311039013061) (lf 15839346858) (lf 136353804124246))) (node (node (lf 46730922074131) (lf 1396149973103820822) (lf 119311307530437) (lf 3244303)) (node (lf 120409073868947) (lf 95507501207548606221221916) (lf 53332555817037) (lf 3424599)) (node (lf 29139809902627) (lf 945866985711370435) (lf 9445746397716005126304) (lf 109963242962996)) (node (lf 7315234853) (lf 1679437) (lf 131407076245678) (lf 1867876))) (node (node (lf 954862087250813074) (lf 31339638497305) (lf 122610110881991) (lf 3309861)) (node (lf 14832378013) (lf 139100905971869) (lf 123709890977949) (lf 3482023)) (node (lf 810742502202319010) (lf 125908377215173) (lf 1892455) (lf 136351925076026)) (node (lf 4228243495) (lf 15906611405) (lf 140754200232120) (lf 4228243495)))) (node (node (node (lf 13423018121) (lf 106114751766697) (lf 6510223437) (lf 141304224751809)) (node (lf 10330428900450345598984) (lf 34638710399003) (lf 136903762026697) (lf 3391803)) (node (lf 14966579351) (lf 11806208975238779568176) (lf 53332690001999) (lf 3539325)) (node (lf 101716168335525) (lf 1035941177416278210) (lf 6778593321) (lf 117661971955796))) (node (node (lf 5570256915) (lf 11363446580124630417428) (lf 14295916691) (lf 3514795)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 121510733439179) (lf 3342663)) (node (lf 2885984291) (lf 1597507) (lf 1585320401457348640) (lf 105564391079976)) (node (lf 11611234467) (lf 972891882211819656) (lf 8389501005) (lf 125358956118106))) (node (node (lf 46732801187861) (lf 3825639465) (lf 119311307415701) (lf 3277077)) (node (lf 2214830107) (lf 139101174472891) (lf 68725718605853) (lf 3391835)) (node (lf 55528894341157) (lf 46734412161093) (lf 6778806307) (lf 126455917625396)) (node (lf 12684992683) (lf 6241787981) (lf 811091) (lf 138555109113976))) (node (node (lf 47830836387863) (lf 66524816023593) (lf 972895731106496662) (lf 3162411)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 139103053766861) (lf 3506547)) (node (lf 2751782947) (lf 1026937276964839618) (lf 15973802150) (lf 116561118134336)) (node (lf 16040468655) (lf 5436465223) (lf 8255135803) (lf 16040468655))))) (node (node (node (node (lf 548899) (lf 16040452263) (lf 14966989007) (lf 14020088513050138345532)) (node (lf 118207768879251) (lf 101716973658265) (lf 136903762043093) (lf 3391797)) (node (lf 2080595991) (lf 35738356244511) (lf 139103322218653) (lf 3424633)) (node (lf 96218610196643) (lf 56630687899719) (lf 8121016421) (lf 136352327729216))) (node (node (lf 1679533) (lf 3959857203) (lf 123159329751244) (lf 141304157438144)) (node (lf 101715094462601) (lf 103916399648923) (lf 136904298930329) (lf 3375425)) (node (lf 53330676293657) (lf 141300197744817) (lf 123710025195727) (lf 105563317338136)) (node (lf 101716705222821) (lf 4899528713) (lf 16040960203) (lf 136353669906516))) (node (node (lf 10403111059) (lf 846777897163571364) (lf 14698569875) (lf 3195149)) (node (lf 10404368998033204142098) (lf 68723570860077) (lf 999920078253867210) (lf 3375445)) (node (lf 11476967587) (lf 6644359235) (lf 141302345490641) (lf 125355600674856)) (node (lf 12550758563) (lf 120410416455883) (lf 16980484301) (lf 126458870415456))) (node (node (lf 117110136283283) (lf 8120705081) (lf 990909030104334484) (lf 3162395)) (node (lf 6241624093) (lf 139100906021021) (lf 68725987057693) (lf 3375457)) (node (lf 99517413499043) (lf 112713432342723) (lf 7315693637) (lf 109963645616186)) (node (lf 12684992677) (lf 14832738507) (lf 2039929) (lf 12684992677)))) (node (node (node (lf 1597603) (lf 4362477615) (lf 16040714443) (lf 141304224522429)) (node (lf 117657945956498) (lf 136902151184553) (lf 123709622509721) (lf 3522869)) (node (lf 10805829787) (lf 106115691405487) (lf 8265136760400524181660) (lf 3187075)) (node (lf 95668787273890) (lf 127007083520195) (lf 843817) (lf 117661166649416))) (node (node (lf 1433759) (lf 12148170899) (lf 5704933443) (lf 3195139)) (node (lf 101715094446217) (lf 102816351084699) (lf 1794139) (lf 3547567)) (node (lf 106113677910169) (lf 141300197630113) (lf 122610245099727) (lf 125354526933016)) (node (lf 792726454291169416) (lf 110514274869385) (lf 15973843146) (lf 123159664394326))) (node (node (lf 7748434236364146507923) (lf 846777897163456660) (lf 1531274456545771540) (lf 3326221)) (node (lf 120409073885339) (lf 68723839311925) (lf 999919527894007962) (lf 3539285)) (node (lf 12013887651) (lf 14161584323) (lf 9445746397716005191888) (lf 1376296)) (node (lf 7315234859) (lf 14698537163) (lf 1135037413527748780) (lf 126459138850916))) (node (node (lf 117110136348821) (lf 35737953542185) (lf 1540282755446358086) (lf 3277089)) (node (lf 14832345243) (lf 139101174472877) (lf 123709890978005) (lf 3514795)) (node (lf 125905692598437) (lf 125908377182403) (lf 15369535652) (lf 123157785346106)) (node (lf 3288719403) (lf 15906513101) (lf 17181909176) (lf 3288719403)))) (node (node (node (lf 145140367032329) (lf 97318524526761) (lf 53331750412361) (lf 140754468700348)) (node (lf 18143619768341) (lf 1116998273120764056) (lf 123709622493385) (lf 3506487)) (node (lf 12819095707) (lf 105565935485086) (lf 1826911) (lf 3416479)) (node (lf 2751782949) (lf 127007486173379) (lf 827465) (lf 136352864600136))) (node (node (lf 1543675923) (lf 1482805) (lf 14430150867) (lf 3326211)) (node (lf 7969822190145161576596) (lf 846779546229620890) (lf 104575551798932480008470554) (lf 3162439)) (node (lf 123708011454617) (lf 9445602264933595480224) (lf 1843297) (lf 1245208)) (node (lf 1400875) (lf 972891882211819716) (lf 15973564586) (lf 138552827412566))) (node (node (lf 46732801122323) (lf 1396146674166186006) (lf 119311307530389) (lf 3260687)) (node (lf 837756402579759250) (lf 106115557187765) (lf 68725987057755) (lf 3490135)) (node (lf 55528894275619) (lf 1613893) (lf 9445746396616225063072) (lf 117659824472116)) (node (lf 7315365933) (lf 5436448843) (lf 1007715) (lf 136354877866086))) (node (node (lf 954862087519248530) (lf 66524279119913) (lf 122609976533143) (lf 3162407)) (node (lf 12684861589) (lf 7084401006900703232156) (lf 121510733455565) (lf 3359091)) (node (lf 1026915284316102818) (lf 125908377247941) (lf 6912794663) (lf 138550948364346)) (node (lf 11879702699) (lf 8707854109071898132676) (lf 140754200232120) (lf 11879702699)))) (node (node (node (lf 13423149193) (lf 97318457409704) (lf 6510223433) (lf 141304224555201)) (node (lf 88520954929301) (lf 94905178124558541550665770) (lf 119311307448473) (lf 3440955)) (node (lf 14966841503) (lf 11806208975238779568160) (lf 53332690001951) (lf 3383707)) (node (lf 92919941079177) (lf 1035945575865442498) (lf 991305) (lf 119860995244116))) (node (node (lf 10134659219) (lf 11363464594523139899412) (lf 14698602707) (lf 3547567)) (node (lf 50031738724379) (lf 68723839311931) (lf 121510733373595) (lf 3424585)) (node (lf 6644080675) (lf 4765294659) (lf 1585320401457250336) (lf 109962437656616)) (node (lf 12550774955) (lf 972891882211803272) (lf 8389500973) (lf 136354072559706))) (node (node (lf 10182981046451145187346) (lf 3825639449) (lf 121510330671253) (lf 3375385)) (node (lf 1946378261) (lf 103916399665325) (lf 53332555767885) (lf 3440987)) (node (lf 10773348923201055662114) (lf 55531042054213) (lf 6913024067) (lf 136351522422836)) (node (lf 15906218155) (lf 7315497029) (lf 811059) (lf 2031736))) (node (node (lf 5838675991) (lf 66524816023577) (lf 999917878962077846) (lf 3244331)) (node (lf 2214846491) (lf 9298023808193998979228) (lf 139103053766813) (lf 3539315)) (node (lf 6912548903) (lf 1026937276964864197) (lf 15503769766) (lf 117660629778496)) (node (lf 11745452199) (lf 5302214727) (lf 2072701) (lf 11745452199))))) (node (node (node (node (lf 141841429446674) (lf 16040583343) (lf 16040730831) (lf 1711436585126035516)) (node (lf 118208171548823) (lf 136901614280873) (lf 119311441764505) (lf 3424565)) (node (lf 4228112411) (lf 4362592303) (lf 139103053717709) (lf 3449251)) (node (lf 127004935774371) (lf 12027736546106405347394) (lf 6913040457) (lf 138551351017536))) (node (node (lf 13691617436) (lf 483379) (lf 1728595) (lf 141303889002688)) (node (lf 88520954912905) (lf 103916399583387) (lf 136903761928345) (lf 3408193)) (node (lf 10625612834976808796184) (lf 141300197728441) (lf 123710025195679) (lf 116558433779736)) (node (lf 101716168319113) (lf 12101424440460528091144) (lf 16040960171) (lf 138552693194836))) (node (node (lf 12013723795) (lf 846777897163571348) (lf 1744981) (lf 3244301)) (node (lf 120407194837147) (lf 68723570860061) (lf 999920078253867162) (lf 3391829)) (node (lf 12013838499) (lf 6644392003) (lf 141302345490593) (lf 126455112319016)) (node (lf 837765199746654370) (lf 120410282221763) (lf 16980484269) (lf 136354475212896))) (node (node (lf 99516339658901) (lf 3825541145) (lf 990910679573102740) (lf 3244315)) (node (lf 10805813403) (lf 106115557138605) (lf 68725718556749) (lf 3408225)) (node (lf 125905692565667) (lf 117111478853827) (lf 130307497435301) (lf 116560715481146)) (node (lf 15906218149) (lf 15906480331) (lf 25233924152) (lf 15906218149)))) (node (node (node (lf 13020446866) (lf 35737416605737) (lf 14966972615) (lf 139104127525053)) (node (lf 117658348617879) (lf 136902151184537) (lf 136903762043081) (lf 3359031)) (node (lf 12819112095) (lf 106115691405471) (lf 9298167940976811344028) (lf 3219847)) (node (lf 126455515504802) (lf 118211393167559) (lf 8121016361) (lf 123158724870216))) (node (node (lf 1695903) (lf 12550824099) (lf 5704933395) (lf 3219847)) (node (lf 119307280490633) (lf 855787295844221098) (lf 52233044189211) (lf 3178821)) (node (lf 106113677893785) (lf 7121298999747529801888) (lf 122610245099679) (lf 126454038577176)) (node (lf 828755251310133384) (lf 119311039013063) (lf 15973843114) (lf 125358687682646))) (node (node (lf 1220629) (lf 11437260579666500304918) (lf 1531270608053633044) (lf 3162383)) (node (lf 120407194820755) (lf 68723570810925) (lf 1810525) (lf 3359063)) (node (lf 801734203301724323) (lf 13624729795) (lf 8302034753247350751392) (lf 102266661453876)) (node (lf 3288703013) (lf 14698504387) (lf 16040911055) (lf 136354743648356))) (node (node (lf 810733705035423890) (lf 35737953542169) (lf 1540282755446358038) (lf 3178789)) (node (lf 10805813397) (lf 139101174472861) (lf 123709890977997) (lf 3539297)) (node (lf 125906229469349) (lf 117111747322053) (lf 129757741613220) (lf 125356808634426)) (node (lf 3288719399) (lf 14832738501) (lf 140754200232120) (lf 3288719399)))) (node (node (node (lf 110512261243017) (lf 106114751783085) (lf 6510223439) (lf 139104060407996)) (node (lf 10330428900450345598996) (lf 1116998273120665752) (lf 136904298930389) (lf 3522871)) (node (lf 14966579355) (lf 1581121) (lf 53332690034775) (lf 3441021)) (node (lf 2751782921) (lf 127008023044291) (lf 827433) (lf 138551887888456))) (node (node (lf 1812111379) (lf 11363464596172608782372) (lf 14698586323) (lf 3416479)) (node (lf 7969822186296669536392) (lf 855786745484361882) (lf 104576584825608357357961242) (lf 3211591)) (node (lf 864779649745649816) (lf 9445602264933327044768) (lf 53332690051153) (lf 98967321215016)) (node (lf 1342097980676988962) (lf 936859236700815496) (lf 1941613) (lf 1753174))) (node (node (lf 29139004497941) (lf 1515577) (lf 121510330785941) (lf 3178773)) (node (lf 981871590655615122) (lf 106115557187757) (lf 53332555816989) (lf 3539287)) (node (lf 29140078370853) (lf 46734412128323) (lf 6913040483) (lf 123157382692916)) (node (lf 11879686315) (lf 5167996997) (lf 1007699) (lf 138553901154406))) (node (node (lf 954862087519273109) (lf 66524279119897) (lf 999917878962176198) (lf 3211559)) (node (lf 14832345237) (lf 9298023808194401697964) (lf 139103053766869) (lf 3391859)) (node (lf 1026919682631049378) (lf 954875284611965122) (lf 131407143297191) (lf 1523770)) (node (lf 11879702695) (lf 1695823) (lf 8389615707) (lf 11879702695)))) (node (node (node (lf 147339658756124) (lf 105564995961004) (lf 114912858317001) (lf 141303956119745)) (node (lf 101715094462613) (lf 94905178124558541550665754) (lf 136903762026649) (lf 3522875)) (node (lf 8191210140627843104918) (lf 11806208975238511067168) (lf 52232909938767) (lf 92369177608216)) (node (lf 101716705222823) (lf 1646665) (lf 991273) (lf 123159530176596))) (node (node (lf 10403094675) (lf 99517816152213) (lf 14430134467) (lf 3383707)) (node (lf 50031738740763) (lf 33539064504365) (lf 122610245066955) (lf 3457353)) (node (lf 2886000675) (lf 5033730115) (lf 1585320401323032608) (lf 116559507521576)) (node (lf 102816082649251) (lf 50032947060803) (lf 16980484325) (lf 138553095848026))) (node (node (lf 99516071190675) (lf 8120639541) (lf 990910679573217476) (lf 3424537)) (node (lf 6241361947) (lf 103916399665309) (lf 68725987057749) (lf 3490139)) (node (lf 95119098552483) (lf 55531042086981) (lf 6913024035) (lf 138550545711156)) (node (lf 11879686309) (lf 7315628109) (lf 1666398938913718322) (lf 2064508))) (node (node (lf 5838659603) (lf 106115288703145) (lf 999917328870719638) (lf 3260715)) (node (lf 2214846487) (lf 1564735) (lf 123709890928845) (lf 3252619)) (node (lf 6912532515) (lf 1630279) (lf 130857387475110) (lf 123158187999296)) (node (lf 12819226795) (lf 6375989319) (lf 1711436586065690716) (lf 12819226795))))))
set_option maxRecDepth 524288 in
private def p2465318 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x260627282d10c05015e02b82d104711b8e07182388c97007c371864a8f3b13543ce497f90d61b42316c62d000d1ac637f86b092fb0b6c30945f3894e17ca4bdc017016125e60a58149055d25de00b84a7017125d62fb84d50bfd1c4e38a87130c0125ce25385f092e30714157496f871611ea4b6c229055d25ae1b4856892d305bc4554941846225024b3c38b08ed259608680e70271258e218879c92c30dc42b4495f856e0abc075880892bb16fc2d746b58e1a1ad24adc43709ee185447184c503d203ac41680268627046408e883686230c4c016831090c3176443049598a12141c01345038a06141401349578a3614f41fd846c92ab008c01282f492a7092412280f500e1254613082270602094237bc6f70bbd253e21a848508c1253607584ca8c9f1c3432748c38bbe230c236494b844a08da120c2410ad918ee02c863b0e3125262dc835d0bfe251e44a844a8d931c1c364465f8e0e197a4a2c43d0bc51af638386bc9263120c49846978d5a1a5a4a1c04b01a9250602282b0927f1074092853e927b2494236493b845a178a427c43508ed1b2e365884f047124e61aa844a8303094c0c082508ca7194c0154937883a14e4369c6e90e0e1b4c48249358862145c482493384ee179a375c6ed0dd524c621a87f2925f05442b6486d90da181a156c5e1079e201415684cc925b10c4482492b8b6e15aa494c5f90586180a31bc6370e25249e21c85e290ef17e443b4925916a1b9242cc8590e25248e38d868d046d24862e985ac923f21ac373491d844608da48dc5bf0ad124661c9848f0775245e24785f0922b016411d4913883a14e2349c7070d25244602c890f90ba1132367c27d0bcd18fe1c2841d08da1b3c31f86e50a71243636a86ed0d29230e36887150ded1b1e46186c6921709ac2f3463b8c761b2c47d48b7916e23ea484c07d024a11bc367863f0dca14ea40cc4291031241e45a8700920b01f42374901920208e2481c4290895240645a868291ff111406a48fd850e17b247dc42908991aae27886148c7b18f435548f9844e094a47bc07d11eb0c04129470f885a10bc400468f8d1e1c7432e43a388e20e8c04c462d8e1e18b2322c645005523ce0e881cf064123c6111825291df0a1c0d948ed85760c72475c271044a0aec11b46438c86007a474c4290c57016422646298c5618a2473c38508d92396166860290e7016411c46c1887a21ca1bdc70d0d810be61a583e306f50bde17c802105ed238e21b84c690ab0bbc42a48e187da0fa42b448df831615ea46ec8dd0a06172430848dd90e21844309850510a9236e41683d091b30fbc1bb48d787de0dea46ac8d50e7a165c3c848d58b4216543a248d3919e17242e58811004e23461778614919f184430982ed102123363db84850f51204627e881091970a2c09a80b891930bac12348c7872215e2462c21b036518de31b87030fd1230e31b86e70a751bce0c281ae8d7f1bcc35f48c18b6e15a245fc1e5004d22f614485ec9177124c2f548b98e0e1b4a45bc81308d922d638e86ce8c73107436486390a7122ce14488b1892617c2457c4370bc522b611485e2915708a416a824491530b0c14f48a7883a14f2445c43d1115229611585e2911f223c22848a38d8e1c5437348a186920e6a44fc2e10c2d227606982b691370bac30a48998fde180a44bc3730ad11fbe3f78686912b1fbc3644893872615e2448c2030065223e364853f0c7318e4374488d8d4e1a1638a86849117148c23c4889851a17c2330c6ed0cc1221e1b9856c910b0e4c23e46a58d1e1c7435248838c721c12332c70d0cc9220624d85f090ff0f3c265487d85c20ac243dc16f0ad521e61ba802690ef0af430148758bbe1a0c38e86f490e714b41e684cc90e3172c013486f851a17b2436c70310d71c543894869890a17aa433c2830bd9219624785ea90c709443fe868290c3216c11b485f879e1332346c63d0d19217642c86c690b71a1442cc63710af1c0c2f3485585da009a429c63b0d95214611d86cb109f1bb4345484d8e2a1b1a425c2870be118ce31980c4909318ac33d81b6908f125c2f546798dfe19e234cc63f0d3121161c98828908716fc3094841893617aa35cc6ff0d7120a621a848308f519fe41486848c6719a4319867f036d20fe1c9857c907b0894161823688b70dd422d883b849620e617482e7004d20b61f2882c906f10d42428478906b15b42b583f106ed20ce208882e906307142da482f840e00ca416c3e70c2120ae2f082a5098d20a638a87028303020403f8180904f112c412c3550ad1208e02385e2904310ec2f1481f85620474263481d81a6131a40dc07d04a5206603e805908de1134409c8130d9d205e31b86850471205602a844c902718fc36247ff8c7e1b3c236415b800e056c3ff481189f6009a407c2e50ff52036117880b8462003a404c5af0b6a07a41f38026900f080c0a7465182f205440a746458ca218be00f862f0c8918a63148006900b0f3c2d9480380b6200600387ff803e18a438686428ffb1c7434747fb8b8e171401347f984520b5415847f78b721fd616686008fe70e4c23b418182fe0604003802b0c5a1c3c32847f18ca200aa3f7c6390e2d1fb60c3857c8fd7058412447e984ca179a3f3c16f0ad91f962c4875a8fc7097c13287508fc31f843e785830fa91f862c985890f99) (ReplayFast.packedGroup 6 0x1c1c3e940db8b7e15aa03fc2bb044a1a0c34586850ffa1a6442986a704a6094414f89c3063a0c6c03f817b01b6083c26e80c4940710a43db49e58d9623ea333c34713c918c611284ad04ea179c381870b109a1a1434d85990c7a256c15f87d311a61e2415d88eb0472054c02a84dd1406270c062829e89bb199c33486310c6a13741ab4a038b321f4c46989e4940312441c9847a86870d0c36d4357885a0d5c22548d189fa23424ffc48f077927f602c89ad13f7223411c49f7885211ba4e1c2bb02460c724adc2250582253602d82388deb02fc37a894d0fbd037611c80dd053d25363a687a90fba13dc308859911b716fc3e946f5817e1f7c14c81570f510d1e35d84fb09fa1bd20abc4f70c2216fc27b86150c2207a421b895b02ae03d4013882d099600fc4e1415783d210dc27b846108ca126c1f88379004e0d2c4a640bf8ec21f2c46d80bf0dba1d343ef87a90f8210ac26881570fba09d42f38703109a1a1422583470fa627dc4a582b9108527de1aa89e182a20f562df856e868f05644f041578f521344215874d044a27dc3e988bb0e6a09cc02c88510c56055c0a886cd0a2a198c2f5848f0f32004c04c80790ada20d421f834908fd055e268842b044a2144315815302ae1b1442686ad0c921b9c25b84b30a7202f4060834707aa20024fbc22502b227dc45d873493f3138426e862e857f089415f470f82a6055c38749f784e6214602c88510c5527d6216842f0c5127ce24986e491b7236c05f89cb10d21f7246dc8db0fbd27be2b6856903ce05ca15fc2bf02ae08da46dc5bf11b627a64ac861091b7172c30981e503b615bc2d785b306da103446d40bf817e27a44f787de9147228c22547ff8ffe1c024f8c44f047624be1aa892e93df16fc30886130ad20fbc07c850c93db00340a1883493d70164268844c93d302fc3ef85bf0ad6184430981e512b1246e208839889a70dcc48d40bf8fa60a6405f89d709a61eda4f3c0950a75134e3e087cb09a6165c39b46df844e1932269c74d09a61f7c4f4870704da0aec34286a70cab084c18d44d3844a10c422386dd13ce192432a86830daa1b7c23784d302b210c425b829b04b6252a269c159044a10c426b84d304b6241403f894b0476017415f86590c8d279e3ef89e70d0a1c1c4f4c9e30f11279e2ad855908621b7436886e708da11bc08489e70a720fec4f187890e0e0c0c34187f10d5a18b401c84b693cf133c35d89e586021e224f1c6bb0a12141c37ac7fb10aa184a2efc5990e8d0e8610986f4800f0d8400386b2868b0d141fd844d089601541d083d90bbd277625385ea8dcb0a3c2f740bf8eee1b7405f87608dbb17ec3e040bf817e1ea235dc6110c2a1abe17787fa817f02fc3e945df86c21abc35a86290abe0e1a05fc7c10e9a275c3db87cb0856134405f86d10dce11b423785390a7603fc12d83fb02b210ac2ef85590ab61aec36286cd0d5a1a3425b84b3129602f406083d513b91aee2ad85590aae112c47d835d00aa1aea2efc1590856089432686550bbe1b74429868d096e12cc47d8707129602f41ea8059057e049c361c6350cd902fe268842b044a213434286d90db6112c47d8707096e12cc2ab85590ab60d741af805b00b2015405f89e308da22d437285390a760fe409383c10d8619b24f1c3fd0d770e1c00386ba93c3089442686850db608ec4a585590ab6016c02a82bf0c52190c4efc4dd06be112a4eec2bf1001276e4ed827b04e21cda4edc73b04ea1d424ecc26904be1cda383c2bb0e0d275e3e587b70a2e1f024eac22704a11016202840f0775274e18082bd063527460e2895e8c8b106c20b8644939f01b417482468e3f09ac134871e939b1f2c26a87c093971f4c2cc874c93930804102814e938f00c420589c58b6a1bec0e349c3822e03524e0c4130ba626fe0168532937b17e43bb49bb823602424dcc247049a08ac0ba49b784c2098c38f49b188c603dc22f4821845a20823b5c5f70bf21daa0ebc21d03c6075c2d748dd80d602d238ec2c30bf216e438687ef0c011c562d686fb0b991bde0a286f68e1b056441e4707844a09b40ac82368dff0c04130831a8dfb0f3c1a946fb8b5a07742da46f9824a09e419046f783b205ca37ac227060209840be82510de31a9418d46ed8c3a2372351c1f51361007e351801e800f1a8c003402b8de200aa31ac6f10c691b0e37886c28c631bfc31846718dfe19c232cc6ff0cb1190637f86408cf71c3433d46758e1a19d2326c7070c991b6e38a86f68db31c5436d469b8e2a1a6a324c71d0c911ab638e86d88d3f1ab434f46638d5a198a36fc6ed0dbd1b5637686d48bbf1bf42ef46558df6177a326c6f90bbd192637a85de80571954015401f8c9a007a323c647003d18d6324801e800f18d400346318c62001a4dac2910be525de148897690fb08a443e497d8c3625f24d9c283115525a613f89689363075c10f49af8b8215aa4d6c12504de0c724d5c0f90a2626a601282fc934f005c05c49a5879a173c2d649a38b2a1e2a4d0c58b0f15267e12e881a933b0d242be499b8b261e824c5c98b0bcd26662e78032932f005c05d499582da06ca4c9c5a909951a1e38386868e0b1c1c38285e6932305b42b5498f833215ea4c6c5c10b5a0f8c2b4498b8e261c0a4c4c1170561261e218879a930b1fec3094983837a0aba327c64f0055)) (q (ReplayFast.packedGroup 6 0x21ca272c43709da1182271c6190bd5137625085ea85db1aec28282ec89671724438441b886a1182176c6bb130a0bb428143f98b061e8a177c84305de1bb21abc3c908450c6624a84ed086e270a162c2bf058a190c27185bb0bfd0b1627282c70c050afe16282798b7a1802136c6c911721bac47d89e713ed004e0098760841709e4092831e820705f44ea410186960f8c1bc40ff898e05ec23240138e9a004c12d874d01fe1c743e940ff8e9a040c3ee80ff0d1a1c6c08089288293059c2b541018e9a27343e584df0f5210dc267810109360652080c9c3032903fe3a681030fba1f2c13687a909be24a438c86eb0e2e1a4c11282c30e9a1ac439a895b107a054407f851502921b8c08041498d92052422540ff8e9a20f40a984df12521c5c364895b057e0b0c112823900aa137438d863d0e321bac34986b1053226f432c863101fe048c20d87110d5a1c5c364820b06320d5c32783f9085612ca136c26d0e9918c64e5892884db20f40a88887032b16843cc410384ea06543e58275082a1ea44e684371411004e3a680130fbe1b0c30d87890576084c336874d0c361e2410982bb02061d3430d878904da0aec318894a8dc7109c21487b7092611e403c88f48cdb1f4c081870688371bfc3a641038d0a1a9c37f410182a61c3c4fa841b0cd614fc081812681ff03fc29d8539083618d433681270202094a361c74d0d7f167c3ee41b7886e13dc2304141828206da35ec7ef12511ac613988728d3b1fbc11c468986e6118a219c43308d91966494891f0a7101fe137807e8caf0a3c4b9462f885211b22ccc48f0fe5159614785f08a6f126c4e14419929e05ec47142c18582131220ac4df03290efe37b85b2874f24e42b740bd89ae02f207fc53b0a7203fc093841b0d850e0e15d89ac870316243a340bd817a12da1b1c17b09950b0608b84ca8057049c015866c82f703a401f806e8183089406041058b7e185a060c2c10dc501fe112817a8027004c3b04057857a049418e401380fe004c3a6825b0e9a0b0c4e689290e221a6414c89bd044a0d8c3e0829f017a030408287a90e321bac356871711061a4c34387cb12960afc11c81530bce1f7402b838113ce094a1c0c73500ba22ec32b865b0f6e18a431a8431077e12ca1b1c74d04b61d3408287a9139a24a438b888311721f042f387dd00ae283439a8869125a1eda084c9130f31041637a87ca81bb21ac494409589be1e7202bc86913ad00e621a846280271d3412d870d0f5210dc3a687cb095a089403f82c3053226f402b80dd00261a0c34687fd0d321c6c14f829d125218040e684e30c6a19a4129810500720312009c7a902121f7414c89bd01ba0894161894b057e08e40a980130e2e1c4438c86930d321bac14f829d06c602545024363806e017432b866504a6041406240138586089411c804f053226f406e8929099e138c4a7846108ca1edc24f849b06aa1cd43cc8051002623e421983810a6e0afc32586811296054c112829f053a27f440a410990b604240cac8591251042616182250472013c15f87a90b321f4c14c89bd01ba133c271870508ca191c34e83730cb20a7c2f38799102a00dc384810501fa017433080130135015e38687a9086e1d343e584ad044a01fc1618299137a28243ee81090e2e1c4438c86870d261a64375894b0472283439a809500ae065204ac4e30129065611286870e9a252c0a982bf1416192c15086810dc102563d485eb09361e6420c853f012a065412a41098f521d3421b8a090fba12b41618299137a24a44c0860109c61af434486830d161afc45a86610b7a1ea431786470d62283439a85eb119a126c3cc801302120c2c50787f107060e9c236856506820d8a084c1090202026a1d3c41507060e9a507c10b0a361fc2506c49f06021b943c446bd899e08944a582bf0472054c325804f0d02253c23084650f6e127c24d83550e6a1e64028801311f210cc1c086e114160a8429bc69d0d7a22e41d3853708d9282e08388149413216449484cf10b60b0c3d485990fa6089411c804f08ca0dcc2d187988dc307c40db44eb89d618d43704a0790b608e2502c64b1409037611282c301b9281640a868113fb00a40db40dd93021c5c38886870d32037202bc9810fde015a4e5c7190dd614ea0e5c13b039606da4e1c37308bd23e64a582bf02a62002475c36d08bd205611282bf047218d401b866901891c3603f87cb0e9a1bd612d84df12521c5c44186870d92089416185e7129608e438687dd02a201643e9873511761edc0a489028c9f089438b87110d0e1a6414f822512b608e402a80c4885f10bc40a43578c9e0d5c3f8407f80fe1d822acc6150c26172c408442d80f223e21abc64306ae18b2107c55b0ab218b203fc7cb00fe1f7a0acc42d085e18b20a4c3550ad902fe0a481c680ff1bd411280bf00fe175c3a6820f0e6a09cc02c81590d161a1442986a70c56133c1a386150f120ae410986f882b308e411d82b902b2210c3e9420f8e9a083c3ee829913ba0d1c22387990b361f4c42185bf12aa184440881db03ca20141bb856e841f1d3413a85e70e061a1410787890e0e23ac333c7d30c63054406d420f91a6272a03fc74d00fe09b41a3878880ff0894333807f0e6a0d1c3c4817b857627f203fc6670e9a18c43ee84ad068e1e2415d88bb0f6e01fc4a5815101b6) (q (ReplayFast.packedGroup 6 0x2c160f481e70499288e5118a7e9373019c14089b896070edc1da84a7003104fe3f48301027d2c063fd85ae95ff0b9417182a3004e20441e484c895fb03b44244afb807a022a4c4c11d13112be62be8579040a0632280c4ff0a02009a57bcaf115eb1114579c443001d2bc63ef85f70f81071e2d985ad0402071a577c5830edd2bb627d84fd11f22612179c2f30c210d1e30d834693870dcc4e185690ada26c41f98aeb83ce009a574c409069e0f42573c3c9004e13cc06384c6959b058c4e4484982262b32385c0cd056919d62c187588cdf19d4337413f8e1618f438087fd0e061a6c43585f9057a089c43b8a7f057e275414f829d07be037c32181ef027e2122572c089001d2b8e08c804c835306a400c4ae18522265a56fc42912912b762478a9095b7061c0d74ad9891611da403c3cf079203340698027100e003a56bc2270e9d2b5628b853891eb096447a4ad3885224b42ff47378ea21d3c15e873695a300842894acf8b721dba566c04501a92a6e1318a9a8f73162c3a94095812a1e7c26c87b8959710041f0842495930be426684c501da0fbc28946c7824a1b1c3154a2b80b209bc5154ac781ea0bf2562c259044601f402c812510361a3c04b47f38fe6206a561c01703652ab6102803294d717ec3944901812a17fa1a2c5db0689214e11188528a1f03a4013450b8a16008c28743c3878629aa33fc27d0cfd214e12e89008bf709bc42942bf8bf20afa05ec5fb0179271e20989c6839b17e45564141839a050205fc1fd017d2a462048a90946b051451a46f5808a1bd2463c8c70065198e33186cc95830b6c30a4abf86e6119242ec85d08952af6004816912a52aee166891d84b224724cec99d06ed2ae611785e2956f10d42f14ab5847e178a136c71704da1c62505c5f914152ace2fc82c3142d2ac602c825d04711bfe15e86fe922b097448a4aaf80d60a1412448ef82de23ba556c2c30c012aae13f82449553127c5514aa78462178a552c14303192a8e14885f0954305140ba4a9f893a118254ec1c50b5d2a6e18080569533088c12a4a97809e0ae41234a9588ce118421c8378933f088c4cf4a93828605d2548c34f07352a3e22085e2951b137c43b4a8b80de2a2602085e2950f13a4301435b89ce0d6c2254a858886178a40ec44510392a0e0b4824a91830d544604a81912a287253fc5f9057a180253ec3cf098929ee0e385b494f30d342f14a7781a60ad253ac0d3099529ce4bc818c94e30d5446085fe94df02e405d803d012129b60358460902f0eec40b83bc94d717041b585ad08220d4a4b6c2e112d929a607b88d9001601c2533c1c50b652976124824501ea2972532c229048a298e16e82df004d29861158a5f849209142b5856d01ea0fc452ec1e9004d296e2b5856d0e0a08ac116859d001e0da43c948078b4a079c403895e94b3070c15782070b5d295e2ff86030b760b1c3214a55850e0a2400c4a51886a2942529c4450a5e033c2634a51890a117a527c3f301f2009a526c229120d0bce3fd82f30c29292e0c4857a949324c4422811b0115291e116822b001e08a44e28a45869e15e2521c06500da035a520c22304b209421cec3bd073a0ee239bc7370eb61d441d0874e82071ec40818768947f0924021895288670cf42194a3d81f203b41594a3b87e20de251cc509130928de1f183d083c3078410f4a3583b2071a09cc0f3027128ce07680d69463091c125828702e90d7e166860682ab0d7c1ac815487ff11c41ff846e85db18741764a2f80fa025a35ec6bd107928262e88a08945b0e6c23f4a2b824a025a514c4310a2e11ba513c4df1205289626284130b59288e43586a683e717e430041ef83e607bc18d4a2185c2092a50fc4d90bee180a50ec42b09b211324a6c2c9046e073e0e7831a890f06242bf4039890e00e2184c67102b9094e10383148103088c12c83090102094a165c2cb129923b612c830111d919fe166867e943718dc4724853859a016426f82390d161a1c4298717089a175c47243a380b210a442d82390d061a2c45a866107451b2e02c86cb11d1286624584e2942f1a7430042cf831a15ea13cc2cf04f1285621b84649427139c2ff441584be1052350c08108dd0b4e31a86a105a50b162fc82c4942319243804a0f85b60aba1edc2770cfd03961ec83db1205038607280e111f5283628b891294170b0c4c54a09838616ba502c1af036607dc10f49fd892617be14885ee8dff084c37f49f5894a17c2480c42900b22404482463f885218fa4f5c61b0bd9279e09286c711d1272e36d86d112092606166853f123e181a49cc9130dd21b9c45c886b08da175c2ff492d8c921c42240c5cf1389106e240841a8d6f1adc1c3492b8b861704013490780d6091a1cec35108060e7247cc2f105e6009a45fc6130c2215ac07c88be90f310ac4f548738b1a1d32438c0cd0995216e21480590d96113a40bc34907392056218864c8fe7205c34847ef8f120c043bb479d8562076c15b471d8b061f62387c7890e9a1c3615e83a08e0b05bc0adc5c30b82091412480f5004d05560aa815a8deb044c04546ed84a607cc12a46e388c2118c07c88788d77005c1dc46ad88f6103c45044b7885612da33fc059126619fc11c469f8b261d1209ec13d02b919b6214846f120e179a327c151125518c633186d68b7b1a7c38d450584de) (ReplayFast.packedGroup 6 0x10dc22f4b278bfe07345de41bb801a2c9a0afc15f037607aa614c77110ee1e0a613c76510ee1de2612c0cd17222ffc078855297df0f245334ae384622fbc571803298472d2c1e485b2969708a45a58026984310f4069823117de1b0415b852f038600ca4e8c22f13a1307e5338971183b0f2416c4b5184622fba337c4f50cdd260e60b898316a1306e47c86169833298c1148c1785620abc06681bd004d305640881ee98270f241fa4a8785a22a1a550c1d9154130461c5800e981f303c0b888110209303e0f285bf02d223e41e481c6981b05c4408861684d709ac3904c0b89d2139c3214c09879e2fd453e8c07899a03b44954c0580ce09323a9c25f0ea5300e222893a97e310dc0368bf098030b0c112829c97ff07bc26485e10b520ad25fec25f0ebd1e2e27a88e287971e5c3c584df0f1d0aae15583cb09992fee37b85ae94ef08c453b4bf9913e05c44084bf788862fd61e783530b5a10445e54bf394ce07140a783cd0b5e08142e94bf189ea11921e3c443098e131406683c7004d2fbe069881d0f3a0ac426684f5172203e41f2851297db1534195854e96830a045a04b9189de2e42568c02515a12fae0f282fc97d3110c01980d109992f9e531822917892f9616c82b297c71d943b687670c7e1dc2467c61b119d25463b2873d0f2625443bc4be1840207f42c04bdf8a5a14bc0194bdd8a4a2f6e29380328b371e5c3a5859b0fa1239e21488e697b30994134873a97af110c1608a25175a00ca4b8c22f12e10a9e15385b297a708bc5e94bd585c6185a2c8c74d0b221e625e8c5e117a12f4e0e282b697a300cc0c28b68979f034429384c896d32da40194bcd94ce003a5e5c5ad175a174a4dfc031137d2f2621b8ba108c12f1e38787de92432eb451289208e1f1ddc38787d8975f2ebc3d14bb5976a1ed25d7cbaf0fad2f161258245051201c24a1c5e109960b044a14bc3937a180a4a8c17d12a11d3e30187510e9e23943b14bc1881e0e6a5dfc43d0a4613125dec7750eda137c3b34a0394061ea2086c527099204342a94a25879a28920dcc1b9042e07aa5ddc0eb12852ee61e6852509891b8614e810701890a8615086e1053d2e9e2fc8ba6976f1da45da892882070c040814bb58f5a137c3cd4bb3807a003a5d8c3010ef52ebe26f87c4849309fc12443f987f21e825d6c5ad040216ca567c02d0ba5181e30386030bf22b3a067c0cf001d2eae2dc81cc975305ac1224ba785860a825d2cb0f0b5d2e8e0dd85b2974313145d084ca95af088c56b4ba1822e2d825cfc283048d2e760de85b2973720342f14b99845e003a5c2c22917092e5e5b381bd0b5e16cc1e685d2972b12e42d684130ba51cde39b875e9727229459b48d38c36234a358c74d0ec21ac439a46c78f961ea43b087890d8e1cd25c8c4f3004d2e3e07b80f904952e3641c8b4497170af43bd475185860af43a849db93b626dc3c24b898fae1f6c2c7874a970f1dd43c387d707421d2a5c2ca6304952e0e135872c9703081c2d64a75888a29d22dec2250b792dfe23f847709261bd25bec3e306960dda081c1030e812dee11282bb053d2de6009877696ef097c3b04b7586920e625b9c7e304b21e125b0c03f16c12dc602286f516c202ea5b7c445001d1d663c082cd0eb12db6239839896d708bc1018b69837e053a5b3c20703fe16ba5b2ca7f0f112d8e08e811509912d8607480d49153089445440ef816e02e4077807496af2d5c3db4b5f90aa185a5a9cb530f41241e140890696bb0a1c5894b5b850e09125acc71d0fa52d5e3e587990f521f6426f863e96ab1edc3e58a270f512d4e26f87c296a30b9401343b387660fa41bb4b4f845205ea5a6c0cd01ea0ad25a5ca630e152d261018314968f13e44a74a7d888629f25a2c16f04fe0932294c52b0a5200ca510c2291441281e232804f140d2d0e481844b08561eaa1f0c365076e0f841a94b41804e20e44a64b3f82c22b6a59ec3ef10712cee24a89c2967307d42f14b37845a003a59ac16310692cce0b5824c807301ac01c4b31872615fa597c2f9076d16f616181cd0b7a0a7a241c48313852cb623189b100dd06ae10c81aa96570e5c0074b298b7217fa417c413023a20ba220c441087e003a338c5d11331191e3388646964f0f3c0e34b2581ee01c20efc1b1035e077c10f4b23804e0dd422f4b21893214042304b1f871e11f258ec74d0ec21f9c3e94ae78a4e2b9a4b2c14b028e06b20fac22d0456003a06bc3f30c3607d419a833101e60a3c01381dd05660abc4b2810d046213c406b41f587e6078c0138a3d03ea08724a6c067048d07be0f784c68cdf10dc47181ef898a03341e4802683270b340f7831b046e25340c981830cde05720c0c6930c9a15740c04b1b8b6a1bec05f488d8636223411b484f890a213a4c1c2e313052c6613582650e49228e268835d11462b5258bc1630ad92c5630d89e28417084c1054b1382c2091248dc57b123615f2588c1690add2c3e0e080328e8b0ad408a80d685b30b6416b80268ca30b9417180268bbf20c42d7880f03d20f9c2e645858ca209420e8c163110d073e0e881ce85a70b4c3a2858f0f990b4e2c285de83ab07541694a33856a0abc08a8a32942310a450885e689eb13e427a8026961b05840074b0b80d603c407989070bc21182584c3f107e611920adc16f02b621ea583c4410115)))) (q (q (ReplayFast.packedGroup 6 0x1ea23bfc0fd16b21dfc48b843d18aa1bec46c8c0890b718a40b781b3035e08640c7477f81fa2d6448b843d18aa178c41a81470466012e21e804b008e1b04516456f8f121d843ef87770f96319c39a42678efe141439540fd81fa15bc13387f38c3e219a3dcc3e70ad1099e13387de8f1f16343a5426784ce1eda390c97317c518a60b48a6084cf2d6407e856f050626f43ec87770f96280c3d482670e6a25cc162cc5d0fb1099e113807d058a1a443688471070a1e64387874d02fa099a162c4df109a21ac36d88fb058a15742af80530c511c3e0b7815b0dff15b41b481f48d170fbc2b44325864a06c231dc63b125117be2f787d88adf03f45ac868b0fbe1edc30f856f0ee2162c3b284a10bea0a3439c456f8ec21ea456b82c30dca187c2b7873506aa016412e807d0ad227941d1892b099e1e6409984a10aa11a6602c825d0fe51a2e3ef87770f6e1f645ac80fd0bdf004c3e587a90ec2137c49487170d922d5447488fb06aa1cd40278569125604bc62e84a715c115be3d4876118fa1cd207ec0fd0fbd0c1625285ee81fb2d6407e8305178e0a1c64584a110950c1607e8b590eee1e2418287b6864315ac0a8891c860b1d843d4875115ae0c0e34c870f0e6a1294551420996fa0efa0e7cb8704c61c8207ecb5901fa073c104817f0fad08263e487b50f0e1dd418180118602049403e826311ee1a5434986610d52026c105831f00221d2c10488ee86073204399421185760894214812500b209bc03f850513ca0c1418186830d161a1445a86eb0d4e255c19087f1042227e20e7c0fd0f4e1d7c3eb87c90f0e15bc2f887750f6a0c045628733094e05fe2c5879681fb2d6407e87710f462ebc3c187b118b230a41aa871b0c7a05fc37f87e70e8d05fe3b8875b0f061ec4214825902fd03f63bb80fd0c4a073c47e8742839f2d6463480fd0f5231dc39a8289039d1de65be85688d33016413783a190b6230455941cf839e1df415e83a119161d020e7c77909be21dc38b86c90d26289c1aa856d02de162c4a840fd98d203f42c5876481fb32246348b59095a03f42c5878e82ff17e449740fd8ea217e426f874f0e2e1c4438d86c90d0e1a4c34c863d0f721df43aa8259060210bc48e895b039e27545bd8c0102fe03f23dcc5f909be1d3c38b86c9144e0d542b681510f721de62c587788f7317e43a787170d0e1ee43a8891c991b05a441a4c8b82de056c43d88350bc2170c6034c8998d22682643cb7d190b2eb451a85b299070a442f64c7789be1e2463b887698d331a431285ed050e2f1a634c777002618944da87a918d21f2a640c28912e51ce62c68738928f191429f492f8d7a24bc4a3874e9763316c393877b852225ca393cbb10ef61c9c131879f0f361dec393805718ff1a9447b46e58c3e12943724c7d844e0b0c12e885a98f70a4446a48f7844e098c47b4b8784b20974392456f8f0e1f243ba82bb0ade1ccc1488b8698f31f442c187d698ef1c6c31e8a9a8e532a6c3944c758b061f4a639c6250bd931c63e185830f8931be112825d156531b62c187a094d71e245358760807f00fc074807098d7124c5514acf959e1f4a634c7df0f121cd43b08c67844a17ea535c5fb0e6919363a787170c9a10a4535877c98971e243f7873500fe1d822acc55915a623e2520c0130ee1043630c84f10d56184447c83e707da043462548d18b2a1e6244dc8cf0c360a0c46882eb1136204445e81e7160a0914020807092a705844a946f18de22902567c5870f311bee21e84c7098a2a445bf40d5899a1bec02580d5005e2b3a632c3f30b992b7e3cc8adf0f6d1b2e3d487b70d961cd2631c43709da125c22f47438e861c343bf4c09887a302459c4abd84562af2630c28913e9317e1ae879898bb162c3cc431b8b720c6a18ec31d0fa5316e39f870d0ef50c762ab85f90f521edc3e585b9063931664818895185101d627980749873050c00748ff887a23fc23c4afd891610f444588ff88ee2a4436f43c5805e008c27783c511fd2b4e2e48c388dbf131457e84cc84cf099c12a4633902212ec2e38ba28adf0c0403f415580b6055218ec22703d90c6e53f86df0e2d07b626f8ad282cf172c0b3856e81fb0c6c18e81ed01fa18ca62bc92b0b4a13cc62b48018b76200262bc0c70991315653e8ad1180d314e0ec8804980f0f3c53e8c07037531461e686fa85f70f3438a41db9012076c17d40b9821e046405c4849898e153c42481310de9313e13f816104991f363e68771175e16e42fc85fe989b086c19745bd8bf216f2625c02307e623fa5a8c44516a130062fc8c00984f1e443e687a111ce1eba0f9c75103e52f5e1e78bd697e300845f843cb8f2e0f2c61346fd88861bf2624c7b5176a1df443b8768810b02140074c47837a30f4402800e82ab01540aa4c4589ee10dc30a861105c223e41f883e718872e8450a4c418ff613f44078614987f189c3084c3d837a29da61dc4fb0ca2184a198c8110c12086c1984c3989f6184254fc437153d2cf603484e496031fec30b46a38f0609c43ad42158b8e1a8c10a8b010b6610342e94aed879e003a4c9c0cd13262d2a0d5caed05e500e601c81ab06ce07d20d5c03914da2cf44834185830a06aa61bc1c5029d30d64b381f494db12745364c33845e0ad2618c1ff056123fe26288ff099130be40884b9173930b616c8c169857) (ReplayFast.packedGroup 6 0x3943878c610035075e3ec876103ae13c430c82f283af075c15ec5830f5d075e13381d70aae1f4a133c5f90fbd075e63684290f121f7c18d87d2802300443ee41c989be21344358a71144d05fe1b48b3681cb05bc3148035836606bc0fb818e80231f6400883470fbe06ac00880350ec2155c0bf80e50edd05fe18e80e5809614545ab89c1137e0a0c314870f03ae271c4c6853310720474088832e806b1d843bb889b0fbe1edc02585150f522d5c21485f91902099c39a40118fb21ddc008855703561d8401a89510fa500d6025851503921edc3c487cb0fbe157c2ae85570baa0af426f86030e2e1c6436488b90dd6289c47d88e713ee14e401a80e5000d00463ec877703561ea43b0895700210296482890d11ed00460258515014a1e1c3af858d0e9605fc3e487b51096129c399801118f1029605282f50f5a2ed43c68c49123e244a17ac5f90852089c32488c30e220e141e540a5814a1cdc17a877d0e1a1d0217acc8105e9029605287550f5a1df4624884b0e36129c31e8728814b17e421480a51096129c17ac4290bf2089c13386490e561c943888a8c814b02943ab4267844e272a052c4df15ae02920e4c7a713421c9c62d84a7109506ae3ee8103958a040c0d587770a4a149c28a82f5068e07243eb82c30f621e8c28a826686070a342fa41c9868e1ea42af855d0aae187c2ed87b70fbe00cc3e982c309ba1e6447386d1109a0d6c0e483030b8224ac21181330aaa129419bc8530e690c0e30f84dd0ef22eb217ac2f509e2186430887d90aae236a17ac7d90aae1ea42ee87b70f121f7c3e982bb060506ae0d587d884cf1b94429872e83571ddc56281030a4a14540d583470c3213c4308861503d20ae4112823512aa0bd407887a90642108c2aa84a50f6e1e6413381f28643186426e4211852617d20d5cac502061f7c293852503561ea430f86e504220a342fa85430942006c0198219066e22440d842118bf20b0c1128235140621d435841ab8f5206ac3db41f38f12141439a41ab8852089411a87df058617e432487110d0607cc2db87890b720c843e94103958a040c3ec81ab068e1ddc3db81ab0aae08d400987a90a2a084439c83450bde1f7a108c2110fbe08d42f743458fa22d4c61382c312fe2f0a108c7d116a618ec39641ab8eee1edc11a80130f52155c0d582110e721d0a0d5c7a90a2a1f2c2ab87df0bb6175411a84df0e9e196438b86c911720d1423641038fb22b1408187b70a2a1ea40d58723051e0d1c5de87208e471c8c1a38bbd103106ae3d483470fbe06ac3e54769912a17fa3b1c8e90e6906ae21481aa8ea3241439a41038eee2b143d48103046a1f7c00982110e72160c3a1c9e50fa51ce62538017080a14cc08d811112ed084611a82108b232774641859084cf1a0c45a88e68207040c3b487670bfa2ef43b685150ec62f8c4f3872312e60a4439c41038bfa14543a882670e862ed45db87ad0efa1c5c38c86930dd6244c3c6897304ae0a4408147438bf208942fe84290356192436d87110da2239c1e5897305221d0a3a8cbb1134119361f684248c8b191429e42678bf208942fe823504ce10a45da864d0f59099e11a87510bf2089432481ab0d06099a0e4c4cf1722113421781c910052b7610d816d03512b56279892a958b012c3ee44e180b613842264a578b161e524bec2bf14ad1a66111869881af035c4be49b985d226e252bc5f914ad264e4c980269587034c57148a38852228a378c2590de1296e0108c24827f099409f460f82de296a198c2a10661044e0898b708bbf07142ef40d78c1e035a403c5a9100d26e601089b89567149c62b4a69845e2da2530c00d1669293e0068af89483134456a4a37844a2aca47ac22311e928b62f08c3493ff126459e4039886a00e24fcc225174d22a62fc88a8925b08ac5ae41cf862e073a47fc4f71855236611a8b728eff103c5b6445d88ba29a2177c61d05dd0a961528bba8dbf0d2c51b42a183d2293a0d5c22509be17e4496892883530a2c5614123885218ac29c853f0a3a049a086c51d024614ea06ac5890fad00de01b82a0814b24b43a7404b809602940d5810d0efe25440d488ff0bd2124c21e88a5068e1ea43c487cb0fa61e641ae841d0e6a049406a8a7d098a131c007804511b103560d584cf0c1a182444780d5009e07d412341a9887a123c23c85f10dbe295456582f90779035621e8a7d079e06ec4a284fd01a90296025810d0efe02941a388ff0926057e3d4877718961f2a052c43d021a0d1c247847908ee17c42f586df07162b2c4fc82f913fe029414986f50352131c408860d0c12057c0078047128927e62df856b128a011c0a38232821b0d1c30c84f1021a1aac30889550ff603ac07885eb0992154c25083cd084527962df89d58ad2321c2b5495b857624723bfc04b0fb21dfc4abcc7512a316fc607856a8eff012c1a38b790efe1dec162492f888620d246cc47915ba11fa424c1710ad51dfe3d4877704231edc39a87610f1208443e546cb8e6a1d8403f878881fb1b2c3b0404b81fa10f4025848b0efe236457e477f81fa10f4025848b08f22d6456c8afd0bc6011c11981470ada15ac1d485c317222122025c77f009623be141828d1482004c39c48d9986a178a025c0fd16b2236421e8c550bc620d40258147001d236607e848f118318942f5456f8ade)) (q (ReplayFast.packedGroup 6 0xf2e2b681e70ad10d5e087802f16c60d5c2a7435b844609640084325888a2a9a172c13901a22d445e9800e82ef20740074139805a00bc1ad41378c3213c435583cb15820b9432883ed105a154c2a68bcf094a04da003c00702720c940bb88ef122d0e162dc87d282ef0e1422e8325068e001c09c894502ee07d21c2c45d064a0d1c09c804b0a2a0e1463883f90eaa137c32c873712522bba32cc7190dd6042222ec007064a04e4025843d0bc619645bc86fb045a2294141852d0be211cc00783cf0dfa2f2c1b585671072093422e8ba08df70a0c4584659864a0d1c11081390096001c14685f10926006c3928bdf043206c40d981fd040a05442d785b70fbe19643bb82c30ec119664de86010e2e1a1c3d487350ec20cc602c823c82ef0f3c32c83451286008c01085cc8273001c192817702721bec198852f091e10f455c86570e211bee247843d08ee11e41c7838b157210f40078bb318420c3456143318a5e14b437d8c2082731dbc0038177087a2ae42fd85e304620cc4297852d064a04e437dc30d006504e60038177087a2ae42fd85e304620cc409c852d087a178c1148ab913de2f7c5be81c317960cec51e892a8663001c21e83310df505de1a3832482730c94003828d027205dc16a8969125a245c3a7874282ef1d3c0bb47798ebe088c3af89150e651d3e0038325051a245c3a7876f91a21f4a3aac7d10b2a1e5a3a7c007087a2ae4192828d122e17c424985fb00360b6401a816d004e03345ef830d03860aca396c18f03611c361f9856882ef001c1928139051a245c37d8ad1087a2ae4386872d003605da3a1c007087a2b2419286fb068a2fdc0078c2101a60c3c18686c100651cb6003843d15720c9409c828d0bc6245c11886fb0bf60cc628980cd15da133209cc28d0c36233c16d8ac113e62044198821b0271035e30d80d715811ca661882b48e23003c045896e8d6710f45bf84cc82ef05dc01a43618e221d8200fc01f0d660d82212c3bb07720fa42124325864a15be43987d8864b0c94003856f091e212c635815e8adf0c9400387290e5a006c2b78b588e6f1f343eb456f8e4a15ba396c62513f91ca619289e50e4f2b3c3ec4725850e0392391c7770fde1b2c3d44721804e0fcc3454711844629aa386cc6b000d1c2e12c88f08ae305b42b8469d8ad2185c1b586508b5b13f440884b313210c96003843d115a0c922c8c43d08ee2a442624325864a2d622c1c1fb0361157e553800e85fb07a417e455d87e20df22acc1e514b10fde62083ca87b310f41178231001e0f3c1ec87fb0c1221c21eccbd7185e0ab2192c7a90f960c94312800707b222ec2ac43d987b20c943128007087a178c1108c8314d50f661928625000e10f42f18231045e17ec00787d70f920f3c19d84cf0a26033426685910ebe1e1c2f58733091e01640928797083a223c1aa847306a50cee49085f309950c962fd85bf0ca2160c30b431f8aea2e7209cc339061e04e2003c0070f6d004634e8602800f2d6418f800705061794008822905aa091c4d9817102d20b5411485fb182e009c287830f061a03dc019828f879a094657a84ca830317b42f5828f0951001e3d487d9063e179400885fb05b2158438687110302305c4b885e1044208c43b087cb001e137c19d83cf0b5a16dc49581ed0bfe03342af87170e32133436486eb0a2a289c217863f0a720f640034181864a1c443868429063e179400882ff061e0c343b087cb0e9a00cc26f822304b605f41fb825103021a4438b884d0db617fc5438279085e15742af88008bf71c842fd43258e221c3421485e500220c942f0822f04621f2c00781c9079e16b4368892b019a132c26680f30a2a26ec5ab89770ea117ce066892a864b1c342f28011063e234c38585fb05b2305c187830d031e1d843e58325006614541e68af50be517ee57a85fa8e231c343b0871110e51c862e08bee8e23179400887cb09be1c442f0822f0462003c1e785ad1256033426584cd01e614544dd8b57103225dc39a4711863e179400887110e1707140b18bf3135e24ac16c870a8e231794008831f0f96234c57b85fb05b2305c187830d0066063c1e683250a2a17ce26284cd019a144a192c28d09be2d5c40c87350be6005c192470d863e234c3ef45ad879e0ab44e085ac8d6305bc5ad4675885222da32ec2e10cba30f4007465d9022227c2e28992863f0c7c5ac465988860f3c4908bf5175a2e54564464984521772318c22902d230da2edca75001d0c7e18f85e5002208a42ed85dc8bf717041e48bad179624845ca83c3099a034c5e645ef8452298c532824702e2019c01345dd8bc62a145b745db845205a40e28bf30b8617045a545d58b7e2fe42b5431f863e1eda2c1c811037a2e745cb8575897a0aca18fc7d90f120c7c3e54559852617b2235c7df0ab21cd218fc46b10e50836183820d063d11ae3b0858b08d5156626f85fb0bb22392235c7a90ab21cd4092826f00b210a403e8a2f08da19743fe88b508e215d42358a988ab31dec3cc4555819a0ada1afc86b06bd150e569865088db28ac31889f6879730ec30843858cea1d6a1adc3cf17d10d165688c64863b08c44c4879d158e01320aac155046d0c6e01680d1098e13341f289ab0a260ad407b8ac305eb0f3c0e2800e85e712842fa41d78eee1d840eb82f30c321562179cbc7050e) (q (ReplayFast.packedGroup 6 0xdf439c87df03f608042eb86c6840317fc30185b90eb107ee38b86c916a907de02580fd00ea149c20881e197b617440e185b50f5a2bb209cc1fb03ee15ea09bc1fd040215ea07ec075009602e620784130af101d602580fd017201d2087c7b70ec2267c39a40ef8f521d8c3db40b983de0f342e78c5115ea2e442624075809603f409b80b9055607141178139087a104418780d1056a0c6c0f0807505462fbc531407580961044087811905fe0034004807501de063e3e985970e9903be4bb80ee80eb043c08c82ff0096082400e818f094a0d5c03a80b2831f063c2cd41e1809604dc1558411021e10f4006800903c22acc2508a670ad615a425d81430a9e0ea42be431b838a08bc09b82ab0822034415a810f087a003441885790af6177c25d8399028615b425082e58752153a155c2e5078d04e655c80b981fa04dc0258af501720fe409c841116a2102400785c3079e00cc2e8871482732bd409c855e8207008c4d440fd81fa040c02581ef879a173c4184103820603f457a83250bc60aac00740fd82060d1411781ef0096104418780fd06350a9e3c486550e9903f6025841101a20c3c11782ff038a0ad407e8b63054216ca07ec2b90c4a012c2f682570bd610f400683c914c60a9c1cc84a70f521f7c3e584df01f90a9e2be87ed02f20a9a18dc8ad06350d16081804b068a0c3c208434583de040c025841101a204e400784450689104617a8891106615ea1a2c8ad098e13344d583e5079e144c00780f704620ab63948ac283df040c02581ef045e0ab42f142a78f121d84153874c855b08bc57f8633038a185c15a80cd0ff507be192800f0886178c0f784fd055907be26284c701a20bd41a7800e8207012c08180d716a207bc2e789d10af20e5400741ef83de012c08180d7068a035c20485c1125630b40668a3d0bc216a426640d781ae0fde30d886e83df012c1fb81ef0206104440e804b05ca0f1c57941ef8206207453e81ef05ae25c400744118c362b021a2c34508110a9e10986f082070a9c081804b0822269418f83448823012c15383f7903a173c53e89d1001d0a9e08182a707ee0d14025840985ca282401943f7854e2d4402582e514fa003c1e3c9d10ba200ca19dc38d149d0a9e153831f89f6194440884fd0ff606f418f40fd81fa088c3b042a7867617844c185c50792185c15384c88677178c60a882b0b8e185a156c7fb05590bd62be8aad0af108261cc87ed001d040e0258103087a2ae42f18231001e2cac1e786b28207012c081862505ea00bc01881d705e6082419bc5cf118d08262f685eb095208241448c83135629ca17ac1030c4a17b45a881ff13ba0bd41498c19066e0dc4386433798320dc42e088e118250bd6081862500962d440ff88fd05ea26ac5a88971001e0bf61c683690df90bd65a882e514fa00cc17e800e83ff012c2f685eb09520a2464181e1001a27bc1b581fe83c30e640f0883485e710342048578841320742628443187224ba0ebc57b082215f2081c103041217541fb85bf01b6075c30686f70aea16ca104c5ad03af16fc082856906e21942081c1030baa075a0ffc37716ea293a0f0cc390af9075e2df80db041215a2081ca610b5a207400783c70b961a7205cc02509de07ba025c0070172148c025843d15b2040c1c58b9a8207001c05c852300961c9c21e852315b22ae4081838b0abd040e21e852315b2122c2c88a910aa902e600385e5058a02e408181d70ec2187c14182f28173001c05c861f09ba0b1205cc0b9066e001c32c82f503c207fc53185cd004230f43aa41ff89de0f245e78253062a07fc2da42f58bf607842e18b911696070c2d48bcf062907865b38b9703c2308c18a8b91088a0bd45e7433796b202e42fd8c1883c32d9c5cb83151722149c0f740b981722d62077c18f0fbd02e607782ff000e150c05c81e10fb21e243b0874d059a084c0be86f083c31e3c3eb418f8f521edc3c487610e6a0b3434c40b9800e03bc16280b9031e081c0ff8b670b6a170c49583cf172203340f084c70a2a084415c833684231ca453b8b9883c300b40188af502c62f420c7c00701de0bfc16280b9062a00bc29380d10ba6063c2e18b9117fe0ae42f9418f8a4e2e5c5c8874e8173128400b829101720c5401884a1002e0c1414888170a9629ba077cb59000e0b14250854301de0cec00c8211031e00c440b85490a8a20740f0433b800e0b140c781c305fa2bd419d87ad001d0cee1e7836917ea2b5419d42fd845e2b344e8418f800e150c22e40ef800e150c16280ef031e1e1c3be41e18f3a08bc0df82af056e078406682fc8f0f00c40e18787040a1e343ce87ad846222723c6c78d12e11e764f78369001d1e1e0e1895f04621e1a3c6c22f03c229a23c3c1c313a216d44f7834b001d1df63be89dc8a8713c42a1477d8c3211760c780330a4a0f3422e855589e61bec5c841e18dee15545f5418f8a4e0b92077c0070942005c18282910c32063c0168a6f0a8e2d4404880ee831f077c0c7816312f207840d942a394c60a8c15083e709911d560f38be68e9f20745e782f50b5d17ce3d487b70be61d823a1c00d13dd0cde3d487b7066e1d8239bc3cf17351bee0de892b0b65196630c83f68be71a6439a45438c32150c30a45538c3e21ba2a6c2231561117653e881d179a17cc26443f9972207ba17ec2fd0ad5) (ReplayFast.packedGroup 6 0x11634c8017008a1b8a303c189043206c21f0c0790106003c1c683e10886181a330c0a10d320a2c00b8b3f01460934330803301060464007832f071a1bc60cc857c8dc70e4417cc41f076d011605086990daa0a2c00b8b3f0922127425184a706ca0fbc007822d00920114464824705f20ae416a80790996181a36acb8d06e21f9a303c6070d9b1f442c987da8c0f181c38b88b90d9a164c3de87b314521f1a366c7bb0f8628a43d74607812a181a34cc01705161a3642d84a70fc11986018802d043206c4448832e8cbf0a2c00b899707760ee409783e90c8320e459980268c7f002c048460581061356096897a895f164c3ee40bb8176126c1b98887136205a413140bb80da008431f864109aa02ec1258169095e256428088c084c710e413144af88ce11841b682638876003a05dc0bb0e6a18fc3c484d504c601b40108023057223e453180f90dc61f7c3bb87ef137a253c2138439087610dc11387b7001e1f0440d81690d2202942b5886b0d3616dc14f84af0c09135626a8641115d135624b87cb088e233424286410c7e1e2405d873500da008c3e089d70862135448487df099e23e430a85e9048d190631f878901761cd40368021088e17840fa836d17e211944d887c112b2140446684310fbe13543e5463f81761cd43cc806d0042111c14189cf0bc207d41b68bf108ca26c43e084cf0a02121446684310f96275c49b45198f8210c426a40bb955200740368289093e2c2c05d45058a6a1edc4eb863e86b710ac3e042cb8be2057e14682cb00ee1fbc3c482870ec21ea414887350eee0aec34c815f0f6d0b2e14387610f520a4439a8059051a1e2412b87c105961f2c27187df15e20b3426c835a85971ea4215820c82bf1d8411187890e6a1ea403b87770576141434187fd11ea01e4445815e841b1d8411187890e6a1ea429a812509a221e436388510d9a213428c868d0c7a1b9c165820d11e6251a1d2c2870e1d0c062c487dc813727ac39140978eee1d8423482bb06021aaa00ac7890e6a098c092807d0de2025c3bb88f7014a1a54349851b0a3a198436a86a9013611c4106820b0ca619041d28014812f1cd409282e100ee13dc62286170dfa1c3414385e90e9a06dc105804f0d52197c04b470d8452091c532806d15d51bf603b82e109ee171430b46f185fe1fbc43e82e100ee033427b8b0089ab14d423487c113ae135448446b389a22422355c761021e1cd434986a91359052e0a585e103ae15ec2e885a5058200ca0ddcc5303751a8e50185830f6d1a863d48c5f0fa51a7613187308ceb16743b245bb8b76284a32cc687123919565c78bc4849f0c0412c824e8c73268c3d0463386aa11420aac84d0d0a055422545fb8d46150a2f9c5b5017e15ea2efc2bf181625f22e9c15112b5166e12f859a8b8f05bc14282448b37088c50843578b3a167c39e434586ae0d143ca4203840615ea1abc59306ad165e13287808b071474350457595962cba2afc5890ee115565ec85e68a9723643f1875c8a871f5c3ad8a0b0ee109ae12f826a8a27237c01944c1845a091a25dc28b134d11760928263145d0e661cc877088230e341a9432b864e0cac53740ff886e03fa207c4f70b8e2f52204c21b13290fe6327883c878f0a140ad43998eb60b0c3eb437d8b1216743c943779632179a1abc59d0f210d162ca87ce864b0db45cd431f871a0ed218ec3990af10c6e166835a85f700cc556858285571c4c34842a58936270a151c49b1095082663f8a9a83f725942f141f7820216d202bc81b0d4a015a0f7c5d1149506fe2e782fa83430e6417a4173906a27bc0b9802506ed03f6179834f05e9035e2e885b480ef01d40df80d1023a2f4c57a807501fa06fc08e80d117a61fe4088811b0a5e149c02580770bc608c400783cf05820bf406b83490ada15a44f7892b05420a3451e832f0b4e263a06bc0d70afa293c1a9828d06d617c416c851309520cbc07b81a1016101de03a81bf0a5e03f408e80d70a4e00bc28a807703de0dfc1cc834f0582133c0fd41ef80ea06fc293852f00ee04740688bd30096046c28a85790f5207bc00782310f5a01342d5804f0582133c3db87cb03ee1e620ffc7b50f2e1f240fbc63911f507be1e7835303ee0b0203bc075037e14bc07e811d01a22f4c3fc8527023614540f7800f046201344c48c2d009e03d41e4807705821ce426788d707d62c0c1bf87a90cea1eda0fdc7b70f961f7c3cc87d30b7224e20fbc3ef06f907be1e78075037e03f408e82c1099e03443fc852f0a2a195c0f0c7a90f6e1d8440c8734837f01d402581e10886111421e81bf001e07bc29941e180ea012c0df80b905ea07ec29941bf8096149420883c70a4a078207ec075009603f40fb822f0bc613040df41f7864a2bcc0fb832501fa01d40ff80d1023a003c18f887e83ff012c2f1832500ea003c10082f50c3213c41a786ab054a132a0fbc0fd00ea012c0fb85e1098207fc0dfc1bf023a2f4a0dfc033037e104415b41ff95ea07de55c81f683f70e5c5cd41f781fa01d402581f70c4a07ec2f18231001e080429782fd03fd08062998b2b05e907ee0fb80fd00ea012c0fd853305ea10446108b2a83f707dc456807501a20804007804b0c4a17ac2f6852f03f60e3463d84a883f7012c0fd8a4e8403046c08e831c83f714bc28a83cf0dfa0b041aa84cf07de))))) (q (q (q (ReplayFast.packedGroup 6 0x227c114802103ba22bc20c4145877611d411482e10c1215d4519814512b2076412584570bc5051632a814503b2003c283857114f215a2283c071004e1a2c51843bb85c218541dd85070aeb13dc03b43bb85c218541dd8229001226142b8c02101ee28c2283c2e10c2618541f983bb045228cc0ee8959004e195407b8145146111d611482e105122934122824700ee019c02f841903b2009c23a861307e6185223ac22905c20a241228a4d00ee091c033805f0832051423a84d58882178a20cc22905c2106223ac6190f960a241708a4d00ee1f043d482290f6e11d430c822905c20a24123805f00ce293403b82450ff6227c519850d07de15a455044758d621dec3e9879908bb1074451441f8c361e2220cc74512d90fae170828707d3171438643d9880a10921ddc2e110850ede2dc897485e30bc4309439189a210ac4284389891222121c1c425080e0eea1bcc7a909be1f7a1b1c47502360bd21aeca2313a50ca600c83bc863b1edc045c73501161e22189c04f00d611343d443038c3e128418142f397ae176a129c49709c9015e3bb822700ad090e3bb80770f81015e3f787cb0f121f7c3db87350eee26dc02b41fb948a0bcc18e41c7939a1f7a0d1c443088a003c0c3891a81130ad4157811504a5020e04480830f35029650e844f0f2e0d743e8408b814a1dda044c08312c500f6111803c80df00b424285f1051a071a016c48510d218642f88c6b109600b4044806f0116141c27b8485086a178c0d180b90a62046c23d839706f2118c0208b2c8347121421a884f106e0e5c02383791659022e0378c6b10d212142f88619005a0224425843514a2253c045834906f2008c545408b886a11ec23b811b034501be434806f06ea0db4045894f01b605b40b180270353018c007411782c6036a016cc6b10d200b403783730652022c4a7824315f5022e4ac8609132101be4348a5112b218242b8402d890a212c6358435005a118c5448b2c807b0aec4fd88ec805b31ac242884b0be221a412b802d007a20a41c788370c3201bc298811706260dbc1b3808b033f194440682b0811700f421a819e80df00f41b786190c3612140db852f009e05ec0378ad70f121f2c3b087770fde0aec4fd81a880df0f643288c170e520c52016c485109631ac01681b709ee106408d8afa805b31ac242884b0be200f41b3825710d2186c21a808b109e0eb403780210a12253c5d98afb005a087c0fd406f807a0dbc045884f15d20d9c0138363090a10d4007806f08c218245d14363886a208a045c0790c32186c242843502362bec045853108c200c4306831512820a763c487cb0ec21ddc3f788f50d4a06a201ec485007a0a74194432d9752009a195c1b709ee0d8a194c485086a1ab441b429d890a10d40d18243805e046c450884e83472bec04584610016141c1bc403d886a118c596803d001620dc5e0847a811329244228931007a02240db8531080a104c0d18b30842b161c3ec41fd8f822bc440a41eb873e1dba0e3c62510d106d62c687d882fb1f640be8a98833f126c1b385e303ea1d84110877706e61f4c2f584e30be2186c3e582570f121fbc15d81a90d521a9c343869b046e1c1c11c81510e9a013c3bd8461036e1aac4ac860d0a12182436e829d036a07ac0cf883f042906a63c482bb07060a9c3bd8734830b0b2413788f31239025604a87bf0f9213443d34119933e1a3c22e40b7823614ca055c7a91406113a051c7dd16ee179a050c38d06d20eda022c0a1093a04640518027008a02dc00b828b0c0e128c055822d00be181401986d512f60e44371857507e206140d881a905aa02fc2d88017016e0a2c30380ab00be18144cc41a9851602ac02f84c0830b0ca412340ab8232028c01380b70516005c59f818501560e34007418586ca003a055c1190146009c05b828b002e2cfc3038045001e061426a80a1015604640518027002e02dc1db83ed093a128c3f3857503520a2c253857d038e090c0cc86fc838f028c05b828b002e2cfc45581c6835304640518027016e0a2c00b8b3f0c0e06a40fe805f001e0e341b283b685f317841a941fd85d601141458017119225ec627822d025a061400741a985d60fac1f68616830b0d94019838905f10466022828b00ce04bc4bd40b7802e0a2c34680a1808a005c4658119084a011425d8017051602dc02f80a10352046409681850656003c1c6834f0066086440b8035036205ac55681fd004e0fb42d8432b982211f208cc1a9008a2c7c19580a1002e0e441dd841f02310cae0188045097604b4145801707d226d4195832d125a1cb21f4c0170516216c3f041a9802e101402284bb025a005c14580b700be232c29981851822005c1458045097604b40c288cb03520fa20c2c161030a00ca1f4c0170516011405b83e180be003a0d4c533087e11ea08cc027014705ac10d81a881430a2c033812f132d020e21584290f55011604180450516005c42d884b0fc1020e022828b002e181c04180330722197c1dd805f080e224c04840838516005c59f804501060464096800f132e0e3403383bb07720fa441c8c4d004d01161458017094e128c050849d09221a6459f86d5008a00bc33082b905d60b541f08838808b005c14586990c0e028405184910946129c0198391008a20e438986f104991c4e41c8091045a232437ec6210671) (ReplayFast.packedGroup 6 0x614322409b82aa1d8419087cb088e026c148828d02be1cd43c4848f00b21edc08c807d0fde11b403b89d68137111c0aa83210f96083403b8973013508362238917140605543b083210f961f044eb84d1041a1e2430d89b50739055614385ed02aa0a8c3d441558c321f2c30d8287122e1edc214815513ae25cc00a4155850e245c3db84290c360552106c317088e17b44b986190f96055436384d10f8201dc04d415592e6245c01f831c824317a40af40a58dd21b9c364886b014a2a5c50f411584622a3a086c28718e5030e03b850b007e1d843e587a900ee142c1a7803f01861e243e08735085609bc10640c398d601dc285834f007e133c4eb80830d8e01dc285803f01861d82084c2b5055e045418a40c38f5201dc3e08077099e020c3e589d701861b4437387b708de14ec03c812112ee0422061c7b7069e1e2414c8077099e0d8c28580830f962134481835509c210bc36c89d70c120554164833f096a043406186690c6a277c2b487d2821b1a8c492810c867f0f5c19f864306f60f0420b83fd127a29020aac259109a1134342822302aa199c48e436380ee142c2f682910f520d8c1a7803f099e1f0421586c686c71ea41a780770a1600fc4eb87c10f961d844fe873510f2213437388650f32133c39a83518f9624fc3c4434f80ee0fdc28540b9892e02e423088eb03510d26111891482ef29f40bb42f98886217a0ffc1c51865079e21d843903a2003a0d7c18b139215ea0bac47b06c611da05cc501164502560f3817480e302e417a40438bc228fa012c0310b9e29ea011c1ff035e24b411f802307ce2ba420c402383fe06bc496827f0be2219c30f8129012a0fc401185e1045a003c1a98411072e12a2011c5c1004a008c4968a3100e2010c49d409583fe06bc496823f10ce187c20f812904fe0d2404a82450e0a079c2e64095809e2bc404a85f10b6e08b40078071004217343f3836906aa12a423488cd08a21b2438b821a847f07bc20f812900ee2bd449d800f01fa0f3c16083f3164a0d220d7c1ff083e04a413f85b705d220e415082d512560f9c0d789430bc611144a98af4835f219c16a82b904fe17c430f81af091e1dba0d7c9d70fbe020c0d7871711721d443db41ff883e04a42db804508ae24ac02f82b910720a8416a83e703fe31ac372823f0c721edc17c87970fa21efc22e87c885f306bc38b86c907d508fe4a181a30bc507fe20f8457125606220d7c76b0c010626022834480bf09fc1f6805f0312003c1158b12831307fc1f68351156a07fc1f6804504fe06242bb81af015e212c23a41898af607fc1a7800d03122aac11489c483ff15e41f68129008a107c22b892b0aba16dc2d2827f03fe09142f082f9167107fe02f804f008a058411f800f0bc62a142138af7087e11d437289d7012a18e40ff87690899121e18782ae87db09fc20f84570c820f9c4958b0518ca04a4022855d0b6e09fc260827f189e01141f6824689030c3c01943ed801e08a44a182f906fe2cac1f686e508eb1f7422cc59d0f31115e011802105d2019c5a285cc883f16fc20f84af0fa503f601980fd0901107e30d8866825304a419683f107e6115c20f818702c2053c2d3857a88af019421d8464883f04a4493800e87db275c3cc87cb0fbe071c49c87b6865b09fc4e7883906590926578870310d6086e2ff87de825304a411f822b0bc201b4035806504fe003c1f68249004e086c0d9801b071a104420cc5a50af10fb61f88367004e006c462424983de17841f38a4706a610442bb801b035d04a612481ef02522c241a442498bc210ec21c8b0d04910d2613f8b05171a1732094c27f160a16fc3fd86af0b8a2564464824d189e1c342f0822d001e28d42328367069207dc2be85cf03322ab409480fb022a0cba1f5c6a116a90fa606384ca877713643d4439d94061edc07788130ea10d363d484d90f810ca62438032837f040426282c10a6628941f881be857b2e845a784ca849713d453641598c5a056419e844e817f02fc2da417f850a05bc1e3862902fe15b2100c4c505821504100424189ea310a0eec5e106da2cb20cdc88106e6210452a83bd0a920904233418d8ad615a40cd845907de26720a2c5bf0c2215a41f788be807f00fc1148a8f0f6e0eec30c814513ae00fc23a822905c2107c3e587c10e6a10c40c686b30f51063621d8065048e17a423084cf1211051601f800b001201dc21b865c807f0eec30c847504520b840a2889f03ba0ca420f818d048e00fc15a85a7038a003c03b85e3087e0d442bc87d9057a275c04187cb0f521f043598734831b0eec19481dd00ee051444f861b08ea08a4170828714aa17a41f4824b007e0ad439485a7038a06342f1857b001e10fc1a6839d11a90fa611482e103ce2a840ba896d056a022420c800d022a008c18a85b500620f42194c1450b7e227a0eec145113e0eec17081dd09661724036870d144217a42b3846683bb07740a2889f04520b8422b83e90a0e0ca4013806d038a28c2194c47507e20fb41f583288a0f227c3fd85c500da2a521f4c3bb05c217a41f44457877607740a2889f0c36186411482e112da0ad408a8457048e1c3452183e707e210dc2628a51137e0c5222bc229056a045452a85e901120c545a480310c9a115c21c8435086e15ec40b8a431476119a22bc45f08c20fc428741dd828a)) (q (ReplayFast.packedGroup 6 0x81e24c84e4829b073c128411d8fba03c407c85bf065201d449585b70f520c9c5bb80cd01b20ae40ff82b3023a081c1478533006610f443f814c840f047415c8515099e081c39480330d820be2103c4b9099e145415482f90b6a081c5ef42b38572145415982b1038616a42f084cb17be133c17cc5e70e061c04384884d116a1bac3b087cb0f6e1a8c2ce82cd0b12206409342d986f21f2a156c59f0e7d073e5e9882f106103c649580cd0b8603c207cc5bf0fbd03c621b84f50e6e132a03ac329125603342e185bf0b6e1e2c03a82ad03fe0ae419b892b019a0ab40ff80f909920f342d285bf0b861e2c03a85c105b2188c07882b905f20ca42db8a5b0aa2108c1d783b309462c5c2bc856d13b62e240a881cf0fba21843b041cf93161d743c28223039d0cde3ef87dd064f2ddc3e585e706f221b2156c92b019a0be440685c30b7e05dc193800f054203dc22282ac865324ac06685c114c607fc324432782ee2bd41e684cd01da034c01383c3001d0c8e214885c863f0da418f4321826a128c2a742e3866e00ca093c62f120614ec29c8433024e0fec33586b5070d04a6094887a83c30784171880f13d1078651c861482e717ac64189dd093e22f40b989ed03c10c7644c823685f717ac2f8828d0c490a6e14d8892839f1fd416681cf12450aae11582aa85930a1c3f5420d8da614f20cac1950e99069e3ef879912921f4a08bc7350f1211ac44a862a81871f2c3d487c101861cd208ac2cd11ca196438b40c384460e4204dc09b0f5100b60168a1918d6030c08a811700361c942df80db0ad20dac1a5820c822f10fc006800b091e0e2c23b847b02361c4208ac115005a2794061802d009631ac50c8917091e16fc06d8569034e32141b88ae9005d045608a8117001d030e01682c9022a030c0078a610417061c41f40c3859200b450c80c3087e0e5c2bc829b041616fc1b588e10f720fd2164c02d059215e43f6844105362792164c393005a2792155c22d16562be2153c7b708621f02151c04d001d0a761ad87a88537123c1c98599082605d2148c8fd003612a430f828702de21ec0d981e3052108fe2f885ed09161892118c8b3046208fc43d429182de2812017c3d9084a11dc23e802f160d093e24789190726224c203842484630034646421f82de21ec259860b18090186030800e843b172c424417393de17b414989dd15f205cc1ca8b7483f30ccc19c81f90439084610680770ca20f44082840d01862fea106c5b3190a1bdc32880c30209082e4f280db0b7e00fc32885690c2e2df406183be829b0844394814d10150776006891a836b1f7c3e587c1038e25d448f8a0c82a7054c3a681b5054a06520a9c1b50eee111c0ee85690ad60dd41b6815102da058c013800f00c6118426785090fbe099c35e8153041507760da82a50f321ddc11285610b6e236c49585c30fbe0b0c0e687170e321c6c34386eb0c7a077427c8461009e01a411c820b84ba1cd20eec6930d0e1f7c55481dd0be2125c24287cb038e275c48941dd8e6a1ddc1618225046a095c14682390fde1e240278a9b021e253c28087ca836b1ddc21b843504c61b743db81b51552058c39a80db0ad615b43ef85b708a60b0c10685f10e2e0a3434988f70f1106d63bb84370dba089411a874d036a1f7c16181dd0b6e082c2b68151041a1c5c343823704ae09cc2f8849f0e69083630087de841716dc3a684530bd617c410682570c3e1e24109835c83bb15a42b58c850dee1b7c20685ae836b16fc06d8569190a1bdc36f840d12b905f611a87d303ba082c21b8263043e05f446d87de82fb08d4105843704c6087c2e081c50f8217843a682570bee03ac16c817d12e2121c229830d006615b455281d70369087e0e28569030a1b7c53340eb8f120b342db892b0fea1c6c31e82a705fe25c40758bd283bb08d412b87d3088e2aa414687350f12087c55c85e30462003c1b681dd0ad2125c46688db12561f2c3ef851909f20f3c438421f8f12178421b843504c61edc0e2816300fa036c2b5814f0fbe2bc42db8179059a0aac54c420b9572082a106c2350bd617f4312828d16f205f4131820b864a27ba0f0c1d70afa246c5ba8742836f00340048c390ad5067e57382c08303060417787ca830311a422388d30f82186c2688517033e14d423484470c3606020cfc65710ce07820c9c5570ab6060a0c2c5af081a16ca0bec5eb0be20c8c193897082a71ea424f8565093e02ec3b089b106e6088c07980f70ac21e24166825911ca1c5c38d86870d2618f448e8aa90e9a00740a980b300f205f42b983250eee1fbc0c9824e802b13443e084470ec2133c00a843d050e212c040801b030a131c5bf839716710616296852f08e60bec194417b810212a20aac7890426049429a87c113ae1b7429d86e70dde1b6431e84b70df20a6c105401594061edc01f8535002904e63b0853502721e640408c81091e0e4c00c83830af104e63b088b3073e006c3b787610b421d3443d828702de172c0d98139043d005618e801513ad04660258505013713443e0408181361ea424d85f102aa1d8404d87a9093617ac30d878904b200b43db83210f960a4439a807d053a020447f81b706de0d9c027817b02320bfc0cf40818f9604943db807d04b2088c3e089d7086224d448486d10dae22e426b86850d2e18f437486ed0102) (q (ReplayFast.packedGroup 6 0x2e613180b8807b096401e40c98bc20af2063c437065502fe21e81a2816308ac1644065886e092a007c065001d0246064800e811f034c00740498092003a004c0090121023626c873e80eb2a0450f4073871e124423e406992560612031c7c10f521e2426c811480af05f403a404783ce0a92020c069093e02ca01ac229038a05a44b88b6b0211009645c8750803b170c0268035004a018c00e811d000d00760318025006a01342e1892b0082047460180bf00ae008c14188670be218a457a800f079e0bf40238201095200744dd8533022203dc05840578b8601340128063008216fc01a862511fa05cc02b406381f21f7401285bf009a039c2db8777027e1e2403185ff0e2e220c2f3859d0b3e095c3cc870f0e99018e01a87cb004a01342e1892b0b7e133c1bc843700e62fc403681f50ace116c23040478886301a020c43d00820f3c603839717be2f8406b404197262512012c5bf008200943ef40418082011c21b85c3009a01cc27a8035125614dc2f180bf029608cc06580630f1611845a380d90a65009602385c3009a13d449585b7004a01a454f808d0fba023c2ce8752811b19d43b940258b86011c27a8437008200940a585e2804b170c026804700e613d421b8041006a24ac012800f0196018c3c5846508c20dcc255877f14a60bd2023c5bf009a039c2db808d0056011c3ed87730eba1e9439882c3044a016412e8a16808f16dc2df804d0056011c063411f89be18aa063c7df0eee1ea439a874d0ec209cc02c8a36808f16dc2df804d006a010401585c3017e039c49581ef0066031c17d814f0952298421e89450a5e088460384cd098e20d400785a5099e03cc0a880470af6047c0bc82ff02a61e9c3af87330ef2097443141538bfe1c5c34387a90e6a0d243b0414f8b7e00d417d804d0b6e00ac0a7848f0fbe1ddc1bc87a90e6a1d8431d87b6829f1db43ab87c90e561e7c02c8c6e82572774091c6570c4900ae0158035009a2de205fc3cd0b9e02fc0eb402b811a16fc3b0802b0fbd036649580c707d2131c2d2877f0af100961e68024805716fc0498035009a039c256892b01b216dc59387170e321b2437587dd0eee1f2c1bc87a918d6320c3bd87b70c4a1e642178317083a244c091853f0a3a146c335802b0cca031418585bc81ab07bc171408d8ec216fc3ef804d0eee16dc12f8a0a808316fc01a804d0b8624ac2db8041011a16243b887a30fae1f1420a875a811b13d406a855f0fca073438b8883011a1624499872e811b01a454f837c8083010402587dc8083170c27a87dd0fb210dc29b8c5c806b002c020808d063200d452b87d4806b170c5c8808d086e16fc095892b009a0104039831913fe006c2db814f001e018c232856702a6095c01a871e82a716242a1414f8b862e44046843717720534019812b1256002c18c89ff02a6051c0a74153915e02320a7c01b06ae1bcc14a821912c905365c8819e8257170c026808d023b01cc21b8821114a003a046c0f104ae02340058041009a04743ea81ab0eba16342c587490e1e1e5208ec0f104ae023402085bf009a24ac2db85890ee21e8c3eb87b1085216742cf87930e8e183c3f285fb039a09dc09987170e5e1b2445c84a30976265c03c804f08e2113c1bf83550d75044e2c487d8811b170c5c8892b087a2efc291808d098e0f3c07fc0cb001d03c6020800b01e21f5442c80410b7e1f5c026877100161f5407385b70c0229fc1cc87830b3e1d1c13f860e81e3002c18040e784ce26f43ba408d801601042e18b91009a24ac2df85b7087a148c5dc84c701ce10f429184c7001a229404686f5091a164423b854f0762044c12b87df0fba1ddc047ca0b0ec1023623c847f09120e6a020c041011e0f342d28513011e16940468041001a170c5c8892b0256149c2bd8143106a15b42bc83a90756153a047c0410b86013404785f30b9e2acc019408f8382035a046c0410b862e444958437177202341f4808e811b170c5c88437177224ac4ff83190082003457385a90b4a00cc0c5808d08be2fc407f877f0afd02362b3814b029d01062e18b91009a24ac020843706322ee4039800f0196018c265841b15ce0682039c437079e0db412040418b862e44020800f14fa2f741e7808c8083170c5c88445177224ac065800b099616940658b91088a131c29385230a2a00cc22285e305ea292c116837f0fba1ea43db89d908521ffc2f3400b8b862e44026892b0b7e01cc004800b088a032c2638bb90172148c293804b127606842f184dd0082187c2a382f701f501ce2e18b9100e6003c2218a7d079e2f7405c804b011b04dc06b4073809a24ac2e0811d00e608ac0b48a5d05120a0c188808d009601b4129408d82d208ac2f181af128a10dc078892f011a0b8c095811e823b170c5c8804d1256170428780c704a6012c0a585e30986023c2e78b1b03ad01ce2e18b91125601cc21b843d009603c426483cd0b4a07ec2bd857911be12840a180330ada04ac17240f18a4e149425f808f80662c3c06b40738b862e4449584cb17722b9c2d2803311be012c4ff8253009a01cc24b807582a61d82026c04d01e201da026c0750a2a0ca449580cd0b8604742918b910a4e149401981c3029a12fc1e785a5101a257c5a688910fba1edc5bb82a9001e013403c808f0cda081c3d442a994d2058c128c59f0e99) (ReplayFast.packedGroup 6 0x2d5447d875100fa07b41ac80530a3611c410786b681f31ea400c830309161fcc35087b718fa1d8203fc0f10032012c16580770eee1ea401887d3099e1fbc03f84f10942122c3ef802f15bd01fe3c487350f5200643e586cb00fe23f4312813902f503c600c82cb0062129c3b7403180561f640d38301009604a427a402b805603c4091802b01e21f743c48031099e2e4427884ed01f21f7c3d48761044619fc39a81490e9a168c3cc84a302220f2c3db8355064505265c8812982da0552078c031003204a45c8816d01e215aa094c7cb025200642d687df0c4a0bec2f68c83003a06341b0849b0f5104a600c85ad01f20432015c02b01f205240d78019074a04a41188180835f061407ccb9102e20552015c02b0e6a1d8411181af038213dc27a818501f20064146801b081107063b0822300561cd40d78031099e1ea402c8149026f1f7c0c28077026d06be01884cf172213c427687df035e1f742a98018835f1ea402c893307b6243c38182b90586175c213886b0eee17fc55c85b7188d00ae01581a780321b0a015c02b09ee13b4554818481ef2e440c2402b8b5a03dc0c28b9102da00ac2b540f78dca195c63581808063007407b8761035e133c2b5816d10222e4427a87df0062069c3ee40318f5215ac0a887610ad201dc1aa877715ae0b0c01887170d921a1c5aa833118d61cd20d7c0190e9a09d43ee40f784ae03dc0d7816f00321d3413487dc835f06bc12640f781ee05540b88720835f0a842b541a7846a2dda0a4c8110b960524278856b0b5a08740f28c4716f106561e7841117ed017624e805c830b1f742c981458fa6065423a818508ea1f4c3ef81950b6e048c3ee82d9028a1c5c0d38703109a16242cf85690fb21d341aa836910f62d540188393023a2e6a0d3c5e70b3e095c3a6870f16ed05164418145034d06b61868bad079230b20cac7d30f9606543ef87dd035a069e2f3859f0e9a1f9c5bb41958fba069c0ca82d8834f0d543ef81230fba1f2c0a2871712ea17fc3e085d7003a069c3d4844b109a167c381874d0bce21ec5bb41a7832a1f720a2c355028a06561b98458828b220c36487a90b3a11442f38799009e167c3a686d516ed048e3ee87cb0f12048c0a28799032a12bc3e981af06e60b6431b87a90fbe25d43e0801d034d06be3e987df0fba1f2c0d781ad8e0621ac0d641af8bce09c413d8b1c835b25d43e0801d0ad106560a281230fbe16e43e985b70f321f740ca87a905b2069e3c4859f0e9a21ec3b087e3059a286c2f385d710c21c0c0a8884d074d06563ef85b90fa606162db889682ab00742b541458b3a1f72091c7dd024604ae2c987d28247189c0a240b395e2071c30187de806b13b4068852711c500c60598776805f2bc403b80e6804b036c2df8c850ad21b7c1b88369006228d40d540198e9a00d43e58195031e048c3d480250ad215ac1b8812b028a186c0c28c81007e303c00c87350eee321404d815515d2123c01741858e9a06540c7812b028a186c3c48213004a15ac0a8856906d20dc401a81230ec2084412d877715ae0612095c18f032a00942b581510ad20da41b8803502461d343ef82d9034e1d8437b812b0e6a09cc35e877700ee06aa0d3c195031e00942b483690ad607d40b485dd190200d40ca818f02461ea4012856906d20dc42b58171004e05a403081f50fbe066c16c8355053a112c36487170c060ae45cf862510ca022a012c035032a063c09187cb0b6e15bc2df801d02561f7c14e8af10032240412787170f6e275c012412389a6048a0d0c4350535036606c87c082e70cec0fa408b8e6a1edc3c487cb13ae0a9c28c808b007e1f7a08cc7cb0f32046450187a90fbe0b64312819b02e6069a0c0ca030f521edc3cc87cb083a06043ef82d90336069c0e486e71226275c03b801d13a9046608c87a8833706844de418183020d1c3e988a30f81046608c87d8830b1fbc0c241378eee039c161801081d7229c3e540b392521d82044c7610fa6015c2f840758f5201dc02c80750f8100d601a819480c715843cc81c303ee174410a40358ade12840c785eb0e9a187c3c482130942138c3ef85f104ae018c3b0819b016616dc2e0835d0eee298c11480350112169c09b82ce81671ea464087350ad215ac1aa816915f20dfc1c987b7140601f423886d10dae213434b844b11ee136412140638942138c3ef861f0f120b342f882570e9a084c03182230eee1fbc1ae864f1119018e25084e30fbe1d3412d823509ba187c3c4818f0ac217c40be82930f5201dc57887c100c613640a8831b0ad615b402780eb12560da457c813117360eb402480b2835716bc2d9840d07a1068e36e8af10eee18640f04089855e02241018108834301dc57841239082048c07cc84111021894146801901f1067e3db82a713ae08320c2c2bb111904561a88798800f001c00d828711fa18943038bdf14fa04520a9c1530e52131c265840b0065054e068881e80bb0a0446e403780ba000401b414f8a3e148432940f986e6126c1de83b9080603e2043ca010922021a0a5c16d035901ee218852100f611ba09fc11d08f6021e23b808700e104763f68440822b07d44a24099889e198c04c4111872610f4291847681fb18640a240f98c9a225a06cc51709b209b41db40d789ee2d7c61f40d382da140a065c52b010e0e22006c00d01f9)))) (q (q (ReplayFast.packedGroup 6 0x1d844258c61052100ee003802f00160064090803b13ea1cd201dc007005e187c3c4876f006e1f7c166823500160064090823f0f6e1ea402c826f00ea1ddc56b83a0805f17b43b78019000e0c1439a800b005e122c3db807d006e1f7c3d4879904ae0a1c14687610f12088c16683a2806f03f4003402f81ba0062005c007006e187c3c486190fbe002c0d184970032212c2f88761005e1fdc02b87d2805f0064003849710961d8401b861f0f1218643ef802f0e2e1a1c55d81510ad61dba01bc847000d00be4688007092e1f4c49580bb0111002e003802f0fa6002c00c800709da15ac0b1816d017100be0038c63086e13b424b856102022ee45e482c100c600ca014ca6705e5001e00c87cb000e00a455485f1109602242f5873500de0a342b087890c4a04940408799083a067c47f8101018d00a6003801585960062006c84b0ec1001e00687610f96001c24f8735005e1e24092802909361e6422388cd090a006420e80150bd2067c02984370bc600ec3ef8037041206fc3bb8a1517360f3c064403b83c2055a00ac029003207bc003849b0f321f2c20e849f0e6a00bc3c4800d0ec209bc092801b088e233424285ed03be18940bc807d033e2a6404b8695081e19bc3758014801b00bc00c8029000e126c24f801b090a0a1c47e8b3f0c4a098c0f7803f0bc6022c0fa8053001900be003849b0ede00bc014800700320a344f5849b0f32111c4668485007615a42b5836d0332246a01dc5b7003a06d2017c029000e006414689eb0fbe126c3cc849f00361cd422388cd090a06cc0d88151028605e403e8263005e1d84111825d04aa1a4434a868500021bac11d877700aa013c0298a15064a06fa017c007093600640b7876e805b10dc53e84c503ea0f2419640298076001a00ac51501d5001e3e580190f52001c24784a70102280c16c8015022e04343b040158032001c04082d9005e1f7c2538735091e280c3d487cb002a1f4c0148761023e1b2438b8b288053006404082d9005e1f7c39a8a030f6e1ea43e585b90bfe1c5c36488b9089611341aa804f016200a4011875113ae2bd40ca8b3880531edc3d4804b01b1005600c800701021f7c01483a50ec1001e00380150926060200ac00700320fdc00d8019000e0a343ef876f00521d84072802310f5001e3d487cb00321e2401e8761000e0a1c37486e70d9221ac05984a9002a1f7c01782d910ee180c3bb82b9045201dc35887c1053a029200ac7a9003200b435080bf0136005402540bf8f5204e4225804b053902ce01e80070dd21b2400c8761050e1ea43e584930166046404d8b431906087c350403d8f1200f424980bf0dd21c5c06087df005e0b6447240c18f6e1e643d487cb083a29043e0807713ca07aa05fc7990f521f2c00c86c903d600a43ef89e500ee16fc04d8825168500f63c487990f521f2c00c84a9007a1b9c0f5886b005a11aa003c7610f321f2c00384930f6e02cc3e0809b141902ce00c8053009601dc05f81ef0bc607d4006c3cf05820032003c7610f321ea43e580190e6a12a405980530096001c00a811481671f2c04d8350807b1cd43d480590f961e24092803d0eee01dc04d811480ab1f2c3e081c7141900ee24d82c4806f00a424f8735088e23343e585fd0ac21e2410487770c4a05f42f64029805217f401b84a90302046201bc2230bfa0b640cd87a918d61cd402c825d026e1f040618a1d02a21b242b587170b6e086a014c5fd0936123c25387a905b2280c3db87350c7603bc3bb86c500ee22d44eb8750800302cc34d868510d617e41618225039a180c13c83df0002111c01484db0076252c11e86350c96196c340803704ee1f7201dc0290d3621ac16180b30bf209e430181cd07be136c3258681029212c433982250db61afc08840298002111c43585f90586180c0e683df04f21a1411a803b0052064413a8013018214d427540298076050443581cd0b7217e4161860304f21a6c014403b90d602cc0e685b70b7217e416186030002111c1ef82790d361a1411287cf0ad605444a5823d01c618d4325865b0d0204a2000c0b30fba057c00087a8805300a406f89f9029204ec184867c805321ac0e685b90bf20b0c30183df04f21a6c11286350c9604f433486730d021b6c0ae814900760152000c14110d607342dc85f90586180c1ef82790d361a141128a870bbe192c332867b0ce60524014823904ea0574000805582761b82014c86b0bf22a1c1618603039a1a6c112844900aa1b6c0628107005105061618685046a2ddc4a54029980222a4014814082bf21ac1618a1f0f5105262fc82c3044a0a7c4fc81f1039504f60e98647022103760af85f4816702cc3e9886b175502ce059813d01ba1a1416185fd044a052424f873504ba20f40a88154829300643d482d9094a154c0f940b3858604f4435884d0bfa1f040598497091612943d484d901dd04f6342886b0be2095c1fc81cc805300a4062412984ba00da088c563027903e61a0834281e318744f1407f80621f4c25780538032014c554873500621f4c02984f70fbe16e427687cb0032133c03f87890c4a049447e88410ec21e6420e898080ff00c400c8053051a22043b74053803200c43e984cf0f52012c03b85730eee0b2c11380f10e6a01fc1a387df005e16e407c87cb0b2a17fc3cc8717091e1b2445c87b71406) (q (ReplayFast.packedGroup 6 0xdcc00c856d071a01240ce857c80eb0ccc0d2833480e7133c27c824900ca17fc38b8693021d010607a82a1005900660208173003101260098b3b06e6225c050841108021932020c3730ada27bc0a380198bc6004e1b983cb0ada225c0f38073086e1bdc00c80410092119c28083f300261442020c8970ac216fc24d84950289004e2f08501054203b400982b50eed006622a807303ce225c03a801911020a4c05680a9013e0104495407583ce1b0a039c37304c605a42b6402384fe008a037c16315b501963ed890b0e65008e0b7887b02b615b40fa83690036216c011847480c7088c376405d8ca2041406980da806b00d43f383711071015e362868313e10066444801880ab08ac5414053962a0d140788b150b7e036c2b4837506da215406b81ab020a07644ac4051899e0c8a025c16f01b50126233846312b2059c131403d807a098a01fc1e3029500f60c381dc80732c44131402d83ce2afa00fca590211005616a84868013002400a8491003e0e4c065802d1072108401c8bed07de0ed201cc39300e100b60048015003e0e4c06580710726032c2488281008a28b423b802d088209140b28a930ce2160200fc009002a00fc00f8038805b12445168048803f20e409a8491008a0a041698629003e0da41e581f9005a15145164039802a04d40048491008a0a041698039007900fe00a8009026a0114140842105a60dc401ec49105a618a41da838b003d00e63148369003d00b64a68026803f0f8404280b4802b007c0048491008a0a041758015087a00b40978039014e0274500803d145a091402882d2807b12441ec838b114a0f8201cc43d05d609344648051114a07d45508095100900b60048491008a0a0401c88c9145a00b427e8054807300240228067005a01541758281092228b4122843d102205944b383e0805b0bac1408bdf00aa1fec40884b9042e2e041974015808a0024175849105020054097802d0bc208ac0fa8057071612cc23d8095013a0932016c0150012124414088c9014e0274016840500e500b600a8281119202741758245025a011400484910a6211f41c9838b07c205a41694015805a0a0402280150c120152016c045001200e417582810c2e015c464824500ce14341f783e5005a179401e402d8922011401f8aa10b65005617581f900a60bc2004c0150012127403282e700b9002600a8009009600b202ac2eb160204144dc402d8bca0114501801f0bce1c0c42682eb0502015418988c9049a08a411581f5005a02540dd4055899e12bc08287d2802b00240258045073e00541408093062e020c2f38703109a007c02a822911921f2c04d831280ab179c38486eb0e0222d438186d9109a020c4eb874d0f961f0404d87a90f6e1ddc05e85830b1e049a00fc5e50309005614085e5093a01ac00a88c9030900260258045073e128c037805500ea0f4c21080810642007c00a8008803f08d418b85e7003e0a64043834d00c5021e2cf874a80c7179c381886b109a2bc4031408180aa01d41e9806f15e2012c0228235062e0e7c26784ff0bce1c0c00f884d10d60a643ef80638c0617fc03b8063055901de2cf874080ab187402a4075894620e402e806f00960e7c14085e7003e17bc095401f8e061edc4358af10f821f7c3d4877709b2287c2dd8323057e164c11382c701f2007a037c00d05da1f7a031c0e103a9017600a890680ab0bac0228281026a0152025c269009501462598c0c8093128c09a8281048a091c0b8816907c22d042208365071610841a983e50a9d002609a803900d6241c02e82e7023618fc59080090091012e02280510095015e0fa817312d60b4a02ac61300a70ce40f181f8802b07d42f0806b002901460b983808097011434f804500960a04122824702d205c41f08b410b121d1c47080a1015e0c7a025c04b10720ba449589608097011434f40478726124409f4043901207140ed403f8726224c2be83b50ada050c203844102e900f62b487e080770e4c0434037836e110201ac16f0dfe0912017c02f155e0584131402f80d62abc0b58b20804b036c016821d0b7e15a4642802507c62df44ac8c1a805b1754607401586ce118a006c015000e00343bb876100021c0c0514015834e00bc03f8bd7001a001c2fe8015005a05ac64283c91072009c03080ff01f604cc0c2402d80fe00bc00a8af5144a069c13f8bd70bfa001c0c2803500662eb41e48839049a06e40308026802b069c017807f001a17f40b08bd703ea001c0c28015006e00ea00ac16117ae07d413f80070a4e005401682e7029a010c2b5818880772e944e48032806f2f5c0fa83cd0a4a13241e28b61190a20ea01ac0cf0a4e131a006c00d005f0074014c7d3000e12ba00ac16115550036006822f183e299c0d6830f079a00ca006c5fd000e061400a8af5001a2e44406808f005230740a9401585ae311a006c3cf17ae2e745c8400b803a225a003c0070016128400a8019000e002c181878901021f7c00682cd046a12840c88047044609643e985b915461cd401787f5142e1c5c02780510d26139401a87d903421edc087807d03fa0c1c12a820f0cee064a01ac0190016011c63a402f8032002c04087df008e1f4c00389bd15e213b421b8bb9006a00cc0f7871c801b0064005800709420032005c0070032002c3b78037005e048430f823f0076) (ReplayFast.packedGroup 6 0xa015c00107261f9c08e83691671004e0008113025601f401087ef0026179c0b987030e0221ac3fe802b0b6e1ddc53f859f0e7500ae000812b0ad215ac1b8836902d2009c03f8061012e0a8c21687768027000401081130256004c0bf802b0bcd004e000809d0556011c009402b8e021ff40244021800200a40158250803b002400040118bce1c0c426886b08962f0c5c58766801b2d943bb40038006179a003c87b00010016000837300d61274344846704c600e4150805480071c0c4358058800301043b0804d003a001c03680010006167c16687a90f6e179c00280210446015c38180110d0a04f455d400388b201b400e80070256179c02e83930afa1c0c43580530b6e00dc01d8002800301b4166805d003a001c095800b00020d5c01e83250ada088c0a88a07099e0032000c01d000e215c000877680db00743c4405d8226010200ec04104a2017400bc1130256007400b845880bb044c095800308b1016e089801d08b2032c338889280b325d402584d90f3d007600e8072801b003418e4057801a262a029c00d0fe9013600e87de809700342ff403f801a180201ac01d0e9500b600e80568023003416884e900b60042010c59b001b003400ec04104a204ac0258251009a04ac2df8761044601ec01a87cb003a00fc3d485e70e061a1402c802115ba00b40294021804200fc4f240598bce1c0c426842b09a2209a026c12b0ec21cd44998703109a1a14026803f0f51004e0098393011201c2016c01d0572215411b837113c100862df801d005a0254045802080a70254082404d80b215341a482b9009900860378083004101360828151099e18cc1ea403f8b7e007444b8052802701dc105801301aa1bd4572808100f100b600e82db005a2c04036807e805b007416d86171602021c04080830b5220340168a0e802f0a2c00b403585da0072012c42b130d007600e8074803f095c03d815b007d0076014804d003e01ec00e817f007d007e0208029003e1e242f387030d0a1ddc01280db0ba61d8200fc0290b7e00d4026856901b60dc41b4865100ba203437b801e806b08a4170889f006a007a036c08f03fd013622c804080931e2439a877711ee1eda01fc04d17b20122007c06d10f61f9c1ba836d004e003c0c3803e81270e4c57c407b96ee0102037c1bd173a00b40498be48033058c0c38018802f04d42518017132e12ec0378bb3071a01ea043c08f013102160428087004d025604a809a813b01dc2f1409b8116009a026c26504c20132010c0210df5026626587c0812f03fc3e0409589fa1f02049c4bd0f81023e06687c0811713ec3e040898a5e1f02043c4f30f81021627787c081070f343e04081879e1f0203fcaf50f8101de21e87c0807b10d401e401584520052021c077008501f62e188488063266c018407b86d21aea03cc4cd0f81001e003854a80eb001c0914073800e0612031c007052d013600387488093001c3c24043800e1eca018c0070f4900760038b190d3a1e12006caf101ce0034068801d101a023c0e280310b6a257c54e8807079a00b418a403181ce003400e880d011e00a406880cd0062013453384c317de289401380330ab2272200ec0e7001a018c014400d801a010422183cf00e6132a006c0e7101a00340ff8af500fe054a006c0070092039c3ef800d003a0b7453182df0792010c07b85da803b039c024804100ea2a7400e812a80eb039c02487df001a040c03a807f051e05dc57a87610f12010415c880d0bb201ec01380f5054601e408d803303860adc17f870b0d221a1411b81510b2605543e9407b837a07a42d740758fbe010403a800d0fc501d602080e705aa019613287888093039c406804907920f342d582b7056a0bfc016882f0572298c032807f098d01ce018812a80cb2bd4003854b0bb201043c487610fd21c0443087fd0b0901260738049099a132457a81c50b660a840ff4049800e039c40680650bae104c0e78af50bb6133c5c884f5105e0adc15881c317be1f7405b82a3009e012400687a913561e2448783e104fa1cd2032c1bd056a07a42d9406381a2033422183cf009a1bec5d68027078600ca02bc0070d99012600387a70fb61ed402788fb109a1c0c2eb890f00920f840324049800e2ff43ed4041800e1f7201ac1bd0a0500b61868480805709fc01a400589ce09c419185e707ba0d7c381400380160e7c3d480030056280c002402b8056224c1c9843d0afa08145ef847f0dea131a002c7350f6e01f43b08059000e1f74111826b0ae6015c3fe88b5021e0954031875107fe11c408586530cf21ae41c38005067a060c0cb809880071d8400587a90e6a016400387dd044609ac2b9839f0f820a74016804100ae22d402487b700fa1d4403d806307fe11c44eb814f0fe21ae41c38003000a0bbc0ac8789109a1c0c367404980161ea400387dd044601640168893072615f40bc820504aa01e448884d10f9614a41c4404180161ea43b0829d000e1f7439a826b00b21ea400387dd0fbe0d34487402d8ffa015a00cc22f186d004e1058393088211fa005c89706e616dc00984831386126c24e80190fce07442df800b125601240d4802d00820bfc57880728083012444b8019125601042df83730fce004c4e1849d09362cec241856d0b6e18840058af103a206a401680f300e601d45cd87ee8093))) (q (ReplayFast.packedGroup 4 0x24018801109b20032007c00500b6003c0048003004a16dc1c28049003e15a42b5835700860d541b883690042007401d804d004e04c4048859f01f6014439f4005801e000c012802f000a063a009c00f0012000c009818f06ae1554381886b00aa16dc025803f099e0ae4015892a80ab15a42b58371004200ec04280270057023c015813101f5004e0018025002601540954005800a0d5a007c00900e90006007800080ab056c000405380aa0002017c02f0001005600a8000809b0f840004049878e0002023c631000101165c28000807b2af4000403b94c6000201cc969000100de3f380008057019c000402584520002011c2d5000100860b88000803b05a4000401782de0002009c2850001003642c804a80130004001822905aa00342e38008801b063c00080450edd000e0068065000500462c98596801300241ab400d801a000c38f800d003a0d5a006c003002e00342c98b82801b008c0004003809a179c381886b004200340008011000616dc009402180420044001811306ae000449582e900be008a010c00100060044009c87b06ad00463b78003822604ac00580210026000c01285e70e0621ac1dd804b0b6e15a41aa80108007000400981130256002c0108393112615f42e88671005605cc0498aa514be06dc03185b70196) (q (ReplayFast.packedGroup 2 0x114426804f0002002405540018006005c0898007006e0fc402280050016006c00040098006001401284d5156e006401e8047038a062c03180150066008c03481ff01d2014a002c003004a0014016859f009200d2002c009000600940098005001e003402485550e0621ac025859f0119003600780050026) (ReplayFast.packedGroup 0 0x4104a2044c0028003005200e400b8007006e0ddc1aa83f10e06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465318 : (runProg 6 (evenMask 217) (s2465318,get4 s2465318 0) p2465318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h52 h53 h58 h59 h63 h64 h91 h113 h120 h122 h123 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u117 := (R (R (R Z4161 u53 53) u63 63) u127 127)
  have u56 := (R (R (R Z4164 u63 63) u120 120) u127 127)
  have good : Claims4 f s2465318 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1152 71),(R u71 Z1988 71),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u27 Z493 27),Z1413,Z2250,Z3524⟩,⟨(R u7 Z694 7),(R u27 Z1535 27),Z2368,Z3858⟩,⟨(R u27 Z916 27),Z1748,(R (R Z2646 u113 113) u123 123),Z4095⟩⟩,⟨⟨(R u70 Z277 70),Z1216,Z2048,(R (R Z3311 u120 120) u127 127)⟩,⟨Z557,Z1453,Z2266,Z3602⟩,⟨Z739,(R Z1613 u64 64),Z2395,Z4016⟩,⟨Z983,Z1800,(R u56 (R u52 Z2666 52) 56),Z4116⟩⟩,⟨⟨(R u65 Z402 65),Z1309,(R u121 Z2106 121),Z3353⟩,⟨Z599,Z1487,Z2315,Z3661⟩,⟨(R u1 Z811 1),(R u1 Z1649 1),Z2467,Z4038⟩,⟨(R u117 Z1043 117),(R (R Z1875 u5 5) u53 53),(R u117 Z2785 117),(R (R Z4139 u63 63) u127 127)⟩⟩,⟨⟨Z453,(R u27 Z1380 27),(R Z2166 u122 122),Z3437⟩,⟨(R u6 Z650 6),Z1514,Z2342,Z3746⟩,⟨Z873,(R Z1716 u2 2),Z2541,(R (R Z4062 u63 63) u127 127)⟩,⟨(R u70 Z1097 70),(R u70 Z1935 70),(R u121 Z2944 121),(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1163,(R u71 Z1997 71),Z3198⟩,⟨Z513,Z1417,Z2254,Z3568⟩,⟨(R u7 Z703 7),(R u27 Z1540 27),Z2374,Z3863⟩,⟨Z931,Z1773,(R u56 (R u52 Z2652 52) 56),(R (R Z4101 u63 63) u127 127)⟩⟩,⟨⟨(R u7 Z295 7),(R u121 Z1249 121),(R u57 Z2067 57),Z3317⟩,⟨Z565,Z1465,Z2271,Z3616⟩,⟨Z768,Z1627,Z2413,Z4022⟩,⟨Z994,Z1826,(R u117 Z2736 117),(R (R Z4122 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z409 65),(R Z1319 u122 122),Z2124,Z3376⟩,⟨Z612,Z1492,(R Z2326 u125 125),Z3710⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),Z2475,Z4045⟩,⟨Z1057,(R u117 Z1886 117),Z2796,Z4145⟩⟩,⟨⟨Z460,(R u27 Z1384 27),Z2170,Z3446⟩,⟨(R u70 Z664 70),Z1519,Z2348,Z3760⟩,⟨Z880,Z1722,(R (R (R Z2588 u113 113) u116 116) u122 122),Z4080⟩,⟨(R u70 Z1103 70),(R u70 Z1944 70),Z3097,(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨Z141,(R u56 Z1178 56),(R u71 Z2003 71),(R (R Z3205 u122 122) u125 125)⟩,⟨(R (R Z526 u67 67) u91 91),Z1421,Z2258,Z3574⟩,⟨(R u71 Z721 71),(R (R Z1582 u91 91) u127 127),Z2379,Z3873⟩,⟨Z951,Z1778,(R u52 Z2657 52),Z4106⟩⟩,⟨⟨(R u71 Z313 71),(R u121 Z1261 121),(R u57 Z2076 57),Z3321⟩,⟨Z574,(R Z1477 u125 125),Z2283,Z3635⟩,⟨Z778,Z1635,(R Z2432 u127 127),Z4029⟩,⟨(R Z1002 u116 116),Z1832,(R (R u117 Z2750 117) u125 125),Z4126⟩⟩,⟨⟨Z424,(R (R u27 Z1344 27) u59 59),(R (R Z2143 u44 44) u58 58),Z3384⟩,⟨Z622,Z1500,Z2330,Z3718⟩,⟨Z845,(R u65 Z1681 65),Z2484,Z4050⟩,⟨(R u6 Z1074 6),(R Z1900 u69 69),(R u117 Z2845 117),Z4151⟩⟩,⟨⟨(R Z469 u66 66),Z1388,(R (R Z2194 u44 44) u59 59),Z3491⟩,⟨(R u70 Z673 70),Z1525,Z2358,Z3823⟩,⟨Z889,Z1731,(R (R Z2593 u116 116) u122 122),Z4084⟩,⟨(R u7 Z1124 7),(R u70 Z1950 70),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1194,Z2022,Z3302⟩,⟨(R Z551 u44 44),Z1428,Z2262,Z3589⟩,⟨(R u71 Z729 71),Z1595,Z2386,Z3878⟩,⟨Z978,(R Z1794 u67 67),(R u52 Z2662 52),(R (R Z4112 u63 63) u127 127)⟩⟩,⟨⟨(R u1 Z379 1),(R Z1292 u58 58),(R u121 Z2098 121),Z3333⟩,⟨Z578,Z1481,Z2304,Z3645⟩,⟨(R Z787 u72 72),Z1639,(R (R Z2456 u44 44) u64 64),Z4034⟩,⟨(R u117 Z1034 117),(R Z1849 u116 116),(R u56 Z2764 56),Z4132⟩⟩,⟨⟨Z437,(R u27 Z1376 27),Z2154,Z3415⟩,⟨Z633,Z1510,Z2335,Z3733⟩,⟨Z860,Z1701,(R u57 Z2496 57),Z4056⟩,⟨(R u70 Z1089 70),(R u6 Z1918 6),(R u57 Z2925 57),(R (R Z4157 u63 63) u127 127)⟩⟩,⟨⟨Z474,Z1392,(R Z2219 u123 123),Z3501⟩,⟨(R u70 Z679 70),Z1530,Z2362,Z3837⟩,⟨Z898,(R Z1742 u66 66),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4090⟩,⟨(R u71 Z1144 71),(R u7 Z1962 7),(R u57 Z3112 57),(R u71 Z1144 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u71 Z1153 71),(R u71 Z1991 71),(R (R Z3181 u58 58) u64 64)⟩,⟨Z501,Z1414,Z2251,Z3563⟩,⟨(R u7 Z695 7),Z1536,Z2369,Z3859⟩,⟨(R Z921 u3 3),Z1751,(R u56 (R u52 Z2648 52) 56),Z4096⟩⟩,⟨⟨(R u70 Z278 70),(R u57 (R u27 Z1220 27) 57),(R (R Z2060 u72 72) u120 120),(R (R Z3312 u120 120) u127 127)⟩,⟨Z560,Z1457,Z2267,Z3613⟩,⟨Z749,Z1620,Z2409,Z4018⟩,⟨Z985,Z1803,(R u52 Z2667 52),Z4117⟩⟩,⟨⟨(R u65 Z403 65),Z1312,(R u121 Z2107 121),Z3372⟩,⟨(R Z601 u5 5),Z1488,Z2320,Z3666⟩,⟨(R u65 Z821 65),(R u1 Z1650 1),Z2468,Z4040⟩,⟨(R u117 Z1045 117),Z1879,(R u117 Z2786 117),Z4140⟩⟩,⟨⟨Z454,(R u27 Z1381 27),(R Z2167 u122 122),Z3439⟩,⟨(R u6 Z651 6),Z1516,Z2343,Z3756⟩,⟨Z875,(R Z1718 u2 2),Z2548,Z4077⟩,⟨(R u70 Z1099 70),(R u70 Z1938 70),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1168,(R u71 Z1999 71),Z3199⟩,⟨(R (R Z521 u67 67) u91 91),Z1418,Z2255,Z3569⟩,⟨(R u7 Z706 7),(R u27 Z1545 27),Z2376,Z3864⟩,⟨Z937,Z1774,(R u56 (R u52 Z2653 52) 56),Z4102⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z1251 121),(R u57 Z2070 57),Z3318⟩,⟨Z566,Z1466,Z2274,Z3619⟩,⟨Z769,Z1629,Z2415,Z4024⟩,⟨Z998,Z1827,(R u117 Z2742 117),Z4123⟩⟩,⟨⟨(R u65 Z411 65),(R Z1320 u122 122),(R (R Z2138 u44 44) u58 58),Z3378⟩,⟨Z613,Z1493,(R Z2327 u125 125),Z3713⟩,⟨(R u65 Z832 65),(R u65 Z1673 65),Z2481,Z4046⟩,⟨(R u6 Z1063 6),Z1889,Z2797,(R (R Z4146 u63 63) u127 127)⟩⟩,⟨⟨Z463,(R u27 Z1385 27),Z2188,Z3469⟩,⟨(R u70 Z667 70),Z1520,Z2351,Z3762⟩,⟨Z882,Z1725,(R (R (R Z2589 u113 113) u116 116) u122 122),Z4081⟩,⟨Z1105,(R u70 Z1946 70),(R (R (R Z3099 u116 116) u122 122) u123 123),Z1105⟩⟩⟩,⟨⟨⟨Z161,(R u56 Z1181 56),(R u71 Z2004 71),(R (R Z3206 u122 122) u125 125)⟩,⟨Z527,(R Z1422 u91 91),Z2259,Z3575⟩,⟨(R u71 Z723 71),(R (R Z1583 u91 91) u127 127),Z2381,Z3874⟩,⟨Z952,Z1780,(R u56 (R u52 Z2658 52) 56),Z4107⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1263 u91 91),(R u57 Z2078 57),Z3324⟩,⟨Z575,(R Z1478 u125 125),Z2297,Z3641⟩,⟨Z781,Z1636,(R Z2433 u127 127),Z4030⟩,⟨(R Z1003 u116 116),Z1836,(R (R u117 (R Z2751 u113 113) 117) u125 125),Z4129⟩⟩,⟨⟨Z425,(R (R u27 Z1345 27) u59 59),Z2145,Z3385⟩,⟨Z625,Z1502,Z2331,Z3719⟩,⟨Z847,(R Z1687 u113 113),Z2485,Z4051⟩,⟨(R u6 Z1076 6),Z1905,(R (R Z2857 u120 120) u127 127),(R (R Z4152 u63 63) u127 127)⟩⟩,⟨⟨(R Z471 u66 66),Z1389,Z2201,Z3495⟩,⟨(R u70 Z674 70),Z1526,Z2359,Z3830⟩,⟨(R Z892 u66 66),Z1733,Z2594,Z4087⟩,⟨(R u7 Z1127 7),(R u70 Z1951 70),(R (R Z3103 u116 116) u123 123),(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1200,(R u56 Z2025 56),Z3303⟩,⟨(R Z552 u44 44),Z1431,Z2263,Z3591⟩,⟨(R u71 Z730 71),(R Z1609 u64 64),Z2387,Z3879⟩,⟨Z979,(R Z1795 u67 67),(R u52 Z2663 52),Z4113⟩⟩,⟨⟨(R u1 Z386 1),(R Z1293 u58 58),(R u121 Z2100 121),Z3337⟩,⟨Z579,Z1482,Z2307,Z3651⟩,⟨(R u1 Z798 1),Z1640,(R (R Z2458 u44 44) u64 64),Z4035⟩,⟨(R u117 Z1037 117),(R Z1850 u116 116),(R u56 Z2767 56),Z4133⟩⟩,⟨⟨Z440,(R u27 Z1377 27),Z2158,Z3417⟩,⟨(R u6 Z635 6),Z1511,Z2339,Z3735⟩,⟨Z863,Z1704,(R u57 Z2497 57),Z4057⟩,⟨(R u70 Z1091 70),(R u6 Z1920 6),(R u57 Z2926 57),Z4165⟩⟩,⟨⟨Z481,Z1393,(R Z2220 u123 123),Z3517⟩,⟨Z682,Z1531,Z2363,Z3840⟩,⟨(R u27 Z900 27),(R Z1744 u66 66),(R (R (R Z2642 u113 113) u116 116) u123 123),Z4091⟩,⟨(R u71 Z1146 71),(R u7 Z1965 7),(R u57 Z3124 57),(R u71 Z1146 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u71 Z1155 71),(R u71 Z1993 71),(R Z3182 u64 64)⟩,⟨Z504,Z1415,Z2252,Z3564⟩,⟨(R u7 Z697 7),Z1537,Z2371,Z3860⟩,⟨Z925,Z1754,(R u52 Z2649 52),Z4099⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1223 57),(R (R Z2061 u72 72) u120 120),(R (R Z3314 u120 120) u127 127)⟩,⟨Z561,Z1460,Z2268,Z3614⟩,⟨Z758,Z1622,Z2410,Z4019⟩,⟨Z988,(R u52 Z1809 52),(R u117 Z2729 117),Z4120⟩⟩,⟨⟨(R u65 Z405 65),(R Z1317 u122 122),(R u121 Z2109 121),Z3373⟩,⟨(R Z602 u5 5),Z1490,(R Z2323 u125 125),Z3707⟩,⟨(R u65 Z824 65),(R u1 Z1656 1),Z2469,Z4041⟩,⟨(R u117 Z1048 117),Z1880,(R u117 Z2787 117),Z4141⟩⟩,⟨⟨Z457,(R u27 Z1382 27),(R Z2168 u122 122),Z3441⟩,⟨(R u6 Z653 6),Z1517,Z2345,Z3758⟩,⟨Z876,Z1720,(R u52 Z2553 52),Z4078⟩,⟨(R u70 Z1100 70),(R u70 Z1940 70),Z3052,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u56 Z1172 56),(R u71 Z2000 71),Z3200⟩,⟨(R (R Z524 u67 67) u91 91),Z1419,Z2256,Z3570⟩,⟨(R u71 Z714 71),Z1562,Z2377,Z3866⟩,⟨(R (R Z945 u67 67) u91 91),Z1775,(R u56 (R u52 Z2654 52) 56),Z4103⟩⟩,⟨⟨(R u71 Z311 71),(R u121 Z1252 121),(R u57 Z2072 57),Z3319⟩,⟨Z567,Z1471,Z2276,Z3620⟩,⟨Z771,Z1633,Z2419,Z4025⟩,⟨(R Z1000 u116 116),Z1829,(R (R u117 (R Z2747 u113 113) 117) u125 125),Z4124⟩⟩,⟨⟨Z417,(R Z1321 u122 122),(R (R Z2140 u44 44) u58 58),Z3380⟩,⟨Z616,Z1494,(R Z2328 u125 125),Z3715⟩,⟨(R u65 Z835 65),(R u65 Z1675 65),Z2482,(R (R Z4047 u63 63) u127 127)⟩,⟨(R u6 Z1067 6),(R u117 Z1892 117),(R Z2805 u120 120),Z4147⟩⟩,⟨⟨Z466,Z1386,(R (R Z2191 u44 44) u59 59),Z3472⟩,⟨(R u70 Z668 70),Z1522,Z2356,Z3763⟩,⟨Z884,Z1727,(R (R (R Z2591 u113 113) u116 116) u122 122),Z4082⟩,⟨(R u7 Z1113 7),(R u70 Z1947 70),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1190,Z2016,(R (R Z3207 u122 122) u125 125)⟩,⟨Z528,(R Z1424 u91 91),Z2260,Z3578⟩,⟨(R u71 Z726 71),(R (R Z1585 u91 91) u127 127),Z2382,Z3875⟩,⟨(R u52 Z955 52),Z1784,(R u56 (R u52 Z2659 52) 56),Z4110⟩⟩,⟨⟨(R u1 Z370 1),Z1269,(R u121 Z2093 121),Z3327⟩,⟨Z576,(R Z1479 u125 125),Z2298,Z3642⟩,⟨Z784,Z1637,Z2435,(R (R Z4031 u63 63) u127 127)⟩,⟨Z1004,(R Z1846 u116 116),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4130⟩⟩,⟨⟨Z431,(R (R u27 Z1346 27) u59 59),Z2147,Z3386⟩,⟨(R Z627 u69 69),Z1508,Z2332,Z3722⟩,⟨Z854,Z1693,Z2487,Z4053⟩,⟨(R u6 Z1077 6),(R u6 Z1909 6),(R u57 Z2923 57),Z4155⟩⟩,⟨⟨(R Z472 u66 66),Z1390,Z2214,Z3498⟩,⟨(R u70 Z676 70),Z1528,Z2360,Z3833⟩,⟨(R Z894 u66 66),Z1736,(R u52 Z2604 52),Z4088⟩,⟨(R u71 Z1139 71),Z1952,(R (R Z3104 u116 116) u122 122),(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1212 u72 72) u120 120),(R u56 Z2028 56),Z3306⟩,⟨Z554,Z1450,Z2264,Z3593⟩,⟨(R u71 Z732 71),(R Z1610 u64 64),Z2389,Z3881⟩,⟨Z980,(R Z1798 u67 67),(R u56 (R u52 Z2664 52) 56),Z4114⟩⟩,⟨⟨(R u65 Z396 65),(R Z1294 u58 58),(R u121 Z2102 121),Z3339⟩,⟨Z590,Z1485,Z2311,Z3654⟩,⟨(R u1 Z802 1),(R u1 Z1644 1),(R (R Z2460 u44 44) u64 64),Z4036⟩,⟨(R u117 Z1039 117),(R Z1851 u116 116),(R u56 Z2768 56),Z4137⟩⟩,⟨⟨(R Z443 u2 2),(R u27 Z1378 27),Z2161,Z3432⟩,⟨(R u6 Z638 6),Z1512,Z2340,Z3737⟩,⟨(R Z868 u2 2),Z1707,(R u57 Z2502 57),Z4060⟩,⟨(R u70 Z1093 70),(R u6 Z1924 6),(R u57 Z2927 57),(R (R Z4166 u63 63) u127 127)⟩⟩,⟨⟨(R u27 Z484 27),Z1394,(R Z2221 u123 123),Z3521⟩,⟨(R u7 Z688 7),Z1533,Z2365,Z3841⟩,⟨(R u27 Z907 27),(R Z1745 u66 66),(R (R (R Z2644 u113 113) u116 116) u123 123),Z4092⟩,⟨(R u71 Z1148 71),(R u7 Z1971 7),Z3158,(R u71 Z1148 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u71 Z1156 71),(R u71 Z1994 71),(R (R Z3184 u58 58) u64 64)⟩,⟨Z507,Z1416,Z2253,Z3566⟩,⟨(R u7 Z700 7),(R u27 Z1539 27),Z2372,Z3861⟩,⟨Z928,(R Z1769 u3 3),(R u52 Z2650 52),Z4100⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 (R u27 Z1229 27) 57),Z2064,(R (R Z3315 u120 120) u127 127)⟩,⟨Z564,Z1462,Z2269,Z3615⟩,⟨(R Z760 u8 8),Z1626,Z2412,Z4021⟩,⟨Z991,(R Z1821 u44 44),(R u117 Z2730 117),Z4121⟩⟩,⟨⟨(R u65 Z408 65),(R Z1318 u122 122),Z2117,Z3375⟩,⟨Z610,Z1491,(R Z2325 u125 125),Z3708⟩,⟨(R u65 Z826 65),(R u1 Z1659 1),Z2471,Z4042⟩,⟨(R Z1051 u69 69),Z1883,(R u117 Z2788 117),Z4144⟩⟩,⟨⟨Z459,(R u27 Z1383 27),(R Z2169 u122 122),Z3445⟩,⟨(R u70 Z661 70),Z1518,Z2346,Z3759⟩,⟨Z878,Z1721,Z2586,Z4079⟩,⟨(R u70 Z1102 70),(R u70 Z1941 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1174,(R u71 Z2002 71),Z3204⟩,⟨(R (R Z525 u67 67) u91 91),Z1420,Z2257,Z3572⟩,⟨(R u71 Z720 71),Z1563,Z2378,Z3868⟩,⟨(R (R Z950 u67 67) u91 91),Z1777,(R u52 Z2656 52),Z4105⟩⟩,⟨⟨(R u71 Z312 71),(R u121 Z1260 121),(R u57 Z2074 57),Z3320⟩,⟨Z568,(R Z1476 u125 125),Z2280,Z3632⟩,⟨Z777,Z1634,Z2421,Z4026⟩,⟨(R Z1001 u116 116),Z1830,(R (R u117 (R Z2748 u113 113) 117) u125 125),Z4125⟩⟩,⟨⟨Z421,(R u27 Z1343 27),(R (R Z2141 u44 44) u58 58),Z3382⟩,⟨Z619,Z1499,Z2329,Z3716⟩,⟨(R Z840 u113 113),(R u65 Z1679 65),Z2483,Z4049⟩,⟨(R u6 Z1069 6),(R u117 Z1895 117),(R u117 Z2844 117),Z4150⟩⟩,⟨⟨(R Z468 u66 66),Z1387,(R (R Z2193 u44 44) u59 59),Z3488⟩,⟨(R u70 Z670 70),Z1523,Z2357,Z3764⟩,⟨Z886,Z1730,(R (R Z2592 u113 113) u122 122),Z4083⟩,⟨(R u7 Z1116 7),(R u70 Z1949 70),(R (R Z3101 u122 122) u123 123),(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨Z187,Z1191,(R u56 Z2019 56),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z550 u44 44),(R Z1426 u91 91),Z2261,Z3579⟩,⟨(R u71 Z727 71),Z1587,Z2383,Z3876⟩,⟨(R u52 Z961 52),Z1786,(R u56 (R u52 Z2660 52) 56),Z4111⟩⟩,⟨⟨(R u1 Z373 1),(R Z1291 u58 58),(R u121 Z2096 121),Z3331⟩,⟨Z577,(R Z1480 u125 125),Z2299,Z3644⟩,⟨(R Z786 u72 72),Z1638,Z2437,Z4032⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z1848 u116 116),Z2753,(R (R Z4131 u63 63) u127 127)⟩⟩,⟨⟨Z433,Z1375,Z2150,Z3412⟩,⟨(R Z628 u69 69),Z1509,Z2333,Z3724⟩,⟨Z856,Z1698,(R u57 Z2490 57),Z4055⟩,⟨(R u70 Z1086 70),(R u6 Z1912 6),(R u57 Z2924 57),Z4156⟩⟩,⟨⟨(R Z473 u66 66),Z1391,(R Z2217 u123 123),Z3500⟩,⟨(R u70 Z677 70),Z1529,Z2361,Z3835⟩,⟨(R Z896 u66 66),(R Z1741 u66 66),Z2639,(R (R Z4089 u63 63) u127 127)⟩,⟨(R u71 Z1142 71),Z1958,(R u57 Z3111 57),(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1213 u72 72) u120 120),Z2038,Z3309⟩,⟨Z556,Z1451,Z2265,Z3596⟩,⟨Z735,(R Z1612 u64 64),Z2393,Z4015⟩,⟨Z982,Z1799,(R u56 (R u52 Z2665 52) 56),Z4115⟩⟩,⟨⟨(R u65 Z399 65),Z1303,(R u121 Z2104 121),Z3341⟩,⟨Z596,Z1486,Z2313,Z3656⟩,⟨(R u1 Z804 1),(R u1 Z1647 1),(R (R Z2461 u44 44) u64 64),Z4037⟩,⟨Z1041,Z1857,(R u117 Z2784 117),Z4138⟩⟩,⟨⟨Z450,(R u27 Z1379 27),(R Z2164 u122 122),Z3434⟩,⟨(R u6 Z642 6),Z1513,Z2341,Z3739⟩,⟨Z872,Z1710,(R u57 Z2503 57),Z4061⟩,⟨(R u70 Z1095 70),(R u6 Z1925 6),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4167 u63 63) u127 127)⟩⟩,⟨⟨(R u27 Z490 27),Z1412,(R Z2222 u123 123),Z3522⟩,⟨(R u7 Z691 7),Z1534,Z2366,Z3854⟩,⟨(R u27 Z913 27),Z1746,(R (R Z2645 u116 116) u123 123),Z4094⟩,⟨(R u71 Z1150 71),(R u7 Z1976 7),(R (R Z3179 u58 58) u64 64),(R u71 Z1150 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465318 ok2465318)
