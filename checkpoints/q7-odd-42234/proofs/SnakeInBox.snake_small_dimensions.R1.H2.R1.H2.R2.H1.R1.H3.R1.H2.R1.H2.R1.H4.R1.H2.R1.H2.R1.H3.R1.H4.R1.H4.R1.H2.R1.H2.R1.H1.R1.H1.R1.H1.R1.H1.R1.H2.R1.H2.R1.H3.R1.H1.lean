import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424597) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920724719606218145828) (lf 16644784218) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 47834058006599) (lf 129758144315562)) (node (node (lf 927837191354318982) (lf 12080021509) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 14966989007) (lf 1657386792662171696)) (node (node (lf 119309428007061) (lf 12080783412) (lf 119309428007061) (lf 119309428007061)) (lf 864792845361676440) (lf 136904298930329) (lf 1153061708313116862)) (node (node (lf 53328528777241) (lf 15704948788) (lf 53328528777241) (lf 53328528777241)) (lf 8523341871) (lf 123710025179297) (lf 3178785))) (node (node (node (lf 1122437) (lf 3440993) (lf 1122437) (lf 1122437)) (node (lf 1342104577880981547) (lf 15705358438) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1477224663142154248) (lf 132507057873069)) (node (node (lf 10403111059) (lf 15301640197) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 101553901283135817486237712) (lf 9445818464107210014896)) (node (node (lf 120409073885339) (lf 15302008932) (lf 120409073885339) (lf 120409073885339)) (lf 104466155389082) (lf 53332555816989) (lf 141303956250817)) (node (node (lf 2617548835) (lf 138550948364346) (lf 2617548835) (lf 2617548835)) (lf 35738356162593) (lf 195719848296484) (lf 3211569))) (node (node (node (lf 79791760533807327459983364) (lf 3309933) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315267629) (lf 1486237360290627659) (lf 9298240007368015970476)) (node (node (lf 117110136283283) (lf 1187975) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447573) (lf 186922681532436) (lf 16712016057)) (node (node (lf 10805813403) (lf 105563317338136) (lf 10805813403) (lf 10805813403)) (lf 95509714816837451367415836) (lf 53332690034719) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 119860189937736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 128108608413863) (lf 3473723))) (node (node (node (lf 1679517) (lf 3416479) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 7315628109) (lf 140203907735727)) (node (node (lf 5838725143) (lf 15435874311) (lf 5838725143) (lf 5838725143)) (lf 4362543129) (lf 123709622509781) (lf 17181941996)) (node (node (lf 10805829787) (lf 123156577386536) (lf 10805829787) (lf 10805829787)) (lf 139100905971869) (lf 140202699612375) (lf 3244303)) (node (node (lf 56627600613411) (lf 138552693194836) (lf 56627600613411) (lf 56627600613411)) (lf 117111478853827) (lf 136905372803273) (lf 3457347)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 126458870415456) (lf 92919941079177) (lf 92919941079177)) (lf 56630687948871) (lf 62129722662989)) (node (node (lf 401425) (lf 12885426181) (lf 401425) (lf 401425)) (lf 35737416622121) (lf 14966972615) (lf 132507192107241)) (node (node (lf 7969822190145161576596) (lf 12886089792) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1116998273120665752) (lf 9150593986187843141784) (lf 141304359002305)) (node (node (lf 87046200935750735069642768) (lf 139650057355316) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200686117051) (lf 123709622460577) (lf 3522851))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (node (lf 129204227498147) (lf 139653412798566) (lf 129204227498147) (lf 129204227498147)) (lf 128107668906181) (lf 139104127639757)) (node (node (lf 46730922074131) (lf 1916933) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607913) (lf 132506252353743) (lf 9445818463007429755056)) (node (node (lf 120409073868947) (lf 1917073) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026781) (lf 68725987057749) (lf 9482770506747171569856)) (node (node (lf 11476967587) (lf 117660629778496) (lf 11476967587) (lf 11476967587)) (lf 11806208975238779568160) (lf 130307497435301) (lf 3391797))) (node (node (node (lf 7379382255801213173892) (lf 3408241) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686315) (lf 129207314784459) (lf 69826572574823)) (node (node (lf 117110136348821) (lf 12080701492) (lf 117110136348821) (lf 117110136348821)) (lf 101167217803412) (lf 118761551593620) (lf 141303956054201)) (node (node (lf 12684894365) (lf 126454038577176) (lf 12684894365) (lf 12684894365)) (lf 139101174472891) (lf 69825498701903) (lf 3178761)) (node (node (lf 99517413499043) (lf 131954818023496) (lf 99517413499043) (lf 99517413499043)) (lf 13624713411) (lf 136904835916005) (lf 3309885))) (node (node (node (lf 385041) (lf 3441023) (lf 385041) (lf 385041)) (lf 4228243495) (lf 14027432133) (lf 140203773485231)) (node (node (lf 963853893275631750) (lf 16107233392) (lf 963853893275631750) (lf 963853893275631750)) (lf 31339638497305) (lf 136904298930391) (lf 16980476092)) (node (node (lf 10671579287) (lf 16644374568) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401632412) (lf 8265145767599913156766) (lf 3424531)) (node (node (lf 3154436131) (lf 125358687682646) (lf 3154436131) (lf 3154436131)) (lf 125908377182403) (lf 9150666052579048063176) (lf 3342661)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 128104984289417) (lf 138553498501216) (lf 128104984289417) (lf 128104984289417)) (lf 127008023060679) (lf 68726792429645)) (node (node (lf 1450129) (lf 14227767301) (lf 1450129) (lf 1450129)) (lf 62125695672361) (lf 1712209) (lf 141303419347177)) (node (node (lf 1269787) (lf 14228267092) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 14899962058) (lf 141304358904033)) (node (node (lf 106113677893785) (lf 117660227125306) (lf 106113677893785) (lf 106113677893785)) (lf 1144019871287689390) (lf 1153045214564909216) (lf 3408169))) (node (node (node (lf 581639) (lf 3506533) (lf 581639) (lf 581639)) (node (lf 129205167055019) (lf 17047568510) (lf 129205167055019) (lf 129205167055019)) (lf 8560262142083443769540) (lf 132507057823917)) (node (node (lf 46732801155093) (lf 2031621) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 132506252353737) (lf 2089191)) (node (node (lf 1286173) (lf 2031761) (lf 1286173) (lf 1286173)) (lf 35738221977645) (lf 68725718556749) (lf 3162371)) (node (node (lf 29139809902627) (lf 126456722931776) (lf 29139809902627) (lf 29139809902627)) (lf 106115691323553) (lf 129757741613220) (lf 3522869))) (node (node (node (lf 630801) (lf 3506545) (lf 630801) (lf 630801)) (lf 11879686309) (lf 129207314768067) (lf 69826572574767)) (node (node (lf 7822230220957683957892) (lf 12886007872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 170428463513622) (lf 118761551593620) (lf 1024059)) (node (node (lf 2214846487) (lf 138548666662936) (lf 2214846487) (lf 2214846487)) (lf 139100906021037) (lf 69825364418639) (lf 3178765)) (node (node (lf 125905692598437) (lf 117661971955796) (lf 125905692598437) (lf 125905692598437)) (lf 55530236715075) (lf 132506789404873) (lf 3408193))) (node (node (node (lf 1433745) (lf 1089543) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 5436465223) (lf 9372026984762097385646)) (node (node (lf 18143619751945) (lf 16912539772) (lf 18143619751945) (lf 18143619751945)) (lf 136902151184565) (lf 123709622493385) (lf 17249067231)) (node (node (lf 14966579351) (lf 105565196386356) (lf 14966579351) (lf 14966579351)) (lf 35738356244527) (lf 53332689952801) (lf 3375385)) (node (node (lf 96218610196643) (lf 16644751446) (lf 96218610196643) (lf 96218610196643)) (lf 125908377247941) (lf 9150666052579047833768) (lf 3457353)))) (node (node (node (node (lf 73733) (lf 3162463) (lf 73733) (lf 73733)) (node (lf 8560118005452542083208) (lf 131956697071716) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1646665) (lf 13429788191944442740780)) (node (node (lf 1812127763) (lf 14630469637) (lf 1812127763) (lf 1812127763)) (lf 91882494582086001678942224) (lf 62127843418185) (lf 141303419314353)) (node (node (lf 102815008792731) (lf 14630920282) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637226) (lf 122060489179290) (lf 141304224686305)) (node (node (lf 8264866511433774596240) (lf 126456320278586) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1144019321196232862) (lf 1876069) (lf 3522857))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 16913465468) (lf 1417261) (lf 1417261)) (lf 8560262142083443769480) (lf 139104127590573)) (node (node (lf 99516071190675) (lf 17046683653) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674337476628) (lf 1744981) (lf 17249018089)) (node (node (lf 6241394717) (lf 17046839422) (lf 6241394717) (lf 6241394717)) (lf 68723839311901) (lf 1826911) (lf 3227907)) (node (node (lf 29140078370853) (lf 138551351017536) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933595545760) (lf 196819964190758) (lf 3473719))) (node (node (node (lf 1417361) (lf 3195259) (lf 1417361) (lf 1417361)) (lf 15906218149) (lf 6241787981) (lf 140203907735787)) (node (node (lf 47830836387863) (lf 14362402902) (lf 47830836387863) (lf 47830836387863)) (lf 4362543157) (lf 188022327394326) (lf 1702429936700833850)) (node (node (lf 4228112411) (lf 105564391079976) (lf 4228112411) (lf 4228112411)) (lf 139101174472885) (lf 123710025195727) (lf 3293453)) (node (node (lf 8412490009117514285188) (lf 126458065109076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042054213) (lf 132506789388457) (lf 3522881))) (node (node (node (lf 1695879) (lf 10200743941) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 7449731143) (lf 62129856946225)) (node (node (lf 10330428900450345582600) (lf 10201735192) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 106115288604825) (lf 119311307448473) (lf 17114718431)) (node (node (lf 35736342749209) (lf 119858847760436) (lf 35736342749209) (lf 35736342749209)) (lf 8523358271) (lf 1585320401457250336) (lf 3522841)) (node (node (lf 1035923583015338118) (lf 125358956118106) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8412670172895966150788) (lf 131407411765419) (lf 3195211))))) (node (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 10920724715757726105608) (lf 138553095848026) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 56630687899719) (lf 130857655943338)) (node (node (lf 1187857) (lf 12080685108) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 13893198023) (lf 13577312605488510795824)) (node (node (lf 101715631349897) (lf 12482723857) (lf 101715631349897) (lf 101715631349897)) (lf 1116998273120764072) (lf 136903761928345) (lf 141304359002361)) (node (node (lf 53330676293661) (lf 131953475846196) (lf 53330676293661) (lf 53330676293661)) (lf 96114251527134608856825886) (lf 141302345490641) (lf 3211553))) (node (node (node (lf 1220741) (lf 3473761) (lf 1220741) (lf 1220741)) (node (lf 102816082665643) (lf 131956831289446) (lf 102816082665643) (lf 102816082665643)) (lf 1477224663142137864) (lf 139104127639781)) (node (node (lf 84672462880915) (lf 15301910628) (lf 84672462880915) (lf 84672462880915)) (lf 106114751766697) (lf 114912858317001) (lf 8892402629997261095088)) (node (node (lf 102815008776339) (lf 15435874321) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 51133398294605) (lf 141303956119745)) (node (node (lf 2885984291) (lf 139650460008506) (lf 2885984291) (lf 2885984291)) (lf 35738221944865) (lf 1603340847750348836) (lf 3244337))) (node (node (node (lf 79791760605864921497911300) (lf 3342701) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009381) (lf 120410416455883) (lf 9298226494919463764140)) (node (node (lf 99516339658901) (lf 10201653272) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 1531274456545656852) (lf 16711884985)) (node (node (lf 10537361557) (lf 116558433779736) (lf 10537361557) (lf 10537361557)) (lf 106115557187765) (lf 53332690001999) (lf 3514795)) (node (node (lf 95119098552483) (lf 123158724870216) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 16040911047) (lf 3178813))) (node (node (node (lf 1679533) (lf 3441021) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 14027432139) (lf 131407411994831)) (node (node (lf 84023517438318590189256710) (lf 15436144742) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3825541145) (lf 119311441764553) (lf 140754468831420)) (node (node (lf 10805829783) (lf 126455112319016) (lf 10805829783) (lf 10805829783)) (lf 7084401006900703232156) (lf 122610245099679) (lf 3260687)) (node (node (lf 3154452519) (lf 139652204838996) (lf 3154452519) (lf 3154452519)) (lf 125907571876035) (lf 136905372803241) (lf 3490115)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 15705309280) (lf 128104984289447) (lf 128104984289447)) (lf 113812943986883) (lf 62129722662957)) (node (node (lf 663569) (lf 12885991488) (lf 663569) (lf 663569)) (lf 62125695688745) (lf 16040714439) (lf 141303419363561)) (node (node (lf 7969822186296669536392) (lf 13422362641) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 1794139) (lf 141304358969585)) (node (node (lf 123705863954589) (lf 105565599039546) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866543) (lf 141302345375905) (lf 3309861))) (node (node (node (lf 73735) (lf 3391845) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 16108044400) (lf 129205167038635) (lf 129205167038635)) (lf 119310502109321) (lf 139104127639725)) (node (node (lf 46732801122323) (lf 1917061) (lf 46732801122323) (lf 46732801122323)) (lf 7084346957107568115856) (lf 123709085556937) (lf 2089209)) (node (node (lf 837756402579759250) (lf 16107044881) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311931) (lf 53332555767837) (lf 9482770506746634698944)) (node (node (lf 11476983971) (lf 119859653066816) (lf 11476983971) (lf 11476983971)) (lf 11806208975238511067168) (lf 129757943210180) (lf 3424565))) (node (node (node (lf 7379454313395251101828) (lf 3441009) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611234469) (lf 120410416439491) (lf 62129856897103)) (node (node (lf 6641530511650192507012) (lf 12482723847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103366241058964) (lf 14497259668) (lf 1153058409375531192)) (node (node (lf 12684861589) (lf 15704719384) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 69825498701855) (lf 3211529)) (node (node (lf 125905692565667) (lf 16644636744) (lf 125905692565667) (lf 125905692565667)) (lf 13624729795) (lf 128108608659657) (lf 3277119))) (node (node (node (lf 647185) (lf 3473791) (lf 647185) (lf 647185)) (lf 7449468967) (lf 15906513101) (lf 9372026984762366017742)) (node (node (lf 963857191877664902) (lf 2031623) (lf 963857191877664902) (lf 963857191877664902)) (lf 35737953443865) (lf 136903762043081) (lf 2089087)) (node (node (lf 12819095707) (lf 138549740404776) (lf 12819095707) (lf 12819095707)) (lf 9298023808193998979228) (lf 9371954918370892693662) (lf 3522835)) (node (node (lf 56628003266595) (lf 126458199326806) (lf 56628003266595) (lf 56628003266595)) (lf 117111747322053) (lf 9150666052579048063144) (lf 3375433)))) (node (node (node (node (lf 1597603) (lf 3539287) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 139653010145376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466154191170060422) (lf 68726792429613)) (node (node (lf 1712273) (lf 14228168788) (lf 1712273) (lf 1712273)) (lf 62126769446957) (lf 53331750412361) (lf 132507057856721)) (node (node (lf 10404224882845128286226) (lf 14362001425) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105016045559963) (lf 14899962010) (lf 141304224751857)) (node (node (lf 123708011454621) (lf 119859250413626) (lf 123708011454621) (lf 123708011454621)) (lf 1144019871287689374) (lf 1153045214564843680) (lf 3424553))) (node (node (node (lf 1122439) (lf 3539301) (lf 1122439) (lf 1122439)) (node (lf 129205167022243) (lf 16644964464) (lf 129205167022243) (lf 129205167022243)) (lf 7969930299079227113608) (lf 139104396091597)) (node (node (lf 46732801187861) (lf 2031749) (lf 46732801187861) (lf 46732801187861)) (lf 31339638464533) (lf 8265082710607389065360) (lf 2089175)) (node (node (lf 2214830107) (lf 16912449553) (lf 2214830107) (lf 2214830107)) (lf 35738221977629) (lf 68725718556701) (lf 3187075)) (node (node (lf 55528088969251) (lf 15705047104) (lf 55528088969251) (lf 55528088969251)) (lf 141300197744817) (lf 1892455) (lf 3359031))) (node (node (node (lf 630829) (lf 3252619) (lf 630829) (lf 630829)) (lf 12685025453) (lf 981897982156300482) (lf 69826438291535)) (node (node (lf 7822230220957885309060) (lf 13422878792) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 170428060712982) (lf 1761367) (lf 1040475)) (node (node (lf 4228128799) (lf 139648178307096) (lf 4228128799) (lf 4228128799)) (lf 139100906021021) (lf 69825364418591) (lf 3195149)) (node (node (lf 125906229469349) (lf 119860995244116) (lf 125906229469349) (lf 125906229469349)) (lf 55531042021443) (lf 136904835915977) (lf 3440961))) (node (node (node (lf 1695889) (lf 1187845) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 6376005711) (lf 9372022478413690945710)) (node (node (lf 10330428900450345598996) (lf 17046683655) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101716973658265) (lf 136904298930389) (lf 17249067199)) (node (node (lf 14966841503) (lf 109963242962996) (lf 14966841503) (lf 14966841503)) (lf 35738356244511) (lf 53332555735073) (lf 3408153)) (node (node (lf 127004935774371) (lf 138552827412566) (lf 127004935774371) (lf 127004935774371)) (lf 7822338331541218279556) (lf 9150666052578913616040) (lf 3490121)))) (node (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (node (lf 8560118009301034123400) (lf 16644866148) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 40136939708425) (lf 132507057873125)) (node (node (lf 1234000593027235859) (lf 14630821978) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 106114751783085) (lf 62128917192781) (lf 132506789224625)) (node (node (lf 120407194837147) (lf 15033171985) (lf 120407194837147) (lf 120407194837147)) (lf 104466222637210) (lf 53332555817045) (lf 141304224686273)) (node (node (lf 8265006124671624773776) (lf 15704997946) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1581121) (lf 59930162274341) (lf 3162411))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (node (lf 3020251173) (lf 17047683198) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443753096) (lf 9298240007368016167116)) (node (node (lf 117108257235091) (lf 17046741118) (lf 117108257235091) (lf 117108257235091)) (lf 1387139475112755220) (lf 51132995510293) (lf 17249018073)) (node (node (lf 4093878293) (lf 92369177608216) (lf 4093878293) (lf 4093878293)) (lf 68723570810925) (lf 53332690034775) (lf 3293443)) (node (node (lf 55528357437477) (lf 139650862661696) (lf 55528357437477) (lf 55528357437477)) (lf 9445602264933595480224) (lf 196819494158374) (lf 3506487))) (node (node (node (lf 1679505) (lf 3219847) (lf 1679505) (lf 1679505)) (lf 15906349229) (lf 7315529805) (lf 132507192090831)) (node (node (lf 5838675991) (lf 14630838362) (lf 5838675991) (lf 5838675991)) (lf 3825639465) (lf 1540282755446259734) (lf 2072701)) (node (node (lf 4228112407) (lf 116559507521576) (lf 4228112407) (lf 4228112407)) (lf 139101174472877) (lf 140202833862875) (lf 3326221)) (node (node (lf 8412526040113556504708) (lf 15705210964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042086981) (lf 136904835899593) (lf 3547567))) (node (node (node (lf 1433759) (lf 10201636888) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 7449862223) (lf 62129856716849)) (node (node (lf 119307280507017) (lf 11274616849) (lf 119307280507017) (lf 119307280507017)) (lf 136902151184553) (lf 136903762026649) (lf 17114718399)) (node (node (lf 53328528793625) (lf 123157382692916) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956079) (lf 1585320401323032608) (lf 3162395)) (node (node (lf 1384489) (lf 126458467762266) (lf 1384489) (lf 1384489)) (lf 1630279) (lf 130857723322570) (lf 3342673))))) (node (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218145800) (lf 139652607492186) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 47834057990211) (lf 1941613)) (node (node (lf 139273) (lf 12482723845) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 14966972619) (lf 1657386792661942320)) (node (node (lf 6789122479188201341064) (lf 12483436602) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116998273120764056) (lf 9150593986187843240136) (lf 141304359002353)) (node (node (lf 53330676293657) (lf 16644472884) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405487) (lf 123710025113761) (lf 3277089))) (node (node (node (lf 1351813) (lf 3490145) (lf 1351813) (lf 1351813)) (node (lf 129204361732267) (lf 16644882534) (lf 129204361732267) (lf 129204361732267)) (lf 119311039013061) (lf 130307900350669)) (node (node (lf 1220629) (lf 15435874309) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 123709085573321) (lf 9445818464107209818288)) (node (node (lf 120407194820755) (lf 15436226662) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026805) (lf 68725718605909) (lf 141303419248833)) (node (node (lf 1306066984232058915) (lf 109964048269376) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 96716463925156082222497824) (lf 130307766132933) (lf 3309873))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 120410282221763) (lf 9298240007367613317292)) (node (node (lf 117108525703317) (lf 11275395112) (lf 117108525703317) (lf 117108525703317)) (lf 103366442524836) (lf 119311307415701) (lf 141303956185305)) (node (node (lf 12684861595) (lf 117657945423896) (lf 12684861595) (lf 12684861595)) (lf 106115557187757) (lf 69825498701911) (lf 3547567)) (node (node (lf 99517145063587) (lf 126457259802696) (lf 99517145063587) (lf 99517145063587)) (lf 1450199766641705027) (lf 1071984270166769830) (lf 3195197))) (node (node (node (lf 918828892453732484) (lf 3359103) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449485359) (lf 13758980293) (lf 131407411994799)) (node (node (lf 87421443301523) (lf 1917063) (lf 87421443301523) (lf 87421443301523)) (lf 35737953542185) (lf 136903762043093) (lf 17181941948)) (node (node (lf 12819112095) (lf 15704850472) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401697964) (lf 140202699612367) (lf 3293455)) (node (node (lf 56628003282983) (lf 119861129461846) (lf 56628003282983) (lf 56628003282983)) (lf 117111747289283) (lf 132506789159081) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 131956428636256) (lf 101716705222821) (lf 101716705222821)) (lf 127007083520195) (lf 68727060930637)) (node (node (lf 1187977) (lf 13422362629) (lf 1187977) (lf 1187977)) (lf 62126769446959) (lf 16040845519) (lf 132507192074449)) (node (node (lf 7969822190145161576584) (lf 13422960712) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094124075) (lf 12765570287955624935450) (lf 141304358969569)) (node (node (lf 123705863954585) (lf 109963645616186) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866527) (lf 1153045214564909264) (lf 3326245))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 2031850) (lf 102816082649251) (lf 102816082649251)) (lf 128106595131529) (lf 139104396091621)) (node (node (lf 29139004497941) (lf 16107044869) (lf 29139004497941) (lf 29139004497941)) (lf 8855234388183685070992) (lf 132505178579145) (lf 2040039)) (node (node (lf 981871590655615122) (lf 16107315312) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 68725987057741) (lf 9482770504547611443392)) (node (node (lf 93469629776035) (lf 123158187999296) (lf 93469629776035) (lf 93469629776035)) (lf 11806208974138999439392) (lf 129757943210148) (lf 3473717))) (node (node (node (lf 237585) (lf 3457393) (lf 237585) (lf 237585)) (lf 12684992683) (lf 129206509461699) (lf 62129856897071)) (node (node (lf 7822122132367603810436) (lf 12483354682) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3825524759) (lf 118761551593620) (lf 1040509)) (node (node (lf 846764701413228692) (lf 131951596797976) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916399665309) (lf 52232909938767) (lf 3227913)) (node (node (lf 125906229436579) (lf 138551887888456) (lf 125906229436579) (lf 125906229436579)) (lf 111063963566275) (lf 128108608659625) (lf 3350935))) (node (node (node (lf 9961593105864873607174) (lf 3506559) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 15906480325) (lf 9372026984762366017710)) (node (node (lf 963857191810515078) (lf 2031751) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115288703145) (lf 119311441666201) (lf 1720444884026638398)) (node (node (lf 14966579355) (lf 139649252048936) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 1843297) (lf 3277077)) (node (node (lf 6912532515) (lf 15705227350) (lf 6912532515) (lf 6912532515)) (lf 125907840344261) (lf 8855486620552901755048) (lf 3408201)))) (node (node (node (node (lf 873787397950718084) (lf 3359067) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034123428) (lf 126459138850916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8486466157489772093574) (lf 13429734148748914294828)) (node (node (lf 1204243) (lf 14362001413) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 62128917192783) (lf 141303419347153)) (node (node (lf 10404368998033204142098) (lf 14362484822) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399583387) (lf 122060489179290) (lf 141304224751841)) (node (node (lf 123708011454617) (lf 123157785346106) (lf 123708011454617) (lf 123708011454617)) (lf 9371810785588751483038) (lf 9445746397715736690848) (lf 3457321))) (node (node (node (lf 1237127) (lf 3359079) (lf 1237127) (lf 1237127)) (node (lf 837765199746654370) (lf 138554572243056) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560226109437932765320) (lf 139104396091565)) (node (node (lf 83418980732527781374738436) (lf 16912449541) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538661720085) (lf 8855378520966094717072) (lf 1892567)) (node (node (lf 2214830101) (lf 16912621692) (lf 2214830101) (lf 2214830101)) (lf 68723839311925) (lf 105181121531399715726917660) (lf 3195139)) (node (node (lf 29140078338083) (lf 131954281152576) (lf 29140078338083) (lf 29140078338083)) (lf 7121298999747529801888) (lf 61029808136231) (lf 3408183))) (node (node (node (lf 9887797121271134814212) (lf 3449251) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906250925) (lf 1053955576194228418) (lf 69826438291503)) (node (node (lf 1237015) (lf 14228185172) (lf 1237015) (lf 1237015)) (lf 1396149973103722518) (lf 188022797295686) (lf 1040443)) (node (node (lf 6375612447) (lf 98967321215016) (lf 6375612447) (lf 6375612447)) (lf 106115557138605) (lf 105785658228184424664121374) (lf 3244301)) (node (node (lf 125906229502117) (lf 123159530176596) (lf 125906229502117) (lf 125906229502117)) (lf 46734412161093) (lf 136905372803301) (lf 3473729))) (node (node (node (lf 1302663) (lf 1089553) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 7449747535) (lf 1974385)) (node (node (lf 10330428896601853558792) (lf 17046757502) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614280873) (lf 123709622493337) (lf 141304358887647)) (node (node (lf 8191210140627843104918) (lf 116560312827956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592303) (lf 1585320401457348688) (lf 3424537)) (node (node (lf 127005338427555) (lf 139652339056726) (lf 127005338427555) (lf 127005338427555)) (lf 8412634141899923931268) (lf 131407546245323) (lf 3539273)))) (node (node (node (node (lf 303109) (lf 3375457) (lf 303109) (lf 303109)) (node (lf 8560118009301034107016) (lf 138553766936676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1477224663142154308) (lf 139104396091627)) (node (node (lf 10134659219) (lf 15033171973) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 62128917192777) (lf 141303419117745)) (node (node (lf 102814874558611) (lf 15033573472) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844155546) (lf 53332555817037) (lf 141304224555201)) (node (node (lf 8265006124671624741008) (lf 131953878499386) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356260913) (lf 195720318328900) (lf 3309867))) (node (node (node (lf 40134926082057) (lf 3506535) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703013) (lf 139654889193596) (lf 3288703013) (lf 3288703013)) (lf 1663051) (lf 9298240007368016167084)) (node (node (lf 99516339626131) (lf 1187847) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136010772) (lf 186923151433796) (lf 17249018041)) (node (node (lf 6241361941) (lf 98966247473176) (lf 6241361941) (lf 6241361941)) (lf 68723570810909) (lf 53332690034767) (lf 3326211)) (node (node (lf 55528894308389) (lf 116561655005256) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933327044768) (lf 1612349146650951718) (lf 3522871))) (node (node (node (lf 1286277) (lf 3309947) (lf 1286277) (lf 1286277)) (lf 8707709976289488486564) (lf 6241755205) (lf 132507192090799)) (node (node (lf 47830836371475) (lf 15033491552) (lf 47830836371475) (lf 47830836371475)) (lf 3825639449) (lf 14967054551) (lf 1711436585126035516)) (node (node (lf 6375596055) (lf 117659019165736) (lf 6375596055) (lf 6375596055)) (lf 139101174472861) (lf 123710025195679) (lf 3162383)) (node (node (lf 1368103) (lf 131955623329876) (lf 1368103) (lf 1368103)) (lf 97926090784102505085681668) (lf 136904835899561) (lf 3391811))) (node (node (node (lf 1695903) (lf 11274616837) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 14027448523) (lf 62129722499121)) (node (node (lf 119309428007063) (lf 11275477032) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184537) (lf 136904298930377) (lf 17114587327)) (node (node (lf 53330676293663) (lf 125356405981236) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956063) (lf 123710025179345) (lf 3195163)) (node (node (lf 26940786663433) (lf 15705260122) (lf 26940786663433) (lf 26940786663433)) (lf 47833655337027) (lf 130857723322538) (lf 3375445))))) (node (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218129416) (lf 125359358771296) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 56630687883331) (lf 68727060930661)) (node (node (lf 270353) (lf 12483338298) (lf 270353) (lf 270353)) (lf 1450033) (lf 16040714443) (lf 1657386792527724592)) (node (node (lf 7969714099905612644488) (lf 12885426193) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116994424494424216) (lf 8265118743802991411352) (lf 141304359002337)) (node (node (lf 87045020344130017658339344) (lf 138550545711156) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405471) (lf 141302345490593) (lf 3391779))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 102815948431523) (lf 138553901154406) (lf 102815948431523) (lf 102815948431523)) (lf 128107132035269) (lf 130307900350637)) (node (node (lf 29138736029715) (lf 15436128358) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607917) (lf 132505178595529) (lf 9445818464106941382832)) (node (node (lf 120409073901723) (lf 1916945) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026797) (lf 53332555767885) (lf 9482770506747171700960)) (node (node (lf 11208532131) (lf 116561118134336) (lf 11208532131) (lf 11208532131)) (lf 11806208975238779568176) (lf 128108474179749) (lf 3375413))) (node (node (node (lf 6198790635083801870468) (lf 3375473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315365933) (lf 129206375243971) (lf 1957999)) (node (node (lf 117110136316053) (lf 12080021511) (lf 117110136316053) (lf 117110136316053)) (lf 103366442524820) (lf 14497259716) (lf 141303956185273)) (node (node (lf 10805813397) (lf 119856968712216) (lf 10805813397) (lf 10805813397)) (lf 106115557187741) (lf 53332690001951) (lf 3383707)) (node (node (lf 125905424130211) (lf 15705112648) (lf 125905424130211) (lf 125905424130211)) (lf 13356277955) (lf 132506789404901) (lf 3277117))) (node (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (lf 4228243499) (lf 15906480331) (lf 140203773485263)) (node (node (lf 711652314142883974) (lf 16107044871) (lf 711652314142883974) (lf 711652314142883974)) (lf 35737953542169) (lf 119311441764505) (lf 140754468831420)) (node (node (lf 14966595743) (lf 131952670539816) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401697948) (lf 140202699612319) (lf 3391763)) (node (node (lf 6912548903) (lf 123159664394326) (lf 6912548903) (lf 6912548903)) (lf 125907840311491) (lf 136904835670185) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 101716705222793) (lf 16644833376) (lf 101716705222793) (lf 101716705222793)) (lf 127007486189767) (lf 68727060930605)) (node (node (lf 1319057) (lf 13422862408) (lf 1319057) (lf 1319057)) (lf 35737416605737) (lf 8781650092566125297862) (lf 132507192074417)) (node (node (lf 7969822190145161560200) (lf 14227767313) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584834534455803985946) (lf 122610245001371) (lf 141304358969537)) (node (node (lf 123708011454623) (lf 116560715481146) (lf 123708011454623) (lf 123708011454623)) (lf 864796144299262110) (lf 1013431976446263456) (lf 3375401))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 129204361715875) (lf 16913350780) (lf 129204361715875) (lf 129204361715875)) (lf 128107668971721) (lf 132507057823949)) (node (node (lf 46731190542357) (lf 16107217008) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827497320592) (lf 132506252353741) (lf 2040023)) (node (node (lf 981886983818403986) (lf 2031633) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860085) (lf 68725987057693) (lf 9482761497348356702400)) (node (node (lf 1351717) (lf 125357211287616) (lf 1351717) (lf 1351717)) (lf 141300197744829) (lf 127558718357668) (lf 3506485))) (node (node (node (lf 368657) (lf 3482023) (lf 368657) (lf 368657)) (lf 15906218155) (lf 129207314800843) (lf 69826572574799)) (node (node (lf 7822230218758660702340) (lf 12885426183) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 170428463513638) (lf 14295793812) (lf 1024091)) (node (node (lf 1302559) (lf 16644243480) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 69825364451415) (lf 3326217)) (node (node (lf 99517413531813) (lf 139651399532616) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 136905372803303) (lf 3375425))) (node (node (node (lf 1302673) (lf 3539327) (lf 1302673) (lf 1302673)) (lf 91277957943850287122169894) (lf 1062963875027697860) (lf 9372026984762365821102)) (node (node (lf 1253401) (lf 16912449543) (lf 1253401) (lf 1253401)) (lf 106115288703129) (lf 136903762043033) (lf 17249067247)) (node (node (lf 12819095703) (lf 102266661453876) (lf 12819095703) (lf 12819095703)) (lf 4362592315) (lf 53332690051153) (lf 3227927)) (node (node (lf 6912598055) (lf 131955757547606) (lf 6912598055) (lf 6912598055)) (lf 125908377215173) (lf 9150634525732254580904) (lf 3424585)))) (node (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 15705342052) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8486466157489704943750) (lf 13429788193594314162220)) (node (node (lf 1543675923) (lf 14362386518) (lf 1543675923) (lf 1543675923)) (lf 91880723694654925561987088) (lf 53331750395977) (lf 132507057660081)) (node (node (lf 10404369013426501156891) (lf 14630469649) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015911211163) (lf 14698496154) (lf 141304224751809)) (node (node (lf 7084274890716363292816) (lf 125356808634426) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1144019871287591070) (lf 1153045214162190496) (lf 3506473))) (node (node (node (lf 1368199) (lf 3408231) (lf 1368199) (lf 1368199)) (node (lf 1053937981860438178) (lf 139654083887216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262138234951729288) (lf 139104127590605)) (node (node (lf 86321931657363) (lf 16912523388) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674337476644) (lf 8855446076609906966672) (lf 139654621610198)) (node (node (lf 4093911069) (lf 17046683665) (lf 4093911069) (lf 4093911069)) (lf 68723839311917) (lf 105181121517887267174711324) (lf 3219847)) (node (node (lf 55528894275619) (lf 16644571200) (lf 55528894275619) (lf 55528894275619)) (lf 9445602264933595545776) (lf 196819964190790) (lf 3424567))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 5436448837) (lf 132507192090855)) (node (node (lf 47830433718291) (lf 14362001415) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 188022797295638) (lf 745531)) (node (node (lf 2080595991) (lf 102265856147496) (lf 2080595991) (lf 2080595991)) (lf 106115557138589) (lf 123710025195735) (lf 3260685)) (node (node (lf 6641602578041397330052) (lf 125358553464916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530505183301) (lf 132506789388489) (lf 3506497))) (node (node (node (lf 1433735) (lf 1187973) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 6375989319) (lf 62129856946257)) (node (node (lf 10330428900450345598984) (lf 10200743953) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614280857) (lf 136903762026697) (lf 141304358756543)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (lf 4362592287) (lf 1585320401457348640) (lf 3490073)) (node (node (lf 1035923583082487942) (lf 123159932829786) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8412670170696942895236) (lf 130307900137643) (lf 3162443)))) (node (node (node (node (lf 565253) (lf 3408225) (lf 565253) (lf 565253)) (node (lf 1342097980676988962) (lf 139653278580836) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1477220814650114056) (lf 132507057873101)) (node (node (lf 10403094675) (lf 15033475168) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 101553310987325458780586000) (lf 9445818464107210014928)) (node (node (lf 120407060603027) (lf 15301640209) (lf 120407060603027) (lf 120407060603027)) (lf 103366643761306) (lf 68725987057755) (lf 141303956250849)) (node (node (lf 1335331) (lf 16644522042) (lf 1335331) (lf 1335331)) (lf 35738356260897) (lf 195720318328868) (lf 3457327))) (node (node (node (lf 79790579942186610048679940) (lf 3539303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042157) (lf 1486230763086635074) (lf 8855504637150434525356)) (node (node (lf 117108525670547) (lf 1105937) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608667668) (lf 186923151433748) (lf 16712016089)) (node (node (lf 6241624093) (lf 102264782405656) (lf 6241624093) (lf 6241624093)) (lf 95509714830349899919622172) (lf 69825498701915) (lf 3416479)) (node (node (lf 55528894341157) (lf 117661166649416) (lf 55528894341157) (lf 55528894341157)) (lf 9445602263833815416992) (lf 16040927463) (lf 3359035))) (node (node (node (lf 1417373) (lf 3391869) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 7315497029) (lf 140203907735759)) (node (node (lf 5838659603) (lf 15301927012) (lf 5838659603) (lf 5838659603)) (lf 4362543145) (lf 122609976533143) (lf 141304224653501)) (node (node (lf 6375858207) (lf 119858042454056) (lf 6375858207) (lf 6375858207)) (lf 139100905971885) (lf 122610245099727) (lf 3211535)) (node (node (lf 2751782947) (lf 16644735060) (lf 2751782947) (lf 2751782947)) (lf 97926681079912863791333380) (lf 128108474212521) (lf 3424579))) (node (node (node (lf 1695919) (lf 11275378728) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 14027448519) (lf 1657386792662171728)) (node (node (lf 101715094446217) (lf 12080021521) (lf 101715094446217) (lf 101715094446217)) (lf 136901614182553) (lf 123709622395033) (lf 140203773386943)) (node (node (lf 35736342732825) (lf 126455917625396) (lf 35736342732825) (lf 35736342732825)) (lf 8523341883) (lf 141302345490649) (lf 3277083)) (node (node (lf 89462576903014139050622984) (lf 131956025983066) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56629748359235) (lf 1071986469458493610) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d2e1e784ce9693079c2dd4b4787b616725a2c0f70f671ecc433877096871c0c370441b89b2106c07a40ad82fe02b4079473590b61cd23afc75f00d92d0606d84d88487090c11e83ac967f036c1694b0f961e107259ec403093a19fc4238a5390ce294a59dc17d06ee0eaa59cc2f504392cde05884c0966b0c941d447518ea20152599c5390b252cc60de8a9a965f02c425f4b2d87b21672399cac10b391cc639987309657100c26a4b29958612fa593c0b105712c961ec859d155e12f23fbcab50b3d1c6e42b87f686cf0f2423283f886cb0d9c02f83648c6b1c6c31a4af5895e2bd21adc35d06b52c8e23584690b552c5e31b86e096171b8431b8639161518d637086350c662c2e032835d0dc92bbe4fa84e513c51ea659187a895631aa443ec2770d3d1cfe39f881f0aed1fc642787f08e8709941d5470f91621d0c38786ab11721b543668885116a2b4c44082d9111220be1a486e48e1f1d0c16b88b1161a21e443980170e1e222435588b905b21b543668881110a22d4454834f058e030c52886e88e8722c45868879003a006c55886af0d5a1aac44a88a511721b543668885116a2b4c44082bb0f4e1eb43d787470e821d0c41a882f100a2bbc43e86cb162e2c2c456888d1597192458a487d85fa0bfc4448acb10f92b4e1a786e4956322c45868879003e007400d870f11122ac444e86af0d5a1aac35d8895114a22e436683790a8a22d438988ad0c921bb443287470f4e1ff415d8881163a2b4a585c5db16152b2e0f3837915952bbe27d8aee8d0718143414b2390c21e42590caa509a9203642a880c963f219c4044b1d818e132a58dc295040d2c6654e8828962f175458547cb8ec621143e547c590b61f1258ac4030b6d2c3658688b09033215c40c4b1386860b12586c0db161919ee37683ab0cf615e2588c49d0af12c3e41a88670fd52c36357889496172be44504b098ffe218440f4b07869e1ba2582c12906412c0e317806496030d6437247998e8a1e623c9c8550f252bfe559882895fb2b0454d4afb8a921bb257cc01f003a168257bc3ef0b552bd631786a895c718cc5714af38c9216da578c4030b752bbe566889095db19242dc4aeb90561e42574c3fb0b6d2b9e57287d08f871f0c19f4ae590c21ea2415c86110552b8e31a80648eef209c3bb4ae187d6131a56fc7b310ce1f3a3bdc8570ef52b760b9839695b70c8c372477d90b61df256cc6070b3d2b5e1a7831a95ab1bcc2dc4ad3898222423cac7410f292b462af844f0a312b3e31c806490bf218442f4acd803e006c2604ac78f661d1c5634acb803a006c15d82cf159329543d34ac78f1e080a3d8c7450f612b1617d82a904350d6e1ad806495871d0c4024ac189822abe417884f10051c3e3878717155d2afe4028abd904e1eba55dc7ed157321843ff4ab78b422ad654387ac9567219c4324ab18e1a1c54557c8b90d9a22d23dfc7470f7d2ab61f7843a95571d0c3f94aa98c461b8a553c40909aa11ec2db4aa5901a2154434454d8a9a102426a4aa386b20efa550c2db03ce0aec2dd8a9f8f4e2a76433883495370f642d04a998b5e16b4236863100c92a5e1198602889b11345054a9588ce145a549c2d9052a079c0de8a918b72080441a88670f1d2a3e23386e094c3038406f8a4494bf1ee4379c84f1075113653086f3089a08c4119891d11ba227c3698a5f13ee11442278015010204a4546c31b151705cc2894a898252144a543c741105d2a1606d82d09507079c1674a7781b602c426b84bf14bb29dc40446f3889a08c448e88dd113e1bcc52e8a130d9a1b4c50889f7024e04840408a51150317ec246851094bb1134118891d11ba297450886cf13ee2a042884a5d94ba1b943818a0e94fb1bbc37146f394ba29f428c89f70da6284c3678a1106361bcc3724a7d94ba145c4fb86d314261bf418d4a5d889a08c448e88dd062a29745098a7d14221b3c4fb85191503159c2b2808094fb2974509891d113e29bc53e4a7f8e7e1ea415c4a7d8bf61bbc3704a7b815612fa53cc40307b229ae53584bd14ef1d1c3fe4a758b6216ac2ee81d694e31d1c535c80909a9295e00081bf14ad297622683150da6145c4fb444d889a0c7c46e891d14d6284c5388a5d0c0617f4226889f14de284436789f7089e0204539c38b064129c65358a13089a0e341904a6f86a62942535c44d123a227c3668a1114d60c7c52fc6cd14220d4c52f4a6b8c0229441a9831e889b247446e889f089a0514532812714ce297450986cd14be2844528860094cf17f4301825b08ce0192226c91d113e1134094811d13ee0c643678a67142229442fe444d941e227c46e891d063205ac53385fd0c06119c226801514d60484227806501020964536c27f035929ae4fb86d30d9e284c5088a698e061b92226c91d11ba114422689f701021b4c1c58a1294cf05ac48e88dd113e0a0c0408667090e284c30086cd0da628444fb812114a129964fb8a638da6298650986ab141d297e48e889f0d9a1b4c50889f706a211240324a5d8cd2199c040475f8ebe1d4e02a87378e6e1d4a398c7310001296e228860094b3000452bc0550e62215c3a84a5590ce1eca529c8350b6d2946315862900c9293e2278a4d8aca1442525c343063529262058a4788960f32522c1ed03de290e000806d0e6a216c3af4a418ebe01b251fc3c90bf5) (q (ReplayFast.packedGroup 6 0x216c36c47db90b61fe23cdc8570f351da642a87688ec721543b1476b90c21daa0d2c8610349026e430809a8f3f219c40a47658fb61d923adc7db0eb51de63ed87788ecf209c3b34789904e20421e2c84f078909be427826e8db3216436c478790ba1b621e2c7e107891dae3ee83c48ed31f7c1e247678fc60f12137c79f04dd06963c381a48ecb1e240d2409b8ece026a3b1c76901351d6e3b5809a80db1d9403647578ec601b202ac75b00a91d563aa80548e7b1d5c02a40018e7a000239dc73b00011ce639c8000870719241c14a61805a2982522c02f14892f6627b8bd8815b0b9c0564c2985fe30a260dc2ff1835038e01680e28533022414c4187810e061a0c4c087031102d600d80b4838300740e043df803e0f7a1eec01f07b9127e045849e80830064020403f803200fa250c08b0941010e00c80429847092c6114c578e2e1b9a629c2f1162530560488c5297fb0bb460a4aa38e2e2a8a25bc09317f9105e01c8416882700e42094415807210521fbc02707ed012e019804a8967024c25944b5812612da156c0930969032e01180ca819f008c06740cd80460332068c02301a10aae04882ac833b02441554197811e065a0ccc08f0339011e0198046809300cc02440e7811e066201ac03501cd03ae01a80ea81d300d407441f7806e07da076c03501d90fce01383f281a7008c06942af81220aba0cdc08f033507e601b81f887f3009c1fc43f5804e0fd20edc02503b5076601281d883af00940eb4b93811e2e4a612c02318492f9e2328be686cf009c1b34c55838a073c11b4c5384920aba628c6250b59313e0c282e707513136031836a9897113c2884c49889e17ea623c48d09021a9a622c44f0cc617ea621c6230dd1310616e8a84987f17dc28b47ab90aa1eaa61ec6250bf611942d54c3b82da0c6a61cc61f0c42019261bc22b06311d763ae806c986b093c11b4c33889217ea136c26d04d60b3a618c54516c51d6602a881b0eb130be434882388062154411484d8b121aa241cc6a108d61a9a411c8390b6d1e86426884f10451cde0b383bc8e6b1cd40004297852e015439b87a0985b098c13082ce9857029415c47e790b61f9a614c5e7184f140c36546e786921b9a612c09f02860342611c1a903b530860228104983f12441fd8438983b06ac18c4c1b808a140c0864aa5954a2d8a609c24b06311f2e60989e28707192c326806d0f960e0a60cc4490a21305e119831893a71b4c4e94c1583a62c4a609c6cd13c1304636689e2972705840a08198831f063c0938174906b2e4c41a483b909e191c41d85bc981f151426b4c0d87da16aa605c321063205145334b0380da1d743a4463d8c622c0a31dc63b00c618f2604c06100be18fa603c6e50727144c288825b028a2a3c0324391872601ec1c84c0584fa08da601c5430af211c426a4c0180c2018c1b14bff85920b140a580cc97fb11ac2594bfb85be0dbc1674bf98dae27f25fbc1c70b591fce3f98827107a16da5fac023004e13325f9c2db17d706f45f5886497e323b40404bef8d561acc4f84bed828a145a3aec8570eb92fae55a82b697d3100c58c4be78792115258cc5b7163216725f2c02302962b8a5f1c023004e133a5f0c1b906620ada5efc4bd155e16825e4cbc909a92e5e5cb85bc95770f6420e8abb09792f762a28b8497b719245c24bd98bc22f1a5ebc2950d0d2f563668bc497a7186c4944aad89ee2ab2400c855100120b642a882c8eeb21543ba47ff8ffe1fca5e8c6af12291fbe42a87ee979f1b5448247bd8fb61ef2596c60716592f3624e81850af52f2e0de82ba97931bcc4074bc7812602344608073087210ec1f08416978b1aac49c4bc397821f525b9c09301222dca5a9c091011e2d4a556c5db012602345564bc1909e21325dfc403177b127420e4bbb8d5a19c25dcc53b16dd2ede316809301221c4c5dac5d50d512af60e985cd0b5d20164028abd05712ece31189289763036c1708b6306f22db41684aa38122023c1788aa2975f29543fe4bad85a2298416747618ec201b25d5c40316812ea62e385aa96e7191c5b986a48b9f173c32b8928974f100c5d2c4d5101e213c41d85b6974714ec5b14ba18af620964138824973f181c2ce4741901e1d0441d85ba973b18142d64b9b8df217ea5cccb1f10392e5e41d87410f720b3a5cac6ab12612e4e4338846972319c42fd4b8f8d9a24e25c6c0c7021d2e2e3cc8206970f02945c34b8981820b2a181c303018e0c225c3c3cf099921960de859e8e8f1d1c4328b8586f21bb22e7c09301221c4c2e786a68ba71abc49844eb8c0a1672208c093011a10442e984eb08712e0e05882ba9703179c47e8b7f83ce16e25bec49d0ae92dee43487b790aa1eda5bcc86916ef215441c4b75837a0adc55a8a9a96e718744944b7183da16e25b7c4031013127426a88090e8e20742ba4b6d90221ffe41387ba81fb040407e80a28e7f1cfc3ff4b6b8d9a24d2594c2bb16521eba5b4c0db030a135c5b3c8090e8e20742bb4b658d5a24925b1c0db09ad2d8606d87471012135a5adc0db0162135c5ad82b896bf0a543404b5d8ab6164a5adcb1f0f4d2bfe57f859e96b30c8c374417b82f615e23ecc7050dc11d163a287d896af0244047807100de0ef4355839896ab12743434b5386da0dfc1dd834912092d4606d8b4f86de0b425a6c7190dc1) (ReplayFast.packedGroup 6 0xfc45d44d318c5a1b82697c2a70d492e760d78b9c9a5b1de440946158eb2185204cc77b013134ae14683a6964f0b9c5934d2984b60d8a693c1bd0405022604580890d092b3e31b8ace997f32fc0de891e9a4b0f5420e4d238046009c26888929a43023c04985969a3f00c401684d89a3b1d743a4802a9a37155c2c84d1980aa1fea68bc3db0c12301a68ac4f119b523064608cd29a270bac0c283aa9a23182c34041e183c216e2678ccf10bf9343e1e48cd788ca0fd2661c5131903339426748c199ae1b544b68c81147a342438b8713137628dc19282951a1e25b438b89bb0e2628dc14a8325118225b438b89bb05ca0c9415b81af1462188c66185ac9a1f287c46088c29a1b1d343aa48c195ca1f444604d0b99f61072684c6d51475341e2ba81550af5341624d845f0cfd340e1fe84d49a03060c09e857681c7138c2634097812e038a67fc4e7099533f6232851698eb16b42d885db07e521060458c748c2b210430a4cfb963e1faa662c2e7198933e624e868499ef13dc66d47578eae144267ac61b0b5533ce44d860099e3226c2d64cef8a5633b605984be99d7126c2ba4ce9864a313a3c2c49d16fa04e42bc475782da145a0c3c1870eae1e12673c57908b215da672c143013e032a671cca91481338631185b0920300fc210481b88c612ca0abc32b030a0ea208ac90100120034005881a8133055c04c811499bf002c3f1423b8016214a0d1c1a30476087a66ec09709ad2c3605284ca8f071e0c52081870927124c2bc40198036006458680f499b70fbc2634cd987d2131a615cc2b099532066408cd7861623b266ac0ab057932066408cd38daa2622668c3db0ebd333e4c1864912fd333636a8a1299033204665c6d5147933266548b2e835706ac11a4cc78f220802640c6d5146225b449c88bb190a26ec17288bb127232144dd8325192a287c6408bea998b0c9465b4cc38baa172451b8c8b1451330640284be997f02140448206997b0994135820089871d74520875119520f6c2614cbb8c9226c2455c8a30c4622aa65cc88b14a226ca65bc0b1189e32d657382b8996708a42fe4cb1864a05f41d4432d865a32be05982b8806f00340048036995b189c2d84c7d8c12126c33f4c07837a168a1c9c6e507261b825f6c6e50dc2096c5f18c0717da188c31b8065028a052c28b84cf090a2f9a5f6c6e50dc2096c5f18c0717da052c0328a8f0a2e027c62d4bed84b62f8c26584cf09ee11b41fa806507922fb2291c52318f92aa65548a309957188c5184ca98a56149c3a94ac99592230a653cab505750ba61748b289943149c65046178c2e01544214ca5924623843af4ca3837a2e1e4158ae50b422e1c15d4ca1892e15d264fc5af0b5609640eb4c9d964612ca64dca2b093a271a64ccb090979325e5188c958c461b82649c5d50b59324617e86ca991f0dbc4dd4c8d8116021c2bc491992320034004800b0fbd322e14a887e80030f7c00087e899131b54643c6d71409321637086e506ba2942641ca8f079a11b43704c818c0a1b8263fc52718fb0f6c25e4c7b83ce2b52594c0b11651230e19288c293ef1b5436989928a7f31ec29f89f70a9e279a29fc53f0a8a279263dca1313ea14ec50245ff844a17fa63cc481091210e263bc233181531d624d84950ebd31ce0648357058d31c606d84da98df284c28f8a0498db059c0734c6b8c7a01941f885b098d309f414081ac98cf08cc61c85fc98cb30e42fd4c6380fe121430188b704693186368899a98bf122424283cc81d705c40754c5d8912105a62dc16d02553166039806f0ad5236e46d8a2a984725b45a48a28982b1234338893b80f615aa47ac02500460b22478c07900ea15aa476c6d111d31b344d148e589ae238e5b682d291bf05c40764049811a012246ec2df05c224ea46dc607142d23660078279046a016400448d58d9e1b444c948d387920f9446648c9801e2322468c061025523362fd88b70c89226e0d4889a9193030416482c704ae0762462c45108920fd426348c385ca06f415b48c186de0b7c1d348bf88a20f3245bc5fb049e180a44dc24b03ad21fe1b782df03ce0b3c43bcadf074d219e51f83f108a617ea430c2df03ce08145b1802a802b22bc00a485d912e217242dc89310b52166445885890af22dc42b4855913e2152429c8b310a5213e45d884e908b22ac4224827911e209a40dc8831035205643d88149023229c40847f991461fe23f1c87f0fc51f8644387e08fbf226c3ef47dd90ee1f723e6c8750f9900ce0108032805321c40144081804a308a025c27118290126010804a808f0084023404380420122015c085005500fe042803e80830214021402b8056010201fc02b007d010e0158042801b0034040400b80160202004c00901010056474801490bb236400a485b91aa005242cc8d10029215e478801490ab237400a485391da0052427c8f5002921164728014904f234c00a481b9192005240ac8c30029204647180148ff3237c00a47e3918a00523f0c8cd00291f7e46d80148fbb230400a47cd917e005203bc077002901d603a8014807300e400a4037806e0052019c033002900a6014801480f301e400a40558f9a0152000c7cd00011e363e6878c8e9f1f343a7406d903601b239dc81b0e751d5e42287568e7b211439e473990a61ce23b7c8530edd1d36429874c8db3))) (q (ReplayFast.packedGroup 6 0x27d435e82d7050e0f3c0d883c112a60bfc5548c97143d0f060d882870d5e27d435e82d7078226ec06d83cf0f46278c0588d4d09821ff44038a550ef20b441cf80f28f4724e445d87ff19121e8c4d147ff97da1e8e37287358dc20d441a9846d00c90f0635789f503620a1c1e786ad0d7a0b5c49c88bb05f62aa45858a1e83630a1c1e786ad14521abc4fa86c105ae28f43d18a1f036218142d683c112a6036c39a82fb0ffe25b44e781e707de0b4c4f187b501622ae4260473592a606bc1e782d713760cd46a682b713c61e9c1f78b1f1aa50f063d18a1f0d8206c430285ad035e28f415886ad14520b5c17f82fd12da226c4dd81e7066a0adc3d38a55059e0db41b789a306420c640ffc25715b506c63d18a1f147a1ab451486af13ea1b0436182d7127224dc47988bb117207fc51b8baf0f221ed43e8884918560bfc17e896d1376079c19a829505a60b3c518887f04021a0410283ad01aa037c070836d06ea268c0d781b10c8e192c01d8177181616b46288c771482041c127873500ca0f0405b884e98572ebc3da87a3143e28f414383cf0d5a28a435789f50d860b5c4a980db05a6079c4b682fb13760cd46158d4d139e0fbc4f14baf8f46287c51e8287079e1b0c16b8ab919e2254c5d789bb0ffe273c1f78b3713c52ebe19a8baf1a9a278a678cae510be07fc51b87a3143e28f414383cf0d5a28a435789f50d821b0c16b8939126e23cc45d88b905fe0bf44b689bb066a0a545d782b7057221fc36e89e3035e06e40d880ab0166268c29285310b5a28143aa8a3108da1ce431384070ed6019421e8c8f8242145a0ffc7a3143e28f414383cf05621ab451486af13ea1b0435e86c305ae07fc4e784030ffe26ec61582ff12da079c6478837107a2ae45d78aab0f12278c25e841d09aa14a424885390b1a284a647c5bd0c8e28c430d8cf098570cd4201895301b635344f18baf101613625d7c33515ca30aa3ffc6af13ea1ab45148403050e0f3c16b82fd05f6254c4b680db03ce00f416987ff083d07fe3d18a1f050e0f3c3568a290d5e27d416b83ef13c607fc4dd82fd05f6254c4b680db0162079c1698baf098107fe35789f5050e1e8c50f83ef13c60fb451e83cf05621ab451486c10d7a1b0c16b893911760cd46a6895305fe25b40f38c8f014a02cc6aa81af11360adc3d687a71a9e1e5452a8239051e0b4c167806503fe03541b6836f0076268c0838141064135562d6861b1461353e49b88f311721e9c3d78a55163e2b0c16982cf01c20dd425e85310a521d4c5098a41096210242c6853909a9323e16b8c8e9a9b02c4647c80509811e8e51e8287079e1ab435789f50d860b5c55482fb05fe26ec4a983351a9a0ae43d68a870f46167255bc4b108711e8e51e8d4f05ae1ab435789f5050e0f3c55482fb13760bfc4a980db066a1b0c5148ab71a9a0ae43d38a551a6e2b943e88b1f037e07ec49b88b90c221e8c6478d539756273a647c2d70d5a1abc4fa8287079e2aa40fd84190082323a6a7c6071a9d0f1e1e38416991f0b5c35686af13ea0a1c1e78aa905f626ec17f895301b60cd415c87af0eee323a68ec4b10b2d2ade51e89bb066a0f3c16b8ab7056d323e16b80f48f470cd43a5874d0ea61e8c0bf829907592aa6514893711e625b40f381bd0b4220a44198a9d14aa1e6461185b905a6080c201840904da038406d8d1c850f0ac43568a290d821af416b8aa9147a356417f82fd12da26ec0f38d53066a0adc3d687a70f2a1bcc52a82cf06da0dbc4d18c8f143e2fac3028607040216e451b82870c8e1a82647c5af193e072c44d831906422b6e0a2836a95531ab451486af13ea1b0435e86c305ae2b6c4b681e71aa6355c4d18d550c0a323c5548a1f17d6219419288291376295417e82d31abf036c4a94c8f8c0a079c49c88bb06460adc5f587a7143e295456782cf06ba323a6aac96d1aa628a40f386e306460adc3d687950de6080c6aa8c229aaf1af43708adb12da0b5c49c88bb0c0a355c191835317d62b3c50f4d578d7a1b9256dc6ad14521abc4fa86c10d7a1b0c16b82fb05fe2b6c4dd4d53835e06f46af4adb92a6036c6a98adb0ee61ed41688d5701e60e7c15c4adb92a6354c5728adb057135861688a7f94fe1ed26afc5af143d356636189531aa61abc4fa80db0d5a28a436082d7147a355c6ac4d5d93760dbc4d14d5b86360c84126836a9ab31b0416b82bb057206bc19a85af1376287c17d81bd12d9355e3d387af163e1ddc26c80f51aab0fec201803b086e273a6a8c31b049a0c826a7c6ad14521abc4fa86c305ae24dc47986d1070625b417d82ff1376254c19a8d4f0b3a0f3c6a982b90f4e1eac52a88631aa1354e05280b1099a278a6a8c3351a9e16741e7859f037e036c49b88f311721b7422e84c713c602c429982b90ea21eb43d38d3f0de62c7c5534d4f90661ec415c8d4d814a02c426589e2870721945f581e710520cd454e8a550b720b4c167815b0705352e4dd896d06570cac6454d4982c2163a61ac31b063e09ec61a4d4783a616b26a2cd330b39350e5af8d419056212219cc33902fe0eb269fc2d11a6e0ddc3ae48c58996339446285169a7b059c0cb4d3b8da234e6226899494af2474005800910a911de0db8a5682bf00c43a9847702be290269bc2d104d20b4a053c0a7057134d62ef8045086d34ce1e784c69753) (q (ReplayFast.packedGroup 6 0xde401c82c702862b5c449403980060d8400a8039006601e417b82f5102a1f8c0ec8295059603241fc86e50e2a1b2442a84b50866344c4138d570fa9227e2a28bb0912f0d846bd885290e3000c43848938daa1f821bec55306fa1bb2447c5450ae9222e38386e0910f0cd436e447787b60f4c23b4883832e164a43dc1e5197a16e243ac0d909ae0554079405d89ae017407948718e3a32123ebc0db01e51b9e05886e68e87178c36546e787b22b04598467d866206fc15f450588060ff629d84d4851f0a3c0dd820087a30f442d04289830a03ca134c5290979057e24685fa804b20d434240178e121b9a002c2690009001e0d082b6800b09841d34003800e0014001801710a5008e2bd80218cfa0eb200bc0170042220c01180250d860b2202ec1771665009e1a782ca802f001c0028003002e214c4438d671115005e00b802111060b5c47a40178042220c443888b0046001c0028003004a057c3da87b90f6e20ac55c86f30fa622cc16482cb05ea0bdc19187e3102a0ea41d38289052a0a3c0bc817f115e01743568811004e228c5fa887510e2005c2dd85b908f229043a983db0b3a118425e4027804e00942ea85ae82bf0b3c459805d8042220c0118007000a000c01282c905ea229c3f14021910e222c6ba88bb06f20ff402e802110de1d146c7402187fa057c43d8021004635f444b888711160b646ba88bb06f2017416880d5020e05dc6c48d811156227c2a2887510e2001c002801700061bb41368d8f0fa61f5c5f187ab101a209444988b3180615dc17f8a410fc62f84654405d87fa14146be88971156227c6ba88bb0a8a221c445837902be21ec02e802300421eec3db87890fa6135c06a8d8d020d0ff66be88971156227c6ba88bb0a8a221c445837902be21ec16c887510e2008c01080171b2e22cc27d85031126223c1fe87b50f761edc55c8ae50f1220943e98869026a135c6c38ca11b261bb406a80e10ea6041452081770e850ff6455815f10f6221c4458d971aea22ec282837905b20174011802105a203540828177033605841fe886f0e8a360a1fec887115601746cb802302be21ec0108d7d112e222c16c8d7511760de416880d5020a066c0b0817701be0b3c6c4889f1166140c44785050a8a21d44388007000a005c00186d50dda1f84136831b1b060c8c3e987ab101a0adc6c384d503420ff26c6c1771b1a066a6ccc82d0b41365e36188b28a0b365c0b2815f10f60084011816f0a09365e44388ab1afa057c43d805d00460084001819b01da141608381051b2e1b0c6be88ab0a09365e0af887b000e0014001850310a514165f185049b2b0a5467c4bf597ea216a6c7c8ab02be21ec443888b05b20174011802105a203546c781069b270cc415b823d074d364612182b68eb702ac3ad4d8f82ee066c0b28d8d82c2360e443888b05b2001c002800307522cd41918d8289cf139c2664d7d8006001c0028d7c89bf137c2194d8b9a1a00fa455c003000e0014455885d1afb1abc4294d2385060e5a455cd8b1156348a539c23114e522ae00380050006358c6c5888711160de400380050006057c43d84d30a02360417f87e305b222ac16788a783ce1ab445348ab8e2a1b846be87b515ca0adc0de88aa9b17001c002800310a5362616c837701c20b42657c333195d361e2a8840109a92cd616c836f1669361638386e49b070c6c3f04d8180460084001810b021e35fe0b180ec82bf001c002800302be214a6bccab9165d359e1bc8d2289270cd405885291981106e2a1849282bf001c00280031af2106c44f8007000a000c0af8d669a471aac45d415f81b6221c445818505b221d400b80b101e61dcc3b88ab915ca295458f8b2f05720b4469b84d709b2149c295833102bd106e443888b05b2001c00280030d5e225c06d8d7f0e2a348c0588d8116b60ae420d85390f5e209c3bb84fd01e605dc2c84d81910e35f44454d7f8d5e225c06d888711160b6400380050006215c19a8d7f09e613f4449888f083702c46a682b90f4e1ebc58f8777083535fe0018005000e35fc42b4805816220145974d7f910e222c19a86af112e036c16c80270046134444980b116b60ae429c87a70f5e29543bb82d101e60de40bb88bb0e1a16426bec007000a000c191833510ae353e38a86e4910f221c0018005000e353c42b8349116635ee38b86e49af31abc42e40f581ea1ecc1694d778e4217843654d4f9aea353a3e3c33f0e7a1f1a1fec3fd148530ae2a78c2a9a47001c002800310b613cc6914887910e35d6003800500061aac4294d73881216da6b8ca5505a535be2b385109963049c2894afb86e632c222cc64f15f504fe1d58137074d04e622b8459097904d609f83a9027204d425f413f827e04ec25f4d6d8a762df26b5c26b048a1d7a6b4c2310bf9359e5f1885a9acb0de41674887910e22ea6b1c6cd10ad356614a82009aaf2f045aa4d558da2215a39fc1850e7e2cba6a9c3d9037a2f7a55fcabf097929661ed83d314b1353e36688ba910f1b544434cf1890a145a615c7bb0f122d8a309c16703350cde30983370db9138627084ca975f189c312806495b70bdc554c0c7058d21fe030805f0c851d063a084d8840b079c06d8403007a2d0440788130f2a1de43de820501ee0e8416a47a38bc210ea1e0c4070812290a143c35f06c201920d8c6ad0d5e) (ReplayFast.packedGroup 6 0x24b45ca8939124a1924041847b00ae2f645e786e10e5a247424e83cf17a2016e20187f30839015e5ec8931011e2484049809100ae175439086a880af24a40418931172a117c02d841907e601cc03888d30ce2023c490847b00e61abc2fe886718b2015a22fcbd901062e54498807100e6174c390845e8ba72e54498808300e201cc145845f92522eec51f428b811e24840498091176907f65ec85ac82a7226c18c40838106023c4908bd90b55020e04789210ba6245449885d50bba172449688fd124a2f14201847b123a127445e808310e615143248a53103a211c3f587850af21a1433f8421083a0a2c14a829108be00f40fe87530b7a1e0c379815310d61bb25ecc929011e24843118bce8197003c06544e9811e13a25e9c64d19c52f3e5c08934978f02c416e82b897032f544984059843601640fc4b39811e24842ee8091011a2ce25a5cb4b08392dce17982c89673074c59c4b6b85da0b125abc7211921023e047893095d306a40ec4ac795d210ca54fc0c705951f7627c84ca8f0f1d643c343838c0e0e0a3eac36f02ad023e0478bc48d870fec23d891d00e201bc0398915082e13541e58da280af015c28942ef85de2aa2047c9310d5a023a09fcac705a5023e3ee890d0faa244409f890908f624744928a9f0d5e24542a2840316d613ec47c8091011e01c403780730d860ef41df8b5718e20db41a18813022a1ef46204b6b8fba16643ea89110d5e11ec375807300de15ac038805b098e0fd41e485111b412d4e00880ca953f04fc484871716d51f763ea8911027e242435689250fba24b43668649126a1c5c5a986af124a13dc23d891d122a2f1c2a28b8116f21bb23eec6af17b11f565b2813f121201c403780730faa1b3449a8aa3022a2a7c16b82fb05fa23f447c81e7037a1f7254fc13f12121b3449a87170122023c1df8349179d1f765c18a9f0b711f5609f890908f6247404980910c8e192448c892d126a1c8435286a70c0a17846d6890c8f8b090412383ac8b9f1d2c015449385ce124a09fcbd311fa1f742088925027e24c222cc60b0ea1104616f834183ce16e441f87bd1ac904fe5b585cf125a1f745e988fd06f211ec48e8295027e1f543e78bc115661a14376849d0a8a24342088914827f2f4c47e82950fba2dac36d82df06f211ec48e88bd010604fc1d583a702fa0c8c37486050d02212c42386d5105a1edc559859f1aca11640dd81bd03c60d043e28a4092331924496871316e51f763ee89189b7b187437447dd96d619244968b730e2624c202cc091011a08740d3821a80af01bc02b8059001e08cc095405980e201643ee812904692f4e4988bd3125a24a436689351a431c4c633c61d0dc12f4e1bc847b123a024c048808d17a624c435786ad122a24942a286ed10d22ddc58a8af315da24341fd81dd0bce10e4361821a97a7192448cc92511a71ab4498467b86f2204c4068745104221a433d426b84d62902298c3e911a50f5629883d5097923d6047808d00ae043c086809d01a11c361468c6689d32f4c490447b88f624e438684e9126a01c4037807311ea2462538c40314e21faa58dc1150aa70b84058833514fe36ea06cc0d90aa6135a386c4e9126a1b3449c870d12610bae01e82eb163511ee2748b6a88e711cc23d867e89d313a438a89309767114428844e989d224c25b0c295075913a669084f3122213a448a850111f213f448686e10c0a024c04785930a722ecc49083d90b3a2d844144dbb86f22a126dcca55150936de12083a69b6b181433c86e906460e9a5a6c61d169936ce0f08730820304a418f40d38202034a6d8c3350571346668c84a09b4714e429d8da29b5f04a428b4d41893a0f6433f8d410b3936b62948b249b5720ac40549198d9e24626d4c3810ca21bb26d3c10d021e02740764da5963e2caa6d1c5111231368636989189b3f10e41e3843a9b3b0d7452847f7837a1fdc4614cd7869e0c6242fca3f19ad185642f8ab90a5212f453d80b30c2a1b726cdc2330c01361e16482c50296361a6cbc2c51b1f0d2c1a680649b1b0b2416285ad0b5e052c2368d8784b60192536c5f504b229b45ae4d8384620c6414185fc9b030bd417b80469afb0d1c090814c9af713942634d758dca1b841a98ae29acf29441b086e49aaf133c2d482ca8c2b091423b845f0c2933c606080c9025933266788512961302cc63b8b09097d205647c800b001a002440a4cbd85b20b3a642c49b0a4e223a63bc1830a5615da635c14b0195319e149875e98cb0f0c26a47ff8dd20c8c1d6400380061ffa39ac0030e690a1e0018286959f000c5674baf80062eba1c9c003072500de00180369873000c6354c0b800632125ffc00318cd2fd60018c7680ef000c03b48f1800623c25f1c00318c901d6001807480f3000c03c463d800618f25aec00318152cce0018c389617000c5ff4ae380062b8a560c00316150d6e001835a8c6b000c31a4a9980062a6253ac00314e90196001806494cf000c5334a5180062942537c00314dd29a605881850cfa03e4664874b008123d6049808f16b90e0e16d8382917711b41fa48b389f2032a457c82b0b3922ae12982ae914f051409548a3849608d244bc147077500e601c885291270a5468988148073000c3ee8a5106c229a400187dd14a20d8430e86290c56188c302807500ee213c44b839710b2)))) (q (q (ReplayFast.packedGroup 6 0x37726f2c6e90dc20d243964a078a8a281a6f1c3131bc31ba46ee4ddf8d9a28ea6eeca2f10b31b34518420b8d5621642d38ddd19920fbc1f883170626048435885f1035a0194105825c9bbb21642d3856500fe1ac46ee85df03ee06b418b85129bbb004c1f984650a2117062d3801307e611942348515091e0c5c20985c10359216642c8313199121662b286b10bd617a442c8cc907d60c5c09080650386097410581ac9bb71ed44a78c4113e137661a980649baf04840a5831e9bab29141674dd3801208ea6e8cda31b9f1b343854dcd80ca11245d64dcb8bfa187c5998dc990f624326e3c27f072d02860b480a101d9080e0de82e50405368e0058da29b8b33245f385169b87332428b8be7099d3706352869f04e209242ec819c90bf2eb4599885e89cf031c27348438e0a18ca30cc055108618626dfc57f098d36ee22885fa9b6f00344224dad866a0ea26d0cda102e612341418da3801200344274da1891a05cc141800a9b3b1a9c34f82550339365e22889309b1f0034004800b10b936363ae874900810abe10d821904a20aba6c3c06507e2131a155c2510555349627a84ca9233157448c47c794ee036c5c1847b0a5214ac2938289037e1f1a1abc24f063104e609c8d2486ab0d5c1aa80649b03144c288812108920192573c3a715ce0ada6bac351186d34f62cb8d3d0b19326628d83d9193222f26b3cb3b1081351e0e385ae9a270a546894d19838a0b12319c6e50dc218cc1434d11808e10ca117c22f0015342e36a89909a031b544fa4ce3863e05ac0964cdf868e0d140324cb98dd232961a98c6386a2019262cc6e50dc20d4c5674c3b8da6279261cc6d313e9302e3828bd497ff1c645ea4bf58806153c4e04247848e36da097c4f909962f94062896f025e316c1c989850e06334a5f8c22706312fb632d865d00112f9605d87dc80af015c6ce4a6d80ae29b25f1c0571b012f8602b8d8697b3015c6cb4bd580ae35d25e8c0571b1921c602b88708007015c001473580ae1cd2143c057050d2b3e02b8ace975f015c5d7439380ae0e4a5e7c05719712f1602b8bec977b015c61c4bbb80ae302a5dbc05717fd2ed602b8bf4975b015c5f1400b80ae002a004c0570011003602b800c8c7b015c31e4b5d80ae2d72599c05716652ea602b8be495c7015c5714ac180ae2b021adc05706b518d602b86349533015c54c404780ae011a021c0570085019602b806494cf015c5334a5180ae2942537c05714dd2e560a48aa8971f095c0ed40a785ce029a11dc057001a08ea5c0c0570aca159c5f84b7983621d4a5b2c05703a6351c2d7846d1b0d2d6e51b8379136921ee02b8d8e8f8715d46808d1888f3015c52885fc813b015c0068cde806b027401a439d82e630ea09dc2db03ce06f42d0882910662a7452a87990f6216e42dd82cf05a621ec10082b7057611e40ad823f073a04ec3ae87c29687342c26c4b398dda2de42dc4abf90ae2ab6366884e94ff29fc551ca3d150b1b3c5024a7f8d9a1b4c5014a53946a24e63668a36926b015c004800d007124c630085fb04fa08d2496c2931a2124a602b800b001200343f0492580ae359c370492180ae1c5c605491d907a1e242a28b2a8e870bec39087429233015c22480650236144a48ac1c718d121ce0b48872922305cc482490d82420c7a33dc5e50cf524263668986920b05ac28948fd954e2eb240dc47d103523e602b845108920484094806514da01da47ac4b109fa1632469c3d917d122f629d857491470b645a74873814204aa3eac2e10fa9219e1ec8bbc88c711f423184b490b30d9c288428981620b9c1444811833606640a3804502151fce0a5836a8f1f100c1ec849d0f0b342c595405d81b602c416e8a850f761ddc3c4805c8f0729fc542470b80ae002c006800910ad1b0e19a860705ca2faa33dc045043519b6140803780ae00da23bc2b508ed19ae1708dba8c2b015c0a180648ba719ac03f866c88ef006c30a401d803a11da102c2df04090f0601883c088f70b745ad4187810e061a0fec8a5194906c61728be0835718bc5d44093891a318a048c6ab0361023e13c81aa80e706a4451407180ae002c004800d102101be02b800b0012003442c4037801600da02cca3d181e27ca02bc057121a023c490867b1262023c4908059035e07f202cc47b123a01640478921170224d4039807100de024c08a8057121a2ab448882d9012223e4058818517061ebc3bb80f301b62f42048c08f1242015c4868aad0126140c47a82ff11fa2d940478921176e24b402c829500e601c40378093022a0b640f38bd904022d0c3c7893914aa3592046c1af079e14a455f828a80b32f3c498890900b21c5c41789050d56174a02cc93112120bec356808f1242015c48685df0122023403880588ba7024c46044e987de133a049c93109d22ce447e82df1262024c274c90915462f3a049c9310d5e24c4356808f1242015c48685d310d21c2c406847b123a024c04689150d862e0421c89350a062edc47c892d09d22f12385c057121a023c490867b8bb624c22e9c9310d5e245423d891d0d562f543568939126a24942a2837912321bb2274c0db030a151433d8c0e88bf0cd4145c2d9056d015e22f89351262015c274828b0e162e3a22fc08f1242015c5db893081070de40f38cbc80af2e545ec805708f62f3c370872d0d5a) (q (ReplayFast.packedGroup 6 0x1b544cc4e578cd2316e724807687f30fe41b3806100c6145c62d800f126139564f08987166e2542729c1c30359394633482250bf9393609280749c6732cc0324d55988a0fe41b380630c021d5c117893097db073c16246578aba156400545e59c66195c6aa85e500c2119471a85170eae316c5f685fa8caf38cc32b84291126319c31a86e90d1639341f584cb050e052c1b1824d08f1393e1bc898a9c9b0d9c2fd4e4b8daa267a724c22f0bf938fe08d81251c7e0192723c065046a02fc03b4e458a2238dc28b46579a1e17bc32b85fa9c870dbc4db4e418a2637a430a809f1c7f32cc03a4e3d9be60b2a71dc6d1147138e64f98a2716562732719ce331bfd38de0b68df29aff101c26a48c9821e23246bf810a9c5b144471683669c6b343c2884e338fb23182718c00902552e4e1aa82ef17260eea716c5111bd201f45f34e0385e20b1a700c559091d358e2ea85e107e90ebe3668a10862f0f243008e07147e0c5c28c8173075d2e7e50f8a37173e28f26aac5d90bca0fd2697c9f3130e31044a84cfd844e2112560ce07045617f4300844f0ce1224e1c78a388fc71b4466547cd8e2e2b0239fca1313c626244dd873f12a51bee03b8dd28def06b403b468f8daa278a246c70915810ebe246800c873323a44d043959c5e1c2a1c7c6d1133d0c463908d2e84770034105c00b1c0100a64188ac3097a277a00ac20b071e0e5400a85a71c0e08ec01483e912220c441cc83f7157d0e661888e0715123604289807904560c4c2fe825d0d1e16fc33843118dfa0eba11dcc4306a20d4c188806508ca1802014c38f002a381c1ca820b04760e640b983f700520f8c55f4029873205cc1c78e0704763874014439984760e3c1ca820b17662a2455f423b8dfa0e541c6838f002a381c2d3820b17662a242888079089231d411d438390f60b2a00ac395002a1ba41a88353062633f40324015802a0e6448883950df638b41fb838f04160e0c1f08abe8707244468780298bf612346e78da0802b0e6448883950df638b41fb830b071e082c1e783890dee1bfc2b2855b00de28fc2fd8d0f0d6210a403886e10ff200a43e68a5706da1c2c42985e10bce00543f186070706167408a8833163a1d144494aad8d9a24166fb8a368df724441ca838f04162ecc544851300ee01e418986e90e162ab41c78395075f360411586fb0bf90e661ca838f04160d9c7018daf0a220e642fd86ff1b4212340068d630c020c443744399850628fc03b4395871e082c1d78e07120a0fa448883f11aaa0e541cc4d559c0e144c718812b0fc205143748d54920b0e3c1d78e07041624140b98093001a388c1f68e330e160e56370865f072938ce0b98e2e920b0e3c1d78e0704162ecc71185db120a214c718cc4b0011388e70e8e2307e523465d985a70a22112463a8852875f0e3c10588d1122238b41cc86e90dc237a41d783958dee0e521ccce2d12220e64716838f1222293c385838f122238b45278e2f8da224a26f4c5110a26343c6f98de89c5b381c1c74e2b947638a63668a389c4f3824712c9a31c331b4451e48d186ce380c70c88d101261442468c36711a2145a711c0631261386614185fa871f38641c74e219512385c28843f7801212146d7438f871e0fdc6304e1f9442192451540fb81f6084a70ec46507920fca1c8cd09133d0e3e1c783909c0b332c4d0438f9c0a0e3a70dc8c113450e3e289851102d62f9c03f838e9c33082c6e281291c2e0c4c37489111bba0e2c5268db69c2f2f9c1e480789c2b265c36a8a1e9c270bcc1634e11884e11a4259455f938e157c5104e0b85b226da468c00d001223441fc4e01801221126ffcdff146137ce04f8df28417082c488800b1c0e38046e283130dd2082c4888e0a9c03082c488800b04f60a0c2fe8be71b8a38040a286e9001609ec14185fd18c1383e13f8e0d845a06b246dc8db145d382e005838b1bb9382647686d51341381e141827b0bf9381637b86e118c138067008e0382e605ac28a4e01801e04ac28b4dff8daa266a6f9c1430255082e03e820b00fe37cc1cc4af193ea28a457889ce9be7082c03e800f149e332409581450dd231826f4c429099531866308a2e9bc7042c086814701a13786460899a8e2337cc4fa465f86b61ba22afcb2b13d90fde37483af0dc1082e03f820b19920c5c1fb85a70bb2171c6f743f78416004c1fb85e107ea11945268d9b1bc633221fbc3f719920c4c374820b0abe37fc10583f719920c4c2af8de10a2117063668a2e8abf3324090807d00261594526844308fa0fd4214842d0bca1acc2af87110b19157e03283890336132c1818da719ca07245ec43f78416004c2af85e10baa0fda2afc20b00fe01f4009855f0bae0fcc2328d9b0b82377431a83968b83175c2b2865f1bd217022afc20b00260d9c1fb85d10abd1ca63668a268abf14442af85650d6d06760ce87290d4937fe2428de69a330bd468c4dfd85ea0b126fdca1d11de24cc513896b0276261a6fcca3d13e615145084a07940e27a26fbc93711e625b450f8a29070626226faca3713de15145064df39426273c4f18a290a522dba6f8ca23080627226f7c1f7035937b6509826913c537a62d3807f0026144428986b508860c5c1f981ad0bbe07da105c20b19920c4c6f48de1889e37826f5c9f10a8a283a6f4ccc906261ba41058de79b36) (ReplayFast.packedGroup 6 0x17460478d810b7f0d4437445a79512214a262cdaf157d04fe16d803d01b604fa0face0d03ea002a113c227035904ee49b88f3143e25b409d8988854328a44b689cf13ea26ec1028952842708cc19041f390f6304c1c1419d833a1afc5fd84cb01820a84047819d03e62c1c00a82131c6a1aac35788f1033a023c5fd8b0703e6005426582131a1e1aac6f3421381820324355821285432fec0ce84f30996030406480150d56023c0f98b070426343c55f8b071bcd084e1f5887b00ca2fc455f41f38b4e0fc43608bd8833b023c5838bfb03e610a426282131a1e0fd471a8daf00c611a415085d10bde21143ab8b071cc61ac428485bf0ad601fc177819d038a2dca0cec19d0be50bbe1a182ee8bdf1d5c62286b11cc615aa2e8c5ef0ba21a640e288528d3317bc5b985090ac237722e8cd9b10a50a865fd808f03e610a426282131a1e36bc5838e471bce214a109c5a707e20e0a0f9cbfb099603240f98015011e2c1c10982a1018239b471a8d0f0eae174403c86b48ba3366c2e6c6b11bb9171e1bc89b2854303242d383f10b8e17343588bd910f60194181872706320c6c1248b9284272fec26580c110a6023c5fd8015160e2c7426580c901821744732846507d6010c2f787570542084c6cd8a4d1bb9174615085a707e22ef443d8cfc854339a42f483eb10a621ec5f8806483e72fec26580c101922c740478b07002a39ac71081f30ba2343c1fa8e350eae11a442985591cce002c34c82a11a7907ce00a808f17f62c1c71084cb1cd603047378d0f0be638d43ab855b0ab22afc0e281f31c1938862658e6b01822c747108e6f1a1e17bc0218e350eae15644298213838a002c11681f1053e0c6416082129cdf132c06080c91cdb0fac7324e219cd6030406485e907d621ec03283190456089c55f855b1c4139ae06080c91cd30fc4732c87b00ca33f667e83189cc713742884bfb811e00545fd8e651b5e2c1c3558e629ccf002c0fa822d0b7e0a12732c08f002a2fec6d788531b3628b2731cde7157d395e093855d0a29391e2ad85109c1b38340054e419b3601e470bc5fb1cc219c267ec22b19f92fee232836710f6169c18c831b070604a430a822b044e385a047cbfb011e388e35c86e0927701fc49d4e119c8a132a6e0ca27146a25ac4dc8d6f8c921042630cc611479352e4d18a29146e25b464589ba9a931b041644cbb96fe25525fdcbfb1c4d2f9e7228dc517ce01f46f94b919cc2175c5c84c61934628a46a58a3697f71aac0474b9b9cc6289a5b5c2cb058a0bdc0664b6183ce2fea587ca2713e628d45088bbf1399023e04783908d371a6c1de4a8189ea2c7246cc5570a2123461aa8b6a8df337ac51d46f78daa1b344d045f1818a132a2f2c0c51a49175e2278a80846b0a6c12e422f845e08d20afc44f02bd109e65d89b487f330542884241889e156428842358bfa19b437b867082d3269c4dc82691359023e516808f0dc21bc404786e90dc2144c288814508ca019412686ef08f104be54e8b14820b1a14120867e81fb26c45b08962811f023c2b3812f01fa0414358807b00fa169c1e78d6f0a2611940b081251c7e01d432385f90d661bbc0d68def03ba177c15685931396283c51289f1146612742018b0f0b7904162b3807d17ce144207ec56700fa35bc289846517ce196471f408f825e05a41f8808f0ab6144c6308a4f07f203ee004811f1ca20192047c12f02d20fbc1f885a7002a318452782350d621acc2eb85f1011e03f400486691ca2391c14e85fd00ca132c46c811f01f503f600a812f0b4e05a41f78c61046a1acc2eb86b10be2023c52780ed01fa144c37c8e4910a503f66f9812b099605140a081050a11023e527872f07f200243348e511c8e17f4380808f0996012c28780fb8a1203f407d80a287f3395c1ca423582d231845278e11025e169c32c8e490bfa0fe428986f10d4a370415382a104690fe632c85fd1c9223445cd8bbc820b0be40828211076905a60b4855b025e17946304169825e00541e786b30d62318452783f9084e177c1f685d70bca1bc437c850f1c9217f40b480091ca209c4032832b112e028c51c80d50a72283c4f889df04d2297426b48978296225a2f2ca4f084e0fb428985e50dde39242fe88d100ca2e6e7288e3091a3017c08f807704691bee646891a865728e44cf8969144a28cc19589b68bcb293c00a87010cd2002400588d08baf2e6c28844279c3a388c730800a87f3175c32c8e491c4505a62b286fa825f224c2f283f900fa1d5c5f384491a1e1ba41ad8429084e1b84097872d0aba3524289412f91260fe43ab83671a1e10a426580a500fa2f9c22486e9064610b41ad8287029e159c35886b30a2639040b08169024a33943238075025e04340cf82d7116224bc4cf8a2513e226dc15c87ad0f4e1bcc52a85b90b6e228c716c1ef0b1f037c1e043f987f2163c1c84d5596c6254a1fcce2d112617946aa85e908520fe437483eb09961b846f483230cbe0a1c0528df30e5a33242b086f51c92267c4c28853136e382c5f2836f05722b946ed43f986ce0fe42884d559c5a31146aa8de90d6b1ad4358856a9c5b224c7168dff0de21b82731c5291411391e73084491c9217f41128e469cc317ec13e86009cbf1b544cb458f8ab638d428885130852109c1b3858f02c237a272ece590c92396e36a899c9cb3))) (q (q (ReplayFast.packedGroup 6 0x10ce6ec8e2b144a0d7426f8a51032218ac30289f10ac61a342f585e909fe37ac519864905f20114087810d014a031436a89df174a267c39983fb1b020f3c219848102e215aa26fc5630d1a17ac2f48e2b09fe3794725435d8ac61a342f585e91c56376427f82f9008a13b426f85630d1a17a427685eb1c560d746ec44df8c5229440c8810f021a03140a18ad109bd0d7617c80450dd20d241ad835d0892145c722887302151c762038a6089bf12d428b851306ce137a251c4a31c2d13fe17c80450e3a065427f842f1a3615746d34dd99bb228b275bc4f9098d3ad650589db13da1514447837d18ee1bb41bd88409bb338ac2b1868d0bd2376475a872d1c9629bc3704eb59d6a29bc7254eb5802a3abc759cca51c9537663468e2b1bb238ac7598a510c563ad47254ac790d221ac4168b7717822b1a75ac1211b0215642ae8dd304620c7a759c6e91c553ac66528e5a9bb31cb43724ac78cfe124432484eb158d24d652886e886b338ac49a8a2d06b21ba43158a510c5230fc7254935945a1a3471585630bd224943968eb1126a392a61fc121187e372249ac0611d0e017c6ec8dc91b0209ec11985590aba24d2222c443088a105a758ca51002a1ba449282870dbe3abe2558e789d5b1ba470980c314a120660e780648aab22dc6c041558ea21d4c40c874b0aaa01040aa4eab8d9a28d229ac055102e14d2754c4ab0b193a9e36689f29d4b13e458e4e9b8c3e3a5274bc1d903523a42346c68d14753a2e115831e95c73a6c6d1884f04620402349c6931d2e2b8a714c5a1156a0a2a6e1c1210a2e1214745831a8d1309ec18d448f888611bc344848e9a23088c18c4ba98dca319c3708ae3175205146e145818b020654688420b97e2082a52bc00d14ad323e66f838507751a365168e291c96187400a8dbd00c2018c73c868d1b9910865da8dbb10a62ccc2288c8e8117022c042891308061082638c40318e13a8e66f8e7e9cfb12bc73e4ea183de16e2747c6211d1d3a7e1a58bec9d3b119c2884e9b9ca63a6c0054d978026365a74dc65d1c9109760e1822904b93a663108d809d2f05242c94e958892366a748ce911b913a4e09085189d2311243004dc99b920192747c34b054a08ac0e7825c9d1b0a1c3724dbb976a36ec4294d739b36305c2248cde82f701543a987fb02f512863298d7282f72904250817a9d170e141c38dd29d13051c2654dbd994a36f204ec0090139376673f8d751bb13a1e14386e89d0b1b344994e8390f639fe18d8319024239fa69cc6d51a7139f630f80151cf93a060f286550b7139fe11580649cfb187c73c4e7b806200bc2dd4e79889211ba73bc4f1098d13ae1e784eb00292ba61258ae89ceb32a4739c1830af539c60598333057d39be0b08141032d39b626784f919c9158e2b18a3a9cd703042674e699cd2310a2b1c5631c9539a612b8623039a0a1c22489309203157428945639c56158c3118a2c8e9b1d344804e678192133a0aac15d02aa03da5b9c5a500291ad628b85f7063d176652986cd144e2f6c4dc4357868a0d5a117c22f14750fde1fb8a888b4f002c11b4563802a158c51685b1160e1b842d38e670bb2310c1a98065089236bc72045d984ae310a2d3c5d90d16226c2fe4563802a158c6ee8b730b4e057c35a8e0702e6374a5b9cd9b04663994224844f0bfa072c03286710242381c10945a79cce169a35ac15f1c2e114422486b516e5399e22883cd0bf6122c70b4e659b3608cc0d6844f0bfa0a043384e638a261444090844500c922ce26788b3098d292652480789b9f00542d846b7868a3074113442f8b2610bc2c845639476398c6ee8dcf0ac61ada731cddd1ad2394c6588dd29b9f35a47298dce9ad319746b44e53889e196c2fd4e47898e133c06385088897112c0064e3d86360c7c13d82369c47095c1b54e21801a049c28c4cf9939e284c67c8a369bcf1afc35c85909ac70dfc6ae4cfd9c3e28c2631c87b16d531160f3895a986f12a47004c1383e2394a2f9c17d148100562f98e2300292fc62ac855d00192ef61a182f10ba12e4e3668dc08ba30c6413883b68793285c4e389651302276c373894a802b00541e485f30d561742453c8a71c79157e434880d0abd2cfe59f8942949b25d40de895a87cb1ba41f28c628be700541e481f5145917460fa8ddc846b0d141118234845f0de44db41f58eae175c730800c802b17cc7118014833b247458a40158be61aac00a408f811e260200ac0151bb9023e4ed89ed08f6252a00ac5f3011e293400a8a890a22144c6c085d1024e095c35584651ac6113c0478abf03ea08ba00ac5f31c4629342f986ab002a023c5f884c5177a0054047819d08ca143c1b38d0f19be10a45c94bfb8296356a5dec015011e17cc0ce85db0e4e3874232850f19be1afc5c9cd5b0296132a526c08f002a1ba45268c371b0129362f986ab002a023c60b8b928be728b404780150be62ef400a808f145a17cc5f88a4d1b5e214a526c015011e29342f94bf19b36143c1094bbd8e4e119465287270a1e084c5de86b58e4e143c1098321045608c4032814b157e1ad41fb4bbd8d32214a5c9ca4d09892dce70b8a4d8a1e0c6a393c517062a180235ac17101451a662b3812914e60fda2f9ca2d011e36041158513024e1444227801506322a2412b8853176a31a4005428583e20a122f7c1270641) (ReplayFast.packedGroup 6 0x26743198d069c1319244d289a9033a26b26b7c099029e18cc2f68d6f14562c0470486af16b1382638a84fd0dca3aa41434b018e2e2c026b7c099029e18cc526892512421c545ef8b5996b2268c4ab8d6f13152d665ac8961942625846b789ac96b335846ec8b591bd335bc14a88b911e6352c5b082df064e0ca43dc87b7178209843e98d6717ad376636a896c96b318145ac8c8a9ac326ec4d48959084e0dfc2a281e71671341e36a8a368c671c4c319487790ee32f25f9c6ab1c4d2f7e72d8a3697a722d44998a35143a27344f98111170f28d43248a3c963328643248a1e8fb31f644a84aa1837a02c45504b0f8c0e2fca57ec6d113452b5627984c6804b26444ca8957131a262c20181e7093a0a5401285bc95a32ddc58a89d0949b1abc04c411187b22c545f488370c16182408848fd8d5623b2464cb5f106b20d45bf47c1942227cc51a893311de22d44e683d9080612743c78b0f1576150c2a387ed0fd620ac54e8a9b0b3a2c541228bd28eff0024683476b8d56268a34dc6cd145119e672c8a28829f0264355814f1c49198606382f709f623222f4c6d5131912365c38836827f256c6228975149a04fc4a1416f8e3e17842f1804905fa0654280810d0b2a369c0b7869a887b0654280810d1b4e05bc1dc432d87b20b1c16280a5035e2bf20a7c0990d563822088cab9097a130409e8534813328b404c8b73133e19845198a250136224c311848d0b6226dc7348985064a044464589688223188c2d88de9038e24c42248e78813328b404c809b1bd6224a04cca2d1126026404d8e2b087a026404d8a25143619842f4899f14662b444f889b7130a0c9433486671ba6053c323892f11d622c428985110d1a046c22485f5033e019400a8e0b047238c41b7867913be04441e08b190b6e0f4c1ed88370e722b941968754887b224c04c809b1c5610f2346cbb31c9a144a21ec0990136289433085e914662b444f8899f136e26141928a1b0c0a0054304860b0cd2199c6e9814f0c8e24bc47588b11766144c2888125087a214c0cf8e0b06de38c44ef81110cf20f042db883715ca0a2c196859b0eaa1dac39c4679851a07bc1d385b9153a1f3a04cc09914590f1625f81a38166062204cc09b112637ac04c411181be02ac6b040998136144422488930a26293c5d986610bd60e4c0d18a510dbe047c42980990286071416540998136293c449851314a2046c6e9825f0c0a26dc4cf86611cda144421e81110efe277c5078a25143628cc49788eb1162142c4c28e0b0d6627c4192836f078a19e43998e29015606fc04c467987a612ec15c87ad11fa1e9a1e2ccc101562f7a0d1ce3f1bb2374a04cc36f01322f7c29585270ea203644148a9d14aa2c7c5538d890eb900a601480d881330dbc30480990a561d543a8879b0cf238a40db81a30e720c3c20383c50f8119e625d83d3003a0ae439c8ae70f5a07b433c8ad481330dbc660868d016600743a880990f36068a04cc32506de00a425e859d0ffa182452a87bf0ea2228c04c830e97bf330405980d900520074346c28b17be1eb434687a691fb1bcc52a8b1f11f93ace4da8b6112cd3abe38483929cf3310c2898257028a019273bc1450a2539b638383929c6339b42634e2b8dde24926f5c709177530ce6198e868eff144c3bf8bb30a22046c2248a511c7d31263338c489bd307446564dd99c9203ec03b4369889e2332126ca67049a0da26ddc16502de0432485c2a307691f664f08b2f130d1a465b08a248d172a2403a41618c5a1f620a0c161028238c2330cdd901361a2c210cb81145a35a4599812114e50e2e5c0866107161a64210468b813637646f48a8912161a443458dbb145937a604d8dd907160e346e98a4f1459155622785549bb3224c04d8dc3945a35f630e87d897e70cbc5f94d1b9666394a485c7010cb228b2045c9230116242a683c00b001a1fe2568c6b301352b1e4ec89d1162a26f2439c1850fad1f761c58bb500ed1dfe6f4874f8a2637cc26741f588a207d2346c6f314aa2c7c1e988fc8cbf03143ee42618de62f0432685b904c21a022b1c64d0cee341c52044df84560d7452d884e831302ac00e409b813628ea0a8c151031110ce37286e1069e0a1c2368467085b3914267409b8136158c50d409b945a1a34715809b08662944315842d00ae392c6e18d80885b1cb4725835994de1b9206cc59f003a167204dca250d1a28cc3248359130a026c71585630bd2137c3028a510c56197c06c84f1099639dc67280bf085a0f842898853158e14e436a86ed133e0db410940d993e2294409886050ada253c49788eb11621b6c28589df01b221c44db40d981621ccc1ed86490e9e202c41b884901b22bb4340826105261d44250875c8e9f0b9c0588ab915ca2cbc33e85348cbf155c6c08e4a89bf38ac34685630bd2005475784de89ff1d3c3f444a399ca132a219c0150ac61a342f484330892128c73c44338ac61a342f48e2b002a197c26f8eaf0865137e75986e888671cb4370435d8456040204dca2d144a1a34519864906b2261449788eb1162158c2f585e91c56376427f8a0f0a160d746f589f109be18145288131032210cc27c89df174a1b542038409133e35f405287330136202c41b84d709db2984576409b87b61b54415859f037e007439e80df01361dfc6078117101a0564240c8690dd9)) (q (ReplayFast.packedGroup 6 0x287c012807282cf140c02285e718f215ac0b8816718350dce15886d506e535ae004800d0016209a6a9c6ab0d1d34c6005885a99fb36943d34ced8e2634c206cca7b01b130c623584b497bf21042bc42cd8bc61a82014c029059a016c7258d53147500a602d899f005229363688c3114711f0e63f82b30ea632a467646939bd628b2159c60b037e167a0c4c64d1d4100a602d899f0da2016c51289f1133e0ac40c489cb0806142c4db8a0f13be23ac49788b1085e28e43e18a33149a2f7c1ec88670d261fb44158ab915361304055813d056600a25efca3900e6286a3e1c05b17be267a00dc01b0f8503ee09280fa996f19d467e4a6985a2038406f8dd490c30b9c534417b991a05ea3e3c2dd0f8d1c6e043871a8f8732343e14725965621820edc72503b530fe61f806498930b9c65b487785b221da07dcc4901f516062c2858082df05bc5ac45d1870a174247cc5f711f123d639088f494db08cc5364b098a562c225dec385177907ce03181f2917b146c45e47dd8cd21f7267ec5b319f91a6634c8a889ac70c2c6b14ac787362b1a6a9c55b1cd91bfe37f8da0986328b436a8deb147507ae3a98751148207ac3984bf39a0a0f7a44ec6230b5906265f982cd00b602644ef8a0f130a26dc1928a4d0ece06243b4c0b30a5633023b3ce0b13091c6e0be8571113916ee2a3844182fa15da0f5c64d03d616e20c4c50b18620016519832513be27c4512892f11d622c450d802901560ae43d687a70f5e2b9454386f3163e2b0c3e88aa709822bec0c4859f0c1600142614189837e166c13084c280530c9401487ad0f4e1ebc5728a870de62c7c56187d101b22a9c63f8afb0c161d443ae80058c9a00142dc4029864a0ae415b81bf036e062422086090a4e00a2220c3250ea21d4c38d8731080e1da43e98afb088220f42dd85b7000a192c52044418f121d9c26a854308811da6203880d16ee1da4553844097e7016c5f9899e8cab0dec32a86ec97e7016c1668bdf949a35f46844a4d80b628b2166c05b133e016c71d41358c36394a02dcbf3026a1abc02d41358e2a0e4a02dcd2117e635bc3558135059a142c04c86db00e62f7c72c805b1cbd01ce31185ab00e616b2166cbf31ade348404c8e55026a1aac5f98d6f12421b546a941358d5635bc6908bf3013227d44f18a29117223cc49b8a13146e0b344988a1f026a36d44e7852b0a4e100c3c783d910ce150c2a387ed0fd620ac54e8a9b0b3a2bc46b58b14826b02645f98d6f059a24c46908419162e04d2498c6231cd216b209ac6ab12a62fcc6b78d21146e284c4f189f5124203de50f89bb030a24dc45c89a31aba2d4417080db0f6a1eec3db8ab90eee1f4c63f80f7026a0ea46898a4c859b1aac5f98d6f1242348404c8e1b1c2a3954166862312610b363558d2101322fcc6b789211c2a39541668a289cab2c5c618c6230b5616b41f68e78962f140c2888463162d24f64bd8c31127938c64a48e258e3a16e270ac9e306e6268a6dac9e31b6a28da1b9c9f5117223cc49b8953131226ec5098373146d36d650f89f51452284c34989ce9a432fcc6908d6f8d5637fa6a9c9951322262c4d1893f913e24fa674cce915be31025e8c1cd17a12b463248ad087670ecc10d4d0d9caa117429a478381620b743c144258e421d0c15484250d5132462808c909a17140417b86ca998b186c2d585ad1c3a33ca648c2ff0d952b1e56382e112790dce192818501620b9c6628b2719820dcc1b887a70f5e2b9458f88250fa2300c1d68a41052632a2498c5ab0b5a38740e881c712612f9e3268a40830f19340c340739c3a3984039860082af055c5ddcadf16a12e3e27e8ac896b31c8c2808c9086cf14442898367014213f40228c1b0b1610ea5a8c2e116a12c5e1b384310796120c20b4ac98e3e12c42c64abb81b6079c3a0484d83ba20ac55d82188b13166c15e41db8552086c10e81a7171e076c1df825910990ef6154821b043a069c0fc828104fe1a9c2c483bc958f0b6416e8940957706bc54d4a4d80820c9c6864a1994221b34509414384ae0192066c09f0286033244ec3c109a91a6e34d8a26829f37e471c40998132053c2178bc50d8a132c28984c7028600545288be68d27100c24e8aba8bdb259c4ce8a231432260c4da8ac91d6510be04c86ab0132053c21785ed0e2a1b943708e77159d17b60a78099085e1abc012c7cd0baa17742ed85ed17be35bc70d8649118200922f6c6b90bd31b9458b8286885f02640a78a4d0bd21c5437286e10d26096c2f68c0106c618fc0a281490a2a164c227842f055917b6372835b151e14422f4c0990d5e053c04c85e90bce178c33c82cd97be38544e182cc8bd329340a780990bda17846a98d6f1bfe24845ac405b8c922b1c44e85e907b2127402d8d0a93871c5c5dd8dfe913b227448d89c30222279a563c9bd13a2275448e8ac69adf23044cc4d53813217b42f08bde8bdb02640a785ed0e2629344608c6713352d0e4c489cf1aa625b2526c14f013236d47128d6f0bce293433c87f58fea2c045a14d6f9ade19e2715c6d51451389604c8e25029d36d638a86e50dc23a741434b43859a285a3face25124a248438a8e15059b38ac4fa89cf13c626ec5098d5d07b2100c24e886716861fb43f587f510562a743a2859d15e216dc1668db49c57192436a8991131a06744ca4e258c66) (ReplayFast.packedGroup 6 0x1dcc14480f902ba3632017c8010eea1eac430402d806200b4017874080b301644c386cd0d56262202cc01b0d5628640b689f3144e27844dc88b511de24cc5c38a1d146a28f46fc8b09174a067c2048407101a2ddc276805886530e341944219843204a45394329824e084c03d85670d160c9e2288e20843319a411887dd08a2180a0cfcba5081220844258869190a19541be875d125a1d420b6c6cd1432278c47989371376287c51b8529066a181c36e8863105a20045cf83c515b1006e002801b0e262f5200dc6ab05e6006c3558005043228f42e0844f0a2e048468d401b8d560bcc00286ab033e15ac0b6817102e6006c51e85c104261d5c22888f1073a35443f980a2833f1aac0cf82f3930e09ce3668988833f1aac002821913e628f451389b91bf2170449988b506f22a245d98857033e09bc43486ed0c8e2edc02f8d8084df0b643db880d1b1232f41688e2d09a90866355801b8d9a19d451489bb143e278c50983350a5224dc47988b913ea0b6466087690432208443185bb0dba0cdc00d86110ea2150c3ae81ef06ea32f43da8ae508ee0ada00dca790aea116c00d847508e22e9210cc9e3142614a4660893711e620043d58ded0347068c15b41d3889e3a4c68d40af88a208cc03a405b89fa176c3654025804a25bc02d855b015e0e62054c71f09fa12c43658be31b3d0096012805b0ab602a4057c715124a37fa054ce1500b5009602d855b19a50016012899f1a1200140128693133d0016012899f000a3422014c1d317a202ba002c025000a26140148a39015217a410c86f5145a188c6194219804a00144c28029147202a42178931145902be10e821904e607e2054c025000a26144ef80291472210c50789f1143628b413785390a86151c4db8a33133e2894475892f116202a44b4869119161ed43dc8329064e2ae43798c7f16fe1d4c5f340a9936e267c1b78a33144a23ac49788b10c260b5c179894f030a2d4406d830d0f6a1ee43dd87b7015202bc55c86f30f121f4c63f84d90756101c14981ea8c2726dc4cf87f5014a0c343f1894e861b06141708b510f661f5a137c02513be286c4f88005130a267c0148a39108628cc5078a250f1e272c5168925136e265c4a7826f12d20c342b285670dea184c05c80c314a239240fa88528c270bcc7568361050e184c2248c210142145a186c99f136e265c4a782f3110909be1b78a2511d624bc14a869119161c940f387b9061a19341374885933e26dc4cb894f0fea1f8e0618a510fc61ba23fac2c70fc730641434029871e00960028029004903de4b689531aaa079c17180db11c500a607b80288e231c4451b40f78d562c041cc86ab16021b44702402992de1aac6694025800a00944cc8e2b133225fc3688a270e0624945104025800a00944b78991132a262c481888500b614e4014899d0d56268c32483790dda21a44068b77181e13542048e24805318cc47e40258d5634043558ccd004a001402d87e30d56334c6988c151a0e35846ec80291bd218146194029946232dc2084025800a1f8c3558cd31a6200940148ccc804b0bd402d893b004a074c5e881f9042a22ac1624029800a016c01487e30d56334c6988d070fea10640b386d501ee254a4e1cc610da237024cbcb6316da2d42392c29516c20b7c3dc87bb0f6e1e5437987890fa62a9c3928b3b16051f8e35587e30c66334a347c6050d4100a600289750d1e1b444f08703124a276a002c0290262267c002855b1a110016098899f149a0012349c6931c75001609889f1133e289449788b1005214e44db8d09064a1b442b28567170228e412f8005145a19a43118e491ca2365c429809506de263c3d3828b035e373c44e498f94aa2c7c6c48cbd09aa07b41e040058262277c507899f136e00a42858d090da228e46e185391612382c002498d8e2a3252465c2fb0bce1b2a3fbc47b12a519e60ca85011b4d124627e85db1aa50dce6558a1e84a3047c0a6420d89fa1c7c2f086cb09622ac435485ad0016094410681d6826300a41b9855b0cf200a41b9855b0ab2157429c87f71322268c49481311ade1bda098c25f1346263c158898b0dee1c5437086e504b60d8c098814909222634595880f0de6232c565899c919718744cd44918c0a1c544d18903110a232c27e8d1d0b2e267424886491bfe188c4cb867f1096211c4168b771566167415984a106fa33423fbc02906e6156c2ac85391c96270c38a86e10dca096c19182b118020d8c0a48e5b0d1e1fdc15685970a02340436a89cf19fa311a3fbc71509fa181436a8dff1376188c50f87f712da179c6a9430186021b2a72dc7150dc2396630e8dfe9ca72cac4e34d1d89fa3472725c02906e638562ad87e29bab13f425887431b4b011c6cf41db85f6076c3a14d5381221b2a623c9bb164e254a558c71f0bc212c455842cd853e0b3239bc72105f60aa4623856b02e61cda25bc6a7096e1a821b9c37313321aac715437386e61aac6a98da1873235be490899a9aa71aac4e187e291fb23f44d04d318d561f8a690c2fd0a0635da665cb2f12a5163e004800d1a610dce01485391a420dcc4c8899d13161aac4d18649120622141bc82d9170a21a43db880d1b120b3c16884d503de07b42c746d98db229021b9c0291a42354c47e853905621aac66588c106e6059c68086d5142628dc4e78a310f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e94011882118ee067a011c4070812220447f80228043006c3558021143e28544d78a07163200c44348b84806327a448f88a108e22852010c33700361aac02c86db000a0c2c01089b1135226ec4d68889119e241c4da84270a8a00c44ac81bd01ba20844258869190a1bb407e860b02b202cc2958cef0aee201c09b80a682b306f42a28ba5080e10243a987590ea21f2419f815914823a040f28267106e20fc3b28ae519aa1cc20acc15b02b2303c40788130de61d6c6d940fd90ca19fc34088291062098c1488b1f1586303c677815b108103762a28ba5080e10244168801101a2ddc1598d170f8633bc6078e8103c21d5452080dd0e7100c601089a91362006c4da8337135a1aac4dd84270a8a2e9420384091c12241c44480590db6001418581fb006220844258869190a1bb44d984d9128202c40b680fd0d02182c3ac87c9067e11ea07ec26301fa0a5a0b6c52b030215da07ec1bf056608fc41980a78f620af2018c9071112008e4068b7709da303a010c33700361aac02c8023112a244c46b89eb13ce27d44f78649004212746a086050c12182c053882d166200c2053c82110961a14146803f0a9615245208e750e1900fe434884b104209142bc403187b2127441688010f561fbc54d8867084606dc1ff84bd0a5632a437487510e960c8c39880a7007d008600d802313de27ac35589f50c920cdc02c802108222572017c4491d2a03f2010c9e713ea26fc017886902da152429c81fb109620843e989ef13d6192446b891302f6060c29583330af6080c4a282e7004200c2101c5e7162d05ee4f389f50a92152c4f789eb0c9231f446b8913112a1c3434286810ade15c43058eb5108213641bd894505ce0eaa0b6c9ef13d62f6c4fa40fd9b5e2172017c9ef1226225441687930f560acc017895d05ca06f414a8d17040e39c43a9874b170600aa017c9bf03f6179c0178167162d00be4f38913112a00bc4a24023866e006c355805902f6008c45288e1141228a42a28b0902da258c14a80fd040620844258247190a2d54328864f04d5080e1ec81bd1b3103f64b18295037a0b9451485451612248c47088a504061f4c4108c85048e1944327826b0b3e20a44188833163e2b0c3bb87990f62081c07e802b016221d433e84c281fb258c172892311c222943a4874b0eba1d4c0be833101f909ae305867703fa05f42bc424790d2212c14a854506fa1bb43428b5f06f6182c4204203852a06f4172882d0f261eac68b8bcb040e02c40158b790e9505b65048a290a8a2c2447088a503f605b424e82031042212c4348c850af205f412286510c9e07f4149860b16a9091637683a10d09080e1ec882d10021fbc4068b370982108c68180ab007e1d2439881b7153505b65048a290a8a271451084d9083e2522011c005089a05ec19b86ab00b200140168023048e080c2a28649161205b441086fb033d080e10184190489091e5668aaf15f105b6416879315f205b447d82e5197d05b63db85450c9205b45d24245805a1b6c185850b117224dc4b682e5052a09143e9884b048e150c2a3826b0c9a1b62230ce730ea509ae14a82e5078a1a1430285710ffd091e1728295048a20840de802d1612091c326864b04d6219468b82b30cee1d4c2f9857884d720a44198b1f0f3213542da8200848f2c241728295048a212c1e28c7d0c161e1a122c1bd105a20043c987ab17961f0c10380b10b9d008e19b817b005a1aac01182451042080c2a2864916121e3c37d888d033d080e01688b9126e273c3c782030a86151c3f687eb10562ae454e87c315e209ac58a4245905a1fbc4068b7715f2022c5538203139e303c579871d15d9080e201886680470cdc0bd802d00361aac02c841904061f4c410884b048a136401185450c922c2437d819f0e1e091c43c402383f600b445c893712a602c4173818508c2150c2a380230c9a29043ae8749008203e43b9882b15721f0a011c543030a0b9c0168c7d0062182c23a852b0666008a23ac5470a86061417380b10ea21d4c3ae874b051a010434280f90ade35e43b9403185ce19fc340856f051a00c2230c953083f036c123c2891a5a135a122c84b005a32dc0448a310a8a2c24454819e840710640fd882d101a2be410184d9048a15146078649101a2ddc55381fb0b6e091c64687a10111091e5bb802f1c61091649b802f12a5080e65b8a310a8a249c40684d716ee16dc20385b9154e20b457c8a6082f70cdc35580590036288c6fa817b12ce06f41018b2b1b562a6a101c2e5141a37d4584892b115a28dc51186db048a1f4c410886916b61bb410182470c2e116c230888e840706f4172886517d620a4418883306622c7c56187990f62135463f8b830b6a1d4c2e78202848b06f449588ad105a1edc5bb85a109420f4c0ae417b80361aac19b8a0d1bea2c24511892b115a28dc0fd84750fa620844348a2b02f637c44e484d507b23284405880f10562ae43f8859d15362cdc20f82451b1505ee00d86ab1bea288c51b865511ce22b4506805908322d6c376865309b225340c28c4f19ce0cc40bd44d98bce059c72a4475925622b4238c7b7101a10be26a816d881205b219bc01b0d5627444ec89d5066e278a1e2cd4310c90cde4ee86490a8a269c4878891170a21a43db8b7715e612840b6c40702bb0de416c8a68806306140588d790aee) (q (ReplayFast.packedGroup 6 0x1514584892311c222945ee837905b221a4435886d10de20043d587b7101a2f0441287451b1232f416884d5190a364c06f8755000e07a4146873900320f0c25e4007924622943aa84d511c207f44208405180615d439c80190746001a00cc3a707560c8c2b986830dd10006002844d000a006c0008019010a1aac02040878fe21d343b040418042001400d80010032010404386cd131228dc2ea808d10c6200413483cf02f63772046c529110e18140464087800a006c00080190c8e2e1c51e8df90baa28bc61e817b0c3604d46b485ad147e17f438583f3113632c40b38bb112a1010633a864d0c9619245c38989117223cc49b8335008220043d587b719de09a41e7828b1b1206bc52085af0bb617744e7896d07aa2de2020c529066a24dc47988b91042218c2dd888714820b64307860d0ed21d4a00cc64719da008c0208a371c3e188c00c40418046191c2cc8649196e0dcc00cc0190bf617f470e822b046629d2000c01b000a0004020808593721b3435589ba808326b401189bb0a8a26cc00c8ba71349006631180b48003021c355800110d2028400d80190042000443488631096208406b8419080602140ce8a3d12da0cd4294888705ca079c2dd86050b7a1da441b8ba7157202342a183d50baa0102042c085093a0674342829512d9035e010800110d2218c00d80d700622f742948887139e18142ed808c81af0064000886900360014042886917ba25b44e7884b16be181405ac5db0b560fb465c40198d560062053c375051a0eaa00cc019000221a4050cbdd1311023619a85ad011a16aa042cced146e37d45ad86ec8033006c010800110d2212c00c86ab010a04bc3fe408599de067449b88f30806106416c8b15106e20f441f8ae515561e243de8139165636242a180410cea33b401883350a52330423b828a808324dc47988b9146e1c3467c40198042006c2ee800110d2218c42580190d56010440387b117ba273c0428031066a14a44438b9d0515021667684d91461010600d80210002212c43480190d562f742ee89cf0a06010451e8ced0141010636d8269079e029a018ca3d1bf22e1200cc1fb0d5602d405882e7030a00c43fe8807153a2c7c3bc87b101fa347c00c828901f2035c02087490e6216e40d08b82806302d40c282e7016207ec2cc8031101e204c379877901fa045a018c031159a07ec2cc80b501620b9c0c28b2f166e149c1e7815901ba20f43bb80f9010a01040f2874b18ca32a42b781051be903760c282e7016207ec2cc80fd03ca0f7c07c87e90ee61e3457280dc82b333b40bd8a2e81bb0b9c5b88b2717060cc40e040b597ba254a000c01b10021edc4068b77000226b4483888912e21aac4dd8545181e2cac26a83fb016a25640f082db01c2079c06f82cf07020f0205ac9a50bb6035406d894101ba140c6768d35079e05a2000c01b016a1aac00089890cea2ddc65d880d12f6151459589730bb613541fd8c0f01aa037449e4117965e2cdc07c852703c9037617f80450a06306c69a843910220fb403e84b4814303741e784c1014a028206ec0451a6a10ec23f8b23096900060008087889a0012000cb77004202d4355801b000a0c2c2858087162a0002045c7490ea200ac0dc82068003203468f8801159a33bc5bb87b70b320b646c48b710116149c00084c1015603740b681e71aca24da06ec96d11f60372045c80d1a3e20045668b77097a29ec07e815900a2126c682816d10a225b4412888e810f2ddc58a801b004202d43558005033e0c2c4068d1f10022b346778b770fde1edc2cc850b1b122dc404385270002130405280a10116273c06ec54506f209ba050c2ff008a059c28185130142042a000cb7716e203f425d83df00021f9406f87630ef6045a043cb7716e2203468f8801159a166425e8a7b01fa060404380dc833f1dd40cf80b105ce21ca0f2c04109fe0f7a0cfc801159a20343db895311ee151421741818e621f940008bf309362e8442841598b322dc400040fd880e16da06ecb77101a1edc6c485b70b722a9c2038a44816b006c35581590d56006c07e80210d5620343db880100362b340c080dd101a1edc05a418190021b6c13483cf10b2294c0bdc5d519e905b65bb81e10f6e079c6c485bd197a0dd41e0415b82420c820acc983131233b448440fd9426283467683ae81bb33b44958a371bea10ba05ac933147a37e421740a78bba140c61480450e5610ec34a85aa8063124c36689528043006c4ec8021006221a405a89a713aa2f7405340318036008401889d9016b1924053c6ab13c501660d381f88063276435589e30f6e269c4ba803112b60b946228d648063006c4ec80210d56278c56889bd0f9619d44ba80a7134e27544a1818505ce1b6c2a287750b3200c406e8059016a243c448861880b3016467340dd8f8a1d1c3e74031934e250c3ba8031016b036c05640a789b2276a018c6db13aa15144d3890f1122142c4a18185014e00c41988055102e14dc2bb80598e8e2072018c9d5134e15144a18185014e0b9c0fd859900b20a4c01840a78936339c3d0867e80b31a045e183ac8063243c448873d0eda1d643c5880d0f6e1eac16c828b0572070466e81ed016a03bc59f40238e063162010c9dd19da27843558c108037006c355802111fe231c440897f12ee25d44bd897112fa260c4c48ccf0a8a) (ReplayFast.packedGroup 6 0xd0c16380a518a606bc0208529097e200c54380e515b2294a072c6cd143d0106000801b160200643e582f1000a0d0c1638c53143a28f46fc8b870f8203940208ae912d60c640f3836d16710396066895114962d8c1b6880d0901006e355801a81af24cc06b89508037006c6ee8001000a037638b882e80371aac00c8001124228643e5801b0a52001418586cd131228a450f8905117223cc49b8a371b6a181c020895301620b7453b8b2f0e6633042a1854710060f6c19e833b04c21d7a00dc0190f962864002830b144e261c50e88b5147a37e449988ef146a2e1c3c789cd01ae254400d804112d5035e5b1880b10262b943bc87c68083059c1014019800200143e6801918a60d0c0e681d501ba175439086ab177a035c71e8041025218bc59185ab0d3e0f9c03c867281af07540e6813502f6186c06b80e50d9a213c0ce8ae281cb215c0ce870a81bb1aac00087cd000a006462981d505e20d0c1638ddd068602d473f8615070e0e146e880af889e145a00cc6ab000200643e680051bba17543e6813502f6186c6b485ad01ba331444d8d21015e0f8c66f810101f204bc082858f01ca216a097ca5701ca2152082c61b0b5a06bc29486cd131225b4174895281f31c2c42b80e5870e35ca06ec7210baa0aa42128c9d0d5100663558018811729dc4a5401980021f346ee86ab00021f343e580010f9a006434d402f82422eba00cc019000a000469d86cd131200bc4b681e7011608cc06e8cdf1cfe0c7c0908baf1582019206ec6251d29022e366898912da0b6c05a8cdf1cfe0db416787b50f722ae4379826915e20f3c2ed8c9e805f17740008005005e08cc0e38e6518a22ebc66f890c805f001400086cd1a7602d466f8e7f070e0e146d181f9089e00bc29c8510805f0bec2ee85290e2229dc4a9802f008a0eca00cc0010f9a28445c38a3511de24cc6fc8a3d116a261c00d801912d5006e16d81e711ca16e45d38ba501b6038441b883d107e1bcc2048ab9104a1e644358cef190a36a43ae808b05221d4200cc0010f9a00142ee8019175e0d1c09086b4803316b40e880b519be019473f8d8302420e1c385844f02be1462000c6ab003627b400d89f50002001400c8ea681af0f9c18b8e82803318cc00c80d7003218cc097401b8d56000400d863301ca377200dc6ab01ca377406e80e5000a00041a78d19160e006c3028a29137628dc4b68cb71191006e00d80dd000200141a78d1902da039450b800f160e18146048b6b035e06a466b836d15fe03e206ec0e501ba377207cc54502d103760028001069e039407c8129020238f461a824b01ba1b8a07cc00500020d3c072801b01f204140908b6b03b20964583416d9412258450641699c3e1bb2082ce3d063e018c02f8ae918c503e6002834f1bfa073c0208e3d160e11b423381270a22041447840e5800a000407c81590d5603920acc2330302372c32d800b024e0c7c74d887a80631b3401840e5800203e400d80050302067c0b6812907ee056407281a102d22a320d0cbd9089236ba0cfc005000203e40c082f51d1e05b41fb819d1bfa2f6430f84490e4d067609480e5033a0b0c1ce8d80833b04a405180eb1511039605c80e5014505b6002800101f20604319816d157d060632e82311b9505b6228800101f200143ab816c806300c44dc416d801a0e5c68d80611d0503e635580f882d304a443d82c10892028c075851882b32ba40ec8257020103e600d8005000203e41198159035a05a40fb827f05022d720b4c0051bfa0d2c1a68a67182a36020acc0050002006c07c812f143208cc0d781c503923a5c6e4860508ce2a5c60a8515024e348c60b83230272056436686dd0a52278a0acc863105a1b342cf8a1e8273370451e412f8466003c1a78cd71a320c7c0908a5116d62b0474b40f9800a000406b812f01f20b1416582f7019a0c7c18d823112220e5a07cc87b0696112407c8abf0252045c28c815f1c2d04be002812f03b22ba412c825715820c62097c005039e03e455f8129022e36040af856b1c2e0e74224887a822f2a5432240f988a203e4322846d17661d5c082cc5f0ad503e62288b9081af0d3c49280d701bb1af416240d781ae076412c8ac11ae9035e0e78b070c5230fa00dc6ab003502be3178c0c811b018402f8640808321ec03281211c79008e6d7884e8037008c002800100363772011c0050002006c01185d502f6186c6b485ad039a0104741887b062e0e5c1ce868a808311241f384c48047000400280a1003602d4741836d008202bc16b844d0046269c4ee895b1286344c6dc87ce8047008c04689b1145225242a28b68811b02344dd80bd8d9a26e2046c08d146e254c4b680db03ce344c56f82d4815f21ec7418bd9058e07540668dc900ca08c405e8397015e145a020c2f7008102d63128449172102862ee82f516c902362a28b69010b1b344a8404190f62f6416381d501860192017c5db184d008e3958b9b0a5226e45c38df9006221a44068b63029e25442ed82f7184d00863128dc88037008c00c834f160e2b3c31b86390242372456b8c35045a2a2c1cb40198c462c1a003c5b1002a16b2000c6ab000227d47538001003600144f68623188607d40178ca48003006c010800112fe1aac4d880051452001c394864719da387c31185fb089232e2003ca2914121ca45148ced1446))) (q (q (ReplayFast.packedGroup 6 0x4520f8c07d033a19ca0f0c08f00022ffc38f85e31922010c0f885590aba374414f81e105ea1b2c10d857d05021a9a0f0c08f00022ffc38f85e3192207c429c85590aba374414f8043033e07cc1b68d231b8e09ec1668839042e09640328121063e0c8c0f0826083e72ffc38f829f0bc60814166883904c6356c190823110fd07c6000808f0e3e178c648804303e60a7c13382f5043608740f881cf1512082a133c08f03e60a7c03d80010e3e178c6488043033e2ffc1338d231b8e0b3441c821704b236043214267811e07cc000871f0bc632440218bff04cd09ae32e8ddc84cf0a7c2f18205059a20e42898263824201940458d10840b01ec03f827d0cda0c8418c82170242388a0f9c001011e1c7c2f18c91033e07cc17a8cb115122c2c0e781c51cc61fe442d8827040a0cb20f9c001011e1c7c2f18c9117fe07cc09884a90421097e045831883e706840004091812226220f0c6cd031727cc4f089870f0625420baca8901d205d40c58d5a833f0004047871f0baa067c2ac855d04be099c0f0826303e6348c13a827b15ea1a843188dc883e709ac09080cd0c7a07cc03284af10fa2bd2135c31b064221ec1388af484c715742ea871f060215f41318d2304d309d4353426784be00040cf855d0ab2023c2ea871f1a16331411d82631a4609d457a86a10c7a048428b8e1d08aa004c64f426397fe098c0908a991c46054a131c321045a145c70e8c9e84bf023c0008bff033e1c7c2ea8c91008600a42ae85590262097c5ff8ddc84c3278c4fa87f71311097e30d8d688423164c7378512833f067c047420b9cc601da102c87b069a12bc44141e180de363c6b58071102a081404e419f8baa144c090863d0b563874288413180de1c2c6c7858f1b462c6c40a408f8002023c012c1310049034614d8c8e811f00040f0808f0e4614e42b6850b105e067c000808f0e4620bc0688ddc838315742ac820a82132d6417e81950a02369c2ee804881cb0bf433c40d18002023c39180b519be034462982f117fa2ef40ea82ab058e01940a383be81a3023c0f080b519be00042ae855900363a8c70e850f070a0c7c005822b0381025639182fd0879023e0f08539012a28c40478ea702120392047c1e10a72025451880010ab210542ae87150dca1b841918353069e32942338daf11be034404785011906145c18983150ba62114005810105fe0a143658211021502560f08539012a00040e9850b0ada067e3e5819f0d9a28a44fa89cf146e287c5958dab16590426434880d0211074e38a8040812b078429c8001048e0254518855f0bb104267298a20812b000412381e10aba156429c80b500360ab470e850f03a60db41cb827b04be381c0b48baf064621ec6eb814904c228a44f189f5117224dc4dd8989012a1e0c4a940958a02165c35e86b9021216bc07681af012a263c3d3828a84c31764434880d0d9a38e2123c71518b10786000819703c23772122c043043908fe0dc85ab08ce0192101c2fd032a140408441e18a1600042b68197047e1f2c0cf820315122ecc55f8245070e0e146e8844f1c82078454b424595122ecc55f82330a1600042b687cb033e35cc5ae81e18c0a191c0f0423f8002080c39180b517660fcc017844f055a164c2c681930d7e06e4032402f97662a24720802f0a29080e00081970ada142c65882030f96067c42c8a890a2209046c081e5001629b46c182571cc9080e00081971962377410183971c0e081e3138d80840702d45448e7f1d062ecc55f821302422ebc7118c7483c31b340f041e98c0e2c920f2cbb3157d078651489f5139e234c50f41d384263a0c6a88321038317dc53a41b98b5e09642d541a1824e24020cfcbd3144d06760ce81271512084c03a419d80f601f419341978e2a1b94370882f06a632942358a8f0b26163472b8501032d034e0948009014605a40a580d282db04840b4c689063d020e51389871372020c4b5416786161b340afc9e1143a27341ec8dfa829f0c8c7144135887210dc23484b4825f262c2088956820b397436a8e4f0dd900a62ee82f5005100de01b82ae81ef03944348b771c3e03da080c9b31c3e2884208896481f30b6416f895481ef16dc51040e58b8e05a2000c6af0001035e13b821a8117096c1b5404186b21b8200dcb91005e145a000c6ab003227d40008ea7124227b200cc6ab0002006c31a87cb00820004178800506860b1c00d8721177a314c00c86350116035c18f80cd1a42039450b832d01f1035e62a8ae881170bc41a18c530c6a056404580e501ae076431086cd09bd039650e832d1399022e1788343058e314c69080cd063e040457440418d5603dc51080f70002006c31a8019000a0c2c4ed8a0b0082039451885290a8a29e407c8d21011609ca07bc001003618d407b869a82031c8415485e305f61cdc0e98d810a26018c02f8621068a049c6b486a9077e00dc259867b01cd03de00d80010c6a1f2c002844d003600640008635000a0c2c020852901ae039407b8545131225b40de82db16862ca4690895281ef14a453c80d701f2348436680f681f31b344e740d78bc61cdc5d981d31b02144c3108345024e1b3457140418e42261c50e88b51bf2035c69089cd029e0f644058dfb174e20ac15485e30c8e1a3c2ce401b8d56006c0008b010d360064000801b16021f2c50c82f1000a) (ReplayFast.packedGroup 6 0xe5c13d860280bb02d401e86271b9208c42fb8e57072d00be017801b0002017410b834f10f6377409c84491b5e022c30286cd145228dc4dd896d1192191c5da884f176608445f8408b889236bc74a81f5157d017600d8001048e377405a8e82805f006c000803509fa179c17a86cb01421c540178ddd007a03d4141827504fe09ec10a8603039e1124322403d9c0e2b041cb855d1b0100be00d8001006a00bc2f384fd05ea1b2c38a8ddc805f000427e85e705ea1b2c38a802f1d06025403184ab089236041208e170a72374423682110862191c1fd86cd14522e944fa402f89fa179c17a86cb0e2a28bc2f384fd05ea1b2c38a89f3147a3a0c04a80631b02090429c80e90bb22a944a8401b861600d4000801b01f200bc02e808b0162020c01e890481631c5437286e1194a0c4c54a408b800200d400d802f00ba03e418581d3011500be00d836d006a00042b6850b005e02c4366810081f3006c1b68001048e03e404186cd145228dc4dd898912da0cd414a81e710ed020e5138a3d010625ac5c38c7b0f7103e6000824701f23772080c9e313ea26ec4c48953066a1e0a07cc50b000215b400d836d048e00d402e80b101f2381c5d781210a2614e40b483230d9a098207cc001003603d60d08396816327cc45a8a3d126626e44c389510162310419983310f6a2ae468687d880bb13f402282ff1b760e5c03f80e8807b236c70f86cd143a28d44dc8987078a25aa00dc30b006a000400d803d005e022c00d8001006a00f401787cb083215b428581fb01ea170400d803d000200d4017850b0ada10643e581fb01ea3a9c02e85390bb221a44068b63010903d64fa88b9126e28dc4dd8a1f147a26244a98ac70c0e0cd46a68805178e11ec1ed85330f5a1ebc5438bc10eee0acc239815480bb000401a803d005e2a2402e8323182e079202ec6cd016100f601e807b00fe006c18580350002017404580e989fa179c0228c9105fe367c2c58da680bb006c00080350e2a1b94370804118520c8c30281011376287c4c4896d01f22faa01ec001006a00f4017805d1bb902c64dc83790315023e252840b0896380202ec001006a00f401780951ba215642278a8900ba2afc60b821303c2366a02ec0010ab22eca01ec01b061600d4000803d00ba022e556813880bb00042f3804519220bfc15783670cae07e201ec715032e01040e0402f89fa1c543728353194a12ac69e401b800200d427e85db048e00f400d8047060200bc03f8d9f0b062a2402e402f803600f40008247006a176c01781f7016204c42ac8a89011d00be01e8001048e00ba00dc001048e022c6ee823101d2006c58280768037114400d40e9922a2ed2045c035000200f412385db005e02c40988559151203a407a81c7011a022c2d78c1d07da089c03240f597ee03a2045c08d011503a652483e300f102c6123855d024e05d2017c0950262156401740958aba067201ec001048e00d42ed803d0342025403f80b100ba004409481691aa20c841b5806108aa063a02ec0e9045a0c64190805d0242022c2d640b180fe08c4108828101622c1407440b18162305a074cc9f07c601da058c05d1c1902562ed8247034207dc6e885591512023c4c682411ba100be227802e811f025405880d307c60fb42d4808f00f1034e0a985ae8163054c2d64095812a16bc2d5808d1c4502561f183ed00f201742d6808f844e190202ec89b02b6388a01ec5db000213f40228c9105fe00f403d8da70b0e2a240768de2807b0abc0fc81c7183a22ac10e403580020094000808f02be00d4629834305e20b1c01e805d0086033418f8ae90bc6060202ecb59012a178c024403d8e3e0bc401e83870686314c08481cd03aa033471e85171c3a05ea01ec34314960ee40ca80cc806b057c04780010e3e00d41b68387070a00f4069804902de07cc0cf813f0952017432d8e99032602c202ec98113da01744a5403d80021c7c2ea81090086060401e855901d202c201ec03d0b1d02c625485590d4e0ec42c9403d902a363c6b58071022a027406d80b105ba00f40f380f4806b023c0008bff006a09ac047803500022ffc102418f862a145a01ac08f000200d40af818f01a601240b7819f03e207cc32d83c8831f00042ea8b590086060466286730ab203a62438510806b023c000815f006a034c02480e9031e05bc1e4413f93a227644de813f13ad064e254871f0622005473185930826064c247806482df05bc2ae80e4831f39f475140e9800200d40698bff0e3e2d640cf8a8903b603a40c781f309521a9c34f82a70c86398c221820a83b7067c0ce81f309523a6434f419f8ab215740f940d38e3e178c0ed8c91008500d6000871f0baa2d640218181006a12bc66f80d302a6324a069c4af19be18f434b81930242225c0a640358d3e18bc31e8cdf032604840a685930b2e0ee448080cf006a156406941818e3e0bec1de874282bf0004047815f033e2ffc0c08ddc842f0c6c18c812102522ba45b5421184622d72102cddd046217f40ad8b3283c30484045419f8002023c0af8bff040a067c25784a903420e5c004800d00163a0c422419f8e3e08420b3c25918c5057e000808f17fe067c0f0830b02be059c4f189cf1376287c4c4896d066a03e45ba4211842214042c6420b882630da102c5590aba37420f9c815013a1dfc6b5858f0dce)) (q (ReplayFast.packedGroup 6 0xcc04c815b0d56144c757869917ca027c26584e3006d01be0ad85650066159c004821900de0276355889280df056c2b280330ace002410c856101321aac6f58be5006f283c4c2899f13e2253c4db836f19d100ce0ad803318961aac0ad803700de01c6194889280df1aac01b815b112608646e940378132038c01983eb07c2056c1c98513031e00cc757851301c602641f583ef079e056c35580370242197c0a280d70dd218142718985133e286c72181ce806f01940c5812a80671aac0ad80330406224a019c6ab0ac202640ad80e30d620fbc2b385651bd60794019817b060a0494265842b03c21bd433480370dca01c403785ed064602720f0c3e107de0f3c4c2899f1436214c4db8e4906de18140e7c8af1bb505ee355856101c600cc0ad81e51bd6026421484cb024b02940f940338132056c1f086b10ace15942b084f90cbe294437080150dea04fc724803281c704940ad80990d56293c5d985110a2611240bd8ea51cce39ac07184cf00ca02940c981cf0e9e01d435881c9045237bc46881f2839f1aac0938dd2832701ec10c812a82f704940f08098824b08140fc856102b6026435881cf1d4a399c73584cf1c8a1144224846302f601940c985670aca056c04c86ab024a0e54107c077044a304a105c06100be2334322845118b5073e3558b810d6208142678e4502b6112422881f901321aac37886fd0416083c05f81cf00c9083e26784c709f222cc6358077028e083418383b9065508362ef8d4684171bf4378815b0cd215843588205099e39140bd8463089211440528099098e13e40fc85670aca1aac092820b03e602fc14e8c6d00ca0eec12d8e508417131c27c84cf19ca22cc03b805f022e3922102c15b0d56080e10c8b8083f315840ad80990d56131c26784f903ca02946f581f3941e267c4db89f1061a253a0f2c6f1008106e62e581b883c33adc66141db830a0b843eb41c197f60c6a0bdc3cb18b905d622e84570ae9050620683cc824b17ac0238434823713e426440998d56056c04c8d7d02350266355809902ea39b408dca3903820e3a04cc6ab03821ac40ba809902b605ec0a08bb30a22144c224811b024a01945d7816510a5050635886ab144a286c0bd89cb1466283c24e817502b614443598e3513e2391c20189850282191c2fa8b3d162a181c41b883d14722b9455584cf0dd2107405283230b1105060ad817517661aac289812510a61444224811b00ca08a4358807d0d66391c03d81c1028205ac71f870114ce11e412a82590e5e0ed466182f91bdd073e5d78e5082f71ac435581c1133e05d404c815b02f638ea0e0c15b0d56086409cc139033f0ca46e9419d97661444289844902362ccc71f41978cb201746c0419383aa32b20c7c11b14a21bbc71f418b8c5616fa0c0c45d083905ee3a78e3507e239e444e41758d56056c0ba838b0292224a0bac6ab0ac2156c3588565082a14e40ad89cb1702283c51289f1146608643348403093a267c538841d079e38ec26784c7117e391428484490176031403b8a511c6505be0a5815e82db2c7c5d54167854a073c10e4165839616b20afcacf00ca1ba412b85ac82b71aac5164155981234a20a9c7350dc905263828ba8826304c46d3413f878e04d209cc5650cce1552098ce89033504565a481bd0919035e2518512813b02746458928806f00dc33680d6821302ec266410197761f5207ccb990af103d64d089b9142225444c38ce913e503a6687860281a70bd474f40d185a22b7c6d640b58006131a058c4330dca000c63584ce8153100c55d40a1951e36ba04ac6ad0035023e4fa89891882254a040cccb13c5017611586210bf9016e0308c4c806b0a0c337402f8a8a2c845ee401b8d56006a012c71f0bc6324200dc6af000300040128001006a006c0178d210bc237542ac88f4805f000400d8723006a13f4465802f18a60d0c1788bbd0556016c1df82c715d20654066831e805f000400d8723105e00d427e802f070e0e146e8803d8ab212942c6402f8002006c391803509fa232c06e802f007a18ec02e85590aba3744040808b002a1b042e88cdf08de165c222858081171c8c27e88cb16b23692040c4ab0b0a337c068816d00c9017600d80010e4600d427e80dd005e00f431d85d315123aa466f85130632049c090808100ca1adc11a8abf011e374201ec01b0002037417987cb012a00f429c85591ba208c458280ed06320c841918c2504060984753847b010900f60008035003613f43918ea91d4500be000801b0e4600d427e88cb0bb62d64023802f007a15642ae8d9f0956161466f83bb063209c412485a6807b13f439185db11963aa466f851301a60c6409083e3113601941ab8c74805f02d4751401b800200d427e801b0e3e1784258803d005e02a42ac8ac8807b01742ae81650b2900be0178001006a13f400d85e10e3e1b2c5ff84b101162e3c2ac855d1b3e00f42f08c29041e04c435386a904fa21fc12f408b8e3e2e3c2ac855d041a18f40908d1d02920c6a017c001006a006c2f0871f096200bc5c7855d00bb348c1348396805f000401a84fd0036178438f86cb17fe12c404a8b8f0ab2367c017803d8602040c68e402f8bc230a410781310cba1a9a00dc001003600bc01e8ddd0e2a2b4a01ec00103a6017401e808b10f6191402f835d02cd022e2248e571a46) (ReplayFast.packedGroup 6 0xb6409a80d509ae202c409880d0f7a208451882d10aee0e7c16641358a0601142f38de318360044408807d082e04d2174ca051426146c25c873e85cf1c5427e8d52859f000c53f416b863e0c640b58396859b24dc47982d9157212fc572809d0516287c0d785dd11390b063da880b1afe29a206cc82b1572036215ec4f31b0e132c66c82af817e01d2156c4c709960fac6728cdf06350a9e00d8a84854308cc18f420d87de083210dc5ad0b5607541f88064840b0e1c18c4077870e002a03ac07500ed01e61768c7306aa081203bc07900ee002a02cc5e309f6010c02c821a810327d40408a5d1aa904162ef8af681f70bc439186ca81ef2ad42ce40c38d56000c26580c300fa37cc07b40c38b66132c06480c300c62b6c25a80fb058a2fb412c80470dc61ae46cf40fb8b66132c06480c300c612d45f186c11b3d03de26580c90186030456d800300960a9c68c804703920b1417885b30dca1ba466486c70c0a18ac29f8a3101ee307c2d981051c3e21a4435812f0f6e2f0433f8eb28187019415686e880970f8426340278da627ea001cad30e061c5405c802700060254357804b18722792025c53f14ca012c4f18a0501f6254a025c89f048d009e5838ad3069e012c5678637019204ac01386c90b521342025c0c3160e0a840258ad3160e1c4c13c863f055b11b4263427994a208de06484ca80972b4c3898717009602e41a786c90d8a13dc162812b008606a45748629046e09e410d42a195a62c1c38187170e2a0d3c66b831f02d61af4163812b19e2119c23685111af624ec1cb429f898e132c236861481872c1c569834f00c61af409540b9869e1b941a782f7058e030c554809501720a7c16281a904961c5c38182ad00f60a8411b42ad825a05a41cb831a854f01e403b807500110a7e1a7829e8543294458340038e2e1c0c4dd800305390a7e6718cd680071c5c38189bb053e2c1c1508003179d0a865838717099603245e7429f812a0a7636989aa801b146c594400b9ba600263558da30476295c0058009001a36dc36686d510ae074c3f0429b979216f211dc6ab0d5e368c2b68193001a002c00486cd0da61b5442b87df04761f84148c18b1b010a262f18ac4850b13f42f08ab684fb017c115847884f7100c48e8af284ef13ec0228c2905fe04c403e807b1b3e1a7433d805980b20872128c25113e509d60648d5684e724fc4c8427196b206546f3422992a608a44dd426f9b3e31e42c6426b8e4613f446541158e4213ec17e86af1a421ab4365874313ea273c51485d512da100c08a8a1e804707d40114269922e001449b426788da0d6a0b8cb7315a904360b8810c84c713cc2654261812a29fa128c95104a226e20abc22d142626ec51e89f512a6268c46e815684bf31bc51e4251913e28f2123c6d3128d08d618f831902d6348a116cd5d1ac6393a114c997134508961bc89aa843326ec4c48db11479085e1928cb516690856652831a842328c4107c6d313f9082e64389a2840b2fb4032410989f60422101c60908b107e6356801b140907ce4068baa83df17ec2fe82330456226c53a85ad1c3a0fc41f48065109e02fc35f84ca83cb059403241e18fd62c7c28241cf86620b9c6c841a3897213ec6af8aee833f05c40c9419d881a0f8c21a419780ca2b3c60641938ad200142b5409b800a026a0c7cea713e9000e73380c900c2000c14386c9058d05ee06482f709f62e54087415b8d5a1abc150415585be079c54841498ada27d429f8b6e828b1c5437040f385ea024200cca3b137606142b680db09a60b8400c84f719ee131c2658a1f079e0fac0528ca501e61ba43b98605115d04e64d1898909a60c941b780ea82570b1c5ec80c904b20192092c56d09a6281429f851f16d103ee28d8b6881d7262404789530f6e1f4c62740e782962b3a071c5a30d0e301c11e829681af001451840399bfe001635580050ab628b462580e30072035a071c0050e0e035e51c838f145a08640cf4039800a156c1c940058d560012019c325061d0016359803900661ac4002409d95722b940d184bc807328b401c813881331c24417407183de0dd4167406f93960f6450d40398d562fbc01984d30d62001410c8a2c806f1b940aa86e08067056c5278039006e00cc32c819d02921c2c717815b006e065c019403982b600cc10c8149013900de01986ab0292224c3558421006700cc2ad80990a2613c401b809f099500de0ad80330ab6144c04c8d151cda293c5d980370d5600e4019855b1cda056c5278329013900e60058852806f01ec334820b032500ce04c80e307de0fac019803902b600dc038806f01ce1912038c00f0d1a035a01cc6ab0132038c01b803307d60f840ad8c4b007201c40718033006e03ac355815b1896374a075c15b01320f841f5803918960fbc03d82190cd201dc724864504b2229c289403981321aac7578e87050e3a94528803901920b2c16381c5061100de019809901c60fac0ad85610aca159c01b80c1001219a45f280eb0146143c08f80650bfe039e12d82591711035e06080991bd63a1c1438be50332094452840378d562e040ad809901c60f841f58033006e159c2b283ef0d5619a403b8e490c8a095412d825904161bc437e8be11d4a083c16580e707760c0a01bc6f1124900ce355803702b600cc34c889280df03ec289403780de)))) (q (q (ReplayFast.packedGroup 6 0x9da139c4fb16ad09c628f853b16ce1412097c6ab04e2268c4cc899d11d219244d082e913260b445e28715132a03044c58999025e0b24357827285d31b4c4d142678e2a13cc26386e504ce1b82138c2cd04e10b4600d89f70ed50b26002801b05360b241cc825389f617c417f803f0586131c2658e1114a202841b1801504a6227410e80451a1d0b260028da08537084400d427785ca0d0205cc271017200e601c82d084e32684713800511a902e605c8145133d02e64cf8a510e2a1b940a586ab134602e44fb42218296294210dc4990845085e5eb83391acd069611081a4840f2ebc10d41eb9cf607aa040c2cd010105ee690827680631bac0184023800a008a0b9c005172104963668124825b0b6410b4001800a0002060c921007d01d60608074823b047403a4123824601d205bc0b700e902ee05d8074825304a403a409f813e01d2008c0110259058e28d84408293280c6978951185627ca0a1c6ab14fd047e25e82e90401043620181e70535042635580cf8c4602fe0108a7e815f047c03a40218c4600840028e26801f189c057800f057a0252057cbaf015e1ab400d80c904c502e61318094815f2ebc356801b0bca098c01080050c46033c27981710dee0522010c627175e048401080b9012a02bc2f28263057a02fc63582a0817300146ef80b881df05a400540af840e2ebc09080ae8173188c51c40af8a2e33242fb83211bae05cc26584dd032500865d781210c4e00842fb8519175e0484312887b02d20e74057800a80430084748407d8d5a0c1427d80ef060627fc00285f1146e01f400a803f14a23aaa03ec30313fe001451b8eab09f60c0c4ff85f1000a03bc05c86ad00fa00fa072c6af05fa0654072810d04e103be27d84c681db031c17b804902f603b4357866107e22aa40a182c881db03bc17b84fb171a058c08484e701d90be66878531117617ea05cc0b9060627fc00286ad0036197c17c430785b6328a17cca370daa294c01f899d14a2315a155c1e705b6349a13fc34316262ef415583be817302e413f893901710a3e5bd8a82817302e435789ee83630b940d887a9051d02e651a86ad0172260c17c8305803627fc181c6d30d5628da05cc4d30d5a02e44ce85030d562c740008c8885f333dc15886ad05f230a42f6804114550be62818703146e131c16183eb1d610b0e27d803f0996031449a427f800a1b3c4ff427b898e132c6e283eb0c2909462f182fb0e861c8415484f700b201fc25b421189f62c720cdc1c3043902c61288a108143052c12b82c306c500fe10880051bba37fc166809501ba028438a844d136602c427284f70d5a28ac51889ed1442271c64d8e1f0a8a208c01f40b1842200146ee8dff01ba26cc00180a10e2a113404a82cd098e132c1e78dc5014a0484094812719ca066c058827f0d5e1ab40408a2b13da288413d89c701da306a13fc981142e25940de85a105ca329a058c3f1159e32e2050c095016a1b9427d8ca5014202c2108c6ab042107de13f81f685e71b4c4e0400d9426278c502800d12a50bb61668a7e854f0a9c51e4085810a254a09ac13513c50ba6561879680e7188c2d5889d00e638740018cf285cf1b4c4af40a3814601d2166c2cd0e262f5472c871317aa0b3430e800505a32fe44cd42cd8e261b820f8c715192107be0b9819282ab0a540aa41e58c36324a0e7cca5188505be279871f1aa505264d18599029216ac1f88afd147a132c0b78c42830f16ac2d683f107d207440e3806500ea02fc265414986e6386209bc65b0cba002a098c9190ead043e2fe860308ce114a085cad915d63562077c4fb05ee031c08540e393c613ec5ac8b57142628dc35686af19ee27d44f184fb139e28a4201839b093a24dc45c8131109603bc297852d021e28c42638b1d09960f3c4c480bb018a10743f687eb10562a7409b8a1f0c0e06240714137898e33641f88baf03ca213a098c4fb1452100c24e87ef1a661072087c56d18de131c5b98131143d03be17e80ef139e28a443188210736127433a88f31462043c35789f51ada2df42bd8a050a72151c2a18177026e287c36889a31b020d144858627158104de30386dd167a04dc0c3410f93c61abc02489cf146213ec17e8821093a19d44fa8d6d16fa15ec502853902ee043c5c680c51c361b444828da7175e07bc03d838703e104fe6ca89ba810328dc5098019139e28a404089e30273006c0a481358a362812040c019010104c65148403079e10743f687eb10562c7c27583fd1409020627d89f5139e28a42018a371426127426383cf083a1fac58f83fd1462281405a84cb0d72031403eca51172211940af8d0e8033179c166898905ce02044f186af09ee354c3898717039e1ab400c8045026201f409f84c6803302044f184f70bce1ab416689891aa61c5c4dd8713146e1abc4fa82e71426254c09a80190271073e1668090826b284c0c289f501b60b6447988b9140a14fc5d18b691016204c406852115ca1ef43a288211a6e36240e78bde810303cc25c809509721abc2f382cd13120b9c5098a050a7e146c09a89bb0e2e30a404042cd8bce0bd400189a305a21ab436584f705990b4635787150e260b444f186ad09ee28a40618ae1050d0b4600189a30d5a12e4166c01b191104d625c839b0d5a006c50286af13ea179c4c482e71426146c1748c290e26) (q (ReplayFast.packedGroup 6 0x181c6b8810b1192211c3e781bb0c9a085a061c07309ee03345148033059a000c06183231a9503564a989f51376284c29f81250452000c51e40cd8d5e03345188921147a23b41778260819b27d41788a1f145225b4039803312a60b8c06d81e7019a13dc6bb8a371462248451e86071ae220a46a240cd93ea036c00d853f11c901ce4e7896d00e6254c35780d480e725b403984fb01da262416d80e3059a28f406681bd022a26ec19a8d331c510336518807301c6287c2ea8273137603b44c4896d0d5e0b3451e89f5139e1ab430d81e5145206bc44d81e70806033422f40e3806601cc076898912da0b6c27d86af1426273c4fa8a371462127407189bb052a1ab451481e7080602a450f8109020e16c400383cf0a7e1e12083c96d13760a540d7889b040217f43c98647109604fa081c4cb098e0314072ca5107c9038e03984b901da28dc5188921147a386c18580e50d5a1ae40718df681cb28c4019807301da26244b682db0d5e248470d830b147a284c4e78a37093a13ec4fa8d530d5a28a46fb810903ce100c07283cf16e610740f08a0481cb13342d880a5035e226c15d80cd8bfa20ec3d6407393c61abc0198a13139e27d402d8a371462127405f826100e6287c64c81f8817f278c09c8a2880e7172403940a983ce0b6c0de8307198d0256097822d065101ee04a831680b70b34130404994262c4451b403392da01ec4e7805b0d5a28a401980ed12a61abc054403380f6273c4b68033146e016c3568a29059a28f4024898902de175450f81bd0d5e27d420180d512a6039461189bb106e2b9422f405b8d5a00cc51b82cd062100ce06686bb146200cc50f898d017e04cc08f8107002603343918675146200cc50f898d00f6040c04a82331b3617f407f8e1d090e016c1938d830ce104ce33a8a310066287c4c680cd0e46047c08386ad021204cc44d8c611b3617f424386710506360c0ff82128267041c0098a310066287c00385b107e204cc11980fe826700cc50f8675146203342d685c90e462634630411f820e03340198a1f023e073435c85ac823f28c40198a1f131a02fa083ca310066287c4c680bf146200cc50f898d020e047c53f809503ea02ea08fca7f09960252083c0cd0e4601ec0ad4103946200cc50f898d1c4d033603d89cf0066287c06684f30d5a28a43578a31131a25b4054895301da26241898d5281cb13cc07240d581521ab451440a9815227d2066ca310066287c4c68260806728c403d89cf12da01242b688b911e6033451e871503a621c43728925025e26ec1918989052a06f417288c30f5a1e9c5728a870f2a29543df87d107a20bac10089530a021abc11689f51146077c0f183a501aa037c0bb81070e621cec0a587810f3a0d8c0a882390266087c01940cd80f6181c06640e9879e16644e7823101d2191c3328be91451033636d85991462273c4768a7f012a090456a86af079e343c4fa859d1cae20a40058a9d046203a43238665162a28a203dc4fd0d5a047c03d87150e461c7c0a28a311312389c53f801b04c608dc56a83eb07c201947418075045607dc0e481ac80f7047c03d85e11462040c4c4892502d6389c27e82f118a62ef41a1827f15d2380c18f8205032a0334678803d001505ae03d85e1146e047c50f8103131228c44928a3d12da1ab451484fd03ce26ec63082df021606bc3608d4917b20b140a584ab06222a0469e410380f61784518811f0d5a13f40818145016a074c0a9cc89025d040e03d85e1146221c451b811f143e1ab44b68a3d161e054a03dc6ad145213f403d80fb16b2040c4c4411f89fa176c08f8491065601ea08fc5db0d5a28a44b687150e461c7c51e89bb146e28c414a81090b560b242d683cf0036278c0d78a050a4a0b7c0f3811e828b26ec51b8a3d12da1b0c50f410392a6011c4b685b302060c2c0a281530bc21c7c0b782850922278c1fd8aa1143d054e51e82b11462241408485db15ee0c420a2c1d31461040e09782b1118103fe2fe8601090e114a041ca310d56322453f81d3017101ee03d814509fa1ab403d80ff094a12ac365807f0d56050c5c98082812331a4338408394623184048887b04ca360c005407b80fe01ec27e86cb1a161aac356809102061b340414103862a074c01f40b5816a006a03dc0ff095613f403f86ab0d5a0c04746801119ee0c42008c63b0c8a017c12c824f04b60b2c1878319046a05ac18f8e0f116e01ec04f88f9002103fe27e858d09fa1b2c08184fd01fd040e02381030b2d03fe63c84fd0d5a1abc6cf407f80fe0b34355826080ff054c27e85e10e3e1b2c258807f099a03fc3d1407f8e3e178435786ad02a613f436584b100fe0a1407f8d2480ff0f1c03f848b1b39054e258871f0bc213f402386ad0d5e09ba01bc71504ce2b540a98036865b1c5456a86e5028a11b4143432b81f62622194c32515cd0c9e2e485aa862f1b6c53f429784ca05a42898517090a002a132c127151908f633f8687047a099414b41599d060564224861f0a2e07d40944275960e09d456743158daa04ba189c17114fd0c4600d8a7e861f270c097430d8e3e13cc3654015802a2b52182c03f14590c0e24484830a210bf6460812e85ef192c33b84610ac50ba62d681d5039a0af20d3c1a703ad04be356812e8057167c0158b8b10650b4635785068593176c57b42778c92) (ReplayFast.packedGroup 6 0x1abc49740678da624da028c4cf07e20a1c165404d925e0134027c6ab126d01360338069009e01ac026805100f207f40408933059a24ac32488350111020636786cd04d101e6356892e80db3934480405b870e17ba021c0211d16045a01dc009147500ce010809b15ed00665708064801b048414b4009801200340408032801b00cc0048019147a00ec51b8cf7143e181c006826b1376010c16c82b109fa132c56a80a5079e03dc10c40438066002400c800d09fa262417a8043046e016c74f8e2680b701941f58ad4808700cc040800980860024130800d0e2a325a021c009143e278c4e7800d00661ab400d8a050086178c51b8a3100b628f40e9820a80b714940f44043943e1ab4514800900361abc4fa80ed13c600340198043009307c453f4043939e100c4a9804301b62d043a0884d1015002600680090105008e01185ac8077003427980330e3e178c07686ca801300340048a1f0076003c518403b806600340038023838e074415e4009801a2b542798599007e343c1208e110eae236400489f501d218146cd8022801b1ab402d8a31001a00cc01d8a1f0bba04240c3403b8d5e28a402d803b1462003401981fb0b3201b400c8921139e01242638d0f0a22145c7088c1502422a5c0728128809327d42018a37142612744dd88f3126e281429f80490a0a2e940be8185101e1934325808680db00ec51b8a3d0c0e28a435789f500b600345098033098e132c1e7859d105220c452a877715562efc4e783e107d601b42f88c29008a0194151872a80db00cc02d800d098e0fac26580a513ea284c4a981db137601e404786d106da0ab44d140458bce0bfc2f880450176066c032405b8d5a1abc0198a13007628dc05f89cf00320a9a01dc05b14620b3453f8033001a1d0c4dd8a130996029403689a31c22112422880ad12a6061409689890192019435682f5007603ca056c743059a08442f880bb06ca2ccc03282a504b901b600684cb142601b44a985f1166607d42eb8d69017608ec119812712220c82036c00d09960294019874313760b3451e8a1305c21abc4fa81db0ee62b946d889890192034c0ac8d810dfe3732006c6ad001900a60208bc4801b01b427b84fb008600cc05682fb001a0aa4144825105020162006c0ad073601b425c8aef09ee273c514840309f6010c4a98a13006607ec45c8937146e28c424e8921147a00344c48029143e181c55180d10a7231c4404880b101e14b4297882b178208f456c40d18a22112403c40ad80da13ec056800d131101265098a050a7e14145cc8048815b02b451886bb124902b6509806d09f6254c4dd8185145213dc4e784b915de00cc51e8271140a02b4518810103e6268c41080d31b0214e402440ad947a00cc2f1806d09ee13ec02182f502ce284c25c8aef139e254c4dd8185145209c450284e501ae04044d18d8102b224ec56e406d806601b4040c01904c101b616884ef04c200cc3568080801b28a44a98a130972139427b81a315de273c0b6881d0f9e1e9c3b887eb00da00344dd818508be2cd451e89a3059a28c40248539052214fa036c40312a60b7450982b1006607ec45c88f3126e06bc06889bb030a076c056824308360ad407583ad06ea0ddc0368a410f4a1d4c14c849703022f32068c40312a60b7450982b10066034451b8a31022a1274490841d147a0f3c15c8323065e268c08584cf19ca0a5a085ca13140a097c6b6400d801a12e427b8aef0216273a006c95305ba006c006410b89a628a44a982dd00660bec20c84030a0e05b43d387eb05760adc19181150e420aa4128810b076d04560528a13146e12745a5410b85060162083c8eb1162290a068c7430bc60bec15484fb09ee091201dc005059a00cc27b87431376284c1528a3d0bc61abc4fa817b12a6036c1708101030a268c069898901a20db46ad8ce5099a0f8409481c3044e08740ee803b168a0b4a079c5e30422010c0b340ed81e600ca071c129063d033e24a853d0ae9030e1c28e6108923a8a03dc07b000d02c63ab81930a21026e2e5809a815315040b1409584ae052c032407b838e074403280af0a2501ce36680b0806701cc01985db146202a42d680c300f6000c734815280f725b403d8a3700e600cc2ed8a310186325438b89bb052a02a42d681af0b560fb44c481cf05b60252061c073006633dc13040a98066033c518407b859a00cc03982610bb60fbc67a803e806701cc06189890d5a00cc27b807b137602a416685e1147a0cd450f8a2912da06f422f8e290f5a0f3c3ca86f30556308c01d83fb086d02a603d89bb00e600cc27b8a1f0d5a28a44b680c3131228dc14a80a880f728c403d8921147901ee03980c3131200cc27b807b146e1ab43688df680f717843908d5280671ab400d8033142604d44f18a2912da030c4c4807b147a0b3451b82db1912386c06e89bb12da0a5450f8989037a24dc45c88f30276079c54983db040206c43c887971056209417b886481871ab435780c281ab0b3c09740c380e6030c0668a7f0006054a066cea50035030e4fa80cd137625b416f8a2903ce287c0398033142622e4479804712a6036c06a801b09ee030c51e815701c628dc07684ad094e21ec083836d05aa1eec3bb8b0d03b5041e73f8319063609ec1118127001503b62f0801b09ee367c181843881c7036c16f81e7052a))) (q (q (ReplayFast.packedGroup 6 0x9400086ab00121abc01889ab13ca08940248715009e01ac4bc827712be30a44a380730f0501ae35580090002012438a806a80931aac01b826080631aac3698008804b009400080370d560024018829d13a61aac0048001048e1aac00483790d5e000402482b10aa61e0c0a480738646353a024c0010d56002436989790daa0352018c6af00021aac61d8008804b1abc00086ab001230ec3558009000200dc4e986ab001200041798073004e009403e86ab00121924000856d009229fc36d86d3113200c44fc40498d5600042ee8048804f000435580090d5a009a039c0010d56002435786ad00e601e203dc011000d01e603e80270c9201ec1bc807880f726a44d58959134a153c086407998760b9c32481e705be2e5c5fa828f170901ce355800105d900de355800105da00043558a7f00e613cc2658715065a1b843728221006d01ce279806d09961c5437280e70dc101b60008142809b01340834069809a080a016c02d009a0362031c04d05810176016804d14b1016e026802d013901660268a6880ab01340f54045809a1862021c04d02b900f6016804d0e1900c602681108053013429a401d805a013400e4023809a00b469f4021809a0f0200dc02d009a290200ac02d009a1d82008c04d005a1d72007c04d00a900360268752800f01343a84001807e0034355800900220054000800f06290006003800d00421ab43578241000213cc56a801b0d5611b4322825b004619c42fa82831cfe3842011c00d00421ab400d80070d5e000456a846d0c8a095412d86ab0022005413184f300120be4298804519ca0a5c37b40158d5e1ab400084f315aa08dc17a801508da20645f0401585ea1abc356800109e608dc010824104c6006c355801503ea05cc07d80750892071468c8bd901220932008c007001a008435686af048200042798ad504c6006c3558023046e00440fa817300ea112403281c9012232ca008c6ab0d5a11b4032825b04b20b1417880108047001c00680210d5a1abc120800115aa098c00d86ab00121b5409781a1001608c46eb800f08da019412d80431cfe23e414188cc801f1ab435782410002068400582310042098c00d86ab03ea05cc7038d83018617f422481c1012a024404f4007801a008435686af0482000456a826300361aac007817107e2008c00382e9113602542fe86711b06389a010c6af0d5a00042798ad50042003c0b88cd907e2079401182e9113601b2010c6af0d5a00042798021004a178c186803d05ea2312010c6af0d5a00042798ad5004217c403f807910bd008635786ad00022b5412083c709e6011c14288c51a1e08dc3ab81371759003635786ad0002008427b800d0d5600a401f8ae1006200240668072806309e4743400d8d5e1ab4000802109ee2b8401f86ab0012003401880290d5e0084355800900b2286439580bd031e30a444f808480b31ab435786ab0002008401480310bce00240bd8072806300a435786ad0002008427b8ae1007e1aac00480311726003618a800d010d00c635786ad0002008427b84cb005200fc67b86ab059a2304097805d026e049c48881c080531abc3568001004213dc570803f19ee1aac0608029006223040978cdf0996018c14b8ce50bc209ca018c6ab01821ab43578001004233dc01f8059011500a635580c1004200fc71386af0d5a000427b82f11aee030467b8062804300fc01486af0d5a00040108007006207d42eb80b10892019402d80c9039a01a4057819f0a25016e35786ad000200a401080310bae02c422481f5000e01ec03286ab03ae0bf46c0812103de084a018c0290042001c35581d103aa092c0e5825714b6038c17e40298d5e022401f80810cb602c4044803f010204dc32380290d56002435786ad0bf2020c02d86cd144e27cc4e68c2f0061020e35583150011020601f80890d5e1ab4000805d010602c428885fb085a02040494083807e02240478dcd0d5e1ab400086ab00120174097837f0052343c0418e67018a230402c86cd01e9023e31088b70bfa206c12486a50d721a8a02ec6af0d5a000402e8dcd0242145c14b814b0105022601486ab1bba00a435686ab14321abc0c780090002022427d8085113e02f4045ce2700c71abc35680010d56022c03184490a2e36040b980b1182a12242368a97099e291c04f408b8d561abc3568ea3070a0e1c0058369089e0fe2044c0290d5e1ab400086ab098e0be468783f880531abc3568001059a00fc01486bb098e343c0b985170c560a7a006c3530019021e0c5806480b309443a182fb0552197427b80588107133c26584f71a1d020600988ba80f701ec0e881c7033e143c03282af014501b607f85fd026e01b40b2813080f301e409b407f804a348403f40798a021c7c16686ab031a16442ae8a7e80d72494107402d91d600b435688e0805b00b446b86af11d5006e00d84f30e2a02d201ec71f0036098c27984b11a3a00f40a3808b1a7901a605780a280cf0e3418c831b0232019c5288a7d0bf5019e119822b024604642238064809f27fc1668a00809b24bc0278e8500f224bc02688fb00d6019c48b80c1007e00a403488f705360b0c27d8253194a1b7c26581031d2a02ea034c069122624bc033891700d600fc014871512360304483889f04d1019e033892e80d724bc03c801b122e019e355806680d3) (ReplayFast.packedGroup 6 0x1024011803d0109008e5b48b6301b614742908813000e1ef4011404b8aee15d4067849b00f500fe0248c0b0012022403a8013013a026c0488081013e0234049800300b212742828403177200fc4058ba50a3a20ac326864b056601ea024c03b016a012401d403d89f200f2024c013060a1b4c02080950c3a1ba401b8ca4808f1b4c01d403780ba00dc02b80d3026d004e00980199116361403a830514de02da009c3050076006400984f5016a00f6074802519710066009803b060a02d427a801909ea012c0818041126a294465286d300ba030c6cd80ba8033131c02483f10b4a32e2009c0130012000404d803b007a0064046403d81120214278866b0f6a2b9418284cb014a00f407982b8807b339401e814b06a2032c023403d926a0a8402f80468027004c5a6802797fe00e2009c009016200ec00980198da60062009c00901120214048808d1882036c3da87b90f761edc3698ae50fe21e243e980df060a004c62180270169004e00480890126024404d809d0002020401e832307520ae400980f107ae086a01ec0090112026c49a86e5007a014403580a5064a03aa01ec10101aa343c6df80d8804f32940828a8f0e6a320401b401989c2031467280d880270e9c1d48179007900260098a81060a004c00484f1004e019c1af83610031019e49a80c905960b1c0e280a280130c1449280130e0e00ec0048051019224d41a782870da6017407640518e0e00ec36984cb099e15fc68780be80270144182892500120254009806680b31ac40414013818e027c0498cff011a004c143810f012201d426786b1079e020c2828cfb177d004e75286e9126a017c0638059153e076400988bb099d019e0288305124a0254086834f160e019c49a862b0c5201cc0cc80c9014605341c181c5023a0a7c26786b307c2023a028c84300760c1430e8b0701690026028807701922b3c74386e907e20022087c3eb0235038e071809a81bf154406f403d82fe00f2082c0c319ca00dc06c84651b7d030e26584cf0afe119405f403386ea00ca01ac6e9126a18a406a8101090a00d410a40a7818602fa02bc0d5014e2edc06b40018002015c31a8004814f03042fd4057800a015c082809e80af005c01d856d000a015c05380b4802f001402b8001002e043605b80748217398400580d1017d03fe2fd805d00c9015e02b80fe81bf100426d407d80fe0c12026c0e101be013202bc30505ae000403e8075000a1c24528805703220ee41c480b78dae01aa03ec001007601f436a86d3060a01ac528805703220354150814d016e030401b410981aa0362083c0c3019a02fa082c00110e20c12080c0d5006d03fe04482dd010903ee06b80d881f304f401440f787de024c04181050b6202840d7815481eb1e7c3d340f3864a01aa03cc323066a1ba403c40ed817e38dc01b40eb8112000415c40e989f22b8203dc18302fa01ea073c40707a629aa072c5ab0b62177c44d40e385be028206ec68108b61a1201bc517006d0366289803681af04a401b40d5824200da069c127006d03462ae8036819b156401b40c58aae00da061c44f006d0306228803680bb112401b405b80b63302010c0e1004100662788018803f007c02e40bf8a2200da05ec519006d02d636a806a800300043b340038002000a026c001009901be000806e8163000411740af8002382a056c0010721029e0008de48147000418440a1800225a204fc001141d027600088b0813700044db409580021cb2049c0011465024600089ca811f0004284408d800227c2045c00113bd02260008984810b00044a7408380022892040c001143501fe6be80058002001401b86cf14710016002807d80f21b3401d4079800228e203bc34f04e901d6002803680e721ec095406d807a0b641d680a7066201ea035c12f133d01860d78ce080a3133c02883f10b523a1a02cc0c71c25013e0ba83dc8097018427a80c509a2040c1fa40478096013a013c04b004d00d61c280768043037c010403386ee006a017c5cb15ee00bc3118cdb09ee1ac40198a7e805f00bc10683ef0b9606e42748035055e1ac40cb8ddc806b00e466d84f907de00bc55e81b900d613a4672820d02822d4c02c8047180a121c18e86b10069016601785cb07de16bc206805904121712035c5cb15ee18b42e64047829613a2017c5cb19b613e41f785af15ee00bc0d5861b008e07340d486b11bc2133c6728095063d011e2e58af7005e18f41f78e67193d00be35885cb19b62bdc0178acf07de133c311863709f216bc064889b012a339418f8de0805f172c1f7802f008e399c10340599a2a0fbc2e58af7033a050423e8c30808f172c1f785af039a2bdc04684cf047e050403a402f8b96336c27c804707de06e42d78af7034e327c44d801300b2023401740598b96336c27b8d1507de2bdc01980590b8a103c08740598cc630c42e18434809f131c26583eb055e0192024c4cb098e03141f8815e801f127c00787fa807f03e4595403780022802018c0a5057d00be06584ce804f01d426540258be22942004c0a10b61000e50789f10df214ec0028a0080031aac0008a7f059a000435580090da627fc4fb800312f21abc4f286ad13f6009469c853f01ba192444c89ab044a0b645c2802f10d2101c20487b700b10096012806d10e200fa012c6ab001200dc00089d3004e)) (q (ReplayFast.packedGroup 5 0x4c04f800b00ea0024045809b0006020400d802501c60284182807f0126005c04181e70a36027401080270c16012c41088010f2612f42cd8d58804f020c010808d0a36039c0f3829516d2232432588e501c2013400881b30e9200aa012c08d0026027c00580750012022c28d809b00062da40428305016e0d3c756401b813e002c03a80090116146c046800314f2016200bc6b10015004e0058707124a002c01c870715a5002e02380ad00160c1430e8037060a36f4005c03b016a0c1400580950081003e63b80070a4e33aa005c00b0e32319c013800b8076012401d800b004a0c12005c03b0092002c00b8304801700ec024809d0136023401e800b0112003c43487b716ee004c01880828027013c182400f8112002404580810126026c1828013015e1b4c01f8083001e15442048ba4801f0274369803f010610642b686db001e1ed441b802e801f0df4369882b15722b941598caf001a0a34007884b16ee03f400d83db0c12167200dc02914f60152007c0dd001d003600d8011001a01a45a3403d860a024c324804f010500c6250802f81fa010a005c3050da60d3c58389350c5603540178169073a03340054013860a004c02b803a8027014401d83050da61b54035803d002600c406280d9014e03041a8822b01a6002c06b83190506392201ec62b00790146004808b01220234040806f012600ec04e856d0db6014404186490da62c5446988370c16182455c84bd01f21302028c03b060a0124027c6d3007f013c13e8051007e0344066835301aa03ba027c6650cc6013c068800a80af0094024400f801e1a12028c04f04fa00ba027c6650cc6002c06980bd00ba17d465c40498daa02e201fca5101fd00f63698031818a00be05f805d0182329403280fb01aa0a82012c6d30c46041c374810b00ba329200bc6d3018a004c06c805d01aa021a009c0c5017d00260048017013601240b0801307de0c1431180e50bfa191c01780f6802700240098017013601240b083050c461ac435980830122024c04f8089011a000c595880b101e2b943f88079177e0f3c2d881af000200c4267402386e234aa00bc049021a012435980168043062452f8070802f012400480170026000c024808d013e020404d803f0012022403a86b101060c14011880b09aa101c2a684d7103e1ed404e84190972018c0388ba3004200cc04281b70fce13e4012804f029e1ba2011c013009200fc04686b1060a0204041800300120224605809310560acc04d8013013e01d404e802307fa2e94409880d0c9a192c3de88211b12012c00d851d0a420032011c0090112302c049882b0566027c04d809d00ea) (ReplayFast.packedGroup 4 0xa0c140008003007601d404c80b680071b4c05a8001069200d408489348003002c03e8093001601d4004808b0136027400980890002003428d8305000601ac192836f1982001c62487b50fa2207c5a78afb00460e9c067801500220a4c3b7800f0a76025a001c3050016004c04480750012022c04d8001001a146c0138093013a0c2c00b8cc10156001c3da87d11016207c42480a9019e0064029829300da0e9c1ba80330efa1f6c08986b300a601d428d80cf0ada02740468003117a135435880830e36101c0da843f051603d428640078012022c04d80070026022455c8ae5097a006c14540198136002c03a80090116146c00380130112009c2cc86db0d66146c2b6809d011a000c45e804b093630b413680450d01005e00380130112026c182862300f1003600580750032298a003c00b00fa020400b800b00ea006404f80090136004c04480930106022c28d809d00020084013801d103e02a40678011003e001c0068aaf0a45007e1598ab5004900760458027004202744158ab900b600b41598a7b097a0c94034801f003a1e6c0f681a4804f02cc1998cc0803300640054025837e0cc4145401b879e0182009c00b0d66002c03a8013016e0d3c62183048027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h44 h52 h53 h58 h59 h61 h64 h91 h110 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3710,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z973 u52 52),(R Z4137 u60 60),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1751,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3907,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),(R u71 Z1993 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z569,Z3984,Z569,Z569⟩,(R Z1422 u91 91),Z2268,(R Z3261 u125 125)⟩,⟨⟨Z752,(R Z4058 u53 53),Z752,Z752⟩,(R u27 Z1552 27),Z2468,Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3760,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4153 u53 53),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R (R Z1824 u44 44) u52 52),Z2783⟩,⟨⟨(R u65 Z405 65),Z3925,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1198,Z2034,Z2907⟩,⟨⟨Z616,Z4002,Z616,Z616⟩,(R (R Z1480 u89 89) u125 125),Z2333,Z3308⟩,⟨⟨(R u1 Z795 1),Z4088,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1595,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3546⟩⟩,⟨⟨⟨Z163,Z3816,Z163,Z163⟩,(R u6 Z1073 6),(R (R Z1876 u5 5) u53 53),Z2803⟩,⟨⟨Z457,Z3942,Z457,Z457⟩,Z1307,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u123 Z3087 123)⟩,⟨⟨(R u70 Z661 70),Z4019,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1506,Z2386,Z3335⟩,⟨⟨Z868,Z4104,Z868,Z868⟩,Z1640,Z2630,Z3594⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3875,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),(R u6 Z1925 6),Z2841⟩,⟨⟨(R u27 Z493 27),Z3967,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1381 27),Z2250,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4040,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1526,Z2420,Z3385⟩,⟨⟨Z902,Z4121,Z902,Z902⟩,Z1721,Z2690,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z4141,Z980,Z980⟩,Z1763,Z2765⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3913,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1168,(R u71 Z2002 71),Z2886⟩,⟨⟨Z576,Z3990,Z576,Z576⟩,(R Z1426 u91 91),Z2274,Z3294⟩,⟨⟨Z761,Z4062,Z761,Z761⟩,Z1564,Z2479,Z3486⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,⟨Z1037,Z4157,Z1037,Z1037⟩,Z1839,Z2787⟩,⟨⟨Z425,(R Z3929 u53 53),Z425,Z425⟩,Z1207,Z2045,Z2911⟩,⟨⟨Z625,(R Z4006 u53 53),Z625,Z625⟩,Z1484,Z2341,Z3313⟩,⟨⟨(R u65 Z824 65),Z4092,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1610 u64 64),Z2586,Z3564⟩⟩,⟨⟨⟨Z189,Z3827,Z189,Z189⟩,(R u70 Z1086 70),Z1886,Z2811⟩,⟨⟨Z466,Z3948,Z466,Z466⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2165 u105 105) u110 110),Z3097⟩,⟨⟨(R u70 Z673 70),Z4026,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1511,Z2390,Z3351⟩,⟨⟨Z876,Z4109,Z876,Z876⟩,(R u65 Z1673 65),Z2675,Z3603⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3883,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1127 7),(R u70 Z1944 70),Z2847⟩,⟨⟨(R Z524 u91 91),Z3972,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1389,Z2255,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z723 71),(R Z4045 u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1531,Z2430,Z3405⟩,⟨⟨(R u27 Z909 27),Z4125,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1727,Z2694,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z996,Z4145,Z996,Z996⟩,Z1780,Z2770⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3917,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1176,Z2011,Z2896⟩,⟨⟨Z580,Z3994,Z580,Z580⟩,Z1456,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3298⟩,⟨⟨Z777,Z4080,Z777,Z777⟩,(R Z1582 u91 91),(R Z2484 u110 110),Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3782,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1045,(R Z4161 u53 53),Z1045,Z1045⟩,Z1846,Z2792⟩,⟨⟨Z437,(R Z3933 u60 60),Z437,Z437⟩,Z1269,Z2054,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z633,(R Z4010 u60 60),Z633,Z633⟩,Z1492,Z2346,Z3317⟩,⟨⟨Z847,Z4096,Z847,Z847⟩,Z1621,(R (R Z2592 u113 113) u122 122),Z3570⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3831,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1095 70),Z1895,Z2815⟩,⟨⟨Z472,Z3954,Z472,Z472⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R Z2169 u110 110) u122 122),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u7 Z691 7),Z4030,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1516,Z2399,Z3372⟩,⟨⟨Z884,Z4113,Z884,Z884⟩,Z1696,Z2679,Z3615⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3897,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1139 71),(R u7 Z1965 7),Z2857⟩,⟨⟨Z538,Z3976,Z538,Z538⟩,Z1414,Z2260,(R u123 Z3243 123)⟩,⟨⟨(R u71 Z730 71),Z4050,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1536,Z2444,Z3432⟩,⟨⟨Z925,(R Z4129 u60 60),Z925,Z925⟩,Z1736,Z2698,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3750,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1001,Z4149,Z1001,Z1001⟩,Z1799,(R Z2778 u53 53)⟩,⟨⟨(R u1 Z379 1),Z3921,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1186,Z2023,Z2903⟩,⟨⟨Z609,Z3998,Z609,Z609⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3304⟩,⟨⟨Z787,Z4084,Z787,Z787⟩,(R Z1586 u91 91),Z2541,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3787,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1057,(R Z4165 u60 60),Z1057,Z1057⟩,Z1850,Z2797⟩,⟨⟨Z450,Z3937,Z450,Z450⟩,(R (R Z1292 u25 25) u58 58),Z2117,(R u123 Z3083 123)⟩,⟨⟨(R u6 Z648 6),Z4014,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1497,Z2382,Z3321⟩,⟨⟨Z856,Z4100,Z856,Z856⟩,Z1636,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3577⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3867,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1102 70),(R u6 Z1920 6),Z2834⟩,⟨⟨Z481,Z3960,Z481,Z481⟩,(R u27 Z1376 27),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u61 (R Z3129 u53 53) 61)⟩,⟨⟨(R u7 Z700 7),Z4035,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1520,Z2410,Z3378⟩,⟨⟨Z894,Z4117,Z894,Z894⟩,Z1707,Z2686,Z3619⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3903,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),(R u7 Z1977 7),Z2863⟩,⟨⟨(R Z553 u44 44),Z3980,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1418,Z2264,(R u123 Z3254 123)⟩,⟨⟨Z745,Z4054,Z745,Z745⟩,(R u27 Z1541 27),(R (R Z2460 u44 44) u64 64),Z3439⟩,⟨⟨(R Z950 u91 91),Z4133,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1744,Z2742,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z975 u52 52),Z4138,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1754,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z315,Z3908,Z315,Z315⟩,(R u71 Z1156 71),(R u71 Z1997 71),(R Z2883 u64 64)⟩,⟨⟨Z570,Z3987,Z570,Z570⟩,(R Z1423 u91 91),Z2269,Z3291⟩,⟨⟨Z755,Z4059,Z755,Z755⟩,Z1558,Z2469,Z3470⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3761,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1032,Z4154,Z1032,Z1032⟩,(R (R Z1825 u44 44) u52 52),Z2784⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3926,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1200,Z2038,Z2908⟩,⟨⟨Z618,Z4003,Z618,Z618⟩,Z1481,Z2334,Z3309⟩,⟨⟨(R u1 Z798 1),Z4089,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1601,(R (R Z2567 u52 52) u58 58),Z3547⟩⟩,⟨⟨⟨Z164,Z3817,Z164,Z164⟩,(R u6 Z1074 6),Z1880,Z2804⟩,⟨⟨Z459,Z3944,Z459,Z459⟩,Z1312,(R (R Z2143 u44 44) u58 58),(R u123 Z3088 123)⟩,⟨⟨(R u70 Z664 70),Z4021,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1508,Z2387,Z3337⟩,⟨⟨Z872,Z4105,Z872,Z872⟩,(R u1 Z1644 1),(R u123 Z2637 123),Z3598⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3876,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),(R u70 Z1935 70),Z2844⟩,⟨⟨Z496,Z3968,Z496,Z496⟩,(R u27 Z1383 27),Z2251,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4042,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1528,Z2421,Z3386⟩,⟨⟨(R u27 Z903 27),Z4122,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1722,Z2691,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,(R Z4142 u53 53),Z984,Z984⟩,Z1773,Z2766⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3914,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1170,(R u71 Z2003 71),Z2890⟩,⟨⟨Z577,Z3991,Z577,Z577⟩,Z1428,Z2276,Z3295⟩,⟨⟨Z769,Z4077,Z769,Z769⟩,Z1575,Z2481,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1039,(R Z4158 u53 53),Z1039,Z1039⟩,Z1840,Z2788⟩,⟨⟨Z431,(R Z3930 u53 53),Z431,Z431⟩,Z1210,Z2048,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R Z627 u69 69),Z4007,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1485,Z2342,Z3314⟩,⟨⟨(R u65 Z830 65),Z4093,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1612 u64 64),(R (R Z2588 u113 113) u122 122),Z3566⟩⟩,⟨⟨⟨Z190,Z3828,Z190,Z190⟩,(R u70 Z1089 70),Z1889,Z2812⟩,⟨⟨Z468,Z3951,Z468,Z468⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z2166 u105 105) u110 110) u122 122),(R Z3104 u122 122)⟩,⟨⟨(R u70 Z676 70),(R Z4027 u53 53),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,Z2392,Z3352⟩,⟨⟨Z878,(R Z4110 u60 60),Z878,Z878⟩,(R u65 Z1679 65),Z2676,Z3610⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3884,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1129 7),(R u70 Z1947 70),Z2853⟩,⟨⟨(R Z525 u91 91),(R Z3973 u60 60),(R Z525 u91 91),(R Z525 u91 91)⟩,Z1392,Z2257,Z3211⟩,⟨⟨(R u71 Z726 71),Z4046,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1533,Z2433,Z3410⟩,⟨⟨Z911,Z4126,Z911,Z911⟩,Z1730,Z2695,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3724,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z998,Z4146,Z998,Z998⟩,Z1796,Z2771⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3918,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1178,Z2016,Z2897⟩,⟨⟨(R Z601 u5 5),Z3995,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1457,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3301⟩,⟨⟨Z781,Z4081,Z781,Z781⟩,(R Z1583 u91 91),(R Z2485 u110 110),Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3783,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1048,(R Z4162 u60 60),Z1048,Z1048⟩,Z1847,Z2793⟩,⟨⟨Z440,(R Z3934 u60 60),Z440,Z440⟩,Z1283,Z2059,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u6 Z635 6),Z4011,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1493,Z2348,Z3318⟩,⟨⟨Z849,(R Z4097 u53 53),Z849,Z849⟩,Z1622,Z2594,Z3572⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3854,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1097 70),(R Z1900 u69 69),Z2823⟩,⟨⟨Z473,Z3956,Z473,Z473⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2170,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u7 Z694 7),Z4031,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1517,Z2401,Z3373⟩,⟨⟨Z886,Z4114,Z886,Z886⟩,Z1701,Z2681,Z3616⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3900,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1142 71),(R u7 Z1967 7),Z2858⟩,⟨⟨(R Z550 u44 44),Z3977,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1415,Z2261,(R u123 Z3244 123)⟩,⟨⟨(R u71 Z732 71),Z4051,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1537,Z2450,Z3433⟩,⟨⟨Z928,Z4130,Z928,Z928⟩,Z1741,Z2699,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3756,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1002,(R Z4150 u60 60),Z1002,Z1002⟩,Z1803,Z2780⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3922,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1191,Z2025,Z2904⟩,⟨⟨Z610,Z3999,Z610,Z610⟩,(R (R Z1477 u89 89) u125 125),Z2330,Z3305⟩,⟨⟨Z789,(R Z4085 u53 53),Z789,Z789⟩,Z1587,Z2560,Z3517⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,⟨(R u6 Z1063 6),(R Z4166 u60 60),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1851,Z2800⟩,⟨⟨Z451,Z3938,Z451,Z451⟩,(R (R Z1293 u25 25) u58 58),Z2135,(R u123 Z3084 123)⟩,⟨⟨(R u6 Z650 6),Z4015,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1499,Z2383,Z3325⟩,⟨⟨Z858,Z4101,Z858,Z858⟩,Z1637,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3578⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3868,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1103 70),(R u6 Z1921 6),Z2835⟩,⟨⟨(R u27 Z484 27),Z3962,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1377 27),(R (R Z2195 u44 44) u59 59),Z3158⟩,⟨⟨(R u7 Z703 7),Z4037,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1522,Z2411,Z3380⟩,⟨⟨Z896,(R Z4118 u53 53),Z896,Z896⟩,Z1710,Z2687,Z3620⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3904,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),(R u7 Z1978 7),Z2869⟩,⟨⟨Z562,Z3981,Z562,Z562⟩,Z1419,Z2265,(R u123 Z3255 123)⟩,⟨⟨Z746,Z4055,Z746,Z746⟩,Z1543,(R (R Z2461 u44 44) u64 64),Z3441⟩,⟨⟨Z951,Z4134,Z951,Z951⟩,Z1746,(R (R Z2747 u113 113) u125 125),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z976 u52 52),Z4139,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1757,Z2753⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3911,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,(R u71 Z1999 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z574,Z3988,Z574,Z574⟩,(R Z1424 u91 91),Z2270,Z3292⟩,⟨⟨Z758,(R Z4060 u60 60),Z758,Z758⟩,Z1562,Z2470,Z3472⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3762,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1034,(R Z4155 u60 60),Z1034,Z1034⟩,Z1836,Z2785⟩,⟨⟨Z421,Z3927,Z421,Z421⟩,Z1202,Z2042,Z2909⟩,⟨⟨Z619,Z4004,Z619,Z619⟩,Z1482,Z2335,Z3310⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4090,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1608,Z2579,Z3550⟩⟩,⟨⟨⟨Z187,Z3823,Z187,Z187⟩,(R u6 Z1076 6),Z1883,Z2805⟩,⟨⟨Z460,Z3946,Z460,Z460⟩,(R (R Z1317 u89 89) u122 122),Z2158,Z3095⟩,⟨⟨(R u70 Z667 70),Z4022,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1509,Z2388,Z3339⟩,⟨⟨Z873,Z4107,Z873,Z873⟩,(R (R Z1661 u41 41) u49 49),(R Z2643 u113 113),Z3599⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3880,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1120 7),(R u70 Z1938 70),Z2845⟩,⟨⟨Z501,(R Z3970 u53 53),Z501,Z501⟩,Z1386,Z2252,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z720 71),(R Z4043 u53 53),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1529,Z2422,Z3388⟩,⟨⟨Z905,Z4123,Z905,Z905⟩,Z1724,Z2692,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z4143,Z988,Z988⟩,Z1775,Z2767⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3915,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1172,(R u71 Z2004 71),Z2891⟩,⟨⟨Z578,Z3992,Z578,Z578⟩,(R u61 Z1437 61),(R Z2298 u41 41),Z3296⟩,⟨⟨Z772,Z4078,Z772,Z772⟩,Z1576,(R Z2482 u110 110),Z3496⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,(R (R Z4159 u53 53) u60 60),Z1041,Z1041⟩,Z1841,Z2790⟩,⟨⟨Z433,Z3931,Z433,Z433⟩,Z1212,Z2049,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z628 u69 69),Z4008,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1487,Z2343,Z3315⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4094,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1613 u64 64),(R (R Z2589 u113 113) u122 122),Z3568⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3829,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),Z1890,Z2813⟩,⟨⟨Z469,Z3952,Z469,Z469⟩,(R u27 Z1330 27),(R (R Z2167 u105 105) u122 122),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R Z682 u110 110),Z4028,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1513,Z2393,Z3353⟩,⟨⟨Z880,Z4111,Z880,Z880⟩,(R (R Z1687 u105 105) u113 113),Z2677,Z3613⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3885,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1130 7),(R u70 Z1950 70),Z2854⟩,⟨⟨(R Z526 u91 91),(R Z3974 u60 60),(R Z526 u91 91),(R Z526 u91 91)⟩,Z1412,Z2258,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4047,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,Z2435,Z3417⟩,⟨⟨(R u27 Z913 27),(R Z4127 u53 53),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1731,Z2696,Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3733,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z999,Z4147,Z999,Z999⟩,Z1797,(R Z2776 u53 53)⟩,⟨⟨Z368,Z3919,Z368,Z368⟩,Z1181,Z2019,Z2899⟩,⟨⟨(R Z602 u5 5),Z3996,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1462,(R (R Z2326 u110 110) u125 125),Z3302⟩,⟨⟨Z784,Z4082,Z784,Z784⟩,Z1584,Z2486,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3784,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1051 u69 69),Z4163,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1848,Z2794⟩,⟨⟨Z443,Z3935,Z443,Z443⟩,Z1286,Z2060,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u6 Z644 6),Z4012,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1494,Z2353,Z3319⟩,⟨⟨Z850,Z4098,Z850,Z850⟩,Z1634,Z2613,Z3574⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3861,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1099 70),(R Z1901 u69 69),Z2824⟩,⟨⟨Z474,Z3958,Z474,Z474⟩,(R (R u27 Z1347 27) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u7 Z695 7),Z4032,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1518,Z2406,Z3375⟩,⟨⟨Z889,Z4115,Z889,Z889⟩,Z1704,Z2684,Z3617⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3901,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1144 71),(R u7 Z1968 7),Z2859⟩,⟨⟨(R Z551 u44 44),Z3978,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1416,Z2262,Z3245⟩,⟨⟨Z735,Z4052,Z735,Z735⟩,(R u27 Z1539 27),(R (R Z2456 u44 44) u64 64),Z3434⟩,⟨⟨Z937,Z4131,Z937,Z937⟩,Z1742,Z2729,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3758,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1003,Z4151,Z1003,Z1003⟩,(R (R Z1820 u44 44) u52 52),Z2781⟩,⟨⟨(R u65 Z396 65),Z3923,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1194,Z2028,Z2905⟩,⟨⟨Z612,Z4000,Z612,Z612⟩,(R Z1478 u125 125),Z2331,Z3306⟩,⟨⟨Z790,Z4086,Z790,Z790⟩,Z1589,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3524⟩⟩,⟨⟨⟨Z161,Z3791,Z161,Z161⟩,⟨(R u6 Z1069 6),Z4167,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1852,Z2801⟩,⟨⟨Z453,Z3940,Z453,Z453⟩,(R (R Z1294 u25 25) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u123 Z3085 123)⟩,⟨⟨(R u6 Z651 6),Z4016,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1500,Z2384,Z3327⟩,⟨⟨Z860,Z4102,Z860,Z860⟩,Z1638,(R (R Z2619 u52 52) u59 59),Z3579⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3871,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1105,(R u6 Z1923 6),Z2836⟩,⟨⟨Z487,Z3964,Z487,Z487⟩,(R u27 Z1378 27),(R u123 Z2202 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4038,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1523,Z2412,Z3382⟩,⟨⟨Z898,Z4119,Z898,Z898⟩,Z1715,Z2688,Z3623⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3905,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R u71 Z1988 71),Z2875⟩,⟨⟨Z563,Z3982,Z563,Z563⟩,Z1420,Z2266,(R u123 Z3256 123)⟩,⟨⟨Z749,Z4056,Z749,Z749⟩,Z1544,Z2466,Z3443⟩,⟨⟨Z957,(R Z4135 u53 53),Z957,Z957⟩,Z1748,(R (R Z2748 u113 113) u125 125),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z977 u52 52),Z4140,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1760,Z2764⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3912,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,(R u71 Z2000 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z575,Z3989,Z575,Z575⟩,(R Z1425 u91 91),Z2271,Z3293⟩,⟨⟨Z760,Z4061,Z760,Z760⟩,Z1563,Z2471,Z3479⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3763,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1035,Z4156,Z1035,Z1035⟩,Z1837,Z2786⟩,⟨⟨Z424,Z3928,Z424,Z424⟩,Z1204,Z2043,Z2910⟩,⟨⟨Z622,(R Z4005 u53 53),Z622,Z622⟩,Z1483,Z2340,Z3311⟩,⟨⟨(R u65 Z821 65),Z4091,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1609 u64 64),Z2583,Z3563⟩⟩,⟨⟨⟨Z188,Z3826,Z188,Z188⟩,(R u6 Z1077 6),Z1884,Z2806⟩,⟨⟨Z463,Z3947,Z463,Z463⟩,(R (R Z1318 u89 89) u122 122),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3096⟩,⟨⟨(R u70 Z670 70),Z4023,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1510,Z2389,Z3341⟩,⟨⟨Z875,(R Z4108 u53 53),Z875,Z875⟩,(R u65 Z1670 65),Z2674,Z3602⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3881,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1124 7),(R u70 Z1941 70),Z2846⟩,⟨⟨(R Z521 u91 91),Z3971,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1387,Z2253,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4044,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1530,Z2424,Z3403⟩,⟨⟨(R u27 Z907 27),Z4124,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1725,Z2693,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z994,(R Z4144 u60 60),Z994,Z994⟩,Z1778,Z2768⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3916,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1174,Z2005,Z2892⟩,⟨⟨Z579,Z3993,Z579,Z579⟩,(R Z1449 u25 25),Z2317,Z3297⟩,⟨⟨Z775,Z4079,Z775,Z775⟩,(R Z1581 u91 91),(R Z2483 u110 110),Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1043,(R Z4160 u53 53),Z1043,Z1043⟩,Z1842,Z2791⟩,⟨⟨Z434,Z3932,Z434,Z434⟩,Z1213,Z2051,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R Z631 u69 69),(R Z4009 u60 60),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1488,Z2345,Z3316⟩,⟨⟨Z845,Z4095,Z845,Z845⟩,Z1617,(R (R Z2591 u113 113) u122 122),Z3569⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3830,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),Z1892,Z2814⟩,⟨⟨Z471,Z3953,Z471,Z471⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z686,(R Z4029 u60 60),Z686,Z686⟩,Z1514,Z2394,Z3359⟩,⟨⟨Z882,Z4112,Z882,Z882⟩,Z1693,Z2678,Z3614⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3886,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1132,(R Z1952 u110 110),Z2856⟩,⟨⟨Z527,Z3975,Z527,Z527⟩,Z1413,Z2259,(R u123 Z3242 123)⟩,⟨⟨(R u71 Z729 71),Z4049,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u27 Z1535 27),Z2437,Z3425⟩,⟨⟨(R u27 Z916 27),Z4128,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1733,Z2697,Z3654⟩⟩⟩,⟨⟨⟨⟨Z35,Z3749,Z35,Z35⟩,⟨Z1000,(R Z4148 u53 53),Z1000,Z1000⟩,Z1798,(R Z2777 u53 53)⟩,⟨⟨(R u1 Z370 1),Z3920,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1184,Z2022,Z2901⟩,⟨⟨(R Z604 u5 5),Z3997,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1468,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3303⟩,⟨⟨Z786,Z4083,Z786,Z786⟩,(R Z1585 u91 91),(R Z2487 u110 110),Z3514⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3786,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1053 u69 69),Z4164,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1849,Z2796⟩,⟨⟨Z448,Z3936,Z448,Z448⟩,(R (R Z1291 u25 25) u58 58),Z2061,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨(R u6 Z647 6),Z4013,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1496,Z2354,Z3320⟩,⟨⟨Z854,(R Z4099 u60 60),Z854,Z854⟩,Z1635,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3575⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3866,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),(R u6 Z1918 6),Z2833⟩,⟨⟨Z478,Z3959,Z478,Z478⟩,Z1375,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u7 Z697 7),Z4034,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1519,Z2409,Z3376⟩,⟨⟨Z892,Z4116,Z892,Z892⟩,Z1705,Z2685,Z3618⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3902,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),(R u7 Z1976 7),Z2862⟩,⟨⟨(R Z552 u44 44),Z3979,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1417,Z2263,Z3247⟩,⟨⟨Z739,Z4053,Z739,Z739⟩,(R u27 Z1540 27),(R (R Z2458 u44 44) u64 64),Z3437⟩,⟨⟨(R Z949 u91 91),Z4132,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1743,Z2736,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3759,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4152,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R (R Z1823 u44 44) u52 52),Z2782⟩,⟨⟨(R u65 Z399 65),Z3924,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,Z2033,Z2906⟩,⟨⟨Z613,Z4001,Z613,Z613⟩,(R (R Z1479 u89 89) u125 125),Z2332,Z3307⟩,⟨⟨Z792,(R Z4087 u60 60),Z792,Z792⟩,Z1590,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3540⟩⟩,⟨⟨⟨Z162,Z3792,Z162,Z162⟩,(R u6 Z1071 6),(R (R Z1875 u5 5) u53 53),Z2802⟩,⟨⟨Z454,Z3941,Z454,Z454⟩,(R Z1295 u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u123 Z3086 123)⟩,⟨⟨(R u6 Z653 6),Z4018,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1505,Z2385,Z3331⟩,⟨⟨Z863,Z4103,Z863,Z863⟩,Z1639,(R u123 Z2625 123),Z3589⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3874,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,(R u6 Z1924 6),Z2840⟩,⟨⟨(R u27 Z490 27),Z3966,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1380 27),Z2214,Z3199⟩,⟨⟨(R u7 Z706 7),Z4039,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1525,Z2419,Z3384⟩,⟨⟨(R u27 Z900 27),(R Z4120 u60 60),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1716,Z2689,Z3625⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3906,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R u71 Z1991 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z567,Z3983,Z567,Z567⟩,Z1421,Z2267,Z3257⟩,⟨⟨Z751,Z4057,Z751,Z751⟩,(R u27 Z1547 27),Z2467,Z3446⟩,⟨⟨Z972,Z4136,Z972,Z972⟩,Z1749,(R Z2750 u125 125),Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
