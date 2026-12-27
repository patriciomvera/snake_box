import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2458864 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195139) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 10201653272) (lf 11476983971) (lf 11476983971)) (lf 4228309039) (lf 68725718605901)) (node (node (lf 253969) (lf 3408169) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 109961363914776) (lf 128104447402149) (lf 128104447402149)) (lf 43435608825923) (lf 129757741613220)) (node (node (lf 7822122132367603810436) (lf 3178833) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 116561655005256) (lf 16040452263) (lf 16040452263)) (lf 5167996997) (lf 62129722712141)) (node (node (lf 1946378261) (lf 3424627) (lf 1946378261) (lf 1946378261)) (lf 105015642742935) (lf 12470404363979179180050) (lf 1657386792662171728))) (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 14630838362) (lf 125905692565667) (lf 125905692565667)) (lf 12953575585) (lf 1135028616763703452)) (node (node (lf 1695903) (lf 3375413) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 125355600674856) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 10671546515) (lf 3391835) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607913) (lf 126458467762266) (lf 132504104607913) (lf 132504104607913)) (lf 15906513101) (lf 132507057873101)) (node (node (lf 14832378013) (lf 3416479) (lf 14832378013) (lf 14832378013)) (lf 11511308765289750364184) (lf 120960776315028) (lf 811091))) (node (node (node (lf 319495) (lf 3195157) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 11275477032) (lf 56628540137507) (lf 56628540137507)) (lf 13624729795) (lf 193520355475536)) (node (node (lf 5570207763) (lf 3506491) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 136351522422836) (lf 4094009381) (lf 4094009381)) (lf 128107668906183) (lf 136904835899593)) (node (node (lf 84122774184073) (lf 3424613) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638579237) (lf 138554169589866) (lf 31339638579237) (lf 31339638579237)) (lf 14027448523) (lf 9298226494919463764140)) (node (node (lf 10805829787) (lf 11275378728) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 16711885001) (lf 1925307))) (node (node (node (lf 368657) (lf 3277083) (lf 368657) (lf 368657)) (node (lf 8486285992611741450374) (lf 15302008932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 112713432342723) (lf 59930162520133)) (node (node (lf 46732801155093) (lf 3211591) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 119859250413626) (lf 4228259887) (lf 4228259887)) (lf 58829979607107) (lf 61030211084331)) (node (node (lf 50031738707987) (lf 3309933) (lf 50031738707987) (lf 50031738707987)) (lf 12617949348) (lf 62127843418185) (lf 7449927727)) (node (node (lf 106113677910169) (lf 15301910628) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 12765570287405265141786) (lf 7449862207)))) (node (node (node (node (lf 286727) (lf 3293443) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 12080701492) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405487) (lf 6241820701)) (node (node (lf 385031) (lf 3522857) (lf 385031) (lf 385031)) (node (lf 1044931881915957412) (lf 126454038577176) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 12027736546106338197510) (lf 61029808136231)) (node (node (lf 30238247673875) (lf 3162451) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695688745) (lf 128656283091016) (lf 62125695688745) (lf 62125695688745)) (lf 6241787981) (lf 68726792478797)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 104465886920854) (lf 46734814781461) (lf 1657386792661942320))) (node (node (node (lf 1089541) (lf 3260685) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 15436144742) (lf 125906229469349) (lf 125906229469349)) (lf 869299194305052832) (lf 778331)) (node (node (lf 139273) (lf 3506485) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 136350717116456) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120437257) (lf 136904835916005)) (node (node (lf 1253401) (lf 3342685) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 138553095848026) (lf 3691421747) (lf 3691421747)) (lf 8707854109071898132676) (lf 130307900350637)) (node (node (lf 8117414157133615939732) (lf 3539325) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399019) (lf 14967054535) (lf 2039929))) (node (node (node (lf 1368199) (lf 3211543) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 12215001142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 46734143692867) (lf 193520221159456)) (node (node (lf 82814444134824463330082835) (lf 3309885) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 109963377180726) (lf 11611234469) (lf 11611234469)) (lf 128107132035269) (lf 136905372803241)) (node (node (lf 88520954912905) (lf 3359079) (lf 88520954912905) (lf 88520954912905)) (lf 29140480991253) (lf 13893198023) (lf 62129856929871)) (node (node (lf 10671579287) (lf 12214902838) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 119311307448473) (lf 68726792364093))) (node (node (node (lf 630829) (lf 3244321) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 15704662122) (lf 1384489) (lf 1384489)) (lf 125907840311491) (lf 1603340847750594628)) (node (node (lf 83418980840616371454885892) (lf 3375433) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468971) (lf 131953878499386) (lf 7449468971) (lf 7449468971)) (lf 113813212455107) (lf 61030076801067)) (node (node (lf 102815008792731) (lf 3285391) (lf 102815008792731) (lf 102815008792731)) (lf 103366241058964) (lf 114912858317001) (lf 132507192090799)) (node (node (lf 864779649611399312) (lf 15704563818) (lf 864779649611399312) (lf 864779649611399312)) (lf 139101174472885) (lf 14832853147) (lf 7382745150)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 12483354682) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 68725718556701)) (node (node (lf 9961593105864873607174) (lf 3260715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1044931881915941000) (lf 138548666662936) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 13893181639) (lf 1612349146650951718)) (node (node (lf 10256632915856606773254) (lf 3342675) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11216124826914660876304) (lf 119860995244116) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 7315628109) (lf 62129722662957)) (node (node (lf 6241624093) (lf 3449251) (lf 6241624093) (lf 6241624093)) (lf 66524279136309) (lf 1531270608053633044) (lf 16175194321))) (node (node (node (lf 565253) (lf 3211535) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 16107233392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5570601027) (lf 6376087583)) (node (node (lf 1187977) (lf 3424567) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 12886376500) (lf 1417261) (lf 1417261)) (lf 1477220814650114056) (lf 132506789404873)) (node (node (lf 18143619751945) (lf 3440993) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959873587) (lf 136354743648356) (lf 3959873587) (lf 3959873587)) (lf 6376005711) (lf 139104396091597)) (node (node (lf 4228128799) (lf 1089543) (lf 4228128799) (lf 4228128799)) (lf 34638576115739) (lf 14899937478) (lf 25233924152))) (node (node (node (lf 79790579942186610048679940) (lf 3408153) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 1573009) (lf 100617059377319) (lf 100617059377319)) (lf 55531042021443) (lf 6778806307)) (node (node (lf 84672462880915) (lf 3309887) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685025453) (lf 126456051843126) (lf 12685025453) (lf 12685025453)) (lf 7969930299079227113608) (lf 9150666052579048063144)) (node (node (lf 7969714099905612644488) (lf 3539303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661720085) (lf 16040714439) (lf 62129856897071)) (node (node (lf 14966579351) (lf 1572997) (lf 14966579351) (lf 14966579351)) (lf 11658617006051033448476) (lf 1794139) (lf 1711436585126035516))) (node (node (node (lf 1679505) (lf 3522851) (lf 1679505) (lf 1679505)) (node (lf 31338833158153) (lf 16644186232) (lf 31338833158153) (lf 31338833158153)) (lf 125908377215173) (lf 1603340847750348836)) (node (node (lf 99516339626131) (lf 3490121) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 14228652116) (lf 11879702699) (lf 11879702699)) (lf 129206375243971) (lf 13355929156955920744490)) (node (node (lf 102815008776339) (lf 3408241) (lf 102815008776339) (lf 102815008776339)) (lf 34638441930775) (lf 941365585509941392) (lf 131407411994799)) (node (node (lf 3422855203) (lf 16644087928) (lf 3422855203) (lf 3422855203)) (lf 139100905971869) (lf 1810525) (lf 16980517057)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 13422878792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115691421873) (lf 121510733455517)) (node (node (lf 1302663) (lf 3211569) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 12886278184) (lf 58827831894059) (lf 58827831894059)) (lf 127007486173379) (lf 128108608413863)) (node (node (lf 100615985504407) (lf 3473749) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607919) (lf 131955623329876) (lf 132504104607919) (lf 132504104607919)) (lf 14832738507) (lf 68726792429613)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 121510599237781) (lf 132507057660081))) (node (node (node (lf 1613957) (lf 3326223) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 16912539772) (lf 30239724216359) (lf 30239724216359)) (lf 5570650179) (lf 6376104017)) (node (node (lf 1204243) (lf 3211577) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 125356405981236) (lf 7315234859) (lf 7315234859)) (lf 119310502125765) (lf 128108608430249)) (node (node (lf 10330428896601853558792) (lf 3195235) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959840787) (lf 136354877866086) (lf 3959840787) (lf 3959840787)) (lf 7449731147) (lf 9298240007368016167116)) (node (node (lf 6375596059) (lf 1187973) (lf 6375596059) (lf 6375596059)) (lf 11584834533905444192282) (lf 14899789974) (lf 2072811))) (node (node (node (lf 6198790635083801870468) (lf 3522841) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 14228267092) (lf 127005338427555) (lf 127005338427555)) (lf 55531042086981) (lf 7181459523)) (node (node (lf 46731190509587) (lf 3195205) (lf 46731190509587) (lf 46731190509587)) (node (lf 8707709976289488486564) (lf 138550679928886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443753096) (lf 9150666052578913616040)) (node (node (lf 972865490711117960) (lf 3457387) (lf 972865490711117960) (lf 972865490711117960)) (lf 11363464594523139899412) (lf 5436465225) (lf 61030076833839)) (node (node (lf 2214846489) (lf 14228168788) (lf 2214846489) (lf 2214846489)) (lf 106115557187765) (lf 12765570287955625001034) (lf 2072765))) (node (node (node (lf 1417373) (lf 3309861) (lf 1417373) (lf 1417373)) (node (lf 10920724715757726105608) (lf 98966247473176) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8412670170696942895236) (lf 130307497435301)) (node (node (lf 117108525703317) (lf 3244363) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 15705047146) (lf 11745452199) (lf 11745452199)) (lf 1053955576194228418) (lf 1071986469458493610)) (node (node (lf 981871590655615122) (lf 3506545) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579666835947542) (lf 5704933443) (lf 1080995317645164718)) (node (node (lf 6644129827) (lf 1187847) (lf 6644129827) (lf 6644129827)) (lf 34638576148511) (lf 6241869853) (lf 16913400000))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 93469629776035) (lf 11274616839) (lf 93469629776035) (lf 93469629776035)) (lf 4228309023) (lf 68725718605853)) (node (node (lf 385041) (lf 3424553) (lf 385041) (lf 385041)) (node (lf 128104984289447) (lf 116558433779736) (lf 128104984289447) (lf 128104984289447)) (lf 56629748359235) (lf 1062977070777794724)) (node (node (lf 7822230220957683957892) (lf 3211601) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 119860189937736) (lf 16040583343) (lf 16040583343)) (lf 6241755211) (lf 68726792478821)) (node (node (lf 4093878299) (lf 3473779) (lf 4093878299) (lf 4093878299)) (lf 12752183462) (lf 1744981) (lf 1657386792662171696))) (node (node (node (lf 1597587) (lf 3178765) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 15301640199) (lf 125906229436579) (lf 125906229436579)) (lf 12953559217) (lf 1135028616763637916)) (node (node (lf 1695919) (lf 3391797) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 126455112319016) (lf 102816082665643) (lf 102816082665643)) (lf 44535120453701) (lf 127558852591782)) (node (node (lf 12282159251) (lf 3440987) (lf 12282159251) (lf 12282159251)) (node (lf 7084346957107568115856) (lf 128657491050586) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14832738501) (lf 132507057873069)) (node (node (lf 12684861589) (lf 3441021) (lf 12684861589) (lf 12684861589)) (lf 11511308765289750265880) (lf 118761551593620) (lf 811059))) (node (node (node (lf 581639) (lf 3227925) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 12080021521) (lf 56628540203047) (lf 56628540203047)) (lf 111063963566275) (lf 193520355475488)) (node (node (lf 1812127763) (lf 3522875) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 138550545711156) (lf 7315234853) (lf 7315234853)) (lf 119310502125705) (lf 136904835899561)) (node (node (lf 88520954929289) (lf 3457381) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339638579221) (lf 136355548954736) (lf 31339638579221) (lf 31339638579221)) (lf 14027448519) (lf 1957999)) (node (node (lf 10805829783) (lf 12080021509) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 14564270233) (lf 1794235))) (node (node (node (lf 630801) (lf 3490077) (lf 630801) (lf 630801)) (node (lf 8486322021408760414342) (lf 15435874321) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 117111478853827) (lf 59930162520101)) (node (node (lf 46732801187861) (lf 3227975) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 125356808634426) (lf 7449485359) (lf 7449485359)) (lf 12175256455500821782594) (lf 59930565173323)) (node (node (lf 10404224882845128286226) (lf 3342701) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12617949332) (lf 7583965261) (lf 110620845065368920025317422)) (node (node (lf 106113677893785) (lf 15435874309) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665309) (lf 122610379350219) (lf 901214)))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 55528894275619) (lf 12214255623) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405471) (lf 8389369933)) (node (node (lf 647175) (lf 3162411) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 128653061865496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 113812943986883) (lf 1612349146651181126)) (node (node (lf 30238650343447) (lf 3195219) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672361) (lf 131954818023496) (lf 62125695672361) (lf 62125695672361)) (lf 7315529805) (lf 68726792478765)) (node (node (lf 6241394717) (lf 3375481) (lf 6241394717) (lf 6241394717)) (lf 104465886920854) (lf 51132995510293) (lf 1657386792527724592))) (node (node (node (lf 73733) (lf 3293453) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 15704342535) (lf 125906229502117) (lf 125906229502117)) (lf 1597507) (lf 778319)) (node (node (lf 270353) (lf 3522869) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 138549740404776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142154308) (lf 128108608659657)) (node (node (lf 18143619768341) (lf 3318163) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (lf 1695823) (lf 139104396091621)) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (lf 34638710399003) (lf 14967054487) (lf 3080313))) (node (node (node (lf 1630343) (lf 3227927) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 12482723857) (lf 96218610196643) (lf 96218610196643)) (lf 55530236715075) (lf 6913040483)) (node (node (lf 10134659219) (lf 3162431) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 116560447045686) (lf 12684992683) (lf 12684992683)) (lf 128107668906181) (lf 132506789159081)) (node (node (lf 119307280490633) (lf 3408231) (lf 119307280490633) (lf 119307280490633)) (lf 33538930286629) (lf 14966972619) (lf 62129856929839)) (node (node (lf 12819095707) (lf 12482723845) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 136903762026649) (lf 208915598770268))) (node (node (node (lf 9887797121271134814212) (lf 3277089) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 16107044881) (lf 22542605918217) (lf 22542605918217)) (lf 125908377182403) (lf 1603340847750594596)) (node (node (lf 86321931657363) (lf 3408201) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 136351925076026) (lf 4228243495) (lf 4228243495)) (lf 120410416455883) (lf 13355938164705535475786)) (node (node (lf 120407194837147) (lf 3309935) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 132505178595533) (lf 132507192058063)) (node (node (lf 1335331) (lf 16107044869) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 14967070923) (lf 7382745150)))) (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 1572871) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 105181121517887267174711324)) (node (node (lf 1302673) (lf 3309867) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 98967321215016) (lf 1400875) (lf 1400875)) (lf 127007486189767) (lf 13208364209366475784230)) (node (node (lf 87421443301523) (lf 3375445) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783085) (lf 125358553464916) (lf 106114751783085) (lf 106114751783085)) (lf 100344827939109294114947140) (lf 68727060930637)) (node (node (lf 85837127663781805736280084) (lf 3473785) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772715033) (lf 12544200348022960848916) (lf 16175177961))) (node (node (node (lf 1122437) (lf 3244303) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 16643981319) (lf 1368103) (lf 1368103)) (lf 6644342851) (lf 14967070927)) (node (node (lf 1319057) (lf 3473719) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 109963242962996) (lf 3288703019) (lf 3288703019)) (lf 1477224663142154248) (lf 132506789404841)) (node (node (lf 31338296188949) (lf 3473761) (lf 31338296188949) (lf 31338296188949)) (node (lf 3691405347) (lf 138553766936676) (lf 3691405347) (lf 3691405347)) (lf 7449747535) (lf 139104396091565)) (node (node (lf 6375612447) (lf 139269) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051498) (lf 14899937430) (lf 25233924152))) (node (node (node (lf 79791760533807327459983364) (lf 3424537) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 13422362641) (lf 127005338443943) (lf 127005338443943)) (lf 46734412161093) (lf 7181492323)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 128655075131446) (lf 12684992677) (lf 12684992677)) (lf 8560226109437932765320) (lf 8855486620552901755048)) (node (node (lf 972865490711134356) (lf 3359083) (lf 972865490711134356) (lf 972865490711134356)) (lf 11363464596172608782372) (lf 16040845519) (lf 7584211023)) (node (node (lf 14966841503) (lf 13422362629) (lf 14966841503) (lf 14966841503)) (lf 11658900734477227950124) (lf 52233044189259) (lf 1711436585126035516))) (node (node (node (lf 1286277) (lf 3178789) (lf 1286277) (lf 1286277)) (node (lf 89462576903014139050622984) (lf 16912449553) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125908377247941) (lf 130307766132933)) (node (node (lf 117108525670547) (lf 3539273) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 14631305306) (lf 11879702695) (lf 11879702695)) (lf 120410416439491) (lf 13355938164155175485482)) (node (node (lf 120407194820755) (lf 3441009) (lf 120407194820755) (lf 120407194820755)) (lf 34638307680295) (lf 1080978823360118928) (lf 1080995317913796814)) (node (node (lf 6644080675) (lf 16912449541) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401632412) (lf 6241869909) (lf 16712081601)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 14227767303) (lf 99517145063587) (lf 99517145063587)) (lf 106115691421857) (lf 139103053717709)) (node (node (lf 1433735) (lf 3244337) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 109962437656616) (lf 58827831861283) (lf 58827831861283)) (lf 15503777987) (lf 131407143297191)) (node (node (lf 10671562903) (lf 3490133) (lf 10671562903) (lf 10671562903)) (node (lf 106114751766697) (lf 136353669906516) (lf 106114751766697) (lf 106114751766697)) (lf 15906480331) (lf 110016382146554406048989228)) (node (node (lf 14832345243) (lf 3219847) (lf 14832345243) (lf 14832345243)) (lf 66524279119913) (lf 119311307415701) (lf 16175145169))) (node (node (node (lf 1105927) (lf 3391763) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 10200743953) (lf 56628003282983) (lf 56628003282983)) (lf 6644392003) (lf 6376103969)) (node (node (lf 1543675923) (lf 3359035) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 126455917625396) (lf 3288703013) (lf 3288703013)) (lf 128106595147973) (lf 136905372803301)) (node (node (lf 10330428900450345598984) (lf 3309923) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 92484965266054652776169490) (lf 138553901154406) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6375989319) (lf 9298240007368016167084)) (node (node (lf 4228112407) (lf 10200743941) (lf 4228112407) (lf 4228112407)) (lf 12819325099) (lf 14564368585) (lf 2072795))) (node (node (node (lf 7379382255801213173892) (lf 3162395) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298467) (lf 14630469649) (lf 127005875298467) (lf 127005875298467)) (lf 97926090784102505085681668) (lf 7181459491)) (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 12886425658) (lf 1433647) (lf 1433647)) (lf 1663051) (lf 1925227)) (node (node (lf 1269787) (lf 3178861) (lf 1269787) (lf 1269787)) (lf 11363464596172608667668) (lf 62127843434569) (lf 7449960527)) (node (node (lf 2214830105) (lf 14630469637) (lf 2214830105) (lf 2214830105)) (lf 106115557187757) (lf 12765570287955625000986) (lf 16980484317))) (node (node (node (lf 1679517) (lf 3211559) (lf 1679517) (lf 1679517)) (node (lf 10920724719606218145800) (lf 100065759117336) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8412670172895966150788) (lf 129757943210180)) (node (node (lf 117110136316053) (lf 3293515) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 16107700336) (lf 12819226795) (lf 12819226795)) (lf 1053962173398221003) (lf 1941613)) (node (node (lf 981886983952629915) (lf 3539313) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437233557518980268054) (lf 5704933395) (lf 1974385)) (node (node (lf 87650737709102135901454371) (lf 1105937) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341815) (lf 51133398294605) (lf 16644964544))))) (node (node (node (node (node (lf 548869) (lf 3227907) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 11275395112) (lf 1351717) (lf 1351717)) (lf 11732412989545260630046) (lf 6241820749)) (node (node (lf 647185) (lf 3457321) (lf 647185) (lf 647185)) (node (lf 128104447402121) (lf 119856968712216) (lf 128104447402121) (lf 128104447402121)) (lf 56630151028807) (lf 1892455)) (node (node (lf 7822230220957885309060) (lf 3244369) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 125357748158536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497035) (lf 59930565189709)) (node (node (lf 6241361947) (lf 3506547) (lf 6241361947) (lf 6241361947)) (lf 12752183446) (lf 51132995625029) (lf 13577312605488510795824))) (node (node (node (lf 1597603) (lf 3195149) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 15301927012) (lf 99517413531813) (lf 99517413531813)) (lf 12953559201) (lf 1135028616360984732)) (node (node (lf 927837191354318982) (lf 3424565) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 128654135607336) (lf 102815948431523) (lf 102815948431523)) (lf 40136939708425) (lf 130857387475110)) (node (node (lf 12282224791) (lf 3490139) (lf 12282224791) (lf 12282224791)) (node (lf 8855234388183685070992) (lf 131956025983066) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906480325) (lf 139104127639781)) (node (node (lf 14832345237) (lf 3473789) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 120960574849172) (lf 679987))) (node (node (node (lf 1122439) (lf 3277077) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 12080783412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1613893) (lf 1585318752055590944)) (node (node (lf 5570224147) (lf 3178813) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 102266795671606) (lf 7315365933) (lf 7315365933)) (lf 128106595147913) (lf 128108474212521)) (node (node (lf 119307817394327) (lf 3506533) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538661834789) (lf 138554572243056) (lf 33538661834789) (lf 33538661834789)) (lf 14966989007) (lf 62129856929895)) (node (node (lf 12819112095) (lf 12080685108) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 16711884953) (lf 138554170359994))) (node (node (node (lf 368669) (lf 3178785) (lf 368669) (lf 368669)) (node (lf 8486322024707362447494) (lf 15436226662) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 125907571876035) (lf 55531981545509)) (node (node (lf 83417800140907063963435012) (lf 3260743) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 126456320278586) (lf 3154468903) (lf 3154468903)) (lf 12175328513094859710530) (lf 59930565173291)) (node (node (lf 10404368998033204142098) (lf 3162479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148048020) (lf 7583965257) (lf 132507192090855)) (node (node (lf 725166411895472272) (lf 15436128358) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115557138605) (lf 14967087323) (lf 901182)))) (node (node (node (node (lf 286739) (lf 3326211) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 12214919222) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372719) (lf 8389369885)) (node (node (lf 385055) (lf 3195179) (lf 385055) (lf 385055)) (node (lf 1044928033423917192) (lf 131951596797976) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 13490512067) (lf 1612349146651181094)) (node (node (lf 10256524826167014998022) (lf 3227987) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11215841098488869093392) (lf 136352864600136) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241755205) (lf 68727060930661)) (node (node (lf 4093878293) (lf 3408249) (lf 4093878293) (lf 4093878293)) (lf 31339772813353) (lf 1531274456545771588) (lf 16175194349))) (node (node (node (lf 172037) (lf 3326221) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 15704580202) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4765294659) (lf 778271)) (node (node (lf 401425) (lf 3359031) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 100067638165556) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101424440460528091144) (lf 128108608659625)) (node (node (lf 13745439023113) (lf 3375457) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187619) (lf 128658162139236) (lf 3557187619) (lf 3557187619)) (lf 5436465227) (lf 132507057823949)) (node (node (lf 2214846491) (lf 57349) (lf 2214846491) (lf 2214846491)) (lf 33539064487979) (lf 14564253847) (lf 25233924152))) (node (node (node (lf 1122313) (lf 3277079) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 12483436602) (lf 100616656707747) (lf 100616656707747)) (lf 46734412128323) (lf 7181475939)) (node (node (lf 10403094675) (lf 3211583) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 119858981978166) (lf 15906218155) (lf 15906218155)) (lf 128106595131529) (lf 136904835670185)) (node (node (lf 119307817394313) (lf 3424615) (lf 119307817394313) (lf 119307817394313)) (lf 33538930286613) (lf 16040714443) (lf 7584211047)) (node (node (lf 14966579355) (lf 12483338298) (lf 14966579355) (lf 14966579355)) (lf 68723570810925) (lf 136903761928345) (lf 208915598770236))) (node (node (node (lf 1286289) (lf 3359011) (lf 1286289) (lf 1286289)) (node (lf 31339370061863) (lf 16107315312) (lf 31339370061863) (lf 31339370061863)) (lf 117111747322053) (lf 1603336999258325028)) (node (node (lf 99516071190675) (lf 3424585) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 138550948364346) (lf 7449468967) (lf 7449468967)) (lf 129206509478091) (lf 13355938164705535475754)) (node (node (lf 102814874558611) (lf 3342703) (lf 102814874558611) (lf 102814874558611)) (lf 34638441930803) (lf 132505178595529) (lf 132507192058031)) (node (node (lf 2617548835) (lf 16107217008) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 14967070875) (lf 16980582641)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1572999) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 864796144299262110) (lf 121510733455565)) (node (node (lf 1433745) (lf 3457325) (lf 1433745) (lf 1433745)) (node (lf 32438613270563) (lf 100066832859176) (lf 32438613270563) (lf 32438613270563)) (lf 15503794375) (lf 131407277777095)) (node (node (lf 100615582834835) (lf 3391829) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751783081) (lf 126458065109076) (lf 106114751783081) (lf 106114751783081)) (lf 14027432139) (lf 68727060930605)) (node (node (lf 10805813403) (lf 3506553) (lf 10805813403) (lf 10805813403)) (lf 66524279136297) (lf 1531274456545656852) (lf 16175177937))) (node (node (node (lf 1220741) (lf 3260687) (lf 1220741) (lf 1220741)) (node (lf 30239321546787) (lf 16644104312) (lf 30239321546787) (lf 30239321546787)) (lf 5033746499) (lf 14967070879)) (node (node (lf 1450129) (lf 3522871) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 116560312827956) (lf 3020251173) (lf 3020251173)) (lf 1477224663142137864) (lf 136904835915977)) (node (node (lf 10330320810210796666888) (lf 3490145) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3691405331) (lf 128658296356966) (lf 3691405331) (lf 3691405331)) (lf 5302214727) (lf 139104127590605)) (node (node (lf 2080595991) (lf 1187845) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051482) (lf 14497136790) (lf 16712016089))) (node (node (node (lf 79791760605864921497911300) (lf 3473689) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 13422960712) (lf 127005875314855) (lf 127005875314855)) (lf 55530505183301) (lf 6913024067)) (node (node (lf 29138736029715) (lf 3547567) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 131953610063926) (lf 15906218149) (lf 15906218149)) (lf 8560262138234951729288) (lf 9150634525732254580904)) (node (node (lf 972861642219094152) (lf 3391851) (lf 972861642219094152) (lf 972861642219094152)) (lf 11363464596172608782356) (lf 8781650092566125297862) (lf 7584210991)) (node (node (lf 8191210140627843104918) (lf 13422862408) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658900734477227950108) (lf 52233044189211) (lf 2072813))) (node (node (node (lf 1417349) (lf 3195173) (lf 1417349) (lf 1417349)) (node (lf 10920724719606218145828) (lf 16912621692) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 7822338331541218279556) (lf 130307766132901)) (node (node (lf 117110136283283) (lf 3162443) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 15302393956) (lf 12819243183) (lf 12819243183)) (lf 129206509461699) (lf 15906726091)) (node (node (lf 120409073901723) (lf 3457393) (lf 120409073901723) (lf 120409073901723)) (lf 34638307581975) (lf 1080978823225868432) (lf 1080995317913796782)) (node (node (lf 2886000675) (lf 16912523388) (lf 2886000675) (lf 2886000675)) (lf 9298010295745849426076) (lf 6241869901) (lf 16913465584)))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 14228185172) (lf 125905424130211) (lf 125905424130211)) (lf 12953575613) (lf 139103053717661)) (node (node (lf 1695879) (lf 3309873) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 116559507521576) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15503843527) (lf 130857454854342)) (node (node (lf 12282175639) (lf 3539285) (lf 12282175639) (lf 12282175639)) (node (lf 132503030833321) (lf 138552693194836) (lf 132503030833321) (lf 132503030833321)) (lf 14027432133) (lf 110016824881924623630434348)) (node (node (lf 10805813397) (lf 3375485) (lf 10805813397) (lf 10805813397)) (lf 66524279119897) (lf 121510330671253) (lf 16175145137))) (node (node (node (lf 73735) (lf 3522835) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 10201735192) (lf 56628540153895) (lf 56628540153895)) (lf 13356277955) (lf 6376005665)) (node (node (lf 1812111379) (lf 3391803) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 128654940913716) (lf 4094042157) (lf 4094042157)) (lf 119311039013063) (lf 132506789388489)) (node (node (lf 10330428900450345582600) (lf 3375461) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482805) (lf 131957099724906) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 8855504637150434525356)) (node (node (lf 6375596055) (lf 10201636888) (lf 6375596055) (lf 6375596055)) (lf 12819325083) (lf 16711885013) (lf 2072763))) (node (node (node (lf 7379454313395251101828) (lf 3195163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875364007) (lf 14630920282) (lf 127005875364007) (lf 127005875364007)) (lf 97926681079912863791333380) (lf 106993846205060452603936802)) (node (node (lf 29139004497941) (lf 3342661) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 109963645616186) (lf 3288719403) (lf 3288719403)) (lf 58829040083011) (lf 61030211084387)) (node (node (lf 50031738724379) (lf 3195245) (lf 50031738724379) (lf 50031738724379)) (lf 103915996881045) (lf 7583965263) (lf 7449960495)) (node (node (lf 10625473221738958618640) (lf 14630821978) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115557187741) (lf 12765570287955624935450) (lf 16980484285))) (node (node (node (lf 1679533) (lf 3227943) (lf 1679533) (lf 1679533)) (node (lf 10920724719606218129416) (lf 102264782405656) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8412670172896167501956) (lf 129757943210148)) (node (node (lf 117110136348821) (lf 3342667) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 16644571256) (lf 16040452267) (lf 16040452267)) (lf 1679437) (lf 62129722712165)) (node (node (lf 1286173) (lf 3359091) (lf 1286173) (lf 1286173)) (lf 11437260579666835849238) (lf 6107586627) (lf 62129856946257)) (node (node (lf 11208532131) (lf 1187975) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 68725718605909) (lf 3162371))))) (node (node (node (node (node (lf 155655) (lf 3260675) (lf 155655) (lf 155655)) (node (lf 29139809902627) (lf 12080021511) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405495) (lf 8389369941)) (node (node (lf 253959) (lf 3506473) (lf 253959) (lf 253959)) (node (lf 792726454291169416) (lf 125354526933016) (lf 792726454291169416) (lf 792726454291169416)) (lf 12027628456416746422278) (lf 61029808365607)) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 126457259802696) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 59930565189677)) (node (node (lf 2214830101) (lf 3539315) (lf 2214830101) (lf 2214830101)) (lf 12282282134) (lf 51132995624981) (lf 13577312605488510795824))) (node (node (node (lf 873787397950718084) (lf 3244301) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 15435874311) (lf 125905692598437) (lf 125905692598437)) (lf 12953460897) (lf 1826911)) (node (node (lf 1187857) (lf 3473717) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 131952670539816) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453641) (lf 132506789404901)) (node (node (lf 6715326495144419672198) (lf 3178845) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855301943827497320592) (lf 136354072559706) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906611405) (lf 130307900350669)) (node (node (lf 14832607389) (lf 3506557) (lf 14832607389) (lf 14832607389)) (lf 34638710399027) (lf 990910679573102740) (lf 203416228479026))) (node (node (node (lf 1237127) (lf 3162391) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 12214255633) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 42336097181763) (lf 193520355377184)) (node (node (lf 5570256915) (lf 3277117) (lf 5570256915) (lf 5570256915)) (node (lf 90673421238059478307651620) (lf 12886392886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119311039013061) (lf 136905372803273)) (node (node (lf 119307280507017) (lf 3539301) (lf 119307280507017) (lf 119307280507017)) (node (lf 33538661834773) (lf 138555109113976) (lf 33538661834773) (lf 33538661834773)) (lf 16040730831) (lf 7584211051)) (node (node (lf 14966595743) (lf 12214255621) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 136903762026697) (lf 2072701))) (node (node (node (lf 630813) (lf 3211553) (lf 630813) (lf 630813)) (node (lf 8486322024707295297670) (lf 15704342545) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111747289283) (lf 59930162274341)) (node (node (lf 83418980732527781374738436) (lf 3342663) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 128655343566906) (lf 4228243499) (lf 4228243499)) (lf 12175328519692063694914) (lf 61030076801099)) (node (node (lf 87421711769747) (lf 3211631) (lf 87421711769747) (lf 87421711769747)) (lf 103366241058964) (lf 101553901283135817486237712) (lf 132507192090831)) (node (node (lf 864779649745649808) (lf 15704342533) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557138589) (lf 14832853195) (lf 770110)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 12482723847) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372703) (lf 68725718556749)) (node (node (lf 647199) (lf 3244331) (lf 647199) (lf 647199)) (node (lf 1044931881915957384) (lf 136349643374616) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 127007083520195) (lf 1612345298024710182)) (node (node (lf 10256632912558071889926) (lf 3277139) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11216124826914795126800) (lf 138551887888456) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7315497029) (lf 62129722662989)) (node (node (lf 6241361941) (lf 3424633) (lf 6241361941) (lf 6241361941)) (lf 31339772813337) (lf 1531274456545771540) (lf 16175194345))) (node (node (node (lf 303109) (lf 3162383) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 16107044871) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5033730115) (lf 6376087631)) (node (node (lf 663569) (lf 3408183) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 102266661453876) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101424440460528091144) (lf 136905372803303)) (node (node (lf 31338296188951) (lf 3408225) (lf 31338296188951) (lf 31338296188951)) (node (lf 3557187603) (lf 131956697071716) (lf 3557187603) (lf 3557187603)) (lf 5436465223) (lf 132507057823917)) (node (node (lf 2214846487) (lf 1105925) (lf 2214846487) (lf 2214846487)) (lf 34638576115755) (lf 14966907031) (lf 25233924152))) (node (node (node (lf 40134926082057) (lf 3375385) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 1572881) (lf 127004935774371) (lf 127004935774371)) (lf 55530505150531) (lf 6778806339)) (node (node (lf 10403111059) (lf 3277119) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 125356540198966) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769540) (lf 9150666052579048063176)) (node (node (lf 720660063086346376) (lf 3457383) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339638464533) (lf 14966972615) (lf 62129856897103)) (node (node (lf 12819095703) (lf 1572869) (lf 12819095703) (lf 12819095703)) (lf 68723570810909) (lf 1117012018828214424) (lf 208915598639164))) (node (node (node (lf 1417361) (lf 3457315) (lf 1417361) (lf 1417361)) (node (lf 31339370061861) (lf 16643981329) (lf 31339370061861) (lf 31339370061861)) (lf 125907840344261) (lf 13134568224772871192612)) (node (node (lf 117108257235091) (lf 3457353) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 13423345736) (lf 7449600047) (lf 7449600047)) (lf 120410282221763) (lf 13355938164705535279146)) (node (node (lf 120407060603027) (lf 3375473) (lf 120407060603027) (lf 120407060603027)) (lf 34638441930791) (lf 132505178579145) (lf 131407411994831)) (node (node (lf 2885984291) (lf 16643981317) (lf 2885984291) (lf 2885984291)) (lf 139100905971885) (lf 999920078253801626) (lf 16980582593)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 13422362631) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 860289795624386718) (lf 139103053766869)) (node (node (lf 1695889) (lf 3178801) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 102265856147496) (lf 58827831877675) (lf 58827831877675)) (lf 13893165251) (lf 131407277777063)) (node (node (lf 10268893331) (lf 3424597) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849705) (lf 128657088397396) (lf 132503030849705) (lf 132503030849705)) (lf 13758980293) (lf 68726792429645)) (node (node (lf 10537361557) (lf 3539321) (lf 10537361557) (lf 10537361557)) (lf 66524279136281) (lf 121510599237829) (lf 16175177905))) (node (node (node (lf 1351813) (lf 3293455) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 16912449543) (lf 56627600613411) (lf 56627600613411)) (lf 5570617411) (lf 122610177917086)) (node (node (lf 1712273) (lf 3178809) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 119858847760436) (lf 4094009387) (lf 4094009387)) (lf 114912455614661) (lf 136904835915945)) (node (node (lf 10330428900450345598996) (lf 3514795) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959840803) (lf 131956831289446) (lf 3959840803) (lf 3959840803)) (lf 6375989323) (lf 139104127590573)) (node (node (lf 4228112411) (lf 1089553) (lf 4228112411) (lf 4228112411)) (lf 11584825526706189451290) (lf 122060287819926) (lf 16712007896))) (node (node (node (lf 110512261243017) (lf 3490073) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360931) (lf 14227767313) (lf 100617059360931) (lf 100617059360931)) (lf 55531042054213) (lf 6913024035)) (node (node (lf 46730922074131) (lf 3178821) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 136351656640566) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443769480) (lf 9150666052579047833768)) (node (node (lf 972865490711134344) (lf 3441003) (lf 972865490711134344) (lf 972865490711134344)) (lf 11363446580124630417428) (lf 1712209) (lf 7449960551)) (node (node (lf 1318945) (lf 14227767301) (lf 1318945) (lf 1318945)) (lf 11658900734477227884572) (lf 51133398278171) (lf 2072797))) (node (node (node (lf 1679493) (lf 3227941) (lf 1679493) (lf 1679493)) (node (lf 10920688686960707141640) (lf 92369177608216) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8412634141899923931268) (lf 128108474179749)) (node (node (lf 99516339658901) (lf 3195211) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 15436611686) (lf 16040468655) (lf 16040468655)) (lf 981897982156300482) (lf 15906726059)) (node (node (lf 837756402579759250) (lf 3482023) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579666835947558) (lf 6107603027) (lf 1080995317913600174)) (node (node (lf 3422871587) (lf 139271) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 8389369947) (lf 16913465536)))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 14630469639) (lf 99517413499043) (lf 99517413499043)) (lf 12953575601) (lf 1135028616763703500)) (node (node (lf 1433759) (lf 3195187) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 119858042454056) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8486430125394151096454) (lf 130857454854310)) (node (node (lf 100615985488019) (lf 3359067) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607917) (lf 125358956118106) (lf 132504104607917) (lf 132504104607917)) (lf 14832771277) (lf 132507057873125)) (node (node (lf 12684894365) (lf 3391869) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 120960776315076) (lf 8892402629997261095088))) (node (node (node (lf 188423) (lf 3178773) (lf 188423) (lf 188423)) (node (lf 56628003266595) (lf 11274616849) (lf 56628003266595) (lf 56628003266595)) (lf 13624713411) (lf 6241787937)) (node (node (lf 3422724115) (lf 3440955) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 131953475846196) (lf 7315267629) (lf 7315267629)) (lf 114912455614601) (lf 132506789388457)) (node (node (lf 88520954929301) (lf 3391845) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286643) (lf 136355146301546) (lf 33538930286643) (lf 33538930286643)) (lf 7449862223) (lf 9298240007368015970476)) (node (node (lf 6375858207) (lf 11274616837) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 14564368537) (lf 1925339))) (node (node (node (lf 237585) (lf 3244315) (lf 237585) (lf 237585)) (node (lf 6715398561535624495238) (lf 15301640209) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926681115943859833552900) (lf 1876069)) (node (node (lf 46731190542357) (lf 3162439) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 116560715481146) (lf 3288719399) (lf 3288719399)) (lf 58829979623499) (lf 61030211084363)) (node (node (lf 50031738740763) (lf 3244397) (lf 50031738740763) (lf 50031738740763)) (lf 103366241058964) (lf 5436448841) (lf 7449927759)) (node (node (lf 106113677910173) (lf 15301640197) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472891) (lf 12765561280206010400794) (lf 16980353213))) (node (node (node (lf 918828892453732484) (lf 3309863) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 92919941079177) (lf 12886147096) (lf 92919941079177) (lf 92919941079177)) (lf 1630279) (lf 127558718357668)) (node (node (lf 6641530511650192507012) (lf 3457357) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 16913006716) (lf 12819226791) (lf 12819226791)) (lf 5436448843) (lf 68727060930667)) (node (node (lf 2214830107) (lf 3391859) (lf 2214830107) (lf 2214830107)) (lf 11437260579116744491030) (lf 6107586579) (lf 62129856716849)) (node (node (lf 11476967587) (lf 10200743943) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 51133398294557) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2458864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x271c083838507ee00b401587af131a264c4ca8811102a205c48a88ef10ae1f9c41c813c8a6714c42994885825e27bc083888513e60e5c3d7802d005626344c989951022205440b891511de215c09e88390fce0fec3de89ca986f00c40168c3698830f641b048859386273c015802d025e27bc1cb87af132a205c42b813d03ae264c40a88ef110a263440889150f8e041c01787f510721f9c1fb837507f6272c1ec8c4118ff0c842144839806200b401586270c7a18ec2ca89d70b6616e42dd847f18fd203e048880f107132b61e383b4995715943234ca1929226ac4744c2787ee1f9a097c107194204bc61385bd0b82275c4e989cf18df00c401687ef0fe627cc4f586070aca31bc2ca4ca9922a26844974c27806200b44e787ef0fe627cc4f58c2713ae181c2ca8915102224bc60a8642984f273c018802b174e16d431387b708fe309c4e985650962191c653cc6d11d9309e35a86cd137e0e4c1cc89c7184e270a628c7a50b2131264758881006200bc0158c5104f212d44df85651891328e21e849e9943041c018802d0056328c2de85c113ae274c4e787ef0fe627cc65089ea9947328c1fb8107006200bc016802b139e1fbc3f989f313d62f444eb86070b2a245448b88111026214444089a3027a1f3c3e581d707821c344ef87b708521b0c183827d137d2f463f989eb0fde27cc4da89af006200ac5d385b50c4e11fc2a78ca713a6159425688ed102624c432085f10bee167c4ed843d0c6a127c0528ca9138e09745e84ca987f61f0c4e54ca7974e16d4313849518ee278a652c75f0fc5328e0838031005a00ac4e787ef0fe627cc4f58c5b0b7a17044eb89d31943181c2b28595122a2044475892f095a190423f86270b71316e018802d005632844e9856518b6275c3038595122a2044475892f095a190423f86270b6d3286018802d18b6275c3038595122e204c4d187cb0e1a277c64fc6c10f6d2f9e5f389d2993b189c3234c9b99023252444c72d00fd206640c888899331c7c3cf48839322220a64bcc910f9d3256018802f17b1324e11982788e6711c433d47318e621cca648cb571149323e5ab8916991b1d34645c64b0d153226325868e990f192c3a6868c990b101c1c24c8384aa1a7a640cc63110131fe25689d298fb125434e4c7b8ec21f9263cc62918ef1d343f14c75805e00b4015813d06b631ce633885098e30bfc0524c6f922e1924636c8131261246e48d87cf102e269a635c62b0c8e14ce29987e298d300bc01586cd1881319e4d088a298a300c40158c51096a15944f54c6591d6318e4d0893e8e671ccc03f4c618f5e04f462fc99518bb24dc42b4c5b974e316631387e68d271d5c3494c5788da167a62ac7ad18a7204c4c7485b9332216a628c6af0d92278c11e89be989f1b343db4c4d8fce14fc3f24c4b81220594418885d933621725e2cbc50969312636489ea988f13a42214c458fc60bbc2024c438ea61f8a620c279137d30fe4c98b8b0d1930f6239807e987720544424c3988ce167a39bc73700fd30de3038594986b07fc1554c3390ba266c4244c318c4e1f8a617c98d185b26844cf4c2b8b7a1eda614c8a31022220413c4c27935e0e1c1c282ff04c230960fe8c23883a0d825ddc031005a2eea610c5bd183f1aa43db4c1d96d2228260dc93f0d1a3066408894a982f18a43f34c158c4e16ca609c255070d2f065e0827897ab2f544424c118c6a16e25e7cbcf1159303e3a1869e981b2edc1a94c0b84660e1a455c81911553026190828e980f2044602c98d0f5d0fae1f5807e98071ec44c689a111460d5a600c59117ff205c48d4bfd8cda2fee2c88bf9928625dc48c4bf786ae2fd648d893711512fce4d0891497e32e144534bef8e9a1f925f6c3d917d12fae4ef8be984520d825f3c56509692f963458be39762262a5f0cb910f612f7e4c7899112e52f762fb87ce97b712143454bd98c9619b25ebc8ef17ab25dc4c9487d931221f25e9c3b31177206c45d4bd1936a26bc1c4840f081a02925e7c81b13161eca5e6c32b179700bc0168356979312545dc4bc1978222125e3c47109b12f16478888697871d4c3f248f1902e23c25e0c815177f264c3d94bbd892a1a8a471c98911c52eee2bb8590977316ec2da4bb78f622e3e5c788a2976b00c401584b10a5e12d2448c96911212ece19583c706a52ec64d58948975f115c3364bad8c9619aa5d5c4730b360d9c1f38ba987ca01fa5d3c5bd0b652e9616e829c974723d44cc88d6974319fc33e85250e5e01fa5cfc67f0cfa149423a4b958aa22e525cec64d0dfa1bb25cdc24f0d6e1a8a5ccc76b01492e5e32687030dd5254e4d58952972b0c0c0524b938c9a1bca5c8c93f171f26844c64b8d91662e2e4bb894e9713034c2c74b8781a60d5a5c2c81512852e0e22b858c970308f41bb4b7f9022228c1aa4b7d8d0219ec361822c96df004c1098b6e96f7170c2da4b7990622dde0358803900620925bac7450d192dce3fe801296e3004c5b7c06b0ffa26644114b6d8f620ddc5b5c98b16d326ac4564b67905e26644804b6587f61f925b1c4950b612d86279844296bf09041218b5d80260244400899b10612d6e418809096b31f2c5abc81313452d5608e85b496a709543514b5181ea168a5a7c21b06c92d3607d85a296972d245638b4b072a08a454c4b4b86c22d2656383911561) (q (ReplayFast.packedGroup 6 0x365c3114d939b26354a6ccc091106a25a443581dc9b2f18a43ef8a51016a02cc3f383f70851365649886489b2731b43d94935926e24d26c8c09313fa03ec07a81269b1b1bfc3e54811902236326c7c10706f136364cf87ca9b1702cc05885cb1aed325e64b83529b130f1c3e74d87820e03426c2c3c10f9d360e11e837a9b031eb43868cea9aff2ec44ce496f935625ba6bec3f71af70f042144d79816602c41c88397148a28f42df8d7781f605626bacceb0f5935ce04b80930bca18da6b8c407149935be32187cf1adb30b44974d6b8e8a194c3454d6781a6359a6b4c139020e16d265cc11d1971359e22285a29acb08445d64d638b8a28f26b0c7430fc5357e6a98d5d98da1eaa6adc0b70162125435a85c109ad35662e087b69aaf03841ab4d55847a1a326a9c5650c81306611e87a70d1a30644bf48b1932222c24a6c9911299354605980b11a91353e0708d4d99be1ec26a5c0b301620e7451e8d49823a055a6a3c06d13720474091810098db31b44c74d4584220d6a6a1c21117b135061cf87b09a7f1d0c3cf4c1d983a0de269ec0b50162334a69dccb7175d34e65368d378fe6294269ac5650e8e1e02699c1d90c8d34c63268d2f996e19aa696c7b3172219aa695c25b0d4934a612d86a29a4f1d1c3f14d258c9a19aa3fec7fd14d9348e3f78a509a431d5c3454d1d9346204e40989410cd507c60f88a509963323c3e841f194d207c44088cb114e225c468e8d1f8fe629b268ec6fd0e8e1e042b285c114a9346e198837896af2d5c4a04d198aca1e0268bc5650f15345605a80b1052132c665881f08e9302d405887489a2717c42d24d1188aa19a2687c7031a1b181c3e54d0b8fe229b2683c7030f9907c60f88a41042229144cf820514d2341c53a870316f134262bc857b16e12dae5b583789a0f07c45208211148a08141b083e914a13416326870508b219a2427c8ad1356213a681c0d306c933ee4fc89b5014e035c06f8b7096f31f3449fc3c106c107c610280b5016233ec53281f114e21adc14841f183e229a4528893f0e9629b43268b790cd133863a1869c96f31c0c40dc7f114e91d2e32686fd0cd11d0637e8a6c83e333ec532820514d202d4058874114da07c4524874984aa0a1a0f8c667088a2994134893f0f56263c409897303e21d2c52a85650e921e2a400c99b10011d2e05b80b10d721254269474985761eac4c7881312e6199c32689f9014e33942b28a590f0216fc3a4874b147a042c3ffc091105e1ffc44b830c83e31eac4c7881312e6262c40d88ad0cce29941348955127e081432689f9136a02d40588b7905221ae452a8ce50aca29643c585bf057628f41cb837b065207c25bcc205016a02c4680480b96f202423a0c20519f6299405a80b10d660a2c12a8a490e821ff63f88a508e8329a4333899f12aa193432f89b5016e02d4053807100de29d43a087cb0f9a18343cf850d05821d0c03586ed0fca2d9441581ef05ce0a74405889283e307c41988335042a21cc3ff87fd1116004c21786eb19c21bc2680c233050d33fe194837899f7081467d8a6899fb1bcc376850509c533ee32680b501620a1c14882330f6a29c43d5898b1036252467cc7570d1933de06e835499eb208c0354cf387222922678c0b501660e442148407149133be3e78ced985e1eba675cb59131d33a6070858e99cf0e7c5204ce588ae19a2671c39d0f5d3386174829c96e71ffc5b94cdf932a2ffc2c74cdd81c20d5266dc7e50fce14fc3168cd981221d8c41b892b12d52dee08e8b7a97331ac45cc869c91eb266447a4cd7887e145c23d4cd583fa0d92669c255051d0fae1f683ea99a3148428e867a999f1db412c869e928712744a14ccd8a4611d2665c49b19961a742dc876d0ed604940524ccb804a126c34e86a30eda097a664c52308f5331e1cc8cc5809e04f2661c7bb198318a45934cbf8b6612f42dc4cbd87d20d8a65dc4930d39301e60388a2997316fc2da4b998eda2e6265bcb910f5532d6125828c996709341c349158b222454658c811195f26343d54c9b98a61eaa637c97711dd316e24c8c1b8d4a2f9e3a187e497a312442db49438ed61a7240ac2330d490e8612d838686eb279c38189de86e32fcc4c6410f884a0d8a000c37513de00040838031005e00b40158c5b139e1fbc3f989f313d6043c4e38c8513960cac1e383591146229c408881511d6250c6378be6821f0e3460d89be800327bc1ba89c318b604bc00089ad139e0dc408783a1108e266445b43718fe627ac3da812f1376041c4da89af00520dc460d8bd10d6a326a637c6c10d6a233a62dc12f137631262e287b6980f2684440437586ea27ba5e8c9d300ba055c0aa81d701f631bc4eb4375825e26ec2e287b7020e273c3f787f313e627ac62d83f717a20e144eb89c7186e0dd448a8c07102231244e94c1b8d861adc65789df13c60dd4325874d18363252634cbb11279301e36086b5180e31a2467c8cf13c532be35b8c9b97de278a603c9e31936277a467cc9513bd22160488405106a25a4467481784521afc33e412f820e04bc4f78817110a271c4e7839d180e228c5e68c851395221609789ef073a20e6017802d0652300a40bc12f13de22144e389cf020e270c1c28387102e0e7c4df82551072278a5f5c71f0cf920e620e87ab131a204449f8c9517d5205e09789ef110a) (ReplayFast.packedGroup 6 0x209446c881d1d021bec7438b130d7e1e7c2ab86470c921f8430587c91d120de41aa812d00a13a2625984b5085a117a743c7170e3201aa742c60d1d070f3c3e74e818f9a1f2c1e783cd0c1601aa73fc2ef05da0dda73ec4031cf718b43f34e2797da2c4c71387031c5539e606e83cf06a938f60c783549c7338f471c482b80d624ac4154e3d8ef639a471e4e778f4219a273ac7831ce7326c4b94e718df61a02737c6ff0f9939b62fb8b1092eb25d44bb89329cd711fc2d84e259c4a1e02734c7f316321f0c3e08b11162e399e3148d269ccb041c1bd4e278f9617dc7134e638e8e38aa400c801002539862fb8d8c90070c3403588031131397e6d78e269cbb01ac22d882711b7262446d4e5b85c20b7c1bb4e598782395e06983549cab266c46c4d01840a3402729c057029d39463868e329c9f11fc34e4e4d8bee1f2a71fc9a1133e1f32714c5cd0f6d2e664a78acb1c8a2c5424a86b917322fb46ac86a30d3a2ad458d82330e860ca41c887ad131626ac456837b020e30c42dc4b9997320c847228b151c9e38fa5cccb131c8a2c5435c894f1596287452c8e4d150639446ac8b1b072e1ef43d68b1d131a26844cf8e4916322e641e084251a0e38a43b28b16973312542148b99038e16e2728ca59143a391458a8e4d1506253c56586b9092a393c58d83970f7a1eb458e898d1342267c7248b191ca238a421487650782341c58b4e5183862e62727c6b91ab1393635c84950b86015c14784d704a616d42d8811b0a8a0292725c2410cae1a32724c77b0fe9391e28d873e9c8b1f0c3e08b11162e390e3148e418eae1f8a5b3c56716ce024271fc7bd0fe938f63e387f49c77189c2d84e398f7a2c7271bc1c1032a079271acbe30f5538ce1e087cc92df1c343e6494f870608cc12a8b15129e2c6c7188b010fe61fbc58c8b1d0e9a1f0458b86531c121a344a4c96f129138c63668d589c5b125c2d8494f8f56264c4bb894f070608cc12a8b151c5a1a343298e2a9c5f13d42214e2d8706095458a87571c571f0458b4e2994b2276421487f107820f741ed8b1d0f9a01fc37d856f0f3d389e3e18b109c4b1f34711cc2d12e13886237867a9c3f0f6421448898df61e2a39dc72f11111ce639c807d0e75237e4cc88de9c3b19ac338864f08b5386e12a83829c330cc41fd83b49c2f2d945634e1584b60e2a39ec07b00f21cf2709c1cf03a62e9a6edc9a3126218346ed87ce9c2315443cf4e0f877e1f0417e82aa9c1b187430d807e9c1710741c14e098aca1d1437f87809c0f1eb45f1868e9c0b0d941b081a30201380e207811907092e7e5cf80390cfd25fe4bf87a69c03087433e4c6598ca12c2638c04918e137fe01a80390b452e0e2bb8b829bfb1aec3414c7398e60d526fdc32b06522b126fcc5bd0b4137de1088ded1ac937d651a80a49be7073c2dc4df18c96193459a4def933220ba6f6cbf106a537ae21f84f898d31a2c63486689bd300d401c85a49bcf1ac46dd4965933225926f2c32b06a5378e2c68bf90cd937865c683769bbf1c0c3e54dd78df61f2a6eac2330d1d2d66334894196b2250264cc0b7016a1d9464c4bc78b8e2f1a6e1c70d1b85245e4c889169b87115c6cbc58d1af32d6448b4d378f0220444b84d1d9a3a1f2a476c9911281214e4c888528ffb1ff45388d231b2e1ff453888ed1492377c69b87e514da1d1c6e24d738f4a163a476ca750ffa29c46b9806d00e217c431285bd174e16c452885bd0fe629b43db8d51147a11fc4768a6d08fe29946da8a61178e1b0c6bc4db58e1a32346bf87ca9af329b46da86d299cf194c6e248ed9ab61aa435b8a5514c229042b2870d009e1f2c25989a310af264447647fd8ffa215c3d54cdb8b762d8a42bc85719b629d46e18a6d1b2e01b403885f10c4a26344d0899f0f9e0f043e586fb016e02d40598a5108520fdc20387e5149a1d0c6c4879f148a35e41b18a6501f61acc6738a3c90af1ebc53a85f1131a26844cf87cf07821ea46cb806d00e218943fb885714ca35e605a80b308520fdc6ea48578be226344d0899f0f9e0f043e586fb132a24dc42b8dc314da35cc05b80b5016635e45268d89148a10a41b183f701a6166407d87e50b662d8c51e8743020e295409c879f009e1acc5204d798f86365a66dca4914ea35e46eb8dc30f5e365c2f8898d131626844d5899f115a1f2c6ee86fb0d0a29b44fc80b7016a029c1fd833116ca0ddc3a182ed0f3e336c353870314c1363e1fb8d8e9baf29246cb8dd71bbf0fec6eec7c31499376e0c486429bb3194c3ab8d549af301b40388d790c49375e5328d971bab1f943ab8dc4916b235445a47fd9b861ff26e9c1070b7137463d487f49b9f08a41434dcd8046126c09385b89b97192c3868ce49b931c343e54dc788ae16526e1cdc314ea365c2f887ab131a26844cf8d8d1b8b1efc5344dc38f76365a6e0c3f70fc936fe6c785b29b7b1c346d04dbb816e02d437d87030f3e1d945344db9849e1a7a6dbc7c114d1352e6bc8d4b149136d604a809313fa025c532849f0e9a008c01281270f6e1b0c3f282611b670fdc1c14db18d521a7a5e3c6c1016e02c45e34daf8c521f8a6d6c97712e936ae2b284aa86e31eac1b8858c9b531aac3994da784523696356867e9b471bf46924833906602426d0cceb0f55367e6c68d9d985e1eaa6cdc6a70cf5365e52e806d00e2))) (q (q (ReplayFast.packedGroup 6 0x131c265879e9d5730bc6834ea981fa3a9e1f383629d4b3a9454a839f14f53a961cb839514ed3a8e5698703159d3a861cf804f04f93a7e0e381e49d3b1cec03f84730d013a6e17e830104053a6612c86a49d2f2b5c5168aea9d2b1af433d4e938d621a72748c54f0a96110a747c04b008e16d2746ca8d151238245404cf98ca633e2745c5f716453a067408ada9d0f0fec5634e81945a2b1a734ca2d1cc72b546938ad29cbf1d143754e459be228e63818668946b25a44958a318c9a19a2504ca09167a1c0c5974a2d87f61f9a514c565009e12ca3bcc5530c6e027c0e887790d2a16d2512c037006a0d92510c46d09a1287623184d080bb02c402e4a198b461684291862303420564266805c94131bfc3868b2c930f261c50487ca942b2844311859e9423168c0d2859e941b048c1c24a098f9a0f1c2fb8ab6935f00844d74a059b121f2c3868ab894030f1c38689b913fb32443e649fb80f605da4eec04b00921a924c4c1ff131126e61088bb2935f03d44d5c36506c60b4c11749a188ee167a4c3c9870f95266e2e389998d6a1eda4c8c5c7193d2626164822c930f17dc5704985841e2eb2013c9ed004d260e4ec8984930327444c1497f939226024bec9f512fd25de4f8897c92d327a44bb495d93aa25a249dc9c512b924e64de893a926f279449c492b93c224da492c9c1125524864e68924923f277449049119372247a469c9b7122101160198044807726c401d40a58052234a02ec03300b90166019805880b700cc02d40538152014a028c0a900a10156054805480a700f40294051807a014202ac03d00a9007e00f80a4803b0074052401b80360292013ca31004d261650e8026930728540134981941a009a4bfca39004d25f651a802692ef28b401349699432009a4aeca09004d24ee5008026927328a40134937944a009a495ca05004d2496508802692432884013491f93fa009a488c9fb004d026e04d802681330264013404b8096009a024c049004d01160228026807700ec01348d3935e009a04ec09d004d011e023802680d7234c035401391a6004a048c92b01212026495880891f724ac47d482992d220a2406c9691019201e4b4880691cb25a4472483b931220ea402c989100921de4c488769097262442548439312210a410c989104119764cd865c90db266c436433b93360cea487c99b12b923de4cd88f6911b266c4464875933621d2420c99b1081218e4cc886291972664465488b9332222a423c999108d227e4c8889e921b26844bf40c993420322485c9a1124122f64d088bc912b26ac44a4835935620d246ac9ab123d20de46a8836905b235441648c391aa230a42cc8d510b1064e49b8192921324dc492451392ee144a163c977058d07ee4bb81fa8f4f261c3d348ff930a1e9a44fc9810f4d22564be87a690e3260c3d3465d92721972437c93b0cb91606487858090db242c2c048639212160241ec9110b0120ee48685808a2723fc289433b913e0cea163c895058d07ee43781fa906f21c40fd483590da07ea0c9c8630325032641d80c8905b20f40644091906e0242414c835012101ae416806a904f209c035480d905201aa009c80d002520264048012900f201c0094805900a004a5d5c039175534763868d1c98d3192c6344ccb803e332a5afc04116bd353e1ce8d4e9b9b007c6e64e078c96381a349c6530d2520e61c88838821b00fc086430f815a0c3a188c0ad0621077605581dc81cf00b407340e9805a03a2186c0ad061908660178218842b00bc10a4217805e085a088c03f0221091e0208246848b0104122424980820922243c043090d1226021848888bb00c422e445b8062116a22fc03108bd014e015805280a300ac0284567815e159a02ac02b00a9039601680e49c7f1b046ac4d3d8b8a354264cc6a71931328e0258ca2999b00e46664cc98d6e34f25d2c0391991127e025849e88f300e423c405d808a01722bac0b70ae915c605b85708ae702dc2b940ff806a03fa080c0350201040e01a8102864b02d41924323816a0c8a02cc04500b107a605981e880b7011402d42b385662e920f2c0b303c92e560258b94824f011c09342658092099212fc04904bd11d601c8474820b00d40824327816a0c9a0f3c0b303cd098e024826284cf012413342618092098223dc03908f511de01c847688fb00e423e4231806e08c2117c037045d08b601b822c9c6f02cc71b4deb8a2e37aa66bc03919ad38e636187b69c4f1c9c33e4def80ae055a411c8231c4e37bc3598a59143a102c20489430149389e58c882307ee398c3f24def9c8a2c525ccc74d1b8125664bb8958933f10043f2498f80ae0562452c99111492556113867c906326844aa48259d0a1d6c048883113362094740870b0e1201aa4a7c465088523be237868291b31ebc71f898c915b035409b47238e421c8c03f48a39bde0242417c2cd0555208e72f894f159639a458d8e3916321fc458e8b9916021eac73e898b135622b44c9897711de26344d088a3133e0c8452b89d71436389c55a8329072239fc74288d903ae10a41e087cd0f9e0d541a9860b0c7e0b0c0358823105226644b4882f10d602440ee853d026212ca46cc7ab131a26844cf8e85131626ac4568329072239fc3a1898f132239f4498899312ee23bc451826914ae275c50d8c6b012220c4417899b1332) (ReplayFast.packedGroup 6 0x3e040ee8eba84e70cac3d7898d18ce0d5c07080db1df23db45e58995126a264c61d88bd0fca1f9c316862b1f323e2c4518b5b103a219444b8cf510ba3d240ee81650c920ee42af856303ea014c18782729f3b02a4056827c9f37115c2c687a1175d3e6617182ed04e93e5e174880a90df24342c8843310dd3e2e3d7898d17e63e2a7c9c7af0fce18ac31687e5131a319c7b688bd17e6081c017832b1f2622f45f9820d040e0844017832b0c0a3d2479d882b16b624343ae876105d221bc21983b306a216427c9cf891f2615e42c68f95886624327c9c807100a2184419816505d20ee27c2c20b0f5e26346338f6d117a0cac7c48f9306a23e127c9c7af131a2fcc6a68f918b2a3cd422c8cf49f1f228c5ad8cf51e9211642ca4f8d8f5e26346338f6d17e61f8c3f2862d0c560ff47c5c8a310662d6c67a8f49089a20147c4c57b01b63532226c579089a16327c3c32b146629bc7c388a116d222ec1bc8ec901860ed27c3c32b1eda0d5406d8a3314de3b247c388ae9d930de473f8ec902193e1e45e8f85876a312c1d94f83888a1a027c0c86510ce228c7a48f7f8a6619027beca491a7a28f27bdc4a30c8d3de622b86709eef1d3457b4f2f95ea3cbc35d874d15f53dd6597874716593dce57c874715f53dc63c1878106123ab27b7c5790cb2227a7b6c32b078a038c1aa486d8e863a8402782e304f22d6c1198b770d4a11542af847f095d04b600f801b009103265558b470c5618b4313839b0f5e26346338f4713162da44c98c6f187622f419580c90fc204b41e2826b86aa06041da412d8e86319c5558b47073627cc5398a37163a09ac1ab886d15b20de41bb8e7f017608cc11e8b5b167621045bb8cdb0d4a039c587847f025a3dc2436cc6706ae2c742e88f17152203547b38a73146e2c743ae8f6d16b6004432d886d121909ae3a18aab168e0e6c4f98a73146e081c7b78ad906ee39fc119823d04d62d6c59d8b7719b61a94587847f1ee3157c2594f6f95563d9c7b6cf1715220dac5398a370eae1d1c3ae8b3b1146024466d889710fe2c3c18782491ed7013c13d40c995562d1c58e839b0f5e26346338f47132a24d44c98b8b187620c445e85d113e629cc51b832b0fca2d941fe8ad916b6228c0488f17112e21fc54880c906a60d5410380d501ba3d6c4008b7709ba196448686eb086e1444380850b0d160c3c32482491e9f04c413d40c996ca2b6458e8f17152229cc51b87e507fa2d6c1fb8aab168e319c7a38831073627cc19583c507560ea45bb80c906ae03547b386f30cb23d3a064c32b06a23d9c5b28ad9106227cc4fa8a73146e1bcc3d086590ca63d3c59d80b90192041c2dc8e150936012a379c6ed0a0a1bca7b4c81504f13d6e42e888d053e0edc05e816492532c744f98a73146e17443ad8f5b16b6228c30c8b7710ca24a42d24f65955608147b28f678f7e2d027b2c74314e628dc69387570eb62d1459d88a30d4e225c34f830f046609d27b1c71f1ead24a658e844508e22c3c2af8929096a013c0ee4f618e8627d469387571eb62d1459d80f30d4e1a7c33f825b08d601227afc7290d013d7602784b49eb729d44fa8d270eae2d1459d8f598e763d5e353867c9e4f08443258d650ec23c9a76ec64d0eba3b727aac1dd0c893d4e1088bb71bc93d461088670925327cc53986430c8e142403589290c25312e1748c4a9dd302f47744f4f8cb620045ad83fd0eba1f927a6c7650d393d2e3a38b649e9318243028b769e8f0e6c77cc32b1df13d161ab8f438f4216243364f418bea2dda79fc74d16c93cf6219845c9e77081c1068d0897e32fc41ab4f398be615dc195839901c233a4489891d11aa22ac2ed83ab06a93cde1cc8bf781c22fdc6744f358af215ec5b94f338c0a3c12798cd5315193cbe57a86a915ed3cb63138107174d3cae2bf88049e5308443258d65194a3c9e3368b5b0a1e2dda78ccc6706ae034c48585a11e3217c43d085da9e4b1c7403589629e47013c41984b3096a238c790c42d09113c7e5318a2710153c761088f189e37128c3204f1998c6319c3368d6706ad3c5e2df8f15823a16ca789c6591e2315f44864f0f83ba1922786cb8b0656194c486857f0afa3c2c34687591066201414d820703f53c2e11d823716b93c262df859e9e0f17d4782c55f0c813c0e66d8bc918fa154c0e886369e030e6c3d74eff8cfe19ec16a822c9dfb33442b84efb823a0e1277cc3c3041a0d4a77bc27d04f607b4124415f8afe15f40af8b5c9deb2cf42b28b089dd71aa435d8eeb0aca2cda779cca90b193bc649a86409ddf2c5c6938b189ddb1114102867e9dd71aa43608b069dd30594073884310bd3b9e1fd83789dcb1aa434e4ee388d6110a770c5430ae13b7e18487889dbb19ac5ad870516ed3b6e1ff83fd10153b6642188269daf144467a4ed58aca12ca769c0af0156191a768ca5d003e006c00e891e9d9f117400988dc9d9b23e42724ecb8656243275ecebd02c53b2642588329d8f0774406886a9d8b1814761c4590b193b0643281dc9d7f15dc2f986410c8614cc414886b03ba05fc0c385db0b1e245c4914ebd90ba2d6a75dc64318d618144054eb995320e6c5584eb79d6e0e541cd8aac9d6f2a4c1c88a949d6b0cc41bb4eb38bee2c9a758c5450a9e135a757c9ef146629bc5a18a8f0c8619040ed81d91d5b158c2ae880a898f)) (q (ReplayFast.packedGroup 6 0x2ac054813aa05717446c485f11ffe1f9c6c483c70c4e18ec813902998ea3c5c4dd50279fd6406c812c7af146509ae74289a3133a229445d826aa0471f9c50d8a5713ae1744195901b203a30b454190218b8a305280fce85192239e280ec62b0c5a0cac1e3901b1346267445288bb06aa0ed41d987e501aa312a80dc62b0c5a0f1c6c487cd0c162f4c5bb882b16b625843f2832b078e1d74174875507661c6c45f88a513712f4e1958bd29db33b64073501994ae275c2e88b1b07361ebc7f5c32b078e26346168c67117a362474283b50fce182c3168feaa02f269c49a86429e0b182c7825015953a2a5453b90070fc6280c4df8a3f104a404e3df8aa4915b280c4df8a3f07fa0ffc19583c720261ebc4c68995185a319c45e8c5d1b123a143e68de506aa182c16180d5115a2ddc4068cf510561f8c5ad886111162584412875302ca1c6c1db820b053d404e50189bf147e0f1c3d7898d132a30b463389351b123a143e68de50c160b0c808cb7720062d6a807c757167140361068358a0171564323500983c2053a803c6271e2d401650b8991144513761fe83ff06560f1c31587e110662d6c4028b771eb6137438486590dd5400e3158f7f0a66182c7638646a0031b9414f412f805a00ac09781389f5b0ff41ff882916b6218480048ad87fa0fec1ff832b0c5618ec4148b5b18ea21844268b7705720edc0b28fad115940066c4860b078e1f3474283fd07fe0cac5bb8825041a0ae438c82bf076e0594063800d001e225432e868704e93fd65658fdf150512b64d18d890be20f1c1958bcb06aa3fe40698df9143504c625689a318a604c43d78a6e826312b44d188a5134e24d44ce88bb134a25646298857110604c272bc11d02a904c619583fb0f5e2b5c0988e7909033f4454741318f5e2c6c1e38de5040e0cac1aa8ef91796174409885f10c161202098c3fb15ae28cc1fe83ff06560f1c7bf8829012220cc5ad886b10fe22745bb8f5b0e12395c32187e31a4e07740988757061e092413d4e579466189c3f08f17151e0354402865909ba1baa256cd891d0a17c43058fff1cae229442b8c5309033ffc1958bcb1df20f1c1aa80d316ee26e41fe83ff0f5e2c6c5198b3116b616842d2844508e22c342ac900101aa013c7fa84810959400658d85bf151d3ffe19583c714de295c7a98a5f015202bc3d7898d1326319c637835501a6169422284711ff712d45294e578656395c7fd802d005604bc5e58ffd9152317409c4ffb9cae22fc6c4860b078e1f3474283fd07fe17441958ffb007e002401e8a330f5e26344ca8c6718ba3be47f5813b10560edc31d88930fc61b8414f4ffb8ba23fe44558997078e1f346c4860b1d0a0ff41ff87af1ff61f8c4128fee9ff70ff41ff862b16b62ddc3858fee9ff322fc6c4860b1d0a0ff41ff832b078e379477c8feb040e2ddc41583b716b6224c315829f104a1f8a72bcd890c163a1472b8a8f13fe26ec7f3c3fd07fe3f9a7fbc4710b3d3fd66f28ef91fe7081c5b84fe78f5e26346338ef916ee2d6c3158fe69caf0fec1fb8ff31cae3bec5054ff39df6271a7f8c46b0b3d3fae1958ef906aa203405e886102c9395e6c485f107f60cac1e38e5707fe0ff47428d890c163fac3f18fe7104a2ddc77c88ab132e1ebc7f7c7bf167d395e56b8acb0f5e16fc4c68c671cae16827f6c00d002216027f3c93110ce3f9c5ad4feb87fa0ffc313862b1e2e2d6c58d8b771fd32edc7a34fe78a6607743234fe58656268c4ce88a5113e22ec1da83b303f21ba414f8065041a059406d835897a73be415c8bd311413f8e374829e9fc3038c1ac4fdf8b8a3c527d1c62b0c5a181c6c489a318a6229448b85d106560f1c7eb8a3f14062aa44518b5b0f5e21cc42e8fd91d6e05947d1806501c6197c1ac81ef042d3f5e2e88fd69fbb0cac7b6835501b605927ebc6071b12268c452891706560f1c61b8fd7073628cc5378b5b10ba3f640b280e31fb70d642c782071f5d3f662bd80db0b1d3f5e3038d891346245c61b89a7126a314c452832b078e1ebc6f28f6d1df20d545198a6f040e036c7e64fd5940626fc51f87a906563dfc4518b5b106622dc42e884b0746038467483590b2a15ec7d7811103de082c1db8aa102ca38fc0ed8a9b0c9212a409a4fd38e321c5c5b84fd187ee3bea7e7c6071b12269c49a89a318a6229448b83fd07fe0cac1e38de51eda3be45e58355040e036c3d78a3314de3f367db8f7f8c563dfa7dbc8a31f6e2d6a7e5cead0c813f263268abc9f8f2afc3a68aba9f8b2af43a38abe9f8711fc2554fc191462d6c7a48faf1a9a163422c845119ea03644004fbf88ae12c27dec6b118f93eee2e185b3020e047468d8aac9f73228c5ad8f491f723ebc6a64fb981be035c7dbccf5089a20027dac8f716b53ece328864f10013ec67a48ce91f5f15e42bd88009f5b030c0884cc7915231745ff88a718de2e14070804f08ae3e6c663863f09693eae772849b173d3ea610082a89f4f319c3f386270b8a16cc60a811d15b1305645783790fce041c60a4f8d8f5e26346338ef91eda265449a82071f263e341ff83fd0fc23aea7d2c11d1f3d3e8e550839d14ee189c08e85b90b6611fc2e18a9b08ae1eac4c6899318c62fcc63784ab0c7216342ca87a1069e2eba7d0cf8104b616e4319812c9f3f170c24a85b49f03096c24e812c9d77) (ReplayFast.packedGroup 6 0x9ca787c39b1e0226346338bcd132a24d4629862b0c5a0fec1fe8e8715b2282c3f888a31fce2b5443285631e1d36562e8832b1b2a3e143f383ff07fa3cdc5558a3f137e280c5548a9d15320e7467180e10fe226344ca8aa718ce24d47b683550c820f0c7564f378fce0ff41ff83991d5e2c744eb8a5714362c6c5788ce31fd21fc44c689951632319c49a8cf71f953abe1cc87e707fa0ffc3f1832b01c2420483f8b4713de28cc57e87f116861d4c82c885d1d5e0f0c1068ef91e6e22842bd8faf11760a541db806502c93abe51989ef0732038484081291d5e24c448b88a51f62420e1038356a0ff0e64070908119c641e44ca89351efd3e162e8832b0c5a18ac83f8aab147e26fc5018aa9153a0e7467180e1131a264c5f98c671b5a16547b6835506ae11141e1820515321fc455390830fca1d1c7c28aa515421c9434050838c5618b41fe87e120b2228c7568b77112e143c1868786a0ff41fc8324cf786560f1467b507f87321744070908120fe1f940448b471fdf2bf43f88b430ba20e64070908101121d1c7f74f93911a21741958211040e0a7c7d78fb10772244c0b28895001e1972044c0e1073218ac316832b19c641e44c6808918ce3e4c1ab5081815e02ac0548649027a214c498507f87fa18ac316907920e53f361958bf318ce3f6477c8357040e3f3283cc0e107320cac6718fe9131a26545f98c6718ba2f341ab82071f7200fc01e81389b2b36545558aa920f22a643f8907d954e349c809507994ee280c51f86270c5a18ac08e85b30b72170c23f8a9b1fa21f9483c8aa720f71fc454c50798aca1d543d588a31326207463780510965417e1198eef93262e2c3484d959b2a417c58e8af10fe21efc777505fa0f229bc82f8ed2a0f341d483bcb4715fa1fc45a18d271fdd41d63f383fd07fe0e6c7f4906d1e0226344ca8c67126a2f3475d86430c8228dc50981dd0fe2219c517856316ed36566ca90658f762c726cacd950fca4194838c0af015629bc837c64920bf31b47804d95a0be41c405780ab1b294196313832b20de229442b8c531e022d1c547811d0b6616e42e1847f161a41941e280e31eda0d641388afd09661fc42b28b42a0cb41bc6298f01151e189c08e85b30b862c342dc847f146627bc5a389171fb2215c315862d0ba20cac8328afd125e1fc445e8b430eaa15945ad84ab10ba114c0b28b7707860ed2837d06f20da41ce3dd8b46a0df17448378a8f137627fc139506f92624196315862d0c4e174408e85b30b72170c23f8f8d168e28cc57e8b0d0fe22d0c3aa8565114641927c6c39b1e0226344c98c6718de2f34139803d146e284c50b87f11daa28ba139c39b1f1a09ca82fd07120de417a838cc531e021202837c48120db0e6c3d78b8f1ed941ae3f889eca0bf24c482f84811fd30e6c7f450698fe22bf2833cead1e1d417e82f8031005a27bc2ca839b17ea2f32832c8651e1d417e1fb905f20c73bec4ff505f87fa18ac316862720b2228c5bb886503ba1924756855f20be41865488a7f0fe22a3282fc11d0b66170c587905d95de1fc4585505b87921f3415c83b29dbf1d5476f505987fe0ff45ad50578a6614f425950558e322612773c3311dcd414e2069042a0a31f9c1fe83ff0f9e1f2c3208f7f0792142c405504f9486281c4e183fd16b62ddc826c3c90f9a1c2c825c7bf157941266ae9040a08f0f243e742c7852a0b1a822c5150ae1410e522801b003e007449d4f4f8f5e265449a8993187626345f9860716b6228c0488fb916ee225c4b5800d00221c4c384850b0a1e0c3c3b186490b2a3c2c7a750419efe228c80888650a163c3a81fcc2d1b1139b63038e6ca07b0ff41ff832b16362c9c7598a3314de15dc3148d89134626744d3889f11aa24d42ec85db0fc614e4373843b02ba203c41488fd10d613940ee84ff0c8917564c688bd076a17543f34ec19da63dfc32188a3030e3b0281dd01f01aa40e63148f7f0c822d6c5bb880109fe15f42ec4c55834205625dbcb2719da296c50f89db176e31547fc50378c0e3624660c9a318a61ebc66087e6a06b139447e806b13ee004a819cfcf16222c6c818c5f7205d06d60da80c302c940be6768d88a05b06ec0d8813a980f083477c82bf180e09f2815c18f20532edc1aa5027803a249280dceb7073a401c53b4f978656263463388bd1bca0ecc3f282c31f2d37d65388f171df618d4319840d1be93ffe00e897698e72b5c8038a8e983b1f9c5bfcd890be21ea419583c718e630745e98a470b7a37e460a80d316fd30760008bcb183a271a5e9c62d078e1f345e98d890c1609ac195901b101a001c01f8a0b10c20de40b288af117a0ed2639cd890c76189c2f8832b078e40a47ff80a91e2e37e45d38a3b01a6041c639813a9fff362431d862d0c4e0f1c3e68bd30c1609ac195901b101a001c01f803d10c23c5c0b289ff076a04ec42988be84d70cac1e3826a8017174419583c720563ffc4d1899d114a314c45d8bcb1bca3be41aa83b507661f943f38207017a0ba4316816510be2184421889101ce0a7c374889f1076002c80e8ce314dd3ffe2e88d890be23ffc3f3902713de20e641c89c6a057174419583c706d640ac4d1899d10a6229445d8bcb1bca3be41aa83b507661f943f38207017a0ba4316816510be2184421884b1122039c088829f0dd2227c41d800b203a)))) (q (q (q (ReplayFast.packedGroup 6 0x3b4c4c6899307ee16ec66d8dff0b6216cc248848d024a048c7478f0d0fe2294400e907384ae0e0a786c39b18ce2f343f383ff145e2cdc6528f0d0f722cf2838caf320df1fc4592506d8736338c4c68c6719ee2f344ca8935132631bc7f487e30fce349c3a9874d20c63f2c66d8a26a0c73b4c1fe83ff1d5a41643208b770bea3aea79bc197019a03fa423c7e30ea61f9c1fe83ff108d38f63f383fd07fe0cac1e28e3d1d820d52423cf37105238f44359062819303246618b468cbb16ec2d940c98c5202242c1865d01922ca232ec6290cba1eec54f465d8cba0e743d7898d18ce33dc5e6899318de18ac31686290c4e02247f488470fca1eec50f8a5b15e61fc4592874d0eaa3ab4590883319b6238c5819065809e12cc79084b49fcf28bc3f88a12908f3fa41ce87af131a319c67b8bcd132636b4315862d0c52160c1fd87e1108e1eec50f8af320b21fc45bb8b251ee21c0475dc7b91645211e1ce87af132a3174055806301523aec09e813b0c260354493884702213f2e021803d1daa285a7a0cb7711324164187804104f53cee5638dbf8fe22b5232ec62b0c5a189c044832b0cba28dc5398aab0fea2a441cd8f010ef63c5c4c6898b15b222f45b483fb16ca39fc764837906ee024406280c3047a25ac48683b90dd21d8a32ecdbf0be218ac31686290c4e0cac3dd8a1f14b62a7c5428f170b7e0e6c7808acd0b4226344c583fb16ca034c6338b6915e63b241bc837706ae39fc3f8800d001e031411e821116b62c9448687470cb9353e1fd90611a9e1fc478b8e869c7b0cac71e4dbf8c5618b4314862706563aec6df8a1f153e2ca45428f1707363c04566898d13160fec5b28c6716d22bcc76483791d6a39fc3f8800d001e02ec062823d16b63f2c5924dbf8c4e0cac3dd8aab15220e6c7808f170b7e262c56c8b6907f636fa75dc0af015641bc51f4eaf84223b726cacac71e2e29fa6a7d06118973c5c56a486f8d5631f2139c32b06aa0ed41d980db0372312a044c32b1b2a02243f387e307fe0ff41398aab147e280c54f8aa9153a2a642bb85f30fe22a9c693875320b223dc6a78eba84e71f9c1fe83ff0fc609cc1cc886f163a275c52b8a1b16362c445788ce30fe23fa44c689951632319c49a875319ee41645bb8ead0bea1902437c7e71e723abc59386090c0a21ba139c7e70fc609cc58e89d714ae286c58d8b1115e20e6c3f88b190ea61eb482c898d132a319c49a8f471e7617e47a04f3b9436295c4eb8f378fce0ff41ff87e30ea620a4435832b20c63b041e2835484e71f9c13985f30c1218144ed8a1f14b62c9c1cd8f0118a63f9a139c7e707fa0ffc3f1832b04e62d1c5938a3314de2bf43f88b431a4e1d4c82c8ebf91ee3aee2bb8ebf126224bc48b889f121616342ec84330a021392139cf0120ea265449a8ed2811318a4316862b13b6287c52d8a9f16522c4459380891fd23c048368273132a0ff482c893510522bcc7a4886b0fe207745928ead0c9136562e88d951e6e1f9c3f183ff07fa3aec5558a3f137e280c5548a9d15321fc4553875316b621747a49065073a338c5c78f3aa0cb28b454a87e707ee3f7677d8a769e770f0c19587af1bca3f744c682b5117a0eda75dcebb20ca1824302907710df03841cc87e707fa0ffc3f1832b19c63fa44c6899517e6319c49a8bcd06ae3b4c108820720f220ac0458ca50eb63cec4374ebb8fce0ff41ff87e306563aec58e89d714ae286c58d8af107361fc458c87530f5a20a44c6899510d6319c49a8f4720c638f61e28e3ca0c7077475686469d77182483b87e707fa0ffc1fb8a2d07363fa4780898d132a319c49a8bcd1da63aec7f7d06314153cde79b87bb15553e161dc83b5056e0ba47a48b5a9e6f3cdc83283990c7603847c280a914de04f462f8f009f0b174404490729e6f419431c86270ba20cac79b8f85015229bc5238a3b07363c041fd8993131631bc5b483791d6a041c11e8a631f3e3fbc2dc4f8788fe12ca7c2c62b0c5a3e145a389ef14662b5c1fd838d16ca3e1c1e18afd1e921fc45ad875516853e16315832b07363fa4780898d1316319c5b48bcd1e923e141fd8a0b20b13cde31c862720e63c0479b8993015228ec637811d0b6616e42e18fef88fe3e362598a529e6f18ac31385d107363fa4780898d18ce2f347a48f3704e6010c4ff811d0b66170c7c64f37a0b23c3e3dd8a369b2b17441d28d951e1e28b474b8a951596291c79b90749e1f0cac316862b1e1e28fc4df8a0315522a7454a8eb70f5e0fec5b28f89131a262c5f98c6716d23b2475a8e7f01c233a45ad835703da3eba787c62b0c5a17441958f0f07323fbc58e8a5714362c6c5658ce31fd20fec5b2898d1316319c45e8b6915e233dc1bc8eb51cfe1fc4084823516b62c6442e888d0e8e059414f83b89fdf0e642e880e1210202245a38ad707f63fbc5b240898c5618b483c83fd01113c3e315862d06563c3c58e8a5714362c6c565839b07f62d943d7898d1316319c5b48af11d920de475a8e7f0fe2003400780bb018a08f45ad8b191f970d5c486874704221972787d0710c5618b42e8832b1e1e2d1c4f78a3315ae0fec1c68b651f0e0f141e18afd0fe22d0c3aa88a31d5a21940ee8fb18c9224c448b88b11fb23b22787c32b20da3c044c58b691e1e3e16139803f00820dfc505427387363c044c68c67179a) (ReplayFast.packedGroup 6 0x29cc51b8b630fca1d0c3aa87470e9a2d6c4078b3b11ce301c58785651ece23ac63388bd1e513d9e0278f66980f1ad463e4b6381c20e64315862d0c4e1fcc5a289f314e628dc19583fd0fc241645b18b0f0aca301a5b1ce3f0b822ccc2d8821108fe12541ab8b3b114e2e2c64649f58fe62d144f98a73146e1f9c51687e307ee2b643a1874d167627d45878b631df62a424faca7513ea1ad434e869f091e124c12d825d12fa3fae096811f07093ce63f787ed0f762bec5788af30be618a45098a4f1d7f0cac3f387e31a4e0ffc1fe8f390ea63afc5ad4fe991c2121a4ccc5cd13313f9e08e85c502ad3f367d7890c90db1594323886d03b93e4e2b287889ecf3d74259844909113ca6070839906563db477c8f9306ad301e794856501c20e6449889730f120c2c7a4864903b63f345bb88eb180d2d8e2b2804f07321f8c3a9905916c63ca645288571fae301e2298f5c96c7159449889731aa63d241858c070f15211e2e08b62811302247948aff001602247948b291ece2a4431488469fa323544964f6787321fcc5a2862913e629cc51b85830fce1f8c1ff83fd0e861d4c3a6880f20b22cec46e899b161e013c2b28fd11fae229c61d8c6f09663d9c7444fd7873233dc77c8b769fa3013c783893110ae3d74259845508fe3b945994f299e52002a7e7c1d910153e8e2a185729ed318a45794f298fda1fbc5798afb0c523ca27b3c47f04223da2044c00b01121eec7b34f9788fe110a7b3c7e51eb23d965a28f618fe62bfa7acc7471ecd0226044800a9eab189c7ef4f5397b22cca456c32b07864032044c3fb115a022431387e11ea61fbc56c8fdf15213d4e53f8f171c2d3ca66938f218f722be2456c3fb07ee04a404486270fc222b457f8e170c2e2ede2de8ba70b62048c24048ad82521fcc3f78b4515b216f45d385b10f6e048c23f84810c2a186407f85a3087a12ec23b8b0f0d52013c2b284b307062cec474823317621a42240c5bd1bf2167c79b80ff087a17bc03d87bf0a9213e2044c08902631eec57f40898fe61fbc5a28d271ecd002e04488ad1552002c1cc838d15ae04c458d8481164e40f460b44818c0e36244ce88bb078e0cac24087e70fca0ed41d98c4d0c5a0ba47eb4131915a2aa404487c700160e341cc87f5078e31cc0988eb3176d37d638f867a976f36244d1899d134e229445d89350fce0ff41ff87e314de28cc53889f106563b047bf864306b241644518205040e0834108888d10ca2cc40ee817d02fe0edc14f87571eb22ce2098c8ad01121f1c3fb8aa900160e3456b83991bea2a3a005caa9078e0cac0058131163640dc3038d89133a22ec1da83b30fca3ca43f3400b94de28cc4f78aa9078e0cac0058b271d6618a460b8d8907fe0ff44d1899d134e229446a893517660d5477c820720763b02456c089115a0e6c5db8a9d0c0e3c82794c2e91f452ede456839b01122edc54f85f71e412ede1cd901b073a0e445db4f219b3a36225dbc7e707fa0ffc2c18d9d202922b60448bb7115a40c454f48ad940626fc51f85d1115a1f9c626862d0f5e09ac1e3898d185a36243e6860b1f2d2ede0448f19176e04c460b901916213c66303902e826340cc7e78130976f022478c862900162edc3d789db14b63faa005c583026209ac2c1813100153c662c187e7026240c45db4d4f8d4e1cac33e415f8bf2057a50acb3f0c9a2cc2494c54f0c6d21b62b28d530316191a380c5610e021e020afc15d0bb503262598f211eb902260648089168e2bf43f88b431a4e1ee459f40898192057c0448a91108f28b456c8fd10fcd02260af8aab0fea0324044886d15560e6c671898d18ce33dc4ca8935132631bc61d8fe9145a2b643f383fd07fe0cac6338c630fc62aac1cd89f314e628dc2c187bf1682211c6a78b331eca24a2436cb290736338c4c68c6719ee265449a8c631fd227cc5398a370fce0ff41ff886d16763294794905916662ddc27e8f07161e16ec2388a1490db0e6c671898d18ce33dc4ca893518c63fa44f98a73146e1f8c3a187e707fe21b45a0875b1a9e41645998b7710de3c1c587486d8736338c4c68c6719ee264c6378c3b1fd227cc5398a370fc61d0c3f383ff06563d5459982111ea60eac78c85bb161e013c82b886c9eab1c7c353886f0cf61a74587844508fe3abe02784b09a9f1d6c757484781a60d5c10282111ec22cca0afc0c902be2a643f88aa71a4e1ee4552415f811203246a7815f108e3f9a7a3cead1ea9211e1cd87ad131a319c7a38bcd132a24d43f383f7145a3fbc4234fe7811203246a7815f0fce0fdc51690611df63cea786c6470a12190a0afc39b0fce0ff46718fe9131a264c4ca8c67121631bc49a8bcd19ee3b4c7868fe70f7641c482e905916ee17d432084ff0bb217741d5815f040e379282ec7e30a56329431b81d120ea41745e48b3720ef1fc457b5075809e415a836c25d0d49418e2228f5c9e1b0e6c671898d18ce33dc5e68995126a264c6378c3b1fd21f8c3a187e71a4e1d4c3a687bb20c600f40208fcb144e09e4108886f1445353e06487e701121eec7868d4f145a0e6c7a087ad131a26546338935179a3d1c423ced3108d3d064ff8f1714153c361cd87e707fa1f8c6718fe9131a264c4ca8c67187631bc49a8bcd19ee3b4c83690711e1a417402790571e0e3d02786ca2d0fce3cec6718995126a)) (q (ReplayFast.packedGroup 6 0x261c4d1899d134e229445d88d5126a312c5d983551df21f8c10380e101aa295c50d8b191a4e1d4c82c8edb1eb6180481c498786560e6480f83c71b1213763e6860b0c0e275c52b8a1b16321c546218eda888f02241e387c700160cac2c184470ff2137431386290c5a261c50c8a5d04d630744d1899d114a22ec1aa8ee9076929761c68d94943318a41cc8c1d06560e6480f8629078e268c4528c4b149e284c80e49879d0e27445288af30b7a3c5c2d88a7f09020e642f886191b12268c45289b917662bd410286bb1741137626e87e7078e0cac1ff83fd139e293c5098a7f0b961edc35d86af15ea2bdc108864b194a228c4fa89a311da22943368d6706b1137626e87e6912311c42d144dd8fc60cac1cc901f1856284c52789cf078e0cac3578f2f15ee37dc38c875f0e2e3b6a256caf71c822be2223c00b01120f1c3e3832b0fe6111c3138629095a297459285bd09ba2a143db8f1714322b3406983fb071a0d546338c1489bb18a452d8a1f13b618ac316832b0732407c80e87e1130e41644d189a5114a36b47eb8ef90e263dc2256c62d0c521fcc1e3832b095a2edc26e8891071a2dfc13589a3133a229445888bb06aa0de41da80bd021a30cc0da48918c5618b43148627078e0cac4488f4117a636244d1899d114a22ec1da83b30fca1d543a380911052224c4308ed502ca01940c0829f040e0d6276ac00d017a22b414f4bd38b7a189c7a088910c5618b42f8860b0c1a168406987e5078e0cac3aa874d16b61edc5e987cd1346269c4528935189622b48084bd38e2a1c347d38b7689bb16f43148627065627ac5358a8d09ba3c5c1c68bd3185a30525dbc5bd0c4e0fec3f084dd1e822edc6c489a3134a23b46d68ed50dfe3ce47d6c7bf15a53ce65d3811d0f7e2a2a76ac6270f02159476a8f171592266c71f8ad11aca2b3a76ac5bd150216c44cd8e3f08fe2a246da8a86989700b40178358976f0fec1fb8fad0c721834305862711221f8431590591db640347fc489194763c5c52344dd98962a32256c62d0c521fcc1e3832b0732407c25684dd16fe268c4ce88a511760d545d98ef9076a0ecc06a820702ca218444887e50eaa1d1c14f44dd87322804195901f078e2edc6c489a3134a267445288571b5a256445d8bcb06aa2ecc77c80d5040e1374021803d1daa401226ec7e107fa18b43148ead09ba31d60568788976f1f841fd832b0732407c094862b0c4e0f1c2f8860b0c7618e463a8f3920322edc5055019a0b23b6c7eb900d86161c544538dad0f0d3ce65db8a4690db035410384dc89032e9c6fc80cb090112b61958399203e04a431586290c4e28bc4f58a6b14da27b480e85bd0b622e9c1fd905908fe2b5409187b7090217c430a86191b1203fc03f89a30b460ac442b844509762ddc585855f0955111e0058089088e12b43f38a2d07ee3fbc79c87e30e9a1d4c3f383fd07fe349c0058089088e12b41e38987134626744d388a5117624d44368f6720b2223432190151b313d9e05780ab0c8921b64c389a7126a0ff41ff85f714b63d9c4148b0310d621b24c3c3a51b123a144c3860b0bee1c544ed8a5b1db53ce60058089088e12b43f98a8d164a305c1fb83fb1df62b52256c7f31e720e6450085830fce1f8c6938753095a287c80285f71183354c6b68d88895b0ff41ff832b0732407c2568853114a04bc77c8ead118217dc6c48d6d0c81230652d88c0895b268c25685f71b113ce61958399203e0f1c51789eb14d62c942fb8c171b120ffc1fe89a3133a269c45288d5126a0d545d98ef901aa081c81c4447801602242238f389f631efc5334ead815e3ab279cc7e7145a0fdc7f78a2d0fce0ff41ff83f70fc61fcc79c8d270ea61d342de8fb1134626744d388a5117624d48068a3b1df6291a806c3fd07fe0fdc1e39059111a40343068643202b0194195818702fe0d641db8207053d40366cc86431ff317c430585a11f5a034c4568b769f6316f43db83c71b123a143e6860b0e2a1c347d68f1f0d522a1c77d8ace9f5b271c77d89ba9f4f277c35489e29ecf0ff41ff8583078e0cac25085c71336278c53190591146327c72a8b2b04221c344fa89a3133a23b445288bb1c3a19ac1ac806900ce19447ad4f398fce0fdc5168ad51df62a3275fc7a10cd927d61e38d891d0a1f34305871919e9111e1cc800b0fe602243f18447145e28043a685bd1446307c5134447801602243f985d10fc6111c3a687531a4e0e6450087e70b0612b442988a5025e23045318c2114bd111e3f187e706560e6480f83c713d629ac4fa8b0b009e3afc452885717660d5482b820701aa41644008fd7088e157c25a4ef198de3f2a460c3991766081c77c83c706560d541fe83ff203e41647568fd71eb6182c77888c0895b0ff41ff832b0732407c1e3893113463b4c6c487cd114612b43058715115233d462e812e9d7f22fc4d18ff9114e228461d8c6f20ae3eb24fac5c71336327c75f8a2f13e93afe500874d165527d61e3832b13d629ac59b8b2f194a37dc82c87170e322dda044c00b01122aac3f78a988113002c0448f39163a2bfc4fa8b290be618a43f98b4514e628dc75f4f298aca2d8e3a6878093eb17443f98b4513e629cc51b832b13ea18b43158b6315223d5456c83fb071a2d947d387551df23db45ad8ead1e9236647d84b638c5618b43f98b4513e6) (ReplayFast.packedGroup 6 0x1eac4c98c6f18762634616862b0c5a189c5218a0713860a9c3ab876116b6228c48788971e7a30cc53c8f17156a181c3e787cb07920f2c8244c33873e013c750827b0d1212c425985070c721f3c3e583c90cce1c6a153c36b1486281c55d82a7192229e2153c39f009e0a9c17182ed04f50a9e4518833112e21f479e8ef684af2b045218a0713862a4c77c898d13162fcc61688bd16d21f9412b8aad1d6e0cc475a8e7f1866416c11e823514f22aec7dc8cdb1569095e3a18a43140e270c5498f2f15761d5c3b08abd04ae2ad430387cf0f960f241e59049073e3d3a12bc5bb0b6216cc24684910246049449d904304ae0c6420682a7060938f63f38c4b8ef62b045218a0713862a4c1ff83fb07fa2ab471e86270c561f8482c88a3106621d444b887d1df226344c9898b132a2fcc6168c3b171631746258a79073e3ce4559804f1e7a3a8477b827b183a3d04325821907920b0c3e64f41809e1a2c23f84830b723c2c08383390272030444a4f3d861e0afc1e487cc9e732a4c1cf8a43140e270c7978abb183a3ce455a8607208e3ee279cc5bb0b6211fc345864b0ca62ae455e86bd0e3e1cca797ca450d6212546658d290b72048c49d4e3d87fa0ffc5608a43140e270c5498e3d0f5626344ca8c53185a24d46ed90511e0a17dc55b8f2f209a4042797c9c314861eac4ca8935140e314c6ed898d185a41442fb8ab71e0a1f8c4c98c6f07fe41d48274e3d952638f43f14ef98f562b0271ecab307fa0ffc5608a43140e270c71e839f14f21eac4c6899518a630b449a8ddb20a217c4305860720222ad41e485c90f9a3fdc38c8ab89c7b2acc71e8ac09dd309ec13c82bb061d3b5608e83889c7b1eb44ca8935131a30b46298a43140e270c6ed90510c16181c55a8e3d0ebe3b6c1e487cd0df61c6455c8ec18d7a1cca71ecabb1acf1ac46b34d958e161f326b3c74318f9032642b80c899bb0cc41bc8ec90af602ec0618f851a99324608e8c91093a16e2648cefb081e414a625c3f707f63bec5564bb780162edc5614c438b863c52619c7e70c4e3eea60ec657046e1a325e9c43f0a2e11da5dbc00b17a61fc455f8bb71a4e1ee455e4bd380162ac25dbc6290f762ada5c3cd6d0c912dfe80b8d8894bb20844134a19840a3e0a4c3c5770b1921ae2388432888f034c2d244338b76167a14ac205170d09c62df85a084d70b8413d41f983f24002044c5cd193d002e0058089078e09ac1388a9d0c0e36244d1899d134e245c42988a5117624d414a832b07fe0fec1fe8a9515321fcc55384330c4e18a47ef8a7701c23f541aa44338fc6354c3a1874d1536301c551427184d6002c1388295852a2a9c3f98a98852b305c54f87e50e8e404a138c00b04d6280c51f80890f520ffc1fd83fd152a2a643f98aa7052a29dc2e590070f6e09c46c489a3134a22946d687e30ea61d344518aa3112e22dc4cd86a907462a6c5508bb30aca1c34109830d0f150a56135800b15321fcc55383fb152a0ff41ff8a031382290451f808902520a5431386290c561f8454f88a3112e16f42d88ba70f6e120409185f10c2a18646c4807f01fe269415885a31b5a0c3425d87890aca2a6a14acaa704e236244d389350fc6354c3a68a9b13362a8a138c5f720fa2a7a135c0890016111c1388c17078e0cac14a87e70c4e18b4315826b0c0e36244d18c2d11621f944358987147610cc2e2838d182921ae01f804113fe0dfc43549878656267445d83b305d20ed44d188a5189602444148b5b112621847f2857b1f5e05941038fe084d70a543f38627182e2c447fa838d04d6408a26ec67d0d021b0423a4295878e0cac3f384dd0c0e0a54436cc911b1113761cc886d0656407c60b89d714364072138c3c706560ffc1fe827115e23a1c4e78a4f1426181c6c489a3134e245c4528935052a29fc7bf90591fb63d54760429587323372138c3fb0fe609c431384dd130e3fd4219829513fe21ae7ef8a0a886728ec7ef8a46852b0fec313862914ba0cac1e38d8913462294625899d1176245c31583fd07fe4164419885d1432036c0718165076e21ac14a8faf100a227c219858c90d70cac6c483c707fe038c31583fd105221ac4d188a51896269c49a906694bb2b547ef8a8c9433312c7ed49878c0e3fd226ec3c706560e6443684dd1436181c0708d89115b32441aa486d94ae181c070908089bb0cac1cc901f0c520f1c26e8d89134626944ce88a512b222ec6258bb306aa3be443644dd86560e6480f87e10c56182c303863913ae406458c4271930e297426e87e3134e24d45db84dd134e24d44d188a507fa0ffc13888ad1d820fec1fb860715963bec541427189ba269c49a8b7f133a1f8c19583c71346229462588bb10ae245c4768a1917a6307403380e306b209c410382111866310c7bf90589887245c72a8faf113e3cf42c94c33a0ae163c7d79058983b0cac1e388a518960ff41ff90031b32190a5e9c7e30656312c1fe83ff16322a0c693875320b220a44468e5510d63d1c6a98067202a2c0432285cd0efa327c58982111c3928663068a1894bb13744d3893516fe1f8c4d188a51df229745dbca1b13fe28bc303874d1aa6289c4cc8a1696ff295c3038f6694bb0f1c19588a506aa312c71e87e307fa0ffc7608a198c16181c76d8753163113761e38d891d0a13724c3c3fd07fe0f1c1958399203e))) (q (q (ReplayFast.packedGroup 6 0x1f94626837906ee07b40de8e7f02122d6c7d98fcca1f300e401a8019002e0054516862921f543a600a801700320ba4869c7ef12f9429e30787ca85d327344e483fb066226dc4d88019002e0054512893b182e0f1c00590d31b122d944d1899d114a22c445d8e7d189a0ed41d982e916b6217487489f121f20e3c4de85c50fe61edc71c90a7004d43e61aa8379030206d2874d0e921f143f621784e2883700d4019841b029d43ee867891ea1f333b487bc019002e005478c8d89130643d62f88de8a1e7203446383d0a1e32e2c5df50ef8f5a43b644a898a987f08f41ca8c3f0f5943ae01a803707d20d9a874c39121cf28944e250e585ee0c9273dc3ff1cf5438e3a9862b0fc5438612983150609437e18385570f1543761e388d8a1b709442068388a1b32ddc86bcb5b21ab100473f87e4a18726dc4d880290fc20bbc6ed90c30c85434e00c8017002a17c430390d19bd2260a867c6170b49433661690c70f95432e3d089b7136200a430786110b0a19a43368719041234222c5cf510422162c1ab50c98eca3ef2863cbf3121a19842c650c58f9625f2861c1b1101543060198037217942fe1088d2ca17b0c8414850bb8d3a1a8c3b6825ea173215c25a50ad8236079a7adc211136e26c40148f5b215a2eba85bc64f0ca22dca85ac211198f331c1ab50b380ea00cc01b828d05220bcc19350b18af615e45b74bf588ae2ebc1ab87a117e9350e00c8017002a1abc36489371a8624926f6cded1ea1395e01a80331cad42968528026a15f1e842c850ad8c9e19445b849fd93fa0d52855c9a30f993ff67fe8356a1531ad44f250a78d6e2784852c949126d428e0ac81550386079a7d1c039006601dc26a8fa309b1428611e8924a13f11642288b70a13b22544ce509b838e079a692c2131a491ca6394872700fd426607d836299433284259509787de0fc403f50958f022f7c3d6509385ca07d414e5091845219f2847cc6312e1423647688a5211719ac844c7a306a5421e280845aa10b3f6c334508184521ca4393836106ca068c03f507f865a227a5b7c20b16dd41f664390798fca36ce1198db2a0cf0f346e5c7190f9936d6328832d12192526386864b0e9a1f8c4a4868b1b6a25344b986390f0125263a687e512921f8c325870d0086372c29d906712e625c4476894d185a2eb43348c95190e1f2c3e6842d0a1a064416090571fd2143411981ed07ee3954400845b0af6227c1b990718706291a82bc04320ad419e3a687e30a76372c02187e5129206fc325870d18ea1e0440788e720ce19a45c289a50c721f2a833c53b20bb10b42434dcb8e9a1f8c23f874d0c4e417463a897311da314c6e58a570f5629bc830c5bd0b6141763a6870d1a32010c3a6864b0e1a25cc4b888ed185a2eb43348c950f961f343f282c108aa06444a4905796ee413a4a4c74d0e1a0bac1708c8712921e0a829c1c9024d413e29d81bf16b541361bc82eb06f5412e12a828ca08f03541978354987b16842d181a718792ea67548ba8a07b1b1402b84d496eb194c5ba503b8cea19dc294503988da10ca81bc01d003e011a819c62f194940c63b2869ea05f00d401c85a6a04716d42a78ca2a03f11142cf501d88e6366a7fdc0af01523fea80dc62f0fc540662bb85daa02f0c3c13a4b8f81c2338c5c78354a02b07bc15a829ea02707cc10b500381c204e245fc8bf20050006016802b00022f2c7fe89baa01b128c2c850058e1a1e02801c3b30dc21f92800c6010c063b6a4d4c99d11aa1762461c8c313513fe63df8b269feb1eb45ea827a9fd72ffc47f4fe5897610f423b4da38422368a5facbf50b213f863f18d270e9a2cd27edcb8510e13f5e01e80411446084413c4c75815e31d239bc3fd1e8d1cd639a87369fab3e741088a5e9f9f1c9401b80390d013eee4b887809f7309f47d3c27905be0c3a7c2c65312193e0e03589069ecf0cac1e28fe09eb711643878f509eb33d643f24f558a6614ec2594f4f99b62bda7a0c307085138f675c87ac8193002c12b80c90fe62ac25dbc6af0f6d032612b8bb700162a4c55f80c90c4e18a455b8e3d15663d043f2874720953d1e3aa87e49e831594315862d0c4e290c50389c307f60ff43f08aad11463f7c53c804f1e72268c4d288571b5a3d742598781088a11fc37d870d0b622ae479ec7b50cf53ce66198ef919ea3cbe30587130f953be630683cb0f9d38f62e085b10b661254248848d15761d343f283f707f62ab40928123208641cc49d40c981921f9a648c5651aa63c14323860d1f9d032606487e2854f117c46d88268193002c1fd8aad07fa0ffc1fb8a93176e095c55f82a70aca290c503874d0ea6203c4738efb14f2013c64880c91345324661983fd140e290c1ff87531146270c648885718953246619874d15761d4c3a185651486281c4e1804f1eba12cc23f8ee51572281422a860d1db5312e4988ddb1e0a33d2619c3c9121f1c543e642a795661f9c1fb83fb155a1f8c52289c50e861d3455d86b50d3e1a7412d825d091e124c7f5804884af2edc3e3800b1486281c4e18a9315821fdc3fa877b189638f4313862d0c56095c55987ab131a264c4c58c2d117a30ec6378b690fca0a9c5568eb706620de475a8e7f20b6041c11a8b5b1146225c79e85b30b7211fc4878a7919ba16fc55a490f90ea013c7508109096208642258800854f) (ReplayFast.packedGroup 6 0x403600b8019002a2604512893b1b4a24dc67189931b5a441401390df13aa2e2c4c68bf3073a038401c80370d021bec3a6900ca20b1afc860500d806600dc882828704661a3484a86910f424032882c3070e9a1e0a881c039006e19fa86fc039006600dc36286830522136437d90de9b4b00e401b8da4a2031a9c33f50d9866a15ec48650d18c9214c42b350cf88922dc2857c457215e3392865c6070f9d431e2fe87cea18715dc2fe858e85170a2c4e850b58c0e3622854c877042d428629d868aa08321f41234ff3841a3fca810c7470fc937f632788048ab71adc3db428b8032005c00a855b13e20a2c86949c981c242d2145c017002a00642ad89f10516260c4a3c5bd1bfd22a600c8017002a1b1c35a90a4909f04e4427837a8517005c00a8019006e0a2c2ad89f1188224ec4a3893913920e3c45489e1007200cc8108dfd12ba1b042e0868309b21e547d150218516006400b80151fa718a486c4dfd8c0e005c00a8019006e310449d8329136e26c40148dfd16d239f43f18e7f1fa624bc6168825219d3f4e6a987f313d937f63038039006e267449687cb1aa61bec6fe89ec928f22a44f0855b13e2181c2e2855b13e2272400b8015003200dc1458c4112760ca401a803302aa056408381d70fe6009c3db8e3f1c721aa44ea8925126e15941c6823d0c920dec5b4892c9153005c00a8019006e0a2c2ad89f1188224ec4e48329136e26c401488a9128a251c5c28c63126a22ac4d28fd3124a0e34108835706a6038c07083cd137a181c73e87cb208210048104fd38032005c00a8a35004e1c3468648a9802e005400c80370516156c4f88c411276272445489bd1f22275422b8fd3138228d4013870d0cd21e843038dc29fa7115c19489b7136200a41c68211175e2fd47a886510c9e038c06d8fd29f23006400b80150b9a1fcc0138fa3129242a2454c9c9002e005400c80370516156c4f88c41127622a44f28f91124a428438190ce97eb08445fa50a186520e3c070821121420d5a7c8c0e1071e0ca44db89b10032005c01480150d6e4304013870d13fa0f3c1e690a106ae082c30387cb1346245c7c8858ea14322944d18d0c915325244f688a9138228d636490c09153192c070838f0652084411e8d6506ae1c6438b88a7114222a44528b8b16d2225449a868d06ee432c3af90c28ab70a2c01a80370ab62714493c3d906cd21963a38b9c8c27278400c8017002a27a43818a348ab70a2c4e48019002e005485089250c2627843de855b12f920b63ad88a28ab70e4419489b7136200e400c80170052005401b87ad131a264c4c58c2d1b5a2da487f882d13ca19fc35586a70d02275401386fb121e1f2c3e685f1079e156c3a98e7f16b62ddc30790d0905b0e443d6898b16d2264c5c5898d185a0ca44db80390032005c0148015006e08f41bb8cf9080225a434086fb0e3e1f2c3e68027079e0f343a690950fc61a4428490568c270e9441690c7124e2314432821107220ca43d6898d1326262c4ca8c6318ce30ec5b4893506ae0d4c0c683d700d20af4162827d217e3d4432790ff22023a8422b84a903ba192432386290c25440646b881d00a6038422d50c7802a005c00c897d04220e4419489b7136200a43d6898d1316319c4858b6906ae0d4c87f90c7217e1e84328864f16e602f406d80bb1306413476b88a3123e18a43f185390bc1431e0c68015002e00644be89b700520b141eb88c910561c3c835482d84220e4419483a5136e00a43d6898d1326262c4cb8c63185a319c61d8b6920ce0d5c1a983cf21f62ddc67a88271132216c46d90ff218e038406a8163105a1e8485f866d0e1a10c422d8ea11cb60c3a87fc40306f206f43f350fb8e2e3d4487cc50d0f95431e10890f907221eb44c68c2d20ce00a41948c6706a60f3c4db87cb0e2e209c421898b06ae265449a8b691362431c07380bb209a4102863cc631e86431a87cc39104220ca43d6898d18ce0d4c00c8017002a1f2485f864d219f1f044b4482d865226c4014890d1b6a193c5b9810901aa20b2850d0cf0be237a485090cf0516006400b801513b217f486cc7c3123d243e1e6890e8ac3100c08583788ab726dc4d880290fc61f943c081bf0802156c2b0880aa19f42844e490f907220ca44db89b100521ebc4c6898b132a30b45b489350f9e1f2c7428e7d1efe0f3437d90cf13c21c5c86c50f9872200e400c8017002a00dc0138d8113c21eb44c68c2d1ce21f2a874c6fb1ae9433e01c80370d7e1a0a850c28b002a005c00c8fcd8f7a25f276bc039006a433a66ec3d7101a231a174c49309a50a2e4e489cd05d243a414589bd0032005c00a897712fa43ac49d83911dae0fec4db89b100521ebc4c6898b117a2da473d87e5189a337276bc017002a0064875893b07220fec19880350066260c5e78379020e16fc0aa428b8032005c00a897d051643e44c1428b802a005c00c897d12ee0e5c875893b07f60cc401c803701c22f3c1bb8ed7051627843958f570d0624dc35f90a09daf006400b801512ee24ec1fd8039006e009c5f78fcd019227946d289e08517300c11989b7136200cc00c80170052005401b81ed042608444e0832105161b2c35987b113aa24dc4c684570c96318c5f98c670b2216543348f6d1e6a3b5a7e6c0e1072e0fec19889b7136200a4671898d1316319c5b48357145a)) (q (ReplayFast.packedGroup 6 0x1d400c8017002a26f44bb87b3132a24d44c68c2d13a20a2c512893b138a0fdc20389cd0fce18a448f8ed721ee25f24e2c019002a005c4e289d5051601cc1c2812503ca27a44be8ed71bd2247c2f886291aa641aa4f4c7c713ca0f0487a87ce93cb10a43ce87f4938b38cc14549c19a261f3a4dec07513aa274420c8019002e00544de89830f6a37fa4dec03913c2005c00a8019144a24ec22b89c1124a26f44e2894517fe163430390d2938b00e44f084570032005c00a8d43128e3d4401380e301b61c447ad494784222fd43d18bae80eb27544e8807513e21fcc4a349bd8072278400b80150032289449d87a5139242cc4de4947802a005c00c89d10fde25f41458a25127600e44f089c1124a10640138a011242321483e89e5128e1edc2d6869c928f1d0c01c89e1002e005400c8a251276270449282110fde25f438685650f0225cc4a388ed1ef227624e0c019002e0054862407593a2106401c89e1051600cc00c8017002a00dc3d98993171601d44e08145851a09548608233126e321c0134075806a00dc03a8365138901d64ea8075083200e44f087b3132631bc61d898d18c6274400c8017002a08440a28457130627a45d6866b13ca1934817896893d300e44f08211067a006400b8015220a27a438187f112f9441e3ab87e4a20b005400c8017007227844ea8457130609a4145902f126e44141c182331c0e129413c51058f520a2c2038257139940be4ea828b0eca1a7c1198279009e26f4719c5bf1cad051601c89e10422006400b80151ea219b45ec86fb0c9a27944b487651e9a1a7c23f8233095609d42ab83070f3d01d61348419007227843d9898d1216319c6318019002e00540138e331306289449d82111b4601d4387870d0e2225f476b81451d9b112c327866c828b005400c8017123e25f449d89b100520514817835706b61e94197832d030606442ed85df100a14dc766502f8032005c00a818d1bca1ef44904145802a005c00c893b136e00a467a880d118e40bc0a28352a05f26c4014832f065a2dca0a2c0c907ad01d600c8017002a00e44f0802708321ecc4c68c631c66260c512893b1b4625a4108826918ce30b44e88671175a19ac225845513ca1e8c328835306ae01d43dc897c80eb06341e08017002a0064512893b004e00e44f0828b136e26c403a8029078e419c6c0892119ea17c42038c8516e640bc1c180d504ba26f41928145085138ce20c803913c21ecc4c68c2d17e6318c4e880350032005c00a803708ae44147a889c521d60d7c719897ca20b00e44f084570032005c00a870d0e2225f4875893b04222ebc3d0859101b6038c7ad4c0b820e302a881c7a519d13e463d984198032005c00a841913063e444bb8a2512760e744de85bf0032005c00a841913063e444bb8a2512760e744de8e570515437e2df81589f23006400b8015144a24ec7c88939073227044c090c59f9e28d449b802720fb00e44f08019002e005486f4f918b9637fa20cc4191346314c3d589f12166005c00a80190832268c62987ab13e2289449d828b129a00e483e89e0883300e44f0828b0032005c00a841913e2289449d8f911296431483ec939073227044c08fcf146a24dc013874d20f9431620c89f121670a2c2e28e5688370a2c20389cd002e005400c893b0836002a7c8c9d11f22005c00a8019083227c4512893b007227841458407139a1fbc4be83c71b12341c2fe896920971efc48f4f91802e005400c841913e2289449d803913c2412c4928399042226044de90d317e6318c01c89e11f22181c7cd89d4a0970a2c20c89f10072278400c8017002a386c8258937218a009c85990df9292434a862d0c113a1412e01c89e10032005400b8fcf126e192c5f98c63136e26c401486c90d9a009c4ea8457175e19a4161870f144a24ec105834f0b2a164479a860919e93f3e1458033006e39c635b904a8833274473889bd0832005c00a8019006e00d41af893b07362704862841b8516006400b801507ee1f9c3f28629123e04743df838713d209543ab8936883339c44de8019002e00547e7893b07362704862828b006600dc20c841b07020a1a862cefb05153f3e1e08019002e005487590cb12f939c601a8019002e005401b839d13022714875835f12fa36961e090ca973306c40d987e693db047464247db85fe098203bc7ef13e100e600b801500321f6c4f88a25007200dc73891030d86032449080770d011f7618082608fb700e401b89ed13ca1a0433f86a70fb600d403b89cd17321f741b380c89733006400b801512fa2e6401c80370d021bec00c8017002a1f6c4928da511b101de03a80770f821ef439f4b9993da279401b80390cfe1aac4ea8019002e005435386810fb6249401a83c106ce24ec5cc89691f9e25f41e3900d8f8224825ccc017002a006437d80271b4a1ecc4c98dad1a6927b65cc89ed1ce300e401b86810f2619fa5ccc019002e00543ed89251b4a28943d689931b5a00e401b874d019240345cc8e712129403600c8017002a1f6c4928039006e0c2473887829b4b0e6c8734b9985160dac4db89b10fca14cc3f181bf11091f6e3d5898d185a2e6400c8015002e00e401b8de90be21a0437d87db21892e661458017003200544c09105004e369449b900d023a2e641c2500d8f52440c36289d90b9e0a2c8068e571379) (ReplayFast.packedGroup 6 0x8c07f4d1f94a2454468f8a64a2a3356c4cd8a589ab745345328d2314ea44fc30387cb134623b448b91511ab629528a8c4571cef39dc2c6514f87323df28a6ca511a3f347c8a5c7ef14e9347e52889491a3d45266868a58a28f172c5db514588b20dc28a1c5110a161922805c62b20154506325868ca27f1c3453686af1b7544f6381864d1a0e19ac1e0913b840a0d8289cc5f71bbd44de0fe822ea26b1c4467a513385220a3c0fe8230a263110424f4d918ffa02d4058809500de01c470685bd1bf211dc012843d0b6a36443db82310d6e099c143512f81a60d5407d8a44816f02dc05a86fb0e061e7c3538a60a25b180c3008b76a257013c816512993f2029c4425127804205da892c6110f9d448e30784530b19448605980b100da05640ab80cb0205447e3aa899ea23b1c543e682bd0f05446e1118366a233323c86151178f7e3b42298c5310a7e1e0288ac75516b52d4e3568b52a2271bf4697511186ca032c4e64c51873a2e3c0708c50a21f0764321510d8be63b42885c339121944263d58b910cd94416381866a9b9f02d405980b1012a053c08a8a4904ce0e541c88a411b9e291287bc7170f9520de4da80a7104e27e441b8237100920de4fc80a7136a209c67a880511160cb41508836a1eb1eac5384ceb8f56181c67550ed8bb21b7c3f14f839f06159a875c9030acd439e099864296b31c345ac4d978dfe365a869c5fd0f9543163038d8ca18338243038971216730b46c650b18aca115c3c0908f0cd142be30390a588ae2d6284bc0d3027935c6194832b1ae22922841c0d31a9942061969082a0fb111433d506b8f7a293281bc6fb0f3d40be3dc8a749f9f159c3234fa38f763b427d0c0fb0b41387e33687a306ad30d605a80b31c3d0bc6203807906c6065c0ce83bf08521f041788c3506c13e4637e86ea9f032b146ec8ae69ef30e1c3ed83849eb706946668f478046040274ec36506c2068c74e4f2b86c23b5e1f083e300fd3af61b283610cfa19fc0d185251d3b0b5c03f4e8f85c23d1a72ec7cb0f9e1c4c1e58cf49caf0c0c20b80a10eed38ce37e8ce49c1b16f42cf4e058a4e069c03f4dff8afa3caa0cac5ef0f8607040ca817696cf18a43d5898d132a36bc1b8890b126a116422b90190fce3dfc32081b705de2d9a6f4c5e10bb206dc0c28ebc9b4b1acc6a1c2530d3d344638b8d10987b0f1c1e68405119633d2606cf050c82190c2ac818910152fee524801d0036007c4bf4bf5806200bc3384bb380d6258c38d4ba98cc642225d0c7ad17221d2a40ac3fb16ca0ddc3a18814927328f400e801f003624e25bec74515792dbe2658ccc802b00545d44a35802a425a512c015206d1cd600a87348e5300543944a01802a42024f8c015187927a600a8f80825b005409649e1802a3e824eec0151d39026e00a809a8133005404c4047802a011a04ec0150139012600a804893b30054747404b802a012a4eac01513b9274600a8e0c8e77005439d4723802a1c8a4e6c0151c091cc600a873087d700541f549bd802a2e824dbc01516f901fe00a807e930b30b448687cb1d0a10c430586071cb924ee87687aa85a30b441934927833205da492c7430d4921b63f8886c91530b24154441b802a106a436c0270f761ee448f8e6712d1162e1c883291819106e3a1874d13ba24da20cc3b906bf07d4123428b88b211445b74077975a261403b428384763e643464145841e01de1048b7080eb101c70d407384160cb41ab403981c200a201bc86d176500ce3598c828053115c5fd89468033115c75740178c621f9a00ac03913c201cc03a89d10832006400b8015005200dc4bb87af13262e2c01986cb0d72429201bc03913c2006400b80151f9e28d485240359292009a014c0730072278403a8077005227c445485c11f4500a600c8017002a249401c89e100ee009c039870d00ea128420c89b7006a00a401b87b31b0223644c683c10322318c6168c6706be24ec83390fb217e3d4403587a30c9e23742c5845a80ef006400b8015124a01dc4c989d11f22051203bc77b00e6274420c828b0032005c00a80771242101c1c182330fe625dc7c8898d185a106c141893a883700d401b8926850700e44f08c3b170a26dc014821121f6419c74282751056227418782e305c21f9203bc9d100ee05163f989f080ef01cc01c89e108321ebc4c68c671372439a039c9d10832006400b801512fa43ac03987ef12ee1ebc4c98b8b0f7a273406480338072278414580330032005c00a8037028901ce4e8807713a2005c00a801921d601d420c828b083626f403983f7080e273406486cb0d72009c5f7893680e701cc0f28019002a005c49c90eb12760a2c1c187bd139a0a0c4c185bb1bfd0a0e19580c9171e0a0c6bd49bd93a20a2c4d8c40f0c2704941c2441b93a243ac145841b1df501d64ea807513b2006400b8015137a25dc14586131cae24e401c89e108ae10643d9898d17e6318c4e889b71362006400b8029002a27a44be90eb1276038485785950b22144430487a121622eba4f4cc2d17e600e44f080350032005c00a80370c0e36946e3835f01c224ea309c075137a0a2c30989c5870a04742e74613807227844ea89d908ae006400b801512ee0fdc3f3861312fa18a43dd891e8c2710643d9898d18c600e400c8017002a184c3df891f0aee17f41b840758832))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33cc8214fa796c607c453088d921ba0f045f48a449cef2d8c0f88a610d5a025404980970f863b442fb8da11cb330ac5384e498b961eda6c5c2c1057a09d25b1cb6314e2360e4fc80b50166029c4da8d8b149a360c3df8a690f56263461687cd0f963be473d83c10792182c5288b7708520fdc3f28c4d0eba2d6a6c1c0950126025c6c14d8b812a024c04b87c31b073b446b8c5f71b4134e633c8368978f08cc6074b638b7a07c45308a41183e299469c81f114c22f1c52a8d71147a1ff42b28d830aca25cc5b144a9847a0ca42b2804f110622c442b827b04f20dec7ae84b30612081c21684850951360e42b90631c1935c669c8097012a024c6c590430b9604a40f88a61178e295405980b10aca29440ab81070f6e1aa4532874d0f0225cc7be88b11ae20e346c14dfd8c9642ba6f3c1ff045d36ee07d85a49af72fcc6318e769ab709341c14d0b8042040a5d4cc6318ce422a4fac02103fa27324cbc32906f5206e22b860716b11d06085813a895327e405389b5021604245ae44198ca207b4335426f8c9a444a0f8cd5b132630ec4c68c67012e025404981f1208609bc5388a51014e26d440d8a3d073a1064520821109521e843d290bf22120d4c1ab8d57058a143c21880dd00d620ac3a088dd113a29d422d870d009e3e9c75044a98952299404b8095012607c48218419148208441378a71103628f41ce8d5b131a30b463189f9014e26d44cb8a751d0a419c87d8db5104e27d43d1832f217e20143868ecd14da379c52a49f5936a029c1378a71012e025404981f12086206c51e839d1ab62634616899714ea419c7428c630832290487d88271b6a084463389f906ae243406a8dfc932f025c04a809303e2410c20c800b20d512a604b8095012607c482184190016293425488378f7a29d2254c4a91ab626346318097012a024c0f89043083229046b2821117b2143c325881b147a265449a8993171630b44fc80a7136a3a1483389491b6a243467a806b065e2dcc483842d1d9a1a2c3af8f270ace076431686468953356c4c68c63012e025404981f1208610645208d65042209bc5388bd90a1e264c61d8b8b103628f41ce864b0506002c633899714a21e94218835306ae0b1406e80d5106e1d043818a748833356c4c98b8b131a30b404b8095012607c48218a5113f2029c4da84a91cf62ea420c8d0b14ea27d487a88a29a1735ec3f1874d1a1535ee04a8093012e1d263148fa2883309bc5388d5b131612a45d4881b147a26346338097012a024c0f89043073a33dc73d832b04d22da445e89f9014e29943a48a4907f628b45b283791d6a18a473f8b5b1066217443e81b508311d261378a711ab612a45d48e7b012e025404981f120860cac40d8a3d073a26346338c630cbe27e405a80b1014e01bc4da8cd30e921ae435982050462295453683571d9a07ac39b80d516b92ea605a80b10c56329451687e314ca29243a98cd30d6629b2254c097012a024c0f8904304de29c440d8a3d073a294405a80b3149a1ef453a84a90c56313465287e307ee29943a98a6d0d6636ec6bd88d8895309bc5388097012a024c0f89043103628f41ce8d5b131a30b43de8a7520ce3a141348995126a31744c58b6913262e2c6338a5113f2029c4da8e4921ae1c5c035882b16ee241c43f8e591492101c6a58e1b078229945d490f516b6076431686470fce159c81684a9094e4424347820b048943d63b087e505d6450272cc39d13f2029c72c50d79d0a0e744fc80a7136a23643e583c10c16352c5bb8a491cb30ca42b090d69c9309bc7244dcb84260af41a94d4b816a02cc20384289037352c40d8a4904de29c404b8095012607c4821839114a235c46ad898b16d2263463380b5016602c46be820504222904143823306ee0dec1fb8107085239640a7481b94b2356c4c68bf303e209bc528865f016a02cc058806f00da354408e814f0b863214069810314aa2934010845704ae08c42ca87490522181c40d86ce9ae335c41948efb1491352e2df8d4a9afb0ca405a80b30162162c1ab83c101a610a46c7814e9a97356c4c58b69131a319c04b8095012607c4821826f14e2294405980b11a92352c5248329016a02cc058815702b2041c8978d7d06f107c61378a7103e232ba5f8c3c91b9507c60498095012e2fc453a913f0bee3b443df8bf114ea29a4381864d21ea296489f85f118c609bc5388d2f0cd207c480f513f985a2fc453a87cf1bbe0f045348a51016a02cc04a8093012e10a41fb8d910fcd43d652880b5016643d41ec8429012a024c04b83f70fce18a488bc7c31da143d65f88a750c0e29344fc80a7012a024c4da80971ab626344ca8c2d126a377c77c8a6920a2364631491169ab709bc87a4d1f9b3a1f3a5f8c26f14e229441f487b90fe229a453683611343193437e82051a5d21664c6864b18c619a23a0c7b90fe21d04534426f9a3e356c52c8a51229a454c3f7826f14ea44fc04b80950126410c038865f0ffa268405980b100da37e470680d301fe11140948d491efa36441948a4104223d441c68bf084df347c52a8a510fe629b42b2914d0fde29d489f80710cbe1ff46ad8a5922a6362c3db8a3d0d6e29040278df91c1a034c22284771eba126c47588f310ae16d4631885912e6041c3388d1704de04e28a9cd5b0b7a29628a6d14d14c9268601189a0a2a3) (ReplayFast.packedGroup 6 0x265449a898d185a06cc4fc80a7012a024c4da8097148a1f8c3b087bf1da217dc3e78643058a2e646064a45812a024c04b8d908fa718a42fb86408e931d24538429581aa0d5a005c00b03e2298433d86fb095201b45368a690fa60a5453847d380de01c40f88a61001619ec254806d1a461cfa14ace731a6901b60f88a610df61c943e9400b83e229840058a6d0d761afc3538a71148212a4036839f072a28f4524811d0d121a040fe8f7880db002c53684a903e2298435d8a710d4e299435f8a41012a01b45228681040a088c13082950d12292411e8bc103e2298425486810446025c0388b63020e045c48887b11326262c5c58b6906f61e8c198868f149a11fc3e087c309f6110a5b1c4a9016602c40a781f114c21a0411180950126025c06980fb01da296448887b1131a264c5f98b8b16c61a3c23f84a5088616e42ca85eb22192d8e3d086531a9a29a4303902e8d1304741c3429583e229842548681040a29c451e804f178208f45248a3d14e2013c1c38383020e0fdc3d98993132a30ec6378c5d04f21f943f3813b0d1218f4259406d801629b425481f114c21aec35386bf052a292419e806d14e21ec44ca8c5d148212840f88a6100de025c340822d004a07f424f8b63023a0e2c2dc8c2987ee31625b1ca59094228f42e780e1009e35a2036c7fd03e22984037806d0d02167c2d2822d0b7e215601080fe852b07c45308a6d0d7629c43d8898d18ce12a43fe832910aa296434082950b4921560f88a6114da1aec53886a714ca1ec44c58b690d7e290411e832906ee26346168a510fe229d43038a7514a20fdc05987cf07822792254c1f114c21bec39587d280171ff40f88a61012a024c04b874914e21b0c3548e0d1482299452c84a912e630d48218b6300162944532823d012e025404990430652215437d81b32295215604b80950126410c52c81f114c21a041028ddd009e30a46ab400b9482025c04a8093208615947be8cc9009e215463784b3090a1d3400587e30fca1e240df82e1225130d63fe8e0d14ca07c4530809519f629443a687e516ca0fdc61a8a4c89531ff43a48a711c1a29640f88a610d5229943618a41016602c448b894d095233cc69e823d0726294451e87ef0b8a29d40ac86070e9a034c34687a10b1d34f60f88a61012a33ee5248d3d1a2a294411182611ef2351c705836299e71d2453881f114c21b0c35487fd1c1a12a442b88b11106214c52c8a65148215946798a491efa34f40278f5d08a6112468a8205044609f413c8f79061608dc0838cfb027134564e6911100423de2679c1f114c21aa453286c3148208f46798a3d009e09e452882050fde1a0453a86fb036533ce0f88a610d8629043548a65047a02cc05885c502ae041c1bd837d06620fdc5268c3514a112a6458885314b2299452084a1016602c404a809300da025c8218b6319920ca411e84a906f628f408385c502a2040c2da8023093d33265208097012a024c8218b6314923df4070804f027229440838c85001629325b1c38d229d1d2664d87488fa706cc53a47498fa6159404a8093012e1d2453a86ff0e261c5453487bf1da218a4871893113f2029c4da8ddb0c8e1f8c5bb8b9922291d263dc80950126025c53487491a4d1f4e4b9856503661e0453a87b90e8e29a20d9ca510fa62d8c52c860703e229844fc80b30162029c6c18a7119e6290471f8a551a2a33244d189a5134e215c6d689350fe629b42b28d171aa619243c0830b05c6189c29881b316b6358c027906a9ac7029c4da84b3096a11fc2298b770b62076c6b14d1581a62d8c52c81f114c2360c5388a511c7e295404a8093012e1fcc6648a6d134626942b289171b5a1e0486187471b8a3b42664cb6322911f4e8318a5116c6296430387cb0fa6025c04a809320862d8c52c8cc914920e3c6ee4cc9812e0254049904306d633248a78a40999307c453087f314da0dac4d188a5122e181c05a80b30d86332468a8a65040a1d343f283f71efa10a40708ce907821e941ac47d3812e0254049904314e236745288b6314b2181c6c487d3149a0f04678508b83e2298405a80b10d5a334a831d06316c629643038d78a0c7422c5268097012a024c8218b6314b2418c07090c3222d418e8318a7116c637766ee8a3ca117418c5388097012a024c8218b6314b2181c05980b1078e0cac3e889a3114a0d5406980e120d728f42e28158a0c72d8c52c902d8c0e35d24fec3c713f93966070838f06a937762e2912096f31b0c7244b6396c62de453881f114c2373e2de8e3899e707c453086c3016a02c48164b79812a024c04b8b79208633cc51e8ce3131a30b47268ed11f4e37726bec62b194933ce0f88a611cb22d8c831821d122233cc0778dcf040a025c04a809316f2410c05980b1029e04543d78a49131a262c6338b691afa2942831c097012a024c5bc90431cb233cc5328b6303e2298405a80b120c603bc4888291050e1afc362824d14da2954524856507221d3484a5063816602c486f4e7781f60d925bcc1f114c22d8c11487ab131a30b45bc4e5999e629945b181f114c201b4011846b0ffa167c2d284330b7e29543d580ff132608a46d6867f0d7e3ca45364cf396c607c453086ad1cee29346798e58a05b08a41484fa7878e1f32679cb6303e2298435680b50162025404980971f4e0a44147822904aa)) (q (ReplayFast.packedGroup 6 0x2c39d472380161c8a665c00b19951cc6005873087d7002c1f54bab80162eaa4dec00b13790166005805880b7002c02d4b9580162e5203fc00b00fd441616290f296db08f45b6510384262eb41628352a1f71ac43b584930d41437e00586190c2a01fa86bc5bf0b4542be0cf9098a0a703ec82950a58c9a4412845c2d304613ffe005801f1ffd421e2a785531a5541ae3818a54a0c7002c11490910cfe149474e4ed780163b5a829c00b21320d9400a82d3034e0fca827c2d705aa0da2822c00b0d6a134c26785cd00b140be2d885b90b86049a813c00b003e409a61ac00b070e1a8c61a869ea03b1bfc6c68e230f013fde2d98fab8196049a7d4c4850ab212ca7d1c30104bd3e46011802108f601f41184f7d9082212278fc00b08e23fdc33d867f1422149c16a807e9b8b156c55d87f3157e38e43f78dc489ef152422084f6977b1ae45de4f0b82460e2a74dc21d1d352d9e6d785f30aee1d345b34d2183923482779c6a70d3d399622b84aa9c8b01442584e33892216c26eec757157929d63658a749b8b2ae44a48ac29b870e5c5564db7847a090410a4dab8c9a43ba6d2c121013115062a0904486ff0fec198837e9b332d646c8c7a11b85363e0648aae9b07252455f4b9d849e0a32159c12102e603420c9c25d0d3d03663038ddf134a25645ce8b97133a23546d689a311da269c381864d16b2341433587810f0611440f782b50aba0b747568b5b111a23dc7d788010566138c0b080d902be0f2c31e81929ad3153c0384d6391aa1f9c3f185d905de14e466c4d5184ba0e0a51cc64d1471352e55783311559351e84e87ca9a7b2b8c1088a969a4b01e43124d2395d21c345714d21819e05da67dc7cb15f61c3457a4cf3960e33c622b8daa99cf002c00d8a249993192c3344b7d957e2df455d4cbb8a8214542b94c99823616ca638c251070530fe005801d003e006c4be4c3d89aa135c28e847a986b073c5ca4b8f80ae0a4253ac057051d29c6180806f801601ba40ac331102929b619e8a5893930e644e44a69873a2e3a51ec6a91479299636d8e448eeb1c1c69247738016065c03f46218ee6028c3ba461f8c3e01ec3104a61879e30f252cc2690191295632590a4828b00bc0a2428b805e0a2a528c33d019129360208f0a94930e6c85f4a418156366251ec86f1f5526064f18f1e926f19347c849118e5a4072454c6531a4120de3268e328ffb1db46d247e98086413a3a4c42f210d07e615c81f884af0be47d441f18a9244c20d9c1ff115104b60679052816b13542a184d88167002c00e801b003e24da058c00b003a006c00f8980812f32ec04ac00b0036007c00e89d481272aa412a8b3880e3002c638406f803a04b2036c60719dd002e0f88a61001629540368e3f14e101b6036806f14b101b60058a55012e0254049806d2086160c038839d147a170c890407194a201c452081b314ea025c04a8093016217cc7d140b1836629d43f88a6d012e025404980b11492422c532874d1b5e3e8a058c1f114c2002c52a86c5016a02c43d7898d13162da40598205052102ce6338097012a024c03690430652002c52a80b501661fa41ab8353147a034c1e08e531b1e10a20d9c1f114c2002c52a86c5012e0254049806d208602d405980b10366181c37d87ab131a262c5f98c2d18ce2da412b874914920ca43fe8a3d05220a3c102823306ae034c7328e528ffb025c04a809300da410c0f88a6101c2355c2ca8205088a1a0a3a4c097012a024c03690431b1229346c28d4a84af181c04b8095012601b482187ab131a30b46c48a4d1b0a33c2038c07104ae1d2453a47e998ce2fcc04b8095012601b482191031aad1d260d986fb0e9229643038097012a024c0369043073607c4530867d0cf608142228037149a1fa44c68bf30b1a15dc88b47e9812e0254049806d1e02410a3a4c00b14aa07c43998a6084af09a43de8a4d00da1ea412b407180da09a43d4800b14aa07c453086bd14da095c52688370e9236da036c07100da2902038c00b14aa07c453080b5016208a4362829080db01c4538806d001629541ca839f149228f42e18d5080e307c4530800b1c7e2952036c1f114c2002c52a8e3f14e201b43d98993171607c4530800b14aa1aac35e86c5148229c40498095012e2994536874d1b5e3b440388c3f0d1a41e4524407199ce2992036c06d14e101be3fe800b14aa07c44358a6080db07c4530806d0cfa088c0058a550cf611944889091148202540378a4904be1ec44c9898b17162da40388a65047a33e453487c1149a12a61fd8eb480e3002c5de8a5480df002c52a81f114c2048c5068f7907ee125443785b90e86189c3f4406d80de01c4254806d0faa1cfa522c3c113f3034c1b149b58042088c4e6400b80162942053c0d30b29002e05387f3014e29b40058a6922961d2637f81b28017025c04a800b14ca29b43a680930f7e36bc76840b7926a1f4a005c00b00e2128405b8475014e07c46108a60816f07c4530800b08d629640538445012a024c04b87f30fde29b453a85650366181c37f8a690f7e3b442bb8ef30fa5029e3a48a6d0fe21d245368a7113f2029c04a8093136a025c53a81b30f5626346168a4514d21c2438580b70fca1f8c31586291da21f0c5268b639df23b6a05bc1b30e861d5c05b8a64948b29c40f88a610e9229b464c8a650f56) (ReplayFast.packedGroup 6 0x6c4ec51738fe6482c20684451e2e45cc91f84cb0b361b5402d83211be20fdc8f187ab131a264c45e8b8b23be0814143823300de0e042dc836508fe125c025868f01a22b9459d8abb02b632b291fc5b30b6248f6673923b8246125c0255173a2ce45cc2dc523995d227f455f523795f21d5c57b5235a4161054918cc292461482e050920aa46317b4051809f1bd617bc9188deb0bde13242d087b50fe948c62f6809f0992168417a82ff246248ce26583f7088a1ed420e836323a61acc8ef8205050e16fc02d51d381922b9c5718aed15d62a5c557870323a548c62f6809f099248be91585a0a45b2d043ab8b3aa4571ed43fb45ed8f8617b2914c01b004d2dd611e8b74a3df2d2457e45eda41a47bc0e589fb099617b42d851ef99ae47ba264c0cd0991489e3dd87f8a44b28243e6522388fa1fcc03e9217045e0d84910c0c915b5487e4a48b4293f711e423e802313f5485e03d807d07e5483625d843d08f112063e18480a3e3087c16c44818902482c00e82fb00e247c433b8202a417074c0e592170bdd47c63df809f241a12040108deb23e2132c614920b0bdd47c62408deb013e009401091f108ed486e504921b166548765718b2f159e3d2c596520d8f86483290dcb410dfa2d1290cd13f0f59484662987ab15f9483624092110cee483490bc7bf1bd54846240921109760094222847b19ae483c03d920d004205dc2f787bf0c4e007418183f71d32485c36391d99fc2476290bc01d1d32485610291dea4272cb47208b2aa423009423c84750cee145c906d20d241f074c0e585eea41b007403882fb0405120624084cb097647b2905c4c90b4147b631985b0a2f3421c0648ae315ca25245745115a3f603f410f807e8993065c0bb448181421f0c0518415099247b433b847323f618cc3df8480a10f032457644818142028c20b9087082a3c5c02d920b222a120483051158dae44541019179050d482e05080a3082e421c904c3f70d7e481e0648ae5220e2b9a843c0a3014200843df825b0406421c156807902ee17bc2a4854d1a5547b605087c3004a00841fb847700f6145c0bb91eca40b2ccc9028b44995b0cac65652058e962d02264c025099213ac2a4854b08ea480e26585b0a3f3194c34651f3962e194c58a44c98f8647cc05080a3082e47e431984c8a3f7453c1b044c9a3f6028401280210f7e17bc310817700f611d425d84c90aa9480601280210bde05dc03d847523ff132c8fec4bb0b6147ee33b80a3004a1efc355825b08ea080c03e82aca3f31f0c8f980250d7a11d4050802123e147de3d58b3ea3eb181c58951f38f86028466b8021004a11ec8f8c07b02ee47be1fb91ed98b217ba8f5c66d14ca2af41088aa4a3d33adc3d651e78e0629228f2cb41220e2cea8f1cb3f220e2ce28f0d1dd0fc9477e6f887e523ba4424807d00f167d477659687571655476e59f8e411671476659b8b3d0eae1faa8ebcb371c822cf2746ce8d151537c66f88b2d0ca62caa8eacb411c822cea8e9c64d149147463269108a39f2b2456a8ad31c122b428e6c60715e1472e28e8474a3931c5c162880a806b00d449551c7967617f459043f580f601f41fa50f1a1e245028e2c22906d106f60ec8643037a04ea8e1c23b0eb21a328e0c70d1a5d46fe19086b3051d46f623084d30a2a110a8ddc07f229e45525cec21b173946e6291914ea36f1afc83151b5867222528d9c565203946c60708aaca35f04842dc51ad8d5a08745cf51ab8b7e3e828d4c5bf234603ec2d0852313a228d48d3c22506d1469640f8050a34703ec86b51a18d5a1a7a8adc49522b5467e4d18d0e94532a445148b44a33b12c40278a90a337006c12e8f0aa3330e043525197878e3e9c46183b4a32b17cc6745193878e39ba719c5bb1c6503fe2d18a1101fd45fe8bf86eaa3230c54143518f84aa2ef28c6c1190711462e24d804aa3131a943b5876d0039461e092840f071545d624e840f081a45d28c2c04f1d11460e12a86b3230330d470d517f888a136c221517d888a1d2a8bdc1230b7145e618d82aca2ef103c038840d19ce0e1a8bac01d22cd45ce1c0916d0d4945c63b8876f19cd45be102915ca2db1dac3b68ce6a2d721dc41351698e761e7a8b3c49b093a006c025516584ba27a42dc5163834a0402193c28f051a0b3c19349cd939a040403c822ea2c330b4726515f873e013c62fc7b318be04e28aec39f009e2f0204bc69f04ba025a192c2cf0649456e35c86a0a2b3088c1b2515784563a74340482d8eba20b28aac0f706c5177e2fe85dea2a71e743c982d8a29f0f9c1f2807ea29b15dc2f98d4ca29708cc11e8689159d452636685c70f6d44fe53f8397158d44c61268048a25f0b2c156512d84360d82894c6fb1a31448611186808bab263461683c7065617546c45001931a30b439b91212002406e3a9901aa0030ffc619900111463972890c737131a30b461987e7189a18c44518b5b225a397288bc65321dd445612d824d0dad0f6e1ee83db00fd444e3558096a21b101c1c14cd98fca313466c4e0586ca3ada005c00b1c093a760058e9c9e57002c7954ebd80163af200ac00b002928d60058a34944b002c512473580161cd2394c00b0e5128060058a0093e3002c4f849e9801627a24f0c00b13c1277600589dc803b002c00e401b8016006a00fc00b003d274600589d08e77))) (q (q (ReplayFast.packedGroup 6 0x18cc31a919b13b2096c70a85af231131963fb8c650a462e942ce9257241931963fb841523fe49f4941844517a611dc2f7807b09fa348463286b323c649ec3d5898d18c630b445e928f0b7e056c71b919ca51f2bb459d8b4115b24a363ab8b64a33b0c848ce83f5085146769448c7f0782467470c8ae2a4f717bc03d8d210b654676944913d24f531965e985ef02b6111402e85b30b36474c94685b908fe46745988b3f161a2aa45a38a8f0e06013c6328a30a33b1eac4c68993131626546318c2d117a31bc5b48c5d23394a364d78195029d46767fd85b90b7e11fc7529245251a2c3c8ce8aaaa51b4a24946928ba5162b8a944d289159d4a3619883fb1c322d9477390ff20b631341e58e7f007e202a945ca3915cd4a265698ea3146149f6941927d09961b2c23685a123a64a1e1c29285a22a03d40235283a3fe11e2940c7571c2d49fe5328afea4fb2f4c23b85ef00f634841c2527b9c322b9a8f1caeb15ae0fec8f1527984222b0a8fbc8ed18a629948fb527780da2c5a93acaf51bbe2be220ac7c3082949ce939874d0e8e2cd2939cb370eae2cf2938c6bb0d8e11da16cc2fb05ea0b62937caf90dfe2bea181c3030b6149b656783911571498e5848f5d1515495e35f86cb08ed490e3ae89809caf2b4c37f8ad4882b1efc20a4b6f8b2e2dba5becaeb1b122b0220bc39516d9105620a85e5082d0c0e0e9863300e2007c18186a48bdb493c92187ca882f17b433b8415088a2df40118025087a119423587bb24ae105c35486c3246217c41fb836106ca0f040698e570f9e479272bc9a3122e16549318b16882f19dc72b86d70b6216e493581cf23be049c20b8071028e0bd4143524f9b122afc6c68abc9caf16e40e7924f1cae477c03886a4a49f0fdc927526ba4b616e2934d1fd0c49495e5be84150f7617b423586770a460fdc35f86a724ad499e5568ddd16c9498e8838b14a4af189490391fd834a069c1b34b7d8bda105429185f123fa185c9318b7d08e219dc92b925f8d861aa40648ae715da2b945748add1c46363292bd2570ff12df630b859d08e219dc2f883f724be2df28efc0a123bd2df61b28b7d24c1497e356859d0cee0fdc1b2925ea4c710548fe859d0bda19dc1fb86bf0d4e0d949034c598be20d9c1e08c58a4c32cfc5a38b0d16722d0c8c98e239c4638228fec415199a2dbc8fe525d95be294455a4b7da4c61eac4c687e5185a2df46c4925c8397073c0e580d1013149061e38ab0a40716c42658523240611f22f6c4150bca17b290fc1cf070d48368e99209a29e0d8a698c7031a6117b620a85231fca17b4901c5970b61477e0518416996f32dc5184c598f56263461687cf15fd17b61fb8c59082a148c906920308f910563df84148aab3b5c1b3448196622d1c90f8b38882b1f0c3dd8415248217b4240855508d611c490486a923be105c051809b093e37e42de80cb0b69477e20685bd23be48fa8c9caeb167e2d1c5a19193158148262f684150aaa482433b847324ae0fdc93091e324c61eac4c68c530fca30b45be8c23166a1d3459e52618cee11cc92b83f70d5a497e0648ae720422ba2904c3f718b2482292bc01506c148262f686a72411308e8838ae506560f1c45f8fa68aab10542f686770aaa1aec35486c30d82308c918525196822b6459d8dd9155548ee3e78607162e39bc58c51978656465a310c5b90b62171409645558aaa17b41fb8c590c4130a658d8b3f18522d1a7c0c6ff1a6918869208417014637ac17a82ff0cee0fdc2f784c906ca497c33b92070d8a328c2dc85b1025a051c143457595ca3e0454b4555882a103492085ed0902494436092650aaa18cc8bb45558d521b0c35d86210d8217bc92b923b1ef234842d6807b0aea1552928c3f718b2494292fc6a70d561ab493285ef02b6421c93087e50f56263445e8fc5195a2b9c3a38ae8a4a317b433b9241082a120492a840d07ee494490491ff24be056c2f792658a2e10fc23a525fa4be498e59d8bef1689497e92f87ab24c148ee2d9923b0b6149865758b3f16862b0419586ff232d497e4c687e5117a2df4656925d95ca1d34574525b823a048c02385cf087a16c2904c5ed0cee490420a92552411496669085eea4af339c65185b8a4ab47ec28b925386ca13242f75251a4820fdc8b3924f8b72306e1c08c1aa49b2bac925ca51158149268a78366a48f2d1463b8b3a98532c3459c90c1168510566148414a46b03c4068522fa2220e1a20ad241082a028c6f585ef0f7613249179234a48b04bc4dd524395ce1bfc5745241814237ac90752358bda120420a80a31bd617bc26492350046033c33b85b9097611d424f92170d5a0d9c9105235882a0bfc181809b087a1a941fb9172a463421c9058a5115be48565738add15ca4304574520b957e2aec5598abd21822ad25e6cbcd139545ce57c910715ed17b63e187bb0bda482c240923522e648549188416a42b30a490a52339a7a2aba90ac40d2416485491f84cb0b7a1b3a90ac40d24160fdc91f8cdb22ce16f436c8255183537766ee8abaa2e748d42f6920b090245cc20b82ff05ea1fcc90a859b24654856905841705fe0c0c92085a1242a12ec2318bb90196026a90ac2f505fe028c1fb844519461b542da8fab0282485414352418d661684352843d009603d48e95173a46a17b424083f718b245ca8efc633003e) (ReplayFast.packedGroup 6 0x2cb201ac38b08f6137420a80350d920fd43f9922087eb1b1c93887f30a4601ec5e9921707ea166c1b143f5a132168407a8e6b0c6a18cc24f85b520e6049a01ac38b08f6137420a89af17a611dc03d85231cd20fd43fc85bd0da616848988f371cd618d43198035093e0c542da813f085139a65e9847700f6148c3da86d30b423e8494392c4935f13741c586cd22f21fe423d846d07161b3426e914f135e39a42ce90df06d2087c89bc09b013a026401a4e698ff211ec236914f099610542d08fa101fa01fc1b082c9059e10a48f881e499af25245714ba594a22ae223dc4dd071611e436386cd0d6a45e41c584dd08f21ad436686c708f62e9420a844509fa01f43fc8cd70f7e486c9479273226e48943e592bf03220f245b28e690fca271c5238a0b0c563b6a8f0cacf07f6478289bc9a311da25349448b650ae9335e66b838507064af489b92550bd7189c3df928a89bb1eec1c586bb0cee137423985eb0b3a4a4492f52e395da2cec970cb451e7e2b62961ca51157e2aec79f8aaca5831d34348525f8d7617c436087bf24bd4a4692487f88bd713741c586c10d521aec20a92c10f7e16f42d092e10bd63cdc07c92911cd53cde79b92c30bdd4b8636086a9070a283477d85eb024a3cdc2f7863314494b4e5498d55155917ae0f885eb20c14b0626e84730cee47ec96052c59cd64b0e31a86331f56127c2da52c187161aec3fc44dd871619dc20a84dd0f7e4b0436086c30d521aec91852c180f61b049328ccd0d861aa435d867724021ed4937d2d31cd53c061fd91ce9cd749642d94c59a42e0d8225dc4bb16292dbe3038b448977181c59d438b8f760e2c29184bb0cee316435586ad199a167493784bb18b21a9c1c586ab199a16743568b6f0a4617c433b8445258249240648add152e2ba45578f010aca357c4c9862718de39ac25552c18d4e17c457f87ab131a30b43df8f7698b30e2c5b78523097619dc3fa86bd0d7e33342ce8c5924df2bac064924915f9316662c924901922a5c5728aaf1e02264c5c587bf0bca2b9c929c5b1248711fc4544c598be2316406487ab15da2634616922ba4821f3a903c11919cd3dde93787ca87171eec1c54e059c2e2b6a5d5cf770fc50e2e25d86770f7e4b143fa86bd0d4e1afc1c58e0523c611148f491ab17563a945728b3b166a2b445838aa315121eac1fd8331131a264c4c58c2d117a31bc5b48ef920b63d745b290ff189a157c92151e981924b0c8f44bab96da1d5c23991ab0f561f8c4c98627171615d44548e171756492423f8fab0b6d38161c584bb0fea1afc35386bd258a1efc33b91e324ca4b0431385ef099238143d88993171615d492980c896db2b9c5528b6d15a50e2e25d87f50d4e1afc3df836b071603249038a0f14962bac5738a9715ca2abc3ab86531e021f8c4c981bf0c562e2c8e18884871712ec3df92c5082a19dc3fa86bd0d4e1afc1c5847323f62bf43df84bb0fea1af435386bf082a19dc962838b0f5611cc33b91fb0d4e264c5c58af915ee11cc33b91fb0eae22a43f1847f0c4e48ac2d8438b8716189c90092df81922b9c7208ae4a4033bec68a438b88ea01ec93292010bde34842dc838b093e028c13052dd8c4e12b296dc54f093d4abe93989931b5a4a3c3f291cf07f62b9c9578adca5b32b947d38abaa5af39bc56a5253a4ca494a96ac6ff0f054b4e3138e62a5a32b9c67c8ae4a59f2ba45288abea59b2b9c5288abca597189c2f740cf819e011a964c8f112f14b1e12e9294a58b1efc25d80a11bd64af43fa86bd0d4e127c60852c397c615d2960c7ab13262e2c2ba8a2d0fc64a843ab8ad2a57f2bb43038adea57b07440e485eea5474a8c3f152b994a24ae295dc3c725732d945564b6d86620e545b652b7808e01241c44f779eee2bea95ac3b3036e0592959c789057e1e02958c3b7076a0b9c14f5241a4822b6a5e5cbcb13854abe5728e0915d14ab6070891489771eec25d52aba2d6085274cc33115ad275604a8e9913a94aa606580469cc71f9c73183fb15ce349c57452a787220e7453d52a595c62d9456752a3a5421d3456a8a2d15d14a865728a2d15a100d600d8c3f0166007401a529f95d2362455f529d82e6026294dc70d1f4d4a665ab8fa6897712ec3fa527d8fca49f45735297844a0d8294acd610d494a4e567894915a944c61c28383019644c2948c62725173f848eb5287870a0e0c140824d0092032c1b2520d84ba483225dc7bf097547c607e80f5229e01fc8f88098a31303245758ae3152e48cc5578ae507364622941c3c7076d467e2da80cb13b12db61fd8b6ca3131eb45c88bd89a9713241b34c659bf6352a512ca25070912ee3dd8c650c4e10542229189099612ec35886cb233e49ea93ec3fb15a5495e1ca8aa4a13705641b184252135466e8f1919b1d4a1eb28cfcb7b0bca189c222919f08da16848e9928723ef2bf43d5898d18c61f8c57c8af50eae299459d519f8c4e11148e9925716622cfc5a38b1b23ee467a92bcdf10fc6477488482051a2941ce31986350b6a048c512ca2520e6011a8c4c627088a4624359925724f7478c3d5919b931a318c947919b0fcd495e1c285ab0c6618d424f85b5024631c45125189888a189c36a9189241b3a5c3d5898d0fce318c8cd919d95da0fec56c519ba5120fec945518988f246242cd91d306ca0e0c0fe89aaa313)) (q (ReplayFast.packedGroup 6 0x8cc3f189c515462c1c77d920122de2a224e2c3830466189c348847f138a16c2611c7bb0f861efc611908685030a046924c5998b23a72692c7c30f761efc57d8adb15fe2bdc57c86ff0ca61eac939898d242220c437683a924050a0614087bb0f861efc92d86bf0d7a2db493d86810e5e1cec692910aa4f708ac11187c30f7e442c86f8d250b4a01fc7bc8d21255213bc96584aca2171efc91b910aa41b2b943ab8ae6a2171efc9068a9915ee284c52789cf15f22bc457786530f5626344c98b8b2386307445487e5095a120c3f48faf22162002906c7c315b52db65b6928e85031eec3e187bf24f61afc362927f25760a0437d920d15623e9c57f42818d7e496c340828107064bce1fb9202a4f71eec3e187bf24f61af46118afea5e303d42d252ef967a3bd43c052ed95d22d9456a52e59d0e2b6a4abcc9b12ad4b7e308860f19e94b762e48b4c940308a45008680822b045402352d78cea1c9c74e52d181ee0da2963c5310a7625cc4a688a8898316e426085b2a5772bb456e8ae515d22b9c3d58bdf1c1149fe93f87ab24e62634616928f25762d9496b8ad2a55f2acc1c88ac8a51b2ad41c88acaa4ff49cc5768add15d22b9c5578ac50dfe0e442b29094a4f7421c8f4836b01924b3496786ff24e6272c5258ae5152e2abc329839b0f5a42543f1898d13261f946168b8b037e39bc6c691c30a122982692c0fd1a4949ae1e3832b076549a61cd839f14f109ae11d826aa4a30f241e583a90de63b6a911c8f720b141ce8f18b6d96da1eaa74fca97072a2b125b6c98d1326314c6168b8b0aea49445b68b3515a20cc41fd8e9f117e1f3274fcb3513162b445b28a2714c60cc4928839516d243fc416898d117a30b41fd905b13c60f2c9118cf50c163a7a5b6cb6d1bb222a467c9107138e291c564848509060ffc52683391f0a15ec06080c520e6457c8d18a7aa4b719cc0ca525195462a949468a94a447298c51389e3166a2b44384833121fe2d944168cf49847363c3d591e90192264c5c5898d185a314c4e58a4b15ba2b9454b8ae725a21d5c61188a90fc611fc29d84830c4e06fc526832f0b723e14083811d0182457c53e4de198ca2ce459f8aa915822b5c575838d1bb208f41fd8de0a423263461687cd15fd480e93987e4a3fb189c9724fff9b5a38223a2c6530e8a36343f18d47134626942bc857b129a36b467c85310fca100c5af4e9f931a264c6168b8b0f9649426cfc607160136564548af89a4b437c2d24c29890a2d7a4fdc01b1ffd0e26203838893cb0f346ca49afa20a1f3a41ac3cd0f9d18963b088a289bb228c44b830e840f081c266c32d046e20d223ec4f3003d105603e8d2482ef2ce44548b3e806b05dc2918415032a00d43548e9f13c900d63dd8195082a05dc3df87c3006a10f490186a708d61ab433b85230be249a49269087259e367c966419593f606540bb852308fa10548ff41958f7606540bb852313f626bc3e184dd08ca19dc3df862523fa49aa0cac7bb0f861374232843d004a27ec20a87bf099a16e4614925b032913363df89fb0f8613742328677082a05dc35f852324d21332906d2111345466e2b28b00a0e72a7411e8aca9d3f3f9483049fb82ee165c20a852313f63f942d84d4b8096011c2db49fb88d641ca4f2c6a90d6a11f24d7c6bb0d8e11f21fac3f5160917965ab90a4887f2b045a38aeb078e26ba20ac5e502ef41cc21f843d02ee1efc3dd84150bde1f0c8cd89e51d3e47fc6a589fa9d3f10f421f80230cee119474f926aa3ef430456f49278992249c1b1519b804a1f0c35d86c70d92488c4f2c43d20c110563e189e50c4e41cc3df8177082a466c906927b23ee1ad494551f7a3ee1b4c6a88e62a137486c84d8b44a4f719dc23286a90d8649ac9008e62a4d71aa43619230a41b466c313843d08d6118c8fb86d3258e398a8fbc6b72515474e1308382a33718cc31a801ea313154c3bb50b18c0e2b2a84dcb41161e2c748588b3293cb05dc3df87f30d5e4b720bbc17709971eec3fa4195a55e1eaa0bbd073099610548ff843f0f7600943df87c30bde008c21e909b032a1acc6a5817700f208bc4f291d2832b1eec2f781950daa352c222892718fe2bf43d5898d18c62bd493f8af8a13710fc3df87c30bde10f4011867708d61a9c35f84cd1d3f27946a5d2bd182127964938d4a899b10f401280c915d649ac8f444cb8f761fd43df87c30c4e41cc22292df241a1ac48fb84450f7e4b7c35886cb2312118426684cb087a009420a914f0b6a279484d8b7b1356067474f509ba312189c8cd813f03c6426a906d0730f861efc96f84150f7e189c21e844524f618cc31a801f0eda4834352527b888a1efc31386d50c6618d400f8c7124f54b7e313867708d21a9c35f84ad23f64b7a975c6fd216319343a390b0a5d32ad41088a9ca5cf1fc457c52e5967e349c5a152c595f2349c57d529184a20c12944cac7250f0e5454c52798fe602c24d7cb3f168e26bc5985271967e2cb455e8aa515a608442c5526f8a9e154c352525f854a080a92ad279155548863a38b44a3e32dbc58c513190621bb2839c7c300693cde1ec90989cd72bd4734c70315f12f4e3038b16935f29945ab8d0688f743d4405438b81a6245201ac7bb09ba0e2c20a847b006a1ad43578bd308ee01ec29187b50b421efc93783850706096c95443f59a6a) (ReplayFast.packedGroup 6 0x41de742880aa04f006c813452f8a5e1a2a839cd5d1da5405e48085669f331fc452742e19f321f9417082eb04e93f3e2b386489f8306243244de7892212348bb8a0d144908ee11d8761228129862888668935f30b4631871721f233221d6c04300821a3a0cac7bf03290cee1e79124832b002c36a877b075a0cec5968aa514c226bc0ca92e71bce2d020cacaa515f21eb41cf81951515379e59a87e30ec232944f38a2b14ce12844c6899518a6318c616893520aa376c6f38f278c1643da6f3c06b16ee241c5ad85671bc32e6432349af965a37c497389ae972f0b246f349af8f562c5c5a089e71456299c19e898d132a314c6318c2d126a38d468686071bb641444d74a6186762cd40058b2d075a37c436a92e70f5626345a08627154a2e5c5308395073e2b4c78b8a8a94c3189c4c98b8b1bc22a942dd8f2715a629848ff85b3091a167c2d18123008e185488a8af89e4f262c5b48993171608f4347837d08fe041c2db4de18fc237825cbc627172e0e541cf8ad318862a2a5cbcc63162e264c5c590f5187641545f989e71456299c3bd8b97189a18b47938091041208dc44e90169e4f18b47e04b9798c641545cb4e3588b21c5c3344b97962e279c5158a670fc2478a19dc3ad00160cec5518b2b172e32bc71a89e3144e298c19e8c63185a42945328ddf1a0e083c28681911c7b203446387e30fce1d6c76d83d0972f2cac2e887ab131a2e5c71ad07716752e5e4f18a2714c6318c6168831214a29946ef8d07058214340c8806b19ea23f41d38b970c5a20b21d3c53721f90cee1d6800b0daa1d5c19d83a70fc641ec51f89bf15561eac62cc98d1326318c6168b8b214a29946ef8d07115243d488382c10a1a064482b43a78eae37c42508c590fe21f8c52787ab074e263262cce4118b229345394c59995e37c425087ab074f318c64a8993171633e41d388a8949b32bc4dccc63185a44f21d3d1070eae06fc29d8831047a08ec0208091106623444718405099a0e9c48644cd8a7610dc24343a786720ebc526843517250cee005833b0fe22bd219dc00b15421d5c1d68df10daa0cec1d3839f15ea2a1c0cad09925ba453c2928194874f1eb44c98b8b1bc10cee19e84a106760e7c5438e35229633e219dcb131666288c52f89df0eae37c43d687e3131a264c5c588a92386376460e91070a761fa40df8faf1066243447184cd06760e9c03644cd801e121a1d6c3ad25ce0eb483b83ad0fe2002c71e8993171633e488387570fc622a461d898d1062318c75c8df10ba22bd45588a990eea0bac29d8fd514da29241088c58875b002c1d68a3714e62cec5998b41155648b4561839b0f5a1f8c8788993047608f45c584cd11510eb60058df10daa0eb44dc8b2d166a2af47938aa49f13237422d4f2787361eb44c98b8b132a24d44c68c2d18c6292438b871913ce28ac53384a10ef637843af8e851e4e01ac5cc862d120e3f3a6f0c7e31f121a2a4dccdf120e637841b585831be212842e88757137232bc6318c2d106247ac8528c951bbe341c5cb850d058206443a488d711ba23d4035808521f9479e3ab894b11521f8c7c4c47f0c4e29824dcc75714be288c5508ab907361eb43f18993171622a48e184cda20e14ec0df8a6d11090eb66f883ad14ce28ac4f38b2d166a2af45528b170736292410887ad0e321c5c4c689931316318c6168c6718762e2c8f589b9050611441cd86071d0a3e2441588271126201415084cca3c71eb44c98b8b131a2fcc3f1868b183a1f9429d81bf1f813c9e3af8f26875b37c41d6907395462aec8f38b2a875b37841b587c3075a36ce4a58cf912ef36cc88343ad8eae37c46318c2d106225dc38191eb214a377c68386ed25d248cc1d685851f0925de3ab89df154247d43d589930fc62e2c31691c312ee441a824ce35115137863e191e89a4b08448524c598fd219b4382888d11ee10b484984e3172529862dd85b092ef1f2c3e78ddf0e12297c5308ab88503041c09d400b8f761f0c3df925b05022ce459f8aeb12ee002c36291e314a22b048858c2318b2437c2194c59968e2cfc5a186ff1a1a2c6a611c757134625345b6d07923f12716246804a80171eec14087bf12ee1f0c92d86d724c247f4114868123c60d841b28c591d3a442c1f3800b0a3617bc69084c9081e0e124bbc7c305022bac3dd87bf24b61afc35e8b6d24962bf488589c51d52437c978807f13ba088c7bc89771a4213bc77185af0bdd271692d87bf0f760a043e18aeb0d7e1af45b68b39167e2d1c5378a3313de2c6c30387570ca61f8c3f2862b07ee27144a58c2d106249443e74b6d968e41cc6f042818f760a043fa45ab966e33e459e42818d7a1afc14087bb0f861efc92d8c2316da442c3d58d25245a412475490df00fe27742cf85a504463de469092a909de16ac2f750498f7e1f0c92d82810d7e1af4611877b0f563494906899318762634616920114c6289c4f18aa3160e2cd458a875d0eb64122900c7bf0f861dec3d58d25241a264c61d898d185a1d5c3af876114ce28ac4f38aa516122c5c824c6071a1a3be473d87cf0df602441e48681113a4124102830f1d4145be8bb8384a2af0e7c545510b80fa455a692c7bf0f861eec5b687e30fca189c1fb838507063494754873b1a421a04115822321be01fc13092f10bde13bc04d4d258fca264c5c583f70706)))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc5828fff1659328617f826680ef1d345a24015801601dc00a925b23ee005403b925b2216437a00ac00b194201dc6ca87bf0e7200d400a4ca180ee002c6ca86d30b8e32843df8739006a167c2d180f50c2a49f48a790df0bce0d8410f9137091a110a93ecaf524e62bfc4a492ec994301dc0058ca12453496c88590df23ef1ed42cf4ca1801601dc6ca87bf0e7200d465085c72292167c2d186150ff244548fb8de720c147de04f840f23a532863df8739006a1b4c00ace0d0c2a437c00a87f88c4b007491440778f7e189494787bf0c4a2d043298d95168a1d3400580770d862aac3608b0f1fbe2a440278565194118963df800b00ee1b046ca86250e8b49cc97691f713a6294c5808add1612367c56486ff06621d128fbd27325da49f48fb927321822d9456546259b2a1efc00580770d8241ec3128b091b3e4c266118d8c9943328423f93088c4b365400580770d821b0c3df927320f63f7c4da8f790246189437f8c230f9a1f2c1e085f106c604040cb85ef03e24c22312cfdf15ce279c5158a67154a4a645458ef5009e34dc38a8713261211fc25988eb185a18943f153098f6a16c2650cca10d1541ee5748b3d13d628bc5358b1912a3308c98444c1870a0fdc88340779b2a002c03b84c10d9a22d63df909a898301dc599864b1b2a2d143a68aed00161b4c55587bf0b82130490d85b1020e11fc645894b12a2318c45a866b040a4c2c83d8ad880ef002c6ca8cd700ee2cbc58993150d9a2c143df90c116594c566ca800b0da61efc2e084c123c216c40928de715e94c4e95489aa80ef365400580770d9a1efc90d8db3929248446fe8b0a80ef36543df8db312922cf44f58a2f14d62c64553807715a936ce6ca87bf1b654b2e00d92ca9a0708146814cd799ae2ba26d9c9491b662cf2988c7f315ed36563df8d94a61f07f4024507b847a0dfa512d1771449365600587f315ee002c3f98aff0f2600d400587f30f6a1aec83d859f0be2418423f9275134625346ca530d9a1e2d5c518530b9fbe345283dc00b0d761b1c5788af515de41ec57c53099a1a1c24686870b0c4a390283dc4570e0641ec53253078046049a982c757162d005600a9296a6070e34560530184561a0297fc54d09f14bf61148364a5f70b4c97cc19900fd4bde3258af694c3143453052f59572192c55d42cd8aa21534221809c855b0b341564e5f8ca6397a973ca4b21e507160e281cf02ad372659b8b2b0976372296cc31b08513ede69187ca87c30a6c7db42a587c20a92965c01d003e24aa95dc5a513560d9410f90dea5332f4c5a0527fa4ea47d45e98d0f15e149ee577845715e9498608b8046a4a31c3c67a807306ae3cd4333859080171eec005524b955e0e7453e52238dfa2be2139cc4d04e526163258d2e868b30b43e683451309413e82790de8017002c3fa5213869219b28dcd1a323fe46e484c51918f7e49ca67fc24b2321067e1c88cfe833b06740cf8362a4232c644a48b1ca403030407351ff8b923e828dacf35236a2dca8a9c47f19110a96152821f22a547f619588949e8b318c6338f45121947ae1128286a3d3223447b909319f9476e1a4891480171eec00551d59ab638f650692b6832b02bc055864882ef19b4287871c801705dc3df91db0f7e05dc005921302ee1efc8ea800b032a1b2c0bb87bf0f8637c48f58a63144e278c5838b3515ca1c0c3d5898d18c630b468891e91a0e3e9c1e58e3ca3d7002c0bb87bf0f8637c465287ab131a264c6318c2d135e2e2c64a83ad0fc61f9c3ab920d14ce2d8a8f4c7191a5e0b043e6513d84164ac262cc3490b212d8e5f88b62887f208c57841778016065436585d118b228cc5378b3916622c345a3864b0f7e2cfc3818757227a2b043e18aeb087e3e9c22a844b134626944a6895902ee1bac3f2853b2446138a8f1c77516ae419a89ecb390eae2d1c3e18aeb1372252c67c87e516ca08cc1fb838315ad34262ca858d01c63422312c62b0c5a3be45b18cf50c4a1f9262cc00b032a1b2c13485d10f7e37c462c8a5f14462cac8ee8b05165a2ccc3d5898d132620c45c58cf91152441c175853b0fd2120c0df8833111a23dc43e8cfd03ea09141fd836f21261c2c15b88d898b31efc0058df1032a1b2c13485d118b228dc5398b3b16822c3c91687ab131a264c6318831171633e4454910705d614ec3f48483037e20cc44688f710fa33f40fa824507f6424c38382b50cd531663df800b18b21eaa83bc3e1252d31666f8898d185a1f0c89e90770e064b644c68c630e062fd46168d0710621d5c62c91070dda0ea45255077931a30b45738bf120ed44f64c68c2d18c644f44c68c2d15ce2fc48f151e7a5ca45ca8f1c993171626346168a671456279c59a8ae7135e43d4315862d1df2202a83bc993171626346168a671456279c59a8abd135e43d4315862d20ed452e8338cf4920f03b41b246d58c0e260a0cac793032a1fc44834195806a06540058b3116721b545a387bf22962cfc21985f11bbe30b48f3514b9636002c5988b47167e1c0c5548b390f862bac8a58ac1253235928a5c9ef146629bc59c8b3f00ee2b5c6d9c9b91b6501de381864b1bb2252c6318c2d21b2299471a8ddf08a2184403b4d3397321912483c19515f9159e0358b77120e2d6c2b38d32a24b08cc1c150f9a0aa1c6483d50f78e2e38d483dcb571a19) (ReplayFast.packedGroup 6 0x4d96249904496c312645b0536384a60c541445361803e00749a0535f8d461a741808776a6bb1adc12986a2a6b71d1c58b44c38f6e130c147535999e22c229abc6a314e21a722a4c54d0a921a729aac69f0aa21a8a9a6d34d15214d4e32986eca6a32b8c5728ae912922bb29a7d34b0cf6146c03f4e59865239629a6ca89151a2524543534b8cfe0b5433d4cbba51e2b42502ca05253d17ae65d8442897712ec3f987c30bd5360e55d8ac31b062ae29a4c0e106b14d1e4f38a2b14ce202a9a2c9df1446297c40553438a4e1cfa9a0c04b008e16e299fcac315b20ca45618ad915224cf61c78d56a677047498f8efaa6730c5c128828ea66f2cec599864b175d12ee3e184bb0c4e1efc25653358d923122999c7a500714cc63818abca65f0494673532d862e0a3a995c73b0cf54ca626b84d50a3a15ca6e4cdc916754a063619280a64f01bc1934411882231c2992cacf15a61bf456a53238f8e1fe2990c2f7051d32ce08e8cb2a63f01c41c348ad915a1f3a98ecfeb19d139a67348afea423484458a4e218e5a388298dc07b00f21cfa98cc079045626f298bc6c320c53cae76b8f2b06c608ac07b807ea62b1a0401a867ca617207467a8053041a09f2984c6bb1be94b9e0ed8642a52717346274e298d8e38a2947d29315b14a0e3629062a50308a497d8291051a0bcc13345eb8bd612ea6c2cbf3185a36144864d6d9ada354a928c7f315d1257600d801f003a2572290c5210ae5485618d8227171d482e237807ea3d7038c304858e868b00bc1a248258eba209272ecc331cb90c0e24d83028bbf15dc2ef42f187c60bc2828ced320a1470e38892508acf3b4c2b34c0d9da6303276ec75b1db93dc663a8f709c3b2fd470e51b393964b9a26ec0ad09b908fe32b823ea35b00948d6517f8ca6470a4fec32b13f9278612e89e0a1fb0c6c8f542078cae081a84ec32b250542062bb9194a0f70e6c84049e984ba27a27adc40d18e10e9e28083a69dd7140487e4e478b3a3d6a6c8c32b0c0e42746c4423f8ea208fc34649518e9e2d6a3acc759048647e23ffc0bd256113063f78ac689771eec6c880150f6e38fc2e2805b0ffe4bec4a887f30f7e12ec59d8b41251e47f4260930b1dd616b4023822b24161d1633d8e47088512ee6c889510fe61efc71f92730e8a12ec59b8b3523662c1a3a2c7bf1b2200544a887f30ffe4bec3db85c51c7e016c939874523fa4c2c7bc8eeb045616b4023907b22fe181c9848ef51a6e1bec33d920ba4ca11a48a7807f06c6065c8f9c1a50bdd45fe5418b01162e47cc54e919b0dfe38244b9897110ae20c48bf8f5ca3fb08a41b08e8d88460a423a2c7f31c7e1d12711d2fb04520a44146831504cd254657f8adb15ee1efc5788e2315f2273c5278a1312a1388e9408af88fff364400a87b70b8a38fc02d91fd0fe61efc9398e2315da2cec51b8a73168a2c3c8438b410aca296494787ff23f208cc147841f07051ffe939894d12e64a2c73d87370f124acc31587fe9c47364400a91fd0fe638fc3df87b70b8a388c90a8607241617b41e3832b1346269448b88a51b5a3a3407083591dda1652711cd9123fa1fcc71f8adf162a2ad458083c70f7e2c6458b8e23247547f62e88af10f7e2bfc57b86072456268c4d2899d134e245c4ac8935186e3dfc2568af90c5a194c3ab8ab115b61f948fe83fd149e284c2bc8b5b11ee3ebc89bc29b19f936166c29136a5f7088c75e52e18a4619ea96ec7bf24754ae6102836892f720644bd527d84462e7a835c607245500e61cc80389b670e3c53f4d919b6641ac59d8b15165612ec00a8b370f6e1704583881b9b22206a6d9d06b002a1edc2e08db2a4234844589506b8fe62bdc3f980150f6e17043df8aff15ea2bc43038aef20d62be290bd22906c60d9490b92faa463230c70c5229819a065c08051919dce2a5289bc7a517132e241b1510b8fe62bc27efcaef14fe03846e34fbb8c96115c6ca40158f760052775c1231ef137160648ae49b2b3fac2c64d7f8fde2bea00ac00b002a2b946ca86c31afe294455d4d7f9b2a002c9148d7e9b2b365400a8b3b166e2b940058b2b0e1a371455d8a511f4e1b344d28b071b5a15948c887809b8b005459d8d95166e2cac386800b1b8a1b343df8b07166a49cc2b289b91f75371600a8b3b1656365459b870d001635fc36987bf0b8e49cc39c803515ee4b742cf85a300b217c430a80f51a6e155c268848d222a27626bfc01516762c545728d95001635fc55d87bf166a371459b83c71cde268c476883714a21b345834dc59b8a2caa6bfc00b002a2b946ca8b370f7e2cd49398b3b0dfe2c5425d8d0d1a6e268c775856511da2cac58390a516ca1b34102930b15a12e961c6839914f500560058ba50d86496c00a8d95221616f45d38e0d0b4617c43df80cb01fe3f7c9479273226e29442f68d7f0ae944de95c8aaea21700540058ba50d861b046ca87bf246137163618a509a034b242594ba5801600546ca910b00162e94830847f174e16f400a8d950da61efc39c8df1243600d42cf85a30be2437c06980cb01fe3f7c0a08c650ff2371418d8d0125c22bb2680ccd70f960f1c4d188a5129a0d64680868ea2171b348bc4fff806a1efc39c4ba59b2a002c5d286cd1b671efc6d991f1213625248fa4ba5802a3654967908719ae25245d24db3a436426c3e58db3134a)) (q (ReplayFast.packedGroup 6 0x2edaa04caf51bbe501e3e08af8a7fb26ac06589cca7271abc3f987b70b7a47343f68f60a46b42c456c5217a7fa2bfa85dc43d217546be42b8f5ca2d33a8c56c4dc1963e2ca43818b2294e3430c2c88475961e115c599412182421abc97d4121824211d42d4c49b1dc911d6090878d28110f8e57f85fd15e107a67438eb482431abc024894303d204849ab801b14e212549b793930e7603c45db85ad06c60664068432387c60efa090c6af12864c5c98c87f3013e048419191af08ea21bc77e916883d31abc024869f0d461d0c3b69167024211d439d8dc103d111d60b3923483d31abc33d849518921fcc3f68bb7024216f42d4847500f607a40ea8171242d46be090869b04be501c8d754098d5e19ec3b6876b212210f400f86a304be332c092940783a60e12a02c6c90f6d4c7e78b8efb023a32e42a78e13263d500e3e587cf0a0a50060c19104a7ff18a456653fd8bee4fee3e18af29f873f0c61552238faa19f27d5d3f31f553f965748ae3191a2b927e1c7ed0d861b3435b87ef1fca274470684450f722bec9398aef244615944b98857095a189c7e190609fcb1fbc2de8fe50b62189c3dc84aca4472bd49118d18a7ef17c47064fe580fa3f949fb53f98aca1bf43c053f78fae38329facadd1aa62ba2811c5bd20462e9a9f9c0a103a2328e651906081ff168c07f80cb00464fc65d392db0b694de62e59378a26b1c3c89a53ed9fce108477d53df845601fa9dec483090a2d72973c5f925cd4da67368b290be62c72905d0b70cb21c6a87ecdb5065a1c6c817c65b12193e4684c80fb0fbe28d423685a69a9703ec6a54e538d6e46026a5ccd5135533fe68185908883110427cc54909f12f4690a920a973b320c5a9840f17291e4602b93e902260c848df8b8f00de07845ce807905a6089c96c81c5039e17240a781031f221e4434d84bd06391e4626987911d252e7602b8113064246fc5c7824f173a01fc1188bd1261e123c23284d30f2a4f6a5e8c0eb1ca52e7603d807d0ade08c4237873b26d2134a089c5c3022527161908a748bd71eac5f18c8884cf015c9de828e8227044c02b81551bde03b40f08267138a17ac2db848d1a952716133811317a1099e133811300ae055407d80d3138a3ac42a785450d8a1b2c35c86cd001613442228481242224542bb8b2916422c7c4a48b24938b044c6f781e100ae055407685eb138a044c2da45eb843633fc00e426784ce044c02b815501da4f7c246886c84cf015c089815501da4fc49ef886d07d2099c230d29700fd099e23084d509a21b2c2f54113822e047408d93ed27be011c246902f0b86044c5ce86cd00164fc49f6811727be011c246811b023a015c31b80a30a8a099c26890fd08c201fa9f8c0f727df078c4c753ed973a1b3436587f4a7c7148c90453df843632d61f48360973b046c2e18b9d27be32d42488ce6996b170c9ef8315171e086c08b848d0b5e4d025cec1130b86015c07d80f7027e32d49548b9d091a135265ac02504364bec65a801d092230f25ced2a908c2453c03f831b27c5044e2e180570d724fa40898ce70926135c2a38c7c82271ae402b8b9d0b86044c0e781e10132263c24780f709ae135428e93eba29e4b6403f53e984a60c541474569892615a426953e78f562d1a9f2ce6d0f9d4f8e9f0828f08520e0413353e18146027c18a828f00e210a29efc057131e135c26a81e30a3a4f768a791a700fd394e08981e11ca50a561ce832f05294f6e355867aa15f03f42e590af02b14f665628fa715594f5e57589fd15814f5600593891c1a12ea9e9c6330b524d7a9e8c6ad20c54eb69d68b1aa79f36cc1bb4625803e18929e6c16525614f2e4b8878a92d3007c00d801d12d14f2654c839f14fd429e38990a6a78f096c1c153c5963a2c648cd8d368e5f1cbc3cf53c38d4e1a729e0c8f719f933ce59b8cf316552f965f287aaa6c3006c9b052df82ca07bc1db4e5d98664b7c72e53bf8402097a9decb8f03fa099a9ddcad507222afa9dcc165076d4ede16482aaa76b081498a53b384aa46829d8d3ab15cd4ebe1279354a75b2c3422b8b30a753008c9d453ab95ba20dc57153a9891a40ba9d3c9bd044e01fa9bec6b926f9466e8cd8b18a74b04ec51d53a38ada1e7a9d0c6b100154e7e02b9338a5230c5c94852a79666322c59d4dc3a54e370c53c539d96822d1472f8b3aa737089c1445399968a2afc1e38ae88e930764756450d8e922e8c77545078a1a141c3205397968219345994f5f84563d7a9cac8a31e714e4e77e879e9a7f155c69f5391844219f242cc8590f550c7618e829105aa1e7a9c7cbd709694e365998ac314922aaa9c5c5491bd619ec98d934ea71319cc01a538788aa202a5b0cb61003d4e1634c8442a1cb4394214538383c210a2734ce6915e94e0659f8b310e062d1a9bfc25323414df612986a0a6f7110434e53279aa62aca990d32714e24c829bcc0ef0b45413e2e58fa101f6413c2e58b4d006a1eda847c7390069350e2b28da3211e1e023b8c7711a854dde5cf8eff045a01f423a518184aa46029bac54908824d5a4e6c9cd13554dce37d867b2435333e667801c994f329c6a953718a9e154c34e536f85ee0bcc34f42fd85f20bf434f535ba6b62c629b6c21115354dae585874716114da634d879ea6cf4d5c0388b950d3d0126024804b0d454d6659e93591659) (ReplayFast.packedGroup 6 0x2486105800d00e60d4c0c68ed8923f15dc2dd8af091a723544ce486da7662e4412a8b53243e2e5236ac6c323011a4601f8041132e282a343c7e305de1f9a312c6b714a1106e2b285f71a6d0e26292859e86fb115c54040b38b7a125435a8cdb01633ac499440a59aa6012e6548b8280771c3472640278c1e007e38487ca803b0d5c1a9818d058a337200dc03b0e86006c00f801d004e02cc02589d4808b141c2c640278162009c01dc03b0fc5009e00e801f0036009c4be874d282900ee3139360804f0114813802713f6007c00e801b0f56262c5b4803b12421a1c04ac395047a12a201dc6250076390420d403b8d22007400f801b06fa260c01389fb008a409c3d5898b16d2264c5c580a500761f8460e8389072a08f404a8d550f4619541bd88050176181c6a64389803e007400d8ce700de0e244bf4691804e27ec3d589931716007400f801b11a600ec34887e5189a18943b089211cf620ca348c045204e007c00e801b11a600ec1fb92b717f608f420084030d2220ca312d10708371f044b4437d804e27ec02290270f56262c5b489931716007c00e801b11a6029401d841b072a08f434886250f460ca419883350666355482189210ec23cdc49c86d5100a20cc201810b06f91b5600f801b003a106c312802713f60114813823d0f56264c5c587a30d1e012c673848317722572312c62508351a46652875f0a761a42312c045204e009c4fd87ab13262e2c6ec8969003e006c00e841707f6403220dc01f00360074512897e812b1e943d08d550fc2105a022c0b1003e007400d804512423f4c00f801d0036106c022892117da24ac1ec86d5004e27ec4368c3f252a2fec3f391c907ee3aa40f28c7f0fe9011601389fb0036007c00e886d187e1eac4c5929517f61b5449c83971cfa2da44c68c2d11a60114052803b00de0cc45b283fb0e8639fc5fb8c171146247c04a8f390016302431246d5804e27ec00d801f003a106c4368c3f252a2fec022811312ba1b544908b6507f63f343a1904b182e25a4965891f012a280492d8e228dab106c089895d0036007c00e886d187e009c4fd8bed1e6e1b544954fcd96ca1d0c3ab80950165106e01389fb003e007400d904308360e44343d29512fd106e821802713f6007c00e801b0f5e26344c58c2d16d2106c48f929517f60ca43438561003e007400d88d3014a00ec3dd87c30f7e30fc4908969104a2d92343d043004e27ec3d7898b252a2fec194801b003a007c20d891f16d21f0c87f868707f624825fbc01f003a006c022806f0ebe1d4c05991bf0c491a1e01389fb0f5e262c5b4837706f2263400f801d0036234c01d87e5189a1d0c7648095018a02cc343890c8837009c4fd87af13162da400f801d003600ec2e88629182e18dc3f183f705de4adc5fd832921fe28b4490841b1f9a18a44ca8935131a30b42fb8e8513b33dfc520864288370ca401389fb0f5e262c5b490ff182e18a43f182ef0e86265449a898d17e6007400f801b0096234c052803b19ce420497389830b6e02542dd80b312ba40cc63b8f071146189467a87f1187e17dc1e68cee809317cc2bb8bf6804f27643da801d003e006c9a09279004e012425d8ed1083636ba024c01b003a007c02449d9803e006c00e89d8a68316f44ec5295803e006c51280b0a0971eac4c98b8b003a007c00d9295268236b44c68c2d18c6234c052803b1cfa412c305860d16b602445bb896b0e321f3416082bd175a345c8528762a52b43d494a53418ebe4a5694a80b2a09739f400e801f00361eac4ca893513262e2c4c68c2d014a00ec6ef87cb0f9e25a41629295016643d4606862920951b563d5898d185a2fcc631801b003a007c4c186d508ae1f3c1b885950782034c7a1820506a20da482152958036007400f804b00de4d043139294a82f3c146ed8c4b202241d445151c98036007400f88d3014a00ec4c186d50fce39f420087ab131a26546298c2d126a376c68687cf1efe4722a0ac7f10c49178e2cf85e30885504e3db86c90ff150462918df8a81f11d44c38b28a81b126c2d981178236045c6678046a81716bc0e89356a7fb0e0c1c2825b27f950261928428a15b16f485780fb1ed205540ac87ef21594e4e3f78af29b332c4422b8b2926d2366293dcb2524a71fcc579520b9dca3e8e7d186a2a2db1eb43f189930c4e2e2c9294f0b9f3e3ef408d916c9d371e941ce835497232d4c24d82550d5a4d549d98f0b0092385474d932e8bbf1ec45c890a4817f30b45f98577218e1f2c2c682c5031a143c67a880d00d6211446e89630bbe02fc072834724f6482c48640bf801e02fc866845c8bbf2fcc2bb858d0a1e242c22b84490e3649ec07280bf017a243437185dea4f72fcc2c6850f1fb243f45b95275801e02f42ef90190a6e1392855cdf90b4611cc311508d98f22b427b4c5cb215e413c8d18fa10a46188a5dbd08d215528e603c8622939b1fcc4e68f690fe61fb457f87bf0fe64e4ca058121176e17045789275134623b457a8aef15f2115c51c51b38c522ca24e6d40b0fe62bc43f993930fda2bfc19e89cd17e6245c49789a31bb619043e587cf0a160b1493d8a13139e41448d9527b8fe604849c987ed15fe245c4d19408939b1abc3f9812127262edca0585c124f631242c685950aee034c3f383f727f63a0470d8383141a33544e6540b8b7a))) (q (q (ReplayFast.packedGroup 6 0x50763148b10a8372c842bb8b14a8332c0c2bb8b00a82b2a7c2bb8a9c9f932a0c2bb8a8481a3034404c411f9f922ae2023c11f008d23ee2e086b5092a211c2a990428c6314dc14e889311f6024431883a69027204c4b949e18d12047470189e09c431af47104fdd9fba032454b4fdd9d6e3ae42038a93073a3f72a06c4230f3d5006552870315414e562358680a6c31ef45554c6d8f5631b4655434f912a24f44898baf069e16421bec37d150513a62749341a2ee4cf61c28d51265d3e8e7d1869c8e93190c3a48640a65346cc63b532181ee3152058c0b10b6149f6012927ca39703c404c44b7896e472a987d3df06c14c1635b8c48a35f46bc4984c518f6e1b1c3fc40e9827604f405d80e898530094010930f0d2e19f23b4c7670ed2006a3a7cce3131a319c5f980e1073a1c443a7891518a21e94614474f81c20e740398667052a0d6c0c8909e8a5f1d3c2978780889f20042278b76a5e303e40d385a0a597062452052b798ee2cba94ac931125e245c6168a71148a431a92dc7c3074a496c3f78e31252a1b0c5f68c491386290c55b8abf15862acc53c85770c52354c498892f122e30b42c791230f96431c06f9104a52b1fbc3e183a5250e2c2c5818b0f15662c142bb83d900760d8c4d180d3122e29c2943ce23243249e46a98f331da627ac5a291c9122e268c6ed87cb220a431a93cc577126224bc48b8c2d1216503c5c18bbb22461f2c86385db14be5002711c6291c463d3a92dc7bd0ff1487e5858b0f160a25245835219964a366458f51e79c62016a8f2cce914fd474e5f9892f1aa62bbc3f18bab0e86301a052cb37160e029459551c996162e0c59740f381e6026288cc32926791d1631693948deb2c448cd87d28a3719ec37d92fb04523de411587b7013216f42d684bb08861f5426d86f50a361d1427d87f3014609841c183f709764722869d11921a547268e48b2116762c54314857722d947268f291c9260a1f928e4cd0d18462be20f2cf79013e073c8e9419d833a0792867c5772186163489180df01ae433a8e1c76107fa1f928b6c5f7135326a472650ed8f7e13dc37c4f118caa3c42193c327013e4c82825c463099d2d4623b8b510131410e2da940b0b61409e33e867b045611cc03f500d8e8e2a2a800d37126ad3f4e5888fcd95be28945654f4f8c522c7a76ccbf513bd3a365a28b25163232c686185fd1961388e5928d99160537ce205801a859b462c34e82cd26bd36ae34f93550eed33b62dc85b3092a173a37bc1d31be5118604e85250a36149c97886f707d20d8410d846099cf1d1c5a14cc7963e2c8c1378b248def0274292852725e2369c663824f0436080c66e86f70e71337635983210511331e04e85250a361186230809899531adc746409ba2ee386a04cc099013511868c58442813b3aa48a784608137027404d801a987f1d9403e87210f3e14543e086f904ae40c2614c1912385302612a86b320612fee0708211071a0ca46634bf7963617f45934b958eda1dac00d4a4d847a381a4fdc4931d25105e9be801a87c7105c57d89fb15b61f043de87c315f22bfc57986ff1c9a0f8c67649fb87c61ebc743841715f6293c50989cf20422be43dc87bf15fe4004579441787c62b1c20b89fb15e61efc3e18af915b64b94198910715ee29340f482331c0a1d0c7798dab15e92d2e3a18b6493f727ec57f87bd13a927ee3bd83e3158e293c50989fb15f21f0456d92e50662257452686850eca07a4119869f0d662a6411c90ff19b127ee1f185f719da1f2c20b89fb0c522d2a5c6c943281a16c25a5c98d121643b25a4c6291cfa247e3438c0c882f0f8c5638a13139e105c56d87c10f7a1f0c57c8aff15e6247c57787af131a265431485f7185a24d472687cf0d0e39f43858c0c923f15dc578891f16922bdc7a78bc90d624dc4a054b498eae45b2526c3e3179d105e3d283e3158e293c50989cf1d0e27ec4c9898b18de2da470b8a2d189a07a477390ff0e8639fc3138233020e031476488330b7216cc094847f149a2bbc20b869f0d662a6411a804f100a10c42584417882e1ee48b94a4d923e3ef457987bf22e527ee1f187ae92ff0ccc19a880509c237a24bec1fd04bd0f8e5639287169244fc1f1897d23522bfa4becb49227e0f8c84c83c112fa2bcc2fb8d1e92fb2d24563897d250d0f8e563928716922bc44bf8aff07c625f63df87c325ca1eac57c898d13722bd4810917320c61acc57d43e395e225fc57f8af313f615dc1f18aef0f560dc44c68457185a25f24bfcac7250e2d243dc87bd0f762be456d8af312fe0cc42bb893a93f72bcc56389fb15fe1ef456d8a258c5228b24fdcb49158e4a1c9418af515e6293457c87c113ab4b9460b49838aee351a4bfc6530c9a2bdc9e88af492fb431c57a83c1169525a67d091a30a46414a4aecc1725ca24ae3e085d58c5212b220bcaff15ee2b1c52789cf14fe44fc90c85d5131a264c4c58af3185a22f45c58b69082e2bd44d790f512ba4b943e08af912560dcc67c495d95ee40cc5638a4f1426273c8b991070fce1f043188adb11462d6c19881e917e233d444682410796057495845d58f7e1f0c8f34417958e390c57c87c10f722b6c9728aff06622fbc3d68afb082e175438f8a99102e2ac249ccdd9171a0252495c6530f6226344c9898b121a3c4c5c58b690afe33e445485611851) (ReplayFast.packedGroup 6 0x3ec2d180891e3a241c07d85cb1cee42645a782250132119c978807e920f172c010802326f2241c7d082290a462d4278ec05d21590a1657d87ef050a392264fc629184d0a161428b450112068464f8f1d218b1efc5924f1d83422cdc51290c4993f23ec8e9428595aa02240d086d3023a4fb414283868113068457d8089164a12ec4c8904f22921fbc3e191788b9b0ca4325838d1e39022657d85cd01122b542e881a1166e327c3f78b450c52474c51690c58f82335a851c1fd04c5022657d81a101122afc9498c25823a1a2477d8c251ef1022604481a121460cf457d87ef023a32148bc50a3a29224a25b8c5db0bb206042178b70a06b023404787629c472fe47a841a183422dbe35a8100834317140d0855b00ba42b46bf8afb1632068462486a9067a2c2c5068ad516de388c1fd92870f862ba2711cb0b163206845b785c50ab631243548b2f08ae2d1402e8e230b2a034c08781589c47245c4d187e70f96388c3df8a088343283455f8afb260a2a9c2e28c1f00ba1fbc96790350f86171460f8b2f0422283456a838d168a0ca4851835701a637e486b81590a46068431150a3914e2e1469287c1167940d65a28a5115aa2cbc1948b0b16321f0c59285fd0aee115c81a86511b2939c624d904297cf009424d920a97371ad45f38c7c941b171478a8b551ce228345cd4e718b8a2d5424e8f1503a64cea68ed36726aa4dc468e4d87a2ea103c35190011a3b0e048b24ca987ce10a25cdd18b0b5e3852494cb9b25262c646348b250aee17cc2e28e39165e47244898bff260a2cdc3258895283e0ca45748ad51df62d5478a8413125131a62e28e3918a31efc2614b9b867a2c6454680e115f61fbc5a291f11c622c2c02d8b9b164a12ec3e18ae927324a7c19589a3115a22941c7934915aa08147384b9b945e27ac314908117e6245c49789a30c86431c0ec83cd123d2d4e3db86bb2516189c493c7c3002923ee26186d2908f03ec85147778b8e3142366c2cd0eae4c4426144f98b7a5012261c2cd01961eec39c84f90d9a00d43dd921b098638342f887cb134626944a68dad243649cc90f92ef1a322cdc2a4ce4105ee22a227ccc2b0195130e3dd83f3a4362ccc3dd83f31fc22d121f9c7bb168a2cec9168b410b06174431392c720c211fc6468c69129625344188973273a1e042b2850c85ef189c23f9060859b032c159c5bd0ab508c6669841f1c3505ce9fd8ac6820b172c2ad40cb81964c1425d410191f631f2065c1010fe6040425d81050196211c8ad86351729032e06587bb15ea2bfc93f89a3122e2ac457886071fbd04163e184bb0196394c9728c650f7608cc57f927f134622c456393cf15610406913810109761adc0b982cd020a0a449b1805b003618d442341058042032c25d86b7046201e40828e3100b64fa4159801a859b040406584bb0d6e18cc24e884722f60b320b9c315084e107c08080cb09761adc729855b1c624f4c166935f003616b40b981d4859b1eec9ac909b243612ec3e1849d0a921a7431087430bde17c42f687e5278a268c1fd88ed27622ba2080c1010976009435b918b25fe4d74351825516a5040625d86b701324ebc1278b9b0d3e1ddc17b84c309761adc9d7824f0d3e1ddc17b805b051d032e25d86b7139a156c9e980cb02021eec25d89cd0d6e1fe449385ef22c632a401292090a460b32080c4bb139a1adc27c83f300f604046544927819648a44938ca9969e0262493c0cb09761adc4e687c3004a249c050918b26bd0fce27784f8819712ec65483630196304c1f98205139a1f0c3dd90c51b0e2b9c5748ae315da4afc3268d1ca18b12ec4e68e3126b1361e25d8ca906c6032c60980d3139a38c43dd921b2136361c4d187cb16ca47c43a38bd29b0f1eec84d87c3122e0fec90e8e6316ca189c9ad85b90c0e165423f8457218a2c2a654c7bb0976273435b87f907e6486c3e183c106ba108c20e8e1b1c62016c84d828f0f9a08cc4d1899d11da22c445d935919522b9c56f93ab15d132a670c837f02b6361a1f9d37509761eec3e1836106ca068c1f991e719514dd625d89cd0f7601f41128361229e1fe29acd35915a54bae9ac833115be2ba457192eb15b94d665678acb15aa4bac56450c590ae40849ac44f9a18a4dec27c52ff89361a72862c54d0eee4bfc04f9374a06b388c9b49287206a2d144f58a2f15aa2a9c8e48b2f06520e3448e8bf3122e0844455892f13460d4c8338b48a06b354c498892f122e30b44858bbb0b1a47ac7ec940f218a429c48785d90fc611243a99034a56f1a149b4921f1c463eec95b50c196064304591542591a6176a01cca91163a00e4587542394f2294453e403995862aac01c8b32a3cb47945784f239e462c5a8e9cb250c52475a193cfc30fde0c9c578519583ea33f2193c6c318923f0c3f7832709764c5c8ca91d3156146567e187ef064e4652a10d0810aee3faa9fdcdb315614a063618c4923ce4a028e9caf3210229fa8cac4bb15e61fb42f9862923a62bea791ca8b1646420455e4dcd95122c848ca8aba96a746243bb80a11b990c9e3f783271dca2d4c9fd43278fda1b0c62484951e4612746d8805b064d4fee3dc93fa9e4709543f787b90f7a1fb45638f2315b54fee3a18af90fda2bec6938e050c524fea791cf7316c92f0e475856517863c8a835caff20d62bc2a0fc32b11fd)) (q (ReplayFast.packedGroup 6 0x7240104d23819e07240bc44778a4611da66bcca50ebe428261acc350705329e22b87a122123394108821304163cd440e8cf50a22142c2ca84b501c20142617c6ad00152f6e616833a97871eac617833a969b0e4419490fe8faf1d7c5ed47798d660c842a0879e884b04946f3411982322b6a0fdc2a103f504661b5808f15d60e441cb8e9f155e044c53e408f811e2dbc66b408f95ba4d8c57485651ffe4eac576842526c62ba456e811915be18a4047442595c21efc57386ff0e8e34da0dec1bd15cd02c62e084950162156c02c411995b61fbc66b8c2102310e3622284b4837b1efc5704119a4a2335c159838d14fa04645578a9707321dec66b899b03790e367ff8cd70b960e348a3899b183e2ba456e8adb0fde2bb48038d6d1f6d0e3666b899915ba335c0828a9702322abc562838d18ca172c7ff89cb1496283c56d87f30fde307c5748aed15c648cc69185651a6e3edc64b87530eaa268c1e683cf11da22c47a890ff270d046666b811905a704140f3c9991e39046666b811905662a5a08cca7d02322b141c98cd71336273456d87ef184206f656e804f15d215947ff8cd70d0a292c5078aed1a463edc69b89a3134e30b43aa8853126a06f49fa81558fc22f0a08ccfff19ae27344cd8ae90ef2111408c81550b36156c60f8a9715c60b4c1b087d915da2d643268ae70f7e079a169ccd70ef205542cd899b139a156c54b87b7023211145748fff084a0b5416944258ef205542cd8cd7133627342ad8a970f6e03f408c844515d23ffc03f852505a700d40f3cae114fa2b742b28629194e3d720aaccd70ef216f41b2836305a6266c2ad8c1f045e0094a0884768233266c08285cb01f6426402e8155215e35dc08c842503cd1de63bc85cb16991de62de8a7d19ae266c56e89cd15d23ffc3428a4b141e156c60f8a970b3e168c3eb8aed1a461f2c4d289a7185a36b449a87790132096c1c183f71a2e443c1848bc28ef3335c2cf87b70fae284418186990886179c28c862286071edc4e6838309360c0c83087790d493ffe9d88adb21fa4e7456f85f715c21f1c3bd85f119ae16f47068c1f1ffe1eda9e7c1fd04594e762c193ab257d335e66b8ada811f17cc6a98931125e245c616890b011d335e66b9250a4eb081488c4cd795ca4e7466b8ae515b61fcc57485bd24e91cce2908732a7634d8c57453afa046168a9d5c7ef15b5335e5728adb0fe6335a9cec4bb18f22b8293ac74d228a36bc57051458f7e2d4a66bccd721fb1fbc5764c4f84164c446da4b7194c24512298c5651a321e2c29882e3114525862e08c4f00b21ad424a80b0811f272c2bb85f30b1e1f3c0c6858d0f96143c52582c51056258467a88f510b6283c2ed85d9017a10bc5b88163011e06b46c68643125e43f4882408f8aee176c2ec927502c6023c27252d1937a0f9c968537b8dfa1934696537981a603429bac25b008d11ee4d7847aa6c71fcc56d535f973207729aec62d1732190a887c62d221d4d663568b9d1c3502fe5f980bf21854cee19780db06ad4c463d087a51e89113e7d9866b0cd2082c22748c39f4e230c9354f1f8b763c7a977c46121214b8e0e89170a177011c0b380d088371bfc3a3841aa0d315945a24b71805a2dc2139cf6d04e514be325852e83d30dac0f448fb804a42ea0b8c7ed20d103d647d800a813303d404c416d82da02620b3c1670131048e0b880988207048c04c40eb81d60262077c0ef013103b60768098819b033404c40b981720262011c023020505e60118178804300840bc41278042049a7e4d41528323d747e452b795564574587529f953e17f454e529395222aac8af8b0ea48f12442e185b6a3cf087414382890d8a016a739ce731a3103c63df87250e3e03c4794d1b3248d03c633986fb0e3e1c943df80f1250e4da43618c490f96268c4d289a7122e36b449a8e3f0dea3cc479490c301c2479a943cdcf0ce549fe3e092a2a2c72adc5288ae08ce71ca48b185bd142219cc3db51638e4a03c48b192278f82421a8b1c7bf01e21c7c8b18ab723cf3f1c6d751639c7e458a8e9c57723171f0457051638f7e1c7c37d916316322c545888b010e9a106a8b1c71f00ba1c943df87290df6458a8bdc0891519458e9b487cb1346269448b8dad22c603848618f299e522c928b1d3690f96269c49a89a51b5a3cc404491631e533ca45904f319502146c79851639346245c2e287f903c6056406990c2a2b72fbc5904f299e522c0a101c223040503c63e0872901e23aa4392871f0ff13a763148b209aab18a454f451b8c522a12078c7250f7e1ca4393871f0df64c5c96b8e9d0cf21fe48a7836301a603c428d92e326d21f2c4d1894d122e4a8ca0e93ff0b1e430c3d0941528362c943a68d549ddb181c6744d7fa10e35fc0648ac49aff032492e9423257e2abc68680e11346245c45285951dda44625a8c7ab18ee26343158c2d0e6e1d12494ce7318e905be0b78098920f4bec142d1cb06c5068607d8cbc811335fc62481a1050a022457d8907023a321457489290d8601749f6492989762c943148b1916162d142fe8577166e29ac4f58b2f0da6472495b864b21ee115c6fe82691252245c19b8de30e32376c955490795aa068414284bb164a241c5128ae8920f068414284bb0f82474a142cb51050a241c0d085cb259e1f045a991d296a32de414249078b96) (ReplayFast.packedGroup 6 0x22c6f882390a824e1c3d5899317160eb44ca8935131a30b462983751a521c0c6a48c251bb61f9c9d5942d221e1f0c7454c25847215043e393870f56264c5c58d2921ea265449a87031a92299c0458df1075a31744c68c2d0f520dd450486fb0c5218b46e093ab001618340ed8ef90f9e19240c685571cca1d0c3cf8321280230946624e65875a1a2c3f284a7110a0e5c09e4d498472022c6f887d69a5315049c38bb5965a1c2c52f87ab13262e2c4c68831185a08e40458df106ea30443eb91dd19f222a472091071b5e0bac24190570fd23be48f44a758b86015c9cf8d4903c23c54758801a8a831eac2508239011637c41ba8c11131a264c4ca8c53185a2e2c49a83ad1afa15045968a5f0e16390467c9107115218b41759057101e3be44738885099a0dcc4864541847235f461684a106ea3044504877b0e061c6453384bf173211ec30681890f9d12fe87a8d7d097e18b423d88a30c1a24047e744bf9bb63e0c32344398e163904883905711510e2e3018e8284735074045c7c71412022ca089380811739ac3e3808b0e8612fc8b487ab0f8e10e46e08b652869022e3e38a751b82022c3e1823881170e2c050808b0f8e12fc8b48a090df630941cb83211ffe1e7c0f087910a8215c428f92bd241e18d497f81d51b724a7253ac7c7097e45a43d584398c5217dc4ca8c53126a376c7bf8d28871710e400d852b0f8e0e2c6e08c11285510e65048b950df6022c3e3843928660e2c6e086290bee12fc8b483190f3e155c3e9893118a61ebc61283970722094c7ff90fd14ea3cdc9c39279273910e63e384bf22d20e2c5128dc08717022c3e1838b14122e5434e849d0ffa006a11cc7c7097e45a4a19833107f61a1411c438b8f8e12fc8b4943306620fec3428c2504731ec44c6898b185a2da486a941681171f1c25f91690d0a28243bd86b30d6250046128bb50f5a26344c9898b185a30ec5b4808b047210e45338b2d1cca006c295838b27621f0ca164e658872299c3e384bf22d2282435886b3280230943d689931876262c5b4808b04721a143bd81ab27620feca1a443988721f1c25f916914121ac43599401184a1eb44c98c3b13162da4045823918a6304473281ab1f6a18ac7cf4fb58f8650cc1fd8331079622fa732c7c7097e45a450486b10d6650046128bb50f5a264c61d898b16d2022c11c898d185a304400d852b07163e7c77c943488731f1c25f9169011628b4a1a408ba1f62ed4a1b801b03561f1c6e08a090d66500461286b1270e1eb44c5899318de26344858c670f5212fc8b4868518221dec34387e3145a50cc21c8f9f010a022c299853d20ea1d6c7ff89e7165a1c647328827273a3cdc87e9271065224843e48dff1ac510e602f860319de060c2ee85db087214e436f84e514563ed287dc7c721f508e686a840106621f94a19875d047150de3e38dc10c521f1c50486b3184a1eb42958c53097e45a46ed8d29982239f4694438b8f8e12fc73e916884732cb49c390d504720b8417187a5065209ec102866721fa013c1ec8fff1e6e0da41c5939ca82f31343f38c1114121dec3168f9f00be3be4a0b93b0976b1f1c25f91691cfa1f1c50486b3184a1eb44c68c2d18a60b6c3589387280230445da8f9f1bb63be43148dc1286b1f0ca19cae7282f1c0c57153b1945633625dac7ad132a24d44c98c6f18a60214045862b176a1f8ca0b875b0e322cb2608c7170e122cb225fcc11097e4ec4a18c9e907054ec66088612a1f718a46e04c11897e45d473544bf897e39aa4fdc6b304aa1a8225fc9fb1a5612fc50487c71822041c092811d02063ffc97f80330d4a41b43579401184a08cc1c0801b2702013c29587b11326265461d8c5d04f604e409d830703ae061c21483c119de0764288863b1a531a1c7cf4c118f8e16e41c283f722ee18cc60b8dc093f739ac3e38a09172a04943a191870d3630446d78dc08def1dac4fd44bfa70e282435884951a5212fc09293b0897f1f1c37d8a09070a1ac424a86f7172a1a840388d590ada1fdc20f879e85eb095487d86b11c36304c0e7801b172a0bd499c937d097e1e7aa17c05b237d50b638187171456299c4f38b6315cd50ae2fb86290f56265462989351bb61a1c3218b991f3d50a604e8f5b070a356c09281030036125c2338c46a84f18d4319801aa83b2cac3818b34a8231fcc73540bf8bfa02faa07c6df0bb14fee064808ea7eb048c94e87c4a7632e5497f8102a05f0ccc817536384363372998c5b50b62046c80041178936127408b5147972a1e7a857c11d18253e7e7348b2d0e324d1a734c70b0e064d12612d0af266250048a39381072a45a477d9331215e4d8ca00914727020e548b48e69083a42649ce8421184a45dc7018689023a278412d8dc10aee3e7c8b2805d029e034c0768915088a3a42612d363266250048a39381072a45a47348c25215d4eae381871914ce11ec59a5147a28e39a29b1d331280239a490d936321f94e7658b870316254e1e584870316094d8e1cd90a0a6632aac734921b266245a41ca90a0a66339a48578efb07ee305c3f28b2913c248b2928d1771df542be8578e6b215e3ffca00839f2702451e3f9921aa1fb4cc455c50afa4362aac548839f15fe42863f993809fff2a2c3818a869f6f0c7c03f4d7787b20bc42038c850706348c1df82f904024edc6204d239a46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2c9a3438d89761aa41be8be71a7217149e98b6f0f764e2c3e18445199a17bc0ad922909b60e3404787cf07820d8c927438d9a72171425d8b6f0f86023c4d189a5134e245c42b8dad12b224d41c683e089b7023c9678ad506c60f0491887ce86fb34e42e284bb16de1eec3e1886d01b20b1c22289a3134a269c48b88571b5a256449a852d071a136a06ccd39054e16f43e182c7134e24d44d289591b5a268c42b891711da023c25d87c70b8a170446f80d90d524f4c25d86a90f8615749c5934b26364d0c1be85ef1dfe348470a920f224d0df62a687f881b306543e3837507ea3b647e583e106fa443c06c935b2789036622b8b090e8e036246fc7c309761f1c58c8b0b259e2cf457d854d082a4d0c2ae8375165e158e22b8a308abb1aa433d452d8f86023c3e3844507c2136e58c92cf0b2a2bec06993e30a990f860ca84db1a6a285c4e98b011502443c3a3858d0b2a1e842bd80df0dda3dfc39b829707c1136e5528ef524c50e363e386fb0dfe486c5528ef516122a2c354804f071a19ea163c5bd0f86023c3e385c50b821f3c3e583c10df61efc7bb924f243615341b187b51c8e19ea153cd390b7a0a9c5888b2509b636341638b231262399226dc5c1054e2c0c59285bd162226944d38dad126a39947c08b22858f0a9c59285c116062a7c2b285c5150a013c42b84b5088a1f1c2de92191a7236341638b22854f34e42de85c50b82136c153851b151a2a0c6a98931125e106c48b8c2d1516430c3e780d307820d8c3e09422854f16f42e085c51a72136c1538aa7163218a4027845f122e220c8618d2901a60d8c1b283c1040a431c4d389350fce190c1fb813319260e0a22fc9311346247a153c5bd0b82171469c84db1cd6159431487d3126224bc48b8857185a242c3e787cb1b1a00ec1628713054e15f4a0a85770fc6117c3a6875311ae237c83242a7878200c42ed85d9030610bc2968a57054d14b62b290812186034c1b18a43152601ac02788fd096614d427244db8f8e187c585862928322c04540852d09b624c44978917185a420486187cf148a2aca296cb0128322c2c6cb852c89b72bbc320855d0ac6155c4e98a17088a3a9c48b908121862acc06980d706c60d941e0914f040a431c4ce88d50bb2136c29486fb1a4e10bc75388ed1746139433588fd0ca2004a753c9231346363401d8ba28a5b39ac50b8b0b0c52274c529941916022a042c6891317e6245c46a892f1346376c80c85d90c82443c3e787cb214e14b43be82c519ea1fac42d88f51db6139400781629cd739ac541919b153a46bc37a4e83a17224c2735c5770b1a2fcc48b892f13463cc448fc7cf0f960b1488786291aa628bc4f5891e9ccb34e42e285c11e62065454f8b2513b6287c58185651aa618ac7328f5d11d6215c5f98c2d12e6163476f874523a539962e08b030f8e16f490c8445058f34e43da867b0f821bec3e5808f1a7216f42e285c1134626944d3891710ae24d40ca86f5186e3cc473285790af650542bb94191cf63dfc5928a1f0aca1cdc7e486490f6a228c5ad844508a6076c33f867b19ea200410286fb06160f241634e658b8216f469c808f1346245c4d389350dea03243e3858f0b1a034c22283630ff21ed47324ba38c5217643e98d530a0e10bc296845d17461392732c67b07ce1ca24d8cd770f8915364d8854c9b3f04948b7454d897606742a691771aa2006a2a6c7c3014618cc24e85b922220c946cf91990a9a17bc9148ea71a41367e3e193fd19521aa49c592589a7316f43e38e6523e2367c5e987471a7239b43e1808f16ca42c26cfc5bd1b3d39962de8e649c4b3894732c7f3239938963e38e6d0f86023c25d8e5321620fec8f88d9f20422f4a6cfc7bf1cd934e630385bd1cda12ec2e08d9f1ca634e44e68b191c4a47d438687bf17a626e44b88d349c4b181c2de85c51cda12ec2e089cd1632466c2f887c70f7e1aa49e98bd327164d6c37f85ef1c4a48a46e0c3c106c534e66db8e6c926f1d1c49b49f199723c5c2a792508fff0d9411589f106c51cce073800d0ffd135623886c10b8e136426a85430e650fc61f883ef93a20fbc6e043f19cca1cd407e83f11a721692732ce6501a603ec53f8e6b0b3e1a0433d820504522a6479e8afd07c6302c57786bd0ff5302e8af8c0b22b939ae73280fd08e628d49874e658b4a11cc51a83629b832744115836713a208ac30e87350b3a1a0241ac5f7106936de0648d498f86023a694cb2522f6420455f4855a2a221548cf4865968a21945a04c018c06209a4a8c75112a12e9632584571802507a53ccba514f20e4c5564c258bfa433a608ca8501c22c425dac9a31cfa2092504c62720c11fa66318c2d0cd21f2c22293f68a831fcc56344858c1a33ba1d6c48d20950bb634782ed0d150dd67358a090f8e428411cc375075a14fc6128fff047215049c387ab13262e2c4c68c2d17e6022c60891dd21ea18b47cf860d1d0a3be43e790fd2866063479b8dc727390eb61ba8c251ffe022c6f882390a824e1c3d5899317160eb44c68c2d18221a343458485176a43d431687e50e061c647cf942d14ce3a1477c87e9110a43f443a8db71e6e34ec9ce4375847215049c387ab13262e2c0458df10fae08e42a093870f56314c6ed8bb5011637c44c98b8b075a26341ba93ab184a3ffc3e387e71cfa0fdc77d9168984b) (q (ReplayFast.packedGroup 6 0xe948354d97985a0f1c9f24d49949e35245378c2d0fe629ac1e38bdd1cde3ec452d4d49985a0f1c6a48bdd14b535fe38689e69a9335246b6cc2d1f4e35663df83749a93352452b8c67185a0f1c1958d6d14b63e9c3e786fb0be235fc2d284451ab216841ce85bf147535fe06993b506b135b62fb903e9ab311c43d6899318de3fea6a4cc2d216933fe3319012992710c47ca4c078c0633ba3edc6890fb63bea5f3c5f121d1029e22280a697bf16742cb87fe97471a9c0054347868e35ca522c6b3001513662e184d109b212540054a3d99b62f240e881268d9b16ec8d184330b46284402c809900fe123436649fda2b249824f3c7ab13932f7c3c5496187de36ea4a0c651066e225248fc255051123c65f98d7b0e1e342246fcd51240e0e1245fc189031a04f221cc709087119ce33987f890a31c5c4a08e348d83252438691c70f9519ce71f8d590d6a12ec3f7921126d217b433986db1e521b0451789eb14d62a9c597917b164a2cdc87c85770c9643dc6c2892f1296443c973823b1afa202a360c6c10e7f31dc59546c189762524386941b1642278c5318a270f9626a44ce88d50a03176c38687cb1346245c3f187e70d0e1d4c0db8b5b11ee1b04280845109c91b065ac8593017a3eca339ce3f1ab21ad425d87ef251617b67a782c70c5246cc4a48b208a4345dc9fe44bd806a1f8a25cc3f727f90b1e3148b24850b1b0497d82c70ce619f433d822b05090b1e36092fb183e0b1c905848f097217b49ed42c78d823af41158c1f0e7e4f6c16384bd0a421dbc772473f8d824bec142c46f08ca453c142807e8e7303ec84c85a308da3b5a366c51f09a1188607d87fe8bcf179c04745ed8e4e1ca48a782848bcf0f1c45644dba6662722261cd85129511e601a8dae88bf1634222855c858f41149b2848f22ee35441c1838526ea006a118c67f03fa3bfa06cc5771f0900d6118803508be2d1201ac2c726b608c48bd80d91f8a038459e803515aa0ca423c87c3060615dc86990c30dba3faa23cd17b071e0ca407087c7011e4e6491c83e107f6229445f4035858e4d6c118917b01b23f1407087c7167a49cc3a18035259e4e649d9921b0d9a3a3201acf7324e61f0c03a82a7006a1eda06ccf730e8649cc01a84791b6208cc11880d915aa0b1c8bd808925f6418c553825f0726027c9b782ff033a10a41e083d92476023c255c9a306620fec458837688f308c459e8f750c9a036419e82c726b60224939896126d6115c23c86cd0ab60c0c69c85771b2a496c97544799eea0b1c9ad8231011249cc4b0936b08ae45ec59e864d0f8e486c01a8743154e013c334894511e2393c25840d9858e49cc01a87b70956130c2e08e5308f20362261c03524e61d0c97f44ab8f8e1fe4939803525f6136c2558363083a38f2255d2a91b0e0e121c6cae90f862c92118c03504620e34724935a871b1d1c2c1823108be2d0493987430b8a301c9b59299183e206c7ba42318e8e117c5a082311f8a0e34498892f122e215c61684c309561f2c7d38d491d1512ae3a3845f168249cc3a186fb01161df42ae8ee51b52111423f84ab26d5130e5a092991e461f0c2f6438d8e8e117c5a082311f8a40343a9875524e60b1c9ad929901c2443c2618e5315a60ca41c788ad071a0f3c1e68713268d130e93980350e861d1c22f8b41201a0b1c9ad82311f8a4bfc0708aa507320e340458e3f147a36c40fe9376871b434c4fe8d4916450b1e01a8c2a84633dcc3a3845f168249cc01a8743071a3bd41638aa504621f4c59184c31b4e3b94114843d25de2e7a118c03518561d1c533875514561d4c22f8b411ee649cc01a838d00b60b1c552823115a639f4451892f185a0cf44f3935b25323ce492d808e871b00d46ac42c784d200d480687b70e8e117c5a0936b1dea013c2f388eb18de30b449987d3164630ac163430b86161c5468b42c7a6d61d1c22f8b4126b64a643e1881b058e0e3490e45e78e8e3bd49b5803524e61d0c72784b2806b00d422fc7ef1ee50c0e5928747164505566318bf319fe19b205bc5f3239100d693986a9016e3dd40aa92210c9a1ce401a921b0d6e179c3a3875d0eb628bc4f58a6b22f62c2c553804f08be34948528a311a222afc1078457163216f42d183030fd2034c56a8851072639f409e88a303b633d222fc1550e8e49cc35480b724421ce401a921b170a26943e585f11c1a47c20aac0b724e61aa47ba8b410d6e179c5848739006a486c34281550be247dc5e94155967a1d545528a6714561f2c4d38c2d126a117c8068d53221e055222fcb3d10362c5c82787c3259902de93986a92436179c22f8b4116463a2c77a87cb016e269a2d4c5f70f9618a46b6445fa44249cc35486b70bce3dd432687470eba1d6c8bd8b0b154e2c9453589eb145e3dd490d85f71c9a18a422f85a9134e23b410789351a22443c973880a8bcf1ad493943038f761ce426187b7006a1fe42cf92bb0c2a445404c92730b3e1edc2f39385060516a690d8b3d168a2504852407780ee2cea2a6c99317162d947f2452d8d522f9a26dc7430b5249ca1f0c3c71cb10e361be8d390b8a12ec35493d316de1eec9c587c3011e2f9c1c6855d26e64d2c9a1873f0f9617bc27e89a5133a269c0ad92290c4236b445d893509b635fc93e929d22ce0b6c1f08ad31a6a2b221f0c3fb1cfa38647bf90210792) (ReplayFast.packedGroup 6 0x6542fb83b68dcb29cc32ac7ef149d180e3a18c748baf126c35285b125c616d21dbc7bf14b50ed61f48a4e85530ed43538a6b0d5229bc05680a90552290c1cd87b1132636b461d827b0466249463a42a98d521aac52986a7076e1aa4537839f055228ea1dbca6b14de02b405480af0f62264c6d68c3b18de3e7425a8205088a222434042a9876a1aa45378395149e291c96b8e03095e1a5c12d825d076e006c1b2836304560f648a782a909da1be2257c6a522e20e1a1dbc69704b60974076801b09ea1be43e08257036601f48fd43b58d3211fc3558a530d4e1aa453783b5073e0e5451d8689148d0ed65358a6f015a02a405787b1132636b461d8c6f0f163e7425786fb14310ae6747830c83f348b495341af8c9647020c7c007073630120b2cc1d046e322429e8486811b43443214087800e32ba004c139035e04f2003cc2d078e1f3c3068c2d1f4e0f1c3e78511030a0b0c0178d49117a0cac40688271056218443b889314a209a46cb890d000e063c004800d03f100260c28c2d1f4e0b0c1e387cf0a223524017882b1126209c43b880d10c222f419582171a0e4ac40638165011a06dc7534007800e021c004821717ba341c9e641f99cf64b7a0c7c185185a3e9c16183c70f9e14440178d491c9e30020c2cc6706560f1c1ac802d1bca06146a488bd185a3e9c3e78511031e07e432f83b5057220345d98861108a175c1ce890d0dca0ecc1db81b7017a21e40b245d79a92061461683c70f9e3e9c2888c6706560d6401681f90cbe063c15c8bb3076a35b445e860315ae24341fd85d68c070cac6b683b51a92061461683c70f9e3e9c2888c6706b200b40fc865f031e0ae45d98e6b0d0a1bec3018de515fa195454780e107322c6c55480931b5250ba32ac12906d630b41e387cf1f4e1444633832b06b200b40c78d4905722ddc45c86551bc9175e372926a85730f1c61687cf0c0e319c19583c706b222f46168fa705720edc05e905b036e1f3c0c78de50bae0e74073883f10b62f740b245d798ce0cac1e38359117a30b47d382b9076e02f482d87cf031e37946b68b1b07f6175c07388411172195653683a28baf180c6168fa70df607e46b6870b167e3b0419588bd20b62bf41fd8ad707fa319c1e3835905720edc05e815b036e0ed40698de51a9204a41cc805b1552399435f8c09043a19ec99c8b3908d6243432b865516ba0344295804700350ed60fc8c6706560f1c1ac8c2d0f9e063c7d386031bca35b46a488bd0b0e03041da870b0572416c1db81b70bae059442f884301ce0e747fc8b3e876b03042c3818f0be21444069802d101a21140738129073a0e3c1cc8b1b15ae2bf455483210d7e1694235847308e2016c1488227043a01fc759816f020603420fccc6706560f1c1ac8c2d0f9e063c7d385110c0600b46f28d6d1a9222f41ba81f90b0e030439980e7073a0e3c1cc8a3316622b5c554906718122ce440483b51afa3b6a404c5d71ff11cce61683c70f9e3e9c2888d49117a0cac41f884510b6203415c905b076e0ffc2eb816483f3319c19583c706b230b43e7818f1f4e14440168de51ada352448681f9073a03545198b31216e452a0fcc32b121a30b47d383750db6319c1e383590f9e063c2888603005a37940c28d6d1a9222f419e87331662288c5d9839b24da0ae482d8fdd18120edc59580bd0cae1954403880910c2211444981f910f3431c0734733985a0f1c3e7818f1f4e14440168d49117a0cac8338db5101a20ac430884511261ccc95885fd1959180e0c283c718ce37946b68b43073a2a341c88ad515f630b43e387cf13e247c20c2cd6d1a9222f46338c2d078e0cac7d387cf1cde243c288888f0b0606142e8860310f237941ac802d101a20ac42288930e660e747594879830a22f461683c71cde243c3e78fa70a223524301802f1056224c74685d710f20cac4868a6d19fd061619e8a5917ee3a2c6168fa70e1a0f1c3e7890f1cde22f40c24bf7874a0cf43e38c2d1ada1dec59387bf2325223e6168d491ada223c4f78b1b1cba222c42d833b17ee0f1c3e78fa7117a319c1958a6d1dae36ec1ac488f97ee30b47d3870d121e0f1c73787cf117a3a2c53681859dae061484e8e8d03de42a44474ed7805e30b47d3870d078e1f3c288890f1cde352445e832b101a20ac6cb886110f2224c48682171d1a031c0f792b4995b30b419d83c70f9e3e9c45e832b0b0e036c4868165036e32b2745cc2d078e1f3c7d38511121e39bc6a488bd18ce0cac6f28359073a00b40c7880d1056218442288930e6636ee2c380db121a32b40fcc3fd07fe07e49dc4cada4d632b46dd81f897ef30b41e38d6d0f9e3e9c288890f1cde352445e8c6706561744863860317ee275c50d880d1056209c422889314da393c6f28359073a1cca727cc2d078e1f3c3018fa70a22352445e832b1c9e3a2a753d01524d53a361e3832b076a427417390149d17365c4864b5d946627bc5ae4e6b9f0a2ce2732c6bf2179393e2eb8dff03de42726d8c5651d11365e161916b19fd29e619e8a79152a0e3c53b4d6d9b6235b46cb8e478d7630aa6b6cc2d078e2f746d88d6d24a536c661683c71b62197c94d922517ba43126ddc08d02c936c66dd8db09c7b00d45b24dbb9b2e373c5284db1985a0f1c5ee8b1f0f7e48926cbcdb11b2e30b41e387f325b936c661687c7067a))) (q (q (ReplayFast.packedGroup 6 0x23946448487002210b410a866c8f0b06543d74521832a02a40578457271e1ec2249ca5f25fa034c6304195949e0654535852114e624a43a384928cab08a465a4521832a29ac2908a43072219545234521820228fc0ca8a6b111e297c1148361229e223c52f87a9020228fc05680af0a42279c52d86ff185e389c5334195876a06545218391148e0e7451d9073200e295c4f6860714960f1c399c0ab015e2e1c3e74195820228fc3f88a730f520214041808100c6017c03081950bee296c5229063268a1eac4c689b91f611b9653586558f56264c6d68c6f18ea1d0c0808a3f015202bc3a68a6304aa1a94641847f0d723e32249c7b914cd0ed63f88a728203124c5378655073e28ec1ca8a470736290c040808300c2021402f80630202260413486890fb608cc0fe83b514e61eac4c98b8b19f21ccc53346558caa28ec040808300c2021402f80630202260405680a9092629bc3d68993187609ec11e8a470466265462e80ab05020e1a32ac08101060184042805f00c604044c080ad0152124c53787ad132630ec13d823d148e08cc3444603820e4e92290c5f7032b35740ca45178c524a2a249c6e50926215c3018a6b0102020c030808500be018c0808981015202bc3a6894918ea297c4bc8e3f126a294c3f187d30966189c52d847f20c212ea249c60314d602040418061010a017c0318101130202b40578973050b1d343c442778aee4a5209ac4630b3d0406030808500c6020c02f8081050a4d1c05680af026a081408093450c9a09dc53586fd0cd6318c9e5427784ee3e64539427780c2018c0408083010a017c080934504ee29bc09a8205050a34c49a34277850a018403180810106021402f8101268a04d4102827700c20214031808300be02049a380ad015e3e74440888318c625cc8528a730fda29ac01a86fd0f0909de030808500c6020c02f8081050a4d1c08093450c9a04d410280ad015e09dc3578a6b006a1bf4409878484ef018403180810106021402f8101268a04d41028285268e09dc440888718c624d476990a514e61eec3148a5a84ef04d410280ad015209dc119806100c60204041808500be04049a28135040a0a149a38269015202bc351869f26aa11fc3a184930966294c4cd899914760e641c98a43148e14845274493815a02bc475885718c625cc852878914e61fb45354101826a081414280ad015202bc0808a53092629bc354865514d600d428b827704661a8c23f8d0118e9195624988088c071fcc5274493826a0814030808500c6020c02f8081050a4d1c05680a9092629ac3a38c7512e6220c7ce827720420e5411983f720e1124e09a82050caa1a9c09a839b072a0e7c5218a47149e28ec11582231c0646ec5ca8cd10e5a1a74a06867b06c610f40764101892609a409a860302021aac3518e930e862e543b6897d024a3e945dc8c3119d9040635581008c07081453586ab015a02a4351869d04661d0c13b851792f631d2249c135040a124c71f8a6f0f56264c61d80ad01523e7413b83950466291c43c8a4e826b018404280630106017c0408285268e04d4521851714de180c53988370f0e297a41bc39b042234946408f9c8f0f018404280630106017c0408285268e145c537813514860e6c3018a730f0e29ac3538f570cfe145c537813514860e6c5df84450df6145c537813514860e6c3018a7318de214c529847114ae1eb44c68d49149635d42fe883690a702a405784b48f0f02b405786ff10ed180e09a8a430a2e29bc1cd8061010a018c041805f01020a149a380ad015202bc429878714d6180c3558a530f5a264c6d68c3b18de09ec11984b31ff611fc22286810df624943c2485390be29ac3c3c39b00c20214031808300be02046a7934504221952301c08501060204031805f00c24d147ea8c811b45145e28b8a730fda29ac14281351486018404280630106017c04093470c0625cc4768da314be1aa49114517850a04d45218061010a018c041805f01024d1c28b8a4f0fe60a14030808500c6020c02f8081268e02b40578a6b006a1e1c4b88c2d1a92398452588378f86296a28bc08501060204031805f0df639a4354867c826b0d9428b8a6f050a04d430189cd14d5180e3bd803518e904d63018a3b01a602a4055897310a604f409a8393020e0d845238a4f083a0e12301c2850a2e29bc030808500c6020c02f8081268e02b4057899901f627345298a5714d600d43c4897311da20dc52f86a91d79145e03080630102020c042805f0a2e4d1414283b514e64d1c49f82a88a2f0ed45398061010a018c041805f01020a149a38ebd015a02bc3538a6b0dfe279a1dac3b506c10aa675587aa850b1ee453982690552145c527828514de02a405787ab132636b4637860308fe12cc24a8a528c073d3434e860314d5223e05680af1afd0a1605680af139a1edc5358889126224cc42b8dad0f161bec3868a5f050a15742228ffa911334e40ca4879a2ee0e0a43bc9c90f59217e1cd87ad10be264c1198dad0c061a7a42fc0ad01520e6c7fa4809949e1fcc53744f78e3e13dc6fa4517948609a43e08a51149513de3b287bf0df2145c27b8f4c8cab1eb45ea8f9c876f195453742a98f72018403180810106021402f82a9268a02b4539880914de1abc35a8a6b14a61c3468b8971185a00ec1db480994e61cce3d58995126a) (ReplayFast.packedGroup 6 0x10401e8bc080db284c0368a03076a289c2498a230d5a17aa249ca1b024228cc3c389ff00da280c1da8a27008200f401f87ab1326262c4ca8c6f16d231743c28a17231e282c1cb837f0d2204e45078a0701a6124a2f5c06d14060ed451388090bd6262a404c12114661e1c4ff806d1406338c8318a068f0f08c45098a1b132631bc1da8a2700da280c4c58285142e1e1451185eb96d221b42f54785807a010c7df45eb807e0104505837f141e01b450185eb17da0eaa372c3b5144e1acc0908a330c06282c1c88a0704524b42301c6b304aa00cc5ce918d172917ae0368a03024228cc020803f06fe0e445078bed140d025e5ca809680db048451983b5144e01b41ca839f141627fc50989e11df6327c50f406d824228cc3d682691436265462e85eb141601b4503860313fe284c4f68a51141d180e01e803f200501b62f58a0b007a01044c98c3b04f208144ca8c5d131a30b450d812114660ed4513803f142632d451b8603143e27844ff813901a60da41e0806c8c0704845198a1b0aee17f486383c121060da22f5c03d0082264c61d827913162da401f837f132e281c1028a0f1882284a2a3c1210c0628ca290c12114660ed451386b30d7217ac51742858d7212542e193308463151c090c521050a1dec1da8a270c1e285c51b812114461c343bd85a9143e3f2c42b897304623462307c6b5133202c2118c7bf006904861da8a27008200fc71f8231143e1f0c507860f140e048451786e514160dfc77888b28dcb0ed4513860f140e04843548c2b0462287c60f87bf06fa3c3a307c3b5144e1aa46158231143e1f0c5078c4913fe286c070832b0c1e282c4368a030f760e6451b86070bcd183e020803d007e0e3c4274231876a289c3548c2b143617cc2bb8c4913fe38fc020803d0462282c30788eb11e62fcc40c90810b1a281c2228da70cfe280c102839304f1183e7e5828484630ed45138e3f142e1aa401e804310da183c2588fcb088a28bc2ae89cd0f1a08c4779460f876a289c43686a91856286c60f85f30aee174462489ff11d62fcc840858f140e034c5098121197a0a9c51b4603894217ae3d58bd71f950ede1cf83951fdd0ed61da860313262e2c30743b5876a28cc0208043076e17ac51143b7945e0edc50388090f0a285c372822b0f0e202c232846f120e01fa405c3b51466010c6fa904914551e1e1db8a070f0a285c5098e21229d1b963c28a1714260edc50386e50f0d202602f865f076a28cc5098a2f0fe228dc4d686bd1746285c50f86290bee1eac720898d132a314c61689351bb61f2c3e78f07058a2eca3c3c3b706c2281a3c2c3b51466010401e80430f56264c6378b8b09621a4c2228df514551cce5f486bf04520f9c4de46e5a29e1cb4477465d81a604e44ff43b7876e180a307c04100864b02301c3b50a8f1eac51943b7876a28cc1db83911416284c1ce89ff13da283c0208043131a264c0038b8b146e1fc49608a2e876f284c02080430a8e28bc3f88a37076e26344c980071716283c34987c11455151e1da8a330082010c3a68eef0f590ede81283b5850a0ed451189490a8d0ed61da83b714261fcc0648a2f011e1d343f186290f86287a2a3ca370a431fbc50943b58d0a0ed450f84bb0b7a30ac9ea938921be3d7c5a943b78d0a373c25d8a1f076b284c3f98c79145d0eae3488a06850b28bc3f98a1285031aac24a8c7d099e151c82141958bb60eac3f3410182de0342057cadf15da431c57040ad91fa1392054c81b159102166c483c7134622949a4408388460a3c148824f2115020633f843d173d018e3078ec280ab017c0158a5d00a9018602f802b007a202a02fca4f032a29cc0548a6f00be1fcc535405f815229bc040808300c2021402f8063015e26040808a3f015a25243a68a5f1c7e38e4529888912ea3e4a0cac0a90fde29ba088c3f71c3502be0578a73020228fc0548a6f0d6e293c7298c2b148e295c3038111111217142e08931125e28ec52988a5185a343437d87f314d6206c52f90910cfa49d45214111815229bc080855b147d02be1db80a9815208cc0888a47032a1ebc839898b0c522da452d84a90f86292a055c3ef0b4a11cc51a836681530a045298195015202bc3d7899318de3e1c14090730c4e06543d7899318de265462e80af015624d432485f11ff611141428a570be6181c52d87bb14e50a160ca80a9015616c42df85a5212e28ea140c101147e0a045de8a628503293c0ca80ad015e0a0453587ad132636b41424281876a06543d78101147e271451d8195015202ac4ca8c5d126a0a0405580af0c8e192431386070cba295a249c3d906c5044652781111486065405480ab0a4229cc24987af1496265464289ed18ba180a290c7f10dc9124e0ca8d49180904460808a3f01520214041808100c6017c05780610222293c0898a530f0a264c63784b5088a124c9a2852114ae426407d85a507820fa42f8873314e5124e0808a3f0222293c11483611cee32d41e08a5714e6181c3994111820228fc0ca80a9015628ec2498a3b067a0dac0ca80a9010202ac02f878714a614843d8899518ba04f409d80e901763df408847879476065405480ab09421ec44c68993132a318c5c58c5d027a04ec05d808101060184042805f00c6040451f81071826260419e836b13ee26cc08883871092213411988751f66)) (q (ReplayFast.packedGroup 6 0x44c0f181e104624e843e18143092a1234248801b0632043c0a480ed0f5a264c5c583ab0ade136429287bf0f3e2d2c2ba43aba29e01fc10f836082874e842e183ab0ade135c0a185b48757453c1b185c304df04fc2da423b8b8616dc09f83628473170c2d842319ba208b63dd87f104620fa42e181130f5232f41b08149027e08e40518491248e25f475885450aa6134433b822c847308c465e813f07d20d840f081130b8601b40208637003616dc23f8495091a108421390a301da088c0ff87bd060a1eb43a1854c8463044c1f485c300da01043de87b906c60d841188239013e326419281d3085108e62e18637275216c4076847f092a088c3d692730a9908c605191df281108b635286d0844f03b41b141df87820f643e78aec834300f43438ddb13b106161ba88d882430ecc1dc8183036901b603681210be247fc91a412180da2b640208cef078201b456c8113152a010484c8acb246a1ebc4c68bf3030a04840d08acc830b00f402f8acb0f5e26344e381290ef602fc5668995126a3dfc61687cf205a1bec3d493a113262e2c5f98c5303bd01b61f480410f762b3465e909901a64534565404180820e540369099030a2b343d5898d132626546298b8b126a06843f887a9072a4e846168bf3159604a456c92351a1a1f3c7bf86fb03bf0d8c0698595088a143c33d805f007a0b143bd89c709422b3c75190c915a208ec25f8b99259506863d484ca830b01041ca9099159617cc2bb87ab131a2fcc2c7812115b2034c65e412193f2430a036d1b900820e541f48ad9078248d468f404380be00f42fe85770e1a26a43e5899d11aa349c2804041822601040218aa100da2aac1b082050fe21ee4553826f154901b602191b902262a8454e81290f5626340368607185a35643e5406d80be00f454e89bf153e4a7c6de80be8087044c02091b9153a1ea41b08363044608ac06980f701da46ec7108aa70f5626344c98bf31716010c74f806d154604840058a9f21864d82090c4650cf64d3c3948aa51f2e35aa036c4650d56123c66884cf0296134a021ce21154e119454a8b651e961d345528aa30e4e4f6a020d1b902260fa455583c1153a00fe3d5898d185a432a01ec1211466284c01f803d0082010c5058395072e280c08989fe808700f401f812114660ed4513804313fe0e7c8c78a0280870104036803f2372284a020c03d007e048451983b5144e281c1cd83911406463c505403d807a00fc3c38a23034228dc509812114660ed451382390e1a4324517403d80da0ed4513803f19b6189c3c38495024228cc0d08a371016264c61d898d185a010401e8e4d143e509c3e687e307821d0c9be8a031fae2f0489d8a06807f08c40908a33076a289c0c28a1300da010c50384611406206451781a1146e2634631803f073e27fc73b8ea9040a1cec3918a23214a28aa01fc99518ba264c61d83b5144e0614509806d0086281c2308a03008200f413c820500da010c503803d007e39dc32e83648087068451b8a13076a289c0218a03044e077c0908a330f5e089e40c8a2f0086280c1da8a27024228cc1c891831415010e0908a3307361ec402189ff024228cc1cd8819145e06140d08a37142601b41da8a27008200f44c689931316001c61d8b69141e09ec7eb8691060e244439d840707b6078c2144043824228cc50b8819145e0ed45138041008635048ae8993040a08446378a230bd63aba0c2ca170a8e061210ec22b17be1a020efc98d1316001c5b48a0f00ea1a420c2ca2f030a285c5118121146601b40d08a370f5600f4021899318de12cc2ab84b1088a30ec4c68c2d008208740ef85211406089c2f887cb0cce45742cb89ff2346281a113c06d024228cc01f859f0b4a16fc069915f13fd08760d08a37076a289c3a187650fc628ac31c8dde83bf284c0908a33008200f43cf8307083e0c8450183b704f506161da8a270d4e3d5c0ef8b95043a06144a18efc830b01b41da8a270d4e19ec2358f571222284c0c2879f106e0c8403f89070459077e1d5806d076a289c353867b08d63d5c4888a13030a08741138a0703be409a113c205142601b410e85971406089c03f81df83be16720c2c3b5144e01b47ab82051222068451b8a13024228cc8a783db140e283c0c280c9131a1ebc6718492843b081410e82231406165c503459d81e6059c0d445978242202451943ab80da0ed451386a70cf616742cb86e51eae081441b90df0756287a372ca1300da048451987ff140e0e6c1ce8a0309271b944ff43ab8c52048451983b5144e1ebc24987e71316280c1fb8b6921222e441d54837824228cc10283b5144e1a9c98c8227140e280c404c39b0925068650981a10fe228ba0d0c3b5144e068403688091b5220662a38a169013068437d872b0e4a28bc51587470f0e285c68c92c91f951e1e03683b5144e1e163558f1e8343284c036812114661e143c38a03073e0e6c4ff81a1140d1e1e0908a33076a289c290878713fe20245038391215e282a404d1a900d91e1e0908a33076a289c1cb918114151e165118785140e20243c38690901704848124809824228cc020803d1012280c1088bc09013284c1da8a270fe228bc2a3918f142d1e160908a33007a00fc3c289ff1012034c62f4809997a284a3c3c121179e28ca3c2ca1307d2426403645eb888a4402249c1211466) (ReplayFast.packedGroup 6 0x314c6d68cf90f5a1e0c1b781f504da0912002c7cd0f96064415b85030ba608c400284e28597194c3a690211d1e0b9c16592d491471efc1dec0350779223e3a193b324e51a563968682841b08341e6858a8bd3086c62045e1967e2af41c88ad288fb0dd43e543bd99ce2cfa1ddc9e1070a0e0c6a8812513d2096ca1385b1020611f45b083630992166c8f98f4686cf1c2c384822c85f7330c69342cba26225c2156c5e10bba151c2fc823a82cf3adc554930315ad02ae24e849b0156026407e82fb04460b2c33f8681013e1a64394820307760ab2055c0ab0b5a1ffa055c49b22b2072c06883bd015616940cd85e902f502ae8ac849d093611cc0b380aa85f702642cd82cb039e074c2d942cb803601c417d8202815701fc11583670aaa02ac16582d7204e4c5434a90ed0f89059e068819902ce0d9c33b93668a6b088c62041a192620682056c90b185a4da46c687cb0f9e176c2ec87150e26060c21a853500d602b2444c31305910da61b48860910f4b0c04748858d86487a441c043165521de13c827b05761372401c9231346176c2ec8a2d1005217e3f9921090a70c14116484f854a08b202fc05f16b9213602f8bb2906f017c763403d80be00f44784833807a017c65340bf807a017c05f443980be10e2416c03d00be2542415c03d00be2ed2298c03d00be14c2414c03d00be2d42227c05f007a113a413c03d00be221223dc05f007a11ea318c03d00be18c2412c05f007a25fa3a7c03d00be1d3a40cc05f2269203e02f8920901b00f45a44749807a1d223a2c03d00be1d12405c05f007a3fca404c03d00be4ef2403c03d00be3092402c03d00be427a401c05f2805007602f801c9003017c955478f80be39723c3c05f10051b9602f8f248da3017c98546ab807a46d2352c05f007a2d8a348c05f21e50d1602f834489bb00f426e4567807a159a32ec05f007a34222f5c05f007a33622d7c03d216d167601e805f1059165e02f91048aeb00f402f8d628a9b017c01e8b668a9700f402f8de88a8f00f46ff453f807a30320a2c03d00be0512145c03d00be0a2a290c05f1895145602f8f388a0300f402f8c9089b300f47d744cf807a3cd2265c05f1e91131602f803d1db909ce02f803d04e5130601e8f70897f00f402f8f8a8927017c01e8f8e884f00f402f90588843017c01e8eda883f00f402f9010876f00f452043b5807a3ab21d9c03d20a10eae01e805f1d91004e01e801286d300f4403431f807a2002189c03d10090c1601e8b7285b300f402f8b5a859300f402f8832854b017c01e88a2854700f402f880e850300f402f8828812300f402f809084df017c406426380be20aa035c05f00d508ee02f88268463017c5bb422d80be33d210fc05f007a20920a4c05f16bd050e2608ad8827f1aec39d90268117022c6ba410f96522ccc58e857708ea378a05dce9915d502be36584ce80db3d1c95440418fc636bc9ff8b6515c1002e2e191b900da010408984a1045a002c08783c1229e0f6427e80af0cbe11bc140803d26d21eb4677898d165227cc58e8aed167645342bb83311e2224341b8813f0cae02ec76740af878204a43d6898d185a02bc1e093690f5a33bc4c6898b16522c745998b690aee2504061413f8f5a26344c58c2d16d21f3c1bd8aab047a2cea087c361043e01f42e18113021e08bc2378227091a110c28a84d102920d8a087d1b9045a002c0368041022604a4012822303fe07f411883630476043c23f8491028618dc20581cd077d043e31385c30b6a04fc0a0810f187908ee2e184950b6a49bc08d86368473078408d8152846307fc111821f00f6002c2e1806d0082044c09485b3193216c4691847f092a12440a1801b08120efa10fc21f0b8616d411c800b0462170c08d86371d6205041b142398472087e0058231045a170c036804102261ea423f8495091a124411d826303c601fc2d9813f24c2087c1b442638f5204a41d992fb028616cc08d801b081210a418c87f4847718dc2d781e103a6054c21480f71f6e1fd2118c23103c601fc11687a90fea0c7c35880410f5a264c5c5800b03c2078c2e1806d022604a43c984210f1e098c11d86270c6e152c13782c90df228b4151857484df09bc1b442a3877e348c2da42638f1e1af4358847f0922050c00d82a50546098c1824231845a170c3d48231091a124426283b302ae056408d80f7003601fc189821f08520b643c987f4846308b42e185b10c4e043e6e88c270f3a10a2005c10f0756453c2e1800b076e107c00d87c300da0104089812904623c2c18c842907ee1efc2da83b5020e1eb41998b6a883f170c8f643b7823618d42db43b58f5a262c5b489931716263406185748017170c0368041022604a43d4847f092a123400583b325f61f0c0a143ab821e08b43d483ab0fe90ece076926102a50eae3e18f0b0ade1ea49d085c300da010408981290756054c1d984cf08fe12344fe8142876715bc3d493a100821114292846f0f7e37c41b187ad06ca50344c682050e86318c33692a4875715bc3d493a10b8604a4710814308fe135c0a4c1410b69050e02f803d0f5a26344c58b6902860cc45b28a2d07f6030c87f853f001a3b220a1cae515c6293454b40c380be00f445e833116ca28b41fd8ee721aa43fc29f8ec9012203140618893121a38641dc82b71fc5043e3d4806d0082)))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc1f982b30ff20fcc3c08c2b016645d434c83828167066408283f30f02278461585bd152201640598b0f20d22ccc2d885b503a21dbc9e3810304f2006c31b825d0bc6175c84742799556013c9378e91046611145e2827893c316f44f08125033a289c2d88a330edf10348cc91770ede4622519c5bd024a289c2d88ea91aa24f1c00d81031d22119c8fd914f00fe0b3c2144a27a2ea50c23c0c19907e6041402c80b3161e41a45a28aab0b7a2a4456c8a330f0216c42da81d1144d28ce56c90870f862b0c194819916664954555810515220e4c5879069168a16f451981070b6a1e0623f878094672d1455585bd020a2a44587804f20d23ff48d980d31bf2168c2f884451d06354a2e6c45b0cd90fce79487bf03320fca082c1990b9a392408286c918a23ca2451c54f070e074c03845cd95fe173450685cd0fe606644f6917901f642644d58cd51c15173655585cb03322ccc56c88a3167608f457f87f3168a321c4a58f29209e173456148a383ce03245768e490d5e28ca0cccf61168a28dc514819910da28e43e1919d0f52228c3f24a399c7e2c3c5a28a3714521aa40cc8c4915222c742e083bb15fe24c4226891721022b0a514cb3b09764ca20ccc6a918922d1471f8b0f155641a4548804f033236b46378a29096a11fc2228ee50aba1d0c8944199926638fc5878b45146e0eec0cc8f5887774da48d98d5283330fdc51b8aff0d521f0c8ce87bf2716066420a93430aba148c843914f0775066635487b70f7e4f4c2f78e37070a16b46908ee500f206648724a37968a308459d8c2b18ee46cc313892694671f043e1803523661f8a297c94b12e2322c725852f063e3fa2517c2f9277d28ae0fe8260944f049c983931284f32aac5619255073209e2511c72d25c1069603f914f034a0d8a50fc7c3143729440474a139eda08b2493c6a9124d283e44682d893fb036c0718852858f0b1c3a68e9c93a3125c717499b81f24fba4a4ccdb092a18d480047318f460cb4197866d00263e2230ec61d0e6107261cd81c8908f015c9908846920f0c3c131889c8393084460141c1838207240ab472793f2121a33ec0f10f562c9a0bfc0f1164e2ca49b48dbc81e349ec0bf872722c603c458f939316522524590877b0c1e4e4c59485c116222c0c3e0867c8e4f03c458f93931652252459085c11622266c581867d0f822c0c0bf805d27262ca42e08b110e4e023a3dac971185a145473d82a48e4f15940788b1f0e1a05fc54f89db0b7a42b4542804f061630b43e58c331df217c430582310e6e167c22284b510ae25cc73d8d190a7b1d4c16c430b809e1594475892f12e212cc68c830b1dbe11fc29e8a090a0119f60788b1f0e1a1dec5918a130c9a1fa44b845c1a7262bcc594858326d203c458f87f3164a252440d8b030c1e2c8228dc05110420b22273ce0d13fa37e20bfd25302fe139c588851b05662c8228dcb2501e2252458f45138b7a3834508862289cf05fc2738e311605139e93d80f1163e1f1c2c18d9882ff4e4c59440f181e22bcc3f7872726d21fcc5928b291c7e2c0c2b287c1164600d480e40f195e603c40bf844d9c7e1b0c624890682ff2bcc28d862d0c561c9c5888e3f16061fcc5928565011e1fbc9b48b2913b62a7c02e87370e8a0a9416c89a3134a26744d388f7122e36b445d89350c92113418581d7045a0f2c0ed817f150a38647f38acc889b36b42b28713089a114c2898d3509cd146e3938af301e238fc581808f0fde4da43f98b251652354c4978c2d0f9e28b41e08acd06c208a41538c1f18ee2c82078c7b5156e023c3938b1115e61fcc59287ef1652458c71c851b0b822c8407890c08a372bcc3f78b290e4e4da46c489a3114a2c44624886d150a0f8456640f18f6a2bcc3f78b29011e1c9c9b48ab71b12268c452832b078e2c443f98b25164203c43a6867d0fc6081462493490a351ed636191628e4f30ac36187b50f82023c3938a51156d1ed657987f30fde26445948c2b0d522c845818b2313a2284a393caf30fe61fbc61586a90f6a1ffc07e8b210d862c940478a0f159a23bc4f087c500fa1c9c23981250d023834111851918ee1a5c3138383081a48fa50cc0fd06c50b463e08b22851b08a471c828d00b6052c1b2428d84521b0c146829105e60b441b04a17860a0d9a509cb23164a00d437f8d18941f0fec8ad4a0b8dfa350a503c1c102f5280e164887d048913de35384f694032804239809c8fbb0e4c5c0469784ae1be434b87dc82bf057c7e892e693ff3ef466d8bc90d621daca0549fd9f56408a4fcc8e3059123a61fd808e8f030e4c02784b311d2215c5b4897313f2023c3e0921b006a1e024fcca2d1e5a3b9a4fbc06b11b927862d98387070a16d40e98d6893b32b4c8e789d192e625342a449c982063de24dbd3f3204526ce4db86218b9618824d6c92909c925fe47a822c92f7171c7c849798c6e328a4bac0fb13a21f7c8d3495780fa28e24a8c0990b4125061ae85a4927f1694239914e925323dc16c492589363b8a491c0fb25f91a56239869492432de44c8890780b647f2479c78d18511cbe03c872f059e26f2478c0fb0b7e1ffa477d3df23f5239607e930100fd174e4a18b950326006a165c7bd15c10016002826d8e9a4b1c3f140059a4e255c1658bef037e0b2443e82a311fa0b643a68e5f26a600144d189a5129a) (ReplayFast.packedGroup 6 0x19dc4d880a9939207943db87c113a245dc31b83830b6207c434b40898002010c2c18e53141a02240878c2727f902260008a0d0b06010c72986290b821efc08780350002160c25c87e48087000430380890152268c4d38917126a02b4506860f1b6e010a056c0a91346245c04480010b0612ec0788d290aee18a405b87c7032902a604480010f8e02b405481958ff227b49fd40ad811200042c18607021e11f43e08a05011d02a630387c70f9e1f2c16280a91c7e11f43e091788153160c25d80f1015a0654585408980021f1c2c186071c6202a43e587cf058a022472984bb01e218a40ca8b0718ee2c2a0cac583097603c431485770c0e06544f58b3722f634a45f98917125e14846be8687221e0a920cacd531262245c05bcc771b99022600087c7141a02242e28c690d8238e47a7873e8153269c49a80a9141a02242e28c691c72487c2f68d528153269c49a89a3122e160c72984bb008703c46948f310c52420499340018b0602a42e087c3011e12ec3038001139a03243f98e812456490474389a3133a1f9499a88a5117605cc1398ab08003160c0008043015217043df87c3011e12ec35486070f8e00d405b855d26e6375c3f289a507f636b45648ad51a6a2b4a05bc583008602a42e087bf006a12ec35487c3011e181c22280b7249e31244d189170b2a2d948d88a7a816f02dc31586270b06000402180a90b821efc01a84bb0d521f1c9c587c3011e4c5c93e852d2416333424e85ef253a006c16d92ed16ca271c5648ad31cae1ed469a40b7815217043df87c31cc502a631485770086181c05480b70b1a11140ca93090775065693f928a816f000402180a90c5215dc2c186070d521f8c3a18ee50d3e02040fe80b70df6117a05bc6290d0e1f8c3f385770c0e39348b689a3133a269c29c88d5126a176c0db82d910ba02dc516858f030702f40c08162816f1d0c34286290aee271c5648d5325fe163456a8575017211244e686e7063e41fc55640a98c5215dc3038913122e23544d187cb0f9e0b142ed81830bb214143f387e30d0e06540db86df0a72023c3e09346808700043038199015203c42bb8629008602dc4e38ac9159e2b441f08a551226245c6ed8ca50e2e1c6446a82310fce1a1c2ed81b705b102de3148607145a023c05b89171346012205bc6290fc6181c3f98629014a1d3405b4043815203c40cc80010fe6010a1f0cac917062b3a021c3e10d0a18a42bb8607097a1f8c34386db008614fc05b8ad5122639f42ba453f8c0e1f3c3e582c50ea600ec8538acf157239f47429344808718a430389a3134e245c49a80b71aa6274c0218b0487c318a4303833d139a12f43f3853f07c2269c49a8d5315921f0447443e180760f8229fc6290aee181c05b89eb15aa245c40143e18c0e1f1c3e787cb058a2c144ef8acf04ee2032054c0010b06181c25d87c3011e14fc1f089cd0f7e00d49768b6501510f860cc858309761f0c047853f0cc6000430387f30c4a0f84564881b15a90f8685a89a3114a181c1f0917b1892206c54046638002181c559881b0fe62afa29fcacf0b061f0c04784bb0a7e2ae485a86251346229462483e1150d14fe3e184bb139a1efc90e419980022bbc57a8607103606620d6c85d05b106662c18001035a17043e192e50fce38143038199133a22ec4d188a5011e12ec5638afb0d5e27349208ab104e631246d941ad8c0e15dc3148af515de2e0c4898bf3122e235449789a30bb6190c3e587cf035a0b1434389cf0a7d06662c187cf09761f0c92089cd19f501263e0847c800338c45b780010fe62dbc2c184bb12ba03c2000c583097603c431487c70f5238fc3398d830002022463b89e3110500063e38cbb065218a42bb8607269a29e40708ce9263a000402490d3115a2fcc33182c3079e24bc0cc8b2e8baf1f0c078846f8c521fcc1f9c7c109790eee3f984ac86fb183c95142cd97d2369c237914e83331a1c3a44155889a0b32087cc1f054e1efc1be40b387961082056c5fd0166160c2bb85d10f8e18a463c8a89160e2a8c2b28d53009e24c44978857015a12ca059cc7913c500e657f87f3007202cc30784bb1e51012e34382d880730eec01c83f300ba171408e8efb16aa3c541c381c51ad100e60598b1d0bae03c42bb83bb033211d45878b331522012c561803901c216444898bb11ca62cec5d28aed0f02443457f404b961e02cc2eb80f103322ccc02583bb01662c742eb80f10aee066423a8b331676192c0aa894b021e48bc3c0c233190e3d92087c5d701662cec0cc8b330c9608149b4810e8edf252c4bb91408097273402545e3963a4da45c145d7816606640658db7016612ec4e6819911690eee1dd85c503322ccc58780b3163a2b641f98aab15222fec56185d709761efc4e6909a8baf06645998b0f01662c741f98aab152211d40788aff26d22e0c48c8c6f1eba1fcc83443f3961e02cc0cc8b3307e603c457f87f30097012c5a243f381660664065c7bf01950eee1f983bb0ab62aaa1ddcaff0fe60eec3e18b4501e22c3c05981991666012e0258b1c87770eec1348a1a87770fcc0598199158627341dd88b516510eee56183f3016627345a28b0f163a066459985d100974da402583ba87e7175c555940507e62d122ebc26903321edc7b086d287e702cc2ad8a2884f3167411641058a660a9480b40b395fe)) (q (ReplayFast.packedGroup 6 0xc362a080f1164e029c54f8395159a2bcc1cf8a8506c2455411188ef035f089c23487db023a494477d91751d2216e2053c5410f8e06bc5889369061a2c7c114867d131a2fcc61687cf0f960f0437d91c5014e1a02186c0f1035e2c9c3d5898d185a1f1c9b48af30f961c3459287170e3203c40d78b11164e1eac4c68c2d1a1e2c8c4ca893513262e2c5f98c630f8e4da42a089db0f9e0f0417a866108ae2c0c0898a85072e2b346048b2121ea335c14681051f8211ea17ac58d0b2a034c95c8f42835f03c42a08b27035e2b341cb8a8501f61eac4c68c2d05ea37043e742f58be246aa0d7c2f51606150413480f1164e276c2a48b250f5626344c98c2d1b5a156c54281af15e62b8404e8ef9186613f4131889d061a2c7c83186ad14022c847048b22861b159438690051a2e0b8c186455b8a82248c84c8e51163d15262a080f1164e46dc58f87ab131a26e459185c123150bd62a080f1164e156c542839715e62b34941809d163e01f42a48b250d960c842b7855d040a086c17a8b210c9634bc2e086fb15c21e7c1ec84071c1e171671b8c7e85eb118417a45c18a8203c459389db0f5626344c98c2d13722e2c77c8bf1164639ec6048b210b0b192c66b847a8abb03c459385410ab62a145798397159a02742a48b250ade0c84365846d25062c7c1b2836105120f0412680990f560aa44c68b23185a1c8427887cf0be214a22a4c0f1164e1504579809d09fa4a0c58f84a10b06276c2a48ae10f561c346de898d0c1a318c6168c330f9a08ec1e088db06c2081470e455b8226172442391fe8a9315040d78a850b921ce20d7c54101e22c9c1cb8af3159a2fb462084071c362c7c10281af164115062a08ab6869719ac1a587cc8a8303c4593839d150a0e445668af313da14fe5708007131a19f2296d0410591106620c833306ed14960038c048a0b03c43d78b2689cf03ac0a744d5800200e2252c3bf05fb0bf415544539f461a74351822318524924292867e87671d943cf430b932a24d41468f7f104d0686629828d034109ce1908c3f0139079e95982308287192c64482ed140502c60a181e701622b443e38541251d079e22980b104e64a1c282830b0d762b540f3899109ce2b4410e90df076509ce0588ad10a0a1aec1398ad908a626444ec430b84e62b6428286bb15aa02c422981e7094a264427385f115a2221c3e08ad321660792139c45303ce129402c82730fda1352139c1e708a602c427387ed15aa02c42298ad10c2e0eca058cac703ce09cc35a87f3016109ce2528a9503ce29ec564804f0fde1fcc56c8ad50002159456585bd06162ab413984b50966111423f85a314222152139c8eb18de001c499808f0fa609ca185c4a5152a079c53d89c718421fbc5678ad90e1a16a418580f113723eb2252c4a50d6e14166158452897b112c33444a5958e114c61586c90d861fbc65d41e788a6172c2528ac70fde1fcc0f386c30ab632ea0f3c1e7155a12f43e08a1a897b129425e86a9159e079c5568ac713322b2454a87f315aa2b4c01a8a0a897b079c5568a51011e1f042298ac70fe6172c3f78cbb13222b2456a8ad915a62d4c20d80f083cf12942298621097a079c78e86c712f632ea25ec4530c422b3c07d84a50b961b242ad8ad515a2192c7d085a30be225d42228b5915b112967248453959600040a143b3a7fe31da13ec9311346376c32087cb0f9e0ecc285859683df11cc4b040099062319c4ed8b1101e22c9c070827d163e0e743d087a50af215ec74d8e7906ae0f340048b25094a114c0f7880b0d7e2a7a252cbf3097907be10289db088a114c341823b00d61bec38f831311fa2c8c0f786ed0de214e4775400998ce2c4407080f1164e0e743d28357040a3a6c1e68e790af615e43d08c2d17e6276c13e8b1f0f56429c4c98995097a202c118823b171631742228585153e0c4c3e581ed0df61a0c3568b210d1e1a342528009105912f658880e10f8e4da42ca427d873a115c3d8898d17e616446e38611073a1ec44c6899318c631bc419402b805600bc13e44b98e2a362c3e6445f873e3daa22ec24910fa08ea21dc32920990f86048889c877717dc6ba40f781ee26f2153c4df0bf61762146c995126a4d7213bc7970851007e305801e8333000457885bd033109ce3e180f083e31a1c41341998332294404781f1125603c20f8c199143d07964a5854883331f1ca09419580022bc20b0cabd01c22a2a065c31311f1008e0119260816f235480c404393ee1172000c0430fe60002044c7c11bb9000602180010b0602242e084bb0f86273404780c90daa032a044c9cf00861dec30385770c5202241d280b711aa1f9c3f186871cf617642ed853902c20ec416c88950dce10ec2ba8657063d02de3038913133a1f3c91583c117110226314857700020dac3038089122626743e783c1016e2e2455840b78c0e26743e585830f9e0b1449689130c5215dc4e78043210247947428e2915de448c3218b99106d022646a87e701121f8a052c62911aa1f9c3438d7d0bb606dc41340898d0e17642ed81b70a72209a021c0010f8e160c3038043067a022425d80f10c5202b492d8e31011e02dc90f80a51afa1f9c13b83fd07fe31dc3218f33054a27ac8bd8b2f03b608b438c8a54816f113414640ad89761f1c33982a700ba1edc36987f927da26d468a822b0cea) (ReplayFast.packedGroup 6 0xdac0058a85072e1ecc4c58b69131a30b435e93c30f0a114c3a1876b0d46205498c8e2126d21dcc0208a2f03be10241df414f829e2c941928f4b0595053e5928325067a2ca436d814e80df0c9436d833d038e2ca40378b25029f3d2c245406f838e2ca40ab855d13262e2c037847f11522c843b68ef3029d071e36d83250fe20c0c5b282ca82af11fc192836b01e22c9c0ab849500162c845428397038e1eca0abc157164211fc0789049164d071e4c98b8b1151055e037849d1da2055c0788b270db6071c0a783e906c208143f88cc6838f088c1018361188244ba0abc49b16060c9436d80f1164e36940ab8a9f00ba0e540e380ed2011071e0788b2708fe126c3d98993187631bc0e38da5150a013c259825f01a2048c3e2425f950a03c45938b290f66265462e8c53067a276c0698099198a4da431e827c838f0fa46d280f1164e32f41b0809901da08146768a851d42074c0e38f4082af4f4458f814f0c9a097a0a7c0f1164e2ca405387af131a26e458f406f88fe0c940788b27095e127424d869b092a1a64581814f00de055c54f824f20c62c7c32687ab131a097c4dc8b2884bf03c459383e9197a0d8404c82051a762c420abcb0304660c941b5826904be01740788b27064a0e540d587b3131a264c4c58831187631bc5b48157150a117c02782bb060e12cc17183091cb60b742ab8b250f4640dc376415781e22c9c19283950f66264c637898d185a078408d92fb02ae2c7c2df8b1119e2343c59282598fe22ca20a7c0f1164e2c0c11982db04a60be412c82ff153e01741ca87b31326262c61d8c6f16d2145457083311d6a0dec1fc810705762a14076814f01a2078c50342bba2ba117c02782bb096615642b284dc8a2b0f641df80cd06c512be590823308fe12bc349425d893a126c12d825d22ce011e023916e864b006436d8acd1aee145412a825d0f8a32d41f487f1064a2c94310819d9df60e142148125033914565908019046619f44c98b8b19f112be5c589930cf9117622e8b1e80332b341c1917707ee0e1c3f2874300322c8c8838b21093a466200ccacd07060fdc88686890cfa1f9c3138ae11cf6264c5c58c6f058e2c948bb9187070e12bc59080190fe22ca432b8b1f08ba03c4134813d0b6226d42e7810308ca274200cc52b150a2b3423f84970922040c58181eb0a2a2c444da8b1f0032050a163c38322ee0fdc8c3877b20421f943f38b23058e12be24e84ae8cc32c8c2ce87e28caf03c459389db014e1f9c3d6862d0c5626344c98c2d17163be433a45158cae2c840788b2713b61ee43e08b2915c2029c33087ad131a264c6168b8b1df239ec6be91c3054a14545928675163e088c38f868108e647ec5794675985a19ce5f8847a8cc31ee459480a701e22c9c3e08ae10a4a2ada32bc6850db619841fb87b916521f943a187c115c2195c5668d2b22ea2bca331c6572315198634286db0f721f045948ae10cae4f1c566465786620fec05380f1164e276c5168cc10f5e18b4315898b16d243543a285ea8c772c7c5918375146104d63d7898d18ce30b48338211045a0a542d791c0808704d44a84009950a029c0788b2713b62c446088ce31a9a26342bc800917e630b42ca833b008518861fb90208bf73b9c2b081090291177e19490d48b9745fc3298cd71bb2441c72081bf104d170683d84ce8a071bb437786590a0614dc4bf84e28abb029c2824409881237ca2a4c16d0949142638b8230891703c459380a70f5a264c6d6898d185a1dec4ed8b2306061bfc7378d8d25aa42540c882bd0a121a42242c2df15c111763998a9e861b03c459380a70f5e314c3e389db26d209f216fc7c11aed08ae0788b27014e1ebc4c98b8b04561e84344811d1df608cc70183f70fce189c2dc916508fe1a3c590422b81e22c9c053813d16221ebc4c68bf3045603c4593813d0ab62c42115cb891cda04f609e8a8511e2152209eca9f04562c0c09e820505be453c1b180d306190b7e0788b27014e2a7c1158b03009e04f41028bc108c61ebc4c98c3b1d420b7c094836b13b613f422e848519de17c423985a501a6302a242c307067a0f0415e85410d2208c42958e7b05b1117627e807d05be08140788b27014e1ebc4c68c6313b62c7c11781eb090a23645d682bd08b9121615f870d120d118e3d7899518ba22fc242413d809e03c459380a70f5e265462e899318de263461689db06c231041b291fb07822b8406984fd0f9a1f3c09e86fb0c7e18ec7ae84450fce1f8c83a86a50d022c7a115c0f1164e029c3d7898d185a08ac1b091fb078211b43e785f1086508ae0788b27014e1ebc4c68c2d04560d8c1e0914f0f9e11b4689422b845607f41c183f722ee1f9c3138e3284570d7404c8463091608ac366448b88c608140788b270252029c58f822f0bbe0b3c5918541091638ba2a0d177085206740e1916e861b03c46058b2685eb30e44a8417f8e6e0a943c740a781e22c9c0538a9f073e0e545428af3159a27b41868b1f0a82029c0788b27153e0e7c1ca8acd0a922c443e393690f5626346318bf30ab60bd422b8b031b4219842288c2d0e2e0dd438c898b02fe2c9454289db15c23be411686ab03d643243ed455b878200fa2a4ca8501f639dc4d581fd0d110c360788b27014e2a7c579839f150a150418683c1229e00fc588867d01f611cc4c68c2d1381))) (q (q (ReplayFast.packedGroup 6 0x40d43f1404b84220b82004c041165203c459380a70f5e26346168f2f02fe2c84025862d00822ca400c8ab701e22c9c05387af131a30b448790e31d0a001c5708993187636b44ed823105b21d5488f8e8f0fca2b34175807513da2a7c5428edf026a117c31c8b1f16061e14004404b80822ca400c8ab701e22c9c053817f16421ebc4c68c2d121e3a140038ae1132a24d44c98c3b13b61f8c343804b1cfa2e641468acd1e1a191c655936900ea08ec3bf8b03153e208443e87851dee2c7c09a8052809703c40208b29164e029c3d7868700322adc4c68c2d121e3a144ca893513b6012c1da82310c161902025d0e30095077e12c81df03a6189c0bf8b2100322adc12f8ae114a22e445168acc84bf01040ef81ab0c4e2ca400c8ab713b61f04591855d04bb2634616821f0fc5096600c8ab700822ca42ae898d000e2b846168b1f03be06ac31389db1e4e419c742822d0f8219820efc6270c6e14ac0ef8b1f02fe2c8407880411652029c5938019156e276c2ae87e70fc626341778c63185a001c8338f271d0a2b84131823112d60b6473e8acd00ea27b454f8a851a4a04d43b141df8c6e154c0bf8b21093a14ac05180410c4e03c459480a7164e276c88993c324de4dc45818b250a0a08cc3568c6d1abe26344c987e70fc62a7c0c581b10c1630b461d82ef0972213a0cfc3b5106e191a020c0410f722c8c693906e8083189c020817f1642006455b80f1164e0e441cd839d159a2a7c5428255023a3b548ba85b88083010458f817f1642189c0cf8cdb160603c459387af132636b43dc87f116460c0c9fc8b248083077c3de87f100821ee418141df82fe2c8400c87bd10da458a0cfc01902fe2c84313862b0c5a1ee4591819f03be2c7c12c8acd172203241654259962203c45938019156e1ebc4c58b69131a319c5f9862b0c5a276c19490d505b20b2442582590f42196c32c91eb097e0c7c06d933b05820d5212cc8f700322adc1948b111062319c315862d0c4e276c86c890d0af2136412c8129021a0de44cb87e123290966588817f1642006455b80f1150a33b488c810703da265a0efcb1101e22c9c00c8ab70f5e262c5b4898d18ce05fc59089db0c9a077c12c8a9f159a0ca486a890d05b2136410580731a7630441428b0284b303c45938019156e1ebc4c98c6f131a319c5f98c6302fe2c844ed864d03be2a7c03a918f15c22c0c7b688331d95077e3268c6717e6318c10893110cda4cec627877523d620120cfcb2301e22c9c00c8ab702fe2c843d7898b16d2263445e83f70fca1d0c181875d05b20b2442e887d03be12740cf8acd080e27ec8b1419f93162da46e9819e83bf0fdc0bf80f1164e006455b917708122b346328ae1033e0ddc528812104d20d7a0bfc17f16521ef40ef422b8c9626346318baf0422264c6378c6717e6115c1158051073a4ab467b88328457192c4c68c63175e082c1098ce5132631bc5f98457096a12c428584830cba27f430488330b2100f622b864b0f56159469d8859131a264c1088213041631bc01e84b50e9e132c8d241df82fe2ca400c8ab715c20cac0788b2703be1ee459187570ca624ec5f28e41238639ec6be89f90999077e00c8ae102fe2ca43dc8b2301e22c9c3d5899317162634418865301921f5c3ab8cf91152441c8e18e7b04d2109c5b28a0303ea120c9e0417f80322adc29f855d1afa264c5c583a502fe18b40ef87c11646441c67c820385d6209a0efc17f0c5a15746be8019156e26346168e8513b604f416c87c11646007c4f28230838f0edc324417f9c820b420abc687061504f62008c7a80df0b14462890112b60f44033818d031205fc38d4019827a2c8400c8acd00de2c8c3e08ae11cfa35f479f8b25027a2c840ab8b2901e22c9c05380190f5e262c5b48993171626346168acd13b63be404a867508b905fe2ca8457011904f60378b230d0a055c59480190cc62b3200cc1571652071c00c8b2502fe04f412a82c682ff055c00c8b2501e22c9c59480a70f5a438c4c68c2d00de2c8c4ed8b1126d20a340bf918a8033071c1b58157165201bc591833d01e2302409e822b061a189c86480190b9e09742d841c79642077c0e38b2483bf0dac00c8b2102ae2ca40ef83f7080e10345708657163e1ccc09e822b145634520efc157165215745908d7d06d600644c98b8b131a30b40788b2713b63bec16f8ae11df239ec33a8b1f0e6604f468a8a2b1622028c179855b0a81071e0ab8b2901e22c9c4ed88290909055e0378eba829f182c3848d7481ef1c2c1e488d880df071c59486db02ae2c0c192836b029e01bc19e8e7d040609643e281df27861a9c4a183d908122fb4313876d0d46114c517897d0b7203dc09683be84b30cf419281c71652080c2ae89931716053c59087331bb22a7a101c55d1cfa2634616801f18c61b6c4ed8b1f08fa341c852860d058208b4348859d16c9077e078855d131a318c62980a7164e1b6c4ed8e411bb619843f18b2106ce14843a188d905824f0c8528b1e82af0c941b5814f0db603c4593800b150a0e5c0ab87b3131a318c616873304b21f1c0ef4157864a0dac0788b2700162a141cb86db02ae1eb44c68c63185a071c59481df8c7611f422285f108664da20abc14f04b203c4593832506d6002c54283970f66264c5c5814f153e01bc3e381571bb22c820abc0f1164e) (ReplayFast.packedGroup 6 0x99461580cd05ee0c0c5c289a50076002400a87bf0c4e4762181c127229246e402c85c70cd619a4102844523f60d84219851f083a1344212838485ef37c43df85ed0fcd099609382210fe6183c2e387ef132246e49a680392292033404780b106620fec1328b3716562a8c3868393182a30b43f4803b03a237c2132c0cd011e02c41fd8bef019a023c05883fb0662049c3f9860f04421fbc4c891b9269a45245538b2f047a1f744598b8b19120bdc1be4221a29208820f4c7ef024d05ce09387f30fde2c2c6158173160e487c3a681950fc506662de9144832b189c3148927001105ce093819918561fcc2de87ef00722c2c066808f18421adc0b98b0515362784540870d01620e4c19883fb032a30520f2c62b0e8906660938ab30fde1fcc61580cd011e29443128884832b45844dc80090f7e2c220b9c0cd011e0b4c0644127833205cc342812682e72bdc1818199064a079406682650162023c35b819500720c9c982817315ea2bc44e78ab115de29fc22b80e103d2244c4508fdf0b2239640398605099e0f0c50941e984ca02c4066808f16d2385c5e381e8832b06540ccc19915ee0acc181419983ca2ac4066808f0d0a066401c8fc301910c960f280cd011e03248a4812704ca03349728b9a84cb09942c18325024f12ec093800884cb0c0c1328af0864b394c18143098f760022093c12706490c0e066808f03ca0322093c0cd011e079409380c883cb0c240f2830304ca0d72181c1e5024f1fb427c812683cb0c241bc81e50ff20d7c181437986120e240048379000200e43f6832487130c2425d87bb0eed0de657885c70f6e1b1c184832486bb12ec1ae435f86be1ee4093435f86be1ee43bb435f8f720c243fc826503c90d7600483258c522eaa156c2ad0bea1772184c3890f720e24181c7ed0f76002431492c484cb3f0c1bc41e58fda00e40ca8e470fda00e40008af115ee1fb402e82211ed20cf401c8265125e079457c87bf00122bd481980cd011e17dc3148a99139e2bbc53f87e71e0a4b9c13e842111da4152132c0cd011e00e46318c2d04ca2bd4577864b192a34446be86a484cb00e413282ab8f7e305c004426586ea37c43f48af4844303349fd41d18f7e00220d3c04f1dd1066e2fb83d0827f07fc9db412d941e0a72066c0cd0bae2bd42eb83090f8203341d587ed00720dd41af8df1025a0c9457c412d8bae0d7c57b40cd819a04b409f8823064e135209fc12d0fe604b409f819780020be209fc12d019a1f0c004835f0f82066c0588b17162a2a7458c8b75129630b417c8e61163104b60668302824f065401c40cd8b7a0334012846b1fe22844093813f0f7a04b209fc07d04c226ca096c35f0f822d4c31141278b7a033423585a314221f040cd9151027e00d40938c311fed049e066846b0b7a28442d191510f861ef47f880250f82027c709812d174e0734093412d813e1f0c50887bd0b461f040cd812d024f188c4ab826105561a041ae83be819b0d7c0cd80cd1322065c9408f1d034e049c05081d1093e41820d3c5bd27e1065e06689910b7a0d7c0cd819701fe408c4db8126832f03340cb822124be1f0c4c885bd06be066c5bc82650146027c24f86370b61065e0cb87c3001216f43e0807f08e6098433d86bb08f1065e066835f033626442de8a11204626dc0938b7901f2017462a85a0819b03342de835f0f82065c9548da503be168c2d083f300f218640d3897901460aac1df83f718561f0435d80350fc90fce0cb92a90f8616f43de90aa832f16f41af8ba70b6a153c4c8849e819b16f41af8197019a033c0ef93ae832f065c3e18d23004207345d3435f86be0eae1d583d18f8600221c4c9cd0ff10de627c87f885f31fbc01c42df8be62bc2130c5270711080629385190df1066e3e182f906120de41e88407221a321416f83f31322098410089ed0b7a049407f847307b60efc0108197832e066c6fc426187a20c241f9899106f244346e782df04c2028c04f89ed0b7a25e407f43f387a21fcc1bc87c70bda0fca1e8c379125600221bcc00908de0de21d5c7c108f10de6991835f8d5e30ac18443258fd20792186c7c106e90c263e08309007200043e1800915e20c3401c800116de38fc42f430d80022c5c580830d08362c62186c00122150c263f7830395e2000417cc7bd0071039e073835885e7023c57542ef89c2137c42942e38f5e00bc105821115320bbc17189d485df262c17792f711290bbe2be857f063e18a460b87e315ee1d7c2138ada85c709543598629181e1f8a16ec38713ea3de216dc23121d50b4612281f5002233f2165ca3522aa4c3a12fcc4d0662030c00683aa8013002457941df8b7622420bfc7a10cca2452078c29f02410396248801a814f2fcc631858d0b2a1e842bd80e5108a09bc16082c50cdd0106009883c80330cbc189400980822ca412f8b2300322adc0788b27014e05fc59081df0f5e26340038ae113162da46318009164a0b2c3ae85df0fca2b341fb89ed00ea2a7c6928b1f0d4e174c66581251c2a048c06885b319da166c77f42cb81e201045948b27014e05fc59087af131a30b400c8ab704be3a144ed8b23003e27940048b250462001c5708c63057606ac73e8acd00ea2a7c6928b1f058f1a9c2e942bb84ba18ac16c425f80322adc0208b2901e22c9c05387af131a001c8c542598c5a)) (q (ReplayFast.packedGroup 6 0x174427d417b8ba205ea004d29d001105be0b7800889e713cc00446158c2a002230bc619001105ae0b5800882eb05d4004460f8c2e0022277c4ef001117be31a80088bdb18cc00444eb89d600222f3c02509363e8a2f1c7a51049049e3058126805700ac368416580220592001c003101d177e1c885de889f2fd422745e18ba2178a059c3c90165175e4a48f02810b0cac04245cfa56e0c9a2e3d293064d16f62df89688b5316fc5c645a38e064c322aed38d064d156e35f93a6854f15dc1534559805a27f22a9c6cb14e914fe3628bd08a4f1ae43c8451d8062201228cc02f100114563d582f28a2745dc46f45078b92266a1d6c5bb07591416362921489ff17cc5c144f990720e8226fc61b2071135692582f2899b4abc19244c7a4da0662260d28d05f112de74f82f2887b10f425b43e387c6005225dcfdd075512e65ca8032869b1eac6af8c6d131a2654306860b185a24d448786871732107a098c4811d722ac40988af7073a42bc53f413182620d3457f8e411e410d360988ab10f5626341ce87c7000e2b6c90b81a082632ac43d58993171626345f9839d14fe12043138f17023a2bc42dc847f026212e457f8d1f069a163c1c387a11ba912e63138ab109020e7453f811d0b7211fc3d58993171622a4790413195e20b7c3038131001112c62f7800883cf15940ee886710d220840288fa9096a0edc283875103cd04060808008893f16e42a18cbf093d12be1108e4106f9122e3cf831906b900e6930803880030004807448580021782240c00123dd059e000816685f7000417d40bb800202ea23cc00119d9017e000805e88ef000474b446f8002285222ec00127ad114e00093ac889b00049c044258002120220dc00116f91036000924c8127000404943f9800231ca1f9c00119850eae0008aa8874300044f7438980021fea1bec001167d0de60008ad686e300045a1435f80021fd21aec0010fed0c9e0008b46864b000458643038002173a17cc00116350bde0008ac085a70004547426580021b5a110c0011671080600086ce83330004598419780021b620cac40d070905ce09283a082ab17dc56141278e2e45848b6892f09fe1902087c09912a211dc2d140ff91a61f3a07ac1630bb903ae22b8370819b000489f8afc816330b423e40ad8a3a131c2b840a9865e0bba047c00127cd00e607580d0806b0a8c4b6401595fa000617b800102e61284615808f002a06643df80f4802b00d417b808f166e049c07f80010b7a1fbc01c801502e6128406680090bee106c59a80b1015a144c1308d53125e30b401d92a11656043c3408223015102c6047812701fe000461582f702e6128403e807907ca23bc94b86d2815b049c07f80ad0a460692056c12701fe00043f78039006a023c2fb82f7166e00540b98df901fa354c03f892f08e630b401d8b2a811f049c07f8001002a0bdc066808f05a627840aa401585ee000409380ff019a023c3138c2b0c520024827801513c21efc71e80b0806b0bdc0b984a10d0a02b413481970da6065407f800105ee05cc25080ad04d21a140cb86d3019a049c2de87ff01fa1f8c3a180350fce4a8c1fb88ef070601f42398257040238320cbcc2b000102b60cb82f7154e1a140568c76832f1a14056819701fe049c000800906061f9c0f4c3f72851065e09380ff00020bdc0878c5082ab28b4058410f8d862482056c1270fde189c17b8001019a16f461580150bda38e46aa4001824e1fcc09387ef021e00e40568001019a023c1108a0d01622d9401a87bf1fa502b608780ff024e03340f480390002312422686a9097602b47e9410f824e065c09387f3024e0be40b984a123362c6454189d701fe0334047810f00121bd42d48931125e1c3438a871310ae30b45898ef904764c5c46d91851539043e25d81730942466c58c812701fe033404787bf02aa00d458b8b650dfe02c469a8d37021e25c44dc91f481ff049c3f780cd011e00e41328001156a001c49788af06560bdc0b984a1233603fc19293051ca6389454180b10c920e3c773812b0bcd0c96132803900020c9217bc7f3024d0ace4098d1884cb03fc066808f0566032207fc1270fe603fc3df928b01fe12ec0668627002a30aa07fc26501fe049c17b82f8864b033492e42f7956a03340478007125e05cc25081270fe61bd207fc00902e6049c066808f0c521fbc3f980390bee03fc55d88c1166d03fe09385bd064a1fbc3f9817309420334047931f01fe11144db89790a560bdc00480390bee18a40b980cd011e360c9a68a05182e001c63b89a3125e27ac59788ed25ce3c14325866d04261082192c009060703340478a2501610bde71c80c884cb00040f4803882e7049c0b98265032e2c02132ce3f02e6049c3f78b6f0fe6088601c8001242105ce09381730fe6171c3079149044246e402c826505ee0c9c1c18385060604946f3906114120c948eb4327a292049c8dc80590b8e45dc20e8e33092215141b18bb9144228749424303824e1d341c281251bce30c483042f7844209948a48127237201642e387f31322183c4f18b3716562a8c17b83f707060e140928de720c20c0c6f883258f7e18dc0518545145628848fd4303819a023c1ff81270fde00e438687e9060625c45c289a51e4e30cc77c86a50ea6130217bc1270fe6183c59b82210fde00e44c88b2b0e1a) (ReplayFast.packedGroup 6 0x66437d812302e20bdc06f82231eae18d41938cb5071103ce35388fb0cf5037e1be80df0c6a0dc417d832681bf18dc06f837d01e60be4091865b0df6066418b83f30d4e19ec4a18deb0c42064c1ae8661092a10f466684490bde002425846619f46367c9ab43f383321bec353867b088a19841f983090aee163448988d50bb21b8c6ca46618c0e17cc18483268cb703cc17c82ef0cb6181c33a465b8c6e066409186fb0cee1a9c33d844501e60be42c6891301e60be406f83d10c5215dc330837c82e3196c17981710cef18d433ac7bd064d05c61be80df01e6196c17982f905de05c2332c6270bde18f43208b950aae122a0c9c5e70326332a0b8c1710cc718a41e841718cc224b448982f90fc61f9c343875b23d605c4674864303620eda0b8c60702e20c9a330c8950dba1f8a32dc31714a1174e3de82f2862f0df418b83710c6e048c31a83270ba64082273c1e309cd196612a8daa8ba70fdc0cc8b910f7a0de41fd82f2862f18dc0cc8123002a1bec18b83f70d5a2e441bc83fb05e619ec2e98e2108ca0f6c16545d38d5a250c19083d11dfa18a46b0879e862f0c840cc86fb0d5a250c3f287430f3e21bc77e41ff8d5a1db412983170d421e7c21e867a82470f9c1e8801505e618dc0cc80f302460f9c1be82210ca6000417c81ff064e18d4303873305ee106c6c889a50af615e43f187e512b218b431585d187fa0a8c02f88fd226d0f9e1f3837c8247048c17983ab06fa088407982f901be17441b582ef0ca63904486862d0c56252c883917f104d174609182f307560df41108653000203cc17c80df06f23064177c57707a1048e00084c306fa048c0ffc22107e63902091c0f305f20df4193870904420e846be8c230c0e1f3c059910681e718dc0cc837d0df6005417783270c6a1c2c384812305e603cc00081ff0d7e03245b2837911e21884754853591de11cc30a91210b4a19944e441ff8cf611cc0ff80c91d52409a0ffc2210742156c0be8231220e35f421340f385e61e1448886a707de07fc190855b1c0203cc3538e0112861ff477e801b0f3e42ec3a184c396ca0de20ffcf5705e607fc11180c883ff1a9c1f7891105e6032404c920882470bbc1938635002a18dc0cc86fb082a1e1448886a71eae0f6c1f7894308123bf4165813f013f048c04f85d2827f3d5c353939103fe333c03f8169077d048e7d18449013f027c091813f077d11265ca848b22cd0b2e35382cb0ab638042a4441586fa0f9c1e8412d85ce04b21f7c46b0cf50f966d7830885df0df432d801485971ab44aa422785e60cac8db82f683e316ec2388433224228441f786cd00fa174206fc01506fa037c0f880bb044e327c77d4227823a3bec17f863d0d12380c1fb9165043b441c11041af87d232d41658be9044606ba0f8c7bd05de0de419482f70c6e066406f83d917da1bec29a82271e5611a433d83ab03e20be43d287a306fa0c9c31a860709860872177c9ed01bd07c606f863703320bbc0f882f306560bdc84c80fb127d0bbe06f82ef0c1e18541e882f320a60cac17b42ef8c6e066417782f306560bdc1f7862085df037c0f8cf3705ee0ca407fc9ed06f1037e06f80bb07a20df431b819901be0de405d832905ee2fb41d581f10f7a0c9c31a83270bee1c24385832905ee0cd419983310f4a0e8437d862904fa253410e902702fa0bbc2cb80ff0bb10876353865883e318dc06f837906520ccc05d82d30f4a06641be83a10df60be43de83270c6a1c2c30383d10c5209f448b88070b1a0c942228e94834b18a413e40df86fa1984193870b06d60b4c3d283a101be17c40d282f706560cb419782f307a218a433a82ef0bb2242c497910f1efe07c43f341a581be198419386350c6e06641be86fb102e0eac1f2821d1d52409c0d286a70c2a0f9e721822087cb17c419382d30f4a1e8c1be83a10c320be420a83d1034a0bcc7108a231b0a0ce419b83250d4e24bc4a582210002443c345917f1011037e33083270c6a0b4c3d2863703320df41d0867705ee198c1e083d907ca453c1f382f31c420ce419b83250cfa0be430387cf1346245c2c7858d01be112450b467d88e625044ee467786fa0c9c38582d30f4a0e84195832d065e0bcc1e885f70c5219d417785d91216242449789a70fc6443c10f4675864e1e941c5899d0fc62354a07466588d23d1c2778ff11222110c2d68f788cc718dc0cc836104460d8c33083270c6a0df41d086fb0cc618841798339066e19940be91cb06ce10ac182466586c2088c40b836311de19947a392a9070a0b7420786a71a3919961118099204e13bc3cd903a8cc70d8c2038c8505e24aa447784690cf61e740ce466186fa196e1f987f11a4e0dc205bc0b7122519666ec82208caf0b6447b864d172633f421a88a88b2716743f241938c7a1db40c944cb914a132c11885931ece082c26c463d8bde17b400d459381c6245c45285930cce3d9a31bc65f089b18dc0b8844c8c77172462b40d781ae147231bc37d06e21bf40cc45cf8b9e2a4231ac37d0dfe0dc211fc48711c2239c18f823f054518ce19e839d09aa001c5484625823a2d544518f148bc7096c61a42ff8d120bfc77d43118662178a15cc2b90621000e19680028c4715dc53840058dfe00122e8c5d10c4518862e887c48c3f174431b40218ba200820bcc5d102f118662e8861e89f7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130405a815d099902d605a84850046130401e80e7072e0e446e18167090205643958ac30e7603e40be86bf06421bec0e08daf0c2e16942d0867908d63374148824f028e040205ac0230982039c6e186fb02ce120438f87292776141c73984cc80471f940b380b5099a1b1401140b581ce00f41c884811b860fdc1fd8aaf016a1cec0f183dd04ed056607380b58df639cc9dd4023807a039c1c881670b06370c0cf848100460a140f081e3016a2aea011c5c300ae087417481590036008c0d193e081cf067c32f803d02ce120417b8329071e0b4c16b83210e561cec396871f064e078c041848502fa0b4c1d086fb04d20a4c20482f3078e3e9c8cb88c30fce268c0dc829705360a643f28c4d114a0a9416c86e9107e21cc44f821709b2031c073429383c60c8437d842907ba1e343f382f30c4e230c0ff82930fca006c870800085af0d7c3928485007a0b5c1b842e98236087216bcf4b0ba508762e18dee83ff07849c1811b05ae4be40ea419f833e07fc100c72506bd07fe0cf81ff007a0ef41af87e507f6174a0ffc19f0df600f41c893bb03fe13341af87251f8a39ca0ffc1ff007a0e446e186fb0902059c28384c104021c946758ac28403370c24081ff02ce078c0cf93bb007a0e4437d931b07da15cc18385ff050a2aea0ffc19f277600f41c88dc30df6059c24087350e522b0c2428fc5000a2aec3568e73099a015c282853f0ad201fa0f3c7c105e5067e37d872b0e761cb438f848502fa059c35f8481064200f40cf8391072e2b0c4a181c193862aec6ee87ab131a264c4ca8c2d10622e2c49a801f0f9a4d4c3ac8e7d056e107a0cfc2f7071e0b4c0f1808312860872041c3f707f610a41ed82f2807b00f40418ad480a3006c35f8b9503fe122c4888570807b00f481082ab090900f601e819f038213341bc8aad073a271c0b382690f5615944c989951b5a31bc49a81c51abe32ac0c581b103ba079c4348ad110421ab46938051090a12d4392907c833f0de456c8aad033e1eac4c68007158a349c3e08484833f0de43d58ad9155a2634616890f000e06fc0b38269033e3a3c15c84051196225a0cfc7e115b22ab44c68007158a264c6d6877b0f061f0472b403d86f2020c9dd803d038213342638aad073a271c0b3826909021eac4c68993185a36b40cf820115b21f9c3868f2720ce3a1431685310459067e1fb819e84030de40418636833f1eac4ca8935132636b42b281c51abe32ac0eb818b036210a418389e70f121c443878755033d0716316862b0fc21e249598e8f07c20ae2041c48106f22ab41ce87ab0fe22b64041819b8c5217dc0d0408386f212043d5898d155a1fc456c800707a22b1201ec03d15aa020c0a5c7f1090100f601e83c1038213341bc84c7155a0e740b3826909021dec10086850f5615944c68993185a31bc0e283df18ca2b148718e7b0e6e0a94164881d11c6014425a84b319261222026d0e31cf61cdc1db403d87820de4263804d02964eec01e8d9d038900f656881c1099a271c556837909020fac0cd861b007a13020cdcad1038213341bc8dc3138e2ab43d5898d18c600f456587b91e1245f4242414b8ef63cec041cad907820de455687ab131a30b400387cf03362b12026c083098e07042668379009a0f046e187ab131a264c6168c6f05d24eec2b284b5088a115c56581c50fbe16940a5859e85d3120421183c106f22ab43f88ad9000e0aa45628485187e0f6a0e2c96f15b1020e0b38083090107061bc8dc302ce07041428ad083830c541bc82e9277612043a684d1098e36bc6e1816700ae12042e181c1016a068c9f741c1823607840e281c10bde0752268c68509420de44e3865f0c9632ec1f583df18ca08fc26f8aca847f1d343d58be5127631dc4c985790af614ec3168b8b047d0c561bc82e92776370c0b380570902135c0eb81e103c60a142e18ad10e9a02d4263864b062a11145f2847f0cb6134218ac2e906f2370c0b382852776120426b81e103c62b443a680b519760c54263465b9b86170c2ab87ab132a24d464e85b0862b1ee49928858816b370c2e1816700ae1204362853f207a02d423f801b062a0a3c82f87aa8047342c0114637a7761ee4810848489af0de46e1816709ae0a141bc82e9277632ec846830889af0de46e1848102ce0ba49dd80570d8a4f8431b8ad104ce1d343d58307132636b43c485570b8637bc26b811b01c918de1bc8dc3050a059a31ac1d1090917fe3a68e748ae7059c2408dc300ae1b149f0828504cd0ba61bc8dc302ce015c24083210d96271414881fd0ae618d439d867903c617fc13b8ca10f2a0ba429345ff86f2370c0b38573090218d439d81e30bfd18d628283010d96271402b8321052207f43cf856d0ade149c03f8ca103c610a42ffc1a30b86263a2b9c48102ce0de46e183010d96015c1908aad098e15cc8994301938a1b2c190830104ce1dac29345738ae6015c19086cb0522081418e856d0a4e2b441bc8ad9130a1eac1ba898d0f82001c56240a38d960c84051856d228e099a2b9c77b1b7d10ce2dd84332346125466d805909a2147c2a28572887b349c3138cda87370cf41cd84ba82bb1b1478f40b78bfe057405b858c82f3006c5ca906c819f05e4067427b809e0e4c13d43f388020a9218bc38f05a50bee2228d9a82e332e496d8f1682474bec3ed40df8c6e) (ReplayFast.packedGroup 6 0x1fc41938b65232e28943f3874302b6189c3cf87790d3a12c428f8ee081df00fc01e800101de2d9417940ef807e1052041c1670902054c01f800d019600f404181b9000236bc07741b98f820bcc51281d082eb07841744153807e0d7c3de82f306e200f43dc8f4b0909052e304860507ae09bc46341479c961a343458243101103be5b280e787a20bca05ac7c101bd029e0ba81d481471d5429e4081a23e39f429e87e280cb2e5434e403f807a0e4401f8aaf00ca2b0c0658129009b1eac0cd83d0807f00fc9dd803d0722019456183fb13861eac3f3898d185a447c0f2403f809a130401f803d0722019456183cb02ce02044e1800d019604a424086070106133405184c708ae1eac075898d0f42214405340a38102120401e80cb02ce0c8400680830d66028c77e8b4b0f3d028e3b5879f0a861a72041c5270142028a026c03d07f60134065816701021acc3f386270b5101369dd803f007a0e440328ac307960f240b389c3019604a4134911f1cfa051c516804d076a133431381e50b7e16c4616847f02a5019601f803d0722052c9dd806501ce2d92032c7c700ca231c88f8e7d21c60a02032c3d300ca0f52040c03d072202d47e38abb0102020c2424081807a0e4405a93bb15763cfc04040b5807a0e4455d80b5090a3774041c7ab13262e2c04191f8816b00f41c880cb090204a43f887ab1586066c0e8408386de1f9201fc03d0722270c2408083007e131c05a8abb03723f1a05ac03f098e020c0b3803d0722032c1348285099a03bc9dd80b51f8903be01f84c7007a0e440b38481001a020c07787ab132a24d43a183210f3e1fc42ab8ac30fa60aa431a40ef807e131c041803d0722270c0b3848101de1acc55d81b98ebe1fc456181418f5626344c98c2d17161f343e78e7d0e32183423d40ef807e131c041803d0722059c13493bb1f8a3f1c35c84cd016b1ee44e18ac30e1a01c201fc08302ce00f41c8803f0d7e1ab47e3403f810600f41c8803f1f8a1ee41af403f819600fc00683ef02ce3804077803d072212043f88ac30f56263461687cf0be209c2041c03d07222d9455780830f7a2b0a041c03d07221eac5b28aaf131a30b43e387cf02aa0f4201fc03d072200fc561808301ce00f41c8803f15862d943de8aae810700f41c8803f02962b0a01fc03f0981008e3f18d3f0c8100360418167007a0e4424080cb016a1fc456189c30046131c19081a3099a1bec09482690f5626340cd8c63185a1f2c3e68f271a1a17c430684c10282111422581b90e46121485282c10a3208ec006883b205d06e607c85a4828319a4338865105821462041c48102ce032c05a8321007a0504390872303c6020c15541598c5207420a0c481019602d43f88141064e008c17b83a1098e1bec094803d090a28c44a28b8511da24d44d2882b20ce3c9c74287e50802100c20f41418902059c0658023016a00f417b83210346114c19284c708aa11143f88327074204a42df81b902820704391848523c605642518f1b1cfa191c3068836838301ec0f180830fcd05060118167019602d424083210346114c2df87930f2a1e3422286270c52050423f81d102b105062df85b71422098486b807f02820c720dcc02302ce032c05a84810642068c22985bf007a0bdc19284c708aa11143f8832707421bec4978c2d1062419c3e58e851c9a39f403585f111fa169c07c8723090a11bc10f87e3074e1baa0d1c0570d9644cc16a829082b3032c05a8159064e008c237848505ee131c37d81670902047c4a588a904421acc99889430ffa126c08b801b0b6608e431380ef0fc6093c60741598c3a3c22065c03d1b860c5c17b40b586be1ee405a80cb064a0dc4011803d098e447c0ac87a105ee1bec24283bd1e963464159897312e2082c10988ed106219a437689370c62349a0cfc57703a105661af80b501960c941b886fb02b225c468c87b90779056605a8023007a0bdc194890d0f7211ba0a9c8eb125e12cc8058e7d0a35032e05a837105ee008c26386fb007a059c240815302b212141de873d08de067c73380570df6032c17c85c90c1e18ec2cf807f088a0c6c16a8a3105220a1c49e86b904662ec46438220819712841d0857b0af20a14110826d0a5e318c4188cc90cd624dc10580cb1dd5067e194890d112a21c48428971127a25643c18d2716ca19ac3ba86ed126e3a3c105863082b3059c01180b50f72054e1428424823f318c616834a816b008c01e8167072202d408f82851b05047e05a8023007a0e449dd87b9090a047c2508167007a0e444e18023098e4084693836d06de18a414285c31576321c11f894b0982318c307901f0e95051e0b3803d16ca0a147e341018aee1eac2f98cde816b00f41c893bb099a02d437d8e7301cf1ee47e240b5899a00f41c889c302ce008c9dd84c70df609a40388ac281031f0455740718aca39cc3d589e70eaa36f44c6860d0c1630b43c382bd0f99008e011871f0401008e2408167007a067c0738dc30722008c7e28ddd0e562b0c038873b03c605f439684850eba1d6c1cb80b5003606ac1db80810982059c24083211b8610a41e0860703fe189c6b740818a4e46b439d86bf0e86073c34e92ff2342020413f84e6816b039c0b3803d0722008c6ee874326fd01c62df873b01f2078c0a992f1142209dc33c81cf00e23372011c1670046)) (q (ReplayFast.packedGroup 6 0x26c17187b904d20754019805b02e61eac4c98dad0f7a480c7f081c50aca3bd48cd89d315662b74583832b0437194c11f41fd911e36ba0eac2e3013600cc0ea8655197a32d4754822303e30c243ea902711de02640fe81f104c907f6274892483ab0c240cec7b9013606743c28516833b065c31487b905c60dac0ea8d2721c609dc3438b0914a2209c5cc8c6c832f18a43dc82e3013605d644787e282e71ab49f48658813700cc1718173165e026c0cb83e9196a1ee484c8205167a2c643268d3b02ea2c2a0cbc03302e60b8c04d819713da4b3a0cbc17305c6026c3dc826906d642bc0cb409b82e6026c5538b2f151a0e7c01982e3033a32d43dc8b3d040a474422287ab13262e2c65e80d318162c2c0fe85ab25e644920fec033197a034c2198b19229a0c2204dc2e30066067465a8cbd02e60dac134821b0f72026c0cbc1970f5506760b9819d03eb1ef4967419d82e62a3455f8ce305c60dac13487b9062e065e59e8993171626344188b2f24e62cdc2d5851724064a2c6be82eb037e195c0fa8a0282eb044c7d281e082e700cc1718175196a1ee40b992f3033a07f41c1417385c600cc18d819d04b6178c0b98383070e065c6f383f718350676171817500660fa465a831b045e0b3c0ce83f703a90c6e3dc803305c605d465e8cb504360c6c04dce1b1826026c12a83f718b64aa20f0c2ff14561a220bac2e3006607843dc81751eea2cb44f68ae3019242bc595811d21b61eac6d789930c7a2e2c92185b882eb1ee40f082e3006605d406490af24e6047486d87ab1b5e264c31e8f17063905d63dc81750f7a4b3455792330c9a1bf41cd8d2c82eb1ee417181e1215e49cc3de8ae70dfa39cc56e87e30c4e310a072c11d16f605d486d80e4863b04745c58c6f1e2a16e42e1847f063900be3a6802f0fc50d26541839d15690c766468cf31629044608887e683c30c743dc8b2d03c2349a18ec7bd0f720c7416d92cd019248cc9bd431d862e1ee418dd27307c90c5e171811103a906ae0d58826807b0cc432591c3127643642bc803c862b097c5b243078aca071217dc7ad131a20c45528d270e8e24dc5d086fd21c618a4739850c85eb1ae463e42e995c62b7c6728adc806328b45b283fb0c4e00c2172c6b90bad0b8e3dc87bd03c2398a16fc6251df50b6e93484ba85af3b9c08480c285ab2c5488b8b16856710ac02f418397e6060c7ec836885570c7c42482d9021a10ea0bfc55902fe0d5a154c5f300890a9e3d580458c5215dc4c6898b132a0a345f9890b0aea24d4022858d0bb21a1c819842f135909c63b28ef2820b192c3d7898d1afa313c49d84d905b100ce3dc803300290116302804480670c241c481050e5600cc57885f30f5615dc4c68bf30b1a0bec2ea41838aee2fcc0c1421d98c609c43ba8bf30c9a313c10e429985320bfc31e421d899e2434197851d0b220d248e8420f8c9a1c1c1074105820a08720c1c90b0b1e060c80c4105861207841c4877b006626344ca8bf3121624d43438af115f22bd416f82a709fe19041468104841f083c33542998d12047411991530b7109c66828270806326344c58b691dce097c083812908f100be316862b0fca08fc1b982eb0656209a016c031005a00bc70f89c2852713e44e142879062318c3a58eeb126d09de7338abc84e31dd4116426da1aa17aa130cb170c9a2c4a101c1bf040507de0fb8244819b318c5f9890d18b22eba01ac0350ec500ce0198ab10f7a2b6c52880cd061218a474087e30e864ecc3dc85d480330cb400c4243841644220f7c2db0c8d033600a83090f7a00cc098862913aa273c5588af515b608743f387b907fe26346338c631b5e294419592c5095a2be417190af0eea37940668191098900ce3ec87b9006505ee5f08670806700cc184838913fe1752066c995126a26346318629051a2bd457c87e3098a4b9c53f40338f720c2400a80cd07c61ef41c483f10f6642644ca8c5d126a491457a8aef15f229fc56d8daf0c9a18a460b87430eb648dc78392e7084200cc3838a99041e34ba066c01503de4f24121861b019a1ef4184817b193e072e1c28c71024a006c6ad82f50132166c2d68c4682f701ec5a785a508ce040c8ea80d1039605ea0f7c2430c3603ec00a8e77040a07bc2d2844515ea47447904243802a28d484c836306c203f403f82252791085e27780988127390404940cd819a46a410b421d8f56005210bd2890029080660e805e83ff1e941d885da83c318a418441d5982e0c22010c3d9077e00841e841c181be0df411080011c82194c8fc88a919ae1bac9a9862d05ca10d439341b986ea06641be85e51a19059e080832682a717f46bc8622829b1bc4376875b09c5052614382890d96016a077d12d0131032e2fe8982807f07441be403d82920b241bf884b0219003601f800d037200f2053cf2716ae3442041c3210d6601467a68c3f1dc20eca006c08302a600340658167090203bc0e08051029a1d0c5ca876d1b5e046c205863d014d05362408167019600340a9808301de070402887f1007e0c9c35980df06421e7c2ab814d081210a41e087cd134e24d43e983d0829b127434e40518fe21acc19081e1172a1e7c02885450c3e0f42028c6b3172a1e7c34e8b8d093a3b840a6805100fa44ca0e0c48102ce00340a980ef007e037c041803d05e60fec359832105ee) (ReplayFast.packedGroup 6 0x2fcc6338c6f171606740a5802b08ae00b40318b3b0c9643d406687a510660414304828c833b018c0e2414b804e05140ce80638f5e26345f98c67185a419c0318c63005a052a031c7a300c5067601780270f5e26345f98145161e13fc0fe817f15b239f401881f482ff0c843598174828b00bc56189c31566181c3d7902d08ae03ac4c689931316265414683750e321c5c67787a10f4a15ec2bc8bf317162da449a8d3b0b2a3dfc0c6847b0462051455d82d9152643546048aac804f00bc013813102fe2ad458e839b1046021c56f417f804e0034098817f15720e6c1ce8553150d05fe0138131001a05fc1cd839d033a009c098800d02fe0e6c8c7839d0c0e08740728a8913761eac325898d13260a345e1821b1276318c5f98c2d1716082c7a1906721ea35f4249421d8c0e0d0c19f891b1ae506760178553152105fe0178ac30c0e1eac4c682eb1021009e0138b1309421dec578802f163a2ad43d7898d185a3a1479389d720ce08c444c823b10fa2084116800715be265449a8993171630ec6338c6310462a7497482e11f720c3c0298275052a16bc336822b0022324c19482491afa11ec3168566804f00bc1768027166647d4071cf190f5e2b8c4c68c2d0091009e01387af131a319c6168bf305da038c0e2402785da1284013802b8ef61ebc4c68bf3185a319c01580e3a0ce038c5e580630297088c3d740e38f5e26343d187a504c100ae01787af132a24d44c98b8b131a319c63189f31676192c62790f50056041448691030c5a2e6414684cf1e1a1824116402b805e35f43d2832b065206745768ad90db627b410e8a90804f00bc17687af131a2fcc6168c6706122f2c01580e3059e419c031890d2192463c23e90b12532161c01340638f42194403140e3805e0c2401587af131a319c5e58995126a262c5b482ed21920a148c7939715222b6499f890d14d2177c2b0820b0426136401882d902963dfa015c2ed094200ac86483752059018e327806302fd00ae01787af131a319c5e5899318762fcc5559255189e07241a98f451aae4c4499d80e30c9e3b142d7802b057a1562184c2ed2192067601787a50f461ebc4c68c6717e6318c0168261033a2d02176c02f158640b43d782eb805e2b0c3038995126a3dfc4c68c2d0f9e264c5c58bf315721c643818375051a270c3bd90c9157643d423d82a51df201ba07fc32b065203fc17942e381c2038c38c8717046215644248c4f048222bc4cb837703760432153c7a506820d0c5fe4277880e0bca0d1c3210345019e19687a500ce0cec30880e304ee0a9a16ac57b099e1474116859517f238d2167c3cf0c22038c4564277879e184413b858e854f323c32e4277923a245c45589a306b6199c3e8426198c62fcc6168c4f121a419c19d832f0a3a484c2c8424390460e6a117c3cf205633ba115c06b045a2374182845b0485088e4c68c4f04350876017839d0f62264c5c5898d189e319c5f98c630c9603844f990ef16e21644197845100320c7c4af887b11c2417464482ed03ee42fc6a282c50e39086e3d5898d185a419c6318bc31c6a08b4267893b065e14748ed9108817f02fc3d540298436084401482230ca2193c10e42239fb62eba10ec5590e2e388c031421b84221c641e68dec83fb00bc6338bf318c62ccc5878475189e00bc5559255128e3d445d78f9b1d9a422428882c50ab1012e2ef804b152902fe05f898c83eb0f445764027865230b463390d9121a009c039857910a507ce0178b1d06ea2c4c1308a49153a437421f8ade83e31f0457141d587a22b8a0e2c02f15fd06c619086b319a503ce0798ccd1b3506be5658939162906768f5821c832f18ac3ad87e2817b18a43d787e30eb61a1c60b898d121617cc2bb914d061640642ec828d205e02f42708888831716fc16f40338456136440f402f80661fc4017418385521eaa09cc0e1065223fc3d3931d17fe317445586050c12164488c821305160154084813882e7244c48e8b69115612a488c823302e505d6857805b19a505ce1028cdc805f00bc3dc837d061200bc7338370813715941948e7313ce39fc6e58786805f00cc04d802f02e606bc17141738612026c0cb8173163218a40c58b3d030605d40fa41838be615dc3148abf13d6003456a87af145a0ca44c6828d205e3c4c0c1418b82e6065c58c85f30db60a9a0b9c17301361ee40fe87b9005e003428b81290c520a140c54197833a065c0fa418b8fc61d543a9936b18da364c3f381b103160eda017c309005e2a3404d803305c6071432a8aa7073e32d41118cbd01a6453458c8ea903e10716184802f151a2afc671899518ba26345f9839d05c60dac04d86292102305c3f1868716321ee459e8517111e1d6c3c28aa701922c2c8958826805f0c2401981d5005e32f406987b91b5e04049ad402f861200bc0b9c7b90f7a399c966402f8f720754171836b013600cc134888f032e05cc25093590f7a00bc4e18ab5157a2aec55787ab0ca631dc4c9823f0c5a18ac5c5833723f21cdc501402f805e0cac0e2821b073a338c5349203131a0f0c1e283a907fe0ff463388311aae2f3487184bf084207cc11f86f31669086e4dd8a8b04362a220e2c32b15060d2458b8b1519c6480c16a8c7713260ffc1fe862b17160a048fc8fed140500be57389cb15be2b9428a865313262e2c01791f882e7))) (q (q (ReplayFast.packedGroup 6 0x2d1455592550aba1eb40bd87a3272e26340e48ba900ae00bc555804b0059015e017845521922c3a025c02f07861f04576402d805e06344f98263119229b41eb401180661a1401385830f5a00444c68993131626546318c2d18ce30ec5b48935005a015c38c87170716012c11880cd152a2d3416c85f71efd033638c87ad131a30b41c5871704c62274187823b11b621fc118870313162da44c98c3b18ce318c108800304ea162c5a682350f920b642a3862f0ae9015e01787ad131a318c633802d13162da4342925515b20ca45a680c9003a18a4382850f0a223afc2ba401186d600cc34287ad131a318c6168c67005a015c1c587030e321c5c003826311a225ac3148c1704b23112001c21105c20c3c13a82490022000c3288ea10b99015e3d6836b00ae0324314808d82ae305a02bc02f24aa1eb44c68c6318ce00b4485851101922bb400e86291b5e305c3d2832f0d0e015c033c7c11681015e31481970dbe152a019c02f0d0a009c2c18ac313862ae40338aad00ae09a40468d810e1a1eb44c68c2d0f9a064488f89931b5a318c038860b1cfa039401982c11caa3872046c05700ce038c134802f155a2ae44e18ac30d0a1eb44c68c2d011a1f2c3e681910c1603945f880cc81c72afc558802f1586038c6ba80eb805e0552072c7ad13162da44c68c6304621a4443d833107f612a486a8419048d038e017805706421acc0338aad1572270c56186fb06ea1c5c1d9855702aa18a43d68cef132a24d451686450312165a066c3d1155d023601780291585020e1fd90ff04d901ce3148dda80cf00bc033877b06bd019e55f918300af00bc3d6898d185a2b0c6c7805700c739341e84057805e0c34561405387a21032019c2d9014614cc8024027805e009c1af402b805e0d7a014c1d106e9009e0138015005e00a4006836b004e0c9c17c860705ee06641d0802b0442192c019832508a637f4153834f0e321c5c2bd857900ae09a402982d3074627b445c82f30836132c4d14053805e192c6be83270c0e03846e3891312322fcc5d88b85125e43d45d7910f0416017a019c02b004e00a400682f905ee00cc0728052806712840cc82210c96003417b82d307320eac046942103a200bc193860708fa268c4d2894d12b20702015c029001a009c17c819900ce00a4006802705ee463c1d5839900a60b4a014c027002a00bc01382f900560c94193860705ee06641d08029044237f4019837906523eec2bd857905c601ca019c02f064e37f438c864b21ee181c1d0805700660b3c7dd80cd045a0b4c26789ed041600dc179403381fe018c1694029805e009c17c802b08a60c9c30382f70332019c1bc832900521acc01987a10af615e4071812901d640c404182330df61f043e584ab05e503ae0178199064e0e8406f847d1346269c47688b1126a19bc73e8f7f04160aaa071c02f064a0c9c17c860703320b4c0708dc7122e05cc4d1804905e500ce01783270b1a365448b846f13461f0420d4029805e0be41938329059e0c942298199075600a40cf803280cf0c9417b817f00af0eac52884db05e627b4169402b804e00ac17c405393da2944179402b805e00ac11084a1064e181c17b819907421dec02983ab0d960c84033837901c60b4c18081a300ae27141338b8f0f3e44cc1258ca1040a422c2ab92d9006e075c17986490f8202c449740e38332192c070813900e700bc1938607065222b41e683c7059e066432583a121ee04f401982d5045a1b6c10580730482222c0fd88a680cf0bdc0158066819b00bc193860701c2508445683c701cd023601783210d960c9c30382f703321e94195832d065e0bcc0468eed0b1a47ac169851d00ae0ac4899408d86d6244c05283d080cf00bc3bd83a1064e0664250822100a60eac325855305a6018c167942103a200ca031c02f0c960c9c30387a506560cb4197826105e624bc4a584071efe443c87a82b323a9014e325860721f2084487b8063059e3d1411d8231110224bc4a588211132240c1418f7f1f72023416c81d900a5018e3d2832d065e019c28e8de2805700bc19382f700560eac8c7837906520b3c8648033805e0c9c303819901be0df423781b90b46351c2bd828a80570664108802f09420c9c303819907421dec86480df08de11f44d189a711da245c45289350cde114422c860700560d5c2c48d4680571e9400c8ce923d621a4482935f0119009e017802b156a2c743d5898d000e2b7c01382430261009e0158ab51626009c580877b03e61b6c578802f163a2ad43d5898d185a419c74289d71e4e08c44b388990476001c56f8995126a264c61d8c6718c6208c54e92e91f720b84766804f083e006412c828d06a61f246b2402b805e00ac098800d00662ccc55c839d150e1eac4c6800713da2b8a019c02b026200340138063073600cc0bf839d0f562f0c4c6899318c62fcc0038c6f119e181c10e90cd10662b744f68a80806700bc0158027001a04c4031839d07362a44066802f1676192c587839d152211d44f987ab131a318c99b89ed04160d045768033069d033612a84b9081e4632031c02f1586270c559860708ae1eac07585a3131a264c4ca828d0f422af45f98c2d1af62e2c49a90f70b2a1f3c38c8f7f031a1a4423d80c918122aea015c02f00562ccc8fa80e3157100ae0178027028a1ebc4c6899318c6) (ReplayFast.packedGroup 6 0x41c2c080c1208e04dc1e081d718fd0156616906713c63c9c742826f1216001c1188967045a216c0198fed11ea222c4188c630f420a7402a82590e062994852814d097a0d1202acc2d20ce278c7938e8504de242c003823112ce08b442d80331fda318c633887b113208ec46d8003048e1eb44ca893513162da446688490f4a1e8415d85eb130210141bd80c5021a16046498f7f18d619a409587c9205100ce3148daf227215fc2fb86870ec614e481a80f480071eb44ca8935132630ec3d082111a4a000c7dc8a490b160b8412c80610f923dfa011c0111576278c3bd87ad131a262c61680071e4e3a148338ae50462259c1e88629227217dc12c8574803b00bc3bd8011004e2b0c59d801d0046019c1e8802f0f5a26346318c670f4a440c1348993171643d43258cd7132a24d462e8e430c52305c0198b991cfa06ec56c89ed221a2a44119813b25ce3c343238e07094e0152033c02f16761eb44c68c6318ce008c3d2910313262e2c4c590f50c96335c5b488bd15da39ec140809110c2224c0338ad9233a12a47739107182e01c612080f080cf00bc59d87ad0c96264c5c58cd721ea39ec0488893050226346318c6700461e948818269132a317441888bd0ef6160c1b580570db600cc7f68143053e11fc21b8cb90b022a4406080c7018a411c09b83b90782075c1fb8c7e806715f40194057805e2cec66b82c910fa0a8c47e8b41245a390c1688cf8804700bc59d87ad131a192c765890d15da0ca456c910d046643c43e0922c803b00bc0088b3b0f5a264c325898d18ce318c56189f30ef6009c2c18aab24aa157406490871ea6143c00e87c1004500ee38c87cd058219aa00bc7ad13262e2c4c680170796301a00bcc2d17e2192c66b89af08f6108400b4033805e319c631864b13e60a8c1648963003224348818547041605dc5d64023805e2d0459d8d650e0a2f644f98c3b171607e421680230e610046019803b00ce028c01380330022019c02b82690e1a36043d6898d1326318c61680071b5a3b6448787cd079e0b94793807104c608c456e8aef113a01d415c8ac90f1618e404040a38f5a026e4c6800703a9015e01d803314a2075404d80330022019c3d6898d185a243c6318a51004e160c3868f2717ea1f341e7823b0462236c071805700e239cc09a80a30c5a0d32071c7ad131a318c6168f27004e160c2508e1d0f8234f204dc02f0066004403387ad131a30b448789931b5a318c01d877b004e160c90d847d1db23a14305823b00d6236c47e809b165a10f41fa409b8f5a438c4c68c2d1d0a243c4ca8935132630ec63182fb050e08441708e1d268e15943168de080cf004401d87ad131a318c41881d1005e2ccc3bd8b41240a219449b8d2720420b9c29b83a7037e24a201dc0110066026c3d6898d185a0e2c487803b0f5a265449a898d00ce277c11885f70c5236bc8b080a30efa34ca04dc02f00221dec01989f316661eb46d7901b0c5226344c5874324421d546338b691682038c13482f5161e357c63685f90bea2e6415288190222026c56c40e3805e489a066d40715b5019e38986011ae900b611980c5132d0046016801100ce0f4492081d10309019e0e2802d805e00440198027005a019c5998b2f0d660c844ff805121ba0752033c02d002200cc0668067004e1acc19089ff00a21ebc01391830d66160c4c6898b18c630b46338b6920ce3c9c74280e3065239f42ef8bcb045a0a9431587e30e864bfc6dc80b90b5e243443184310cd1038e61683d127b103360178033002200b41348027168a460c56c87af131a262c0668c6310622da44ff8b0f0bbe39f434280e303a200bc9cb8b410cd619a43ba81970416112c22a82d9111a23dc14e814c81c70fec2548c4d083214b2066c02f002200b40198b4523062b644c6898b16d200bc73e89f30d0a07d42ef8c6718c62d941fd8c4d0bd6097c15287750e0a33dc11640678f5e2634003838c805b004401680c903a900b60178011006600b45a28aa70f5a26346318d2503a22cf2016c0c9002200cc01680270f5e263461680290f9617c4633806702f634bc22287a3088e0d5a033c3d11a79015e9b68e1c805b00bc0648027002200cc5559255005a15740e89396805b00bc3d68993187626346338c6315da27cc0e88b410e0a00744ff8b0f1d9a008e01789f30652006456c889b13da2a440278ea1057e3ee2008c02d15ea00bc008802d165e1acc59983210c52008c3d7402d8f5e00bc1ae802d0066263461690670716265449a898b16d2001c008805713d62ba403a85f70c523c9c56a868704622d347bf82d880af0c84359804a80a31bec0288374809736bc60b87e10047265449a898d185a39342fb86fb004500b63d7802f13162da45a2801123062b6401985df169a265449a898d1216318c194804b0d6627cc3148c171b5e28b48ce874325fe36e405c802d161e3c1c03380570bf2190c0c481872051019e0178c630eea019a02bc44f04de08b416c88610b5e14e40b1866b04160ab2016c02f005a2d12025c011006607140178b450df6460c56c862906520c8435989f30f5a36bc4c6898b132a1d0c6338b69126a1e7c5a68a2d0aae00b45878f070c8200742fc821304f21b92016c9ff004d00460198011005a00bc1dd8b32805b00bc59983751542063c0f8401180220eec01780110066)) (q (ReplayFast.packedGroup 6 0x39f409e82a512b60f4472688350fa6390c285871a838f2b4c2e58a9483773a1459a8ad10027279400f80130459067e1b587af07a2023631485f7011905c63bd89cb15ca2a5c3d6898d132626546168c3b171624d474285cb1afa2b9c38f8ec115ba01c4562823d1cfa04f410682d9046213742af860b04f6071a038cae50f5a264c5c585cb15ce1c7c7608add18760dac0cf939502e229f40e8804f182e09ac038419f86d61eb44c98c3b040a0b840e880718bee0c2c60b400f8146003c55d80810642000c35f819f155a06ec55987ab009626344c9898b185a22f44188b8b16d235f409e8e7d01220a8c140889311fa218403883a503a22af46ee865319f222a40a7848309c633f4375870b212501c65568abb01022abc632926707f612a477386db20b601c20e0c241053d06ee0ea8002833f02044e1832100061afc0dc8aaf0f56012c4c68c2d1df235f473d91c305b203040a3c1d11579030607b814f0461003e0cf8055018a000c0dd809b065207041fd80dd080610040ea80490f821eac05280e5131a264c32981971b5e319c4188b8b0d1a24ec0a380910546003c060889311fa33f41aa82b72125070660b9107037f074405241bb86421afc0dc8019037611ac23891d502e2016c1fb91771cca0a3c60b85ed0cf20e042dc849f1c2106ee1b580550d7e09a46fa81bb014a01ac3298ce3131a264c4188b8b1cf6470c02b41bb8b7e06ea0cfc003033e070435f8321037d075635f8f1e838314940e08dfb13962b945628ae7241a1eac3f18d7d045e053c4c6862d185a00b40e4c9e50459070635f8321033a1eaa0cfc32100061afc0cf81bf83461eba0ddca11265506e620386bf13da47542088d5b0f820fbc417873b07ba31fc71b83be8347012c1e8419f86d60c8435f87ad131a264c0038b8b15ca35f40c78ae7033b012c0e8418fa20e39041018cf882a7054c66e40038006028a05ad0671e4e3a141184063811202d40314187945a03248c18378830b1f0420a4003800600aa016c59d133e0a92009ce7d043e1f8c3f2862b07e500163f38a2d07ee47541bc40038006066401380050442061406f837d08de004c00182f7033202241d08027030e268c4ce88ed116234948528a3107560814105918306f20ca487f8895086200b43148daf0afe1a1c3ad805e805b160c020802d19b9061e00180630111004e00182f7033202241d080270b060bcc22e832b078e3e9c5db89a3041623b444f80c9146203042189183002620f45128378830b1f0400180270332001411082f701120bcc00388af01921acc8c1903102a70de411984a8805f00bc0a94181805e11220bdc02f27e9027e017809e82cf00bc0b34177805e19920b9c02f0b9d058e017862082af00bc30c4155805e18ca0a5c02f26a1051601785e0827300bc9104077805e01da09bc02f0b8d04d601785bc825700bc23a4111805e48d2082c02f272d03fe017933681eb00bc94c40f1805e3722072c02f2459023e017808e81c700bc95f40dd805e4672066c02f210d031601789f2814b00bc5a040a3805e0d7204dc02f15b102260178326810300bc561406b805e2a42033c02f163901860178b4480ab00bc59d4049805e2c3a019c02f166500760178aaa803300bc5764005805e0bdc1938685000a037c1be80011b5e039c325832b000e0f1c5b28df712962edc66b8cf921ea39ec1058a02800b160c36d87c1005e192c17b832707420bcc1958007078e252c66b90f51cf60b2404882d91086224c00280190f9a11745db89a3133a405444f88bb213a06049004019878e0cac38c80111d0a18344ce88ad192e22ec0c0913c800b00bc19382f705e60f1c1d0800500221f3422e8bb71346035410988ed089d004638c8508800b0f1c195860d01ba22b2001c0031572004400c802f16562cbc59987ad000a2cb400e898c804700bc7268b32803b001c0f84019805e000c599877b00222cac55c89df0f5a26344ca8c2d126a3a1400c8e4d106a390c426850b0fa50066017800316661eb404d8ab8800700bc1af801100062bdc00180110f5a263463188cf156200bc57f80190f5a26346168e8480331eb44c68c2d0c96318c01d899317161614003862d1c820332001c01d0006008c3d6898d000e192c6318c2d007600444678995126a262c4c98b8b1216319c0138583135e335c87a8e850b0a08ec131806b04de08b43168b991cfa210c43e88e3112623f43f38e4105420fdc0db80190066012402a8fed0f8209141ba8e07199210dc7bd848680ab15f42fb84e50bb901265738ac500922a5a019c7a5039200cc9004049a3aa10ac27281d10bee177200cc7ad0022263463188cf0c9630b401d8007135e262c4c98b8b19ae43d474285850c5a2e6473e823b10fa265449a877b121a006402a804904d207dc703848303dd01263f383f7119e1dec1e8804880ab17dc0524049847600646328d3d1df63b342b38a7c806708441038bd9052a10c41824023800600443d6898d18c6233c616801d00463be43068049155d008e32587ad131a318c616803b13262e2c2c2862d1cf61f8c0448aae8007007460280270b06004455d802313c630b479390671d0a08ec46d822d10b608c44b3889910f609bc0038ae51216319c631877b0f5a262c4ca8b6918ba000c551803300aa177c568840713da47545448c850856) (ReplayFast.packedGroup 6 0x1d4001839d150e01ac544864b0f562634014811e80eb000c09889f10019017609881950019014e246894e808b104c30940378112430c48989530aee08841d0837d01be00043298cb1112a1bac1e683cf065a02a2016c7ad1aea33bc4c983cb1716470c21c401384a64cb2007cb0922be2a2a001c0a300a6004c02282f90aee18a404485f705ee003c0018037005a0df406f805d1a1a36bc8b6832d065e26743ad875d09c2017c46a87e7036e406201bc013008a0be402982f7001e00dc03a837906521f0402ec5770c5202241be80df1b5e032c373916c806f02242fb82f705e6001c4578036808b004c0298003001e028c4888629008a032401682f306fa0f6c6d787430eb61d743f383f70f0a2444353894325fe3bcc2b8872f00fe017451783bf02da05a4667405d86d606ac16340458f0a05fc1bc8a25008a0bca029c013002a004c02e800f00a6022417c860703a2037c68689a311620f4401bc32105ee022400186a705e600dc102891f02a50176009800f00a6074406f80031222156c30b80890d4e250c3fe863d003605ac2588deb07a21694069845c8027004c051404592220f6c35389430f8213ec204892500f21e341654013801e000c3bd8013018a020404f862900ba019c8a685f30f5e0384022806b017a0e9452887e70c06037202ec013013e18a4001800f0f5e264c6378c170fc61d0c066878500ba007402489110d4e250c77993c31dfa11fc397807f279e19fc2228eaf00d616fc0f180f9022e0542066c3f70f0a24440bf80dd07b601e6488855b00f21a9c97f87c11b72152204fc0130006003c04f80db0f5e033473d803126b2026a04fc013001e1ebc4c58b69013e036e06480cc813f000c3c289110d4e156c0bf81d10c2e027c04d40cd87a2006204fc9430ffa18f400d816b09620f4422088150031004e00786850ef6004c00fc0d90f5d004e1e8809f003e0324001800f0d4e1a143bd8d8f15be038c4e587af205a00b44ca80d90df6004c49a8177058e04947018478813f007c001800f0d4e24443c287af131a30b401680cd07b60f4472686fb07de3d5c4a184091dfa04fc04f40d98bee265449a8c5d18a618a40cd87e30d0e0a347bf812f006a097413e40cd8006003c00f802d01921ebc6c789cb00260dac04686a7058e361c0c981250bde38542d98eff0012166c068402d89ee26247b1401f801e000c3d783210d4e012c0e883d10f5e2634616802d155e3be49ac801e805b26346338bcd26b2004a00fc7af131a30b41498013155e2ab455e8e7b16ca03dc00f8278802726340038ac500262b9a007c00f005a032406682f705f2022430383ab0442079c1be80df000234343f289a3134a245c4a689591fb24d4c6be8e4105ce18b4413820106523dba066c00f005a033457880c9038a067c56d40cd805a03243d78993171603640668055038e007206cc00f005a032406d87af131a2fcc62980030cbe1dec303902d186e061406c866304f903664c68c2d0c0e1f3c1628bf3186e319c32f877b1d0a068c06c8b35154606ec4f68367151203842e08eec81b326345f98c2d0c0e1f3c1a38e85058a265449a8f7f051a197c0b081c901b204b20b0c98d185a3a1430387cf058a265449a8f7f17e630dc1b581d90b2a27b40b041d993262e2c32f850f031e21320b0c993171603840b085cb14ed06163d7898d185a181c3e7902d058a265449a8f7f051a2fcc61b8993171630ec0648a971b8a2abc2e58e85109a143c8a1858d0b2a1e84070835105060eda06dcb1515be2a743d689931716172c715402d801e00b417c81850112181c11082f700061afc179841b06560f1c01b89a3134a22b4102895901b639ec6be8beb06fa00043298e43220e3dbc2e841a38ef61b6c426850f05de1632016c02d0145067e3d78ab1131a30b430387cf132a24d47bf828d17e630dc41883a5068e2bdc3e08af922e6194c3ab8e43033d00b601680030d7e1ebc0d180550f82029472183d083470c840d141c9931a30b468686070f9e0b144ca89351efe0a345f98c3710622f6c1a381bb025a194c3ab9107033f3e1400981c9104e15e447a82e719f904b661b8607109a2b4c2879143027a165407083b6805b003c016812d13862ad40408abb155e2af43d78607205a2634629827d01ee1c24616862b1df206762109106825b09a4096852500aa029407286530f5e26344c98831171639ec8e18b6500ad04b6071801913962b9457387af051a264c009825d171618ac0c7402d8642000c35f800f005a02040ce87ae805b1b6c3bd812d0a4a00b4033412d8db61dec56f802d8f5e0aa40e8400f801e000c17b802d01920614179402d8146067c1d28221074202242c181b906f21f041be80df000236bc32983291afa39f4883802d08020a040e489a3134a229444f89591fda1bb409682b5079a0d4a0e4ce85003e0722009c98d185a3a14009419f85e6022473d82211afa0f1c113858302e20df406f80010ca6390472191071f4e2d941fb83fd13460de41fc82a3114a227c8ea9047085620f20b8c6bf0e3e0fbc0ac8004801f003c064817101022aec55787c1157a37743d6819f0ca62f8c9694171801e03240b880cd00aa00743d789931716071e6be87c1014a37640c741718f5e000c0b8819f0f82197c3bd898d132626546168b8b126a13e40dd8d7d038e)))) (q (q (q (ReplayFast.packedGroup 6 0x272c572807115d2159463b830700e63b7c316804f08c60032061c8f1000501ce3a6911c80e3000c57287ad1afa265462e899318761dec3998a9700e2013c562803904d608f443b4023800611c443581df01aa2f9c47240178046005c039404d94f6030c12084a8802f005c01180550066019c2a680c903a20392014c05500660a6432580671eb60c8431e8029019a16c437d83030cd6332467286cb040a41746ea8288805309a401980550c960dac23f80870d1e050c02481ed01fd008e02587ad131a318c4678c2d18a6005c01191f504fa056423e40238f5a263463188cf13262e2c6168017004601340788b150ef640b468782a90051033614c863d0b6216e418181250d961da49d1801a8047012c3d68995126a264c5c5898d185a2fcc0a58ae515be038c571877b21ea34346be8cef1bbe01bc14682a4802f008c00b8072809b30b40264073818a015400c8033013603743258331027a1eb44c6898b117a2da460b87e5189a441c73d84a91dce0244140825f0bf6224c4308c93024240548844017804601cc0668017144a2b3a00bc7ad131a318c46780170c524a8206ac6152071033601187ad00f326344c98b8b03a2318c4678df100f24782063c00301f646ac30b861527b901ce57289cb158a2b8c32587ad131a264c6298c63185a2e2c01d8cd71cfa11ec306847d00e60742011c02300aa0064019864b0f5a264c5c590f5018e027c035801d00aa00cc3d68993171643d473d864b19ae024444e82c911c630ec4c6890b18c6031406480e50e9a07443148c1707ee0e0c1198ee91c0e013c82e8165090e33243368f11086a0b0c1d882ac819341e487840c780321eb473d899317162634418836b04d2015c0e28003010b07440f48c168047008c3d6898d18c6233c4c98b8b18a6021405ac04b015317dc0d240858126021204fc00303c239da049cc63119e30b40e883751be211f403c87cd16562cb41e583c919ae182c0ce408595ca018e54b805d8b9606f2011c0030f5a263463188cf13262e2c616836b0102023403183c106c60174077808506ea37c403c8022810b000c04e846713a245dca14408180ea01740018c63119e30b404e84fd03a20dd46f880790f9a2cac59683cb0792335c0ce4079800630b463189b9166a00ec04f407580062b8c4dc81bc80c717dc677405d95ee273c57a8adb0f5626344c98c2d171601365f8809e80970cf4001403997321d0201bc7431861009e61b89d6801b438c16c8f2f046100162fe94250f95000e0158003006e00e40018005001a460c25d82f707320b4c01386a700960bcc2898c850bc61dac08a84992785012e01c8003000a00348c18a5105ed009e01c8003000a00348c184bb05ee0e64044836b004e06641fc8211030e0bcc3e0837d214a2d5c03140398006001400691830736020425d839f01920134557403782620052003d16107a10016001800d00960bdc1108005000e0b4c1cc83ab002a00e402e81b910461f04070803680bb012c1108005000e00e431480890bee0bdc00182d307320eac26a841b13461f8c48b8001210205c417c40398006003417b82d307320eac00a8321025a1afc04483d109aa00e417c8607010a08140a4829104a2016c31e80870b720494081801b09e6014a01cc0891cf635f41e3832b05a6160c0b8815d06fa037c02d8653220e1f3473283f707fa268c10291d50592229444f83590856035441d4007800a012c11082f70006003400380a302520dac4f682f314a2305c13483fd07fe0e8c6be82a5116d001e00a89ed00ba0bcc01c8a50800b012c11082f70112000c00680270332192c03a82d307320eac00a80070c52001403c83251afa029c054910d01261f041be40a98c5202242fb82d305ee0e8426a841b182e0cac1e38b7f13460ff41ff81db02662294152822d04260d6203cc6cb010e16ec1d68bb90b6215b40544005a3aa001413b400785ee000c169801507320eac2c183a1011200341b58079064a039c3258d7d0656001c1e3894b21ea39ec16c8281111a02d44d1899d114a227c45d8fed0286280c4048cf901aa031c1ac8213256101e604385bb0b623d6c31e40759e2e32e42a780750c3e074c77d40759e2e18f400a805d823a0652025c003026201e403a82db0d7e0c8402e80cd00960202066c05d000601d406d405d8006003403c807505b604c4190812d0d7e033455d811f00ba016c18193390c7a16c42d9812524790176001800d02620b6c1e88321025a1afc043805d024a0744081846500a613cc8bb801b04a24e6c33d82af0f1a4a42096c24d23cd017602e863d0b71047e001813105b60c8435f81d500b60a3c3d5823313262e2c67c8146819b01d41e880cd0005021e246849122ee475203ac079000604c4006811d13da017403a80811b1e1afc19080390097012c3d5407580060034098811d00ba01d403c839b00721dec043805501f3019c6d787570305021e001800d06d6021c075c08d0f5500e665983210d7e047431e85b91df645dc2a884970a861e7c39d816f007101e603c80f9138602040758629193609f207cc0790006009c03a80db873a2a2431480cd1c821f0454540cd82aa32ba054c1250c3d01e6001800d06d601e44e18ab901024bd455d87ab131a264c6318c2d171600ec6be809f031e051a04fcc2d1df239ec2c24079804e) (ReplayFast.packedGroup 6 0x1ce00f8019001a01dc0248073182e020c001804b00661eb44c58c4d0fca2da44c98c3b131a20c4631877b018a1a1473d81d1014a041465b859d0eba19ac2228455089621cc04882a305b2468c43f88fd00d6053414b829b09ba085418f845f05ae0922039c00307ee037470d8383070a096c08380731356034c09b4083803e1eb44c58b69131a22f43bd8019001a1a1473d80db013603741988b6501063b9c62690d50dc206b409040db803e0064019807700921eb473d899518ba031400681d1014a1c1438381972306007404a8003026a022c0358107009e076c09d4095845a10842c9408b832a18f4045401f803e028a011d3d10005007e015800d00461dec00f40238f5a036c04a8d75004600344c58b6901c603a408884a916ca08cc3a18ef2812b036c00680950046032437d80ef800603a4353867b24ca49f407089430cc2179c0798efd030205ec2f784b081d31a9c073c9431b0e4cf2070c0030d4e418a06dc00d004603660018911229e1a9c04b8a1900fd0326353809709ee095c138408b870e0e142dc840f13d1016604e8002804700ac02c80c906ea35d43d6898d185a1f340c88af918c63b6456d83c915ea3c9c011405981921eb44c68c2d18c6005c006805901160dd43d6898d185a1f341e483cb18c63b648fa80f50c9a2984011c1971cf6008c11640d580061acc2df80fb171a08e49b8861e80b31dec06a809501920dd43d8898d18c630b446c801707820364064837500b235d206cc0032132036206ac00301920dd43d6898d185a1f341e0909901a901661e480c906ea1eb44c68c631db2262c5b48191001a1a1406d8059159e4a9473e875b0eba182c9a2405987921eb44c68c63032219345308e7b032e08b42ce805881b7020c56940d980060d841b1820501a603648528b051542302c54340d996122a2c6058aa4802f0dd476c847d0f9a06445738ae30c9a298400b40d5812a016c00686b3064206c48df8291046608143d7898d1316318c5b480c901aa12a456990a5159d035657390a515c50326064802a819b000c3598272803f1a1400f40c983a21dec3d6800d0d0a0362041c3310105025604a802a818317b46214097a632000a04ac0a3000601dc00680a900161ac424a90c9012a21bc16686a311e63e8a04ac7af13162da44c68c2d001a11f41ba80e321623b9c04a810b0061011e35885e31e9a1bdc04b848f008d02a635885e3092a463c03d40959a1a2a0a03dc9430cc101de4ff800c80e7352c0014071a36e000a01dc1350005005e0258ae300761a42006c0a3001a01c400b80771b5d005e006805500e21dec07c800d00e200643148017145a026a00bc07100d2005a038c02b002e003400c800300aa1ccc00e808f1326262c5c58b69012a026c02a81d101ca2db405240598fca2d9421080f715a500d629482170b4900b61e4822d109a008e0598592801b0034007c7ad132a3174629819b025e02d2006c02b00461eb44c58b69131a30b400680170ef6003c01689e3162a4a845688ef91cf640b4315833116ca43541528367006900b60018023002e003400787330f5a265462e8059248a07443d6898b23862da44c68c2d1df200b202cc023002e0034007812903a21eb48e1898d185a3be473d8d7d05b201644e380c115a501664c58b69131a0fec18a402d9cf635f416c885d111a0304039809515a5003e001873300a6003c5838b151546181c67783c106c60d84069820503c2302c544400f8006014c39987ad13262e2c007807b0e5a00944da89c908d213bc7a381d108860d8c23f83c1115249da012c07b05fe49440f087db1c0618f42758681004a449c66684b0801f000c3d691c3132a31744c98b8b131a20c4616914f11de0d8c0be915501a60b74922810703a2003c01687571c82441c07b84390a060ea43e6400f801e2a92029c0030e661af409192fb00b22724232848d00a6388433d84d309e6453c3cc854080471eb401180170186265462e8c53248a02d2034c0030e663aa4477873b00fa11cc89089c907de058c026c4f113a21a5c43c4023802e030c3d68995126a31744c68c2d001a008c026924515122c1c0348b3718661cdc87181e50a0101a63d6898b001a005c0268e7b131a30b477c8b69117a1dec03192a115a218ac19883fb16ca435482d8035029e2602026c0170046030c2c187ad132a31744c58b69131a003432f92450152032413280cd009a01c44148068819b000c75492fb11de27247bc86151fe213bc2d68ee28193264c6d680c9019a3c0490140cd9402000a064c00304520d948fd8a010c2a4bcc0e540a98006030c3d6899518ba008c922858313162da44c6865f0ef61ccc031804d00e201a602587ad2386265462e899318de30ec4c68c2d1df239ec6be82d9054a21744208875111a3954060889700e6013c77480e9046e02a403483c91d1218fc67740a9809608647dc407393162da44c688bd185a464454a81b506620fec25483b920b60702038ca9b012a2b22031c0030e66030c754873b0a69003600b800d0f5a012c56f8995126a264c5c5898d185a2fcc62989cb15ca038c8168cef04fa0b14314806315d2429c348818d0312163c6b986490f42159411f406380062b943998062801b005c02587ad18a6272c0548ae500462b740069107037900360618a7d0f5a264c6d6898d185a)) (q (ReplayFast.packedGroup 6 0xefc00180ce800f00641ba80090f56001c4c64021801200a400b86b3019201640458321011a012c20485c50949000e010800281ab448400140d1902e000a066c2dd0005010e0218002819317a400140c79ebe000a055c0ab000503064778002817f446c00140af8e66000a056cc41000502761b08002813302640014093a4fa000a046c4610005022e83b8002810f044c00140858646000a041c9b90005020679b800280f326ac00140738aaa000a037d1fb000501968a7800280af26d4001405185e2000a01acea9000500c65f68002805f03f4001402d86c6000a014c3d90005006e1148002802f028c001801700123cdc03383d906c6034c0b3800c80331f0400440178006002479b87ab131a314c5f9800d016a2eec4eb400d87a2002601580090145002e001803706421acc230809d000615bc236879f0e8636bc30a80348013000c014800d00123a94005801700321a9c04b80c3019246ec396816301dd00660068029001200647528129096e006c3d5898d00e600b4616806e8037000c00681351d49006600e83950135002600680290012014c00b80e1006e0c84359801900b601448df8013004a0c0c0188943003600bc7388da4805f0c0c23c85b50c7a126c8b3802f039a4de2012c05700060334230832101c21acc04e804b00aa006c34d8da508ce058c012405780060334230832101c21acc04e80550d3616e40b1863c80ab000c02592ff0f3e0264087851f015a1692025c76b0ad61e7a00cc009002e27fc0018495006e0c84359804b0dee00640e78da5038632a45de93eb1e8e46f413f83648097012c23c405381360e5c035404b8c4e359c3f14019972a105a004c0170052012c35980090236045c03240098006044c094803701c209a4004801901360374033804902561eac60b87e713260744313862d18de02942dc8b650b3a11fc40e8e44806f000c12793628013000c070832102261acc028805300122e5400d92ff0ee2094c0768cdd06c6089420e82af21c10026004849b25fe00dc2dc4009800603b40688d710011014e35989428097035406340298146005c006804b00a600f400b804b001a00a4029805506061eac016805707ee45d471d87e680af4cf41c1838500ee096c08140558152005a029cefb1c061a2408e83f70fce189c8b2404b8d66463c19081748053460c073818b0d4e00a401ec01d073e01aa014c0030f562634029802d137207448ab8aa4802f028c00180170096012402a800d007a01ac1cf801d0e6600cc3258397013600643d58d7d131a264c6318bf310622e2c87a8e7b0546015c4738079028a00a203cc003002e003401e806b072e026c1cf801d00aa1eac4c98b8b131a20c439980330c9643d400c8e7b010a015a025c003002e0154006803d00d60e7c00e87330066192c1cb809b00321eac4c6899318c620c45c590f51afa39ec151805711ce012c033854d0051012e00b800d007a01ac1cb809b073e0074043804a807b000c00b801900aa003403c809b01ba0e5400e8733006604a406287ab1afa305c4c6898b0fce2da431680c7007a019a03cc01700aa023c4c986891df62e2c11983f719f2305c0df405395420e7c543403195960e5c541402d98a6066c05a839f137d009e12b8148804b13bc2214017801a00940298ea502521eac0cd8053004a003475287ab131a2fcc616803b004e005c77c80310cbe04a43bd8e7b00e618ac0e880790f9600b4384925715a501e65e98607035e2a72016c7cb005a1f3a029c003004a005c3bd800d0e6601e409480530f56263463188cf017e01d47e640798f5626344c98b8b185a3be473d8081072e2b444e38079159d020673d8c2d1df22a244dd8a8700f335f4339406f8c5601ba039c1a1145a0442029c0030e6600c6012801700f21eaa012c003004a00c403485f70f5626346298c2d0f9e0f041b180d30202275c05a40318f56263463188cf18a602d2012c00300e6005c012803100c607444da805313920c0c3d5898d132630b45c5807722ee01741c18319046615041e087cf17a6181c67c8b1480ef17b471640318f5626344c98b8b012500960018073002e027c92881e1018214ac3d5898d185a074401891fb0e5a0092039c0030e661eac4c68c5318c6233c05a807280eb000c2df809d1f42148c8d1407380061ccc00b87ab13262e2c4c68c2d01023d6c02e852b00df0744018405da65e45ba025c0030b7602742b7846d015d00c61ba8ef908fa1f343038bd30c160f2473d89d70129005e001804b0ef6003457289cb006212dc5628733072e04645718a7d0c961eac6be813d131a26540cd814118c62fcc6168935018e005c73e8adf01c60ba436d82a500dd00c60018ae506d600c43998a970f56264c0468b8b00b900c61b587ab131a023403a401f80064f4464f8003070a0e0c77d8107046604dc6818172801b00ac00680310192058c00f800d00620324052801900e6026c06e81c50662031407080d9003a019c3d6898d131622f45b48c4d16ca435487f84a91dce0a0416c823510c2136409086e9112901ce0068031003e03a40e24031803e071400f803300320034039807700921ecc4c68bf3028a019c3d9899318de04ac73d80310092022c08e812500d6016c18181b1003a3abc23f81790bda16c203bc01f00e6006400687af1cf602a4018c0310135) (ReplayFast.packedGroup 5 0x31c6fa80d5003628b41bc401b805a272402680648033001c00a800705e60004007806901860de400c82d280030f440038015000e006c00381d10002003c17980630985006e11082f303a20df406f8001000e0034004865305f2181c68687e5134a25643768d7d05360ebc21384d91a8d0066003800f015e0eac1c98221047a1dec1fd8eb50fca22cc000875f0ec230ec38f8e7b1d820244192889d034d003e0038015001e18a400d87c1000e003c314801b0db60884179801905f211dc00f832500420eac01180070c520b4c00e87e28047170c16f4021800e003400482f9003e0c942bb86290bee06643258087016a049c1698917113e057c861898706720cdc22880d706263d6c38c88f900ba45b429584e4803f001c004800d033213fc48b80b48033001c0078629003211dc00383ab0442007c04f82d2803f36bc00ec00700120bcc31485f703321d7c00e87190e2e1f9c0068009084202cc0ed8d6e803b001c004800d0ec21d7c0cc86290bee192c72689a3133a23b446a8e7b0fce2eb40ff808b05910066003800f0c52006c00c84768037001c257401980b21c8403e832100ea3d6c02e876709da1be40d98026801f0f44007800705e60de41fd822103a2441c1be401783a21132007c007001208840cc81d106fa0004041876e801b001c1d040098112001e0078019000e005c0298067018a00241d287c1014a02f40064007801e0064003802f0389006600781c5001e005c00f80530136001c00d87850092160c03580c50cbe0024018801d009e008403087b3132626546d68c6f18ba447c01c8019014a04e469387011eaa0a9446b8db0804300243e08020803f003c00d800700120f443c2801e80370034022800f800e005c007801b0052008c752802f279100a600d800f000e00a41c48007002e01c49e44029802e015c0048029006200b475280511e8e4aa4066401b8056003c003801700120e9400d8ea527920dac02880c1122203ac031402f801200a400b8051005a015c0368c84804300a43538097122201fc01780bf00a2008c03d85e705fa02ac0b680848037006c35f80d10d2a1cec0178072801f003c0064007800e0064052801700d6008403380c500120e940478995126a00340b38629017a17cc8734021800e0714003802100c200cc00487c1015a26840524021800e0714006804b000e006408280a5002e008400e803d0192026c0038033002e01ac0628daf0f5a18a460b8197131a262c4ca8c63121624d4973809c8193000c004409d841e1d7420182c9098a0c44045c2090a8e2252025c00d000e011600c80e51b5d000e0148051013a101c6428045172e))) (q (q (ReplayFast.packedGroup 4 0x23d44b287eb0bb2190c433903509ca077421a8eae801f001c00a8009000e000c0078007002600041bc84950d620f441798ce116c9004e00480070006002c007c45303320be42d1803e801702a40004003800e005400080d90146003400480070016000c1bc81990f820df406f846f07a218a47268daf134626743ad875d11da235473e87e705920c4444f8547001e0eac10490a4801f0024003800d0002002c00183d10f820df406f83791b5e1d6c3ae86291cfa0b242378e4d13461f9c4ce88d50622227c2a381eb0e861acc02c8321011a0b9402a40038016028c000918300060f42005c0a3000e002c179801306f228940038009001a005c16983ab06f20e4c17983fb017606642c18001001e07441be846f00320c94053801b134623b4458889f1462346c20c84310212010200dc00917e23be400683fb189a39f404a4019800e00241bc85bb147a010c60a85f10161004e0058001006a4d04050876b093a34ac03c84c90132004c0b1872313a213d423386f9172e01ba009c5ed00ee13cc2cc84b08017001c00b801500021acc01b800b00b6004c01291be802f001c00a80810075003e00380168003001c00083e70f82001c00a800700020f9c0068009000e003c38f80af0002006417c85fd0aee0bcc31480b5122e430c2c680d3088a) (ReplayFast.packedGroup 3 0x432005c009000e0044007819900060be4005800d0649002e00480070022002c1bc800305f2003c2fe8577000243241be846f019618a46d78335066626a43ae875b09c239f402f4011800e113400182f9001e000400f90c9064900367268c8f09fd002e00380150012001c006800305f2003c2fe87cb1346004400583248023001c48b801106fa23b400681990006158c17c40118012001c00182f9001e17f4000804708a6261a006c007001200340018001089a011c229832518120eac0cc87170e321c0c17c800f0bfa15dc342877b26821f0429582f309fe18a4489891917e6245c05b852111aa31bc49780110842)) (q (ReplayFast.packedGroup 2 0x458406989a302b624bc48b8643130e075c2228d9b1bea1cec0b183dd0351003e003800100161a9c04b80df09ee09c43e08256801b001c004800100160384353800305f20eac0c983d103a2039c179837d01be0de41fd8d0d0fca268c3a1875b0eba22c44378ef31cfa024c11982c9017212a41bf884b0726) (ReplayFast.packedGroup 1 0x158007002a001c004800305f2181c000800b0d4e00342bb81570c52003c8698d0d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458864 : (runProg 6 (evenMask 217) (s2458864,get4 s2458864 0) p2458864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h48 h52 h58 h59 h61 h63 h92 h107 h112 h122 h125 h128 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458864 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3944,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1552 63),Z2337⟩,⟨⟨(R u7 Z285 7),Z3509,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,Z4020,Z981,Z981⟩,Z1747,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z469,Z3689,Z469,Z469⟩,⟨(R u71 Z1155 71),Z4102,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1912 6),Z2756⟩,⟨⟨(R u6 Z638 6),Z3837,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1365,(R Z2086 u43 43),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,Z3962,Z878,Z878⟩,(R u128 Z1623 128),(R Z2378 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3563,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z4041,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1799,(R Z2643 u113 113)⟩,⟨⟨(R u107 Z513 107),Z3735,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1207,Z4134,Z1207,Z1207⟩,(R u70 Z1947 70),Z2782⟩,⟨⟨(R u70 Z674 70),Z3875,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1398 u32 32),(R (R Z2166 u105 105) u122 122),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3413,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z3982,Z913,Z913⟩,(R u65 Z1679 65),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z377 1),Z3595,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4060,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1833,Z2687⟩,⟨⟨Z555,Z3778,Z555,Z555⟩,⟨Z1271,Z4160,Z1271,Z1271⟩,(R u71 Z1988 71),Z2804⟩,⟨⟨(R u71 Z714 71),Z3906,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R u107 Z2257 107),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3446,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z947,Z4002,Z947,Z947⟩,Z1720,Z2547⟩,⟨⟨Z437,Z3644,Z437,Z437⟩,⟨(R u7 Z1118 7),Z4081,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1869,Z2704⟩,⟨⟨Z599,Z3816,Z599,Z599⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2023,(R u63 Z2824 63)⟩,⟨⟨Z771,Z3926,Z771,Z771⟩,Z1512,(R Z2302 u61 61),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3325,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z849,Z3948,Z849,Z849⟩,Z1562,(R u48 Z2342 48)⟩,⟨⟨(R u7 Z293 7),Z3515,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z999 u92 92),Z4026,(R Z999 u92 92),(R Z999 u92 92)⟩,(R Z1772 u43 43),Z2613⟩,⟨⟨Z477,Z3697,Z477,Z477⟩,⟨Z1170,Z4108,Z1170,Z1170⟩,(R u6 Z1920 6),Z2761⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1373 u92 92) u123 123),Z2126,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z35,Z3376,Z35,Z35⟩,⟨Z886,Z3968,Z886,Z886⟩,(R Z1634 u92 92),(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3569,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4045,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1812,Z2675⟩,⟨⟨Z527,Z3749,Z527,Z527⟩,⟨(R u57 Z1220 57),Z4138,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1952,Z2786⟩,⟨⟨Z682,Z3879,Z682,Z682⟩,Z1430,(R u107 Z2201 107),Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3424,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,Z3986,Z924,Z924⟩,Z1695,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z391,Z3603,Z391,Z391⟩,⟨(R u70 Z1089 70),Z4065,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1837,Z2691⟩,⟨⟨Z564,Z3784,Z564,Z564⟩,Z1277,(R u71 Z1997 71),Z2809⟩,⟨⟨(R u71 Z723 71),Z3910,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,Z2264,Z3178⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3471,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z4006,Z951,Z951⟩,Z1725,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z446,Z3652,Z446,Z446⟩,⟨(R u7 Z1126 7),Z4086,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1879,Z2713⟩,⟨⟨Z609,Z3823,Z609,Z609⟩,(R (R Z1321 u92 92) u122 122),Z2038,Z2836⟩,⟨⟨(R Z791 u112 112),Z3930,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1520,(R u125 Z2312 125),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3331,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z3952,Z860,Z860⟩,Z1571,Z2348⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3522,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1003 u92 92),Z4030,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u107 Z1777 107),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z500 u43 43),Z3706,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R Z1189 u32 32),Z4114,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1925 6),Z2766⟩,⟨⟨(R u6 Z653 6),Z3861,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1379,(R (R Z2141 u44 44) u58 58),(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3384,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z3972,Z896,Z896⟩,(R u1 Z1649 1),(R u63 Z2398 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3575,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,(R Z4050 u32 32),Z1057,Z1057⟩,(R (R Z1823 u44 44) u52 52),Z2679⟩,⟨⟨Z538,Z3760,Z538,Z538⟩,⟨(R u57 Z1229 57),Z4150,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1967 7),Z2793⟩,⟨⟨(R u7 Z694 7),Z3897,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1440,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z162,Z3433,Z162,Z162⟩,⟨Z929,(R Z3990 u32 32),Z929,Z929⟩,Z1701,(R u57 Z2497 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3611,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1097 70),Z4071,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1847,Z2695⟩,⟨⟨Z575,Z3792,Z575,Z575⟩,Z1286,(R u71 Z2003 71),Z2813⟩,⟨⟨(R u71 Z730 71),(R Z3914 u32 32),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1502 u32 32),Z2276,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3486,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z965,Z4010,Z965,Z965⟩,Z1733,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z453,Z3658,Z453,Z453⟩,⟨(R u71 Z1139 71),(R Z4091 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1884,(R Z2725 u61 61)⟩,⟨⟨Z618,Z3827,Z618,Z618⟩,Z1328,(R Z2059 u112 112),Z2845⟩,⟨⟨(R u1 Z800 1),Z3934,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1526,Z2329,(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z870,Z3956,Z870,Z870⟩,Z1615,Z2362⟩,⟨⟨(R u71 Z308 71),Z3546,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,(R Z4035 u32 32),Z1019,Z1019⟩,Z1784,Z2630⟩,⟨⟨Z506,Z3712,Z506,Z506⟩,⟨Z1198,Z4119,Z1198,Z1198⟩,(R u70 Z1940 70),Z2771⟩,⟨⟨(R u70 Z667 70),Z3866,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,Z2156,Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3390,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z903,Z3976,Z903,Z903⟩,(R u1 Z1658 1),(R u48 Z2437 48)⟩,⟨⟨Z368,Z3582,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4056,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1827,Z2683⟩,⟨⟨(R Z551 u44 44),Z3767,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1235 57),Z4155,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1974 7),Z2800⟩,⟨⟨(R u7 Z701 7),Z3902,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1454 u61 61),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨Z188,Z3439,Z188,Z188⟩,⟨Z937,Z3994,Z937,Z937⟩,Z1710,(R u57 Z2505 57)⟩,⟨⟨Z428,Z3633,Z428,Z428⟩,⟨Z1105,Z4075,Z1105,Z1105⟩,Z1851,Z2699⟩,⟨⟨(R Z579 u92 92),Z3806,(R Z579 u92 92),(R Z579 u92 92)⟩,(R Z1294 u58 58),(R u48 Z2016 48),Z2819⟩,⟨⟨(R u48 Z746 48),Z3918,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1508,(R Z2297 u61 61),(R u128 (R u125 Z3188 125) 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3495,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z975 u52 52),Z4016,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1743,Z2586⟩,⟨⟨Z460,Z3665,Z460,Z460⟩,⟨(R u71 Z1148 71),(R Z4097 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1901 u69 69),(R Z2749 u113 113)⟩,⟨⟨(R Z628 u69 69),Z3831,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1345 u59 59),(R u57 Z2072 57),(R Z2857 u127 127)⟩,⟨⟨(R u1 Z811 1),Z3940,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1546,(R u48 Z2333 48),(R u128 (R (R Z3314 u112 112) u127 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3320,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3945,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u63 Z1553 63),Z2339⟩,⟨⟨(R u7 Z286 7),Z3510,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z984,Z4021,Z984,Z984⟩,Z1749,(R Z2593 u122 122)⟩,⟨⟨Z472,Z3690,Z472,Z472⟩,⟨(R u71 Z1156 71),Z4104,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1914 6),Z2758⟩,⟨⟨(R u6 Z641 6),Z3839,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2117,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z3965,Z880,Z880⟩,(R u128 Z1628 128),(R Z2379 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3564,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z4042,Z1032,Z1032⟩,Z1800,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u107 Z516 107),Z3737,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1210,Z4135,Z1210,Z1210⟩,(R u70 Z1949 70),Z2783⟩,⟨⟨(R u70 Z676 70),Z3876,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1400 u32 32),(R (R Z2167 u105 105) u122 122),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3415,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3983,Z916,Z916⟩,(R (R Z1687 u105 105) u113 113),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3596,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4061,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1834,Z2688⟩,⟨⟨Z558,Z3780,Z558,Z558⟩,⟨Z1272,Z4162,Z1272,Z1272⟩,(R u71 Z1991 71),Z2806⟩,⟨⟨(R u71 Z717 71),Z3907,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,(R u107 Z2258 107),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3456,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z948,Z4003,Z948,Z948⟩,Z1721,Z2548⟩,⟨⟨Z440,Z3645,Z440,Z440⟩,⟨(R u7 Z1120 7),Z4083,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1874 u5 5),Z2706⟩,⟨⟨(R Z601 u5 5),Z3817,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u48 Z2025 48),Z2829⟩,⟨⟨Z777,Z3927,Z777,Z777⟩,Z1513,Z2304,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3326,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z854,Z3949,Z854,Z854⟩,Z1563,(R u48 Z2343 48)⟩,⟨⟨(R u7 Z294 7),Z3517,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,Z4027,Z1000,Z1000⟩,Z1773,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z480,Z3699,Z480,Z480⟩,⟨Z1176,Z4109,Z1176,Z1176⟩,(R u6 Z1921 6),Z2762⟩,⟨⟨(R u6 Z648 6),Z3858,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1374 u89 89) u123 123),Z2135,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3378,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z3969,Z889,Z889⟩,Z1640,(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3570,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4046,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1820 u44 44) u52 52),Z2676⟩,⟨⟨Z528,Z3756,Z528,Z528⟩,⟨(R u57 Z1223 57),Z4147,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1958,Z2790⟩,⟨⟨Z686,Z3881,Z686,Z686⟩,Z1431,(R u107 Z2203 107),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3425,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3987,Z925,Z925⟩,Z1696,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z396 65),Z3606,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4066,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1839,Z2692⟩,⟨⟨Z568,Z3786,Z568,Z568⟩,Z1280,(R u71 Z1999 71),Z2810⟩,⟨⟨(R u71 Z726 71),Z3911,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,Z2265,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3472,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z4007,Z954,Z954⟩,Z1727,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z448,Z3653,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4087,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1880,(R Z2721 u61 61)⟩,⟨⟨Z610,Z3824,Z610,Z610⟩,Z1322,Z2040,Z2838⟩,⟨⟨Z792,Z3931,Z792,Z792⟩,Z1522,(R u125 Z2316 125),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3333,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,(R Z3953 u32 32),Z863,Z863⟩,Z1572,Z2354⟩,⟨⟨(R u71 Z301 71),Z3524,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z4032,Z1004,Z1004⟩,Z1778,(R Z2620 u59 59)⟩,⟨⟨Z501,Z3707,Z501,Z501⟩,⟨Z1191,Z4116,Z1191,Z1191⟩,Z1926,Z2767⟩,⟨⟨Z656,Z3862,Z656,Z656⟩,Z1383,(R Z2142 u58 58),(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3385,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3973,Z898,Z898⟩,(R u1 Z1650 1),(R u107 Z2419 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3577,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z4051,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1824 u44 44) u52 52),Z2680⟩,⟨⟨Z539,Z3761,Z539,Z539⟩,⟨(R u57 Z1231 57),Z4151,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1968 7),Z2794⟩,⟨⟨(R u7 Z695 7),Z3899,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u61 61),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z163,Z3434,Z163,Z163⟩,⟨Z931,Z3991,Z931,Z931⟩,Z1704,(R u57 Z2499 57)⟩,⟨⟨Z421,Z3613,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4072,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1848,Z2696⟩,⟨⟨(R Z576 u92 92),Z3801,(R Z576 u92 92),(R Z576 u92 92)⟩,(R Z1291 u58 58),(R u71 Z2004 71),(R u63 Z2814 63)⟩,⟨⟨(R u71 Z732 71),Z3915,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1503 u32 32),Z2278,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3488,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z972,Z4011,Z972,Z972⟩,Z1736,Z2579⟩,⟨⟨Z454,Z3660,Z454,Z454⟩,⟨(R u71 Z1142 71),(R Z4093 u32 32),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1889,(R Z2726 u61 61)⟩,⟨⟨Z619,Z3828,Z619,Z619⟩,Z1333,(R Z2061 u112 112),(R Z2853 u127 127)⟩,⟨⟨(R u1 Z802 1),Z3935,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1531,(R u48 Z2330 48),(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z3957,Z873,Z873⟩,Z1616,Z2372⟩,⟨⟨(R u71 Z309 71),Z3547,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z4036,Z1022,Z1022⟩,(R u107 Z1786 107),Z2639⟩,⟨⟨(R u107 Z507 107),Z3713,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1200,Z4120,Z1200,Z1200⟩,(R u70 Z1941 70),Z2776⟩,⟨⟨(R u70 Z668 70),Z3868,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1390,Z2158,(R u128 Z2902 128)⟩⟩,⟨⟨⟨Z88,Z3403,Z88,Z88⟩,⟨Z905,Z3979,Z905,Z905⟩,(R u1 Z1659 1),(R u48 Z2439 48)⟩,⟨⟨(R u1 Z370 1),Z3589,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4057,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1828,Z2684⟩,⟨⟨(R Z552 u44 44),Z3773,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1237,Z4156,Z1237,Z1237⟩,(R u7 Z1976 7),Z2801⟩,⟨⟨(R u7 Z703 7),Z3903,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u125 Z1469 125),(R u107 Z2251 107),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨Z189,Z3441,Z189,Z189⟩,⟨Z939,Z3997,Z939,Z939⟩,Z1715,(R u57 Z2506 57)⟩,⟨⟨Z431,Z3635,Z431,Z431⟩,⟨Z1110,(R Z4077 u32 32),Z1110,Z1110⟩,Z1852,Z2700⟩,⟨⟨Z580,Z3810,Z580,Z580⟩,(R Z1295 u58 58),Z2017,(R u63 Z2820 63)⟩,⟨⟨(R u48 Z752 48),Z3921,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1509,(R Z2299 u61 61),(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3500,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z976 u52 52),Z4017,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1744,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z463,Z3668,Z463,Z463⟩,⟨(R u71 Z1150 71),(R Z4098 u32 32),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1902 u69 69),Z2753⟩,⟨⟨(R Z630 u69 69),Z3832,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1346 u59 59),(R u57 Z2074 57),Z2859⟩,⟨⟨Z814,Z3941,Z814,Z814⟩,(R u63 Z1547 63),Z2334,(R u128 (R (R Z3315 u112 112) u127 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3321,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z3946,Z845,Z845⟩,(R Z1555 u32 32),(R u48 Z2340 48)⟩,⟨⟨(R u7 Z287 7),Z3512,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z987,Z4023,Z987,Z987⟩,Z1752,Z2594⟩,⟨⟨Z473,Z3691,Z473,Z473⟩,⟨Z1158,Z4106,Z1158,Z1158⟩,(R u6 Z1915 6),Z2759⟩,⟨⟨(R u6 Z642 6),Z3840,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2122,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3373,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z3966,Z882,Z882⟩,(R u128 Z1629 128),(R Z2381 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3566,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z4043,Z1035,Z1035⟩,Z1803,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u107 Z519 107),Z3739,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1212,Z4136,Z1212,Z1212⟩,(R u70 Z1950 70),Z2784⟩,⟨⟨(R u70 Z677 70),Z3877,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R (R Z2168 u105 105) u122 122),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3417,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z3984,Z919,Z919⟩,Z1693,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3598,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z4063,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1835,Z2689⟩,⟨⟨Z560,Z3782,Z560,Z560⟩,⟨Z1274,Z4163,Z1274,Z1274⟩,(R u71 Z1993 71),Z2807⟩,⟨⟨(R u71 Z720 71),Z3908,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,(R u107 Z2259 107),(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3469,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z949,Z4004,Z949,Z949⟩,Z1722,Z2551⟩,⟨⟨Z442,Z3647,Z442,Z442⟩,⟨(R u7 Z1122 7),Z4084,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1875 u5 5),Z2707⟩,⟨⟨(R Z602 u5 5),Z3818,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R u48 Z2028 48),Z2833⟩,⟨⟨(R Z787 u112 112),Z3928,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1518,(R u125 Z2305 125),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3327,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3950,Z856,Z856⟩,Z1565,(R u48 Z2345 48)⟩,⟨⟨(R u7 Z295 7),Z3519,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1001 u92 92),Z4028,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u107 Z1774 107),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z496 u43 43),Z3701,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R Z1184 u32 32),Z4110,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1923 6),Z2764⟩,⟨⟨(R u6 Z650 6),Z3859,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1377,(R (R Z2138 u44 44) u58 58),(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3380,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z3970,Z892,Z892⟩,(R u1 Z1644 1),(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3572,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z4048,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1821 u44 44),Z2677⟩,⟨⟨Z529,Z3758,Z529,Z529⟩,⟨(R u57 Z1225 57),Z4148,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1962 7),Z2791⟩,⟨⟨(R u7 Z688 7),Z3895,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1433,(R u107 Z2205 107),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3427,Z141,Z141⟩,⟨Z926,Z3988,Z926,Z926⟩,Z1698,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z399 65),Z3608,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4068,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1841,Z2693⟩,⟨⟨Z571,Z3787,Z571,Z571⟩,Z1281,(R u71 Z2000 71),(R u63 Z2811 63)⟩,⟨⟨(R u71 Z727 71),Z3912,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1499,Z2269,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3477,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z956,Z4008,Z956,Z956⟩,Z1730,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z450,Z3654,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4088,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1881,(R Z2722 u61 61)⟩,⟨⟨Z612,Z3825,Z612,Z612⟩,Z1323,Z2043,Z2839⟩,⟨⟨(R u1 Z795 1),Z3932,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,(R u125 Z2318 125),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,(R Z3954 u32 32),Z866,Z866⟩,(R Z1584 u127 127),Z2360⟩,⟨⟨(R u71 Z302 71),Z3531,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1009,Z4033,Z1009,Z1009⟩,(R u107 Z1780 107),Z2626⟩,⟨⟨Z503,Z3708,Z503,Z503⟩,⟨Z1194,Z4117,Z1194,Z1194⟩,(R u70 Z1935 70),Z2768⟩,⟨⟨(R u70 Z661 70),Z3863,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1384,(R (R Z2143 u44 44) u58 58),(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3386,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z900,Z3974,Z900,Z900⟩,(R u1 Z1653 1),(R u107 Z2421 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3579,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z4052,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1825 u44 44) u52 52),Z2681⟩,⟨⟨(R Z549 u44 44),Z3762,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1232 57),Z4153,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1971 7),Z2796⟩,⟨⟨(R u7 Z697 7),Z3900,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1451 u61 61),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u128 Z3095 128)⟩⟩,⟨⟨⟨Z164,Z3436,Z164,Z164⟩,⟨Z933,Z3992,Z933,Z933⟩,Z1705,(R u57 Z2502 57)⟩,⟨⟨Z424,Z3620,Z424,Z424⟩,⟨(R u70 Z1102 70),Z4073,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1849,Z2697⟩,⟨⟨(R Z577 u92 92),Z3803,(R Z577 u92 92),(R Z577 u92 92)⟩,(R Z1292 u58 58),Z2005,(R u63 Z2815 63)⟩,⟨⟨Z735,Z3916,Z735,Z735⟩,(R Z1504 u32 32),Z2280,(R u128 (R u125 Z3186 125) 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3489,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z973 u52 52),Z4012,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1741,Z2580⟩,⟨⟨Z457,Z3661,Z457,Z457⟩,⟨(R u71 Z1144 71),(R Z4095 u32 32),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1890,(R u125 Z2734 125)⟩,⟨⟨Z622,Z3829,Z622,Z622⟩,Z1339,(R Z2063 u112 112),(R Z2854 u127 127)⟩,⟨⟨(R u1 Z804 1),Z3936,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1532,(R u48 Z2331 48),(R u128 (R (R Z3311 u112 112) u127 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z3958,Z875,Z875⟩,(R u128 Z1617 128),Z2374⟩,⟨⟨(R u71 Z310 71),Z3550,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z4037,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u107 Z1789 107),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u107 Z510 107),Z3715,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1202,Z4121,Z1202,Z1202⟩,(R u70 Z1944 70),Z2777⟩,⟨⟨(R u70 Z670 70),Z3873,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1391,Z2161,(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3410,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z3980,Z907,Z907⟩,(R u65 Z1670 65),(R u48 Z2444 48)⟩,⟨⟨(R u1 Z373 1),Z3591,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4058,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1830,Z2685⟩,⟨⟨(R Z553 u44 44),Z3775,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1269,Z4158,Z1269,Z1269⟩,(R u7 Z1977 7),Z2802⟩,⟨⟨(R u7 Z704 7),Z3904,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u125 Z1470 125),(R u107 Z2252 107),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨Z190,Z3443,Z190,Z190⟩,⟨Z942,Z3998,Z942,Z942⟩,Z1716,Z2511⟩,⟨⟨Z433,Z3641,Z433,Z433⟩,⟨(R u7 Z1113 7),Z4078,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1858,Z2701⟩,⟨⟨Z590,Z3811,Z590,Z590⟩,Z1312,(R u48 Z2019 48),(R u63 Z2821 63)⟩,⟨⟨(R Z760 u32 32),Z3922,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1510,(R Z2300 u61 61),(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3501,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z977 u52 52),Z4018,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1745,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z466,Z3670,Z466,Z466⟩,⟨(R u71 Z1152 71),(R Z4099 u32 32),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1905,Z2754⟩,⟨⟨Z633,Z3833,Z633,Z633⟩,(R Z1347 u59 59),(R u57 Z2081 57),Z2862⟩,⟨⟨(R u65 Z821 65),Z3942,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1549 63),Z2335,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z847,Z3947,Z847,Z847⟩,Z1561,(R u48 Z2341 48)⟩,⟨⟨(R u7 Z292 7),Z3514,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z998 u92 92),Z4025,(R Z998 u92 92),(R Z998 u92 92)⟩,(R Z1768 u43 43),Z2607⟩,⟨⟨Z474,Z3696,Z474,Z474⟩,⟨Z1163,Z4107,Z1163,Z1163⟩,(R u6 Z1918 6),Z2760⟩,⟨⟨(R u6 Z644 6),Z3841,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2124,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3375,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z3967,Z884,Z884⟩,(R u128 Z1633 128),Z2382⟩,⟨⟨Z315,Z3568,Z315,Z315⟩,⟨Z1043,Z4044,Z1043,Z1043⟩,Z1806,Z2674⟩,⟨⟨Z521,Z3742,Z521,Z521⟩,⟨Z1213,Z4137,Z1213,Z1213⟩,(R u70 Z1951 70),Z2785⟩,⟨⟨(R u70 Z679 70),Z3878,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1429,(R Z2169 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3422,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3985,Z921,Z921⟩,Z1694,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z386 1),Z3602,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1079,(R Z4064 u32 32),Z1079,Z1079⟩,Z1836,Z2690⟩,⟨⟨Z562,Z3783,Z562,Z562⟩,⟨Z1275,Z4165,Z1275,Z1275⟩,(R u71 Z1994 71),(R u63 Z2808 63)⟩,⟨⟨(R u71 Z721 71),Z3909,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,Z2263,Z3158⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3470,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z950,Z4005,Z950,Z950⟩,Z1724,Z2560⟩,⟨⟨Z443,Z3651,Z443,Z443⟩,⟨(R u7 Z1124 7),Z4085,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1878 u5 5),Z2712⟩,⟨⟨Z607,Z3820,Z607,Z607⟩,(R (R Z1320 u89 89) u122 122),Z2034,Z2835⟩,⟨⟨(R Z789 u112 112),Z3929,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1519,(R u125 Z2310 125),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3328,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z3951,Z858,Z858⟩,Z1566,Z2346⟩,⟨⟨(R u7 Z296 7),Z3521,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1002 u92 92),Z4029,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1775,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z498 u43 43),Z3703,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨(R Z1187 u32 32),Z4111,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1924 6),Z2765⟩,⟨⟨(R u6 Z651 6),Z3860,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1378,(R (R Z2140 u44 44) u58 58),(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3382,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,Z3971,Z894,Z894⟩,(R u1 Z1647 1),(R u63 Z2396 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3574,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z4049,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1822 u52 52),Z2678⟩,⟨⟨Z533,Z3759,Z533,Z533⟩,⟨(R u57 Z1226 57),Z4149,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1965 7),Z2792⟩,⟨⟨(R u7 Z691 7),Z3896,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1439,(R u107 Z2214 107),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3432,Z161,Z161⟩,⟨Z928,(R Z3989 u32 32),Z928,Z928⟩,Z1699,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z405 65),Z3610,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4070,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1846,Z2694⟩,⟨⟨(R Z574 u92 92),Z3789,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1283,(R u71 Z2002 71),Z2812⟩,⟨⟨(R u71 Z729 71),(R Z3913 u32 32),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1500,(R Z2275 u112 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3483,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z962,Z4009,Z962,Z962⟩,Z1731,(R Z2566 u58 58)⟩,⟨⟨Z451,Z3656,Z451,Z451⟩,⟨(R u7 Z1130 7),(R Z4090 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1883,(R Z2724 u61 61)⟩,⟨⟨Z613,Z3826,Z613,Z613⟩,Z1327,Z2049,Z2844⟩,⟨⟨(R u1 Z798 1),Z3933,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1525,(R Z2324 u105 105),(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3955,Z868,Z868⟩,(R Z1586 u127 127),Z2361⟩,⟨⟨(R u71 Z303 71),Z3545,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,Z4034,Z1013,Z1013⟩,(R u107 Z1783 107),Z2627⟩,⟨⟨(R u107 Z504 107),Z3710,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1196,Z4118,Z1196,Z1196⟩,(R u70 Z1938 70),Z2770⟩,⟨⟨(R u70 Z664 70),Z3864,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1385,Z2154,(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3388,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3975,Z902,Z902⟩,(R u1 Z1655 1),(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3581,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z4054,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1826,Z2682⟩,⟨⟨(R Z550 u44 44),Z3763,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1234 57),Z4154,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1973 7),Z2797⟩,⟨⟨(R u7 Z700 7),Z3901,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1453 u61 61),(R (R u107 Z2221 107) u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨Z187,Z3437,Z187,Z187⟩,⟨Z935,Z3993,Z935,Z935⟩,Z1707,(R u57 Z2503 57)⟩,⟨⟨Z425,Z3632,Z425,Z425⟩,⟨(R u70 Z1103 70),Z4074,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1850,Z2698⟩,⟨⟨(R Z578 u92 92),Z3805,(R Z578 u92 92),(R Z578 u92 92)⟩,(R Z1293 u58 58),Z2011,(R u63 Z2817 63)⟩,⟨⟨Z739,Z3917,Z739,Z739⟩,(R Z1505 u32 32),Z2283,(R u128 (R u125 Z3187 125) 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3491,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z974 u52 52),Z4015,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1742,Z2583⟩,⟨⟨Z459,Z3663,Z459,Z459⟩,⟨(R u71 Z1146 71),(R Z4096 u32 32),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1900 u69 69),(R u125 Z2735 125)⟩,⟨⟨(R Z627 u69 69),Z3830,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1344 u59 59),(R u57 Z2070 57),(R Z2856 u127 127)⟩,⟨⟨(R u1 Z806 1),Z3939,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,(R u48 Z2332 48),(R u128 (R (R Z3313 u112 112) u127 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z3961,Z876,Z876⟩,(R u128 Z1622 128),(R Z2376 u112 112)⟩,⟨⟨(R u71 Z311 71),Z3555,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z4039,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1795,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z512,Z3733,Z512,Z512⟩,⟨Z1204,Z4133,Z1204,Z1204⟩,(R u70 Z1946 70),Z2780⟩,⟨⟨(R u70 Z673 70),Z3874,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,(R (R Z2164 u105 105) u122 122),Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3412,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z3981,Z911,Z911⟩,(R u65 Z1673 65),(R u48 Z2450 48)⟩,⟨⟨(R u1 Z376 1),Z3593,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z4059,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1832,Z2686⟩,⟨⟨Z554,Z3776,Z554,Z554⟩,⟨Z1270,Z4159,Z1270,Z1270⟩,(R u7 Z1978 7),Z2803⟩,⟨⟨(R u7 Z706 7),Z3905,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1475 u89 89),(R u107 Z2253 107),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3445,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z945,Z4001,Z945,Z945⟩,Z1718,Z2541⟩,⟨⟨Z434,Z3642,Z434,Z434⟩,⟨(R u7 Z1116 7),Z4079,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1860,Z2703⟩,⟨⟨Z596,Z3813,Z596,Z596⟩,(R (R Z1316 u89 89) u92 92),(R u48 Z2022 48),(R u63 Z2823 63)⟩,⟨⟨Z768,Z3925,Z768,Z768⟩,Z1511,(R Z2301 u61 61),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3505,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z980,(R Z4019 u32 32),Z980,Z980⟩,Z1746,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z468,Z3675,Z468,Z468⟩,⟨(R u71 Z1153 71),(R Z4100 u32 32),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1909 6),Z2755⟩,⟨⟨(R u6 Z635 6),Z3835,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1348 u59 59),(R u57 Z2083 57),Z2869⟩,⟨⟨(R u65 Z824 65),Z3943,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1550 63),Z2336,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458864 ok2458864)
