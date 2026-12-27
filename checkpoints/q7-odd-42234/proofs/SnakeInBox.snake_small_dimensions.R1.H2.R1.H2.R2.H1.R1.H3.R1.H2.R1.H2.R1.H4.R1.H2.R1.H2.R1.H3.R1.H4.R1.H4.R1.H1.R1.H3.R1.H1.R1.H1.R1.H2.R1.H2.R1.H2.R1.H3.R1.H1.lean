import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2448111 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3309887) (lf 286739) (lf 286739)) (lf 11611234469) (lf 6241755211) (lf 61030076801099)) (node (node (lf 10268893331) (lf 3391869) (lf 10268893331) (lf 10268893331)) (lf 846777897163571348) (lf 16510599366) (lf 131407411994799)) (node (node (lf 6375858207) (lf 123157785346106) (lf 6375858207) (lf 6375858207)) (lf 102816351084699) (lf 9298167940976408625308) (lf 8255266875)) (node (lf 10846928735012546469922) (lf 1613893) (lf 59930162520101) (lf 3227913))) (node (node (node (lf 1679533) (lf 3227987) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 5436465227) (lf 1062978719843958954)) (node (node (lf 720660063086346376) (lf 116558433779736) (lf 720660063086346376) (lf 720660063086346376)) (lf 9076653869361651925158) (lf 104576584825608357357961242) (lf 17248886993)) (node (node (lf 123156108132508) (lf 119860995244116) (lf 123156108132508) (lf 123156108132508)) (lf 103916399665325) (lf 15101321375) (lf 1153060608667254972)) (node (lf 1035927981531652258) (lf 1026937276964839618) (lf 1892455) (lf 3227925))) (node (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (lf 11879702701) (lf 16040845519) (lf 130307900350669)) (node (node (lf 120407194820755) (lf 125355600674856) (lf 120407194820755) (lf 120407194820755)) (lf 11511308765289750265880) (lf 68725987057755) (lf 2023651)) (node (node (lf 15235080355) (lf 126458870415456) (lf 15235080355) (lf 15235080355)) (lf 69823216705583) (lf 123710025212113) (lf 1153061708849987774)) (node (lf 8560118009301034107016) (lf 14027382921) (lf 9076843046387410583718) (lf 3227943))) (node (node (node (lf 99516339626131) (lf 3342703) (lf 99516339626131) (lf 99516339626131)) (lf 12282388643) (lf 5704933397) (lf 69826438324303)) (node (node (lf 10537361557) (lf 138550545711156) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 139103053766869) (lf 141303956300009)) (node (node (lf 125905692565667) (lf 139653681234026) (lf 125905692565667) (lf 125905692565667)) (lf 1144019320927797406) (lf 6913024035) (lf 17249018081)) (node (lf 129205167022243) (lf 12175256455500821782594) (lf 15638257833) (lf 3473717)))) (node (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 7315628109) (lf 109412288176133265261609002)) (node (node (lf 100615985488019) (lf 3506557) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 135254830006422) (lf 140203773452463)) (node (node (lf 14966595743) (lf 136351925076026) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 53332690034719) (lf 14020102025499227553884)) (node (lf 127004935774371) (lf 1459221259950268482) (lf 13134550210374361710628) (lf 3244301))) (node (node (node (lf 1433759) (lf 3359067) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 7449731147) (lf 59930565189709)) (node (node (lf 828750302635262088) (lf 126454038577176) (lf 828750302635262088) (lf 828750302635262088)) (lf 9076653868811560468630) (lf 122610379350219) (lf 1153052362330144944)) (node (node (lf 2885984291) (lf 128657088397396) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 17114587355) (lf 14093889002893577404510)) (node (lf 89464347826477860678582280) (lf 1630403) (lf 13208364209916567371846) (lf 3195163))) (node (node (node (lf 12013756563) (lf 3359079) (lf 12013756563) (lf 12013756563)) (lf 3691421747) (lf 1712335) (lf 16980484325)) (node (node (lf 981871590655615122) (lf 138549740404776) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107875993) (lf 68725718605853) (lf 17114800375)) (node (node (lf 1351717) (lf 139653010145376) (lf 1351717) (lf 1351717)) (lf 11732412989545260630046) (lf 1013431976714698912) (lf 70927023841401)) (node (lf 58827831861283) (lf 127557309087940) (lf 66527500755045) (lf 3457321))) (node (node (node (lf 117108525703317) (lf 3424627) (lf 117108525703317) (lf 117108525703317)) (lf 6863008549520194945170) (lf 6241820741) (lf 13503516619794991923246)) (node (node (lf 12684894365) (lf 116560447045686) (lf 12684894365) (lf 12684894365)) (lf 34638576115755) (lf 123709890928845) (lf 140754200477880)) (node (lf 125906229469349) (lf 5033730115) (lf 15504023779) (lf 3195139)) (node (lf 1053944578930204834) (lf 129206375243971) (lf 16712016101) (lf 3424567)))) (node (node (node (node (lf 17716936713) (lf 3227975) (lf 17716936713) (lf 17716936713)) (lf 15906349229) (lf 14832738507) (lf 131407546245291)) (node (node (lf 819742003801809042) (lf 3408255) (lf 819742003801809042) (lf 819742003801809042)) (lf 11437260579666835849238) (lf 8120868889) (lf 16040960209)) (node (node (lf 12819095703) (lf 1785946) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 69825364451359) (lf 141304224653533)) (node (lf 100617059360931) (lf 15369543875) (lf 125909316706469) (lf 3162383))) (node (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 100949364644900102929465414) (lf 68726792429645)) (node (node (lf 50031738707987) (lf 139648178307096) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136309) (lf 122060556427466) (lf 1153051262549885104)) (node (node (lf 6644097059) (lf 123159932829786) (lf 6644097059) (lf 6644097059)) (lf 1135011022429913260) (lf 17114587343) (lf 141304358953183)) (node (lf 101716168335497) (lf 1892551) (lf 13208364209366475784230) (lf 3211553))) (node (node (node (lf 46732801122323) (lf 3539303) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 1843409) (lf 16980484269)) (node (node (lf 1946378261) (lf 1474612) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 68725718556749) (lf 17114783975)) (node (node (lf 55528357437477) (lf 138553766936676) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866543) (lf 1153045214430625952) (lf 141304359002361)) (node (lf 102816082665643) (lf 127557309087880) (lf 15638257893) (lf 3309867))) (node (node (node (lf 954848893111279762) (lf 3408249) (lf 954848893111279762) (lf 954848893111279762)) (lf 11363464596172608782356) (lf 121510330671253) (lf 16040943823)) (node (node (lf 14832607389) (lf 126456051843126) (lf 14832607389) (lf 14832607389)) (lf 94905178124557991190806554) (lf 139103322218653) (lf 8523849851)) (node (lf 1026919682362613922) (lf 6644392003) (lf 15772475619) (lf 3293443)) (node (lf 7315234859) (lf 129207314800843) (lf 16712016041) (lf 3359035)))) (node (node (node (node (lf 630813) (lf 3342667) (lf 630813) (lf 630813)) (lf 7449485359) (lf 14832738501) (lf 129207851638955)) (node (node (lf 84122774184073) (lf 92369177608216) (lf 84122774184073) (lf 84122774184073)) (lf 135802102669479) (lf 52233044189211) (lf 17248936145)) (node (node (lf 1297054836638056472) (lf 1917034) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 68723570810925) (lf 140202833862875) (lf 140754468831420)) (node (lf 819750800968704162) (lf 14295867589) (lf 1062977070778040484) (lf 3293455))) (node (node (node (lf 1812127763) (lf 3195235) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 14966972619) (lf 16980484331)) (node (node (lf 102814874558611) (lf 1376296) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 122060489179290) (lf 811091)) (node (node (lf 11476967587) (lf 136354072559706) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 6510338141) (lf 140204310257855)) (node (lf 8560118009301034123428) (lf 15503843527) (lf 131407143526567) (lf 3178789))) (node (node (node (lf 10182981046451145187346) (lf 3309933) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12550840499) (lf 6107586627) (lf 1957999)) (node (node (lf 4093878293) (lf 125356405981236) (lf 4093878293) (lf 4093878293)) (lf 1116994424628740264) (lf 123709890977997) (lf 16577781943)) (node (node (lf 10773348923201055662114) (lf 138553901154406) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 860289795624386718) (lf 6778806339) (lf 141304358969569)) (node (lf 129205167038635) (lf 58829979623499) (lf 1908967) (lf 3309873))) (node (node (node (lf 30238650343447) (lf 3539321) (lf 30238650343447) (lf 30238650343447)) (lf 103916265447573) (lf 14295793812) (lf 16040911023)) (node (node (lf 4228112411) (lf 139650191573046) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 8265136760400524181660) (lf 8523833451)) (node (lf 56628003282983) (lf 13624729795) (lf 15772442787) (lf 3482023)) (node (lf 7315234853) (lf 1053962173398221003) (lf 61030211084331) (lf 3178813))))) (node (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (lf 12684992683) (lf 7315497035) (lf 61030076801067)) (node (node (lf 100615985504407) (lf 3416479) (lf 100615985504407) (lf 100615985504407)) (lf 828761849185206420) (lf 14899789974) (lf 140203773485263)) (node (node (lf 10805829787) (lf 125356808634426) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 1826911) (lf 8255135803)) (node (lf 10847144912193109418018) (lf 55531042021443) (lf 59930430971941) (lf 3293449))) (node (node (node (lf 13691617436) (lf 3277139) (lf 13691617436) (lf 13691617436)) (lf 7449468967) (lf 6376005711) (lf 1071985919098699946)) (node (node (lf 828750302635278484) (lf 119856968712216) (lf 828750302635278484) (lf 828750302635278484)) (lf 9076653869361651925142) (lf 104576584825608357357895706) (lf 17248886961)) (node (node (lf 123156108132504) (lf 123159530176596) (lf 123156108132504) (lf 123156108132504)) (lf 103916399665309) (lf 140202833862863) (lf 2089087)) (node (lf 1384489) (lf 1630279) (lf 61029942616163) (lf 3277077))) (node (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (lf 11879702697) (lf 8781650092566125297862) (lf 130307900350637)) (node (node (lf 120409073901723) (lf 126455112319016) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974313) (lf 53332555816989) (lf 2023603)) (node (node (lf 12013887651) (lf 128657893703776) (lf 12013887651) (lf 12013887651)) (lf 69823216705567) (lf 141302345490653) (lf 1153061708313116862)) (node (lf 1400875) (lf 15638077637) (lf 9076870068535266164902) (lf 3309863))) (node (node (node (lf 117108525670547) (lf 3482023) (lf 117108525670547) (lf 117108525670547)) (lf 12282388627) (lf 51132995625029) (lf 69826438324271)) (node (node (lf 12684861595) (lf 139650057355316) (lf 12684861595) (lf 12684861595)) (lf 34638710399019) (lf 121510733455517) (lf 141303956185273)) (node (node (lf 125906229436579) (lf 138555109113976) (lf 125906229436579) (lf 125906229436579)) (lf 9371806279240076607646) (lf 7181459523) (lf 1157564759124410592)) (node (lf 837765199746654370) (lf 12175328513094859710530) (lf 16712016101) (lf 3522869)))) (node (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 100344827939109294114947140) (lf 109412288167125515646877738)) (node (node (lf 10671546515) (lf 3539325) (lf 10671546515) (lf 10671546515)) (lf 11437260579666835947558) (lf 135254830006422) (lf 9372022478413690945710)) (node (node (lf 10671579287) (lf 138550948364346) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 69825498701903) (lf 14020102025499227553852)) (node (lf 100617059377319) (lf 1459221260487139394) (lf 13134568226422339960868) (lf 3260685))) (node (node (node (lf 1695903) (lf 3391835) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 6375989319) (lf 59930565189677)) (node (node (lf 1269787) (lf 128653061865496) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 122610379350171) (lf 1071986469257216176)) (node (node (lf 6644080675) (lf 136353669906516) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 14967070879) (lf 14093889002893577404478)) (node (lf 89464347826477860678565896) (lf 15503777987) (lf 13208364209916567371814) (lf 3244315))) (node (node (node (lf 801725406134829203) (lf 3408231) (lf 801725406134829203) (lf 801725406134829203)) (lf 3959857203) (lf 15101206735) (lf 15906676941)) (node (node (lf 981886983952629915) (lf 139649252048936) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297257) (lf 68725987057749) (lf 16712130791)) (node (node (lf 29139809902627) (lf 126459138850916) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309487) (lf 1153045214564941984) (lf 70927023841377)) (node (lf 10994520702001000833058) (lf 114362498449544) (lf 57731273498665) (lf 3522857))) (node (node (node (lf 117110136316053) (lf 3539315) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 6241820693) (lf 13503584176538449985582)) (node (node (lf 14832378013) (lf 119858981978166) (lf 14832378013) (lf 14832378013)) (lf 94905178124558541550665770) (lf 139103322218709) (lf 136905708339384)) (node (lf 125906229502117) (lf 5570601027) (lf 15772459235) (lf 3219847)) (node (lf 1417261) (lf 129207314784459) (lf 136904835899561) (lf 3473719)))) (node (node (node (node (lf 11342651529) (lf 3162443) (lf 11342651529) (lf 11342651529)) (lf 8707709976289488486564) (lf 15906480331) (lf 131407411962059)) (node (node (lf 1253401) (lf 3441023) (lf 1253401) (lf 1253401)) (lf 101717107957927) (lf 8120967193) (lf 16040960177)) (node (node (lf 14966579351) (lf 1835104) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 12913153249393756454942) (lf 141304224653501)) (node (lf 127005338427555) (lf 117111747289283) (lf 128108474179749) (lf 3211535))) (node (node (node (lf 1543675923) (lf 3342687) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 14027448519) (lf 68726792429613)) (node (node (lf 10404368998033204142098) (lf 98967321215016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772715033) (lf 122060556427418) (lf 1007715)) (node (node (lf 6644129827) (lf 125358956118106) (lf 6644129827) (lf 6644129827)) (lf 1135011022429913244) (lf 17114587295) (lf 141304358953151)) (node (lf 128105521160359) (lf 13893165251) (lf 128108608643239) (lf 3359011))) (node (node (node (lf 29139004497941) (lf 3391851) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 6107603027) (lf 139104127590605)) (node (node (lf 4093878299) (lf 116560312827956) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 68725718556701) (lf 2089207)) (node (node (lf 55528894308389) (lf 139653278580836) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866527) (lf 1859683) (lf 17249067261)) (node (lf 129204361732267) (lf 127557309071496) (lf 136904835916005) (lf 3522861))) (node (node (node (lf 954862087519273109) (lf 3424633) (lf 954862087519273109) (lf 954862087519273109)) (lf 11363446580124630417428) (lf 14765695172) (lf 16040943791)) (node (node (lf 8117414157133615939732) (lf 128655075131446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 139103053717709) (lf 8389615723)) (node (lf 1026919682631049378) (lf 13356277955) (lf 15504007363) (lf 3326211)) (node (lf 4094042157) (lf 129207314768067) (lf 1908905) (lf 3391803)))) (node (node (node (node (lf 147339658756124) (lf 3457357) (lf 147339658756124) (lf 147339658756124)) (lf 3154468903) (lf 15906480325) (lf 1071986469458690250)) (node (node (lf 101715094462613) (lf 100065759117336) (lf 101715094462613) (lf 101715094462613)) (lf 105015642841239) (lf 51133398278171) (lf 17248919785)) (node (node (lf 123705863954585) (lf 2031736) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 123710025195679) (lf 140754468700348)) (node (lf 1035923583082487970) (lf 15369609413) (lf 1044961022799544484) (lf 3326223))) (node (node (node (lf 5570224147) (lf 3309923) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715651750) (lf 16040714443) (lf 15906726093)) (node (node (lf 120407060603027) (lf 116559507521576) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119913) (lf 1810525) (lf 811059)) (node (node (lf 15235063971) (lf 138553095848026) (lf 15235063971) (lf 15235063971)) (lf 34638576148527) (lf 6510338129) (lf 140203773386943)) (node (lf 8560081976655523119240) (lf 14027382981) (lf 9076870068535266394310) (lf 3227941))) (node (node (node (lf 86321931657363) (lf 3342701) (lf 86321931657363) (lf 86321931657363)) (lf 12148170915) (lf 6107586579) (lf 69826438324327)) (node (node (lf 6241361941) (lf 126455917625396) (lf 6241361941) (lf 6241361941)) (lf 1116994424628740248) (lf 139103322218715) (lf 2023607)) (node (node (lf 99517145063587) (lf 139653412798566) (lf 99517145063587) (lf 99517145063587)) (lf 1144019321196298414) (lf 6778806307) (lf 17249067233)) (node (lf 102816082649251) (lf 50033081278531) (lf 15638257833) (lf 3375413))) (node (node (node (lf 1252017190694215698) (lf 3187075) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 101716973625493) (lf 120960574849172) (lf 17114718415)) (node (node (lf 6375596059) (lf 1523770) (lf 6375596059) (lf 6375596059)) (lf 105015911276715) (lf 9298167940976811344028) (lf 8523833435)) (node (lf 56628540153895) (lf 15235342531) (lf 8634112179769926238370) (lf 3547567)) (node (lf 7315365933) (lf 1053962173398212802) (lf 59930565173323) (lf 3195197))))) (node (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (lf 15906218155) (lf 6241755205) (lf 58830516477995)) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (lf 846776247694688404) (lf 16510599318) (lf 140203773485231)) (node (node (lf 10805829783) (lf 126456320278586) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 53332690034767) (lf 2072701)) (node (lf 96218610196643) (lf 55531042086981) (lf 13134568226422340206660) (lf 3178765))) (node (node (node (lf 385055) (lf 3391829) (lf 385055) (lf 385055)) (lf 7449600047) (lf 7449747535) (lf 1941613)) (node (node (lf 828746454143238280) (lf 123155503644696) (lf 828746454143238280) (lf 828746454143238280)) (lf 9076626847213796245654) (lf 104576584816600607743361050) (lf 15638077617)) (node (node (lf 1335331) (lf 125358553464916) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 140202833862815) (lf 70927023726655)) (node (lf 89462576903014139050622984) (lf 179225630400578) (lf 61029942616103) (lf 3227927))) (node (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (lf 11879686313) (lf 53331750412365) (lf 139104127639757)) (node (node (lf 120409073868947) (lf 128654135607336) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 68725718605909) (lf 1859763)) (node (node (lf 15235113123) (lf 136354475212896) (lf 15235113123) (lf 15235113123)) (lf 69823216672815) (lf 141302345474209) (lf 1148553160883421374)) (node (lf 58827831877675) (lf 14027366537) (lf 9076870067985174806694) (lf 3326247))) (node (node (node (lf 117110136283283) (lf 3359091) (lf 117110136283283) (lf 117110136283283)) (lf 12550824099) (lf 51132995624981) (lf 69826438291535)) (node (node (lf 14832345243) (lf 102266795671606) (lf 14832345243) (lf 14832345243)) (lf 34638710399003) (lf 139103053766861) (lf 140754200477928)) (node (node (lf 99517413531813) (lf 139654620758136) (lf 99517413531813) (lf 99517413531813)) (lf 1597507) (lf 7181459491) (lf 3162371)) (node (lf 1053937981860438178) (lf 120410416455883) (lf 1908965) (lf 3359031)))) (node (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 14027432139) (lf 109412288176132714901618730)) (node (node (lf 12282159251) (lf 3359103) (lf 12282159251) (lf 12282159251)) (lf 11437260579666835947542) (lf 8120967253) (lf 16040960233)) (node (node (lf 12819095707) (lf 139650460008506) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 69825498701855) (lf 14020102025499227422780)) (node (lf 127005338443943) (lf 13758931139) (lf 128108474425541) (lf 3293453))) (node (node (node (lf 1695919) (lf 3440987) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 7449731143) (lf 68726792478797)) (node (node (lf 50031738724379) (lf 136349643374616) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813353) (lf 121510733373595) (lf 1153052362329948336)) (node (node (lf 2886000675) (lf 138552693194836) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 140202699612367) (lf 14093889002893577273406)) (node (lf 92919941079177) (lf 1695943) (lf 13208337187768711561254) (lf 3277083))) (node (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 15101206733) (lf 15906676909)) (node (node (lf 981886983818403986) (lf 100067638165556) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297241) (lf 68725987057741) (lf 2040055)) (node (node (lf 55528894275619) (lf 128658162139236) (lf 55528894275619) (lf 55528894275619)) (lf 105015911309471) (lf 9445746397716005126304) (lf 70927023808609)) (node (lf 10994736874783114616866) (lf 1044949476048404616) (lf 66527500754985) (lf 3162411))) (node (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834789) (lf 5704818709) (lf 16040943847)) (node (node (lf 12684861589) (lf 123157516910646) (lf 12684861589) (lf 12684861589)) (lf 94905178124558541550665754) (lf 123709890928797) (lf 1153058410315186360)) (node (lf 810742502202319010) (lf 5033746499) (lf 15369789635) (lf 3227907)) (node (lf 3020251173) (lf 120410416439491) (lf 15638241449) (lf 3522871)))) (node (node (node (node (lf 11275534473) (lf 3195211) (lf 11275534473) (lf 11275534473)) (lf 1433647) (lf 14027432133) (lf 131407411962027)) (node (node (lf 3825410069) (lf 3506559) (lf 3825410069) (lf 3825410069)) (lf 105015777091751) (lf 189122443116568) (lf 17248936169)) (node (node (lf 14966841503) (lf 1867876) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 15101321435) (lf 141304224522429)) (node (lf 127005875298467) (lf 125907840311491) (lf 130307497435301) (lf 3244303))) (node (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 14966989007) (lf 13429720636300764741676)) (node (node (lf 102815008792731) (lf 100066832859176) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136297) (lf 999920078253801626) (lf 1007699)) (node (node (lf 87650737709102135901454371) (lf 126458467762266) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022429847708) (lf 9371954918371161129118) (lf 141304358756543)) (node (lf 101716168319113) (lf 127007486173379) (lf 135805324288167) (lf 3457315))) (node (node (node (lf 46732801155093) (lf 3441003) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 5704933443) (lf 139104127590573)) (node (node (lf 6241361947) (lf 119858847760436) (lf 6241361947) (lf 6241361947)) (lf 136901614182553) (lf 105180088500219139439820828) (lf 17114783927)) (node (node (lf 55528894341157) (lf 128658296356966) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833775) (lf 6913040483) (lf 141304359002337)) (node (lf 102815948431523) (lf 1663051) (lf 15638257893) (lf 3178801))) (node (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 120960574849172) (lf 17114718439)) (node (node (lf 1302559) (lf 136351656640566) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 139103053717661) (lf 8389615707)) (node (lf 1368103) (lf 13624713411) (lf 15504007331) (lf 3350935)) (node (lf 7315267629) (lf 981897982156300482) (lf 16712016041) (lf 3440955)))) (node (node (node (node (lf 1417373) (lf 3490127) (lf 1417373) (lf 1417373)) (lf 4228243499) (lf 15906611405) (lf 1071986469458690218)) (node (node (lf 101715094462601) (lf 102264782405656) (lf 101715094462601) (lf 101715094462601)) (lf 105015642742935) (lf 50033349713947) (lf 15906709713)) (node (node (lf 123705863938201) (lf 2064508) (lf 123705863938201) (lf 123705863938201)) (lf 11658617006051033448476) (lf 15101321423) (lf 1153060608667254972)) (node (lf 1035927981128999074) (lf 15369674949) (lf 1062975421309026468) (lf 3490067))) (node (node (node (lf 5570256915) (lf 3342691) (lf 5570256915) (lf 5570256915)) (lf 26941189365801) (lf 14966972615) (lf 15906726061)) (node (node (lf 120409073885339) (lf 119858042454056) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119897) (lf 53332555817045) (lf 679987)) (node (node (lf 11476983971) (lf 139652607492186) (lf 11476983971) (lf 11476983971)) (lf 34638576148511) (lf 6510321745) (lf 1153061708850118878)) (node (lf 8560118005452542083208) (lf 15637995717) (lf 9076870068535266394278) (lf 3309861))) (node (node (node (lf 99516071190675) (lf 3162479) (lf 99516071190675) (lf 99516071190675)) (lf 12148170899) (lf 12470404363979179180050) (lf 61030076833871)) (node (node (lf 6241624093) (lf 128654940913716) (lf 6241624093) (lf 6241624093)) (lf 1116994424628641944) (lf 123709890977949) (lf 2039929)) (node (node (lf 125905424130211) (lf 136355146301546) (lf 125905424130211) (lf 125905424130211)) (lf 1144019321196298398) (lf 7181492323) (lf 17249050873)) (node (lf 129204361715875) (lf 58829979639883) (lf 16712016103) (lf 3391797))) (node (node (node (lf 87421443301523) (lf 3219847) (lf 87421443301523) (lf 87421443301523)) (lf 103915996881045) (lf 120960574849172) (lf 17114718383)) (node (node (lf 4228112407) (lf 116560715481146) (lf 4228112407) (lf 4228112407)) (lf 105015911276699) (lf 9298167940976811278492) (lf 8523833403)) (node (lf 56628540137507) (lf 15235375299) (lf 1876069) (lf 3383707)) (node (lf 90673421238059478307651620) (lf 5436448843) (lf 59930565173291) (lf 3277117))))) (node (node (node (node (node (lf 141841429446674) (lf 3195205) (lf 141841429446674) (lf 141841429446674)) (lf 11879686309) (lf 7315497029) (lf 109412288176133265261609034)) (node (node (lf 12282175639) (lf 3473789) (lf 12282175639) (lf 12282175639)) (lf 846777897163456660) (lf 16510402710) (lf 140203773452495)) (node (node (lf 12819112095) (lf 128655343566906) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 69825498701915) (lf 68727732019261)) (node (lf 100616656707747) (lf 1459212463857246274) (lf 13134568226422340206628) (lf 3195149))) (node (node (node (lf 148439304618014) (lf 3227993) (lf 148439304618014) (lf 148439304618014)) (lf 11879702699) (lf 6375989323) (lf 68726792478821)) (node (node (lf 828750302635278472) (lf 125354526933016) (lf 828750302635278472) (lf 828750302635278472)) (lf 9076653869361651826838) (lf 104576584825607806998102042) (lf 1153052362330144976)) (node (node (lf 2617548835) (lf 126458065109076) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 14967070927) (lf 69826438225983)) (node (lf 89464347826477860678582308) (lf 179227241013314) (lf 61029808365607) (lf 3162395))) (node (node (node (lf 12013723795) (lf 3539301) (lf 12013723795) (lf 12013723795)) (lf 97318457409704) (lf 184723389923404) (lf 139104127639725)) (node (node (lf 837756402579759250) (lf 136350717116456) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297269) (lf 68725718605901) (lf 16510632114)) (node (node (lf 8338730055520019054755) (lf 138553498501216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216672799) (lf 1153045214564942032) (lf 2105473)) (node (lf 58827831894059) (lf 15637979273) (lf 1908841) (lf 3408169))) (node (node (node (lf 99516339658901) (lf 3391859) (lf 99516339658901) (lf 99516339658901)) (lf 12550824083) (lf 46734814781461) (lf 69826438291503)) (node (node (lf 10805813397) (lf 1490998) (lf 10805813397) (lf 10805813397)) (lf 33539064487963) (lf 139103053766813) (lf 1153058410315186360)) (node (node (lf 125905692598437) (lf 139654889193596) (lf 125905692598437) (lf 125905692598437)) (lf 4765294659) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 1053944579064430763) (lf 120410282221763) (lf 15638241449) (lf 3408183)))) (node (node (node (node (lf 13020446866) (lf 3211591) (lf 13020446866) (lf 13020446866)) (lf 15906218149) (lf 13758980293) (lf 131407546245323)) (node (node (lf 12282224791) (lf 3383707) (lf 12282224791) (lf 12282224791)) (lf 11437233557518980268054) (lf 6510256153) (lf 17248936173)) (node (node (lf 14966579355) (lf 1736788) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 69825364451407) (lf 14020088513050138345532)) (node (lf 127005875314855) (lf 14295802051) (lf 128108474425509) (lf 3326221))) (node (node (node (lf 13825851550) (lf 3277149) (lf 13825851550) (lf 13825851550)) (lf 11745452199) (lf 7449862223) (lf 68726792478765)) (node (node (lf 50031738740763) (lf 138548666662936) (lf 50031738740763) (lf 50031738740763)) (lf 31339772813337) (lf 122610245001371) (lf 1153052362061512880)) (node (node (lf 3422871587) (lf 139652204838996) (lf 3422871587) (lf 3422871587)) (lf 851282596235411612) (lf 140202699612319) (lf 14093884496544365527102)) (node (lf 101716705222823) (lf 15503843527) (lf 13208364209916567142438) (lf 3178785))) (node (node (node (lf 29138736029715) (lf 3457383) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 1712333) (lf 16980484301)) (node (node (lf 1286173) (lf 102266661453876) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 68725987057693) (lf 16712130743)) (node (node (lf 29140078370853) (lf 136354743648356) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866551) (lf 1153045214564843680) (lf 70926889590881)) (node (lf 10994736881380318609451) (lf 127556637982856) (lf 66527500738601) (lf 3195179))) (node (node (node (lf 810733705035423890) (lf 3375481) (lf 810733705035423890) (lf 810733705035423890)) (lf 11363464596172608782372) (lf 12544200348022960848916) (lf 17114718443)) (node (node (lf 14832345237) (lf 125356540198966) (lf 14832345237) (lf 14832345237)) (lf 94905178115550791936065562) (lf 139103322218701) (lf 140754200363192)) (node (lf 1026915284316102818) (lf 5570617411) (lf 15369789603) (lf 3260675)) (node (lf 4094009387) (lf 129206509461699) (lf 2040041) (lf 3211577)))) (node (node (node (node (lf 368669) (lf 3293515) (lf 368669) (lf 368669)) (lf 4228259887) (lf 14832771277) (lf 131407411765419)) (node (node (lf 88520954929301) (lf 3539327) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091735) (lf 1794139) (lf 16040927409)) (node (node (lf 8191210140627843104918) (lf 1884262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 123710025195727) (lf 140754468831452)) (node (lf 127005875364007) (lf 125908377182403) (lf 1062977070778040516) (lf 3260687))) (node (node (node (lf 5570207763) (lf 3514795) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 13893198023) (lf 15906726117)) (node (node (lf 120407194837147) (lf 102265856147496) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136281) (lf 120960977551514) (lf 1007667)) (node (node (lf 11208532131) (lf 128657491050586) (lf 11208532131) (lf 11208532131)) (lf 1135011022027194524) (lf 1843297) (lf 140204310388959)) (node (lf 128105521160357) (lf 15503777987) (lf 131407143526599) (lf 3522851))) (node (node (node (lf 46732801187861) (lf 3457387) (lf 46732801187861) (lf 46732801187861)) (lf 12282405043) (lf 5704933395) (lf 9298226494919463764140)) (node (node (lf 2214830101) (lf 123157382692916) (lf 2214830101) (lf 2214830101)) (lf 833265998702641304) (lf 123709890978005) (lf 2023655)) (node (node (lf 10773132750418941878306) (lf 136354877866086) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 140200551833759) (lf 7181475939) (lf 17249067257)) (node (lf 129204227498147) (lf 58829040083011) (lf 16712016103) (lf 3211569))) (node (node (node (lf 30238247673875) (lf 3473785) (lf 30238247673875) (lf 30238247673875)) (lf 103916265447589) (lf 14765695124) (lf 16040911055)) (node (node (lf 2080595991) (lf 138550679928886) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 9298167940976811344076) (lf 8389615675)) (node (lf 56627600613411) (lf 15235326147) (lf 15772442819) (lf 3449251)) (node (lf 4094009381) (lf 1053955576194228418) (lf 1925227) (lf 3522875)))) (node (node (node (node (lf 1679517) (lf 3178833) (lf 1679517) (lf 1679517)) (lf 7449468971) (lf 8707854109071898132676) (lf 1071986469458493610)) (node (node (lf 101715094446217) (lf 1245208) (lf 101715094446217) (lf 101715094446217)) (lf 7010591510958326464662) (lf 104576584825608357357961290) (lf 17248919729)) (node (node (lf 88521290514584) (lf 2080894) (lf 88521290514584) (lf 88521290514584)) (lf 11658900734477227884572) (lf 17114603743) (lf 139104060407996)) (node (lf 1035927981531660455) (lf 125908377247941) (lf 1062977070777794724) (lf 3178773))) (node (node (node (lf 82814444134824463330082835) (lf 3375461) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 167129056133164) (lf 16040714439) (lf 139104127639781)) (node (node (lf 102815008776339) (lf 123156577386536) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 53332555817037) (lf 1666398938913718322)) (node (node (lf 12013854883) (lf 125359358771296) (lf 12013854883) (lf 12013854883)) (lf 69823216705591) (lf 106390194929471084095471648) (lf 1153061708850118846)) (node (lf 8560118009301034123400) (lf 13356277897) (lf 8781695141208057757862) (lf 3211559))) (node (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (lf 12550856883) (lf 1744981) (lf 61030076833839)) (node (node (lf 10805813403) (lf 136351522422836) (lf 10805813403) (lf 10805813403)) (lf 1116994424494424216) (lf 121510733455565) (lf 1693423836756508728)) (node (node (lf 99517413499043) (lf 138554169589866) (lf 99517413499043) (lf 99517413499043)) (lf 1144019321196232862) (lf 6913024067) (lf 17249050849)) (node (lf 129205167055019) (lf 58829979607107) (lf 136904835915945) (lf 3424565))) (node (node (node (lf 100615582834835) (lf 3375485) (lf 100615582834835) (lf 100615582834835)) (lf 846777897163571364) (lf 14966907031) (lf 140203773485287)) (node (node (lf 6375596055) (lf 119859250413626) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 9298154428528259072156) (lf 8255266907)) (node (lf 56628540203047) (lf 1017924579749298371) (lf 59930430972003) (lf 3178761)) (node (lf 11879686315) (lf 5167996997) (lf 59930564976683) (lf 3277119))))))
set_option maxRecDepth 524288 in
private def p2448111 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1212153c35d00520d6a14fc2a70d860a7a551c5750db22a8a595c9b304dd13be27a84f3004506de27784f1004506d60db81b507a52ca600f8021065d2c9e08a835e964b172436f89f30b592c8e141827f01da01c2590c757149d2aa62f88aa8963f219c35f4b1d82ba166258dc7570ff12c6633e83510e7d2c5e121867d0d5d2c5608884849627178c2cf4b118496092447249f982a627e45614b0f8aaa155c4aa479190f61e424fcc9f904dd2c361ba83f694db16a45368584961703b4518485d90f62172584c24b04dd284e3648a12960f1bcc3138708960b1bc43844b0384be1b1a421c87510852c0616b86ea95ff186425c4afd8bc61baa57dc55d0cb62ada3f6c8050fd92a86005804515412be637c872a95ef18641854af58092031a579c2570d8d27de4fb872884d309a43634af195621ca24d2c6d71349285650a86de95df1b5c4bf4aed86720a82575c25914cd2ba6369848095cf09743634ae58bca2932571c6d30e792b862ab85868f2b1e540134adf8ba2165a56ec649132d20d641b883495b7002c0628aa095b31b4c3634ad78da6121256ac6f706261c3239bc7370c352b4e1a7873e95a309641824acf94e21c32566c709159729c43944ac98bde1baa555c3a315552b160268ac4958f0b6403582dc958b0e0423c4ac382a6274a560c1530b11185630a830a957f1d745274abd8d9a1b9255dc6250b0927964f2802695730ec42ee83d0956f05ec2d54ab585162ace44987e990ea1fa2558c893109b21d4426446d8fb620fc139846d0b112abe04380a6955b0024005857a955719642d44aa985a21b9a553c9b50b0d2a960ca85c4954706542e04aa187ee12e24f8c6d313e12a7e2bd86c6953b196c2d4497992f2210a54dc65b0b552a663af8720952f1bcc313870a934305ec2d649918aae18a41c285848ed321f43b4476b8ed60e0c4d047859322009a3b3c78500351d963b38764952b015413843df838a0724250849f015a02c41ef83d91315204e43d881286670dd420783a086630ccc00e833095271c6c38c8a9189ea28c2023c0470121064e33c81930b792a3e20983f494fb0ee453e4a8d883a008c2788656951700341db85bb1513170433c8198950f10641d04a858cf21aba541c5690b35267e273899e8fc70ebc2dd477b8fc61dec36f4a8188a2151a53fc185037929f633b85ba94f70e7423e4a79841a008a53bc2ab0dd129d615586ee94e71c24538c9f510fd29be2cb871108e529b6424883e8fff009c1a4879710be1ffa535c1690bce16623fdc87d0ff529a6328832b0e31299e2b586c694cb05a42f384258ad618dc2cc4423884610923cdc3b107a11dee3bd88788eeb009c3ba879a94c70c4c1764a618d8a187252fc6cd0dd12976332872894b709241394a59858e1baa52bc3250e3d2956062830a94a7192c01147cb8ef61f2a3fcc6cd0ff129464fa883e949f1b345164a4d873a165a525c6490e3128c63278a30949325e43ef4a478aaa16a2522c5550b59290e12f834f060929063678a2c947f14c451ec6870e7928ee1d885ba94731b6c3744a37846a00ba51ac5e30dc91fe62eb86e4884b1094394431f8ff20c7a3eec8830fb928ce28a84849083220c4204a318ca2008a517c6cd090928b62f786e494570ec424445b18cb616c2514c4e910e70e6423947778eee21ca3d3c87b0f4d289e396842f0e55289601380b30f261ea643e87a8911b27dc396477d8efa223439647c9873e008a3bcc7790f91288e35f87db111e2192510c527143f0fc425c4a1d872611ca50dc6550045281e3698a06943319d439f4a178e1a2856438888191062202509c7570dc928463f287da941f17c44fd4a0d8e9a141c3964a0b8a061212504c4510a9d281e28f8484940b14ac2454a0387e612e2500c4d7096527fe3bd87e293fb21c444187dd04e52096441882493f70b4437549f9908a1f824fbc86f13eb223c44649f3909221ba4f8c529091527be260870c8f8321b43e049ed85d61fc63be87f093d718fc38c49e98a42153a4f3c3b10b8127963ca881190da20424f1c55d0d7d26ce4d987dc93c3175c4efc7610dc9277636b89db8762121a4ecc24b062609ba4ebc7490dbd275612482ad02f609cc2d687db1093223c42449d38aaa161a209c411082527462cd85990836193401149cf887e27124e6c689087e00ba4e5c6cb0d8d27263a4872a938f155c3138606938b08e401749c38d921d5c39e49c18aae1832209c4130e2d26fe17b84b2937b074418349bb8ea61d024dcc753136f19ec39e49b5908226ce44188708fd71fac427c863109d26c60be817f12fb25f400349af8da60d4c2998744935b03c418249ab860a045425949a9818a12ca422c7791089269e0bd828a934b15c436349a38d82186a4d0c769000d267e2728022933b0ca4322499b8c3a188c10889998826008a4cbc7530e312656337861c93271d4c38b49918f26263e00d876b0f0d1d963b28006931b15dc1f986209317001c00d876510f61e124c4c28b130f21bc3f2c88f0fc9207e3c8887b103d19163238645004526161f889838a5a12c24b8c6c50d8625c24c0c33f0e5525fe1d8848092fb009c3b4887d0f2525ee3c9802692f31ddc442497786ee0dd430d49758592029a4b9c087090d25c60c785c092df019423c496d80d611e24b5c8e7056223424b4c0e10045) (q (ReplayFast.packedGroup 6 0x162c604c6250e31301e0a985550a113016283891098071fe448b4c01810e27725faca4f12352f8e0a98508958b12ec251450990821f742c48ac504e504d65de8be917ea140c2848949128e22fc498894511ae2f8c15d850f0a22250c57781351281235604384848a132fd42818be90a12141c45e88d5127624e415d8be3126e2bbc49a85cd0cb6157436f887710de213c4fa85a913020e8c4758bff8db61202284cbf50a062fa45de89651196259c49e88e317c60aec282850912c22bbc4ad81358b9a1b7c438813510ed2ff62b18bfb88b2206a09ac84f0496157440d845b08b22fdc2d5865f0f2a1db40e4814b02692fde0bc817712f92fd65fa891e93ef27dc36f4bf597d22ef45fa88e11192258c15d8bf712b2173436f886f13ea1ca432d895f17f315ac31b8ae497ef15a42e88bf092e71b6c4b94099873a27741d8847901320f3a5fac5e5073a11cc27786550b3e083438c4bf38ad22fc657789dd14761104089853497df166c2cb820f02d92fb604382a297d70c3c0a7826e97d31b3451a4be38c7e2f8c5f3c4ef0e2d2f9622d8459015e25f25f1c6550ad61c6410682030b3a1874310839708762a3a409c8130ecd2f7e2b5863f0c361c5c38c841317bd2f862b5863f0e2e1c642cb841917bf03c427c4bdd97020cfc156817b15662eba5edc5e30b312f6619f89a697af02cc02c87a10f552f5619f828c97a7157432d881b11221ca25e8c5690b2d2f3e2e88a4d8ad229325e6c34306821e125e5c5d70dcd2f2636786e9059a227a5e3c6cf059a1ba25e2c0b113152f0e125881a97831b243a04bbf859a1b9a5dec6fd0e0624f25ddc7a50f292ee65c0881b11212ede3d88118976b22e415d88d097672ecc15a82bb11992ece45982b111692ec65c786fd0df623fa5d7c25105152eb60e9861e975725142608938975314c4299802e974f10d421e83d0974b003c1bd8486933707844cd489b974a22d415f889a974b0adc15a8898974723cc31388ee974308cc11b8146973f253c54b895c973b07845b6861c97372db430d4b99805a10e45cbc6231062078a5cac5d90b752e4e37a86f3126d2a6e2ae8a9a971f2e3c47d4b91867e239a5c7cb8111cd2e265c48b8d92c2189c4a94b8b821e031a5c4c9611706254a5c3cb0f170b189c2c24b838aae16125c0c33f0e592cc62bc8b1f84b61b1a545c6950d36186a4fcc6f70de22432447c5770d8d220e2b985ba90fb0a04143825b02dd21ee06384b690d324fc24988a6904f219441388690e1121d643684fd08e521b623c80ef08e520f626f883c90d7023415148698e160c4c46b84c111a9219637a86f711fd218e0ff861c9077002412e883a905315ac414861d0b3a20ae09c882a90bf054c4ec483d8952138c41880229077019441cc283050208340b74827904e23fc37a8708906f177437548318c360814311482b840205b2414c9770ad60e7c1fa861a904f240426088fe82a305444e948238b9627e2410c5731515200e36c8b308037200c00d40079006001a3e2c8030f89009e41880268ee320c43b848179062205a3c1c8310f051e2e42f878a8ee7217c3b9476f90be1dba3ccc86d0f311db6436876c903b21b441347bb90da1eea3d2c86d0f491e8643687a08f0321b43c0456790fa159a40ac87d10291f3e43e87ce8f9b21ec3e647b790ea1eda40dc883163d2016441882a8fe7220c3f947b5911e1ed23c7c88f0f1d1fde447882883fb20140fe4797900a1e5a3e9c8050fed10c641b8430807f20dc01f440b90c6102a09ac86302691afe43586be8f6f21a435f47b590ca1afa2b3c8390acd1ece41e85668f3b20ec2b3445d904611723ccc82108b910c640e84308817206c20541fd8fa607f209ac7b502691e5e3db81348f1f1ecc09a403f8f3a00fa013c799004d1e2e3cb802680371e3c00d47898f12006a3b9c78b0035001e3b980068ee31dc4003476f8ede001a3b6c76d000d0f7e38083de94db15545364b258aaa2c922d8c55d0b6128663688a18966309845984b378db22cda561c5cb1585064e2ba819293031bf44c049c98de227224e3c6f3138d0d6e366835a961b103c5864b7f81e214045bec021066d2dee1f884b093c7149c25848679106219c4f14b7980260f4242bc86310ad2dde082848a96eb27d43944b73802602a253ec6d714f928ee36b8a3a8fbf21d43ef4b618dae1b1a429c88310a51e4e1d883c88f0f1bc45b28661004e1e4c43e878716c218bc316801a96e3074411d4b6f821e0c125b6c63b0c7a008a5b5c1d906051e463c8802696d308140f24b678da6147c3a04b65899e2d8e18d870c96c31c2c384831b0632133400d4b5f844a088c1454b5d8a1a1cb2029c053063609c25adc0db04e11e3600d88310f192d66260892096af1bc438547698ed2001a1b7c36f074929865308302901321b44044b5583be0c0a403c87d100d2d4e09f813d06052d4637a84c10e112d3e1008302969b1b5c2f086ea969705f42b085aa903f196c3944447888e207c0134b4983c20c0a5a3c3a9090d2d1612c830296871b342fa86ea96831b343754b3f8722165a59ec3a909012cee294874496730e6c2cb499b86160c0c071899a94a71934529480d90f6203259bc18f05412cd6128833f05d92cce4c088e6966306541544b2f89c21c6c596c4b3096208441aec0e30826008a1adc111022a) (ReplayFast.packedGroup 6 0x1dcc3e881cd0002001422e479986820cfc1a1803d01661eac3d687810f821e643c58773000a29740a7856503ea060c3f08779034b00440d24461923e001c17089f908c21ea448940178496221443f87df0f6e1fc417682eb0266180c0e68017029e02cc02882748ddb092c189878b0f221eb43768ad50e161344269876713db15940f889ed0fb51bb6125888510fe1f7c3f886ed05d9070e45f824b0626251415d877b127e29dc438886f11021fcc4fa870b05d61cac31285f9038619645df861d128529de4a288bf13ae171c2e68491128222944edc5690dae276c53e8a3b010a19e401747a9892e092c18984cb15aa221443f87df0fe227d417682eb0e561cb410f850d0a161ea43c586cd0f5a29dc37648d58c060732469c05704e920ce36788d48f53142c286850317ea132c56a88850fbe125c189848d091e22b44bd87a90dda0ab461746ed8496309c138805101651186170800713f2234c489833f08c230dc45a446189962b5443f88850fbe092c1898b2f05560ae45c8889f0d9e20cc0a9827508c21ed437685550bba245a419cbdd10652cbe2658ad5110a1f7c125831304e201545e48b9091a7234c5fa88be91a70d0419f8343092e30ac4768945057603dc4eb84910e3b173436d88a5186a250207bc2bb04960c4c438886f11021f743f98ad50e161c745848c2704e210240a5805108ca1d9c3c4876d0f6a1e9c3e6856301660734177400785c2001c07b88e117622cbc4694c198bb228ea3b5cc190f6a1624129876a9833156c2ac876881ef03dc4894bbf8ad215ac4a0865b128520ce3678bbe8a271dd4419851281ef03dc48e445588aa115c3b44a0b8fce2244146872d00ea282a07bcc19000e03dc37e891e81ef03dc48f4c3984c2098c0074c35810e276a618c3a9001d086610c8223034d03de07b8c2a97770a345af8bbb00f530be47a8c2d8db62352615c48d123503de45c80f718070ab415c8c3481ef22e461780f70496300c2818727185630c43fa8c2d0e360c3417680ab096530ae17086590e321c5c273832f041217bc3544c03917203dc6158a3109ce300c619c6491229300e38d830d117218941258823180530c63ef8b09061a30f2615c2e10e320c3458487db13ea30dc5c740f781ee054c61585031872054c32c82e10e321c5c273832f041224542f186a898570b845c786cf17ba1b9c1668c0b891e227a5eec5e3122903de5ee834301ed2f765ee85030a1630aa5eec153122a19240a989150292092c61988e718162f742cc8569122d30be6188c3b11261f7c584830d185d30f6616871a986330c461dcb33186f123c5e44c31917230c4285850d0a0630ae44987df184e22443f9814f0296092c24b8c3706821e544bd8b2d185a1c64186827100a2308c615876c986f30dc61ccc2d165930de44987df184e22443f987e90496125c38c830d04e20bb4028805501661eac3d2807b051a30d65e488e681ef054c48a864911221fcc44987e904961c64619830d11ce0bb407b828c9867224c3ef8719061a09c402a8bc8986322e439488930fbe092c617830d161209c40a980550d9a3052617c71b0e3230b62738a30985711542b187b6985315e40eb861c984f092c188805704e130660038c191239034613880d105d9309624988ae98471ea43e781cd05de00d40594c21872e003a60fc56b0c86167260ec5690ba2166204cc6df0b8e173c2e6849312a2256404c88ae98371b7c2e68aef12b13066609890e982f0aec48d4c1385c2304a3bdc1530b9e1dec5844c1389c21c6c38b8211065e2cb407180ed096e11ec21c8639161930460a9858a980b224c5f5c7df04e22f860268476944b087c5124b2d8e362cb438b4bd7806a2f5a5efc6450e312ef621c8b0c89f313e41764b2f89c21c6c38b8211165e04d40768023082612dc0218b8a826b138423b4007826a001c4698bb191ae293c24688de912f19b42dd4007800e244a27cc7d3112d001e48f8135117213e4003471d857615961258bea89f31234487446784e6108635c84670b110f7e30d8c110e390f5636f85c70b9e173449289270dae15a41d88a3b0c9219e42e085970b320e4409b800f033207f613186c6800f24745de8007180a07f448d423d890e12141db83b30a6a00a40cd41fd85c2243c2478bc91761001e44a883511222014449824b05c22f84495893908a612f428387b7091e128424f8553015a02c405783d5000e253c0fe895d17be18fc38c87170c4203c4101823309f2078c20c81390b3907f61b88891100a225c1ef856507b20f742fd87690eca1d9c4bd830f029e08f40fe400786e2155c2ad8769000e1ec440c81190a7e0ff421083e297c330145f0891097d32fa44994c0988aa115c3b24be18d9a30246098be1091e30563728bc91817302c5ee88e697c3249449485e317c1304e366824b0dca243c2298bd3181724542e9891698131b3453b81530d9a224c3ef8b09061a302c60485c70dc9302e2aa8c029813224c4218c090b0d2fd624688c6826b244c09a88d08a13116c3b64135923e04d45de88b917ea245460281530576092c2e786df10e21f74137886f13ea1cb41728c0b0a1224ea608c3d5158914263ee8273009a201423b850909761ae42504c0b82a60aec3ee826f061a173c6054c0f9232303638c871b09ea1912605c7dd04e6013442084790702))) (q (q (ReplayFast.packedGroup 6 0x5240d288850eee275c2e385cd12820e7454141a586262c240a58149049609c42b289450ef624fc498834106860b844138ad50c4a1024264898f0f1a25ec3e888590a1e169c2b381a517fa18d22d3c8711122275c39485c7177e16622b3c7f30acd111e4a2833f11da092c1898923098a2b5444287df0eee09c44eb80550e3904660fa82e1000e27e408c80d1029e111c20589390dda1f6c4ff89f51116169c39646ed829e217c5f4440b86261dec4eb89330b8e17345f989348233293c19f811904960c4c48884c115aa22143ef877704e2217c026853f0815180607580a88a7f275c24985cd074e0dc21fec0870db60a8a1b8c8a711de30044a5411984960c4c08c814f1242132c56a887f0fe227d4175872b0e5a289c10f850d0dd9053e260850715aa29c439641198f52243c1a0834304960c4c2658ad5110a21fc44487df0fee27d441a8b09184e1594138885f029601540a7850708a61ca424f87b7085218041b8811910260f8a08cc3fd0a7e04643c887ae829f015402884cb15aa21fc3f8888710ae0cfc475814f0d9e30523d4c3130f52248449584c10a0e1dec56a8925110a21fc3bb89f513ae1ca42e385cd0cb2249c2b48a3a8f530d041a1824b0626132c56a848d110a21fc49c87df0fee27d42838453161209c4394849f0f6e052c028842906e225f20fac1f5123d1e76189824b0f3309c40268ad50f0712ec23b46058aaa172c2c44567806a00dc177881b043a04c20fac1f51225135626a8773105d1186491824b06261dec49f8461110a1f7c266c271009a0e9a230c92306261dec49f8ad5097611720fac461092e001c17089f903ea159c26682ab176a297c463453997660af41c58898899b092c18980d10a721cb444988910fbe22043f98b0904e22b5417682eb03da04a401a84cd0f121e343b987bb0fa21eb40ac80b3152e00940e6453981a2092c189850d0a1614e4442887f0fbe1fc44fa827105da0bac39580351449159e17089f90ace0aac15d8a5f1235159e487849704960c4c06885670c07092c1898ad5097614e4602872c81a3092c18980d0888b125c1258313088a159e442887f0fbe1fc44fa827105da1cb401a850d01661eac3d085fb00b11116125831315aa1c2c26685670a721cb444988910fbe1fcc138885f05da1dcc02680350f46016424984448a7314e456a40d196ca221443f87df0fe20342029cb651492014a2fdc50b0a1a092c18985a7110a21fc3ef87f113ea09c417682eb0e56013c51245a78a161434125831315aa1c2c2668567131e1e344bd88590b4e1cac44988910fbe1fcc3cc82ec8b4f092c1898663043e0bac31a87f50fbe217a2b3c24b13d9158e24b853d862624ac15d877b124a111c4eb84930b8e173445089db124d111e125831310e221bc44087dd0fe627d456a8b6505da1cb4266850d0f3107d645c846105c2001c4fc81f50556297c00382e113f211840fa82b905760aac19f8339125623d4456838b088e21fc4fa87290a7a0f5c47a453d8cb230b436d8087090e0a8c362826104c620f4007895d076e196c4ab444792560cfc47a88ad06722b5425d83d688472f8413a43d78db6021c151848704c2098c2398373001d0e2e2818c2c83eb293c06b414f86820d0c12583130a161c9c3ca897b0eda263c61183d70c5a158c30341318bfa0732001c34106861e2c4bd87ad15aa1334189870b16ca0d041a1824b131e1e1c0a781f10c6607d417780b3007a000400187b50ace168c2d381a681af0c4c1258131110a1f7c138804d1612052442f8889106a21fc4fa877706820cfc1a18497088a275c1c585cd0032033c26780d70a7a14fc21184468a7b1ddc4eb85c70926140c29e8c2d15de22a22bfc39d0b3d14f647788f10ad2274229dc8e9185a2282222c92b0817253c1d3c39d08f10e2e18988850fbe2c240a5885f049609c42b28889106a21fc4fa87f1110e0d041a1838b099a14e43cc898f0ece1ca4177897b0f9a19840e6438b89260d041a1838b131e1ec44bd81190a16108c29f438b89260d041a1824b06260e2c39483a7088a198429f8c23176d0e9e3c5897b0f46308c02c8037006a1edc30182ee8717124c1a0834304960c4c285853b0f161dd44bd87a31016308c02c862d000600dc01a838b0f6e0bbc302840a82630d041a1824b06262b545b2870b0976133409887df0eee2c242b2827110be052c4c7878d0ee6013440787a30a7214f4218849300b2000c01b87b7074e25ea218c47712550e9e4eb85cd074e1e743c385fb0e5210c444a41318262224c1898ad516ca0d0419f8343099a12ec38584930a7224ac47a872908ba1b6c32c894f173e18cc4c7897b14ba255c2b883b1172911761ce8472834b2c242b2814b131504c644987f515aa1334189870b16ca0d041a184970496117429c87290f0e04c417781f10f1a1f4442c81cd0c6a04cc511885e82631ca41a0833f0686092c18987990fc21f6c3bc87b50afe053c31981f5026202cc00080030f5229743ce87b30f061f140c181a48f53009c3ca879d0f02169c0d241318f561eb43c087c10f1629740d28131030515fe4c7878d0ee61efc3eb897b10b21eb452e80b3047e18d400081530afe060c0d34799849615941388773006a1eb4059445d91261fd456a84cd06261c2c5b283410686092c29c87290f0e1e6417781f10f1a) (ReplayFast.packedGroup 6 0x160c43887dd061a0aec125827302a6087e10f875f0e42304c3248932843f24ec10f89508bf701342fd4455925a24843af851508a918fe0c1823f034d180e22e89508bf7160c29f893b0b4f1d7c38d458389d6135c49d4567936609c20f6c12903da0732095c12b02b1158e2af87b68a7f135c23b453d8a42147401744cf8ca6286a22bc4eb08ed115626d8b2c807f114c1258051016200fa205c4eb0e350f56125831111a50ae62b4871c843f135c22e414f899e0c5c386413384c21f02098c56102ee16aa07dc5710c7e17541ea861c80a7014c468409981560bba03dc4931291014e001891e806700cc03d40038006244a00bc1330261000e45c840b0626026437e824b0006014c0a7890f09962b5443f87f113ea0bb43968a270e5603ec125887f0fe20bac10f82ed110a1f7c013878b12f61f443d6801708ae1154059814b11a503465248ad480a70c4c125890f1722132c56a88850fbe14f415c8a94800f2924138400388160c4c04c86fd0496001c22f80030a06141c286853f00a6158c0688603110a21fc3ef87f104e22f5c1764563855a1e72029c6fd04960ae402985070bf514fe5c889110d9e30b42408a2f113e1ebc04682b90976138c56a806f110a11e43ef837310be27640078915029215bc2f189d080070c4c37e824b000614fc396889311221f7c4408ad50976180c23b82ab055a013447382750d9e054c5ee86ea8a7f2e4429ec89f0d9e11861668ac880071bf415c80030e5a224444086028007092c15c8313000624442608ad5110a1f7c138885f009a0e9c48a400385720c4c37e824b000614f423087288a7b2e4436786fd04960ae402986eb0626092c2eb8bdd122e208c31986650c622f32001c3130dfa092c371800304e2276442f804d0292245423b84bb09c62b544e8887f0ad215ac29cc9f50527245c40f891880071bf43ed8b750cb2125c5c8834106861bf43f087db13fe1de43f889f511161e1c001891914ba0a4c48b4461912622443ef88810f31111e3658836852715c436786e30b7a0a4c363440b800e102c04c4445886e0fda205c75d1239070e2d384b0834b18dc2cb40998132246a06bc2030c39026604c83130dfa035c45f82bb0ef624fc0d284970816248c53b81c306860d0407b41a58dfa0694223440b88be0aec23040d7976a026418986fd091a14e444988910fbe1ddc44089d913ae1c2c0a485830b8e189406b88bb0afe230206bc0990a7222444408ad5091a1bf420580d70ac61262205c0990a7222444408ad50982224c3bb8445081514e645c8099091a1bf429c80d7029e14f206bc6fd0f5230ac06b4539813214e42838911088b117c37e80d701a2117c37e80d7088914e622f83130ef61bf41258b810e5a035c48884c115aa22143ef877704e2013429f40998132244a1eac82b0b31026629c809907aa30ac49543d587aa123449643d591261ddc2b382bb091a0f5204cc09912350dc61d189728133026429c88930eee0dc446482bb0dbe171c2e785cd12a22fcc4ac4371917214e444987770926001c15d86df0b8e173c2e68827122e17342e785c705761fa4125837117220a3403a89dc904f001c144891706e30dc42b4839d14dd026629c88930eee209c464896305760262413c539123622e4449849309c2092c15d8beb061a11dc38f889f00d228c229cc5391225204e130880b8af21b1a3d7c4b30f6611da200c4a10802129a29cc91b000e1d8c29c88b88b4f043c25b45398b4e14e43d7849305761bf439486591702092c44f88e71016021c36d8487087a300448b85cd0cb61b7c48c88710c7220a4603891490171bf45c088e705c213842398477071e01a402f85270db6003c5c58261096e1b1c2bc8b0c8f5f1bf429c872d09261eba3e0c19105411ece070804300dd14e648d84930a06169c29c88c9115e0aec6168aef11ee256419f85cd02f61b7c4c38bae8a73141c281824b05c21f0445e853911321ecc6168aef0fb627fc45a88c30fca21e419f89810516169436f47c18a061bf415d87c10dbe17343d7880b15de24d2405c24b05c213843d984b308ee1f6c05580e10fe20bb418687c594621c7a3e0c50304960b84438886f0fba1f943d988a3185a2bbc4758bd912691ece270847308ee12cc258804d01c2010c0638375081e09c4015830d07ee1ec6322871e8ddb092c37647af867e1e764738c2d113d169e2d389128e3b175451d46ed86222d6a2d3cc2b121d159e24688ba8acb0c5438581f105d508f61a1834112f507d63198150823309445ea400791a2247c0fa82e1000e27e408c82ab0aca22fc45e814f06720cfc45a823d1472231a11ec2ab057a08f444c4565823207d400382ad05760ae42b2891305c227e40a785671271159608c82ab14be15922b3c8eb178e228a2b2c11905560ab415d82b903ea0ce447a88ad047b1b6c043829f05460984131823d001d12662658b58823322e408c8912888f24c4125831305c227e44a2877b127e15942238ad50f3a1f6c3f88498888f221443f877713ea275c39585c70b9a19645df8446893327d417684990e5915964a2824b124613142298ad5110a21fc3bb87b713ea275c2a9872b0b8e173432c8447947625020d2c93106260b844a2877b127e111c0d289ff111621e441389d70c4a171c2e68a4d1281069618989450ef624fc49884471612)) (q (ReplayFast.packedGroup 6 0xb4c5a04c6b8a5212c2634c50b14b9319e03582cf0505319625d847298c70c4c3854c6185aa2d0209fc13f0331102e1bc840a98bf04e40b74c5d83c2187262dc06b050931660c382a096e70b3c0358b7298af0e3c2394c5584920a3a629c667139208846254c5190821612627c00b00dd3136567872a989715542d54c498db61b1a623c2c7088d31163138557152e161c186814904fd310e31c871698831b6c5814c3f89a61c3261ec2cd0dd530ee0b18284986f199c4e44c3591261ca2619c3f3096130be1418041164506ce15481b3054530ae06283089847189c2c34c1f86ee0e8260dc0c5096d30563a38a4e8b871b042e14c1380d611da608c3790c352d1612b88e693430c945a246b38d662682607c8e5121a2bec4834a5f854a297c1514c07801601c2602c1e10c412fce141827f01da2fca600c25904fe2ff6190832300452fd612d856f050609fc2cc859b01da106c5f9c21100452fae1328be984ce003a5f0c6c3060a0c2c078820300450b4616882d300292f762b7859c96ef107407880228a13116428447938dae0ec44ee8c19110602042ba800e891311442ec86d707621e4c2448be117ba2fa41d0833308362fac5f9802f0a422ddc2a44bf38cee14742214beb8cf2170c11486aa97d317641d88bdd17c21b5c4ee8aef022614740178193001e010423b4be1891217641d884510f262f7420c8a8709da277457780230226150c28e802f04822a12244c5d9076211445ee83d10dae15a415c8a7d0b8219e401785210912021404580150312003a5eec6d71106120433c853c97b32f5427881b714622f5e193871897ab1c6c38b832914612f26322832d0e3519a642187df0cd216225e3caef13ba044c0484bbf84b62ede12e800e9763247442dc749123d18d600d885b0c691f263e484b2973f03c40728306972f103c1fa4b9581c6031a5bac20103c52d7607280c896570ac41248b2b0dbd2d6e140828505a205ba5acc6d70b892cbe0bc82190b552cb604782a281a303444ec46818ae21a044304aed8ea61cfa2a6c6910a992b86288872c958b023c1544aa78cb62be254ac4b10882186a53cc6830a5a1d1253bc7450d2a1d02537c0871465297e11a819a949b1bdc3854a4b849e206a097c1010ffd049e097812704dd292637988669483131437a870c94731d843fc4a2d8bb616f2512c1df0615288e21585a89437077c31149ed84720d824edc1df06a20c2a4d9c1e50611262e37486e50bd60b5a4c3c6cd0ec228b2499c6e90dca17d416b4921800e1c2a330c6610f2110a621484a691d70d1c14680ff0e59234e3188c11080a1c2203cc34700f20a3245ec36907c11ff63b987fd0639228e37e834316b9225e3618484912b14643a0488b868a2d7c395486183be187242cc45107a520f62e78153154e1b7a41bc115021e0c1a41ac5590ab61d92417c0a9014a041409048298f820282413c3850706262a3f8c7b510fd1f2621c84b68f83042409047bf8d861ba23d4c15515c11e6e03582808f33007c00e86568f170cac19680228f0f1c6438b859901e229e23bac32706521dd23bdc7ed0d7d1dd6277802308361c5a3b5c0bd096d1da622883d08e3b054c465421b860a080c185412d843604b40e546e395a20c241188b688d7705a42cc46698d7609ba329c34f060518fe0ba8aec8c1715c444b4603863218cc38545fb8ab6093440d45a7931e13322c1c10b01211336215810112f5115623b847901e21f22210c013079d102e3628b9687bf173c36f40fb8a1e297207bc3df0816246c15d80fb06820d0c5c8889f01ee131456a88850eee108207bc2bb0dfa03dc210c9d70b9a300448b440b87be124448d44018cda16f21efc0fb0626014c60b891b121e1dec48a85e5073a117425d84ed15aa294c442859f0fbe05244ec423d8db21b1a07dc053047a03ea187c38108e508f63b08a41172103ee02980fb123608f448e82bb061a1dec48a875f04960aec18686fd05c2192418784db01e2244419784530406083460e89170b9a1b7c43883df103624642a98c1f0c42187421d8375151d0c3e324875f0e2d08f615d830f0ef608f448e43df8fba206c137855d0292307448b430f923a1bf419f8341061e08f415d824b02a6173c36f887110ee21bc42087dd0ef209cc02884210ed6206c3df87d70ab6155431f423d847a2452188c491114d08f63af8a4a81f703ec48d421f808201ba07dc05301f6243c28182bb043e1dec11e895118360aec12588710fba133210fc30d043d03ee02980fb121e0aec3bd8053123a08f63af84eb18661c5a10fc21f123903ee15d830d01f61ddc36f85cd0b9e08f448742e588a200543cd423d847a13ac276895912a2294c5e7423d8b4e180a10fc75f081503ee37e88930e52215441682e305ca0c3c188830d05760d041a180fb0dbe17342e7821f121e08f45e687750802218435c83de847b19842148ac50ca5087e22a8583043d03ee37e88930e52215441682e305ca0c3c18883410686092c438886f0fba17ec07d823d179a1dd443084010d72116c22c876902961e3c5fb83df8cd20f643058409094503ee37e88930e52196441682e5061a19943308429094612ec07d804d08ee24b449389290ebe18e42b883de81f70c3415d824b04e6054c329892d124e24a407d89248ca7180c3af8c0e8bf70c3422a85fb08aa) (ReplayFast.packedGroup 6 0x25444af8d8512b1360658789d710e221bc42089f50b12360c6c04d8992ca232c4b0896712a6238c313883c9763216c5d84a5192ba253c4ab8963154e29443d44d87805a00ac65686db06c136162c48a51154d360e4a6865b1295260e2968983086e2ba26b2cd65125d36066ba885b0e552e365c689669aff1d2c4a24d7d848e35ee3b186ac971b25244b288cb12a62e34471874f107907ce4a88959119223dc470824903e535e62ba89ca9aef1be45784b0f961e25342ae894a9aeb1bc437989609ae7132c49f45b58b6a1b1a6b8c90f1adf124444f4a3d8da228f26b6c6d7090d35ae01183eb173532be5fe8cae9ad30444085830a9acf2564262893493e7172462589f30dbd3596246894893cb123428a8948851f05e432f85aa81fb05ec43b884f189610b443787e50d6e0a3c1458b5f074a03f44f24d638f922c3425b4d618f9212dc586847a90b7216c48d4d5f8bce33526aec2550f6919fe33f87449ab72efc3634d598d8a0a0a6abc96d00d611dc20c84ef0f1635560b282869aa702140174bc5815a2f12696c3b11a5935465d48aee8f2717643c94d4f8ea6342a6a6c0810095352e2b485d519793526087825f06160c7c10181e49973098c01781971971351e043848316ce2b8c1ab89ce95db19f45764d4583160aa26a1c3551a830d5c017429f83160a7a4b8c5e1075625c2677c54308e51a1e3438cee945b19d45164d29876e003a562cac5197234a46988d41001d2b161ab8ac49a830edc2e24d3f84561ab24e2c441022a271269ec08d091534ee35786a70416091a69cc7bb0f11078e1f981e29a6f095c1618b3681d303a408f4d3584ae0b0c68f4d3384ae0b0c6414d318aea15cc0074d2f91022d423f1c5bd032e1f8a696c5e109f534ae66484769a531a1c344802e9a4f0eb42414d25869e1d12331c67304861aaa330c6630cc1348e3a680029a432c6439f867b005d347e0c786d905493476351869b0425346e23b847301da106c0114d19896612c405e83eb0045345e16682cb00293456366848096d70c9c5b54d138bea0b2c3754d118586095c5f942b7913e0adc47348ff8e021bfc47f4d0b9526342c687c7190e2e13cc3c541e78406079a578c65b15e22a6a686c71b0e2e342e327878a83bb07740174d098a921a842a54d07861204340644d058652340e193802287b30f643c24d018ea63404549832709dd34063a98bd4958f09fc563828497b31d7c5ec4cff8192008c086832703aa0c0a67ec2ff198133ee1558283176533e63388673005d27be4f7857719ef15e400749ef8c3618841198671005d219624b886513dd33d602f847699e733cc46085cd129533ce2e485cf11852d760fd87fc93a70c24181810d16b926262e6817b13121b7a0aac5c902aa274c0fd826e99e3176433b8cef875e13ea676c5550b921612557c2c9155d33ae31c861e99d3138c26f802299cf03ac23b4c238aae308a672c20d02e5338e1648bec99c31d6c5b34cdf8f161c6466ec20f0509336e296852f005d336639f8b870551335e20d841d08f533560b486bb0b36106c5f94cd38ade15a40ce4cd18d8232f2667c79b0506333610680f10669332e108820f050d2e962658b0696df191430e454d8d1e1532597c6d9054a17045d285bc93ff10ec424c4b913e212c4423c0e519191f2e0208090863f04545b741f3855a05ec2e5855502a6162441f884710921f943e589ff189616b4145828f165e069c1378273085a03f40f980d90f220c7a664c4e909da008a663c4df096d24f666389670dea24f2663c6f10df624ea0f1c6210c3608cc0f14cc38c36330c30f4cc58cde2e6c30f873f198715e4660c23103c532fe27284e70f162f7a5e4cbc90e2d2ec65d88962997b0e7422e85970b3621b420e820f004532ee21b837907e9279e2f089e6997302341544c8d8216323265bc149042532d608a8cb0996713145824cb1821a12ca657c0bd061132b61d684809957196c46e47cd8f9a1d9a654c5f30d61329e12086ac994b022c0074ca38222012a650c8911301327e03e800e959b1bc45664c9d83fe091a64dc81b11221cba565c6f315962c1a64cc20d06052e162ab8b84919b233c12888cc992f10441fb4c958fe21c22649c90302a622da648c4b9096203940634c8f803a1402646c045018d322e3a08ba50e79126624c8923098a24c2644c3bf0782107a643c333097212c407284190a01321604284849907062c1504c818242048c0738013014931fe076833698fb0b2c185813d033531ee1e783d1082a0e825d2c111139d2e1e11b802e90d7023c24240f784d603da001c26b00051ea62fb8b868c5718ac3d445c38d822e922dfc26310d513ee2e185be89ef13dc00f84fa81ef068c07b45658dee1592001c72300052f4e37c8bd2907b0aec41e4b338dfa2cca0a7c6f7029d05462e58150973311045cc4a9d8aba2a72410c6d71041318e37b8c6283eb172c0fa4a3f8da628fa07dc6fb01f52e0637e8b8090d71b6c4354b358dfa2cd2602c579180929be36d8a6e8ca7097c329401783e2005a5bac13916e9160e022858288670f3c21983d28fc71f8c01749cd8d0e273451b85c098f3017c0254c77867e2eba63ac2650d8d31ce36a825f069e0a82638c2570db6021c16282a480df00240374b2384ae2c8c617800914bd31be3a58b0492431bdc189892098db)))) (q (q (ReplayFast.packedGroup 6 0x37d40178435089612e407285009b830ddc1ba86211b3625dc17f84b9022a37026f7c6d7090123066f0838f1181236647782b111b136663b18def06c1365612f823c918337841bb837506c601246cc899f118234fe0ec8620918336641b18049133e136c2f985d9078637841b9837507020c9c6fa85c71b2a0ce4118822b069634fc10987470292246c5878d651bee23026fcc48d117d366602484190bb20d8c6f0837506e60f0c6fa85f306ee0e042e38d99190e12e426e82ff004626346fc46979a3a084c69f86971bf7110c0174df985ea0bfc5d8891f161e0ce46208d95118208ac10981491bef162441f89f51b4536661b18de106ea0dcc1e18df5022a149c6cc802e9beb0d441a9802f0a5a19ec2214b99822a2e626f9cbeb0d8d37c6132800e9bdf0f0c69f4ded90e2362e4208d8a9bc301241e183bd1892378427084d706c61d8c69f8d949bd709940b84de98d8a15e46e54de7805e33e41f8861e9b2b36541b08111022a120a6cac34d1b2a2ffa6f2c52913c6273c5714de3923a246c3a789128dc309643704de18092377e2f28a869bbb04440174989856a26225dbc6c716622eda6edc6d515e533d600583f319e9376628b85430a82375e69f802e9bab13740114dd381de03c41424dd1858636c21b1c5e506c5373e1628db09b9b0c4c4684dcb8096003a1b1c3bd06c6278e369852909010d8e4f1804906c604542548527072b0e540174dc78db6121a1b1c9e3077a12045ff84830d8204446cd836293c717bc6e381150092278c26b83c309c231241af87631a7f08e469f4dc9923a1d2c4894dc78092278c1de84e3189237145ff8483161a044401683629b8b120c64684b8989314a41de8ae8973300ac0868b0d0971278e024841906660ef45438c1f0016278c5cc84b91b8a0a9c36d8c490536121a6e2c00d00161cd439c852d1a861c643c582689733012454383c306662e646e281151b2a17bc6ccc22b047236626e2c04906662a1c0058cf593c612e25ccc00b13c614a425c49e381ca0434063477d8d2e084a024c5e500911b865fe82848093278c65a86e11b8a01243be838f1b5e003a024c9e3196a1b84024877d0696366c5cc86c1077a33d423b87cb090d371637080490efa370e61989a9001d3706220802e9b73187c17f84b6973308e44bb800e8dc317943704b7b96f600ba370c77d00921b8465a8c0f173232d46ca4c0f971212ca5ccc77d00921b8411c8d9b12ee1b0400783bd181e11da370c333096a0e5401784b11732110460f802119850e5611c8bad198501263be86e10b2601241ca8db91b2a36ee4d48db309610e56016823104562c3460d84b7001e0bd405e83951b7536be0178439183535ee23b86cd181f0104243458d92ca36bc36f4263920a303c45b40499b721b842c68049054e0d7c0168b0d1af61c7c25b80e3018e098c6244dbf976a1b7a6ddc213004535ee37085e3009236ec6dc835f045608e428a83c31af536f612b8c2f054936ee6dc804906be00b458684b0809314a40244db980562c3425a4db581420a5c0544da392322a9c48b4049809212cc258810d161a31ae016835880931b842c6877d0daa1b1c25984b1009236ca370cda30efa358c0628db309620bd438f82fd196a36d4635836113da08ac370800e9b6f196c3974da99b52224a6dac34b1b2936ce1ba800e9b63095c1414c939926233a655ccab11b536be47c82b111c536b636d8485090200bc04683b3001d36ae16782809b47278c6b1810d171332dc23b4b038d9e2c0a4f1cb8913c53656293802e97132e24199877d04720d4411584b70962031417a82fd001e1c7c3704d8592d6246a370c37707861ab46cb86e10d8d2e265c489e3866612d44f1802e9b032e5438f4b89866612dc5c484b11b020a9c1de8d849b1b363437e86f9120d3636486870112c1361636d8487191a038c38f4d818e6a1c5a5c4c333171212c265bc0431b192e26115823907861ab42f787351b31260e496848d128d22365c4896690f710543564845803e008419a477d930632d40178d95108a368c3be48458ade164c6c2477d8bde365443d8d6305ea1c7c4c18b0d0962140c05e8cb5005e0d2c1a8822b04620ce41c085c717621764528877d1826171c1c08bb1073217cc0118cb71b011df65d88d750efa22344b3477d856e3684422886f0efa2e22446c88d1b4136564c18cb51b2a00ba6d4c8430b11369e4a48da5892622c26cacd951b4715e46cd4d95805221ec0048d951ac521ee2f2887a9b0b099411a8ab183b6051a43dc87b130600341d08333082a12c42f78115005e08ac1a88d851561368615b86de9b0b1c7c17a84b6956327146cc48c19182252c4a688ef154e2ac457d4d759aea361243dc5e510f5367e0298d87121136764fc86fd1215366e11c82310c3921ee00683a1066612d400f887a9b0b36144b349e593ca24ba528ca5112c936663568d978a2a1d8a422c83f108a27d443b872d0dbe259225ac115021a12d243dc00910f5363607080c69aff35fc4b28d8d12cd365606380e108ed298e1258a628b5715742d54d93925215744934d918db6363e1de84809b1b1d3c4a44d739ae624926c5cb0f1b1316243d488dd02a623124c1c5271305361e5d986de9b0b1bc437c895e9aff36146bf89629b0b1d243a689469307260c6c34d81961e36245288bb51b02) (q (ReplayFast.packedGroup 6 0x2c3c6df88711082230c37c894d11ba2b0446248c39b7e21c44208b0f1c1a2454655858902a6230c32d88c49c1717cc2f2859300fa36245de81c30bb2382c13280490b8e383c1818b53105605147084e0f87020c3448a8b4f12ba1ea44b14d898bb2312403e8e0b04ca1794170859300920e042e384b10966383c1e185f30266030c05e81d506060c3419382090d5a1d8c2a4811f185a2caa5a7cdbf10e2210458789151b122d3c2c44b2b922a07cc3d48b2a9c2b24bc709c491116138462938ab09c1f12c4259840f017a008a706cbb513ed382e03e8dbb177a378660d800e986b099c3634b2b92ba253446e88c511e6054c59547758eea1c8260bc43d08821712334c153182e196c37c866918692d3e6f088c894af0784185459380fa012412c859314ae10642388ce917fa2d3c3704ddf922a36ce31389189b3f0e7c3704a578b2601f4024847700ca01b412c839917fa008c18181d5001d164e6ef85ef0b2525e626589288b2717642f2807d14ae01242c98c1b04b20e042e38d9f001e30146248d7f0962070c293802f03b60c0c18689151b6624743d4c7a912f22a5a6d9c9b312b92ac6558802e9b3f01f402485931b3d35ae3378d6a8b270964207833317fa164c1818ad10dc203144b481d51b6538263098a5e80fb17bc03e4e079706358c5868e05805632da6d8c257058e36c4363813b10712256142827f05a601c23acc6c90eb22252701c9f91c032fb4386433d84ba0cf25f6cdcd11f52c8e12b86db17da2c8a6ffc2a101360aa26fec65b122d37de15582869beb01140074deb9216240426588fc80fb179403e4a9587e22a526ecc257058609fa6e0c3f10a2e12c210ec2ef05da08740e64bb78dee2eda4bec83b00450cf66f582d886770bb4177833b067a07244be40bb8176003a39bc7370961055e69c81568acf159c36f4d9f8a2a12c26c8c2dd1071363e30d82330c4135f6481898111dd33de3428bac992706140a34b118242028241dc68503a6187233fc6d10cfd04d641d891a826710ec586407d82660ef403e8dd918861c7c34a8c93073204d43c580ed065e30a41018b1116dd324e6ec8df4976f0c4c1774b118d82213624386138082003a044c57903ba187203ecc4902660e042e3884d08322a1c2388ce91b8217cc1e185d919ee00a458886591afa12b4309861712122edc14c86c3001e012c41c808900fa0b7214cc25b053124265d880531212240c45b8c93121624144868bb51b1e275a14cc15f028e0a0c14c819e9afb35f400780c10972140c0898d9104ba012a6bec57903ae1882588ccf70ec62ec45d98c290d5a003c0ff8207041218743628de9050a0224029891d1622242267bc76319f21ab40ff82410c3e0fc4017484d8be62132466c1c307d600a45d984b30226146c02588cd1af92ece05b80c1176521361de884d03860ccc23b852b096603846468482909b04cc67c81330bb2367c1de80491bea0e6423b8b8307e233dc2bc8619109a00bc0ce8023048208ea6fac3a10666007c25b861b191a1b042434d9f82660ef45d1cc39174536465d880531212242c4868bb513f227da6c7c9b50c0933de30e81dd199e074c0174ccf8d46008a5d9c8cd00452e8e36d8dc70d8e023467b4b838962294425b4b119766361c43888410fba2c4448188b7192618144824b11922a22e442f88d0919b30a4007484d803e0e8423b86a380c6003a131cb11119907a619f88e8826704cc6ec884d17060e840108333096e007c5c5800903d217642f983bd0092098c0ce810f0a4e00bc38b86950d452e364f2896484c737641318b839ac604d4528c10f196d098e6ec8d8e8267098c28a8132928b20ec1558287176920ee6c689448267098c2818c491b1a01241c085c71afe0f1c2ec85f3161e04cc5d18d91171a29445c18d9f0dbe304c03582ab199e20ec6f5c25b001d2e366bf888d09762e326c8c3810a062e8c5878d7f1b1a2a1c1d08333171a007c25b8a5117062e2c64686df00860aac05241338a060e0448f8133123635fc6c841338a4e14ac36d85bf005e04cc0074d919b1a0aac4a2c6df10e221bc42089f50e52360c4a289189b1f0e8419984b7003e32346e34cfb8db635125c6c965171a304c4f24ba39afe2e8c6d38964974736345288b8311361b7a4a2c65b0f522562247c945115a123c4954b8390e221bc42089f517462e0c3964b8592160cfc47b4b8397060cfc5c2488d92a625844b3888d12f22c1a607c3c30a8d2e8e485895912be23dc32d8980970b2e144814b83970623ba5c2cb85120d2e0e4798ba31705098e1318dc1109b12c4607833284c7312464385d90be636445d8891d161e0e042e38d8f0d86303c25d84711182221443f8843109a1ddc4fa888d04c633ec6c18b3294a3242447a833f14a137860a988e09bb313845434dc189ae2a1a67dc7a90b122574462814919f60f7a607c4b1181e00ac58646a38d4608ea4d9c929091a250a460c915160e246234bc517088501262f7804886c709646f540499bc20d8c6e08b991182164c02489b3133e0c9c6cc802f06e60dd429386969b3308c41158212936723042c983631bc237045cc837306ea012420c89b309ba008c6ec869789720bfc17a82130d4a1a5a4d9c8c1009210641b18de106ea0dcc6e08b99072e37d40068501003a02f40788d990696097c4d94df586a2) (ReplayFast.packedGroup 6 0x18c42c240ff82f60a4407f8b58825b04b448b42e9884e22f2096c12d0bca171c5ca88b90df22c3c17482b5057e239c44f838b15e205d463840dd81ba13521a4c84111023112174c65b0df21b7c4f989f710e221dc437884f13ea2a74553865b0df20404215885302f605e40138795100220441a4836f05d2206a1b7c42b06dd0ba612a82e917ee0db44e04b958bca2452096c919025a245a5c8c10301be047a096c5e50b8e04b23c0c69b099b01f4239412d9b7e21dc4278a9b10de27d4553865b0df2383454e887110a621045878497122a234445c862b044210ac37c80f7107a054c09643e189ae2a020d5c78d0f121f643c0823f0356124c00843678b26151a096c4cd0b1218a43e7881506ce04b41f089c0971702346184b839a2221146ec4b718a3612ca03fc07f001d2d66246851296ab0c4c12582ea969f33a42594b4987ee306a595cdaf13512c8e1a88af786a600ba4dbc52d136d2bce18284ab14ed2b2e12c8ad895831b4c53b4a739056187252bc34d069600ba11dc265061608ec4f2c0c3005d26f61338c2a92f329cc395490987520dfa479c61308f1230e537889e911b03144d4821b060a12e4674859301e2104428048618ce621823c7cd9b16a9164e26c8dd489cf32640b6444b87e219c430d43ed8db634f405443c3843633a21dec7910faa08fa1d0c07d09ae11ca0a5c14b049a05dc3c7436387da00ba199c021191d07ce56883090462079209fc20d066d02a62b6856f001d025e01780c3097101f61de8049015237ba024c07d0bca0ccc09f80a9012e139c02483bd1b89012603e85e5066604fc05480970972030c4cf832707860ef402485f30e321a542c98362812f17bc1de89e3027e01f42f280a9190e137419983bd1b8a04fc20c807d0bca307c19983a10152321c26e80231a7e0ef402483811882120c25c858305c200342e385f31762067448d891508961a545048097082a07cc6f68d868d4b2e4448f4697917605ec474444b8972030c352844b16e200ba225c44b0d2d1a9635282411bf501f603e80a9077a345220ac6e104b2080420a407d98920e3c03e459383a237ea03ec0a9027e10641ce83bd09021b0c3608bff09c2135c6bf8ce900920e042e3807d0b2617cc1708be1018a12b40078d3f03aa0c0c1868b2a878f080c3104135918a05ec47940a98bde04fc05484db026a0e3452b8135009204fc25580a9133e25141e38ac10b8e2bcc2ec85f31236363428189e5161e0e0446189150526224c42187770b121b7c0a482ab0b8a2c8c47343c7864e26f209ac13f0152267c296852f0ea60f0c017867d194d02a609f84191582145428080f101d603bc00e8a5712f20dcc006800b0956140c25d80490702171c294852b1afe35d4579888d078e17642f9816f015224246fb8134815312ec1708be115a20c14243825f012207cc05482ab15ee25744ab894f0cb62b2a57bcd8713ee21c46c58d8295e70e444bc4ac1871e25e254ac6db15e5295e4bc8377027e12a46c7894492f304fc024807d083225e42f283a092f312ac674897917d2086a4bcc26503aa0c2a4a2c5270e9b14ac017461784b21b1a2dac979128512be6e4891e827f17bc2578375096212bc1ba800b027e16d425b81c31b0116d630b8529095e04fc1ba83770eea0e4425b800b171600740e18b951706140c00683810b8e17642f9891f02de251448d438d9236247c3a68912827f12bc1c684af06ea12dc05e813f1a061c7a09fc6170a5204fa1b1c3631a3910565fe830286c70d8c181413f9b2e04fa0ccc18b047504fe257837506ee1dd425b80bd03860dcc0248a570bb6066412c813f17fa0c8420a85b50cf21ab41148b5890f7239c2e2c2b5117116d6017824713dd04fe1bb8303027e089c43d413f801a04fc0f2419994ae176c2578375096e070c1bb8775072202f4024819916fa295c2578375038612dc05e83770eea0e442ed80490332149c017867905f20bdc01182090b6a08ea0ccc00d02e20ddc1b98a95004610546ca81990cf21ab4113822906061b0c2e24199801a00bc0f2819906061b0c60b4a9586ee04fc120887b042504fe01789ef03fe0c0c361825f027e305a52bc4af06ea12dc0e180bd0092295c12c838d00462ff418181d103fe27bc0174a57895e0dd41bb877507220e042e385f3169e246a4f7c43508821ab243dc1d1046621ec011477583862a546c7802e8cd31b243ab8b1886030c0431044af8bde12ba30bcbb10a32378a257c5f313de012403e86690eea12bc1e18616895f301425788de8c2f185c6f088cd8d8a12bc57b461794ae103c6828ac114ae12bc5f4830b03b2077c30b802301da003c4668dae93df19a403e804913de09945a44b8d818a003a4f7c5e5077a1dd4334807d009227ba560c77d001d27be4f784af06660c1423b86c3109927be60d81c313dd295e25b82f90c4126fe044800e91bf099452b477d8a5e099c06289db1b5d1dd62f985e50cd201f468c81d90966030c25883f100921dd41818a6106c61df23bac9a9137e0834007857913362e8401746698cd21d1c38b8774918f091c35647758eea19a462485151afd1dd633487471892179403e84b1181e0ccc3ba8d7e8cd317cc705807d1b122ef425b80bd0bb231242f285930b8e1c7c2818381061a0c9c0118399171a230c46f895d118e253c33489569187))) (q (q (ReplayFast.packedGroup 6 0x2b1a07fc0110cde03fc408c69b074314a457140fd8dbe21dc42788711102210448e8917122a1c2467686f711fa22dc472838301f90cf6297874281ff03fc00e80110cde0e840f1801f067a1f563ea80890a5e2ecc25947d581761f5207fcd8301fe22823eac529096503fe008866f00fa0cf4359802318521f54225861d0c3620ec101820107e6003c07f802f0a5e12ca39cc7390daa358425947d580221b042bb8d8887430cf4008866f04b21f5400f801d017a22f41d089db06a636e40f08b2b07e6003a350c07d0cde35ac01186c107d620446dc86a10e7d1f5619e807d002219bc359802317fa30a40ec8d110fa90cf6008833d0ea632fa266c081001d0cf66c18333002219bc2f9833d099a154407780f11b1e112c30e861b18be12a414382dd0daa21f66a18a768aa30ccc0088d6b0a0221f436083eb198913362f9833300221544463887d003e039407884cd14860b7243ec333002219bc6b585010d8215e41f5861f19fa2cea19ec5f31b0600446a6833303c619bc6c580ef01e221f41628d8f0c3a317c19e82849b1f1b142bc816f1ba5362e19981e31ad60cd4362857902de0a1402ec05d001d231e12c8dd3066619bc6b585010d82113c58c88c68eff1b7c24685c50a521dfa6a6c5f31b060ccc2a882590022374c6b585790aee353267ec73519fa12e26c4c5291b0f003c04084849a9b0964007805d018a35326c1c0111b031d6c337851915c535865d982ff06b1357623b84730f66358a452c8a90922249a450cd3d114212344524d3d892612444914d1183b226f25e1c6fd178534261f58d04997f32fc5e44a6f94de2502188c3111249340e0f08146995f15e40a34ca78d862cf45df4ca396161c5a64cc03700b1323e6098da498b330246ae876498970e8c522455182de04ec09c85508023004448f4c4982ea27ca622c265061130c612486f90aaa054c1568afb08ce212a615c23106092fce12587b48d3b083c5f941d183a20c0a1b3c4e11526310c38b8a311616038c6b0401180220e3428a8011071a30ac61880110e8e311438b869d06cd31163a386510e2d30fe5b68673175930d636084809863004461584db0719119e42087dd08ce206a615cbb1002130965568c34903f1be440f4c1f9a0a1c8260bc32703b234fc3628308981f098462c40118be60042602cc4b04421caa109c63d04252ffe190816504b209fa5fbc633062a2d5a5d0c6030ecd02262bc844b0111078e006857703c52e560078089805e19cc04448318aee0fcc41840ff84ba03fa4dac3eb1809266e077802292130ce4185488d84ce2234651802e8aa30e841f58620899b008c5fe80ef050d0e8612c8caf0045084e190824503b2059410941ab818a099c4468a21061614ac0ef802e825b15e4132899a81bf099c4464011923617940088914809315dc1f98908802304b4008804909c218e42664049825a004406f83a10c7a1a6c34e8b6d19d2154448b8b590b8e15540d58dbf136a01225accce915e301b423b45518aa2039c29f43a18742245a537c49311510e8600883a100fa037c2e381aa86df124c44c41ab91720dbc5378dbf176a383443888770cce210444087791226234448e815316ca234c30181aa94df25b4519c9c9122507d60fa8900940325b461240df825a00440d480df122d06a631d83eb089e0e6426f841e81bf04b4008850301be18f46748b4f12d211da06fc36f1172171c06f86df056a0afc0d441f58926227206fc5c710ee213c52588711082220403e812d0022140c06f891d122607d4393850b0a1a25ec4c78b6511a225b44e4c493113d2706612894691872ff412c847319d20764461861e81bf135c5008a811a123704619869b0d2a037c081807d023e022423a821980be003a008c917025a086400848c3895a0c22272c63907d6113c272841e8d670fac227841e8a771e2c38f40118bca245445c8011121d03f607e86b28023004455d40ff80860a12008c8c30a2a04b4008890f01fe0dbe378891c81ff171c36f891d10de27d4396833914ba171c228853b01fe0dbc5c788d1117b2ff412c880f860a0c0c05e89c08fab26340074011825a0864008479d9bf222ea10cc90f117a2aea008c011122d085e10c89c9042e08840d3453b8c7601f44074011802222e207fc4510db628cc0478cf914de18f434d83668023140c2e380ff00221b7c15a82bf0efe123429d401181fe2e5400882b5057e1e7429dc5030a751e76281848d0eff23b461688a48353140c3ce4011930621c442081f50b8e21dc4278a4b0ef2140c55d89230a1614343c8877f0faa08fc2498011114206a46168696957712344894a6f8db62ffc24289bf875a0ea404689be81ff171c07f88c30dbd03fe5ca80ff1239292e0bc866718950e2e204858481ff243c43789f50b8e21dc4278c530de214dc24b838b144e03fc461c2b5057e230c47340ff90de1f9424b80fe93830764011480f8c760fac26c841e8e4f2204420863119da101458240ff81fe1c9a1b7c55510e2210414881f510ee213c4408153100216244c787670f120e0c407836f1812292c3b6472791ce29bc6b7438b8aaa21bc4fa8877109e314c393838a917b136c3af8c4290230fac20f4801863630fa1c5c1010b5210ac28940498b8e0e0455d8048870b080462f412d825a24621b7c00502ee0e942d64291870a) (ReplayFast.packedGroup 6 0x12cc25c841116fe0ccc280830901de223461f83f7001a079261fc3f303c2003a618c6f70dfa259a5dcc6fd04a22ee20dec169037906962b581a4983f1b241aa8c1e853f0b2414f4c1f8eae19f439f4b798ad618dc6cd470188a22de219dc70106752c460098b10819b002406647278e921c9a60bc5371a452e5e08a8b968c8f191c60b4bf58aee37a25ebc2cf1aad2cee32f8b3a954b1b645524bb78ebe29a40db8d0c8677094419d488d818a223214cc6c10531033667f80cc973b1b5466c40f78e4603da0f9c25903e52b1636a8ac4972f00a46a44b958042337a5c5c5c918a51b8e12c86e288971d4c2254a4b8b96292a20ac02108292dee2388e06956309945584b778db232e2147c55d051d283637d8a0c909314a442449cd8da22732490c24b12412d6600e8c3e81fb1a1407e414b8ac2052a5aac24b176d298e37b8a629677084468d4a2d8da228b2552c57515492cae28f8d46963f1b6c67149e78dae279a3eac57917390ffe2b787d485d30ffc1744aff84d63612579c6cf1a252b063918d9c95430dd45cb465f84222dda2d5c65f02fe16aa545c035043926be36784851716120245ec9af1281038607086cd117a1b943a3899f05aa014c47d4a7982d2376253bc16317e9293632d8a4911222be20decbf5038206f412181a0824703cc083812294870b5457e49d58b96275250fc6cf058e1b9a157c2af113d280612888e693ff0b4c4f1cc0b121d038645e8b4080e3010c0708070936b0b5437549af927e248c4a488d7117e250c47685cb1861267e487896f9816244a494c87f0e1d23a611a81a091cb15bc58f48c79afa254a461c6131071081e1038209050922f62f7833c90fb0b1c59882571b621b1c52f85770c25211e005809083d307a447e483b886e203a408c9290cb624ba19ec0110e8e0cf2407c4b1108e12e23fac7f505d91f5632a81610b391e060b5859c8eff05a46e8477d805631aa202c6d506aa1d121c5c40507151dd60b28dd8808b011455084b9082212ca21fc43f13fd1ce636a874104723502399cd5309091cc63698cac86cf1d4c1b3470790da294a008c5e500211ace081802e8d43104425c469791fa1a5c5d788e88d371bdc5aa4695933e19445eb45b58da62cea008c0111235164e3808bf280c70aec42f40118022018c03e44ab869e1b54690407d8a5201f2031c0110a52018a1e1c4ab0785018e008869500c626bc2a8c6d316760d44656802e8a5b11ec41c828302be33a2272c5b512bd11d636a8d24889726e436a83a1805600b433d83590e8509a6005800d06fa09a2031c063067b0cf4008439586aa1cfa19ec9e30a521b4c07fcc8b090901f63698a771bca14a40888ad680c70044294806300221d4c3ad807d01fe21c44408983118235cc2da890f174a244a03ec78100c600443a9875b097601f407f8871110223044c140ff8eb6171c36f88a11a7a17cc3bf8c2d0b8a23a203ec06300221d4c25d80ff067a21c444088c10eb6251c34d807d14010cf634d807d0b8e1b7c4b689e30da60adc1d6887c81ff00443a9869b00fa1d6c03180ff10e2220419e8473130623046f58d731b66035a19ec881097605c6460891c81ff171c2f98dbe81fb0d44096800e81af37345264063802219bc40880110cde0e84008875301ae03fc19880fd00fa17cc19e852d0a5e02240b88395051a00bc0d4800f0896008c03184748897074c68e43958a5e14b44b78ce8867b03f40d480ff00fa0044337833d186612cc5d98cb708f50cf60088ac101fa33a4008875301ae03fc19885f30cde30a40b88d1d03a61ccc67a800f067a2c54017433d80fa0fc425c804308f103fe07e801101fe33a468c877d051a26142978b94851b15dc1f9877481fb17cc07e41e3818a2bfc4de40fd81ae004419e80fd133e264a07ec01101ae0e5407e833d00fa1acc01181e30cde1f5207ec0110cde1b4c07e85790c3a050c36340fd8b8e004406b8395067a1b4c337844b01ca03bc59d84bb03c636fc4388881001e2ed4337833919821874362804b00ea04446f38355123a03f470087070519112e06b833d072a164c2a8439581ae0cf403e8011072a1d4c272899f183d0e5606b833d00220e5435080bd0da60044294844a872b0044337859316fe0e5439889b70e6f2c8c39f473180220e543378731003e0fac4da8d6b0c3e1b1467e8af28e6300441ca8023017a112c39a84a9101e1b14545444b802229dc50f8b22872b19bc36086c30896186c5918411101d0cf6008866f01fe0cf43a98731136e1cf439f852f072a12a44c94731803a19bc3608b6f0406265a19ec011117a03fc3378c2902e20cc41998731067a26dc39e873f0a5e3664017433d8cde008436087370896187441d83f30e720cf40174731802222f419980ff066219bc6148171004234740e9873119b629dc6588b7a8e6319bc3608731089630cc2598bb3005d22f633785190eb6114439e86ad0d82218a07fc0110cde076430e861f07e22c8c36088cd14ed035e07f80d716da138c57840d78be6035a146c86f0fca21c4440870d0d6e1bdc14688e481af03fc0d480d716b2008a06bc01101fe01f40d4866f1186035c23988c70e7a26dc52140d78d82035c45e48c7802219bc614807d118e29e453b8a438a5e25be2548cf7005d231e008873519ea25bc00748bd8d821b0c36a861d0402)) (q (ReplayFast.packedGroup 6 0x2df61aa8d4495b72b6c2584437886e0de464b4b7782c62f725a4c529096211cc56dc73116192b3e12c83c2954b257c2ab895094fb0eac1bf4a4f986612c425983eb016e2db45d94a058c3e07fc35549e5858a0a8a4e7c34f139d070612281650381273e12f8475043619f433d89e482c315bc0b0859891c30b3c66a48c992a2238441e88c89397030464b473b8da200ac39d4171910205c24dbc3ab079126a66b1847292ff203c1fb8c97003e32323acc18d09f51d4612c86e106420804184473b8e8a043464b84b906f2220a34ac6c90eae2f2a33fc67513850d8e6488363139e003a03ec75700f914be362837e81cf04840738ce687cb15ac65e405f80be11e203ec07d157909a61ac873b021a12e41348c96866709744e540df8d9625fa062c0490d96012c062852f06a62ab433f87590ea21ea406183530a5e00a42de8259096628141998cf4818b012c02486cb0eae19a44db802e8097012406f83e50ae615d42b8804b018604543a6404b809601241f280df0a4e34c4017834b16ed012e4f086950092175c1f285710aea15cc36280df0d9634c406289bd005a19e40d58a4f009613ec51b89a8809711fc02582790dd5293e5018b7f169102762b486cb0762320c24386eb013a00524f0ca39009126f61b085bc935308bc527474d8052003c13385bc8327064c01746818de22b3c39443e581be012436585d70d420f940c9874c87cb012406f852b0d96175c35085c10d02003c01783e5149d1a0636585d70d42002c34046a1887a11042dd46819a52306a2decc7d06150f9611782330b79037e02486cb13c2037a1dac1d90c7a187206fc0490d2a037c2ba85711a6203144d483b509720ccc01683e513790ed606286a11351037e02485d714fa012436585d7076a099434a80df0d021702502cb7f0965280e00f8b7c876b01242eb86cb140619dc5d285bb09720ed45c64a038d2a037c02486cb0bae170408880c30d0212e4133800f06f228124dec50103ca03c44de49cf887610dc552488d83aa0c22350c6a115b51a060248c251119170660d8a37139e16f206fc0490bae1a5406f8d3114fa1ea434a80df0092175c3658681001e280c2e08379012e12e433c80bd0b7a1404114841d082e1aaa501c4b10966030c60d8379001d1a0606f868116da003c05e8a028b831a5419980490bae1b2c2e085bb0cf22e1c0f280c3184a2dfc1834c2584b2272a3d4c2651af11a063d48681005d306e2e08b870b752e9621d84370b752d1e21b83c88093261c0244a55835626f46f84a4f84ce295250dc6f10e5a29c45ab49ff8de231324eac24703fe08241814173841e05ca4cccbe10965239640889990b2d22f637889789023166c10785968f53139406180df11be003a272c0290056317a024c6cd00921d5c03e86e483c7204449341bf8486062c0df404983c60122206c17b1171078e2f786cd0dd627fc489413b8d9a03861638ac88093012407040738be23182024c5ef19c61b3452786950dd61d1c039804904b20b4416986c7081a320c1d683a903c635d466c8c25123a15ec281852b005e04ec45e830d17fa113c1e9838109ca256c465896112a6172c3d448bd84b2225405e81aa83c70964363880b001e03140f1852b08fe00bc02582790355103616982590d9a15ac472856d19b2003c293852b018a00bc0d58bfd04ee32e2024c073149e1d1c36685ef0dd61a5467182d7009235d4206891d117a247c4ea8503052622444408ba5121d275636685ef0dd61a546438485090202741d683a907a6113c1fb8cc0881b1a542f786cd0152149c295840d0b86003c2b6839117dd170e2b78c74881b099c0628081005e012c02d8a5303562dfc09f8c1b161a2c4a0d5cc2b061102a6242848101020ea40548c75001d012636685ef0dd601cc67182d70d2a293c3a38c6b1016012428185270a5610340078267018a020436384870096154c1d1804d0356256c46588e311f2254c0a989d4835724744898b47035510362bb83f3128a19cc50d41ab8de206ac017833903be1cb466289bc8093321c2428049099901ce36685ef0dd61a5412f8c41058e345c6888073190630941d683a9001e295c0a283030b862dfc23f84b1190e0fdc20683d280e7097c2b6856f00e5344612f86cd1016223c039c9af001e01cc4a24d0d8d621a9c116824699ff003c0408486968f132c4874539801e02445a344e589ca14e443f44e58e1a2d5c27286271ae52e9648c8ba51229202e132880a99c717c4630899e99b312042428cd9075a338a635c6cd18d6299c1c88bea99fb046447d47b98f72056267ac1e5060d338e2c18c978972325c25945c38b86337e0a082a899070f3c1bb8c7a9067097c1a58c8280e70314419808d0696012c18280ed00e5336e48b88b9123205ec6bb4cd9890212141bc8583097120ce12f8833059a0ff42938a56956b2ad43954007800e1c32660c4b1097202f428041e3818a078c66084b8998b0c345674cc187d62ff259cc64b167132fe00e816b13a132e6325839b162532c612c8bfd18020a040b58067004531f610d81e498d7178c0d24aad8a5e276e1a9874083fb2ab40fe40fd81fa099c06289da936b17d44da4c5f87e6025a07ec68503be03f42bb8bd587e6188a34ac75d0d2a2f52629c6cf04be0a8c63e82a8987f1cb439483390cb204b2446c0290186) (ReplayFast.packedGroup 6 0xccc49088fa8667208435d85d70d961c2446086250c1615c43368c11066524864408a010e461a943788a0b11cd23ce4b3850712752236678802e9043175c3658a590bae1b2c4fd84bb10c6175c4108bbf08ee01946bc800e90c7218c2eb8c6d13c50cce365857116620cca431ca3912251a9635288fa8d771fe435d8163183a1a3c15c46bb8bae1b2c52c8863076e15a42eb86cb06ce1aec44648e590da008a44ac91d098a243a446c56915120d9a431c56906670ccc00746bb95521a3c35d48498a3e151a41dc92111f51f7e10d8c7f06091df65fe839912d91ace3788b050e1a100c0698b5c887f10fc2818a2f00ea1df470184bb08ee01343598a1110751df63be8884887f1bc43ef804d08ee12ec21f4843822612023efcac1171e224c3ef891d1077098c4688271062623ea407c1ab13791df63f486b28eb334145f583048e8306ac1b0473b966623ea359ccfd11cd1a7e132888c8d0f17c43ae8abc8b77210c1878cec8b6b323c4a444bd893224ec4a384bd1259154628e8d268a5b197c687447d873211f2294c3ad0a622ba228cc00d02b629dc53f802f075a31ea1c5c2bd049e013c139426d9082308c0a6862b1102155c5838a97071609b418d881b0f12142426a44cb8ad22b7a221c5e919a110fe5c78a711c0504ce2b48b60802304cc6c08010880b18f443186a8853305ac2cc4133802214640998443053210fc571429982661014008851916ce0a640174443826600442218de516cd12b636a834f0e810afe45c82bf113d110e008851906a6030c556899909b212ca202c0110a3204cc5b3823915c50fde36886890e7904ce3ad8010811319f404440118a5204cc008867f00910f866e98894872b030c64b43678ad217442dd4363831228b214cc111021a10dc4f84269816604a4177424181660bba0fec5751071079e10081e48353095c04189e4826704cc48d41719576243a099cabb0022243a07ec0130379031e4e881670045022e2658e0081131b541ca407d91f6164c46840458bc21d62008c0110a321d6c1f0401180220d9c03e8de28023031c67480450cde138c5b68c29106214a4008800f0da6022c2424011808a01f40088089018e19bc67484e316da00bc22483f11409031e0228985011214a43378a4f005d0226294807d002201140d4866f005203f42718ce916da031c418824101121b043558ae9090a0eec47940fd8a5212cc02280fd00522e22063cb6d12f9030634f82270c3901161b3807d1bc6011204bc93f0e9e2542022c0450a5201f40088b4919d2137c04b839d071e11c406380c10daa095c6ed8b87040e05c433a81330cf615ec4078d4319bd05c636a84050e8a1aac5cc8449005d030629483f70a5201145a48ce909be025c1c78471018e0304099867d0cf612e440786b301420efc424412199e61b7a060c529008a2d2467484df012e0e3c23880c700fa004406084490efa1d143618b87040e1aaa060c529008a2d2467484df012e0e3c23880c700fa004464b812100522e6439d80c10206003c3a28b7304b6057c14c81e7050904861c7897f192e11c467484e302422bd401780a1170e09041e286aa818f1b843a8815f1719025e5a48ce909c6011403e8011012e294c5d94097812e0114294807d002205c436a80c70cfa2f82063c2570daa10143a28357005e031c0fe80650d0e204414a852c818f031c6484171808a25b42da4097808a25b45a48ce90a52273a022c045071e0e74294836700fa025c5bd83630cea04cc33e867b096212e440786b3097600bc0b882691732003c1be85b50daa30e40c382a886fb004c0504363808a14a41b185b50daa10143a28b99168d0d8e02288e509c612ec04b8b7b071e0e74294807d00220d9c2a88745173204841be83551b6a00bc1df83c5002630e42218171095a1a1c1b1829d18f10df63be897f06f9154602284e30976025c5bd838f073a14a403e801106ce1b4436a817100261544015844906fa20ec1e84551992e25fc1be81030141025e02285290aa204cc33e867b012d154602283990a522394588855091cb14a456d804484d3272c017404584d2011429485b50daa23943a28be18cf621ac01748e584d216d4022852906ae2d1a408c18f0d0d16d629483f684d311cc67484e300fa00441348a5302c2204402fc05f0ada003a134c529185a11cc25d88e5008a14a403e801106ce16d433a867b02e2004c1e986990da609a43a045b588e612ec47280450a5201f4008836717c21cec0b884210b6a043421bc43709712f8601780c700be32424e7c9cf07ed2396022852900fa004447284df184a030c1a98b1109722f843a084370d320f22612c529008a2d1e398802e9623030c1a98be10e89239625884b3018600bc063c449168d011603e8529005a00a433e847309c6309420280c70016011464b8cb706fa0fde3698cd886fb048458840c7984a11cc26f84e3005200b4294807d002232441fb837d11ca01f4008867d005a11cc26f80290a52309464883f709c6031c21b8c2b080a12ec1b38171084202444f8417182e2246a615c6d11105309633e83510b692f761dd86aa9797004c0dd40118bb200425d9c16b0b3d098633a85d909f5064636a835503220984154417199e636fc0b88870974b0b2400981be96232c4416c80a28333090c0cc4b878cbe33725bfc2db0371))))) (q (q (q (ReplayFast.packedGroup 6 0x3a005c00b0191002600480c88123002404849e7912a24421aac2570db62844043835513b72ea424249cb892222a24dbc06909da29ea4bac01312e917ae5f58a6687cb17ac1f249839222114c48746c98d9225e65d4896b93b600ba159c89f11720acc473414782c6051a4afcd67124d16fe36d85bf181e003a49dca7700c20a0249bcc3113f2242a47fc391136d080607784ef09c201941008a0088c71ae435a870908c61612479c20b004520be36086c5054a050452f407580ea3152414c06b1b9d1f1e2608acc885709242aa82ad0b962f8a1dec5cb02f61f1c3f3884b1122069c4758a4b08560ef23bec2590efa1e6a40bcab3134d1dee6068327133a2f9a040c0811a61170608a85c0813b0274373470399d211cc23b8d63073225a2372c06b105d19e640f8a9d0a060e8c68a42af945a13ea0d8c2af11cd037e0d880df0cf219dc37240df81be06c65a685df0e0606c437286e683630ebc27d81b107a311241e846e59a621b940174703831a34b2373c0df14751b96295800b0056272a349c82909090ede1db88828d2303b4106827d065d19c63388011157e35d2338cabf0ce10fde5e08a3d07ee2bda338cb930ce2257a346c30903560792345c235033d1a1633786838a3e2b8a339c5310cf62b8a338c6ff127514e63418685005d02d605a830a8597003400586cd16860ea41658481090e044c29c42af855e23421eec507103d06260c489e6811724744fc890f122612bc04543d987ba0f6232ac93508a6249a0f4c1e9125d183e54984eb1946115a300c02b00521a2a2ddc73f022a1cf22dac90d0496238a2c6c8ff120e1c0c49b44f1867e36da213c4f10e2d037e2ee83b101be110455642e9884e072c3e88817004e1444174454d8bca2ce2292c3970b39148e116802e896b13ac54c423d8ae208f224cc0670c010c962b7816c86471c6438d8655036d0186030800e85b3148c16c42db8ad618dc5ed42d98a4a00ba0a1ca550356050c5f442678ad6202c5338bef04ce3082153c3a912e506860838105055105ce0158324813f18e404f891c81af0964184409f813e19bc48f409f8cde19b431c8b6d0c6e183c3398671005e0c8c06b8107022a0434349868f0d1a184432c862506721bc448b82a715820c240d086c304b212e40b9809f0dce2ec43958979112612ec3bb80f30a9a12f45d5891500d217246d0409f8d861b943788bb105b20b6c4bc81bb0976027c079433184a21dec5d740d781ae0d3447d40d7923a247c1a689f90d1e041c08a86910cb2189419c833101ae153c25740d78e5629c406b4331869a27e40838115021a1a3c34686590c4a0ce450f8bb112f212ec07984b50a9a01b424c4323820e0454347868d0cb2189419c830d0cbe12d42a6893d06460d342578331143e1634385896712c6251c4a889590e5623cc44985bb1305163643f89f50e5625244b2848d0b6a24ba191cabd1afe24f41868339054e0c8c4b5870b110a21fc3bb89f50e56254c4b2895b0b9216324b5cd7f127a259c49d8963128e25444ac850712d617244fb4adf8c3a10ec310427997fa09e42234adb883211e2512c34b14492b3e1848303021a0d8216ac2d5169917c62f88abc959b1d2c2838acc958307846224abb8cce0d043954ab98abe2fea557c3ab07930e3c1e4451d8ae60edc6f7851d155b35b44be8dee914304142a4484380da123e276847682671b5c2b4813315ce210a020c6d70762121c6f78113008234c42ec8a88835b2284247404187621b5c6f784870226002c0208aa90bb228b45448c7b09f600540d881ad1ab12aa62b485d515131a8460d484390861b5c12d8d29090d106e20d841d08e52a0e33685711831293e05b84b688031b640c785db080128b633c8677005d10062b88400930712f434089828a6714c429983b1008a00ba50bcbcb16fd284616283fc940b245c4f8c5cd1171274e33a8c1891c31d6c28f87429023004c4f847eb88a632523c3c4190ebb03c427e45198752146215acafb0fd60ad2371c6fd0e06247c1abc011122109761aa8357102200ba0dec2cf002617b40b488e114ee06f4541825d0722003a084c013185a021c55781091901089639482250e5913c620c878687c31c6c2788bde864b00b41b0404b8eba012a0f9c47308ee106c4b4404b864a1c6c0f983e10022138402541f3864a1c6438d841d03e6096400489d317be008c37180431729274e00e80ef16b50f8619287190e3610740f9825913a60814277802307c203bc09c8b5a940309641928d07134107ce12c83250e321c6c4f584cf0caa03946e9816303e516be317831916ad1346268862d16090ad615a817b18ed10ae52e8665085616ba433c6ff10cd27ee25284030e1127c622885f307a127962218afc93c719244c949cf8bc60f924ccc2d71591111e2238478930b28c403684568a33004c167808501021464007497f84ae33524bec6d708fe044c60d49218d42306c0898d6c9087095c12d80471a52210a08fc5470a9e03ac08f486387ba19743034821942e1b7a1e3c65f01e215dc1e347f98cbe03c42bb859d078f10641ba83c700451aee1cb847b0cbe167234cc52b0901111e20c847685a30b4458d891e8667007427e42d1888e0b1c39188630ff21bc416882d3055628e42eb86cb15722bbc1d889dd178e112434c84fb022635ec51b8535159e) (q (ReplayFast.packedGroup 6 0x15ac4ca44238cf614c43a142db9492255a0e6c49b0a1204a45aa412b802200c444086f706261c14095893912621d3c35d870c825700c43828de311020c4c1708865122500c65908030813307e469c812a806300c448f408b8d421702018c08b00621f74189824b0ec2073448a85e30dde0aac4ec82710292013404c41cd80621d843ee81cd1172300c42f41cd8ec217c204cc5e313be1b0424789d08063244c3f988810dee0c4c382824b0e962d94631870d0c4a102425d80310afa07340a481f916260b6c3c687bd0006068c0ac86bb025202646b141cd8062178c18987dd16120aac5a04031922a22043a5831305c2219448888810e96318c6ef86f706261c3425d808b0fba092c21188810e96318c31286f706261c3425d828d0c0617dc2048b6505c221943f9824b029a16043c687730fa21eb410e80ab0966140c2ac88e70d9e204c01880b3004a0d0c0e6869a8ab30cfc5dc869b007a07b41eac0250165022e1ea872311021c1413582e113c2022a1eac8810dee0c4c38285591306279c488890f0e1e0f5432a8569122915664888559121e114c5e185530cab0c4c4408a410e8e131448a888106261bdc38786250fba178c2cc814914ea2c222acc8810dee0c4c3828b43124e24d44af86550e1e0f5631386310c661fcc3ee86f70626092c5e185fb0ab216045e2821d07aa1f325a1c6f7049615544c1881a96731d3c432412b8b0204aa59bc4c91041285650a8708962333a41e1821b0b0628ba583c38f189e11e2582c1670afd2c0e5c6830895ef36ec5de84b681232bbc4ee811301210f2e4b6847308f221b400a800f00460ea41e547b58ab6094e12987b4949f03c40768a4f07e6372a57ac4d701862dc24c5c00d0af2262a559c62d15652ac610680ed004524f65c684b71a120a2a062c93d018a24da1c8c56b0b320e442cb4a8b889a0e6c1e94a1f877e02821c8c82b07360e444c54a1784be11e41e987b308921f7c4b8834d005d0f2e20b83ca938b2afc257428780d60a1a4d5c21908ed262e30e862108760fd2479ca5706052336010841d1a19211e1248bd284bb097469b483b801e0a02417c6c50aea15cc00781fc8dbb15cc2ba800e8d772444260891c8d1b1b3c12f888f0d9e2c0c4098dc3171a25c425b87c9005e32d446645d384be021c1fe8a5f105e078452b8d27138a10e4311458f8d9a34542438521108d14962e98bd080c301846e5428b851606ac25984b7087200ba145c0c3135506160168185156108163d987de83632344145891b0ade15b4360847308f221b40268219008606c44c587470a4a2c4c36286250cbe10742678023123a0814184883a8a4b1b04145891b0ada15bc23c821913161d1c0d8804308e612ec43688d10ad61b140a4858f0dd60b5c0b384ef123a0cdc068868d11f50a2e2b489170ade15b414585c70b9a22e41ce845d08f221b410c8a53113e1aec2cf428b91ce1b7422a8569122e15bc2b686c50d82154c1ce847308f221b410c86130086227c145817502f622e429286bb82ce332424989128a4b17b450b859f083a23ca22aca3b074d0a2e47388d10492227c0d8804d15ce0e8c2d6884b10a21f743f6827105160c3419c8493060a244c50386a4850f0a0c0b5845508f20a041cb8bbe85070a0c29282868b2b01640008a8a8a4b1b1435d8bbe87ff1494195c4ef06560ffa292c525099e01b4196847b0b2a0e5c50f45258a4a11ca51dc56f147514961cf853a87ff13d427784cf02d60ffc14286c50a4a2efa1ffc4ef02d613d426784710b3a0ffc51d492187622bbc2b486d70baa2482554c6d713ba02145548dee92d70b644b54ae7989e01bc4264ae389921e22566c2391bb929fe2b9808c8e671ccc33cc891109619e2399c84111021614384838118c91cc6369851f140e322c24046e58da62ea439887328a330b3c37240a587520eb40098519014a029c02e811b02b629fc01743c987520f22435c6db0a4221aa55dc51f0da61d6c07fc0ff15d1088e2d682230b511e6e162879a8d931d5c33486730d912ade124815308560ef2210c3a9071e1082559c62f103e2a9c2d38a9c955b332454047e189922d8a392c5cb0492054c13787e10fb6213c3f28ab70e4a269a365cb8d1b950fde3ab86cb07ee10d439b473d8eb62c6416c873c950f2a1c2a34a718bb21b641d88aa3155a023c5384aad8762371a54cc18f19e201942ec8b371a3e04440178a2d045606fc02283c10d5529ee3668ac894e328b41db808c81031b5c6b68481010a02045444a5d85b21d0a085ca5d0216002252ecdf50216002a511c2451951199652e86651445299e59782a094ab0ac412488ea94972cc40074a3586ea11ca373c5dd0dcd277e2f189de8887110c51a4a3d92fe1dfc53b8a3b8ada003a296cc0d0a5a2f2221fc6cd157e01cc50781b1087d28962f78c6c88cf053423385fa8d6b17cc58b458d8d6a163250fcbbf050928466388c2d031614f2500c72717161e1235ac0111b190426164810884e7093c028827288cf1ad435c86bd08cd1be62b985750c2513c637c84f093f31b7407b48c3977e230a431c6fd15750ad62e682b4845b157443140c1845a03023a6c0bf0e99051e12d814692e3097c51240c984ae2842032c9711871003e032800e817302e400740bf817e003a046c08d001d016e02d800e8087010c00740318062) (ReplayFast.packedGroup 6 0x11ae41b8534839b17b40e642998bda11740e6c1cd099e0a62199c0210665119612b879a886f0b3c6aa41d19b320742217c57314f90a0e03582cf02d20a0a0e1c39f038506d61ce841d082e06d42bf442b80da28ec3c08022880717942bf40f380d203ca023c113008d0f9e2b6856f00b90cf612f842b005d070e325859e822b2ff40d5402b8052030c015800d085e070c12c85bd022a044421b8482838710bc015800d01860cf427081c309662bdc1f384031a0a194438f433d885e030c014833d0863251421b8d14867b00442178af50056003406180290ec625145a784370d321b0c36b8601067a10c41848b6903fe1aa2218c42f00222bd40618029128a10dc34c86d7067a18045a7876304120844354442f805613941f98577038633a40ec8d3f042220da215c34d0b79102e04d8478881333cc50a43959bbe1c22015c02b01860e545a781d9096600445f5821b043a197c20486c10c3a1964270830d15ea12bc19c84bb123a27fc48f440981860e545f58b4f162a086a1cac02b17d6045408983c30812070a015cbeb00560e5408a83c3018626a2204c0c3060a086c1f588df149e008a201c00d005233a40f281c308f620dc1f38d0518fd0f5e2e185eb0e990f560f08cae874b18bc31687668723129c251850909861e221c4c42b0fcd0bc631b8390816b20b444288930942127c5c086b2813f1b0c36086210c462db404f80b519f107be2b98575194900ee08584868073017426680a2804f1fcc128898117020cfc08c888b11d610bc5dd8027007600e43e8881b166a0bc40f788d480ab2efc035805486d32efc49d4341945a1f8a16dc5e101030ec4040408981122ea2160c45519790a662bf816709dd0a2e37a874b09822d44386849f094207ec20180d30c6909d665e805f8ade017a138c369100e20541c4862707c509a62ec8a8504562862120c257031e34dc1618d35165e1be4140421d805200ac4798ace83e31b440ac41ed87622aa20e6c39d10d905765168ca513b905663ad873d163219ec4b5413199921172094c18b01ef14f46d640db858617b451e40d5881630e2059c5ed12fd02660358c6702ca34aa04acc571871024e51682b880c70aec3a483de80b3080c0db4055871e11e2028c56b053100f60078476806f04c40bb8a45085a0e92018c023199221ca012c28b07e62faa00bc559123e156401888810dee216c01b81a3004a200400b4037807a220437b83130062156442d870d0fba09ac60b8bb5000600dc02a4025807a220437b83130062156442d870d09761fcc3ee824b0346005c06a86ed05da0aac15e8aff0672227c1eb890e802f2204018855910b6318c37b83130e1a102400b81f90fe6092c3b980990f5a206c02c834300a20094000826880b3220437b83130e1a005c3f9869b14c604a424d8024807b00c448d4025802e220463181f90dee0c4c38684090f1a1f443c487bb0ee61eb43f9824b02b22a5c10e803d0166009407c81ec80ab1bb437b824b002e2204189870d18c6102404c881b03f214dc3ee827108ca014426a4037802e22043a48c6303f21bdc189870d08121fcc3ee824b00c627e415d8a6304e21bb431a809508ca00da028c0171102318c0fc86f706261c3420481cd15c5005e2ac803110b6005a01bc49b09a9005e3ee824b062609d458487f311021bdc631870d0812036c00b857d006e01443b986350f5a1e8c02a82bd103617f417582ef01f200d412080b280ab220437b83130e1a318c20487dd049609d400b857d01b6014431a80370ab200c43f9896500aa23d440d833f00b101561258031006e220437b83130e1a318c20487dd04ea005c2be80db00a218d416d8625012622b402a8bcf1255024e04982890ab200c44b288810dee0c4c3868c6308121f74125827501b601444c787ef002e15f431a803716120b0404ac88118c600c43f986f70496206c07b80598bfa1a6a028c7dd04960c4c13a88810dee1c3423587dd04960c4c13a86f70fe6220463181f105de02ac01b80170c4a0134584826b00a20ac415e881b176a154c473890f0bce16642cb815d072e30e46e5807f113d0146018892b1102318c3128017006218bc4ae856b15c900de3ee824b062609d444086f70e1a036c25d8c63009a2c2401887f308ca00dc02c81f10aca0bbc07c849b01661eac3d0805080b300dc23280db0976102402687730f46014602c82bd0861013e0468dca802f1f74125831304ea220437b870d01b62c2400b8465006e013c04a8058809f220437b83130e1a318c20485590fe6092c3cf87a30f4e1dcc30181f10aca254c1778343093602ca00bc7dd04960c4c13a88810dee1c3406d8c6308122c24018881b002e0af4027894f106a2e8200bc6f70496206c4408c631bbe17dc3ee831304ea1c3406d84091612156401887f304d601444a789530c6a23640f88565176a1004177894b006a15842af876f0ee21eb43d187d1002e0906520805880a3220437b83130e1a036c63184090fe6092c30185fb0ee61e343d687a30fa2165410e84c511021bdc40083130e1a318c3f9824b08ca014440d80b301f20f5200bc3410686005c12043d58d36298c1ea8016839b220437b83130e1a132463184090fe6092c0e6858083db07b434d45818132206a2acc5590cf604ac2c08acd140d1606670812a8ab304ac3ad8682891f))) (q (q (ReplayFast.packedGroup 6 0x97c36686c7005615ec5c685dd04360d2c14b802f1b961f242388432818b03c419b409d813a03142f843b98af2118214ac1450d8d038612f888f10160232062c2950e0a261c48f8dc9018a244437d86510d9a0ee468986550a0e244448f86fb0e0a37246ef8d2f11221b34394800301c232aa32acb0f1bbe24fc4a18941117e133e2e587328773261c26742f585ea372a14ac705130e19442f1839d13ca345c1e9844f10e903164c38c470e0a03120bdcb511225031636686510bae30f412f817b0d9a175c375834d06960a541dc802e813b0d3c062809c8ca32afc48e8049121d164612580af0f6e1fd2210c49305b622c21bec4ef079d039e2108beb043213341be8dcb0206039a21dc78f0c421874567843b11e5009e2bc8c5c8003289c128802700022eea2c0ca3b0b22367a1f3c56f0ad21b041f3807f058a1602111c2230cd6291a317c06b1b550d8e2ba836288271dec3888a6103b213ba1e0c73f0826268a194c66f0ea618e44cb83c10e7e341419486c108262e6a316c24f0ed9189e59e84cc868b0d1461b44bd897611cc25e43b987720aba2fec65308ea077c5d440cd89ea03322fdc0e3001117d6228811e8b3b2ff41cf859d04fa11ea1e7cc57079d17ae2f68b0489cf11443ad84e68abf086400782de8233315c01e407984be23cc2af830a80ef046403c807713610886124888a820304041108512851f11442f286a6825f1734147855d0e92199457d8aa7025e207a23ec06b08f915fe50e803c8a3b15543328a0089cb14f461641bd8bda05a4133897f037912ae3ad83bc81fb0b3c2f680fc8943157c181444b8daa26ec2258d4288d715843b6446184ca340a15cc5d50ad21b4404582b9139a044451544558f662ac4184429d853a2cba1f2c11311410f3e23984770732333a012c77b09c200945f5893c855b131c156428d802a1b342f48afd073a0f3c16b83a908aa356a012c4e1004a1c4c14643dd961611da1e2c9ef08950f061a98351005e19ec31c83c5137210e41e0861e878b18e4360861d07830bcc38c43bd8da619cc58c8978867b28dc130c3b104c10bc63a38d0a855b1bd4416888513f50a2e36d83b10bb22a8c28e808d090d099e1f38d58848725042498109115105b60b6857e837717941ce845102620f4c0b3801480cf019c1f389d082f7081423b826708f104fe0178535090a1f2c2c1847708f21e1c0d5407585962fac3668d1307ca202c14588e902e60d6c0178cf90486077c15685f50d9a339459d81bb0d560f041e2884d08f1000e4c3826b00921b343828913121e245c59085ef123e12bc09f8003136a0b2c21f817b09761aec03a847308ee1ebc405884d0d4625141dd8b6d0cc5000e1358049121e17bc4c38917027e06c448a88e7164222e42e5800282f709ac024890f0bde04fc0d888e704921c143668b2115920aac48f86f1095e244c16b82cb087e2fac0bd880b05160ce40b9835b141600bc44081df0e1a0c34156cb03035611ac6fa84848517081423b84791622099e20c84fd01ca26b20bdc8e70492247c3788049121e09ac48c817b072906c61ce81b1197905ee48f86cd10fe22044fa8a0b103e0f7419c850312222c443d7413f8092243c590891f0e0a1b3456484af122609ac68982cd1a2e22e402988fb0bd6246403a813f10fe22044fa8679103e172c2818915135e15bc620413f84be2c8448f86f10d9a17bc1358705072a31bc1ce862508f221b421985c30afe1ecc19e813f035501d625d8d5d0d75000e4c38705095e245c48f800311f61bc445c8049121e09ac03a817b122a139418c828a82f71b342f1826680eb22e448b817b055a247c4c38705095e1b3448c8cdb15f6140c42884850fda01d2145c2ad156d07f62ba857300ba07f2112c1df1211029e08d8083014d067e3668761126501264c38048833b06740cf868b046e04b2062c757143101265908048813b1d5c25584ac8093117c02486cd08c2267a039c50713ea1fdc396822518d2128407c87fe8093244c039809d0bde247c22f80491222141c3a58705018a0ef42be896f18da0a2c17882928517141c229874b1122220440288e7122e2344423828a877b244c039809d12de17bc48f845f0092244438280c518da245c48a85550e96114c46883bd148222143db824911cd0ef62aa831911ce22e412482ad02a6206c1de409d8bba01cc22f809c80e7244c0398c0a8be32afc48e43d5830e0f522f5c25f0d9a17bc52c8d13002a133c50b888f0d1a204c238808d0d95170641a8588871309241c489a68b2b294c02f45818efe297a09bc1370335159e008835103be2e7c30f841109f915962b68aca84b7096c61d455f81c6042a012c4e10f6202f4012876a8ab32bbc36b83b10a562a22066c4f309de138468280cd0d3d017e1ce805f15c90f7e27984ef09c2075c4c542bb8576054c4fe83de8a331d1c5498de2893317242b343d180260b3c60984990a310ebe1d783d08a5f021c2f98701174a25d408d83ad005d139e2ec867504d234ea272c55502a60924156826f10461c943ee863307790b4e1698ac8899f1b3412f888f15062e8c40983ad135e023429a8029069a133a26ac82b09cd12ae1a78c1f0956044c267c10f18a5130e2978bea896b306457789dd0bb219dc4be43d9930a12d20e2c1c7038a0f62253cc39011a297a143c2d3050d) (ReplayFast.packedGroup 6 0x258c36a873905460aa43a382ab1891016e02d8dca825b1d1c1de41258daa2b4a086c10d12221bd448e410d80222474378891e81bf077c1a5819880f72384211867d005d019600e80211162259c032853b09d601ea032ca3112cd012e001862f158d01264b684190c5e319c5eb8bfd199900f60c786d900ca15a4533402b98821b6c12f802b1b9602fc017834b05460aa467d822f11e6000c13c82de8057097c0a08a57055100365e2809c8007000c2eb8a13001a23ec0158987138a014c55f891d0092243c5798987138a247c0068abf087e2472001cabf123a00ac00188d080571b34169804b122e00f40158910807b00f43388987001a23ec3668011123e27145078ac905560b1c47386a504a2246432d840d156900ae09d86cd141e125c0258abf164200aa01ec6510d9a283c512804b130e003447d80df11ce0acc0238abf1642247c4e289370d4a00ac4478b31007a292c67484790c7a081c09288930fd2043448b41258bde003447d8b8f1666140c32c8bdd1a29043612889a7117100ae00686a5126e261c4e2891f11f6239c12882b3005624442838917171e205c45c40df939e1b34507804b10f9011e5df8ca70752011c243409d872212fc251404b957e012a03ac609038a181a025c91d130e2c6c4e282d080771b140fe402b930e244a012c13903cd003600689150ca23054012800d157e24746ef86c9123e00ec0158b0f0ce2012c48c84cf1171012e0158916807700ec3668a0f11a100ee343891d0056000a006c6510d9a00ec006856d072e012c1438a430bc62fba025c03b072e11e4436856d0d9a185c627403b8d9a170c01d8613074d00ee01d8beb004a02745178dcb001e1a8c10c844313ca0e742f48abf19de012c381828d0c9a17aa025c45d066613f40da841b02d900ee01d8043074d00ee36685c2805700ac312803b0ad219443668525072e37ca01dc0250056377c2f8402b8096244436685d70dd6027403a803b05ae19440158a2d0f25012e04e803b0096175c03a86cd1601012e55f891d0bae28e4509891f12261f1c32c8792807728e4025891d007612bc16840758bbe194416a8025013a1a1c55e803b0dce024457789dd05961b140f780df0df237d422389bd08ee06ac2a1875c80771b342eb86750cfe1d5c334873707ee34ec34a86af087a06bc27d4025957e2474024890f021a0094366880b0076067c05c813e807704b4366880b021a009401d8023088e01d4092813f97d618546f941258d9a00ec011888f07260fa41d484c280eb010c447857707d20c0201dc12d0d9a202c01281d9007611cc23b813f0d8a2fac1ba8d3e80771b34012812d00760c9c0ec8021013a01d410d86c517d634fc4c683c706f213f424384810b1e102c2a186e880eb1b34012812d00760c9c0ec802110160bdc09280748077076418183070d8a2fac69f898d06f200ea096c10d004a184459d830716da00745cf81f2821b04340ec812d0d8a2fac0a1841b0046067e1c7886c8287186c4bb83e911c904b6012812d021a07641e7802502860c1408681d901e2008c20c8479021a1b3401281d909de050c4478a4b0fbd050e08686cd004a04b444781d90172010c0118adb0d9a0094096888f008611da086c025025a1b3408681250d8a2f545f54125911e2e34185410d804a04b4366810d024a04fe44780430615049609286c517d628d43114125821a00945cf812516da04b4530861d17fa3414362857700861f7a086c477021a049620e84110c3d04360128477173e008c1da802500461b145b5847700eb261c27e4025813a009417f86cd05fa223c03a8b8d008602e4086812516da187c09f83f51542104423d413f82e610e44e140758d9a202a012c6cd101601d4012809d0d9a04fc447857705f60d6c092862306ea0de41f7847310da11e468a848715ce2c8c29a854301361efa09fcbeb0d9a37cc0a18619061204fc3bd8d050e2a103c239413f97d61b346f981430c320c2403a8025027e280c1a88ba919762ba20a1c14306a60d44294802e8287050c3668df317d602740b9813f0c8e13bc0cf802f02222fd435186450f620bcc30f419f846206ac4ce861e827f02740b986cd17d601d40128987033e0d6c09f419f97d6027410c89ab1b960ccc08880c50e81050e04e835b024901d63668259111e0274405861715d6292c6e5811100ea04940a181d905e62d6a0a1c0d70c3e335c5fe41258a7227b203ac61901ae2ff4208840f08f5009604e801100560d84012823101ae2ff41f58cc6804b1b34405802b002202741b089ed024a12dc1f98df3135615c40cf86cd10160094008809d00e9049600886cd1016009404e84d719d220c46f981430ae2197c5d684a9145e133403ac07513310276366825f0ca202740158125111e204c5c68971144200ba092ca7b059a0b1c04e8abf04be194436686c70e06007458381250ade0e9c5c68205069610c2092c1250bde10ca092c09d157e24740088a7b0ca20b1c1668703003a0cdc037853f095e19c412f86cd0d8e11dc25d8395110e215c23c8381028a05043d481251bbe07ac5798553123e00ac17083c3060612041868209195a19541d1823b005e196410a86810a1a142c4bd87cf039618244aa894d118a172c536443394f61b3468b8a57052e2e9c242433794f60b1c1668651013a1c0c00e8b071a2e)) (q (ReplayFast.packedGroup 6 0x114c3f88a4084671764040403b8ad200ea01ec5d904ae090436c82a5054233c411981110ad215cc37c802f11860a041a58a99007a193c42242418db215d40ca8a66807b0b0c200803d1532332c0118657065a0902157c13f05b60ec444f8d6d092637bc08989130a7a06360c682ae85fb31c411a80c8857b23440f3819f176a0af4297889e85f7047414a854885f31b8c5f941b58bda06d2119c2970465088e2b6822285ef125c27e42f3892e14d216fc49709fd002624b80088017125c00542dd892e13da16bc49707f10b5624b83f485a7125c1fd40cb892e032a168c4b712210b362588910859712cc48842c7971a244205dc0bb12210ade26f89108567138c48840b7816e244205ec0bd1221030e06189108563138448842a98a56244214fc51b12210a7628b891085371454488429589ba2442146c4db12210a2626c8910850f135c488427987e2244213bc527122109c61f9891084db0fac48842658e0a04345b2425d8e0a043438642558de609b203ac6ff00e9029616780a484871b6c2e942218562088211dc58d0525011e02a8046836b06d422e42398ab22fc211bc75f0c1d05064648140818f179c063423385360a72118c6d9068108be2038270845b105c466422980421d42111cbbf07cd086613283d4842b17641d742098bc20972059c2c3016506160148184840b15a441742038baa23fa0ffc2c312fd07f637f822c83e727040a041bd859e06f20f5c4f310e5033613280cc80a3190c02841478ade051a0c4c575031104ae36b83b6812f025c09541bf90d204aa053c013014e063c00981be83cf067c5da88d1057a042444f41bf8bc206fc44641df897224420e2c753095a112a0c5c087185a25cc29e818b053e071411882390d8a30e41bc86228397017c1ce8706838b1b6c04382c9054906ce2b6856f011906be37e872c80b7133402d40038006157a0d6c0030a31067e0018d848337000c6c8419980060e320cbc003158d06460018de282f7000c5d8416d80060b720a1c0030ec5050600189628257000c4a7412582b6324a085c003021206b2008c881002224445f68b39120204ac46b40f18dbe012e2e48a6e806f000c02580371235012e31c89970ea6310c0258639065219bc00880f1065e082410183c516de15dc5478cea809718e43a983290cde29a438c8bc90f160f042088cc2806f000c092810b002217dc08680370282245448e8de30d76012c1358a83122e17240a1866f08ea17f45d4830d01be2ed44104143800617242aa801112221c8c4738aff0492208450a86df06360c64318887110ee21bc3b387891036213c3f2885d0a1205f45a58a45085a2d7c335404b828204940858915006e19bc02588d102860d3c06489c88287000c008810d123a378c35d85c911a209640a18a15027221ec246890f00930124609414391a21894013848d0926243c44f81190ace1b920a0c125122500de0858125006e012e5418916806f000c00889130d7623ec6f1891d122a043448885c90096239c36a814308b611644c181410dbe208450a8877061a2fb418b8315168a18c4427888f0ece292c406876505020b0c01b88b8828717242aa88fb0022244439185f702821b7c4108a1510e221dc4378317062a18c4402881b109e1ed43b3825505ce21743b284a506da0f6c11141418b420aac473891313921b540438973185a04241d48ba90322129a025c003122a17242aa88fb1bc6244c086801105120944369804b103621c42468da10dbe0504487404b800604346f189150b920a2448986bb123a260c249889f028220841868bed1662015460983d100960ccc0b7414180060a246c283d10b8904e600182b7123504963ad8684821719bc2b586d3021604943a2813905f62b6209cc6d30cde04943a28b790c6e15ac0858b750bca1662092c6370cde15ac30d80110a622a842f281a4821718dc24740e384be37fc10240799bbe05ea016c143069e097c36a8011021600a401682a9032208bc0cb830306162a7c071800a805b042c0928747005a050c1a7825f0022043403c822f0466076c63984750556023456280871882147c1bb813f097a27046ef8395081222143bb8140824b00a4016834f04be00440928b9d046601e2085c25f00220d3c09c810b0daa0a540b6413d961e048443888530c1223144a6883d11b9042e2de810b094104e609e8ba900061b540ac8de304be0d3c15182c90552063c15581430022244423a867b0272377c0bd88850eee04fc0a0c6df10d21724121413992a204e44ac413f8006246a09ec25f069e1b5415480110282066409e813f0616043c23a868f0959066636a825f069e0aa40cd8675175211d20a0c6d504be0d3c15486c70282066c2d985730b721d3423a802f086a275435541438286097c1a786d5055206645a98653045e2da40f28021003a07fc12f834f0daa0aa40cf81b3018e15b41eb802f0cf611d421a86aa8333097c1a786d502860aa40cc813d045e0be42de419984be0d3c18586d50286276c0a1819901c6294c36a825f069e0a8c1548191046e08a40d785e50d56167c1dd8dc6835f09dc26a419f8daa066c33a836708ea10f45cb802e83331b5412f8b7d0daa276a0a1c143011a15b4620410b8b7a079400e810a82db35a409f414384be15bc56c413f860617ec185413b8702314209cc0030cb2) (ReplayFast.packedGroup 6 0x3609f8053001a017e4f18add0c9213bc106840280a7003411b804b0c9201a41ce805f08060ca40e6805303e901a6006864900962b9402f84030d8a0e9c0f5829910561152032c24d0c5901561f68c40801b003409f404d87ba264a006c915001a0224026400d809a00dc0328917009608dc0f3804d11a2015413185c90dbe21c442087dd02aa21dc42788fb0dc6155440d83571572214c3f9887911ce244c48c80c90b561d4c549830d00d2141432e81fd0c520032034c45b17ca0cea032c04d0da21d4c50c8675147e16ec19e40559a02013648f813f00aa012c11b81e7009a019448a88fb1226014c03488930eee1b7c24985c9012901a648986fb171e04244e440658a0e244a026c04b046e079c02a82b1054a11dc02680650d6e1bf431c8a83119e240c38f8905061a1262032c069009608dc0f3805500ca224c3bb86df122a23ec48984930b92014c04ac89f05b6245a032c1c90a060ac4239838f08ee0a943968b8f06721b6c5d1809500ca204c23f8cfb000501a61588473071e11dc02a82a503d6012c16580ab196e1ecc0218969016e30b42bc81d70f8a098c3528b6f061a196447d86fd09f22cca032c23d187209c41ae4055923e04fc025823703ce07ac682828100aa224c3bb86df0926171c03482390aea0b5c2b8806480d3012c11b81e70dbe171c090806901e2229a034c069019a039a032c23913ba2bbc2b985750d8a044c2668583101d015602a82810a0e07ac68286fb0096283439483390cb20514209806900c905160f58d0500960a5c12f8c41060605141be801d05ae15ec1538b0685af29fc4ee429783d60a4c25a89dd0f2615cc2c18758850308dc489405580960ac4140806908e6015423b406990e611dc68280690f890a0615886390e3e032c68240d59026035436341038aee0fa430d40cb84da0b44046c351018633e2037c7550e61019623b87b300ca03b4193806f06f901963d88ac1003a0df202ac7b303a1012e17883af00ca14b4025806b00aa0d5c14b84ef09e61c4423c838f0a521b9416a8cf680ab012c02a806500d60a142328297056213bc27a84f302be11e41bc838f099a372c17f80cb0906040c50f404b852e0194025852d0e220eca025c297065613bc0468065052e14b438883df001e15dc02586d3008e2b62025c065052e0cac15884eb027e0a040e28391037e012c35286df10de27d44898a0d1b490a5e1db80659a9e0192046c3bb0d86011a032c13f00ca01ac232805508ae18bc62d83ff070a052404682b109de057c23c8381071e0a5c26689dd1226247c6798b0f141a36a448a429786722684352408d98260196032845707fe0a5c15884ef08f20e3c5df82850776057c36d808d1b8e12146e583ad021e0bca14bc06508ed07461688bbd05950196140813f07b20ffc03681eb004607443ba83c1038a048443789f50db6095c15887050d8e0a5c1da806483a30f641ff83c1056204fc14081d11b4e07141da88930eee1b7c100c04b037d07465488471056201b40f5802304b2033410081d1032e003c2f983a90792112416b802f06fe0c7c61a43c180da1f121dac3b512250de612c8b6b03b208a410e817300160b541bc437b86a6002a14bc6db04ae13d415880cd0402003c13f837b0902121c5cb829700162b421ddc28502be0a140b2819a876f2bc43d843b58a0e08ea1d9c3df056213d4015c2570db6223c5258ba3011a0eb40158dcb05fe12121d7c1eb0f150e5e4478a4b05090e4631c83df0a5a1c5427782590426065c100819a850307ac140437999f233aa140c13f06f2095c155878b08ca0a0413f806d0046059415f438d8afe008a1bcc13917ae21ec09f43778df6141c4fb437595de3544344853286db19f43a98a910d510d761c7842e859b1c5c38d8211059a0d74165436784f20b320dcc5f303710d7e36285790aee20ea1adc4c50fd50d4605e834f0faa0b1a1a7c2710aee186a1a0c01719410cde28485630ed90cce30d83b504da008a0abc5850b16156c0fb8156865f004c2f683d2865b09e414e82cc860f05a41618dbc85db1b6c2f68307090e06cc59f808c81d330b443580e90a950bae1628cb084a7094c62c429f8042007416f41f985120a5401141c781860a7c16540af86f21112056c1f909e202b428786290f221ee2056c2ed05d602bc05685f9038e1d9c397850f0f21000e61c80031c110ca638f869108f5016e4b68397177e25b4609841905ee374c072816300b50c66140828502d205b20f6c1ed133d0c1e2b78b1c8603179c0b48a6b0b02167a169c2c71b95076e1ce847316ee21b419583cb00420bda0a3c06b15b2160423c403995ae159436983570e6a2ea429882d30072076c0a3403999fe017420a8dcb0172008c6448692803f29dc658803905de007c3e042ef8c4e1212154c6d319a6185a13bc45d133d009606b81ab004907261548277005d0536119899e8193155c0e4814d02fa1e5a04ec6db01920bf41af8b27190900364028853013a127424d800c813b20143f982ef0bfe072404e42ff821e032a152c47705fe0a9423942ff859a294416842a5977a2c3470282ca838b1b7425a400d8c1a127c0e48459001901fe3ad8a5c807715d42b98257058a01fc68f803a81131d4c04481c4837706ec4db8594837706ec098864d0805023e5d4808f011a2ba41d9802e8543)))) (q (q (ReplayFast.packedGroup 6 0x9c031817b00f6247c07385c90dbe21bc4fa88710a6e117c071828711a2005c12a88fb1232071c05e82cb05a2140c14e82710e5a00bc5f5822481c7039c2e486df10de27d443b884f0aaa19944388841110201e43f2853708be00d446888fb04aa1f8448c8a0101ea144452a8cf9187e239c06f80f680f7001448b407981ce18cc38581f70b0d00d607385c913ae21bc4fa8877109e21c43a48035062e2cda01ac0e711021d245fb85c90aaa19943938a01179a2b82013c00d02f6247c08988d1006a0014090887119e621bc3f289f510ee213c3bc8063122e22e4073800d0e4e02344408603002e21040a98ac30c0a18941c088fb00f602b44c780f514aa1f5c67c88e7047e009c36d81a701ee05d41a580e308f100d60068113000a14dc031845f006a05ec6ef8b0f19e6048441e887104aa231201ac0e71bbe001467988e311b623744598cab0e92275c4f989f7027a21c4437817902ee2104440885313ea33b40a88b57138e2be417182e8800b00340028191157600340bd8005800a00dc00680e7000a0d5c01a895100f224fc2608ddf142a171c0934035806a0dd4002407981fe001201ac005030201e42e78675006a22fa03cc1810226001436f887111020d5c01b80788303139c002c00502aa2454006800511a203a40a18181030612d41198553107a0dbc48941838c4a377c2b8866d0bb2187420286a9044e091a0c0c00501d205720bfc2b301550576006823303e503062b8866d0c3a176422881090d56030464e41558bb612d457783b113ba07bc0c681c8810310844a44005800a020436f85c7055d05160068a8304722bbc4ee81ef0df211dc23c8a2d05e6106422482f70f321aaa040c08110e22204031814181ce2a0c25a89dd072a1be43c14081801a00142ed8063008a02040f940458bb61144557818902ba011204ac4b5012a2772002c0051229049e04081be800b247c4688063024e050400285cf117100d62498793113100162d0845f1172039c50a84c90dbe21c442084c71102180c3c488090f1a1f643e18767131e21bc3f289f510ee1de440287dd02a620f400282170d7220d452a8a5b12f600d4287842913ed0506006812702822a0c5524127824e044a002c153042e08fc0d38183000a156c1c38588826f176442c41279506377a084c4510bb21a9a037c0e708a601ba056c0e70a39018e09f817100c604fa02bc0e70636134c02b8006811b039c3338c0480f7039c06787e106362db414d8821011a02b2031c90f001a018c01b81131bbe0d5c262845109122c3c229875b11a2124428f83bd1502153c14f8a8d02122cac08d83a11bae01ea084c0e71156042444e40bd817a2db4046406380c62452034c29b08a215245c882ca80c7122403185c9122d018e006848911a235bc08982bd00c6256c2aa817b01ce1b7c43888411102005c23382910c06200448687671812206c124824f11f2209c034871d0b11018e07382bd09121d244eb887110ee21bc4408467109e27d43f286031002018c48b85550e4e2e2c332878d14021f0c52a8181164a0e8c40888b88227003448e410d88d21612084c3130b2624a207fc75b0cea00dc2ec845104d21abc35382d904162a342a3406381ce1d242e7815300c621c442088810fba119c301880111a609cc3b388270b8103c614d8484814f0b2405340e985362bba073c00d0219033624888988193165c192859e81770bf409b8c708157072405540b78dba2d82056c4bb059502ae1b382cb018600ba04ac6f908ed01be55c846b10350036006813e80b308cc020400d801a05c40378059027d01f603e82fd0391016602c800d02e101f636d8c71010e05d4625848a80eb30b44cf4059827e025402c8bb70c7201d43af80ab092201f45ec8915122e23ec46882bd113e15542e4824b031622e40a980ad08a60be423640ad851a0a6c074872080fb01f404a40ab801a243a02cc6390ebe016204ac91f00ea1d7c00680950c9202ac4878491113e11442f2828f010e1ac430085510a4502ae2e8875f0c9202da04ac075001a025458780bb17b2243c48c8915122e23ec22985c9176e23445e1884b153a12441b8889e812b0a2c03a40598e2e01641464075827e01d405d8059012a247a02ccbb70c721d7c5ec856b13d61c5c02c8b29015606da04ac09501761bec03a8bb7033e18e43af800d121e2454473891711a2114c2aa824910361f9c2288bd90d4a269c45c85f31446198c0db853d1501025603a807d8c7219b42b8861d00b31d7c621805907c101d648f88e70192025424480bb17b21634352875f001a243c48c88fb122e114c5db832304a20ad432d855d10ce01f4468830d0d7e1edc19888910fb6309c2c8826f024e1f4c42a817f015a01d2064c8e709122c3c05d8bd90b1a1a940068bb7033e098c4878919122a23ec468891708a6164c32d85c9066220fc3ed8c9b0c5626440bf8c270a1e14443c240bb8ebe0a3414d82cc816f15a421384ca8157083456f86210ff20b5204acbb7033d022614d8c2c80d3097c58f834b09c9017e36d829b188206cc242404d889a0e6c026405385361202026c26d083d01161d880450a7a2bba025c0bb0595003600687470096014c4688237027e079c0d6805f122a1b4c04480ff11ce2ea4576823504560ce41308917071201341b685f31171014e00682370331) (q (ReplayFast.packedGroup 6 0x4fa008c6750eb6114415c826914b9001e22885f500f627a2002c0071576001400380110ad2274a008c05f03e6017c008899e81271304491401180be001c1ab800500220054042c5e5074e0e7422e80ef07a6113c106401180be00140038037002200142f381b080231b4c0278357005a004443886df04ee171c1d38cbd0a5203bc362856d0ade06cc6a1820d054606d4001405f82e2072c002403f81f2003624680e2800f001c0f6800d0a422bba019c34d165900360498004800f04fc019800700be07b400284510bca06ec01f88a5015e003201fc11303da00140dd85e508a200cc0bd80a100bd00360dd85e508a21484014811b010a225c2a48483001a031401f821d077e20ac0d2859b0ade0792057c521023602140098549001a00fa050c521036e243c248889f023602142a48483001a00fc00983bf117203242e680578c4a07aa01fca8b13360282019c91f11a207b400280c3122e044c00281ed00be00cc0dd8007121e00fc4f889d6807f05ec170887110ee21bc440884f13ea32cc45c8625025e24642b580c719f229ca019c1bb0bca11442978811075a00bc019891702f6044c48784531232239c2ae824900ae05e40bb80e711261fb410f83a4806718dc3314007827e07b400281bb015e12ec02f800712b6037c471890d0b6a24bc189817b01a2085c0a4855d018e2582003c11303da02bc25d805f000e234200bc74913ae07ac0e4887710de0c5c42789f510c62aca003c749000a06ec29b88fb0496005c1898ad501a2001c448888511120524063823b0a2200fc2878917002e22443a4886300661e5201fc491121d00ce40e87a50626092c0198495007e085c2b0821a818f179421240af91a207b40578005018706ec6b840af923e00140f6817b0376017c47d824b02262fb40578553042e243a057c1ed00be00140bd88fb049606ec5f6801710e222444eb80af0a06054448b890f0b46085a057c5e508a2152408e8a53015e1b6c17781610a9a008a057c17b047d017e0f680e9027e247c4688917022600140f68235015e031c487805f13ae12442e685e508a20a6c44f88b905f62044009832f075a0ea45458b0d0046077c0b380c3058e00bc2b7818480bf07b40028235015e031c487817b00be21bc4fa81ad10e222040d387e510ee213c47389191b4609240fa84d10b5e29242d3817d0ecd031e05781ed000a18dc05e856b02f60a6c16581df09760a540fc8271066607645f5865908760c2c186833913fe044a057c91f027e044c468817b03da0a6c11a80d5015e08dc06686de815f03540f6817b046a14dc00282390dbe031c00b8891047602bc00b88910fce092c0bd86a5047a23c40c081e703ae144a057c29b0a5e1b6c0348053090a0a2414a80af191a077a063c29b11fa031c24886c10ada15bc6c3889c81ab05ec0f6829b046a08e436f80d5019b23ec48b82250b9a22d445d8c2d019903560bd823504721b7c002856b03da0a6c06380d5047f245c11ec22511cd035622885e50c6e198c2b586db05da21ac67c80d4818f114447e84910a9a227417d80c6847321c400b88fa846f21c443b886f002e213c4fa8905116e04bc483423583da06ec002421f83ea075c33087910a1e05420f6c005043e07b40028d4b043f04fc10f817082fb30240be85b08457123407c421f827e247c4898199000a087c36f85c709260e7413a889e843f066443789f517f2087a113c25f0db631042e1856d0366000c169421f873a17941d3827519a221b410f84850a0606b20d7c2b30045055628881ae800b001409f4145828a0552112c0170fce0d042d28c76812b12ec04a40e781ce0d6a110c0e704a5086e0738336801b003414f405b801a016a10bc0e70541083600682f683fb003416f41f7801a0b720f9c00d03e500b6006802c818b0034062400181ce00020fac0e7044104be073812e816b039c05a41ef81ce10220f5c0e71429079e073888a83af039c52a41cf81ce19920e6c0e7157107260738820836f003444a400781ce001a0d6c0e70525069e0738800833f00345c1419181ce27da0c6c00d1709062e006884482f700340bd418981ce23aa0c1c00d0f3106060738a2682f3039c3db417781ce1afa0bac0e71035054e0738b8e82a3039c394414b81ce1caa0a1c0e7094904f6073872c824f00340a14105801a23da07fc00d115d03e6006892c81ef00344ac40e3801a251a06fc00d12cd025e0068500811b003419a4073801a195a032c00d12a1018e073870a804f00344854005800a245200dc00d12a224fc04b8b50800b001448b801b004e013e00681908037003400d80370b9223441ab802700c6117c36f8871123a22046ef8b5104aa250a00dc005122e009c031891f11a20034257891d009e117c00d404f8b921b7c438888104ca244a00dc91301ce00342e486df10e222042aa884100f21c9c00d88190f1a1f443c487a110de1f944fa8877109e02b452a8767002e023433288050fba14344fb872d103e246447d88e70cb20ce407c81cf187e097c02780e301ee22e405e80df060a086c06280aa809f039c006801711f6239c12f881b00e6019405e83650fbe013a07bc0e708b213041f184a281c71af415d80e31931032e15b863b019501ce07384c100e5038e0a9814b0c0a0e2c1b58764804f2aec013407b820a281a013c00d0226) (ReplayFast.packedGroup 6 0x176002825710d6210c03b827f011a09140dc81870251016602c80050002027415f40598216001412b8a3300930124002404d892203e2008c30d0e92286a006c5e5167d000600089210022000402680f909120032026c011000205740268045800a17642288aaf177e071402282330122066a023c4c50125004600280010bb2011c2288059006e19d43ad84e7002209a408486af04120b6403f820b06b2041c546854a80b300140008059008208cc0004059800a01640238451000217646a58aaf177e01740348071030601d400a816d026e0e6434e807280eb001403a820f0422316a03ac005199211f401140718002011c02c805d00d2352c6ef85d90d4a0b94029c00508a217645578bbf02f601bc3558659145a046c03a80710976014a038c00502f6009c2a4815f0a0601c462d4075800a046c0bd8cc908fa15240118503021e03cc038c30d1436247a037c00500d611442ec8aaf177e081c6954069800a210c5b680c080bb0004022804680b300140238001009a0104002800104ae1b640bd804708a2176401d82c504620904014811b0352020c19c8b270146152402e84bb0756080c30588831bbe1964029c8bd123d0136002803d04ae1b6422885d9009a005409b8769042a014c6648471040e2e1c36385b70d55014e00282570db211442ec80270aea06540c981a107ca15240458802807b00140c782c3007901360028d4b04ae1764053804c808f000402380590009011e0028053008e00044e9823306ea05b41024047808e05340004047800a00046a5805303321b5c57781c5028208cc02380910a0621fc0cd89f502a60202029ca710001013603582c5048220e2009c005059e1d6c22885f31022004c35a83d306e6070416c8aad150d000608980530002001c029804d0bca01a44cf40679abe001202dc3550009014e002804d000217940de8053037611443ad83570a3e2124504822d01d607f2029c04d000a00041ab805b02e1001e28f875b000d01360008037157600140008357009a33cc02985c912821234249892707a222a2029c005127e12340df83d1124901360278ddf03d6012e2608912802f179c03340018226247c48b80170d4a012c0bd8001009a001447d88e7121e09442298989149a22e45328918809b005c352817b000223ec4738251131222e42f38068802f245c0258001009a014c00b4067800a095c0b482c314f21dfc0ff810b01da019c60386c1060e30bc2df886b00cb154451b4017800a23ec48c890f036e005c2e688b9037a35ba029c0050002036c026804b02f6246445c865b0b9a0ddc0dd8912809b0014025817b000215f42fb8a65009a23ec48788b9036e114c2e681c903d6275c18a831710e221bc3bb863513ea0ab407d80af10c602c4173806f0f2901365fc8000809700140bd800100a601c4025895b121a24bc02688f90d4a09444c488cb092203f4458404d925e0224709404b922e025c038853700a6012c03a85cd0002001448788b9092203f444f404b800a01c414d80970d4a014c0bd80010ad618dc532804b11261fa43bb806513ae171c2e6849100a21144026889905f6008a025c29b0a6e1cec0a981810cb2199c1a7861d0c36144c136827901ea00bc0ee81d303f2012c011409780e2014c04b89270112272a04bc0710a6e000401f80750b9a001436d80f1036602cc45c407582f6275c43b886f109e27d411d89190aba2a6c55381cf020101c60298d6500a6245c03880970b9a01d43ce409780a601c44eb886f0fca01d4489848d00c901d6002800101fa267a038c91700a6000401f80750b8e173445c800502d229e43bf81bd033e167c0c580ed00e2025c0e84075800200fc029817b13ae21bc4fa823b0a0601d2029c00100a601e62e3806880a705ec029403f8ad600fa034c2c10009019649381e90d2d017e2f2839b0a9a113c0d28553079a0e8c54e81350b59015e002845d083a076a029c035000100fe54a8004806b00141ce845d074e031421584bb00ad009e08c8004800305ec48a891f122e00d401388fb0b92275c438887710de220442789f50fca2fdc000805f007e239a013c03500d203dc01380df00ca031c07c81050aaa172429b82510dbe21c4437817508a600fe19f825113ea1f945c081e70302062428940358226245448f891702f600fc29b85c90dbe21c439388fb006a01e46ef80350a6e172436f88710e4e01e431286db10d6014c0788cf9137d01f63128ddf19f21ab203cc5c90dbe21c44208555110201e443781eb00c633b418b80dd07061d9c2318220807f01a401f819900d202b46798121122e245448f800510ee213c47d803500fa267a056c10b00d301a40894077800a05940ad8cc907190006057803501f623bc4638251067e31dc00081cd00ed01a647d8069123e245c01a891480d302b40028287182601a2056c0bb015a031e0cc80f7004e037c03280e3020a06342e486df10e221bc4fa87e50296228c2498000815b23ec00280bb0332245c48a891f1466239c2e48c1304a212ec05683170391031615b8872815b1b7c438888117ee21bc3f289f510ee213c02f80ad031223b205dc0c51466001405d8828818b00141e88a32818709ac002404d8512190402640af86860552050c07b03b207e203dc1c7065a00ba002c13f057a001202fc881029e228c0564005800a))) (q (q (ReplayFast.packedGroup 6 0x646ef8003002200f409c809503d50066000800300de2692001c00300321d1c1de80008033000c1ab80190022000401b8ddf005a226c0f7803b0956011a01dc003006e377c00c8011000200b444d812110e22204031830d10820d5c587806f0102052401285870b06281c00d4003803a000c5878ddf0032004415f817b00762452025c0111c29000e001801c80570044452402780220c42001c001003201bc02d800301262db4015819d00c212ec23b80270af20ee40f0886100ce2b3a015c0110db6204c01540038002016c00c80030096018600c801102da05ec15f800100de07bc0e48625061a02a43c78acf070a0202001c00100b6004403786db1026038444780031b9602e4015405b80de032c05e807f0356023c05581d9035d006600c801d802235c200cc01d0002006401b812d0022000401681390da60d5c0f584c102b2244a00cc17b003a004400c8b0f122a016c09c803a80b700e436d800100de247c48c89170116212c4488a9b0c7e2a9a01dc1eb0dbe12ec438813b08e5006600e81a30022000400980191b4204e443888411102018c48a81eb0992131c25d830f0165007600e8ddf006e05ea00ecddf006e377c00e80110002004c09c401f999201a200ec01d122e00046ef80890002377c00986df10de27d443b884f10e21894008806f123e227c48a88e701f618cc2aa801f1402033c264802303920c3424989131a5601dc03a800100de019405686c108760784007839307d2040c555837e803f14441a3813c802701bc01c801318821b6c070857701520a8c04e82f4803b377c000801100de018404480cb017a01fc011830500da0acc091401980de022406580bd00fe008c0d5817e8023000400884ab0032038c000806f00760044057822a8033000400884ab00762484000803b002201bc0578019003e0074246805a800b02dc00240b38186055a012c025000902c61808004805700ac00240af828e0012056c397000902a61af8004814f0c6400240a5824a0012051ca65000902862ce8004813b292c002409b81b6001204cc369000901460288004812f0814002400f801e0012049c843000901060208004811f035c002408d82660012045c349000902261098004810f2ffc00240838dc20012040c197000901fe5fe800480fb3004002407b95a20012036c06d000901d613f800480e30a14002406f84b20012035c3210009019e13e800480cb09ec002405d82d60012029c163000901260b4800480730b0c002401f800a00441ab8001007609640a38047009e00dc016801910f607ac0e48625061a00140008259007600640088037005a0aa41ab814703ee15941de86d30bca007c01c809b04b6133201dc001002212ac0898233002200dc6ef804f000200b40b8800500d6000412c804908ee21ec25d81ee802300440894019800a0b3c0b4826700cd004648f8005003200440de82331409007645d85cd124d0066002817b002206f4000801d10f600ec0e58233121e1b7c0618871110232cc52081fb08a61314412886f13ea20143bb800105c2239c48b8053016a0d1407d80190a2225ec3fd831c807700ec0008011000a11442f2829b05f602a4360854d197e008a02dc8bf0b9a250201dc011039605c200ec005044615341754011822600440bd803b00b6007448f823310f633cc09081b710e221bc3bb81ef13ea245443d81c9100a20943188053818607ec00082e1121e245c47387fd08a60d1407d80b501b2034c288846f028608bc4bd401d800a004402d803b003a01ac02e800500d6004400e8451000209642ec806f155e019466484e9170e1b8406086ab0d62057c6ef8a2d0a8a150c02980bf193e0ce408b40659826001202ec00510f605ec0008259024221c444084770976332427684e911820c840ec8303159e0874184817316b2002c16a405b803a000400282c504b231c436d83fd010e00cc032403b803a00440bd803b0002016c119800510f6000412c8cf3024221c4420888100ba0974460830d017a06ac05080d680bb001412c84bb00e202f402e4071922a377c587810d121d00ee044801d923e00440bd807502e200ec119887b000204844388881000a01ac23b896d09760e644608bfd041a1b8400e80e5158205ba01dc005000201ec03e85d90db200ec038407d808e0014162800104b20ff412183391bbe26cc6fe88bc80f70014162877d000101d6000805b02e101c6118834d0351016e002806b182611e415982b7071e008c370815f058e08a2008c0050002096402d801080c3001412c8213017a07e402ec2d100f609b408a405b813201d2009c00502b60862008c05d0009001e003899e800300040098139057e0aac00880050daa095c2948d43181e34cc04782a280270004009805b0021004e002801305060004155807100fa05c2009c0110002004c02dc05b10f5004e0028011002601761e8817080af015c062405980c20012008c0590d4a247c000805d10f604e4089801100fb04e443d8075800a20442f980a48023001404c828300d6304c4b686c3177e34ac1b98481048a10dc28185210a86150403e801080bb05c4002800102720f4443d40598002016402e82bf000a1b6c17e80870a7a1212038c00504ae088c033405d800a01645088d7100b20004155805c80d3001408c8843030e056c01882450371) (ReplayFast.packedGroup 4 0xf2400740038022001407f804d000200340018019001601fc03580030262015a002c011000a001c0068001000a00b40018019001601fc325801509d2056436080a0802b004409c804f0029002e0008003000a00b4008816d006a0d5c03780a7010201b4029800b004a0dec021400b86ae01bc181830503ca010c014800a802b000c000830d00fe07241cf8c64801b0014000806f000615ac56c40058022003407f804d000606ec002800d800600343a481990376012a006c015001a000c00882bf002e04e200ac00d000600440008019057d00360018011011a003422f801c801b000c0088001001a243c00c801b002a05b401a8131010900d6010805d00f9006e01a8002803301242f380b10386294c0368082801b003436f8877109e000c0008019124e24bc0f18d93032216a428183a300a90066001801101360054000822703760212006c6df10ee213c0088003014600542b58637000200fc0b68bf9124e24bc2f2805f001a014403f80990045000e0018112800b00440f940038022000c020800506ae000c008800100de00dc33a81f11bbe00b40278da1027221c40f5884111021304031801b12860c340458c2302da05241b185db00e204ac007400582f6000c00880410032377c008803b057e07ac25d8003000201bc00284768077)) (q (ReplayFast.packedGroup 3 0x171c0088145012209140024001803a000403c80028003000400180270b9200aa000c00319e6171c008800100de001c006875b08a228a458b807f05b2047c2a7835317220c12003c007000633cc2e38001001600342288093079200c403b80210106003c00081d500d60044037869f159e08742c180a500121b04078400d80060044100400b8006171c000806f00721b6c0198087003e20cc0178127089232b422086a7083601ca003c00319e60004044806f002600142bc880b03c2029404f8acf00fe0e642088472800b000c2e3800100de0f3c002807f0046039443681ab00f60e3c1b0811100b100161cc844f08f2) (ReplayFast.packedGroup 1 0x9f8001002201040018011000200140b680970969001653880008007000c00080110119000e0008375000200440208001007a0114000803d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448111 : (runProg 6 (evenMask 217) (s2448111,get4 s2448111 0) p2448111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h96 h100 h105 h107 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2448111 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3611,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1089 70),(R u6 Z1914 6),Z2712⟩,⟨⟨(R u107 Z504 107),Z3874,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1318 u122 122),(R (R u107 (R Z2217 u105 105) 107) u108 108),Z2845⟩,⟨⟨(R u7 Z706 7),Z4082,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1471,Z2381,(R u57 Z3123 57)⟩,⟨(R Z919 u3 3),Z1693,Z2548,Z3353⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3701,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),(R u7 Z1962 7),(R Z2751 u125 125)⟩,⟨⟨(R Z575 u108 108),Z4021,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1370,Z2299,(R u120 Z2902 120)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4114,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1512,(R u107 Z2415 107),(R Z3210 u122 122)⟩,⟨(R Z950 u67 67),(R Z1744 u66 66),Z2594,Z3415⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3776,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 Z1193 120),(R u71 Z2004 71),Z2785⟩,⟨⟨Z619,Z4041,Z619,Z619⟩,(R Z1400 u32 32),Z2332,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z834 65),Z4141,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1549,Z2463,(R Z3260 u125 125)⟩,⟨Z1003,(R u100 Z1832 100),Z2644,Z3501⟩⟩,⟨⟨⟨Z453,Z3825,Z453,Z453⟩,(R u121 Z1257 121),(R u44 Z2121 44),Z2820⟩,⟨⟨(R u70 Z664 70),Z4061,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2361,Z3083⟩,⟨⟨Z878,Z4161,Z878,Z878⟩,(R Z1585 u96 96),(R u57 Z2503 57),(R u120 Z3307 120)⟩,⟨Z1048,(R Z1874 u5 5),(R u100 Z2683 100),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),(R u6 Z1925 6),Z2722⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,Z1322,(R (R u107 Z2221 107) u108 108),Z2850⟩,⟨⟨(R u71 Z721 71),Z4087,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),Z2386,(R Z3179 u58 58)⟩,⟨Z928,(R (R Z1716 u2 2) u36 36),(R Z2565 u58 58),Z3375⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3733,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),(R u7 Z1974 7),Z2759⟩,⟨⟨(R Z579 u108 108),Z4026,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1374,Z2304,(R u120 Z2907 120)⟩,⟨⟨(R u1 Z798 1),Z4118,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,(R u107 Z2420 107),(R Z3232 u59 59)⟩,⟨Z976,(R u107 (R u100 Z1774 100) 107),(R Z2615 u59 59),Z3443⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3784,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1220 57),(R u120 (R u100 Z2043 100) 120),(R u120 Z2790 120)⟩,⟨⟨(R Z628 u69 69),Z4046,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1409,Z2339,(R u121 Z3026 121)⟩,⟨⟨Z845,Z4146,Z845,Z845⟩,(R Z1555 u32 32),(R Z2483 u108 108),Z3265⟩,⟨Z1022,(R (R u100 Z1846 100) u108 108),Z2649,Z3512⟩⟩,⟨⟨⟨Z460,Z3837,Z460,Z460⟩,Z1263,(R u44 Z2128 44),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z673 70),Z4066,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1439,Z2366,(R (R Z3101 u108 108) u122 122)⟩,⟨Z886,(R u1 Z1647 1),(R u121 Z2516 121),Z3319⟩,⟨(R Z1055 u69 69),Z1884,(R u100 Z2687 100),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3645,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u70 Z1103 70),(R u70 Z1940 70),Z2730⟩,⟨⟨(R Z521 u67 67),Z3882,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1347 u59 59),(R u44 Z2239 44),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z729 71),(R (R Z4093 u32 32) u96 96),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,Z2398,Z3198⟩,⟨Z935,(R u100 Z1722 100),Z2577,Z3382⟩⟩,⟨⟨⟨Z368,Z3756,Z368,Z368⟩,(R u71 Z1150 71),Z1979,Z2770⟩,⟨⟨Z599,Z4031,Z599,Z599⟩,Z1379,(R (R Z2323 u105 105) u125 125),(R u120 Z2911 120)⟩,⟨⟨(R u1 Z808 1),Z4132,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1529 u96 96),(R u107 Z2425 107),Z3243⟩,⟨Z985,(R u107 (R u100 Z1780 100) 107),(R Z2620 u59 59),Z3470⟩⟩,⟨⟨⟨Z431,Z3792,Z431,Z431⟩,(R u57 Z1229 57),(R u120 (R u100 Z2054 100) 120),(R u120 Z2794 120)⟩,⟨⟨(R u6 Z638 6),(R (R Z4050 u32 32) u96 96),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,Z2346,(R u121 Z3036 121)⟩,⟨⟨Z858,Z4151,Z858,Z858⟩,Z1575,(R Z2487 u108 108),Z3291⟩,⟨Z1032,(R (R u100 Z1850 100) u108 108),(R u120 Z2674 120),Z3524⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3859,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1292 u58 58),Z2161,(R u120 Z2835 120)⟩,⟨⟨(R u70 Z679 70),Z4071,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1454,Z2371,(R u57 Z3106 57)⟩,⟨(R Z895 u66 66),(R u1 Z1659 1),(R u121 Z2525 121),Z3325⟩,⟨(R u6 Z1067 6),Z1892,(R u120 Z2691 120),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3670,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1120 7),(R u70 Z1949 70),Z2745⟩,⟨⟨Z555,Z4015,Z555,Z555⟩,Z1357,Z2280,(R u120 Z2893 120)⟩,⟨⟨(R (R Z760 u8 8) u32 32),(R (R Z4097 u32 32) u96 96),(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1499,Z2411,(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z945 u67 67),(R u100 Z1730 100),(R Z2589 u122 122),Z3388⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3767,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),(R u71 Z1999 71),(R u120 Z2781 120)⟩,⟨⟨Z612,(R (R Z4035 u32 32) u96 96),Z612,Z612⟩,Z1389,(R (R Z2328 u105 105) u125 125),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z824 65),Z4137,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,(R u44 Z2436 44),Z3256⟩,⟨Z999,(R u107 Z1789 107),Z2633,Z3488⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3816,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1249 121),(R u57 Z2081 57),Z2806⟩,⟨⟨(R u6 Z650 6),Z4056,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1423 u96 96),Z2357,(R u121 Z3040 121)⟩,⟨⟨(R Z868 u2 2),Z4156,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1581 u96 96),(R u57 Z2496 57),Z3296⟩,⟨Z1039,Z1860,(R u120 (R u100 Z2679 100) 120),Z3550⟩⟩,⟨⟨⟨Z480,Z3864,Z480,Z480⟩,Z1307,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z700 7),Z4076,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,Z2377,(R u57 Z3116 57)⟩,⟨Z905,(R u65 Z1679 65),(R u121 Z2532 121),Z3335⟩,⟨(R u6 Z1076 6),(R Z1902 u69 69),Z2704,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1091 70),(R u6 Z1915 6),Z2713⟩,⟨⟨Z506,Z3875,Z506,Z506⟩,(R Z1319 u122 122),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2846⟩,⟨⟨(R u71 Z714 71),Z4083,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),Z2382,(R u57 Z3124 57)⟩,⟨(R Z924 u3 3),Z1701,Z2554,Z3357⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3703,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1129 7),(R u7 Z1967 7),(R Z2752 u125 125)⟩,⟨⟨(R Z576 u108 108),Z4023,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1371,Z2300,(R u120 Z2903 120)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4115,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1513,Z2416,Z3211⟩,⟨Z951,Z1746,Z2595,Z3417⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3778,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 Z1196 120),Z2005,Z2786⟩,⟨⟨Z622,Z4042,Z622,Z622⟩,Z1403,Z2333,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z835 65),Z4142,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1550,Z2464,(R Z3261 u125 125)⟩,⟨Z1004,(R u100 Z1837 100),Z2645,Z3505⟩⟩,⟨⟨⟨Z454,Z3830,Z454,Z454⟩,(R u121 Z1258 121),Z2122,Z2821⟩,⟨⟨(R u70 Z667 70),Z4062,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1430,Z2362,Z3096⟩,⟨⟨Z880,Z4165,Z880,Z880⟩,Z1586,(R u57 Z2505 57),(R Z3313 u96 96)⟩,⟨(R Z1051 u69 69),(R Z1875 u5 5),(R u120 Z2684 120),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1099 70),Z1926,Z2725⟩,⟨⟨(R u107 Z513 107),Z3879,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1344 u59 59),(R u107 (R Z2222 u105 105) 107),Z2858⟩,⟨⟨(R u71 Z723 71),Z4088,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2390,(R Z3180 u58 58)⟩,⟨Z929,(R (R Z1717 u2 2) u36 36),(R Z2567 u58 58),Z3376⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3735,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),(R u7 Z1976 7),Z2760⟩,⟨⟨Z580,Z4027,Z580,Z580⟩,Z1375,Z2306,(R u120 Z2908 120)⟩,⟨⟨(R u1 Z802 1),Z4120,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,(R u107 Z2421 107),(R Z3233 u59 59)⟩,⟨Z977,(R u100 Z1775 100),(R Z2616 u59 59),Z3445⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3786,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 Z1223 57),(R u120 Z2045 120),(R u120 Z2791 120)⟩,⟨⟨(R Z630 u69 69),Z4047,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1410,Z2341,(R u121 Z3027 121)⟩,⟨⟨Z847,Z4147,Z847,Z847⟩,Z1571,(R Z2484 u108 108),Z3267⟩,⟨(R Z1025 u5 5),(R (R u100 Z1847 100) u108 108),Z2651,Z3515⟩⟩,⟨⟨⟨Z463,Z3841,Z463,Z463⟩,Z1269,(R u44 Z2130 44),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z674 70),Z4068,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1450,Z2367,(R (R Z3102 u108 108) u122 122)⟩,⟨Z889,(R u1 Z1649 1),(R u121 Z2519 121),Z3320⟩,⟨Z1057,Z1886,Z2688,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3661,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1105,(R u70 Z1941 70),Z2738⟩,⟨⟨Z527,Z3883,Z527,Z527⟩,Z1350,(R u44 Z2242 44),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z730 71),(R (R Z4094 u32 32) u96 96),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,(R Z2404 u43 43),Z3199⟩,⟨Z937,Z1724,Z2583,Z3384⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3757,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),(R u71 Z1991 71),Z2771⟩,⟨⟨(R Z602 u5 5),Z4032,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1383,(R (R Z2325 u105 105) u125 125),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z811 1),Z4133,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1530 u96 96),(R u107 Z2427 107),Z3244⟩,⟨Z986,(R u107 Z1783 107),Z2624,Z3477⟩⟩,⟨⟨⟨Z433,Z3803,Z433,Z433⟩,(R u57 Z1234 57),(R u57 Z2070 57),Z2796⟩,⟨⟨(R u6 Z641 6),Z4052,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,Z2348,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨Z860,Z4152,Z860,Z860⟩,Z1576,Z2488,(R u120 Z3292 120)⟩,⟨Z1034,(R (R u100 Z1851 100) u108 108),Z2675,Z3534⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3860,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1293 u58 58),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u120 Z2836 120)⟩,⟨⟨Z682,Z4072,Z682,Z682⟩,Z1456,Z2372,(R u57 Z3110 57)⟩,⟨(R Z896 u66 66),(R u65 Z1670 65),(R u121 Z2528 121),Z3327⟩,⟨(R u6 Z1071 6),Z1895,(R u120 (R u100 Z2692 100) 120),Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3675,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1122 7),(R u70 Z1950 70),(R Z2747 u125 125)⟩,⟨⟨Z556,Z4017,Z556,Z556⟩,Z1360,Z2283,(R u120 Z2896 120)⟩,⟨⟨Z772,(R (R Z4099 u32 32) u96 96),Z772,Z772⟩,Z1500,Z2412,(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z947 u67 67),(R u100 Z1731 100),(R Z2591 u122 122),Z3390⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3773,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1158,(R u71 Z2000 71),(R u120 Z2782 120)⟩,⟨⟨Z613,Z4037,Z613,Z613⟩,Z1390,Z2329,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z828 65),Z4138,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1545,(R u44 Z2440 44),Z3257⟩,⟨Z1000,(R u100 Z1826 100),Z2641,Z3491⟩⟩,⟨⟨⟨Z448,Z3817,Z448,Z448⟩,(R u121 Z1251 121),(R u57 Z2083 57),Z2817⟩,⟨⟨(R u6 Z651 6),Z4057,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1424 u96 96),Z2358,(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨Z873,Z4157,Z873,Z873⟩,(R Z1582 u96 96),(R u57 Z2497 57),(R u120 Z3298 120)⟩,⟨Z1041,Z1863,(R u120 Z2680 120),Z3563⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z3866,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1309,(R (R Z2168 u105 105) u122 122),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z701 7),(R (R Z4077 u32 32) u96 96),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1465,Z2378,(R u57 Z3117 57)⟩,⟨Z907,(R u65 Z1682 65),Z2537,Z3339⟩,⟨(R u6 Z1077 6),(R Z1904 u69 69),Z2706,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1093 70),(R u6 Z1923 6),Z2719⟩,⟨⟨(R u107 Z507 107),Z3876,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1320 u122 122),(R (R u107 (R Z2219 u105 105) 107) u108 108),Z2847⟩,⟨⟨(R u71 Z717 71),Z4084,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),Z2384,Z3158⟩,⟨Z925,Z1710,(R Z2562 u58 58),Z3372⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3708,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1130 7),(R u7 Z1968 7),Z2753⟩,⟨⟨(R Z577 u108 108),Z4024,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1372,Z2301,(R u120 Z2904 120)⟩,⟨⟨Z792,Z4116,Z792,Z792⟩,Z1514,Z2418,Z3220⟩,⟨Z972,(R (R (R Z1768 u3 3) u36 36) u43 43),Z2601,Z3425⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3780,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u120 Z1202 120),Z2013,Z2787⟩,⟨⟨Z625,Z4043,Z625,Z625⟩,Z1404,Z2335,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z837 65),Z4144,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1552,Z2477,(R Z3263 u125 125)⟩,⟨Z1013,(R u100 Z1838 100),Z2646,Z3506⟩⟩,⟨⟨⟨Z457,Z3833,Z457,Z457⟩,(R u121 Z1260 121),Z2124,Z2823⟩,⟨⟨(R u70 Z668 70),Z4063,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1431,Z2363,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z882,Z4166,Z882,Z882⟩,Z1640,(R u57 Z2506 57),Z3317⟩,⟨(R Z1053 u69 69),Z1880,(R u120 (R u100 Z2685 100) 120),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),(R u70 Z1935 70),Z2726⟩,⟨⟨(R u107 Z516 107),Z3880,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1345 u59 59),(R u44 Z2235 44),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z726 71),Z4089,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2392,(R Z3181 u58 58)⟩,⟨Z931,(R u100 Z1720 100),Z2570,Z3378⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3737,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),(R u7 Z1977 7),Z2761⟩,⟨⟨Z590,Z4029,Z590,Z590⟩,Z1377,Z2311,(R u120 Z2909 120)⟩,⟨⟨(R u1 Z804 1),Z4121,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,Z2422,(R Z3234 u59 59)⟩,⟨Z980,(R u107 (R u100 Z1777 100) 107),(R Z2618 u59 59),Z3446⟩⟩,⟨⟨⟨Z421,Z3787,Z421,Z421⟩,(R u57 Z1225 57),(R u100 Z2048 100),(R u120 Z2792 120)⟩,⟨⟨(R Z631 u69 69),Z4048,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1411,Z2343,(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨Z854,Z4148,Z854,Z854⟩,Z1572,Z2485,Z3270⟩,⟨(R Z1027 u5 5),(R u100 Z1848 100),Z2656,Z3517⟩⟩,⟨⟨⟨Z466,Z3854,Z466,Z466⟩,Z1274,(R u44 Z2132 44),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z676 70),Z4069,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1451,Z2368,(R Z3103 u108 108)⟩,⟨(R Z892 u66 66),(R u1 Z1653 1),(R u121 Z2522 121),Z3321⟩,⟨(R u6 Z1063 6),Z1889,(R u100 Z2689 100),Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3663,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1110,(R u70 Z1944 70),Z2739⟩,⟨⟨(R u44 Z543 44),Z3885,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1353,(R u44 (R (R Z2245 u36 36) u43 43) 44),(R u120 Z2890 120)⟩,⟨⟨(R u71 Z732 71),(R (R Z4095 u32 32) u96 96),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,(R u107 Z2409 107),Z3200⟩,⟨Z939,Z1725,Z2586,Z3385⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3762,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),(R u71 Z1993 71),(R Z2776 u56 56)⟩,⟨⟨Z609,Z4033,Z609,Z609⟩,Z1384,(R Z2326 u125 125),(R u57 Z2924 57)⟩,⟨⟨Z814,Z4134,Z814,Z814⟩,(R Z1531 u96 96),Z2432,Z3247⟩,⟨Z991,Z1784,Z2629,Z3483⟩⟩,⟨⟨⟨Z437,Z3805,Z437,Z437⟩,(R u57 Z1235 57),(R u57 Z2072 57),Z2797⟩,⟨⟨(R u6 Z642 6),Z4054,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1421,Z2351,(R u121 Z3038 121)⟩,⟨⟨Z863,Z4153,Z863,Z863⟩,Z1578,(R u57 Z2490 57),Z3293⟩,⟨Z1035,Z1852,(R u100 Z2676 100),Z3545⟩⟩,⟨⟨⟨Z474,Z3861,Z474,Z474⟩,(R Z1294 u58 58),(R (R Z2165 u105 105) u108 108),(R u120 Z2837 120)⟩,⟨⟨Z686,Z4074,Z686,Z686⟩,Z1457,Z2374,(R u57 Z3111 57)⟩,⟨Z898,(R u65 Z1673 65),(R u121 Z2529 121),Z3328⟩,⟨(R u6 Z1073 6),(R Z1900 u69 69),(R u100 Z2693 100),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3686,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1124 7),(R u70 Z1951 70),(R Z2748 u125 125)⟩,⟨⟨Z561,Z4018,Z561,Z561⟩,Z1365,Z2294,(R u120 Z2897 120)⟩,⟨⟨Z778,(R (R Z4100 u32 32) u96 96),Z778,Z778⟩,(R Z1502 u32 32),(R u107 Z2413 107),(R Z3208 u125 125)⟩,⟨(R Z948 u67 67),(R u100 Z1733 100),(R Z2592 u122 122),Z3408⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3774,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1164,(R u71 Z2002 71),(R u120 Z2783 120)⟩,⟨⟨Z616,Z4039,Z616,Z616⟩,Z1391,Z2330,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z830 65),Z4139,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1546,(R u44 Z2446 44),(R Z3258 u125 125)⟩,⟨Z1001,(R u100 Z1828 100),Z2642,Z3495⟩⟩,⟨⟨⟨Z450,Z3818,Z450,Z450⟩,(R u121 Z1252 121),(R Z2086 u43 43),Z2818⟩,⟨⟨(R u6 Z653 6),Z4058,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1426 u96 96),Z2359,Z3052⟩,⟨⟨Z875,Z4159,Z875,Z875⟩,(R Z1583 u96 96),(R u57 Z2499 57),(R u120 Z3301 120)⟩,⟨Z1043,Z1866,(R u100 Z2681 100),Z3564⟩⟩,⟨⟨⟨Z501,Z3868,Z501,Z501⟩,Z1312,(R (R Z2169 u108 108) u122 122),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z703 7),Z4079,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1466,Z2379,(R u57 Z3118 57)⟩,⟨Z913,(R u65 Z1685 65),Z2541,Z3341⟩,⟨Z1079,(R u6 Z1909 6),Z2707,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3633,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1095 70),(R u6 Z1924 6),Z2721⟩,⟨⟨(R u107 Z510 107),Z3877,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1321 u122 122),(R (R u107 (R Z2220 u105 105) 107) u108 108),Z2849⟩,⟨⟨(R u71 Z720 71),Z4085,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2385,Z3167⟩,⟨Z926,(R (R Z1715 u2 2) u36 36),(R Z2563 u58 58),Z3373⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3727,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1139 71),(R u7 Z1973 7),Z2758⟩,⟨⟨(R Z578 u108 108),Z4025,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1373,Z2302,(R u120 Z2906 120)⟩,⟨⟨(R u1 Z795 1),Z4117,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,(R u107 Z2419 107),Z3231⟩,⟨Z973,(R (R (R Z1770 u3 3) u36 36) u43 43),Z2607,Z3441⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3783,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1210 u72 72) u96 96),(R (R (R Z2034 u8 8) u36 36) u56 56),Z2788⟩,⟨⟨(R Z627 u69 69),Z4045,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1405,Z2337,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z840,Z4145,Z840,Z840⟩,Z1553,(R Z2482 u108 108),Z3264⟩,⟨Z1019,(R u100 Z1841 100),Z2647,Z3509⟩⟩,⟨⟨⟨Z459,Z3835,Z459,Z459⟩,(R u121 Z1261 121),Z2126,Z2824⟩,⟨⟨(R u70 Z670 70),(R (R Z4064 u32 32) u96 96),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1434,Z2365,(R Z3100 u122 122)⟩,⟨⟨Z884,Z4167,Z884,Z884⟩,(R u1 Z1644 1),Z2511,Z3318⟩,⟨(R Z1054 u69 69),Z1883,(R u120 Z2686 120),Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3644,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1102 70),(R u70 Z1938 70),Z2729⟩,⟨⟨(R u107 Z519 107),Z3881,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1346 u59 59),(R u44 Z2236 44),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z727 71),(R (R Z4091 u32 32) u96 96),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,Z2396,(R Z3183 u58 58)⟩,⟨Z933,(R u100 Z1721 100),Z2571,Z3380⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3746,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1148 71),(R u7 Z1978 7),Z2762⟩,⟨⟨Z596,Z4030,Z596,Z596⟩,Z1378,Z2317,(R u120 Z2910 120)⟩,⟨⟨(R u1 Z806 1),Z4122,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1528 u96 96),Z2424,(R Z3237 u59 59)⟩,⟨Z982,(R u100 Z1778 100),(R Z2619 u59 59),Z3469⟩⟩,⟨⟨⟨Z424,Z3789,Z424,Z424⟩,(R u57 Z1226 57),(R u120 (R u100 Z2049 100) 120),(R u120 Z2793 120)⟩,⟨⟨Z633,Z4049,Z633,Z633⟩,Z1415,Z2345,(R u121 Z3029 121)⟩,⟨⟨Z856,Z4150,Z856,Z856⟩,Z1573,(R Z2486 u108 108),Z3276⟩,⟨(R Z1028 u5 5),(R (R u100 Z1849 100) u108 108),Z2662,Z3519⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3858,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1291 u58 58),(R Z2142 u58 58),(R u120 Z2834 120)⟩,⟨⟨(R u70 Z677 70),Z4070,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1453,Z2369,(R (R Z3104 u108 108) u122 122)⟩,⟨(R Z894 u66 66),(R u1 Z1655 1),(R u121 Z2523 121),Z3323⟩,⟨(R u6 Z1065 6),Z1890,(R u120 (R u100 Z2690 100) 120),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3668,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1118 7),(R u70 Z1946 70),Z2742⟩,⟨⟨Z554,Z3886,Z554,Z554⟩,Z1354,Z2276,(R u120 Z2892 120)⟩,⟨⟨Z735,(R (R Z4096 u32 32) u96 96),Z735,Z735⟩,Z1491,Z2410,(R (R Z3205 u122 122) u125 125)⟩,⟨Z942,Z1727,(R Z2588 u122 122),Z3386⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3763,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1155 71),(R u71 Z1997 71),(R u120 Z2780 120)⟩,⟨⟨Z610,Z4034,Z610,Z610⟩,Z1385,(R (R Z2327 u105 105) u125 125),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z821 65),Z4135,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1533 u96 96),Z2435,Z3254⟩,⟨Z992,(R u107 Z1786 107),Z2632,Z3486⟩⟩,⟨⟨⟨Z440,Z3806,Z440,Z440⟩,(R u121 Z1246 121),(R u57 Z2074 57),Z2804⟩,⟨⟨(R u6 Z644 6),Z4055,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1422 u96 96),Z2356,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R Z866 u2 2),Z4155,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1579,(R u57 Z2493 57),(R u120 Z3295 120)⟩,⟨Z1037,Z1858,(R u120 Z2678 120),Z3546⟩⟩,⟨⟨⟨Z477,Z3862,Z477,Z477⟩,Z1306,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z697 7),Z4075,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1460,Z2376,(R u57 Z3112 57)⟩,⟨Z902,(R u65 Z1676 65),(R u121 Z2531 121),Z3333⟩,⟨(R u6 Z1074 6),(R Z1901 u69 69),Z2700,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3689,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1126 7),Z1952,(R Z2750 u125 125)⟩,⟨⟨Z567,(R (R Z4019 u32 32) u96 96),Z567,Z567⟩,Z1369,Z2297,(R u120 Z2900 120)⟩,⟨⟨(R (R Z786 u72 72) u96 96),(R (R Z4101 u32 32) u96 96),(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R Z1505 u32 32),(R u107 Z2414 107),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z949 u67 67),Z1736,(R Z2593 u122 122),Z3412⟩⟩,⟨⟨⟨Z391,Z3775,Z391,Z391⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u71 Z2003 71),Z2784⟩,⟨⟨Z618,Z4040,Z618,Z618⟩,Z1395,Z2331,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z832 65),Z4140,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1547,Z2459,(R Z3259 u125 125)⟩,⟨Z1002,(R u100 Z1829 100),Z2643,Z3500⟩⟩,⟨⟨⟨Z451,Z3823,Z451,Z451⟩,(R u121 Z1255 121),Z2117,Z2819⟩,⟨⟨(R u70 Z661 70),Z4060,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1427 u96 96),Z2360,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z876,Z4160,Z876,Z876⟩,(R Z1584 u96 96),(R u57 Z2502 57),(R u120 Z3304 120)⟩,⟨Z1045,Z1869,Z2682,Z3566⟩⟩,⟨⟨⟨Z503,Z3873,Z503,Z503⟩,(R Z1317 u122 122),(R u107 Z2214 107),Z2843⟩,⟨⟨(R u7 Z704 7),Z4081,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,Z2380,(R u57 Z3122 57)⟩,⟨Z916,(R Z1687 u105 105),Z2542,Z3351⟩,⟨(R u70 Z1086 70),(R u6 Z1912 6),Z2710,Z3610⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448111 ok2448111)
