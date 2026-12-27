import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1711436586065690684) (lf 155655) (lf 155655)) (node (lf 30239724199971) (lf 15301640197) (lf 30239724199971) (lf 30239724199971)) (lf 69823350956091) (lf 136904298930391)) (node (node (lf 9961593105864873607174) (lf 3178765) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 1786001) (lf 4094009381) (lf 4094009381)) (lf 9445602264933327044768) (lf 69825364418591)) (node (node (lf 10134659209) (lf 3391803) (lf 10134659209) (lf 10134659209)) (node (lf 31339638579221) (lf 126456320278586) (lf 31339638579221) (lf 31339638579221)) (lf 972888033719779464) (lf 15906676933)) (node (node (lf 4228112407) (lf 3457383) (lf 4228112407) (lf 4228112407)) (node (lf 16711622825) (lf 139653412798566) (lf 16711622825) (lf 16711622825)) (lf 123709085573321) (lf 130307900350637))) (node (node (node (lf 1089541) (lf 1720444884832075870) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 11275395112) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691405471) (lf 122610379350219)) (node (node (lf 1187977) (lf 3277077) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 100066832859176) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 140202699579599)) (node (node (lf 972865490509791368) (lf 3260741) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 846777897163456660) (lf 116561655005256) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755211) (lf 991335)) (node (node (lf 53330676293661) (lf 3408249) (lf 53330676293661) (lf 53330676293661)) (lf 104466222637226) (lf 51133264076821) (lf 7449927759))) (node (node (node (lf 1368199) (lf 141304359002305) (lf 1368199) (lf 1368199)) (node (lf 792726454291169416) (lf 1785991) (lf 792726454291169416) (lf 792726454291169416)) (lf 9371810785588483047582) (lf 68725718556701)) (node (node (lf 10403111059) (lf 3195173) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 105565196386356) (lf 16040452267) (lf 16040452267)) (lf 8412634141899923931268) (lf 12986944728738600452128)) (node (node (lf 837756402579759250) (lf 3227987) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104465886920854) (lf 136353669906516) (lf 104465886920854) (lf 104465886920854)) (lf 14832738501) (lf 13282196221107966115880)) (node (node (lf 3422904355) (lf 3383707) (lf 3422904355) (lf 3422904355)) (lf 68723839311925) (lf 52232775720983) (lf 1144045712696983758))) (node (node (node (lf 1679505) (lf 3219847) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 11275477032) (lf 129204227498147) (lf 129204227498147)) (lf 106115691421857) (lf 139103322218653)) (node (node (lf 7822230220957683957892) (lf 3375413) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7084346957107568115856) (lf 117659958689846) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127007486189767) (lf 9445746397715736690848)) (node (node (lf 14832345243) (lf 3342685) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297269) (lf 16913219708) (lf 136901614297269) (lf 136901614297269)) (lf 13893198023) (lf 1941613)) (node (node (lf 99517145063587) (lf 12214255621) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138589) (lf 1777753) (lf 206716306915384)))) (node (node (node (node (lf 548899) (lf 1711436585126035516) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 15704342533) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956079) (lf 16711885015)) (node (node (lf 1302663) (lf 3293453) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 15302008932) (lf 11611234469) (lf 11611234469)) (lf 5033730115) (lf 140202833862875)) (node (node (lf 12416376969) (lf 3162431) (lf 12416376969) (lf 12416376969)) (node (lf 33538930286629) (lf 139650460008506) (lf 33538930286629) (lf 33538930286629)) (lf 43435877294147) (lf 7449927719)) (node (node (lf 10805829783) (lf 3457387) (lf 10805829783) (lf 10805829783)) (node (lf 33539064487979) (lf 138555109113976) (lf 33539064487979) (lf 33539064487979)) (lf 1008921229322190992) (lf 139104127590573))) (node (node (node (lf 565253) (lf 14093884496544365527102) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 12214919222) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117047) (lf 122060556427466)) (node (node (lf 1204243) (lf 3227927) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 116559507521576) (lf 4228243499) (lf 4228243499)) (lf 97926090784102505085681668) (lf 9371954918371161194654)) (node (node (lf 972878685320413320) (lf 3260743) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11437260579666835947558) (lf 125357748158536) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315529805) (lf 8121016361)) (node (node (lf 15100813471) (lf 3506553) (lf 15100813471) (lf 15100813471)) (lf 104466155389082) (lf 12544182333624451366932) (lf 69826438324327))) (node (node (node (lf 13490266249) (lf 141304224751841) (lf 13490266249) (lf 13490266249)) (node (lf 1400875) (lf 15301927012) (lf 1400875) (lf 1400875)) (lf 35738356260897) (lf 123709890977997)) (node (node (lf 46732801187861) (lf 3211559) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 14631206964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47834058006599) (lf 141302345490653)) (node (node (lf 1946378261) (lf 3424597) (lf 1946378261) (lf 1946378261)) (node (lf 66524279136309) (lf 123159664394326) (lf 66524279136309) (lf 66524279136309)) (lf 1695823) (lf 13355992209000642732106)) (node (node (lf 1351843) (lf 3506559) (lf 1351843) (lf 1351843)) (lf 68723570810909) (lf 12617996333166656897094) (lf 909421))) (node (node (node (lf 1417373) (lf 3293443) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 12215001142) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744817) (lf 8265136760400524181660)) (node (node (lf 10256632915856606773254) (lf 3506485) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864788446778294416) (lf 126456051843126) (lf 864788446778294416) (lf 864788446778294416)) (lf 127008023109831) (lf 1876163)) (node (node (lf 12684861589) (lf 3375457) (lf 12684861589) (lf 12684861589)) (node (lf 12416639145) (lf 128657893703776) (lf 12416639145) (lf 12416639145)) (lf 16040714439) (lf 7315742765)) (node (node (lf 99517413531813) (lf 12885426181) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 53332287348809) (lf 140754200232120)))) (node (node (node (node (lf 1597573) (lf 139104127525053) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 16912449541) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705591) (lf 136903762026697)) (node (node (lf 1695903) (lf 3244303) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 15704662122) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 123710025162911)) (node (node (lf 12416458901) (lf 3375425) (lf 12416458901) (lf 12416458901)) (node (lf 11363446580124630417428) (lf 14631305280) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410282221763) (lf 16040911047)) (node (node (lf 12819095707) (lf 3482023) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550665754) (lf 5839151171) (lf 1135037413930401964))) (node (node (node (lf 1613957) (lf 140203773386943) (lf 1613957) (lf 1613957)) (node (lf 3825541157) (lf 12886007872) (lf 3825541157) (lf 3825541157)) (lf 105015911309471) (lf 122060489179290)) (node (node (lf 5570207763) (lf 3244315) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 125355600674856) (lf 7449600047) (lf 7449600047)) (lf 117111478853827) (lf 1843297)) (node (node (lf 1270046982769180699) (lf 3457353) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 11437260579116744491030) (lf 138551887888456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 100344827939109294114947140) (lf 827433)) (node (node (lf 123708011454621) (lf 3375485) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311931) (lf 121510330671253) (lf 69826438291535))) (node (node (node (lf 630801) (lf 1157564759124410592) (lf 630801) (lf 630801)) (node (lf 58827026554915) (lf 15704580202) (lf 58827026554915) (lf 58827026554915)) (lf 35738221944865) (lf 139103053766869)) (node (node (lf 12147925139) (lf 3457321) (lf 12147925139) (lf 12147925139)) (node (lf 35737416605737) (lf 128654940913716) (lf 35737416605737) (lf 35737416605737)) (lf 56630687948871) (lf 141302345474265)) (node (node (lf 4093911069) (lf 3359063) (lf 4093911069) (lf 4093911069)) (node (lf 35737953542185) (lf 136353804124246) (lf 35737953542185) (lf 35737953542185)) (lf 5302214727) (lf 131407546245323)) (node (node (lf 1351717) (lf 1089543) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 12617996332616565440534) (lf 893009))) (node (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 12886089792) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115557105825) (lf 9298167940976408625308)) (node (node (lf 14429642899) (lf 3424567) (lf 14429642899) (lf 14429642899)) (node (lf 3557187603) (lf 139650191573046) (lf 3557187603) (lf 3557187603)) (lf 1646665) (lf 1892515)) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 126459138850916) (lf 12953526453) (lf 12953526453)) (lf 53331750412361) (lf 8389501029)) (node (node (lf 6641602578041397330052) (lf 14227767301) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697948) (lf 66526963769429) (lf 8523849851)))) (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 1187847) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672799) (lf 15101272265)) (node (node (lf 139273) (lf 3522835) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 16912621692) (lf 15906349229) (lf 15906349229)) (lf 1663171) (lf 140202699612375)) (node (node (lf 14564139157) (lf 3522881) (lf 14564139157) (lf 14564139157)) (node (lf 103366442524836) (lf 128655746220096) (lf 103366442524836) (lf 103366442524836)) (lf 129207314768067) (lf 843877)) (node (node (lf 14966841503) (lf 3506547) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 48933972369429) (lf 8523735147))) (node (node (node (lf 319495) (lf 1153061708313116862) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 14228185172) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833775) (lf 53332555767837)) (node (node (lf 5570256915) (lf 3277089) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 138549740404776) (lf 12819243183) (lf 12819243183)) (lf 125907840344261) (lf 53332555800609)) (node (node (lf 102815008776339) (lf 3342667) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465954168998) (lf 123159530176596) (lf 104465954168998) (lf 104465954168998)) (lf 15906480331) (lf 991305)) (node (node (lf 2617548835) (lf 3473789) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 118761551593620) (lf 140203773485263))) (node (node (node (lf 630829) (lf 1157563659344150720) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 16912539772) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238511067168) (lf 123709890928845)) (node (node (lf 12147990677) (lf 3260715) (lf 12147990677) (lf 12147990677)) (node (lf 97318524526761) (lf 102266795671606) (lf 97318524526761) (lf 97318524526761)) (lf 113812943986883) (lf 9445746397716005191888)) (node (node (lf 6241624093) (lf 3490135) (lf 6241624093) (lf 6241624093)) (node (lf 11511308769138242404392) (lf 15302606948) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 14027448523) (lf 16040943787)) (node (node (lf 55528894308389) (lf 11274616837) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 122060287959190) (lf 1007667))) (node (node (node (lf 647175) (lf 3383707) (lf 647175) (lf 647175)) (node (lf 4094009387) (lf 14228267092) (lf 4094009387) (lf 4094009387)) (lf 7121298999747529801888) (lf 53332690001951)) (node (node (lf 118209782145171) (lf 3178809) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840803) (lf 117660227125306) (lf 3959840803) (lf 3959840803)) (lf 119310502125705) (lf 1876069)) (node (node (lf 6375612447) (lf 3424613) (lf 6375612447) (lf 6375612447)) (node (lf 16711622837) (lf 139653278580836) (lf 16711622837) (lf 16711622837)) (lf 6510223433) (lf 68726792429645)) (node (node (lf 1368103) (lf 1785861) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 119311441764553) (lf 8523833403))))) (node (node (node (node (node (lf 286727) (lf 1711436586065559612) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 15301910628) (lf 56628540137507) (lf 56628540137507)) (lf 35738356211759) (lf 15101272279)) (node (node (lf 1302673) (lf 3195149) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 15033171985) (lf 7315234853) (lf 7315234853)) (lf 9445602263833815416992) (lf 12913153249393488019486)) (node (node (lf 12416376981) (lf 3440955) (lf 12416376981) (lf 12416376981)) (node (lf 33538661834789) (lf 128655343566906) (lf 33538661834789) (lf 33538661834789)) (lf 972891882211819656) (lf 15369543845)) (node (node (lf 6375596055) (lf 3178857) (lf 6375596055) (lf 6375596055)) (node (lf 9150449853405433594024) (lf 136355146301546) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 123709085556937) (lf 139104127639757))) (node (node (node (lf 73733) (lf 1720444884832075838) (lf 73733) (lf 73733)) (node (lf 8486322021408760414342) (lf 12080021511) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200686117051) (lf 122610379350171)) (node (node (lf 1319057) (lf 3293461) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 102265856147496) (lf 4228259887) (lf 4228259887)) (lf 46734412161093) (lf 140202699579551)) (node (node (lf 972878685320429716) (lf 3342661) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (lf 7315497035) (lf 843849)) (node (node (lf 10625612834976808796176) (lf 3424633) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 104466222637210) (lf 51132995510293) (lf 7449927727))) (node (node (node (lf 1630343) (lf 141304358969569) (lf 1630343) (lf 1630343)) (node (lf 828755251310133384) (lf 15033171975) (lf 828755251310133384) (lf 828755251310133384)) (lf 9371806279240076607646) (lf 12839366271999003951132)) (node (node (lf 84672462880915) (lf 3227941) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226791) (lf 109963242962996) (lf 12819226791) (lf 12819226791)) (lf 8412670172895966150788) (lf 12986944728738332016672)) (node (node (lf 981871590655615122) (lf 3277139) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 1925227)) (node (node (lf 10699336765825203077155) (lf 3408255) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 68723839311917) (lf 52232641470535) (lf 1144045712696983726))) (node (node (node (lf 1286277) (lf 3227907) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 12080021521) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744829) (lf 139103053717709)) (node (node (lf 1237015) (lf 3391797) (lf 1237015) (lf 1237015)) (node (lf 797232803100295312) (lf 14631223350) (lf 797232803100295312) (lf 797232803100295312)) (lf 127008023060679) (lf 9445746396616225063072)) (node (node (lf 10805813397) (lf 3277151) (lf 10805813397) (lf 10805813397)) (node (lf 106115288719529) (lf 17047437438) (lf 106115288719529) (lf 106115288719529)) (lf 14966972619) (lf 7315742821)) (node (node (lf 125905424130211) (lf 12214902838) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472885) (lf 53332287348821) (lf 141303956054201)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224653533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811120685952352403462) (lf 15704563818) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823350956063) (lf 123709622493385)) (node (node (lf 1433735) (lf 3326221) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 15435874321) (lf 12684992683) (lf 12684992683)) (lf 5033746499) (lf 123710025195679)) (node (node (lf 14563860617) (lf 3277119) (lf 14563860617) (lf 14563860617)) (node (lf 33538930286613) (lf 109964048269376) (lf 33538930286613) (lf 33538930286613)) (lf 58829040083011) (lf 6912794663)) (node (node (lf 12819112095) (lf 3285391) (lf 12819112095) (lf 12819112095)) (node (lf 34638576115755) (lf 139654620758136) (lf 34638576115755) (lf 34638576115755)) (lf 5839167571) (lf 1135037413930598604))) (node (node (node (lf 1122437) (lf 141304358887647) (lf 1122437) (lf 1122437)) (node (lf 2751782949) (lf 12482723847) (lf 2751782949) (lf 2751782949)) (lf 140200686117039) (lf 122060556427418)) (node (node (lf 1543675923) (lf 3277079) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 117659019165736) (lf 7449468971) (lf 7449468971)) (lf 97926681079912863791333380) (lf 9371954918371161129118)) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835947542) (lf 126457259802696) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241755205) (lf 6912811049)) (node (node (lf 123708011454623) (lf 3539321) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 12544200348022960848916) (lf 61030076833839))) (node (node (node (lf 7379454313395251101828) (lf 141304224751809) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 32438747504683) (lf 15435874311) (lf 32438747504683) (lf 32438747504683)) (lf 35738356228129) (lf 139103322218715)) (node (node (lf 10182836931262867980292) (lf 3227943) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1450033) (lf 123157382692916) (lf 1450033) (lf 1450033)) (lf 56630687899719) (lf 123710025179345)) (node (node (lf 4093878299) (lf 3473749) (lf 4093878299) (lf 4093878299)) (node (lf 35737953558569) (lf 125358687682646) (lf 35737953558569) (lf 35737953558569)) (lf 5436465223) (lf 13355992209000642732074)) (node (node (lf 11476983971) (lf 3539327) (lf 11476983971) (lf 11476983971)) (lf 95507501207548606221221916) (lf 12617996333166656897046) (lf 7449976913))) (node (node (node (lf 1679517) (lf 3326211) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 12482723857) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744801) (lf 9298167940976811344028)) (node (node (lf 10256777031044682629126) (lf 3522869) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3691421747) (lf 128655075131446) (lf 3691421747) (lf 3691421747)) (lf 7896134315035445444742) (lf 1876131)) (node (node (lf 14832345237) (lf 3408225) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297257) (lf 136354475212896) (lf 136901614297257) (lf 136901614297257)) (lf 16040845519) (lf 68726792478821)) (node (node (lf 125905692598437) (lf 12885991488) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971869) (lf 66526963769431) (lf 16711876792)))) (node (node (node (node (lf 1204359) (lf 140754468831452) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 16912523388) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705583) (lf 14564368585)) (node (node (lf 1695919) (lf 3260687) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 16643981329) (lf 15906250925) (lf 15906250925)) (lf 1614019) (lf 140202833862863)) (node (node (lf 14563942549) (lf 3408193) (lf 14563942549) (lf 14563942549)) (node (lf 11363464594523139899412) (lf 123158187999296) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314784459) (lf 16040911015)) (node (node (lf 14966579355) (lf 3359091) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550600218) (lf 5839151123) (lf 1135037413527748780))) (node (node (node (lf 1105927) (lf 140754603065566) (lf 1105927) (lf 1105927)) (node (lf 2751766537) (lf 13422362631) (lf 2751766537) (lf 2751766537)) (lf 140200551866551) (lf 1810525)) (node (node (lf 1812127763) (lf 3277083) (lf 1812127763) (lf 1812127763)) (node (lf 91277957943850287122169894) (lf 126455112319016) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125907571876035) (lf 53332690051161)) (node (node (lf 120407194837147) (lf 3162443) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091751) (lf 139651399532616) (lf 105015777091751) (lf 105015777091751)) (lf 14027432139) (lf 8121000009)) (node (node (lf 15101075617) (lf 3391869) (lf 15101075617) (lf 15101075617)) (lf 33539064504365) (lf 120960776315076) (lf 69826438291503))) (node (node (node (lf 368645) (lf 9482770506747171569856) (lf 368645) (lf 368645)) (node (lf 58827831894059) (lf 16643981319) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238779568176) (lf 121510733455517)) (node (node (lf 14295408787) (lf 3162411) (lf 14295408787) (lf 14295408787)) (node (lf 4362477613) (lf 136351522422836) (lf 4362477613) (lf 4362477613)) (lf 98530627489893313900199942) (lf 141302345474257)) (node (node (lf 6241394717) (lf 3408215) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023605) (lf 138552827412566) (lf 66524816023605) (lf 66524816023605)) (lf 6375989319) (lf 131407546245291)) (node (node (lf 29139809902627) (lf 1106053) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472891) (lf 122610110881991) (lf 892977))) (node (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 13422362641) (lf 1417261) (lf 1417261)) (lf 141300197728433) (lf 1826911)) (node (node (lf 12282224791) (lf 3473719) (lf 12282224791) (lf 12282224791)) (node (lf 3959873587) (lf 105565599039546) (lf 3959873587) (lf 3959873587)) (lf 5973286921) (lf 1925315)) (node (node (lf 2214846491) (lf 3539297) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184565) (lf 128658162139236) (lf 136902151184565) (lf 136902151184565)) (lf 6510223439) (lf 7315693645)) (node (node (lf 8412490009117514285188) (lf 14228168788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401632412) (lf 66526426865737) (lf 8389615723)))) (node (node (node (node (lf 1597587) (lf 1153060608667254972) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 1105937) (lf 127005875298467) (lf 127005875298467)) (lf 96111964126363120197550110) (lf 16711950553)) (node (node (lf 270353) (lf 3178773) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 17046683665) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1613893) (lf 122610245099679)) (node (node (lf 14564139169) (lf 3547567) (lf 14564139169) (lf 14564139169)) (node (lf 103366442524820) (lf 136352327729216) (lf 103366442524820) (lf 103366442524820)) (lf 1053955576194228418) (lf 8121016421)) (node (node (lf 8191210140627843104918) (lf 3539315) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 51132995625029) (lf 7449960527))) (node (node (node (lf 581639) (lf 140203706269886) (lf 581639) (lf 581639)) (node (lf 97318121824393) (lf 14362001415) (lf 97318121824393) (lf 97318121824393)) (lf 140200551833759) (lf 68725987057741)) (node (node (lf 82814444134824463330082835) (lf 3293473) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040468655) (lf 139649252048936) (lf 16040468655) (lf 16040468655)) (lf 125908377215173) (lf 53332555735073)) (node (node (lf 120407194820755) (lf 3391821) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465954168982) (lf 125358553464916) (lf 104465954168982) (lf 104465954168982)) (lf 14027432133) (lf 991273)) (node (node (lf 2885984291) (lf 3506557) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 120960574849172) (lf 140203773485231))) (node (node (node (lf 9887797121271134814212) (lf 3162371) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 17046683655) (lf 102816082665643) (lf 102816082665643)) (lf 11806208974138999439392) (lf 139103322218709)) (node (node (lf 14295474325) (lf 3309867) (lf 14295474325) (lf 14295474325)) (node (lf 106114751783085) (lf 105565330604086) (lf 106114751783085) (lf 106114751783085)) (lf 118210990497987) (lf 8302034753247350751392)) (node (node (lf 10805813403) (lf 3539287) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719541) (lf 15436824678) (lf 106115288719541) (lf 106115288719541)) (lf 14027448519) (lf 131407411765419)) (node (node (lf 55528894341157) (lf 11275378728) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 118761685827734) (lf 679987))) (node (node (node (lf 385055) (lf 3211529) (lf 385055) (lf 385055)) (node (lf 7315234859) (lf 14362001425) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595545776) (lf 69825498701903)) (node (node (lf 118209782210711) (lf 3211577) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840787) (lf 14631256122) (lf 3959840787) (lf 3959840787)) (lf 972891882211819716) (lf 7315693605)) (node (node (lf 2080595991) (lf 3457381) (lf 2080595991) (lf 2080595991)) (node (lf 12953526441) (lf 128658296356966) (lf 12953526441) (lf 12953526441)) (lf 101553310987325458780586000) (lf 68726792429613)) (node (node (lf 30239321546787) (lf 1785989) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244535) (lf 136903762043093) (lf 8255266875))))) (node (node (node (node (node (lf 286739) (lf 14020088513050138345532) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 15435874309) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211743) (lf 136903762043081)) (node (node (lf 1433745) (lf 3244301) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 15033573472) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 123710025195735)) (node (node (lf 14563860629) (lf 3522875) (lf 14563860629) (lf 14563860629)) (node (lf 33538661834773) (lf 136351925076026) (lf 33538661834773) (lf 33538661834773)) (lf 972891882211803272) (lf 129757741613220)) (node (node (lf 6375858207) (lf 3391851) (lf 6375858207) (lf 6375858207)) (node (lf 1531963) (lf 138554169589866) (lf 1531963) (lf 1531963)) (lf 8265082710607389065360) (lf 139104127639725))) (node (node (node (lf 172037) (lf 1720444884831944766) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 12080701492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691372719) (lf 121510733373595)) (node (node (lf 1450129) (lf 3162391) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 105564391079976) (lf 7449485359) (lf 7449485359)) (lf 55531042054213) (lf 9371954918371161194702)) (node (node (lf 972878684649324680) (lf 3211591) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638441930775) (lf 14631370824) (lf 34638441930775) (lf 34638441930775)) (lf 5436448837) (lf 843817)) (node (node (lf 10625756950164884652048) (lf 3449251) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 855787295844155546) (lf 12544200349672429731908) (lf 8523735119))) (node (node (node (lf 9740061023700435124228) (lf 141304358969537) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 828759099802173576) (lf 15033491552) (lf 828759099802173576) (lf 828759099802173576)) (lf 1581121) (lf 12839492374438441746460)) (node (node (lf 1220629) (lf 3309861) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 116560312827956) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 12986944727638820388896)) (node (node (lf 1286173) (lf 3375445) (lf 1286173) (lf 1286173)) (node (lf 35737953558581) (lf 139652204838996) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 61030211084331)) (node (node (lf 11208532131) (lf 3441023) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 52232641470487) (lf 1076488969238724782))) (node (node (node (lf 1417349) (lf 3260675) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 12080783412) (lf 102816082649251) (lf 102816082649251)) (lf 106115691389105) (lf 139103053717661)) (node (node (lf 47832446984211) (lf 3424565) (lf 47832446984211) (lf 47832446984211)) (node (lf 864788446912544912) (lf 123157516910646) (lf 864788446912544912) (lf 864788446912544912)) (lf 118211393151171) (lf 1892581)) (node (node (lf 12684894365) (lf 3318163) (lf 12684894365) (lf 12684894365)) (node (lf 12953526455) (lf 125359358771296) (lf 12953526455) (lf 12953526455)) (lf 16040714443) (lf 8389501035)) (node (node (lf 99517413499043) (lf 12482723845) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472877) (lf 48934106603593) (lf 17181909208)))) (node (node (node (node (lf 1204357) (lf 141304224653501) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 16643981317) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148527) (lf 136904298930389)) (node (node (lf 1695879) (lf 3162383) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 15436226662) (lf 15906218155) (lf 15906218155)) (lf 5570617411) (lf 123710025162959)) (node (node (lf 14564139159) (lf 3309887) (lf 14564139159) (lf 14564139159)) (node (lf 11363464596172608782372) (lf 116561118134336) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1486230763086635074) (lf 61029808136231)) (node (node (lf 14966595743) (lf 3375473) (lf 14966595743) (lf 14966595743)) (node (lf 94902964506261946789871642) (lf 139654889193596) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 5704933443) (lf 1135037413930598572))) (node (node (node (lf 1220741) (lf 141304358887615) (lf 1220741) (lf 1220741)) (node (lf 3288670247) (lf 12483354682) (lf 3288670247) (lf 3288670247)) (lf 140200686117023) (lf 999920078253801626)) (node (node (lf 1812111379) (lf 3162395) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 14631108648) (lf 4228243495) (lf 4228243495)) (lf 97926681115943859833552900) (lf 9371954918370892693662)) (node (node (lf 32437673631771) (lf 3408201) (lf 32437673631771) (lf 32437673631771)) (node (lf 11437233557518980268054) (lf 128656283091016) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315497029) (lf 991333)) (node (node (lf 12953329821) (lf 3187075) (lf 12953329821) (lf 12953329821)) (lf 35738222026805) (lf 12544200349672429617172) (lf 69826438324303))) (node (node (node (lf 237585) (lf 141304224555201) (lf 237585) (lf 237585)) (node (lf 32438613270563) (lf 15436144742) (lf 32438613270563) (lf 32438613270563)) (lf 35738356162593) (lf 123709890977949)) (node (node (lf 10182981046450943836164) (lf 3309863) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737416622121) (lf 125356405981236) (lf 35737416622121) (lf 35737416622121)) (lf 47834057990211) (lf 141302345490641)) (node (node (lf 6241361947) (lf 3490133) (lf 6241361947) (lf 6241361947)) (node (lf 66524816023607) (lf 126458199326806) (lf 66524816023607) (lf 66524816023607)) (lf 6376005711) (lf 13355938164705535279146)) (node (node (lf 1368227) (lf 57349) (lf 1368227) (lf 1368227)) (lf 106115557187765) (lf 12617969311018801217558) (lf 7449976881))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 12483436602) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557171361) (lf 9298167940976811278492)) (node (node (lf 10671546515) (lf 3359031) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 136351656640566) (lf 3959857203) (lf 3959857203)) (lf 8486430125394151096454) (lf 1925351)) (node (node (lf 14832607389) (lf 3440993) (lf 14832607389) (lf 14832607389)) (node (lf 16711622839) (lf 138553498501216) (lf 16711622839) (lf 16711622839)) (lf 8781650092566125297862) (lf 68726792478797)) (node (node (lf 125906229469349) (lf 13422362629) (lf 125906229469349) (lf 125906229469349)) (lf 7084401006900703232156) (lf 66526426882121) (lf 140754200232120)))) (node (node (node (node (lf 1335431) (lf 140754468831420) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 17046683653) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705567) (lf 16711885013)) (node (node (lf 927837191354318982) (lf 3293455) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 16644186232) (lf 12684992677) (lf 12684992677)) (lf 13624729795) (lf 140202833862815)) (node (node (lf 12416360585) (lf 3440961) (lf 12416360585) (lf 12416360585)) (node (lf 11363464596172608667668) (lf 125357211287616) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416439491) (lf 15503777959)) (node (node (lf 12819095703) (lf 3391859) (lf 12819095703) (lf 12819095703)) (lf 94905178115550791936065562) (lf 12470386349580669698066) (lf 1957999))) (node (node (node (lf 73735) (lf 140754603065534) (lf 73735) (lf 73735)) (node (lf 3825606697) (lf 13422878792) (lf 3825606697) (lf 3825606697)) (lf 140200551866543) (lf 53332555767885)) (node (node (lf 3422740499) (lf 3178785) (lf 3422740499) (lf 3422740499)) (node (lf 11879702699) (lf 128654135607336) (lf 11879702699) (lf 11879702699)) (lf 125908377182403) (lf 53332690051105)) (node (node (lf 120407060603027) (lf 3195211) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 117661971955796) (lf 101717107859607) (lf 101717107859607)) (lf 13758980293) (lf 8120999977)) (node (node (lf 8265006124671624773776) (lf 3416479) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504349) (lf 990910679573102740) (lf 140203773485287))) (node (node (node (lf 368669) (lf 1157564759124213952) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 16644104312) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238779568160) (lf 139103053766861)) (node (node (lf 117108525670547) (lf 3195179) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477609) (lf 138550545711156) (lf 4362477609) (lf 4362477609)) (lf 98531217785703672605851654) (lf 141302345474209)) (node (node (lf 4093878293) (lf 3424599) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119913) (lf 139652339056726) (lf 66524279119913) (lf 66524279119913)) (lf 7449731143) (lf 130307900137643)) (node (node (lf 55528894275619) (lf 1089553) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 122609976533143) (lf 1657385143260282928))) (node (node (node (lf 647185) (lf 3514795) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 13422960712) (lf 3288703019) (lf 3288703019)) (lf 141300197728417) (lf 53332690001999)) (node (node (lf 14429708439) (lf 3506487) (lf 14429708439) (lf 14429708439)) (node (lf 3691405347) (lf 109963645616186) (lf 3691405347) (lf 3691405347)) (lf 99135164195684672269221896) (lf 1925283)) (node (node (lf 2214846487) (lf 3375461) (lf 2214846487) (lf 2214846487)) (node (lf 12416622761) (lf 136354743648356) (lf 12416622761) (lf 12416622761)) (lf 53331750395977) (lf 8389501005)) (node (node (lf 8412526037914533249156) (lf 14362001413) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298010295745849426076) (lf 66526963769417) (lf 8389615675)))) (node (node (node (node (lf 1597603) (lf 2089087) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 1187975) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405495) (lf 16711885001)) (node (node (lf 401425) (lf 3195157) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 17046839422) (lf 1433647) (lf 1433647)) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 14564139145) (lf 3178821) (lf 14564139145) (lf 14564139145)) (node (lf 101167217803412) (lf 138551351017536) (lf 101167217803412) (lf 101167217803412)) (lf 1679437) (lf 6913040457)) (node (node (lf 1318945) (lf 3252619) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 51132995624981) (lf 7449960495))) (node (node (node (lf 1122439) (lf 141304359002361) (lf 1122439) (lf 1122439)) (node (lf 6789194545579406164104) (lf 14362402902) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7084410014100092207262) (lf 68725987057693)) (node (node (lf 10134659219) (lf 3359011) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 100067638165556) (lf 11745452199) (lf 11745452199)) (lf 125908377247941) (lf 12986944728738600517712)) (node (node (lf 120409073901723) (lf 3440973) (lf 120409073901723) (lf 120409073901723)) (node (lf 101167352037526) (lf 126458065109076) (lf 101167352037526) (lf 101167352037526)) (lf 14832771277) (lf 598057)) (node (node (lf 2886000675) (lf 3539325) (lf 2886000675) (lf 2886000675)) (lf 35738221977645) (lf 990910679573102740) (lf 140203773452495))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 17046757502) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421881) (lf 123709890928797)) (node (node (lf 14295670933) (lf 3457327) (lf 14295670933) (lf 14295670933)) (node (lf 106114751783081) (lf 109963377180726) (lf 106114751783081) (lf 106114751783081)) (lf 127007083520195) (lf 9445746397716005191840)) (node (node (lf 10537361557) (lf 3178845) (lf 10537361557) (lf 10537361557)) (node (lf 101717107974313) (lf 15705260138) (lf 101717107974313) (lf 101717107974313)) (lf 14966989007) (lf 15772246187)) (node (node (lf 88255274378863047984037892) (lf 12080021509) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021021) (lf 999917878962077846) (lf 203417839091762))) (node (node (node (lf 647199) (lf 3227913) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 14362484822) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545760) (lf 69825498701855)) (node (node (lf 7896026205551422750854) (lf 3227961) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 123157785346106) (lf 1482805) (lf 1482805)) (lf 7969930299079227113608) (lf 6778560549)) (node (node (lf 4228112411) (lf 3408231) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184553) (lf 136354877866086) (lf 136902151184553) (lf 136902151184553)) (lf 114912858317001) (lf 139104127639781)) (node (node (lf 30239724216359) (lf 15033171973) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244527) (lf 14564384981) (lf 2072701))))) (node (node (node (node (node (lf 548883) (lf 14020088513050138345532) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 15436128358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956087) (lf 14564384969)) (node (node (lf 1695889) (lf 3260685) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 15301640209) (lf 11879686315) (lf 11879686315)) (lf 4765294659) (lf 123710025195727)) (node (node (lf 12416458903) (lf 3277117) (lf 12416458903) (lf 12416458903)) (node (lf 29140480991253) (lf 138550948364346) (lf 29140480991253) (lf 29140480991253)) (lf 1663051) (lf 1892455)) (node (node (lf 10805829787) (lf 3441003) (lf 10805829787) (lf 10805829787)) (node (lf 34638710399019) (lf 139653681234026) (lf 34638710399019) (lf 34638710399019)) (lf 941365585509941392) (lf 139104127590605))) (node (node (node (lf 303109) (lf 1720444884026638398) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 12214255623) (lf 1384489) (lf 1384489)) (lf 106115691372703) (lf 122610245001371)) (node (node (lf 1712273) (lf 3211543) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 109962437656616) (lf 3154468903) (lf 3154468903)) (lf 55531042086981) (lf 8265145767599913156766)) (node (node (lf 972878685320429704) (lf 3227975) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 34638307581975) (lf 123158724870216) (lf 34638307581975) (lf 34638307581975)) (lf 6241787981) (lf 8121016393)) (node (node (lf 12953329823) (lf 3473785) (lf 12953329823) (lf 12953329823)) (lf 103366643761306) (lf 12544200349672429731860) (lf 8523735087))) (node (node (node (lf 9740205138888510980100) (lf 141304358772929) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099802157192) (lf 15301640199) (lf 828759099802157192) (lf 828759099802157192)) (lf 35738356260921) (lf 123709890978005)) (node (node (lf 46732801122323) (lf 3162407) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 117659824472116) (lf 16040583343) (lf 16040583343)) (lf 47833655337027) (lf 123710025212121)) (node (node (lf 2214830107) (lf 3391829) (lf 2214830107) (lf 2214830107)) (node (lf 31339772813353) (lf 14631485526) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 67627280850987)) (node (node (lf 11476967587) (lf 3473791) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 52232641372183) (lf 1144045712696787118))) (node (node (node (lf 1679493) (lf 3285391) (lf 1679493) (lf 1679493)) (node (lf 129205167055019) (lf 12214255633) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744825) (lf 9298167940976811344076)) (node (node (lf 47832447049751) (lf 3473717) (lf 47832447049751) (lf 47832447049751)) (node (lf 864788446912512144) (lf 125356540198966) (lf 864788446912512144) (lf 864788446912512144)) (lf 127008023044291) (lf 1925349)) (node (node (lf 14832378013) (lf 3342687) (lf 14832378013) (lf 14832378013)) (node (lf 136902151184567) (lf 126458870415456) (lf 136902151184567) (lf 136902151184567)) (lf 14966972615) (lf 7315742797)) (node (node (lf 125906229436579) (lf 12483338298) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472861) (lf 66526426882133) (lf 17181909176)))) (node (node (node (node (lf 1335429) (lf 141304224522429) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 16644087928) (lf 100616656707747) (lf 100616656707747)) (lf 34638576148511) (lf 15101272277)) (node (node (lf 1433759) (lf 3211535) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 15704342545) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 140202833862871)) (node (node (lf 10805747849) (lf 3350935) (lf 10805747849) (lf 10805747849)) (node (lf 11363464596172608782356) (lf 117660629778496) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410416455883) (lf 1612349146650951718)) (node (node (lf 10671579287) (lf 3457393) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665770) (lf 5704933395) (lf 1067481769849749676))) (node (node (node (lf 1351813) (lf 141304358756543) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 12885426183) (lf 3288670245) (lf 3288670245)) (lf 105015911309487) (lf 120960977551514)) (node (node (lf 3422724115) (lf 3195163) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 123156577386536) (lf 7449468967) (lf 7449468967)) (lf 112713432342723) (lf 9371950412022486253726)) (node (node (lf 1270031589472165906) (lf 3424585) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11437260579666835849238) (lf 136352864600136) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315628109) (lf 827465)) (node (node (lf 15100813469) (lf 3219847) (lf 15100813469) (lf 15100813469)) (lf 35738222026797) (lf 121510599237829) (lf 69826438324271))) (node (node (node (lf 368657) (lf 141303956119745) (lf 368657) (lf 368657)) (node (lf 58827831877675) (lf 15704342535) (lf 58827831877675) (lf 58827831877675)) (lf 35738222010401) (lf 121510733455565)) (node (node (lf 10537312403) (lf 3408169) (lf 10537312403) (lf 10537312403)) (node (lf 4362477615) (lf 126455917625396) (lf 4362477615) (lf 4362477615)) (lf 56630687883331) (lf 141302345490593)) (node (node (lf 2214830101) (lf 3539285) (lf 2214830101) (lf 2214830101)) (node (lf 66524279136297) (lf 128657222615126) (lf 66524279136297) (lf 66524279136297)) (lf 7449747535) (lf 13355992209000575352874)) (node (node (lf 1400995) (lf 1105925) (lf 1400995) (lf 1400995)) (lf 106115557187757) (lf 12617996333166656798742) (lf 909393))) (node (node (node (lf 918828892453732484) (lf 3416479) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944578930204834) (lf 12885426193) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197728441) (lf 9298154428528259072156)) (node (node (lf 12282159251) (lf 3408183) (lf 12282159251) (lf 12282159251)) (node (lf 3557187619) (lf 138550679928886) (lf 3557187619) (lf 3557187619)) (lf 8486466157489704943750) (lf 1892547)) (node (node (lf 8117414157133615939732) (lf 3490145) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288703145) (lf 139653010145376) (lf 106115288703145) (lf 106115288703145)) (lf 1712209) (lf 68726792478765)) (node (node (lf 125906229502117) (lf 13422862408) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697964) (lf 53332287332425) (lf 140754200232120)))) (node (node (node (node (lf 1597575) (lf 140754468700348) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 17046741118) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672815) (lf 136904298930377)) (node (node (lf 1187857) (lf 3326223) (lf 1187857) (lf 1187857)) (node (lf 15906218149) (lf 16912449553) (lf 15906218149) (lf 15906218149)) (lf 1630403) (lf 122610245099727)) (node (node (lf 14563844233) (lf 3506497) (lf 14563844233) (lf 14563844233)) (node (lf 103915996881045) (lf 126456722931776) (lf 103915996881045) (lf 103915996881045)) (lf 129207314800843) (lf 130857387475110)) (node (node (lf 14966579351) (lf 3424627) (lf 14966579351) (lf 14966579351)) (lf 94905178124557991190806554) (lf 1744981) (lf 7449960551))) (node (node (node (lf 188423) (lf 140754602934462) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 14227767303) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551866527) (lf 68725987057749)) (node (node (lf 5570224147) (lf 3211553) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 136350717116456) (lf 11879702695) (lf 11879702695)) (lf 117111747322053) (lf 53332690018337)) (node (node (lf 120409073885339) (lf 3244363) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 14631469140) (lf 105015642742935) (lf 105015642742935)) (lf 14832738507) (lf 6778593321)) (node (node (lf 1335331) (lf 3441021) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 120960776315028) (lf 131407411994831))) (node (node (node (lf 630813) (lf 1157564758855778496) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 16912449543) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238779502624) (lf 139103053766813)) (node (node (lf 117110136283283) (lf 3244331) (lf 117110136283283) (lf 117110136283283)) (node (lf 91880723694654925561987088) (lf 139650057355316) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 98531217821735768159698950) (lf 141302345375905)) (node (node (lf 6241361941) (lf 3473751) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023593) (lf 15034171488) (lf 66524816023593) (lf 66524816023593)) (lf 7449862223) (lf 16040943819)) (node (node (lf 29140078370853) (lf 1187973) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 122060287959238) (lf 1007699))) (node (node (node (lf 253959) (lf 3547567) (lf 253959) (lf 253959)) (node (lf 3020251173) (lf 14227767313) (lf 3020251173) (lf 3020251173)) (lf 141300197630113) (lf 69825498701911)) (node (node (lf 14429905047) (lf 3522871) (lf 14429905047) (lf 14429905047)) (node (lf 3691405331) (lf 116560715481146) (lf 3691405331) (lf 3691405331)) (lf 110514274869385) (lf 1053968771944300706)) (node (node (lf 4228128799) (lf 3391845) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280873) (lf 138553766936676) (lf 136901614280873) (lf 136901614280873)) (lf 6510223437) (lf 8389500973)) (node (node (lf 8412526040113556504708) (lf 14362386518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808193998979228) (lf 123709622509781) (lf 8523833451)))) (node (node (node (node (lf 873787397950718084) (lf 69826438225983) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 11274616839) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691405487) (lf 9150593986187843240136)) (node (node (lf 663569) (lf 3227925) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 98967321215016) (lf 3288719403) (lf 3288719403)) (lf 46734412128323) (lf 140202699612319)) (node (node (lf 828750302433935496) (lf 3227973) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 103366241058964) (lf 139650862661696) (lf 103366241058964) (lf 103366241058964)) (lf 5167996997) (lf 6913040425)) (node (node (lf 53330676293663) (lf 3375481) (lf 53330676293663) (lf 53330676293663)) (lf 855787295844155546) (lf 46734814781461) (lf 8523735143))) (node (node (node (lf 1237127) (lf 141304359002337) (lf 1237127) (lf 1237127)) (node (lf 828759099802173604) (lf 1785863) (lf 828759099802173604) (lf 828759099802173604)) (lf 9371810785588751483038) (lf 68725718556749)) (node (node (lf 10403094675) (lf 3178789) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 102266661453876) (lf 12819226795) (lf 12819226795)) (lf 7822338331541218279556) (lf 12986944728738600517664)) (node (node (lf 120409073868947) (lf 3178833) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552431766) (lf 128657088397396) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906513101) (lf 8120770601)) (node (node (lf 3422871587) (lf 3359103) (lf 3422871587) (lf 3422871587)) (lf 35738221977629) (lf 1761367) (lf 140203773452463))) (node (node (node (lf 1417361) (lf 3195139) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 11274616849) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421873) (lf 139103322218701)) (node (node (lf 117110136348821) (lf 3244337) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766697) (lf 116560447045686) (lf 106114751766697) (lf 106114751766697)) (lf 118211393167559) (lf 9445746397716005126304)) (node (node (lf 12684861595) (lf 3277149) (lf 12684861595) (lf 12684861595)) (node (lf 12416639157) (lf 16644784248) (lf 12416639157) (lf 12416639157)) (lf 16040730831) (lf 1071986469458493610)) (node (node (lf 95119098552483) (lf 12080685108) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138605) (lf 122060220711062) (lf 2039929))) (node (node (node (lf 647215) (lf 3260681) (lf 647215) (lf 647215)) (node (lf 7315267629) (lf 1785873) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595480224) (lf 69825364418639)) (node (node (lf 10805764245) (lf 3359035) (lf 10805764245) (lf 10805764245)) (node (lf 33538930286643) (lf 125356808634426) (lf 33538930286643) (lf 33538930286643)) (lf 936859236700815496) (lf 1603340847750348836)) (node (node (lf 6375596059) (lf 3424615) (lf 6375596059) (lf 6375596059)) (node (lf 16711688377) (lf 138553901154406) (lf 16711688377) (lf 16711688377)) (lf 123709085573325) (lf 130307900350669)) (node (node (lf 56628540153895) (lf 15033475168) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244511) (lf 123709622509769) (lf 1711436586065690716))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33ce33b882499e31ef44194c75842e31d2677c82119db31944b44ceb85860252674c87112d9339e4a6880310ea26ea604cc09137d33961b087e899c7336c4894ce18cf61b0c66fc54f104133761b987e899b726d44714cd98d0a17624bbc9b512ed3116622882299af1ea438748ed91da27044884cd590e2268a456c9ad1159334e4d189a5122933462f087e4999f06642204ccd904a155c41148af935e22ba665c69913f1332630887ea998f1c645004cbf997e2382662c3d30745330e2e48555104133063d28820997f21e44df8824997b0f641d14cbb804e00941e0831511c2238c65d88e4996b00a40128cb4997721e44378871137e244c4db882308a61f344004cb986c21f9a65bc4bd00dd32d62c585a8996716a44f84cb186c20cea657c3b11005234643988d0995b1a5c28b863099571e240374ca986fa1f9a653c6370b5932964d08ca3936a26ca650c601193f213c3f24c9d8bf61faa64dc5fb0fd1326642287e6992f211464ac3730fcd324e30287e49923009c01282eb06220ca4647cbf311c132363008c8b90861f92644c6730bb1321e1ad833a990b1a6c2ef4c8390961f9a640c6470c5523ae43b88ea98ff0c4463ec8e318f721bc63cc9a10fc131de1f2806e98eb0d7419e4c7390ea253262fc8451096317a638c94d18df25c44744c6d936a251a635c3770fd531a61b781ed047d319e4cf8c65938226fa631c1ed0631318634c85de98bf28543f88a1098bb26fc43c899f0fc1232e4ce88ca98b7212c62cc3670fcd315e1c788ff90f223fa62ac2ed18a7009c012831098a30d9c3f44c4389c6310a627c4bb0a0921860408861111d313642e88ad025d312e3be8814989318443f2486190c222bc0974c4792aa31164d289c4924f26744934c438bf2176a615cc2b11c531061b0833c987f138c30285da91b322cc4c588d8987b0bb41db830c987715040374c399086186c3f44c3787be01ba61ac537186930ce2fd85d89267122428f850d095624cc4d6891c97db15a45f64c2f8f7e15a404a4c298ec61d2a5ffc76b0e912fb6163809497cf1bc400f4bdd97fe2da43f98b5716da30a45ee8bed17ce30a43158b5697bb2f9c5ee8c2917fe2da43fb8b6f0fe62db45ab8a85148a27fc1ee83db00de30cc316850f185e20ea619cbff16d22f9c5ee87f716de0e6441d4c0f8dd230ca5f6cbed10312f9e5ff8b690fe62db43fb8b6f150a2d5c5ee8a45181e10d45f38834985b1e5c5b34c278a7218ba5eecbff16d21fdc5b78a45150a2d5c5ee8c0f0f7e2d9c3f98b6d185220ac40b83dd13fe0f6c03788130f0e309a5eecc2917fe2da43fb8b6f0fe62db45ab8a85148a2f744168c2f0aca18b41cc881697bb2ffc5b487f716de1fcc5b68c2d0f7a2d9c41b883d17b930d629c8812985b2ffc5b487f716de1fcc5b68837107a2dac6148b570c562ffc5b487f716de30b45ab4c338dd6007a618c25b074930be21b8435012930b65228a85027a02543df8bc698532ffc5b487f316da2d5c32a8a8513fe195c03783db0fee2dbc61483a1051a2f9c40a4c2997fe2da43f98b6d16ae195454289ff0cae01bc1ed87f716de291421b8435012a303c3f98b6d16ae195454289ff0cae01bc3fb8b6f17ce20cc3de8c2916cd30ae4da89a0985320543c48c278e322d92612c0e701ca308a4c0c9911301308e101820517a72f4c0054c21818a169a600c4370d4620ea5ffcc010eba2ffa60fc3a3183b06643154c1b827e18aa60cc7d7094a17942d24c1783fe0ca260ac5cb0b4e3016604895097ff2ffc6024c1389962c9a602cc050c622d5a608c5e10bae2e42602cc0104ce098c5ab8a85148a27fc3178c0f16de1fc45b68c050cae01ba607c69f0d3a0252606c86f11c60c3a605c7591069302643c894497eb002c0ed8bf4980b19543174c01950a27fc5ff83a7180230145b787f116da2d5c1ee83db0c5e301e32a806e980b30045ff83a9150a291421b8435012a2d5c34e863098032ffc1d383a9150a29146008b6f086e10d404a851716ad300e1ee8be498031fc45b683dd18012ffe5ff89ff148a2fe2600ca8513fe1fc45b68b5707b6144c0374bff827e2d5a5fec88f17f7016c430888290b7216c0054bf98de61bd400f4bf780162fd602d885b135a22025f9c9c111d92fb63fb8b6f026e04f45428a4513fe2fb404a869d0c521594287806f0f122d943968b6b17e320f44194bef8f7e2e7a5f6c7f716de10d409b83a1086a2a144ff825b058201bc3c38b650e5a2dac5f5c83d10692fa63968b6497cf20f45df8b6a97cb1e143c1806e97c7145c5f0c69d0c512f7e1e683a297bb1c845b54bdb8822208a5ecc77117af0f044004bd589c6175a5e9c08110be26bc4474bd1911e02025e7c0c501852f363ff8bcb90e226da5e4c369024d2f1e3908b66978b03dc2ed4bc389762c9a5e0c0dd0b712efe390872d16ce2ef63728b6497772e443f04bb98e422c5a5dbc34d0fc12ed61a68bb38e422ba25d8c721159d2ebe1a98ada975b2b6c5d5c35715412ea63908b3c974f17845c885b309762e965d28b490bea2c8a5d2c5eb0bda2c9a5d1cba115b60d4c55e4ba186920d345604b9f97322e765ba8b9b8e322df25ccc72d172f1c845b84b95969617ac5b24b9197222e4c59a85eb16712e4e2f885e716912e465a08b510bc62daa5c7c02d017e05740a0808300dd) (q (ReplayFast.packedGroup 6 0x19dc41048078b1618dc40385a68dfb1bf454a8db11b39201e67f88069b3b07446d58a610c3a36726d8c6fd152a36c41bc8a649b6307646d7c38114c136b6179832a9b57029405082469b4b0d8418c46fd8bc21bf443789a11b4936a61fc84111b4f11fc1e98a6c9b4b074405280a10e6a29841238da386861f826d0c3290452114a6cfc59110b536461fd832a8dfb364453086fd0e6a2a526cdc761103136662c6858f17ed1bf66c88a6103b229944d98995128e074437e8d991b3629f43028d9c9b3717846cd8a790c22367639b8a749b37162c2d480c5063936661b08a690e6e29d4308860514f229f42c58a910bc216a4062831f0756365453683d91532365e3f9876b100136563fd82f30fb9364e41e88129b23074405280a10e5a2a541c08246988b0ca462288f09193002c464885f935e217a5fecbfd01010a06140827d08b5363e175832a8a471d3c3a585230a1935d605280a306a60d246ba8a709b1b187453a4d8b875a11526c4c35305da0eb41864d878d322a026c2c6730c552206440805a9b071ccc53a4d8187820d4c6bc8802979b1d945e689a290bb131424d84fe90b7217442d4d7f8d0a2a026bec4cb0b9135d66ba8a689af726a463985a69af326dc4388d7793461f826bac429090135ce1e088029ae302e409743f1892214d426143ef87e201a41f74335838a0cd418e4d6f8fe2200c4d88879137e2f6a6b6c3631ad7085c1224c7787ce31da6b4c3630671359e2718b2e9ac7358c6b2c65f0f0e204a6b1ccab102620543308c769ac31cf43928b2f09c62df26afc541097d35762a084c29ab7356c55387311651356e39e872f156135665a587191699355e6ab8a21154e025439187bd1565355e39e8a35012a1c943de8b2a9a9b35243c387891a9935564f78d538e56354639b8d4f940e1b945014d4d980e01bc6a5c3e7102d3526409881507ca301a6a3c6310c52177c06086570281301e32b8c069a8b10a441b4d4186f606cc0934d3f87c60c6a69ac3530fc134ae2f38cb49a530b741224d23841a090a498c9911261345e10b833c9967137c2ee4c9191c2264e43c89930fb9317e0fc832898131044679492d854a1162471cc6d1341233e20388228b8b28342e283430fce17141a188e28b8b171450688cf0fb21f5c0148027004a27b44ee831111d221d43f2894d125927b61bc87e6919f233c471492d8bc2185465948e3941a17143eb8029004a1fac2f086150c3a186c30489f113da27f44fa85a9128a21e44a888e3142a1fdc33b8a090b92132c60448e38b8a1f5c01485e1004a283430a89f10b52251c437892d0c1227d430d89fd0c3a27b4011883d142234d42bc85c709e9233e50685c518be27a43ec8027004a0de41b6838113ba27844ec831111c621bc46789131a4628543fb8407141232440ff8c098dda28122e2ca0d0b8a302467d4d0586861fa2680c87912a21722604c5c5141a34141a18c0913d2213c425884513fa284450a8d011a2e27d2680c3431a4933e668987fe98130d0c69289f50fd6178430a861d0c3633e44f889ed13fa251c437896b1a02284441e8a150af2302433b844b0d8534061e08d009a2731944d84d0593ba17141a18a0d0fd6178430d860913fa27d469589e9109621145088a150cee34d22e2ca0d0b8a34a44ee8ccb13ea1f9c013802506da2784175831111d221d44a687e519f3178430a8cf8999718243f24cbb8ec21f522e2ca0d1a5227740718ccb0b8a34144fe884f1092210c4f48a11142a32ec1fc8d129a0b171468289e9109621145088a151a2f19dc3f585e11a69341669489dd004e00946a08d3f0c2a18744f889ed196a345c682894d10de284443a896b107a23a450a83150af2302433b84490d85350e43c89bf19e535062f08d3f8fd6171669489dd004e00941b6837f070227844f489d905d60c4447088e310f221bc4c989bf119e244c6918a151a7617143ee4d23804e008c16a8237064e20f469184529a7b19dc69d4d178052009c0128d169a0b0f0431b8d04999728344fa8ccb1a49341601380251a09332e3048d2913ba038c013802506da0dfc4f089e905d60c444708879137e17643398d3b1996285269dc407104934e633b8cf3188f311c2e44d37934a2552694c3791a521f9a699cc050b9134be4e089509a5334cc4f48d2906f2213c425884513fa284450a86771a5e1fac69ac6150c3a27c44f68cb50c6e15e44a48ce90d7934ce1bc87e71a5e34a4695c3790052008c6958a15187220f44fe8a110fd6185430e89f113da32d431b8579128e21bc496896b09ea171c35e4d2b86f2038c69587eb1813185430d89f113fa32d46048cf29a630de43f74d2f8bc234b61bc87ea9a570fe42038cb113c134a64fa8d2786f2349630487ea9217020420d88931316242a691c3c1142131fe013802505d631fa690c3b10721337e2a68cde994f00a40128ca6912f0f3418c486d810221b444b48679126219c4b186829a3f0edc1c84d1d827e18c268dc947136a25aa68cc3430fd5345e471894706221f6c2d44d15891e13b2689c40706762782688c2eb0621343e1ec88189a1b04fc1d44d0b8f622082684c36b0fd5341e2f087ea9a0b0c54681cbcb1005321e2148c8697972f2c4724d018c6e339c65a4cff9796252267ec2cf10c133ee1a187e699f332d44f84cf7883a0cea67ac4330745) (ReplayFast.packedGroup 6 0x18cc04380830d921aac3118853152a17ec6eb498d937e27044c64dd7953a2a643f88dd70fd60dcc233846f14ca379c4df88791362200c1db8c7a9baf29a454e87f1010a020c53884411a7626fc43c89b110060eac1d88c7a90a7361c04380830d921aac3118a851afe29a46f08a99153a217433987df10a637bc6eb846708de37d43f085e10bea29d41bd8df314c137d63f8899f10f226fc412841118f537ce05380a10e6a37c628284bb1511375e42e8d7f14d237bc6c38de115322a7433986331be21f842fa8dd714e937c63f880a50146267c4d0887910de26fc4d9882510060fe41d584789bdf028c0508343069229942fe8ded81ba04a26f5cd13100537a668988209b971ce453a4d7f9bd22a5442e873914ea35fc6e54de990ba17ec3f58d87153a378454c87f10ce618cc1b3836114e229941e08803136221e44df8de7904225ec3cf8a910dda2a326f2c6bf1006378e651896a9bc3217404380830ca2196c3554dd790ba17e405380a30142049c09485d51b4f16c427e4d7f988603e45f3494785d60c3243ac4490d7d2176030805d10ba21d434786990cd121d66bf885d150a2a7443a8a790ce618cc4a38a691b4e29d46eb8a951bc21c843728a8c9bc32a7442e88751afe2a14319894714d219cc53c8da714ea375c54a872d1511375e3028dd7151a1fac1b5872514c1369e6e2896910f226fc6d38ddf952225ee3fb897a9b4f1b9c3978a88928f2a7453c86731b4e1f5c3fb8a911bb22a546ef8a750bde37144b5886f128e169425286e71511377e54e87f71522375c5468ddd8dce376e38c8a889bb31ce453a87211bb2138c5464dcb8e422a326d3cdcb151a369c54a873914ea138c6ecc0a70142181c2814da79b962a3405280a31bae29d46e2896910f226fc69d882514e20fe4208884b1b4d375e05380a109c618142814dcb8f3e20844df887912d2371453a8dcb0e422a546eac6050fd5372e3cf8821137e21e44b48dc514ea372c53283791b9f1c8454a4dcb86860bac3908a950c0a1f944258a711aea07fc6d74dc58bde36ee2bc86bc9aff35fc42e4d9586da29a26bac4071a760ca4674c9c511e32694478497f934a25fa2d5c0c50b55339607b812690eb2174030805d0ce21a14337485d94f219cc3198087010629f442e8a9d0d5a1abc363864b0c4621d46728dbb15322a5453887f10bce371c3f0899f134221e443789bf1366209440183f908020eac63dc3a314d92176030805d10ba19c4344866e90bb020c0438dcb0d4e188c53c8a7d150a178c674858b0ce618cc05280a3143a275c42e88411b9e371437486eb0dce007c5488dd5152a375c24084830852108c1f18a6914da29946ca8d7518f626526ebc119021a030a6eac37f10821f9a6e2ca8d14f229f46e58a850bc619cc3198dc49ba7006400d86f69b9f1b946e74dd192a626d44ca4dcf951221046db8dcd86fe1f9a42ec85d152a20f46e686ed0dca2f9c54486fd1b9d373653c8a7d150a178c2c58a1d13ae2a346e686e90dd6007c30e8a75099617244a88879128a36c40628dcf818604343f34dcd951a29e453e85e31b8b2a246028dc514e930162c584cb094a172460285a49b8b029c0508dc5092e124c27f4dc5814e02840438a1d00c2275c27784c309fd21765388a7914fa2a142f180a501421f7c30f885d1a6a1f84532834306ae0d345308a69048e09140f682171b8921762f1858b014e02844cf89a110f221bc4a889470b9221742d24be7943a275c3778be69b9729e453e863301460284363887519ca2a542f38dc70fc2268443789471b6203140904dc7814602841a181269b8b37145464dbb94f229f46728a9510ea19cc3198dba9b8b1c6c5444dbb8bce162c05380a30142049c090837b018a29846d8894510f225442e484c50e7e36ea674ca7914fa339454a85e710ea18cc05180a1024e04841a180c50fc2238c6d849a399d2268a6e0c3ab100533966728da38d921f92699cd331b613396043808300c201743568671182b20f43f2487594f219cc31980870106018402e8ce5150a1ab43388c15152a20f443a4c1594fa178c071858b014e028c0508c150b9603144a88dc510f229944a2899f0b4a34d424d8a7102520dec6e04ce581c629e453e858b0ce618cc05180a119ca2a542f385cb182a25440628879133e368c0944ce594f218cc33986c910eb339453280a3014201744eb887501de0db4070812890eb038c53c8a7d0b16029c05180a10106287453480fd05d6006405e80c102520d0c1c0837f14c229c46e388f510ea25642e585d10bca37262628dba9b8f021402f832d065607fc1fc840707f62a3454e8a6d106a0ea43da826c99cb028c0508ce51b8a2a541bc81289b8b038c53e858b014e028c05085e70b96254443c89450b4a126c09483751b81370e05380a10a093706530873f0a0a29d26dfc0a30142020c50e80fd06be04a2672c0e314fa020c50e80c5017a03f46728a950bce30562c58c149b7b34bc4cf4dbb8a0629d26dcc58b0b49323e647832a9b070294050836b1ad525ee3cc882092970d9c534487386d60cf237ec6fd152217840628d8314f236dc304861d14fa29d42c584a50b52252c439897b0ec61bfa6dbc72d152936d61d588189b0718543098d83152936ce1bb87e69b63162c2d34dab8c96205a48cc51b0c6121de43b89189b3b))) (q (ReplayFast.packedGroup 6 0xbb41758ad89bfb17ec2db4ddd94aa02526edc71d164537460af862e911b26b44464d958922146a6c3c7dd1ba21722637c02d006216ea4dfc83b1066108c42c4759810203a4449898b11551bf6176830c8d5710cc1a0466f8cde2a346ed89bf0eb22a046ca865114f2162c3258a850bc619bc54685bf014e028450e80870c6637f453a84cb0d562a7437e867718dd1aae6ca86ab1b0e2fc24dfc6ab0eb219bc5468d951502192c542865114f218cc6ee8a8d010a021c54887c50f2e2fc454e87f70cee20844df89c112d21bf46c64dff8fe61dac3ff4dc98fe236726d4c7f10ffd36566ca87590cde16fc6e48a8d0e4636a453a4dc99b2a19bc54686110e4629d26cac6ab014e028c02e80610ce236543ac866f151a16fc05380a1143a021c3688dc914ea376c6fec5050a0612cc2774dc98cde36be3918a8c8cdf1bb43374d958c361b826c1c771094a25263ff8cff0b4921be4d28948900b1ed441946fd953a19dc6e2466f8dfa1f9454886fd1b922a643b287f30eb22a04355863310de29e432387eb1b0619bc4228a6d14e20ec440289b3136a244c6d78dfd1b29360e5428a990eca1fcc54e867719f225ea437ca910dfa372454c876500c21fcc02e86330b2e19c43ff8843109e26c454e8a7113821e644df8823080e29a46c18a610e6221ba6e4c7591502029c05086330c9619445428a790fca162c2f1883d153a1e643fb8677104227144df89a5138225544b485c91b4e372237eca810d5637fc3728a890dfa380c05180a10fc6047a4bcc9a512f1380e3f386f90c3a38061c08d5a9bb31cc4530475994fa376454a86090eb137fe043806117ce1bb46f04dfd87f20fec41b884514e137de42287e897f3101c6fc475995021aac53e85d90bae020c02e89d7143a021c03080f11bee2fe43ac81409bf71154476832a8ebb1d743184df985d635cc1a28de69bef2fe424b8918925f26944974df58bf22f526f8c5e11bdb03dc2ec4de7936e23c41954dd99bb229f247bc91b11ed378600d80c11231375e3fb88229b971b9c5cf4dbf8eba0ea26ddc1ed047936a605380a1143a021c2818505096213ba4a5c0a501460fe46d4894b090136a605280a31b5136be1a1845305aa36ba6d3c5e91b75263e4c8898e9b0f021404386e70dca1f12471c8e30b4931be6f785c8929b2534637830e9adb10044114cf58f3e132c63dcc471041313e1958c25065122464488080981f33b435f4c0b92da1b125e6c8411a8925be4b8896e8cdf2a043378843152a1c84396886f151925463f987650ffd21763f087f3179919be337842300ba018433886ab143a017c4eb88590eb22fe409f86310eba0e9c4a883f68eb31aac04380610eb21d6e00d813f12311d6650e89d717ce2a3438c8c0f15111b263978a748cdf19bc35580850106017c02e883b07420e8c3ac814300321b223acc13f0eb119be407885d0d56021c030805d1076361c3ad866e90df1b94544485d901e1aac043806100ba19b441d875b8eb2006c09f863107521d6c28d4759810e021450e89d717ce2fe43e246ab90ba35b454a89510d551b263ac826c8d571aac5348da7189e3784041806100be01741fb886f14da33d42198623028619b400c86c9010a017c1d08c0b04d921be6f08a991b4e29c43558a691ada2a5442e86730c6632bc4d9886f12d6379c43c86bd0af229d4308887090f31784438c36d0fd51aae6d38a7110ba35b454a8de11532313c3558a7d0ce618cc05180a1010e020c02f805d1b7e1b244178a850d4e188c43c85e10bd229d44a88a6507ee0f04175834518f626dc43888e5061a0c3c06285b9025212ec1c08a8903b2298243cc87912a3028c05083790c2a37b243cca711532029c05180a100be017453283f707820bac1a28c7b136226cc4db887910de21c44a8896b11ca1af41878579018a29d430885030242131407185ce98f732bc63d4dbf9ada2a546f9885c9b4f313c6b68a95108a378454c885d0ce618cc6df842314da1fd46e58dc7100629941d583731b4d372e4d9886f12d60dfc3f485e10c22183453a8dbb150936fe6278d6d152a211405280a306fe12026d3c0a5014611e441784829adb35b46df8a7110ba028c05080dd06e204a43098dca9adb1aac53e8dd7150a17ac3198de1153229946b689a110de26cc4cf887912a21ce453a8da70fae1ffc396876515121b9c5484da78d5629f442e8673014e028c05085cb0b92038c26286131b4e04826e3c7f5076e200a6b6cdbf14e21aac53e885d014a02846e3834906aa29a453087211ada2a326dfc6ab14fa21746f889b310de26846df8a6506a6371e3f0872d1b8d36fe6f889b310de26843558a7d189e21745408689150a17ac39c87e114ea184c6df4dc78bda2a246fa8a749b7f0d346e38a6901de03746df4df18c66378454c8caf14da217405180a100be275c54086230e7229d43098df110120eac1e08a6501ba04a42dc831f074e0dd425d81c703e537c630980a701421dc46f84caf8fea32ba6fac0a7014212ec30985049be718543f24def9a5e25a26f3cd8715093786355885d010e020c328865b0d4d375e42e8d878c8e2a02627c6ab10ba021c04186ad0c8e1aba355c6ab10ba35fc54a8c4f0bf2372a627c72d1512029c0508739189e29d26bfc5fb0fc9214e40181d9137a23ac18646ab9afe361c6f0885d0ce6) (q (ReplayFast.packedGroup 6 0x289600c8a24946b1fd46e387ff0ee22b32518cacb158e17ac5694a2d876e1fd43b88a2917962002514c1d91879289606b8a21863a0c6c14a81f2943b14642898621098216ca50dc2ed06a207641864a1387f60d2c22949d385e60fec1a581ff0652273e4768452900f178c40349c1909a358a4dac5e51809007e4fb801e935b27cc4d649a593d626924cec9e31339266e509899a933327fc4cc4997941e265a4caca17132926465058990931727bc4c5497193be25c24b2ca0712c9256650189589287276c4a1494193ce250249ec9fb127926be20e8cc4812b275c04a493b93ae24ea49ac9d5126900f6015803c80672744019490f8042243a04cc02f1ca9012e15a8e42808b00ac02540238132008a01ac0990089008e01a8022808b00d4022409593a6025200bc0170129005600a80948027004c04a401f947a007a4d6ca39003d2696518801e933b28a400f499b94b2007a4ccca45003d265e52a801e932b297400f499194a2007a4c5ca35003d25c6512801e92cb293400f49599492007a4a1ca21003d2506516801e927b290400f493b943a007a49aca1b003d022e045801e8113022400f40438086007a020c041003d00f601e801e806700cc00f490f939e007a046c08d003d00fe01f801e80b7243c02d400b921e002a040c965010121a64b288689177259445d48a392ca228a443c98b110d21ae4c5886a90cb262c4324929931624a2490c98b124121fe4c5887e912726744494863933a218a47ec99d11f9230e4ce88c291532674454489f933a227a43ec99d10f9246e4d7893491ab26bc46a48c1935e230244ec9af113924264d6890891a726b446948c7935a231a452c9ad114922564d28894920b26d44ca4531936a14c2480c9b51201070e4e081c28177246c05d48dd9236241245ec97112b10ace4c882b28fbb266c3ee489993321f7244ac9970fb916564a18594912725042ca4531927614c2445c93d0a610ace46e82b2838722f40e140bb913202ea040c8950101221e449808080b7222c02d4885910a016a435c88700b5002e435800a90d321a4005486590ca002a431c8630015309601b8c24984700e46114bbb97762daa5d3c7df174d30263fc8c088fdb0e043f64e158702393a6b0c3651c2934d639d8d6098ff0d2463f4c2f8bd634d25edc043185d03ae01b80ea8347026c0d141a581360692066c025019924ce3fc8bda85af027416b41dd804e0772074c03701d1082601c8208840f00e4103420b8072082a269c03b09a5135e01d84d689ab00ec26a44ab805212aa2bdc029126512a601484a8895b00a42564047813e15ea011c023008d01160118044819700940654ebb8fe22f5a75cc7f110452ffe3f98bfe9cab0a2472a4e599096396275ac373112d390e0528eb49abf0dbc7214d15808634526aec0311abd2fb60188d5c89df010c27744eb808613aa276c04309d9012e01e804a8b0b029c2c24589814e16222c3c0a70b0d038601680e085c7029417142e1814a0b82173c0a505cd0ba605282e8897f010c5f6421f8082087a07ec03f01f90b9601884be836b029417240a3814606d2111c0410445089602082248443010411044c38062130a260c031098107de01781f683e700bc0f941f5805e07d20f8c02f03e1395e0168e569b2b14d46ca43f180620fc275bc1e103d209b275ac28705c93ace0b686711d6301b41fb4eaf8092049a756c5170c513aae4c688229d531c6459d4ea78e5a2cea752c72f16413a8e02485029d431fac30e878c9d3f33b43614989932226224d9c9b30fc13a7611c84fe9aef26942f08d769d3701240944e998efe1c1274bcc5d1b913a567428b409d271d543174e918e722c82472c9a511c9223e4478b411d0a223c73bcba9168126164da8984911f223c59087230e5e3a0c59e488f86fa392a441c7f11cf21eb4040888f135e220c73b876f0eda016a747c04904893a3625c8704936726cc4d04e8b8dda2cfa744c1b308f13a1e5d48e858e5a3a0e3728b3a9d032f9440a4e7f84c60e82446c88d010139f6146826c9cf71a3c41b4e798c7a0f244014e7790021ffc1e483c70c76016a73ac2b1055e0ca2739c4191ce319f44124e6f82ae0c3a433c8670101222602d8965111139b60b586da9cd71fcc734c7651001399e65189529ccb18243f44e6392f6398668989509cbf1fc4400485f90be002a48fc99d123d397615182a10651396e062830e9cb30f4c40a4955934a25542e547ed8c3a1fb272bc0bf02ba038272ac1c703ed394e024811e9ca3072c1d04e4f809218740934e4d809214124d9c9b513662002725c61d0fd539262c186da9c8f07441234e458f522082721c1ed112d390634c883a8f1b1c8c590478b8f1601b43c64e3f842e0ce271ec2f308220e4271dcbdb104638e62008ada9c6f086c1a04e3580d601a43c74e338ca2205c718c62b0c520a640af8c3500dd38be3f08dbd0b9d38b64db896d0c7a200c0a886be9c571064714c6811049389e5578b6f15fa389616a840108a5388e332866300dd388632f866100dd387e33a86c30a96172270ec46f08c60ce270dc06b00da0fb270cc199087d385e2f18db89c2b109c709c0f30675384658183b11631383e1a582f307f60ca24cac9950fb933ae0208cea9c1b10d441a4e0b805a00c42dc4e0994820252703c43b106d381614883ec9c07) (ReplayFast.packedGroup 6 0x32fe14c83ab18de17ec6fe85b30fd203140b4854306860fb4037830f129632fa2d1cac90b462d5a6bdcd7b0fc13c563cc89329de723744e545a396c60bb477985a31e2a2ab47c683551f2a19f433d8b37147e29fc39a85f116b21f844d0899f1352336c632896f1f222f44448888d116a3e644824f9d8c7218d45fd4f9b86aa3d961768f649f332cdc2f88a7f147e27e41aa82ed0b1a163c43181d31b120c4437e80c90b3a0ecc0d18bfb1f2f15dc3624f95955a0d5459b85f10fc2267c632873516b21b9c4bd8b5c9f271e7c4994f918826208c3d78f8f8dce2d726ccc1d303ae36627c6cccb16bd3e2e2c6858f10b53dde31a8f769f1303dc0914f0384523b9a779caad1e06168c7798d7f16bd3e1e5458a4b17f93e1639f8b289f07284c1b68af09f0303142dc4f5b8bfa37b2781cf030ce63d6c2d18aad16be3e046fa872916b53e0639f8b249eff068c3624f039e062d8a7bec56f0d792476446891c9ef717f42d94f039eb63c0c78dcf1b155d3c0e7ad8b611e062b227bcc4bb1886138c2dc81010a013c0e781872116bd3dde2ba86bc9ee30eb47b54f6d845e114a781cf151eda1b942f08e0b05da2df45598a8d1e0617d41aa89c51656239425d85b30b72388c0628789062207443824f6d9eda271466a86e51ee13dd639e8b2e9ee71ce45534f7196fa2acc7b7c3550fc13db678a86e51e053dae7a48ab69ed30b542294f6781ee0cea7b2c3b31ec7075c1864f5b9afe168a79cc57916593c0e4128821080225ec79c45a38b463c0c7ad4f618b163c2a7afc8251caa10045778f5d98b22c727adcb63168e2b2478a8ee90dce0bb459b8b5d0b163cf477c4d019a02267a7acc96f0d793d5e4128e551eab100455e8f5398b22b02775c34305da0e141b6837f15c62c447758ec7075a27144e588e511e221dc6d086fc9ea321944554f479e8e2ce42f28b269e8f178c2f48b209e073d1c7814f4f90ee272a7a6ce5508220d1c0ff8f4c9e8f2d8c7a38ac89e9b33a47734f479e8e2d5a7a5cf2515c13d2616a835108a53d1e5a382ed0b2e3c545568f23162210041a883ad19e63d164e289c31396239448088771e870c3c1c88455028e02b40b98f41825e033444f88b09e7f10441954f3d8f52241479dc9c310413ce63cf8a07151a2c5c7828b7a9e07168c5b08ac91e062d8a79bc4bb16653c0e7818b511e6b1cec5554f039dd23c0a799c61309f53cc64128401154a3c144bd8ab49e371cec5b54f03955a3c545ab89fb15022d7c2f583550fc2267c6328825104210045888f0516ba1ea477cc6e516b51a964bd8f028b472d6435283850b463be478d4f2f882a104c5fe4d439a86267a781ca0f152a3c145c14ef99dd22d1c2cb8f1516c627e451f8aad15923be40ec82ed16223c0c4e288e511e222542c885931e562b8c208834706521bf418881fb076a0334796c86511413cae62c8b109e530bcc7854f278c2a3c961b687e89e47185478c4f21913e221278fc09f01361b0a782cf130cca198c77acbe518ee20522d1cef507f23c142d18afa9e373c7c55645a38b461fec5ac8aad15922d845ae8f1b1e3f1cd45af4f1b97e20b1c3da87b916b63824216843b16223c6c5714e09950238222d1c5a317222cdc5a38ac90b162ab45af835505da1f8478ec9051341168e66885a29e370eb477ec2d513a5168e2d18b58801712ac00589228b472cdc2d18b4692eb18743f245a387f2162c4fc8a3f14fe2ab45648b6103b20bb44c987dd12ea25144708a1b0b462c442d2842909422b8c1a38efd03f623dc19445a38c66204c40b876107561bfc2d183129e0b2bec59b8ee91e0a2d1a78cc37f0fd13c1678a858b16c62b244128f0113853bd677a88371e0a2bea78bc36d0fcd3c1678a8f0515913c563fc8b629e0b3c1459b4f139026205c1f38be49e0b3c145ac4f1188261d62787c8a911213c3672a8f0b920a270a77ec2ed06221bf406480c707560ecc4318817110a18cc77e4f09834621ac45c4f078076154426a800b12553c167748b63155a2d1c77c8b110b163c044e18f039caa31645714f0185da241277fc6351dfb129c2d24ef59dea2d7a77dc8b503453be62008cbf14353bde4578bd09deb2ab4779c73516b13bc635f8ce10c6a2ff2777ceef06ae0d4c54f4eef954a0d545604eed9dda0d3c1aa8abc9ddb2a7c1a48aa09dd73bac71c4a1b875a286a775c7f915f53ba65b18b570cee2d1a773c2f30651097612e875e9dcb15742b385029dc73b2c24b85da9dc30fec1d884529dbf1cc45524edd8e6a2abc2f58aaa9db715dc2b98bfc9db32d3c5a687f30f2e1d2a76bc997134a25644ce8991176e32946cb40df81be0f8418d4ed5955e17d45534ed38326050a768cb790e6a2aea767caed160a39545c54ecd8fea1fcc5814ecb808600fc2ed4ec98ace13ba75ec7f316b938e671c8ebc9d8f10042088ada9c73209472a8e389d8b39544bd8aea9d871e5c3a44ec18326050275fc08701061ab275ecaf31a762b6272ac4111049393e5808ae905e610441c74e43811e1ab2354c02f005a0c72352c6a901221a926b1c08d01121ab2662c7f50fe22c22616c4b109f930160cb80fc94bb30b45b44a598e621cec5ba4a5581420112528c7650ee22dca526cab7160a2b4c5168b7494931dc45ac4a4595ce28a455e4a418b7205ac2d94a3d81f20cea51cc7f515f5)))) (q (q (ReplayFast.packedGroup 6 0x3f447e7866f102e0eac315812b12960e426a5c6571a953f464fb8c931aa93f3e6a68b4b1926356a7e0c81510260f943378c071f7627da3b9c9c511ca074c01382ed0ee6104c20089eb14e229bc51788911c623edc40a83ab061e031c7e047738ee63f3c4f58a711f6e38c27e7c9cb10ee3db61d68f688ee727144728f9f1386240447882ed102a0eac1878391018e04bc45888a901d60cac3b98b0f1f7a2b6a3b9c9cb10ee3db2115c8fd05da20844e289cb11ca21dc7b28773082a3eac11586fd0756205c40a866f1f6e14c47b08fcf1a9a332c4fb4fcf96963eee1bf8e648457105441089c511ca0bb44e4896f1386240447881d91f8e08ac40b83ab061e0e440b9817b06563f3435f85e11e4a29a47dd4fcd8b3a2252115c1d910422714478866f04553f26409866f1f913f1e0e989cb10ee3eac03b8071138a23947b28f9f05da314c4e4896f138624045388fc71f6e205c1d58fb3061e0e44063817310c6221431a85770d813f1e4e588771f56270c48089c511e20bb440a8fc307562b6c1c8817b06551dce47e877308223f1c4a585311f9731647dd4fc9902a204c1f28c0700621c145014fc7904227144e18901139621dc7da82ed1f863b1a7e2c22f0fa93f0e7b08fbf961e3ef63048f248ee723f441089c5138624044e588771f6a23947cf82ed18a61dcc1d586fd061e0e440e980c7025e22c445988ad116a068c7df8fbd14323f067d988629f7f27244b78a6f10d618d466886be8ee723f441089c5138624044e588771f6a205c40a866f1f6e316429887731406278c3728f4d140d14c637c85309f7b271447881d9045708ac62c8ee71f772b9c4f18d4c9f7318142824fb793d6301c3c4873116293ed64728f9f05da314c4788401075a114c37e830f072208a40e980c7025e3b9c4588fb310c63c5c5134fb38b1a225247eca6113b623f43398677155638c432b8655070a18242ec85d701ea03c40a086310ac2125428d86f51d9523f617688fd1f4e2a942008825138a14241a187e90c123ea45554509939621dc4e18901138a23941d68401143e276452f86fd1f563eb42844fa793b629843cc8fa69f631004284882491fb33ec47e4faf8b16172a47ec8fd082a20844e58877138a23c44ed8a6105da3eac5528d4d1ab631643f28aa10c0a0cac0738aaa9f570eb40cf845491fb20844e18901138a23944ed8a610fbe0bb47d5805504e60ecc60388131f5a1bf41898343018e23f41278ab50efa1fbc30e8d5a91fb0e541c7812f0822100445888fd06b13eb61d989db14c20bb40ed827715620e3c6a6840115493eae4108cfb143e276c4ec8a6114be142455287739a9a14c64ba8d5a8a1327144728f9f138624041768401075a32fc1c8838f0dfa0c3c05681bb025e22c445988c310c621ac0ee84a10c6a14243b985770a613ea62c588949f4f361455a4f9f85da0ed477bc0c9061d32fe4e58877138624044e288e505da10041d68391071e0c3c22980ad025e0a7c77b46a58b460e1435287f90ff62a7455d8b8d168a2e1c3288dd110262e2c3be873516f11a962d18cbf0d4a3e7a7d2c017002601027d0c30f02920e427cfcab91ef32e247bc8b770e521b945bf4f99915e235412c83951f2302b40974f798e6a2e227afc7e10e6a1ca439f85e10bd62ddc5bf8b311ef22d4a798c9a11356336c48088771bbd1a961c286a5142e2a7455d8b451716194440b88131c620a6439a8b791a9a1df47cc83ec8d4b1a947198b409d83068c3604e338e762aa26efc2ed08020eb47cf46a58ca231bc76086a506aa0d4454a8b1b171f353452c46a59d82194440b8813053231bc1c28f310d4a19cc719862b0c5201840438a95171e1cd42dd8a890efa3652352cec10ca2204c6378385104a10047af86a50e6a3e446a6877d1bbd3e463288c6f15123c144bd8b729ebf194440b8813053231bc53883ed1c62057c0b4862f0b76158c6ca877d1e8b3b7c58a4f318ca2205c1d58c6f05da27147a188e51c4a2c6c37e8a951a9a07645ba4ec18ca2205c1d5881318de0bb41c28a61156e38c479889c51c4a3bbc1f38c77186a150c3178ec10b753cc63288c6f14c238c43398f309c4b239466a830f0fc203142f085b6997f168c65f8b43171a389433b8d7f16a538965a18ab91c4a3d147af4e25868e38927a2cb431e863c8c58e4f43939621dc4e18901138a23941768401075a3d0a712cf2715dd32fe1c28cbf153a37445a24cbf85da32fc53c89f3155229dc51b8f450ce619f433d8677166a38c432a8c071f221cc459d8d4d0f122c3420083ad1f423894411891512262394480830f07220e3c05681491f470aac4304fa1875a0bb44e289c31396239448088771f3f0c3c1c8845308aa02b40a382cd019a227c4484f9186863992712c9f314f220541d58c771c4a2c32718c8171c62204a7a2c9f314f20bb43988b3b1a9a2c3420083ad06a23d144124ef5815a3d026c2cf130caa195c77a4cbf85da0e14328881710260a646e880611f2237f465f8b8f1b093746328881710260a646378e331ba21df43c3806f1f33057c0b4862f0b763e562b18d949f23194440b881305320eac1c2805d14fa3afc1f6862b129604ac6798f8d9de60e426e8c651102e204c14c8c6f1c6637440b4806f186a18bc760c0bf1d81374614c865118de16dc2dd86110a86130403784911ba1) (q (ReplayFast.packedGroup 6 0x17c43f089a1135631b466d89010e6a21dc7cf8f6516f2353458f83ad1b120c3c0e980c71fbe08ac7d5812f072108ae1aa85f10fc2268466d82ed153a285c54d8a5b142a1cd45bc8d4d163e0eb418780c71b12074c7b28f9f133e34bc1fd83fd07fe08ac2848b550cea162c2e585c901d213347a84fdf916222cc431886b0c6a3682115ca9d142e1cd45bc8d4d163e0fec578809701ee3fa43948b80812f1cfc599405d80ba025c1158a6113b62adc7ef8eee9fdf03dc7f44feb956219cc33b8aab01ee17643038733154d3f7e6a68fdb8e5a2ac2115c097068601741a3835506a22c6c1158aed1fbe3fac7ed8b509fdb286410d85df0d2e3e927f5c825138a3f961768fa89fb73e9c07b8fdb1fca3fa630384e30bb5286610d84e91f4908ae17683f9045628644108a95141e352c6a48be51f5b1e645c14b8f8b2e3d9c5c84a1993862bb47b3859f96a208ce2c5890484572a5450786731c6208ac6a4409780ba0bb411984450b3e3eb45c785f10fc226844cf89a919b631944b78c531f3e3d9439a809714323f9c20a84131de219ec7f44ef18be23bc27f3c2ed0be21f844d08cdb0622031c7b28f9f18a626a44b7899f18ca269c46889011046209433e867b1fce3fa64468bd1116a22047ce8f9783463e5a7f3c2a505560abc11b8397025e1cfc458887d00452e3e54a8a0f171d3f7e339867716a23f7c7d34fe58e3e2df27f1c32b15d93f8630385d69fbf03dc2ec86071fb71cdc5974fd985562ff27d6c445004e07640e981d71f4e17c43f089a1133e26a466d8c6512de3e7c04b8a191f82219440f841508263bc2284c5f10fc2268463685089433274450c8d4d148d21962f887e1133e3194412867b0cfa208c4d08cdb1f3e24040e9802705da219401382ed0c6a3664482409793aa025c6a68a8690cb3f3c432858d120921964328863116622440978fd89f4f283c54a8d4d16e9167e1768a6113b62adc6a685f115621f844d0897719b63e9c1888f010b3e1bfc3b08d489f4f17c43f089a1120229844ed8d4d1562287c4ec8a5f1f5a07547d38fc09fb30aac1cb4fd7875604ac1c84fc18be21f844d08cdb1f3e267c6328c6d1042208c33e867b08261426446889117a222047ce8da11f9e218a119c05d0a12252c7e086730cfa19ec33b8233163629c45378a2f161e17c47e9881f0e6a282c3f089a119b63e7c48082ed102a204c1d5863307220e3c7e78fa29fa717c43f089a119b63d947cf89a912de27a45178a6f104638ec209888d17a222d44408f9d034603dc36285d90aea181c5854fcf8b1e031c6bd4da18b1a127c2d2423388020eb402e850904663f6c37e423380ba14247e0867d0cf619dc200894b1046368433982329b430bb41d68da111fa3dae1768a5315263dac4708bf311fe0cac78780b307213dae1768f9f061e031c7b54da1933e26ac5f988771b413dae5298a931e1e3dac4774f0f865639d478780ea8467165c11985e1172217c47e3cded15d908ce7e388eb13561f841198aec9f8f0bb420083ad1f3e0c3c063823315da289c53387e113423dae48083911f460e3a119c3ad080208cc4758cdb1356244c3f08f6a84670eb420082ed1f3e0c3c119892f922a3da2119c92f19aa1f845298a9316a203dc2ef85d9098a181c5978895004e36642cf8575046613d27e0c94b104a10542098401163629bc51789e90be21f844d089a919b625bc7cf8f651de33bc40d188b5116e22347ce8fb799be1af24a5c9c519aa1dcc58d88fd8be21f823b9c9c511ca272c43b8401075a114c117c22f0df914261768a5f143e2adc55285f108020eb428487e1104620944d0867d0cf6336c4808f9f061e0e441c780c71f45017667d805c84572044603829308f5017647e822b0ee601744a586771f821cc47e9494b929614c47e9494b902a204c1d583e50cde1bf460388e118ca39547eb405d91fa08ac3b982ed070a01744a58673103e3f1c7db8903122a3f3c40b83ab07223f56095862a9f9f195c7b68fc89f8f20541d586fd19b6244c7b487991dbf1e7c58c86ed162d252e1c2805d11fa1dcc7e38fb7138a20942008edf12962c5276fc8fd1f6e271441284011dbd3f264f58be51f853ede47286fd07560eb47db88169f8f0e1440a83ab0dfa23846328fc68ee707440ec87731fa63f223b9c77303b20e147ea867300ba19f45058fd880bb017402f866f07da205a505ca0b1f9e1e246038e309f9f282c71886571f9d3f660ec8fd9162a1b947eec79f162d3f6640a83ab103e3f647edccdb12263da27ecc8150756075c0e982ed1f3e0c3c06382d50f321e9c229891312020e441c788d9825e236412c4fd5870a3f1e78b8e3892971df44bd8b188ee70764176894b0ee6105433e8fc69297252c7e9ca0b1fa62a243be87991521282e501877d0f32282a7e9cd4b1a9a3f3e5f28fcb8f322dca4a5cf611f811dce4a586730cf619dc3b9494b939621dc4e18901138a3ed44a54fc38f322c624a5c1d9162a0bb47e18adb1e9a1b9458b422b91fa08ac33986771f963f3c411893307f23f544a58fd31faf31644f14fd39f8238c44088c0705263f461bf847a9f9f271447286fd07560eb440b88150cde3edc2988fd11f9d3f2e115867711fa07647e9882312663f544a58fca9fab208c2008fbf1c753f4e47e81d9045619dc33d867d0ce60bb44e189010ee6) (ReplayFast.packedGroup 6 0x16742d0817b0b96402280ec6812013332c5a44fff9e362abc80e9009150627f417683b720423ffc41150218f5e1ecc5b4901f8dda2d9a80ecf1b155e290c4fe8a83200640261a88b13068e402280dc2ed203322544db500385da0edc7f58ccd1fff27144e188e5194624047cf8f651b8e0e4431f9015115a22027f5c2ed076e221c44688b31f8e371c400863f0c82220462bcf6504f6315c4704fc785da26dc4d888e511fe40541c84d0585da0edc31b8dc7136e26c447288ff18ca0e441c78823104a33cc15586730cfa19ec7e38feb0bc23ffc52f8a1f110e22cc68290149fff26dc1db8fff068e0d448018adb202f40445874fff91ca0bb41878ffb8b3222527f5c6371b8e26c463288250cf619f441183b705da23fc1c782ab072226ec4b789b711ca21bc6518ca720163fac52f8a1f110e2f44459812f01920c4c2d381bb1da13fae43788250cf619f43398823055633cc47282ed1fd60d1c1a88fff1ff62b6a807c0c906253ffe8058fff202229ec4438bd11166403a808c6091bd93ffe5178fbb14753fae437900b104a19f43398823055633cc47282ed0dfa3e7c7b2901503a622c47ff86090a6217647d980f7144e218a7e3c67b0cfa19cc31b8dc7136e3354472886f05da0edc7e38a5f143e2adc4468bd10be223f445f88af20163bb40978feb00aa032437c8313037607727e3c6371b8e26dc4728597076e40442f08b910be2294c5498bd1115e40541a38fc6a02b0bb47cf830f2027031c09750118c6e371c4db88e510de0bb41db8ca71ffa0d545298a9317a222bc805900f825e0324806c3130b4e074c768500b8b1e031c2d34ffd8c6e371c4db886f194e26ec4b789b118ca335447282ed076e23f437e8f9f1eca0c3c5298a9303a6031c7884b8f870a0174662841108022e3c7fe8b13201331645724cc38cfe330a803c5550b91311e33f8c471a1540162f08f249ffb3ff478b8ec6a00717847a54ffd8c6e371c4d8841105da3ff4800c58b13253efe7a58fbf1d8d3d2e7dd8f4a9fff28ec53d8f109ffb31647fdcfbb15c12e3e2008413082210541fc87fd070a2e3c5578a5f143e2adc5508aa50c6e17c46e389b7136226ec66a8c6512de1f841a1854f1ff319dc7fbcf6715552e3e2088597171e2b945b583551fee1f845dd85f30e522c9c7f78b669fef0d5417683b71342267c6518cdb1b8e0c3c7dac59d13252e3e2008413082210541fc87fd070a18dc6e389b1137631944b78fb506860d545298a9316362bb45c78fb70a9f1afc41086bd033a153c23e8481111a0a4445a83f5028a068a7dbc3f90cee3d9c5a84fb58c6e371c4dd896f136231944db8cd511ca21bc2008413082210541fc82ed076e1bf47cf8f6518a60c3c0e980c711fa294c5498aed1e223d7658d8365171d3c462d18a0b8cf63eda2d1c88d1e222f4202ec3850b46017456b8a9f14ca2b545058ac51ba21cec5694a0b95aa2a7c5058ad31ea23d747da8acc9feb1e7c5674fc18f322b427dac73712ea2b0a7aecacb13be29947b483ab1a9a2b043fc8f5d104a27144e588f110ee33ec229822d1dce3c5c55e4f69902e20543c48c069ebb19dc56387e50c0a2b0c3958f558dca2b3a7a8c4111ea9282e3fc8ad515962a7c2f88f510e6a29944ef8a9f159a35345608eef0fc2267c4d58c6510ee208c4128673141620541d58f689ea32b5453289df08022b046a6873515993c464408da110bd1a9633b8fae80bb168c02e8b6d16de1fe45578a8314860e143528b1308020eb41a88f5114362d947ae88231e22272a7aec6e50dce2d9c3d48b689ea30d441d684010ff20bb44708cdb11fe31944898391071e208c412845502fe0aac2ab8147111a22d40d24f1190ee389a352ca8513fe35343988b6483871e645b4405d8d4a01740e18b8c9da316342c7885e991322345e8889110c622047ce8da09423072c1354865882a3c420e1cab903860d545c4834715de0d447ae41c38ff22ae40e18b8910ca2c742008ccb16a633cc4e289c31396240443b8fab1f6923a64708cdb18ca33cc4128b530ce618242ec853101ee2bba432cab9038637345c4453191de270c195882501c632220e1c7f9152e295c2f887e11342336c0e18b1d08020e1e4328d88838717c43f089a119b6284454b8a57088a08ac37e8a11152e17c43f089a10ff2111452b822b05da070c482422b8be21f844d08cdb1eca3e7c4d4896f133e31943fc81d310ca3f0420a8413103e3bc20e1c58b16a611142f887e11342336c7b28f9f135225bc4cf8c650ff2284454b8a5705da3f9c1fc84150822104c1c38ef115de19ec1b280f70a120cfc0fc81c280bb1a942d1805d0ff21fec5c38abb04562e2c4ba8b330e6e0b42115c7f90ff62e1c55d83550be21f844d08cdb04562c7c50d82d18dce2de2115c7f9153a285c6a68ed080bb017455d822b17160b441a88531163d0b467a88abb04562e2c54d8a5b142a0bb42988b1f075a332c5aa85e30b163c5c57882d11f3e3d9437e830f03a6031c1d682ed112a264c4818915128a0e447d58ff485a3178c1d682ed11c223a466d8bf311fe31cc489832b06520e447d5845508a603940fd814705a23fd67ef812e9fe7162c5aa4ff1963e0fec5784f51957608ac5c58531163e0fec78b8af0929b25346d84531953a285c6a6853116f108ae54e8a9b14b6285450b82ed06aa))) (q (q (ReplayFast.packedGroup 6 0x2aac6828bfb0ef640e63738ab09a0b229c6828bd11a6e155481bc5cf0b9202dc0744ff78ce619dc7ad8aaa8e8b10445508401082610541fc8aa5143e276452f83650e8a33ee2f58ff68e8b0edc3f089a1133e26a46518cdb18ca25bc6e38e7910021bf431d82832039008e5c7838500ba33140118cfb0e8940d630a87eea0670c4c06690318156164c2e5501d97f640745e84fbf8d86387c2a5859301d2173a3a2c05d070a33145c7802306aa0d0c2088b4115da40943a28fbf1362319441090310df22962818cb750dce2e0c3d4902d8dca2df2804c7a916f93efe2f08b4108222bb41fc83b71b8e20043198f6716a217a459788e70ee22dd23a2c05d070a33145c7802306aa2d042088aed204a100458d8a9314a628341a18413082a0fe417683b70ffa1d144728d371f7e26c44dd8c6512de153c319863b0c7a4022811c0c50b6d3efe1c28cc506860d545a087451a6e23942088aed204a1004209841505da0edc6e38e790c6618ec811896918ca3efc410502386aa2a4c5298a0d168240268118613165e40b444e8bfb201240be0eb8312a05b22dc5e881a3205315c4361502386aa408c0628fff84620c4a7dfc385198a0edc4008dc70c7639e45a087451a6e23942088aed204a2a4c5298a0d082610541fc82ed11062e0c7b38b51016207643bd831317f621ac5e888a10aaa033405585ce8e8b104457690251526294c5068401082610541db89b7138a38b46828dc71002208431d888317f62e0c3bd80b18dce2dd2011c02319a2100420880b114de316453340b181621d12449c413082a0bb41db867b103e22445e8886317f63e64285876d0e9102c647283b705da0c3c2008411016226ec4b788931ffe18f40a786bf0ce619dc51486151f7d3ffe05889bb12de26c463288e51eca0bb46298401082610547ff901d8cf6282c66f863b1e121b0a7ffc8e505da3d94629888717a222e45fd81a30c762e9e76d86c481630edc47282ed061e3d946298dc71cf218ec058474588021d14449ca2f1e4628da3a2c74511c226dc6e3863b0c660edc4008e791206100420984151ffe2e9c6828893203a3c8c4f4501d9b8e18ec1db88011cf210541768bfb04f635c61ca812f0172264a449c40113e22c344498fbb16692e9e2008413082a0bb41db86730cf619dc5e88d7113d23eec4fa4a2995be404459a4745936e371c31d8633076e200473c89c51206104c20a82ed18a61bf47b2830f174e08dc0e98881018a28dc1ca88d31bfa096451d87451b91008e2088023136e33545148a9314ce1f842f585f50e5229ec5398fef151528a61db82ed004626dc472830f018a28a44dd896f1362319447f8cd51a6e1004208901d0e7640a2815c4bb0e0940a62f08b4115da2c6c5ba85b90976295459785e906ca2d4407b8124a03b0edc176830f080210443f08aed1636407431e814f0d7e409e1b28fb6a03b1f845a083b70dfa074c176830f1eca409c319863b2039409e2088aed14a6104c20a82ed076e282c5e88f9912f6409633986771eb62d42011c2ed076e371c73c86330c76396c01188e518a63d9418780b190d6228406680b11129408e2db8b40a03b396c1768c531eca21ac45083b7061e03145fd8413082a1f845a08a5317a219ec2db90099682033405880ab0bfa172c5a84e5b85da0edc5498a770e6a2a1c72d85e10bea239c5394e5b8fc2268466d830f018a16ec25d8e2f8e7e29ca6b8cbfb04f63f541ca4ba7938a240c6e3863b1cf2104c20a82ed076e1bf47b2823703a62fec444839517a2236c33d825911062082011cba7004516562008413082a16525d3c2ed0cee32445d38a0d18a617ac63e4c91807600dc52985eb1c5d2e9e2df8dc70c7618cc1db88011cf20e1444985e1172217ac2f48b2f149a239e25d85b291a3074c5fb48938cee240c2008413082a0bb47ff8d0517f63d9413d88e1072a34bc097887d8b2602cc2e540239b8e18ec3198e790802104c20a802316a227d451d873516962e9c2cac7e11342336c7b28bfb17a219ec6824023880210441fc8595004628bc2798a268b2b27a44f084f386ca3d9a105c4b50b65008e4e289031b8e18ec1db88011cf2104c20a82ed0046082c35988210b2a0e5413d84f28b2b105417683b7192208da279cbfb0f4a2f4211bc2ed1eca0c3c43580ad116604ba105cdc70c66104417683b70416105420984011cf2371c31d82ed201234145fd8c911ec9008e6e3863b0c660edc4008e7908220bb40118d7104172bb456f87e10bfa268466d8e5b0b6d008e4e289031b8e18ec1db88011cf2104c20a82ed0d6620844418023072a09ec444886b11b6096400280090b29008e2098411082a02e409788b1116621f44658893110e21ac0048d0b03ae3d9413f820b11ce234411b84f3004535c64818401082610541768fff201234145fd827b1ae20e52682c9c512da22dc6828bd0a013104c20a86730cf63d6c5e88b4117f63e6e63e8f9a9fff27144b688b3115a221c45a867b1a0b337c0d186c2971f0bb402e8385198a2e3c5b78abb0c6e371c4db8fff06aa0d445c58b1f1f7634127ffc6371b8e26dc66a82ed070a331447e8b8b199634167d48b54971f0bb402e8385198a2e3c6828aaf1e363ffc804835116263eec5a4858b0d023c2c412500985da0edc80e8825138a270c4728d37194624041878dc70722) (ReplayFast.packedGroup 6 0x371c4d888ff18ca0e3c4118825199a0aac33e8fea90c3371c68988248aab15544308b3692c31e7c59e486185da0edc31b8dc7136e239462986fd1f3e3d9418781d3018e18dc6e389bb12de26c463289b710de104c20a8a3f14fe33447884555966e104c20a8ffd0be22d7a011cb8f00462aec5a28555068e0d545788f27171515565c78023168a2aec54d8a1516de0bb402e83b7070a33144b08e5b0aaa2e2c43088e111d62fcc47f89bd07220e3c6e3880104f618ec43588b312ba0cac7938af092bb05ec059812e90c32d142aa8b8b070a331472d82ed076e0c3c43089b7136223c447f8391015a2d1406686151e4a226c57888ad065605ec0974861876e0bb418780c51b8e18cc4ae4555968a1cd45bc886111d626f44d58dc70fc218cc2aa4861968a0edc39a8b7905da0c3c0628c9b1b8e26dc66a88610fc1326e1db82ed061e3d945a28385198a396c54d8a150c6618ec71288851206227c819839092c32e3c0118b6f00ba2aec04b8b8b12c22d1262bc571099213d25e1c1850cea2f424b0c6151e4a2bc41fd8f19163d257630a85b690fb05f411b4097968a0bb41db873516f2025c4db88e519aa0c3c3f080c510c317842fa8f370b71025e39a8b79168a371c319809711d626ac3f085558bc217d44738b32812f0edc5a2873516f20bb418780c50b7612ec04b4023971e0e1402e8cc500462abc59c855510c20d541a88b6b1e462c4a430ca8313fa290c17683b70df626dc4d888e511fe31941878391104620946668149015a40840bf88608df70bb41db8dc7100214bc62b8643029a055c1c8830f11ca240a2aacb3908022c4c2aa83551e462daa2aac4011626104457284150aaa31645b546438c8621ac4af455596720bb41db873516ca15544db88e519aa0c3c3f080c50bc21cfc5e185b88aab2ce41db873516ca2a0c4fe82ed1b8e20043198e25120615540ab830f11d626ac3f085e10e7e239c59345558a5e0bb41db864312ba2584456805b1eca09ec6b888e080472e3c176805d076e0e1466280230aaa2aa452f89d910fa326c41289c51386239465189011b8e39e44008391071e18ec13d8885113e230c37d4d05802a250a37dc27b1a0a033418981bb0df5341600280ad06261bee37d81dc99370d0c33b8aab19f6326c55b4cfb9fee3bb243ec9d914be0bb41db8e5b10fa20944e289c311ca328c48086fd061e371c1c8838f04ee06ec056863b110a222443588c311b622cc0ee812f1b2e01ee03d825890fb396c50f8a5f05da0edc33e867b10fa26dc4d888e511fe31941878391071e208c0568fa290fb19dc555867b0cfa396c50f89d914be0edc6e388010c761acc43e87e11afe2ada43ec2ed1342267c66d890118ca1bf41c7882305063f622aac2ed076e0e146628cfb0aaa0d0c1a3835506a2341441289c51386239469b890107220e3c65182ed076e0e146628dc71cf22004319863b04f640d45768a0d14a62a4c58d888510d6227c459902516a221f42f085e9165e239c5ba81d9062640ce05680cca04b2a547ad8fa19ece1a6c34b84251bb93d0600a89969a0b40d4647d02515d9155667d82ed076e396c2aa8f41181b396c17683b71b8e2004319863b18ae303441289c513862724472890112de314c1878391018a02b42db85e11e3e3412606cdc70c661f7c17683b70cee3e842e2903314ce29ec2fd8dfd0a62031460645c58b8a314c64789e0a06719f41db880118ae371c31d8e5b05da3efc4358001006e289c459832b025e23bc48083909f4319dc33990331f423d6c53d4fa18cee19cc72d8fbf1eb628ea72dc2ed076e3e822aac2ed076e40ec7a082ed076e371c40086330c76315c72d903d1b8e15543598a0d18ff31fc4f0503b85da0edc81d8f41936e26c447288ff18ca0c3c1c88825015a19f47a0503b85da0edc6e388010c6618ec62b8e5b207640f641289c5138623944808c53061e0e4443580ad1142033281dc6730cee1554819cf5b13e915566e386b30aaa3efc3f08a5299f7338467d834706a240cc56f487d90fa0334097831302f6074c2e785cb091a218a67dc2ed076e33ec56f8f211f4339e44db89b111ca23fc7d04f2194ee27c417683b71e4220944e289c311ca23c465189010656371c1c8817b0c7608da790ca3714ee27c417686771f7e2cd465186090a6133ee79085e1207633cc67d503b9e863144586503398b22c327dfc67b0cfa0bb41db8dc7100218ec62b8bfb17a21e9c41189c51386239448082370721315e1768c569e4329dc4f882ed076e33ec33b8cf3138a270c4728d3719463d941878dc71cf240c431d8d059e42033267dc32314522cd43398fbb104a3d0c5864ce18e762d022aac2ed076e26844cf8ca319b624046328dc71cf20e44412863b0cfa08da011cb8f070a017466284110802008c5508aa50aaa316455b4745937625bc35f455588222a841fc8745068633ec554841115423fdc2008aa5143e297c209841507f21ff41c28d05136e26c44dd8d3718ca25bc410854f0c7a3d9c5558fbf19c215540d185cf0b9222d42c988a501d13efe2008413082a221c45c81a30f9e1b0a682caa915423fdc50f89d914be0bb41db8dc71cf2200431d8d05104227144e488e51a6e25bc7b38aab1f7e22745fd828320653efe45388b717a2068c7df4d059cf22a847fb8a1f13b2297c4418ab51ece)) (q (ReplayFast.packedGroup 6 0xe1c56f841112663b9c73a83970f3207ec5e88ba791aa09621c3c0f70bb2181c52a8ba6800300041c385ad8e762a4a1c3c6770cf619f43fc8387141a294c5768411068e24cc7b583b31f3a1e9c5e843878d6619ec17683551e4e3dbc4d0899f19b62fcc62a8f9d070e10445138f5080031ad433b86730c6616b40008a7b01ee17643038e2e8b5b1fe41768b5101ee18ac2ec812b1cae181c52a85ad174e2c6c1d6839111fe24441a88454974f03dc1b2811f08d63d9a2d6c3f908023d9c1b28b1a800318d431c86b30cee19ec33e86730ff20bb41aa8f271ede268466d890118aa3e7444088ad174e08ac0008a3b025e03dc1c885d9075a181c2d64ba787f210047a884f3945e13cc51d40538ff20e140298ba71caa3b3c5508adf14ce17c439f4ba785da19f433d8677174e297c50f8ab715522a842f88eed0fc210444998fcf133e2fcc7874ba799c22e9c04f809b152617c46054ba78cee19ec33e86730ff20bb45d38a0d14a62bb45a88411068e24cc7b583ad076a0ecc3cf87a716fa223476d88b503463cdc2f085ef1ace175a79bc6c512da21bc478900b1e1d2e9e17685f117263dbc4cf8bf3174e0e1e115803700720cc4513422b86aa17c47b789a119b631543fc838704552e9e1aa8f6f1342336c62a89a912de335433d867d0ff210442098401144e22342ca88b51f2d014e3fc8053156e2e9c775c82112f637c63cf8ab51aff1bb45594ba78ce619dc55580f70bb2181c7b949a387f2100455283651ff1014e0298ce10ff2209420083f9174e35fc54989a31e3d35fe3fc88210e7e31c64bd879f18572e0c3768b7c8e7f1fe44128401082a0d547938b931ede26844d48cdb12de315435f86bd045f068c45b857717f5014e339867700a62d0459a80f70bb2181c39f8b2080a719cc3fc82cd00a6208c117809f01362a4c605c6c51347268c7b740538ce60b3420080531856027c04d8c0a859b17846f68b90845f08bc66a8f6f0cee2d4433980f71a6a177a117c6770ce61fe41768903045e0ed45c9839117122d4409580f70c5618c42ec85df0caa12542b0860709da1bb428d422f92da2454481867b0cfa1fe41768d7f075a0d442298391059a08bc5298bd1115e04bc80a8c71201508be7b789a119b608ba6bfc6771afe2d444fa8a3b045535fe33d867d0ce603dc2ec86070b5a294c59787a70af2223477545ad86aa3dbc4d08cdb18aa08ac39f8a3284570d543fc822b1fcd014e1fc8401174e30ac2d68052985733547b7902716352e9e2f88f5c8b5b19dc5c985ad16a12e4e1aa87e118563e7a2d6c3f91afe3d9a029c96d0cee1fe42d6805300b22e9c5a88b9314760d542ca4ba78ce637c420086731e4e294c58d80f70bb20d943038ba69e4f0d547cd4ba792da1004209867b0cfa223445a81a30d8a2e9c1aa8579165d2e9e02c80530ff216547db45ad8802104c33b867b0cfa16b45a88b9313ea28ec43045ad8ce637c45d38029004a28342d6835518e231526bfc34306ca35fa775c8b51efd35fe40f84010cf619f433987f91fa62c6a5d3cba71a431cec5294ba78802104c33d867d10c3223445a805d83462e9a011c02300ba0e146628ad710c22b145658eeb1afe27144e188f11946240479b8f27157a0bcc2088f530c2a34827a9c3b9100209ec1c74d21882218f431d8a6313ba220445687ef05e60d0c1bf832b158225746904f279e4e2b127a8c41508262f4279bcca3195e3c8c5604d7f804601741c28cc515ae21845628eeb15963d5c33b8d7f158d3cae1798f3e9dd7008c7754529904a104c20a88030ffe1af450583b90a522ff2792c61311cd3c663738ad09e230cac07185d89dd73bac5694efb9eaa2b32430ceeb15a62184565863714c6277454f8efb157a0d2c5608f11138a270c4e4886f1a6e328c4b788030ffe0ee41dd8fbb158e19dc2f1858b1c2e172c35f852d01ce3c22788c861153e2b2c7758efb157a0d2c560841115a633cc7dd8ac69df72b4c31b8f511e22270c6518efa9e2333cc4128ac70ce64042775c73b153d2186565886115a63d4477589b1194631946798825158e19cc8088609157a0bcc2984eeb959621847758ad294cb29940098017002a25c277dccaf1ea53bae31b8caf15820dfc77585e10fd13bae31b880307760ee465787ff1ea2298c4ee8eeb158e19dc2c58cf3138a27244378d3712de385c2e586bf0a5a21ac45c817503453bae6578fbb15812186565863714c6288c4ee88fd0be226844cf89a9194631944b788030ffe282c1dc83bb1dd6208c412867d0f4e2182775ca631446277420a841310c32f443ba8bfa8a9f1ca456740238046153c5b145558bd62d522a7c023155a1554011805d068e0d542a7886116ad38966518dc690c30e146628ae316be3bec7128d7110c1153e0118b570aaa0d441aa83470686008c02e854f1dd63bee7938ae29dd715541aa802316bd153e209841507f20e1466287fd16be35c46e389b1137631944b78a3f14fe2b8c5888e25200a153a712cfbd1dd135c631b8b368aab008c556802316ae008c1c2805d198a35c47128b5f0aaa3bac4d88c6519e6332c5a34eeb8c2a29fc51f89f91cb63efc77587e89c4b1cd45ac87291df135c62088401171e3cac5714cd19e3e282c35f888d029e3bea64dc16702512e3e39d8b5e8aab0bb41db855513f228fc53f8b370c6e) (ReplayFast.packedGroup 6 0x28bc58790110c123b1c71d8adb0bb21e9c3cf834701c622345e88edf0a620cac45a8b0b19b623d42f78f651f3e25bc7ce805c9a6b1fe41768385104a208471c83f9082a104c2008db50f4a2c345378a2f161622341b685ef1ece22d4587858b1a6a22544b64d358af21b0c69a81a29de31cf45854edf961e2c5c3028bd49b6b1fe42008db50ce619dc58786050bae138c3928b169b6b20844bd8ede8b3f167c5b0800100463bc44e588771b6a3c6e2008f11875a3d22778c0010ff20bb47788401075a0d4416a882508a619cc7748915186623c47ad80e306562b8a778c023000236d64258b109b3710044124a718ab616222cfc0010b2e167c5388db51b362c7476ac6151bbf0dfc3f54db5952e295c2cb87f905da20946798ccd0ce619f45a985fb1866038c7ad8aef068e0cac29888e917e624044888ddf163a0dfc76a4a958e7a2cc2538c59f0002165c3fc80231096194453888231b362a52538c6510046000442585970ff20bb41c28e6f1de227146cd88e514e22b6c30a83470b6e031406d830f1f9236d2778c65118de209433986150c5218ac2db85b30922036c06981410122022437a8d94929719cc33b894a97270bb41d9902e8b3f008c000840108222e4c58e859f1dab1cf46648b30972710044258b929cdf18544384b938ca22a5639e873116162c544d1c61111cd252e8088b5290c3158428d4773934618a22cfc36710962bba000c02300021ff442842cd8c6e23f46528dc680033c6c0008b931daa2adc1668343068e0d445768ef10ff22d7c58d859f152a3e84793459f9682270c176859e859b3b545af8001138a2e4c76a8b41156e23c417687730ce619dc5a8894b0bde0b345978aed1cde10444308328929700045c98ed5156e2d044e2894b0ee619dc5a886731526294c5068f1115da3bc4793c0f706ca2a545078f670bbe358419e842514313c4633d867d11ca3e7c7b288f110de0bb4208832903f607f45e88f9d2016168a3b9c7731de3338455b48b78aee1af23b9cb41138a23c417687730bde2e447378b2e8ee72d0455b8773129627144728f9f1eca2a4c54a8a0f141a27244b78d3711e20bb47788b2f1b8a15e47ce86c3116e068c0b8841502ea0cac57683651f5e2d447b380f7084a3fb419e4ef18ff2271447882ed1cde3d845a84ed58e763b3e390872d156633ee3728ab097272e4c67d8b5e9d83234c12c4e6f9fd23fbc737422f8d7e1af40ba822e9cdf038c79f8aec99f72e4c39d8aac972700044e28cd517262ae45c483551ebd2e4e5c98cfb156d366e3fc83511e8535fe2f48d358af2369c0a986c299f73154670c72516f9315655b86e514b12e4e328873b0e721cb45538f251561000678d800117263152638c0cd000e02ac26a85d098ab1fe4638882098171bb45c14b9380021cec67049a3832618ba05bcedb1d81014e0d18887117100060008053016e2ada430c1ff16f902de339867716a21cf469a8b2f0bf2175a029c6770ce6000402985f5016e2ae45a98b311bea1ca45bf40b78bc219dc33982ed070a1cec5568cfb15563b5405b8f5b1bea23845508ab317e610444998709065102de3288c6f0b6616dc3158629018a057405f8141092214d4187809101060eac28d8be51031014e000802310a2014c33b867b0cfa19cc3fc82ed10c23ba451f8a7f016d2186319873b0ce618ac095862918de19dc3fc838514c233ec55587e11eb617f44d08aa10b6616dc4808e3d092214d406d80d30756050440c809117ca146a39fcb0f1eb63b1a1c3c2ed1345014e33b867b0cfa19cc3fc82ed070e014c7748a3f016f2ab47ad83551ede2b8c4d0899f082224cc5f98f0f065602dc48240538cee19cc176805315722d4c1aa8f6f1eb617f44cf8aef17e610447884053870e19cc328862b0c5204ac0294387813e026c6058a5e80a719dc33d867d0ce61fe4176838713b2287c67d8aab0fc23d6c4d0899f13522a844808bf312de24cc73a8e3d110e0eb41da83b300a50e1e33b867305da0d547b7899f17e60e1c01b803914760cb47ad8a26870f0d547b789a119b631544d4896f130a2404793867b0cfa165c3fc82ed1e620e1c4118391072e0ed41558860870f19dc33d867d0ce61fe42088413103e3d4444388b9070e165656d8f5b161d0e1e46a850718de0bb402e83b50dfa0c3c1ca81d3018a09642dd87430a6a3654043874918ee366a000c0011e3508ae176830f07220e3c063817f1f450006000822b155a2cdc3fc8825070e18e431a89f9147e29fc5af83550be23dbc66a8594870f2d7c2f88f6f0e7e26a44b78f1e845719f433d89f9147e29fc5568b3716be17c47938f6f172608ac4d4841308023d444b788871f3a014e45c805c8003008c0298001070e33864bd8ab50ff220843cf8d7e99231df440c4387870e33824d1c3b51cdd13ce0d18edb0d850e1e3fc88210c7231c43fc88250802104c20a83f91caa0d542f88f271ede26844d48cdb12de315478f8ef1144e324427940018c660bb43398001156e2aa4315812b1cae19dc5558a1f13b2297c359867b0cfa19cc3fc89a3104609e44818cd50fc23bbc1c38eec84f30e5c1c88279055638be7ce8bd0934710444d18aa09acf14bc5fd40018d6619dc33d867d0ce618cc3fc82ed000229dc51b8b41166a0d547938f6f1342267c798862b12022fcc586812b1cae))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf454e80c505aa1fec6cc899312d224446e280450c3a2cca6ccc7fb15760d441d686fd03a60bb418780c7018a3e7c7b28a9b14b6285431a8fb511022444509845b008a24140cf861d0c12254c5998eeb16a92a760628abb05aa0d441d68a9b14b628542c5859d1b322d542bb86090d7a3d54022cabb153a116c7c1819d0252392c0224e5b9576212c58f82d5075a396c66d89131f06236272dcabb10962c7c1a883ad05da0c3c0628e5b1e993d5643b89729e9b16ec798c4bb1e431cf459941a383a636647c58577116a1b140bc81a28247111454d8a5b142a371411786bf0d7a2ccc0ce85770c0e21ac45c81a302ee0cac578836501ee048c06283111b32169a77ac4c71e853bae452885b098e40da72dc65116c5389e25d8df18bf216ca683c001171632fe39d8aba98e302ac0754ba78bfa16da2cfc6510b6d16564e18ca30df5000602a8023000216545b687f90b3e2e9c411879916d230363cf901e979705fc7f54ba7876e270c651880114531d943b88b690dce2d924a5c8e5061d224e0a686428b3f008c00080550b2a21542088ae506ce01542cf800090fb104431f86411e5e2e4c2d080c710ca3eba2cfcaaf1c96167a39fc88911b60edc176873e90f30edc3fc88e111d631944de88211b8e20043d2863f0c821ddc797459f8e7a2c9a2cacaaf1506290c3fc82ed070a212c5898401075a0d44713891512262444472890118ca3d9437e8391071e209403dcccd1046074c0bf82ab17a21e645d3405580021fe42cf805500f62aa431b8dc71362319427987f908222a8477586730cee4044555407b80aa167c03d824d8ff20934279c8230f3237c2126c3b71386328c40087650ee240e455a407b80020154208840115422a941b388d880ab167c000859500aa1fe41db82ed00f619cc33e867b0cee13cc31b8dc7136e26c465188f118ca208c43c87cf14f6093430483470a6121e601b803914760cc48088a268f9f0bb44d888ff071e0aac1c889b711ca3cdc4438bd11166406c2c78ed1025e074c80744f380f619dc33987f914520d1c72d8f2080f70edc3fc88251386328c6e388010c6e1d943b88b3f0dce2cea02ec889046e236c03d4055876e1fe417684150826100402a8b0d1d8e27a45378a2f0c6e371c4db89b1137621bc4728c6512de21e45058f51201a33443398677202d015620880550ce619dc2798a29049a0174513901114750936533901114f5017617683b71b8e26dc4728f37136223fc4dc89890cf610543fc8f51115e1f3c7ff80c7019204bc1ca805d049a3b4444a405d85da371c3fc83b7082a032433d8413110e22e44db88e51e6e26ec4b784011ff601723e7c2ed076e3cdc3fc8c3d061e3d947cf81d3018e224a279c637145102de5e5830e80ab0dfc27989bb12de32fc27989bb12de30343fc89b118ca20844db8d3711ca10042098415016e01545c9887d0f4a014c3e7487d8826104420a83f90c6e2b7c3d2879f1ea221b444e892b1ece033459a859318e217a481840b789e626ec4b78c0d0ff226c4632882105da0edc4db88e51e6e23fc43e87f910420bb479b8401082610544bd87a51ea2221c46a88b9016e252c3e7c7cf0d8121f631e887c997f28dc31b8dc51c9628ca606ca770c6e3cc2474cf511f66217a43ec63b0f4a3cba279c401082610541db87f91b8e39e4400863b0c6e27c453b8a370eee3cbc43587a5117220844e4896f1a0e13ca39fcc3d10fa23a22cac59f076e00043fc82ed0b2e32fc7a686730cfa19dc39f85951cb630344db89b111ca23fc1878ef5072116561a883470b291cfe200873e9e9b165c3fc8f4d104a270c65186151a3230327a6ce6f1d8d3d2625d85b89e8716442e44f3f969e1b9c5a54f37804a009c1894f31813e026c3604edb9b8e378c35e4cbf9daa000254ac09f1db5252e02a82ed029e051c18988e9872a074c12c48d98c2a1faa2cfc0010ff20bb4011859f1572297c50f884b154a10041d688d9155223a4339867b0cee2aac30490110bb22a8407183450a620cac66d890111ee3e7c11589cb104523a64258aad154a1fe42008825138a287c4ec8a5f1fca2aac474860906860d14550901101ee34d434d8a55024a049c0b180a291d30bb41d687f9080220944e18901071e272c43b89c511ca1bf47d582771f612366000859f15720e1446c86730cee2ab455586510bf630cc31585b7031e030406d814091b3167c01180011572212c55284010ff22094556861505da1fe41d68401138624041c8812b0ca218bc31585b70b6612442b180d31b2a1bd44a1459f80021fe417680230b3e236452b8a9716862a5458e8401075a0d44798867d0cf619dc5a988e9129618247cf8aef197e24cc298890104553cc61a88401075a1fe41768825138a272c47288f110ee1bf422982291dce3d845778b531e4f0db46924a95952a3b7e1bf8e4a9c73038c7d74db58b16172246cc84b11b2272c43b8f1b138a23c41768b0d1b6a19cc33b8b0f202218242ec8ec715b6038c1a3832a9b6b36d471c8ef10686392a71ccef1138a23c43fc82ed1a6a2b6c7a6832b162e038c61f8f61161d36d6763836d1c963bc269ac36d1c9523663fc82ed1a6a19cc33e867b0cee36d420083ad06a20b5441184530f4e1e6448a891311ca24047b2830f0dfa0e441c780ad0292074c46c4db58ff20bb458689e914de) (q (ReplayFast.packedGroup 6 0x400c11b8f8d1f4125561db87f905da23fc63283911f4233345e548658e7621944d8841115da19cc3fc82ed16be37b45a8900112a9293679782311f0508d611a87d492ab29645a08f6b1ee921961db87f91b8e200477587710eca2e0c5af8b7508022c6c2088aed1526294c506867310f221947e3487996823dac0d98f5e90cb19fc6f68b508b5b01ec1db87f905da09e42d685e10e7628345498865104a27144e18d37194624046e388011dd60e443ba814d110222b4301860f16a22d044ae8fae90cb1cec5498a53141a178430c86030c1e2cbc5a88b410b1621944e289c31a6e328c2e484c91fa5219643c858b08221fe441087a517263f4c06389b710ca25522d6c07b076e1fe417682790b5a293441289c51386239465189011b8e2004775838f07221dd43b28fbb06aa0d1c5a88aed01ee33645af4fbb829a0bb41db8f37187a1cec0e98a9300b929361fc8411149a0d0c1aa8b511ece2bb2526c413076e1fe41768fbb18a63d9452689c31946240439d8dc710022a4c1c3887d8eea21f2526c7f910421e7c1c2873b205a29322d6c27900f60edc3fc85ad06aa3ef441289c3194620043b8876516ea3f663738b829f7b16b41aa83b70ff23ef447088eb18ca26f44bd880117061dc40584fbd882a16b41aa8a9314a628341a383b70ff20bb47de8b411fb227144e18d371946371c77586410c7e21ac4558fff01d3162c06385a101d13f662c587f905da20843d290191fa71fe46e38eeb1f8d2e4e3fc82ed17263f1c7e4d0191b8d3f1e320863f1e5d3ef62d68355076e0bb45af83551f4e191c06280d30b660c4c0ec8b75096a2e3e37589968b5b0edc3fc82ed1f76314c1878f65171e16b441289c5138634dc65189010e76371c1c88a931682190431f859d0b4222042e58d21915a25722d6c4131eca0bb462983b70ff216b44e18ca312021cec6e3880115262d04320863f10fb1d9439f45ad9a4216b443e4d018b16340243ec7f910421e944bd8413082a30f40e98f6505da0edc1878c531ea23ef44a9873b16823e7c43e8f991b8e3efe46e89bc9f7b0bb41db830f194624046e383871f313eee1c288e118ca25ec39d8b830dce29325c7c3b705da0c3c0628fa7171d3e261b28f8880f709e40b9807b1f6e2ae2778cc73113101ee0b987f905da09e47788c2b1f6e295c54b8b1d08020eb41a8807a9f6f186c7d54fb588023db27d3c6470b6d3bc60b982791f4e3bc47b98b1c9de33dcc7d586171de13ec633088169ee70d447b94fab90921f927d3c173185609e2789c61b0fc930ae4278dcc9177213c279c6170fc905ce3fc82790d6230ac55b8f13154a3bbc20084f3075a0bb44e289c31396239448088771b120c3c396838f072211540dd8277029205cc0ee81a511762312789cc2b15722adc13c8fa71fb50f96789866107c93e9e42689db14c235345564fa3818a16a203dc07b1ed93e863fc84131f371e9c4114cab8f0e32aa798c02d006227cc32d85bc98573cc46154f9783661b721f2cf131d020f947104f7f8cb6205a7bcc03b006e1732798cf311ef21cec52c86f91efd3e0e17683b5201d3dfe7d38b5e9ee71fe42008f6d1e9e20927afc60f0c8e18a436d85170a26161a798c2791e6230aa7a6c35506a22c6a615cf4d0ff230ac41189cb10ee3d7a615c7990f3e1cec615407b922a244c48888e5120231947b286fd072201ec1c74f4d88023d327b8c60b1ed7191c4734bd58bfe2f527afc73b1ebb3dc458d4f4d8e762c6a798c84d1ef13c0e08187ea9df718f41dd88029dd70ee472dc777100109e601182789a0f1cf45614a9d8e4a2b3a074c0e90b9509e654f87250e623bea059c5f105e60cac787858f015602cc13c8d7a8e8b181c6f641a383fe3b9a04bc4910a6a1302022c7391585008e00080231576025c5c5804506862a72091cde30d81011655d8045145a2de2022cabb012e2e2c02288eb137a371c3198b6f0c6e2d1430a8c3f0b66034c25a86eb1329011655d809717160edc5b782ed187a0c3c0628d07168a18dc6e389b7137a23c443b80450bc2178c2f78b55166637541bf836d1cb62c7a022c6371b8e26ec4b789b711e20bb455d8f9f187a0e146628a9b14b62854022867302463d340d1412385da2252022ca15157630f40e986371b8e26dc4378f9f15363d9452d83b705da0c3c0638fdf137a21dc4dd896f1a6e23c40628385198a3b6c3a28123033e3bac229804507fa18742d1857116653bae2268fc682472a6c50a8b1f024608bc7d78b549a0f341c55d4e5b95e201141fd8f028e8b1d146e34d07812e2e2c1db82ed061e03144e98f20987f18cc2db49d38c223d2204bcb6f06aa0b3404b402380022aec0118b8d1a0e396c55d884b163e0b541d68c3f13a536663728b8093a72aec4258b1f06a20eb4176830f018a2dbc4e986731dd62d147988915122223c47a68d991eaf0bb43fd89929e9b162c5aa86092022176457880e31b213cc655d82d5008a18747904eeb95763d343288ee90bf63cc42dc49d39576274c72dc73116f1274e55d884b163e0b541d689d3187f336c4898f83153b392c79049d39cb62d1455d884b163e0b541a883ad05da0c3c0628a9d0bc2178c2f7804516aa2ccc48a8dd511e20db457883fb0656274c0718c3f17012a764258b1f1cb62d1454e8d998dce2e1a54ecabb06a23e7c1d682ed061e) (ReplayFast.packedGroup 6 0x54c0a78db0a07305640aa8db0a06f181c2ec503583f20194015802f053a07f40da90338482276a817c7a50cf6208203ec67f00f940b63448836a04f1efc04a5025909a205a810c3b71365407e2bc86c4a037084c212833ea02f180c66c893c923b247425550158022003c00686330c6e31bc4d64867999a219a809c19d01c600b401585e10241403e20383289adb1fe46b64fc79f8e20da806c73512854016323893ca0071fc46b95001805a00ac0d48195023d3d2e7ad8f4b01453ffe071819d023d37ee016802b025204940ce80e31bf53ff6457895c9ff726ac3f04ff980c600b40158129024a03d40514ff780ca00ac0178243048e0adc0da4fed87021fa27f5c71f12853f9e398894294270b545094cdd909e186c66e4fe38c361faa7efc71912c93f4e09481250312028a6f7c58b1afa37bc6e24fcd806200ac0338a718a0229c42824fc78d3e24f27e2c4ff13153ef634e893c9f770f043628de310113ed62118845106d3dd66d3896d12d634dc65185c90fae1ffa086c10d02363dd27ccc2d512853e262b1862e9eeb00b40158011001e00347b9c121023e18741c08d559aaa250a7b5c19108793d7634c893c9e97062c41b4c39907a1fa4016802b001a30e47a58609180a047c7adc18d01453d2e5f88837058e10f40ca818b023d3cde2fb85b68f031e043bf806e9d9f0de4710c0dd0635379e26784d117a537461f483eb00dd30ee40a881307d20fac61d4d1987b60f74711806f0a86204a68acdd10ca2205c40983db07ba150c0374cdf8e4a2aea65bc1370c5d123e24784ee98f71c7c55d4c3d851a0e9a145c3a305160ea261bc71917012fd61d88efc97970a9c0de825697270e8c1d382bf1cf92a0620382eb1bce3aea526c433074127ee3fa8bdd15f9259e5428015002626624b1c1d517e925561e3877b100123a61b08338830b00ec5fd818490fb0dc444b48798dde1bc44c841858aa606145e8486586560ab4196481f8b22131c2e647cf842e0dac12146838b6e16e40b68cb68b8b037c61b45bd809214022cac4b71be111b600a8017007d09360d98128846f00b401885bc846b176c2b38d1484631b8c23687e880f7192c54089fb1c4101e613c807b000601e412641b78bce3eba0bfc1bb04ee096203cc41108022a845528bcb00f101f63d284c918f501e67678ab680bb1b9c55a400380f609e4118805d036e186c68c87cf046a17141db87f905da01e42ca82350b8a000c470807c8007371c32087f91dd618fc44488db076e20043b282ed11fe31944aa838f1f42000c12c407d846a371c32087f91dd6171431f886b12c60edc03c82ed0d620c3c2ce85a100fa08dc5c98683072200ec01b89031a6e173203ec7f902fe0e4444a890280f31fe403e807900fe400a11ac5c50f9e08d22e2c7df05da1714629832319b621e44898fb48f9f28b454387250df71b945454235876e1fe417686b1046a1bec2cac9b7136226f447288f111fe319443b8c3d1eca0e3c1c88fa110463ed40e9817f0f32096446d8081006e0cac43242358ff2165466641b78c3601740db86b110fa23a44db89b9131e26c46328401082221943e782350eee1dd417683b711ca3cdc339881f0cfe293240fc4110802207c7638ded161d207e4278f4a846b207c3fc823519be1054209886d12ce0bb43fc8fa90d0523a61db87f910021dc47ad487d903e10042098411076e1fe41768a2d10f221943e78f5b136e26e44d888e5131e23fc6328f9f187a0c3c7b281d3018e23a443e8fc491d31fe466f88e89eb719cc1db87f91b8e200431987651eb6213c7cb4f5b88022c542d6c6e7163106de68c805d080210441db82ed145a3d740db89b711ca0c3c0628fa7162216b457141b7882210047ae87cf10ca21e42098673076e1fe417686b11b8e200477586330eea1d943218387029a238447f83951eb619fc7a888d504b206dc2db85b301a63d7c58a84b513493d7e4278f229ebb2c342d68ade9eb73cfc7ad8c9f1d8d1bee3fc86fa80bb186c02e4bcb909e316239fc73d164101761db87f905da3dcc39f8825138a270c4728ca312023cdc6e388011dd60e3c1c887750eca05345e5888100ba0d1c4328f5d1ebe3e2c44a4f5f91ca074c7e683129ebb3dcc0a68bcb18a31ac43214bcb993e29ba02ec8e505da0edc61e81d3029a3cdc02e473f9a32104c20884151ee60edc3fc82ed10ca1f3c39f89b71362239447f8c65187a0c3c7b2882112f6074c3d28bd111aa09641ca81491f311f3e53785ad14cd1cfe3fc83b710021d943ba8dc71dd63dcc208887910ca104c3e78f2f0f4a20844e289c311ca240439f487993c216b44f44865945e16b451347cf8ff20e1c4708c650f9220822d6c84f18a108c603d82790b5a08c439d86191ee908c64328bcb0e760d1c5768a9314a619cc1db87f905da2d7c6f68b510d0219fc11889b111fe31941c8882302561f3c6408b4084632d7c7a68a9314a628341db87f905da371c4008eeb0eea1dc43b28b75170621e4320886b17f622cc5e88fa1046227144e188e512020c4c80983909797219439d8a9314a628341db82ed16be2f2c4db89b111ca25541878b41018a3e9a5e5c73b1526294c50683b70ff20bb43588dc710021bec3ba864112aa24444708f5d061e03140d98b9302fe1a040c1839116a2240c7c488f11fc52e4e1db87f905da))) (q (q (ReplayFast.packedGroup 6 0x3c80080950f7a40ea41cc8390c3640146458a16a0c7099c21a83a8a0b7186c64550058022003c00688390b7e186c0c48381128640144f989e3004627ac1a282fd00ca018c203905b13360fdc3f8905f1046418c47788f11946245475d87cd1a85418e4f1802313d61fc420383c10b160bac1a2802d0056414c090819d08aa418644a8914a0bf0f0420382eb068a27144e588e511e221dc18683290452350a82dcfb71071350e1e0845290730044007800d132e20e430c8d42a0b30bac1a2840501ce0caa468c9d513a200840eb88d09def0efc77b4d439a8627ba828c9d100420c9c0dc9050845b0b2c0fc802b005e08b48194cd38fc2334c22a50558cfe13242e4504ba0b211624afc19d024120e617e80230b7e06241c18011001e00344cb8227200a27cc2f3858b13c616fc175802313d60d144ea89d1005a00ac010800d0fc226844cf89ab19b62fcc697887712be20e409080e301fa414c432832d0b9617340b883ab0aa60c3c1868891018e06e44658de7041120e601189eb13c60044007800d033a362c41c89409b170d141fd8d8a907306a40ce89e3004627ac1a2806500c6003c0069055075611541fc8407142e20fc82581430752416c41c905d858202543dc826ca0b71a4c04a82c11069412e41f864b0d12204c31486d91072157c8255055835206744f182eb004627ac1a2802b005e4154194845903f241661658240a0af1e646eb5055804627ac4f18063001a0fe420383a3142e050c41f8daa92bf008c4f589e3068a40144f985e70fc226ac43b899f17e60bf40328063005a00ac008800f001a266c1fb83c120a6257c090505393c616fc175802313d60d14008800f001a038c07e818f065606541fd8ead874625024afc02313d6278c1a2806500c60044007800d033a06a422a83f907f6101c4a08a1707460e840a18689107620dc16086d504da3ab404a464590d6257c32250058022003c006860f200a08da0c4c02d005600340928129031203f2828c81f10bd40a6250886290cf219c4124ed387ee0e8a75acca5176d377e2af809499a319d48144971804627ac4f180630022003c00683f907f6101c4a08a17107a20d441b86990d421a8c769809505820ea20c2c3bd030914363008faa8047003400780110046266c6a7824d141d008e007800d0022353c5078023135a05ee30a8e0a8047353c507802300220034007817b1f9a262a0bdc5e10bde05ec4ff4023801e0034008802f0046353c5078eb512e2143450b87f113c60bac22289d120a227fc31b8ddf0c1227dc2c586771ec239cc6798417132625144b48cd10b4d377e6a78ddf141d414630d817a9f9b18740bd8fcca09b02dc40047ad8f5a2232823c94320871cd450187292099410620c832b0306209272dc3c71cb540ee3908964a02b01940188067005e1c147dec6e70f21350e008800f001a1ccc50186e50e4e25920b9c93d016700c401680558ca216ea011c9e30a1a279c0118fbd142e0044007800d132e266c82089710692015405989ff036600b40158d4311ee26ac6aa801f0c0604a41bd81729aab179c3f04d438366003c0068011208225c41a4841105e600b4015832b01c6047c81d837b1aa9131e2638bd281671fe420889d513a200842f887e11342267c4808c6517e633cc81e8823199a02ca02ac00f001a004482089710692285c3fc841105e600b401589ad1e6227fc02a837b202a0cac07181250bc217f43f08d4313ed405647b89ab0fc217847054f31801a004400789ad0c1e3cc27dec00d001e0044011899b049b212c6e6417b86fe0932011c9e70046278c286817b1f7a277a354c63f0ffd08ae0d9837b025105ee3588a170ff2104417989d513a200440078021001a0edc3548c2b132e08ac0bd830f11c223946328bf311fe26dc75c8e55199a0cac73a83911ea6371c4008183111a14bc0a6888082f70edc3fc841105e627544e88fc71b8e35bc4db89b111e2319447f832b1caa33341c880ab02f617047874fc78bc20044007800d0c66168411b89ac84570edc3fc841105e627544e8802113661f844d0899f1946336c4808c651b8e3d4c75c8e55199a0e1c297822b0c850936016802b04991aa6016802b06860d24507861b0499008e2868a1713ce1fe44f184110022003c00689ff1f7a25c401190151b8e26c46328cf3003e1aa4507890786fa3492354c6a9120d3ef6016802f06e20c72286c011001e00348218fbd1f8d117618e845d063d1226244850c9f8f003400780111f8e413c42288349f7b10ac2168fbd0129410e7e39043106535de6be8964920f1ac43fa8011001e00348238907135a26dc6bb8e0aa087003c0068011108a413a637c0e70b95241e4ff8011001e00341668dc7135a18cc63743cb90d6241c1e54fc78022003c00690431f8e413e4cb8d4f8e5a1c846a7504d8dca281a825c01100ce1d4428d5049827a24f27e3c42d0022003c00688451f8d411e016802f0d5223f416689a113be328c6e0831ea087410c3df82bb058a0044006800f12ca00ac0178241208b1c944a15043812a15a42af87bd0022003c00689651f8b00c40158011001e00343918fc4a08300b401783e3063d1aa61a183490d52277a81fc721132d40f63fc84151ce140ee016802b0366186409050398bce36c20a8c45902a2114a293c5250a4e36e20a7d03908aa) (ReplayFast.packedGroup 6 0x3bdc4d58877135225bc4cf8bf3134e24c4636860713de05c42df82fd005a00ac2c283f90332062c1958329023e0e0c113893d0c5618cc7e78839077a03aa2c2c1a9011e008c4f589e300ca003c1d483a304da0eac6d084070b0a285a6d0c02313d6278c1a282eb0022003c00687b10c12265c2f087e1135621dc4cf8bf313ae0cac0ce88388b0b041c0d48011001e00343d8809100ce181c2c286a310761ed44b284ed1f89322e03280630022003c00683a9074609b41fb87b5107a40fc4b249d7804627ac4f183450022003c00684551b160eac75647b18046041c0d480f500c600ac01681211eb6176227ac5fd0b7106a6008800f001a06a42ba89ac8353008c0d48a17020e0044007800d13ae1fdc4c884f50c121b9c7fc86ed14060e047f5896489eb1ec44eb87d7004627ac4f181a9142e101c08389ff00c6028c2df82eb068a0bf4016802b0022003c00689970be23f3c6bd87e1019226844d3899f135226ac636893117e625bc43b832b065220e407183bd0242047c27a8607070611444f782270d7e19f407547b1801a004400781a9142e275c3fb8991004627ac4f18407020e27fc03180a305d60d14016802b0f623fe409080e3065623dc4d58dfb0022003c00683810dce322c4a147b193ae00340078011004627ac4f181a9142e101c08389ff00c6028c175834505fa27544e8802d005600842f08609132e1f844cf89ab18ca2fcc43b832b01c6047c1c187b1104e19f435a867b08aa11641de8e5d1c5d1ec64f1802313d6101c1a282eb133e2fcc19481f9135621dc008800f001a1fdc4c8810713fe16fc015802f0f6236840cf904a8f631ec47aec6ed140d368601189eb13c60d144cf8bf305d639d44d08cdb080e041c4ff89d513a200847878bd1018e3e741de830e93af008c4f589e30352285c203810713fe0bac1a289d513a200440078021001a36842f0860913ae265c3f0899f135631945f988771ce620944118ccd0d6a39d422a8bd11c170ef47ce4da1801a003c008802313d6278c0d48a17080e041c4ff806301460bac1a2802d00560484071832b11e223dc4e289ab104636846fdc8fd132d368601181071ff2285c008800f001a0e044a1879913221b9c645c6ed14061c7c4b249d78b7e0bac4ea89d10022003c00685e10c12265c3f08fcf133e31945f98e731046333478741a98022003c0068f5d035125c61d18929907a0fda455c267075106a60d48023020e018c05189d712e20eac6fd88ab141e182441e8bf1106e12fc2eb48ab804627ac1df83bd0aea27cc08389ff13c60bac1a282fd005a00ac01787df0be213d43f082cb133e2fcc195832901c607e408f887f84820e0a2bac5fd1c1513d63ef85bf020e27fc4f182eb004627ac1a282fd13aa00b401580210be21f844d089a7133e26a44d58c6d19b624c45f9896f10ee0cac194845901c6067c090811f0c0e0e0c4f7822701d600142c780c71f9e16a41888635094a221426bc8c303b903ae4ea89d1004203ac45388ab1f3a2fec43f89290aea3ddc2518da1006a217c27a82030aa6135a4b8c1a90046041c03180a30022003c006892f12e2413a497c10713c60bac01189eb068a00b40158011001e0034497832b01c604842f08609132e1f844d58877107124be4ff89eb0022003c00688f111ee24544d58453125e265c3f085e10be21a3a497c9eb0022003c00686091ff20e047cc4839804627ac4f1834508aa114c175802d00560044007800d01c6404c0908609132e1f844cf8bf3045a0ca20d4c023020e018c05185bf13fe278c17589eb068a0bf44ea80650022003c010800d13360fdc1e08dfb0352178430486070bfa265c4f789f3176e18dc4d0899f13563f3c6368ca319b62fcc43b8d7310120c3477b832b08aa1f5c141819f0b4a03ac2518bfb114d06a601189eb020e27fc4f182eb068a00b40158011001e00347fc812101c606a44cb832b11ee26ac47e868f9c1626b20d4c02313d60f044f182eb068a0044007800d0702250c19588f1125d041e032806305fa008c64583f7200a285c0068011001e20e400f868f035237ec0834fc78f7a409a6fdc02313d6278c0328011001e00341fc83fb12820e8482e883a8353180c016802b035203d40904107801a00440078839003e401450b868f004627ac645899b0782180c4f182eb068a37ec49e8cd901c6041c19588ef11e223dc6518cdb122a26ac18784531f8e1f4c4044fc7804627ac4f186331f8e1b745db8843141d405e4898ca31ae5401601189eb001a003c0088c8b13360f0441c801f0c06278c175834513aa2744016802b080e1fc4798832b01c604840ce8455122a24444728c65061e208c666904101563c3a798c7f1078227544e8802111de23c46518cdb122a271475d9003061a350c22a882510463334141852f02a60a940bc8bfc99170034008800f1072007c64586851279322e0068011001e322c424904e9917008c4f589e31916285c2038f31001a00440078839003e180c1758345200a038c19588f71356175c80b89650fca40fa80bc4e313de405c3f28a0ea02f17cc3f05005801a00440078839202e007a800c8cb0411377e163844099170034008800f1072007c301868f107e20cc41b82c720b6265c6459001020e03d46ef86e0a003180c4eb802d005604842ee81a9097d322e163800d0022)) (q (ReplayFast.packedGroup 6 0xb401580bb1ee5019e0328063001e019c047869f032619a41d488130ea609b205dc031001a03ac4fb82fd0046019403180fd180a06548298929106d00d603280630146062c0c389711e9500c60068011001e06a44a089e301d627dc08389ff004627ac1a282fd00ca018c016802b132e17ac3f0899f13562fcc43b803103f60fe401a89ad017605cc09040bb80620034008800f006a26b411b802313d6041c4ff899713c603ac4fb85eb068a1f844cf8bf3135621dc0fd83f905fa01940318c0520a60fdc4078836806b0034008800f0352008c4f5810713fe265c4f180eb13ee17ac1a287e1133e2fcc4d58877006207ec01a8d2f1342336c63682eb13aa2744010858b1dee04c41968faf0b9a02ec5e1849d095a031c6dc905109460614186413181d627dc2c5800d0022003c0d48941004627ac08389ff132e278c2f583450fc2267c5f989ab10ee00c40fd83f9006a41644d4896f1a5e268466d82eb13aa2744031802d005600840718327024204c40ce80a3030e387c35f83a317a20eac1408f9c83f7278c08382eb004627ac1a28063005a00ac19580e30f62048201ac9e305d6008c4f58345005a00ac2018e5d10ca1164071895e8063278c07589f7020e27fc008800f001a265c2f5802313d60d143f089a912de267c6978bf305d60bf401a89f30062089c1c185c703f6100c0fe832883f7008c4f589e3068a0bac07589f7020e27fc2f587e11342336c13e8ef7133e2fcc82c89a912de31b40068011001e06a44a089d513a200845e885091f3a2fec0fd852706520cb409886bc8b8f162c2f5802d005619d470f8fff036d09f61de8f62806303ac08389e313ee27fc008800f001a265c2f5802313d60d143f0899f17e60bac0188403206a0ca2018c9db004627ac4f1834505d603ac4fb810713fe0044007800d132e17ac3f089a119b600d44f98ef7133e2fcc82c89ab10ee06a44a08065005600bc018832b065203940fc809504fa06e418683ab0482012c0da852b886a0e8213ec58b0bd61f844cf8d2f13aa274401085090cea17246f384cd1192082204ac3bd061a09f4229403181d6041c01a861f09e2008c4f589e3068a27dc4ff8011001e00344cb85eb0fc227cc2c5899f1a5e06a44a083f901760c9c09885c9098a40ec018802b0022003c033800d09fe24f4295869f0d3a3f1c04a8571842a1c5a295c83b0f7a1622098c3f90bd61f844d3898100ca0044007800d0ce6171c49e8131140e20ec7e387bf0f6a04f413683a882631c3c3ca883a8177008c4f589e3068a0bac07589f7020e27fc2f587e11342336c77b858b133e2fcc82c89ab10ee34bc63689d513a200841968faf0b9a2f0c33a88af112204c449380bb095a36e42438c2309a912b64ea80210d6a3e741de828185020c3224ec5eb13aa00841878e0b1b6102ee06380ba806b278c01189eb01d627dc08389ff0022003c00689970bd60d143f0899f17e6416469782eb13aa274430989ef045a100c40f8035000a164c072832d0b96173433a84cb2002224201ac5970bd61f844d4896f133e34bc4d389311342336c4ea89d1093a21ec5e18bd1006a15c42648cd118ae1af42e488390e6614ac2c888a1124212b224ec597113a127441cc1a108920334187449d913a165c008800f001a20e4066849d061d20e61df830f02ae407a40fc02313d6278c0068011001e08b420180eb13ee041c4ff89970bd60d143f0899f17e641644d4896f1a5e0bf44ea89d1005a00ac1138383103e2f0c5e884c919a23ffc2e7481f85fa008c1138383001a004400781a9128208b41fc810700ca018c016802b103e038c08f81738146061c1d1817307ed207e0068011001e08b41fc89e301d627dc08389ff132e17ac01189eb068a1f844cf8d2f17e60bac4e88021065a207c0fd885f0b26172c3398837127a02cc42c422d8022003c006822d132d1ec60ce80a303161a3e0c389d6845b008c4f58011001e0034116849d878205cc4cd422d81d627dc4f182eb004627ac1a2810713fe17ac3f0899f17e60ca44d58877045906a64f1802313d60d14008800f001a0fec1d681a9135a12742f08615132e1f844cf89ab17e621dc773822d845a114a24ec00d0022003c34781a993c6008c4f583fb01d627dc08389ff05d600b40158011001e00342c581a9093a266c31b87f51bf24184071895f1b15127607581a9020e27fc4fb85e3093a3054507449d80460bf40328063070a0fb44f583ad13c60fec07589f7068a00b401587e119a6267c0ce8bf320a604820d4c10713fe03ac4fb85e300460bf40328063070a0fb44f583ad13c60bac1a28011001e00340d48c2f141e18744f787b111de31b46518cdb1dee1bf418780c70aea266c61c883d0702205c4a186331b72128c24e88d08f6303ac4fb802313d6041c4ff81a9185e283c30e89ef13c60fec1c282eb068a018c008800f001a3b9c3d8899b18720e044a181ff1aa11ec62c585858c6e1fd47e445758c6e371a0d4c02313d6278c1a283ad1342336c37e83fb133e2fcc77381f9135621dc015802f08a60b2c114903281d7008c4f589e3068a0044007800d0f62178430489970fc226ac43b80eb13ce0fec1d68d8b033a24ba075c011001e00340d49049004627ac4f1834505d6041c0d480f50aea27cc008800f001a1ec430489970bc227fc3f089a119b6) (ReplayFast.packedGroup 6 0x121c7a1400d801a30ea497c00d1a2924b60068d188b8b00342e24929801a3742236c00d08d924860068caa8f0300343c04917801a3a02468c00d1e091a0e00686829193003471848af801a3da244ec00d1b09225e0068d4890ff003450c487b801a3e92045c00d011521960068d6281130034044403f801a00fa046c00d01190106006804090bf00347654043801a010a41cc00d1dc5207e0068e228f6300346a64785801a27023a9c00d18ed1c360068c0680df0034037468f801a2f92334c00d1805187e0b681610749149e2a184c0898f12dc253c6130b65128614881b487cb0034020803f0a4e0cf400684c71082212c4cb83e30112022c2508443094e20641f283e30a4e0c62253c52707c60c640068527098e212c4cb83e3011624ec14b831b0e5a25640f68cab05c6058c23c44a1801a149c263884b132e0f8c49d889706360f9440c84a11726057425343e5927a003449d8c0703de0f922e3c3e5132d131e1f18817001a0f8c293893b098e3a0440a8cab0a8a1e3c14b83188a4f0dcc1b789970e76250a263cd4b127912b61b78dba894f32ac1f244a18942265c3be83e489430034020893b17ca0fac3c2877d011600f425081b5094e0c6412281f2894f25641bb8fe689430fac1f2899706e6212c40b849d82d60c6a1f2c72d12b100860068020870706f410443278d02102c41342e18cee1af2086c83f102500c61e088088057129c2508962804321341f2401186c6107471f400f86c60cfa006c10d14060084008800f001a00ac1b6836900610ab63da883483fb2124279402f8b9a07e40718340805700ac008800f001a250c15681fd0022003c0068fcd2086265a015c10d140600840158011001e00340178243042e3f7a156c9ef021a1cbc50142a18f52375a140c2cb08a509f626f84fe846f0674729422d90921f9a0fec00f001a00440868a031fee3f9a0fdc433106906fe2058bfc8353162c2e641898f721a7441d417982ee05e44124185857206d20bdc36501ee33da0b9c0f70263180c66c410d802200340078d4f141e1b944b29015021a1f9c4258ff720890436008800d001e353c50786e512ca00841b59044820f0b0c11040eb88a6200405dcca3122502ce1b28e8880cf1fd440040658fe6200a01ac2ad0069018e0df81b9061900d61508452806340344cb402d85ee163c48240238fe62412010c011001e003401189970042277c0168011001e0034017831d06ea411a011c02113be00b401783790639008601189eb13c600c450b840700ca00d401089cb10ee07ea010c065005600b44f182eb01d627dc01189eb068a00c450b8407006a0cac0718121033a41640c4810713fe19dc4ea89d10022003c010800d1a7a209c3eb87f11cea07ec4cd893d122a245c05988e51a6e33544b789f3185e178c5078e1f0d7e0e045e8894304fa3e7201ac065006a03ac4fb810713fe00c450b8677004627ac4f1840705d60d14031802d00560044007800d11ea23c479888bd122a266c49e80b313e6178c7d780e300ce0482032c0eb13ee041c4ff8031142e19dc01189eb13c6101c175834513aa2744016802b0042178403280bb185e283c30a861d13e627bc2c5810d11de23d44788c6d19b622f44b78915138a053c7d790551eee025441380e301ce2fec08f8bd1033a24b2086c9e305d6041c01189eb00ca00c450b8035080e0d14031802d00560cac071811f033a028c0c3810d139621dc4eb410d8046041c0318065005a00ac4f182eb01d627dc4f583450062285c203832b01c6047c0518187033a0394194905913fe02ec6178a0f0c2a27cc2c5861d13de178401a867713aa2744008800f004200346048827128239d41d189d7075624544728d37061a41542e481b9098d02ee01a802313d6278c0188a17080e041c175834500c600b4015899f13562fcc43b832b01c6047c033c19d0d1e028a032c5e101d627dc08389ff0062285c33b802313d6278c20382eb068a0044007800d021a265c3f0899f18ca2fcc6978d3d104e0ca43eb8130806b008c4f589e30062285c20382eb068a00b40158011001e003405d808f032a062c090811f0bc200d40fc821f06520e0447b8ffb132d00d605d818b005600b40ca81210bc2047c047802313d6041c07589f713c600c450b840713fe19dc175834500ca0044007800d00ce0b841c08997006a1f84309899f13e631945f98d2f0b1634f44138329026317243fb870d1eba2642033c0bb031600ac01681950242019c08f40bb8046041c075803100c600b4015800d014603f42208121023e0ae416180678176019c4f74035804627ac4f18031142e101c0758107006902ee01182fd005600bc30e887e80cf008c4f589e30062285c20380eb020e13c46a989db070200d6116861e806303ac08382fd004600b40158011001e00340d48941006200d405d8067086e03f47b940bb82f600c2033c0bb00460bf4083800d0022003c0d48941006200d4016802b02620484033811e826302ec047800d0022003c0d4894101d6008c17e8c05031e20dc645883a80cf019403187e3106a20dc03381931da502ee05d88f5117a008c17e8107001a004400781a9128200c401a80eb13ee00b401580fd0242047c2f086150c3a1f8c4f989ef106a20dc2c58fc70ce635da05dc02305fa041c0068011001e06a44a08031006a)))) (q (q (ReplayFast.packedGroup 6 0x2e7c0f68b2b06320c7437386130c320eac0628b7b167a2d9c3f98765100d420e39087390c0e2caa840c56520ff18c4630862920fb05847d2507b95d21c845765079886a0e84160883a8987006c00c84c300da07da32ec05f0cb2197403750778bd235f283ac64f0c5d41ce2038826a0e32d8c3f88b60a0df2d643968b5ea0db1c6457f506b80be00540098017128109ae135875ea0d31c845ad426b8dea0afc135506780be195432b8929122d279e02f89e71025227602f884b1139419633b8cf4a0bb03e41a050558f7e20ea7d2c18f1f49414e3b28ad0a0a306640c8862aa09f04dc1d3504b89be175a824c7a915a1411e38c8acc9e5b3cb406548c7918e22fa822c3c305a6114a760c9ab10ee267c5f989a11202328c3fa83b105e632bc3648ead1dce0e441c7852f029a1d944408035037a3b02690cd211101410e216842b14c940fe0cc86dea077270c499503588220bcc19850338b1617946c1502786fa40863988a9ea03f1cbc561501d9ada344c364501b8422090a80ac6010bad404e2088829920a270c4144c8b8bc6322a806c1c104b1401e36490059a26366a800c36706713ffe1798fea9ff72afc1798abc9ff314dc28d4d91868a36427fbc58b1fd740643ff4fdf95fe1c645804fcf95fe07645514a45948a2a827e6c34506a22a824afcac1157e0ec44af4fc98c6218a40b081409f8f01a43384fc58ee22bfa7d2c0c102813c1e02f88371e0e20ca7ccc963159d11b602f801308d935c66b88b569f1303c407081289f0f3dcc318862902c23dde29e86709ee7156429985889edb0fc4318862902c215043384f69833a38527b1c21306713d760518163009204927adc16907ed313e2c585e31b0e1f7426884cf11ee313a7a9ca1b19c63db27a5c7bb10693d0e16387c49e7b017c00a80170026266a798c5010a0614ec2614f238e5e2caa783c195097d3c165a5871f15553bee02482469dd70b1443d40fb81f6176243dc05f10f524263988ab28f870f044844003844e000a03cc81d00f1000617e80008f83017c0ae806e8cd71f0404987c28ccf199c035866a9dc71fc480e422f9e3e08ba484c3c91211000e40e80028e071fcc381402b804e00aa6f3c03b1bcd01e617e80789da71fd47a94001903a0002765c7f71e793b163fc8ec495030d1454040538136014a75fca051f0d38ee3fc8e3a9b371fe46cd4eb98fea3bea756c7f51dd53a262f78f768917122c7834d858fea361272ac7f91ca938f63fc8e3c9d030d8c80d4a11857a2842276c56109d921e637688789ccf14042ad85049cbb017c00a8013002e2592718c05f002a004c00b89a49c5f2adc10b8b7c99d7017c675487b802a21ea711cb43171a1a945a94e0b87a6205a6fdc6750b9137e631b8e169bb30de47254dd18782251e1a289469b9f33b41704dc38cee25ea6ddc0f706be0cf26dbc6070a0936be3f88d3c9b5b0de418c4da18fea4082509c3b11425342e33d8d0a9b2703746c6c375063936161db88009aef07b41b783189ac718546014d53880e27426a8c8451e45353e1c087e69a9b071c0f94d4b8c2616da6a4c0dd0b75346e10783389a3300640704d15818218aa669c3fb1b593346175832c998737ac4114cab8c6e36a2645c6770b1618dc2e48e671b5131de1af831898af187463546a58bc61a9261cc9c51a6e3eba602c247048a07140fb44ed892a13b2601c3810fd52f9e0a9845495330f04548c2eb061d2a3672d8bfc95131fc44a2886f18ca26dc41087c91b512a161e28a7d8c82200a49ec2cf127929e60718cb094eb31042204a6d8f4e105c75c494987861ddc4d9493b86c638fa3e6c557200d1c066978c6519851b263fa83b1100119be3cc8d6c814f146431440a5892e13b2050c7cd08ad021e24b84ee810b09fc2294083827e0e9a030c3630675017e0308a8900be36da030c6e5151a373c02fc0a70142020c04380610cde017c2f080a515121b9437386e90dd62a4428d893b0d9229d44d186050c2e29e453e84ef150a162c27f849b0e02021475f86a70c5e04fc53687fb1b262a6431b8702810b029454486e70dd2021c33780610a3602140418c028e071d944a446c9814a2a243728dae814b017c3978d8c80bf19bc05380a50142017c03086c914f216cc2db84930e062a242608c050de22f9c06b850303ee1c541208dd8980b1c0c6028a888d931c0c5448c390d9130ee31b8950987301842cb87031b86301e24984c2980b1c645464c038c523822530c13f0c5d1c0e3f586e5151a1bac05380a5014202143918a750a0a1c0c3928a6106d608941204be589261302534c129024e02f407e4a198c66369a50bc0dd0b6d283e1088240891f140c2478504940f0f9c3474a0386d61f9a4ffc3d90741041e19e8107067527de18e831902d227da1ebc3d507ae01ba4fbc29900dd27ce3ff88030eea0eec44049ef8a8a05b4037415b82b6050a4f5c3db1029279e34783eb102d24261db83c70836242444049e3885a20da4efc84113b71efc21588348d6f29a400a8013002e2672359c6b710061ad43598cd28d6f26dc4de8cd510ee1f8435b8454854b208c6668179054a2f424ebcf890c5527562f180c912e2346c6d849d185d60d1419449c18aee18d41704971834218e435f49638e462b0a4afca9f159e2af45608efd157d068e5a681a315f124f61698bfc9263) (q (ReplayFast.packedGroup 6 0x2a7454f50eb85da43aa8d0c6090bad467e5848b8d15ae461c6c2519d8bda179c590518fa31e2d127e0cfc115ad466e29a849105c946665bf87211711465e5828b8315a60bb43b290eaa32b2c145c5807915a5068e57081a31555464e5828ad305da0e428c8cb07171a01e456a518f966617945aa518d8eca2d3a8c5cb2f0e462df28c4c7651605461e3b28b86a30b1cac551518396421c8c59e518196161c8c58b517f85da0eb41c8517da2f63e6403c8af50e462c028bdc279161145e6049843ca2ef3654248808c9f9f3f3c55f5171a2e218b2824d049159d45d6578834915ad45ce3b589b2a2e344fc2db516f95fe1cb4582516d86ea0c6a8b5c3d3103107d60fa829aa2d3319469788250fae2f743fb8b2d16f641dc5a74baf8bde2d225d0cba115da0d1458d4ba197422eba8b3cb790e5e2cca8b2d1650ff21fdc581516596121fec5c351638e5a2e2a8b0d14b171544fe05f913ea2bf3b3458387fb170944165c88b4117122d442c59104a2bb2944400515b96f22ccc38e8b80a2b32cb42f98b3ea2af2c541e08acca2ab174c275515396621c9c5bf51518eca36128a6ca51229a2dda8a7c435086e00528a6c7631709452e3968b78a2671c7c554511ba23644ca8a4ccc50ff22c1a8a3c82510461e7c8925133a2662e328a2c199032218b28a1c43b087200528a0c2791fbd44fe0ae8140a27b2e945978b510bd22daa68fc2ed1a3d44ee5598b01162e3c445675139824a049c0b180e0a11b42345574d678852359a890d12116a944de1ad8318a26b2be42c58af6a21b443459d51338fe21fdc5c2513186e23882804d009170542ce1bb90b2a247448c598512f96e244b63918b28a2570ddc18c512996ee2dfc38f8ab8a24f2e345a9867716d9443e8878b4aa24b2d9c33b8b4c986f30dc5bc51238e462dfa890cb6f16662d145c086371bdd447e5998723170144765b78b450bc62d5288cd11916a9446e3f887f3170d44665b78df9168944165c18b41220a2daa88bcb510cee2daa88ac2df05352e565ca8b748aab2dbc2aa8b8aa227206440983d310ad444687f8b88a21f19dc5b2510d8c6e2d92885c375063144263988aa8a20f1cb45a551058c6e1c0a881cadd0e462ba2022c04515a5440631b8b12a1ff1cb45bb50fd8e5a2b3287dc3dd00dd21e63cf879910f22592611cc230651413e38c89589f630f5c827432183da0dbc1904785909a3ec43c250f98dca176c2ec85670149265600a8994a1ef275c6ca862e98fb16ec2d980c50bc231f418750f583c2406a879c7b5107543c60f48320a1df0fc427f50ed88761a5441d50eb876e3614874cfbf0721439e07b8365067d412e2fc904aa1cb10e421d8016a1c7084c19f50e186d24382351c2dd04791a8686a86a30d4142763de909ca1c310ec079833ea1bf139c02146a1a1aa1a8400950dd8782115286dc3631a2d436620e83a2a1af310c07c90c0932b004c00b8994a1ab03e42ef50d3884e33ac1ad842521a311b419e50cf86ba38fa866c4e709d2432e0098042803f005c0098015003d21fe10e887f0bbd432639d8ab2a18f07b455950c5848a090c14781b49ec70d747b150c380de12f42d950c18de21bbc01f50bf8c1e19742db50bd843a10e419c4fd18f7a1efc2364d6790b220ca152c433107509de0dc82a704ee0a92677ccef0d8121d62c58d868f5b0adc171461f90963f442a2829300de187c15a82e2889f0df423d847d05be059c037444b8f5e1eb2223c36519ed0f862f586770fe218dc1f08803088e35544cf89a918ca25bc43a8cf2888f19dc223844f181e33ca1f0c6370fe219dc4db89b113763354632896f1aaa33cc22586be87bf0f841ef806e918f18ac31481370a2601ba114c3c1006a114c186809504520a9610488c703b909fe1e087f1122a26dc4e28d4308aa3aec6b9827f054a054c6b350bb88a6338c1864e7f87b639fa85cc83f1cf542de3fd8afaa16b20544098663125135a610b84291ad142ce0f08318871327144e18985112a0e243a550b18cb60432857c7bf106942b61e883cf00dd42ae40c90a987ba0f6c03750a7902e204c1ee8920a14b107419c4085850a0212851c835106e0b042b58012a143034c6a54a0796ee1cd455c405f80be281a4f7c05f13dd27de02f89f68043017c010400d80be0032497c05f125d24b602f892c9253017c494492180be24823c0c05f0f01245e02f891691a3017c468468380be1a0a464c05f119122be02f88ae912f017c44b487f80be21fa00ac05f0029004e02f8012802f017c00b481f80be207a6abc05f1aad1ec602f87b08f0b017c3c2475380be1d4a386c05f0e192f6e02f8bda897f017c25f406f80be01ba347c05f0d1d19a602f866887970a141e54f1d8b163c746aa509f8b1a163c611509d89c21c5a84dc05f10f6004c00b801500861c5a672c36919c90aae16782ab0fa9426602f86530c9e01ba84bc35f0b8b03742e2412d910a04b44485095852a07da849c3691ecd424637886ef132d2e3e3748b8ea11f0a5c18f4f4180be005c7a04ddd80be1a7434f8ddca11b2b940ff8b668dc31b74370853d0b0d0f5e02f83d68b8b017c710831d0b8a0a54845c16d07e5422631b8dfea10f1bbc3788942a10b187427d4ec1976e0fec7604d0580be005c68250838bc21c843ef8b1721062d343f0834306ae0d4c5598bb10e72) (ReplayFast.packedGroup 6 0x200a53ec3c914f9170e30592dc8aa70a246a641bf950a06fa246c5530b86123426952df930a328c6ff92e517fd0e264e1838925bd4c5657b8d6d16194c4e345862aa62326244e3530f8c8218fc440530d8c262f02985cac306922b72984cac506922b7a983c3b705da0e3a982c12b232535be1db8d6ea1b342b486c5303a6021fc45bf8aef163a1e7c8395301904a20843cf928ca5ff47ac41152a1a5422e2a97ed0990c554bde97b8b30a5f7146c53052f9826e0fda97bcb210c6e2c9a97ac2eb15861cac54f52d9a5b22f82979c3db0e194796218842f002945a66329169224a0a848f252f187520b24977c13d00294bb668781ef0e194bae67c8822a5ab04fc96a8c1aa5d34b943a452e78c5618a409b851100dd4b9631992e38a0e18a2970c13f18360a2c1d186312132476c0b685370ce14b7e6518e689e83004c7a051db8c92476a96ec6470b652fde3b78bf6a5af435496b52db8516426296cc51501194a8e28a80169f8f01b47e3529da54617c494e52d7a5a2177a96ac6310a6e0f5c969c3a3074e0afc13652d18dd21bac01f52bda57a3d02967c017027a18c2966c6030bad4b2e58d83c115a53b1e7638ff0a5932e2c582925f16354b1e59c857916414b163928aaea5871ffc3b292bea5832aa40ff8adea57f2e1c568900316314af639c898aa577010c01f85dca57342b41d252b795ea2bf457b8def1601225e4258896a56b2bd45538b2b15ba383c58552b38d3a1a7c857801698630f6c61852b18e622ae2957d15f23522da48af8e68a55b15ac3e352ab95ca18dc56f52a996621cbc5bb5285a50a2da2953c3a1056a11ea952cb410b162d42951cb210bea2ce28f7d1ef15fd47d68fa8820a2b345645965247879e491a94bc97b252d491e12d9246a5432bb42038b1aa53f2c5469d8ae6a53b17cc5935159967e2dec5a791592537162c6be4bad975a4a661a6834f15494a5e58c8d3b15d536fe42f88648c4f189c6df52958b163b2a949d1eb10414a46575840716314a3e3988aa0a51b2c5c2038ae8a5171fcc58b9289878239a2943c269075144c61e69130a50b18dc59f5283967a2dec91087028bdb2cac2f68b4ca50348d4576527f8d4a2d3293ec27915fe49ee3988aa29c87024c721527981160234044904ea4db49b45c6527780f22b3293ac21d067149ce6c88aa499d333a41985271a40a43dc6ca926f812244fa77ecb1915d62dec77e8ab4a4db2c245c08abb163e2fd4578526b96e22acc58b8a1b159d49a65588b1517ea2b9a933c361063a072451052658e462c9a7a3cb1707f62ba25d7cf4716462ebc59a5263a4422cf2915d22b16a5470e8e18b1ca44348845bf502d908640b2802d005195d49866628802a4bf32bc6898d6c9c1f07fc707525d9006470455f8d7315e548de8e09237157d496e40187ff0eca384292cc7f91b363f7441052578c1e285a8fac82524ae47d219fc87b08da0cfa92bc7a924993b16762897b16054956581807915a1494e060803ea4a3449490e4ff19fe22c22927cb0715fa18dc57b524d9602100458b51df832e477a88bd1171715492e5848b8d163e461c36451df831e18b27f9cff3168936766ce8d6d160e477c57e524981b616da923c2db0535491657e867715f1490e56b8353163d49061ae8318a47f480c34d862aa47b145c3438628a47718ac317869d1b2905f61c7817d025d09661ca839105520962905c7f5241548e657c922b1b8d48de1e08af2a46b2b743938ae8a4671d946d0523195f22b8458781a387f6068a917c2f31b0d36f66de8faea45b3c7c541522b969218dc59a5225a44a2b7a914c2f315d9489e0728de6817b02f401f522587f62c32911cae70e5a2bb2910c63716cd48469088b3aa43f2bfc4998ae6a43b2c0472a8ae8a09f004c72e8015209d486e3b88d84a43320ec9078628a42f07a418c52158d0a175a909c71915cd484638c8b3ca41f15946ca520d95e6101c56c520b876e0e52904c5db017a217a901c13b2405481e077803e9b3b2c7c5878b1322923672902c629032618ba901c6f501113fee7018ffaa4030d7c19c51ff969e2da48fa8cf284330cec19c803f043211b20c9c193227d47f610e8340a3f72c1c2088aee84df09bc16451f98bee33628fbcaff08022c52260c0970982150431451f59606100458c51f38ca22fb28f8c013028147be1fd8b14a3db46fc4018dff1c2147ae3cf879916f5347668e808ca3d30afc15c829aa3cf2b9c1a48acca3cb2d3c33b8b68a36f06648db44bf8d32478c25f8832a3c71a642eb51e18eca2baa8efcdc915f1257e4af8ad4a36b006c28c91b48f63212c3d851dd99da37128edc64d00dd47665918723169946268eb91890ffd475e6e391d592a22b428e9cb41160a2d44569858b1b720bb477851d182d605b418f51cf86ba0c728e6c95116050c861ef8320a3970b1c41951c995ee2d1403c8ac4a38f21043d851c586be0c728e1c3ad237547061db83b1158146fe57f8caf162946f61ef831aa3772c1c5778b1d16fe3bf455c51b996da17ac5a951b5a36a18c28dbc0910322365431851b582c206440a051b387ae0c7a8d8cc1b22ee18a28d7c0130ac62982114c063045145465828b831712454456951ad81a616da8d5c463053546362c5918ca353200c31b8e69167d469e55d87251701469654e80791602468e3928aa2953b))) (q (q (ReplayFast.packedGroup 6 0x50ce1bc838118f529e653c93d596ca4e3638c8b66a2830dcc1be914094f34f545bf8b3d16e233143b8938d136e34dc4d88c6514f22b3c58082ed1a4a49467fb8b4c94f3331453c87eb0c0a3c8a53ccb8114f249429a9cb8d16a6449c9a953d5a8664f54a1ac71916ed50ce3f5860527e54f569ec8e4b27a950c61a18b7f1702498c9269329198a328c808860906f23fec2988ae8a85f2c5438f8aa4a85b225413f494b929609fa89dd263227550ae2c594299b36508e78089c29f1b508c5bb4daf8c5604ac662863725562d14586922505e636bc1d88f8ca84f1fac2f08c20a84b182460154238e3a2cc2610c7db18420c6aa10c58b203149ae5a18b45166a2c3433b9004a2772c045bf8b81224a401458b4751907a2fc440987510c59338e89d8ce324d5507e5a58731155550768108acca837006c9da8630a83319543868929052e2052a0bc15f0c555056457934d1251504e6d5864b0ea630d4314541195ea2c8c9989352a81f09e4580540d8e622aeaa05c731155d502613c927a9de33bc42d254079092192c6d58813125214e49c05405909627b2a01cb650e3e2abaa00cb79221e2b9c3fc82f303fe35d61a58d74a7ff0b5485d53fd967a2dfc9319032a7f72dfc59e8b010fea4e344db89b11a6e319453ccb6717022d348a386a507f229e24e7c9cf13a14fe6427861b03660dfc370809114d14fde57e924f0cee4ada939d27324d1470e8e18b06a4e7257c7fd8fdf0ee2019c4db88f10e3e49cc55053f58026256263dd06d27ea31ec5bc53f58e3249da9f9c71922594fc63cf8b8ca7df1e7c5bc53ed8a8a1e4a9f5c1ef06394fa6044808d011624629f3c837106645e47a15269a4d22bfa4f3c043011a279a90fd21f16f14f968f58797170d4f8e323860d0b652fd65578ae517ea2c4a77ecefd16054f8630493cca7bf0de47f153dd8e462cca9edc6490c514db6009936ca7b31c645bc53d795522b7c5fa8b0ca7ab2ebc38c8b2916762d94886910f1bde2d2a730cb7316ca44345a58e611b8508be40e822f27a721544f6422f888a1c645008b3b16ca44348878b4b0f3e178c6e489c51386272469b8ca312de1a947568eb9045d4f462fd93cc9a73132c69c53cda79a17629e7c3610dea499c08386f3017936768ff87a91b394f362eb84ed20f94f2e5aa87a9169d41268248ad6a7932cfc3d48b44a78f192428786289193194446453c390664f0c41b534d8f0e4d329e2c34715a54f0e8408f42a0fb18a483e8630a78307ac14d506185da4184788402b819200aa9dfd22911294ef6215842d1e813fde31b8ff6a1d30bcc3fa83b10d920fec87453bb9f522d429dcc38b1e394ede89f8630a76b159428d53b396f62c645758e0f15694ec60f691cea75f19444cd53ad8c9620fc46453ab8e5a2c529d4c72d15fd45e60489178a74f10e441d53a58122006c28a81410c614e8e0af806ea7431c3440781e924814e7e39d8ab49dfb384477e539d8122023c3e2539b908e35129cbc84713c5480e9018630a3132614651915f272e4622840c56921014e5e3199263250a18a43b293969bc303046f086310a6e18aa9ccd239158d4e5e2838ec2a72b4bdc3919262a39b475c8e653939ace20ea974d2e90ffd4d9e41b82c726cd4e460c58195024d46fe8df87710ffd4e3e00980150ee225628dec36f23794e365b88b0124c61dc43fa87fea7171f1441d5389885610b479e538785be11e29c2cb0716862d4c577858b05e6264a9c1c7ff21fd43ae3fa90eaa7031514314537f86860cf29bec43725c202229bdcb3d24424ca29bcc15f07e54dde287806ea6eb14dc318537395ee4b047738adea60f1fd498353718c5616ec0c8913ea60b0fe4982536f85e624129b6c015002e25629b5d36b16514b6e31192daa50b4a145c2536b96e22cec94d8b4aa6d32c0457c8af5226a35f248cd1f1002e24629b3c43b1e7947b68af91ed249e4434942876b0d922c348448b12a6cb0dec24053638dea022a033d1c100cd266e315913f0b752506009801712811d7609f875d010525064a0899aa64f2cc497b9326a6c32d4c9158b0f195e2be29afc99b133225064a08caf13494d76078803ea6b72c4c6578afca6b308bc7d7402b818e00aa9abc68f0cae4d563348816a6a7162c79d535184c6020a9a7c2bd0396089279dc7f91e763c063fc8f00a69b1954409534b8cee41ca9a4c51321514d1e3478818a0cf2c5c1a98ace9d2704dc7498fb093cf162427e46a3a0ce279a106c20d0d454d1604c823ca6870d246c753418eea18ec6d4533f8c92160c36c4a178c26285a99ec00505f206ec1cac38f072a0ffc097533b857e0e8a4b3c01712cd4ce64698bcaa66f2cac5968e458fee391299ac12b22fd4cce57e82ed15954cc65918677164d4cbe55f8d9b158135368568d4c8ef318ec3bc8da88ef71dec1dc8e5ea65b023428d426183c2442a0efc1df04c20a6a995c37b0366120a994cb01195e2c5a993caf5195e2c2a4ccc9ad0c6e26627d8cfb100dd4c964948816a64704f4990c28b25f94c7e09f92e1195a0ea498ec69b04ce004a98dc7f1136e09fc0dfc409037d4c66218842f1e8140361c9900d0721231e84c88c6a62f026c04e84589a0b004c68250fb9a9a39fc87d52e5925220626a6c3a3074204dc6a652dd8ef60f0c72f4d4d84c601ba5f3c9ab10ee268465183c517ce) (ReplayFast.packedGroup 6 0x162c66286371b9227144e1886f112a328ca1383ab24c14d4e62c849d11f23c141b9935315fa493c2f1867726b3392c95b535398b2127447c8f050b160dcc64c8cc526a62d9c57482f31e1630229a9c49d11f20dcc7828c59088a1e7c9eb89c5138627244378d37194625bc6538e4b24c93c161b98f04a3af118c832c1ed2481367e2c98d9e994f3ab431b85e30cee329c75c93589aaf1c945544c59893a23e41b98c991c96447a47cc49d1aae0d9c62c87eb108a213c2f088f916fe2d0c5a98b8d224e162c8a48cf51b5d23e624e8d5718b221141b387eb0bc2213c19184450fbe33148328b3524562be453d8a3b16922b1c91c8b55136e26c44dd800311ca31944b7903d1f42282c44688f91a6a0d645918f9f0af2014c3625065893a355c62c8845198a0d9c3f585e1109e34d48eb8acf158a2b2c56b8ac30b1641928ebc49d0fde355c62c884f108a34d41b387eb0bc2475c9a993f72766498c5b39125165615e476d53b3a3ae1b9c8f5872328214d4e6628b0905da4d4a8ebd1d715ed4d4e37393caa3af0edc6628b3d16722d1433b879f1042270c65186e72351355e24e8c2b1aad46963d480231386375a6abc49d1aae2c1c5bf8b4315aa46949f89352a34b2114654912d8e4a2ae26abc7ef27661b9c6ab4e698f3e104479488229aaf33147fd8d57225a2c026abce691aae2d32734ce69167a46945b34e69a3ae2ce45a28ac5167e4f246e483b71a2639a28ebc58b279647ac9eb89c31946008c94291d6a7af37244998ae4a7972dbc8c38ff6a76712746e6c8451b994de65a693298e4a2aaa8d2cb8115d23d84604512d95fa2be489a8b091adf2c0c33b8eca9aaf48ac5708ac716aa4f2c6b7449d8fde12748d28b0716fe2c746ab912d171a4fc46b689c511e24de4577836126521faa9bcce0f15724cce30d8c6aa653185c891526d8c363fb28d2c49d22661fbc24e8d57225a33148d28b0115ee2be489a8b0915b21b9c5e5caf3080e1e7c41189c319462a144c289c512fe28ac53589e524b62c0c31f87651cd2008c3a583c305ee0bd4444888111b6216c5e584cf19ad46963f7849d1aae44b48d28b0d161e2b6c58f8fdd0b160bcc49989c3004616b2935c725154946963f7849d1aae44b437391a5230a49ac7f9918d0f3e4072935ccc524d647ac6b6901d138a44ec8f0526b95e2492c17990189a63186c698512d908632e48964d57893a355c899c61b10e1355e6ab9133093a48fe30d8c02a30b2e045bd91eb2309469659e8b45167e4f248c2c765203944ce8d2926c9aaf12743f7902d108620cc3f387e5058e185c896843b06d6355a896c8430dce4f9a7f2d18515e936be69a8b30893b12746d78dd9224536be24e8ad516fe36768998d9d0fd533f64a68453018e33f26cec61d18f71c8c598449d8fde31ec59e926316ce2d342f19329136e21bc6d880c51b3a0de49f5831b07e70fcc0af849c9b3b2c0456782ed265226dc5a6858b0fea225263dd12d175e31ec6ce8af715fa493c57c8b0915ea19dc6f74d9d9fca31ec42a8cb91b3a36cc5fa4d9d8fde31ec7f28855197236bc31b8cc50dce1ba43758d9d10064d7c1bc83ab2313034418d4c7b8fde48fc7f283610dce31ec24e913f238a0c6c0f793789fcb44b492f912d24ca1fd489691890c6e49744db91d91fca3e6291fd12d24be48fc8c4912d0fde0de493286370dce31ec24e926b227e49ce0f68d8ca4d71fd492d89b711e21c8c95a523fa25a48fc92fc72315e948fe8c4912d0fde1b9c8e087f51ff64764a1092aea31344b43c64d9d9362462463282f31b3a2bc28c4c9b7136231946ce8ff3112936be59c8b3524d618cc6d7512da25a45067258381234544b669a87ef14f218743f5834306f20e043738ffb0fea462447793b324622fd43b28ff6a01b45e441d449d893a18aa63dc091273a20ec0c8862b0c6214dc374851a94f34f5c45dc3811c951fbe8238a790fde328453c87ef11763f7c3fa914114022dc45438b3b162a0ec45bc93ef23ee497c80e8d6d0c66190431f8a510eca1ddc4e180a7247a2224480923f271e18ac46d829d0256403245dc6010bb240544218f068fdf29e43f78c7b16e222ec8964c7b8e3229e43f788bb1e451fbe53c921124e62dc45a587ef0c2e44b23f7c58b16e22bfc3fa8a790fde210c5bc93ef23ee208c4e2913b18f62b9a89dc2f311291fbe5b8913b0fdd49ce7ef9141a28246ee38c8f22a28329e430b8719162e21c43b886c9137a21dc30b8ae91426300c5594c7b8fd60dac1b08c7a9bb7185c3f548939da6224c1c84a799bb60dfc53c8c991bb544ce58e8b07075a0e041b691ba9bb7376c823cb770e322dfa6edcddb06f21fac8238b710c3a44b2823d38d0fd6182430e8f050c6e1c645808b4d16561fd48194f058fd618748c1449d8c623f1c29b908b093a19c26edcddb208e3c146ed9047202218241c085d901c649ca823c34316022dc45678a2d07022aca782d1331e0a411c5b24f059e0a44ee1c0836d24d13c16899838106da3fec7ef87710fea3fdc782513396760e048994ddb9bb637549f04ddb9bb62d9459c904793f62c4c9998b491596162c80c8bd89bb7376c5808b71169a1fd49fe8e4b1655376e6ed87f515fe1c747258af49bb73aa46ed906d05da411a6edc63724ba26dc44a858b1696392c6ed4a7994f24504a1994312275)) (q (ReplayFast.packedGroup 6 0xb9458282fd050544863918b2e97971fc45e548838f5e220a1c4c765071135968c7912093e73ab44f9461f8c3e39623c2c84d0f0a35943a94c238656039c0728c228a533c7c29441bf8fe206fa1c4c7fb0711409e1b9902693e71fd44f94f758bd23dd2749ce9300dd465e7669196a4e30d6c9eb49cf868a273a69cc5e91a71279e01e89e6a4b73b3492d4ec1869a3b0290ac60d1f5537be2f78dee988f134462349038bc6240a67ec7f919f9482e27392cca4071fcc944504f883e4a9a408c017209d187e408861e93ab18e44ea49c18bc62702001c2fd000546d600b938ea35f16c4938507f8d3241fa2f2c5e52535466e34a9396a2ab1c1c9f2514985da482a2fbc5f724293f568d78c1a9a3f1fd468f4ec7870a3b1a7d4c6510b652e8617e8ba09df70d6c69f451f8ace4552244c51f0911061e40e914882b7061c0ad49ef853227ba2c2c2ed0b093ae61bd8efa859b032431c9038813b026c04e845a85070a0c1728dcb0599240e064863912991d4633c819f0d7d12763928ab6859b0b945cf82e51b222b4c3a88f4d156e0bb45a08b830ff62df49dd898712062c6c1d68b91093a0b340f5870d236a20623a8c2e516822d442c58ad305da2e0c3fd8b7d1eae23849dd898712062c6c1d68d9117221bf40e88b9f059a12763b089211d86195c97142cd85ca1c1424d91d30c6618ac982921885070b941418b010e422c12141c2e50ea22f1c5dc82e5093a1d0c1418bb106a60b34652c72116fd1d465a08b6b15a62e2417685750fea4eec4db449da2be12746528eb90ea22f1a75cd15f163a2b0458791c1255e0bb4a1047518ea22ec2652cb4316722cd45868ac5076232948d4449d96822dac24e8ad29b232d045a88ad316362e2c88b942a999719dc722428397222d045a189f114ee2ce459a8b0d158a0d4c1d887f5185e0bb44d989a11946336c4808d731d720c34187863b050621ac44088b31142234c99e80cd04b302b412c4ca5994a30ba46ed01924b91d46176849d06a60b3478e8b52893b0bb45a88b890b1640642ba42e5893a0b943a8889d1092192ca038dab1026386c347815f02ca1f9431686df0c2e145c2c3475185ca1d443738fd505ca1d4437393f28ea337643a888bb0fc50b963a8849d1996212417286091a4a17642eb93cd07020de426f93e124f90b96172849d11ba0db43f5861d1b223ea488ed3f31fab3c8c5b84fa98dd627dc0f681071ed303bc9684ef396961cbc5914ea18e322ca26c8c7511996127442588dd06da1fac30e911f23d645947cc8d9116022cf458b8b4d05da3d846b64d9191ba0db424e87eb0c3a332c3a88f991096447c8f582e522ca460492f8fd519fb10046b68ef322fd23763a8849d1996212c8b288dd19fa47ac6c88b01167a2d345748e3b0b163ca26c8c8dd06f2392c6c8849d11ba0de417289f703da4f224fbc62923361c143c389f69c9f0de47504d91a802237267ecb811bb24f7246ec49d1996212442587511ff623746b7875119961274425884911ba47ac8b292031d8e38ec37c89c513862394478890119fa2c5c5678ae9075a000c4e8894704ef09dc7274cfd99961d4424e884b109223748f58e3b1386240476382e522ca33f45878ac71faa45fa67ecccb093a212c424875111ba3b1c8f58e3b138a272c43b8ffb142a45947d44a1591e23fec5868ac515be4dcc3918d911b162c840718f6891bb3fec8b28b55168a2e045848a1514b62a6c5c38b1f16de44747f98ff115e22b5c1a283ad189e3d5c3ee86750cf2251448888dd029e362c1c886b519f9500e0f681069d1b203474689289adf2c0457e8af9226a35ba89dc5390f1d0b9624e8ccb10961d44386880f05ca0de4a018d25227607bc18c513ba2763f7aa01c379101e1c349d087eb06320c6c0f28105020d44ee61b91eb22ca38ec4e2921128022d34574858b227550061bc8e4b27e54f9e2b08502a2fb1c6458a42e599961274405870d0caa21243a893e7280234d4172917ca8034f9c319849d199621243a8916520220db43f585e10c3a3e6461b91eb242250446ac858b1fbe0bb479d8ef1094a443a9fbc72f16154f9e24e870d1996202c32a884910961d449f382e50fc54dce5868ac51f9a4dca172c38103d61c143748e4b05c94f9e93e83811a4a30dc7ef9203a3d63fec8b28e3b138a2254908858b1ab1332e24e8ccb0c96501c6d588130532504c8dad41707d9332e3a8849d19961f9c8da941507021f8a8dac49d0fce204c40b82990f1e0dfc1bc8e1a9997127432b870d199622bc49082950e0a1ba43f2861d1ab9332e3a889ed1a9e49f262ccb1528022ac23abd40316cd1d4624e883d1e2e127441e8bf1106e0b1c62c889d087a06443a891b50eae480a62cc49d107a1f9c1bf93e68fdf03e496847e3a81e09e48d1449d98b212743f78ccb0fc64f32665cccb09391fbe24e87ef0c0a17642eb84df0dce4f866f092d0a7af07b49208473048d4f263918725154d449e37581ed048e090c16e822498b3349424e48f984aa148a24ec49d11f2337447c849d06e6326462c8b7f16862db45a98b8d224e178c2c5914919ea392c5984c598fde127447c8373193231645a6922b16aa4d4c5708d3523b14d4e3cf8af9126649964e18ca312a21b9c5a74c598fde127447c8f0506e6326462c93531a6a4ecc930926516cd4ece37391eaa4c3) (ReplayFast.packedGroup 6 0xb4446e891d0b163b1c3398c590dce45948d393011a7227144788dd925693166701823105a2237438c8c589c0708c417282d111ba24747018e4f86ee0b9472181ed0dd6089411f84a10631380e11882e505a2237498293f2923b162c3398ad71ff61fe4785932e91bb247446e4d9d88723d8a48ec83d13da1c946a78a9e91bb0b9434f869d0ce6247446e8ad51e7a10e47b1912c91bb0b94339869d0d3e247446e8ac7003e10e47b1932891bb0b9434f869d0ce623746ce896708723d8c9624dc18dce4f3a6cec3610b161fd431b85e31ade38c421c8cb101c6172c4a98d9198da328c4828dc1184135be2f186370b161fd465789b7137621bc69b889512de32d46fc8db11ef224c417d82f912e23cb246ec58b0fea27745318acb158229948e086370bc60a7440188dd136e26ec17d82f91a6e25bc2e487511bcd313e1b58e4a923b247456a87251572315c63d491d923a2ebc6278b4924562c8c9b08de31b89313e3fa858b189e0bcc57292ab1bde2b72627c9931b0e26c42659326923b24746ec895e97371c64934491d923a315c563491d8fea162c62b8acb1ff618dc46e48938fea1b2488087fe85a308c47278ac485070b1441a42318506019c5a08b0504622d445be86891716162c339918e8463019c5b58b0516822d442c58b7d24fa019c582823105a21fec7ec42d180ce2c1411886f905060bf46c88ddd1fb219cc5a08b5116fa2c145b5891d1722162c1768899117a3ebc0718d8709a2132c4c988e12776261c4b68b9b1526283458d8a5313aa0a742c28b8905fa1e5c44982d1105e127453cc36921c5247658d82ed14a62a4c5068aed17420fec627489396d62e445298a9316a2474c35e87510aee2472168c3ad05da18cc31a88130ec21d2c1278255118508c60338b9e8347192c424877d1025019e14181a30d1219cc0338b3d169a2c045c0858b1e02270c6158d9b162d019e14181a30d1219cc0339135161208c40fe925e8463061c17e879f1042271444a91331ff5019e14181a30d121a1c33982ed00ce192c4248813102e0b443d8889d0ea6459429f8ea9046235642c58899117a179475042318c2e08c2168c8490c96204c40b829905fa386c1f6816503fa161c30d86e280cf0a0c0d186890ce630ac17686b11126019c53d8b5513ea28ec5878b530ff2401420083ad0c7e19046cd89c51386239444a8ca31202163c2c6859d1da60e3c18988850376218a033c58b05da0bf453c87f5132626c403392af230e1dc4168489385da2c3453b89f1168a2d0c1d687f9200a10048038d9b0a5e270c6518901112521d6559873d165514a63cf882087ff33d459341a3850619cc0d18a4b16ce2cf45028b4d1602178c2c582ed07fe21d45c087f91e02225444c896b138626dc63992a71ade48842948b7e9adf22746e18b7a90eb0ffc4228b4d167a2c045b38d9d10ea2dfc3d88b7087ff2d3459e858b160219cc58b83ff28522e021ffcb4d0d3e1a7472e829d16022c5c59e858b16ce19cc2c28b7f107a35bc4ba8d4f16562acc1ff86e716f50ffe1a889d505da162c2f187fb1eae361c830896911c213241ff8e891eca3afa6b7cb010b1616145bf883d16e221d63988ab30e5e1fb459541a3850619cc17e81a31b9a21d457c8b550ff21e7c41089c319464e645a987b11ab121d66e686731e9621d4584837f1fca22744258f171c0635ba7f2cafd0bc6493c9ac48759e96162c6e6867305fa0bb443a889d22ca225448289c512a61794339827925264c1459948758ce60bf413c9305175e21d27a5cdcd05fa1c8c59093052391304e2158f4a90eb0bb46098b8d10ea2cc26cec58b0b091e3600980172281068e141867303461e3457c913515ee2bf457985e31b3a2c247f2836d20da392c3738af522ca33d27f2c79f14d627947018ad9080e0d1483989c511e234dc82c8329065617241028203244d3676583883d12ea353c7f2478d85061e3433982fd1b3a09e4982933d0e462c8a99ec58b255e447a982c61d00923b943568197031a3852957d42324b1367614181a31b3a20f44ba8d4f279148e60098017002a262a50acae70e3e2a823c6c67305fa2c343c68b45080249644e289cb0e4621dc5908d3514291e360d18b43107a25d43c65141802a26b243ac4cb0ff221d253ccb1d16a650ac5c641a383462be457b87fd249e2bf42f1867322824ada0d1c7fd0ce629e4957922b24722d2458789b7137623c44b78dc5164634d47258ae106860e040d152af8fea0bb43fe858b0b0a264c48289b112a617949938d351c960e045fa529b8a7e162253cc78d1a6a29e2609c7f505da162c2c28c131b0d2e6e2c884cf1b0d0a0e94d828305ca2e6c5ba878505ca2e6c5ba8b0505da2d445a0858b17121fd44c989b10dce4aba971c2df03d63ae2957c2fd22a12e6e1728b9aa5370a0c94d864b05ca2c6c58282ed16a22d042c58b7d255e2dd49718b830efa04345c58f010f3e270c6b652e3960a2df43fd8797275a22545c589c51ad94abe17286f9173d155e25c806e8a9b155c2a687d491872204442885b1186031c187831306a2077294dc2e516360b945a08b0517121fd41768b510b16264c4d882fd17b202c6058915085070b945a08b0525360a0a953c0c90c72169a94dcb6b16a2162c5be927d8b0a2e2493e9289a38e2e7a93ecb8b222e463e3cf8f3a8507)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c2c58a8714022dc44788d3726d6172426884cf19c2313c5734d6f8e32242439788bb165535961098fd499c30bac2038345184532e64048ce116e21c8c5948cb91a731c945584ce199c2202267ac719162d338638c89091e4632e641e87ec9963204c97988149013202448ecacd0e322b3a404c809123a411a653d0031a263722404c809208d23a65018c971e7a10dc64348098fbe08bc908880916962c545b2910d0b16178c1e089f714a22dcc01887f30e0626dc474880693ef280c4fb48e996e61fcc90189b9137626244b7875111d127de4fb8c8726da325e5e5813f20c5321e09e9287184927de21a914f086e005c9fa48e99a6e2dc45438a0111d2225403f867505de27da404d2110e32292c5458b4d16ce2c5c93185e307821dc440489b710de23946fc8db1094a00ac59589470c3a21c45744c25811e1a7c9be8c218a324b3a5e5c6f326c5280e34e81890a2e1ee45f086311f8e4fb41ce875e93ef17248188de6923b4f5442a8c370fe2484431b891d16e22c5488793ef1bd2400a48ec7f10e322d349fe8b2b0fda2422474cb7314a21c8c458c57b1d8517963f882eb080e0d14a16452995e234d45994283a5be270a0c3cc2b05ca1a24339828315f22c0455f913515ee2c247ef8529160e061c3cf8821138a34dc2f28af511620d846ed48b195f22b643738bca85074f7c1414529909250521c9c7f50ff22e32141c2e50d122b5c5638acf0ce62b142c5932f07fe271455e8d370bca34d4561422f845e0e4c5c58b5116fa2d042c58b050ff22e441188ad30506311c88b8b6b173e14a41f186e7252633d44e28b2f11e234dc35280e311620d6c18c86eb280522c65be85c9099e2a4c5068aed05e610443928c2506522adc1a18049224d14a63fc8b410b162df45c483ff0c6e2bb41ad8d91138614a21ffc7f905e63c321c9c283045e2e441188ad316a22d045b58b05173e471c5c486370fea162c5be839315da10a4643835b0672038c6c889530b96173433984cb1a8a4e4c59786eb058a0884024927087272d045b58b05173e471c5c486370fea162c1798993136225447ec4283845e08c4582828315a62d4458d8b8b222e2df45a0858b0ff22e442008d9b1386271469b85c916d61a944e4896f12e2272c43b886f1ade2e241c9885728290e4e26789011682162c5298a93141a2dd477f890505f60be442d8863110222c41d7895d072609d41258457033e379a1f9c1ed05a31bac19a4283845e08c4569828317122df416883f3093a50540f6835d27424904494880d07fe37744178f6287ff1c1425c89f687e7338455b8b7d03da0dd437583350092448219ac24704860adc11242d1845e2e7a141c231045e2d045828b9116362d445b58ad316fa1ff43fa8d6f0c6e32bc33989b710de4eec6d882f3018a2bb438c8b7506be30849f583f2845f08c416882e50ce608bc5b38b3d169a2c04567858b280a2dfc3fa828317020cd450193fa866b2c045748f2924390a0e3fa8b4d0d3a1a7c4228e5d050610ac574883505e61eec7fb876516f508be1728673066a0dcca02822f15f23f9457b422fa80a325c172867311d208bc5b68b8d27e21fe441089c51a6e388c0718cb10e322ddc3928cb923ae2ae2117c2e5280a19cc3fa822f16aa48ac38c879f16964994410422f9e0a1fd417286730b1608bc48e8dd9175e0ffc501c3732766498248ecdd91ac908bea02822f27b123a6a028c9705ca23a45a98b4316da2e348fd858b0ff234e45989305225923a664b940511d22d549158ae10e324d4c5a548e9992e0b943398f050b161fd46ec8baf1aca1e7c67a88211e522b72141c84506e610a44748283067d0cd622282e50ce62afc5638ac51596162c19a8ad70ff21e7c41089c513862724651896f123a1ec44258acd281224145018ffa923b34dc4378ac5194e2b5219ac2e5157e2b1c5628acb0b161a7434f88452086299441a8eeb0f762b444b187fb066a24743d88acd204e18746fb491d958a2b544c986371362254219ad0011ff50b46172867304620b445b38b3d169a2c0458b8acf0b160cd47218b811c321fe46cd89c5138634dc35280e319624dbc5744335967a2d9c58b8b0105ca19cc19a48dd9a6a2caa19acb4d159e35bc5bf883d13d90b46172867304620b4457c8abf226a2bdc57e833511ba390c5848e190f3e32c407186a51a6e271438c882115fe1b9c8b248dd95fa2bdc2f182e50ce61a7434f906b08723d8c4748cb1058a038c41a85cb107a254c583924f1946370492d433595f22bdc57e85e315e60b943398ad9066a2c243cf8407104e271469b9369260a468a19acaf905ca19cc46e8aa30e622bfc19a924f107a505219acafd15ee178c19a48dd95fa2be457b85e306ee1f9c41e924f066b376495b42d185ca08c416888dd123a0cd4391872516464c14555433585ca23747218e191aea09e41b088e91962088419a8e03820a1faa6bac8dd05ca390c70c867306d635d465880e31c062dbc5898d9b138a34dc3f585e11f5d380e071858b0ce6178c2e58d37138a496498293dc9aeb162c56b8acb15821fe42008d39260a2b0a62cc9c51a6e1a9248ec23105a223741728673123a2b1c5aa8b0f15c21fe498089c511e2383c5558e4f1ab1247611882d111ba0b943398e03123a2dbc5898ae5155e42343fc82f31ae92476701823105ca) (q (ReplayFast.packedGroup 6 0xf6489581e90e1a4b9c3398e43260a3adc5d7911f13fe47ac1fc8827138a34dc8dd936a91bb34e45b848a9a3d6209a3d1c13f0eba1e8c31848078b1634ca351c4a30fbe08bc02e8807192e1a8c4fb8a031012309438c8e5c9013325c00a914f190d1a8e41e86a2900f1f7c117805d0de61bd49e987c987b21f249a88e7f0082022c044803f14e91f263868d0f0f063a4a3d1c51307ad13263c993ed184d128e264805d03da128c3d0cd571679132602e84c906f2034418e44c98dd61ba401e8041099a0ddc12144a38dd61f7c117805d0dce128c0f684cd09924b145b344cd8dd61ba44a1872512c913262f181ef0fbe08bc09f92d525a619cc1d583170186038c7d78dd912a634dc651896d22464e5435e80651e7112ae03580690f21128ea0a83d9189e1b9c25184ab10164bb46d644ab87b2343c49087870f1204dc7d88cbd1726099460e844089471b9c1ec83610dd60c649768921026e2e4a02ec05d169a476439288bb1555027669a8bae80bb20243ef822f1972162c02e8b67162e2b3c04e8c4f16fe498c1e086e716f61fcc03289b7137625bc2518795095634d41528b2b0ce6369a251c05d0fbe08bc4048cb9159e02746278b7f24c62c5c1e086e716f601944db87f30b16128c255cd6f15d1128e58b8acf189e2dfc1e08b6724c6178c5458a4b140a162c21980e916f64a0c90187f30eca26e44dd8807131e25bc0648d3516561d446e28579094619d449e87d4840319d433c886d127212243a440e9992e06246438e5c813b2c5c3ef822f17024ecc5c08b67013a2dfc9318ca6813b2e0404e867713aa178c5458a4b140a162c9a5840705d60d144e289c71392272c43788e511e234dc4c7896f10ee41644e8832b0b92270404a80e5110a03a410082cf10c61aac2438e1681d32a2c50288850b92292c75f8a95099a387c35e88630d561144031409d8cee27542f18a8b149628142c586f915d21b9c5bd87f71b8627144e389c9139621bc69b898f12de21dc35285c91382038c25580e9127a027414e84090992385c8058da71ec224c435dc2ef0015132631986ab0686132419e833b08621ba47ea80408d5718cc229845907561aec65d881889930d0c1a8833d041e2aca074c19f0d8615e446e409d8bc6162c2e48a8b1496224407489271c2e369c04e44ab89922372074c5e30b1617244ea8a8b1496281475f893d11221da445489270faa03a42bc85a9013b24c426a405d9012017404e86e714b90276404805d013a1b9c3cb8b18813b1f7c117880900ba338465c8cdf013a378a050c87b08da1aac35b409d8df21e5c0508f190f421e8c31b85e30f2a0f041a28df710de23c469b84ab013e026c04e8f550d8912ae2c585e31ef241646fc82eb078218dc1a2894d018e00944818891123e12ac339883b07f2274410185a30eee411405d8030895718dc2f18def126212ac296857681431e5c3ef822f1e321e843d187970c6e178c3ca858b1bee21bc69b900b1ef21f2405085cb0dce19cc1528aea8f93027c04d87c91f7502861e08759033e1d440c0896b12e6328c43b80a1006137de4db87c90061378e3cb86e71709376e07285cc99bf202466f805c9b831fc433b86370bc6162c80189b7136226ec4378d3718ca25bc8058f790d4a34ec3a88f1f0eb133866278cdf8dce455202eccb910121f7c1178ce1136e271402e8b1319be2c7431b86e712a22c6266fcb13189e2c7c6e185ac80bb33844e289b71012017456587df045e2f7466f8b6f189e2db46fb8bd699bf1f7c1178bdd1046101c57283f9258a0dac6e04963851609b202ec96300ba1c9454f405d8fbe08bc4048cdf189e258c67089b7197244b41e0863700ca1c9402e4cdf8e46258c67089c51bb64d2c66f4ddb8e4a378a4b1cddb1176258a6edc72319c226dc40487df045e376c4048ce1138a383c29486771c3222ec56e4e199a6a1b9c99b4daf9b5e2bba707d34b1c45376e62788bb16624bdc1e080650dce2cb2670cce124d61c8c45d8b0a99c334dc65c858b1012376c6708acb15ae178c33b86a520ee17240718ac3098a1c947278a9e99c31c943918e0f0e461c9465c8ddb1a6e23c4437858b0bc632d470c8abb14be19dc2e484d1099e33846f14e199972162c69b85e31ef221bc65a87231bb6202437c87df045e0e0470c85290cee1a942e480e3098a133c7278add10e60cec109820f07f210c4373916919d61ba45968969011a3b2c4e080a91faa0bbc319800b0b49393e1c080490c3a38542de85031eba12e404885889c33178c2c582eb068a3864711c8bb1665386669b88f10cee403c38585c89bb7376c3928723153e22ec5614ddb8fbe08bc4048c4f1bb61c943918ab911762cc26edc8091bb632e2707caaf11762c9a6fbc7650dce2da26edc7df045e162c39287231bb64f2469a8aa105d61b9c44a87f31569376e2c58381117637dc6ed8adc9bef0bac37388950fe62cb26f1caa71a6a2a826edc4331b833da419d4d758d3e10dc41b4d6f85d6225265cccb916793596554835115be4b04175900e99731c943918aa911762c822bbc5770c761af46f18030989f20f4457c8af123b4d348544809923a32e440487df045e48446b78b7916e22c545b2910f27de34e45a58c4f138a370c839882716e62b9c1fc836b1cfe43ec68d86f306760ce4386851312b2477c6b24c4f9696) (ReplayFast.packedGroup 6 0x17430d8c0310e933fe424891d923a205a67cc7f125d533b6946840722f933868be8b1699bf44cc02e4cbb82f21152467d1eb119d32c609e9312990f484c5744c2185d60d1420c4a7594ea04f49709287011129d604780911841106e424864b1b5632c4854853f0c361b6202ec05d08361a641728a750c0a478c2ec84df09b63c1c41e8f87190e11b421a92e10bbe1bac7b687eb02121412653c423106d321e0488c01086e321c9ce4c5790f64342483c46f1839106e4838edf0835241e483887497fb28045238a8717f9313e2a287908bbf010c01f85de98830894122490780ba241c20d40e981ee0db40748f669873084c1224c25a6f62dfa60ed33b074d303e2ec80f125a12a3624b91a0935b1ba437589ac8fc7074412047578a06140429d85888837106c53a87571bb21f8a53ac75710e9280e5b2872f164d27de43d90c490eb4f2443a441b80ba182420d49b58c623fe4315441b8836259642a87e4892714042498f308837106c3ab89fe929b1c64484494396f61c7c55a490d868a0d2c54f48e99032151c854489d95ce225e3978adc90bf4fdc58a44c9868a363a20dc41b00ba1324304805c8f93195c3868d5d124207ac38247c38d8633b472244c98dd21bac42f813f09921a5c34d801301e243e40618dd512ea04543e18a611b2a3dcc7dc47c38e1a203c12d80828ebb22a494688a91c8a4a42264c5d70bb237842b086308837017420d86f50dce1bcc3e49279263e04fc3d18cad0d36225c0098ddf04ce020c1eb83d50a2613243af441b8dce4844373805d08361ff49ea86370de61bd493c931f027e32b444b8c370f861d747598c1a8f8704fc65686730d361f0c00983ab04ce020a44bc42f08622042404c5d709da18a23e1c7fd0fe237ac98147b18576091220dc6e700ba1d5c20d91288f43404407b836d1ece1a5c8f281068837187c3d0813f083632b41d3931d0eb91e8637a86f31286259438f89588eaf509402e461fa6ae32c220dc80f2152144c53040e999d60cf204ec03f00820cf202ec05d013a2d34074884523b21c943f68aaa81d302746ac809d00ba1f7c11780e91abe4de2074c09d00ba1ec459a922b0fbe08bc0748ac6883302dc40140e996922d543d88b530fe22d3451d8a7b13ea11141c286e7169e1d943918951136e26e44d8897f1312319476c897b228e0aa433e867b11220204493890d08360bac4c9909f091a335a04ec05d01d20dcc64c80e900ba0dcc3ef822f079a0c6c062809d280a1064227d21127aa178c5b88b8116fe498c3b88db119fe32aa20cc09d00ba03a490893d50bc60dcc3ef822f079a0c6c06284190c6e36c44a28c650e322de49f78dc8883301740749405013a50d2074c05d1b9a03a21e5c423108a0f4c7058655089e187a074c09d01d20f2c8a6841927aa48443d0911b0c6e1ffc4d88c6514ea4f621e5c09d00ba212c1e58b650eae1cbc3f68b2687970274908805d0fbe08bc4258e0b112e1c3414980e9013a30dc1bf85e31096382c31983d308f6120c1fc819d0cee303c4a640e9813a01743ef822f113a0f2c4228423106e280c64b88e91aea27dc07486731012005c4b3878d08da18dc00989b5007a48e41bf861d22710f2e04e805d113a4f5490887a10fbe08bc1e58c370fe21f0c5678b7115d20bac3b892508f87484c3f8879f0e32372456682eb1ec10f2e9ea8445070a0c8c20e836719ee3534071851d186e18dc2f187f10cee1a944a98d3718da328c4b689c51c5a32d46558803245a1afc6e48cf3079605e415887c28f43411c04ec05d013a0dcc64c805d013a1f7c1178d5f0f4201743d887df045e02746af8373079a0c6c3738a5d2236031420c92c50bc618dc6d8894510de31944db87ff230e29d633b929294bb44b45bf49fd8a2e18ba04ec05d1b9a1b9c02e87b10832027452e4419a2362d9c5c08b7b16fe498c6e1876519f1027602e87b10dce446c53a8acb13fa290c5418b6f16d22db420c809d15c910663b2858b05d6469476588951fd6106420b867f136e18fc3208a8c813b01743d88b690fbe08bc20e809d06ce33dc0718c1d0ce64b849684c1d9872391253ad11b14ea2b5c5c6872327960bac2944a758bc6162c8f58677104227144e1886f1a6e328c83b8a750c6e46a48ea8db1060a3d8253ac6770b162b545c28ecb05d636ba52ec88f1aad0d86292800a80bb0d8402e8dd923b1169643788950b4a0bdc17a9028894739749b6871f1a090d861b084a313ff1a8c4848b708d471c6469c436186c21a8a48fc4331a351a8e251921086c3128c02e89ff271a1f7c117805d0d46128c1b0891f13fe178c2c5871916fe4a0c2528c57165527fe62b912e923f0f6441e8817283236b21b0c6a3094601741b093d52422446c37b891f12e750345bc491fa29a47ac33b88211386328c6558553a5622dda1b0c5530fbe08bc02e83d906c21c340f28dac86c3128c2a9805d0fbe08bc1ec90b306c21a8c46e801d1a1e36b40f281c71f6244ec4ff85430a7e4514220809309de42148dd43618aa601743ef822f07b20d8418c831b038a380c620455380ba154c9e946f790aa36ca2a9c6a309461f7c117805d07b21bdc6d6855303e627fc14b83f91a1e18cc48f89030eae0de451080c51b62251463291a7129b19dc454491fa2122cea481c5e328162d9237bc6a309461bdc3ef822f00ba))) (q (ReplayFast.packedGroup 6 0x27409f86ca8107128c03386ed0de21bbc20d80830d2e1b1c02185d3219a04fc3f289070fd5020e30f84a300ce1bb437886ef08361ab472188650ace15ac09f8fd50e2e1b2c10f837d1952320c2318fc70105187e61584a28abb23c426444a380ce1b9420d84a30aba159c35684e30ba638043f5455d80ce1b9437686f10dde106c36380930aba15ac046813f1faa1b2c5f6861e8947019c37686f10dde106c3428687094613ac363c6c719d62a3438b46c78d8e426c38b808b19db0af468646c7a55a0b046d744a380ce106c36384a30d0e1b9437686f10dde185c3f287eb109233b43888043213604fc5308c1d0a360de43674ced8a0613ec01e83f114c1337e04786ca99631fc46f5882092c71dc46d446cd850e09b2365c96307511b1e36586cd0fc9128e3638da2810709b4041441b8946019c37686e50de21bbc66f884f1952106c3ad8c379fce256220dc41b00ce32c404692e1183610745f68c3714aa4fe266fc0670dda1bc43778cdf0eb6022c04487c72135337e251841b00ce1bc437780910126023409f92e1183618c422085650ac21c5c19987e70da21faa658c4e9202930de2c08942860f25e437f83071129309e1c0823e965b1e645964bcb9f962de23adc13f0eb6306a367c06b1d6114de82f88228947019c25180930dde1bc4376808d027e306c31885370d9e1b5e7e3867104da05b404146cf8946019c37886ef011a04fc31885610aca3dcc3728c1b17da14dc376809301221b5c85480831cfa396430fc4410e2e085c8428d5a8947019c36786ed0c3e128c09f875ba6ea1d6a546c2c70f8d273e3fb89ce949f1e643fb8763139f1d249888dd692871384842461f80ce1bbc37886e50c3d128e60d80670dde1bc437686e509de128a46ec84b1c15233e00b80150bbd204637786f10bbd1b5e03386d70dde1bc4046813f25c2306c145870c9013024c04892a30c511e8e56682eb15cd1e866838a9e8daf0fdc03386cf25c21bbc378861f89463db47c3861e8d9f0fdc03386ef0de21bb4367865523e616243ad84a300864212367c0670dda1bc43778c1b0c5246c425180431ee64212335c799167d070e0e18b6e8c3f010c01e84fe89df306c31491b1008600f4276cf7309fd13361b58e3e89471bc437789590e5e262a24bc72f15cd0fde37280668733206425c90a880cf017482d806685d31594172c631057f04fc53a428387023a3a111c56109f5019e02e806719420174033868505ca18042ec90150836088c24b82e909be31ac3d08399190e44a41fb911b234e23748f582bf0506250a1fbc6f50f4649e21ccc6e71bc21332174c05d0d0a0b9480a8601101213b432491db0c620f5c09f8dad03ca010a111c05d00ce1a14172841b0c02176480a822305d2137c26d83990cd6374c02181cf039a0fdc1fc942509450fde97883a107520a4497c43998dea03c493c42e980ba019c34282e50836088c30088090c660ba488d839907f2355c277915a8733019c02e868505ca106c80a82230c02202431982e907ee13b4318813f073221d21fbd11b190e355c8ad8ced09dd0e661b58d1b092e0272174c05d00ce1a14172901509da18c409f82230dea2a3493c42238d0a1804607406780ba1f7c033805d0446213c2798d32857f233c67a42238446376469942239a66017411183f919be0afc17483f7094621243258817102642a41cc8c2687ef0174699822319be0ba415f83f91a72321c9088a5d186e35643f8858b0c3e0fdc7fa8fdd17ae0bac80c461f8ee2357215fccdf04460fe402e8cff0c3e297436787f10dce13bc97f8633138a270c65888f1194611046b282bf0dae20041d5808309991b5e8f090530eca46345048a4f151e179458c46cf97022c7c5788ad715760f0416a81ff139d187e02e8d3319be0ba411144efa5fe270c65192bf0eca36a2174c61700920e049c8844101260ba2251cc37229a47ac89483f78fe2208c4e18ca31cbe455c67a83c128390e6e1758f0a8447128c047809319be0fdc699805d0446484464382e9225230dc67687f11ab2162c277867307362042277cc87225233b427787710e32363c58b83c1159d13be58a8a01148e2a1c2f28acc87374b845e542e98c2e01249368381091e1b5c53442238946024c66f83f700ba34cc30b88490c96205c409861f0fda0f6c854866b22760ba42c1854307360b24111801d09de13ea251ccdf07ee34cc02e84a32422321c6fb9129186e33b46ac87f10b161b3c408d2ff138a2254175941c8d9f1b3c408868725c21bd437992789bef017430b8c028947212420d87ed0945378e37486eb011536ce567928b16f536be686808a94eb1ba4375808c8d9f1a2c53a43f780ba33fc69986cf1b5e024c37384cd003604fc60e828b07520fdc03591db0a360e6a6d7cdaf12e933fe3258cfe9b5f34d44248db31bc61a1c6d74de394ca265472e8f3d0d6e34147188fcd0fe2101c1758dd583fe1e7c6224db38d1636be97084cc8d9f34d402e8617009249b41c088491b5e023c53486cf25c203f489c4dafa18a08940f18e510942091a1cdc39b0c5d359659e8b0d1aca2b126c7c7f1104a344c72f4d5d96962c545008a47150e2b342c585e489471a1c34584a29aaf3e345bf4cc38fe2330a6a6c291074109968ed92e6830f306c132825b25ce022a033c067030d34e6424861e9a67) (q (ReplayFast.packedGroup 6 0x479a5f6c6ef0de202225f2c6290126023c6ca899a96631efc82a8a45906610ac42c48c98d3a1b946ad88c9142b1efc10a8a150e2d232634f869d02062fb228fc73916610156376805485b710d496d425b879e0b6c23c4163a132193c328862304b64ae442c405580aa1b940b186ef0981058e02a81031f2a1bc437786e517ca29842e341199836308202ac51f02c61b9408c805482c7181419182a508661ef499180a08233181408186471902306c09e8c211489015628f860517ea19444648fa90c5601543148c1b108204f408c81172546058c610c6f125b1058e378816326d92fd628f8103227a2fd44df87bd0c0a3084315813d148b48e45228f409843108c28f8103137e1ef43ad86052132308409e828a986f2cbc3978b7498431bc400b92bc97eb040c4df87bd0eb61e5430288591aea1bc435b80171e824db479e8e31176e264496f89a08a3f1b9428f483197062dd43b58b88905f1ccc39a8aa68a3f1a2434f869d020620c4417832301421efc4d2821d10b21c5c28f8fa8906320c437881030d3e1a742dd80d30d8e2fb66ee9239148b1ccc9b6483188464b6a417c8311f52015408c882e9063040c344913d0d3e1a7442c8a4517da352441892da948b1a7434f86f10d1221645f687bf10ca38c40098f3d14ca0f0476b482f820620bc328869d0d3e1bc42dd80d3022e29145f688310f622fd2522c82b0d8e426a417c69d0d3e1bc4344885917da1efc432801326da12440b1c9f71fcd040e08186ed105e040c6108cc91aa229140b187bd14324274199883a82c7291461081030c221f9441788431992354461b84b1235e26d46718d330276004c0b187bf20aa33ac68387169a671844378898a9a0f13dc0904a459842040c30887e5107a20bc4218cc91aa21a7434f882b213630dc2588a4519ff1bc40454a458c22332461b91af0b6e188c1b686110b6e18cc24d86e5229a33241a180c301c637646018a45163a2bbc58383fb120d29168e689b712f223944788f4519fe291456c4cff9ff60cac1fd91ef1f9e1bfa61bc6110b6616e43278589022a1412417cc210c22040c3f288430de230dc417860519ea1ef484e82a51806087a67ac75b131733d4258803d131533d62d9864f13ce162426e84fa905f30dc08186f1184218443f2869d0d3e20bc415909b0d8e04fc96d90f70b65338e83e851b136a01ac7d24c378dda040a610c1030dca30825f2c64f17c9308670088d8981f068422a4bf5a56630da5f6ce0d21352e6e8d983d505120e9a546c83b0322287637789b494331ef48064a158dde13aa28fc6ef0a3d278e21c91fc934b10e485741f584e207d24afcfc925461bc49964907963a2ae45bb8b071ea62b52081ce6f0205219634e869f002d040e08186990bf6303c48340b787823082018c3c100620bac1a280b68207040c6f9884312be269430884bb10ca1a74111ca75027e18c47b98222934b358c43a495f92be44724c5c0430ead257e3088907980627fa248c013002e00f20b1c0a302c6059c2db41039be620f46a884910c2a24bc3f5838112be470c4838c3327a2040c27a84bb1315241e30a87eb070237cc6a8883d125e257c8e1898b120e21d24c5c9e3285e2c5a483c611092237cc4218d51134612ec432864f0b7202448bc86e714ea44fca0d883a8f6327dc77587b0892337cc41e88431aa219cc34c869d0d3e20ac30a892f1316241c5798b13161e2b6c560849118062a941a38a2d10ca2c52248caf3161615e42f48edb0c6616cc2db88ed0922034c8d786f51349262e497861515aa300c8e14907925e18544c58907180621944f1cfdf13c60fec5cd8ce293c72854574498b8c2a2d9c57e8c0317e9241e4f186e70c2a19cc50e898b15f22c0457a8fc50996241a4c5c615143a440c4978ffb0fea0ec450c90e9131604ac5639075068a41345f28f8094331d848da87710dea09743798959213246b24c5ca1d0ce61b2487489bb025625bc31790750c66369c37a86f317ca262c06985b893c724bc7fd86150ce6457c7cc83c122060d146018efd0eca480c82689b713760314478896f0b6e48c450c92b4925f185469649079eea18cc476d2050b6d219630889a30976193c043858909f5201e19588ed21b91f1e21e8831032218c424c89b48c3f24bc7d444ef8d3a33c2251c8450d3e278a20dcaf50e5e2bfa1e5caf50e7a2a8a020c0430082022c38b86ed0f8d0ab60338083055a1a7c21b90f30de204f421b8cde855b106c0418067108a108c1e58fb5106a42bc81692b3055a19cc34c869d1fa2007c4b3878d002a004c01e89911e7a178c31b8951136e26ec437896f1b62369c35f80c51316067430e81208837020c277869d0d32106c03386f10c3e006c09f8013183a1efc21a8c97215e343441e82bd09461c5c6ec84ea8daf2d3c94288068c3f019c372808309de187c34e80670d8e1b3e9b6872f2471187e04184ef0d3a019c30f86c78dde022a30fc017008600f430e849289df106c27780670106181400c813f1836004c31887bd0a2e143c5f886d68c0b10d482a44ef80ce1bc420d80670dde1bb43728043007a022c046936d0e5e262c2778bed09fe174e29e85888837416c041c06708361bc43768083027a066466f44a38d9e3acc97d41098dca138c30284930bb604243f5408380ce1bb437886ef0946020c20e836724ea) (ReplayFast.packedGroup 6 0x23fc4dc898f0f162e2458282ed0ff62dac2588aed112a164c2c882d7025618ac31892fd08c626d42d78f73241e1bc4281871719e2286441d8271047646aa206c055001e12ec0818b9f081a194c14d8055001e12dc258822302c6040c598840f27261ef448c89b519c646dc09d8e3727d1103e02a816302060a6c598800f081a194c11184b70962103c3de89191a0e26d2207c10300aa003c25d840d0c660a6c111915f02c637d44d28b310b5e46bc546883b106610f4233846b1d35103602a800f0976040c5cf81630c52003c6ca80552142308214dc00f0ca2015411191af1a95003e0b18055001e129c32782230dd6194c37493e917de1032007c103173e040c14d8b751706383c328822322a21cc455b89b91312457c8a681630e0e2cc420793931c5e1e543de87491e82141c21d907d106e003c42c440f82060a6c02a81631bea2d445ba8ad31706383c328822322a21cc44d888ff1372263c5828b8916d6453484c827315da3d5c2c9859105ae04ac206c63108c63dcc79942d7960a2b4c5c18a9314a628348cb914921d20fe4206840f04aa20ec431879511be224416b85730fa90a6e081829b173d118e2b0849513690a6e0b18a070c623dcc02a8df50206383c3288b310446457c3c5864f213218cc37882711316006ca0d851b10664e4c41d856110b226942348463213a3a7414d498b82c6281c31882231c1e193c3298055265a4e94309898a940f01545038bef817e184c2dc4a079c1e18940b1822317da3f224f3c2df1d7126968a68a071cb114ae9ce8191107513f61bd8eae828301ac28880890281061e0c3852a8447058c27e80550976269411181630eb6269427e80550976129c32786eb0dd2279a4d2c61300a913f64d2865102c6040c27e85af173e01540818605137e483c3de863125de33d2464c72d16e513f64d2816300aa184c2dc88c900aa184c328864f2132040c4df87bd0b1213f421b813d1aea18c44da8859092a30b495c90ad034e0454143847889fb18145ed8015092213f24d2c16300aa040c2538e19236113de3b289b913123b0a16dc7211cb9058e16d864f00aa058c25d86130b72034c27b869f0d3a219400a89e689ef12ec30985b901a6378a16dc1631e4a015216cc34915d1058e02a810305b637745ba8163134a2fbc84c8731173e2adc3df821503d20b6427b871697df015450b8162972b4b94727878e934b058c2dad30d00a9058e08182db17062dd43b18ddd00aa058c24d85b50c6642643288b890fe61ffc3988b9f136e2adc3df897905b2085437f871703a213de27b82408b6b040c16d816300aa12c47ca85b5235e352c02a45b594c238644cb416382060b6c5ba8ad31706377434e80550b6a18cc84c865117121e2c6ff89b711ca1cc455b8163160a0edc5cf85c5277a10e458d83ef15da251c0e891e88b8b1efc10a82d9106a0b2442c82891d71058e0818ddd17de058a2dac10305b62e7c0818ddd00aa16d467f42db8d3e1a74706810317de1a7c34e8e0d05b6040c71186510c9e18cc34c816322be17141a18375134a26843f08a079dba2e524d2d14d19464e0a16dce230ca21a7432785890c464264319869f0d3201540818e0300260b6c4d291af173e39fc503915f229a396416c82150e2e13dc12290ff21fa0d0c72149a59c9a26945cf4e4d8bc2034c7268a0781de030a4d2d15f229a3a2421c821d134a0ce442c834306c6281a744c6131c99380e34f869d1c1a040c7014e4d9c9a39fe3968b949c9b457c8a68e4d1cb33bb4503c7e11342328c3ff8a0682c7040c21a81631069388e34f869d1c463832727d2e51252423a56acb85160e3d5c56a4e2380aa42847114e439b4245ba711c0550206383c258808b1c331bc45cf4e0f894e0152706c72d26d9380e5cf8cff8dde33fa2dac0d30c2616d2700c46f08ea29a2699cb011a662ba26fbcb1716fe2c048748ae89bd70d7c19d4dad8c1e3e5a02acdad00aa040c8c54dd390b24f0a6d7cb17159e45fc5804dad80aa257a526ce1d1499368e21a883a9acb10d441b47279aca2dc43938b289acb1c6c3998b2a9aa30d246bc4d33940a2a2c58b8ec116fd2f965bd8a25959e2dfc1a4923293371c845bd495f8e4224b639c8b2a9193040c5cf45f7925a205a02ac6ed0dca0152260c699012613a450c90d512bd015602a8699119213043de87bf0bee194c32789190dde204409d89b48bef232402a86990c5218ac04b899b031e17f42ec44c1919201542fb86991c822a345f284e90dde175c26085e126e24ebc3198a2521312f9634c8a8d0bee040c84d8b310ca22f92464c0550bee1a6446487bd0eb62042600c73915b9232634c8605020630044df909b0ca204622fbc69923f232042fb80c1031e13a42738bdb0086338c8a78e4080ab1bb437288c900aa35443238c810c52025c6994d519aa201543278653119235943de87bf1232368c37793b49b47341c3184d678e722ca26b2cd510ca242643198103227a232402a8a249abb1bbc41d843d14320b0c2758716951b02445464bf590762fd421c82172136158438b4bf5887a286450a4a25907620cc081878b166221646b3842d08c6119c23486ef21362fd45128d578de20232512c019144a07d25fad217186e43fc8e689b719aa2fd43f04d5180aa232431480970c5634ce4cd8d0782762fb25fad30b0e66)))) (q (q (ReplayFast.packedGroup 6 0x8de34c821d001e2e44339826f04e2129c4cd87210e762d9c5bf9221156630ec4db89bb10de34dc66a896f1b6206dc6aa86bf018a038c1a18236894f011410e92888733210421583d3094e205a138c00f175109be4af821d8d3208742428b50843b01144ef86730b6a457c363821d17062dac5c487650c6e1ffc4dd896f1b4e2cbc67f801918aa277c3df842b05ba08542e2826e843b1b1c2da800f008a1efc34c8b91085608746aa834307321b9487e8f6f1fb60b7410a8270843b162c02289df22be1efc33989a1133e34bc6da84c50e2e087448283991ff51b1e0078e948b6b003c02289df0d322e4433985b50f362e0c5b58b890eca1fcc31b87ff136e21bc69b8db1018a1bc4363813f1c72030a3cdc5b5008a10ac3df879b1aaa0d0c37886c71a1a04fc15e82b5217a2f7c37282711dd91e6e2da800f008a1efc34c8b91085619cc4cf8d2f1b6a131437886c719da1c5a3a8c6e51ab516d600780451682164e4478e3288ff05d402942f996262bf45b6935b11260be4542863f17ed0e561d889a1133e335465189011a5e38b4364876f0eda22041ca89050b920bec17c847e872b22b43ed85931b3e09541ca45779342267c651857716d22c0c5688575170915de8af8ad50aee18dc92e457795963d5c57e44ed8e362cea23fc4cf10b507665a08b3f16762d0c3f9917281333e1455840458d321a74022800f00ce16d423f82ad1bb211fc04c81d916e5026623f80990c4619cc45d85770f7e13b41b690bc8c472bfc45d927a8b6b003c1fb41d996062c6456881d911762ad20ecc2d505da0eb40ec8351145a42ec5c283f9107a42ba2bbc903283d13b67fd8f450aee507c3fd858b09d915de9478ae689db0fec4868d870fba131447b8c5f0e2d02663728b3b01322c84224c73111762aa204cc4f10e6e285455440458d3e1a640078045013211241178435173e13b45c744498892026402287210e721cec5958ab31b3a0b460f6837500920b42276c13f1a1a32f442c90a288932e7c04cc045001e1a645c886730f7e02642768b0517062d445a087fb0b161b945ba8731156e15c4262844916a248bc57644ed808a0264007869917220e64242c72d089b1b945a543998732162c339873b0e5a1b943df8b7315622bfc2b887fb098a361c1798ae7089310e48674399801e3a120c0cafd0ff6241417989e315c902663df8435106a216465e813f19fd01160078699172219cc02284f1013206045068a5317062dac5698b5116362df45a0858b0e320e643b2863724061fcc7fb85770e0626dc17882ef1a6e24c4005439996fa1c9455b8b9f0d32003c11784351712129c02486eb0dd21a64007822f1d92265c09f8a61247613b20c0c69901320604164c72116990606007809903022ea42c58bc717621c845bd8b1716020b246174181801e19cc34c804509e202645cf8b91086a2ea45d887210e7628145458b4d14962dec5b38b1720ce2acc617858b13aa26844d3899f135226ac6368ca319b6263c5f98d2f12de21dc6d98db5036e2dfc07184a70ea21bac0c085b5090a15cc3cd8e1f0d7a18d453c8ae901ca0e6404a83290d562204228806310b50e66224844d128e1f540e8876107321c12242c485090e188a3a8c2bd09ab34346f1418181c636d42c58f79196a0a7437585b50302135424289310c47022c2d4813f179d0606492892b10da1d440c080951f3916d6175834115d102660078699172219cc04c85b517062b4c5828b410ff60bb431186e516e9188e5a8858b0f7e1cc46c38ab7098a15c22dac099001e1a6437290fd0e5a2cec5b98b6516962bfc58a8c2f0b160b267ab899e8133011437285b514b210d455b8cff1a1a012c04c82c88b6b10d43df800f0d322e4433990fd0de21b1c68682bd0e2e13143968bbf16762d2c58a8d01185d16be2628716808b003c34c80450b5e257c11745af8dca1a6434e847f942a356a022c69f0d3a1a64339800f086a11fc41587bf1dd6011425385b4808b2e440229183231646042d78353068247643f080e31b7916d648e8b9e8b5f2e4402291832316460494082eb22a62edc8ec89a1133e162c697802322b111fe23f895f2315129e3868623186111fe21a869d0d3233fc00d8d0d09d60af438b43fd97f60ff45e1411188fe044423d445d842e4272207c4630c61103621b883a8593085414dc049048109c611f8099059108ee4f7908e84731bb45cf42239c1a3d020edc0910a2e3f220b1ca451075040e5d08ba315a501565bf8acf1b422c02007c00f02061bb46e5400f80aa003c32386890c1618a40b18d950b02158436d8503021e3e9a0b1c00f0b860152007c10300aa076c25d81630446003c5cf8055097612dc138810304724e4c90786290ca608ea11cc10300aa12ec25b8271166246bc14d86530b5e10347b98625241e365437884631076286484e850308ba08e410f440d8c62341c31880551f9247c400c8a19213a46f410f429b8c52486490791b7087a20cc1ef8467063509c68d78651172908ee081939316621ef43778713136a338c1a0819123e1076e2da800f8446058c02a8103001e12ec258840d16ea0a6c38c8731173e2cc40ed93931c5e1ef47a08ce3236e0d020edc103081a01540b1800f09762dd4569849b17061d8c111829b22a226dc4bc8b9f1bea2d445988731156e1bfc0ed81d11362) (q (ReplayFast.packedGroup 6 0x338c30485d88153003c02c80670dda024c007805900ce1efc022905505860ab437786e517e245348af82b9087210ac1fc89b5025602a40b182d7071a112458e8adb05e63fdc58744498506392c6ec8343120e43ac8748abc871b112459d42d7a2be44d4583924f1fd637647fd41638e062bf2054c08f0f7e415421c842b1ab901660478093008a003c02c838d16d62d445a086791712058c2159055106e20ec5be87bb1dd60b045c1918b0fe630ec3b289b913123b0c28380a9149a41747e440a9885620ec3dd8b830eca1fcc82a8b7d001e2d0461d89b913123b0c283863102561e543a589b111fe263c4db82bb0126023c7758aed0e4a2adc0ec8b0520fe3f2483e82f3049e02a42ec8fb309f20b5c2568b9e83b30764049875b058f022c3758b9e82c719e40228759058e058a3acc859106d19e633c86e7047219e61c68679008a01645a880930eb21b948c581d919c640da481c70503da12723accb75173e1d6446fc72f165d1d6604984e318c21bbc6714679808a18141c6843510760aec1608b7d192e024c3ad87590e4a2adc37589970cf20f6c3c493c0894f2bdc2f88afc871b01141c687bb094e058a449cb0715e62b6475a91ec8ed7457c4f88a7716862bdc59f8b0d15be0ec45db82f3069a26844cf8be7136624045f9876d0ede0e44690832a8e072db45728b6916262d943b590e8871b0114049838d00b2129c381808f1662058c6e98f431dd6439c007838d094e0114598823700b21c0c6e981630576024c0478eeb11be2ea4390869915d22f9439689b716e2335463487e1069e2aca381cb310591129e25387031b9520ae024814e8e071bb4253c093011e011441584a708724e9c775905d11261c0a253c89313360114049838d1056237c44993c31082129c83d87210fc20d3458b44a7871a20ac0228893278621045cf872116021fec7a3899f17e62684480808f01262c5c57482f3069a0cac0718c61094e26d4095913f1b5e0e441d5873b218e0c7a253c01b094d237e00785e1253a478c2ec84db19c5224e415838d012601143778ce318c2138c37288658e5a359a415c0590f631214164479b86922ec23acc0450c0a2e7a1c6c0450c0a0e32381cde3173d19e638692e683b3136c7f04059853a003c2df805903b21c0c5be822f192e09ba17bcb8917061fcc2c586371526294c5068b75106242247fb89b705ee0bd469b85a5075e22446f38dfa84df2e245c187f316822dac5498a530b7e09bc8828c3b0eca19d433c89b910da262449c84891d850fce02483f28e07003c022805903b22ea439085bf0e061eec0b147039722023c049869912be26dc66a87e10e760d0c55981631dd60aec74746c7869a2c5234ed13f0c551a665b38b7f18762dea2e2c1eb00dd0ebe33c8c6e83b3003c02c85bf1722023c02290550c0a1efc215843905860ae437286ed22be07641d78b6b16822c145c48aed106216be2c586371ffd0ebe3f083431aba3a3c5d64275869a2eaa0ecd15f1342267c65191ed270906065a18af7161a2b7c1d8834d0dda076202cc00f0b7e01640c083af045e09d48e38bb88a972c5c3908b1a830309d4373800f0b7e01640c083af045e09d402287210b162dec58087390e762cac559854b282a07b4746924115d20d3426a8d548a9711142c5808f0126419c6aa84d515d20da402487b1274d13564d087fb26dd04be65a812f17a10e3621a838d173d0ebe21a804504ea0e366d182c109a909d602c8b9e8303003c02c8e76829f3dcc877405993be1b9402c8b150e5a2c6a02cc00f012616fc0229055011e181437786e50d8e162c21c83f913be2e4414e81810a9619e433a8059141a294c5498b0515da2dd45e882f319fe1bb45c18de1136a1fec89f81351326028c4a289110e5e3bfc0978b2f06860d2c7298ab680b31b9421c83f9053a33fc05480590b6904be0a785ae80b319d433c858b069a23f44d0899f135631b44808bf31a5e21dc65a8f79029e4c5c443888d116604bc9d482f31dce09d402c888084eb0ebc22982750719016644388a111fa268466d8c6d00b218d46bd85a3019606e46c445afa62e24f45fd83af08a5152e0c086c70b7e011482a843905861efc0078b910dca152c2d7905508722bb43028b0505e6162c60587fb1b0d152e2df8b910a9616d63968ae68a971efc1a688fd133e34bc2d78db483031b1c2c585bf008a415421c83f90c0a003c5c88b6b15ca2bf4179834d0fc226844cf8bf30656038c0c086ed16d1129e24a8fc8808b003c33986990d3a1a7c022878d10ca007c0098967002a00f42c580430bc6129c03382ad0dda41ac4c887fb0dca4db42da8f3d133225448198703137648e424d896f0a9516d6253883d008a1a7c34e800f12ea48e41fb872f26d9152e7be84fe894f011434e869f094e39743908ddc894f01146ee869d0d3e11fe39686e526d9087600a8013001e1e341f28a6506923c72022c00f008a08743768066873300dc3ac41b78c6e162c4cf89a919aa34bc4b78e2d1b6a06dc7bc86bd0d7e152c23f42378e422c0210ec0451b961bb4022c00f008a0874033884513b5087602286990ce6003c10e823716fa08bc1cc826f97062e243f98b4116a22dac5c891050eca30ec39189b7137234dc4c48db51d861c64268857a846f1a6411b821d0591059623d8481215a0f7c14c816507e9) (ReplayFast.packedGroup 6 0xaac0488045173e1bac53a812f01de041a097c00f072a07b47e3908b248102765c887e106862e7c15586eb013a19e4097409d88764394009809c85571f843909066805f0aac2c583fd0512011415f80070202003c5c889a1134e267c2bb8ca3130234bc61291ed035200bc04882f90c6618dc1ca8729155d0be6651925a805f31b465a8ca30b16457c02c8045001e11449428637249e008c541896705f610ec17c883b099e1e54017870e88a3003c65191ed00b2011437486eb136a4d7c09d894087fb0afc0038ca4877b034453a43958d3a4ec215fc0070202016402282be86c31bc451042cf907610ec22e8d1717ea41f215fc85919e220dc21d847e856720ec21d845d17ea2f82155c0070512457c080800f172227c453b8a3716722cd45a18b3f161a2bdc1558b3d057e18ec31e84ed059e0d4c1ab82b315890b3e1d887e113660e543b783fd0d650afe6c08caf158a26dc66a87e10e360d5c59d82b3955207b48e280d113590aae0078059008a216410eccf1043a20da144c101000e0114139c4330eb109b657b92250ed5094609e84370745058e09b93768203003c0038b9102021c845d48b1715d23ad434c4101800e003c5c880350dca224c87f872d15ce280458a8a871d8100d60038859008a20cc02c8d750dca058a003c1012512040402c8045001e001c01a822f054a13442b282e5173d087621d878c806b04041648101006a001c3908b0116f61fec39c873b173e2cac559821d159e50540f68e8d2481087658b800f167a0d4c1768f1c806b001c0808059008a0a943e28433006906d6144826c806b1eec5cf40078202003c01a822f15da2c6c02c804509a2001c1a18ba106962b4c55b83d922da034418c81e903c21c3496c4007808a01640808035001e08bc2688b5116fa2bb45c18b91000e23bc48989530e4a2adc0da8ad307b208720dacb8316fa2dac0078b410b160ebc022805909a2152458d8a9314a6283417581b5129e21bc4758ef7173e09441fc89d1184602541028a9517a23e745fd8767093e142c44542518f3a1c3415f828a836b162c1d78549008a4a9c5cf87bb07f2274426482050406039464482d3077a114a003c00f045e001c0da421d843a2e7a0dacad307b22df43928b9f043a2ada003c549001e08bc5be8b1b16a22d045b58a9314a628345c88059008a1c943918b9f156e2cbc3dd804907f206d44ad88f720b2001a0dac7230e32162c63692a705d6336c1d7800711e623d4478896f122a02540da820504061c2c6ed8c88836b336c04a8981131e162c4828c6d0f2e1c3c26781b5059e0acc35587470556094480583611b7106d62c58c6d254e261466d879717a22a545fd8f9d0ece402c6dc86c50faa379c2bd84510e9a06ec18640078b1631b495382eb19b6274461181f9040a080c0038c8904e60ef40da87e3061913463e2840d1e8100d6080803513350b3626884f8806b0404007803505922ea43908b01162e2ba43fd827185e60d3478e403582020b24080803507b22e7c390873b156608760f6910a806b04045dc8101174601140078b910fc2269c4cf8bf3043a09c426a8d2f035226846368cb50b161be44d58877131e261466d80590e421ce439d8bb115d22cac55982cd075e0bac38185490e261eec1fc89d1012a14241678035054e1aac1d58db9093615ec3a6876110321c140f5870c8a132a2c3f089a912de269c4c789a119b62f442848ebf152a3e7403187670faa114436247bb85d220ea3cecc1b14e91c4e2a482eb15662a2c65a80450f2a1e7441d8bd107f202547ce80491b72126c1728f730ac213fa381c7c5081a397233ac137124113565ee8ae51596088e1758f1c843b2e7c080c059008a04044208bcd106e33c4211842d003e4ef435b906b002a004c00b82f313221fec10e412f90f64802080c12f02021b945ba80590e622adc10b822321c23d02111c45d11bd040608086e527550406372812f00b201141118353047a10ec87e82b918ea0404236423d868620ec3de8e13067d088e007812f044601145c88059047a38349d48ea709aa19d233cc0f31bd519d6396843b0fc226ac43b86790cea2b3233ccf110cf22ac226ac7e10876268466d84d516e61c0c56890cf273d1c0e50d8ab50cf3085c87044d590761e5426a8675a19e0ae20d4c03b006e06a451d44d5a20e1f844cf89a1130a162c26a8f57159913563fd93b9185108f611e812e820313bc63a93a1020220240f08d15011908f6054845d0571040663a8217239e49041ae8101094208f2224c73b154504be372800f0446011450c8707172201642248a0d14a62a4c5b58f4116822d445c18b1b15da2dd458281710b160bcc3b187fb113231cc77f872f165e04bc1a1834b156e2a340248713218904be179858b0ff622544c38899117a31cc3ee887711ee0fec19584d501ca1d2c3a4825304aa122c09784f98cea36d2224c00f04463a9c22488c889ab0bcc1fd858b1cea1f340974449a75611241a685b48893003c5c887e10e5a2d2c57f8ae70b161352111c6e504450e3639c873b154d088e111843700b2058c111843701520ae402c8045001e426c37784e10de220ac68e42d78dde355a15cca591fb62ada111c6e5008a20ec3de875b00b22fb40b1c7bd044502a64328c3680b3003c02c80670dda016402280a9001e019c15686ef0126))) (q (q (ReplayFast.packedGroup 6 0x41e44db89b927762624175874915a6141c9ed83d6859b06040078007107e211c15582bf85922ea42f387211a650ace7608b188557001c41f81810d122e7c21a92e11bc5061e003868912a239ac31983ab030d06060078007107e211c34486050f7e457c9d386e5229a06045a08b5115da2c145c48b1b0b1609be17990190d9106060c0826b9d4e179c8834181830207d44fa8a7b15f22c3c5a98ec115c107d62c585b522be43fc03f82f3275101fe02c901922b901669d483b1275501560d39364808b1a7c7034007800e003c03386ed000e003c03386e5001e011400380550122019c6838a1c80ab003c00382ad00ce016403f81f5108a20b402a8101213507d6003800f055a019c02c804519e2076e00b80150281015603f8055000e003c0338059008a20b40ed909b1eda3e1c4a141db801e001c033805900aa01143778f87055a01fc422843d105a076c37881f5028215b4046850f0c4a19c40b580c3066e1c5a0a0c013136a05047e441f58f16003c156862b0c5244fc0a0808d0a1e04d4037826b24ce0fbc0fa426b801e0ab4159806683eb0b9c0fa41418026050428d41db801e001c156806700b20114377807f108a10f4275856120fa0db4003800f00ce1c5419e407f800e003c156806700b2011441d87bd17b61b3c0098015092201fa02ac045000e20f441b80550876128c007806717e21ed467882ad00b21f1a0c4cea51675015602a800f000e019c022883d19e20ab402c8013002a124437286cf00ff053c7e44055801e001c022883d106e019c5f887b517b606442074019917a1732003c045000e09bc155801900fe003c0c487b90a2e32b45f181db026a3f1c338938104d5006600c8b6b001e2d041558b8904de2c143fa80071706015483f8507057e2df427b8c3a857f011400382bf00ab001c02a801909be13a48c5423996fa137c890422f827a26d200cc007008a01fc155826f21024e4c00c4101812213a4260850f20fd006611c86e7008a001c00c85d70c0e0114003807f04de42044198289045e006483f85150a1e175c63082391c8211a4233810b01e24cb443a81e3048d006613782ab04720114003807f210220cc1448e4108d211ac233800f0122016426f856109d24a747e4863120fa006489f82251d22047c52a8c6902010afe63080f110210aae11c86e7008a001c03f823905560afc375809100b20b346a386a10a1e145499642cd808a001c03f823905560afc8e382cd001e137c2b084e50c521f2443a42cd812213a4260850f1a8d0afe17482a4855708e48e3807f000e01141378289a10245e4720426f800e011403f823904de318437580f1011a1454172426f8ac20b9211ccb9f045f001c03f822389d2318407882d680ff0154373807f173d01560228059000e0474097805480ff1b9403f41498e722bd203fc045000e016408e80a909c601fa097c1950322103c63040559c8201143e28055025e338c3888c60825f01640038e41008a1f1408e84e700fd047600988ce80ab001c02c80450eb6015421b914f002e177a02ac04500b2001c72087c500aa04f4318846300ff03d4642405588da2f6c6304035a0ce0152017cead261e27ca003c0070dce08e4003c00f00b20114003802f006a2dac5a0807f045e2c1408e93930f7a35847a0411d97122d445c187650fe616bc576407f806a001c007811d16fa2e245c18b5116822dac882826f187601fc4dc89890e3204ba08ec007008a00bc21192e1212200d6017800f000e01640228035029210a441d87c50ad2157c39082c917222ea42c58b7f2506126c4af84fb09fe0474085833a829300d4003800f029107167478eb9038a08920a4cba9172232945e38b9f0202266c5c8895f187626dc66a87e10e4241ec1a1834f07e62aca080c1010fc21e6c83d41019342328c390869881431ca45544035800e01640178223008a35149c987bd0142040401a800f172209cc31b847f051247340a489b7158e33547b78d6915550a2621486788293162c39d8d691546161454f40a18646052405042238e5a113400380350202088c13986e522be1cb457f914d0b5e2b9a139c72d177909461798f1c8447040401a8045005e003c0038b9100b226fc3de8223079a094423f422384462d245708b4f158e354461d42238dca453411188c90c6e1fcc3ff89b710de335481c87e121fa0c047fb422397ba2b94565834904450526214813d04a21b2c10d8e1c8203001c04ec6e521fd00d6017800f0b2500be0038045001e00bc01a822f013a09cc576409d801e2e4401a802f168201140038b6b16a22c6c04e895316fa0b345c18b890c6e040437c8c3b136e26e443789891b7204be3f987230eca22c2080cb8317121fcc2c5863714a628345ba82f721121eac4db89b910de16944c48db9126e12245ff4035808a01640078b91000e00bc5b58b5116362e245c187f3168218dc3ac83f902020bf401a8b05076232bc4db89b110de23fc6d8812f08763d043de9392825f294c5068aed05e60e441c78fb3029202b412a8f2c8203001c007802f16a22dac58d8b41171218dc5c187f30b162b4c6b989b1006a3d5c582409d97122e0c3f9800f168218dc6368ca31b6235cc40187ff195e031456983ab10622c1418f81e703de4b545c7402f857e0b2414482bf0202003c0038b9100b200bc3f08343013a) (ReplayFast.packedGroup 6 0x1a249c54035803e001c41f81811e821a2421b92e12121007e0038689006a01fc00f8059210220ca02cc059006a058c00f4059806a007c27782c9013a00d403f801f00b21ff48af84ef0e42062a0edc11d1065062e003868927364f1c3fe800f167a2c0457485e7144a09443968343069e2dc455986eb0642449c06880d9274a00f202cc07f000e1a2401a801f09de02743fe915f001e20cc2af85690e42016208ec565000e1a243144059967a2c5c58085e707621d9473589b3136e0d5c66a8ab30e72420c7518b2a803f00d40c080070d12007c73d812f0239007e04e807f006a0604003801f169e0164581804523362bac0078b3f0bce2a3c50482b2803f007c0c0803503150506003868903b5007e0c080350282087400381f5003d0876003868927360114718401f803e466c58741f5801e001c0c0821d0d12027403f81f52336076a0fac7fd0dca07d210ec78d23362c320a0c035030205040c5c0070d121f144194141813a01fc01a8181000e1a2441b83f9028227d453d801f15f201140c583b115c239ac1a68ec1136e26f42f0873b0e5a23c443b86e10dba2aac5a58ee71dc2476c0fc82cb03d60a6a0a0c181013a003c01a807f043a001c344883704da01148729143028109b62f384450ffa07d437c8395057508760038689106620dc22287fd001e1e3410e826d032206540c585e10e761b8499f86dd15520124a0d864d024e04841ba80e080ff00d40038d7500fe05ce1668e7a80ff01fc01a81811aea01640b1c4ef1335046e003868902c501fe0c0809d006a01fa080c7f3000e1a24974407f80fe001c3448101194e2ee2080c00f000e1a246ba807f05b604c4080811a826310cc41b411b97522ed4089cd550591040600386891342328c4a892031cd618cc1d58833000e1a242af86df0db2186408d811306363e6203fcd7509de11fa01ac035030201fc1638007108e1a24080852b023a05cc1444101858e001c4238689020204740c7813080ff00d4003868903020b1c09e811d0446061c26f895e806b00d417b899a80b3005c0098015132100d63d88007108e00d45dc8181013a003c152803500b20d0c0038847161a162c344807f057e38c43de873b059e2a9215fc3430876384a03fc007108e2bcc3fe915f15b60bcc372807e80b3003c0038847161a179c02c823d8dca2ee202cc7fd22be1d9402c89b2806b0a940038847001e02743fe8181047a0b5c1a1835705ca0afc01a8721173e2acc1de93b085cb08f400388470d121ef450c872d059e33ea16bc09d054a1d943fe915f05ae179c4d983b10e5a2bfc372823685af1d940078af7076226cc39082e5167908f60038689001e0b5c1a1823d108e1ff43e282bf21da315a11ec72d072a08f4416843b21350e561a686e515cd0b5e0038847001e0aec2f38e8685771d943fe915f13660eac1d883c105761cec3968aa315fe07b43729241057d0a9615282d713350be63ba86a885af0a9416b82c9001e179c5d442d7854a001c4238bb9000e027416b82a50ffa1a2417c834d176610cc970831f94ea2e7a17cc18105ae024404e87e11342328c4a886331faa4b643b287f313660f0415283ab173e1c8439d8bb11566079c88542a5854a0b96242800f05c90a9615282f78dca2322152c09d05ae001c34487bd054a024442382f70c661b54368885d068629a417c8adb0e724a640248b0a85f30d3413a804918010bde16b818101223f5461042e98e722c2a173c1a508b10b5e00381810d120b5c3e2840d05b50b962f38e8485af060404e847f0ffa001c344843725c22fb20eccb730e622ad204ec0070d1202740ec8e7b025e0b3630184be83b3060404e826f03b1058e8ed862902c618aa0eccca5001e2d4c5a180070d1213bc41988371e7a4d9c9c4843703b109c60038689106e192c0c89312813b001c41f8ca5000e20fc04e41d9960e457c58e827115dd0606003868903020b9c16282e5001e0b340ec8ecd05ae2d045c18b5116fa08c45768b050b162b4c179899313621d943928e6b0d922adc1d58b1b05ba0dbc215847a85cf10e441b42e5a39639ea16bc181000e1a2416282cd0ffa003c0ec82bf085620da166c0070d120604162826f23310b163df883284df001c34493ac83b3060400386891ac9060604780070d12211c41f818104de2e0c5c48b1b0fe61d94163812b03b22c1436490e913722bb44c48439274e41541628b7d20ba3b0c2838fc8858f001c344862b081e1b442eb41d984de001c0c086890c0a2df439181d9165d09be0c0800702e609ba155c2ef03ba0c52137c181000e20fc423826f05560b1c4cd87650e42001c3448d331bee1784095840f23c50b1e04980070d12482c67181308577470455f42ab994a001c3448bd50a3d09be00386890c0a266c3908007108e20fc00786890c0a060421a92e1194a1d943f98e41058a0aec59e8ae904de41e41ea8265058d09be58b834d159e36cc1e089b7136623942f989470e762cac0e8829b1565061e0038689259906060078007107e211c0c08187055609bc166823115a50b360078ca5133600d63b28721167a2d342f3803484df001c34493a7058a10e49004187801e001c41f8847059a2d045c18b5115da2e2458d858b0fe61d940c3826f1609061e0c082cd16fa2e0c0038797107e2e243b287f315da003c5a08689030e)) (q (ReplayFast.packedGroup 6 0x186408880d102c6004c3728e530afa1384060814f0936150c0b9824503160eac1e6846108ea28440c7875f0ada457c8828673106a43fc0a8915d1a263b120c7c04900c206040ba806f06f6085408880d102c6004c060849b0dca016430c861d020a184c30387bd0f6e054488290ff0e5a39820c5c37b231204420b9c47106350446030837b009243d402c861d0dca171c3778060820b06040ba806f00c20dec02490f5020a044406883e509ba12bc27f411186f634fa082c3e30a7a14fc40c406180c2041408880d114ea05ca088c0590c3a0dec0248110830300fc1bd80d9035a394a030c03f06f601240b99127084e01820b9c18f00b1056e1bd81c48223062c5cf410580920dec02c861d007e2e7c0f691271d723a0463b845f067d016601f80491a8206043ab803f09fa01241bd812501a2350408280dd00b204440c081a702e6078402184dd092a07d40ad80171d020b74262819d018a123c19a8245224e15bc0f4831719d63bac15e806f073e14fc3af8b9f22be32647748d5927aa321c908858b089e178c36b87c3245e2c220fac6291eee123a0f0c5dd09b64aea0c0c111007e32cc0f0810500921384281857d03010786049803f09fa069c1bd804903c234243f68e0108ee42cc62041e1807e01241bd812501a20c7a088c0491dca04420edcb5b0e322d62088c04906f600fc27e81a702e6350408880ec82e707841068014822301241bd803f024a034441c40ed8d4e001c356405982e600fc024837b024a034407683e509fa069c26c801705ba137402c8ceb095a0a0c5cf4059807e13f4024837b024a034407683e5034e136400b82dd09ba0f8c088884b00b201241bd803f024a034407683e509fa069c26c801705ba3ae20b9c04906f600fc09280d1020a03b41f28173030301bc0bac1e913cd05ce2578500820b0dec06c80ff835a3a6a07ec58b168d03b60f083e3221500fe07e803f06f6012407680f3224e03fa07ec0ed007e0dec02480fd031603fe6358b9e81fb03b401f837b0092037406880d901fe05cc05e81050a02136426d846d01fa0b7461c4173803a07843758d23002a05cc26f8f30820b02f425783df00de0b7c0c040ed807e0dec02490f5042a03b423684e102ea140406e80bd0966124a076c37b009243d401f80ed032a069c0448e9b09ba036428185010a760f7c9c3806e807f076c0fa804906f6076c10a810508da46f40ed8049007e030210ac2151a5107d607690c0818313842be84fe807f076c372837b009243d4309861d095e150401f80c107e218bc83741db80920dec082818b031f18745cf418ba762449a0c3cd7116c106060bb824508f20cdc11241778126023c16e824519d611e20bac37b00923a6c2818501035a14ec1ef90f100dd05ce01f80fd03c2083c12141519bb20dec0a8916082c703b40d38e5282a307b418e4141966604ee39e8aba825f0ab45b1411d87820b5480b84528237001c57d411991e209fa080c7390e421b94595409d82ee05d4195407f8e422e02022c2d502a20b9a00fcb0f0bce2c32007c9c519aa3552003c09d003e001c3448843001e019c27782c5055a1bb403f80450281027600f80070d12210c007806709de0b1437682ad0946050203fc007001e007c156868900ce1bb48168843058a3dac2778a1c80b307b45cf401f803e1bb46e5801e806b1bb411b401f806a0164048800702e6007c5c1803500b209bc5c487650fe6003c2778b7d0a922d04003868916a2162c03f939b02622c6c4198b0504621b2408e8ad3136e26e431991db10de262439187251d862adc38c835d03d215ec2d5831c80ff007c576800f003e2d045a8858b006a01645c1826f17121d943f980070d1201fc58282f31fd618cc0ed407f803e00d402c84ef16fa127400f800f16822e0c01a805904de2e242778b5116fa01fc1758ad30eca1fcc003809d137226245cf8ec303da141c88583d70c922f8204ec03504de007c5c1809d1711016602c801f006a061c111823880b3007c02c8b7d093a007c0808aed001e2e0c01a8007107e2e2402c8b7d0fe61d940488689023226e44c48ec30a0e046c1188ad30e322dd49db93b08237007c003883f00b22df40808aed0d1210cc9708719171e2dd208cc01f000e20fc5c48b830eca211c58d80350122060490189510d922b4c3198b0506ba3f5448f92d88203007c02c8b7d093a007c0078b41170600d4003883f17122d4402c8b7d00fe0bac56982f3160a1c645ba81ed22160f5408d409d812206044a88e6b0c660eac7ea826125b101fe3cb858b0fe61d9444a8987136e040202cc01f006a016462a845d0dca30da02cc6f1006a1bbc00388470d121ef441d9179003e003c4cb811b023204fc03686d10da6103c3728c0716ea13ec46f4035803e060400386891e8200d402c812f1cf50166007801f16822d442c581811e8200d40228d75160a2bb4179827122be2e245c1800723362c6c1d887652032200201ac181003e3d045c180070d12211c41f8b1b17121d9401a82c7025e04ac295818f027604f46308b0521be43a471b8aec806b007c0038847163620fc5c48b830eca003c01a8b050d9226c45a08b510b1606047a080591eae007c21d867915a5016600f8007108e2c6c41f8b8917061d9400786c9136e2d045a8858b0fe64efa01ac0350302007c7a08437000e) (ReplayFast.packedGroup 6 0xb1ca1286e522ce001c7fd8189091e076219dc2bb0c96042400380a301060e041bc82c784f20f2a15dcfb70576028c033800701060db4003808b01de0cec19e90510586320c21f42bb8146019c37282bb284a04246ad42bb8212028c16382bb0312123e2c58ef28577028c08482bb1a9e0b1c0c780070106459c425831703b307d478581d8862f2274179841a858f028c1fb42bb8212028c3a880668213028c0038083031e3b7c6ec8e4b11760db40fa8ffb0212472413c8af922f63d840ec41098146042403341d9a0ae47fa051c0a303b108760b48295062e0fb2051c0a3235e18542cf41d98c2a3ea2051c615058e212432888dd0b6643dc09b813d0146123c0ec821d13fe385488e421d9e06167a0ecc6510b6643dc1638849027e001c37886ef0439063e0c7800722ca0ab430a818f000e446c8b282bb055a16cc87b8137091e300c0ec87f712e5123e25e89212155122656887f715ad0b1e15686150c3d063e0c7847f107a0b1c6a78aad0dca1cc45ac44858e7a2c9223fcebd16c111de853881f0f1227aa163cb5b08e22d6c0c7883d058e2cdc62482e2858f08645ad818f107a165c1638b590e3a1fb459242c7a84a053c16390a688e31c94556418f831e2d8a236cb2508d71cf4556446785d6101c85d444786fe3492214c9131e350b8e3918b24850f197c3a940c381860222132cb0905da2b5a10cd0b716b9072e0038aac8287050c7768eef155a001c13c8aa30e422acc22380ef210d050e54f8eef06863bb4171884d1572211c55d8079154610a40d9828707560f3c1e88d61088e0ce407781cb0286086455a8e6b136231944bd867304ca022410d84628433119c379821888cf476c91e41cb8752072c15e82210dda1b2a143c47908ce0a1c1d044678f5a0ce2171c1b3153e10a4240847d05220b8c214927508c71c8455944298852107455d8079154511860d986190dc5117e22f8b78847308e46cd445f800e2d6222ec2ad159111665638ac90cee001c56b444f98b2370a06cc0d919350fae8ee8ec483e31bac0f8410d889e0fa41f589210219113e41f844e88a30364228410d80f60432228c35f0635113e40a88170f1201ea21dc693087511362b580ec887b26344bd416382c60c6221dc6950029006600c8898817702ec22d44378ca6492221ac84910250b3604882cc884710bc45542c78702108c72582ad0dca0b1a211c2ad0cce353c41e8633166e2d5c45d8ee9168e2c946f78b5a83230e9c1d081910881103e2e9848e881b0ab459b40d581aa02221fec3d30741029e0538c1b01110fce72b81e084d309a41d343f1a5922e221f7c65d21850dbe2108014835721340d5903f08f906063968b5881171bc404540dfa1a6433a045c6ef01130224045408d86de037c1ef818081170234045801487cb150c2dd43dd826618ba1eac1b30c3213f21dec84d0ea611f21cfcb8919622e2a1cac00716bd0d5e42389da869f0a1c171433f98ba395219bc35f1ecd0c8630588e6863f2c5c3948aa485ef0374173c60f05650b963fc823085b701246f680f719ca06347ae42d7806e00e46688a26856320841588824829f053c490866107ba205a167c43b00290b360498440858f2d643978b24858b1e7c41342bf8b6616dc2a187c085771944041416196b21cbc592873111762ab2021c3d9102a205c62589210f1205848e881e725a501065c0800716b500f631f876d1b5100ce1a9827e802f0f64832401580263d04396872126da1b9472e40138066341400986e50589004e0198d05002a004c00b873112b100ce0198a650082005c00a8013007a0ddc4fb4033857e26540208e310086259c00b8015002624d401e890f006611b416388491e7a0b3415d86b7023e03141c0861b02490b3615f89950086259c16388491e7a1fc40208e31002a004c00b846d10f6341416a8351059a101c82f887910450b363f8899d068221e41fc88231e9e350a163c0431e26259a162c7251cb90aee1b58c56808301040218c9f12cd010615f8017002a004c020804312ce183415d4043857e004c00a8017058a48e402086b1002a005c0098043007a1d5c30882ba858b0b143918e5c858b00540098017057e010208fc407068a0bac08f42bf800e382215dc0671c110ace32d85b6854b182c32d88e685371644482428986f23322141c6591c9109c61a688fc84df2d1431b8b8c84db29fc0038a9a84c319dc578800715c509466fe85b9097a19b211ccf59139108d63068fa684632c7c0038b10844b01a43364223a5562bba10ed1771b7e02248d89170841b001c5ab41f79fe6001c07e41f59fe23b1c90640fd81fa2cda0f0c28b1eb60e8a0e2d0a90745063e3fb8b5c83172c442038ae28303485c03741758bf608d4619417389e2459a0b1c1ef00dd05460978b08829f205440983db00f5047e1e0894a82232f2c90f4105832e03b2060d2e30aad0166024837b042a0304303861900b10306281939109ba432a02cc04906f6085401f86e500c221ec0c88199085a108410b81f900b21fb41fc86ef0dda26d47748ffb22c23b1491189c511e22d7c194834921f90186122824305be07da02cc04906f6085401f846908d6091475c887b27220654309811f00b21b940fb405980d207ac07084c30e2a13fa01fc0590c261874082818102ea01bc303803f00c231d4024837b042a))))) (q (q (q (ReplayFast.packedGroup 6 0x15dc2c985ae8283164c1be8dcd02810df62c9837d0b0a171e37285768b5f1b948b345a581de2d8a0e5c1cb1575083610681c28b0b32648b3455d888e34942bb8593061a0e04304855d182a05022aec609070215dc18685930b0a25cc2ae89648b0b001c1c08577061a11b22bbc5930b0a001c5ad85930b0a001c2bb459fa4062d722c9c7990b2619ac6b18ab50e6216ac7e545938f32165c2d2859f0b5e0bf42c992548b5f20746968fc08b571b948f545a59806167e8f5861d165a1cbc3728fca8b270ab42c940898dde1bc404445938f322d722c4c0a316c516168aa8b808aef1e5c5ae40a78de61bd405380e1084618bc4eb801520a2189a2b6cae516de070c49945698ad23074315862f0ac600522b4c13d183d0e9673e83a48acb1bac37480d30b710c7618e81ef0d060c6a118c67704610966066800504b107c625d86110a0a14042ad81f08ac309e4156802a8abf1574a128d5a8abb180460186e510e9155e12483a68a9f207413c4549805649dc03c90208a8301e4560453b936e271473988828a5b137c281426186ea0982205c40b1ce114ae346904a81f71a4407d450d881632ea252c35f1c410496069812488cf19746d6443b887620ca213c68d0d220052212c5eb1d2d106e34d869700290fae13c802a85eb0bd448243cb86d20cea078c0f10bb50cee07b8d16862f12dc2dc4307884a109c00a4291a1a60cda08dc603178900ce20380328057046c015852c82370a440158ad90576046c5848af5062e2bdc1e5829115f20cec57e86771b8a25b44378e17094a0c1a19dc02b22662b62015c323062e2bdc1e5802b157e349c4f683791bb22be43f58af50bc2186c57e857906762bcc20d883d161219dc17083eb12da25a4373886f18ca2bfc60c8d3c8837046c42a433b85220c5c57b83cb19062c1c2959033060f1b9457f402b852200ac5838afb00631bb4051402b85d60bf418b8af7079629ac51587fd0a560cec57f8fc508ce2bcc91b834517b200c416389b70056106c89a830688370a44186841a88cf0cec57f837f0ffa14ac18b8af707963b7c6928af520662be219dc6e505210c5e7378d63154624bc55f83cb15b214ec76f8af306762c1c2958317016e2bfc06289d286770a4429d8edf15e6312441e8b090dca2b646b18aa305aa24bc55f8fcf08ce0eac19d8afa879715041e58aa30a1a2bdc31989a30e622bfa1e5c3cb0a8314346b18af68a77358c1e5450d8b2e1434358924f15f6028c29d86e7083514ee1b686228a5b34d456c450d8a1a376457e850d26660f2a286cabf15fa0a444f28a6b145614b457c8601191a14343778b09160e2bec66c80e319422bcc29d8ad903ea0d142ae827e8a770a4437880f88a5b186c2c58abf13ca29ac5158fab160e2bec0038b09193e2bcc89985e515b110de33f8cc083e312ec94d85890e0a01b40f8429196020a448d143ed8dd61ba4044417582ea16e2148cafb07022364033421d8c2a10dc1c080a3067619447d4859f11da08741f682910dce091c02480968a3f24bc03345098a3e086628482188a572c1c1c980071471147e3768b010dce41b224fc5e715f100d63fc881d006a45920dfcd551342328c31f849f0a5a36a201eca85007a22040df844b104514562058e2888131e9c20488228a1719f40bc86be8a13001c8b242db86d2181c16d44fb919a082227cc6ef0de202f227bcd851f7e4c1a277c2b30cb6082c276c6eb01a513ae30785b70416034a272c6031bd904661a2811889c30bac4034467868a119a0d1c721120504761a8811c827304e466f413f9a72028a06bc1a30145022606b8088827304e404440f981f20222067c0cf0111034e069808881a3034404440e1827e022205fc0bf0111006e00d80e089b3137c30385dc89ab1c8486444d180922f22216caad1baa2d6a009c845182620cc41b87b9085a004a090c0db0c2a0482267c47116b509be1378b6e89871ce498541898fd606243f244bf800e12fc260c9751dbe215225fc007232912b651e8d1b011104d609a808887270e4c6628b068893112403c854f153d128e2c585e70e01127e2f3858b11c6355224ec1b30c321b6a249c673252512463ed85f10b4d0a4e2a2847d08f6059c149806e836f17ac4cf81b718ca0ac2142c2851e11123e06e91c4862f0d2c18b411982322742162c3f918ca0b121edc48f07b619a440f8812891f205c3328916887f170441243e99daa21521b6c6e701450cee30a80a30ca2167c06d9346862f0f041758852861b3fa4078c0f121810b1e681830c85770db43048ded178a13a415d819901d10aee51e90df0baa38da130c0dd1fa508e604b8d950ab201249f341d98fd606261be885482132b941308ae081df358c041c3811c9603bc1c080a3000e020c3f3913310a9020e07783811fc6001c04180a3031e2154732810881df509476f80a300ce30ac0038083031e0424045c08b01de436a084d1672552453418b889d03123bcc7fb858b03862bf45b483891265028e19d8c8306760aec38680a300ce04241f491890115042615d864b021218cc0518067000e020c0c781d91e4e1b945d7916704720b1c5b48f3923fe373c5a74239975e2c3459a92c715ee2ce433b8238858f459c5d7885f058e2d945948aff221e15e411c42c78f321cbca088ac283b30aec32581090146019c0038083031e) (q (ReplayFast.packedGroup 6 0x1b940a64173855a29fa0abc5e115062a6c91686770c1229ea0a6c73117f904ee5bc80b122c502e616f806e81630a7c601861d166604ec0b940258c1e180c9524005800a165c65187f5076e15844018d850a5e396c2798cdb05fa02c401280270172089c1aa8279070e314205cc025194636143b887f5076e200c72d8e6b12020532058c38505fa1ff465185411b0a1dc4058400599461504002856116821fd453e8b8b076e200c66d82ed000602e41c98312800b328c2b08d850ee21fd472d83b71cd6200c4808025000a2d14001814d817205348a482a90376135c46b40b9804e328c6c287710fea0edc401852f1cb639ac279890105da21ac44488b3118a236c48281dd055202e40be4005804a009c6518d850ee21fd41db88030a5e396c73584f31202336c1768a7d005e222445688d3118a0aa40ab830f06aa0774002817d837605f20abcca30fea0edc40182ed0725009665187f5076e200c6c2852f1cb639ac279890119b60bb4189802502ae21ac44488a111b60e4c12c42a98fea0edc176839122920aa40bf443b94a628345e9442b906a10ac21d4561800e15045af856116b21b94834454184de328c6c28541149115762b1875e8a8309bc2948ca3000e486c5bc426f8aba001c29485411c4a1ff430a861b04dd15766518dc70a5215045b1905b0ffa18540c3454199b6328c3fa83b705da1fac1a18d8510060c3c31980c50dca1b9c2db80670eca2d72294cca32436328c1db83510a522c5473585ac8a533b54651852900ce15042ae85610aea2ef22b0cca3243515762948ca324363a0c0334541985614a41a88ca32436019c3728b148a530d446518b1118561ff40c38dc686a3328c80189010802347c0a68ebb0a5e4c1c1768ed309e6336c3fa83b706a200940568885113e03341c9c59d12090d46187831306a2009c0dd888917b20e4a279cca3076e36147358771151e1b9c54344bf8df62a1a22ec007147d10be42688d080bb1b9402e442da3623e5431743e99b1a0f7637586e901a10e4e46281dc86fb2e2c8b18b790dca01fa199d355102505b60b6816907ba1464061431d81c218bc9a4856882a341c415683928283160c25c850481af035c373815081af035c6ec86e709e22ab40a08ac8854727244b789c51a6e21bc70b85e3196a2704498900b0d763d8206bcdd901ae158214fc97302771b9c09d421f81ba0c720fbc0d30b6d06261d08431085e00520a8c1510b2e06240a88597027604bc69a8edf03ee47845718adb055a407401541f7827605442cb812f1a6a063c45d8dd9053e1d940fb82ad005640742a041f79622080456441898c3a2d841568dd9180646420a8c151168633241c086e514b905460a88189185604ec10f81f6853f2bac58c929115a214dc55a421f8c3a083625d85648403101c9018d131bad07de0978d35031e2b7c59f8b0d0eca101c80e8dd70056270c6518bd71bb211720c4c20d16710546358820d166e18743ef82ad1bb2062425f4141844e028c09d818f0282212c5928b111a6a0d44571818b05d61b942164141814625d4592413b8b1208040a0923f0275050614f821f02a22b5c0a089b7031e14a417581f6853f08040a88ad7171a2e1c3b2818f0c1a327c58f83c1053e342457882eb068a413406284f2853f2aec4b987251b31087e100855f11760c348d34201970e2e343b2815115ae05044dd896f137226244c789b710de04bc0c78b6f09822ccc2bc873d0faa2aec0c4821f168a09bc6e2860916de2a6c52d8b5522323ba4156820100560a7c15184f6843f1304599873d1ac62aea0a8c15115763764790415186ee16945b1815119920fda0a8c21f0b4905060a08b4502a248540a08b4502a218345c38b8d06662b5c9018c9f163d0cce0a08b4502a218341448b3318d604ea10fc6e5223d05460a88abb1e4205042c48b45041b0fa462441518282358c5a241158976327408a84f482832d8c0a08b6f170e30ec10f414186fa1ff42cb8b63055a492c66e919e825f164c0a0905b03961ff41998577025e050482d8593031e15745c381cb041a0ccc58f856715ae05449998aba82a326f443b814120b6164c2bb81cb041a0ccc58f8a1302a115de2c9814120b6063c2ae8b87039608341998b1f0ace2b5c3068d2c8acf416c3b2920307820bac1a289b7209a03140fb84f3846a2d8a0fbc1f711290cce2c9814120b615dc42784f30b5d08360a0905b0b2644cc578412f825e492a0e5c5930282416c1be4141828222ec0e581410b2608340038b1f1daa001c1568dd922f508360e581410b262d8c588884512e9072e2c981cb0e62083400385d30aed083610684450ffa050442a8974841b15dc2c98795043e08342b3833316c1159e2c9837d96c6087e00380a3171908363ca85770aba05045b0820d17e22fac41e819901da024c10f909c841b171c0a08593117650345e541418aba0df40038b470f2a15dc2ae837d0282159c0038b61041a0df40038b250f2a15dc1be8007028215742b385cd0bd2063c2c28187166e360c2e9c6e516b117362ae837d000e164c0fb8585964a358c235456797e22fac41e819901da024c2b38717043f1bc46a7821e828315dc0a0810b06fa001c236410b9a12085c2c2810b10e50cce5f88beb107a10e40cc87e7002a0ccc2b387168b0b1f3c10b836b1ad60ce4147818486fb) (ReplayFast.packedGroup 6 0x409208ac11503e1168606e927288732c9c39e8aae859f10e4167442d81c210b224cc12f1f5905b62d0816d003a04f4047849903321b2a24cc13d02da126431845a18de605b2117cb8315a20d2457541cf94a21ffa0b6c13d02da4bf414581cf032a1bd4061c0d3018505b60e78199032e4b6c0b68772839f02441178199027a0ea40e781388b272e246cb8b7482db04f41d1828b0a264a1c0b6806e8b0b1b9c87b41c9875622bc1ec90a907a616144078ad303922c6a2c4c0e10c5d07260e8800717161b9c37286e903922e0c5be80e10fee1ea4317862b0a0e143c3398821138a270c4728985128e1d3c576824926320ea22c2c8af101e203437386e90dd6038421687048aef3d84412456b8ede1db41424395872a445a2b4ceed156e4f1457641a18342067c62682848acf2d6c6be8b24877f0efc607443b865a0a12026c04d087500de0268f08806700dc0268032854700dc1514565806e0134433453b806e013429d4561806e01344854119806e013408c403d806e013401e411f806e013408f402f809a00ba1ccc04d0731150601b8d9e8a5f00dc02688c2801700dc0054525806e01342f244f3809a1912277c037009a4c6a13fc04d006e09fa225c037009a112a096c04d006e04b2270c04d213d133601b8ed0897f00dc7c54467809a3e72231c037009a3d4222ec04d006e3cba22cc037009a3b8a029c03700a50ffe01b804d0b450e4e01b8a94870f00dc0268f0e86e700dc434435d806e218a1a8c03710b50d3e01b804d17a10cee01b804d11210cb6026803711190b8601b804d10d90b5e01b804d110d020601b804d01010afe026888880b7013402d42b5809a221214fc04d17f50a16026888084632c4c1188b0e84db15ac3574099905e0262116c65d1e6d07ce9148b0483b32e2c58283ff15d906de0e480d10dd207ca0d4c0d10635055e15a834e82a70e3c1cb814b12b9021679a8d551c6501de3f881b680c31cec030803f0dca118a030c03f1fb500ee378806080730d8c19d4037806e294c0ab8a4b0e5a1b945234037806e076451d80771a5e0214521803906a228da01cc22d04da28cc6648343010a290c03b8d2f17e6076451d8039006e00ec33b85d10fb60cb47378a26810b09b4519905b0c2e3eac52d8a57010a3d7c5178153057e291a0a9c26d146602147b88a3e810b416c52d826d1466185c03b8bf3007228fc6ec8c2b055a288c5178a2b1aa6289c684807880ef02145178c2b08ba290c0428a2f04da28cc52d807714460dcc64a8cc902a628da03bc1d91476290c52d8677010a28bc01d8ed5146e178c6da895b11ee01dc6418c5b06860b5a03bc04d146e25140ec8a3b0b16178c9538a5b0cee02144b489b100ee273401d8a5702a218dc6fc8c8b05c2200c35f85250509054e0ec8a3b0cee00ec2f18db51a6e27140428a2f12d2212c52b8637191637243e582e0810b09b451981d9147600e401b803b06ba289c0428a431bb2288c1758345065a23d447888bd138a117452d86771a7a1f5c2e8408586ba289c1368a3303b21ac482d86171f56296c52b8387009a101c4708911136200e401b89cd1aa6400c75d82eb068a0f0414f88f502a60214297830f117a190c2d081a8870f3764511435d84da34d4519426d84da1cbc52343518d4a08b20ecc1d9192628cc1368a470c123fb439b8a1e83b3055c52581d9006228fa0ecc60906a20d7450f8a3f000e07621aec26d0e62291a1a8c26d148e416c424884f0c02296c52b8a2f057f1dc415f8731143d0afe01b8d0918d6289c5408a2284db055c3728a4a82e717e47a4415782ae05ca116c45d14b5055e0ab8725143d055e0ab94251475055e0ab8a3e801b07b4006870482fb40ac0f5881e82af055c0b9c72114a5055e383806702ae183432387190e46291c4738a3282af001c52d815712ae260401c803b0f3e1c3a0abc00714b6290c33b870700ce00dc01d85d10b9e1f5c3ed85e9146639bc513815706fe33220abca5b007200dc5178d3b080e33a204fc35d18ea13e418d409ba33a2c8c2f98b3480eb1164565407188e60914123821121290136026807115260e4c0be404d84da20740268a5f00e22a4c1c38a7b0136298c635809f1506055c03a896918ca25ec3768a8e813f01c4549804d14be026c9998a628137013452f80711526026c5338d090c3601c4549804d14be026c5338d090bc20e1c53d826d045a2a5c3f88a83013e0fe4266409b809a297c0388a931ac6026c537838714f608b454b826d00e22a4c53f82ad14d615044e18c0918562a0a04dc26d045a2a5c0388a93009a297c04d8407068a4374489835114d6358c0b9429f868a138204fc09b013e01d474f8cf2845b01c454982bf009a297c116839314ee1fac2f08a830136027c45d860914e629ec03a858b0d8625b469b85c90e5e0a7c5434393809a297c0388d6315250e1e0268a5f00e2509454942bf809a297c038838115250aa62fc84bb14810a7e26586fa84b3183c277405580920dec0d983d514d2065c0ca846705be01520f4c28d057d05360d983630c320f540248e9b25c603cc0a0806f02d205ac0bb80150b023b9424e40758cee09b2039c1ed009d01c6390872d097d014606e8d9303d242fa027c3e3226d01360388073009e01d40268051029a1c9475f417d80ce29fa0a6c04f00a201c40398075009a))) (q (q (ReplayFast.packedGroup 6 0x20c9ef805c8037006c9ae408383fa165c041805d03fa416c058812f0a9105460158079016101760e9805c825f165c0ff405d8b2e01740eb40d7939225bc6e28b2305462b0a02ec59700ba18dc05880d700261ff40a886ed0dca04ba06bc59703ae0aec2cb80d7039f0fdc05b40d781ae02da097c12f1bd2073a06bc2450b2e0ab40158251051e035c44b80b11caa111c009428f84a2017405886371386328c4b142518b2e019c02e87fd02a218dc12889c304e7328c37681ce84a3165c15680670dda0442122c0d700ba02c43fe859702a218dc12880b7055a091401581f5194633cc139872f15ce2c545a582f30c1214c41a5834515621bdc5664273855a07d401580b10ffa054456e8b0b16460bcc304853106960d1455386f715850966a12827884a318dc4e18ca3016e09163fe859702a20ab48df40d78b2e02c445d8dd903fe0ada02ec59700ba09140e980d6848b02dc00380b10b2e091402eca030b2e017405b41fd8dca165c0eb413f839a07f405b88490c361fa41bf8d310c96028c09f8dab086a386c34781af0dba1b8c343858683fb07f40e641ff855a02da041c083016d07360ff80b7055a074c0e682511bb24642128c8bb0399091615680831bb215220e5c6ed0395020e03386ed010507360e692a88443069416b88b883ff358c0ff4199833233aa0ffc553039b1b945bf81cd18f5075e03380b681af22ec06b41cd8dca22ec52e4107a762041a084cbad0109004e084801303a6017477440138026075a084c92f0211004e0098272821302dc6b180070162004c147825100ea001c13c802b039a04241a382eb002602c4122818f0ce644943d481ff188a0fe438f910f0dd609620e6c007016208943398367083a42940e682e304420af41d483a101c20f3c84c92e685c7004c147c6e504e709cc8874013844a19cc00980b10dce0a3c88742b78a9e00aa147c6ed0e324492139c81d1dd203bc3988250844b02dc11287fd000e215212cc6e901c24c82112c1d304490946557820f1555089605882590e8604bc128802b044a4074118426186e613ea12cc673048a098412c88051dd10966130824504b2083c128802b0462001c05886e5221e10041d887f50fce0d0c0758d4f155509861228259041e1b9c6ac425983ae094411282310056303480e4251816e37cc156424596d2083c5a7422594521d943b88f3f041f19dc0ebc0b103a7001c05b416781b603fa0b0c1610fbe02a40b080d902ce170c0c04167896205840b380d283170124507410f821e140a0b3c7df1c31058612c80d98e7605842f585e1174a1f7c5c88aaf01b2239c5f440ff86f603fa06cc7df02c217ac5c8816706f60da457281d301b219445ab40d982c217ac58986330fbe036451891b9044a27ec0038d730aaa26c42038bf918ca10fa0b3c7df02c217ac5c8818b03ae17845d287df1722059c0b085eb05be09cc024840f012604740ad41d78fbe2e9402485e11722059c7e985b103a601b453841d38fbe05842f58b91031742645ab416781b6059c74d40d982c217ac3ef8b91174a17840c58aaf00920dd401f80d9142d062e3ef8b910bc22f040b085eb0fbe2e945c884bb0e6a2d920b0c7df17222e942f08160830f01241ba80d981b209820b0c20d220d049e0248369023a0054109812100de12dc282853d0b65049607984d0823b01241b4811d00de399c2588121041e481c092412184860a3c122411d896e15f428241179dca0414076818d024d04561b48e9a81d71dc416a80ea816f058405b8b111dbe159a07ec4171f3502ee05b8ed5162102de05b8ac90176376459240bb888a02dc564846b0dd607b463582b7022e363205bc0b70dce063a05bc18b01620bf482d80fd168e18246018aad016e045424240b7817616b40c580b101fa2d1c3048c03155a0b541718ae305d60d1441e8b610782416c5ab89f9166e061c6b982c7016e04744db89b91376074c0eb80c9018e100c202886f131e25bc1ff83930d7a15343b28f8e8177062c058905b16ae16b441e82fd01fa2d1c1718ae316c20d143048c03155a0b5405d80b7018a0f046b989bd10ee116c0ce8121166e17bc592830d099d04863048c03022a13d412886eb14aa12d49ae812081770f0435c80bb066903f61718ae306ee26dc2df82eb08da03f444a446d8b5a062c058883d16c20b8c5718377136e23941a28a99018a358c4e9846c86ef16b40c580b1107a2d8419ac6e70b3d0b8e69a856683170b8c40e84450b5a21540c586e7025d062e2388aad05c62d8440e9071088a4f7c8998ac915c6062c29b42b783da0ddc1218247056e1b942508da5066911c62388ac918d60b8c40e84450b5a186c42a44719ac62cdc1718b61103a41c460194250bc2186c5a380fd16ae061c7748d731362319438082b11b810b8e2d682e308e20ddc0f685671d1a318a2b3cb250e463be2238c2e3155a376424242e3903a0b8ca128aad090a50942d280d685c73be4238856715c634d417145678f3e1c1c40e85ad10923ba45a39073138a300c45d8d631a6e178407e85668b5b3be44ba8b250e56353c556408f8126023c076455b8ea64452280c9270675021e25d85010a0a156c043421f8c2a0de410f45a5a84a07f408a417d8cca05f2154ce27055205f6490817c844b01b411245a39016492434743df8b7612f41ef41f187c6) (ReplayFast.packedGroup 6 0xac1c0823f03a21bf20ebc1510062075c5668d6303fa2b120ffc0c300561f7c3fc818e83af00c40a888bb203d06d60f08031004e030c12c802a8217042c2cb81ff03ad042e08581b51cde0aec59e41b582a20dac0858707193a075a085c1b503ae0784013820f018600ac058810b000107fe0f0810b03fd083e0f08027006201d456381b5158a2b0407580c3005602c46cd8279138a34dc35280e303ae0dac68b41ff818600ac013803104f106d66b18151804e07840ff8031806206d2051c651016d00c601886ed014500c601881cd00ba349c4978b34806302dc49780eb041e001c01880b1018600ac0e6805d0dca2c3459d8771200d03ae01381511176280c07586e7014505460f0802702a207fe06183ea82a3009c6ec843881d7009c58981cd00ba2ce430a815101d6244c0ff8871025d07fe55780c3142600aa0a8c027039a01746b18b3881d7009c02e8b390c2a030c01580051a5a2b2a013d23f018600ac82d80b1027e01740138b0d155203ac5628529085103ae09f805d004e2aa46ec873e804f358c82d80b1018600ac01380790f42087c6ad80278c1a1fac1bc8027027e416c05880c3005648dc664834302a21fd454f8ac1159a10040754027827e0a2437280271539071e4e2853b1b91030e12e81cd01863b541a340c384ce030c197926b162d06d628f80b681c3071c0da40c381861be407082b7065e2534061c7df0186063e0f082ae8187038419a832b025e101c070818f03fe27144e188e511e2328c061834706ae0d841758d73068a314c319861504890d860708a51065604bc203832f159e358c0778a9f121a4bd460b435781860d1c070821f14a1030e195812f080e030c0ffc32f01c2063c97f40c380ba10344e18ca31cbe0f0c6d48159075603840c78bd7130a27144bf832b025e101c7678633103a0cbc06180e1031e0e148248acf15a22b3456389dd0e96268c4e78ac30a42132c142933919ad030e06181ff065e27fa0ffc0c301c20ada061c0c303fd0d1e02e840c81871ba437580c282eb194c05b40c3a6ba030c2fd832f0dd602fc929817302e90cd605181cc865f1b9407080a3065e0cd405b800709810cd61338d5a865f02dc0ff80e10c8e4f8c37886ef0859099e6b181fe84bb0384051c0a3016d038607081fe83c3001c05b416d996e02da070c6f501c202dc133826302da231c84c80150ac61bcc2c440e183c21bd405b86f301c20ea20f0c1e10dea1bcc0fbc0e1016d078605b81e1051e27f43279099215a098c1d341e18dea05b400383f9065611046ef81e10c5e14640fb41e1800e02c437a81e1039a1fc4319864721321bcc60e83ab13de200c12e89b10c423194412801326ba30ca195ce6f03fd07de30a81f6863b2d9c93f8b3c839302dc1b686730392206433a862a85c700ac58242af81622e2a103c7e10e6603641868b3282ab0f6449487830431035641180d5198504e610381bd0012148a065c6ed0de21bbc09c80f910fe0d02057c2af1136020c0658155181d020e0578082855f22941968c71055e0cba162c5f11af612442c7838682c70d7c494845102c5041e37586e507ba481c1af8106857b137c00a42b587f224ea156c501091908a61ad8338836326143a74119878204641758228817321343a983bd08f606c405c428f883e0dba145c775087509be423842b06ae466c3de801484db160c230402f9f420cb4017425183da0fa20c3c03f024f184c0c38a16824b184c0b38127034e04920c0c86f112a0c0481c40b7816e2d7c3908ef903010906390804084231f844cf87f10e0206fc21d41e38422078c1068465048108d65a18b411b022c32106c1e32035078632886f3063904be097861503c21faa097c12f1c962b7424b8adf00ba2bbc1b68ae2825f2b8c56f805d070204fc1bc812f157907861c08aa106fe2b6c1bc8abd0c2a1f940f08aef15c6001c42a800715e21cc4573826f051e00aa0f0cae30ca20782105c20b09da16da0f0c6150b6e028c37981db8dea034a097c007055a2bc40008ad881df184c10640e9856a06e426b40d5938a272c66a88770fc21ae422a40bb935225bc4cf8c650a15029e6b18b0c804f009c053905b016204bc05d8ce0814f358c0974027825e183482d80b1004e28140538ae9023e03147d38b5a814f09440138b71025e18346848908804f076c82d80b104a204bc30680a7190e3f340138647016d029e09780ef20b602c40ed80790056094407480d5014e08d206ad05b025e02c40ed8079005603bc37986f5057a320405b40a78dea1bcc82d80b10782183417e87fd0ce60af4211828b0b6e16cc05380d503c212dc1fc843100de363c00a826d04c61d842ae428b8c661974801828b058a26c215ec0e1016d03a682d80b10c1a157c29582bd01f603a215ec7f1190e3f341758407004e14c43198ca32005076e45d812f01de09440ed8c87046b02dc32393e3046a029c04b920483b7416c058860d016e191c663824481df094415e80ef03b50af615e82510d450af61288b711212094415bc0ef016d09460978d6304a102ee03c802b051e02ea137c26f08510946097905b016201e40158251051f183432393e30b0a082c37580e084a302ec097402787820bac2038245004e4ffc4ec4245a046047a0e9c407023104be02e8cb881571bc437780d106c1020e055832a80bb)) (q (ReplayFast.packedGroup 6 0x4bc10780650bde05440da82c301ee0a441c984d880cb0784157820f0c6e0bb4085836505e60bec3ed87d91b2201944a9896b207a135c5058087066e0b0c1c98dbb1ac20fe443f82a101d5021e3ed87d9033e0d9c04385ca809f07cc17182ed02160d941f18efb009e058c0f381a908e211b40c941b78496073c175810b0a02030c43e81ef06e20f3418d8d5f036d092e047812f0a02083c0eb876102f60d9c12582ef8696072a032c7db0fb227144e1886f194636442d38065060a042a125c1e1055e05ec0cf87d901860f4c40c863308da058c4bd810b01ae13c4151408f8a1e1404061808f05c607cc17683650216388406e83de811f0784157850f041e1d84898810b05d60bbc17881cf044a05ec20e808f138a270c69b8ca3049645ac0e5424b833e1404061820f03ae081c21180ef0ad606d41258ef506a1143e28080c30146121428991310216143c17581ce8a270b8c0f9909705da042a288c507092d143e20e848502ea42b486c806f0742142e12f85058dd207da280c6f906bd13fe20e83a1214a413c23d8e510d9913ee236806e81c30e9c60e80e089eb0e5c3a7812b0a0e0e02276c25304aa0132266c815102611b43a943b5876a0a121acc207099a12fc47d828506b23e7a26bc0e301ee135a272c2ed02162054494846d1025135e352819e8327125c0c980b6899f3e546ca926f0919130608581cf02062a42047c20f03ae067c66580eb0de21bbc0fb86cb011e12321afc1d70ec6030a055c6f10dde0d7c9038d1701550d2e3b281d684eb09d40e7834b043912d68f5882881571b9405542c39b760b0c19b44b388a21392253c7f11cd101de33b8076894308648ff405180a2061a083c6e9020d02de31780b6892f18a405b448d8c5602da09ac135016d121632780b688ff195c05b4133826602da09bc137016d04f609e80b688e3144405b446d8caa02da235c68b016d119634380b688a31a1405b44478c9a02da220c64b016d10fe32480b68877191c05b44398a2e02da21ac697016d10c628780b6885b146405b442b8a2602da214c7fd000e2f62211c7fd000e39e220dc7fd000e200a06ac7f101a9071e3f981c680ab184c02a407188de01c2207c21923e908d60038234823b184c08e408381060542206c06d0ab5101611b82e2805301b45cd400b8052002a0b3c61302cd0a4e4f782928507182c141425b883e096a201cc7f040d0ffe331859487ef16d40e743f19d4e04ba1f5d0fd02150fa65e3820e803f007c0ff43dd894e0b8a1e7d1e701850f0e984812e877b45d415743b38bda03aa1d8d243055d0ebe5d4812e872b2ec4085415582aa001a0a1c14304390d4e6958206867b12cc2de42e99dde040c1a1839506a61c8458b82e9030b01240c24199a126066419e439f8c5a02da1caceef02060d0c39c8ac3009206145d84393883602da1c0c631016d061610b8d6b0242061471f433d81ee0da419e437f81d60df639181b486f303ac392821c86ef1fe4412437381ee29e21b7cca503950ce619c835b06c609e21b6ce55000a270a009c013201108d60098234845f004c11741038026040a1b5c0130ad10d9e009839486c3004c2c9435780260df20f9c01303e50136009804c804b004c01241d9802607620d1c01303450d1e00983f0868b004c1cf433580263042054c01301510ae600982b8865f004c98c432b80264eea15dc01325410ade00992ca8513004c5d0428180262e72133c01323250976009915084b3004c8b7424d80264652125c013227909160099112847f004c7a642258026323a10fc01314b108760098ab6841f004c5b54207802628320ffc013163507f6009885683af004c5c141cf80262bb20e6c01310a1072e0098b88836b004c597419f80262d420a8c013172104fe0098bba825f004c5a0410b80262b4a075c01316f9030e0098b748163004c5cf40a78b1618dc4018de5136e26c40cf886f1a6e319438085a70b9640c469d808785620e62041c2db253901f62db85bb0bf2149a033c58309fd001e033847f000e446a033c0b70026001c03387f106f9019e0098b890dda1b9c5cc405d80264442018c0130a9500ae3098086804f0abc38d82071701004e009892f004e09340e681cf00ba2cec397807c8027030c009813f0062017482d8027109e32a48e44013804e09340f080b10062019c061802b039a017456280051386020c009897b1d15020ea128031039a01740f080c32391019e05b80271daa019a03ec027006201f4590805d049a073203ecedf004d00c676a802781060544053810b025e03ac0da8083161e030c015802703c202c460489c912de05440188ac1138622ec5858579046217a43618d7f1202271469b81f513d23fec0ff858b13820ebc03e803700a60ecc125838e81071f7c0c7810b025e075c061802b075a0fec0da80eb004e07fc0418915136e27146c591471ada366c35a88030395020e0da8151004e07f411281cd103a3ba4075867d0cf6083c085812f018600ac1fd88f103ae0d140188ffb075a239418780831e5608741c38c71166a33f44538ef71ff9083e085812f03ae0d14061802b07f603ac1d68c09139621dc22982cb11ca1bf447880311ff6403c0fc81d1184e05420fec10b025e075c1a2803101863fec478900f03f2239401583ad07f6054472a89cb03fa21dc14041fd8186) (ReplayFast.packedGroup 6 0x6cc03489210f02072c11784990dca03ac232806b00de313c2bf849d06f901ae3b0806d05be09ec67c89cf0c661442034c20f020601ac03487851f790a8603580691f7909ee1fc841108f242b417142418872119424b422d87de036c116401b9a32006a114c72d079d084e0d181ce8407213403d86e283471c8439683cf0dca0b6456741a18e4a1c8410e414385fa0d540a140638dca018c015411b83fa205a052c1d703960d9c731402b8dca01240154063855212ec6f8863302e60fb437586e9017e17e490484df017a17643398063014a063c154817307da17e425d86eb0dd248246f88633017e137c05e85d90ce6018c12080a5800e47ac41089c319460dbc65891cd07560a3c1d140638bf21bac0b986e9017a176433982a907da12ec6f88633000e018c40e91eb1042270c65192c306dd018e0f08356809f013c1af834b0396018c09786e501d60a941be40638ec2013c031835f0696072c0eb80a5023606840f082af04060cbc17184410f0a07fc0d1881884071d84027835f0696072c0eb80a5034207843c281ff055e03ac3cb84411032068c17190a906fa1fdc25c85830a8e141c238820304921d3c375898902a6271c249420387521bac0fb41a381d61e5c0cf858b1ada270c7808723021606d449484b903450686372835e828f110440c411b84060d7c1a581cb009e046c2c0844105c61d8440c90a9097210c4474411b83c20abc24c80a5009e080c2c0819f0b160d2c0e5835f0ec2046c3c281ff1ada270c780810b25ca12e4218854682370d2c0a381ca81f7110424b40a586be013c052868d00c64b5c27484df06fd02961af8063009e068408d80fb0dca029207dc4e30bfe1fbc07d8341002a084c1bc420383de0d7a0fcc72301d5068602780630696072c0eb835f0342046e031811b009d06860d0830703fe0cbc17183f9055e13140f784e309b603ac15087250fa627144e5821d12fe21dc375822919ae03e422981f926fd07be0da81b18e46092a0d0c2cf2171058e375815383ee12320a5c673092d051e220804e825b10fc223806e81033c040854063809e020403140e9851e11f2047c13d0745018e1af81cf011e042c175810303c20aec0ff81d7055e1fdc074812f009e081c3b086f900c6072c22081ef0932415c3b48767188a27144728fb31dee04b2031c10b05d607fc3fb82070ede1db415b827f03a6047c4728fb300c60324297408f8ec2013c04782ef02731104687410d892a2182047c08f03e60b8c10c80e9025e073c0eb820703fe0fec086810b02060eb41af86f90ed21d9c0f082af0932415c62289c511ca3ecc7cf812d80c614ba086c35f039e0b8c0ff83fb03e60864074812f009e075c3b0834b039604341579057138a270c480832b0882114440c8fd7091903a61af804f0ec20d2c0e5865b0c1e16cc25e92e506be1d84047834b0396013c32d81d721620abc15d9057138a23940e781ff11e2183c2d984bd139621dc4e189010fee1d9c3b486f90216040c6a982b3018a20640858207075642a422a845304ce0c5416a814701d1023e02780818ec20d2c0e5884d099900662658018809f063c28080c30dca013a032c19f06ce15da027c50101861d84032804f05de20740fe8086809f1d8428080c3009e023c1bc806503ae03ac009812f0fee0b4417783d3103211fc236806f03d6491c20683930492097c04083f9073a0a841c089c30a0e06c2040c5050745019628080c3009e023c1bc801301d604bc0eb82e30102073c09c82ef0fee24cc4e1802d1202271444a8fb311e2104410782070ed21d9c0a58e3d071e094c12a84bf06ba01940968639028e0b820a5c4110fee1d841d5881908fe11b403781eb081a09241cb814b00ca22b425f8153040640d209cc2e3039e1fdc40e820f040e1d840ff81391c7627144e18fb3120200b40b181a1075607f440a41a188221fdc71e838f04a609ec12a876706ba068409682e18cf615cc677408185c61404061804f011e0de40eb8013025e1fdc1078207010207fc6b68401138a270c4e58895120221dc2c78229071e0e4413d876703421f4c22b422987560eb4832810a82c71d840b14139839618dc1a3408185c61404061804f011e0de40eb801305de04bc075881d05a216fc2228323044e1fdc10782070ed21d9c040858f0b1a04e472289c5138623944bf8901130a01cc085835904aa1d3c11483f9082a104c026855119ae07e419c422989ea10d41c9830706e50136170804d127223e209cc7f70ce619f433d81390542270c480898509da13d209cc67b0cfa1fdc10383f90826118c22e82e1009a246c49582550a46261c472897f0e46134c66b81f9037208a47c1810a81031fdc44a89051d96261c4e2897d0ce619f433d82a11f42118c17080811236119c49588cd02721c8c66b84c509a60cd42438ef0810f021c85342d1833e0d9c94a408f85de1404061824b0146023c3b088190ea60b0e263837c811f0d2c04781ca852307f423b408f814620743b0808e84971b9407541ef87560f0440c81ca83cf11fc27d41b78216094410e41a982060b4413a41638c66023e0fe8812809f14041a581e1009e072c0618761011e042c0fe804309ca0b8a047c1cb0ec20bb417181fd048a021e40a846d215101963b487670509013e28080c303ae023c0db82e303e6013c0e582ed0216)))) (q (q (ReplayFast.packedGroup 6 0x68c140415f82060dac036847f00de0b7c40e81450ea6002c08b807b0092068c1a1819f06ce162c0b281df0dda07640af81718de607dc1d34145820601b43a9836b0016045c971806f08fe2062036c1450dca01b20b2c2130346042c175822f12f61fdc785415fa69e4d120adc60700923e240d84145834603ac2368103028a21041de836b0016045c03d821302160bac1a1806d01de20641e186e708e611d4117815b05a2024c00c406d82060514236806d06d6002c08b804906863014239881880f7213403d828708c2160c3a941458016133408141178346045a091c1230d8233bc4b589690f4e1e946518c651cb636a4739828a8247108c31e812280a703f473988210f4a014a08bc1b50e4603ac37280a8817b01241868619272229a2012c1b30c32009203dc84d2656206c16f807a80ab29a40cb8195050601bc02a8071270d01ae37283ea80cb31942518e2b069d006e0d986191d360f5400d82cf0031016614b82468017002c05481e106d602f400581030686016430c805f004201ac140405f836601943c5405982060dac00580bd077a05141a180b1061a045c0af87f70ff2075c171868f00be06b423f805882bf0dac00580b1061a0d9c0cf820f077a084c08582eb020624140af4117833e01242c5812f0146059c30985b30d1e045c11c849682bf254c4e1897b19e6075c192868f0d4a059c09741458f1604ce376828081d33fdc4bb8ca3120a255440087790846164402d83091246033e25486fe817b002c114406b861a01240d9861907aa29a49c8819700d627bc9c393ec80d71b7436d80710b064e1c3c94065909a01943c7853f0405016609b826902de033c21680b6804b012474d84fd041a02f426e833c8017002c10983490dca0e5200cc607009206c407a8129002a006c0b48176801707841de821302160bac005876106d6040c1a18059000e072c00c820f039a00940d381ad002a1e0416e822f01d226c46328e7312f601ac3398165052614e424b40e98396001c400825d07560a3c23d402580b2078400c81cd0396001c085800b0ec2040c1a180251386328c002880105c60eac074402580b2078400c81cd041e072c00383bd0426042c175800b06d6040c1a18e73004a0b7400a806b052611f4099841105c60f4485687810a7208bc4bd867304f504ce82b882503ae19cc3c08133091901ae3b083f9051e415c4118ccd05c6075c3d382d7069e0edc6c290eb09ee1e0445988d5136e05fc0a288e500d500960038483090227bc14c83f9051e20941fa867302be123200cc0590396078400383bd0216002c3b0836b02060d0c0d98019002a0b740cd89c3004a11e41fc8170804b0d0c08187610216016400381e10396084c0d9800b003200541b582dd0336270c1de802505c610440b8402583c201641de876103960eac72f89b713de0d0c081810b000e084c0d9800b003200541b582dd0336270c17583d1215a1e0429f822f12f619cc36d80251129066e651800510020b8c1d5841f08f105c6411879f04950066109810b020606cc02c81cb03c2001c1de82eb00161d841b5822702e206ac13e83ab1cbe26dc4d888f118ca00643bf8781215a057c171841109ee0ddc7d08f93199a19cc19d819b1196038c1c183308033078402c83bd0ec2072c13e83ab1cbe26c4632829913de084c08581030366001c175822f0f22415c4bd853f064a19cc24e86db036a17843018025033e0064125427d8206084c005810b03c20ef402c8007039606ac13e8781045e0a844e18ca3011e0972150cf15039109f602c82a083c7042c00281c9811e0b8a0d5c17105d61d841fc828f05c600141db8d8521d613dc4e189b720ae33347d088e503ae0b5c1a78781116623540a2817f00d73e44189405980160dac081834312421e1c1f3806b00b22134330932b05ba00540d5819507aa161a02cc77d03c2002c03583bd020624840d683e7253607bc1fc822f0fee084c08582eb06d6040c1a1804900c605dc1e1801501ea067c1b3858b096a078c02c406b83c20ef43be822f0fee040c109810b124206b424c83e70f0e0bac103800b0df20dac1138343017211f423c820f10160b2c16e801500d615e40da8063078607244e289c31a6e3ecc07a819f05a21a942c5874101ca0bd41a8898281eb03d40d841c98fee3c5441081c905c501ae3fb87610faa01ac75541b18c0e13f2034c0491b6d002e0f0800a80cb0b7c14c932a80171be4109836b02060d0c1de80690d62068c08582eb036206d407783c304fa1df4490822f035a1fdc032880b0122067c1b381511b86162c22782a3138a270c17a80e301ca18d44378fb31ca6002c7d140918092137c3038e9b0a063b9472b8559073d01960d683e70126024423e83f90886429c0b580650c0e3a6a13ec04925c61ac43b080070396073431b8cab1362319416a8791014a14fc2a1827c85ab1e040d682d5104a39541fc82e307a211f216ac6b10ce60d9c30384391d3605ac24b41b1834606c213dc3f90526125a035c92107ce1e1c3b083f9082209ec23e82e30596202c3ea81c9087901a61a1810306d6084c0348349159606cc035822f0f02130c167c0490b02186474d8ee51cd901ae10980690692040c56587850e8612ac232806b00de313c2bf849d098501ae1b5810325c6130a034c3bd04260dac0818343041e) (q (ReplayFast.packedGroup 6 0x3b0c283809188a203ea03ec47102c500d6490880d026e0e8a013c0a903de04040544013829604e2001cb1516e62de40ae8ae68003078401386e700020abc09a810b03fe013c0eb807d05c6100401a801319fa273c0958507014602da000c1e1026a024c174802700062b0458f807d15e60bb40008091161612ec37282a902fa31f406c823107561f8464881948123000c03e8af301262c4c58f813505d217d43f0899f18ca0b940518027012607f437380910ce6065a03ec0930522009a001c035026a024c013835703fa000c373847700c6112201ac6e5004d000e09a809305d2009c37c859706ae07f4373847704320524200803505da0eb4001807500fa27144e189cb11ca240443b8d89061e02548bf838f077e06ec0ee80ad118a228c06640758e722c9a01ac13501260ba45618acb0bea317403e402783c202a4087803516f204d413283b115ae2c2458f83ad0126009c4d08cdb061e03140518d4a806b02a405f85f9026a00d408581ff021e0b8c1d684010ff2030c05181a30b6e03140c9843900ea19cc41289c511ca286c2608199043901d60518df1096217e403a85b6817f04d401a810b03fe043c17183ad08021fe404980a906ce09e46cd89c51386239448082670256184c09a810b03fe0b8c1d680a3034602dc24685b7087203b408280c5031a13442604035815200d408780a31be212c42fc85b703b6068a03ac1a3091a1bd405f4035821e00d409a809305d203643f089a1021e267c6328901014601d40548117104a47dc376871b249901d692287f900e9045e0518613034501d633980750462491424684012669043e05480930146131c854811a81b7175c2ec84e70de24d72069c3690309024e0d5865b0c1616cc25882b301a61bd40d5865b0c16024c0d1865b0c1616cc25b82b3054a42a408b81a701b6160423284970db60434087414b826e248206dc81903d20622049c1e10356183c32d8093174e0ffc6f880db0962034c0b0865b174e052c6f84161834601bc854825f07421144166851b092d024e04981ab0c1e196c17385b3029712c40ed4093826a024c08581cf05d6067c15782bb03fe06ac307800b0cb6075c24c87f720ae31144e288f10992039447381d70fee415c4e1829b130a081c061873118520a9c0de871904c1024e0d58093054a04ea049c1ab0c1e196c1528093022e183c32d813505ce131c2d980db00de12c49a3829501a63814058818b0571045e1ed84c70b4642aa049c60f0cb6068c09a81ab0c1e002c32d82e7098e16cc8548117096220640b0828d01a61f840c8899f012631943788d9502961d720d5c60f0cb6082c05441a7a152045c61e8818826b078409a41a3834616da03ec07d06ad068e0c984cf0b65066e57e81c31ad9065e6cd8fc3104106564cf8c65081d05963378af882bb101c82b415b8e6208720aac1e103f9051613a8bad03fd04d605182f703fa352485a85432649045e3c7806f103e16dc0b4881881eb073c17181f3202503a607580e9109a197c136837c81d311b4074810b07c604d440c40e988da03ac3a1804f03c20abc3fb80f5138626147618507016e04ac8f5874b138a2394074812f0a3a111408b82e3048a04d63c380b0822f2404103824f04aa3c040018359097e0ed471e40f583c2083c15787f708da1d0c0758ccb12f64bfc0cf867307f2125c048853908e2091440c82e307c611bc78a8279095a073a074c0eb0cc60b0a05ec6e50cc6131c05440978e860abc24c8dc31e76271417188950e620bac10e8011039d01f605180bd00fa1d4c1e98035104a33cc33984970a6a10ac2d985fd026901f605e881d00fa209441380f5006a025c45486e501d1025e0518819268e1e0c09b816d0ac60a3c0e2407d814620643398677092e123403e8117026a025c4908137006a1b9497f40978146125c04b8f7a826b415c5a7411781464d1c648815d012e16ea03ec0a31032123424b8117268e3244216813702ba04d401a807d0de2451a08bc507022e4bfc3728df5221e293c5a741178fee2d3c7138df5016103d60518819091a20744128827006a04dc490934701d31cb45e540bd814620740fe881710260eac0488673104a1f640aa803505d217dc1998c7d0911024640988170532125c2468c352745023e002903a8017068c005818e80e3069c07a40258dce018a005c1a30016072c003811709e2084c08582eb040e0dac0818343032a013c24c8025079e0a04186819f00e204bc02a820f1b9203a44e140558c26059c1868049036601541ea407183460dac08b800b004a0a04186819f032a013c0e580070092084c08582eb02060d0c0a28ff702ca22547f5820f0ce626dc31981b30c3202f436e825d14d201c404740258346065424c804f045e002c0e5800706d6045c024821302060d0c971806307860094731897b0c6e270c1078ca3036618640a0809104ba29a4856842103c50096971804902b6067c1b3858b036618640a080251d3629a403780eb272205a425381c882b713c408582eb040e0c3430380eb025a083c0d98e9b003205ac0ad412d987618dc33e867b136e33e47f584e112fe105c1568cd6812306cc0968019812200620cac6e7034604ca0bfc47d07a2056a0afc6e7050105162c5819f00db0c34058400b8206002c03687531032028c0f083bd0786045c0a2815f061a) (ReplayFast.packedGroup 6 0x19cc05a807906c602e4409853901f502de220800100420284000884d001600043f0899f18ca1cb47058110816b382c00040ad80420002050c44103e20002049d0db09f216da03cc0792751021e000884d0cb6382c21784cd0f0a3dfc14c913b0ea6064c1f2400183c20002040c0a1167901f656f85f115c9014e3948aa0808723f413881a92469000600086e70085013638c80ea808702c43768000805b014c35f400f88062772006c35313e9000600781fd06ae0004006812f010e03ac05680430e4a0874016872305b606d2016c00d010e03ac027800f03fe0d5c24c81fd03ae02b403e8725043a1fdc4e189850e9627244b789c511ca000409786f9041e081c0e7802d0e4606d4026808505c607cc07a8255049e12fc45f81dd0102166412881a90622042a040c971050a18d445b404d8fee19ec33e808505c607cc1298fb3009901f66b680928087075c3fb820f033e0d9c1688ccb0e46162c02189c3036a0b8c0f9807d010102b604380b080871be485380430c660a8c08540878dca021a049c08505c5021e383800f06ae00340eb87f70932013c00080c30e5e06d404389c5138634dc4c287490e960c343fb812f041e081c0a8819f06ce162c22785c9120a02d40e0848a810f00340eb800f041e0d5c24c80c30e5e06d46e180171fde067a00bc2bb1bad003600b8bb90002003c00b809307d2021c4af83af0e421cec13888fd15d22acc00682e88127005c5dc899f18ca021c0078357002e47ac0fe8d6d010a08da043c0170161009e58685f11625005e372800f002e009c033c30d10c9009e9d580d9004e271466a87e1019a2192013c357033612846e18164802f003c0fe8017010e003c0fe801700ce429a00bc027001e07f40008017012602b200bc027001e000471a80ad002e1514037823b0de21bbc06840ad815a0c3494e40ad85d20d5c3f0899f18ca1cb45b9800312f6415c33983f90195024e1ec8814804f003c0fe8027010b429c043806788fe2482013c00f03fa009c23f846d2152205400080bf00de0a5c05b82b8804f000405f8017801e0f6408d4013827a11ac246400f804e019c00780130bfe005a03ec00d0341004e03386e70026043c07582bb055e003c02781d70fee024c82b40458dca1352009c0130966003a009c0670dce004a00ec5ff09c60412009c01303ea019c37c86e509aa089c00e807f00163fec10c91eb104627144e188e512020e543908b1715d22c046228d89075a09da00ec25100cd004e03386e700ce003c01385ff0026005e22887ef0bb1004e009810f09a9004e087807f021e2ee408791eb0026009c00780670e4217fc5bd8ae9159e4a343fb8823138a23c426480e3009205042288091021a1772009c01d00cd003e033800f002e004c3738001008a07fc157812f033e1264171858b1ada270c0838080808b041c174400da76207b483281691d1a2484006401380ce1b9c00b834300ce009c02282af009e075c24c8013021608fc10e86190092050485487f700fa051c4e18921130a04dc2ab874a808b005c03382e90686004e1ec83190026038200bc067008a005c37382af03fe0b8c2008001025e067c2c581d720ae270c37280eb0e4a3c040db401780ce1b9c02282af001e019c01381d7000207fc24c86e501d61fdc027819f025e1be43fe807d138a270c4e5886f0656261443b8ec30e961c94124821d002e042c04285e100920504854814702960e9a042c58b040e13c43588c470af636e42d48521018a03241828619022a13cc0ce82d308b50116022807f008a003c01380d3197d011603386e700ce08f400780450002009c0568b4f15f21e646b68721138a2d3466a8084815b019c0078045015a000401380e51aaa267c63286e525fe1c8492640e58cd64c544e2872119aa2cf4042c0d3010901160138067008a1b94089899f18ca01f43fb899a80fb1b94220814f25264bfc33983f9006a051c8548583097201f42a3404580021b941d7400f80ce003c00582510289003e03386b10002003c0ff82af025e067c15d81cf02560b8c0f980ad008a075c3738066808b162c1039057022e27144e189cb021623c47d982f510ee334c07380e506a2094445a8045043904ae03386e7039e0aec000812f055e019c0eb8117003a042a08bd0570b161fdc1cd400f80ce1b9c007810f00fd003e000810f23d60ebc3908b7b169a4a340078dd6803b11041ec801302720e8c60e801d1725043e3728066803b1e1c66782cd003a146c1cf410588a2175a066c0cd057103e6144823f01a60872033c06701e31bb40584067804e019c2ff80b109c603c2033c13b0162019c10c8027000203e40ff812f0932030c0cf82e30b1635b439889c5043a225406981f281f3019c013800107e20ae43968b1517962bfc5a58d6d138a33546aa80cd869a034c1fb4067804e019c06680b08127024c4e140cd8572138c2ff8bd50de21a4421386ef0bb615c492980f90582377c1d4406780ce000405fc027016202fc0eb82af025e030c0cf810b0fee1cc410e80ed138a0332076c58b112a0bac06981ce819b0874157905701a60aea05fd1070e5a2cec2f382e90fc2267c632800301a60ae205bc3d92215019e0588139004e0ae41ec837522da012418c90f501c20a5c06887c109ba12bc03340ad8ff2142204ac6810a2a366c2844093930a))) (q (q (ReplayFast.packedGroup 6 0x386003904081a3001c0bc40cd800e396a065c00712a902fe00389b2817b001c66640b9800e282a05bc0071ec102b60038894814f001c73940a3800e2082050c0071045027e00081cc813700040e5409180022d0a045c00116fd021e0038c28810b00045bb407b80021e2a03cc0070ffd01d6003874a80e7001c400406d80022c1a034c0b1003307848a5801d00ba0064376872d16ca2dcc5e58739084a2ca45a58069188617e473184f9187d006637682b921fa1cb403689c3194600b400c406d85721cb4054802d01a6000a034c6731bea443a031cc65000e101c69d8823199a060c2e0838680bf101c08c402d805a02a202ac00703aa0c0c2a08904805b00741bd816707aa012402a821501e6047400a401d80be0a040f0800100be04bc0e580c3003a083c39781b5021600b407c800b0c6e018c15c402d83c2000402f812f0396030c00e872f036a00b40ff82b7061a013e0a8804e805b0004003805f055e030c0e58771003a04bc10786370ffe26ec4b789b118ca1cbc0da810b088a0ae403181cf05d600d41868001000e072c097820f0c6e0d9c0a8802c80c7000415780390dda029200ec1e1000e017c05482b9055e04bc08580c300d2270c03189b700da0074076819e80db001c06182b9015201a44e18063136e26c400e819f0b1601b46b781ce80db004417186ed1eae075a031c001000e072c1038a7d0852486c03181ff05c60074008819f039e38ac21b80fd069d01a600080070396328c002842905c607fc00e8011033e073c2c582eb12090196003850c80c7001c4aa82f9053d017e05883f10002001c02f872d16ee44345b28acd0be2360458a80630016050c0088259079628d45a589b70b160602031c00116ee44345b288fd0002001c5bb82731341017e1f8805f0e5a2b3417480b10e7201944d08ca301e2006202ec00100b9017e0f080b1015200041f584f100b21cb45bb8b7900c62b9c3d1803500be01966aa80a11695017e000800716ee28044d0899f1946319472d82f914da0a7c032805e80c7018c2f38fef1695018e0008b770fc22684002807b15fd017e00e8b4a80b3002c0458142809f000400382af041e072c1b380a7033d0136003863706020bfc673849080770bb417582e302f6073a01ac0070792190406484188043125c2168152803300040038b1516ee29445eb4007800e000601a801900021b941bc40198572000601a818f0042006401a819f007604bc2c5804d03ae1264027824b003200d40008785039e1fdc1b380f51d96357c175810a809f00d4000802100e6042c02684990032067c01d812f0b1620743c2836700b23cec171404d8dce008201dc021006a00940f74021806a030c01080350099008601a818f006a030c01080a90dda013c0eb803b041e00640cf80011b8627144bc837b009202f4309816714e201bc24d82df1c8e1bfa01dc03500320d9c0cf8001031e04bc2c5820f103a1fdc04b803f02150086054861900410066000801907c635dc02f401980be00d401d81d70002018c37280eb0e4606d41bd80e90c0e4b8c03781ad01fe05ac00c4063806a017c01281b503f21b9402fc035008b030c397806d036900ee01a86e70dda03ac01a8719018500d60f0803500fe1b948a58035800200d40308074806b00d4031803b00f201144e28cd500b2017c13c8abf15460f747b7405f80f200ec0318035008a1b9c08080590432270c00086e5075e1c84202839505da019c1198b4c808b01e401d803500ea016437286e70b56086441086730e8a1c848924035806a011401d4035810e002c031803b00f2000402f807525c6079c01a8069138a33543f081510be20c341d740699d8a19cc33b80850c0e123424b8e571ee603fc0608068810b2b845a78f1515f100d6000803b00ea4b8c0f3804900be0dec043800b00c601e41e98085111e09142f889210fc206b409b89a1133e05dc0b78cdb18ca031401a8aeb15a234440e88247048611a472883a480eb040401d405f810e002c031803b00f200045b4807525c6079c048899f18ca017c01a824481231c8409f830d16cd00d6042905707f200d203ac07900e9021e373803a80c700ec0518f25071a00ec37380630201016600089af010e04dc49082450a16079a01dc2b900b2000401d83e30e5a027c5cb4087800210741fe403b80b201e4000872d010e2bfc13c80b106ca085c05480490075021e3908b7100f7004415c406781ee019c0388e810579019e3038bc480b30004043872d15ce016457f807900161c845b8806701b2443c19f40598002021c03d872d00160ae45b9807916ca000402c888f0be21f844cf8c6512f6443c39c80a1172d0166000837b07a6028c40c873916520124263878f05be0162043c06110c901ee15c807b00020f4c23f846d0d1e01bc13182df03be05c203dc00107a620649a3816d08721d5414783fc80bf15b457e4021800201ec010805e80f300043c282b9015a01e4043809b0bc20242050c30d16510246000884d0882024422881050db214cc086409b8bc20004050809a80f300043c28078816b1ce4390814d165501e603c80b08143017c03d4079a29602dc050844100f20d0c056872d159a050c10b80a900022134136804900f604843c74079816e0284000872d0fc2267c6328021159a1104000884d17962dcc6eb897b07f2) (ReplayFast.packedGroup 6 0x22c009807d09aa009c3f0800f19aa00cc5dc401389aa0004174806d00d1001e26a800105d201a41ab800712be00ac0b0800105d203643f0899f18ca008c00082e901b21f844cf8c6500260fa40488dc90c6e2582011cacb1fea3724563401380020ba406c87e11342328c066899f18ca2d244fa8b0f084604dc09e804c800f000416d895e8003001c011826f00021b9401140018002002c0118343002600b412690a519ee086c3779206805b007401180070002002c04980a88047004c075837d000e004c07580230002002c0a681a08047004c140400780461b9400340238152004c061801d0002002c092815a800f078400980eb041e026c15782810f3e1c64011812f005a067c1b380071b9100b6009837d00260004005802d00ce0932016c00102f6002a011c01300371c8c07781b48003078400086e50035000615c8001005a006e00980eb06fa004c08582af00b204bc00d80eb0502000404d806b0696075c01180770341008e075819f0b16081c04d82eb006a008c08a80ed1d96270c4db863f0d0219fc07e80cd050901de009814d039d01ae009815e8037004c07581a100260164075800100360df202cc01301d606840098037850201640754007833e026c31b82af021600dc27880d680030004372801301d6001c0d0403b8c663c92003c013055e03ac3cf80010df2083c085809b000e067c1b387231b9206d401b802b025d00de31b8146800f004c075837d06f6004c107809b00d604bc31b82af01d61e7c04f80010216019c97181cf011e0b8c003851d0eea01bc67c81ad07f205fa003c0130136081c08582af041e0004075806b025e00ec03381cf0f3e023c17192e309e200d41bd8637013e111401b89b118ca028c050800707f20a7c0bf8777078e06b4091813b00de03040eb81d11d3100de01a86370f3e033405b8cab050a1f4400389c511e201dc01b80f30cf60cb41028417065101de33e809d0149001e0538007027e0d3a035c01301d6000402cc02506f901060dc82088027010403580128083010402c8012809b03c41a79341053d010600980198dca0062009c08b0e420134009800b159e01dc0a140139762135402680690e4202d457482eb01a201040098b4d0172025c340867f0196035475f8777078e02fc07285e107660314024822a81a300d406840d5808201a40df80d180e22cf2065ca6d082e27144788cd5268617043f040b9a766010205ac4d5009a02d4034409780d203544af80251679004e26a8721012e01a4026837b0c06004c00d892c816f033408c810d053d025e1ca84d5016e01a402680b90e422ba45808041169a001404b841106da23bc2e0934281731c845808097029a0eca05bc5bf009a1ac40f080b70e422e0457480cb160102de259804c80ef02d4058407188760c844af401b86f6006a00ac681082a0dda009c451036610ec11680130db6125c12d85590029013626a81e101160e541f48445009a0d5c00580b7001e1f844d0899f1352328c632896f084601c405c888f00ee32ac31b8ae10eea02ec0668a6d08b102e6026835700e2002c034802b12bd01c64af800b016e1f844d08ca3084626a44b7899f18ca003c03484450092181c0128071111e18dc07080bb078e046422c8037053a1b1400a856f0a5902de03485f1111e01b6012895e809b07845d883e902c202e40bd80b100da0d5c191895f01b20e14222802b111e18dc0268721169a449405b8a8901ee03c408e90390ac20c2c0688148817302c41ab8323020a257c01583e901b20ebc2028637000a15d44a9896b138626dc05c903d01ee21bc209900b07321c8418e410580ce257a036c3570116257c036817b01b21f842228125111e0fa403b82c881171c84045406d92be1114092806702a21f844d0800500da2bf203ecadb255601f408b40e19af2106a06acd5518ce028a067c13509dd032e00289c311de0bb4208808f01c239d40a24065813600144e18913076e0bb40ff8035080235b40328455017a1ecc1104097800a31e2027c04f025d024608b814f010701dc58740278be2009c0418ac5012227c459e83c115be101c0e9870901a901b657b806d00ee2be2049c60b0876024a022c41d0741000603480c3000207fc085809b085226c46328281055e0074054804506ce028c02ac6ed093101166fa86ed0ce6435c082400180d20abc107810b0186026c103801d0b2e01141b3819f05020ae43b8872f025a0b8c00881cf0266075c0008dc3012e071c31d863d138616444bc8ca30296032c02d828512460154067412d81360edc1b68d8f056a073a022c069008903f6225832d082e0282003c00701f9048e003812c814b001c09140018002029204bc007012d0586000836e8177001c05d40d7800e035a0aec00705e9054e0038436829f000411a414b80020d820a4c0071bc9051e00382a2828b001c2b2413f800e342a09ec007081504ee00382c68273001c28a4137800e102209ac007094500f6003803c825700041f9412180020d1208ec0070561046e00082228233001c17c4117800e360208ac0070655044600391be821f001c94f410d800e29f2082c007252d0406000930281ff00048a640fb8002297207cc001249503de003914681eb001c8ae40f3800e33ba078c007205d03b60038fea81d3001c54240e7800e2522072c0072099)) (q (ReplayFast.packedGroup 6 0x56006800100060014007800b055e12640cf858b0712054c00a9057005e26dc4dc80ad13120e2c03a401d800e00e415c40138016000c000800d05c60abc24c8013003740740ff401381520034003807b0049003e006800103ad003637680068017000c00380010035001e000828101d600740d040058002081a001c09b0003000402e86e50025000600980010dca0ae2000c001001607840098005001e003401d86e5006202a401980490056013c4d0899f1946319400380790c661cb422f8003021e19cc0104013805a02c2002c0050dca00b4002c0010c06114406d80b0800300143728013000200140078023005201e44db8cd510ca0c3400f402980261cb48864023800e001200fc0330055004e009800d00460e32009c005001e1b9402b80a88003000400240078dda03fa002c01f000e001406c800f03c20d5c0098bad02122ea44cf804d0052319420380f68027078400e8012803f00340078155000a007c009802d803a135200fc433026207ec028844c8027003c1ab8007000a48449ea8d5907c23382003c00501b2003c0068013000e2eb43f0899f18ca0784011835701ee040494687232661001e00f80068027004c00680550096010424280230b7612f404c401380a600f40034005816200dc00781e106ae00b402c85bf07d200d4040831f002617c402186371342267c4d580bb18da31945f98877017a0012026c99f18ca2684651800f15b627845728adf023602ec073813701d2013202cc0b1003e03bc43a4005869a101c0508005058900060558000800b00140574057824e000202ac4a50001014e247800080a319e4000404fa1ea0002025c3d70001011e1ad800080830374000403f879a000201ec1ed000100ee1ba8000806f041c000401380262a8201ac31f080e014c946402981062c4a011c00101ba184c50b85b902ea1214258806f236607940fb802880330ae40118000801b006437282b9005a1b94006800f006200ce1fb872d0d8d00c6007802d0dca034c054402d80020944058400f8002003c030838c804700fc054400f80461b9400780a8804f00042fc8089062e0232011c001007e257a006c0190dca00343968084803f1684000400d801a1b9400c400d8152006437281e1001e009c5288023005a00ac4d08ca3022203e407a801f001a3842016c00100a20ae2015c26b0fc1008e1868018803f007c3648022804f1bb400c40258572000406f808d086212dc2be84850a8d008e24f8af68017002c000400d817e05643f089a118da00344cf8c65130a328c01186c907722c3c58680150b1608443d7825300e9008e6328af315ee2be457f809525ba04d401e401983c2000400c80b104a203ea00cc01901621c845808b170dce461200ec2510001003600689f080330004030895e80271ca4574400f80c20002005c43b24ad001e39381870001001617e80018002001c007809b021607fc15b80190686002c11f821d079600140f08e3f055e0fe41978013003a030c3b884291b1e26c41b38c65087602841208498800b003c17181e1001e042c04d80051386000400381ff055e01546b64019801e00640c7401b8dda0d2a00cc013001e00640cf800103fe042c103809b000e1c1c06180a9043e10a415c89b713622394632813902a604dc19d88cb0036073c0e980411ba1006e00080d3000d006640e8001001e07fc08582070136001c00c81cf057609fc47884c901c61b94003801d188602a200cc0070dca001c00e90d70151004e3728006801f000400382e90031001e0f08001000e003c04d8207021607fc15b80eb055e0a043cf8013039e0aec292811f0402330c2ce81d70c6604bc37a84ea8027003c15780eb0f3e0a0400081ff0216001c0098343047e087400d8723036a012430c8141004626c46328d6d01420b8c1fc812b025206bc03781eb048e012c6a6401b801e042c0008013047e00dc10e4013801e0abc075879f01361c641408001056e07fc0858207000e1ac4009812f00ca0b8c012819f0e461c940d081b5003626dc4dc89b1137a23944c78c6510ee04dc19380a102a6009c1fc832d025622d449f802b0a3a015c0d2804906d2186422d8129059606bc2e282468057011c015877705a61f52015c8c1053e3bdc06482aa8037003c000809b056e006c1404027826e0c9c0a9834e804b1e7c01189b118ca02841fc90930341008e04d8001056e006e03986e70695004e00780eb00360a02007c07f0046004c00780010206022c5d880690df21c845028b3d15d24a341758033023e23944788cd5018e017c26487e100c62442011c0011771004e00780010206022c5d880690046004c3908a0515d200cc66a87e109aa00941d94023801e0004081808b176201a40098721140a2ba408f80c502e6257a009c0010061003e03f808b00020ba400780130046044c1d74023872a00044d0899f19aa328c0668721140a2c5c59e8b4d0232033a009c4b3000d003e00082e900d201c4003c00106ae001c04d8207021607fc15b80eb05021e7c00781cf0576149408f8cc3018a1674319812f174e004a007c357000e03ac3cf820f0502026c00082b703fe003c097804f0c6e0484339874506fd003e19180eb0f3e083c04d8001056e089400740138f3e026c00082b706ce003e3918cb1007606d2003c3e906ae000417480071762) (ReplayFast.packedGroup 3 0x1e1000e1b94000800d00060014007800b0022073c15784990186004c171801903fe0aec00b8cf9149e27144e1852112f2328c4c292dd01ea021c1d583c504920afc02d819111b6248c14e8257001205740dd86ff0e5e166c2544013801a000c002800b0002003c00380c30022073c15784991e2a104480e89c3071233e452781ff1946261429080f50ef6021c1dd828504aa150425f819f025e02a401382b88023001c37282b9000e000400880c30e5e034c0da4011800e00340238013083a00fc008804509fe055c059809e8027004c372800680270034005800300020b8c1578499002604bc00a801d0035)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h45 h52 h56 h58 h59 h64 h76 h113 h120 h122 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3180 u58 58) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,Z3925,Z909,Z909⟩,Z1538,Z2255⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3372,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),(R Z3998 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1638,Z2401⟩,⟨⟨(R u76 Z555 76),Z3591,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1272,Z4084,Z1272,Z1272⟩,(R Z1849 u116 116),(R u113 Z2573 113)⟩,⟨⟨(R u7 Z703 7),Z3789,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u76 Z1421 76),Z4157,(R u76 Z1421 76),(R u76 Z1421 76)⟩,Z2042,Z2786⟩⟩,⟨⟨⟨Z35,(R (R Z3232 u59 59) u64 64),Z35,Z35⟩,⟨Z947,Z3946,Z947,Z947⟩,Z1563,Z2304⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3417,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4033,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,Z2425⟩,⟨⟨(R u76 Z575 76),Z3637,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1321 u122 122),Z4102,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1914 6),(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨Z755,Z3859,Z755,Z755⟩,(R (R Z1476 u89 89) u125 125),Z2130,(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3294,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1000 u116 116),(R Z3962 u45 45),(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1585,Z2348⟩,⟨⟨(R u65 Z405 65),Z3489,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4050,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1742,(R Z2459 u64 64)⟩,⟨⟨(R Z627 u69 69),Z3701,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4120,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1949 70),(R u52 Z2671 52)⟩,⟨⟨(R u1 Z809 1),Z3881,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1494,Z2177,(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3320,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z3982,Z1037,Z1037⟩,Z1616,Z2371⟩,⟨⟨Z472,Z3563,Z472,Z472⟩,⟨Z1210,Z4067,Z1210,Z1210⟩,Z1778,Z2486⟩,⟨⟨(R u70 Z668 70),Z3749,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1405,(R Z4138 u45 45),Z1405,Z1405⟩,(R u71 Z1997 71),Z2753⟩,⟨⟨Z873,Z3909,Z873,Z873⟩,Z1519,Z2223,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3184 u58 58) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z3929,Z921,Z921⟩,Z1543,(R u76 Z2259 76)⟩,⟨⟨(R u71 Z308 71),Z3378,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4002,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1647 1),Z2411⟩,⟨⟨(R u76 Z561 76),Z3606,(R u76 Z561 76),(R u76 Z561 76)⟩,⟨Z1280,Z4089,Z1280,Z1280⟩,Z1853,(R u52 Z2601 52)⟩,⟨⟨(R u71 Z717 71),Z3806,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1433,Z4165,Z1433,Z1433⟩,(R Z2061 u120 120),Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3237 u59 59),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z952,Z3950,Z952,Z952⟩,Z1567,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z368,Z3425,Z368,Z368⟩,⟨(R u7 Z1124 7),Z4037,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1715,Z2431⟩,⟨⟨(R u76 Z579 76),Z3647,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1344 u59 59),Z4106,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1921 6),(R u52 Z2656 52)⟩,⟨⟨(R u76 Z772 76),Z3863,(R u76 Z772 76),(R u76 Z772 76)⟩,(R (R Z1480 u89 89) u125 125),(R Z2141 u58 58),Z2817⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3302,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1004,Z3966,Z1004,Z1004⟩,Z1590,Z2357⟩,⟨⟨Z440,Z3500,Z440,Z440⟩,⟨Z1158,(R Z4054 u45 45),Z1158,Z1158⟩,Z1751,Z2464⟩,⟨⟨(R u6 Z638 6),Z3710,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1379,Z4124,Z1379,Z1379⟩,Z1958,(R Z2721 u49 49)⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3885,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1500,(R Z2191 u59 59),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3325,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,Z3986,Z1048,Z1048⟩,Z1622,Z2377⟩,⟨⟨(R Z495 u12 12),Z3569,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R Z1215 u120 120),Z4071,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1789,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨(R u70 Z676 70),Z3758,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u76 Z1409 76),Z4142,(R u76 Z1409 76),(R u76 Z1409 76)⟩,(R u71 Z2003 71),(R u56 Z2757 56)⟩,⟨⟨Z882,Z3913,Z882,Z882⟩,Z1525,Z2228,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3204,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z3935,Z928,Z928⟩,Z1547,Z2263⟩,⟨⟨(R u71 Z312 71),Z3385,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z4006,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),Z2415⟩,⟨⟨(R u76 Z565 76),Z3614,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R Z1293 u58 58),(R Z4093 u45 45),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1883,(R u113 Z2632 113)⟩,⟨⟨(R u71 Z726 71),Z3830,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1451,(R u57 Z2078 57),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3257,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u52 Z966 52),Z3954,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1572,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3445,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),Z4041,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1721,Z2435⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3656,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R Z1348 u59 59),Z4111,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1926,(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z781,Z3873,Z781,Z781⟩,Z1485,Z2161,Z2823⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3311 u120 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1017,Z3970,Z1017,Z1017⟩,Z1601,Z2361⟩,⟨⟨(R u76 Z450 76),Z3512,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1174,Z4058,Z1174,Z1174⟩,Z1763,Z2473⟩,⟨⟨(R u6 Z647 6),Z3716,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1386,Z4129,Z1386,Z1386⟩,(R u7 Z1971 7),Z2729⟩,⟨⟨Z845,Z3897,Z845,Z845⟩,Z1510,(R Z2196 u59 59),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3333,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1056 u69 69),Z3990,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1627,Z2381⟩,⟨⟨(R u76 Z504 76),Z3575,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R u57 Z1226 57),Z4076,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1799,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨Z686,Z3763,Z686,Z686⟩,⟨(R u76 Z1413 76),Z4147,(R u76 Z1413 76),(R u76 Z1413 76)⟩,Z2016,(R u56 Z2764 56)⟩,⟨⟨Z892,Z3917,Z892,Z892⟩,Z1530,Z2235,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3209 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3940,Z935,Z935⟩,Z1553,(R u76 Z2267 76)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3410,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),Z4012,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u113 (R u65 Z1685 65) 113),Z2420⟩,⟨⟨(R u76 Z569 76),Z3619,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4097,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1895,(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨(R u71 Z732 71),Z3840,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,Z2121,(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3262 u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,Z3958,Z980,Z980⟩,Z1578,Z2342⟩,⟨⟨(R u1 Z386 1),Z3472,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1144 71),Z4046,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1731,Z2448⟩,⟨⟨Z618,Z3670,Z618,Z618⟩,⟨(R (R Z1370 u89 89) u123 123),Z4115,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1941 70),(R u56 (R u52 Z2664 52) 56)⟩,⟨⟨(R u1 Z795 1),Z3877,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R (R Z2167 u105 105) u122 122),Z2846⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3316 u120 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),Z3976,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1612 u64 64),Z2366⟩,⟨⟨(R u76 Z459 76),Z3522,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1190,Z4063,Z1190,Z1190⟩,Z1773,Z2482⟩,⟨⟨(R u6 Z653 6),Z3722,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1400 u12 12),(R Z4133 u45 45),(R Z1400 u12 12),(R Z1400 u12 12)⟩,(R u71 Z1988 71),(R u113 Z2739 113)⟩,⟨⟨Z860,Z3905,Z860,Z860⟩,Z1514,(R (R Z2219 u105 105) u123 123),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3341,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1065 6),Z3994,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1634,Z2389⟩,⟨⟨Z516,Z3581,Z516,Z516⟩,⟨(R u57 Z1234 57),Z4080,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1834,Z2541⟩,⟨⟨(R u7 Z695 7),Z3778,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u76 Z1417 76),Z4152,(R u76 Z1417 76),(R u76 Z1417 76)⟩,(R u56 Z2028 56),Z2770⟩,⟨⟨Z898,(R Z3921 u45 45),Z898,Z898⟩,Z1534,Z2251,(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3181 u58 58) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,Z3926,Z913,Z913⟩,Z1539,(R u76 Z2256 76)⟩,⟨⟨(R u71 Z301 71),Z3373,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z3999,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1639,(R Z2404 u45 45)⟩,⟨⟨(R u76 Z556 76),Z3593,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1274,Z4085,Z1274,Z1274⟩,(R Z1850 u116 116),(R u113 Z2577 113)⟩,⟨⟨(R u7 Z704 7),Z3793,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1423,Z4159,Z1423,Z1423⟩,Z2048,Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3233 u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z948,Z3947,Z948,Z948⟩,Z1564,Z2306⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3418,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4034,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1704,Z2427⟩,⟨⟨(R u76 Z576 76),Z3641,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1322,Z4103,Z1322,Z1322⟩,(R u6 Z1915 6),(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨(R Z760 u12 12),Z3860,(R Z760 u12 12),(R Z760 u12 12)⟩,(R (R Z1477 u89 89) u125 125),Z2135,(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3296,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1001 u116 116),Z3963,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1586,(R Z2351 u45 45)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3491,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1153 71),Z4051,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1744,(R Z2460 u64 64)⟩,⟨⟨(R Z628 u69 69),Z3703,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1375,Z4121,Z1375,Z1375⟩,(R u70 Z1950 70),Z2700⟩,⟨⟨(R Z814 u49 49),Z3882,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1496,Z2181,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3321,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,Z3983,Z1039,Z1039⟩,Z1617,Z2372⟩,⟨⟨Z474,Z3564,Z474,Z474⟩,⟨(R Z1212 u120 120),(R Z4068 u45 45),(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1780,Z2487⟩,⟨⟨(R u70 Z670 70),Z3754,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1406,(R Z4139 u45 45),Z1406,Z1406⟩,(R u71 Z1999 71),(R u56 Z2754 56)⟩,⟨⟨Z875,Z3910,Z875,Z875⟩,Z1520,Z2224,Z3097⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3198,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z924,Z3930,Z924,Z924⟩,Z1544,Z2260⟩,⟨⟨(R u71 Z309 71),Z3380,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z4003,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1653 1),Z2412⟩,⟨⟨(R u76 Z562 76),Z3610,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨Z1281,Z4090,Z1281,Z1281⟩,Z1858,(R u52 Z2604 52)⟩,⟨⟨(R u71 Z720 71),Z3823,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1439,Z4166,Z1439,Z1439⟩,(R u57 Z2067 57),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3245,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u52 Z955 52),Z3951,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1569,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3427,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z4038,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1716,Z2432⟩,⟨⟨Z580,Z3651,Z580,Z580⟩,⟨(R Z1345 u59 59),Z4107,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1923 6),(R u52 Z2657 52)⟩,⟨⟨Z775,Z3864,Z775,Z775⟩,Z1481,(R Z2142 u58 58),Z2819⟩⟩,⟨⟨⟨Z190,Z3303,Z190,Z190⟩,⟨Z1006,Z3967,Z1006,Z1006⟩,Z1593,Z2358⟩,⟨⟨(R Z442 u12 12),Z3501,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨Z1163,Z4055,Z1163,Z1163⟩,Z1754,Z2466⟩,⟨⟨(R u6 Z641 6),Z3712,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1380,Z4125,Z1380,Z1380⟩,(R u7 Z1965 7),(R Z2722 u49 49)⟩,⟨⟨(R u65 Z830 65),Z3886,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1502,(R Z2193 u59 59),(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3327,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z3987,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1623,Z2378⟩,⟨⟨(R Z496 u12 12),Z3570,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u57 Z1220 57),Z4072,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1794,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨(R u70 Z677 70),Z3759,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1410,Z4144,Z1410,Z1410⟩,(R u71 Z2004 71),Z2758⟩,⟨⟨Z884,Z3914,Z884,Z884⟩,Z1526,Z2229,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3205 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z3936,Z929,Z929⟩,Z1549,(R u76 Z2264 76)⟩,⟨⟨(R u71 Z313 71),Z3386,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),Z4009,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u113 (R u65 Z1676 65) 113),Z2416⟩,⟨⟨(R u76 Z566 76),Z3615,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨(R Z1294 u58 58),Z4094,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1886,(R u113 Z2633 113)⟩,⟨⟨(R u71 Z727 71),Z3833,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1452,(R u57 Z2080 57),(R Z2805 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z3258 u123 123) u125 125),Z88,Z88⟩,⟨(R u52 Z967 52),Z3955,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1573,Z2329⟩,⟨⟨(R u1 Z379 1),Z3446,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1132,Z4042,Z1132,Z1132⟩,Z1722,Z2436⟩,⟨⟨Z610,Z3661,Z610,Z610⟩,⟨Z1353,Z4112,Z1353,Z1353⟩,(R u70 Z1935 70),(R u52 Z2661 52)⟩,⟨⟨(R u76 Z784 76),Z3874,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1486,(R (R Z2164 u105 105) u122 122),Z2824⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3313,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1019,Z3973,Z1019,Z1019⟩,(R Z1609 u64 64),Z2362⟩,⟨⟨(R u76 Z451 76),Z3517,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u56 Z1178 56),Z4060,(R u56 Z1178 56),(R u56 Z1178 56)⟩,Z1768,Z2475⟩,⟨⟨(R u6 Z648 6),Z3718,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1388,Z4130,Z1388,Z1388⟩,(R u7 Z1976 7),Z2730⟩,⟨⟨Z847,Z3898,Z847,Z847⟩,Z1511,Z2201,(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3335,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z3991,Z1057,Z1057⟩,Z1628,Z2382⟩,⟨⟨(R u76 Z506 76),Z3577,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R u57 Z1229 57),Z4077,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u52 Z1819 52),(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R u7 Z688 7),Z3764,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1414,Z4148,Z1414,Z1414⟩,(R u56 Z2019 56),(R u56 Z2765 56)⟩,⟨⟨Z894,Z3918,Z894,Z894⟩,Z1531,Z2237,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3210 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z3941,Z939,Z939⟩,Z1555,(R u76 Z2268 76)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3412,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,Z4013,Z1105,Z1105⟩,Z1693,Z2421⟩,⟨⟨(R u76 Z572 76),Z3620,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4099,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1901 u69 69),(R u52 Z2649 52)⟩,⟨⟨Z735,Z3841,Z735,Z735⟩,Z1462,Z2122,(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,Z3959,Z983,Z983⟩,Z1579,Z2343⟩,⟨⟨Z391,Z3473,Z391,Z391⟩,⟨(R u71 Z1146 71),Z4047,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1733,Z2450⟩,⟨⟨Z619,Z3672,Z619,Z619⟩,⟨(R (R Z1371 u89 89) u123 123),Z4116,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1944 70),(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨(R u1 Z798 1),Z3878,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R (R Z2168 u105 105) u122 122),Z2847⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3317,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z3977,Z1032,Z1032⟩,(R Z1613 u64 64),Z2367⟩,⟨⟨(R u76 Z460 76),Z3524,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1191,Z4064,Z1191,Z1191⟩,Z1774,Z2483⟩,⟨⟨(R u70 Z661 70),Z3724,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1402,(R Z4134 u45 45),Z1402,Z1402⟩,(R u71 Z1991 71),Z2742⟩,⟨⟨Z863,Z3906,Z863,Z863⟩,Z1516,(R (R Z2220 u105 105) u123 123),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3352,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1067 6),Z3995,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1635,Z2390⟩,⟨⟨Z519,Z3582,Z519,Z519⟩,⟨(R u57 Z1235 57),(R Z4081 u45 45),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1846 u116 116),(R u52 Z2554 52)⟩,⟨⟨(R u7 Z697 7),Z3780,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u76 Z1418 76),Z4153,(R u76 Z1418 76),(R u76 Z1418 76)⟩,Z2033,Z2771⟩,⟨⟨Z900,(R Z3922 u45 45),Z900,Z900⟩,Z1535,Z2252,(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3182 u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z3927,Z916,Z916⟩,Z1540,Z2257⟩,⟨⟨(R u71 Z302 71),Z3375,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z4000,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,Z2409⟩,⟨⟨(R u76 Z557 76),Z3596,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨Z1275,Z4087,Z1275,Z1275⟩,(R Z1851 u116 116),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3803,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1428,Z4160,Z1428,Z1428⟩,Z2059,Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3234 u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z950,Z3948,Z950,Z950⟩,Z1565,Z2311⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3422,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4035,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1707,Z2429⟩,⟨⟨(R u76 Z577 76),Z3644,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1328,(R Z4104 u45 45),Z1328,Z1328⟩,(R u6 Z1918 6),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨(R Z761 u12 12),Z3861,(R Z761 u12 12),(R Z761 u12 12)⟩,(R Z1478 u125 125),(R Z2138 u58 58),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3297,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1002 u116 116),Z3964,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1587,(R Z2353 u45 45)⟩,⟨⟨Z421,Z3495,Z421,Z421⟩,⟨(R u71 Z1155 71),Z4052,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,(R Z2461 u64 64)⟩,⟨⟨Z633,Z3707,Z633,Z633⟩,⟨Z1376,Z4122,Z1376,Z1376⟩,(R u70 Z1951 70),Z2704⟩,⟨⟨(R u65 Z821 65),Z3883,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,Z2183,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3323,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z3984,Z1041,Z1041⟩,Z1618,Z2374⟩,⟨⟨Z490,Z3566,Z490,Z490⟩,⟨(R Z1213 u120 120),Z4069,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1783,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨(R u70 Z673 70),Z3756,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u76 Z1407 76),Z4140,(R u76 Z1407 76),(R u76 Z1407 76)⟩,(R u71 Z2000 71),(R u56 Z2755 56)⟩,⟨⟨Z876,Z3911,Z876,Z876⟩,Z1522,Z2225,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3199,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z3933,Z925,Z925⟩,Z1545,Z2261⟩,⟨⟨(R u71 Z310 71),Z3382,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),Z4004,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1655 1),Z2413⟩,⟨⟨(R u76 Z563 76),Z3611,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨(R Z1291 u58 58),Z4091,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R (R Z1874 u5 5) u45 45),Z2613⟩,⟨⟨(R u71 Z721 71),Z3826,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1449,Z4167,Z1449,Z1449⟩,(R u57 Z2072 57),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3246,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u52 Z958 52),Z3952,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1570,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3441,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),(R Z4039 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1718,Z2433⟩,⟨⟨Z583,Z3653,Z583,Z583⟩,⟨(R Z1346 u59 59),Z4108,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1924 6),(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨(R u76 Z777 76),Z3866,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1482,(R Z2143 u58 58),Z2820⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3306,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1009,Z3968,Z1009,Z1009⟩,Z1595,Z2359⟩,⟨⟨(R Z443 u12 12),Z3505,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨Z1168,Z4056,Z1168,Z1168⟩,Z1757,Z2469⟩,⟨⟨(R u6 Z642 6),Z3713,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1382,Z4126,Z1382,Z1382⟩,(R u7 Z1967 7),(R Z2723 u49 49)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3895,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1508,(R Z2194 u59 59),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3328,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z3988,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1625,Z2379⟩,⟨⟨(R u76 Z501 76),Z3572,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u57 Z1223 57),Z4074,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1795,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨(R u70 Z679 70),Z3760,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u76 Z1411 76),Z4145,(R u76 Z1411 76),(R u76 Z1411 76)⟩,Z2005,Z2761⟩,⟨⟨Z886,Z3915,Z886,Z886⟩,Z1528,Z2231,(R (R Z3103 u116 116) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3206 u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z3937,Z931,Z931⟩,Z1550,(R u76 Z2265 76)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3388,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z4010,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1679 65),Z2418⟩,⟨⟨(R u76 Z567 76),Z3616,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨(R Z1295 u58 58),Z4095,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1889,(R u113 Z2636 113)⟩,⟨⟨(R u71 Z729 71),Z3835,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1453,(R Z2086 u45 45),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z969 52),Z3956,(R u52 Z969 52),(R u52 Z969 52)⟩,Z1575,Z2340⟩,⟨⟨(R u1 Z382 1),Z3469,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1139 71),Z4043,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1727,Z2439⟩,⟨⟨Z613,Z3663,Z613,Z613⟩,⟨Z1356,Z4113,Z1356,Z1356⟩,(R u70 Z1938 70),(R u52 Z2662 52)⟩,⟨⟨Z789,Z3875,Z789,Z789⟩,Z1487,(R Z2165 u105 105),Z2843⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3314 u120 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z3974,Z1022,Z1022⟩,(R Z1610 u64 64),Z2363⟩,⟨⟨Z454,Z3519,Z454,Z454⟩,⟨(R u56 Z1181 56),Z4061,(R u56 Z1181 56),(R u56 Z1181 56)⟩,Z1769,Z2477⟩,⟨⟨(R u6 Z650 6),Z3719,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1390,Z4131,Z1390,Z1390⟩,(R u7 Z1977 7),Z2736⟩,⟨⟨Z854,Z3901,Z854,Z854⟩,Z1512,Z2214,(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3337,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1060 6),Z3992,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1629,Z2387⟩,⟨⟨(R u76 Z507 76),Z3578,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R u57 Z1231 57),Z4078,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1821,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R u7 Z691 7),Z3775,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u76 Z1415 76),Z4150,(R u76 Z1415 76),(R u76 Z1415 76)⟩,Z2022,(R u56 Z2767 56)⟩,⟨⟨Z895,Z3919,Z895,Z895⟩,Z1532,Z2240,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z3942,Z942,Z942⟩,Z1561,(R u76 Z2269 76)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3413,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4014,Z1110,Z1110⟩,Z1695,Z2422⟩,⟨⟨(R u76 Z573 76),Z3632,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4100,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1905,(R u52 Z2650 52)⟩,⟨⟨Z739,Z3854,Z739,Z739⟩,Z1468,Z2124,(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3291,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z998,Z3960,Z998,Z998⟩,Z1581,Z2345⟩,⟨⟨(R u65 Z396 65),Z3477,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1148 71),Z4048,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1736,(R Z2456 u64 64)⟩,⟨⟨Z622,Z3674,Z622,Z622⟩,⟨(R (R Z1372 u89 89) u123 123),Z4117,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1946 70),(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨(R u1 Z804 1),Z3879,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1492,(R Z2169 u122 122),Z2849⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3318,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z3978,Z1034,Z1034⟩,Z1614,Z2368⟩,⟨⟨(R u76 Z463 76),Z3540,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1194,Z4065,Z1194,Z1194⟩,Z1775,Z2484⟩,⟨⟨(R u70 Z664 70),Z3742,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1403,(R Z4135 u45 45),Z1403,Z1403⟩,(R u71 Z1993 71),(R u113 Z2745 113)⟩,⟨⟨Z868,Z3907,Z868,Z868⟩,Z1517,(R Z2221 u123 123),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3353,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1069 6),Z3996,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1636,Z2392⟩,⟨⟨Z526,Z3583,Z526,Z526⟩,⟨Z1269,Z4082,Z1269,Z1269⟩,Z1847,(R u52 Z2557 52)⟩,⟨⟨(R u7 Z700 7),Z3786,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1419,Z4155,Z1419,Z1419⟩,Z2038,Z2784⟩,⟨⟨Z903,Z3923,Z903,Z903⟩,Z1536,(R u76 Z2253 76),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3183 u58 58),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,Z3928,Z919,Z919⟩,Z1541,(R u76 Z2258 76)⟩,⟨⟨(R u71 Z303 71),Z3376,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4001,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1644 1),Z2410⟩,⟨⟨(R u76 Z559 76),Z3602,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨Z1277,Z4088,Z1277,Z1277⟩,Z1852,Z2594⟩,⟨⟨(R u71 Z714 71),Z3805,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1430,Z4161,Z1430,Z1430⟩,(R Z2060 u120 120),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z3949,Z951,Z951⟩,Z1566,Z2317⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3424,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z4036,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1710,Z2430⟩,⟨⟨(R u76 Z578 76),Z3645,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1339,Z4105,Z1339,Z1339⟩,(R u6 Z1920 6),(R u52 Z2655 52)⟩,⟨⟨(R u76 Z771 76),Z3862,(R u76 Z771 76),(R u76 Z771 76)⟩,(R (R Z1479 u89 89) u125 125),(R Z2140 u58 58),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3300,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1003 u116 116),Z3965,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1588,Z2356⟩,⟨⟨Z431,Z3498,Z431,Z431⟩,⟨(R u71 Z1156 71),Z4053,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1748,Z2462⟩,⟨⟨(R u6 Z635 6),Z3708,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1377,(R Z4123 u45 45),Z1377,Z1377⟩,Z1952,Z2709⟩,⟨⟨(R u65 Z824 65),Z3884,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,Z2188,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3324,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1045,Z3985,Z1045,Z1045⟩,Z1620,Z2376⟩,⟨⟨Z493,Z3568,Z493,Z493⟩,⟨(R Z1214 u120 120),Z4070,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1786,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨(R u70 Z674 70),Z3757,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1408,Z4141,Z1408,Z1408⟩,(R u71 Z2002 71),(R u56 Z2756 56)⟩,⟨⟨Z880,Z3912,Z880,Z880⟩,Z1523,Z2226,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3200,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z3934,Z926,Z926⟩,Z1546,(R u76 Z2262 76)⟩,⟨⟨(R u71 Z311 71),Z3384,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z4005,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),Z2414⟩,⟨⟨(R u76 Z564 76),Z3613,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R Z1292 u58 58),Z4092,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1880,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 Z723 71),Z3829,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1450,(R u57 Z2074 57),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3247,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u52 Z964 52),Z3953,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1571,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z376 1),Z3443,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z4040,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1720,Z2434⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3654,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1347 u59 59),Z4110,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1925 6),(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨(R u76 Z778 76),Z3868,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1483,Z2154,Z2821⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3309,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1013,Z3969,Z1013,Z1013⟩,Z1599,Z2360⟩,⟨⟨(R u76 Z448 76),Z3509,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u56 Z1172 56),Z4057,(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1760,Z2471⟩,⟨⟨(R u6 Z644 6),Z3715,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1384,Z4127,Z1384,Z1384⟩,(R u7 Z1968 7),(R Z2726 u49 49)⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3896,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1509,(R Z2195 u59 59),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3331,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1055 u69 69),Z3989,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1626,Z2380⟩,⟨⟨(R u76 Z503 76),Z3574,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u57 Z1225 57),Z4075,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1798,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨Z682,Z3762,Z682,Z682⟩,⟨Z1412,Z4146,Z1412,Z1412⟩,Z2011,Z2762⟩,⟨⟨Z889,Z3916,Z889,Z889⟩,Z1529,Z2234,(R (R Z3104 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3207 u122 122) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z3938,Z933,Z933⟩,Z1552,Z2266⟩,⟨⟨Z315,Z3390,Z315,Z315⟩,⟨(R u70 Z1102 70),Z4011,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u113 (R u65 Z1682 65) 113),Z2419⟩,⟨⟨(R u76 Z568 76),Z3618,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨Z1312,Z4096,Z1312,Z1312⟩,Z1892,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u71 Z730 71),Z3837,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1454,Z2117,(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z3957,Z972,Z972⟩,Z1576,Z2341⟩,⟨⟨(R u1 Z383 1),Z3470,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1142 71),Z4045,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1730,Z2442⟩,⟨⟨Z616,Z3665,Z616,Z616⟩,⟨Z1365,(R Z4114 u45 45),Z1365,Z1365⟩,(R u70 Z1940 70),(R u52 Z2663 52)⟩,⟨⟨Z792,Z3876,Z792,Z792⟩,Z1488,(R (R Z2166 u105 105) u122 122),Z2844⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3315 u120 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z3975,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1611 u64 64),Z2365⟩,⟨⟨Z457,Z3521,Z457,Z457⟩,⟨Z1184,Z4062,Z1184,Z1184⟩,Z1772,Z2481⟩,⟨⟨(R u6 Z651 6),Z3721,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1393,(R Z4132 u45 45),Z1393,Z1393⟩,(R u7 Z1978 7),(R u113 Z2738 113)⟩,⟨⟨Z856,Z3902,Z856,Z856⟩,Z1513,(R (R Z2217 u105 105) u123 123),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3339,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1063 6),Z3993,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1633,Z2388⟩,⟨⟨(R u76 Z510 76),Z3579,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R u57 Z1232 57),Z4079,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1829,(R u113 Z2537 113)⟩,⟨⟨(R u7 Z694 7),Z3776,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1416,Z4151,Z1416,Z1416⟩,(R u56 Z2025 56),(R u56 Z2768 56)⟩,⟨⟨Z896,Z3920,Z896,Z896⟩,Z1533,Z2250,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3231,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z3945,Z945,Z945⟩,Z1562,Z2270⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3415,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z4032,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1698,Z2424⟩,⟨⟨(R u76 Z574 76),Z3635,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4101,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1912 6),(R u52 Z2651 52)⟩,⟨⟨Z749,Z3858,Z749,Z749⟩,(R Z1475 u89 89),Z2126,(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3293,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z999 u116 116),(R Z3961 u45 45),(R Z999 u116 116),(R Z999 u116 116)⟩,Z1584,Z2346⟩,⟨⟨(R u65 Z399 65),Z3488,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1150 71),Z4049,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1741,(R Z2458 u64 64)⟩,⟨⟨Z625,Z3689,Z625,Z625⟩,⟨(R Z1373 u123 123),Z4118,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1947 70),(R u52 Z2667 52)⟩,⟨⟨(R u1 Z806 1),Z3880,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1493,Z2170,Z2850⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3319,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z3981,Z1035,Z1035⟩,Z1615,Z2369⟩,⟨⟨Z466,Z3547,Z466,Z466⟩,⟨Z1200,Z4066,Z1200,Z1200⟩,Z1777,Z2485⟩,⟨⟨(R u70 Z667 70),Z3746,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u76 Z1404 76),(R Z4137 u45 45),(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u71 Z1994 71),(R Z2750 u125 125)⟩,⟨⟨Z872,Z3908,Z872,Z872⟩,Z1518,(R (R Z2222 u105 105) u123 123),Z3052⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3355,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1073 6),(R Z3997 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1637,Z2399⟩,⟨⟨(R u76 Z554 76),Z3589,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1270,Z4083,Z1270,Z1270⟩,(R Z1848 u116 116),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u7 Z701 7),Z3787,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u76 Z1420 76),Z4156,(R u76 Z1420 76),(R u76 Z1420 76)⟩,Z2039,Z2785⟩,⟨⟨Z907,Z3924,Z907,Z907⟩,Z1537,Z2254,(R (R Z3179 u58 58) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
