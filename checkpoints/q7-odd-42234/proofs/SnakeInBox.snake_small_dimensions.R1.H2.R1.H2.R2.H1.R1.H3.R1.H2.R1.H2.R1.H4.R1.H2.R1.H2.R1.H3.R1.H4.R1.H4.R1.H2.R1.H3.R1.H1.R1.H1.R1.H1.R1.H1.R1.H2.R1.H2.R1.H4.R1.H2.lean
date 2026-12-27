import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2314718 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 69827243663423) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 1106053) (lf 55528357437477) (lf 55528357437477)) (lf 46734143692867) (lf 9298167940976811344028)) (node (node (lf 385041) (lf 3162391) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 10200743953) (lf 129204227498147) (lf 129204227498147)) (lf 128107132035269) (lf 7181459523)) (node (node (lf 14429708439) (lf 3522881) (lf 14429708439) (lf 14429708439)) (node (lf 417827) (lf 116561655005256) (lf 417827) (lf 417827)) (lf 16040730831) (lf 131407546245323)) (node (node (lf 12684894365) (lf 3506533) (lf 12684894365) (lf 12684894365)) (lf 4094124077) (lf 14430036119) (lf 1144045712696983758))) (node (node (node (lf 1089541) (lf 1153061708313116862) (lf 1089541) (lf 1089541)) (node (lf 10846892702916925472774) (lf 14362386518) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 125907840344261) (lf 140202833862875)) (node (node (lf 139273) (lf 3178785) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 15301640209) (lf 4094009381) (lf 4094009381)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 119307817394327) (lf 3457353) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819308711) (lf 136353669906516) (lf 12819308711) (lf 12819308711)) (lf 6510223433) (lf 59930565189677)) (node (node (lf 6375858207) (lf 3211631) (lf 6375858207) (lf 6375858207)) (lf 138551150198940) (lf 136903762026649) (lf 1007667))) (node (node (node (lf 1368199) (lf 3260675) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 17046741118) (lf 22542605918217) (lf 22542605918217)) (lf 56630687883331) (lf 9371950412022486253726)) (node (node (lf 10403094675) (lf 3375401) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 117657945423896) (lf 4228259887) (lf 4228259887)) (lf 6241787981) (lf 131407277777063)) (node (node (lf 1270046982769180699) (lf 3424597) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 3825541145) (lf 16913219708) (lf 3825541145) (lf 3825541145)) (lf 1761427) (lf 139104127590605)) (node (node (lf 6509830175) (lf 3252619) (lf 6509830175) (lf 6509830175)) (lf 17114325167) (lf 122610245001371) (lf 136904768684216))) (node (node (node (lf 630789) (lf 3195149) (lf 630789) (lf 630789)) (node (lf 6789194545579406164104) (lf 1785863) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489704943750) (lf 141302345474257)) (node (node (lf 117108525670547) (lf 3506485) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 126455112319016) (lf 12819226791) (lf 12819226791)) (lf 8707854109071898132676) (lf 136904835670185)) (node (node (lf 1286173) (lf 3277151) (lf 1286173) (lf 1286173)) (node (lf 94905178115550791936065562) (lf 139653412798566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 121510599237829) (lf 8523735087)) (node (node (lf 6644080675) (lf 3391869) (lf 6644080675) (lf 6644080675)) (lf 1441185969377509408) (lf 123709890977997) (lf 1711436586065690684)))) (node (node (node (node (lf 548899) (lf 1720444884832075838) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 1187973) (lf 95119098552483) (lf 95119098552483)) (lf 55531042021443) (lf 1826911)) (node (node (lf 9961593105864873607174) (lf 3375385) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 12482723857) (lf 129205167055019) (lf 129205167055019)) (lf 8560262142083443769540) (lf 59930162520133)) (node (node (lf 13745439023113) (lf 3490115) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825623061) (lf 125357748158536) (lf 3825623061) (lf 3825623061)) (lf 14966972615) (lf 130857723322570)) (node (node (lf 14832607389) (lf 3424615) (lf 14832607389) (lf 14832607389)) (lf 68723570860061) (lf 136903762043093) (lf 1144045712428351662))) (node (node (node (lf 565253) (lf 141304358969569) (lf 565253) (lf 565253)) (node (lf 11342766243) (lf 15033475168) (lf 11342766243) (lf 11342766243)) (lf 8412634141899923931268) (lf 123710025162911)) (node (node (lf 1187977) (lf 3359011) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 15704342545) (lf 11611234469) (lf 11611234469)) (lf 129206509461699) (lf 129757741613220)) (node (node (lf 119309428072601) (lf 3195211) (lf 119309428072601) (lf 119309428072601)) (node (lf 12752191654) (lf 123159664394326) (lf 12752191654) (lf 12752191654)) (lf 123709085573321) (lf 7315693645)) (node (node (lf 14966595743) (lf 3408241) (lf 14966595743) (lf 14966595743)) (lf 4228341791) (lf 136903761928345) (lf 3080313))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920688686960707141640) (lf 10200743943) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 98531217821735768159698950) (lf 53332689952801)) (node (node (lf 1269907) (lf 3506473) (lf 1269907) (lf 1269907)) (node (lf 7449468971) (lf 126454038577176) (lf 7449468971) (lf 7449468971)) (lf 7315628109) (lf 127558852591782)) (node (node (lf 120407194837147) (lf 3359063) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416524441) (lf 128657893703776) (lf 12416524441) (lf 12416524441)) (lf 1744981) (lf 1067481769849749676)) (node (node (lf 87046200935750735069642768) (lf 3449251) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228358193) (lf 53332555767885) (lf 8389615723))) (node (node (node (lf 9887797121271134814212) (lf 3326221) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 15301640199) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 44535120453641) (lf 8302034753247350751392)) (node (node (lf 954848892909928580) (lf 3440955) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1450033) (lf 139649252048936) (lf 1450033) (lf 1450033)) (lf 6376005711) (lf 1117020816129196200)) (node (node (lf 2214830101) (lf 3408225) (lf 2214830101) (lf 2214830101)) (node (lf 103916399583387) (lf 138555109113976) (lf 103916399583387) (lf 103916399583387)) (lf 188022797295686) (lf 69826438324303)) (node (node (lf 6644129827) (lf 3506557) (lf 6644129827) (lf 6644129827)) (lf 5033730115) (lf 121510733455517) (lf 1711436585126035516)))) (node (node (node (node (lf 1597573) (lf 14093884496544365527102) (lf 1597573) (lf 1597573)) (node (lf 774711505958748292) (lf 11275378728) (lf 774711505958748292) (lf 774711505958748292)) (lf 55531042086981) (lf 69825498701903)) (node (node (lf 1302663) (lf 3490073) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 14227767313) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8560262142083443769480) (lf 1603340847750594628)) (node (node (lf 10330428896601853558792) (lf 3342661) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094107685) (lf 138551887888456) (lf 4094107685) (lf 4094107685)) (lf 1712209) (lf 130857655943338)) (node (node (lf 2214846487) (lf 3359083) (lf 2214846487) (lf 2214846487)) (lf 8389107757) (lf 136903762043081) (lf 7315529777))) (node (node (node (lf 1613957) (lf 141304291852512) (lf 1613957) (lf 1613957)) (node (lf 15503532199) (lf 15436128358) (lf 15503532199) (lf 15503532199)) (lf 1630279) (lf 140202699612375)) (node (node (lf 1204243) (lf 3195173) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 16912449553) (lf 12685025453) (lf 12685025453)) (lf 1053955576194228418) (lf 61029808365607)) (node (node (lf 7969822186296669536392) (lf 3391821) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12752044182) (lf 136353804124246) (lf 12752044182) (lf 12752044182)) (lf 1008921229322158224) (lf 68726792429645)) (node (node (lf 12819095703) (lf 3506545) (lf 12819095703) (lf 12819095703)) (lf 69823216705583) (lf 9150562459341049888920) (lf 25233924152))) (node (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 12482723847) (lf 101716168335525) (lf 101716168335525)) (lf 127007486189767) (lf 12986944728738600452128)) (node (node (lf 46731190509587) (lf 3244331) (lf 46731190509587) (lf 46731190509587)) (node (lf 91277957943850287122169894) (lf 139648178307096) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14832738507) (lf 128108608659657)) (node (node (lf 102815008776339) (lf 3490135) (lf 102815008776339) (lf 102815008776339)) (node (lf 136351858360472) (lf 126459138850916) (lf 136351858360472) (lf 136351858360472)) (lf 186922681532436) (lf 7449960551)) (node (node (lf 123705863938201) (lf 3162491) (lf 123705863938201) (lf 123705863938201)) (lf 4228259873) (lf 68725987057693) (lf 8255266875))) (node (node (node (lf 1286277) (lf 3260687) (lf 1286277) (lf 1286277)) (node (lf 58827831894059) (lf 15704342535) (lf 58827831894059) (lf 58827831894059)) (lf 1477220814650114056) (lf 9445746396616225063072)) (node (node (lf 47830836371475) (lf 3277119) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288703017) (lf 14631256122) (lf 3288703017) (lf 3288703017)) (lf 7449731147) (lf 59930565173291)) (node (node (lf 6241361941) (lf 3514795) (lf 6241361941) (lf 6241361941)) (lf 855787295844155546) (lf 1540282755446259734) (lf 110621361574202983892762670)) (node (node (lf 11476983971) (lf 3408255) (lf 11476983971) (lf 11476983971)) (lf 11880144576919061954627) (lf 139103322218709) (lf 139104127525053)))) (node (node (node (node (lf 1335443) (lf 140203773386943) (lf 1335443) (lf 1335443)) (node (lf 25841275035683) (lf 13422862408) (lf 25841275035683) (lf 25841275035683)) (lf 125907571876035) (lf 12913153249393488019486)) (node (node (lf 1695903) (lf 3244315) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 1785873) (lf 7315234859) (lf 7315234859)) (lf 1486230763086635074) (lf 1603340847750348836)) (node (node (lf 101715094462613) (lf 3342663) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387141674337452052) (lf 123159530176596) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 6510223439) (lf 7315742797)) (node (node (lf 4228112411) (lf 3506539) (lf 4228112411) (lf 4228112411)) (lf 139100906021037) (lf 136904298930389) (lf 1657385143260282928))) (node (node (node (lf 319495) (lf 3195139) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 16644087928) (lf 15503581351) (lf 15503581351)) (lf 56630151028807) (lf 140202699579599)) (node (node (lf 1812127763) (lf 3211559) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 92369177608216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5167996997) (lf 1612345298024710182)) (node (node (lf 32437673631771) (lf 3244369) (lf 32437673631771) (lf 32437673631771)) (node (lf 991289) (lf 15302606948) (lf 991289) (lf 991289)) (lf 1745091) (lf 130307900350669)) (node (node (lf 1318945) (lf 3424627) (lf 1318945) (lf 1318945)) (lf 12819325087) (lf 14832853147) (lf 136904835801273))) (node (node (node (lf 368657) (lf 3211529) (lf 368657) (lf 368657)) (node (lf 128104984289445) (lf 14227767303) (lf 128104984289445) (lf 128104984289445)) (lf 127008023109831) (lf 141302345490649)) (node (node (lf 5704458261) (lf 3375413) (lf 5704458261) (lf 5704458261)) (node (lf 16040468655) (lf 117659019165736) (lf 16040468655) (lf 16040468655)) (lf 15906513101) (lf 128108608430249)) (node (node (lf 837756402579759250) (lf 3277149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638576115755) (lf 139653278580836) (lf 34638576115755) (lf 34638576115755)) (lf 14564368581) (lf 8523735143)) (node (node (lf 1335331) (lf 3277179) (lf 1335331) (lf 1335331)) (lf 3825606689) (lf 12839492374438441811996) (lf 68727732019261))) (node (node (node (lf 1679517) (lf 3178773) (lf 1679517) (lf 1679517)) (node (lf 10994736881380318609451) (lf 16912449543) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 119310502125765) (lf 6778806307)) (node (node (lf 10671562903) (lf 3408193) (lf 10671562903) (lf 10671562903)) (node (lf 97318457409680) (lf 128655343566906) (lf 97318457409680) (lf 97318457409680)) (lf 100949364644900102929465414) (lf 109411845445267746617638954)) (node (node (lf 10537361557) (lf 3375461) (lf 10537361557) (lf 10537361557)) (lf 499771) (lf 14564384919) (lf 140203773485263)) (node (node (lf 55528088969251) (lf 3539327) (lf 55528088969251) (lf 55528088969251)) (lf 13624729795) (lf 139103053717709) (lf 139104060407996))))) (node (node (node (node (node (lf 286727) (lf 69827243532351) (lf 286727) (lf 286727)) (node (lf 6778331173) (lf 139269) (lf 6778331173) (lf 6778331173)) (lf 55530236715075) (lf 9298167940976811278492)) (node (node (lf 647185) (lf 3211543) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 10201735192) (lf 129205167038635) (lf 129205167038635)) (lf 128107668906181) (lf 7181459491)) (node (node (lf 7895918115861830975622) (lf 3547567) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417811) (lf 117661166649416) (lf 417811) (lf 417811)) (lf 13893198023) (lf 131407546245291)) (node (node (lf 14832378013) (lf 3539301) (lf 14832378013) (lf 14832378013)) (lf 4094124061) (lf 122609976533143) (lf 1144045712696983726))) (node (node (node (lf 73733) (lf 140203706269886) (lf 73733) (lf 73733)) (node (lf 10847144907794660253702) (lf 1785861) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 125908377215173) (lf 123710025195679)) (node (node (lf 270353) (lf 3211553) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 15302008932) (lf 7315234853) (lf 7315234853)) (lf 120410282221763) (lf 129757943210180)) (node (node (lf 101715094462601) (lf 3490121) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819308695) (lf 138552693194836) (lf 12819308695) (lf 12819308695)) (lf 101553310987325458780586000) (lf 68726792478797)) (node (node (lf 10805829787) (lf 3285391) (lf 10805829787) (lf 10805829787)) (lf 138551150084252) (lf 136904298930377) (lf 811059))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 1187847) (lf 26940786663433) (lf 26940786663433)) (lf 56630687948871) (lf 1843297)) (node (node (lf 1220755) (lf 3408169) (lf 1220755) (lf 1220755)) (node (lf 7449485359) (lf 14630977560) (lf 7449485359) (lf 7449485359)) (lf 7315529805) (lf 128108608413863)) (node (node (lf 1270046982769172498) (lf 3473749) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 8120639529) (lf 17047437438) (lf 8120639529) (lf 8120639529)) (lf 1794243) (lf 139104127590573)) (node (node (lf 2214830105) (lf 3375481) (lf 2214830105) (lf 2214830105)) (lf 17114325151) (lf 14698504347) (lf 1153058409375531192))) (node (node (node (lf 368669) (lf 3244301) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 1785991) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1646665) (lf 141302345474209)) (node (node (lf 117108525703317) (lf 3522869) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 128654135607336) (lf 16040452263) (lf 16040452263)) (lf 1695823) (lf 1117020816129425608)) (node (node (lf 2214830107) (lf 3318163) (lf 2214830107) (lf 2214830107)) (node (lf 94905178124557991190806554) (lf 136355146301546) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 990910679573102740) (lf 69826438324327)) (node (node (lf 2886000675) (lf 3416479) (lf 2886000675) (lf 2886000675)) (lf 1441184869865881632) (lf 139103322218715) (lf 1711436586065559612)))) (node (node (node (node (lf 9518817198302440767492) (lf 1720444884831944766) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 10200743941) (lf 125905424130211) (lf 125905424130211)) (lf 46734412161093) (lf 53332690001999)) (node (node (lf 1302673) (lf 3408153) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 12483436602) (lf 129205167022243) (lf 129205167022243)) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 31337759301653) (lf 3178821) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094058533) (lf 126457259802696) (lf 4094058533) (lf 4094058533)) (lf 16040714439) (lf 130857723322538)) (node (node (lf 8117414157133615939732) (lf 3457383) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 499757) (lf 123709622509769) (lf 7449976913))) (node (node (node (lf 1122437) (lf 141304224751841) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 15301640197) (lf 127004935774371) (lf 127004935774371)) (lf 8412670170696942895236) (lf 140202833862863)) (node (node (lf 1319057) (lf 3457315) (lf 1319057) (lf 1319057)) (node (lf 12684992683) (lf 15704662122) (lf 12684992683) (lf 12684992683)) (lf 129207314800843) (lf 1062977070777794724)) (node (node (lf 6789122479188201341064) (lf 3244363) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12752191638) (lf 125358687682646) (lf 12752191638) (lf 12752191638)) (lf 123709085556937) (lf 7315693613)) (node (node (lf 10671579287) (lf 3441009) (lf 10671579287) (lf 10671579287)) (lf 8523341883) (lf 9150593986187843240136) (lf 25233924152))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724715757726105608) (lf 10201653272) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 118210990497987) (lf 53332555735073)) (node (node (lf 1220629) (lf 3522857) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 128653061865496) (lf 4228243495) (lf 4228243495)) (lf 100344827939109294114947140) (lf 1071984270166769830)) (node (node (lf 102814874558611) (lf 3408215) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622825) (lf 136354475212896) (lf 16711622825) (lf 16711622825)) (lf 51132995510293) (lf 1135037413930401964)) (node (node (lf 88521357631641) (lf 3473785) (lf 88521357631641) (lf 88521357631641)) (lf 4228358177) (lf 68725987057749) (lf 8389615675))) (node (node (node (lf 1286289) (lf 3162383) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 15301927012) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 44535120437257) (lf 9445746397716005191840)) (node (node (lf 1237015) (lf 3522875) (lf 1237015) (lf 1237015)) (node (lf 3288719401) (lf 109963645616186) (lf 3288719401) (lf 3288719401)) (lf 7449747535) (lf 1117020815994978472)) (node (node (lf 4093911069) (lf 3440993) (lf 4093911069) (lf 4093911069)) (node (lf 105015911211163) (lf 139654620758136) (lf 105015911211163) (lf 105015911211163)) (lf 1540282755446259734) (lf 69826438324271)) (node (node (lf 87650737709102135901454371) (lf 3539325) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 6644342851) (lf 139103053766861) (lf 141304224653533)))) (node (node (node (node (lf 1204359) (lf 141304358887647) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 12482723845) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 97926090784102505085681668) (lf 69825498701855)) (node (node (lf 1433735) (lf 3522841) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 14228267092) (lf 1417261) (lf 1417261)) (lf 8560262142083443753096) (lf 1603340847750594596)) (node (node (lf 10330428900450345598984) (lf 3162439) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825508373) (lf 139651399532616) (lf 3825508373) (lf 3825508373)) (lf 5436465229) (lf 1941613)) (node (node (lf 4228128799) (lf 3391851) (lf 4228128799) (lf 4228128799)) (lf 8389107741) (lf 119311441666201) (lf 202317522370640))) (node (node (node (lf 1105927) (lf 141304157634784) (lf 1105927) (lf 1105927)) (node (lf 11745419427) (lf 15704342533) (lf 11745419427) (lf 11745419427)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 1543675923) (lf 3227941) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 16912621692) (lf 12684992677) (lf 12684992677)) (lf 1053962173263995074) (lf 61029808136231)) (node (node (lf 7969822190145161576584) (lf 3440975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515577) (lf 138552827412566) (lf 1515577) (lf 1515577)) (lf 1008921229187940496) (lf 68726792429613)) (node (node (lf 14966579351) (lf 3539313) (lf 14966579351) (lf 14966579351)) (lf 69823216705567) (lf 14967087323) (lf 141303956185305))) (node (node (node (lf 7379382255801213173892) (lf 3547567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 12483354682) (lf 128104447402149) (lf 128104447402149)) (lf 127008023060679) (lf 1585320401457250336)) (node (node (lf 5704425491) (lf 3260715) (lf 5704425491) (lf 5704425491)) (node (lf 11879702699) (lf 102265856147496) (lf 11879702699) (lf 11879702699)) (lf 15906480331) (lf 128108608659625)) (node (node (lf 120407194820755) (lf 3539287) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 128658162139236) (lf 1531963) (lf 1531963)) (lf 1531274456545656852) (lf 8523735147)) (node (node (lf 725166411895472272) (lf 3187075) (lf 725166411895472272) (lf 725166411895472272)) (lf 4094107697) (lf 68725718556749) (lf 13946306041455445884986))) (node (node (node (lf 1417349) (lf 3293455) (lf 1417349) (lf 1417349)) (node (lf 58827831861283) (lf 15704580202) (lf 58827831861283) (lf 58827831861283)) (lf 1477224663142154248) (lf 6913040483)) (node (node (lf 10256524826167014998022) (lf 3309887) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3288703017) (lf 123157785346106) (lf 3288703017) (lf 3288703017)) (lf 6375989319) (lf 61030076801067)) (node (node (lf 6241624093) (lf 3539297) (lf 6241624093) (lf 6241624093)) (lf 103366643761306) (lf 1540282755446259734) (lf 140203773485287)) (node (node (lf 93469629776035) (lf 3441023) (lf 93469629776035) (lf 93469629776035)) (lf 13356277955) (lf 123709890928797) (lf 140754468831452)))) (node (node (node (node (lf 1597587) (lf 140754603065566) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 14227767301) (lf 56627600613411) (lf 56627600613411)) (lf 125907840311491) (lf 12913288357932668928030)) (node (node (lf 1695919) (lf 3277083) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 1786001) (lf 3288703013) (lf 3288703013)) (lf 1486246156383649867) (lf 130307766132933)) (node (node (lf 119307280507029) (lf 3375433) (lf 119307280507029) (lf 119307280507029)) (node (lf 1387139474911428628) (lf 125358553464916) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 53331750395977) (lf 7315742765)) (node (node (lf 6375596059) (lf 3195245) (lf 6375596059) (lf 6375596059)) (lf 139100906021021) (lf 123709622493337) (lf 202317522141232))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 16912449541) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 3422740499) (lf 3227943) (lf 3422740499) (lf 3422740499)) (node (lf 1433647) (lf 102264782405656) (lf 1433647) (lf 1433647)) (lf 6241755211) (lf 1612349146650951718)) (node (node (lf 32437539397651) (lf 3342673) (lf 32437539397651) (lf 32437539397651)) (node (lf 3825541145) (lf 15436824678) (lf 3825541145) (lf 3825541145)) (lf 1745043) (lf 130307900350637)) (node (node (lf 2214846493) (lf 3473779) (lf 2214846493) (lf 2214846493)) (lf 17114325179) (lf 121510733373595) (lf 140754200363224))) (node (node (node (lf 630801) (lf 3227913) (lf 630801) (lf 630801)) (node (lf 101716168319113) (lf 14228185172) (lf 101716168319113) (lf 101716168319113)) (lf 7896134315035445444742) (lf 141302345490641)) (node (node (lf 5704491029) (lf 3391797) (lf 5704491029) (lf 5704491029)) (node (lf 11745452199) (lf 14631108648) (lf 11745452199) (lf 11745452199)) (lf 14832738501) (lf 136904835899593)) (node (node (lf 981871590655615122) (lf 3342685) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 94902964506261946789871642) (lf 128658296356966) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 14832804037) (lf 7449927759)) (node (node (lf 2617548835) (lf 3309947) (lf 2617548835) (lf 2617548835)) (lf 1441185969646010416) (lf 12839492374438441746460) (lf 68727731888189))) (node (node (node (lf 1679533) (lf 3195157) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 16912539772) (lf 102816082665643) (lf 102816082665643)) (lf 128106595147973) (lf 7181492323)) (node (node (lf 14429659287) (lf 3440961) (lf 14429659287) (lf 14429659287)) (node (lf 97318457376912) (lf 136351925076026) (lf 97318457376912) (lf 97318457376912)) (lf 14027448523) (lf 109412288176133265261412394)) (node (node (lf 12684861595) (lf 3391845) (lf 12684861595) (lf 12684861595)) (lf 4094124077) (lf 122610110881943) (lf 140203773485231)) (node (node (lf 3020202019) (lf 57349) (lf 3020202019) (lf 3020202019)) (lf 1630403) (lf 139103053717661) (lf 1153060608667254972))))) (node (node (node (node (node (lf 286739) (lf 69826438225983) (lf 286739) (lf 286739)) (node (lf 6778363941) (lf 1187845) (lf 6778363941) (lf 6778363941)) (lf 46734412128323) (lf 9298154428528259072156)) (node (node (lf 385055) (lf 3227927) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 11274616849) (lf 102816082649251) (lf 102816082649251)) (lf 128106595131529) (lf 106993846205060452603936802)) (node (node (lf 1253401) (lf 3391811) (lf 1253401) (lf 1253401)) (node (lf 3959840803) (lf 14631370824) (lf 3959840803) (lf 3959840803)) (lf 14966972619) (lf 130307900137643)) (node (node (lf 12684861589) (lf 3359079) (lf 12684861589) (lf 12684861589)) (lf 8389107771) (lf 999917878962077846) (lf 1076488969238724782))) (node (node (node (lf 172037) (lf 141304359002361) (lf 172037) (lf 172037)) (node (lf 10847144907794593103878) (lf 1785989) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 125908377247941) (lf 123710025162959)) (node (node (lf 401425) (lf 3244321) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 15435874321) (lf 7315365933) (lf 7315365933)) (lf 129206375243971) (lf 129757943210148)) (node (node (lf 119307280507017) (lf 3539273) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416508055) (lf 139652204838996) (lf 12416508055) (lf 12416508055)) (lf 114912858317001) (lf 68726792478765)) (node (node (lf 10805829783) (lf 3342703) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 123709622395033) (lf 203417839222834))) (node (node (node (lf 1122313) (lf 3293443) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 1105937) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 98530627489893313900199942) (lf 53332690051153)) (node (node (lf 10403111059) (lf 3424553) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 123155503644696) (lf 3154468903) (lf 3154468903)) (lf 6241755205) (lf 130857454854342)) (node (node (lf 87421711769747) (lf 3490133) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639513) (lf 125359358771296) (lf 8120639513) (lf 8120639513)) (lf 1794195) (lf 1135037413930598604)) (node (node (lf 6509830173) (lf 3408249) (lf 6509830173) (lf 6509830173)) (lf 1144019321196232862) (lf 999920078253801626) (lf 1153058409375531192))) (node (node (node (lf 630813) (lf 3260685) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 15033171975) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120453701) (lf 141302345441489)) (node (node (lf 702645114753925252) (lf 3359035) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040583343) (lf 136350717116456) (lf 16040583343) (lf 16040583343)) (lf 5436465227) (lf 1117020816129425576)) (node (node (lf 1946378261) (lf 3342687) (lf 1946378261) (lf 1946378261)) (node (lf 105016045559979) (lf 138554169589866) (lf 105016045559979) (lf 105016045559979)) (lf 1761367) (lf 61030076833871)) (node (node (lf 3422871587) (lf 3441021) (lf 3422871587) (lf 3422871587)) (lf 1597507) (lf 123709890977949) (lf 14020088513050138345532)))) (node (node (node (node (lf 1204357) (lf 14093884496544365527102) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 10201636888) (lf 125905692565667) (lf 125905692565667)) (lf 55530505183301) (lf 69825498701911)) (node (node (lf 1433745) (lf 3424537) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 13422362641) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560226109437932765320) (lf 55531981545509)) (node (node (lf 18143619768329) (lf 3195205) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094058517) (lf 128656283091016) (lf 4094058517) (lf 4094058517)) (lf 16040845519) (lf 1071986469458493610)) (node (node (lf 1302559) (lf 3506535) (lf 1302559) (lf 1302559)) (lf 499741) (lf 136904298930391) (lf 7449976881))) (node (node (node (lf 1220741) (lf 141304291885304) (lf 1220741) (lf 1220741)) (node (lf 11745435815) (lf 15301910628) (lf 11745435815) (lf 11745435815)) (lf 8412670172895966150788) (lf 140202833862815)) (node (node (lf 1450129) (lf 3522851) (lf 1450129) (lf 1450129)) (node (lf 15906218155) (lf 16643981329) (lf 15906218155) (lf 15906218155)) (lf 129207314768067) (lf 1892455)) (node (node (lf 7969714099905612644488) (lf 3293515) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12349390998) (lf 126458199326806) (lf 12349390998) (lf 12349390998)) (lf 941365585509941392) (lf 8389501005)) (node (node (lf 12819095707) (lf 3457393) (lf 12819095707) (lf 12819095707)) (lf 8523341871) (lf 8265118743802991411352) (lf 25233924152))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724719606218145800) (lf 11274616839) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 127007083520195) (lf 1585320401457348688)) (node (node (lf 1677893651) (lf 3162411) (lf 1677893651) (lf 1677893651)) (node (lf 7449468967) (lf 136349643374616) (lf 7449468967) (lf 7449468967)) (lf 14027432139) (lf 130857387475110)) (node (node (lf 120407060603027) (lf 3424599) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622809) (lf 138553498501216) (lf 16711622809) (lf 16711622809)) (lf 186923151433796) (lf 1135037413527748780)) (node (node (lf 123705863954589) (lf 3506553) (lf 123705863954589) (lf 123705863954589)) (lf 4228325425) (lf 53332555767837) (lf 8523833451))) (node (node (node (lf 1417361) (lf 3211535) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 15435874311) (lf 1400875) (lf 1400875)) (lf 1477224663142154308) (lf 9445746397716005126304)) (node (node (lf 47830433718291) (lf 3162431) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719401) (lf 116560715481146) (lf 3288719401) (lf 3288719401)) (lf 5302214727) (lf 1925227)) (node (node (lf 6241394717) (lf 3473761) (lf 6241394717) (lf 6241394717)) (node (lf 104466222637226) (lf 139654889193596) (lf 104466222637226) (lf 104466222637226)) (lf 188022797295638) (lf 69826438291535)) (node (node (lf 11208532131) (lf 3359103) (lf 11208532131) (lf 11208532131)) (lf 5033746499) (lf 139103053766813) (lf 141304224653501)))) (node (node (node (node (lf 1335431) (lf 141304358887615) (lf 1335431) (lf 1335431)) (node (lf 1026915284316102788) (lf 12483338298) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 97926681079912863791333380) (lf 69825364418639)) (node (node (lf 1695879) (lf 3162395) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 14362001425) (lf 3288703019) (lf 3288703019)) (lf 1663051) (lf 1603336999258325028)) (node (node (lf 10330428900450345582600) (lf 3211591) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4093943829) (lf 117661971955796) (lf 4093943829) (lf 4093943829)) (lf 53331750412361) (lf 7315742821)) (node (node (lf 6375612447) (lf 3441003) (lf 6375612447) (lf 6375612447)) (lf 8389107757) (lf 136903762043033) (lf 202317522370608))) (node (node (node (lf 73735) (lf 3162371) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 15704563818) (lf 127005338427555) (lf 127005338427555)) (lf 56629748359235) (lf 140202699612367)) (node (node (lf 1812111379) (lf 3309861) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 17046683665) (lf 15906218149) (lf 15906218149)) (lf 1679437) (lf 1612349146651181126)) (node (node (lf 7969822190145161560200) (lf 3178833) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 466985) (lf 139652339056726) (lf 466985) (lf 466985)) (lf 1761493) (lf 110016824868412175078228012)) (node (node (lf 14966841503) (lf 3359091) (lf 14966841503) (lf 14966841503)) (lf 11732696719070832476190) (lf 122610379350219) (lf 141303956185273))) (node (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160359) (lf 13422362631) (lf 128105521160359) (lf 128105521160359)) (lf 127007486173379) (lf 1585320401323032608)) (node (node (lf 1946361877) (lf 3309867) (lf 1946361877) (lf 1946361877)) (node (lf 11879702695) (lf 109962437656616) (lf 11879702695) (lf 11879702695)) (lf 14027432133) (lf 136904835915977)) (node (node (lf 120409073901723) (lf 3178845) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638710399027) (lf 136354743648356) (lf 34638710399027) (lf 34638710399027)) (lf 1531274456545656852) (lf 7449960527)) (node (node (lf 1008894837821505680) (lf 3195259) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4094107681) (lf 68725718556701) (lf 2072701))) (node (node (node (lf 1679493) (lf 3326223) (lf 1679493) (lf 1679493)) (node (lf 10994520702001000833058) (lf 16643981319) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1477224663142137864) (lf 7181475939)) (node (node (lf 10256777031044682629126) (lf 3350935) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 401453) (lf 125356808634426) (lf 401453) (lf 401453)) (lf 7449731143) (lf 109412288176133265261609034)) (node (node (lf 85837127663781805736280084) (lf 3228003) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104466155389082) (lf 14967054551) (lf 131407411994831)) (node (node (lf 1351717) (lf 3473791) (lf 1351717) (lf 1351717)) (lf 13624713411) (lf 139103322218701) (lf 140754468831420)))) (node (node (node (node (lf 1597603) (lf 140754603065534) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 14228168788) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182403) (lf 123710025195735)) (node (node (lf 927837191354318982) (lf 3490077) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 15033171985) (lf 4094042157) (lf 4094042157)) (lf 1486246156383641666) (lf 130307766132901)) (node (node (lf 88520954929289) (lf 3408201) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387141673934684180) (lf 126458065109076) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 5436448841) (lf 68726792478821)) (node (node (lf 4228112407) (lf 3309933) (lf 4228112407) (lf 4228112407)) (lf 103916332482716) (lf 136903762026697) (lf 202317387923504))) (node (node (node (lf 1122439) (lf 3227907) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 16912523388) (lf 1384489) (lf 1384489)) (lf 47834057990211) (lf 8265145767599913156766)) (node (node (lf 10109040946669330530323) (lf 3309863) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 3288719403) (lf 109961363914776) (lf 3288719403) (lf 3288719403)) (lf 7315497035) (lf 13208364209366475784230)) (node (node (lf 32437673615379) (lf 3375445) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120639529) (lf 15705260138) (lf 8120639529) (lf 8120639529)) (lf 1794263) (lf 139104127639757)) (node (node (lf 2214846489) (lf 3506547) (lf 2214846489) (lf 2214846489)) (lf 140200551866543) (lf 14967070923) (lf 140754200363192))) (node (node (node (lf 237573) (lf 3326217) (lf 237573) (lf 237573)) (node (lf 128105521160357) (lf 14362001415) (lf 128105521160357) (lf 128105521160357)) (lf 8486430125394151096454) (lf 141302345490593)) (node (node (lf 83418980732527781374738436) (lf 3424565) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 123156577386536) (lf 12819226795) (lf 12819226795)) (lf 15906480325) (lf 136904835899561)) (node (node (lf 981886983818403986) (lf 3162463) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 94905178124558541550665770) (lf 136354877866086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14832803989) (lf 7449927727)) (node (node (lf 2885984291) (lf 3342715) (lf 2885984291) (lf 2885984291)) (lf 1441185969646010400) (lf 12839492372788570325020) (lf 68726792364093))) (node (node (node (lf 918828892453732484) (lf 3227925) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361732267) (lf 17046683655) (lf 129204361732267) (lf 129204361732267)) (lf 128107668906183) (lf 6913024067)) (node (node (lf 10671546515) (lf 3473729) (lf 10671546515) (lf 10671546515)) (node (lf 97318323159184) (lf 138550948364346) (lf 97318323159184) (lf 97318323159184)) (lf 14027448519) (lf 109412288167125515646877738)) (node (node (lf 14832345243) (lf 3424613) (lf 14832345243) (lf 14832345243)) (lf 4094124061) (lf 14967038151) (lf 140203773452495)) (node (node (lf 6778298403) (lf 1105925) (lf 6778298403) (lf 6778298403)) (lf 1663171) (lf 9298167940976811344076) (lf 2089087))))) (node (node (node (node (node (lf 548883) (lf 1720444884832075870) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 1089553) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55530505150531) (lf 9298167940976408625308)) (node (node (lf 647215) (lf 3277079) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 11275477032) (lf 129204361715875) (lf 129204361715875)) (lf 128107668971721) (lf 1876069)) (node (node (lf 18143619768341) (lf 3424579) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840787) (lf 123158724870216) (lf 3959840787) (lf 3959840787)) (lf 16040714443) (lf 131407411765419)) (node (node (lf 14832345237) (lf 3408231) (lf 14832345237) (lf 14832345237)) (lf 68723570860077) (lf 123709622509781) (lf 1144045712696787118))) (node (node (node (lf 303109) (lf 141304359002337) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 15033171973) (lf 96218610196643) (lf 96218610196643)) (lf 7822338331541218279556) (lf 140202833862871)) (node (node (lf 663569) (lf 3277089) (lf 663569) (lf 663569)) (node (lf 11879686315) (lf 15436226662) (lf 11879686315) (lf 11879686315)) (lf 129207314784459) (lf 127558718357668)) (node (node (lf 119309428007063) (lf 3162443) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819161239) (lf 14631485526) (lf 12819161239) (lf 12819161239)) (lf 123709085573325) (lf 8389501029)) (node (node (lf 12819112095) (lf 3375473) (lf 12819112095) (lf 12819112095)) (lf 4228341807) (lf 136904298930329) (lf 2039929))) (node (node (node (lf 40134926082057) (lf 3326211) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218145828) (lf 1187975) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 98531217785703672605851654) (lf 53332690051105)) (node (node (lf 1237139) (lf 3457321) (lf 1237139) (lf 1237139)) (node (lf 4228243499) (lf 125354526933016) (lf 4228243499) (lf 4228243499)) (lf 7315497029) (lf 130857454854310)) (node (node (lf 102815008792731) (lf 3539285) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279021593) (lf 126458870415456) (lf 66524279021593) (lf 66524279021593)) (lf 981902380739608722) (lf 1135037413930598572)) (node (node (lf 6509830169) (lf 3424633) (lf 6509830169) (lf 6509830169)) (lf 4228358201) (lf 1810525) (lf 8523849851))) (node (node (node (lf 630829) (lf 3293453) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 15033491552) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 40136939708425) (lf 9445746397716005191888)) (node (node (lf 954846693886673028) (lf 3391803) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8781505959783715651750) (lf 138549740404776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436465223) (lf 1049465172316979368)) (node (node (lf 6241361947) (lf 3375457) (lf 6241361947) (lf 6241361947)) (node (lf 105016045559963) (lf 139653681234026) (lf 105016045559963) (lf 105016045559963)) (lf 52232641372183) (lf 61030076833839)) (node (node (lf 3422904355) (lf 3473789) (lf 3422904355) (lf 3422904355)) (lf 4765294659) (lf 139103053766869) (lf 14020088513050138345532)))) (node (node (node (node (lf 1335429) (lf 1720444884026638398) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 11274616837) (lf 125905692598437) (lf 125905692598437)) (lf 55531042054213) (lf 53332690001951)) (node (node (lf 1695889) (lf 3473689) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 13422960712) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262138234951729288) (lf 59930162274341)) (node (node (lf 10330428900450345598996) (lf 3227973) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3422855189) (lf 136352864600136) (lf 3422855189) (lf 3422855189)) (lf 8781650092566125297862) (lf 129758144315562)) (node (node (lf 2214846491) (lf 3539303) (lf 2214846491) (lf 2214846491)) (lf 1024061) (lf 123709622509721) (lf 7449747505))) (node (node (node (lf 1351813) (lf 141304291885280) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 15435874309) (lf 127005338443943) (lf 127005338443943)) (lf 8412670172896167501956) (lf 122610245099727)) (node (node (lf 1712273) (lf 3178789) (lf 1712273) (lf 1712273)) (node (lf 11879686309) (lf 16644186232) (lf 11879686309) (lf 11879686309)) (lf 981897982156300482) (lf 61029808365639)) (node (node (lf 7969822190145161576596) (lf 3342667) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104465954029718) (lf 128657222615126) (lf 104465954029718) (lf 104465954029718)) (lf 1008921229322190992) (lf 8389500973)) (node (node (lf 14966579355) (lf 3482023) (lf 14966579355) (lf 14966579355)) (lf 8523341855) (lf 9150593986187843240088) (lf 25233924152))) (node (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724719606218129416) (lf 11275395112) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 118211393167559) (lf 1585320401457348640)) (node (node (lf 46730922074131) (lf 3195179) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 138548666662936) (lf 7449600047) (lf 7449600047)) (lf 13758980293) (lf 136904835916005)) (node (node (lf 120409073885339) (lf 3473751) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614182553) (lf 139653010145376) (lf 136901614182553) (lf 136901614182553)) (lf 186923151433748) (lf 1957999)) (node (node (lf 123705863954585) (lf 3539321) (lf 123705863954585) (lf 123705863954585)) (lf 4228325409) (lf 68725987057741) (lf 8523833403))) (node (node (node (lf 1679505) (lf 3244303) (lf 1679505) (lf 1679505)) (node (lf 58827831877675) (lf 15436144742) (lf 58827831877675) (lf 58827831877675)) (lf 12101424440460528091144) (lf 9445746397715736690848)) (node (node (lf 47830836387863) (lf 3244351) (lf 47830836387863) (lf 47830836387863)) (node (lf 401455) (lf 117660227125306) (lf 401455) (lf 401455)) (lf 6375989323) (lf 61030211084331)) (node (node (lf 4093878293) (lf 3490145) (lf 4093878293) (lf 4093878293)) (lf 104466222637210) (lf 188022327394326) (lf 69826438291503)) (node (node (lf 11476967587) (lf 3383707) (lf 11476967587) (lf 11476967587)) (lf 6644359235) (lf 123709890928845) (lf 141304224522429)))) (node (node (node (node (lf 1597575) (lf 141304358756543) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 13422362629) (lf 1368103) (lf 1368103)) (lf 117111478853827) (lf 69825364418591)) (node (node (lf 1433759) (lf 3195163) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 14362484822) (lf 3020251173) (lf 3020251173)) (lf 43435877294147) (lf 13134568224772871192612)) (node (node (lf 88520954929301) (lf 3227975) (lf 88520954929301) (lf 88520954929301)) (node (lf 1387141674337452068) (lf 14631469140) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 5436465225) (lf 8389501035)) (node (node (lf 2080595991) (lf 3457387) (lf 2080595991) (lf 2080595991)) (lf 8389107741) (lf 123709622493385) (lf 1657385143260282928))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 16643981317) (lf 15503515811) (lf 15503515811)) (lf 47834058006599) (lf 140202699612319)) (node (node (lf 3422724115) (lf 3162407) (lf 3422724115) (lf 3422724115)) (node (lf 15906349229) (lf 17046839422) (lf 15906349229) (lf 15906349229)) (lf 5436448843) (lf 1612349146651181094)) (node (node (lf 1269787) (lf 3211601) (lf 1269787) (lf 1269787)) (node (lf 466969) (lf 15034171488) (lf 466969) (lf 466969)) (lf 1794261) (lf 139104127639781)) (node (node (lf 8191210140627843104918) (lf 3391859) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819325103) (lf 14832853195) (lf 141303956054201))) (node (node (node (lf 237585) (lf 3178761) (lf 237585) (lf 237585)) (node (lf 128104447402121) (lf 13422878792) (lf 128104447402121) (lf 128104447402121)) (lf 127008023044291) (lf 141302345490653)) (node (node (lf 46731190542357) (lf 3440943) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 116559507521576) (lf 12819243183) (lf 12819243183)) (lf 14832771277) (lf 136904835915945)) (node (node (lf 120409073868947) (lf 3195229) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064487979) (lf 138553766936676) (lf 33539064487979) (lf 33539064487979)) (lf 14832836821) (lf 7449960495)) (node (node (lf 1008894837821472912) (lf 3219847) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4094042145) (lf 12839366271999003951132) (lf 68727732019293))) (node (node (node (lf 1417373) (lf 3522835) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 16644104312) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 114912455614661) (lf 6778806339)) (node (node (lf 10268893331) (lf 3375425) (lf 10268893331) (lf 10268893331)) (node (lf 401449) (lf 126456320278586) (lf 401449) (lf 401449)) (lf 7449862223) (lf 109412288176133265261609002)) (node (node (lf 10805813403) (lf 3309923) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 14564384967) (lf 131407411994799)) (node (node (lf 2751766563) (lf 3506559) (lf 2751766563) (lf 2751766563)) (lf 1614019) (lf 139103322218653) (lf 140754468700348)))) (node (node (node (node (lf 873787397950718084) (lf 140754602934462) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 14362001413) (lf 56628003266595) (lf 56628003266595)) (lf 117111747322053) (lf 123710025195727)) (node (node (lf 1187857) (lf 3522845) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 15033573472) (lf 7315267629) (lf 7315267629)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 101715631349911) (lf 3424585) (lf 101715631349911) (lf 101715631349911)) (node (lf 1387141674337337364) (lf 128657088397396) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 6510223437) (lf 59930565189709)) (node (node (lf 6375596055) (lf 3342701) (lf 6375596055) (lf 6375596055)) (lf 138551150198956) (lf 119311307448473) (lf 1007715))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 17046683653) (lf 26940786663461) (lf 26940786663461)) (lf 56630151012419) (lf 9371954918370892693662)) (node (node (lf 10134659219) (lf 3326247) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 116558433779736) (lf 3288719399) (lf 3288719399)) (lf 5436448837) (lf 131407277777095)) (node (node (lf 1270031589472165906) (lf 3391829) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 8120639513) (lf 16644784248) (lf 8120639513) (lf 8120639513)) (lf 1761475) (lf 139104127639725)) (node (node (lf 53328528793625) (lf 3539315) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866527) (lf 14967070875) (lf 140754200232120))) (node (node (node (lf 368645) (lf 3178765) (lf 368645) (lf 368645)) (node (lf 128104447385737) (lf 14362402902) (lf 128104447385737) (lf 128104447385737)) (lf 8486466154191170060422) (lf 141302345474265)) (node (node (lf 86321931657363) (lf 3473717) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 125355600674856) (lf 16040452267) (lf 16040452267)) (lf 15906611405) (lf 128108474212521)) (node (node (lf 981886983952621714) (lf 3211615) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124558541550665754) (lf 138553901154406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14295802005) (lf 8523735119)) (node (node (lf 3422855203) (lf 3375485) (lf 3422855203) (lf 3422855203)) (lf 1441185969645944864) (lf 123709890978005) (lf 1711436586065690716))) (node (node (node (lf 253969) (lf 3277077) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 17046757502) (lf 102815948431523) (lf 102815948431523)) (lf 119311039013061) (lf 6913024035)) (node (node (lf 14429642899) (lf 3506497) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 139650460008506) (lf 483379) (lf 483379)) (lf 14966989007) (lf 109412288176132714901618730)) (node (node (lf 10805813397) (lf 3457381) (lf 10805813397) (lf 10805813397)) (lf 8389107771) (lf 14967038103) (lf 140203773452463)) (node (node (lf 3020234789) (lf 1089543) (lf 3020234789) (lf 3020234789)) (lf 1613893) (lf 8265136760400524181660) (lf 69827243663455))))))
set_option maxRecDepth 524288 in
private def p2314718 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x332627588069907009c01186e11905331e4f188da998b27ec4034cc393c625ea660c971112132fe313881e997b114c2c24cbb93de23da65cc84d138d22564e98894996f271c65ac9c911f532ce29e8a22996323ec657c84d138e1eaa656c80b09ee2022655c5c719530ddc3fb489793ae225a653c72717fd327e64f88d8994b1eb4622880a994715a427a880699431d7c4034c9f90aa27b44054c9d8696326e1228a0e99330d2c1954c979096236c18f4c91804e00941c7831f11b2236c64888dc992b231c1ed884f11f9324e01480250aa1324642a884b109a27b447c89e510120f6c3c687e0940728140108a02991f10ec1188a2e991b2f6c35b4c8b8aa2286a644c029004a1eb44e2884b127e154451185371435321e42788c6990b1d0c03e4c838496283a640c5cb0aa931fe4e28c7d93c6278263dcc4311b131e62c487c098ef16243df4c7584620cb2639c759101131c62c887ba98df247423a4c6d9096261a616cc2d118d31ae607831698d30d2c19648e390a6238a632cc65127d319e42a89ed101131964258c63938a1eb2630c7af138a278c46d831a98bf21444a24c5d8a4211d448e884b12f61a5262dc55118b325fc4d7894298af0c6c62ac94518a725c44704c51923a313e4f1893e989b1a54625cbd111bd31263ac87b1188f2024622c9c3188727bc4f64c418d6a30fe60189c2987b2f843d74c3b938e27244d54c3988721ad261bc6730d2930d64908c2d935e272a5dbc829105628fc3e38a3a94071fdc1b987f50bee137c5db49fb985a27b2000ca03000227ec044822510de30ce4e088ba98630d74472c85511c930be50289fd07720edc04e4c2d90aa30ae4e187ae98530bfc613c027004a0c6a612c4230925308e60e88c89843022460a886c983f1b3c3dd4c1d90a2248a60dc7370fe930662ce87ba982f110c2b484f70d69305641d8897027d304e4a689c913e5304622986c8922f270448b4c0f8f5e2f7e5ef88da981b00a4011847109ce11d2605c6d50d911d96221867b0eca1ad2604c89b11a7268c4694c0785fe0e1418b4c0591b2300e4f789849803103c34a4bff8ce61a4a5f4c4d117d12ff615e827497f70fa425c8499082a2fe649389d31215137635386a509ba109a5f6c50b17d92fde3bf850b01392fd6145871097e719d438a86f697e308ac36b86c897df277c4c8c9ef13212fb6172809c9793134c5dbc2ad00f909ee5db8b490f9a2d3c5e4827b17d70eec4114be7842e07ca5e4cb370b7e2edc5a487cd169e299c54f8b3717920ef45148bbb17cb0a141ba4bbd8ea22d1a5c9c33106520d34081427b976e2d243e68b4f04f62cdc40c8a67153e2f2416f8b858b7e0dd213dcbe5176e2d243e68b4f0f922d3459b8a9f14ce09ec40a8be70a0e17141b387f684f71d3c5f28bb716921f345a787c9169a2cdc3cf8a9f14ce28a454e827b09c614dc3be850716322d1c2e28bbb0a7a053c40f8b29104a2d2c5c289c310aa261435a8441177a1fe41b6826d055a2e4c03e874116892ef61bb836917792fa626987f284f72edc5a487cd169e1f245a6881f104a2d2c5f483390fda09ec54f8a29073601f43a78be5166e1e7c5338beb06ea17145dd826d092a133c0f787ad0d52270c5a288550e2a264437c4beb976e2d241bb874f0f9a2d3c59b8a9f14ce28a41b48155013a1dfc5a38bbd17752fa659b8a9f14ce0db41b782df17d109ee5db8b490f922d3459b8a9f14ce0e641b6836f04f62fa60aa809c97cf0efc1de809c97cb2edc5a487c9169a2cdc2f58a9f145217b403e839917ca16e41b74b938e2a270c4e289c710aa212c426899112f626ac37c86910f2612dc24c840f17252f965db8b490f9a0eec5a74be393561e525f0c97b17bf278c4e24bdd8f562d2a5edc9af13152df65be800a97b30eec1b74bd783ea1aa25eac3bf0c76208a5dbcbb70516299c5148bbb166d2f4e218850e97a3213c4bf4bcf881e15325e6cac50b522c1a5e5cbc712912f2631b863501392f1e42a893c97871aa435186dd04212e86005820517412eee2a28543003d2ee62f5807c976f299c54f8bbb169e2f0c5db871117722cdc255809d178b0ef41ba4bc397762d3c5dc83bf06e92f061cd8b8697772ee454f8a290f8e2d345e083730f8e2d341cd8bba97831c3c5c3839b06e52ee654f8a6714522ee40bd8b3702aa2efc5db8b4f0f8e2eec5a68b870e1d2efe3858711056e134c03e4bb9977228a45338a9f06da06b45df870b0e22134c5e0801f166e053c255807d013a0ad417081f2978312b459b4bbf835a2a7c5338a2905ca02743bc8507169e1c3c3e38b4d166e053c5c34bbd8f421e7c19c87ab1386271442a884b130a236c35b8317042e07d40f94bbb953e28a43e38b4d166e0e64253807c9773055c59b4bb78ef61de404e4bb593ae228a5d9c86d176301a441d8860975f1d4435b4bad906e034c5d5c83500152ea6256870e974f034c5d2c0db1747002c5d0c069106a2e7e4e9885e973b209440d4b8f971e21aa5cdc82510392e664a48b9790aa2e564e187a89727148c5c8c927171f274c49a4b8d886215a25c5c9850d692e261dd836c970f1cfc39e807c970b1ea45a54b838e4e2e061c787e096ff103c5834b7d811220e44eb886c96f721b40444b798fbe2dde42689e496eb26d44f789c296e70fd43844b71869204ca5b7c2310d91) (ReplayFast.packedGroup 6 0x20361d5880c924f274c49343a187ea133c216439f874201dc1cf4d61846209a26afc4d909aa1a8a6aecbe9095d356e26d84269ab3136c2164d578676011c08a4bb98bda2ee26aac4510d89346e68d88da9aa70ce43d64d5197c21ea26a7c2290659353650d8029004a352e2a8893f1a93212c6a3c9c50f5135164058d3f93e6345665c87a8924326bc4904c47988e1ea2684c9cb0f5133be312844f0b09324638986a2991f08dc1964c73989e2712632ca1b18ca324a62ec2b300f9231e0008a0b146e31cc19988c71a112ede4288980918f28dc4638bb7144e31cc3cf8029004e008c19a8a0f191e1b743708a2b18ba285a647c0eb146e231c6398333066a283c5db8a270002282c68a8a1f0f8216a46778c91142e28fc49e860d10aa25242b48c8f065934ce10b82489a5b1d646594c8b869a1efa639ca37118e1e843cf8029004e0094639831b11b6237c425884f118625fc34a8a2b0dba34b45074c73918e1e8451b8001141600a4013802518e60c6c4708851128a1f042d08c8a99df00a40128001141628dc2d08a1b0aa224fc425891d0b2a287c2d38a270b52285c0118825147634cc290856708dd31ce69f8a36918f28dc4638c730002282c6778d229a87350435c4cef8052008c6774d2f90aa33464a4856898e7231c51b8cd1066a283c36e86d70dc228ac5178a1719fe25ec4be884b109a26a44f28b83147620944158a3f144e1d64290879b079a31ca68ecd170fbd334619980011416345450f87c10b4216a42d38c911436285c513893f109625a46688a3b104a28fc2908d2f0c1a0f3c3294cd1871e334268bcc4313bd34560008a0b0b2a1f02633c75918cd231e51b88c70002282c1a68d098052008c3df8cef8b52169c6488a17144e24fc425891d1a2932462d08cee99031c4c3cc48c7946e03ac68b8d3f118e289c4158829147628fc68c8c90918f00045058027004a231c2d085a91436285c6498d1d1a1225144258a3b10a225a441288e1147e0c7c2908d2f0c1a0f2c32948c79a7e320450d8d09147620943e088c7147d320e42a89ed19cd231e075802700460cac19683a5042e31cc6418a0f142e231c1254d1b93c6230a68bca370002282c0758027004a287c2ca8d3f0a6a286c68b8a271056346c6494d178a6a286c68e884b123a00a401187c11a86345a68ec029004a3472684c38f0b9634226a1cc831a83085c1964d09804e00946844d3f80020d345054d3d8c1a339c69dcc130ad134e64e4894c9a6f2f2c2b44d3593de2522699c5a10b52286c50b8c930b9634c6290894119a61932697c5a10b4e286c5138c93178e339a696c027004634ae17b824e9913300c4bc4c838db61b546448c829a2306e40994c89945e34445154c738dba1b5c5158a2f19fe342c6394001800228dc1a28c889a5321c44d188f09a4f085c35d4d078a2219b25dacbb512ad332633d8cb388761ad2644c001191228da640c537144525862748cc892bb274c4ae49238052008c68a48758052009464048498112212443a484390e2210c4b08618800332cc0778923066e341c3d08027004a008c18d800111b6238442588511116251408a8c93143616640e38a269a0f1e84013802500460cdc18d88db1096222c08a81c71a4d33960f68bba99b30f843c7865292470cdc4914c9d870a0d7a64dc5210ca530366858806940726144f7891a924703ac65980ef1936000401380251246071c51385991436324c4a18945109e21444bf88e1063e0c6c1bb838f06f21e8c51d8a13140a00a4013802114061fd43fb817d0e26137c03e86970e8628aa491c029004a008c08a888b109624fc66c8d2906ee28ec3fb85c70aaa341c50d40018002071c51381b90052009c01280230f7e33941a58a17141e0bdc12788c31192212c42888db127e248c18f8475071e144451d86710b8e17c42aa8a1a918f00a401188c11192215442889ed1246202c2b384708003008c0128115111e213c49088c70052009c3df8ce50696285c5078c0d08e2092c12782eb0876000264dcc9d144e20ac4148a3b147e34ac013802500460e3c18f8c9111b60e941e8884b11860cac198834b042e326a695c82b147634a61c78cd8993b071c0118025022a223c42788c7111a21344b5888910aa27b40138cd9071e28ec4128a3f0c1a202c3298807074a0eb41e485190eb20cac0008c9c9a4f2edc5134d25945e33fc5154d2386661efa66accd50aa9348649f89e312d1347e4258d1d927e154268dca3b128a0e3c42888e1063d34661d2832a9a2f285c68ac52108e932ce6598a1e9a2714d450f4d1199c633fa687c15706e9232e42988ca9a1b1db440348c593922312685cc4312f1342618f8cfb0fc532d665a88c49a0f179c5114d058eb218344074d0398b63002680c611101d33fe0148027186d33f621186a299f72ddc46e4cd18b9633446494cf996ee250267bc2ef184133d63ac8cf38ce61ad2678c6730d7133be6498a1a99db19cc3ac86b699d710ec2b44ce984621b1a673c60d10153396014802700461efc3dd834b0daa1b6c5078a2f14560bdc339824f0d2a338e66188c299c318e466fc77d1035337622986c499b7310c4b34cd9804e00940118115063e331c4454cd785c2027266ac9410caa334e426896a99a325143f1885113d12f1e5e389ec999f10c435a4ccd998e23e2665c6110ca6)) (q (ReplayFast.packedGroup 6 0x2a6a711c08b00d60326064815a9c2f12445474dfd8116291c06381029bef01ac50480c301d1378642a89490ad9375e0478dd39aca1c226c1ca87181b0bdc3ca484f815e02ac41485a30cda2a3c2e38bce909b0f4c4268a9f0b4e166454180d91525213655b8aab0f9a20ec427483790762aac41b8ab70f9a213454f884f8c1a3032426c84d0f6620ec55586750d0e01bc03685a30b322a3c549840f180225fc42789430a9a1d246bfc5c70fe5213641b8ab715561f343d9883b0cea02bc0558ab30e3a1a4c4bc897b12fa2154425884d13da26a44f28df7153e1d4c40387df0c12171c336483790762aac33a883715661f2438e869312fa21344f28d7f151e16742d18de1152535fe5558675107620dc559871d0d2625fc42789430f6602bc0558d831526103c2a685c70b9635fc54f4db18c4219b26c1c7b3155619d441d8ab30e3a1a4c4be884d13ca25ec42589a912d21f242d0859915062a7c6e98dd70fbe173c70b483790762aac33a883712fe213c4a187b30d0e01bc03687490fe6171c6c18a9f0b4616645478bcf1525360e3d9806d0d0e01bc3a487f30c8636c42e3897f109e250c3d9808f011a01bc03585490a9a17fc2078a8f0daa1e14681c5b310350f4e41d8aab0cea1a1c037806d1a0616742d18a93153e0f4c3d98dfc87a7340c2d48a831556360c711882515661c741e94e239a06167454985a3153e20ec55586750d0e01bc0368dfd8e2a1a4c4bf884f1286153c2e385cb1bfa2aca710c0ad0152387e1a58d609b07340c2d18a9f0b3a2a4c5558ab70f9a18346c18daf8ea6201a6c1c0af015227b44f98855109a24f44a68d829a07340c5474c0d8cea1c543a98c0d0d25340e555883b1a062a4c2cc8a9f0cea1a1c037806d0e921c54349897912f6215442589ed135237dc55587150b422a0c1e988251b5e1fca6fbcab70f9a37da70ec6090e9e206a681c675081e340a70dcd511801386633a87a9138a212c4bd88378e2a1a4a34bc3770ff10f4e555867510761a5c54f8ab30f921a4c4bd897d109621344458969135227946eb87df02e6172c2e78a930b3a2a3c5218a05013e14846f7879305860a743aa806910be20dc43581c707a60224087819f0ca5385e5558a43140a027c2908def0f260b0c14e874f0eaa1d4c0348ab710be20dc40d886b0c1202240df86529c2b02b405483331ac1384e6a886929c231ec45f0869296eb1e945ba87ae9c1f08dc3664e0d846e1b22705c5e30fed38260e38c9a9c0b381441d8aab1c0f19d43494e058e2a2aaa701c54f15253806607831e9bff36342078c5a920327e41ee885390a624026fec7490fe537e63b186b49beb18344034dd58b9637d42a746978b4616645478a93081e316c34b483b955620ec42589871a922abc6fc8dd49beb33e43f34dd58cea07d46fa8dd49bf70bdc1264df99a922abc101834b150d37de38a87530f26201c290860d151e164454b4df5815a02a4130826b042e1b5c5d78aa696ef2ddc4be4df3953e37c629087929bdf14843ce4da7815a02a46d34d499a9220ea6f6c43b0d7137ae05680a9046209826f4c7630d6d379e17b83e29bcb1adc553423f847e0f6a6f1c40d0d21378654f85cb0fbd377e38985c70ff1377629e8a9a9bb71c4c3fc471f8cea1c7c20886909bb31f246ebc71d0fc120ee41d8dd584062a1a6e9c5d10fbd370641287f290a31fcc559483b83ea02b4054883b154e214455786d71b8137462c88589151e103c549485192f62aac4288dcd8cea224638a869090a320ec553897b03ea2aac33a8a43140a02b4054809f0d1e08c413282610db20ccc1a48a8f0f622a0c6c6840d0806270c4e389cd03fa08145498855109a21444a488fb112214d454b8dcd1b9e01a442f8837106a002c066856f08ce04426e7c1c301aa043a6e6ca43140a027c07580ed001620d441b885f00d2070c1c683dd1b970e941984dc9801622e46e3c9d7107137160e383e29b8707145d9cbb301112e7e0348b9f116d370611882649b7f0a8414d83e290772aac33a87150ea220ea6deca0308d920ee4bd81f50d2222ec55787a91386271c42a884d130a26ac35b879503b60a6c41d4dbb819e044245dc8bb151e103c54985890b322a5c54f8b8b887614843c989a713de2e2a45dc0ad01521b846d3483b847a24fc46d8a43140a02b4054809f0f52270c4e38855109a26144d586b70d6a1e4c3ca821707ce12fc2328261066622ec41d883910c22434005806908260c0c0688db9863205cc2a748bb857e290c45c8220907f0224437883f117608826dbc6ff0dee12f424c4db5953636ce29b8a929b632a4c6d7c5e7153536b606a83189b5703642a84b97972e26126d4c1c70ca5369e1a5826a9b4b178c54d4da38672368617f8379062d367e38a8d8c9b3b08c41984d9b90be01a26ccc2031801365e1c783391b2b32bc3f14b7996f2271a6c9c5a91506364606c854e9b1f1b641a38a869b1b103c3484d8b9aa21a426c4c33f0f59361e1818baa9b0b316c3484d838ad2154421883ff091935fe6bf866c9b032adc6bfc62115352eae41b8baa9afb1ea46bdc0d91aef35dc4e64d7993d235de62f854e995f32bc4f24d75871e1f8a6b9c0d9063135c63488b7912f935be3e487170fbe35b66a489e09ad712345474d69881e1a446b3cc590a9935961fe8d5d0b6e1fca6b1cc4b0d25) (q (ReplayFast.packedGroup 6 0x291c2e38f271566179c39b8a930d461a941ff854d127a27bc4a48f290ee62adc3068569086233943644f2999ca1b1a793cd83153601ac03787d51d413b6e2ce8eda9e4b3c646ba4d839c4a094454d8d83156e178c55987c70bbe2a4c42785c71e46197c3e08d7513ca27244a08d911c593c8e3e380af015619bc2d38a831b223c864a089c91e3f27946ba4f1d8e4e103c78dc7df1e3333e42a64ea7939225026c1c8291e09213e54d85c70d9e1b545518a8f109e2acc3938d83153e177c5498e41881e15344a08943139226bc4f2897f0d22385e3cf87de9b07213c0378a9b00d6190c750484f8daa2a3c3678aa304a23c5454d8e250b8e178c2f38a9f1526103c2a6893f13c625a42ab884d904a3c122abcab70c1a392a128ca9b0b8e2aac12886cf0daa2a8c54786750e2a155c2f38d69152520de62c86908aaf1c5433a8ab30f922a6c2e387df13ca27244be8691081e36ca128c2510f762aac128855715661c5c3e48f151536171c41b8a930bbe2a7c3e08333109a3a9c545837f0fca27844f188f91c420d345438a8305ee3712426ca9f15661c5c3e48ab70c1a34746d74837955609442ab8ab30e2e01bc3e4806b0b8e152430387df1052279c55b89af0ea626b47108d828aaf3c5454d80af0152171c2f18a9f0f76209455b87530f9a183440389f313da27244f7894d12ce15a472584311c2d094678a88371c8201ac03782510cbe155c30342519c822aac712806d00de1ef43a5884d10362acc712806d00d628240378f191526181c2d1884f15461a8c3528427003a0fcc10882510d91213e7028c59109d3c662e385610d462a8c7528b771c093c5e4e4897c909b01bc0368e410e963c54046806b011e1e1c3628f170c0e15844264f179e2a1594523808f0b46116c1f9884d8d4621345514e419e2a2a6c41b85e3153e2aac046808f1c82209455b87870c1a1d4c3e686c5100e10c469d4e499a7215a2720c5c71c4a3c5454d85e3153e179c54988371c822a8c3de83330aca02340478e490fea1c4c78b8a830b5a03646c9894512e2238478c86a708f21b2436287870642207a78cca9b1412291c0fa831b05fe2a2c5dd85b903de0dca78bc06d1412291c04785a9069e2a3c54382f71bde26ac4e489410a9a0ffc3538211003a07b422d86c89c930ccc54d85e71526171c1bb87f10d461a941ff81f50a9a25144b888e11c920c7a720caab10760f4c38a80d9150616a47208a8e906f1b3c41b8aa29e2b2a6c29e8a969e270c8c3df488d93922232785cf0b13e93c4617b83e09e1f1f1c3938cf51d161f7a48fc9c9123d3c360b5864e9e172f6c35a4f098f9a2022301ce250c06207a783c7510d693c163b9881a9e0719cc3938d8c9e031c4c77fc74f0e153bf620785549df7103c5514ef9818a0dba77bc6b51deb1d445554ef38a423bc60e386549ddf15a435a8eed97b6253a775c0af0152291c04784910926105c2304ee99da623f2773c33307ba0f6c0e382f715060d3c5434e3f8e9e38fa772ce47100d3b8e0758ee1825a2a0a76fc3a506513b7636786c69db71b6c6124ed99d6e2a9a71ec3a5075638f276bce270f61309605780a918493b563cd8ed3935e26b2768c82b0cdd3b3e21d8ecd8a4211b26b2c06d00d6023c41287f5103e0e741b28d650e1d3b2e046808f0fd61cdc60f87849d9304d45414ec78f5231ce639854c9d8b11ac1274ec39d2215a2760c6d30d4d314e4a28c5306313afe1d588089d7b206c3a78e05154e3aee21d8cf29c0b1dcc7024eb98e2a381a75bc75908763ad669d88069d67006400e85469d630bfc18c4d4995561c546a48e069d5f1b4c351486f90de0222756c43b0add310662087a89d5703ac0954cdb99b6193a70ac3471c2a2a1a754c65512df25c44b74ea78776180a752c7c90e2e1f7a751c48b151d3a8629b860697df2fbc37b46038c060dbc2dc8e229d1f31fc3f446038fde180c4148aaf1d1e01bc03586051566171c5238a09177616e41ba828b1ade2aaa74fc7270d21180e035806f0fde181c29b86029d3b03ac2b84e9b8e261a9274cc53715353a5e3e58d749d2b03ac2b64e9387762072748cd3512cd3a3e2ef8a9a9d1b1eac5bcc72716f13a2e60189de9d13201c743c7931d0b27b4741c9ef134d3a06047808d0e261c9c38b8aa315561b3c3c487089cff345c3f14e7d9a2e201a73dc37f151539e63ac8e779a7e201a73ac64f0fc639ce63e89689ce302ac05480fb069a04ca737c7510cf61ad2736c3770e261fd2735c3a51cca1e52734c8250f3a1e6c389874f0ea2375c5554e67874a39963a7881c9cc70f2c3274e6184062ffa72fc3ff09153976403880f0f9e0e9471e4daf8f9a36ba72dc6cf0f11396638986909caf392c72accd30f51394e05780a91ca3114c36a85910921393e2c887c09c9b036418d4e4b8a421932724c0d91c5931b663689b69c8f27cc722c9c91311390e101831718963002720c40f1ace1a6271fc7530e122aaa71ec36f151538ee21d88558a4215a44a4885512ce193271cc94b13c626da425c93f109625a43274e378876103c5e5c5691796153271ac133150535de6bb87ac9c670d140e387ad0c9e334e66989c69c63011c1018d2a9c5f10c405780a908762a3c36d848b15460ffc1018c369c5b0d345414e2b81b2153c49f884b12d238a60e3864e9c4f34d44e14e258b66) (ReplayFast.packedGroup 6 0x25f6625831692f70fd4258493f967e167458248db8d6a322434846bf8f4a38e42b4410b954e1afc55b8107156609445578aa31c4a171c08587cb0f922a2c555884f8ee62faa41cc83310351afe0838ab30f8e09445578aa30b8e042e5bc87a8820f2a8c4278e2504a22abc54d85e3153e2a9c78a85e71526159405780a90b8e1ea47638839138a271c4e183ff081e2a0c2d789e3139227bc547848b092624fc47d894908621afc36c854f0ade15a454381070216183455b882310bf0e947884839954e3c5454d85e7152609442f18a9f155e02bc05580a90b8e1ea476389c5138e270c1ff8411081e10244f189c913de2a3c4bd893f11b625ac4a4854f019620e43068ab710be122c430c12d086222ea41cc0cb151e2a9c52180af015602a404f8a050ad215b4326864f086203ac05984e702d2123409584470db20ccc48a8a8713ae218441c8069001607fc1c58301062d217e54d8251155e38946a4877310361fac2db8708909f3c5454d85e71526159412885e3153e2abc5518a43013e171c339884f0b5e041442f87a9138a272c4e189e3135e27bc49f898b1292153c35a8c170d7215bc2b482cd0166183c436c08901e621c44d1888690bf09445578b990b8e3c541288a9b0bc62a7c2f3856515263894557884f0b5e16ac2188aa31d8e104405480af07fe12343d489c513c624fc2a7897d156e271c4e488fb139626bc4c589ad12f6110c33986ad148602b404f8a050dca25fc2b6860f10da1adc10b80db069209840fa86930e5601a442f89d310d60224177879b0c92085c3398a43015a02a404f8a0504c207d4349872b0f2201a442f89d310d60224165833907c121b63d489c7139225ac47d89cb135e26b44e289e312f6290c04f8a050e9e1d74044886d13ae21844c486550f161e3c5ff8bb701b601a25dbc2a107be27b61d288229313027c5028649038a01a439582f50f3925fe06580ab015203ac1a4812a92fb032c35680ab015218342b680eb02560d24372494d85fe0c5a4a2c54d18b21a52427caa3109e2a4a45dc0eb0add213e3568565015e02a4523808f1d8e0ffc2078a8f0916150c230484d87760cc22abc9ef1d423342128c251154e155c45d8f15153621342f385e3153e38942e38aa30ce62a4c05580a9141201bc4278ab7104a2eec4a28ea10d6a261c4c589e3135e24fc4a7854f0ade032c06c8ee2928b150c216484f8ce602bc054860d0eb238dc5478eef08623a8424883ff0dc215345438945176e38ba2abc8bb1e2a2a6c42685e3153e09445538565015e02a4523808f0b8e213c547843b129a2adc2ab860d1d85253645d884d04a23894046808f173a1e147658d649283103c2368c510a9922ee426894d104a2a6c712881f074a094455385c71e2a178c54f85e715263cbc45d89871312278c4e4893f1ba62a8c2a6840f1b262a3a45dca9b109a178c54f894d104a389440f83a504a22a9c5dd85c71e2a179c5498f2f12fa24fc4a0894313c627244d788f91352374c4bf8aa30ce63af454785a9150627b41bb87f50e261a4c348879503ea0bdc45d8a8692fb2a6c42685e3153e25344128e25103e0e941288aa71776171c78a85e715263cbc73489c912f939a66e98aa30ce61ad42a7843b151e16a406c8a829ba726ac47d88250e6e1fd41bb8ee70f7a1b6c36e8a8f150e148417b8e6892fb2a6c42685e3153e389478a82510bce2a4c2e38f2f129a25f454785a91ba62a0a72ec72b0d25374e54d884d0bce2a4c2e38d9092fb25f4412881f00da01ac75e8aa30e6e1fd46b5c3bb073927b60e38ee707ba1ef41a086e1150d25362e38e251e2a09444268a9b0bc62a7c2f38a931e5e0234504808f00de2adc3c4860d1ba61fbc3f587b31cba27cc4f68d6b139227bc1ff8b73084e25044a689670aaa16a42b6864f020e2a0a72ec251154e1d6454d884d0bc62a7c78a860d1cba16ec3844dd39e2a213454d85e71526171c2f18a9f1ba627cc4f689c913de25044b38d930aae2a3a6e9cf1504a2213454d85e71526171c71285e3153e3cbc047808d0f12374c55b8251154e1d6454d884d0bc62a7c78a860d0fe216e472e4f2f954e02340478aab0f0a1d445ce8ab70f9a183440389f313da27244f78941129a259c2b685570c9e2a3c2d48a831e5b041c2a74f2b8f921c743ef4df58f8e37d2794c7c70fbd213654d853710993c8e17b879c9e1f1a44751c97b13c626a46064ea1815e02a4218843b1d453a063398e9e909b2acc71280af015601ac03785c71526181c426866f0b4e2a0c7918ab7103e0eec5458d839d2e339606c8d7897771d3c3ac881b156d2e4e4f1893f1b21213678a8251154e159405780a9148e023c2e3865f10522adc3e3884d151e213c55186730e4e3c3c3ef843113ca122c4e483ff12fa1a42427c6db0926124420c8460909b09445538ab70eb21f1c78a8a9b0b8e10ec7878aa3109a27bc49e89df0a9a1f7c1ff87130d4616dc740484d929226144f6856f0d76202407582171b9509461288e251d4221341288a9b1d4228245238bbb0b6e16e47938a8b19ca179c0378543085a15146c18a9f1e2a213c2b2808b0b8e2adc30687cf1ad6202c1d28237172535ae05780a913e627b44e489ef129a259c2b48e4b086235aa793c28b0e1e1fc41b94ea19b062a6c035806f1d413396128884f1b062a7c54d8f151412)))) (q (q (ReplayFast.packedGroup 6 0xac02a405180560142029c02b00a5012e050804a80930284024404d81420132025c0350095012601a8048809b00d4026409d9402027200bc0170139005600a809c8027004c04e401f94be007a4e4ca5b003d270653d801e937f299c00f49bd94ee007a4ddca7f003d26e6539801e936f295c00f49b59496007a4d7ca6f003d268e535801e9337293c00f497794a6007a4baca63003d25c6523801e92c7291400f40938126007a048c091003d010e021801e8083010400f403d807a007a019c033003d23d64fe801e812b025400f403f807e007a034c8f500d1002e47a800a917f23d445f485d91ea2172044c963011121164b18844925b258c496486593462192423c9a3108d21064d188408d0b2704342483d938220f2459c9c1116522164e0888490fb270443e485b9382216a498c9d71261255e4eb899a92a3275c4ab492993ae24a2467c9d7119d22c64eb88b090f7275c43d490993a62422476c9d311d923364e988cc916f274c45b488193a62202456c9c9115922764e4889c9207278c4db44cb93c6132a1f8c9e307e1239e4f188e6915727bc455487193de21c2439c90310e505d64818174817b240c05e48eb920623aa449c903112521de4b8887690d325c4434493392e225420f5c9af03d51f4e4ec87d2926327543e9490993a21f4a483c9dd0fa524164ed87d28f4b26fc3d248d7937a1e92456c9b90f4922ae4da87a4915326ec3d2468592ea1a1244fc9770d0913e649984f8899724c426543f1920a0fc244ec90707e121de48483f085a3235c16841eb915607aa439c8ad03d521c645481ea82eb227c0ba4869913a05d205ec87701790226439808890cb21c4044406990d201a2431c86300d1211e43280688017211c0054845908a002a420c841001520f641e800a91b719cc46d4835804e20d26b2c6731ac9373e19b8dce901b1f3c4064dd7904a375a7e7c75119911f0e1a787c29d87010c7614cbb8da232ea7b7c34f1edd2fde0218bf68393028c0e440dd804a0372103c027040d03d601b80f481e700dc079422180720882111c0390445089601c8224888b00ec222444980761122223c03b088d1056014841497f700a45fd44138052104a291c0a70a45012e011804a8093008c024404d804601327e6c7c717013f2e3e388089c9f1b6c7274f7d85523df2153c0ad054d39c62ca8e709ab700c46ad4e218dae38826acc0311ab114c6057853088c3010c230445b8086116a22fc04308bd1176021845c885700c42154055807a0152299c0af0a6514be057852e8a5b02bc29640e5805a0392073c02d01cd03a601680e885f702b417d42fd815a0bf20e9c0ab03a5075e05581d680a300f40284053807a014a5fec29517f92fb60218bec820700fc08144278062109a17cc0ad05f10856017821483ab02ac0ea423b808208ea216c031085910a60188428885f00c42174213805e084a108c02f042125ee267897a874300c41d04fc98dba1f0241ac6730cfa19fc0058207106a274c45742a7854e0be27e3c1c7066e0f727e2c1890c0e3f0e03d83a29f8312ac3874fbf88b21b327dece8510113eee25587089f7311943c94fb789561dd43844fb58956143a4cbc9af132d27864f087ac9f6718243344fb1809e04d27d7c21708621b227d6c927093123764e488dc9f57083c352499393c6264a7d4c7390e12133c35149e193c227127d3c1af06dd3e9638987949f472e1c3fa4fa185060db27cfc1710fc521ae43580889f3b17441cb87e29f37184c4054f9981aa0e5c18c4f9782e20c62421c8430111219e034896310cd3e563ca8f939a2a26aa7c8c7130d513e3e3e48f8d8e2e1f824d6c653135a26bc4b64f8b86ee3d1a7a2cf450f253e2668b8ea49f0f1f1c3f04f858ce62c6a694cd2901113e0e42c8dc79b8e002a487c9c1121d3d8e0fa8f629f0324dc486c9d712193dfe38a8b1e8f871b842d487c29efb07bc1094f7b809e04aa7bcc43109213dde0f8836c9eeb0a3c1b64f738e9e10c43624f719d0a1e527b7c04f0b5204ca7b6c04f092527864f189e10fc13dae2d487c09ed31dcc4114f678e9e208a7b2cde10f513d8e38986aa9ec314ac3344f5f8dc216443e14f5d8ec6201a5c7cb8f01113d6e145836c9eb30ddc0fa83169eaf1c5c58f4f5585d2085c1304f538372194a7a8c6dd0f793d3e3e387270fc13d363938f469d071e4c4c2ce8313093d2e3708e4e9e931b843e04de19bc2270a7a3c7951e8b1f847a1cc7d13513d0621086a29e7f0dd41b6817b177d3cf6044886b10ad3cee389879c8e8f1cdc38547458e8a01ec3a34f398f922fca489c9d312253cde34986990cee104a79ac23106513cce11b83309e6301e403b874899771144364494999762522786c9e512d6174478687e29e5f185c4054ee78f421e8c78588089dc72b745a78af305ee0eac1ed4ecb8222043c0e38add008e2c1a064c36d06e60ee40644ec387722fb275ec7a118d517e62fd85f900f939a62fa85f700f938e630586531c5f139c2b44dd380f201ec1ce4d93836a0f126b4c5210ea21c5c3c94d658f5630fc35c4cd786fe2be226ec4dd00621a9a668c6731ad126de4db87a498db082c3524bbb8082335a5dbca63013925f6101897d1cc12e6653b809c96f318ec4e3c3c3103d262e2e283fd09612626339867516b525fe21d87a518da1ad2435c9d310d5) (ReplayFast.packedGroup 6 0x27cc46e82ff07560de48285053a0a642ce29b8b24a0a714dc56b90530c1a42be29e8b14a0f70b24610505385fe0eac1bc833520a6202a64fcc9f166d41be36790278eb22d1a803c3ff0aa1327e64f8b42a0070ffc55a8a7d147e07d40fb86a9175620f438987371b3621bc5b384bf0eae1e4a64fc2ff20f6401c80a8adb193e0cf481386130c222c5c5118a6115322d048018b390f5a27144e18c4f198e310c8378b7b10de240c83890810a9a153c1f580d3107a07846d150818b9a17245d85071867a411617f9080a04f2b6c19e8b170f5a270c621880720062ce48388b40a0071e9c8134c9f96820bfc80a8c9f208a184c3088b171446298454c8b3f20062ce48378b7b10d624348568ac3067603648578d91128e238c84a50af81b20cec17f86470b9a17246cd838103fe0c7c46c88e11156317c66085511aae0fac20a506f876220243a7876b20de2cf2854c893131d400e17f8203200642a485750b196f602e46e350038c8e42bc1018a9914c2288c17f833b01b2400c18d888b11b2355c4558b050ce616448168b3aa15f2b0c856c595191542a619d8c5781b2315c6c84c9f993e2cfa851c1ef0d51327e4fa8ed313e6327c58b90a3167242a436786db16762c143ac90ab8a424152854c88d1d4e1eec2ca859115862c1406c8d570c8e3642851c9f311ba277264fc9f712de2c5c64f8b3921462cf483587370db61fcc58285c71c95428e4f988dd1d4e0bfc851859515860cec06c831b03ea413c2a88b3b214f0ffc852c6cf0d4d146e2e4851aa1470bfc3dd86cf209e2cea850c69516f6131c5d8509f8a421d4c3c9509d954a29b45d9509b93aa0d3456850998cf6240a84bc21d04362df284ac3790631424e288864ca12321ac485508f83ea368a846c7a9167d146e28d864ca1171a9c3519089856a0842843d05915c9421617b83daa10703ec1955081870241fe0ff8316a0fb093c12681db044941ee29a9006a0f30bdc4ea5077934e415220ec737083a17e43f950738a4227d4832ced320ab0bdc3cd4d5d8a422c3220ec7430fea0acc15586a90e161c3c20e85071ab9401e803905520ca2d02814c9f313ee3a9c69c9029115941965a190151fe241948394f738ad23dcc40350759a5e270a839cb3f0f52270c621880720e31d3c8378daf167941be39b87090fe61fd45f49068a0cb2d0c5938ff1202a41947f8901505fe2c5c3de8333069a2b0c06c8ff513e63a9c46e8551063641b61ff81f50d4d41ae39b87f30fea1a8c26d9069831217fa833c841110d419636d86cf160a418e75b8b3aa0c3339c7e3905f90a627e282ad055168535fe36786db16c22c4c21d85690d7e34d433d896716ce392c39b8d7ea0bb19ec82dc43b1ddd415682a8b36a0b30bdc19a83daa0af1b3c36d8b0aa0ab2c9c17f8549202a2b6c1d5833506f2339c829c9f313e227e446e88e710a6414618c835f1f8e0f740b180b5031e04fc06e887d1131413e33d8763120641364f88806a097142c22d50498d9e1b12823c2f71bdd411680a8ff4a0870bb43cd504187660ec45d9503f867a1eaa81ec9dd17be354a81dc3ab1907320c4e150398b42322a81bc0eb065540d66e39033910603ca818c87d10c540be2908472a05b1b543dd502b814e028c3294bb795362eda814c96f0ad2404c32650279446298454c8adb167e080c19e87ad20062712812c4152047002c488501387de139c2a7854d01a6119425f9012a04319cc33a8b1d0ee62c7a80fc5a91915407645588d913b9406e17f8902a03320f444c5017869a1ef2803d007202b1f3c5a15007a00e2ce2809c4151216244c5d5867f088d4046442886ea01f085c126500d920627c2802d0050d31402e38987f2a01319e433b8673007615342a7840f01a6111c0058918a00f3fc45a18c9f15b540163898d7ea0070bfc6278cc712060c6c4a686770cf2036c06983811756366c800c5c91fff10442a64ffd907a24aa7fdc2031671327e1d58c9f13b93fe644b8b7a9fef193c66585c917653fd61d5880a93bb0de44ee4ff38f9e2bc27f8cb43166e18345934fef8c7218ec00b4fed89fe14242484feb86fe0f6a7f4c28b1e7d3f9e28f851917653f960d7815a9fc70b7c17181f29fc308d43664fdf8136141438889d705193f763e587c915f13f6e28484609fb31f2459e4de98cf637a27e9cfd316ce1c745ac4fd796ce2d847eac7510de93f4e5b38bbd16b13f464c4871d0d213df61bf8dd8977b19d43484a7f8a42011c2394a7b8a1a1e2453bc0970c7d29ce04a80910c7d29be3e587c715fd29ae0d9810294cf2ef45a44a638152015252fc7170e4e2d4a52dc7271671295e07f832a94a71f2c5784a4f870a1f2c3938a0119f61f82525c03f00820cba523c07902b1291602180410d9928f638489d70e99282638586a913a707bc4e94a018406301a4fec34d158d27be2ce89e38daa1f024eec2ff066a080c18b49db8b3a276636d87c093af1c24156871093ab071c1a083e293a70aa410849d184022ffa00fca21003d272650e89c8938328f44e049bf945226fa4deca39137926ee52089ba937328d44dc49b7943226da4daca0d136926be51889ae934728b44d1499b9422266a4bbca1512ed25d65128974813b282404e4971941225c24b1ca0712c500f6015803c806727fc01948f5804223d2169c02f1ef90a9e16982a680ab)) (q (ReplayFast.packedGroup 6 0x368a120d05305fe327c12087cf0fa22ba45b38e4315a20cec06c900311c2331c62f88f91b22171c3fb837720f1400e18c831b06ee080c60d8b589c871f3c3e88b6715d21e7c8018b6b066a290455b8379020a2ad453e8a3f05fe0d4c72184630b5240b45b0906716b2080c4ee897d11be23843898bd1190e317c3f986950b8e2ee420884090526153c88bc0db01a6366c4318bab10b6086c025824aa0cf306c39b86db0fe61a941598bb89c87290455b85491626390c5ac8c1b0e6e374c3f98bb905560acc5d484270d51400e3e787d116ce2ba419e87ad138a331c4ee8da316b207d439b87f30d52171c14ac3ff1d8d090614a8ae9066a0bfc88b824115a235fe1bc84968483445c574906704822daa358c5a921e509068568b3506f20bfc1a687bd0f7e16a458986b1040607fc5ac8d7f0d9e183c3058b6105ee148421d83db048223ec47e867d11ba247c76990dd063211b40699002a22f2ba48338b6b156a29f451f82ff222e2cd488c8ad101b20de41d383a9038e0c6446c88e1198e34d462f896f11f2153c71c89d50b9a172443582f11b354466574906716d6445c59a8ab514fa28fc17f8379074e0ea41a687bf0f7a16a458986b1040607dc0ff8b591afe1b3c3058b610a4221bc5bd843b2102090433e883d01a64016629854e8483240c48e898708e6090435c46b186f20bfc4a688df11b223845e88ed3190e22ac62f86b116b2103c8028bce8d631b3c5b082f70a42091c358879aa22f0bfc1bc90ad15a2036418c9115998e23e483c5067956a29f451f82ff067a1eb44e289cf189e331c473885321ba41141bc8da3063207dc069838120ce0c4409f835ea0cf0cf43d689c5198e0bfc55a8a7d147e0de418c80d901a6368c0fb904521ba270c69a83a7075214f48838b350c1615b42b480f3087a419a1c0c899113620f442385c908090a5614a8381222a0ce45725115866a0e02889c84910de246444280f301a6111c888c40f0aa1443e05080a5049d443616182cd048d441e3d689c5189e441a44fc7ad1386310c40586110c2620244e28cc721ba239c62781f7004e0bfc88688e7189e07fc0fb8203004e0bfc2e4908110ce2dec481876b0ede0b2444f83eb06ba0c542a8510da20a44342a683eb12054436420883d113621bc09f82c906c5442e09b835ea21321ac5bd8d9b210210442aa510790d621bc5bd8d9b2102101441e910581a635da202c4050a99368665c88e887030a541c08da10c1a0de41d5910511f64212882ccb90f5a440e29e8b30a2030ffc3544da19b423fd287ec9610c9936864f988dd208a437417f8c2713f2214c4f888e719720eac1bc831107b60d7c1ae894d06320bac0ee80d30f5204fc53a8899113620f446990df04ed0e0617f8a85149a2b941d5837907021eb4404880b138a184c3088cc711ce437418c835f06ba034c83d4295852a0cd46d050ef92d2392a738ca831ce22a5a6d0c29521de43f488088051b4223ec8705101852a43f46d089f31fe943fe2078698a1fb43ac1018ff50c1a184c87e90fb0e6e14f43a98b2ea1fb1fd41bb880521fa331c47c9084a1fb1fd41bb81ff03ee0bfc86e831901a60bdc3a9876107b623e4473835f06ba302609f8c0904ed43ee29e8b2aa1f328b439b8753146943de3a98b52a1eb19d459750f38db61eea6d0c8dd1b4143be8778ebea1e3085c6f450efa1d60a52876c853210943ae4fc90e990a6438a873c5a9205943963ca879305da3f9a871c3ab21c30de484250df8d0222b286bced312850a5614a860d216314f456c449781b23f1c6668318852b29345078a8505fe0a541d58379101627cc4f889f91a72239c429835f06ba3f1c1648ab907020ccc86b87bf0b2a2b6445685690ada07a427a83ef21610e064fc885313e2239c4f988dd06f20eac5268a0f150a253418890df092d0a5640389f31a7227c4473829507660e0486bc33305fe0de419b835f1572065c3df85950ada2b621c0c2950766201c4fc885306230de40e083dc852b201c4fa8ed313e2239c5088a8705fe0c44149838117721fcc86b8713052a1e5286fc38105fe0a5c86bc3ab06b9125e4f988dd21ba27c447382ff07560de486b835f06ba253418c80b503ba04fc44c889b116620f442382070812172424b87290a3e132a188c80713ee25bc18890d98b9a07143274311a1b2201c188833313ee25bc4f888e713e623745078a8505fe0eac1bc833706be0c7455c80b5027e1efc44d85a9108e146c56a4311a1b20ccc40389f111ce27cc69c8ea7141e2a1417f831306220eac19b835f15721efc2ca8ad90a9e15b484080b92065436640389f311ba437486c8da0a1bb0bfc1c190db81b60c6286cc9f111ce27cc46e8f17149a283c54282ff07560de486b831906be0d7404380d303ba04fc44c889b1166234c42382070e3e09da86bc9f910a627c447389f311ba0bfc1d5837906be0d7418c83db016a04fc15e8ff8a0a7327c82987cf2165435600b80130081434e18c816506bd4346023824ca19f1bdc25e86fea19b1b1c844c6a70d4607b484450cb912e233c13b8361219302d409f50c7919e2dea862c73b0d51430e0238474a1831ca428f8792a143080c3398e610ede428285fc7371b5e2aaa85ec203181e253285dccc32173080c34c5053a0a6327a85bc34d159d42d63ac8b5ea0a327e442989f111ce) (q (ReplayFast.packedGroup 6 0x1a928ccc5cd2255465e5b1867516a946561d5919386f23f1a8c8c5211c9605b432951798a6e45e28c7c51d0e321e4a6edc3771bb546360238470a317219445351898ca61304327518784721b328c2c0eb0221460e1198328a3031b145a8517f8a6e2cfa8bec8e711f145ee29b8adaa05f00ec01a902f14a93e5e17f8f96a2f314d47f851778da2337283dc2ff06320d7c1ae80d3033641ea8bac7370ff13e5e1c18f96a2e742045bd517189922ec28b7cb7b22db233c13b516b8a7a2a528b4c4731519459e1bc835ea2cb07dc18d5163867e362406c89c5198e42528b0c7370d5136b617f83831b5935fe17f8d7e8487090c35d515f93962f6c35d4ff58f9e3fd28aec53d14b9453e1c387e105320d72821c7612085453682889c48de7425c35b41638de62d0c379816315b5414663e8e9682c70cd40b14d13a0722b0a5eec5cb162d058e3798adb0de62cdc379835302c629bc1d58a23153245343d58b3f15322984511905117ba4574561914f101627c463e8d12a2bb344c4ef8c4319ce42b45934bdd85fe0e145ee8a2314c22a6458b85cb1d2e277c4728c4306ba20244058cad0592184c896515b8f5a2cfa5eecbdd162d44863ac8b1c97bb0bfc1c285cb1d2e279446e8c27129a4374822831903ee034c2e58e9713d225bc4ef8c4313ca3a9c1d883b314c22a6489046f397ba1bcc8595159832e02e409f5157995e3a5a898c1a10c162dea610c19922611bce5ee835302c629bc3798add07560cd454e8a2714ca0bfc1c28c3113ca277c46e88e518860c641af8809101632b40b280b50ec2066c6104c3185fe0e1474b87e1099230c48aa816702e20d7c18c88dd11d145562eb884712b1454e0ff9045053e346c127515182e2303e60783188de72f740b183ab0de614dc56b50d3802a266a857c92108d91bce1a98a6f066a1bca818c01513791bce81882ff070a41443798d13a0a20bfc1c28e970fc2173c6188d13101627cc4f889f711ba239c4b78c27129a0d7c1ae81f72056219c8694d138c1a344c8578535152942be3069051215e14d452e505185fe0e1482850d3a262235486946f393ca277c46e88e518862534822831906be0d74404880b03ee02d41648613027e226c46982770de622b2869c0850e2e09da818c335206141467ce89e513be237447290d2a06329645488a1b05fe40c48a8914f20a145467ce8cfb1f31453e308861305fe0e1485789e513be23744728c4306320d7c1ae8809019a41ea857c6110c260bfc1c28e970fc2173c6188bb116f61d8440489f313e22374473913106bd30c617f8c30a0632a4450d82ff070a42bc3068ce713e627c446e8d3918fa411418c8e971f3a45142e7903101b94146828880aa29b0bfc1c289c5138631f466388e718863a5c7ce835f1016173c3099130a29727a44b7864ea2932204079514796ee1f828a2c0b30ad9450e3b18b5c8a2b145432946f18de209da000c02500460004088514181f604c289fc537164144f623a8a8ca27723846608110a2732534822913783ee2e8a89ac0b90ad944c617f90450632211c05a889b027d2f760b18bdd169e2ba419a85cb1d2e279465c88dd1d4e2ad453e8a3f05fe0e141a98a6f0f5a253486e9045063228045b581f503ee034c5ac854d115a0ffc1f586a717561b6c6cd912388162c4a5eec16306a629bc1d5912315ba2f74898833505fe0e1489a880b13e627c446e8d3911ce0c641af80d9032e2b142b690ad165144d617f83850336185c1af8b2911d2237418c80d9215a2b12898cadd226a0cd454e8a2705fe0e143b09131101144d656e8a9d144e299419a82ff070a44b4656913193e627c446e8c7d11ce43748228e9706be174c89888951b3544b617f838510ca21ac44d912d1d2e1f842e985d51b3630c6822829918622362896c2ff13ca277c46e88e522620d7a5eecadd05fe0e145a5833d17ba27144e18c7d11ce310c3f0835d10121c4c377826d0e9e1c2c5a451238b963a5c4ef8c43101618443098809070a0bfc472835d05920d7c4f4896f13ca3a9c43a912922462a145268865113644b2891c335224544ce06d831ca2473a9c894880b0c2620241648ce711ba253486e904503ee14f4891513185fe437418c912f81a604fa896c13f2257036c2a7512981a6153a893cbdb1151328e30a8ca2a24b13d42b44d3b8c2a34ec686512394ba2a54890c40521fb184487e440590d610145bd511f8fee1fcc6e982b70e9144762088bb281af035c08a511b8fee1fd43a18bb881a321ac5bd90811aee153420884091b3603446e351198ce63002837c86b16f642046bb80d7019e10166cd84051b8d414e4948b7a993f19e433b8dc6848318342b64163993e09040b185371631058e5a787cf15ba2a745138a6505fe0d4c1d58379066a44640b189dd06322d1406c8ac520de202482989f8a0df41bc80b4163866a0de41d587cf05fe23644708cc711ca310c62f88f906be0d74404880b07ba0f6c0cd82c909ee058c178886b1142366c0e480d90a9e13142a8511995ba0cd41bc835317ba273c829c8531dc5227e3a98b4884830bfc829824115ce2db444f8acf06760eac6bf50eba1023642833d04908ae1372801c1f10519227e5738335113d390e41e8197113204fa44fc7cf15ce227c5b483ab215a2ccc8758ce6913f1f3c5588a790f5a271466383ab113e) (ReplayFast.packedGroup 6 0x2022642c741190948662078dcca42f443c1018aa0a42b102c23652138e6e00bc01886a89c4b484c05580af1c4a19c2909c0ab015e19ba908c5f10fed483e01d80370add48364358857009544ce291806912750e0e17f83832265482e18d9209975a366a903c4110e5242e2866c6d12199480e3e782ff066a48149038a75155a0eac90152078f5643a44e75205866a1f3c1d590e120be202a901d08706f245b647d88f911ee23744738c43208a25341af916d06b948064ee8b38a10f0de484351ff870e47f46cd85cf0e5a1f7a8fec5d107121f8a1c3c38723f31cbc3f04f2d9a723a9c796856ca3df0a8c3f051eb81e615b28f4c5c70d2d478e18388aca36f1b3c35251a58682454e0e383e0a29710c469351238e561e52857c67f04361ada1c0c6d119f901567718ae900aa0cd4574838116b242bc50050df8b9642ca1c0c381215f238c4f58e97169e172c0b1509b838e355a1c0cae907022dac5a791b1164a172c74b89e5070a2ba460381f506a629bc75382ff0632034c86e8ab514fa28fc2a688ad07fe0fac35391390db6448a7a9d14b1d2d0e065a7833d22ae058e8d88b2480ab3b8c5748ab514fa28fc5a7816316da47bc1bc833505ee3d4c02a8b590406277446f8cc71da6321c47c824f048e27541f1909b07b601141658ad10372071432491b70f3a2cd4394872b176244c202acb4f1ea62ba417b833506f22ad453e8a3f00aa237c46c88e1198e3b4c69a8c5f11f227541f1909b07b62b440dc81c5032a191c1d391d714c62c4c8db8def166a182c898886f110a45e459291290a9a03cc205856f1762119c8a9405595d20cd41bc894d03ee07d417f8319019641145a78f53156a29f451f9179164a43748e780d315a2015447d88f911ee3a9c48f88e7070242bc5b387370d4a1ed436d8a6301f6165409850af9d4e0bfc18c80d321ba25340fa90450fa2437c8f588ab2272153433d83ff0816415c3534381969e28fc55a8a7d07022cd4307860b027e42bc5b387370d4a1aa436d86cf07fe2c4c7678b60a15f1f448f5835f074e101202acae905ee2ad453e8a3f07c60f6c02a81950c8e19241d385a90b2a2c4c59a860b226210145d88dc71286102c21990ae9ea72ba417b833506f23d4c5ac820313ba237c6638c8711f2091c84d83db042e3b7a853c85b10c53d4e57482f7066a0de47a988df11b2331c7698d3511f227541f1909b15a206e48eb8a63162614843cd874f236e2cd42b48431087641245b04f5395d20cd41bc894d03ea0bfc18c80cb234a2c948e78ad105ee429c5b387370d4a1ecc3da86db00aa298c58988ff026a14844b78f52a14f2ba419a90dd06f20bfc18c894d239e2b440fb81f501a6032c82282f70fa2478c853896711ee392c02a85a91625429e55a8a7d147e47a4455896b0cf63a9c5b090a70a99478e3e88ae9066a0de44a681f705fe0c6406980cb239e2b4486e9045156a29f451f85c923d6366c89c88f70d02015448185a90b2a252c58991e31669471e1d383a916f901565748ab713aa0f8c84d8ad1037204d48eb8054a34b2ba417b833506f2469446c8cc71a6a23e44ea83e321362b440dc85a123ae1f045318b130d9e04cc5b080eb01f6471c59a51a595d20cd41bc894d03ea46948fc51fb87c6214c4b951f98a6a2cd435286a90db61b3c1ff8b1316c214848fbc43b23eb15a48dfd1bf08d946961bc82ff15d20cd418c80cb0a920bdc55b8a410e261d0439b87430a6a2d9c03e8b3502c247d447b89d507c6426c56881b923ae16848d251f586f20bfc19a83191a6a45143e8894d03ee0bdc55a8a7d147e22ac2b486810cf610c489c884116c2147c43f904901ba1d3c4ea8ee90f3147ce32681950ca947c628f84c70f2544060fa9100a3d747ac34188aaa3df20c40b151e9a3d6193428f91e8a3db1a0445551eb8b9247a643188ab23cf1a0441e51e5838a05c432751e3975647862198568a3bf19cc5b051b18a6e2d0a8c5d18b03913b8e8d88ee2a25b066c89651dd913623545d4870f094e47440fa831d01a604fc45680850de307a437851db91ba0c628ecc16722a9475e2d489d89843219c46a838505fe3082771cadd153a29943e782ff06a60eac1bc83351dc623ec47c88f711ba239c6219045129a0d7c1ae880b22db32b440481f703360b245bd875322d947565c686c4a3a7148456a51d18d4a1aa436d842699f733ec74b51cf867635ca8aed15d14c145ae8b58a98a37b33ec18c4c21980e30848de4f0b8eda10e47858d0ca39b0bcc3978794a3970094013831ca39302943cd51c7887615c28e2ce971ce619328e1c26d0e9e1d8413b88d510ce1c2c55451c1814e3f9a8dfcd35123546f61b081f704ed46ee36787c0a36346c48dd860d21622b6a6bfc3371afd46ee56d87cf0756202c4fc8853232a0bfc1bc89f111ce0d741af89f3149a283c8588d3905fe15a489a856d115a0fbc0cb81e9206946e636a8cdca36346b48d851b781f6165409949e38b52278a8dac5a90daa46ce1a687c0a3631f3c17f8ff50c260eac1bc833505ee20241ed87610ea623ec47c88dd11ce411418c894d06be0d7405a816503ee30228d7c5210f3534460758d10a35b27e442991ab875646a61bc9058a34f13f42974363816a0d8a8d2ca630269468e1bb8318a34314f459951578b96455a8cfc6a9233b274c387519b93a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa294fc3c110394a76894820503fa4a6e06d9299882210245d152978e261c9c3548a2ca52b22ac4ef5293a0ba28d2948c1a903a9381e1028e06a51f1cec39c807ca51b15bc945ceed0d71280e5018472a5130fec27e8460a50f11042218b7c98bb1fd43f986a5031231721e5c3cb021d4a161d2836ea4ff0acc93f528381b2314c2a8528187e6118293fc17b074549f61b782ab06e949ee3c9927998761eaa93bc2c503c609d293ac38f066a080c9364f0f8cea1d4c7875273998626a2910c67524423ae2938c39303860f8a937c7e10fbe0e4c1c884c1226549b678b88dd24d71a4c934c7a3062d45b62f887f30fee0adc8b6807d09b2499e33386710352074a8b6c181030a45b2932c4b90825498e9108690a4c31f2c92fc27b15e5497654f8015002626fa92dc679060222b25d0c1fd174149662b286b9042e0ca419683c30205495e1ca87330fc1495633c830112053ee63e387270ce61d6492a88091f721ad44c38e4518fa26ac3f083c90f293ee63e386730e4e3ee44d589a91e2e31f45ff87e1061622b2929c03b24ad3ee63e3875924aa201c2798fb90076202492981a10ce61c9c8e4879310d6212449a891924b21a445e889e70fbe13043228522a4b313cc1f384bf088a183429152558e4e45ae4f88c7d1f993ee63ac86730f8e1c9c8b5880713e627d478b8ed31f721a428b5c43b22d61d643e3872724b21e5492a8cff12f22f4462189e710120f243f0525980761d6433987c70e4e26ac4d489a71e2e31f46218bff0d2233fc3ef87e110120a84206817324a6495e5d8924ca4ab00ec3ac86730f8e1c9c3c987950a3a1194348897917a2310c4f388090fbe1f84929924d02e60a745d852538eb21c9c16582c119da26143ca52518c72493e3be8822a49b13cc925c1a116f54926219856ea48f08c41a582669f333e743d08f98a48b033491fc303063148f636f91dd809e123a5d7c67b175d44f634e869f09c144be00a8017007d42f619e90bca25b00b40188562944b178c54d8a249cd3029c050913c944b289473450b18196303a691c5f10bbe2d021c1cd2300060eac5268a85070a1f3c17f912d21622b94897880b243a2024656874f0ea61d645718ae123ba27944ef88dd11ca0d741af819b070547761c287cf0fc21c4c3938adf0e161b3c8cd512f8a92283c542838505fe27cc4f888dd18fa239c74b87e1070e0d741af85d30baa1c4c393871704da2b6c423886715be477457150b1a25a293454283850f9e0bfc858923d13ca277c46e88e518860d741af921d101232b40cd875307072dec44b88cf21d20c741c1912ea47b29345078a85070a1f3c17f8e97070e174c2ea8bb11a2a1f3c47489f306be4874656819b16f5481606c8d8922f72f7c18c50b1a25a283c54283850f9e0bfc40589f313e234e463e88e71d2e0e1c1af85d30baa2b6c423889b22b215b4858512da2f62b5a874c1dd052e09da75ac75f086e3ad2871d21f13cd30c60f0820698433b5c2b640039a460154610920507560cd491f90e9186248f400188f721c5000e74b85d50f9e0e1c2e9886711aa0e143f0871705fe2394621912d06ba48740018276a48734e42b74c31a47a48fc618523d85fe48f4613523f949e0e143e78aa1247e2a9436790e311f623e446e8c7d180e1f840fa8e9aa47f1d647de91c89863190c61890e9a1d227aa618c7cf186144ee0128023118e309c89d8a0aa46f224c4a951eb8c8645528e5c7270f3930866918055240a0cd41d58c21155a29d451b8b3f2396277c896913ea39730845568a75146e1f3c3218c31225a23dc843512d870a1f3c17f88e518860d7c90e8cad2259470e393879298430e143e782ff067a1eac4e289cb138631f466388e71da6310c74b87e1070e472c18b921d1f2e1c4c396871703ee30841ae91c3101130867cb82ff070a472c3e78805239230828b7c0d323d541d683a87aaa19723ac4f54d2380aa0d4c8b790cb15ce20ac6918609246e168c91f8adaa483317c46b52378c1220ac1a9923715b548ee17783da9a471f3c17f83ab06f2202c4f988dd1a46169c2cc8ab915ae35ce19b8d729a4720ac691837907561f3c17f880b13f2214c4f988dd10560c641ee80cb037245b456b80d919162ae28b6c82b0be2158c338866b09fe13543dd84810a59432e8b787cf05fe015490290cb14f22ac41d58379066a45b2865c60905fe0d4c415923b0b4e16642c685a3247e432c58a8ac106f20cd48718ccd239d48fe2f187f30fee374c15b839d02f606042e2866d09f614b291dc82b0c120d4c91b8335247648f666388f921c548ee41587cf24020eac8708c1f11ee319c59d50cb8f9e0bfc30b861514c22a641d58379066a438447d88f911ee23744738c43129a0c64822835f243a20240fb816516f61d4c86552398cfa240a91bc5e30cd61fcc3fb923583020adc1ce523391be2f4475c52318bc62892917c709245b0fe4281845aa45734e46754eb984063ae2914cc550aa1480e4038daf0eb22d6a8b7c7cf05fe480c5738a85149a2b9419c83ab06f227ec405921d101232b43a7875315c645bc56f87370e1609b46d0c35d1b421eaa8b7c37905fe1eac4e28cc711ce368c1ae835f03fa08140cd916ea44f24d429152259b9a488e6858daea2db45b4870522197a222a290fced30f25472605391c8a43b1f3c1d8921b8ec2) (ReplayFast.packedGroup 6 0x4e1c41192e5208e28a29c3d37f14814de62b78a20a1f3004404d82390d9a0cc42c0845a9ce743e4018802f11e228c435386d11d821e9c0398011001e0dd4739828f01360b6c366937908b539ce87c83751f5a00c401788f114621aa438986a70da22864008800f001a484c14489c1270a2904411860925ca28a49948e731c954e167d68031005e1aa43898011001e0034760899b067a4dd44f0537f8ea63afa87cc00f001a00440178fad00621aa43898ec113360cf43438fe5104629049ba87ab138a272c63e8ed30fc2270487c8c0c9f5b23c4518802f00621a9c3688a190022003c00686a91d82266c7d689b924264dfa7f2c071001a16fc7f24fad8e260cf403980750dda1d2c3d889cb1da63eb29c1c21706613eb6008800f001a0bdc1bc8def0f2a25dc514874f0ea629041dd8827103923c6018802f1f220044007800d1d82266c19e87ab139e214c4e58ed3138a31f417b8a0713fe3eb43ca83e307b61d443ac875b0eba064c4dc8865242623c44e083b50f961f827d6c011001e0034760899b05ee0cf41c787ab1382272c9098ed31f594e061818902a6ff0e3c4e0537d8f921f8a11fc9cf10a627146638011001e00344cd87a7042e4de41d2823ea6f30ca4198937781f60d4211fc3bb142a0de411f8da2a6eb0044007800d0f9a1f1c4dc921313813aae755856ea5eb48c43f94fad946a1d443ca4ec186720044006800f1d8226bc3d689c51396270c663899317b64bd41bb838f07160e341bc89c1242628d433d87510d6e085c008800d001e26bc51a867b12ee310c3438a0700421ad49bc9377001207940f181db06364dd486786ff1b3613b47d653758022003c00687cd26e94dde11e937726f722e41105379946a01cc00782bb05960a3c7848b8914814dde10b800d0022003c4bb823d140e008445888cf1762081c93b90cf0f421f3418d9375948225d41dd8537065228741a480d913694bd6018802f1f224bd298fc2cb263d4dce0f281db062d2e7e5cf8220a63f0afc1ed52f58f5a272c5ed8ed3138a264c6638011001a003c76089af047a281c0158021005e4bd44e09213146a4c7c3a8867b24f61e5437a86f70d6e0ba417782f503c6085c1108261186612dc1a488d110c626d46d692769d8300c40178ec0a63f0044007800d0f421f443e68977148225d41dd8537143a4814506834906564b4c79a80fb0dbe26bc5108fcf14314bd63d689c518fa0044007800d26e627843e387cb2652171c3e48a4112ee25d44dc92f50776208c3bc877b263e02729b9d2970fd14dc632a936f8f220f8a9b6c83d0812153284cc7c921314b9631592e4a6d713242a652938022003c006881d103e1d3c286860926d64c0404e89af0ef64a4a9b5c07300e2003c03a80970c6e06bc2ff83750fe61c0c147507f871641fa9b4c3bd06d94d9e1c5831726cb0a6c1ed40bd81a602f29b1c38d038a32da9b0c5cb1d2d4d7e1448374a14f429c024535d9166081a9adc4f30d694c063be9300a6b30b6c38550f9806200bc87c4bc585122f129abc5c70cd54d561c783daa26f07fc89b50db871a436a65bc7ad196e0f729a9c615086e15a29a8c7531e114d3e42389590bb54d3636b87c0a69749246e352f3a5e6202a9a4cdc724994d1e1c79204a68b0e3c06c85cb200914563058514a6870b7c1ba4c5381b2314c6c85341a0161a4299fc7270fd146f68de87e0a67b152c23647698ed221aa99dc9610a454ce64858857009603642095337872a47e299ac40d098211b2999c51d17654cc63d68e279c4e15ba994c011001e0034514932912e94c76008800f001a4c72997d31d13914cb6008800f001a169c2d189b51432103c941532b8ba61f7a994c011001e00342e593278a6e2722992c2c510d54c8e1f48498a643245c223531f82aa17143838374a63b14dc4ba531b809a04428ffc7cb23fd4c664558b94a62f1824411431187520c4296ec0eb01f64b7298ac7cf07663e6a989c33f240934063af8d00a6231d7c30a880e82d70f840b583daa61f209c40d530d897e13042a6530ba6120f740b681690a9d4c260b9816f0a9d4c1e4e6896f13963b4c3cd83d10ca943e651690f90d514c163af8611100d3ad630a8eb4a607188440f53018efe027297fc38513c14bf66b687e0a123424420a5297806200bc94b52fb840a0e2c18b52f985121c2a97bc00d001e00444ba52f58022003c006862112e94bce65688429d7f1f3c75f52f18d1a1542977c54b06354bb60c98bb2a5d71f1c6ba52e988a628c2973c2031c214b96316809ca5c71eb44e289c3198e239c62190dd1012202c656907aa5c303ac96fc1b902554b762b68a20a5b7071c1ee88fb1972362296ccc1d11fd4b5e1018a0713fe008490392b718014b5633b867917554b4e039802b005e099c13582d505f14b46101840f24520c6a967cc530aa94b362ca92cb869e1efa964c2f7048d4b1e93a899aa58b0d2c37352c385ee4b063e387591e8d4afe4d492bd98fa4aee1c787e8a28300b40159140a5730cdc4da52b78cee19e45d152b58876011c06c88df11b223844908d3518be33042398ceb0a9e355c28886090b8e06e4959c66d0f6619a2958c20305ee49b447d83daa55f04d409892ad834a0752955c40f1a621532954c40f254f080c4a252a58d8e1b34951c6d508b54a861e1809c9de325bc7784e739ce6)) (q (ReplayFast.packedGroup 6 0x334451893011a054a4e41283bb252515ee2bc8a410c86003c0068011263a287451c810501b2071c655832b01d6043c4458c4f25ae270441292ab0f7e207c2bd85aca5af172c6c852ab8f7e1644535881e99570e941dd8d7f142915e6007800d00224c7450e939713824b5c3df87bd255626d42bc832b065a0e9410b8cab136e1b8436a929699570034008800f11e228b40e380d9081e32ac6ab8a11271e26bc2908ced19aa263c2e388530fee4e861bb8fc699570364445888d189e23ec77e8cab1f8d15e60e380d914720044007800d01d6043c4448d35048215e400f52ab801a003c008939713824b5c3df864311e228b498e8a1d140e27fc016802b004245042d4912d14422864095860d01d64aac12085c70b9217344a78d391da625ac3f987130a4237bc3c9865305ea0bbc3af81c117654b5e006800f0022190c4788a2d263a2874016802b273e28849d08a0d274a16a489687b3143204ac969840f01d6266c120894b1986313c85c85510e56034c96b81710a994e96038802d00564aba9d0d39f1442183498e8a1d147203640e38e2b0b9a4e8432993a5021e48dc12053a5802200340078521136e14443068a3911e228b4018802b01d603bc195832d074a085c9d288fb1a7239142b48ced086228c436a848ca74b071c4ff80211f8e0f841c593a385de47029d0d31d143a4e7c510860d11e228b471585cd038e036451c8a0713fe00844b5896712e63a9c4468c4310a6043c07580ef06560e947e383e11a020e2c1779108a73f0044007800d273314f44ba5397801e0034008931d143a172c97589e513d23a9c69c896f272e007c8a08d9113694e5e016802b0c1a3644120864f25c2283268cc0eb1a314e562cc88290f7d4e4e1d69375875e2eca95cca390f6144b6038812103aa069c1954a398022003c0068a39139244b419c89bca25b0ccc008800f001a4ae4038802d005640e42d08135026244b40d2866303a928e6008800f001a4ae49ca8a412726261c19c8a3926ea4e5a8a0c59522814dd61998071005a00ac19a8a1127324dd29cbc00f001a004419988f1145a0ca410b833514224e3c67689aea72b003c006801106660ce451c8335066e2844506938f135e4e5c9ca9387273b1b844db539780e200b401583c326ea0c9c095939702614dd6039802b005e4dd29c3c8f1145a19cc195832901d603ec10b9386a737172c2a65399864e04ac09881a7272f169c0ea5393801e00340089393066a266a9c9c33914720ccc9c992d2a72b0ccc969539391e228b4008800d001e4e3c4d78673189e330c3708a19081e30049c8c3130aa14e3e015802f248f1b5c92352df805a00ac1d2832725be0f7a9bcc32d0d9a03ac218845926f14e361188f3526eb48c413052f58ef218d441152a183260654405523185ae0be2909c3c1254143e60e9866e9da3025c08148f18022003400788f1147248c44d790f9242628d4018802f0ea23b44355871326ea4b4c97a5375805e00c476886ab0e2643e49098a350022003400788f1147248c44d7875106964bd64cd82f726ea1e52768c8f1147248c487c9213146a0044006800f135e1d4436e86db1336286476887b505ee4dd43ca879b0e26148497a8a28a717214c4a34ed1801e23c451c92311da21b7494b86db14320044006899b21f2484c51a89af0ea20cb40d8938b1452148417b93750f354e2e41587bf0b1a169c0815375801e003400888f114720cd49188ed1074a43e49098a35135e1d444d389b31886214c8708977077629049ba8808a52f0b8411d5231806200bc8524ed1806200bc76886a69e0f071c06c810e9da343e49098a350022003400789af0ea219ec4788a3900ea1b7436d899b14320bdc19a929704760ca419887b9069a1ed44da8047246202640d98101034a14b47688a21145210ec2908a031e0d48c6008800d001e26d407580710206074c29a8a1d01b204444478ed30f3614449185297801e0034008833505ee28643a8807100ea026c04b852d252e0ca419887b9069a1ed407589b50206074c0238535143a0364088888f1da61e6c918c521145248c43385297801e0034008833505ee19ec10b82e327164a5c1a689b5008e09344608c031bd220745205297a52e0caa9c5c751105620945148a410a4237a44c2879aa52f03ac3df9297270f288421d928ca52f003c0068011066a42b429a858d136a2874514804701b2071c1268d571982232287cc00f001a00444788a39138243e45209375270e4a5c36e86cf133626bc9c2c759271143e687c83a5270943e64788a39006200bc87c86a8a7130bdc1c78f46a1f34e1c36790f900e601d4006874b27120ca4198834d0f6a207c2bf8a6aa713004400780750476026c17182db10464e243885387806200bc3535385801a003c00889c1252e23c451c83bb142a1f2c5c089eb10a646a450890f986961b749694fad8fc23b0663e88f891e323c41d28fad0022003c0068ec1133643b619e87b121da273a478c031005e1aa43898011001e0034760899b11e21d3c739c33d0f62272c7698c0c91e300c401788f114621aa435386d100e600440078075001a39cc87c9387051a27043a593850e2229044118fdf271316f4257538791e228c401780310d4e1b4487c8e73142a1aa43898a190022003c0068ec113360cf49098a350f62272c4e18ed31886) (q (ReplayFast.packedGroup 6 0x281c4ff8011001e00840068411081e10244db86d5005e0c6c46f8bd1257228846c885c725a6366c98e85a30f6e28a499481c71382043c0768bab0fe619e43898692a63b03644788a2d147228441018071146200b4082823d06a20044006800f081e26dc36a8cab1352230c018802b2637124c28888f1145a080c0388a3114720bdc3cd824725cb1d3c10b86c6a5a728e406c88f1145a28441018cab11f20e340e18de6a5731b54018802b08a61644247402f940e00440078021001a00bc2a78d9b0b9a175451489c11c6320ac2d187ba995723c45168a070042313c663831b063e0e342a88a1988222862508c071146228e45088d03138a27346608caa9a070044007800d005a0d2c95c89bc9957284406c88f1145a281c018802b0022003c010800d189e331c681831b21b607f468f8411081e10245d889b71956216436c801f009a114c08a848f038e162c5144071801a0044007802d00e20d2c4de8349136a4c7450e88f1145a28e411e87a9138a313c4e68cc1198e03642a38d0321b64d1c6bb8d1f11e228b450380210822103c5d8884710b225640268115038e176a681c0d911e228b450380210aa210442078409005e215c6cd804d03860452655ca0713fe00846cd8bb117562164076931a8a8f0e2c102831e80e30044007800d265e0044006800f005a340c1a689b5273e28844788a2d133619cc51c854901b2151c9698071111624744a58969130e28a471881c7136e043c97285670c12183435a8a410e9e32ac4115301842e4ba607583309a070044007800d137a1ea44e58c87138a330c01689750a6e28746818350a5cb00b4018802b0ad2194c218851109161ee42464d299a520ed2681c8f1145a0044007800d133619cc0168a39069a26f43d492e70406271461b8c01198e340a87cc2f10402091a038c011001a003c4da939f1442266c0168a3911e228b41a880d925a6247471889b70b4601c2718c43b081e4632038ca390022003c006899b136a036496989a9005a0d449cf88f1145a1ab417b80710a221e6c3ce874f0eb21c9c52089c10c422e72038c071006200ac008849309161ed42308fdb013243e2681d2d3098e1024718802f1a054b7e9c186b6a5a723c451682031986331c7308c37063e0c6c152838d24254b461d2881ea5270de417f897ca42723c45168a070042131c50cc409005e366a386c1010661199630a8d0c8af734e4120457984760b8c9ac44ff84064b443d18c0080eb1d8c7844073880619dc34a402f93fe00841818301175500b6016857b143100b6008800f001a15e44de802d25a6266c51c87b113963b4c4e78853138634d40178a4125be288403984310ade4a4c0758a310656114490940738022003c00682f711e228b4018802b00ea123424785110f3a415438987150e9e26e403992130a5e199440e407380e6003c04d84ff09f6208c38683bb05194b7e008800f001a0bdc018802b00ea4b7c246848f0a22162c2c99055145214bc4da874f234a13fc4f652df91e228b4008800f001a10c42278453242626bc19482171ac900be008800f001a15e44de802d25a6266c51c88f1145a1ec44e58ed317b64b7c218802f19ea4ba400f52df806200ac246851120aa1d3c3ac86c5146100be008800f001a15e44de8a3911e228b43d889cb17b6270c69a843119ea15bc51880eb08a20cac963802e942b1444246402f942a003c006801106f200b42bc89bd11e228b451c802b005e0e943d690bd139e2844429826b05d20f6a963c3b9076e02722bdc02d0022003c0068579137a4c7450e8a3911e228b4015802f081e1ec44e289cf1986313c66388530af62844133823104d626bc17486731802347c06c8315141a4b7c9c352ab876e208a949ca3911e228b42b78d6524b303ac6a05141838e043a896c7d71d8d445e6c6879f0fc138c64788a2d081210441018a0713fe008406c9339222e0a7c1274d0391e228b41018a0713fe008418d907f01b2445a2bdc8f1145a080c50389ff0042103c6008bcf21721e8c33c86770992154486d907f241100b651c8011001e00342bc89bd0f62270c69a89cb190e27146638cc311e228b4016899b0dca080c17b8eb913ba091c4dc8977042e0ca41dc83b7013a1dd49bc402d94720044007800d0af226f43d889c31a6a272c5ed931d143a23c42bd89af0dc600b4195832911e228b4339800d042e08b435b8ced0e9e2904411860903664b7404e863914d500b6008800d001e15ec4d789cf10a6272c5ed88f1145a01cc016802b005e0e949188261042e0c9c6768a410776285417f8379240a0f7450681b91ef515ee039802b005e4e322bcc8f1145a4c7450e8a390022003c0068579145215ec4e0882b0f7e169c2d1858d136a286451080d9081e154449e89431806321c7188a11271e26bc339843b24b233d4520457b8af228a498e8a1d147215ec52087c711e228b4008800f001a3ee43938b83146227949c792c68af7003c0068011071e23c451688290af6285417f87cb265a1f145278b83142227949c78f17135e3c0c9ce457b87762074194881f05c64b922bcc00f001a00444788a2d263a2874016802b0c8615e4520857b141a45049d285a9225a288450c812b081e03e468189c1071e172c2a68ea713ca4cfa681ca1d11e228b4039807100ea2094949839d0fea1fdc38985c70bfe) (ReplayFast.packedGroup 6 0x3a842a78f290fc605bc26382a517622dec3b786bb05963f2a9dfcaa3277e2a7c30693c8a7970d2454353bfa77e38929e4c7a9138634d474c93c780de15a475083f708594f1634a87a306354efe3d487a7277e1ff441653c38a6e10b29e0c46107f21c229dfc9cb17b627146618673015e02a46768cf5086210ec7508a8f07fe124434a81db1386310c4e58bdb0d5a1a1c52180af0156027c08386690dca18243ac8ced19ea08f44078a3108860eb441f53bd917a08829ddc6d30e99358e1018d6313b94ee61a587bca76f1c5437a41f9888e245448c8dc7109207e41608246a52f0cb494b832aa2fb45f41ae53b585161c3a4d2c84913494ece144836d05ca1c2a2e0c3730b821c3a90dc2c124350e263ef87e30e5a0e246cd53b18802152c18f83190546077c9d7c30317454eb626f818900f94eae1cc87f4a7533c5c46e92690d294e9e11786c68e631cc46f153a5995e1f8c3238cb6a73f202465692a105862dea9cec029004e1a629cbc6c70d8a113411b8042a72b1a2c934538f8f562f846e64d2181b64364690854ea71b031c53553879506005400b801313694de628f85c914594d66194832d0362040a944c4932512123a073c0c301cd4cb68d48aeea653207c5358330a64f120c6ad4df3842e1b7455186d7154e1b8454787b91be609443d9806d00de1b743a6931d8fee20746b5c06d00d635aa6f9c7130ce61d3c35b89871c8a330c4d58691081e2a4c9ca8df2a63702b405482650f7209826d8c8271b614be63438107068a071c3d889cf10a64bde34b83dca5bb290c04f8a050ff20ddc96dc3dd07c60b04969c2f517650bc610282f0a58f0f9c2b4512f8a6e2eda006c00d225d32160068c84a51f00349474fa3801a3e8a62ec00d18b945b6006916ca237003488d50d5801a435220ec00d08393fa60068fe8812700340494a73801a29ca048c00d012100fe006803e949700345254095801a0252020c00d0081010e0068042948b003452245f9801a17e279fc00d1e7d2ee60068bb8979300345e44bc3801a2f0a03ec00d00f92efe0068bbe970f00345c34bc1801a2f0295cc09f140a4a7606c81c70a8e0454875924b90b201328d1cdb1176d32a654d8db1153e172c55985c90b9a0ce46278cc7249615441f38ca906722a6c6d88a9f0b96468c559524b989e153c2a884c507ce171c4c98cc7086e103c5518a9b1b622a7c2e58ab32496468e3fb8303234536c605780ab1b61492e5218a050fee1fcc1bb87130e6e0c6455587a10f460bfc1808a8b107a0eec495881d09321d3c37a4ca99952290c04f8a0506320c7c1808a212049484e94e854ea40b2e5c7e7510d8ea241727fbc4cf095d3f9615882f899f70d1496d4cab82f605625d0c74f0d992906154828c946b003451a4a3989d2492a51ac74f0eb229144d74a318c2e0ebc4074a2d8c1a1932514c8270fe528862088409174128761659348941b305c220849b10ed08fe33988f1047e281c50649d18ade13cc2b6423f97fe274411f4a0da12e2dec123829f1761281e10e910d0d6d27fe077856d032a043a478c201047f07e45d1409d8aa2080c015840906360c7c3d1830326121a4c41e82a510c500b619f920512061f6c0164071801a010401f82ff109a25da016c33f01b2331c62785510822481418d9309040a4d3a015c1fd06020c6a010c5a32059004606c84fe801f33ec603400d91e228b4008800f001a28e4016802b141a0d341a489bd1336080c3d889c5047e29040108a350cea1f349738721265e330c4788a2d0d2a32ac06d9213120500860068011001e23c4516802d005628341a4899b04060d344de8a390f6227146638da312ee01c4518802106424b1c3ba86cd0d8e11443754021801a004400788f1145a00b40158a0d0692266c101834d137a28e43d889c5198e368c4bb8cc300e228c47f292f7143a1c4c7db82eb013a008499342eb8eee4be2010c02b141a0044006800f147200b41a689bd11e228b41a4899b0f622714663853d144208fc52082031b4625dc4e6896f1386310c4e58c87140e27fc010818d01f20554198836f036e085c1bb81b9039e43e41238ebd063e28a417580db0c1a3fda50ec8f1145a080c50389ff00421a4c34c87a30cf219dc29b907f062e0c6c50e838d082248227f2c00d0022003c4ba86090022003c006802d005628341a689bd11e228b41a4899b040628e43d889c5198e368c4bb89c31a6a272c6438cc31fca0ddc18f83170a6e1e8c50e92e70d2a4b7406d92130662085c87c4fe59fca0dba11fc00d0022003c4788a2d005a00ac50683491336080c1a689bd14721ec44e28cc71b4625dc1dd89c31a6a272c6438cc300e228c417b8eb9048e26e410b823f0ee61b341988a21104610c407586090ae1399e3b9881c9a070bdc6068e6707b528663d889cf10a6379a508c7e10f3e1a4a178d257072a3af2015c00d0022003c015932e806306ac081402f8356056a015c0d911e228b40828071146200b451c803100560044007800d005e0e2c2a388df198e3b4c64388f9138a340c4cd835105e2275427f8a29136e168c36a931a805f03644788a2d1472281c0108a11040600bc4a1894717a2238c18d831f0f460e3450c88f10d2a28b2017c0d9005e154227fc40f18b613fa017ca3901b223c45168a11040632ac445802d020a08f41a880711462)))) (q (q (ReplayFast.packedGroup 6 0xd42086c7a7101e1d3c3ac85690ada2a9c21886c50d9a085c1188a870dd60d0c17b85a507c209340868a82a7df14f45db53ed8d0e041c05780ab011a022c04793eb8cd207e49e7d3cf152d4fa61ec8deea7cf4dbc32953e58f1a0f7a9f1c29f07b528364318d9b107a249c50653e1904e1fda9efc33104aa0caa5f0c7a917c21a529eec3a51f8d4f6e32583e2a7b345343d453d782ae0dca9eac71d0d254f4e07b812a9f3f331c63e8397063e3af47cf48739486027c50288631b3620f4466830104f221ca9e8c7a9155d4f3e30e8bb6a77f3a5c5454417811a022c04785cb082e2a7a6b8c7271ae13c6e38b8f1aa3ab182482d51a3838e336a8b2c82b10522acc7dc8ab69ee735a42e589a918fa3a92764c521081e1e4c939869099a3172c6684c2592de392a5c6c5990b463c545498a8f0876103c2b486911986252a379c41710351a166d88bb68aaf09448d144338e9e1dcc3ca87171555105e3108bb687cb172c6da424b815a02a4118834904d107e62ab8aa703f22a3c20b80eb049610cc3698a8707ca1ec44e689330d0a1bcc8f046858496105c0758557154e10cc3698a8707ca1ec44e189cb1242321c0fc8a8f148602ac054809f140a1a1406580b3025a2a0c07780470bbe2e34619883d0432035406c886b20fa2a4c1798c250ac6366c1ff851d2185380e29c93ce971b07e45478557154e092c219841701d61b4c54383e50f62270c34286f30bbe02a405580cb025a2a0c02380ef0166272c6438a43013e21bc10c8b8c8de71ff4046808b011e1e9c30693c9176e2a7c71285e310591a16125841701d6155c55384330da62a1c1f287b11386271462781f9151e1bcc125841701d6155c55384330da62a1c1f287b1138a331c3438a43015602a4046808b00d628140478c431b5e2aac7018ec9107a1a1405880bb01da22ac18c8a830f8e0ddc0968bb7156603a42f391749c0707e45478557154e092c21985df1886105c07586d3150e0f943d889c5198e380c7648b8c84330bb410c824c9d930c048b24e039486027c078886f0ec20eb44074b8d882e03ac2ab8aa7049610cc3698a8707ca290c5028dc711062e321f2c0ab01520f925c6c1f9151e155c553824b0866177c62186d3150e105c521809f0f62272c4e78c8710a62e34077804710de1d84176880f059609325c6c0f3033a064478846f3a792171c6128e028bbf34d49a9443395461ea40fc89c5151e105c6278db501d6103c5c6424b83f22a3c2ab8aa7082e03ac37987ad138634d44e58921190e271462785df1546042c9e48db501d6290c05580a9013e281420785690a9a15442188433019605c48a2812d1506042423a84c10d92085c1188a8711e2092a2efc557154e105c07586f30f5a270c6218d351d922acc3e385df27923dca770c74f23a92a6e22d86c48bbf3b2455987c703f22a3c2ab8aa7082e03ac37987ad1386310c4e28c7d189e290c04f8a050b8e1f7c3f182a50bbe202c403819d059e1d7c612872d16f62a4c9848bb08bbf3b2455987c70aae2a9c20b80eb0de61eb44e189c518fa171c3ef8713153634d43068567153e177c54993bf07fe1a8a764c557154e105c07586f30f5a270c621808d0116023c7648737155636bc30693c9176e178c54f4ec98aae2a9c20b80eb0de61eb44e28c4f0d460ffc6da8b8d815602a42a880cb01b23b82379c0ab01521bca20bc7a9082e2a4c5c68557011a022c04789c51bc2313c63e860d27922edc54f85c70216178c2a68ab307fe1f1c764504387fe3b2664887de882f105c54d85df153e18347b24b8d811a022c0478b8d1c6b44bc5494b8d8aae2a9c5c686d3150e07e45478a43013e02340458a05011e1ea44e289cb1386313c63e8ed31a6a15b42b789d10482185c9e48bb7153e171c2f18ec71566102c23287c70fc61f7c15293091762410c5bd4c258b8e2a6c2ef8a9f0c1a395a5c6c5570216105e9e48f6483f3155c612810b27921ea44e18d350ada155c5538c251d921ea44e18d351886272c64389c5198e313c66186d9150e02ac05480eb03f20f9619983471c6907e60758aa702164f2455181f9150602a4055812d01961b6454380af171a122c1ff8203278907e60758aa70db22a1c08593c91546118c52180af0152027c502806f01de03b45c6848b07fe105c549842d0a9a15a42a883e502e207e43cf86910d2a1ca447841f9954e290c04f8a05100e202c3a7875f0d9a085c0fc4417882e11ec9e8880f074a3ccc9e753d18e9e1b3411b93cf8a7625c2764c557184a042c9e48aa7015e02a4248849308620fcc7649074a79302bc05586090c1a19a454f4ec9815a02ac05483331c2a2a0c0998135017e25c411b8269067a2a1a612c557154e02bc05580a90da230942488493152610c41ff93bf129624cc62789cd0aa21eb406583331c2a3b229dfc557154e02bc05580a90ad215bc304860d01d62a7c33485c70a9a313c4e287ad0de70ccc0998e151505155e52180af0152027c50293c90f5227144e589c3189e2f6c6218d35277e4f345478557152615b42b484310882110c750849107fe1b7c2a88a87228a1d64403880f0f3e067437953cd9a6a33aa2abc4230aad4f263d489c31806310c3068a9f011602340478bb70156182405786690bbe2a4c2f18ab30f8e171c30a86171486027c50287a91d8e27141ff8c4f18fa) (ReplayFast.packedGroup 6 0x2a9c35b82171bfa0cc25e5ca8319222f2c55b88291af736245574bcb992235ec5478bcb0f522abc36d86d5154645945534bcb9e2a02bc05487a9155e09442d193c9092612441ff8431179535ee648808b011a023c5db8f15150600b4559854908c61ea478e8aaf154635ec6f58e3f99ca1f7a71acea71b2134ae02383411a5537ae03787130d4636962a184269af709443d986cf27923b62648cd7b150530ae1f3856e971b27cc4f88ea718fa410c2a6495787fe3242342d3ef152d161e3e5837f0fc1043627484f70f2500b6046808b011e1a144158827155e00b45518957176d00b6342882b155e209c0558da5015e04343048669005a2a5c2c78a831b122714627858b151e161c54980d9222100b6046808b011e2edc6d9868501563694057882b155e209c08686090cd2022c046808f156e2edc4ab8aa30f52273c42989c31a6a271462786150c2e190c521809f140a00b471a837706722e3408285a51c7e2a3c40183ad081e49545bd886f0aa2221406980f326952e36342882b155e023c046808b104e04345db8957005a38d40558da5015e18243348aa30f520ce41bb8549139a33044e28cc7189e1594521809f140a2a0c2d8924501b236ac231831f171a28824fdd2f11c9900b6342882b155e02ac6d280af104e043430486690c862adc30b8615011602340478bb712ae2a8c38989fb0b4a2a0c1a287a9138a331c0168e130f463932016c68510562abc0558da5015e209c08686090cd2190c55b86170c2a022c046808f176e255c551871313f61694541834508c61ea44e289cd1982313c521809f140a03642a8854f0d1a00b41818a2106162e369f68dce93f7152455787a9138a330c4e78853189e159454785b1081e363488881050d3219cc55389fb0666290c04f8a0501a60c5464f8e3f075a2dea4fdc7a9138a330c34c81f5217237ac54346859b4a02bc0558e250cda18248c58b8d155e1a1455b89fb06660d14541858f0b4a166c54b8a8f15261ea405580a9138a270c6278c431a6a15b4075812b0196444485f8aa293f702bc0558da50cda0234045808f13f630ac9e749fb971a2abc3428ab7231602bc0558da50cda182439b8aab13f636ba615cb8d155e2a8c05780ab1b4a19b4342808f011615943208c2b1dee36ca9fcc28d0e213bde5c68aaf0f5a1a1455b80af0156369433686091c4a34d42b687f706ee462c38989c51986313c9f68ef71b194fb64e68cc1138a331c6278a43013e281454785a5150603b406c8d910aa20c7c01584091442080c6e3816d10b2444e02681149def34d42b4856d1886290c04f8a050f3e19cc1f7880710161d843af819d16f6327c07691129cd71b4c5b74db19cd60f6a5c6d18b0e2602bc0558da50cda1824712858d0b32168c2d38a97151e2a0c9f68db10fee4fe49fd8aa719d6253c5ed8ef7171a2a8a77bc43b0e6e3bda9fdca93151e1c4c06c93fb1bfe2a8a9fdc6cf27f61b3c35093fca7f30ddc5418a930f464fe45518737155619ec55386cf0f7a0ccc94183ff27fb3884759908aa7f71a9c1fb84dca7f319d43398aab154e4fd66b58e66a7db38942cc8a930b1a169c54185a3151e462c38980af015636943368609015a02a4045808f0c82382c1bb93ed1546103c9fc93f50d221a6433993fb03ea2a9c54386d704d54fee1bb87a306764a0a9fcc33327ea1a443d19282a7eb26049f8cc5f1b554fb655b8a8f152e023404787370f0e2aac3a9905d154e41249f5c54308b51a166d2808d0116023c342518b9b4a1fca71ec08d0116023c5db4e359b4a1fe24abcdb301563694057810d0c1219a455b808d011e255c55587870ea6462c38987ed0f522aac3e6808d011601b44e289c31326310c4048ebf074a38f4545815706da09b414786f71eee19ec71a8aa6a3172aac0558da5015e19a404787f906ee1ea44e289cb189e331c5ed854506724fe4541858f0b4a2a5c5478fcf154e150c4b8845b1c1d255e4ab8ab69c6b3ccc29e8329024e040a4abcda522ea0ddc39b86ed0d0e02ac05786090cd21f543218a43013e0ce43d589c51396273c6278cc71da62f6c42993f91506163c2d28a97151e185c30a8e351c7e0e941d68b7b10d621bc4ab88a11866462c1f182f7150e0d2479a8aa708761ad435d867f0441462e1e881c90f2a018c03287349c7f290c04f83db07ba4c2c177918a9c6b185430b8a43013e20143b083dd2616462a086cab71b4a023c037810d15464fd41d683ab075e2a2c69f8daf15561cdc8ba837706721eac4e289c3189e331c69a8e3527d62a4c9f688070e9e38fc385828b07fa4fc425753ed820a290c04f808d0116023c3d08319176e4fb42c785a5152e2a3c8b7935320214fb605780ab27da19a29f5c0af01560234045808f0b364faa71ac08d0116023c5418e3527f303646d59101063d4fde3898c0ca7eb2adc0868aa31a7e0234045808f1b5e202c4078aab0f9e1d3c39b8a8b176e4fce384870b095a0a2c9f8c54512e14fb630e81f9152d04369f687a9139e214c4e18d351886272c64389c5189e1a1c521809f1bba2a5c08683ad075e4fc408285a50b362a3c54985df0ada103c4378551110a451407953f1952e0e943d489c31a6a310c4e58bdb0f4e15b42b480eb08624fc4403874f0eb22a9c366823106a20caa9f8c3a50f3e20043d383310656085c35b8aa70462)) (q (ReplayFast.packedGroup 6 0x92c2b6856f13a210c471281a1032a10cc17b8a8704621b2436686d31c0a2a8a219c43307be39ec4114e258ffa00b45598643201e186c219895d10460e94852424b87ae2a9c2ab802d156602dc78a8829155e02ac37985c7015e105c33485a5151e1ea44e78853138634d44e28c7d1986174c2ea87fd020a190c04f8a0504961d3c77b8823074a389480790a512ba186c2b484310d8a42fc42388a7039239ec1ef50bf87221cbc88b83db15460d0c3698a86a14b00b45598643013e28144508d9b03920e441ef500f9486027c5028efb85de4b4a712c3a503220eec54587cb06fe4f943f0424b87ae2a9c2ab802d156602dc78a8829155e02ac37985c7015e105c33485a5151e1ea44e78853138634d44e589211da6271466185d30baa1ff40828643013e28144278d9b10c6211c4ae885b114e38942b48431086e3bec0ce8191201e0bdc543824b0da608c45518e050d99403e3ca87dd07bd3bee0168ab30c86290c04f81c910d60bbc219879510461f741d283de9c4b067c2b3861b0a2e11cc6fed0550091213e39782f50f290f5e2ab802d156602dc78a8829155e02ac37985c7015e105c33485a5151e1ea44e18d3513962f6c49089c5189e1ff43218a43140a10ec675856f033e37f435a884f0cfe19f42a8846d016613a400583d6909f10ec3d489cb138634d42b780eb138a273c4298ed3198e213a6feca43013e3bdc3ae8b6e909f105c2e985d51486027c502884f150e0bdc1a18dfd10461d3c3ca87dd276137f61d292f0909f02ac0548349025615246fb46f38aae02dc78a8829155e00b45598e2507fe1bcc4278dfd154d213e4278a8704961b643698efb151d213e05580a905ee0d0c3d48d771396270c0658ed31a6a04b409a843301d60c942b784310d991bce712855710522abc0168ab30cb235bc3d48aab138a31f474b86f31516213c5534e258aae20a47638aae8de7155c4148aaf016e0ffc3798f151bfb1ea44e18d35138a313c05580a91d42153c2b780cb1b0303ac09646f38aae20a455780b7005a2acc52180ab0152027c502858f0b4a1ea454b8a8f138a272c4e1843b081610046278bdb1a6a15a42b7854f01d6067c05980cb02560ccc3798c170d72425c9e546f38f5227146278a43013e28143cf867f0fc64f245d593091b35155e05b802d1566389478a85a70b4a2abc54785571ade1ea455589c5138631f469a86f3154e33ac6bdc6091b01324635186a904ba1ba2379c08d0116023c3b986f28b831c4c3844557805a2acc05780ab0b8e105c33640b7950632446bd85c1156e02dc046808b011e155a6f5c6cf0f7932464e28c7d0b822adc05b802d156602bc0558c910cda171c6c0c81f07764efa648c5c11b01301621d8d2f123517065418f15005a2acc2e08aaf0f52270c69a91250f8e328c62189c518fa313c05b8a43015e02ac04f8a051b224cdc2e385d50ba62ec43368b7b0c122f2e3b088068b8300b45598f15016e389405780ab04a2168c3368a830f8e2a3c3048eb7154e15943fe808f011619042a4833701b2388454384ff201e2a8c3678dea816f02dc5578829156e37f4045808d011e00b45598bcb176e171c5418337180a2a9c7108a8701b2403c0168ab310522adc1c18a8b071e01ac03683a3150e0bdc05780ab0e261c9c55186cf19221c5c35287b71556274c2e08668a01f0e3c7e689e51d4e237493a8551063e2a8c1ff81f5214932460168ab30a921b3c3e085a3151e011c6f58f470fc21d3c4f286c7118a403a602c02d15662a0c05b8aaf10522adc19b8dfd011602340478bb70d5a1d647dc8789154630145438ab707064e2454587130e2e4fcc5554c059e2a2a0c0168ab3015a02a41a586dd1f9209ac13485a303ea085c547843b01b20e3c35d8c05063d02de5418345016d2dbe42483d792ca186a05bcf15005a2acc54187ad139e214c4e18d3513962f6c3d38dfd011602340478bcb176e174c2ea85c70aca152405780ab013e281485f87a32316328c77b8ab70c4219a49e485b100d22ec4431891110b202dc1c789e107b61c5c1d28c91155502de23187a30f5a272c5ed82f7150e01341eb89e10e4e4f3c55180b708621b7c5b743d787ae4d2a9e7c7270e2e2a8c55586b50dbe2a9c3b98ce8a6971eb44e68cc101b204528c5cf15005a2acc54187ad139e214c4e68cc1138634d44e58ed30f4e37f4045808d011e2f2c5db85d30baa171c2b28549015e02ac04f8a052316188433485b108c64f245d88859269603bc0de856d02260684788804ca7930e4439789e0a697022c046808f176e18840168ab30c86290c04f893716f6148c177934b0f352dbe5b78aa6a6971d3c167882325e30f6c73dc3bb1cf5462e01687a71059459606c831e816f1e8c4e58bdb138a313c5218a050d6a1adc22081e5082a20f405b8550a24b03bc30b856ca17f00b4559934715053bde27b9124994734d46218ca29db3290c04f83ad075e2dea6fec08b011a023c0168ab317962edc2e985d50b8e3c5454185650a92190c05780ab013e28143cf87c70f961f243eb8ab715162aac31088290cd22abc2d88d8908c6272c4e18ed317b634d41dd88230e9e1dcc5538c170f2a1e4c17a913297973c54541802d15660234045808f176e2f2c3cf87c70f961f2455b8a8b155618844148aaf1b12272c5ed83bb19231594411874f0ee6) (q (ReplayFast.packedGroup 6 0x494a42fd0030e15042e11f8ab71b3e00b454f85210d0e1ab408581c7068a1ec44e689cf12de214c329860910be1c4c38a8aab0ee6208c1d292f690bf00b454f8521038e0d143d889cd12de194c304823f156e367c4e58ed30f261d3c41183a50f3a0bbc7918a870caa273c42989210d0e01b403782310d9a10c497c933510be1d226cfc02d153e1e9c290823f156e2acc3938833038e0d143d889cb139a3b4c4b787931c3a194a4d2c40f1b69268633c81db0d251dc64d2877090bf1e7455b86ed0d5a00b454f809f140a071c17a86530caa182408688230ee20e944d08de507b920ee11f8ab70e261c9c6eb8ab2844700b454f8e5f151e1a1c356810b047e2adc0378223155e388454381c70682011c42f874f0ee62aac29082f70cea1e6c4d58f17111a23146cf8115049e2a4c065883b0851217e72f8a8f04462abc7108a87008e08fc55b802d153e085c36684310a424efc2398609123e2e744d58ab30e4e3c8a111ce5f151e088c0238345005a2a7c10b81c70f6227344e78cc110a6044c075885f066123be6e48220844708fc55b83451cbe2a3c0168a9f042e1ab4521809f140a071c3d889c5139627344e78cc3198e3b4c4908cc112de214c9e5833101d6043c0898dcf019a3be41658223117222f46198c9f11de4f3c0d083b50112368c27b84f309d236fc23691f117614f3e0168a9f013e2814329918908d6218c10286949df308fc55b93cb005a2a7c0e38105011601ac8c983dd15160ddc1b78ef902b614f408153cb805a4fb454f4e5f842e363e9e78aaf1b1e00b454f823f156e4f3c55787ad138a270c4e78cc31a6a214c72f93cb01d60cc49f6c3a50776464c5454e5f847e2adc05780a90d9a1dcc5558d491cbe37329e7c23f156e388436a8a870d8e0bdc3a7877315561c543ca89ab1e2e3ae29e5c43108a615bc54b53b187fe124a9a5c9c50ce6330c34844298ac614e421449e39c8e203a486c49107e610b211fcf15005a2a7c30689e315064ec454793cb121a4d2c11f53cba77e2a1a9e3c7b706554efe0238341038e0bdc290865312d625b4462891f1da6093c861868f1bdd4d2e710934aa76308fc486874f26960234045808f0daa1b1c11b90f99c4a2eda4f1c7fd005a2a7c11f874f121a43e45538e21069a1d4c55593b1150e0bdc3b0860d13c62a3c549840f148602ac0548a051bee0cd4101812b09fe03ac069856d1296253c6618c870d2a091c33c8c9f117208929d8c02d00aa105c545534b8eb22a9a486c90d154e43e63ac823e9e6f0a7c15283e29db313242618654921b243478a4de582e62ec2486c02d153e2abc11f874f0f52273c42989cd12de270c69a89c519861a1c521809f140a159430681f90ebe1d846f290f9020a071c1a28e330b5e194c2a4851f0f1e1e2c1f183e102e60ebc76c8fe7121a0a8479b50f9951e07e40168a9f0c1a08fc3a787a9139a25bc4e18d351396321c04f8a051506167c54990d926f215a421886c50d9a1b6410b8a8706860bdc87c824d25e32ec488bc85900953796231856908621b1436682310dd508fe11f83a5222e2abc3d489cb17b6270c6218de49e0f00b454f80eb01f63c1c54151f98ce61ada6f2c08d0116023c342802d153e0234045808f0c1a3d9440380eb0f3e2edc1988e25042e3ccc6f25117805a2a7c11f83ab15160e943438a43013e28147118a93222e27cc78b8ea711ba34e478a860d048203ac1958333069a0d2c5418a871c5603642e4809ca22f0234045808f0d0a1ff40168a9f011a022c036808f0c1a201c3e68bb71556389414583750b862fd43c48e21046e416610a81f29c4714d404585370a7614e4711897106ea07c419483311dd70d34081423f805a2a7c82c8aa70ce6445c5578ddd152e183440789f313ee3c5c753888d118a237469c8e4512de33ac35a8431088611045478a97154e19cc05780a9047e2a4c2ce8eeb09161b841ff8a8704061a5211fca8f005a2a7c30686871486027c5028549048243649e385a9150638ac19b912501da172411f92b8a22f00b454f808d0116023c88b5059805a2a7c046808b011e41645438e21155e445e3d489c31886445a8c5cd3f1f9541668c589f51da64164559872718194166343918b13f2214c4fa8ed30d5a042c8fc837720b147e69fb87f8a31700b454f808d0116023c88bc80f0c1a1a1285fc72b1b3542963a98fbd9f7a303273dc37706fe3d6c5454e258a8a150c4b84e1587f211726c7cd8f1c2936ce0b683dc88670b345bd4417811e01bc29b853b0a7212bc5fa897087af00640ac402d9c7a00b46d9424b901602de0ce856c805b00b4559824b156e1f1c05b84330b4a2a3c20b89c518fa381462786f307ad38161c985d50fc50f5e20b80b70866163c54b824b156e00b455987c71386328c62183d71486027c5028e251c0a2ec44358ed90ec23f2a20bc41727a138161c887c71c0938961258ab7082e2abc0168ab3013e28146cd83910f8e1ea4702c9c518fa47e2379c5d3081615322abc82d0cd910ce1258ab7082e2abc0fc8f1487af092c55b83af005a2acc3e38417155e0f5c6a24417816e169c2a4834d017f02ac054806b026a04cc05f80e887af092c55b86171e29092e05b8105005a2acc05780ab0aae20a45578f150de6171c2ea85d3082e19a43d489c51396270c4e78cc31da634d442983d7154e) (ReplayFast.packedGroup 6 0x1c9c428421b820e08fc55b88250e4e2aca08dc7cb1705041e045808d011e042c541821b015602a46bd8aaf02361ea44e18d35005a2a7c09580eb01f62a5c5db8339139e214c4e28c4f0d0e041c521809f140a14dc71289d10ada2a4c0ec860f1b1e036c06989a50e261ca439592dd10c6191c9b649a581b6042c541821b015602a409580fb152e03ac55787a9138634d42b789d1138a313c6618a43013e28144d28d492012484c3494d8f805a2a7c0858a830156086c0548d7b025603ec54b8aaf02361ea44e18d3501d615b4307808b011a023c5db8e2503b214dc54989d10672273c42989cb1da627146638c4f0d0e041c521809f140a151c2a780d10b921734323864505de3cec96e4d7b811e0234045912f1bed086e55787a9138a331c10d8a8b02162a0c1a489dd150d086e1998aaf047e2adc3d489c31a6a272c5ed8c87138a331c6278cc302162a0c0168a9f1486027c046808b140a023c1a483bb150e080c17b8eb9048e2aac10b833101d603ec54b8bb70a6e2a4c903856d013a15bc304860f01a6208c3b98aa70ce6281c10d9286999f333c245443f887e1ad2201cf3d0091046e08d802d1065046e557811b080525c61bb92fc88072acc39387a9138a31f4439411b955e100c547811b150e1a1c08387f30fee1c4c1bb89708237042c541834902353526627854c934b034c0168a9f1486027c50285c90a961a64348820503fa19dc5d1411b86721a1c08389a51a92046c6314d49847e2adc34381070fee35ac7018ca984520ca208dcc4f047e2adc065833902162a0c54980bf0b26046c54b832d0a9e085c1188aa7195235924d2c339005a2a7c0858a83015602a47bd813501d6164c3d88a971396270c7698d3513a215b4304860f047e2adc19c802d153e1a1c083881b103e1d3c1d2900b21821e549b1900e92e30ce410187b1138a20ee6618cc724d5100e3438107155e01b403787f30e921c4c0168a9f0a42100c54983390f62272c76987930e9e20ea486c34904d520ee34381070fee01b403584170739100e34381070fe61c4c207802d153e148419c87b1138a272c6618c4f124211d4207810b148628146c690b9222219e433b83e58092034c7c1410b88062acc393810b17a2279c41d890d07ca1f7a486c37708062acc343808d011601b4047806f0f921f2c5558bb715161d34712828b276a170c1b9483b88062acc393810b17a2279c1f287e88807100c0168a9f02162f444e587a9155e260c42981c70d0e041c3f987f7066e0ddc1ee83a511c601b4035839d121a080c41d8a86921b0c7c06c8e23152520ee201823f10762ada201c10b17a2272c11f8ab7080620949e8440382162f444f3823f156e1a1c036806f15661d34393840290e70f9495d44038b0e2a2c046808b011e0f9475287e915562edc712828b1cf6205438541bf88c2122a085c02d02162a9c0df8ab30e4e329c3398691080620cc0fa8e61150e369c37089a5151d100e2018aaf005a2a7c0df8ab30f52271463e823f156e0f946bd8e3287cb00b41f28a9e8807042c5538673037e2acc3938691194e07d408282511cc208140fe8a8710e6085c1a587bd0f7e1b846e88a8f152e1cc4201843b0d72261c63e8cc7005a2a7c521809f140a0cdc1c792451f322e8a0dfc23f156e1a1c08381bf155e20943f9871302162a9c11f8ab71cc22ffc543883b83ea0d2c41d48738d0e02b4054806b00de099498d86e1151e103c54984290a76039241dc0ad01521ef43df8df304c106fe1a28e99037d1706209844b92160f4e45b8220837f2a4c1e9874f037e1c4c22541bf82162a9c0168a9f0f52272c5ed91f91da619cc6c687930f2a146415f81be88971ea44e28cc7189e1a1c083869701b236ac347831e87a72a4c3d489c5189e03641e99111151d0f4e0168a9f02162a9c3d489c5198e2a4c1e989cd1982313c231844b1cc24ae2225c463152600b454f810b0f52273466089c5198e313c3d38687015e02a4389871515561c241d0848d0dca08f495c43d39526042c55387a913962f6c339808f00de10c435c86b5059a1d6c3a88aab05da0f4c231844b037e1c4c384853d095d06fe0858aa7005a2a7c3d489c5198e036401589cd1982313c521809f140a39845ff820521d641bc42c81bf22250f4e5538673011e2a3c70a85c11b190bb604783fb08c1088e2a0853f12e1042e1768aaf1bae08fc55b83d30ee6042c54782ed155e1b5436284311ca62a5c41d8d8f1526088c19d820310e61e8c349898311964b22439c0d9005a2a7c18d8c5711b2172c69a8ab30ad218245ce42ed847e2adc1e987730dda363c54980d9005a2a7c0858a8f0446041434387a7067e243436c8a8704061eb44e289cb139e330c6278cc7190e481c9e2831f1c9a091c204829d0f460bfc18182ed0a9e1734439490d805a02bc054806f0d8a337422685af085a124a1e9cd8f152603640858a8f015e02a4555867507a62abc19f8de5150e1b643d68715138a330c3488d4927610f4e34380af015201bc72986d5152e0f4c48684929bcb0cec6f24d8f82162a3c6c782371c05379661e8eb89b3f0ddc5ec410b8446042c5578d9f1baf38845434dc9881e172c6b84d9f805a2a7c0e38521013e28141a0804705ee4efc12688c9190e23146608c1d11fa26ac08a90c308e627548d2879d0f3605bc20682a5059e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34d404f8a051c4a076477a8dbf07c6218c17b935c9deb0764069802d153e290c50281c10c8e15a48b78431110638346e38441154d363e0168a9f1c72403c1f147e78fce1c4c6c78a93020e2a8c35281f51dea2a0c0168a9f0b963d945578339195e090a7b2c06f151e041c5518ef9869a475a77ac38f005a2a7c19b80d9063e315496b4eab8f3e201a74cc1f507fe1aaa6c7c06f151e041c67e8aa2941332e42e38d8f1e2907e60838aa300de2a3c0168a9f1ca607e455584831ba228225d1c67d174506fe0378a8f020e2a8c05780a9011e108c29a859f037d3a0e0758f649cf7270c6218e529ce31c4c6e88ef50f29397e974856e9c470fdc29a84269c4318348fb4223805a1fe43fa8251106101be111846300de3a647014dc38382370a701c3f7084d3796290927a8aef033418d424386720e3c71142238aee2a9c0838aa304861a8c1118aaf005a2a7c29087130d4e1ea44e58ed30f261d3c36381ed19d2422a2bbc1071546090c3518223155e00b454f85211ba22aac38987510aeb3e4c3c94223805a2a7c0838aa304861a8c036806f1ba21d2c55587130d4e380c54b808d011e14d42bb8785044615d455b909f1bca26aa2bac825173a15d43dd4223952e041c551820b044515de7018a9704863884036806f020e2a8c3518dd10e961a9c046808f211607b436486c70f0e20942bb87ba9c5b011c1a0824e9c07118c12185651c062a9c0838aa30d4e38b472f8e212115397e047801d03da116c3644e2d805a2a7c0838aa304861a8c2908e03154e118c55787130aca023c3d489cb1da61e4c3a786c507f6116a701c243020e2a8c0168a9f0d461c4c6e88aab1bbb14843a88e831f9d090e7018aaf1bba2a5c0838aa30dba2a1c3678aa71cbe2adc128808d00da023c03782430d5237443a58785104a4c72121c10715461b7454386cf154e10ec0168a9f1486027c0368a050d3a274c10881ed0486300c69a8fcf0ad215bc555860b0c1e03ac385874f0d6a1aec33e909701da38b41964243805a2a7c0838aa30d9e2a9c21d86dd150e023c046808b0d3a01b4108801913a6148405580a900d6246c23980471506090c4c689330ade03ac5db853701d204ac3dc812c848700b454f843b0a42246c23989a71f9e2aac385874f04861e6a72fc43b005a2a7c290860d0eb2390669790769c0737740838aa31c061b4c7208a87005a2a7c290846300da023c108903f003a07b44e5845b1da61b343a790549ca718346d74e419c06041c55186d3150e1aa43898f93005a411c54f4e039bba2a5c0838aa3154e380c5ca8c031f9e2aac3548dd1820e2a8c38987371ba1380e19c8ddd152e2a9c3d384630dd21ea44e28cc704ba094c0fa8e03156e38f46d18a8a9c7b0eec1944e239d7a1f8a701c02d153e18343d893cd1385039600c80e49bef1d748b94de5911a2a4c2b28a87005a2a7c73880d9213537463f38ab29b1f023c046808b138a313c4e58bdb0a921e9c4d5810715461f9c55985651b22153454183ff1ba21cdc5558de51b1e1a9c10590f89bcb041c551802d153e2a1c17b8def0f2a2a3c3a78751219a2a9a6e8c02d153e374454382f71bde1e546f28a8e9be70ffc2b2854913e625ac0838aa3005a2a7c521806d140a28b49bc860d0a4236bc9638aab082a1cdc48586a91ba22eac0ec82109bcb1d3c0838aa30d461aa436889d3154e1c2c77a4dd79396321c4e28c4f005a2a7c04f8a0505ee3c8c6f7824f261a4bc26e8c107154600b435186a90dbe09742d580be9b1f041c55186df0da62a3c7e78aa69af70234045808f21f1340e5d88a388fcf3a64549802d153e172c05580a90fce0ccc681833525760cdc54389e5150639c47108ea71a7202fc2d4854f154e2a3c065843b1d55340e19c8aae8fcf1f9c74c8a93005a2a7c2e58ea710bd1f9e74c8a93005a2a7c2e587e710bf279495d47e78fce2a2c42f8aaf1d322a4c0168a9f0b9634e46818d910a9e2a0c0658e3d152e1f540168a9f015602a4036806b1c4a0d3409580eb04822adc1dd83a31ad73ddc1944d039d322a4c0168a9f0b9636442b2885f1ce22aba3f3c85f155e3a64549802d153e172c3e583850fce279475388dd05fe0e1418c80d3180e07d486e802d153e172c0838aa31486027c502854d07fe1a9c36d86dd151e2a1c4d2c6f3080244e2439c7cb25fd217e0168a9f1d322a4c2e587ad10a34af44e244178f960e148de421b8dba086a11fc6111a19086e2d0810b869e1f02083c23f156e041c10d8851104a2acc43989e51ad621cc4f38ed313ca3c5c0838d03047e2adc428882515662694343806d00de1d3410d810b150600b454f80ad015202341a787c10dc21b5c5478aa70a422ffc6b4879303ea2aac3a78261082e217a439c107047e2adc42888251566086c4394d03847e2adc0838851104a340c5594d6ba4ea2a1a428c10702162a0c81c88511566041c681c9a50436042c541802d153e2a4c05f85cb06660d3c543838f2576080c93689e4934b086c083810b150600b454f85a10b522a4c54785cb1c812146083823f156e09443fb8377043621445438203134a0ccc93688fb1356340a4d2c85100da08fc55b810704a21fcc03786870e921fdc0858a830f7e1ef42d493f50dcd214611f8ab7020e09443f987f702162a0c1a787bf0f7a37cc6b583288437041c12887130436) (ReplayFast.packedGroup 6 0x41de1c882f507b541be28e840d08d9419e93b88cd1b35413e02785aea08f14b43334f2d9e5a193a807c1c12381402e13686f6a0073afc68b85869fcf08e43634fdf8b0e3f4668b8ff49f0712b422d4f79881e236e21d88da9ecb4a543ef4f1b95ea080c5694f1580ee181a787c72715e93c1e06281589d9b103c7664ef5805a004c0064ee39d422c7276dc6730d213a865a392d7159139c65ee8b36899b13ec266852e9c4b449c7374e15845a0ca2703c0d9066e45026fcc34b06ea07c411d4df384da1c426dac3c11b69375e31c8dd18ef2206a6dac77b1039369e21d840f0a4246fc6754d8f85ca1e126bdc02d002a005c00989c09aab123c24884d50859347e0d88bec98e70b8c0454c6b8fce2b02045c02d01152eee016863b1fde00540098ab7808200fc1984ab3a4ea2b82001c23d00052abe38a8f0e87071ff41c14a418d9e2902555c6ed1fa11e0e3908e068f0300b40bc807c8c031e0404d87828bfb17f403c8600954f03648b74aa3866a4ac2001c7fd00052a7e3e48f1a91e3009c4784a21804e288254bc03b250d2a4e3e5914e951f1ff47714a8b8f9a413a543c039212d2a0e1a2934694870cf49734a41a2ee419a51cca2f2139282633a93b6940b0cd494947e7866e4d12378c33520fd1a163e591fc870f1f2c1c346038a1a3f7a176c67b1bf10a660538a3884a300ec92642238ee61b320fcc3e924c906fe14c86f0820f0b6c80140bf8a06385205bc1ef148102be01680150026005c4d740ad866a293a055cd55015100c60628030815300b40098017002a291204fcae504622d72046c02d1775022e00a90d480df172c036cc730f6101ae5b68241166500b60468ab7005a2a7c0838aa300de2a3c04586db155e1b4455386df150e0bdc19c87ab13963b4c73889cf10a601ac54189d527960ddc1c7837915662a2c30187f880d7041c551806f151e022c36d8aaf0da22a9c36f8a8705ee0ce43d589cb1da639c4036806b1526108c0df86a9003a0842035c107154601bc547808b0db62abc0358a97011a2adc3688aa70dbe2a1c17b83390f56272c7698e71138634d44e28cc700da027c24186a903ea08446d181ed15160eec5218330813f01ac54b8549005a2a7c0838aa300de2a3c04586db155e023455b86df06721b4455387ab138634d44e58ed3138a313c54380ab015202fc04f80cb025a03ac191856d0ade4c5c750874f07fe4154322854c813f041c551806f151e1b6c55783390da21eac4e28c4f015e02a42a883ff05da122a035c107154601bc547808b0db62abc3688aa70dbe2a1c17b83390f56272c7698e71138a02ac054806d00d614d407d8593152604b406580e91a3e00641ff808f84221aa2046c107154601bc547808b0db62abc36886df011e023419c87ab1386310c3fe878903f23c52045c08b06720cdc5578f651505022e047808d01161a140568ab700de2a3c0168a9f015e02a404f8d350c1a088c7bc8568815b02b455787e71566209405b409f820e2a8c0378a8f015a2abc76d8a930aca023c0468f65150603643f38ab304a2027c05780a9127a23642a88e4d063e0ffc17f83771af61a9c2468a8b22ea006400e81ef08c22e24430c787272d088e0168a9f020e2a8c3f38ab3015a2abc047808d0116310c69a80b7104a1edc55b8e5304822aac0758dd1176e1a94504832c816f00b454f810715461f9c55980ad155e01bc5478edb15263d9454180d904a2027c3de87f706960ddc5439115063d02b66da802d153e1e9c04f87e7156601bc05580a900da02b411182ff06061eb454589c51396270c4e689cf1972313c6638c871a6a330442980b7063e032c06c8a83140a2a5c4308a4302560d24543821105ee093c12383e307b6012c98f81c11dea215c2a688ed1be60ed2521c02d153e0234045808f01d6049c1208ab7176e38f4504c1ed1c4921860378a8f015e02ac0548861092128160378a8f015602a478385930259088e04f8c6b016f02b43d38107154601ac1bb8379151635ec05b8019041607bc0f6810501920d4429e9358816f35ec6a989cb1da60de454587e715660e2c1c68377015a027c0838aa3041607bc5438b891bae1c4c11140ad805a02343d3809f0fce2acc0838aa3015a02a403686a5140a1eb43898dd11b46272c5048a8b1da602dc86d83171c9a0ddc1c587f710622e2414781f104ca375c54340b7811e023404587ad139e214c4e6896f138634d44e28c4f020e2a8c35383ff005a2a7c2a8854d01b2036c18685c9176e14f454b8e251dea32dc6c7860f016d027e0378a8f020e2a8c0168a9f03ea1a9c1ff84231526281404f830f0616290c5578f830b9a35da521c02d153e3d946d38a83150e0bdc68f88f913a928160838aa300de2a3c353842315260ffc4708cc718be27143d68aaf1eca36ac541409f820e2a8c0378a8f03ea1a9c2118a930d4a374455583ff0e26436c04f8f83155d027e86d802d153e07d4521809f140a3d946d38a83150e071c06c907f05ee347c44588f91352043c8d2819d21ca3c8c3ab8fe69f07041c551806f151e07d4353842315260ffc3d689c5189e1534047808d0116041c551806f151e07d4353842315261eb44e28c4f07fe2edc29e8a970aa20c540838aa303ea1a9c1ff808f011a022c0378a8f08462a4c0168a9f0f5a27146278dab176e17244e189cf10a6)) (q (ReplayFast.packedGroup 6 0x10ac216807b276a1714a58836b0c021b643609058a9a318345a254cf8b962d12a66c2f904c20ccc1a494cd16aa2d6459583c716895336348898117a2317c4e58ea10f623ee45b554cb96da2d949128b56a9932c6c5929225163d531e49e894318862f447e987c7101553165a28b49271e2d2aa61cec7153e2d8aa60cb2b1b9a2cbaa5fcb29162a2cbca5ec5cb153d52eea5c849f27a152e62e283670ff152de2e58d6ea96b1a7c00e8427099e13542e2850f06d6117c36181f2a967297c6618c7d17021e7c3e4869116a552c629b842d0856135423d850ea95f127c00e94ad8a6e10b436d93d1105952ae1cd807ca953188c0d3866888ff11fca53c4d5084d5296199832ca94720b433354a19f72268aa4fc1b103560dd2a4ec43b08da307446b549b826a3f245315491a92247e2a4cc6f71326261a3b3c21d0ece1adaa21c0152885389633d8e24a92f1c9c70954958e262d641d087090e2a2d9aa49c339195f32bc5c15491987e1ebaa47c30711555236369948b84161372a44c34305ee5202a43ced312421e4c4ab846ca14f07140e390a6a90b2164024548391e60ed2807d00f07c1520693c8deea8ff1b4c363508586864212a3ec3a1091951ee2078f18a8f303dc1a85477878618b441154758e2e4e22a39c0f906a151c62a28090a8df3ae438a8ea2a8972ca458185210f6230ec82a5435835e0dd47d382ab051d29fe5678a7f16993fbea3786391fde2eee40b88131776160e11c83312896160c7f04fefa8de18e431d8fef01fe004c1e092f09fdf51bc31c863b1fde20741e080a89fdf51bc318863b0efe3fbca1a8974a8df1504a3794711046515c799853f00820cc2a38c3c107862054a1a80a90a7e0252a37cce1103e519419c83a507760f041e1916f286a004c4cd8cb199624382a36c9e7170151ae1c2858721960d7aa34c38d07c5519e1168330a8cb0f041e18016a8c708b4197545b8692516aa30c6d9268d517e315930ea8bb0f0c07e8330a68f1df49a3545b8786516607c832ea8af04043b5544b8e1a0cc4866876b289600fa386c3c30e1951561c783dca8a70d24531812ca8a3116476183b7077202a2a22d4412889513e63986c8a89b25bc329544b88ae1b32a24c6710c4a14b2a23c52d0ce151160da850d05ca510e00980171375510628681b505ca005206bc1c301ad50fe3bb87751de950f64598862a87704041e18f330a7e15040485439895a47f2805d00b06d950de17b8f46a86b08dc00a877d1f7d50ce0c081d2a863005c0098015003d50be4358857009950b6419881ea85732c48d2539f84d2099c15782f8a42b1de4411505d89fa116a731c23907820ca23b5c77d0efe3bd23b4c76b0ed1389e986921499b71d8c82e43d59c4e1ea21e3c60d0f8e172c9cf87e3078e1eb44e189cd188625bc7318ce6878f18341e383d519b6339a9cfc5cb0f8e18344f289df13d232e4621896f0f5a339c1e7864ea2e30e3c3e388fb13ca27cc9aa83dd1f9a35d414f939f02da45c29abc38f11f627941ee8d7503724d5aa14c71113ae041aa13c5430a8a26baa12c3db199a0c5aa11c34d069601427d0c3991f414f862f893e0a843209c65f541f8dc216741a587c0a83b0d14565541b8fa22bc2a0cd35904520102625c37706f22f6457b4a019d72312c500541785560a42a0ac3c12139504e0e783c3282303e40db540f84161a9a772c7631dca37a2a06c7591659469617b91a4a0971b1c82586c8a8170d5c37b540980a2122aa03c287002950162f88a28a8070ab43fa54018cf62dd29ffc1f10522026c7f193fd8d9a1b1c368845aa7f71dfc40e53f78cf64c726d0c3ab1b414fd611b82290dd14fce29a8537164d4fb645381c8a7c71b4405553d58d5210942ad93d18ff24f3e1cd839900f94f2e3fb87f3073632129e2c77d10461424366524f8c56493a9dbc2a527c54d961509364a763056c03e81ad073209fc1b653ad8f564db66228ebe805b00b49d6400d805a0032642c02d19094a3e016928e9f4700b47d14c5d805a31728b6c02d22d9446e016911a883b00b420e4fe9805a3fa200ac02d0029004e0168012802f00b400b4fef805a3fba2fcc02d0bf13b0e0168ec29e7f00b479f4bb9805a2ee25fbc02d17ed2f260168bc880a300b40284053805a014a5f6c02d17d901f6016807c977f00b45df4b87805a2e1a5e0c02d17814d8e1028bff054a0c5a9a3c4510d954d16016808b0026005c00a80430d954cd617782c90f314c7617f9318a637218c09c886ea62f19d49ea52ff8692420a97cc337248940c6016801720612e6601686350c6e2e6297bcdc717620c0437852f1903a31cc19852e9805a17e43a552e78cd619bc26b852ca5bb00b436a848d091216a402852b9805a2e1c38552b1805a0e6c1cc836700fa2ee425385c4a1a700b400b90d29a3f00b419686c91a3e1b1a7d3c1b51f4d46fe8df856e8be700b42f785f300f9278e3ac89e319d94a4e94385450a8627043e389baa50f2d0c932c7c7168149363cf8e10a3fb1c3c38482df051947de3bc83c322dd448e17a9122a2df00b400a8013002e25da8a7c2dd051945064c68933224f183467551138c1a3ada87cc50307f212ba875c01d09520a3a86ac6d70d8d304636c8c10a19b03fc198509f84163f8a84ec77f10453c1e0d58f06a137103c23650978da21b1a83fc5190f25) (q (ReplayFast.packedGroup 6 0x54dc52381790b89359e1d095112a3e0f141d0953707fe291c6b355378a86151404a4d67a9d2171400b8013011a35ec40c8621139249744dc89a30d9a172c6b38aaa948f005c0098a47085954d65ac8b2516ce2c4c5b68b4f0cea3722a99c62f2a5154be5b58d512a5d54c6a9887cf0f9a2be2a98caff0fa22d9aa97cb591b9a2d9a0bcc8170fe5030606081789fbb3f7457e87d116c954b64f38586a9ab53545b4552b818a040c0bc8134aa53150c2a2809291232d5c4488b64aa4f297c3f0552596ee161aa91cea725ad548669f951a9fa73f4c5b6442f89021354217551f88f60fcc21554e196222d945af9205166552ee38b85869a17297ca708b568c5f14dc317801d1a1652ec34f950f2a3e00540aa81b50b8a25ec253828b084e1c2c3688788aa3f0b84a89c28503e5543e1de83bf002952ee685862f074252ec0da94a8a9c31c545b254bb8b8a0554a54c3b7002940fea5d94e09fd740fc56c4d0b8c5e544c240847b09060ffc685869f0da21b7c36d950f12f6545c00a94a9036a545c00a81b10b0a542c3c4870b03e206c41d2832d10620ccc3f994e52a3a546c4f989f91972214c3d88ae515f62da417b8feaaa3b29bc3e78afcaa37202c404875913c5546657d8aed26262aeaa8bc2e505ba1c2a685c62f2a2611ec00e83ff085a0e84a88950f00f6005417287092a163f8468586e10429342e68595159ba61fe2685c1f5074a342c53794e1a9ce2db2685d4db1a162f84a704d0b9a162daaa70d4e116b1544e00e842b084e1a7c267950faa1e54460da81ad0b89543e00a808d2a1b0b740f9550b87860f0400a5507aa0e015457f8af51f722bda0bcc17902b1542636e805515d62bfc5778af715f25374579550780aa2bf2317c5370c5d53d659a8b611bda2c4aa75d4eb16ad327617f8c9ca9d737345b24ee394be161c56990b915e926167e789851ad118be317809b01320074a75869f1dc6127c255850709f614148e884270906121436886df078a0e94a7a8669145254160dc95052a0e2bec1bf94faaa0f0ce43d489cf10a65152a82cb692a072bf45b28b5f2a030ce43e894ff85fe5002a7ecae123522bdaa7dcb5d15ca2bec5b18b690fa20bdc3a887171e8d53d600c83a510721fe4a0b81f3042e0c9c190817f29f62c84a7a8d5282ff04c4099817f01d153eea7a8d5329f32bec5a58d7f159953d64e589cf17b6214ca7a8baf15c646a457c54f78cf61adaa7acb4715ee464c56454f396622bbc59693f7165d53c658f867b1639530e2e594c29dc718bc04d80991dc60f12a77c01d084e4fd40f9807b052153b66758b2e9dc753ac34f862f0136026400e8019074a0ffc31a94e9026e056403c807702f605dc3fc91d1084e120c242847b09021b4436f86690a1e1d3c3bc829103e6085c193832102663b8c5b48b4d15ce2b3ca15c33928553b8ea6a8d53138a239c7ee89c51396313c5ed8ee30d6e1e8c33d8cd706be2be2a75c62f0136026400e8019085a0e8403c815929d20f12a67d4cf163553a631a85c4a9cf1f1c3e68b649a172d8c5aa8b5d16d201d46858aaaa9c3536ca7094e717c2450e8a18b62a9cf2d4c3b18b50a9cb2dac5b68b25299a2d3aa71c7a916b9538640489f31e2e32e434a94d18f522d52a5acb5f168e2d7458e83c7165918be29b862ea9672db4a57cb330c1a2d32886d4d11655278e5a3860d165918bea5783bb003a00641d283ff13c61b6c34f86cf0dba109ca5a8a6300f2133c304862f0c3e4ed488687f90fe64a4407483650f661ed409a81f3042e52cca4a8759101e27cc7228de90d762c34a63c43b165d5256a4a8b34a9672d845a38b2d15c22d6c5648e5320be4692886c6090db61b74367910d298e1ee4a5994df96222db45998b65169a2d7ca6ed1411f9d52cea5d86db0d9e0e94a5f94dd2966202c4f98d390ada03ac19654dda9761b3c36d83a5042e52cc40589f313ee34e44b7856929ba10ec7728b0ca9bb1b3c5a38b1d20ae172c72554b3969e2c4c5928b610b9638ea886d4b316222ccc5b2910d16bd52ce1d294bb297e525440589f313f23a9c69c88530ad23b8c21d8b0715aa469455e549596262d9c8868b6093c752bc1dd801d074a0ffc21683a1085601ec26a93b508f61b54370860129961824317861f29b652cca6e87f9042a0ddc1b281f3042e52544f18b5316a22abe3e68ee493c7278c5708aaf16b552565748b59292a2a8aa6ecb6d16662d945ab8b4d0e2a1a446858e52a9671824a5954db93122d4c33d8b50a98f20bc64554b3874a52eca5989f1298e480ca6b54bb8f8e1f245b354af8a6e52baa58d3f503e552be1dd83a507fe52bc31785090a0a187c28693b52992383ca6c54afa9620eec1d283ff297614f4a5a848308f6120436894cb095652bca6cd4d916da2da45998b65169a39ee73d87a8a9b352fca6a87a9138a270c6278c4329ae1f1c7e58ce714cd535e5a7939b164953565b18b21297a2d2aa66c5cb1d8d532e9da86010a1d52d629e869f0776007421394b5099e4ed42e2860106d61b040f954afa95e199aa62cb310c1a2d2aa58c537077600741ff842d074210ac03c807b276a121423d853d296218242df861f0a1a5314a64c8310fe55316a6594c90136297c70786e504520be41d1837303de0984a66833306921e8c4c494c50fce2b1aa69c22903e552c61dd83a1003a) (ReplayFast.packedGroup 6 0x1e22aa3c3a52a8e56a6acc8b68aa8f0ce43d589c318863b1caa354d99ab20ffc29e85450b6e5364a8b93b50e1202543c454d9874a53645dc83992b4f20c488d55a58776061aad1cec7139156665b18ae516ba560e3e495058e2e1d449c441878182136cac1869f0a865674acc81872b06545c06084db07fe14dc2db8d5b0e121c3c36886df0f1254dc140807d0bca5412993d559166915862b09326ab4337d4577559f807a0982a82c5c72a095666ac1869f0182136c2a195992b3b14dc8e850cb8f960dfc8658e968b6b16d440c8708ab373a5c57d55998a8614dc0c395170182171c1ff85450b6e1c243bc83c32a1631cc77a9031294a01b44e44187818216cc0c3559795d2473c56855958bca01f2ac9cb0316522cbc7b98b2cab231ea4aaf557f812655fa0c3c543030d551e58f9547164949065908afb16c62d742a6867b05fe4902967cb2115f62b9456680d906760bfc967558f9d8e2c8aaa3c0751639061e29b8186a7ef3a9457c4d6796ca2c445998fcf16bd061eac1869f0182136c1d28d5b264e4744242847b09021b4436f81871ace178c29e93f6aa0b557c02a94f99d8e2bb29fbd53127ee546c4f989f91972214c6a9908715f5359e29e84db074a0ffca6c85e51ace01f2a15caed07062c926b3c82d0cde069c1e282dd05ae359a0c3c4db23a2061c2f185ed0b8e0ffc1e181d50a8a03a41d29547285653e4590542b9d8e2c6456b942b157d061e26d91d1030e171c1ff85450b6e5412ac4d47515c95416a8289c113922a7c4dc5505874a542c28788152a0a19ba0c3c4db0b8e0ffc3038187030653547ee83a52a8e3b1cac48aed06fe2c8a7e0c2811f820052865d0cb06b935c63e586731ae1563674b8af4ab1707d434a55878d9a536aac1c5372b0518beac38d471a1618baac4c7a9138a31f43f18b4d19f62b3aac3cb551ae22da2ac1d4450181560604d83c4aafb2c6c7638b54aaf326045e88c5f13961ea42a68b20a88b150c6ac518b96463b1c5b4462f998631f43ef889082f305f40d68158818303040bc95831cb614dc3174e5ba2ea0e641cd836500fa133c387462fab0618bc1d295872316151472d86db083226ec4e087c72af1396e8c581b50182560ca8b95870c5e0e94ab287090a1a511400b8d7b0f8e396cabe518bab0e0304ac195170d3e05e431783a50a861514ac09471012a26ec4e084a72aca47443689031015e1d648c555838a6e560aac3c3bb02f1560e0bc80c10c5e0e941d095110a8a5604ac187091032511428680172b0e1c3c1b287f8ab0f1824215809513821f1cabd95858daa1e22ac1c2e516e6024aac0c5c506d61c3aabec0132af105e629b8178aae721ac3968d9a82f303040bc95170c5e0ffcabe81b50c06005c66d86db2b0235ecab987f2ab0306d4009801722de18241d287cb2af655fe0099031002e272431094cd24b955f606081792a2e18bc1d283ff0a86336c24184810dbe1b6ca388545133626f4abe917506ee43b2abec3a51392270404a8977133626f43d48ec7139e172c429925d0cd206e41bf834307b9336eab28cdb084d55ce40b83c482f318bc060853702f1552e8ed89f2a2f72bfc3d582ff22f552e65aa8b6b16d23ee45ae4179874254440bc95370742005c2168cdb80f647f20bcc2e50e11030631781792a960304a9495730fe61fe41cc839b00fa133c210841b2972182440b8cdaaaf326ec3049578aae718bc0bc80c12ae61b3c36e8545077655f2723ce4700e955f681f8543284e27044dd89b913361d8ca3a55738c5e55cc060557b937a35144dd5579901634fc4de5573877655caabbc339189155d6a6b8b6c99b714f42a280952ad226ec00f89b9136e336c4d75573874a15142a189c1137601044de88f512c600cc01f87a9065a32e41999170a9772bec5b194bb16d155c65b38b1316c2481459a556f8fc6172c7c68b1eaadb2d9c5b68b2516262d847b98b4eaad72bfc5b6954f0b0d555e5908b632aae2da2a5bcb6d16ce2c945b594b7169d55a63c380a8aacf0e0c57e5565899e0fd421355638eb22bdaab0cc3f175d557e57d838316d50306aa5862f018254a41e2555d95f60bfc1af555b95fa0e0c5b6555987062bbaaabcb0f16963dcc5ae555596d62d8c5878b3116ba554e03a843b2aa3391c17640018002282aaa7c71716cd030629b862f07fe030440b86210fe652f62a18545138226e44e494bd137d55364e089c9137e53344de554b813225eca88516785fe459a9fbcaff16ce2d849fb8b6aaa930ce4a005547825a0c8c09a554580aa2bfaaa1c2ff22c503060bc869f0c5e0f0c2a18545008200f401f9543065a1714060815900f205dc21391d109061b7c096835082f314dc0bc554392f60fd404a554188f654eaa9fc5892a7b0d2c3df553b87e6116aa9cc0c502052a8e1c78aa2aa672be457a938f15f5359e1cf82b882f318bc1d081792a6652e43f988171ace20aca9d4d6782f20e84a998d670c5e0ffca5c87f3102e1824a8888310c3e54e4a97553b8a8654eaa76cb0d29da2d6aa9dc53d0a8a29caa99c1790c5e0eeca99854308561b542a29427138252844dd553387fe54caa9cc017002626e491289a2aa6715142a18fd3807e26f402089b913460cb4199938e9acf0edc0bc4a4796ce3f4c59a8b61162625e46018fce82f30e84a88862f2a66359c1e283a12a22)))) (q (q (ReplayFast.packedGroup 6 0x2ba42209138abe755942138cdb0e121c3c8ef8079003257cc04c8788aaeb1ea44e28c4f2aea1ea44e18c432a3a5894a8d834307562b4ab12d51d0f62270c621951b07562bf45798aed078e2bbab0bcfcf15dd531e5ad8b0d1aba531c23653ff86c228661ae8199027d072e5a38cb3160d033e06787f30ff2030429e85450396286465590330c1218d440995412bf64ffaa79cdd3084d4ffea798afb16c62d743e8867b05fe240c4a593fea9e7354c4e18d3527ff4ffcafa80eb0ada2bbc3e894f2abeb0cc4045961500814ffe59789b90ada585c00a50c795e62d1ca808b48a067208caf285c4943314dc61e869f01824bd4b0286df14321c242de882294335834639801528f1072e61e80cf145214dc2a280c10c6e4ffc04888231ed257d429e874f0dda14dc3fc83770faa1a7c34380c107fe1b7c210961d0e1e07cc2e18217039628dc53a8aad15f62b945a58b5d16420bdc19a82ff25062b3407c81b703720f8c47d8ea711ba39142a8854d21ba1adc06985c90cfa44e20e5c18d1aa60ce44e78853218e041407c81b70372072cb11807d0526586c6a989cf10a6270c69a89cb17b63b4c4e28cc7067258a435b87a3184e28646f38ad6943347246a58ec7143242042b691452065586e6f38adca18f354c4e68cc1138a313c1a8832b01d60bec8638b15299b381c56050c79aa6273466083390002273c42989c31a6a272c769856d17463b1c50c8645053f1e6c14f879297472afc83c8ad694334724b018ec70b9219140348793133e1cd217dcb191b562b12067cc3d0d3e03041ff94cd012e063431b93ff0dda3da429b853d0a8a207c41180910e9e076441986432c36120c24086df084219a417d961d037207340d281cf03e601f410b829305720cac1bb8333019e2da450c8ae6819f431c51b8a75155a2bec5728b5d16422b343e582f71e8e0f8c39688fb11f23a9c7228c7d0aa21adc70280cf1745431e3d489cd139e330442980012c46431c6f38ad2a18f1ea44e18d35241e273c42989cb17b63b4c4e288e718fa1f2c4f087e309924724b1296290d6e1aec3d1844306c20d7cb1382c7218d58a66f38ae0ac4f0d841af82c704ed58960b391551b36352c44a90c8ac47379c56c56218f3e32cab0fc38f109e20d4934561d8e0e0a042e2814900f9586e06095f5aaca57d43874c518a4210ec9cd8c5108d9577e3e595deabab2bbcb038e969b7b2c3c5a58b5d1662148421d8dbd0d754ffe31b809701321a7c29b853d0a8a208c04887850da21b0421381f300f64ffaa66c537299955fe97b8b7aa99b30f434f80c1299a18842a288232c1a55fc2e2850718e65752abfc15900f205dc2138483090219a2a66c0c107fe1514abf92f5299a1decb0cd5dd2a515336818801524ba35eca6689c8aaff14f42a283ff285a182431a94d52afe1ea400a89c31a6a586cb0c8b32ac3752fcb0cc56d2c2f03acb0ac2330661584e58e8b1519d62c02b08d4f716c9583e5a48baf168d58367f19528ac1703646a55609a0562a72b03cb290b962c52b02d56519b6477c00a557f8c6a55fc4e056039a9605c476356018f2a57fe17b8ade987b30f4afec5372b6e545421655fb81523f845224ee38fa22b2a61ec0c107fe3b8c29b85451ab210b4215842f074201e403d84830e121c3c8ef91fd2be630f4afcc6232bd130f604c8c3d0f1218dcafa55f78b962d1a61ec7730db230f2afad5d90b8957ce0ac94070a1a1712af3cb1b2bce2c8a8efc70905be1c3a740c0131d013a7e5ac91df1d3d5286a8e8cc49d0335ec05780152942510a6a8cd511d0157c611381f29d03004c6bd80af002a3a044d155ef964636ac5674209841207caaf6c0970f1157ae3f487e30f963c3a13ec77b04fa1c2aa68cf691f6e399c31b881304461c2c16d80a8987b556c02a955f15ea2b4c78d8f0f0d320cf461e4ee387fe3f7468585370a8a3564216842b085e0e84a8f807900f6120c77186d929b618bcaf486090c425342af4c5c50cd2068c0ac462f9a1618ba771c5450a6e1b94af48ee30c42188c30f95692a523f8410a8fe2abd317140ac81a30cd23b8ea6a87a9138a330c63e8ee329d55706ae09539845a0ca419883492a7154be416866d0346074aa68d52f2786201c4f98f1719721a44a6855e79f722c72317d4d50c5e1ea44e28cc311221a44a6755e58a0e25eaaf1c8e706b556fe31195beabc32bfc5b68a6f2bbf0e141b055dda80e1c2aaedc2810e1d57660d58153066207c4048547986620ca4a3c803eabaf041c19855d58026003419855d395d62bbc6758af6aba32ccc5af95cf99d62c42ae6c60d1dc9572e5978b492b72339aae4c32b065200fc1198ef4ab8f11042b455c584a60cbaae1c23906615706009800d01160cc2adfc4830902199aadec3ab15e956ee1d58afcab730eac57c55b78bce3562adac01302b156ce5aa8b1b299e3b1aad8cb1f00de2d22ad2d58d0fc63cac66b559d95fa2d348c98acea7871d643a98b5a8183150c06041878c3e143a060c0c109b6061c9e1869f2b394f0e06084db2785551eabc95471636373458f5547aaf255f47638dcd16c55366141870e830f150c0c34e9f96b23a7c5b641878a6e061a87ad0f516553ed631a87791f69061e060818709b6171c1ff8d591ab61b4436f95a529b217942f1807d2a8e56bea8b82832b5b1c2c38795ab8956) (ReplayFast.packedGroup 6 0x2db45b08ae916ce553c3a89436aa8314f434f95412c09187634f882d0da6151429e86670c3a182430f95412bf25812a89d51300295816afd960d2ad157e638491df0e9e434c6bd90312bf2510aa5ecf8b1066399c40e881f27f652f43be924f8c6e00527c5c5450c42493c2e28f69104642740aa874f002a434c6bd89b9051e0bdc3e487171f160db2afec015050a08cc0f955f98f8e0d0c66255f7a76a0254af9c70923be1e22af4cb631a962c7a006d2a72bfa0032aebc0552c5e2bd456995cd8ea651baa84d15f0205541e10b80552b9929de04d8a769e0f024c04a80911d0131367dc8af4801b14dc006406f989a2ba2006d2a7001a01bc21586e10daa541c03792a70856120c2168079074210bc6ac80c129f20cac8af8f070b8a187c2a295c8a54f14dc03786db0d9e1a7c00680c123a2356caf992a6a9f31ed41a69266a54f135436d95651ab601e436786010db614f42a2950908be061ca7c95e92bf24a9aa7cc7b30f721874ae452a7ab9257d41a6938c801b01bc953800d0d9e1b5429b842aa54f01bc41285370fe61fd426d8d5917723c6615991d09ae32d444ee8ae0815b1ed440e400d8a6e030403783ff001a10ac37080ad1ae22bd478d8af715da19cc4a24d719e322c6c5918d7116393c6678c8b5716be2b9c33992a6815b1584b1280ad16362c8c58e92cf95ae31363938a04815b453405685cb16ae2b9c3398203189a2772056cb4d168a02b456e400d87fe030403785610db6559434f91d10a7a314403d800d259d31465758afd15e62bdc5768c5115dd4b3e981854d259d4c0e4a18ea71242279474b94f2801b01bc0608561001a589261ed14d163922eeb038b32801b01bc34f91d100f2030436e86db2aca1514074853d09aa01ec2b083ff259e453445d8c3d0f661ee44df881f0656460c31b863500194b3e5918b01163a2c6458a87cb0876148417f8e25237e2c7c07595d70e1d22ee531856107fe453445d8c3d15b94536afb8b5e9177117c2b083ff117630f62e58b11166653cc21d8521123a46fc62780eb2bde0d3419548bbaaca356c1ff8b4d160e2ca43e5837f08760bfc19a8e2525062d245628fb52c0a0d348af81308ac320a4981406f987a01bc8a685e71ab61b7c36884850bc615842e383ff0a7a53e451b8aad15f62d745728b4b16422cc417b82ff066a0de4967854d127a251c69a88e310a6253418c83e323520c440fb80cb01a606e41d38a97117604b2a7ccbb90bce171ca7c85c70a8a16dc76389c9163a576ca808b1e9adf35bc4dc563d982633aa7e8cfd11d2d58ee74b8d171d7d563e3ac8ebea9fb29bc3f1837f25d62bfa8a6c06f0a6e4532a79cb5f16662d347678b10a29b171c1ff914d16d22c842a68ea713ca566a8a6c5c729f21ea48a6958e9e333c6474b4fb38fc61f7c38b8cd6819f41f402381c880df033c61e806f0fe61fe47d9853729e54ef65288a8915d62bdc577916f0eb2354c21d82bb1396270c6978bdb0c2a185c65986bb011219fc9de4fb386ee1f541ff84830902108c36886df106214f4aaf8643067250ac3d589cf10a63ecc5da87592b7e53f25dac3390f56273c42989c31886272c76989c5189e3afc5698aef1d8e36acb0182f7146241541f1930d03922ed42ed4fb386721eac4e78853138634d44e28cc728562ad451f8aff16c22ba459a91a91a96253417b83a9074e034c0fb83e3152e06e47d9856882330ca408c8330987f30fc659563987562baab1bc16d07c505662e2854502b158d64e289c3189e310c40396330ec62d7c58e939b168d58ce5b28b4927362c7aad8d5b116c955d640595752b7158c684c8c62ac57022c77a832eaaeb1d8cadf4c358f52054e61a90c282531c5c3ca406f8a7a033c0a9806f187a0304aba81290da614dcab2842709aa01e4a7793c308be18047ee962b1cee18242e2850f1e0e1514afa562f87062be2094cc3d01821a7c067806f02a655d429b8128ac5b031401f4633983a26c2094c3ff105a04a4a6a86330f5104a621384d500f2559437481291e0e171430f95412ad208e4b0686cc8253570cab4861f0cce19b419581290b6155d6067806f187a0ffc241848108461b4436f9574ab23015457955759fba20b4aba86670c1258b49e1880713e632e4ac854fba9f62bec1bf8b68ac5b3f7457f8b6b16da2ba4aa7837f06862782ae6caf915e62bdcae68aeeac572bec1d59554ac4b2bf457985cb15d9585e1d58afaab7f0eac57b415380de033c61e80c10a6e054aad0caf915d6585c57b515f8366457aab8d4c516d518ce7ee89c5138631f462186332ad553beab88b6aa2bf06ac2e24633ab961d4c8af4153812e1a7c0a986df29de51c20a9c09912f6025c7ee869f07fe5684a77809102a603f42e2832b0c12188c319833329aa1ec4a5b89c3188636bcae555a1905a0ffc36895bf0a7a55d6aba94d4a2bf3afc57e95a115e5336e5b58b6116262cd43d4843b22bd187631185c5034619b2037c61d00de030429b8fb72aca336cb02870f1e6657640d985c48c3b033c03785372be501be0678c3d07fe120c24084230da21b7c30e80552856556caaf833900de2bca30ec82d0cce1874a15955b264e557c76385d3067218243d489c51386313c6638d35192615b490785691a96580c059962b15fe0dfcb12562b8c1252843a785bd0e11589655a8aff16c2)) (q (ReplayFast.packedGroup 6 0x121424180790742151429e80c104aa1fcc3da882b1fa603a40ea8836885f151452542558a6e048412a847f170a10b403d842b0dc2085403c951f074210bc2a2800d01823c1c1d1836f02aa3e2a41bc1351aa111fe0908537170a10ac370842d00f601e412a800d01820ffc6e08561042a14dc2a2847f106d2e1629b81210a8a003406086db2aca2e1455bd3b5156d2e1609085370d3e474403c853d0db655942a280c1170a1fcc3d987b5105603a46c58fd3a2be0caa6c5c1d529363546081832a970b048429b869f23a2135403d80790a7a095436d845f2aca003406083ff04b23544300903f0a7a14dc6c5956d29be52dc9e1964121762e14819815506de0dd41bb8fd2a1772c348898b48a0673e2c1bb85370a7a537cab693c3170a56c42df83751fa709b45f74f8b86de3ddc2df94cb2a25362eb2281872bf9354634f847f88fe1ed41d18f771c792fbe3e4871717de3e325c2d4f10cf658fc5af447f903e207431a8fe30f0909662a28ab684ab1b3c36a842a8243003423f87f90fe6095429b81210742151412c87090e1e57dc40993c484b3095409086e5001a11fc29b951f074210bc2a280c107fe3f4c5c294c90c0259140c3964d002a0b4c12c825305cd2e161ff854502420954006847f1fa61b943fc8537074203049278b8503e6097471e4b8584521b92317c20315cd11fe12a8537024210ac24284832a3e0e842178545001a03041ff86e508fe3c1cafb86010c5e59140c38e812c9a0a14113825905cd11fe29b83a10a8a0ffc23f93b523be3ed46a889bc88ff14dc216807b00f20ffc819847b29b614dc23f964d013618d45c28b6916aa2d8c1c78aaa970b342c5c28d8b2b652e1633481d307460be47bb8b778692098223fc2d307460db223dc545137a010401f89c1284e01c44dc94a52c61095629b8121085a01eca8f83a1085e10ac2a2800d01821b6410a82550ff211eca64847f276a51e223fd6450a8a095c5bb960488f714dc216807b08561b6410a951f0742151400680c129a211ec4d18a45133626e43a7946e84ab048429b842d00f610ac36c82150906547c1d0842f0a8a003406083ff04aa11fc9da89bd134627044cd87a90e4e42ec4e2447f8a8a095c5c296050a6e11fc317c62f2b6511fe30f94a284af024c04a80912ad109560908537085a01ec21586d9042a547c1d08545001a03041ff94d11f1611ec4df89c929862702090c54501822adc12b94c7001a14dc12a84832aca14f42d5964508fe1a7c2a280c1276a11ec09095408c3b479c43741218a7a14dc2d5861f0b6220b433681211e65095e2a280c1156e003434f8255090614dc23f95650a7a16ac12b96450a6e559400693b50a7a117c213807b00f2526212bc53d08be59142a28a2904ad09562a280c1156e0954a6385370da2109c26a807b2aca1b4c34f800d01820ffc9da847b0c3a52baa5ecdab159552dea5f8b32a78b0da42e2447ba06611ec7bb93c52a2552be29e853729aa1ea44e28c4f2c66270c6218c7d297a40fca5b8daf1b7a52baa63c5450da60304a639479808251e2a63c00d0ff214dc368842709aa559434f854501824ed423d94c92c8a55045bbc61f0b8a0da40f986c30d82061a23dd24f06ea07cc2df86c11045095634f8545018211ec12a8b77156e14dcab2800d276a591421384d500f601e429e845f293303041ff86e9047a59340c3874f07460db413694c716d22c3c5988b5d16c61f2433d8fcf0e2e5262a63c7a9138a272c63e8cc71da62f6c6b394ad163e29c45868b5b2bd22cbc65980d30672587aa56c7c91b7b0e3c7c64b7784aa151429b83ff2a9a14f429b825508f6559400683ff276a555c3d489c51396313c490963329e652fc5bb8b1d240a2c025bbc7a9138a313c763939b229a481458342558a6e11ec21384d50a7a117cab2869f0a8a003412a8a292c8a095e37495f70c02061cb2689bd136e593ca1342558a6e151423d842700f203a41ff8255137a00f44e4803f0122352c06c81d5025a26d212ac47b0d3e14dcab2800d276a14f43fc8545084e01e407480c107fe1ba4a649033249e07541ba81f30b7e085c12a8257104604d43a78dbd0f5227144e58c4f12422f6c17d94c729ee2c74240cdab159111ee29b800d08424f4434f800d018211ec24086df16ee15141ff954d0a7a0ffca5694e5296a55849da903f29aa56c43d486092c6956c62e294cb02aa57f2ab0c3ff29ca12542e195e506ea3fa4136903f29aa4f0c3d489c52b62264c33d86fea95b50b42de85bf276a0dbc927837496ef15140608ab708421b7c240869f001a0304ab094ad0c3e188c5bb54ad89020034a568666aac318843348823037257949da85c5029e01f413f836d03e60ddc10b965716d22d7c5b295610f51595eacc83390f5627144e78c7d10a63e3cb2acde715c55796af296538b8659461458374ac9f007c90289b8ac9b00541139512ac971d4460656498b962c7a819c1550c6e40ca41bc9c9135e268c4e089bf0ce61c9c41b939aac8f0bf411982e68c5f40fca6a862f0f5219d44e28c4f2c652e1604c809702aa1e1c1ba81f10d992dde00a828517092aae5558b771bb156c65b18ae3068656c2ad9d5b316ad35460488d50ac8b055431185c4ac8754a4a9b8784a49f0da4142903329d2493ab20cb1d16b658fe8a68a9eac0f54a414755f9a07e) (q (ReplayFast.packedGroup 6 0x7c42bc5333870a0bfc1ae52ed871e303a961c1a1150d487e29b8b1c9bcb1a6c0604dc1a6da1ea2382c53d15dd17a612987130d3a370439c928f0e7605840a7853d0e0a1b7c2f495a906ee37945ae8b6b16d24b0c5724de58672354c4e289cb139e31f46638ed310a6379455a8a3f14fa2d845b68ae90fd21f8479182f7210a13043d0879507c61bc4167875b25d937964e58ed3138a31f47c38b5f15ce0bdc3ac87948bd3053c2e381890bd255b41b783a51bca354ca718b6b16d22b941c792c29bcb271463e952f1386310c4e28c7d1e5252d4a5989718eb2203a382c53d02c21c4c6f28705146e29d45568b5d16d62da45878b31071e1d643e38fcd2582279c4ef82f505de3b4c6218793146219949994705829e1c4c3828b6116da2c4c19c8b35071e1eac4f089cb13862f6c69a954d0c1233aa382c82d12e22d7c5888b330eb2354c21d89c329ca34bc30488030e0925c60a787130f8e1c1430489712af51c160a785c52b4e1c0438284ab03023cfc296866d074a54826f2cde516ba2dac5b48b0f0eb2487a6f2c3391bc956a6ad386092af5487e2e3956d1e522d2c4f38521243d55ee2a2854306e60dbc14583a5252655eaad3c5c50e0a0dcaaa6c79f0b8a14f4949870517ce53d26f2c7ab138a31f42e3956d1bca54be95d8b6c9bcb1eac4e28c7d1e522d7c5888b4d0eb237927ebd3c3101109662a18b8504b1370681f82530e263f5c36f853d29de55343a5807909a6137c26c83a32a5e3704304920313e627c47228c7d1702359a6e0c5450c0217140aa854306d654e422f95c1030e3702aa6c2ad056e54be29e836d29de0e949e1955529ca1ea27ebd03f0e260d4c3748fd7278655343a5807909a6137c26c95a90672331430485c50a7a54bc81f83390f5633144e28c7d170252caa97c82d0cce1694a97554d86a63f5caa682ad056e0db27ebd03f16d62db457483391fae1eaaa6fcb1120cf2c042e58b0684a7003483382530d52150c1738bb922ea0e6c03e84a70a8a57da173c2b32b5e537c8ba425384a60b9c17ec6df0a7a53ba129c00d0d52094c173820b2c610b9e833800d0d52180437482e729922ee415995a685cf274c2f187f907360e6417e807d042214ac0f684e1093e0b9ca54c3b92951094e00686a92c6a082c129825d0a861514b24c03f065958d6833800d0d524f0c30086e913a658d410681ed177253243fc837707360ce417e807d0f5614ac4e189cf09c2310c429849f05ce0e94784963fa10a2b8ab1ac6a904220accb19c7f92236178c41856178c1e33aa173c37505ce055400a55a384220acc4e9836ca0cf419cad196312c2e150c2a289baab474ed414595a3094e12ac385820d00fa1e240a795172ca158c62a1961f8a8a26f2b0bd0670f52585c2a18545252657dc14584ab0b86587ab0bd067001a270c62186a90a861514afb84ab0b86585c145961faca21c2ca8b8788ac2f150c2a295f70956024c01f89af0f121d64385880913a60e949ef55a3a76a0a2c0f984ab0e160b8c3c45067a07e568c5b6961716d53f5e5b38b610ea219ecaa78a3f156a27144e58c7d13263b4c5ed8ea51f1a3f5c37b91cd0d6e05cc25d9066ac2f2d9c6a38dbd98fa36f268ecd1d1011581649688d4abcb150c12c55a3ab461b7c9e1903f2bca0e9440489f319721ea429e9554abcb568cb0295950416581caf25605ab460034af4c20f0d5157961ba95b386da56c60a792a6ab47568caa6d54d2b51568eaca89d306da49fe93f8374ab3355b42435595801a1aa2243c66d090e19aaaa6c3a52a9936964e98da5042140c60099030aaeb150ca3854e59386310c4e58bdb10123f2c3cf94e4aadb1784aca4f1580f63c52aa6c3391aa6270c65c8c432a9a01d45528a6d145e45c45af554d955229c4519917116c90ae67bb82b8a54f0acc1d14da585660dc2303cb5d05da2d8a216cb13235e2d3a006c537001a14dc06086d11b490036a22800c8183003426d85370182150c21642b9857208ea060c0c10a864a9a060c69f0a6e003426d954d0182003430395619772555e2dc927caa832c642908b008c0f14dc00684db01820ffcaab86df2ac255b4aa08606aadb1794a6f807caac3171c8c595991aa6271463e8d750f92544aaabc5371b4b003426d8da4aa9b150c8e85541829e06241b7551fa0620054ad1551396c63b1c58f4dc18c02117c2879443002a02bc92e9431278626dc4dc867b1b8153965998b1119662d7aa6fd4d90b7649f2a6ac2ab0e1d534656b8b1f28de2c6a76aced512d9532e5758af31c762bda16dd5d72a890ae616d82b8a98f07045bd54c3a4ea2792006c543001952fe1a69508a96f303457354af9fba55bc5a48fdd1f1940ce6859032a94714343c3503396ca2c445918b5720662d32a4cd649169151e65de90b915c54f1646e91ce9a07486c14e8d02a49f56e4adf8de917b6272c6a99616a44713243f051e7aaea201a889c715206719d43a98ec89fa7080c56b4f7196c62d5438a8f709f1730cc11042d5963e2d247038aca85730b5415c4f7196c62d549118bbc9b8345046594d8b8fce27226a8c3690e1d2e16114832904ba07ca55bcb6316d22aac5aa48378f9a3312242c15506e9120e6d787531ee111fe284850d0d990956a8982350029048613f81f2801b003406085370a8a2e141d08ab7170a14dc21681210856) (ReplayFast.packedGroup 6 0x3f2c1d68e58ad5317842958666ad4f3ee459156a59f722ccaa47cd9b291e2eaab51cda321ba28842a653ff800a0c140ee93fead4334545b5569f85ba0dbab4ec4950b895a6e17f8c52ad33005c92e5697ab7a01d2b4ad60b00913d763e68f5cace32164b38569385fe22b2b48c54513915a3e1878d4aad1b0de48b383df038a04fab45c37906720f6ab44c2ff15dd5a1e17f8af2ad0b2c0c3068b06ad07029c0518654ad03029c0508a95087611cab3fc903138959f69b98220acf71a4c1858902acf31f7c2c39624acef15144d15439803a50e2b3ac2ff115559ce33988aaace3012423a566f9d2e2bdab36ce9715d559ae74b8976acd3129c9da56679392172c4df566583fa0342a6cc5b729b1598e3e389e522e259861d69284acbf1db422186b4acbb085c194565b87720edc81856598a7a55c2b2bc04b049d593e1838a96ac6b028c05283e0ac67004c86955e189ce1ad2a55d5ad1f4252aaad6c36f06da053c9e955a988221a442648ec6a4bf1f3c92f47338e660e447c3559b81d6043aabec53d165155ee10e876f23f1462e5918411231655562648690a7a70a0c03e4db3939e214c4e28c7d072636cc3f153bd807600e435c53758ede4c6e1d68808a4b3129c2704e5998fa313c3e38b1b14d22a8451592590ba655f426387de81830ffc72c80c0a50b38149ba52598c2e2dec5d885d526121f8a927c53d13c546b684090a1838a1952277c4ef26452f7e3b187cd0f5652444e289cb13862f6c62182ed00ea13cc1d681a1011222f411081e512052ed61f6849894af036c382c38d063d17a60d1842f82ee074a12fc76d21410966075811284a709645b585e91bca097c39b82530d522bfc0fa82fd9aa62f7c6d1425f84b20bf412c8ae905ee2dac5b08b670cf61d446a989cb1da61e54389825315fe54c498e42598bd2379438282590e6e150c354825f16ba1d642178a4b8416587a217cae515f646b475f425f9bca17a412c87370d5207d42a18705176a08f436f820b041e097c12e91fd1772129c8ba807d06ee06140c085371a7e47f42558a4b085e1e843e7897727a65462525c74f0e160ce48a7828d0f56292c04b89c514ae331c6d193bc885f20241d2842e976b37942f482590e6e1aa438281f50e6e1f54b19837705662ee43f988310c8614dc19c89d3042250ac385870f03b2354c3a784ab0a7a27144e589c30f122ed46638ed317b6310c15d802923923afc57b8aef063e49a451880d324732a5c35a425984b22d8c3828afb16ba4f0ca9883ab1d7e27cc4f889f513f239144738ed310a6181c6f48aad14ea28dc17f916706f246a41ae8ae5058a078c13786df04422c3c619918f08724c6a8f3cbb90ff139de75f8aec99b72d246ae879284b3336c9e187052a6234544ca89f31fae39dc1d295bf2b721c4c33d86f704da096273bccdb0e0a54c47eb95b92b7e19ec36f963923ce4f0c2f48de51cee20c43f995e9177139de3218d0903423b4c5ed8cb30d6a1adc01d8439059647244214cdb8e0a17a43748cdb0e264f0c6a989cb13863b4c62187951d7e0bdc5694cdb88c64f0ca9883392c6658bc6a98e7706ee272c4e189cf1da62f6c621885323923f5c75f81a1249e56fc1658a5115a619ec35a82f720aa13cc3ca83e3098621ac3249226987f0264311898a8e0b17a41298c850736053c39b93c30e0a1b7c29e836f074a555466d879f0f9a2d6c58687a9187e2cba66dcd3f250a3f5a382c5e904a632141cd814f0e6e4f0c389870516ba2d8c3e6867b06e60dbc13683a50dee01d4648c99713e91c169e1836f06720e943d589cb13863b4c6218f09181a2b8a2f4c70524721b7c5b685e915fe1f2c5b58b6114fa28fc55a8de52af60bfc29e87a9138a270c63e88e7070e161c74b87130e5a324466d874f0eba1d6c385826d2bc24ccc0cc81671765336e69a8b1316c22cd466d92591d5948e638285e916c22ba45b68aff0f962dac53e8a3f156a0bfc19e8385181e14dc3d5942b138a036c0698c7d198e1f843969239227155ee6b6956aaa9b17542e98d9a8e0b1c14acd86df161e2d743ac85e915f62da4a8e8de52b5214f4598843b2af627cc4f88d391c8a31f44738cb30d7619fc10b954d074a0cbcad5c0eb1d5956a61998ebf2a4227c2acdc7050bd20e0c57d557b8e0a17a457d958f16b955660768a96a86f0dfca1b554d95f62da45568a372976566c1c386ed0b0e327499984c90e26059c136870b0e1e219c25588d50f120aec13b552fab561c2aa50c0f7007d3e7e33e86b49b7b043427989ab1c8a0bb2382c5e90e0a36f436f955b0706547436f8de515ee2b4c3ac833d29421eac4e18c43101206847cf536d8af24db411995ac9f3f2bdc569833d0f56270c62189c518fa2a245288a130a7a55643328f9f216b1c4c7e64f9f98fa4cdc35481f513a63e7c385870f09561e2415d8b7b17621cb45c04dbd8f5217a438286e9216a54741d582ff1b7954866638c7d0b0e301ca72c71317ad42d611e951d15d61ea457b8759151229444e589c317b6310c4048807034214f4577843b1966185435d867f059620fa6dec9c31886202485a89c518fa32e41c285870e263bfa382c5e91b7a1b7c382833927864eb2382caeb15ee2be490287049b7b5474aad83832c5e2b4c19e87ab1b7a2712a5ac54512ed3bfe47489f306ba20241368efea6db))))) (q (q (q (ReplayFast.packedGroup 6 0x4f0c4e289cb1386330c6278cc71da62f6c6218cff23924ef467a8ced298a0cfc9b9924517be4c4c6d587a10812480c50e8fd6a49f3f2c12994db018239642e385e70bd6178c9a4924f15914d269e193d72a624d2455f8b1f15da0cfca7f53d7a79e4f5a9a4c7a9138a272c4e18cc3189e264c7698bdb188633fc8e493bd19ea33b46be8acb0f9a1c546e68bf31eba01d489489a108120b149a456a9a7861ea44e589c31da62f6c62191c9277a531419f8d7d17bf2f7c58f54c595960ce45ef53d790621fd27e5c00d0182396412986e31f962b2419f87ab138a4b8ca648cc7189e534c29b8b1d1b564f4457b82ff05621a347265315867e1f3c17f9315243a36b498293131c9a0a8488352e39592171c2f3924f9afa2c727e5c2530dc61b9411e8e59018200347e5853d249e534ca64524f8ce614dc3d489c51396270c7698bdb18864ef43fc8377279e1d6467691c91d7e2bbca8c8a312cbe1e8441f4fcb81823f2c72c504d9b2218345624fcb8bc61ea44e788531386310c4e285e70b8e20c45cb8fcb17262c648ca8aeca037133429785010e113dc614193d6972f17ac9e787f4945b1f3c82682b18f9e406a060c2530dc60ac40608a75155a2d745b187cd0e2a28b45a58b970b3e164c59094c51ee2480c4f989f715163c5c4b7830317fe43645104b97945a03041588b630e2a2d749e182530dc61b9402792e32cb23d72516c0c105622d8c38a8b5d2786094c37186e5009e39642f185a525c63afc7ae807515f618241d2853d069228b41b693cf0a565aa43f6800d09c25ac42454a2d8f9a09b415382d317e609844ca82171c8a37a2060c2b12786030492780c1172e0ddc12986e5047a1b8c15894db2786013c51687132b5a14dc01381fd040a354c19c89c51396270c4e796b7292249ec6278bdb1886214c2c98039263e029c67a8bdf165e139c5a48b1f14620342516c0c110622e5c12986e50dc60ac4a6d8e59047a013c9e18d531386310c75f87f30bd628b49e7871515f1030612986e308c60ac4a6d93c30c8603045ad83390f9a1c54b6140c184a61b8c2d28b970dca0ac49e1804f1cb25ae438a8d53138a272c4e18cc317b6310c0608ebf0a564f3c57c4b9785624f0c5cb96cb249f2d6c19c87cd249e3312b65c2530dca1b8c72c82b129b62e5c41887f50e2608f49e1804f0fee28b62e385e717720a4c6a9833913862734b5b949124f63844621896f0b2600e4053802717be2d2458f8b2f0c1a28b451890d9101e442e1d691c0972f094c37184630562536c9e18643172e1c4c8858b5b06721f34b61d38f0f5649ec66289c5097e13a44c985230dea24d44939322a2171c4cb5c42b19cb2094c37286e305622d7488596c310625b145e096c8ad8b1d6433996c4ad934f3cb63c5eb0fe55b0e02785a52d8e5b0c5c356c78bc61d64339800d29a64f3cb62cafb2d7b1f3c17f900d1d7d442e1588e59221620c4b5a8b870bda1fdab5ac7f51cb1442e5ae875904a61b8c372804f1cb2178c2d28b970e262e1c8858afb1d7e4b8e4f989f51e2e391476996b4a217053cad3861f0c4640c41448372972f39642f187f885633964885837705621c4c5e0853725c6094c37186e52d7a1ea43ac804f13963b4c5ed879519da0d247aa42b1856220c45cb87f31cb10ac688583771cb20ac43898bc10a6e5ae497142b184a61b8c2d2910b06ee2e5c372804f1cb20034a6993cf0a6e4b8c158839d2d8707440c2834902694b8e5528a6d163a56fc57b83390f9e4b8a158c7a905620acc4e58bdb19da085c5bb56c1894e4f3a885cb971cb2442cb5fc8310fed5af60fa95ad2d770bf457b55ad8ce6384a885cb971cb2094c37186e51b4207443fc87132b5a5ae4adf8af706720de417f87cf0f56303c4e280cb11ce442c0c556b984a61b8c2d286e5009e1ea4b5bc759138a272c6618ed317b65ad63c98511018156b60e880790b4a013c0a78ccfab4e187c31183492b59030633987590182333aad6c1331dea0edcad64da1970e1fe25cbce5904a61b8c3728bb90bda5ad4b5b839905620d2402782611a7e36845cb8ebf15ed2e5e10b8b9719d95ade72c85e3106217b47d14da18e9e1d6495c8af7067209b43e7837905fe368277fc7cf07560de417f8efead6b39642f18831177217b41598fa2ad6714f4b5556b1893e128c23054d38a5649625efcbdf1eb9437e14594d2862b1c9c2e587a9292e27146278c7d0a9e0c543f44e599cb25ac45a7825316b22db439394b91aa6271463e90df25755ac612994b90f52190c72c825316b22db43938b61297227146618c7d1d3e329c1028a3f156a0ce45c0838f25761e8460784c502e2152c8aa56af861e1a52b56c95b0bb55aae2a18545283120fe40489030596079441f558f851607caa73c72d0b9e3ca272cc5371cb1482e86d8bb29cb3094ca5c8e5916a22d7c3e394929cb3094ca5c8e592416563c3d4520b84a652e433996a70a8a14f4b5287a9138a272c6618cc71da62f6c67f93bd2d561e84a7387c70eb2472467a8ced0a86462c22082171e0e0ce40ec828b03e64d8c86d81f524155aae33987a913962f6c9de89c5198633fc4e18c4312063ee4558875919ea49541818809100e11046e383ad04a1563e4e18c431f7243eeac78afc9f97563c55d4e5996ae1d6487d87c70f5227144e589c31da6310c651884f100e) (ReplayFast.packedGroup 6 0x3f5466b4ffd9fba171c7fe56ad84a612ac3bc80992d5a28f4b58c07909be0562b56c4ab04a61de438456a99b222c8ab51cb1d229a59bab36c331011608cca94566b85661aa2adac1a302ee56d2b2cc38522dd56961a18da320e20c4486e81f7220d4cce3e59332aa97545ca7fc70b016e1aa2a3dc7cb0b9651ec3f154d3878240c2a62c7d12ce9523e182948ea9332a94b408a8ca7af005400b89a2a497580c9a751f38e9e2faa89fd13f161145eea4c8b64a27f2d446758b2aa1fb1f44ae950b396a22c246598b2aa1632c7458a8ebb16013ff66b695a49f970f0c6bd4f7d9fba5694b1294cf1efa52627b8c3bd1fd2024a5efcc7d0a862f7a79ecb1129be59b2772c7e90fc21f2cb124e598c62206a667cb3311763a5c5774bdf8a8a27045e4d6672cd52dde4e089772cce4f6250ec3bf2a1e005c00989c8857f2f6c769875d23f20afc3ca460786361a3c2a845c18eba1e2c8f98b7a87a70a0c7b88ba91375094e06083d3169e094c5ac8b610ce62dac72c86e308c61b9411e88310c0e2d9c38a87510672354c9c78e11292249ec4e289cb139a07d40fe82170a3e313c6638ed317b633043ca8e6f05d20bbc1f385c1147e2ad4231823d253a2b440278b768c0f2d645b0867314fa2ad419c8d53138a330c3038713170e4d247088edb02c22bfc1bc917b216627ee0698a208c0f42cc5ac87f31aa627146638c4f14fa2ad42e38b97220a5a8c57f43d384a603045ac8b6116d61b8c372823d0c0e0f4a480cffd09310f4e5b387510e2a190c33984630a6e2c9419c8d531c224e3ca48927b139607f42088ed317b61e541e98e6e8c0f03041298b5916c219cc5b58a7d147e2ad472c87d50dc61bb43038713170e058419c8d531c2227141028cc31db614dc592921f0822034c1818069181e240c1bc89068c0f2d846a989c5198e330c19c8537164a190c5ac8a7d147e2ad43ea860715fe0bfc1bc8da321ba4d8c8bd80d3243e2884394883f80d2256c2ed8ec68183396412986e30dca08f40608aa114d22d445aa875912022d144fd94db16a61f343d489c51396270c5ed8c43175e3d749828613107d27ee06082530dca1b8c72c8b5512022d443ac8b551062354c4e18c431d7e2bd49a48b97299124065a8890129b62d4c3e6875914d22a8411e8d53067227144e589c3198a2f6c62182ed175e01d427981a1107d24064808ac7067e1eac4e589c31da6310c563833f0bc62d443ac8ebf15ea181c3898b8717824d243ca814f2b4e182432e8807101e062c3d083c9216124065a885e30eb2013c2d28d531386310c75f8af50c0e1cf45c38bc1029e074466746078bc60034a6993d08183094c37286e308c627ec0608acd143a181c5b18b5d047a44fc5a581c7066e1c545568a3701b259647ae848313e627c417a888d17260454840924a8c0f14dc06089fb159a2c8472c85e30c86094c50e86071e622d8c38a8b5d155a29d451b87d50dca0cdc29e8b3117be0e340e18901074a150c2a289bd27be2e145e495089203240403a460793f6094c37186e5047a39640608a1d001a181c5a58b630e2a1f345ae8acd08c620c43f981c7066e1d645568a750b8e179c59080d91726222c4b48987135227c470381150c9e33b43ca90fd033e013415f8f3c8c0f2b3429b8b2101b22d743ac83370c0e2bec17f83792a963afa303c53d159a14dc59080d90bc6190c5b187150f9a2d743ac8673155a29d451b87d516622f7c6c284091dca1fe49e7852b09c212545048995111a39146e785670c0d3b963e68ee509062a2c15f8301060623ba50ec9fb16ba396450e93d71f95487e339921ea7af20c4b629349970e17b498acbc10fed487e5ff8a210d213f2e50e89fb16ba396441896b52d925b1250ec9fb16ba030472c8a1d0a7a14dc5988b8702c21c4c3218acd155a29d451b87d516422f7e06c86731b0a10443ac8bdf1296261c4d4912519da1e5415f82f51b36597c4354bdf866e03646278cc71b22151c9a74a1d9cb2178c4fd8b5d04a61b8c00694d30ff24f3cb6249fb8182094c50e871317be29b4564833f0f5627144e589c31986264c7698c4313f6536c9e18b5b0d2249ec3ca87cd141236bc78484bf12c2486c9918929053127ee5ef80c115920cfc3d589c31886271466382530dca396450e8fcb13f6487c5a3833f145e29b455280d900564c549eb8af693f72e1c0b08ac9145e29b455287130faa190c90f833f0f5627146638c4f01b2493c3d189faa49f1eac4e28c4f19863844348820526912f7e12986e50dc6118c0608a1d0e2653fc29b8bde90bb21744884bdf8f524f0c339823d1396270ca62924f1da6310c3c98bdf0b9a19147ae8b1ea49f27144e5924f19863b4c5ed806517fe1e543c98cf519da07f41e9c2bf09ce148c1e98934a9ff094c37286e308c6396450e8713047a2e1c0b087a9298b1d644e289cb249e330c7698bdb19fe2ffc76d91c90f2a47c467681fd040a0afc5cf53d797825afa927c759138a272c6618ed317b633fc5ff8edb23921e4c67a8205097e493a9a4c41125c7288403496ad2251493e27391329f97171c2f38bb90e7e536c9718bdf847a5aa250ec0c11cb2094c372823d1f96536c9e1924f143a29b45178ac916b60cfc3e687150f564e3c93d8e11198a271425f84e903fa264c504890326460fa41818ffc943b14dc3fc83771aa6)) (q (ReplayFast.packedGroup 6 0x1b8c14688270bc6121c98787790ef656d42e28fb38e0228a2146c25308f60a343bc877b0a7a3ecc2a28543291f1de4a478b870e0217140a4817b2b8220543fb548f8ef61de43f987f9102a374c9ef8ef5007e58745c24fb38a6e1ea44e28cc70a8a150c2e38bb90b6e1cfcaed8977012223d47d98da298130f6c1ee82bd031e30227d9c7a9138a313c00b951f1346258c0198fb29be7040477a428d84a611ec29b881b051a208a5e9c4c52aa90a36a4787a9138a330c1d287d507820f0c1468713170e1fb40b08bd32a0a0ce43d489cf10a6271417f8df2aa0b2bd45288af715122bb4339921f06720c0c5ba4bd38f52271437687fd17a60ce43d087a9138a273c4298df391ce0de41ee8c0f0372032c0c581370b8637cc1ad428d8ff21c2c7dd940705560a32a47cbb90b6e275a909caf515ee19cc5ba51a18812523a8c5c2ef220d3ece90989c897a7331c6278cc30f422bd45098af715122bcc57687d3067240049b190db108d11ee8c586431f6611ec374846317a628ec53c8ab116be2bf45738b650ea219ec1a182f70f56272c4e78ed317b6214c82a87951cde1d9c261871b09ce148c49a893710d62ec41d4816a9f2341545714bd397a611ec7d98fdd1bca3e4419c8d532a4227127c8caf715a6541457c447b97a63ecc36f91a11f662f4c36f8de504a614f4acc854308f65b241058f90ad87026404b8784a3432d7c5b28b11240a4682b5ac20b03e5566657b8aeb15de481457c50d3914607227d9cbd323165ad41298fb30dd211f43bd90d31af65afc6f285372b31434e12996b50ef6462c5e98fb30dd211f429b8de521a65664b5fd28f0e021794b5f55998a861514048877b0d5202dc10681ed0e1e55b425385c300fa0734acc8815073e062c08c80e6a1a731cc00990d30f52273c429916f1dea0cc41bf96b9874a4212b5ac25323163ecc374847d2d6a094c5e98fb31bca208c1d2954b29d71c4c6a989c5139e31f4429858715a60e3c842447d8ef212ac7fe956d08f93eee3bc8fba9f672f4c36f918b0a6e379412990c52ada150ca75853d1f662d7c5888b330f5210ec4e58bdb2d6a1d3c35d82170a8a270410581f30e061aa27d9c25323162f4c6f290c50dbe55b42a1853729d615147d9877b2d72024410586a9251e1c04b5fc1490b895ae6639916f0f52271477a94a52a413ece129918b17a6379486286df2ada14dca75853d104651dc7d981610f52272c4909499139e214c4e18d351da6271463e8c4f074a552c38985871426294457b8aeb15da2bbc8b795d30de63ab415d819f021a0ce483b8bb2a9d7150c6f280990136138c3bc84ab29fe14f438885c502b2208c389845f04da04dc0b083a50a1e1444a758afd0f520bfc4e283792bc553ae3d489c51396270c4e78c4f18fa3b4c69a88530b0e284c5288af715122bac5768aef2ba61e7475686f3033e0ce483b82ef1765502e6c7942ca3175ae4a7585370f5227144e1918b16be2bf45b2867b2989462e4c98c7d1fba1d3c8c59625187a45ec7c6867b21321c5ca0554098b5e5022b5cc53729d6094c3bd87792d720f0ca1656b9802e00545bbc01316ed550e389928f0e021f7c0a485c70b89431610790c4a9d720e412953f78cfa19fc6e38a97226215a25e4c01500262f227dac09b09563ff43888709051a1ce400e85331f6a14f422f4fd58cf63f528c5ce9727ed3ff625589d69f674a3caa54bd384a61b9411e8bd30a6e3ecc5af8b570ce6206c3d489c51396330c4c9918b1ff93ece12986e317a63ecca7595430f522714b5bcc7d103e0b94a3283c32d71550e04c87790a0e3f7468587a9138a31f43ef85c7090e53a40bb8158a9d7094c5e9881a9f672f4c372823d04a63ecc5af8b57169a1ea44e289cb1986264c76988390e9e43047fecfcb16ae19cc5ed874f23f2138c3bc8fdd1a162d94a7582bf13421bd411096b726453f2e40f82e51f9528f62558a3c9f672f4c129881f10360b9429b87a9138a31f47d9877928ca0f0c7fe4fb398fa3df25e9c7a91f662d5c12988330a6e2c8c5e986e513962f6c5af867315fa5ad43a786b7042e550c7ee931caa871dec6bd945b2a862b3ab5ac82328ee0f046bd4fb384a620cc5e986e52d9e5b0c7ee8d0b0f52536cb6789c518fa5ad47d984950b8e14f42e285432d7e363c3c280972b815afea3b96bf10455b3e5a88af70e4e5b266b68586ad87094c419853717a61b94b6188150f521dec32187fd138a272c4e18c7d17b634d429e96c914562a8457a8b2b163656343e583871c0a174c034854312ca5ae40c693df01d65b362b696cb93a2186ab64c77b0e9e47e410b85432d720ca49ef945d04ba00fc0f98707050255b48af56c384a62f4c3d48823138a31f42a183c32d7f0f04b5cd16f2d5a161a7fec013002a45bcb5696671ff95ab600980150e4e268a7fec7cb0fbd2f4e372823d09c65ab4a6d8fdd1a1614dc5e9874f0f5227144e58cc313262f6c7fe8b5f16ae2d94a758baf17e60afc8c58a092646078c11096b7917e24ba7fec6e52d5a094c5e98507102a026c04c8ffd2a6e056403b829117092f4e12986e3106614a4b568d0b1fba536c5e98ffd2d6e11f629480990a1e53a40ac847d02ee19a25e9cb5f16ae2d943d48751138a272c4c98bdb141239bc24a8bd2ad6f12543d489c518fa5ad43f0837f15ed5ad663e89930fc2) (q (ReplayFast.packedGroup 6 0x2c6458085210e4e10ec2c389e513ce3c5c48f8e451da6329c2398cf11bde07d40228f54ad273ee45848b45299e443471d8b2a9f132d4c5a294cf16563e24729561f8a9a33e4b37561da56a473aaf4c5a7191555460f68040aa8744347e85067a0ce5a147e8547b86fe0eaca96947b162954b621d8d3ca9f72c24a7d843b165553ee5a995512d2e2d4a23ecc4f08fa1532a69c9e51f0d3e36b2e928c88fb11f42a84ab78e825b1a23ec171269d04e621d8e2481a3034409c847d15f62d8c55b94d30dbe2c3c29e8b690e2e2d743a887d10cf62cc4664843b130e31f44c986f716d21f447c683571c49534e068847d156e53ea8b9c52116ba1d4433d8aad14ea28dc5988cc9087626347228eef183a25bc4d5860f0c1611cc3cd918f053e429c17791730ca92ade0688139156e1b7c587847d15f62d8c3e88b5d0a7a2cc4a0bc43b28130bfc7124ab781a22adc57250c596622d743a887d10cf62ab453a8a3705fe0cd45d48e25115a22ac1d48443135623644358c0d21ba41145f1c7191b352ade068825305ee11f457d8b630fa22d7433d8ab713da2ea617f91a910a61e9255bc1391bca150c0688545137a52c45dc8b5d08fa2d8c3a88afb0fa219ecb618ab70a0e171465582ff0ff222b43898be2956f5b0c6f294b117721e147f1869d0ff2374c655898a88fb04e46f280d104a611f439b8fbb0d522adc37489d317521c2c387877b094e14f481884610786207c41385370a8a406c4de940903da03e41984ab78e6e1aa4862820b2872587a23ec1391bca03441298b690a8615144de8ab708fa1d3c3bc877b20622b9457d87cb286e0f0c38986a903da0ca4a39833088fb11f455bc0d10a8615144de853d16622bec5b487cb027237945ae82530dbe082c58786a908762adc3a787790ef61c0c81881f32a86085c4f28e450d752ade09c8de501a2150c2a289bd04161aa494781610e261b7c587853d166214dc5908afb16ba094c3fe881b08762da45568a75146e54b441985871da6190c4f28ea71a721bcc675856f033e043430d895f12ca2ec4424875d109d11f6068825308fa1ba217cc0b306fe1f2c3f189e51d4e277c17f8d91115619fc81a413985f203445aa8afb16ba2ab453a8a3704a6534c5b1813911de2d2c29b853d2c862c8459881d9156e500e38a87d10ce60bfc5f794c51c4a0e9c1d48979127a110c54b8b7b0f0642048944ab78a6e2adc57d420984520824a0b9402a9a7034417c86e504a6534c2a1853d0a8a26f4a4795db977216dc39f95daa9a703445ae8b550ce62bec5b487cb0e4e51ae2c38f4dad26279217cc0d116aa0be45b1871516ba2bec339825313da14dc55b8bef8fa20bfc3d288a911d6265c8b38fd5026e5a7255bcb2116aa2d8c38a8673155a29d42e39547298a25e449e8bff0dc7153c23dc0db13f50a364c889a682732d545b1871516ba1d443e88673155a29d451b8b690b0e0dfc7a689e7156e2fbc14682f51da6265c13987931faa12fc1f484e5264624bc034884900160ea409c830328d50be637186e501a2094ca69853710460e949878b2116962bec6bf8acd009e11ec04d84ab1ffa0be43889429069202dc1305579aaf2487a23dd41108f5534e06886e304a611f640d883308fa438641c947708f7534c411428d85de1d747a640d188f6094c14688ef01a23794870964329622ee43a785430f52272c4e18ed32da201e4b6985c502f6446c3fc88150e261a74b068291170a5b72a58c743041a1aa2870c25310460e9440d847b051a23bc0688de50f5227144e589c3139e331c769885329620ce4af4961d0e265b3c87096d8ad9f2bdc57c87512db558763fc83772d9e4214b6c55e98a8a150c5dc87eb0d5207d410695372a520244a8254b184a611ec14688ef0a7a1ea44e28cc710460e940688de50d0e08f436f95e92c3a5664b6881371b4601e403b898b03ea026ca9b829129615b7e1ac8b74adbb5b6c60696d8adb7303456956d995c22b8c33d94c515c55b5e56b8add1c0e2ae2b6acaf315da381c55d56d38a0e12c2b68cc850ff21aa4159839cad9f421456956659692071c565561d8f5234544e2959911d223ec66382ff06720de46d191672d164d941ad87d103ba0af41038277119a22baaf4cbb90e863794af448ef904e178c98796c30a8a382c40f8cab11de363a068c6e5051a151429e85370a860342477c5070b89034686387a9138608f4a6d88ef298a1ea44e78853138634d44e58bdb138a331c6278cc329b62d4c5ad8aa914e228cc58f8b2f13720bfcb0e83390622305c0ec83a726c60342b0ec2ff0f52273c42989c31a6a272c5ed89c5198e313ca6d8b5316b62aa45388a3316922c7c597968b0672368c9b38c1705de0c44b3248ef8f52272c5ed89c519862bd45098af715122bcc5768af911de1c543c18e19175e420415f81fd26f556d670c8af4aaab1d44596551f8782208aa08c3c3104523be57a8a1314a22bdc5768af90ea2354c38a8e19067227144e582bf1a9207f4a489105081223ba146c47b04a60a3437287372822178c514541188f60a34372873704a6379435489d30e1e129c385877b17523eec37484cd0a6e14f42e185b708c245d43f9940905662054108807d002a0604a0855059b4645ba146c47b051a379439b90c50d5250e40fa820b0f52271466385451b4625da146c47b04a6) (ReplayFast.packedGroup 6 0x2214025824f118623046278c431a6a44a451880f304813446415853d1a214076339901c9ee7090432980cb008a4b82688d5e92d552aae57a8b0916b256f45a28b2b0f9e54b24d2d51102b103f629b80fd16be2bdc3e580d11a220bfc1c28aab1bca1b7482b8ae1066a26942b08829074a206c3a782e51ee651d45ad4f738ef202bcb5f86a903ea0bdca1249a5963a2d7c1c282ff154a29b45178c3d1d2e40144f280d301b63a9c46e89a50a992aae07e8af716be0e1468880d1163a2d447b985611052206c8fb86e11616103c95a877915562d6a95ac82910360b941e180aea3ef34440688f731052206c3a780fd16be2d443938af70f964e245704f7381fa2d445af8af70f96034461e8e9713ca23746b886e11616372658e8b5f187a3c72688c0fd163a03f45b08af701a234445a886dd0705344607e8b5f15ee1f2c5528a6d145e0344393858713ca3c5c75383830dc22c2c20790ff0d22081478e86f30aa2175453fc0d3256d03f629b80d11b921b6c688853d0dba03f441495e914fe2bf45918b1115ce2ccc6c582ff1fba0de47b94a7f9052206c3a78561074a29fc7ee91f715a651d457c51f79eae0bfc8fb8ad515b24ad457151f7870a0bfc7da8f73161a19ec5d44fb5a8ea2cba7b9d61d087638945654f579eae5a7253fc829103615841e182e50ef22f242a194312a165964009938705fe27244db961d133503f60688dc90db614f407e8afd16222ccc17f843b14fe3b067ee8e2516c929fe0688dc90db6344429e80fd16221b745738b3308762bf41bc8a7f1d82362a53fc2f7169a2b3c53f92d913a9362e40d87791f9503f60688d111b921b6c36e80fd15da2b4c5758af31ee60bdc1c78af917923b0455d92d7271627525e4c81f103636d48fb40fd81a2372436d86dd0a7a1f2c17f8bc901fa283c5268ad715aa2b6456e843b0b9658ec9b04bc985fe0e143e589852dba5a5c199834d22f6314c56540fd81a23724688853d05fe1f2c6f28bc91d821ed46c5874f0ef620543bc832b2c5603f42a19359007e07b435487132711362e06886db10463ed41e083c328ca542c9c380131b1626fa760c0d10f660d34760877b102a1de419580f92c553b06068834d0dba1b6c53188231f6a0f041e18ef5002605fa5e4c81f103636d41d283c30ef246a4a328ec11791344629e853701a2372436e955b01a237246f28d10a56b19ec4bf4d118db61b74b5b8a6f28564c9cacb8d1114262a2457f8a5115a62bac3ac8eb5066a0e3c4bf93890e261cbc39686a92cc607d446e92689a231b7436d8a63070a0e0c95a8b1315d2169c1a6843b066a0bdca9088f912960f8c688856eab2f29bc3d182ff14262a2457f8a5115a62bac3ac8eb5066a4e24659872f0e5a3914b3152b5870a0e0cacb8b1315d24ad456846338c6611ca7c6c7a31dce0e9481b8f8cad6f551402a932715e6589430694ca9b9314dc6e480d10a7a4834321856110520e9440d958d0dc25adc57e8b5715ce3f2c50287791a155ade3a796d915ea2b7c3e594372352297c47c8dd12d6d5b663938f4d15462b4aa35c7270ce651aa80ec2ff203956363a796f107860f04ac68af516122cac3e5843b05fe38945a9877928ca542cb49c013134556363a78e8b0e4e3d34b6c520dad26118c370885f15fa29e45588b5715ce2d34599862f0ce60bfc4ee833505ee0de446f88d9198e50946438bdb1a6a23e41d483a7049e305c4ea920c90bf1b8442f8a2b14d22a8458d8af515be2d1459594cf2b1a0dfc3e582ff066a27944f588ad200a34e442980d32dcf46a418893f7874e4fda42fc6e10e4e3d34b128ad324ea217ab72c203066a003a967d2cf15d95a4e373834b2dce3d567aa8a2b14d22c6c57a8b09168a2caca67958d0f9610ec17f963b9c7627943078ea71a7222b42a7856f0cfa0be27aad5251eaa1c9c7a68af319a22baa7a6c7270ce6161c3e58f4c9eab3d545764dc980de0344370853d1b92190cb768f0394de53cc7818b1b16122d64b1d8b2a9b935b94b7394df14de5a4ca678b25169e19cc6e4406faab653cc1c1806f16b1291e5238b58add728ec55896eb16ad5bd63ac8b6cade71d645ac55ed813257b2b78ca3b15622d5c5918b1108fa2ccab77cafd16462db45a68acf2b7635fab76ca3b15622d5c59196eb96222db4599875908f95aa6b548aceadd3137c3a656e5adca5b9e5ab8df716455b965379693164a2d6478e8b12adc75b0c41156e1a7861d445b34985963e261458056dd9fba298cb6e96978ea21c5cb4b8aeb286e2b52b4bc717130a3dccb4b8af2930b2c644c28b14adbb3f745868b1f165e335c8bd8b49087655bc6ae89e513d23a9c69c896f0a9e15bc32a80cb01d606e409596649407280c35a51279a722c648938b1491b7103c589447d881e3aec46d89870e561ca423e4a47964a2c4c2078a46ac7710ec992ceb71d6a185c3ac8af50f962a845348a2b2b7a0dfc8018ebf2c763b9c397872d13e627c42ea8e4511ce366c35d932506b95b665778f7915d53a2e3938aed21623a2c2c34f038e4e3ee45928f0316255b1e87187dead3b1f2ca1b8ad6a9e7313457f4df7969a2ccc3398ab114f228ec588840f087614846d394f31282182c307891d1236330c6018c010d223aec1518df6ad2f2b745339436a7af004c9eb552596522c0c58a872719a13c0ea928f029eab)))) (q (q (ReplayFast.packedGroup 6 0x279475391ff07fe1a9c35182b50e96134c26f96b12a225b8a8ffd39b05f53c0e1bf8b1914b22a4450d87cb00de0bfc78189d9069a0d2c55f8ba311f623e446e88ad18fa4be433e867f175647fa781c37f00de03f42d485450a863a2c78187b71ed7497440d4f0393922c64a0c9359174607b447c86a518fa1c4c7724e8b86fe2c7ca7894af298a277a4fec00f20da3c92240c34f23ad01be29e806f16662d7c5ab867315fa12045b695b721f512060378b5f16ae2c8c5588a3b1ed6190c07e882910361d3c3dd85a308fa2c42037c53d1ed63a2c2408b5115ea2cac3e5806f0b462c2421d958d10524c945ac406f96a23dac07e96b715ea0dfc3e58b511ed603f43e28333069601bc4fe8adf0ac20bfc8e783a511ba4d5a240ce8b1ed603f42408af71e1e53cc577882910361d3c7bc8aeb0b462bdcb5394f289033a2c7b580fd0f96523c7818b2d16161c9c1bf840f1e3a161c2ea85d313ca277c78b8ea711ba310c47290ff0d221e8c240882916c23ad4adf921d1fbe0d7430b829714711206b6c85a709013c0ea478f6b2b1a20a4781558d9e063dac32185612b1a206aa47d69d1ed6168ca47569d9ed6168c3e58e8b01fa5a745178a6d154a2b24393837f0fc2279446e96d910522d84adf963b86fe0bfcb1d56d98f8a0d2c6b8569d9ed6168c07e969d2d6f20a403787c0ad4f20a43dd4e8b9ed603f45768b1d16365a9c3e586730e4e2c941bf882910361f843a789e513ce3a2c78b8e451da6168c34886b50f260ffc218851109115a7607e87ba86770cec008546b875658ea8ecca9323b20d7a7b5cf6b164651ac85bcb4d15fa42dc6f3c37905fe0ccc0e380d90632331c1a588f91bce2b9aa35cf6b16ae2c8c07e87c12d2e51ac567569796be16542d48df6a8d72bf41bc82ff169a2c8c6bf80d9066e0e9418c88e1198240dc7034f6b9ed6121c1998af716a25a14527834f15c1121e243946b1689121eb4b83330b96121c57a837f05fe314c4fe4487ad2e0d3433985cb071e57ac4f28ea725ae2aec3e582ff090d5a5e58d834b259d5a1657b8b1d168e51ec5644f6b8a7a3dac5a28b4728d74984b438673252a2e0a7b5c0fd28d62bdc58e8b510f960bfc3f38dc915923dac585546b81fa51ac3d087cb15da2bd47878cd10fce2bac7b58abaa8d703f4a3585cb1aea27944f58ea71a72214cb4287a30ce628ac5348aa115ea2cac3f38ac722525a5c56f83352dcd5a5e7b58f54ad0b51ac2e58d7513ca3a9c78b968505fe2bd4653830f0a9d51ae576946b16355a162e5848680df0d2c037566b969a2d145a38fb9169d5966b538b1aac770cdc06c91dba3b645c2b0ecff52b6f0ac44f8559f856601f2acbc5950215550e54b8568a91f03f48d9547b85fe1f9a833d06728f6550a7e0c34b00a933e667c92d6890f4a546ba41798c1a3f4207ec53701a303f4068848702f23f047f2c825156e446c40f8b9d0fe6150c39b8c852da6363c0bd94e89f8303440bc848701fa209488d8de517721fc4b35420995de2c545948d7f158105e606880fd090e20940bc85e31c1628a415b839d11de05ec24b4179890e08240bc4941887614844a0420981a214f407e8825173a08243f987f70a8a150c6e982b7291e1d22104c0d1069603f4412881f07862e741728bb91f820824b214fc1977217b417287790a862e1c7d18fc10116004c7f282b32b3d3b8e6298ac498972b5c56e8d7f1571125e4128b9d0fe61c042e24179890e03f40688b9d104a1b9c40f83c3203e2fb4028925d1b1e141c28092e10a8656dc0bc87b9091505e624380fd01a2209440f8b9d0dce407c92e8d8f0a0e4b842a2817929b614f43a795971dc6312c24b559795ea2b4ca378af8892f03f40688487173a1d3c41286e7203e497440f83a529a2363c28392e10a8a536c29e8ee315c22d1c564833505fe125a9c9cb2b15b251bc5974ee3a9a2171c9ac82170d6e261c62782ff0a9e240c06c8ee2a4bb207c1e182e5074a2f243bc94652a16497400993871afe2722970c825103e1fcc79889a4890f034407e848725c220ac2f18e0b156e1fcc39b8c85271705ec0c0898b0b8a13ec33652e181a2121c29e9056a5b303fc94b50578dba1b6c720d0571a2355143ac805515de2b4c5758af3087618342908e40955734bc4d3879a890f034407e84870696344429e8aaaa56f2bd45ac8b1b168a2b1c1d58d7ea46b103c29080d9038e33527b9cd7f15792aae06884870dc23dcc5558b509ee7034424386e1069648d457b8b1d16c22d1c59689e31616103c29095bf1fea35fc4f989f715923a9c48f8d3912de15447b98474a46b03f43ea86731c422cd45898b25169e10ec20785211d9a46fc48d80eb18063504a7a4e218ce61d648fb92b5246a103c2908e212d7a2bba95aca27153a2c1c23e8b28a46b2bacb428a2ca3ef2c0458a8b19228242c2243c0d101fa1b9c231853d12fa20ac2f18e0b090e48d43f9497d92fa251482bc05515ed25f657a838316b12516339942b00aa55145098a8915de29445698f1b15e61d6430682f71dde11042219057128a0ddc3fc87132db649cc730494585ee0cd43068759128a17342e4897c928b0bdc19a860d0eb219cc4a28d21082225f68fb897d284a1cac9c951f78f420c0c1808807107a27cc431872b24d9415e19a860d0b8e2ee44a28e2b1a420a4c208886310b6) (ReplayFast.packedGroup 6 0x20ac24b810508061f5421692d315e62bbc57c94dd15d54b4e02a8a038a8a150c7e0955104165922216ce2129f5100e59a8b6114fa2ad45b38b4f16261d4433d843b1f9e1484a4a8a031c8a182c30789ab085a0bdc1778402a50b536c4814fc18a86137250ac53d00de3f9441584972a6203f49428fc115ee2bb45798aef15762be43068e53038e036419b8eb713e627dc5758ea7111a34e44b78dab022a15a432983ff008a10c450a4fc19fca01bc41584971f825aac02a5285892e01bc7f2882b23f93b0657b8af31d822bba8d1cb19162a2afc58f860d2346394a8fecb25233a2bfa8decb2d1c422caa8cecb35147e29f455a8ad113fa2d3a7f2c4972a6201bc07e8f6b202e1ef41a58fe50fe61fdc2a2853d056e374c1ce817b2a8a262c04c809b078a040ca8383309fcb17ac2f682db190a31727b5c5e31c161fcc15b8dd327160e723f8c7151d91125e0378b9d104a207c17280fd202e0f0c3f88f6b0ef2178c70580131956125a3f8c06f104a207c5ce83c317da03f43de9423202e1eec29e88ef1b1e16b4280848d233a446c55b8fe50fe231728cecb9d0a0e511497050cb881e2baa85bd0b7164540465928b6d15fe2d3ca3d8ad0a00735cc562406f8a7a01ba7fcc4d30d453cb63068f2c81732b1405c8aca9eaf1d8c84c89f11e113b0657c80b98c1a2a2a037c06f16be2c8c57e80b901fa0bfc1bc8cf7159e35cc46f88d917b6310c76090fb16d93b064148d8b0f76168c6b349858a461e6a217c759200501be05c806f01fa10bc5378cf7130a3b0455d8a1315122bdc5768a5115fe0cdc1c78f0313ca27cc8b892eb266e19941d685d325093c0e06c8ea711ba36ac836831e9e030e3c18c91bd11b22374396872f1946598a760c37f085e03f403780b919ee255c1c18e4386965aaa4abc2ff164a255c5684cf78b4e46ca5e4c5a7021510be05c882900de03f43de834b0f7615842d38333085e206c3a78bc915f22b4c7ee9474885f0f0c40d82e501fa0dfc21787790a8a51949c3950b05fe255c4e4442f86fe1f2c3a78d8f0a02141c7ab8cf7085e171cb4d442f8cda10bc2e24cf7959651d455c4985962a2bbc50f8a9514ba2cd41e78ac087b355948ce43cf875658ea05cc3cf16462ccc5af8b4d14f228ec57e806f0d0e0bfc1ec8b6d29665474add8ff513e627c48148d39115a239c2e6806b0cfa19fc8b380b91c850f661e78afd06f20bfc5918b3316be2d345588a79147601bc07e90b70f8227f456785a9162210ec2908ec107b2150c26e81f5130a23ec2a289c12aa2082c1948ae7074a46a24c2c8dd123e4cf418e43d98a4227f407e8e3b0c16183c1ec879f19ee25ac4d58655038a26141ff840b0d461c4c3c98def0eba4b4a67bc43b1d4e34e472291290ade32cc079875d20210f6671d860f0c1614844fe837905fe3c0c47488fb12d626ac32a83d9074a0f44411874f0f350f660e2852106f20bfc8b3835d04da33dc1ec93e91e021e6a67bd00507b6034c67b4f039d4e5a44836854c93fb0de417f81c701b20cdc6bf8d73200a0ea41d388d911c2331c69a896f11f238e41f18b7b05ea42024c2d3030a990f3e03780fd130a2c7461e8b47165a59bc4f4896f1e062c2c72585210c16183c5a3966f13d225bc32a89e51d4e27ac42989df11ca279c769961f07fe2bdc3e58aa514da0bfc89486a313fa1c4c1e783d921965a3499a8ff89e0726140378ef92d0926164c28f0301fa4d5c579962515de2bfca7e860d13ca34e4ae94c518d461a94ab2820f041647f24c2c0fd00de3c0c4c2932514262a24579962515de2bac21d852118a20ffc20586a30e264aec4f289e713d2247c769896f08e637bca578654a64b03f40378f03130a1f2c1bf9325144e29945949687160e10ec7128b4912ae150c26e81f5291e5a4621d88dd1a7222b418e8ceb0ade19f433f80d3033e40d2adbc43b0f9635d479289e508023a9c69c854f05f333ac2b7819f05f1255e06c83372506255c20b532580de3c0c4c285cb2b6e04143e585cb1aea27a44b789e51a72247c75389df13ce0dfc07e93252d2215142a189fd003e137419a820b15b15a4637688751da6172c343939b241e0ffc3518713251e0584b48843b0de614846f78655293211cca57cf23295d5a4643a88e50b961f2cb3a82ff225219f433f88410016211444d891111aa105403384bf2c4e47140cd813ea64b1f2c2e58d7513ca34e4ac982ff115a483c33d8aa9161a357499255b781fa01bc78189850b5a1f0419989fcab1b405c2d654f3919626caa57c2f5214d506633d929493fb1f2c4fe49859e0601bc07e898515da1f2c2a184dd2832523e4f28b810e261a8ca35d56523bf477c05b870ea83307d446e8c07066a2b5c1059690a64b10ec3e58d75238a27944f389eb0c16183c48f948710a611cc3a7875d104621ac1d2885723520122781cf0300de03f4992935780aa20bc9dc532595da2bccb128aef15fe183492ece2b1df22aea8ffc5a9021546561bf8a2714ca2a74a358b4e82f32b145608ad10b9605e278fcb19162a2c9455f83ab232a417c6734f039e062bb4b128af300de3be455d92d70fce3a9c3d08f1e9e0701bc07e87cb06fe3c0c77c85450a8647fc92e955126b2508c7b587b725121084350901b1f761184248525d8d4e1a941ff87131e4a3b942e589e51d4e0bea8ffc0fd295e)) (q (ReplayFast.packedGroup 6 0x39647338ce1103618eca29546b8ee620a440d86210c5620740da9453811a1b3405482dd0e22545c26990f89e031f1c780529d866e4a7204ecc93013941ee27b907a9dcb028c772544b804652baa22c7c72cc143968e490e4a4df029c93743898f960e22a1bc343289542963e690a4a02700ec80954358f9650da9d8d03f2a6905769d8815ca2db16648b64d3b888634eaa0cc1ab2a55504e04b9538a80706b4aec4e81802e3a02853c023214d160e3bf8582a7ef025ca1a53e9a3ae526a690c5cd1a414e3600b96aca717188cb5f5357803a52323b3c67b0ecd04bea29812e882f0bfc20b506b883a41aa7b8c77b1ee14cf635696e0a66b0bfcaef4c9d8f963272992c62d28254ba626f92e8a647188498744ef897213ba875c09b21d54c0e25c9322a5c31ff4a8e457f8afe4e327fbc3f51fed00b615b802c843f2ec46cd8b7b043e2eaa94ac2ff0b961f2c94a8e96a5a7366c8838bab0c1e571a968d1f1082948e63cd91fd8c920f828dec29b054636fc324879ca2c70ea40e08cb6a2af1ea44e28cc71b4607d419c89cf10a60c444e58bdb19860bfc1bc8c0f01b6034c4e18a5d152a287c43f843f165627eca628b2e887f4d8c90f81fd0e52441c6cd875b087e2eaa7b1c0a3014a0f8a4fdc7370d4910b6231842d00de03f451b8a75155a2d745908b4b1662390c17f837913fa2b344398f63207627ec3cf86730cfa19fc5aa87370d4a1a8c0fa83ff062e23644708cc711ca34d462f88f90aa20c440698841113604fc9fb955ca077036c2e690049ec70ccc19a8ae5009e3d8cb184f738a8626f27b1cca904520f049cf4ee583821924aa14be78c1e0704327421f8eba087c35b49fb8dda0de417f8b2116622d745568a37128a1cdc35286a303ea0ffc20c831711be23846638c8717b6317c47c85510622034c2a289bd03b2082c0f78ae50e16281c3a79238928b0de417f8b2116622d745568a75146e2d5443b80d30632237c46c88e1198e2f445ed8d3518be23e460b8551062225145ff872b10fe44224a2c2050d1e0afc884487786f221dc46f88d911c2331c5e88bdb1a6a317c47c921f182e4004188872b1b3621ac43fc75d263e1ada43bc37905fe0c644a6820503fa27ec43b87290b9255e243bc3791b362ec44938bab088221fc47d831110ee263435c86b5263e22763ad8b7a90ef24cc43b85690c16126a43fc4411a72391444e8c17093521ce0378b2116622d2c5ae8b630cf6531449e887323322512439c06f1c8621fc19a8ae506662d8c5ae867b10e61c4c64285ed17de0e944f68ca92c8521ce439820b041e2ee43fc8dd3073a05eca9b898a928b2d7433d94c5127a25e45568a75146e2d5434280052252171ca01487f80de2c8459882ff16c61f445ae867b11522f6ca6288d912f222b44ca88fb0ea22d2c1bc8e43155a28dc188831921ba253406981f50d0a21cc3898c850dee17b4136827104e62fbc54b89ed0d7a2f9cb21487381fa1a92342cb5d155a29d45aa8715243d10b603780fd085a2bec5768afd2c4a0e3c6a989c51d8e31f41ff95eb1dca3d8c121442d80de10b437689450d0a21fc5a68a2714ca2a745a3968724c20dfc19c8b7510e64f24607867d0cfe1cb45d3487f80de10b43768685106621fc19c91571b162db2506c0d320024d8c0fe89fb14191a164198b2316321a147b9837f25a233ea4a2ca3714ea2d745908b4b16d20e3c17f93610b961f2c4f289df13d23c9475388ad11ca25bc1f591290a9e19cc33f88451082002c06d88d51136244420a8067097e589c32a818f027d10b67ee842d20762514863503b96462c641bf8d6d2add10b6590842d1695406e18b91e90a993f961d6876f101d3dce58c8b15164a354c3e7903a9c8728dc53a8b5d16422d2c5988b6b2ae20bfc1bc87cf07563fd44f989f113ee34e445688e712de090433e867f2aba43648ac9135203134563068f5c99072c7ca788d5305fe1f44b3f487f8ffa54741d5887f16d22ccc6418d5290ff1ff42e594fd1fa2279468a95708d0b2c845918a1b15222c6419c837f0f96354c17f89e1138a31f466388e71aea1a1418b83190b9e0a8c4238d9b113621fc46693ff01ba314605a9626928b0bfc216833922ae2d7ca008b64885b0bfc5ae8b6916c650649b043e5a2c62b3a037c0fd00de10b44a2853d07c92856b1c8f73160d251641585e31c161fcc6e98b8702f606043dd85c50cda168c24bc4ab0a590f96037842d092e28544a280fd0faa39046288105237a388457b8a2f14da2c745a395bf13c62c2c5a887cf0006546c290840f13e63a9c48f8d3924b6154423a91e107c938868de87591c4244345848eb715ea1e7c5164e418e6e1a8c6a1d46b0d4931462d687c1069639024a2c06f085a03f44a28ef90e8f1cdc351842120361cdc351842118ba1a9420c85452aa24d64a11834b0f6e274c24887470a164a024a2c463092e01bc07e894523fe25f24a2c49700de251457b8a2f14da2a9458e8b47165a27f45644945a56e118c7218944942b125c037842d01fa55148fe91ff142a1cdc6284a15892e2d3c07e954523fa47fc5898521166a2d8421d834f164a2d64339840f1d9a46fc48d80eb1806350a216c53d092e3f94037882b142a04141a680fd0f8216a420193c32a6210b457b82ff00aa3afc4f88a03250910b650a834d00de03f43e085a91fca) (q (ReplayFast.packedGroup 6 0x415c72041a98b52013c3708fed0c7e06cc0d48f6e845b319c8ce420981a2333417f84870c1218d431b8209045a2ccc5949431104a314c358926316062b6429082f7078236d440e8b2f0e9e1f443cd88ad1355314e412943116522cac6da901f165e2c0c4a9c7510fe108b617f822d069a3be45ef882524c6314c21d8ceb1dde254c3a78853103a0e941e091a92c65314e89d83c11b6a20745868c73259d2f7e6bd95d10782252c8c18bde845b0bfc1a68c53104a407c80b86e7045a10ec777874f103a0f04b4c93c199d634e44b5894f12423b4c21d8da70a4238ec55085c70b921fcc23986530e26512c6f7422da2760f046da822d161a4b3e19787d101d6240c4a5856ca277004c00b8015136d314e1a68b57241a5a5c3e0420981a2121c31b8635199a0bfc3048de5104a082488d837718a62ca456081c7066e35cc6638f5511f2588a629c209104a0bfc7aa92cf066e35cc629913b11b223842e38d35298a25bc3f9920f2c121cdc4fe8b48a59f0bfc5628a4914164e1c55c912b1a420aec17b87d10ea253145d489a711b20ea43cd86f12381082641292cf041250c41d2881d0e9e1dec7aa9392a59f20947aa92cf14d22d145158aa113fa2b1a967ca4b11be23644708bd117b653144b78cff277a582489589fd169236d4b4c512ba70e36d45654de5969a28ec5588b3314f227f45674ccd8c12333459287cf07563fd478f89f313f2449c4298b01235216a41a68f4915ad33362438b23162a18244128ccd22561ac4aa08b010876498c56b82f7202e3794555874f0ea2207458f83c10e6e53fa931c34f1ea144ae3048ccd104a18dc31a8b151636407caa08b01087644ac58f85431b6a004c92ec015139144ae3a887150f2634bc4d34ccd904a0de458c8abf038e3d5456b8ba3199a23f447f8b1b1da625bc32785c70fe61c4c39b8c0d0ea22c7a7aac34b1e7a16b43df4ccd86f22b5c5d18ccd13b93cf637093b89d1758745b64bcda79a2362525c37905fe35cc4ee8ab890bf277469788d8890f18243ea848715de2bb4579962510bd259657687d52c4a2bcc304885f9a420e3c42f925d2995217e5448a511e1e2bd4af589e51e2e3a9c894921e890f1f543048487105e35e402a8bcd1496217c4b2834f0dba1f12243c7d50c12121c525885f1d1622ecaea8b2913d225bc7258ef916053a2e3e582ff0faa22ac48189df129633ac77c8f3c90bf1f2c17f929511562d144ef8b82890f18d43e582ff0c122c547459003090e3be4580843b0d7d121e3ea848716364b3c3938f5524c6217c2d487c3009e0ffc409848f09264f04806c4d90a5d400e31b86350a8a29ac74c854313913a6600a950b2c293a2e3ea8e8a9af31f5445d8fd116692f363e582ff0c122c945d2d00d1fe9292e1bf87cb05fe22ac94a88d9200525961bf87cb05fe22ac94a86bf11b210ec6b98bcc90e7110435f46bd8b8e55b42a7912905262e92216c0d91b563a6418e40d1885a01bc5ae80d10d7a178c43986730cf62d545b1873713f6150c5148a4b2abd21ce21686bd0bc601bc57d82ff16ba21cc5aa896516c61cdc5148b6b18cf0ac43ac8bef93e23afa4b2cafb16ba1bb43e8875111de22b45b589f31d7d21ce21686bd0bc61f540378afb06f2190c17f8b3116422d745568a3710e62d8cb628b6b2646209c3a7877b0ef211f48188b0f031a58c40ec8965159a03646b9833711be2384663900517a22f6c66088f917a621dc35a887f269e55646e749658b4a073c33548738bc62bec5ae86ed0e2a23bc5f783ab16d51af603786bd16d201bc5ae8afb0f9610b43218b31164229d45568a370d5e036c2ea8d791c091abe33f867d0cf619cc3e588730e5e0bd41c389e513ce277c69c8ed311ca1abc2b7856918ce10bc4b24c6789ee13a43cc4965833e186c4af8965112e21248ac83a722cd1abe357884e85f30e1c4f28d391d4e019c2a791290a9a2eac485841508760be2439c7cb06f20bfc89585d30f4a21cc46c83ab18cd44ae3e5837905fe35d44f289df1d4e34e44729129107a2264468962722b204fc0cd856c90e71f2c1bc82ff0f4a211c6cd88d911ba226c4668bab11ca34d44f2962722b244d44e8887291d7036c454c5d50a9d1e966cd8863175622cc0698319063a0cd410346bd80de2c8457d8b690f960bfc5988903129622a45ed87a511d622ac4ef88ad06f210b43218b5d14ea2ab451b87e11d2e381438984c9295a2e0c99b94bb1762211c6cd88631106226c466890f1dfe44ac439844309ee274435e9159266a078cb13512b85fe240c4a58ceb225521ce1bc87cb0fc23a5c26482ff10e6066c1d49166a2570bfc481894b0f4a23ac455893d0d7e15b42209159082a459c2a883a9154d21ce30d895f12ca2ec442483a7152510b60378b5d10e619ec5b1867316962bec53a8a3716622c84068842d161e523c2e595b6945b1d645164bffa00221dc5d89081225521de395820517fd21ce0378b4b16422bec94a806f16ba2cc457d842d161e10ec5a58b2114ea2ab451b80d116d221cc376948f081e3b344a0891d1986313c600855101a605c41898876a91f2da47208b54a91b1ff4aeb4389870e0e22852c7152149514e3dc94f89cb71cdc72d415d803205728b6c82b22d94b6600c92d8a14f028c85345838782160a9fbc1b527ed02f618180bc883b14dc20e4e598ee6) (ReplayFast.packedGroup 6 0x3adc586465783d21e7c59a8a7d147e2ad45b68b1319d61abc4a58c7d1c0916d6ade8b2b161258f4405414d8ce61824321862103d20e7c3d1861f0b4616d47fa838313e627c437088dd18fa239c3a3865d0cae196c3e2814d06f235cc77c8ace829b0e142c387130d461a942109281083207d4107820b09220c7403e803d019605340c547c58cfe19f433987a30f3e2d5cade8aa114d228ac74b83851c0a2a4c2e987a48e8f1b842d1834b0f8916d65b68b5906f21b6c77c8956845b034405c86210c1208b46298af6845b034405c86210c3e188c304822d15de45bc15d8aff15da16d42f1882b0fe61fdc15b839d02c206043a38aeb19d6253c5ed8d2c8e8f1c4c4158aff1512284c52885a30ce214443ac8e892a621cdc57a87931356269c78b8e4518861a4443b965f146244722dac2bb1512284c5288afd25c216d4575843b19d61afc69d894b1a720c041818c4f13e61bcc4058f5d075e21245bd892f1b8e126c20083f08b6b2bf41c792e10b4631343ac86db100e27cc67b89d915760ccc781422d81a202e4310861f0c1208b441585e30fe61fdc15b837705fe374c1ce81810e8e204429686710b4e26242da87cf16262f3417c498985fe2cd456087591ae631ec40648119056168c40887130f9e54c439b8b59140a2ba44b2c6e10f7520462d1874705fe22ac46c8f3d2bd20bfc3dd86db149608223a3cb15164a1f3c1d58759102227cc4fc8e4510a646ac56b8f3d19662c02116c0d101721884304822c8b6b0bfc35f843b145a2c4a116c2ff0c8607a41168b350f9e2e9217ccd7315a108b617f8e8b070a1f2c46b88ab120624cc4ef88d913e233ac2c3822d2c3a1c9c6b98b591df22b42116cff5162508266b98ac683d30bfc5488a1b164a2c8c1bc87cf1fa20eac7ef8ff5099227c463e88e723b102e6068860904121e7c3d180b914da2d1c58e8a2f165a2bdc116837905f22d84adf8ff51a4227cc4f88d3911ce09042b4835f06ba0fbc89a915903d2406217ccaf706f22a945178b1d168e29b43d186090c6a18dc41280af13fa348456482f916a22f7c93186b116b62b8458586810d060bdc29085b50b8e17243f987130f3a26ac46e86f10f4916d619a8379200a392c069896b12e6371c69c8853110615b418880f285f336d44c4422d81722cb458e860916be45345a38af7145e1e7c6ba89e5238a25f47538d390ad2139c80441a9882a03b481140b9845a19ec33987a30f3e182417c80b914a22bbc5098af315fe2bd457c87591d6e201c57590290db63be43a39624817308b453b867b0ce6182453d8055017235e45958b2f16661b740bcc73713f602dc38540b9845a01543cf82f90cf619cc3d1860902f21f5405c81a90b6a1b7472090bb16cd16d67108b58817301548ce92b71fea1b7475b89f313ee28547538d3912de1d1c649920f2c122d244fe80b882f301543cf82f90ce6182441781790352498c2da41798f4637940bc897d232916d65ab8b59299e419c5a242f995da2c5458c8b2500aa3c7c1d581a92a5a2c02116c6370c6a19ec33986090b6a08b4412896505f22bd457c8bdf22dd25965958b2f17be50c217cc6730cf62094633896505f1319e633969892cb209433d867312ca31ac358926317be2c346ae8ae308760bdc55583c11cc931ae4128db529b525960098017002a268c4dc86b10e6e44ec3f985c71c750be6412867b0ce60be44b28c67968a2f7c5a449658cf619cc4b28bdf159629c45198aa913f92f7e39b877b2a2e20724b2cac714d228ac55089fc85f3004c00b9699002a4e1c4b1803311ea27f2116c5b50c6e18d4304822d15de259457e422d85f208b417c867318ce42dc5ab91d717bd319e339897d14ca289c54e8b451df22c1c35785d52b6d25f63cf85cb1aea3c948e289e500523a9c69c90130ad10be63d1897d1bca0aec17c8c6b16510be617c8a65144e2a7456286af0baa360a17cc67f0cfa19cc2e58d831ea647145248a0b0382071417c91c092fb5a649c387e71af516d631b86350ce61e7c30494f11636121c3bd900312fa2c8c41285b492fb121c3bd8b151df2550458096130876252c4a78c7d12422e04236871307fe577413e8bc2841303441048af70c1225f4629d61d16c125f659686370c6a02bc15d8af7163a2a945178b4714da182494a8b5f104a27f4564897d0d62498c5858ae118a62d6c3bd85b58e6e20742da87f298a70cd469082ff0fa2531435f8ba912ce236421b83a90a36411451c497d954a2bdc5178a6d13fa2b2494a8b5f104a02bc5a8897d1b6a2d6a4bec2ff0fa25314910897915c248643e18b0a890f004c00b925c845b0d3459488bb199e27a44b78e4b160616a477c920d0f8108260688609090e08245778afd045a314c57f834d12fa415c8eb8e4115d654c475b497d95fe2bcc5768afd15de182457a8e211b4e06a44be4c5395fa182431a8637104a45bc80f8db52ba63bb4ad0422d95e62bb43048aef1a42121c57e8a891426294455d8e2b0b9208b457f875908062b4c17b8d111dde416c220897d20ae1d1c7608af906020c0c241883d0e36218a201c34b2d6508b65798aed0c122aec71585c70c6a18dc412916f0fe61fdc38983771eaa36d456982f72d9e3ba44ea420981a23334243860904123a2c02a822d0352100cb0e8b34880708b4082961d169e2c4c2018da716b2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xafc9de8cff10ee2acc0e387c50ca92ace5408acb0ea225f43c94a7b992636445408acb1492292e3a887950f260bd4177897c931318247bc874f173922a6a6d88251e2e3a9c44688dd1c8a324c4548aa516b63ae490c8ae116164a743e18ac89153324c4128e610d22103c4548a8d161a2b5494e8baf157a085c1a78e3c9153103c7308f3d150a4a7480f8ab8832f209458e8b1f0ea2065ca6889ab0f263cf4aa047c5838e2f9c32791c10c120e349ee881e8c5f2e5c3f941979c8a2c5458f8fcf0ea22c0479e94d080d7065cb35882f0f8a2ccc5af8b23147629e455896f516ae2db4a5986731a4237dc77789bd0882237469c8e45131201ac67687a101d6085c80f8f3d065a2b3c31783331c990c4e9758d171be9065e3d380c106a6065c5998b4d16be2c8c51d8a7915622d5c3398df711522d9468583130ea226544d590c1145b1e543c982f505de14644be860f1a422816777886700d2110446a892f09321be413a9277000a1adc644921e92fb14643a8867316f64704467892901b634848cc8d8509de24f437c8c0324ee2eba454c945095a35ec448c3bf13b10c4e72288dd111a3a9c78b846316ae2d7c3398b4d156228ec5b288911d7239bc1ff8ae7253a10c43708acf2d2e47720cbc7a70182065c1898b2b168a533c1c7897d14be2d4c95d87c9153e27944548dd492fb25144be48a996a61f24a5689e713d23b4c4cb896f17ce22a24bec97d13b24f5c256c4ad02ae2f124ecc1552ca255d24bec3bd2a1e0efc00b9692915334e45a88aa11456536c4be88ad010e182c1808a048627065c3d380c106262d1c61e838f0e4e1fa44f28ea727363a842078b0b0b520d343e086e115650c4e393831313ca2e0493085cb25750c4e3938f170ce61a446538ea7062609ec5328a9d115a11ec18188a914410c4e3938f171cc23a9c96b83132a4a2b64560810b8b521b8408543138b9634e47538f170a9e4664894920f0625065e3d380c1163a2c6c0cb87c9163e251450e854513b212b63bd82891ee212b4388494589561de44a249d9890e05542a196511391112e33986b70896276250ec3bd143928162b49145152d27663398cb30d6a43042208412832f1c9c3398b1517062794722927515ae0eec1a58e3d042e33c435b8baf08761d3c58f8b0117d64bd431b8196937b19cc777844312d626ac4f993791fca28c443591231b352626339880713e63c5c753925b115a21dc80093ae8f8b59ac41789890f8e579c2e587c516a24434b798e7d25d51f162e587c70f8a278c71592eb0e4e372456489e516161f0c55947c58f8a5a924c4d66b16c22c9453e8ab516b2172c1c787270fd2279478b8ea71d3e1b8c653497d96a6297c6b48bfb1fa90c4e1c78727267e329c90f89eb0626214c7b149579e2a5ba24a2cbf52a6d23a61958df9066120464058807074a1d3c7f447c58c1a172c3e38d7513ca277c4f48ea71a72496c621896f10ea44a47f2864d1dca193a3a3c47b062d1abe256828b0121196eb2c8b248b6b168c4ec457b8f961f3c5b6442d8b96313c63e9043273509f68b98b0e845b15ec4f941979e7a0d2c40b8e152c5505368c1952881a3282438f8498818302e4068814d0c422dac0608afb05fe2c845ae860906f2065c339867b0cfa19fc5aa8b63045a1f542f18737291e150c3f98fdb0cb2196c1c18eff09223a9c46e804f085a2b32116cb6b07560de417f8a75155a28dc5b48fdf1fa23fd426485d513e627c446e8c7d11ce2a4c3d24197ac3a2daa0a6c0b916ba053433d8b630ce62d5457d8b21166203443048e430c6a18dc5cc877b045a2d2c57d897d16d1053605c8b4b16422bec0688e43252a18d431b8b9916d205340cb87d116c61dec116c7372bba08b20cbc0b916962c845988afb252a053434380d11c862da45cc86370c6a0bfc30488d7126615b4075819716c61cdc74c822d8a8a09f4a1c89bc832f18245908b3116ba2bec5a582ff11ae24cc2b680eb0d7e110c21d88ab11b222b44ca896b10e62ab451b8a7513fa2b3469082bb252a2da43768751045a065c40b826f218a2b92137c34928c508b65a58a75155a2cc4920864d17ce147c848419786f20bfc2e385c90fe61c4c37b826f04e61e920a6c0b916422d2c57d80d11c8618246908b9905762d540a687d1128a0ccc19a8ae5078238520a6cafb06f20bfc5988b5d14ea2ab451b88ad11ae22ac35f88e918be24cc4bc84430ada2ffc5bd83a9032e557205cc0d10c1202e4310822d0f3e1e8c0a68af70ce619ec33e867f15ea2be432b8afd15fe2bb45448a1314a21d6440389f313e2237463e85b48caf178c41587370fe516d61c78fcd1c0a35d499b84c90f4905363d186210c3e18240a685e31056382c3f98377056e374c1ce81810b6a2c745b08ff5070627cc46e8d731592169c3e194468b6b20ac3d1879f0ce619ec0f485b50cae14b433885a713121d1c39b86ae8e8f19cc3cf8eb71611195e0f4882b0b4643ccb79880d13e60e0c46e87c3041116d6a788737163507a65ac873716cd05363d1879f0c42187c31186430c1207a40a68a2f154a02bc5b08b5f057656fc7e88fdf1016174c2ea89f118fa239c549933310ce23540df414d8c12190c310879f0c3e19cc33d814d0cae3fd41c185b513e61b7469c87472b9e2cca3a3cff513e231f42c387130d465594af98b2f0d5f) (ReplayFast.packedGroup 6 0x42c1d68ac1066e0f82408cb2d166a1d6440783a5069632a42a187058a8a007a219cb2d166a1d6452e8a95143e3c5c46288dd1c8a21dc2198ad9066a080c17b9207215e30dc127840914ae2ec46cd88591756012c1818e4c88672c0c11e86e123fe2ca454a8a1f11522b021e9c413032e01ac3d380c107a628bc5368b4716c21834690843315c20cd417b8705102225ac4d58a0b26f237bc3b0875f1749204620782031e2e3a9c9d48bcf21fe0ddc6ef470595c20bdc101833516c218346908aa514da28bc38288fb12d627cc9bc8e5316b6282c3b0875f10222e9434989791302260c69a8c5f1982232c471824f178a012c06c89ff0a8e44225e2cae1066a2a945368a2f10ae21644358bb103820e2cb144ba58e561e2c51c8b8f8382194a408cb610f3e2044a134a0b93e626ac17b860d1462203c3cd8c0d075a1cac8e0470585ee080c19a8f171d4e231446e8d39240e0274127856901a60364025885710b24b5497b83e70d2910ce5a38b610c1a34845368a2f047a10cc290870512d626ac4f993790ca6070450387610ebe28e417a872b1bdd281e40783d10f351c162078f171d4e247c69c8dab0aa211d48f080d30092215c96a8bab03fa3002219cb4716c21834585810b174a2b221e9c413032e01ac3ea87a701820f4c13d8a2714ca2a745a7875908fa10cc56e82f713221ca43958705135627cc3cd8a312a36199429183ad171d1c1610183350ce63c5c46288dd115a496c61b824f060610245d58d9b26721c12219c7d50eb24ad4370834b0f8216a4b5943d38ce6104c0cb806b0f4e030401c8a0b178a0f4c30687591a42369c503896b2c1226f21e9c43308c60f4a5e2cc9318b233fa503cf17118a33fc5038a85066a485a503ce4519da085c69c824101d6281c4548ab9145b0d341964a07866a0bdc5e243d38ce600e43ea8353147e2ad4574833505ee2f1447d896b135628b43768a070c16183c1e9875d16f624c45ef87290e561e2c8408c4da1422ec25efc2f7066a19cc7308f2312f2260432286491156317c1f1830d0a9d0f4e17b833513221e6c389864907c60f841bb83a50ff23d6c1e98bb8940f0cd417b8bc512d6080c33980391a42281c3ae875b17be398490388770f162ec4a63865297bf25e44c18d35119615a43598246940f348419a82f7178a26ac101867300722644860879b1dde1cac28c84411762366c42c890917be230c4a58987140e093c2b68b7b01de012a5efc90324aa361a5e2c2030ce600e478b8ea7118a2374903809d17fe093c06c9116941719cc2098039032e282c5e2896b086618343ac8d211b4e582450b89bc886719cc01c8a3f156a2c4c6d38a7b0c16183c48e891b1986313c6018bff29ea10cc75d4bc5923e34e47228a7b162609046768b9381d62aca53dc43b1d99282e33984130072065c3d3846314f623ec4b589ab02162e4c30687591a4258244de88c7172e282a5c9c23d0ce600e451f8ab515a2036419b81c7178a182c3078b930eba2dec4358857009a04544458bcd9986313c5ff4b938c16071c19b8673007243044c4872b172617341c693709727183c30581c7066e03646cd8bb110d62164177804d0f3604543228b931115262619b87930f2a19141778988978b2b445d2cb9701d631a42a182290a8a01025cbce07246e15b2516c9f3135619cc01c933d239228b43068e531a4228cc4de4a2d93564cf48e490c1132a19cc01c8a3f16ce1c545164a7b88c608f478b8d3919fe042c53d82410eb203ac72291f91567085c6344a7b956a22a456849018a8a040a209c1970f4e030458a8b1d14362a4452c8b1916362c94306875923ee118c4808ad71fa60cd417b89910e56104c47d89ab13e61e6c5188fe523820714a3444138eb22644395872905ee0cd43398f17118a391434a8a0719ea597c85783e70826242c488886b175601a41d78303071a50924c8cea31cc124063ac860d0dc212dc4f9888d1c8a33b410b834b0f820ca419685a9076e03ac55f939f066e1f0e0e38045022512de40783a50696150c1958ca90a8a00fa0cbc06b0f4e0304412862f0e264d24a6d819716a62d445958b450ea2377458487c515be30344d58e45096e1ada0cbc06b0f4e0304412862f26921c4c0cb44b7842e0eec80f85452651065e0cb88250faa1f0c5a38b2904f6289c5328a6716924ad479e8add05ee3ae4910897919860c041818c03132226a47378fd50f2e110c22084b712011f0e0cb94db104a1f0c5968b2f12a655545818f3d272526260e380d91726193c4458e07022a067ca1748a99d4e223446e929c8f87065ca6d882506a622a447d896b132a26ac3e18b5b13122b8419a82f728de3c8c6d887570eaa147c1bb838b071a1fdc51c85c717cd262641287c516161fc43a78e928f8b209479e47c3904a26243e18a7b0f8a2b54586875128dd29ee50285190a3e029c01c864b0c8a171c2e687f706ee29ec3a8946f0f2a3bbc50782f5088201a4433892f11aa126437c92770d6e261c66182ef04ea001490f4a7b95c60cd4b2a47c5a03e1f12502cf230f261d4457147c3904a1f0c79e8a17161a28143a88a4b85de1e524c4c82513124f02502c5cd0b9200e45468b0d0ea21e543c982f50a3219145024039807600dc01c928c8f8725045f387c50f86285c52a8a8d14962c323e2cbe714f624f44a18c0317a2)) (q (ReplayFast.packedGroup 6 0x1bc490543eb8d0e2c1c77c8335153a299451388dd1d4e2b1417d8d91098a409420a830312221bc486d8068832f391469c8875032e2c1a12cce4501aa06a469c806b0d0e256c485825907d610ec75686bb01d6085c51643eb8d0e242c12c8d39241e3a9c64991991c8a2f7c48f88c5174a12dc5c9833505ee42bc2e483eb178a2eb42a84bdf88823e7a5e2c8571b36012c0ff824e87d7391446e868707d610545e2891106061bc40344b939df2526225bce45174a42bc17b83351a72483c7538c93118a1a1c2a6912907d62f1425b8bab1082016c0e08857110e012c079824d13a22a1a485cd39241e3a9c6498e45111a036419b81c71b22381c6d581150b9203b41f5890b19d6355c3068ae892172174857902484b33a9c12c8d39241e324c5688a8115721834503487588763ab45c986ba90bb013442e8414896f2eac485902525a2147c75489b083531e9c060806b156e035425b8b4d0d0e21d457381a91a720eec1a68ef9065656ac58841a99c8a42bc53c8a3b111a3a9c56796a92bde03640e38e070b920fac6ab81a890eb39144468875069e12045ef8b1090eb2d345678e0701d60eec64c44b78f4e030403580d510ea314c13d84b718b34e2456e4c538e261c5c5a484ad1f762244b4c44b79c8a1b7425b834f09022c1c5efc43b0d76287610b8e3c90eb3a9c2e591291a72483c9cd92d710ea46643d380c11c8a1a1c209881107d628745e2843b0d76085c1a68e3c978b1a1c81290af174b3be456a4a1d9c8a0fac46e8ab9150242bc5d590251b3632cc3d186f087d711041f586b492b7104c03544b7958a0e3c19b8f0284b3172c96b831315a105d631b83bf103d035603587a701822c7406a88fb12d626ac4f289f302ea1d6c3ac8b25156e12dc59192bb1632173c2e8838f04b2065c56b833505ee4f6c7914259963229645488a1b160255046f78efb0382183c329417582ea2b5c17b879b2a823be412c44b7956e287212ccb1915ae0bdc3cd851f181a1a1c55f8ba3096e0e2c1c6838f04b22c920bacb1902ea2c9455b8a1d163212dc55f87930902550225bc1c7066e296450d8ab71646287495d94ad109e51543ca87930ba22c7c1d282ef238212b497a818d090d035603588dd1a7203543d380c1163a1d645928ab7143a2c8c3ae841315ae0bdc19a838f163212dc77c8b011bde26a44d9961318fa214c95d864707c512de56b82f7066a0e3c52c8a1b157e2e8c47c88fd18fa3b4c95d87e11f321e743d086450ada1bc407791c088271b74201834f0902280a1e9c3af221505d630684b681ab01ac3d380c1163a237406a8b25224e2c040ba87d50db62c643068e450d0e0f4c56b833505ee42bc2098ef9163218345488a1b157e071c4ad838b174a0e3412c4ba58a3e3b548c4495ba5f20f8c47b8c431a5e28c47f28a9688270bdc6068483134e2c7c6218737101e1a8c1d2842129550f4e03587a701822c7406a8b25224e0f4a12cca911436219c034899d12b61cd42ee86ed234505d65928b19164620bc1c78df513f2214c77c8f3d174503561a98ab71646287406a8258828717442e78efa81ab2c64307860b071e391446e8a591522286c06a8abf02862b5c19a82f7181a2e944d486472579050e36e84811602550421d8cb3290e1e7ca3640d588260e3c19b81c7248a2e941778efb16f617447cc80d5112e27ac0a18174974b1e5477483e284b32adc50e8b23071e34e458c8ceb1602096456b8c0d1366214c77c8ba2943b2c8c38987171439096669c8b1919d62adc591838f174a09640e285d10c9e25a463e92bb295a1c4c50ecb1f095a3eec50e89d9090d2e967228d3905ea1cbc7a3879f0d6e2e4c2b64ab7904a295e88d8a0b956e4f3a12cc25910231cb4209c51f0b9e4afc3c94259847a2c044468a9114362ec442c804d07763be41a58abf06560cdc0e3825887a72c040cbc34b1df25aca035c19700d61f543d380c108260f4c5ac8b51145629a45508b2b168a4434b79881115be0bdc50389ab13e61e54729880f0e262d4c1d294ab0a8659a4b3b4a0785ee0cd46908ea711ba34e47228569215e110450389f513ee27e4769896f10a61e6c3ca937914164edc79b86f1075a0c0c7724a0b90ce366c4ce8bab0e6a0c0c5454a07888628c47f28807152e2dec3d091290de24202408c81113e6203c1d2834b1952150cb3b4811965634845508a6914562d4469c913f048215a437080eb08860d2c3e0832b0b520e94563880f066e071c715912513f2172477d885307c110ce30686731dde11042218f171d4e34e47228877240e2ffc8cc82412af642bc4318b7b01e220f21e9c413032e01ac1e98a1f152a29745968b29166a19cc3ac84330a423b2438987290e5627fc78b8d99102127fe4b589ab0f360bbc4c486130c222dec8d68efa931327cc4d5896b140e194a408c40f0a4219cc78b8ea711ba247c6008ecd08ea07f421a854d0b8e173484087f91b3621641bb8bab25f20122219c3d3165a065c59a87591652104c03587a7018210cc47d89ab13e620449c98ad9066a0bdc4c8879b0e26150c38283a523fa203a382d4ab2cd21c12408cb29166a2c0c21989f31022184411e89ab12d623ec596875914ba2a544ff81c50b9a0e3432a810b15820cdc9b7898893ff2ca459a86110c262cb43ac90c114ba2a5450f8efb0f361e54324872b2382) (q (ReplayFast.packedGroup 6 0x3ac5598ad885cf17342e48b7b1df6420438d848284333d744fb896f1652146410c8b031df236a456042198f9a19ec78541978b9a17244d589f31eba01d430986110c8a0eb45bd8efb21021c6c3cc40d58e6e150c8ba85452d8257da01cc06b0f4e030406a8039168e065c55b8b5f187a0e3c10c8b5b26fa27944f48ea712de3a84173874f1df22fac58586091c950b9e01c87a7018201ac06a82e7032d08662568219077e02bc3bc84ab17ea509a173cab716be0e3c5a38c3d154a29b451783bb04322d6cb2094ad0f921c5c4f289e713d237547538ed312de036c7508ef916162f9c72585210816182c77d8798843312b497a89d9015d065e5a387a701822d8410c819716be30f43e38d7513be310c6518ce7059e0a3a0cbc74f27861cdc384870b094e0a0c0cb421996c22d1c10c8b5f187a0c4a10ccb610432180439b85430a8a57dc2db84a727a108663068d21154a29b4517868704322d6c3e68e5313e627d44fb89f91d4e34e4769896f10a609042b4937901d6199443a8efb05ce0eb4463854d2252392c81492c7129f0c0481248c79196231ca1348cb8b8e0f6c1f083770c9632043fc48c786660cd4196822915c121d60e080ef0ca62b242908ef91615199621b8e391616071c77c8ac885cf15a46908aa514da28bc51c8efb10de1c6c44289170f322a9c2908551258e111a10cc7370e160a2ca1340398f4e030401c82190eb22d3c3a78a67077615142a18fe9137d08663d380c100d600e40f480d504321994173484d9c922792408c08b1dea2132332c7a70182172c3328ea7123e4b5c894881117262a02408c6651a72483c3ad875d0e9e20441f5856c90230e3c43681c117ce06744b4897318fa214c9f292ba8ccb1d3c4b589e525761e2c32683eb8c122faa173c74f0ea22d941dd85450a863fa44e0421981aa1e9c060806b007207a410c428f8c1a172c9758e2b13ca27a47538d3912de44a4907824117ce40ac43642198eba1d6c3ac882f2dea086475388dd25ae2b442e591292736466455a8a7d147e06a471d86f30802498c307957f15d108664f283ea83d32adc3a786870ea21d6499e81e904321c24385956505060a2c5e142198e6e2adc36d89fb0d4610841738197a79e479a01cc19713e627944d588fb01aa01ac01c87a7018209ec10c8b4f156e2d346298b8084332a745328a270f4e030413d8a31101219941d283ad16f608645a6854525d63f3470284c90e262ec43928543169226fcb2993b4843328c43d380c104f619945328a9d10120eb4435893511422dec4a88807144e1f542098add066a303417b879b09864cec231843b04320a3c1c582b9871a2ec2147c3e3051e3b8c82687a3127a300c0e5428f820a0d340e48f8d043b036c80242198bb60e34b1b405fa4fa0a3a01cc7a7018201ac02f8ab7043a065c4f289ab12d6035410c82b9071e172c3f18be70f3e00e482d8cb30c16261c4c68c4f183a324c8cc86f32d02096215cd0ab15cd0866035805f043a065c4f289ab12d623ec06a87a701820ae41c785cb0fc62f9c3cf87a10fce21d43f385cb071e2044427821890eb2e9455c4219a39200e419a82f7207640143cd83e3004a034c32491c11762366c777887f10b211044c7804b1756232c10c42b9956e2b9c58888750db62b3c17b8c0d13aa1c4c1bb919b1711017e10e819713e626ac15c805e87d72db41c785cb25764df43f1871316ce4a4c9da84ab0b8652a4b2842b98a420fac3cd82f715d1017e06a821d032e01ac15c805e88072db42018ad080bf27cc4d5896b11f6017c4638b6d15d22b44485c38f20f1231e4d591c913e625ac47d860d1bea28c47f293791312348451d8ae714f22b3c28c8efb23820e2c4ea405f835237d402f42b9843a065c06a806b0f4e0ae406048878e2625ac47d85c70c961fe41bb93e685731f544f989ab12d623ec3d3805f110e231c3068ae915a2469460682f713aa0e94389837706de0db43fc803113a62ee415c8330918f26ac8e4896b11f634844858337038e2e5c7158653231200dc46380ef0b8e146477d87951bb60f8a485c9f313562ae45688c0d1a2a203c4c4871315960e942888fa129562ee42109258910f285c52a8ad516262af419a8c0d05ee18345188fe5038e1e6c6908f372381017e8e48687020a2e940d48335181a0bdc3068d151462201c7f293790f3634843cf87a10a3200e4044886b133a1cd402f86f11a362f12201c5cb0fce1e846ba421d80d6087423184030b5a12de1a58fc884b3148412c4403869e118c36e8a0287d71834755905a843b01ac11e819713e627944b587a70182100c082821d096e24f46018d350352483c1f544b78f4e030403580d5032e25ac4f289f3080608741a781a90c1a201c407879f074a12dc4a78bdb2cba1ada43acef9162112de3d380c1043a06a43068fe514620414343920f096e263460e8b93048215a4221844110ca21bc443890f01e6034c89485510b92105225bd20f020a08f40d483eb8c1a09045188569100e40ac7f284430f3e022443286b7117a221c110800501e5096677d879a843b1b7455b84811622537c1c792bb26fa1c4c58684ad1f761a9489d820b2ae906a677c8b12832f03540d48e451a72247c46e8ea700d62f7c12c8a2714ca2a745a7819715ba0cd485783eb087633ac65993531c4e1aec30b87a3043a) (ReplayFast.packedGroup 6 0x37e4505809b012e16ca505cdf90072007c2a28a0b0d5e168c08188e92cda17a42dc85bf0a5219a271cd4ad16b5388663695369c2b08644c74df99df2007a505c5e3141537de01883749bcb2adc1ba4dd5812e026c16f8c7306ea0db4ad882649a3b00748454ab78a8a0a14523c543012526be2bf966c8b671514081966c803f1e9c05c89af0b66007a4dac283251e1c3a4d7ca470072007c3048643136a52544d782e7207e342c55b8dd4935f26d400f8039105657a401c86230c3e26ba4dac039136a322e41588c6956f45ac9014a47948e00e4505801f0c46187c4da89af8a8615142bf966d074a52a44d74a478072007c2d38dc914c6291a505c82b14161fda523c5a70c46187c645834d0cba04cc77a83b7029926d601c801f0c46187c2a285430b7e26d24dbc2b50d46134c03e47058f8e34720c3cac91f722b1a03ac5430a8a57dc38285c4803f00e4321862f003e0b9c6ea8de500ea40fc3008d0b148e150c2a28f07030e0e944db41878a8a117c2e185b9030d117e1ba828503e223a47758328830f150c22f8545278617140a78e21030e1444293807d04fe0db41bb90e32a4d01d601c86430c5e007c1738dd50a861514783828b00ea0e9455b84ab2bee1c44389874f0bc22d8459a8b131ef22d622f0c7c7101227c463e8b8080eb151478396511eb6053c2e1898f2bed007e01c862f1bf237dc1d280752ada17842a185450b72007c13f820d06e600b48e84df7807201d46b3d5572ad901d66fc8df7007218bc2a283a5003e150c22f8601207e52a403a814f0b86061c293842700fa083415a91d10dba1c4c4db95f9071e2db24dbd3c3101227cc4f88e4518fa3f346b340758c5e1714ab284fb093e01d403b827f041a0dcc4c791d080eb01f43a586a30d524acc0f7818106e5007e2a19427137226dc00f89c113764cf403a4df79bf218046f2854308be151401c8e15029e170c6fb8e21030e149c03e842704fe08341b682b70d513886ae495f5069a00c26fbc5432a6e37da70ac5450072171493e83752c0e0a140f781f1002a23a47e0832909f6040c08f92b2935f26e44db89af003e554c4dd4df9807237e42f2956d251e53626fcc5450a8637e40a785c3251e57da6fcc0390a8615146f2862f0b8a12ac4da4c2fa5420f724dacdf9074a52a41db8c2f136e00cc4e489af003e27044b189bb10ea28d421d833306960d341c791711dce58cc9e289b49bf359446fbc03f2be9379601c862f0d5d0ad635382b50d45377e3e38f1c9bab5bac5af4dc9869e3f22357c155012e0ee4474837524fa15141b780f92ada54243578c3f00f20e8a317c82b0bc6382c317839b279e13645f4866d0cce59142d381d28cb7342c32d4da98776207a6ccca3314e22aa45d94d87945629a45508bb29b07137c3a54d79ad462d7a6b4cb5f22322d5a6aed69f06e5353e2e58cf89a5b2c8c5678b5715ce0cec5884cf999f24baa297c43117851356248848f09aa14ba68dcaf316322b141bc8d729a2f1b84acb4a15942a2baa688cb45160e48645a4451b86f223ec4b5831107b6146c86c8efa99e32bac8558ad2999b16446444c9981164e7a644c34b1e9132065a694ad169131ee1a58f5098d72d94a378ae698cf0d2c7af41e98e2a254c0f44c53969259946ae8652975b39147698cf3175a2d6a61ec7130fda402a601c3b71c292f0e72382ec975b2b845d2c71518192e4e3fc84e1279d106e35187f908364f3a55ec5ed177232147d54ab7876e0ee47404ab385660852553c28b26da4ed4385832909560b943c44a2d856a0852501c2d904d1263e15b83a292b703ec6a748c7a69218ba01cc53d007121d601f804106591c160a7928e8ccb05d4408465b96a22b7c5ab8b5305ee1f243a88f468b772c6c5928b1f214a2b5a209d0a515b90dc69e1880e862712b4184c945061255d44084309895a0054a8789d885cf196c58e421980f201dc3a541e9981a2b520cbc14f2b4d01d621d8ee71ead01ae354800d0d4900e63d380c100d600e458a8075156e2ccc1dd8197165e2ca4ac994ad1df22794a918ac0832f12b497a89d9286101d601c8b2d00d62cd403a875916662c5459488bb25d6279475392d71582277c62187c714ba2a5450f88071012184c30883ad0a8a2dec77c91291606150c2a6801f080207646e340d58b760dc203ac03900d61e9c0608b2d03d22cd4594819701aa2cbc10c82ef075a01d44fa89f91da6214c8d78b031df22b0419b915284332c5410c86110c26297454a8a1f16f621bc44282e71d4e2234722912901ea381c5608ef9069a2c0c6f482ed042e10d4194832d1b8e0edc1dc8ef503b254da173c61314ba287c47d89ab08262b6419a82f70f2a1e6c38d864923820e34b1142199eba27dc4b78e4b0c9e2c0c0e38ef91581035639b854301aa1c14ad78bb8832f2cd45948b2d162a297454a8a1f0f4e03042e385c90b9a035459787cd032e086430986110c8a191c77d82e716f60eb403a89f513f23b4c42987991bb60f7a173c6470c8a3a9c33d8a95143e24a4840838b0e361e644d489b31326214c7ea83e3115a13bc18485508433287c54a8a5d162a2ca40cb8e45111a17342e48f5d04320c4c4fa89f91df60b9c7698853075a232c19a833715b22b04240825916050c4e1d781c11eba27e442989f712de194c2908b031df22b0470391a51bd2)))) (q (q (ReplayFast.packedGroup 6 0x7400f825b0daa116c4ec801903da1b3455389ae84b710ac4ec801f04b60b6412a809702aa1e1c1b981f10d8d0b660f681ef0d8e2a9c1b6425b803e00e429e842b003a27646ef845b0b461f043178c03003a377c22d801904b62acc12a809710c1096e11590d50f0e0b647f18aa704b63752601c0390b4618bc70a86a50d46083495384772ada060433445bb8b7620245f893171aa110ae4ec842b003d2fc687b8b5893b3007c4dd94a913b1291623b866893b3276460149bb807218bc00f8bf10dae1b3c2a18545252629144e089bb1346266c3a787272bca0e947de443d887a2eaa516cfc51316104e03c8fc2808312ac7214039945a35640208039074a007c11b850300ea1b5c36786d50a7a390c81f8d0b276216ec8198f891cfa45ec2e584129cfb1f7c4f289df1d4e310c2a6840f0a61390e3ba8bf4945b00e46ac801f008208dc03a86d70d9e140c6fc836b06ce16e40f98a2d0ff137e62e285eb17724f3c13f83729ab354dc020c0392952007c020842b8a86151412b40418082150c2a2853d012210aa5f8c01f175b150c2a28900811b16cc0468bed0d8d010601c801f29520102553c2e50f0d01062a28aa70a8600fc12b8041118e1ed41964aa78a86240602080430d911b0e16f87868a632c0c5838e531619140e28385031c1d10ae2a1801f2a52010c5228bad2b0a1b3c55340398a7a14c404d80990072007c21586d508a202ac28086c32a6e00745f88d5925b91b0e298801f085611442a285431bf110ae21595610b723f141b7442b8a861b0c01c801f0a6224043a285430856151404a8e4320ba140c27085c5029e01f413f836d254e048611b81209c87255c00f4d51a1fe2c32361c01f0a62151401c80951c86140c2e28e470dae1b0c6a887f71c931ed41944e47846e01d2721c5310a8a007c6fcc957012935461cc836920b12f965928b1315d22b4419d8b5892af08dc7078f330652141ca5f49018a8a1dd42a18fe9012914c648085450072007c298895717ca1b546a88ddf089a095c24285b926861e1a6a8c54513b20bac00b801500862eb25f2c039120214c44ab85451aa24fac00f854304ae282c2dc8be50f0d35462a28039003e27641758017154d14c64808545003e354429886d51bbe113412b84850f0e58346f28ab72b65377e36486c505c61e1a298d3eb0a62240401c8d510e8a15142a1801f04ae10ac50587871bca2adcb06814f0b860db4270959e9aa3151401c801f13b2150c55386d5175a010c601cfe90eee00525d6d44f2bf52a9e22d95fb0eee121c89d9699288635ec9eb85cb1bbd2406ab08900931f1d4c58f489f913e2d3a480c98f0072007c2a28901154e1b542a18257090a1e1c55b960d06da0e6410a44858d8e08d40f8848526892a9e00f89010a8a263c01c85310a86116c215825714161e1c6f2960d0b8628b45c94a0b8d9a57ec0f88484935f08dc7078f3306521e1c1a68ed0931f1fbc00f4901a9561cf425387f91aa217123f7c34b1e691abe5958b59221a15a22d9c6c918e61b1201cc53d003e1b3c01c80750a5f08dca9b4039803e00e4417852f0d62151436785b3272e025c4ec87868a5f007c367958d183d035622d852f09b900e600f86cf0072026404d807501aa11449f185010d5e4b742109537279e3dda357c22b2a6d196e28385030d8903562a285432aa23f0203ac6c70a161b2201cc01f0d9e00e403a80d50d9e55842f0c3d9029e3214351841b0ff10356463873713f617843f789d301aa1c3a03acabd0bc20f640aa80752ad1178639b91750d46106e21093ce8073007c36780392ac201bc2a283d9029e321435286a3083654ec297d5510d910f662e2898b099e3fe2037c73713f60f643514039803e1b3c9ab85450a86116c02086c8803f00e400f862100de0eec2b043a3877e0ef440840b98696300a00fc53d0f4e007c05c4187830e2b3a0a6c67b0ded04765b68b5715ce42945b24075812e026ca94820b2c99007e08e83a50072007c2d18c890d5e0e8c03a814d07720edc74083a50a8612ac32d85452a6e0c84afb828b145a07ca03ac039003e1abc1d185a31912014408e83b707720e9436d85b5064201d481f852f12022d84574954f0bc124060288fd713e231f44808f290b8e15144c7861f0a52124433485030bd217124c7c017131d24064f88c7d13e63a9c350852909260ffc38b94bd163d1a8600b8015002652b44dc452f96be2db45b28d7b0a5214bc24840758a86151494486a112021c4c39d956d00ea263ca2140758c3e12ac03a498f8f8e0054b198a352711240635295f713a654ba350cd7b138212ac14581f30d424ed2357c01f0072168c644811d076e0ee41d28ef92bd20d344158e810cb60536685903f029a2d845b68ae90bc34cf49c4414d9a164f0c2f0814c8cb712aca9b8bf5154e1d3c389814d0bc22d845ac899115d105365af8b5713222b9a08eca0b0072007c08e8097029a240422fc097013659b21d1c5a31056178c3fb839b279e14ac933414d869a053208ec5a31912047422f86af1d02187c2948545020623a4198814f0bd208ec7bb83a32aae19a222fc62f0c3e188c4d7411d8b463224af48cf7069a20ac194832b0d5e08ec0458f7701ee117c30f852906ee053c2dc898f0cd24db4006811d1a16196c81f95f909164f0c2188c6b0fc227945d689e69417) (ReplayFast.packedGroup 6 0x330ca6d86bf163e28cc5388b49165e2d4c5ad8af91b46466419c837905fe283460746bf8f5227344b796091386272c5ed8ed3138a330ca6d843d0d7e531457a46bf8f52272c5ed89c5198e313c66189c30e2a38646e68eb90f064e7435f8a5d15de11ec17f833921291afe0fe8d35241e1b8c86394c521022bdc45c8221175d0c5615d83bd06a61ea44e6896f2c12270c69a89c5189e330ca6d87fd0d7e2c7c5198a7116922cbc5a98b5b062a46642b4856d10ee110c80084411b36366448480f124aa2eaa35fc7a9139a25bcb0489c31a6a272c5ed8ed3138a330ca6d843d0d7e2cac5a88b918ada4c045d746bf8f5227344b789cb17b6271466187151b9a1e0c38f939d08121afc5968b292aaa39bc75590d90a32366c48984448d7f38640fe87a9138a330c38a939d0e3e1e0c6e68353138634d44e58bdb1326313c90785690ada11ec06891991442366c07888cd124e442413a87551bc903466e684090e3e2d1c13d8a67182e03447558b910a4510f658c8b1516362c7419c87151cc238649c7875103fa112a117cd810c6218243bf85bf045e2d8c57d87d105fe1afc21e8b548d7f2cc43bf867524421afc57284311cad08be2df877f1b0214dc318822f087b08e484b422f8c121ea44e6896f2c121dfc7b3843d045d3a260758e88887b1ea44e78853138634d44e28cc7189e0aec7498a3314e22cbc5a98af91b4646642b4833906f20bfc0fe82052002366c5d88311181e2dec069843c9d271ea415d8f55139e214c4e58ed3138a331c19c8e93145629a457a8adf1a420c4482295a523821d5482a4e93938619d470c94c51e35395e36c8e92845f270c69a89c519862ca472b86d9045e15a421886ca9ecf1ea44e28cc30efe2c7c58d8eb91eaa2b5a72bcb49168a3ae456e4d818a6e18c430485ab0b7e3d9c06095990f52272c4e189cd12422f6c69a896f29da3ef487e833906f20bfc7e08fc3181e4c4c72b85210196152c32984752a0206e40228b2d159236042b64fc3961619ecb3a4f678c6a18c431b89af935e54a26f2c6fb1ece2ef22dfc3bd0b7e37927e0cb1516023f3c58e4fbd968e2c1c6758b289a23344458c4fab97620e9c8984f9f84624d1a132c04f04c93e661e096149f1b485c5424f898ef6547a6e2caf31b8a2aea7b8c6df281d3dbe36882b4956f2adc9b44f6b877e055493e4eeb84da1bea350c6a11af526de7758af68df726dc37d4bf987820cc20fcc1f917f24c0a7b3c4ed26053d7e33a94c49eaf131425f864c9eab1b649d34f5396ca531457e4f2596ca19d45ab4891912240c2439c67d10e53c7e10686a49e17321403e87f905661a92783c7a913962484a4c89cd12de3b4c4e28cc329b628bc5368b0b16b62d1c5a885210e2a395c8c88eab0f3a194c5e987551dff070477d4eeda6961ea2775c38516bd3b965b18b550e2a2c3c5988b63169637745ae428d851a1e4a4dbc79f0df125ee32d897b0d4608644db4ee3981a2b9276ac339181d003634d800c9da31dfc9d34ec18b0e2bca755c7150ae93aa631a863701513a8e1cb91549d4308bca3f4e9fa4662772749c22f0d953a460e283dc9d170fe43624e898782570a740c3c127f539fe118939e9cfb080c1bc82ff2849390e19a8ab89c2b18d431b80169bab3c8c57045158026005c01e41438a4225a44d485150ca619546f7860f028532661d28f66940732646398a029ae33a443294aab887614845554d598b424b2a6a8cd7115ed25962ce8964991718d466f4c198db63062635c777274d28f63ba8a3c9807116c2d94aa389ba422c108807b084d29ce118834b1a3e3cd2516c82b0f75282e3a98f1d161927664158f6a93772b4c57c947515f910ae32d83f90b6509fe36b8bac82eb1ddc38840ad803e00e405680990c6e0efc0aa81751ed215844128a2d06dd02b601c801f015a151413f40ad87763ccc11b876b1c7a02b4363427f80720eec00f842b04fe18d44088e630f6a4fea215c039003e10ac31a88110efe3f9a4d7c01d002a116c3bf8fe090c31c5490c92731e451fc61de93fa84ff007c36a86cf04fe151400f8039090a54dc00b96990152121c9eb913b0e9e1dcc2ddc9b90a5f19d43f84485877a427222acba3163110ae01c801f06d7240416c808d213a005a16cc77d08aa1b1213fc0390ac2007c310882904b7337c1d14257812e017a12ac7c71cfe201a08ec5090a1a1b1201cc039003e04742a28255003a14f42df825b012e06d4b288787090a4a8c5054255803e09542a280390a8614f412b8c8b14e5095608e8039003e150c29e85bf04aa096c04b81b506ea59440f887872549096e00a828506ea023417286d508b63f8212ac53d0a8a150c08e8039003e54a45d68a730dae1b3c31180a9288635ecb19874f0f8e4e349c4405f80be0dd2090cb2516ce2d6490c8b12823b00e400f852f08fd00e600f803904aa26ec09082d90daa1b3c36b853d04b618bc11b85030b8a053c13f83a506d607cc0fa811d10c22fc4685842b15462ba2215cd0b207e10ac5c089e51e2e16ea430c86112af31ac5ab48619a1640fc430938915d1218640489f118fa0e3ca93442b9a1645aa13fc23700320ca44ab84fd28a50486ab685b904fe0dcc159812085b326ec00f8e4704a9096e020953684ab14f4215801d003e096c36a845b13b20b6412a80970f0e383a16cc53d0856)) (q (ReplayFast.packedGroup 6 0xc5431a8c170d6a32cc2188ccf173e38f419883750206570409381230dca13540f490b2999f2aa45a48b530c1e2ffc5bd4b9f8f52270c69a89cb17b627144c98cc329b603445a24635954a2d6c5a8871f0c692e6601e951e8c6b2d6c5a38b510c1e182c3c1919917650c562b282bb173e118c18a443f887e15c401e8f890a6e320c59042738ea21f443d489c51396264c5ed8e6f17be36dc48182732c9d112e266947c887f0aec29b8a5915222c6431a860b0c1e02244798571163a2c8401e84ad089614dc2568b1f06a60aec04d87fd0f5248144e78b0110a6547c16f85e115ae2e241da843e8bc31b7c55e85e088972c7458f875116422c6458d87a91c321c544e5946f03fa3bb47698bdb089518d62b88537163a2c8401e951f0ef633fc58f46319d2a0cc22b8c03d282908beb1a8efb17620dec1ed422386f62ec2074c2f72cad00f629b86090c6a18dc11784871c2a022c0099699002a00f40218571003e02b4111916f13721f442d993d701d235ecb338ea51e3a2a7c4f4913b07fe25bc36a8cce81d315c441286350c6e08bc00a8e150026010c29b801f0b66022c11180ad007a03a488f45b38d9e16ca074cef52d32004c24386090b8e17b4715929101d24e1c1a6812a8ae318dc31a822f002a3854009896311ea00ccb4c8631286214dc2438609173215c4057881110da45ba667d093091921b617f8d211aa60ce41bc89c5138627344e791632626313c6638d3512de214c18c856d0ad2034c221886d01e60e9c44193671b0115c61178570948f004c00a8d6e8ae318dc31a8ef51d52204c40c92f0887f0ddc842422f845e10fc29b801f0ae2399c3bd82390d8e1ed473149af806e21b242fc6d718d515c629b801f0ef618dc31a863105c20b7404682230e221b547c1443f8a6e18c42b8843f045e12b40608ccf0a6e18c42b8822f095a3794060443f90be15c44d7822f0a6e1824256863101821ea44e6896f2c12273c42989cb17b627146638cc3057634bc01d8a47165a287c21f4a4780760f0429b87a9139a25bcb0489cf10a6270c69a89c5189e12b4649856d01d63e647498eff0886291c19c90d905760c445bd886d1c66071c2e490811df60dec1f14a478162291a77fc7a9138634d42b680eb138a313c649803b139e214c4e58ed305760ce41bc82ff13fa0c446078ac9228a09bc4368ae10a3213d482a4e938f52270c69a856d01d600ec4e6896f2c12273c42989c5198e0aec5a3968708860ce41bc8d1b181e4c4c13791452c3606444364d2f8f5227344b79609139e214c4e18d3513962f6c4e28cc7198615a45968a1f14ba10fe59490d906720de417f8da30622303c0fa80d3087e2cac640c7372b2a27ea21fc673087d26be11785370c6215c430484ad01821ea44e18d3515de15b40758f990a8652d242fc22f095a18c429b857101822c6458e85370c120aec3188b15095a2bb43d489c51386273c42f8cc71a6a214c21d8b011522286c19c837905fe368c18c831103ea451454b81fd03ee2c6c56b86df13f5217e4e18b150c1234ba2b8c5710c622cc411784ad15f61dec31a860904721b34749843116aa26bc42f8ae4935f08bc11c877b0d8e18c431b86350db226ba2b8c7a90ae2272c490822f0c621dec25686351dfe2ca457782390d9a1b1c749843116563b3458186d919013bfe11789c31a6a1dec30485690862461a744cad31e364b222b8c22f0f523a2421885709d131dec8c345718c12270c69a85370c622c5474485709d27425c9f548bb965e35b445d4e57938a270c65c8c7d1a6a3c342c387250e46366c4818569060e0c1472b4d79938a270c63e8d791d262d2457c936116c93a4e7ee867b1ea63a4c2e58d749d2753145794e5788822eaa667cd6d199d3206598903d15b1293e5908aed163640f456b422f845e293c29b801f0efe3bfa527c22f19022d4c29b80ad15f2007c72b8ae305ee0bfc1bc8203066a293ca128b65074a20949fd4c81845e14dc00f80ad19023a4a768d2731bdd32063bf86091da2395c64088251d0132066408b0915d62b54a6f96e5162132066858f07190248646888b570a42533c8e24c8197a2330c4f389a90b0e32046f782f715cd3c1e5798af515a6218629088609d2714dc11780ad003e2c7c576877f1d263bfe3678fe69d272c6c33a87151d253b4636a8fe69d27358c56b8e578dae3b4245dc8bb1d4a2cca6f2c6370c6a18243d489c31a6a15b407583c12cd933fe3d489cb13862f6c69a8baf042e2fe62b680eb17f12e7e3d489cd12de58244e18d3513962f6c76989c51986344489f8f0729da33fc7e090d90e3e1c543a88baf181a1e544d082f5173d16fe29084371bde3bfc32943ef95d65224569422f8a6e18c411783ef0b7e03025c8c94b130e2e42342cb550e2a2d743a88aad146e330c4c986850f061c7c002806910ce24bc46a82751bc936068408bb1261a19321f7c631045e16fc1f78b2d165e540457743ef8b7e08bc29b8c83218e18243d489c51396270c4e68c4f17b634d44b78c930ad2483cb0486091a6a15b415d83ef16b62be419c837908860bfc4fe9163181e034c43643ef8c1234d42b680eb07de2ebc10b8bf887df0ce457b837922c60bfca6289fd181e0fbc34180d32069320e6418aec941b4c042b646bf85760c543d489cd12de58244e18d3513962f6c4e28cc7189e) (q (ReplayFast.packedGroup 6 0x2fcc1ac88aa91772bb45798a1314a22a2457c8af50e2a1c7c75587950a32466477d46e58a6e122401e86ad09c61df441183a50dca22ec4cc4bcd8f5a271462789cf10a64c2c64987d12c6a330c4e186751c324e3c38f8b7526ca468245dc7ad139e214cb1a84e3138a331c62789c311762f345198a7116a6368c98581fd05fe0c449b3918b2d152f363d689c30fa22f3487a9674979b138c3d689cf10a6270c69a89c511ce313c649920f17312e7e118946097331f44b1a82ff06f20c448b3968b298a303c05a82ef0d021a0c5be48bb91762d224ccc7ad13862c7c7af8b1a8dcb1eb44e788532c6a270c69a89c5189e330c5768af3142629445778af915ea54ccada90012616266490c840926ca01a43078919088e15a227cc7ad09f2270a179c71b05e61e5231acbe321c90d5617b83a5074e0d5441183e30e9e071431a436b80260054054836b0e9e1b443724abd8da62af41ec814917233214a8a8f0a96ff182c2b449998f5a273c4298e1926ca27146618715273a1c7cb1a89c31a6a272c7698c4f261625f45d887571dee2dea4bec7151d564e8c3ca48bb95e63d7c5a245bb807600dc1ea8a5c85831c5475587830f2a0b048e044f98026005c00a916f27ae3d7c4dc4489807a14dc0f48beb07761d3c3be881f102206340aa8bd906ea017c9e787ed04da07bc0f88f331bf212d42678e3d01d603e4354833306a208f424a84f908c61b6424484310b7628dc5568b4b16422d8c5aa8acd0e2a22a44ca86fa8b771eb44e289c3139a313c6638d35198215bc0008a95162a2ca4595929d158113e62dd88bb0b761ec44e289cb1972330c62789931da62484688902f233213e2491c013099924461158074920b103c6a548bb96962d8c587852f16a913e68e488bb165628ac584852104b2182c21b84f8917722ec58686750e2a1be245dd1c91246103c7668259086e5302372d0312d32005c89d8c030f52148436989cb20ca58ca2f0cb0f081e2d522ddcb21163e55047558b1a8ae32c645bf8b44899b121cb4c8017002a44ec2dd93d683d314dc0f48571003d0a962188ecc83d30a940f49102854b00f47c4853703d20a9429e88ba854b00f47c482a489130e84266844b209e122221fcaed15e62bd47668aea854b14f415281e9007a14dc58a8b29165e2bbca0a80fd165a0b8633d9156854b0ef401e84ad03d2025c04d8beb0e9e31cc16f8ab706ea38f41bb83332afa1eb44e589cf1da6214c29e82bb012e026c50f8a5d165e5704b118ad9038a070431a41e9807a3e2401e81e90ae2026ca05951e84e71ea44e28c4f19264c246cd82a50542384a068c7a9138634d44e58bdb138a264c66194db168a2d2490c80d083d309cc0f4809701361dec39b961883d314dc2b28571087e07a406082730bc200f437287a9138a331c482908f007a54a4b06882305c25432482c5370aca15c421f80c10f52270c69a920f138a313c64989cb17b63b4c34382bb1512568457c84630cf61d445d78c1717be085c4888bf88dcb03f457b8b5b05761ea44e289cb1386273c6638ed310a61afe5368aa5145e0ce417f8379062253146d18c0f0d021a0c0fa80d31b8e1a945bd87130a321d543c945e18aca14dc060803d01fa2bcc3d489c5198e1784342d08f13f517862b28537218e0302139c03d1f1209ca13ec905242509ce2b885370aca10fc0f480c10f52272c490827d04e62d245a98a7b0aca1ea44e58bdb29b6270c69a8c17241e27146278c9319860aec66786be84e710fc29b85650ae207a4060827d0bc215943d489cb1da61d448e48bdb1f9e536c4e18d35182e483c4e28c4f19260aec35f860f10922dec4978273179a2bd22f0c5650a6e030401e8b451c32547c0fa960c84fb536c3d489c316b6531457b41e9887e15c415d8097013600f425683bd03d22d2c5b18315255631cc16f8b5d095a2d8c3a88aad14ea0d4c2b282bb01361ff4342860f0c16022443588f304fa2b9417b83350bc223e44d4879b076a47f22f0cae5066a0bdc3a88aad146e0d4c3fe8c4f23320ed471e8b8906a20ddc9e7810507b612d447d88c51c8a33245e2427d96c608f42f0827c8d0b0ef42568b630cf61d445568a7506a60aec04d87fd1dde416c2218b0f0bc22b9417b83350dca022447983b517120cc41bb80eb0d0a0f6a372c33505ee07045c4833106ee03ac1f18685929215b218acb5d0ea22ab453a8a3706a62d5438a83150c1e182c5bd8bcd135243043c9879505ea3bec4be919918be266218acb5d0cf61d441a98eef1722313c8cc868483d307a401e92ab05be1d3c21f84ad0ae21ea44e289cb1386313c7698d351926483c18a86e50f52270c69a920f139e214c4e58ed3077a12b41a985650576025c04d803d0ffa47245cc8b490c1e182c04488f317120ed41ba83772b8258fa5ccc7a913963b4c8e48bdb17be270c69a920f138a313c64986870576026c33d8cc9182e2e64488c60f10922dec48892d11d8e191414f90809733332433d8bdf04f6072c48185e106020c0c56e800b181a415449d87190a451b9615d809b154a2d6c5a3860f0c16466422f8b0b0bc22b8431acc0d20aa1c6c8e0445fa31e096218ac7a9138634d41de856d01d6117a0f4c43f077a12b42b285710a6e0aec04b809b29b61ea44e289cb1386330c6278ed317b634d4649920f17321d3c63982df1a1e) (ReplayFast.packedGroup 6 0x21fc667400b8fa222ac1838305238e002a077c4e3054a1ea44e58bdb175e085c3a88bdf1da6146c8e4867b138a313c64989cf10a616ec19c9501233205041d280ef05821c641aa40ef939a25bc4e18d3513963b4c65c860f17ce0fbc2b686ef01d603bcb6d832d06922aea0a0d5010f52272c5ed8baf042e1d444e28c4f1926270c69a84e306ae0cc4075814086af183c31841cb8a6e00fc0688c8280171f4418383051b8e002c45c892f1b6e09c41ab81ca854b289c5328af31692299c3d487d10cf627144e589cf1206264c5ed8853060e0c145d78bdf1b8e002c45c892f1b6e09c41ab83590397421411041278f0a208c1e1950b28ca45bc00995011371048e01e81e9168e048c2718537163a2bdc07e87a9138a272c4e189cf1da6214c4738cc716b61f445368a2f06720bfc5cc9285074e1afa091c785282202ba068c03f03d200f429b8beb07761d3c3c2850b0a02034458a8b29165e2cb46a989cb139a2f6c66094f7042e38f419880eb1c0e2b041a48123024e4e4c56c8887286d034629b803f03d200f45f580d108be1d3c3d489cb17b62f7c76991c9138a313c3c284e30a02141c1a987d50ffa072c58f8a3314e20ce48cc86e505821c4c15296431bf216e43fc8b93279e12d4210825916190a963d489c5189e46645388a3313962f6c66194db16a621dc800821f1b360c0c4848b74839714dc01f81e9077600f45f596c301a2117c3a787a913962f6c3c284e30a02142c1a98baf042e38f4198833301d631940e586e502831ea44e58bdb0cf64ef4769851b17be47244e28c4f139e46641608719043e366c44a8140839714dc3d489cb17b627146618fc10396151445d810283972f6c769843d16361c5415f40d18a6e117c3d489cb17b607a401e8beb0f0a1404285874f07762c645a480d12c1e19ec10b81cb1c7a0cc415283511177048c093888789220034245445f83d200f45f5878509c61d3c29b8b1d168e2d6c19c86e50f5a27146279199138634d44e58ed3197229b45528a2f0a360b0422f897d0e322ec44318efb1106243c3cd86ef220a364476380f318564b42377c645110d0a9636f82a48dcb1eb44e78853138634d41dd860f038215b4075819d2a6e0cc41ee83771eed03de3c280f7206105068cc8141017918d62218b7e8a370bd438d879489133bec1ed42a59046141cab082a50b890d5677d821f11964412160d1c919261e543c9930d1df50a96710814f190903de1df8822807f122401e853703d20b045a58b2116622d8c57d87d1007e0d5417f837915ca0cd481d82a501ee40c43be89ed27c646a458788f911fa14844738ed306ba3c8c37790aa81ef2b9419a85450786208c3a780f6854b0de417f87d1074e09c48be91a881ef063417b837914ea28dc07b88fb11fa2374769904523821e6a07bc2f713aa2b3407c8f331ee500fe5aa8afb0a6e2c845a586ad03d200f474f8ae5013e146c1998337159a516c818877d173e150c587921918ea260407b803f183a0a94707451b86f22d2c17f903b155a29d451b82310a3640c4a2d89fd1599146e1bc87d116962ab453a8a3709c61df45cf89ed161e14bc90c897913063c5c47288e320f6146a1f7c9cd12de270c69a860f0ada064432943559cd613e42858abd17ed0b0619c82c1091214dc3d689c51396270c4e78c4f198e3b4c69a885306aa2c7c5198a7115522d245978af91b4646644fe831115960dac57191a920e207dc1d3910723823bdc7c8436b9cd608c427c945b17ed0d5629b82c1091200f40f4836b013206341e18abd10461d3c1aa83ef0f5a273c4299635138634d45fc818d13963b4c4e28c4f0dca0bdc99691a920aa0bcc1f0816b19262bcc324864b038e18d42b6910522911b963d689c511ce2b4c3e8837922ce312c65b813701f206e40db43ef8f5a270c69a8bf9139e214c4e58ed3138a331c1f782f720aa303417991c909861b9417f8c2906f243741d39313108e0f8c8e093ec8dcb272c7698c0d0e260bdc64389c5189e2bcc509919919e2470436882cb0d4a07d412343ef9a6a2fe45698add15b2283c54282ff06f227f41d38cfe86ab1eb44e78853139a25bc4e58ed3138a331c50d8a5916322bb456b86e506aa0de417b907120aa0e9c76a83e3238219248f2436b8f5a273c429836b09c61df441193e3074a13e437287ad138634d45fc89cf10a658d44e58ed3138a239c62788bb05ee46a484283e102d6324c579838b03820fbc67887190eae2eca45dcad315ba283c5cc46e595da46a456b44f9846251fa160c3390a6e122401e81e90f5a27144e589c31986313c6638ed31a6a1b9427c818d0786208c3a788bb13322fe41608d0f0f5a273c4299635138634d45fc818d138a264c3e88d2f17c64e3c7558a0917e61464981827120a52f8e3d689cf10a6271466382ff06f246a41048be315bd34be3d689c31a6a2fe45e68b4485831eb44e18d3517f20f0c0c689c5198e0b04687cb49165e2d4c5548a3313ba27f45718acb17c708c4a2d42c18f5a270c69a8bf910461d3c4e2899305822f8a5fcc03b006e15bc52e42c18f5a272c76989c5198e330c5fc8a1f16560bfc86d82c097f30e9c3d689c31a6a27144c98cc7189e324c5fc8aa105fe0de44fe8cffa98a0c64340868301a620f46e3886f1106300e07989d097f31f4433a96df17e52f8e3e88b450cea))))) (q (q (q (ReplayFast.packedGroup 6 0x29cc7068f33086203ac9c989571efa490c4f24389801a0a4404c8537003e0c2440a85430a8a024422d82371c9238321acc3f908b50c26148803d28210a46184853d05210c26184800d0a6e007c0f4803d19be206c3a789230daa0232148c309001a14dc00f81e9102a0a4436a80aa852314dc00680ad03d20c2440a827d003e00f42a185450152025411b850300ea43543d987b514c60cb41ac8f15052241621acc5c5134a05dca0c4309801a14dc00f81e9007a208c3a7877d1246004c00b801505fb1b54480427d807a0034412881f078609f429b800d003e00f45ce87730e9e209466f81e90026022c2d98c0b099909f629b800d007a209440f801f173a0f0c5fb4141926615ba006c53d001900fe6d18af8801b07a401e8537007e0c240a08b4b01823da43b9881b04fa12ac7db8ffd0e22041c366843108a22c3c41c84ab0e2209b41d28afb0a6e2c8400687eb1d9a53a448e82ff06f204dcaf1427d807e0c2401e8537028203040f48356801b00345aa4179989e331c3a3854c828300fc01e814102f21de441c4209870e55341c44179807a07a429b8141061250b42a1950b07862dda0a0c03f02f2050439b8fba828300f401f830902f21de4411853706b203f4104814116522bbc5958b2d0ce6455a0a0c5bb09c61f5437687fd04fa1ea44e28c4f1926331c01e87d50282138c3bc8823074a1ea44e28c4f139e214c64988e7198e0bf2193c7131f750bf619c82ff23320de46d183112d164d9cb1a8c0f05de034c8838b7b03ba225c09f835a82832d1c54e8b45028219cc102833921ba493c394868f107d09f63d489c5189e324c4e18d3513962f6c66185bb15e62a2457b8af520020ce443b919900d2366c433890704fa495418192d317561d745ef420995da1ea44e78853138a331c1d28a4f05fa082419c82ff06f25a2c0fa834906320f74174826304d6032c0dc8327009e16ac09743598a6e00fc0bc8779007a0c24255882310360e947db8ffd0e221fac136914f29d2383c09b843108a21ea44e289cb11ce248421f82ff06f20d6a104cb1923262afa0bcc03f007a0c240f4817915de0d5c07e87a9138a331c342853702f22c5401f803d03d20d5c59687a9139a33044e58bdb28620f0c411874f16522cac8fc8217066203ac07c94cc82f300fc01e83090a6e07a41ab80fd02f2082439b8e410d46108462e88150a6e0d5c07e89fb03ea0bf439b8e410d4610842a284192aa20ffc3d48ec7138a171c66391751e1654140a4818128e206dc194820b28e50bf617e8aec841300fc18481790e9e00f40f483570f5227144e589c3139e313c7698d3510a60d642dd8c9304120e941e191c922de5a6405793d70c6a400419c831123323becb454209807e00f43d489c5189e0d6464985bb139a33044e58bdb198e0c240bc843d08be150c23085af15ea2a840c687a9138634d431a89cb17b61d3c5ef89c5189e324c4e78853139a25bc7698cc707de1c04a3881d90b6e170c3fc837706720bfc8cc8da310da082416091bd01f21e940db81b91db10fbe1f785c50a8a576c04845af8e9e14dc8fc821728ba0cc404880eb01f25b542d78707211e07ca2d7d5db22bd11860f48ef52cd9117e29b803f007a07a41ab87a913962f6c18481790e9e27146278cc706b216ec649843d17be273466089c31a6a03f43ea87fd168a5a6495a867323f2063435a8c17042e10c4a2e8543137e0764198832901d603e4199856d0b5e2b1430d8d5512be01146dd8dc6887b00f40f48357168e02bc2a1947115ee2a946a88ca913fa0d2456443ef8292500c5c3870e86b314dc01f803d03d20d5c3d489cd1982272c5ed830902f21d3c07e8b19090e2c7458d83c323f2408485882170d6a10c42a18331065203ac07c83330b5e2afc3e18d5482f300f40f4835701fa14dc41185432a160f0c23080af0f52272c490835902f25a6400984870a2a268c2258a7b22750d6638889d7229d0d5e7b48773078602a2006c7372a9600340bc4309807e07a418443158cea4c62170cf252631049e09f836081ef0f642e2898b001a134c02f90a306e900fe01f803d0a6e049c17080f701810b8601e81e9007e049ca1683c320621df441c4127824e1ea2152c3c328ca072e00988748283368c57941278282049c0e5803f0a6e35e20e5c141007e07a401e81cb1066337c40f94650786291c2e59698839700fc01e88331072337c7e54141807e049c7ee853714362a4452c8b19162a2c8c58f8aed02822c74a7893d90b9e174419c837f0f5a278472b87251f564e920a0c53703d200f441980ef99be03bc40f4127807e00f407bc3bb285903460aa83bf06dd00fe068853703d200fc060803d17d60eec07b85010a0e1d3c5908b3116ba2d2c09396431bf2053c2dc8c8517261fe41ff800d279e1a9421081ed161e0cc421d852101d646fa093c3bb16ba2d8c5988b4b155a28dc7728b55062a118c38a946f05de0afc57287951286223c46f89ab253a39145668baf06922872077c3c3090d034601f8537007a034407e80ef162a2ca45978b2d05c22bba091c16b201d03be29b803f01a2048c01e81e901fa049c27182a5039603bc0a08af886ab30346ed908482832aa43d489c5189e324c4e7885313962f6c6638cc30b76368c19c837910da466418881f502821a9c1ff95130b92191c96d4141a9b6) (ReplayFast.packedGroup 6 0x2d743a881e715ca0bdc60694351e8e26a457d837713262e24136814c83cf002c29b803f0182002c51b8aad0a6e2c845b180d1001a209c5b48b31007e2d740f487c90e2e1d441f289e7132e05340f3826d13ca3f5478b84e306a60fe45aa953704525ad21fcced31db60afc42793032c0a09d21f2c00b001a209c5b494ad16c50b8646a827483d31d4433d87c90e2e138c0068643213222b47b28987135226544f285d50ba63f3c0a68f8f0b0e49bc1c895370f32366c0ec88cd17f900fe0058b63001a209c5b487170a6e034459086210efa208c1d283bb15f6161c4f289eb1e2e214c843877d173e13e401f411f9da6144479140d1801607a4818803d0016003441381e90c4203443c290e081a3002c006882716d22d8c38b853701a22bec2c389e71da6279446e837f164207a4818862121c21d3c771823128b62b3407bc2ff1ae50346005800d104e2da40f4903116c603444f389970c420efc0aa88230e9e0fe45aa8f3904da0dd201fcb5524322c3a005c53d001a14dc00587d503d2188432187fd01ee3f7408f8b1f14662aa457c8b2f19ae0b841f28b5b0f5227144e589c3139e31f466388e71da634d44298e0506ce08241c38863176222544ae88b3126e118427181ad0a4600fc5718f911932421201fc68715f208f401f8495a7fe081a230c78528ee0fbe00b8013002a26e21f2c7d51fba335c17083e5283a0d0c1b58ae287cb2be4519800d155214dc58f8cd70faa3f7431087ad13c24f244e289cf0e4e1cb463e8cc711ce214c702820910c6225446688b3007e0f949ff877d040e5ae441143e599ae2be43ea8fdd0d4200fc0c693ff05fe0c6486496268613148c3c942e19ada549a08fc339001603dc38b87d51fba0e3c4f040f7801603dc08f82e116b60c2419983431c7a2b8c1149536861314dc58f8b2f001a1ea44e18d3513962f6c4e28cc7155228cc27186210c861ff418487a107ca1c9c397872d225a436c4318d9b121e25745f581ad0e9e2f7c20a43e58f3e1ea44e58bdb1da60264006862107762fac2a2874f0d6e303410b8ae31c7a0cc41a48102861314dc58f8b2f001a1ea44e18d3513963b4c4e28c7d155229c451984e30faa188432187fd1c0a4f241b38d9b1762257449b8beb0e9e0c243898d0b035a2c342918f910dbe38820d6cceb035a3ab2184c7a9138a31f470289c31a6a272c7698c4f06120b04675819f1d590d9e396932a861349ec3d58c7f24dd0b86184800a835b067c30d411f81ee1df4006862117d503de0f4800b10221f5400683bf02aa2f646b38413187d03467c7837701a1002e29e81e901ee047c005800d0c42322c7e5881a823f0034310811f11de06b40f48811001a188440f85e32646141ca7483671c15047e0d6800d0bc607a43108c8b023e004c7058cab0b8a2fa44c541ad801a188440f85e3035a54445f48c3e823f322c0f4866481ef07a4006882701ee14f4005cb6516be1d4433d8a7914762ac459987a9188227144e589c3139e110c220899317b6214c35b811f00162bf208fcb6516be1d4433d85370f52272c5ed86b7042e3b4c4e28c4f16662c8c620844129c229e451d8ab1001a18841dd8beb1c7a15143c296c30662140408183490b4a047c57394b70cd242bc38c86bc81ef03dc006882715fa3f741f7874f05fe14dc5918b6505c20c541f28ae7068629e451d8ab10a6e2c8c3d68b75138a272c3408683198e3b4c60682f30e32117a1f2c36b07c9117e1bc90dd0f490fbe00686210a6e2c8c57e8b6514f2208c1d2843f1e4a2d5c3d48bcd138a0d0c6618ae707de33a221fc00d0c42208c1d28afd09f22b9c1a18cb081ef07a4006882716ca18841dd8beb0e9e1df46bd81551ed64c941ba956d159e09b407b85c51b12342c7928495138a264c37c443da1b6493a1fcc00d0c42359c07b43ef8da61b646858b571b1a2c421c4c00d0c424c8c172881e83d3003431081e90782207a148c77f103507a629e8537001a209c0f4829101823f7429b950306122c7c5198a7115522be466b8b5b1b2e0bfc19c931d13c213242ea8c0f279219f433f920886131ea416cc9c518fa52b2148c00d0c42547c17182df0e9e0f040f48827171238f4198837506ee0ccc075813728260a445b18b6915ca1f24a3a42918a6e0b641488b2f15b21f247da42918a6e0c2415d87ad266227144e589c3139e313c63e8bdb1a6a214c6498e390ada02f41488aa92caa2b8c0ca90af152d0a4663e829086132c7c58e958315ad0b665918ab1166628ec5b28b5f15ce1eb433d89cb1386273c6208bdb1a6a214c05e8443088258442b692c321090a467c78377156d09f64e289cb24f631f45ed876524dd07a60068621282900f631b89c6801b14dc01e81e9001a007c148877304fa41241ab8537003e114416c427d801a00f429b801f052209f405681e905f73da41ab83c309563edcb588a3c852314f429b800d003e09f414886cf12f602b47ee81e906123be42a293970efa0e241e18bad14e63ccc11b915f0652171c78a8d830d460ffc1f78d7513ca27ac75388530a9a0bec1c78ba287df2c8c5a68afd1bce2b3a1c4c6cf01562fdc2d943098522003418482d98a6e007c36782d900ea13742a29550861314dc006801f05221b3c2a1854501a90a4629e8291007a271c006827d0a6e02b400f83890daa0c243a78815175a)) (q (ReplayFast.packedGroup 6 0x20fe79883e4907314849df90c3124a247c42989ab234a20148554811962e2d0418992871e391f662298e51237214046ef44579cd6115c11886d300ea13e486689011e66427c6f947c98cce19bc3e1c18303a51d9674787a887eb00b40c486a909b60fd4a6a807c8e8f2a640058ab48d670bdc2908047038e19544b5896d118a247c7698dfb08e61acc8d7437da4da534a111c37d04451be687c87088ddf103c59c46e5846e1afe68f83288cb73a2c32d8a9a8d7b150c5d6823720951a862a18545120208ac8254685815a2cda33ecb3916821c7459e46659622103c5ab463f958238a4594463d838e2afa31bc7cd167904d62d081350262158c0c192ac8c37186cb5046218e5242fa30dc463007a2c945ac8ea71e2e2ad453e8a3f0c362d3c3108b6d0de61c9c34886990cf219dc1028ba70aa1186e78b8b25123e3a9c55a8a7d147e148430d847516c218dc87f8c010e521cac8cc8a7f0aa118de02281f50406491c5744621964a118c01e882b2bd2188231ac7f70e7e2892310cea71b562b4230dc6ad0bff007c5a145b981f605fa2d9c1a503ad16be0f6904a8b5708c46084577884616742b180cb0d4e07d418f456184061c9c93641ad91ba2c946b982ff035a2bfa21cc43508722df228ac3e70889137e3fa87f30732289226cccc71206495418f830317560e346cd44cd871e476a258c6d70f7912b636b8a72824b4d341188c750dae04949cf44898cb612c2243c1b307f111862a88b2488bf113420c848c887f01f46428f4087f318f4005863e87cb137c2ff438996ba2ebc5b142538016094a1abc3130a9d0c9e3d48b68862739c45a042fb867e0c0c2bb429199861e0c63e86751e5637645e98ea284ff1b44351426b8fe6136433841e98a02143433741e79c2e384a0f0c943189e24844b48475214e19520d6c0ad168503f6510855081df1b3c03a93fc8183007c578407180162bc201ecb2511b62d62006c5e11641002e005800d0c4220a440d874f0a6e007c6458291015a51ac4ec8561007a3f2ca8580ef07de31cc8b78bed0e2e1b242d9827f0daa161ca1a89e515c62b7c56a8f172431002e29b800b00e203f44a2853d0182002c03880fd128a2bec006877926462da4310809b064e27ac4298823074a0bec27c908681fb01c400680fd0a6e002c31081e7027b14f406040fd80e2002c256889080e3002c006862103c2374400581e10a7a01c418980fd001a188478285371b6a00f40d6813d015d03f600686211b1501c6376800d0c4214dc99185e307121dcc2a1881f074a07a407e826b22de121c00980150a2a01c46a98379067227144e79313198e214c8959505210a0f6c0fa963305d22432135c00d0bc64c8c7d9951083d34d2495887fa83c3002c0f081e904d61ea44e28c7d064f0c9c2c3426b801607844a2800d0c42209c0f4826b01fa1ea44e289cf18fa331c429833906ae1e841938b8086af002c29b81e103d225143bc92f5074a12ac1c78317210a0f6ca8c81f515a60ba41a4942904c509ae04d8945001a18843bc92f5074a0bec7db84f929d507a629e8945001a209c19c8afd05fe14dc0068827128a188497a81e916be1ea44e7885313962f6c4e28cc7166603f457e8b23074a29e41bc8d73062e0c648d4968b26ce2b3c0fa80d315ce0ba441a834904d6098c02782171bda2c420f4c9450ef2026c0068621087e0bea0f0c53d001a18840058827062614dc0d681e903c204f617f833906ae16ec1bf87cb001a18847c486ed0c861ff43d589c51386273c63e8cc711ce34d442983871c0a3d8c2a183e5031a04f450f8209112a2334607831701a64ffc09f9626827b31f41c38c4f0f96324c09e43e598fa0e1c2dd87cb00260054a1888f5027b04f41044357867214dc5488a1b001a190c3d589c518fa331c74b8587070e13247cb915483c300343108f8903ce190c29b8b1d015e354c17f818d154a28bc1bf87cb138a273c63e890310a6161c1c383671c0a1c9c5d88863114622ccb5d83391506078410381c9047a58a20f4c537001a18844138313035a3e240f38b5f16662c8c6bd87a928ee272c4e189cf17b634d442983570f4607a21abc00d104e29e45588357074e0bbcb4541e98e9e1ea44e58bdb17be3b4c4e28cc7189e0ce406881e886af0034a3b874f0786063432187fd182e1adc5b78a0c83d31d3c53c8a3b156219cc33f8379062e117c17a82a30f29034698680d124f506b67c481e70c862bb45098a5115122bf45778af722de06b40c694770f521d3c4e289cb1386273c6278c7d1da62f6c69a8853109e0ce498581e90f421e8c1b38c1719662ec477d8937130907a63d489cb17b62f7c769884f139e214c4e18d35138a313c8b7818d15122944509930b03d21e7c60b82c10e5a1f6424441e98f52270c69a89c518fa45bc0c68a8914a2284c3fe836716ea366c33f895d17565b3405992ec835b1ea44e18d3513962f6c5448a5114261ff41d288230e9e1dec8b7818d035a1e7c60b86b7059634a20d6c7a913963b4c42789c31a6a271463e83671c0a366c5d888ed12ba24dc1da808705de06b44c241e79ed20f041ab413d92ba233444a88e7120619f433f8bab2c4e456489a813d2d95034626384c900d900fe9868522801714f400580d1007e14dc645800d0c4236a4060403f8a7a002c5b1800d104e2da43e48717007e) (q (ReplayFast.packedGroup 6 0x1e8426c4bf7905657a25f6c0191c1a4e5c285878685f736244e28cc701b21cac6a580d9067e00ac34782fb063e05cc94c4be390561fca0d2c1a7034a0cc25e6c6d906961ef43e085a3105d2e9e3ad95e10f252e8e40489f118fa3d3c59c4b9f9b8e101c5d84b998e16141c3874b7f8eea3efa5bbc70b0e22134c2574abd8a8214fc0484ab7836a005a54dc38f22c92a0e1db935e94ff0264ac04a7b85ee3c8c38980a8948f46c42ff4a1d96222c247dc8b0a8bfb204459c4555874a1fba092c0ad166e291c09280ad0b8e155456185fd199a2c122fecef31c6a25aa2aaca47024a02b42fe8555104a171c11e834f1a2e16547e4934d16722d0c5828b3b03c31d64290840f0ce63b24395872903c21532092c0ad0bfa155441285c7024a2c5c425cff1149d049605685fd0aaa20942e380b90216212c1a7812490973fc459d8b27166e38ec582468589a243e22aac34b0d0a02b453d92cd148e319c50e85c71ea22ce4582840f158603640e3884b0aa929ee5238a1d0b8e29ec5948f3d069631ec58384b1168a38dc5a34a7b9e7a29ec36b84b10f760d3c2d64a7b815a2cec0568a47143a171c5828b271c6e31ec5958e3b16a1293e59b8e2b15850e8e67083a3147b338451e4a47815a2c5a51ec81f27f628d631d8016943b02b458b86091b522872514cd911585287605685c71fe2319c59b8b05215a31ec5619235167103860708090805f01e4209802f06dd2856145837294074e7c04b8a02941f14ec29c8091141b108c7b849ed8062040c0d2818a93c32b443a98aca93b3026c3ba93f89347134c87c89a29393294c3f049c78eea1ddc00b49c18d8e01d43c349bf8a8a26e62a18090812b3fcc40340939672386459e4091812202540498016934b1f7c5a049a38e021b124cdc5c72ada4a1c3ef499989823c8a4cbcb351317002c59347c380162cfa333c7c30ccd26161e083c31f3e005a4bec4f908ae08c47358bed03620cb24bdc6df19f925e600b862b1ba125de26f8c850bee0e6c3fb4975990e24846fd8faf08e1258e39b87f30d46251626d8c5c921f1e341f149078b1a28b247ac3c3002d236e3fb85f71f450fee9008ada87df057c0eb818a86ab3fb426a40d1a0960fec36440af96c2002c59d40a99c5a4404861404396121c5458640339efe2c6a00bc90f0027072c81880131af61ea44e18c430f8e022c77a8355120e02ba009c355015e005400b80130086022c5d080a927ae0fbc0e59031006658cc1a189791386310c00b801500263afc4a2897711b625d4b4c8c810422178c1cc91748153004c0458015002e3bd41aa80af1b96072c81880332c660d0c4bc89cf10a6270c62189cb1da62714627896311ea02a489d912f139225ec4a2860911b65a64448943126161854606905501a24edc899497b802a005c0098355015e022c0218ba08153004c00a8017015244bc4e440a9839640c40199633068625e44e18c4313963b4c4e28c4f0faa005c00a801312c623d420780a90e9e25145e788db181a1ca4395924a81530d5405480ae87df022c77a8355015e072c81880332c660d0c4bc89c318860fbc3e68907920e1d3c054497983961eb481849079b9620221aacef50116372c00b8013002a25d41aa853d28610d560199633039640c4483944306861ec44e18c4306aa3414b4c4355802a005c0098907288625e43e389c112ea178c0e59031006658cc1a187b1139e214c4e58ed30eb20d524bcc1cb2062241ca2180332c660d0c624476f8f460c04181883d150e21bc3b786b692ab1cdc8cf49019dae3ab2019c033121d18d664287430e6e0e6c7ba45d78c6a137a019cef50116372c019419792aa13246cd85d705464592019c017002a004c01988f512c6072c81889011972065c6bd895f867245c20cbcef50116372c00a8013002e24044e18c43125e5a6477a895f26a20fbc4ba95f50bc61ff41e28015002e004c021808b0d9a02bc3ac89450c124ac43fc8197170d257e00a8013002e1f5448089c318862714663892f2d32072c81887fd0086258c47a80331dea022c3a787870f123afc4a288091cd625dc304879f0f42268c4ba83390662178c95887f90a6e1c4c21e89c8925f004c00a8017125e1d3c021808b0d9a1d64057492f91b624bc4a2cef50116372c40748db802e0054009860d11b524be0e58d3f206124060e587a9206118d65e0863483972404483944305fa5a640e5882b1af6005400980171dea022cb1982f7066a1f1c1988a35074a18be404905f26a9072e483944305fa5a6400a8013002e3bd404589012c66072c51a834d270e24bc75f897706620e94404880f12ea1f1c304862f138124be1a6833505ee27cc4fc8ea710a60cc41d2935507b627041bb87f722da171c6c889c892030d2c0e542fd8026005400b890122760bf400b8015002625d4492c537003d24069f79431120202bc48394430c1a1d64491d14119661e7c75b4901802a004c00b892313361b5c4804923802a005c009932f002a004c00b93ef286215244ba800b0072510c4bb860d146a1f3c8398806921f241ca2141cb802e00540e5490780162eda477d3e10be20adc51448ed80ee0a0c95c46818d02240a46dd399286122ee21d914119e922462c58cbc911f0b4c15382608bdf17bc7b04887964a172c5b64875874a4692436cb130a92190c50a80391609) (ReplayFast.packedGroup 6 0x12dc44781f305ce07d405f80d9030e2c443328c5b1ad1061e17380bf01b217fc50e838f066e0c7c4708c5f0dde154205fc18715a100be29e82d50a6a135c5a0853d157a4a1c2a0853f16762d0c56d875927121c4c38b8b3d05164ed43858b99017e12bc3c482e5005e1612302c72f07224b0222ec3371c8508662c6853f0f7e0d2c22e883f0b0a040410c84fba5ce35ec0e942198b1a0b5429a853d043219ac2f494330fee0dbc26bd55b28562b0c5118a6115322d0c1e78af0843316343df83330f760b5429a853d0a7e356c10c81d30cde135c37381b10c0908662e385f7030605f40c492870cde07a41b7851109f61b9caad94fd13ce3b4c10c87090e263754b638f230eb22ba210cd55b29fa279446282190d5207d431d8ac9161634ac570463ba67a003c4dd445d88ba13f404c87c885ab14d429e8abd05aa2eec31d858d0c4e206ca85850b107d18ee55e853d0a6a2a2c16a8bbb074a119c59d950b07762de431c8dbb10361c4c3a7863b05ae335450289b310a62ae45784a05981a474c5024ab9a32646a455c4cd595ba2bcc6068ee9235120fe78985848c7720fc88f44678a7a14d455e82d5177614d429e8313157a18ec233896b13ca375c192950f19a92eee4128829102a0c4c5dd896b13ca0c9466a846705161c2c38992ba99ab294c6ba4bbb9052209431dcea706262b0c6c88b1688cf0c4c4b589e5064a3f646ba4325959e2d347798b1085ab150429f82d50c7618e42bf95f485ab2a2c29a853d103e208c41288290e9e0c4c192833106521c3407583330f6a0d2c23382d50f6f1de43bd801688cf2b3c5a68b231a5a2c4406c8466864b207c29a8a8b0a7a20a459d88250626208c55e822917761de42858325065603ac16a8acf169a2b9c58886b3866e1aca16acb3b1fb235d44f2888d05aa560cb6b43258f6e0c942c24bbb8a7e11746398101278e1612545cabd151628f49288bbb213a005c11b870c95172af4545881519a9336e11590d499ab542c22c8e0e95172af4670950a92ab2d1438a8b488a67447c41f8dba896714f459b41b185ae13443678abd12aa1c4c3a18c850e82335462985c70a7a2cec0d8858108622d0c02a84b30f6a4f2c57844b3a78618dc38987bf06561fb41d28d6b1786336a0d8c9550e821d0c6428cd50a6614f429f84d109661a7438986cf0c022af416b8a8b0f6a1fb459d8b4300aa4f0c0d886371ad506c655e8cdb2db606c4afe850f0c1215fc6a08aae9ad7269c6218fd7074a35ac5784a8b92aa1d0c642874119aa1c4c36784d105ae2a2c2e38c538a6a14f459d8c5310da2b0c99e85210f263bc44d84c53958a2c645338add01b2303486b854e95171efc4aa8743190a1d0466a869d0e262af429a853d0d9e134416b93cb0fee36041bb8b3b151618242c280eb064a07cc1369591267a21b42908793135626a44468993029a0b52545d33d1bb621b42908793135626c44d988dd12de214c5788c5308aa0bfc54582f89bb72d245a79687151533564158a250fee0604a24866a92ab14d429f895510562f8c3fa85f51e3228924aac5350a7a14fc26882d712aa1fcc2e38d5b0d5207d43678b3b18222b1458c8b0715ba0364695854f18be23224aac5350a7a1b3c26882d70f6a2cec4aa8c1190da3044561486d90da2c02608d33d15b602a629082f7215626ac462891f0151255629a853d16762b1458c8b4914ce2c1c5a78add24be19ec06c833712aa0e94195832901d6085c76590a9175d255617b8337101227cc4fc88c5115a214c695830b07b5134616b873718221b3c29a801f1956209455e853f0a822554ab2916113a62e6438584af0f1201e4268809705ca056cb2896d092ab14fc55e873712aa4ed47118d5b1ba645d2608c2d70a6a01ba16bc53f05ad119e0e385211de633544b5896d111a521c233811485af0b5c1148abc85af1b74acb834b1e96014c134939f05ae460c86680908363051c7d3836f036216121d1c22b18210d6641283a285bb0b748c3835902e9180e73387731e0a06d41fc86030a12383a6e8c5371675372e21d928b19d529ae195832914d6006411d4dbb8fea374c68742a5aa160a92008caed15ea2b4c0088aea9b270eac5784d8b903a06d440d4d8385fe2bfa6c0d41b167925164a287f2925b09d446a892d09dd35ee97380790306411a6bcc00b15b5334e3d48cd3193535be33f890303ca1ae241ccaf515d62b4c41c8af29acf2b4c9bf8ae29aab2c34b1c93509aa3364c1e28669013214b21f2c7f707ca1fd2697cb59199f002c59c4b799bae36d45bc8016845b08b47294cab9956333a694c7c10f7a16344174d1f8b221b6c728845322ee140426a4d1d95e22d0c5828b3d15b61d4c65e4d17836a0fe2687c7f320d21fd25b9c73716e64582682c7f50fee1d0c512447788ee529a645c62b191533fe40f881d2d8633d628683f8992b0d0417b837f075632546954ccf8e6e306c3f9818900fa0acc1fa91d0997b42ac7428ebe99631b5cacb4cab8e7a1fcc64ccbe909b62552645c62d002d320e28488d78366005a0a0c14111ad319e1a4945898bb00748254c4b84161a9c2ac84b6987f1a8c35291df13a630ae7fb85070e1530a614586a317323fdc9da4c0b80ea1b24825953b1a3900ae2a3831b00560c7c181838d2531136619a82030ce6330c6638e610d2a151c18d84c70812)))) (q (q (ReplayFast.packedGroup 6 0xa1e00580ef0e6e04f433581770e761ce41438b6d169a556c9dd8e6b19d231ac285892f2dde10be735843104620d244be8b331a7a0e94633428780161cdc07787130cd605dc6b69678846b01d4501413d80161cdc077866b027a14dc3898235163a2d7c8a689b70ec908d611a81770e260e3c97e42358a8a2db209ec5370cd604f2077c53701de002c00a87370cd61c4c143853d01de002c00a87370cd605dc9478161085e2bdc58e8b5f16c22cb4a718a2f154a29b44e289c318fa310c6518234885f002c0bb87130aae16ec217455780162bfcb648b6c885f35b421785458f52270c62190fa885f1d640b087130fc210bc5098a8915da1ea41b389cb138639e47698c430f261e546818808885f1c4c3ef8759070e10bc2608574885f1d640b087131a9a10bc7c991c8885f2ec43d489cb13863b4c6218793243a201c14c8808850f2da45b58afb085e2d7211ad21d06ce0e1c51c90411e5d05de2bd8a6f15f905d610595f0802b005438084ab137e007429e823727f900564df8737001603bc39d956d0cd64a3c29e8175002a1c4408382350c3e17140bb86cd09fa155a11ac01d27f900564df8775271600520bac28702e9052611a801481df15144dc80ef0cd64a3c0a48537003e1b3c2e186710eea50a403a40ef8e7655b494785370a7a007c36786ef0b8a12ac380865b1dba412407785a303da005435381cd14891bbe311861f0b7a19c60e58235a80e05d2077c01d046a03ba337d65128822fd2335c66b251e053c4df9651051651043888505295119ae947814f137e594450a81890b8a199e25594a8832f174c1c789cf10a627146638cb92cc621ac79b88a1032e0722332c0170eea02aa31dc58b19dd17fe18d8551258e44da2dcc5c729911626655827a82ff03ec1a68a6325b205fa296c66b0ce218ac29645819c7a0eec414881f103a18b43158c728aff15f41cc8bc10bf21fca2bec7f70bf63e8a2b0c38108461fac64280e30ac515061a680fb191e2af2046c1b5011914fe36a850188a6383455e44d3838a194a259c53707b112268a38698842705642ce80530b121b5c10944598b420d3c9a6442b869e169c9a64213869608c49238d6118ba0abc10943d9895a007a16dc5a300a500e616d8039177214dc00f86cf0e863c7c5d642db8a6e007c25680390bc6116206acb0316562ca48898b2e807314dc06a82db0a7a0d3400f800b0072150c2a28091046e0cb419480f914fe116c55395fa85b714dc8da801e82b30d2c9a640d58a8a14dc00f800b007205643678b910a6e007c0ac86cf05b6391c29e85370856056400f82db0d9e542406a83d90292023479940d58a6e007c0ac82db003a122436780d5001629dc5f64489803e1b3c29e882b0042035216dc6cf1759056629b801f0856002c01c911f1056056479887f902f6171429e854314ee0244a518cdb05b5056600585370072447c415842b05b614dc00f86d7001600e429e8159175a2444115878721a90566005809714ee0562215c00b0a6e007c259842b09121fe401c8dd28967122429b801f0d9e1b5c5f18458891314dc00f800b09a610ac36b86cf0e920adc3fb882b08b314dc005803905b510ae2158e8b091110ae28387872da6025c215427b84f6002ca9883598a6e02b213dcd810806134441284b304b611649fd8c8b04f62cf43f7835889630d3c25844599b020eec201425b84b6207a1accadb06b22ce475c898310a620942808ac328de1d3c43a881c86b30d6441286cf08b23acc8458e81077618d44a2450195b6439c58284fb09ae2ce227dc2f70e2a3b4475c44d78d9e405a268cfd9168112ce2018d81104a031222cd3cb0bf21d0c9d540c5877636a440e850d2d861e1497882df17120dd41cd80c502b5100e31b8b4285cf20ac4bb42d5817e2af41a682d512b6298a16ac5950a6a15041a685b8844f0cd45c1838f0ac227920d8c6dd291502fe16a85350a7a2af4173886d017e2ce42018b17081e2b0c06c8551128e224c70380eb045231a205fc53d0a6a0b5405f82e7044e0b5c0d84227862611641138b2488b30c4c58b8b4119f22b0a201c86d16722c5c561833b15b506c617380bf05aa14d429e853f09a2100c26e81b10d9e1ecc59d845918a61c4c60844598b8e4f2c68e44038a6a0b54173886d0a7a07d45a18b3d0ea62b0c56d90ab29e634aa173c0bf0965089e5688ce5080508665768abb15d62b4c19d8af4817f163416a85350a7a150429f8abd005e15fc31486250432241c3e0834b017d086601786250c52005c2bf8abd0432089c6344219805e1894314858d05aa0b9c37381b104310b9e01786250c5215fc2be85410a7e2af4afd94411e65086616a857f0a6a14f42a0853f157a02fe26b94a92be900be2c682d50a7a2af40178237095a02fc36782e7043252a422c8b7f1c1e20fc3a7882b250e342c56d938912ad0b9e55e82370b1a3ccc194858102021ed470784fb03d307a4280866684332af411b858d14fe08643da832d0b02040470782e5002d086627d8187834e4b9a05fc02f095a2af411b858d05aa14d429e853f120e383403a86c70b021d3c799808d28a20b9455381a7158611741d2955b250e02fc5f2838f174502feaad84dd187e07d410687130e7235442e3899b13ca237454d800f15d900be2c682d500a614d429e8abd043220ac017834b0452) (ReplayFast.packedGroup 6 0x24be6408f5922e9181e3d080db1b7110f63e78aed25c23fcc2f187cf17c62bec3fe9531067224bc57a87a10f56271466390db1986221c627864314262a2452887c70f3e10f43948607269e1a5c0bc492f8bc632048ba81f506ee3af232bc5371fe511265788afd15d62bd4207854908922bec00f86570b8e2bd45098a890e262f8c57985cd125e1882224caeb0f52272c4908af5081e284c52896031a96582c069895321721a4487f92d5040a215c22480490a3a11d24a9caf50e521cac224492f8a92007c5758af5081e24bc3898657a172195c569492f95d62bd42078a1314a21fe41bb892f0d2a1e8c96a80d324520c72497c549003e3c6c32bc6d70cad11265758a8914264d3c2908af100162bfc5d8885915ea103c52887a91396270c6a58921188634d422484751802080cb4a44498ce619dc3cf8d9b269e244c96a8ecd260a02cc12084489223076455e48e5841e2892449c7ad138a31f42e9806d098e3ca2443c72b071608149354875875e3cba436c7612635217e00595308af70c0c069831a8a8b209c2bd8544907f322c40f481580e22bfa3f3cc9f0d261a440fe8b9e8c3b1bec37e87570eaa1872232c4650a991f9611b850a843f4ef410f47c9a1ba41ea0bfc54102fd031600580c48f731f44a0443578a920d5a3c2c7d51ef9040e28581028ecb19cc5d34743ad0e346a39dc67512a506c600e81b08d7b0cdc54d46a18a7a1af232bc53d0d41095e0a882568b271dcc384415b8cae00e20a5d5db137d02460a58090828b0514048415182a2024207fc0ff0121037e06f809082af055c04840c381860242063c0c7012102c605880908037006c0ad40198032056a227c44f0b261612377d0ed15a507a641381e9261d1a7604d809707f23e2234dc04f16e1157e077928f02c21cdc389800f0a76157c34d869d16821b7467b92870dba2c5c561838f17020cdc78189e48d3b1c4c39b928f02c203bc007853b0abe1a6c4148c7a8d370c4c34d87a1162e288c5a08b3b166e2c9c2ad92bb090227944f389e9160a3a9c769896f0d3a38ea34dcb1706261a6c5a087df13ca279c4f48ea71da625bc51484810a9e00945938b370d3b5a0c307860b14c22c143798efb1bdd1a6e18989a513ca34e475383130a9e1a6c7de80d909022b1234dc9e912de392c52786719df22c122afc2d7001d156e3f38ac28a77003c36e853b0a72312c048445587062bc21f7c8071fea558a007c73701de2d04389873701de003c0eb928715b64e1459d41d781de003c5a1415f81de2d0a081caa307ee422a007c73701de19c4007871302063be45a0815f166d072e0dc83e282bf0c4c56d8b0505ee4aec09acf431bdd040e338800f0e6e03bc189871316824aec1c789e513d63a9c4298a2908a9003e29a867101de4a3c39b87130e7604d42d0853b0a721564048815f001e1ecc3dc81cb103620749ac81031d3214141dd9428801f024433880ef251e1ce439b87130d4e11740fa81ef001e2d020afc15f168104d633887370e7603bc94787130a7614e404881350d36156c2af87c1069a2d040af81d7064b0eec7f441d7873e27b40eb83c307dd075e4118331285214147fb41358e76298c338928f03ae038c1a6813483af14e429d86710e7603bc94787370e26075c34e85390a7602445a0815f0396040c19283a507760e3c37787bf064207cc13689c913be23949998af08ddf0eec1d2845d0f6a4d6410b86ef15ba2c1c5628ec1008e27944628dfa8ddf0e3c4e489eb10a62b6c8d28ac2864b20743da832a8397025c1e1881d10461ed4535415f82c21d3c3bd87792a16072c0c6832514a631641c78a5308ba3d140af8f47014e148428f8519004e295477d4325828e59420ebc0910ce203bc94787390e6e1c4c3dd86a708ba07d40f681ef1682003c3a7877b0ef220540e58331293e0e3c0afc9c913ca279c46e8ed3129a5b6a007c711095e026428281d710462fac1d2839f02be003c2e3818b0196105c578400f801e25a44b98c7d10a61bbcace400f864a003c578473b9df21b6c2ce842300a24a22377ca53071e1f92338c8290cb7155c2bdcdb5078625e22abc8290a8b207c40e877b1915142e29d8539012110be56d8b4315862bc464a8b0485fb1d6459d42879cf22d7a09ec887169d03be29b873701de19ac14382fd027a2da457d8b4b164251ec566413d80161cdc335813d2ab61c4c39b800b0cd603bc17e8177085e58945768e3f157510be00580ef00aa04f639b80ef001604f417e842d085e14f42d6442f8e6e002c5e6813c885b20bc60f42fd850e04f4005873701de19ac17e842f085a5642217c00b085e20bc873442f8016557a216c2fd050e002c335955f05fa04f439b80ef0cd61b3c005853d2a8a556c99381770c1a0154a15962515d610b487742fd850e04f4005873701de19ac0bb873b0a162db45a68b6902164d5c42f8545085e0bf22a2c4ab13b1142e39b800b01de15142858b6a8a8b1cdc00580ef0a8a142c5a545458e6e002c07785450a162c822a2c7130e6e19ac005817701de59e44f4896f13be23944f38ed313ca3a9c39c873b277608f4356928f02c2151453a8aad15f6155c587804f0692027c635939e8aeb31ac33245578b96148472591290c2618442ab876107621e6415e93328aaf2dec44b83ab027e459a2a2c737001603bc285c82f0961)) (q (ReplayFast.packedGroup 6 0x61c09c96a70dba002c56d825b165e560c560818702725a9c36d8b0310522ccc173916d00225a2458a8379239e03644708c5f1982153c6ab85c7037209ac296425b830e04e4b5386db00162c142ab896704f6505a0f4c75d1139061e0f4825b027220a42c0877f0efa291464580170132061a2c0c82902721efcb5392c503d3333c2c0825b03d2322c3bd877f04f6002c59d901d0aaf155c0084581945235e20f4c25b0c5a04e4414902d0b02196c09c88291b1e5b0caf481e88b0318b41dd882902721efc1998a29199e002c32d8581002118b6414881e84b7096c41483bd199e04e4005865b0c5a19f43df45818b022b6a33ec0110696536c33e8d6315b50ef640e881b077a322a315c81b253e322a12dd46b04f6333c414862b0c5a096c1138b648c5b517c6c5929f002d096e667862b28d6342c33a825b1ac60042315c1392d4e1b5c6bc45819682280459e455790520eec2c08da9103a32fc1a6862d0c5504e609c855710520f041e18c8b19be005a09cc58d00162c9c414865b14a2168c008800b027129461dd85568fe33f0458f45578b1a169c41485570fe2096c40e881f2d8618ae645862b05be37dc97847f18fe2155c2d1800b0022291409cc27b160a0bfc59d813916792916414883e946b2e6c40f874f23a9262e56180d9162d20fe9fd883e8fe316344c5425b9052096c3f88c8a9453168c37096a686e709b41b94a05870600424f6c6d719d12766175850b276a0a2c28194a9002e527c799485f9612217c56a49bb875e3e6a4d2c6b9059a1ad24bec3af185d259e0058b3c8c7318e451a4949832232da497cf331579241e11b8abc9183383c55e46298c4a18a400b471d8e4a1c746c3424b8c2e092a00dc01b0356006200dd62d0356006a41cc64d0c9e130c6e148158eb61e2c62685c08edb366c31082050d311c16686876d26b5130603384c909821f9c85c967088931b4c129443d8f5231fc70242198eda30e20a5c68d25dd03062a7854d22524a6a008caf1125e086457e8449087a052c78787df13ca030400891b515761b54576800b0e0a168c64489a48e0b2bfc497821915fa112421e814b1e1e1f7c4f4896f13ca030400891b515762bb457982350b223cb45774219818200448da892f15da0084579894915e10086415802082972bc410c8705105600444978aed13da052c01c47058432004406086d512c625f210cc8150ffa086211ac82f2059086657e80111df22aec06086d5125e2bb422494fd01b2279475388dd0aa641b435e40118892030457580710022150455d82350b1a056456982190d9e241c57e897513ce53f210cc0c1002208d42c68159043108d606084ad125e2bb4575823515ea103c0388aff018200442a08839157508d606086cf137500460388aff15d624bc576844901822bbc0088af30c1a392c4b589671d4e34e4621854d0ad2394c207843115f22bd48248a050e9e37d457e40118182230413982352bd22aec5148afd125e31ec008423584e624bc5768aeb089203044158afd1e3a2bd43678cf71576014c382834b046208d4674470580e22bfc577892f15da2bac22480c11e3a2bd43678b8d10ea3ad45098a8914a22b4c4ba83411286279c38286f313b21f7a514c92f15da2bac038844901823c7457a86cf18f626944f294fc8c07396430148c1895a086649780c10432150446095e89407141468b49d58b320562460caf515d62bbc569844901820cd417b88c1105620945798aff0a421834a46864d12d625b44628ed31d1233c46f782170e9e1c4c91786cc91832bf421e82268ac326c42d085608e0b0bdc38288c31182321c63e8c4311fa3ca44368cad276e49c4ab94705808e1b3c6958dfb03ea085c3528edd0e261d3c38249b18b3a40b2224c449125e2bb21e9c2f7038e26c44d9896f10a6194c4ea91a507160f4a4dcc1ed042111260608a13151229442a489b90c8617242e685cb2c4a2bc4005803915fe280c5758521140a2bd42248981198625bc4d48a1d04b21d7c2598cf0943b184c5c742598a423bec12c879d0ec221ac3104a058d9e3902501c0c1236a25260058aff018214f4577860d0daa2aec2568ad3172e03ac4df8e0d1e6610c41d28569129246924f6c0c1007245d41bb84ad01821b5456982f7066a3be455d8dc51e0623ea4ecc72f288925d61a08047190e25d48368d2a93732bcc1398549018226e436786d70daa2bd45698219044e2fdc57e49b995e626e44ec4011866e00440ad8af093b303044ddc6a115e126e62d18a2d15fa2bc40058aff0a7a2bbc2e9827314262a245288cf715760cdc64489a513ca27cc8b89337288a26de30a8ca0934b3a9c46e8dab0d7a0ffc0fa86a71e3505fe2ca817e93371b6c67e497d80722bc24bcd00d19f9030649780c092af16843e0492f8a6e2bc242fd4c3170109ce21e82730caf217c6c0443d95fa05dc0058a5284e709cc2a28afe84e709cc32b843c84e71cdc57a87a10a8a2bfc7f9827315f620ac5fb853711b62aec576801f06ee0cdc01090cb250509ce2a28aff0cae2bb419c87d515fa1eb44e28c4f198e181c6618a131512190c3d0879f15e2002c2f19531125e2bd44a98273269e08149778be084e71eb44e28cc30f42002ca988cc70bc624bc57a8953189e284c5448a510f3e153c8828ec702f210241398bab03b226fa4a9c79f2b51) (q (ReplayFast.packedGroup 6 0x548d88b43015a5512037c6cf00dd057e8448c0a8227071c1a08112815f302c11b8102802b02bc1358b5909f62db40af8ae90ad600748d8861b0e26075c39c80150d9e109c943908927121d3c76e461ba36215ac00e80af04d62d6427d815f0c3602b414593b50e1612bcab28507082620a49d987888c3746c4057826b16b2057c52386cf1a8620a22b5c9bf168514b60358b4288cf14e4285828b095e2e64233450f914a072227dc82b083a32aa135c0af02be2c4c574826b16da2274008820313ba237c6438d2b17ee2b42135c26b0faa13ea0afca4702be168c36a8a2d16da14b427dca6f06b24a1a0afc0af0b461b545168b6d1df2057c568827f13361a941ff8b2503ea1af49f888e0895f1c2c3878507095d119e209820088a324ec291444b9fc61e221e1cb4115b61c9c9c443218e9e105c37c86c484030db41dc83b7002d06b604d80970c8106a60569286826b1b6c58240af81562d9c05789e71da628a4574820116da1c5c606411f80a213f2057c16314161f542a48a01168502ae055802f082e1b2c5b38861015e1d3c13d802f0faa52b41c789e513ce04d42318bcd0a5a06a408f81ad15a104d60178b13026a16642d6815915a214b44ba8ae8826b00bc589861b09f233dc574897515a102ae2338417132e04d443086cb0faa02ac5e680ab026a218405789850fdd02ae20b80ab13c1047e27d909681571b2c3ea813510c2105c05780ab001620bc4d887bb015a16a480840ab882e2d0c36587d5026a2184057874f236a014405583bb07820f0c00b93e308a24d1c685832113de1ef43c2844b102e279c08f850e8157218409a874f015e1b2c4118609236a1d3c13d86c50d8e3f9c0558431089a08dc0c680b127ee0e3c2858e711aea2cf44f289e913d61d5c3aa88dd1a7225bc42987430ad640ac83c89ae8d97218420b80af0e9e255c52086cb1681290620b8a0b9686255e005803916d913ee211850b03da1a9a216c93f1c122b0a09ac42d10c202bc3a786cb0e9e02bc43084fb13da10b40058313026a2d345a48b0716322b7438b8ea5153e0bdc4f289e707fe15c44628ed31e461a9c363846b03ea34ca09acb05167a0c4c56d82f716821c5c09a44fb885a002c582842d00162cdc057842d0b5a002c27d8ac28d972e745cd8825078206d43de80170642142436544fb8e9e21844f6800b15b6148443080af0e9e011c1a086c512ae1b1a216c417015e2c4c44f842d14822ba42d68ad1008e0d0420b8b1315d2119c2908b6710c202bc3a784fb16b2412460589578862085c50545ad869a255a216c4170402119c4308417276210b441784d70b5929163a784f89483105c514c4b3168527866bc8ae888cf21843a789e1148a28a401791b908cd28a629a80af10c21d3c66e80af10c21d3c5148a410d8e07b455e4a29882e29145148bf0948b02bc430874f148a20945ce8b9b19c20232522c4170401282e2398c231bf527862a08861882e29ac0058b3b082e29ac0058a448a6752b459e44178ffa02bc299841710c2263c2d087bb141620ba430c7530a922784430962e9417105c0578cf693c312cc42f497990ea304c8924861815a217a20bc979131e1d4c3fe89e10a662d943af8761167a02b40088cd705fe036419b8d73082e331c47c886092f314dc42f4967875e06f4a2a48618f1a1cb4397890f24e206f46cc45338072217a057c0af00722cf43a9853290bf1d4c59e45338e9e217c0578825173600bc01c83bb002214cc80f903912ce1b5c3678979167a2c1456d8b3910c22c5a4bccadd16923a7c5a24967815e00e45284533815e20944b38c7b0dae1d3c5cd83bb0a6600e45228dd092cf02bc3a78b9b077600445ce8825074a1824017803912f2282c53b896714ce29142908ac91572071ca2688fe94ef00443678b451612447c55c85c7184a23fa505c6d50db62d443a88b5292f302bc3a78b9b077600441d289790daa117417f8a0b15c6080c17b83792849282e3a88e9f15c125e63438b9d104a362c94f80170a122e6c1dd86e71c1e142c299c825005e00e4299485f815e080601c8b42815f217c00589790ea629dc367885f00162fc468580af0dae09ec5b28b0d15c62d9c3b0875f0a6e263c056840f00220b545978a0b0ba6175466b8fdf0912185c1008d9890bf217c0178b3d0ea62d0a42fcb3d14ee1b3c68586d7015e09ec42f8b4d15ba089c5a2485f95b62a2c42f84fb16712a2e5ab84fb162104d609a8ea494ef4f0c535800b14a129ae99e8b6094a32cec522c7511679259e5858751161902be36a93c3015e259c5b340af8daa4f0c3a880ae92f34cf45b086cf0dae25e2514cb1316ce14d4592921917a22d0c4f38a01815a55aa4bcc27b0a59256eb7a8b5e889f03ec8419297051652a422794410a0a1c4244ec82b0bad20a636786a28cfb002c38a8675156a29f41c683391c22288488285c70faa002c20887a706ee2ad451f8a7d0fee20c432187a9138a386462782a126124b8a32dc7cd0ea628221cac39523de49a2316c6d91ac1160606e800518a113f621186db0b3a124c24784fd12f1023e36c8ce880f701ec3a0808e8aaf01540568010827304e459e452d96da2d64135c22715d1096e7dc8b3a830f256c55e4139ab062b6a017c8292bd220a432d825b0c4e061c09c96a70db600ba12dc8290272061c60f800b1676) (ReplayFast.packedGroup 6 0x1f5417f813d001646c209ecb25027a169c17c408d823a0232140c2d1168607c463e87cb070a1f5401785870fc61c4c18985a10ab2548435186dd08b907c663e87cb070a0b4425b80150fc6171c01787d500160c4c29c858709921c4c1a9839f0622239c66382ff1f1e4cdc59e85350a161a740ec82a506660d3461383191f2e54840658867084a2354257962704da07c4140813706ba01f41d2818b0b660cc2152c50b00160fd45cc84af054a109419481ed0d510fd613681f11dbe0d721f4c26d0bf50b4663e92eb11ce0eac64e81671f9a132499982ff15260c4466387cb070a0b4401280b510ce366c46a8895027e02140df89028707021409f42d186320c7419a802703ba219c5c182d086230c4454883558a6e2a62188cc7d1d2e331c2e58a9d15321d1c1888aad06aa036454085a707a62a846e4838287a731f408d43558a92007c041808100fe016c02b8059070a0bfc18c831d06660d5454085a72376361c10184b315090d561c280f686230c4454282ff070a31f42c387130f4e2a646638c4f0f96240c1aa80d3063a07d43458aa10892401c35543558f960bfc4818c7d0b0e020403f805711ce0d5444c88d1027e06fc99a43558f960bfc4818059198e22cc6d183238d1630c2188cc7d0e8e161c040807f00ae239c66387cb070a0bfc19e83ab06324ccc64e80d3027e240c44d88d3037d0c2e0058a6085d71ea44e28c4f22523b1c8cc929880630d24018425385d6005a0b1c7a918761e72035c16300d62db45b587a9138a31f45a18311257501ae035816316da1c9c5ac871316262dac1858b430f52271462782530d460ffca6b42538da2094a185cb6d0e4e2d64389838119fa094c5a1406b82c60c2c5ac806b0e262dac3d489c518fa2db45a1852d03ea090c188c537027901ae1858b5916d6058c3d489c518fa2db45a18339071e52b45c08ebd16ce07d4077806a86172dac0b18b6d1686118c343830b0a6e00f2185c7270f52271463e8cc30d221e7c5c0428d8cf20c1445542638a321d547554163851a2d3c418954516d60ce46c1826302c50b4645a820684c72bfc1bc8b6b0a921eb498989c515a2331c6d1831903ea034c1858b5904c62d84138950116cd09c639b8c1b12c645843f983f50dbe356a131caff06f22714663831901a607d44e788530622270c4e58ed30da6258c352865716ce1c4c13882630d065312131ca3f14fa0c8c1314271939e214c65c82ef263e0e9c3ab827105a10c8e8f68dc684c72ad453e8b7b0a321d543cc82e9069208c4131430b95fe2dac3d689c5198e43746d18cc3156a28fc53e8887144235242e385c91b364b549a0428d90620a345b388c716850b8618092990a990a365a78831051a2dac1708b5914ae2d0a170c6750e2a1bb455a8a3f14fa0ce43d5938f1c2227144e589cd139e331c4c98ed310a60b8418a840306160c6429b847b16490c2e1bb867d164a179c3fb42e183fa081433a871506a61e84181830f06160d5419191f1080e12e43ab884505c21bf21aac6750e2a0d4c0e283dd07c621a41d282ef026e06641ba83b504da23cc30e86f709e20222146cb6b156a29f42e393cb16b208d43f987f716ce1c4c1bb8675067238443d5938f138a331c1468162864719d4433886311aa20f41f48a090dfa1d5c13a429d8a6e100c455428d8b9a152c91f8a20846b4c543f940e984060cf40748e5d053a4b545e240e990c6216c07441cd9cce4fdc6d4415b81f624ba09cc01d095d03b67dc8b4081cf1b6c07380ed0a020a32076c0ed01ce3be40288323003e2d0409c8b3a81cf3be422e80ed0db6039c0ad80ad16822c5c1c7853313ca3c0c561415b940a0052073cef901da1b6c0ad801f015a03bc1cf806b04fe039c4df89d3041a477c2108e0d0e1601f42e185b708f21ddc0c58235039a19920adc015140a03b49438ef90db60054759815b21161c4c2af928f07fe106404880b1018e2a0c332818d07720dd41b7870306ee060482481b70862182422e841706aa201c5e583d2882f2c8c58a884d0fc10f4e1e987e113ca34e47818a81158215cc3af89ae87a72ccc5678d371b550d564f989f118fa1f845618f0316450c8e36d87d885e714ac210849285733c4456c428d8db6003c00f815b8d4a1a8c4e98421083212ba076c01502b6112c0768ef915b61b6c213861b04f6105c2c88e4f0aae014468f8b370572391459e8b3b0cf61ad421883550b0a124426a83230a2214949e7836d13a61a94389828d18790ae659d8b3d13e626ac47d823f1eba47241798a6114462b0c30982f72c9621b483c8b7b0f36130c15c40ed802a1b6c0ad844b0c36105c13d84271fe2162477c848d166e11743ea8687162e17242e68a9914c22b6c5938a23167a2b0c4c582f707a6394c11689f313e227e40768ea711ba34e4503899310a617fc6d58b3b11961e8c1ff827f0c7b0e9461e461b93f61cdc4e986a30bf730ac387458982b6109c22586db002a258c9e58589082e171c77c848c8ad727dc4b789f31a723a9c2a68c9326f24b1c894894f205112367f88051166e201c5e3880713e627dc69c896f0c7e193c32685690a2210c424683ff0a9a18f22abc6db18e1112e0088055084f1b6c718415b82b6155a135c3b9002d075e0eb87f915660e6c285828b177e2e6422541d78bf617e41cc8283019106a60d48a6e802b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc52688d913be1b54017802114fa29e43e38227071e4bac53485c70aed04463678cf6807706fc1aa8a5d006a00ec52c8111049a29a2088c2dd14da044452486cf048a33dc532424585ba29b40888a4906aa135c52e8035006e00ec3218521048a11bc1ff8829061629f4417822d0e6e29c2122c037123634d4120832282230cdc1aa8a5d14b200d401b80d902220914444424d881e093423841878692061a16ec2dd22b90d5629e8a6086470c2c53e42dd94c20b7453a803700760f5216ec6ad1249093648d82459a6a483a0dfc53714c106662b48b2682a3293c58b414794fe0f1417282dc81df294c5a040a5877e0db4141836f028e06ac7d38f6900162e1c07781510b8e17e458b8f5b014a1ea44e28c4f1316153a0a8c1471b4103be1df836f028e2e1c3fa88250f85029e145828302a2051c252807c814b0cc419583490af1028e35383f309b902863b989ec8123174c7ff4031803e008c01a8bb2803f2a6429b80910062007c556409181de2a1401884ad1559020e3a8927a81032af40f686a480ff209c4a2827e80b71c5493d4059812201f202bc82709bd00c619c80ef150a029405180a10f5a272c4e788531ec60f840cc837706f20e945588a8906de015c01881bf156900c6a10803080af01fc04080590106015c02d80ef150a08c451c821706721eb44e7885303322ac44e58bdb014206fc5d7824480630ca4018833081432a7419c80ef150a029405080a30f5a029c4e689cf049a33044298a9507c20e9497f8a81022a036429a8a908503049c631424d8c1a1d1a124c7cd101506fe769892104924722053c0a3014e06fa124c74f01de2a1405080a70eb22a9411886cd19d210c436c9168848b2ad42a28aa8837f395432940ef837e2ab41a1874700fe020402c808300ae016c0778a39037e2ab43ac9279239106fe0778925153106661c78f62803f007c54c40ef81de093455640ef80b2020c02d808100ae01fc0778d990332361c0df81f5014a029c05587150f2e26ac78b931705022ac20ccc1bf03ea03bc05280a1014e0664546824d155a1b3c05582450492085c36484310c664722126c1bf03ea0c8a122d4f3239106660df81f5047a0d540cc8323155906660cc80e6837f0914556833d00b2020c02d808100ae01fc0778d99014a028405381bf07061b4454687ab13963b4c6438921049a085c2398e6908620ffc354871317421e5a1c1c083010201fc02d805700b2361c90b8ce31d7109161228ab101de0a0601c8a98848b03bc13d80590106016c040805700fe3664122838f066a3eb47b142458106020403f805b00ae1c4c8db871c83331ff43a340ef85022ac40528083010201fc02d8057014e01640778d870e4e1e741408ab100b2016c03f80810106015c0778d870e4e0e0a077c24503321a940778a98870749d44d54245847a274c0fa82811562066405280a101460e3c19a832307c62ab447d88f9118a046c1228a89042e1b1c03a86c904023b0c93f4323867a1eac616910e850308f40cc8281154201bc4b187370d4627ec30d89d300161c3c3a384cf000620c454485e31cb652aa037c963104a186c29b80e700dd0a060cc8281155a0c8c19983410f822a042d486a115310c8e0cc8687047a02940538f8d1186321c4628cc711fa26ac4ee8f630f3a472454483770e261d3c47687f90d8a1c245dc8684850306640dfc0a501420d0c3d589cb1da6321c8e492e50499066619a81bf155a1b54546805900b601fc040808300ae06646c3823d014a028c7c688c31192321c4628cc7183a25bc47e89ab1cd2103c548828115622774544857f113a20941f091c92c12201400a43119056236a140c0a5014e472a0dfc199047a1eac4e58c871f190406080943e83331b3c3688a8d03322ab405280a1014e1ebc4e58ed3190e2484887847503ea0ffc79d86a883331b3c1a18aac802b28a400a41678a761a94105850a824f049c2a48c7d0f960e1414087e30b0e132499b8311198e06640df802702ce08f419e80551f2e47aa0b3c199037e31f42c387270f960e143f193371f1e239c0b34199823645fc093cc7d0622046c1918a3705022c8410488cd112a1f2c7028b6b070a161c4738cc705fe000c1ca831d01a60664481812706bd0c8e63e82810b0e1c9c3e59337070a3e3c3f188e7037e0e0c592800302cf0e540b39335064607749ae88d0872b009c63e85870f960e143f184c906220bfc0f88902870706fc0138c7d0b0e1c9c3e583850fc6132499b8f8f0622239c66382ff1c0a08244338895119a22d4191819906320cf4103800503ba28620cccc7d0f9638142c388e705fe034c481813f03320e0a0dfc385198e0ce44a6412787620ecc0df812687074ccc64e8383037d0a0618888e7198e31f43e5838505fe161c3f184c905020ce46138c0706323e5c151884710ce226c46a8f8f064602d409f8085075243a499943238f960e1417f835f266a0b1c87442a58ce62caa140c11b0f85054e53a8a3716f904f663e85870e2e0f4c0058c7d0f960e143f18b39166e3e74511811b167e1f5418985490b0e132418888e7198e0bfc4818339180e0c64a90839503e20ffc211886710c62c1446a887d0f5614840a98580823704f463e85870236296a0f8c2a3287a0c8a08dc13d05a231f4005811b16b104f6140800b05a207c48288cc7070a) (ReplayFast.packedGroup 6 0x543d38c7b026a2d0409283f9160a02fc59380af17ee135c7f89062815f023405f8c7b07f206fc59d86cf015d06fe0468015017e2c9c63d8adb026a2d041fc8b0508761d640df80111b2632f45e18b3709f62cf205fd0ad18f602341fc80be837f2b0c63d808d026a2d041fc8b0515b60b9c9e58b370b8e1aca09acc7b011a0fe409a90ad017d04d663d808d07f22c14593801515b61f1c3ea8a2308aa0cd409a8fcd25d652b499b87130e5a2cf42338eb3162e0c4c75a81032bd214b42ba86cf1586262c2668ea71c8a2cec6d5897908021b8a09ac7c7164e277c621887510da279472288dd118a0e3c19a82f71446177c04488bd026a40e45618047248a37ec83e81bf0eb22f7a09ac7c7164e277c621887510da177c1c289eb10a627944628ea7066a0bdc5118b17051e1bcc59b95e9158634ac93881ff0489023609a80ab011a00bc59b881f074a073420e8ac3078a155c5828c7b15b620548d243c5964e073459d841d158604d459e867b011a207c1d280ab04f600bc59b8a2318f636a456d8011234a0f1447d860f1c8a39bc3b390af23c6133a20ec135167a2cec055802f166e498c3588adb160a42ac4d58e45215a3f3c59341cd811a047640f8cdf0781023620e8deb06661b3c08e808d183e00bc63d90171586207451e8cf5090e3ccc0e6908b00220ffc2ac82ff06f24a0c58b441d9676182409a8b3d18f62b6c1e28011018a560c5a043c598f62b6c09a802f166e02ac1e28557215a2c1456185212156071c4d643c598f62b6c59d802f026a2cf433d827b19fe0e945d44135805e2cdc20e8b3b0abe31ec5bc8db515b62c9c1e286090bce33d440c874f036606bc47482f7187e2aac09a43c59b520f1220ec6cf083a3c122f3c81d14061c2220ec08d1ccd0fe660c80e6824b2cfc13d841d07f22ce43d0879f0bce08d42bf85c7162e049456d8203066a315c561901f25522c122f3cb3f083a2cdc13d83f91fe6004400a8b790c062c9c59d85e7162e40e456181c7078a182440d8965160a14843b6481b86f22b6c88a83fa878b36d440d83c5103d1db66b88cea8bcf2cfc13d841d07f22ce47f980150c062cec5bc8b271b6a004459b8a230f3e179c561901f160a369c51a8609078a206a20ec27b005e175c7f9801487f310743b6409ba50e0eec07740978136025c1fc48439f160e522d7c5af0d49210648b8394907b08aca3f43c5878a1de41e0483988464a221e2d5ed078920d6185899d0e69205e6458822902b3ba485547ef8e261c3c68547e78eea1c423ecc5630bf252c428547c98a1614d411b80d087830f0447a47c3870a489a3e0c67b0f9a1d646de880713e627c472289930d6a13b47ea47bd8eb2272c4e18ed31886486c3ca478581561e123ddc74f09f24f0a3d2c4c50f490a8615087a582e611223ccca5f0fbd1e5e5b58b5929222d823c2c75316c51c963ae8a4a8e471c9439182448ee31f0cab843f587ea226a3b7c38d1d211db683586dd19551da67c28b1c854b0a94596447d87620912175ca2308fa2ce20a9c3850489007e00f815283e3007c0f84035806a007c17542e1803e00d417040e9803e00d4074456b806a15aa260c035003e13023a3c01f006a20523a1c01f0ed91c7601a801f25e51bf601a801f1071030600f8035018107a601a801f03d1065e00f8035032d096601a801f04b11be600f80350fcd088e00f822285f700d400f82fa8c43007c31044d9806a007c26c4439806a007c21c402b803e00d401546e3803e00d43b746c7803e00d43b846ab803e00d44af46a1806a007c94c40fd803e00d407e44cd806a007c2664291803e0a42117c035045d1a1601a801f16dd05e600f803502f1048e01a81228b7f007c01a85be858300d41604209803e08220a1c01f006a050a33ec01f135d199601a801f0f49190600f8bfe843f007c10f463f806a409230ec01f006a27fa2ffc035003e26f22fdc01f1151179e00f803513f9170601a801f1e0110ce01a801f086516ee01a801f1df50f3e01a801f079d11f600f847c88f7007c01a847a8b6700d400f85c08b53007c9a745a1803e00d490f4591806a007cad24589803e4a722bac035003e598a2b9c01f006a210a296c035003e5112292c01f006a45c2280c03525a913c601a801f0ed1027601a801f0139137e01a801f11e1137601a801f1441135600f80350dc50a6601a829884a3007c12844cf803e2a5a25cc01f24a5124600f9080891b00d464f446f803e00d489c445d803e00d43e4425f803e00d412f444b806a007c8834449803e4552202c035003e1012213c0352381105e01a801f22610fd601a884087a700d46e343b3806a20f21d8c03517550e7e01a801f16f50e5601a801f10dd0e1600f803510d50e0e01a801f10910d5601a801f10c9022601a801f01110c8e00f88468617007c4334069803e01a216ec01f10c5093600f8bb0848b007c6cd41bf803e2a1a0c5c03510690516286864082271b642ba40e18aa22c5a01dca530fc500de0708145031500d601a8a7506aa16ea01ac355006a34d45fc403593be0b74536803b14aa1b5401a8037005e168c5168a7d02b229e40738fcd0e4e29a201bca65006a2964444803b14aa0b7453680371c0e46d4524403591120b74536803b14aa1b5401a8037283e16b45268a49037e044c53241bf8076295416e8a6d13de)) (q (ReplayFast.packedGroup 6 0x391443b80af017f507c58240af801e2ce47dc8015005e2cdc51180af017102de3d38b05127e3d22057c6730e4e050c3988ebb0382071412681e88153003c59c8b371176005421d86730e4e215470e8b8a814302dc5a080af166e02a4561800f16721c9c0508b3b19a202fa050c0a91586028405fc10b1609028605780b7168215240078b3910223c74050827a816f02bc59b80a91586003c59c823d02162c1420780b7104a005405f8b3b196215347f88d30817f003c0f08b38816f02a4561810b160a02bc59b800f167212c49668b3b12822c9a057c0a91586169c057882b259502be0548ac3005e00542d3834f001e2ce45a08fb9269a2cea054c0d9001e2ce40578b051dfa250c4a38c4f17a2238c4b4833701522d0490c8ef3167a2cdc44e831100220ddc75840af815e2d040828ccd1e7a2094415884a815f03642a780a99d4e02364f2806f801e2ce439392ba80a70ad4351849300a6357c3a540538d46124c2478739234d003e0468053002a00bc59b88251682003c3d0827b00de2c5c2ad80a90dba0d3c24081b10142026c2af86a307ee031c19540a9811a014c00a88251682003c3d0802f166e01bc58b855b0ce22b6c054808d00a600544128b41001e1e840178b3700de2c5c2ad8463015e16547598102815f02340298015104a2d0400787a100de2c5c0178adb166e02a48d9855a81530cd40468053002a0bdc4128b41001e1e840178b3700de2c5c2ad8313071e1b6c3d987b5160a148405481b927d2032c80240a9a3f61952037c053002a003c13d80af00de02a2057c6dd0142059a054cac3011a014c00a802f166e20945a08adb00a2242c27e88fb11fa2c14462891f1da6148453d406f801e09ec0468053002a2094077821b00de1b3c057406f8a1614e4614828b0a76268c3f3877316ed003e0298015005e2cdc04688251682003c593806f158614d458b83131e424b5a037cef90b2a12dc29a817e801f01bc58b800f084602a40378b17001e108c58283ff011a014c00a802f166e20945a08b3b1d9e247463e813d0a66004429d846681531b3c3e4400f80de2c5c0468053002a00bc59b88251682003c36788290b5a1c4c5618b81066e071c4f58853121651542aa8ada801f01bc58b8565011a014c00a88250f4e003c56180b701522c1449f86db13b6508c41c40b7805e1d3c055869d0a76119ca7f40a9811a014c00a802f166e14844128b41071e3d1438986a301521b7456d400f967602340298015005e2cdc4128b4104363be456d8b052b062cf434e800f015e1aa400880b702361c2c4d4874f215501be2b2808d00a600544128b41005e2cdc51185cb1aea27944f389e91d4e3b4c4b792d70a9a0d5c8cc8be715860ffc0658ef9069a2c1429086f31c96195430581b90b764fa43d9806f167646bc6f7872f0e8d01be77c836b02bd014e0298adb00de0cd4073406f811a01bc3fe882f017e1d6408f40e7811a01bc3fe882f017e039c722811116763be41a68b0505aa2c9c21d86bb042e3b7c0378b4100a62b6c17b87fd250e18ba088c111017d039e046806f0ffa20bc0298adb05ee02fc5a089ab13ca27cc3cd8c0d239a04a42618b3d01ce047e0888b3a81cf014c0378b410ffa4a1c51186ad1d7e20244b080110a5a02bc58b40bf80a62b6c0378b410ffa4a1c5118ac306820bdc05f8b3b0eb2047c4368809100e039c64388c511fa26ac9388c0d0f3647343968135849a0a62073cac300a62b6c04687fd00a202fc0738b05008e2cec3ac806f250e047c40483a506822d046958dfb03ea085c19487b51d364e22073c0e70db6167429a8838823f1ff4037805315b62b0c1a080bf16761d6417b8b41144627d44fc8ed310a630343cd91cd025249c4389872d167a09144b3935508aa0eb4233838501ce145c58240bf8ffa01bc05f8b410d9e014c56d8ac301ce2c144ba89e7216a1ff40379287017e2c5c5a086cf00a62b6c56180e7160a25d44f3836713ea288c41486a507fe07d469588c9118a30744d5918d218610c428b90490e9e20248e6852c817f1b3c029806f16821ff408f86a5070207d421780bf08ce1c5c59e411f8e2602fe05f85990d9e014c56d808d15860d04028806f16820e3c7e689e511ba1f2421185770cc2124a05fc06f0ffa20bc04640b98a6a2c9a057c00f08cd014e05f8b170dba01bc5a087fd250e014c6e495970b4e2c9c59b83131fe235d44ef8c4319462f2c1474053817e2c5c0578b050dba01bc5a087fd14462b0c029898b066e0d2c6948b270b820f3c3d18011017239fc9cf8b3b042e1d6421d928d1a323b9a05fc6dd00de2d043fe928704362b0c1a584b718f216645938b37071e41841d28ca90a1502be0858ac300de2d041a5941f0b6a2c5c6a78b3680df1ff403782d505ae14d4073406f815e2cec367806f0e9e02ac7d48737064101be0578b3b00de1b3c539406f815e2cec36787fd011a20ac7f88b3715b601bc13d880713ea3b4c8558b0501ce13f42b08050815f1ff4046882b1fe22c9c59b8759015e2b6c17b8aab160a039c77c811e815f1e9c59387fd011a20ac7f88b370d0e08f41a584b7015e2b0c05f896b13e610b44b88b17074a40dc5cb40bf95860cdc0e38ea7111a34e4915893f162e262c7158dab022a1724963885c815f1d6459387fd011a20ac7f88b371df2248c582408d811a) (q (ReplayFast.packedGroup 6 0x3c846408d877a4a1a018c1e920a9003e0078b3900622b6c046809d167a1b2ca37409d806201bc0178b37011a2d04412800f013a15fc008881b1a2502760468b4100de209404e87f7005e0f940be87f50e2600c456d82f7001e2ce4101833501560de45ec8010813b00c456d82f700de02345a08825001e2ce41bb809d0e26080c19a80aba4da23ec4d58db0813b003c037808d168220940178d0f17d2164c3f985c70062374c6d4809d0c12054204ed01f0dce405a046c0b711f600c456d800f16721c9c037802f016e26ac7918b3705ee023432580bf0fb630343a780e70faa03bc04e80ab07bd039e037802f0faa0c4c04680b7801e2ce4393803124ea2b6a055c3a5015d0276055827b001e2ce43ea8031078501be037801500621152037c0b7168201bc59b809d017f00c456d800f044e2ce205bc06f166e227405b409d802a09ec943889d1fe501be00a803115b6003c59c806f162e027413d92871fe602fc59d875913221c4c0eb40bf9fe609ec018800f017d02be7f4850a813b00c456d800f167202741138b4081531d7c1cf409d801e00c40378b170152027405b80af017f2764285873f046e0a2c82c40b780622b6c0078b39167a02aca3740af80622b6c0078b39002a2cec3ac899128de1c4c0eb8b3c815300c419a8ada813b00546c9801100622b6c17b800f1cfa2ce2037c015001e00c40378b390a922b6c511809d160a02a4561898b015e14fc59d40af85ee1d6426c8991111623e44c389a90e56381c83c91a52af61e6c0ce838d084d02a600a803115b6003c59c8541069a2cec3ac845528de113c59e409d8a9200c456d800f1672118c19d817f158501be0078b390a92190c00a803115b6288c7f8806f160a298c207809d0a42489459e845504060cec5618eb3066a348427f80cb01a602bc3898621015214043a786951e2e2622057cf2324e642e2054c34d0e161c241fe94a102560cac0d3836503aa060c3fc409d801e152432185fc80df190c7f88b27002a01bc59d803115b6003c59c8a230eb2348421985fe80df005459386431fe215240078b3900622b6c36a91b5158602bc19981510152262c10185c901d601bc1d28331042e4b244618cc3189e331c04e406f80622b6c8d2806f11ed02be8da8ac300622b6c0078b39015203ac1a0832d0656080c10b83a5259232d48d240a98c863fc45618b97164d00c6256803080df310c69a8ee1101d00c605487d500622c5c0078b3b017e01bc321802f145a168c2c68015016e2c12037cb3b01522cdc0578b050f8a2c140858ac3166e00c458b823d001e2ce4511806f1302260c62f8cc111c61622037c015166e00c458b8b0502162b0c037800f167208f451187590b9217342fd887713e6187412285190c8a25c47f283af070902be0548031162e01bc2e485cd017e003c59c8b3b0ce6171c5118521015e209400a88bb0eb22c9c76495970e261cac3108ac30ff218741bb8f1711ba247c7228c011d9a33b40ed843501cd02fe054800f16722cec3398031162e01bc2e3823d14461b84582840f017e2cdc29085cd0b9202bc41280150eb23b24389872b0c421fe430e82dd06ee3c5c46e891f1c8a216c6008ecd08ea33b40ed84350092039e97c83b0817f2cec05f80a9105654f205fc6e1160a02a43ea8031162e003c3d980af166e00bc2c68015016f2c9c3ac82ea815f02a43d38125001e2ce40188b17081e19cc03785c70a421cec59e82350fe61fdc00882ff0e260ddca4e8edb164e260c96688e31ae62b0a054c03100de0c4c0548b3b0dae2f240078b39168200c40378313005e06a45c189e511ba3a9c1c78b170baa2b0c97c86bd09ba36aa054c03100de0c4c01780151682003c7dc8b388063003c59c80311586356422c8b3b01522cdc017882b01da0052054c0311586116459d834f016e003c59c80a9002a22ec05c40a980622b0c0078b3908b22cec339834f016e35644128b410e4e02a45c580b8815300c4561800f167235644128b410e4e01bc2e885cf069e02dc2908459167608f4511875d0eb602a429a8b27087602bc30783850b76215c6f780490c6502be290843b0ca6301423981c10092216c1ca40a9801e2ce43938a2312d625b469c8ed31bde16ec29a9617164d00c60078b3901ce2cec33980bf12ca2c14054806f0b8e0d2c63b87bf164e02bc00a80311cca2e2c0078b390e261c9c3f98b40806310ec290800f167219cc08287a7074a0f041dd84e300220cdc8c988fb11fe3c5c46e891f1c8a25bc43b8bd31b5a11cc4d2842d0c1e00c2073c105001e084a05fc105001e02fc1098b3a817f02a429a8b27001e2ce433980af002a20945a08727069602dc7a68b8b00221d3c71e83bb1046085c3048dca815f02a40078b39117602fa054c00f16722cdc0178599002a02bc4158b411f72056459d40a190da1c72037c0a1162e01bc0548b37015f1664a9e40a981422c5c0378d591586259458280af0dae2cec0078b392a7e2c9c45d80151de625cc429896b1c8a190c0078b391d7602a43a786cb16822e6c2be83a5274102be9dc806f81422c5c0378b41105614d44128b37164e00540508b17001e2ce41a580b7117612b459d406f81422c5c0578b3b00de275459b406f81422c5c0578b3b00de27a44b7845915863bcc05f40af801e2ce439380a1162e4aec4f28c7d1e2e) (ReplayFast.packedGroup 6 0x2d40b2803885af018c0e442d586a6364c5a1864306f20bfc0078b3f0672288c16a90bd0f56046476a89c51396273c5a08cc71da6214c4138da30de20f8c2a28db103ee05a459e86570e261a0438c94050cca2c5a16ac3531b262d0c1bc82ff001e2cfc19c8a230f56303c10d89c51396273c5a08cc71da6214c4138da307c615140b48b3d0cae36c438c81f116e90b363cd87950546130c12640dd8aca18245788379001e2cfc19c8b371fe2354c8b1860b138a273c66388e710a603741d283a7082e208c3a782cd07c6191c3249306859b2bc41d3800f167e0ce417f8379166e354c4e28cc70632032c4e6896f189e458c17b82f507a22b6c15a8161233205c40888b170caa0d242908b05009e167c95742b5801e2cfc5118427049a1954264927a81bb003c59f833905fe0de418c8da30ede4d9c1ed919305de022446a80dd016a459c1ad87d121d103761aa889b070a21e417f800f167e288c06e813f089607741ad42af816a305214dc00f22b5079e2e9833900da1eb426388508137003c59f8727164e1ea44e28c7d0b0e2bc4627829b0122270c69a89cb1da61f542a4809b0686008c6068e8d1aee15340f3874f250e102426f8beb0c12451204dc727071e003c59f87a9138a31f42a487e914221f8419c809a85371754984933e84ab270c69a89cb1da63bdc0868e2f24f5086e005800f167e049c6a3411986fe1f2c0078b3f14460bdc1a18d950f56008c4e289cb139e152463e8ed310a60e1c10d82270891014e3d689c30f8e328c449815280a30a6c08c8a0f04aa0144029859d06a1014e2118f6f0da21f642b185f300a5095608c8a0f08463dbc36886a71372425c3a78cbb13a633f42d6859f0fb2158c2e385f325d200b43b982012ab645e4035838f04a9046650784231ede1b4435389b9212e32ec67e82af01c6046494783c1154d0abe507829b0a6e003c1a8429b8da21f9435f428f8e1e1c2caf6850718e509ee044948284d3109c32942678822102466184d910ee04aa0f0c5d3049902ae0078b3f00462c5c2ea85d314461f7439781e10156093459d88b90f56273c42981bf049f1eac4e7885313962f6c4e28cc7062e49a4180887f04421ada055c1e1162e175451185d30e5e093442c872716721c5c59e87d7001e2cfc0118adb17ba1b4c3d589c51396331c4908e6b01561af418f8431160a01242a584708157003c59f8a230b5633a4593877301562d0a0f0cb170baa288c2e9872f05ba22cc39387d7001e2cfc01181f1040e0c045ba41bf8f1a064c0f4409b8faa2c5c2e985d50f3e1f5c7ec92870626003c59f87ad13963b4c5ed8cc703c2262c11d854b0f424c4c56d8cc30d222ce40df8b3b1d42026c40b41bf801e2cfc3d689cf10a6272c5ed8ed3162e17542e98bdd14461c94127875b04ce0a6c6df8193037d099e511800f167e2c5c2e985d50f5a272c7698bdb049e1d6c59c89cf10a624840fa8adb049a21641cf804903260ba43c78475160a1b7c027890c83270f6c0c983e2849f213c35b82dd03b64d7211dca230e9e1dcc3bd87791676005c35a818d0f261e5427385ba84132c5c66386bd001e2cfc58b80d9189e153c2ea8a230ba631f419f8cc703c24cdc16e88b30aa2082400484090046081a104c0d9189e153c2ea85d318fa0cfc66381e1266e09141c78319248a077c1d841e18f421f6c18c41d7962e1754511872280470d0c5ee87d506261eac17b89cb1386273c7698c871886214c011821b044e075c1ed907707c21f743ed837f049a303479188a3126e1d3c275852303c24a840c88195168630845788b270c4e2faa0ebc34305ee1eac4e78853044e272c769821b190e008c4e18d3517ba1f5418985c70412473482a8c0d048a093428887d70fba228c49b83e30372064c0e4823b198a2d0c0eb84e70a2e15a45828b270c4e162c33441d783ae0e1211dc937053213a40ebc2cb03ae148a113c3932c6d08261a187ab13963b4c10d82f7190e008c4e788530412064c1c783e284371cb44cc40238046009c1274209859e0e941a187ab138a31f458b821b01120e144798209048a1cbc1c88f870769086e3ea831309ee1d6c3af84f50eaa2cec5a19075167a3da43138b2683c30d0c3d589cb190e271463e82f70392078416681d68427093486941e18f1613ac3f08385072209120ebc34721a107563bd8638839b4f3c8ba88e513f5069e9db93652b5904e61458f5b082604e20c1c4b3001d05261d9892a82670bd4302411b839e03e4099406f823601ba092c5830c7102b64fb896f1c9615ac581406f8a920054056800e807304fc44b839e804304940108183005e01bc41585e3124a00e47058be31ba62e1c0bd8181029219b424b85c4829326fc30f86230b7a05220c1c02f034d0086092802f0042060a092c125001e046c5b680ad815a0f6450241bf83920d5445341b182d606a629180691275069e1ac806e832f046c0c1c92500dd05fe0f6823a82cf19241f1415f919e0e7a0a8c17b0035050e2dd83e28257034c06d847c824b14dc007411f86b2003a08dc00b001d04465618af1067e36b2085d0151fe62bfa081cb59271e2d9a077c7d90196157435487f903ea0ddc70040ed867a080c63040e79082111205fc267055e09a205bc3491f6102ae3d689c3188621d44e28c7d1c0a328c65c8d970d563f341d68196813b)))) (q (q (ReplayFast.packedGroup 6 0x182414b80c320ea308421880eb27be1b12061c145052e003c59f80ff164e004c3048adb05ee1eac4e589c3190e310c7fa8daf15e22cf47f485d70cb2197483a8c21086203ac36682171bf6091c195804503ea0d44101812d16722dcc06141b584064b220d6c00f167e0a5c3d587c7052e003c59f80ff164e05140098609144627144e18c7d18863fd46d7880b136e2bc459e8fe90a162c5c44993c90a5903fe0d68b41052e003c59f8627168649943128629028a18243d58cc5036a27141d78d9318fa4bac5c0823302a20a241428b3d01fe13c429c81d682a308040a8837484670514314833104662af20d6c0c5001e2cfc3138b430c52051430481ad06520cc4199813f05122cf442f8836835b003c59f821704722cec3ac8d53067233144e5879f191905160d68144836b003c59f9265194906b61db80c4828b06d41d28c8b176e141428480130c120a5c0078b3f16861eac4e18c431b5e202c4b88b3d0f3e4a1c59d86cd04621c2456d87130e6e290c59c40138a1a0b543a78643001e2cfc51180131686189c6458b270efe1dec59d8b3d028a2d0426882970e2e481413e87aa828b016c05a8af0818b016c57840138e9e003c59f8609002634fc04a4013801e2cfc3a7860905ce004c2eb8297001e2cfc3a78609106e2cf2009c00f167e0ce44098145250e2d0c31b810b0f42143414d89c51386331c6218111018a1e240098adb035e06cc7d396511b4a0cc41bb87ed0d820c5c3528ffa828b1d3c0078b3f10262d0c304850d05c606b40a28789198a003c59f8343068a0ad2171c74f001e2cfc4098b430c1218a41718cc506660d1419780fb15850b9e932829719890b561728ab6856b2b6c15a8ac2859336a457842bda7a612ba15ac23118cd0a76382857282cb2cf40078b3f167219d438a938f0f56303c70889c308f60a7458b40a79c0a059202cc2890506029c00b84a121d60162157c4310d722cea04dcb3901362f441344297801e0ce459f4269801e342459f418b97be062c35b81db031f0f4c9bd40dd95b62c5c4c580d306924bfc79a8b2716761d640c586b72cbe03720b4c0db02cb142c58b413f86da0dd41cd801a82230b7c1718a8306da054419840c58e9e18242868807080603143c482df1506519c0a8836c818b1434118877711ae0cc205ac8270a8a0ef4062881f0efe322a02dc00f167e0d4c04e89c51396331c0938bdb1b462d0402d83a50752364c1d38b43016a15144139421167a18ac40f8b2719160b543bf82f7167639bc5d7844301bb076c42140b585fe0de41a9805b1b262d0c05a83a707520e940078b3f067202744e28cc70632368c4e6896f14462cdc0b283d105ee0bd409f8adb0c1203744118b270e9e05a42138187022105a60078b3f24f6288c32a8ed902e207c44814165966e0de41a9805b1b262d0c1d2809d139e214c0078b3f06720f8c0b286090c8e1924411874f260d04fe1e882f5027d059604e89c502ca2cdc05a805b06a6364c5a183a70752003c59f8cc71b4607d419c82ff06f20c644e78853139a25bc4e18d3513963b4c4738a2307c605a40e3818f15b61bc4213879b1e461c4c1348b3b1fde2c9c35291450c9a1b442648b0523c211ba134c2ff0de20ce41bc83190ea206fc3ad887b119e16442c0418f87c6071c56181690d0e288c11e836b1676063c15182970f2a0d8415781e8831f109c3cd879d037e225c458849482cb2cdc05a805b074e0ea40078b3f06720bfc1bc809d138a331c18c8da3139a25bc4e58ed314462ce4102813f02d20f44213879d0d16240a09fcb371446063a05ac35300b6364c5a1809d138a049c5a083a707520e940078b3f198e368c0fa833905fe0de418c89cf10a627344b789cb17b624847698a230f3e195c2a28b37016a0f8c6df82f715b604fc59c81fd02ca18240c741659ed2059459d418fa3ca09a20b2cadb001e2cfc51188231f1248543a780170d6e085c421822118ce1d9445b81110c4104fe59b83a513f6458436f83ff160a326c290860908da1954411825102e21d3c15a40b580b60f440078b3f06720bfc1bc809d138a331c18c8169024e2d041a98d931686195c2a28b370fa20e9c1d483a51b4607d44e78853139a25bc4e589211da6288c05a8b05027e2b6c1fd86f113f6458421386d108461e6c59d8b170eb6164209fc09d138a049c5a0835300b6364c5a186570a8a2cdc0e38ac30372003c59f833905fe0de466383190196270c69a8349030e3dec59380eb01ba15b205aca231bde1484151879b0e9e208c3048e4b09920914191830b070a25644ce84f50bba426c39a405b801e2cfc04e89c5198e368c0fa812716820ce417f83790632273c42989cb17b6239c661835326ce0f741ed91a915b6016c177879f0fa2195c0b28b3913f61cdc8b086d30dbe2cec58280b507d20d6a05ac169031e02d409f889b112e0d540f48c3882cb06e40b4837905fe288c0fe816521d20d6c0c780b5027e226444d889507660c8c31084070d2105960658a2311aa2344466830b0c421a442088407081a2c5c1d98b05019a2b0c2cf80b680b70de40078b3f067202744e7885307ba0bfc4e28cc7063205a48d483db26ce368c4738a2306ba459c0ee818f016a0af4604813f1132226c459832306aa081c289875500b500e61bc82ff11f623e446e88e706320d748b382c90336) (ReplayFast.packedGroup 6 0x2cfc3d689cb17b63b4c4e28c7d0026023401d87e31b524a1a046c0371f1e2cf43ea8549015617542e987e113921e7c943823b011902be1d78572814f056c56140798a96151c2d440759d8e1a5410285a880e7153c2a38551098a102412283b30606436a01bc07516822c5c14b800f167e00dc58287ab138a31f4a568b3d138634d44e58bdb00b62bc40398b43002614d45f583bb164e1d3c3b98b3b08763ab498086ba80eb0a5c0398b430026209c02d82c880e72c5c0398b390ffa01d43d0810b250e18dc2f8829b0e6e45d44e28377279e331c06440758536272c64380a70d5a01e417b8037160a2c5c32189c3139e310c429886d01720e946c980750e9e02bc42f40758c8600dc582807905ee029c3568c871386310c4e7885310da02e41d78ed3162e004c82a8c0d0a22145c3898395186641f40238ac30b3601d45a08d230ff219a41bb81ca817305ac4058cad07c206541c28395114230cc06740a796761d6414d89cb1386310c4038bdb10122cec3ac8079001e2cfc01b8b05215e0ebc1d6823d0dd201cc59c864314463b4c82a8c0d0a2e0a64389857319662f7c3d887a307a6271435289010166331c0fa831a80f32b6c01b800f167e01cc59c8b170f56272c4e18bdb1886029c59d8c49075e01e2053c6d30f9101e64368037160a2c5c9f980778eb226dc21d8cb30d7619fc4214075801e2cfc3d589c518fa016c5788cb90c86288c3ea838f266e3e3c29292eb1f9a2cf41d287130e5a04e4053844880e701d412d807280eb016c57880730f8e1a1c03a8b170a160a2c11b807706ee080428187e680ef016c578800f167e01cc3e3868700ea2c5c285828b052e1eac4e28c7d0c86288c3f187e100ee1c4c1d28b9902a20cc2039c05b15e200dc0078b3f0d0e1ff458b8b4106721eac4e289c31986331c4c98c43110e01cc1bb93cf00f22cec05c8b3d0806217c0b28715271e20dc32d86750dee21b4180892c81731cf428587c9276a0a2c375850329522e1203cc00f167e00dc58283390f56272c5ed8b170ce61d6465980b880e7003c59f8037160a0ce43d589cb190e3b4c4e28cc300b62bc458b8b411a461fe438980e315b601cc0fa8079271e033459e4079801e2cfc02d8af116822c5c691807303ea00dc58283390f56271466189cb1da6321c3fc871301c62b6c90889c31886264c3468079019b437c28540798ffa2cf4201885f0c7a4d42039cb170ff21c4c0078b3f067200dc58287ab138a331c66188870d0e288c41d80731c221a641c687a30cea19e420682dd06362cf41d98da1019a01e456140e385ee42e41018ec51e4501e603c859b01c610a2064c317084a2f5a03bc9c5139e01dc63e8853276e1f8203bc9c51b6631f49118448806f00dc59d8b170c8603bc59c8673022e01dc06485f1280a003c59f8b39167a1c545a187c108061d443fc946f06ee0ce46a981650a6a20dca4887bd06022c9c30b884281932d0426880c880ef003c59f8b391676004c03b8b41052e1c9c1348fb917a23b4c5ed82bf16861d9410d8af117d61d3c3db8e73292206344d0884280ef165c59d8b39022e01dc2f994050a161fe402d8af1279e0e6c14593b5083e2efc14785070ac607cca54878901ca08540a8826e80ef01dc08e8b411a463684096c399018904760078b3f00260a5c7dc8b4304362bc45f583bb05061d3c3bc81512706524208bcb39022e04b439f82b7055a2d047dc811c825b045c59c8597002604b45a0874d1f7217bc5a1821b15e22fac1dd87b70e06068c1ba412d8be61c4c2cb873d170e142c0078b3f025a158c1ff8eec825b1e040c28a150189045e389800f167e165c0098b3d0e8a3cc43a885f1025a1d242f7841f0ac639cc2858adb045206940e98349022e0cb2096c2b7055a23bc5a18403018a003c59f836d074a55da08ecb4304362e2457840ef962e00dc07787131676283c56d850b001e2cfc02d8d5315e2272c769964b181a2cf43a78759064a2d0a077c423001e2cfc2cb812d0be6283c2b18adb01960d0c35481f51aa603bc4e2811d168104b621186a9041a142a08ec38f192d03260078b3f052e1eac4e28c7d19861a1c5118b3d0f324c5c6ec8bd3054101d614b800f167e2ce432187ab138a330c63e87331672288c59e8a5f0f3237643d28bbc806f2c5c0288b39001e2cfc08e812d006e2b6c1a187ab138a330c3f28adb1672115475c8b3d0a16563c1458ab3042a01dc0644037818a08c436c8597002600dc9e785ef083e14ac0d28f6d286500de2f88075006e1fe203ac2310db201d201bc2310db2165c028801304020a9c15682d304ca05142f7874900fa044c29c828b006d05160d285e91aba2eda096c00f167e014459c8b4124ca0a5c657411d801e2cfc009864314462d0c08e8b41052e086c3d58af1138a2fac3b9829116790476413811c81ff3ccc28540c3852e003c59f8b2714463814029401381862d0c645800f167e03fc5938145002604b459d81ad104e2d0414b87ad138a31f44c9821b15e2075c5a08297001e2cfc3218a23167a134438b8083240a3f54272926e83af0a2479f41ada53e2d0a096c145052e030c5a18c8b0472003c59f80ff164e18243d589c31a6a18c2061c0c3167603fc5938609028a003c59f87590f52272c73c8de117b61e7c07592de818706b45a0800f167e03fc59381450026)) (q (ReplayFast.packedGroup 6 0x2b0c1d280fb066222442c28217055d030e0078b3f006e0ce43d589c318862d0c4e28cc721b61e8443687a3071a02044e7885313962f6c01d85650c860f741f183af05ee2b6c2d58b3b053a39e2040cb43015600dc0078b3f14462c1403180808157003c59f803706721eac4e28c7d0a924bac0558fcc80c70ce43d589cf10a627146638063071a436c06d8e0106020c0c6a58d77081e10040b683b107c622bc17b820681032d0401b800f167e2c1401d8b4306721eac4e68cc11386310c4e58bdb0a92190c51180cd167202040678329066203ac07d8ac306a2262c0878457037a2cec06880c9018503463ac87a10f460c04181886d08721ad2067cb411446003c59f8643006e2c140668b39010200ec5a183390f56270c621805b15e20e941dc83b726a2030c5db8b3d0f4231245bf8b3a819b0ce43d589cb124227146638cc3110e0232064c00f167e00dc19c87ab139a330401d854901d603ec561898b07964c4a040c00f167e2d0c19c87ab13962f6c01d821701022cf442f94f7120e2cea040c73701024fd455e40c396822c140078b3f00b62bc401d8b43006e0ce43d589cf10a6270c62189cb124227146638cc30c86288c9a89367167a023459c8737157a0a2c6148b9927ea52a404dc13f06610236207960b1a963b1c06984c10b51008e0078b3f006e2b6c1a187ab138a31f42a480231d4a2cf4321811915e2272c5ed803b0026288c59d808d16862fac3a787b70e1a026c10b83770d6e1e7c6ca409b87762e243818f5b0af102361a187ab1386310c4e58ed3138a31f43e381330eb20d9c7028809100e21b409a905480f74a841f0403b80f62d0401d800f167e00dc5938a230672016c3d68af1138a270c4e78c4f188634d4429930b0136030c59c808d12ee17d43a088270ff22d0c1bb9311196e0f6c2dd8617032215b2061c09b001e2cfc19c803700762c9c3d689c5189e273c429930b138634d462189cb190e331c661805b00f615243218a23110e09142d4806d0a9e44146c880c109aa103c065898b05c2495418b8e19160a03a448485a515b64c441a480b7009e04c40dc80eb07c215b430b85ba8137003c59f8339006e00ec3d689c5189e273c429930b139624846618a23096a4c340468b39240e1ca42088adb24f63524b058edb1a961d3c59d80d319d2130436c8b04811b003c59f805b15e201ec5a093cf06721eb44e18c43007634144138b4326a22cf48ba87370bee289415e8283136a12a4100407b80f600ec14b800f167e00dc59387ad139e214c83b89c31886271463e87d516864a1c43a886d018501ee03d803b052e003c59f80370f5a273c4299077138a313c98585490026190c511821b15e22fac3db818d03ce0824109945480f7003c59f82970f5a271463e8532807700dc03d8b4101361a1c0078b3f006e2c9c01d82970f5a270c69a80b900f620b45a089cb17b63b4c4e28c4f0a92004c321821b011a2bc404382ef059e0b2c3cd81290f2a2fac9868b3d01561dcc0368b3b17be1aec23284151f02148a05cc19d034215b2046c08d00f62d0401d800f105a086c3fe8037167e2c9c14b87ad0a9202ac12a827a811b01ec5a0800f167e00dc14b87ad138a31f403683ff25765394121407b806e003c59f8b2700760a5c3d689cb17b6271462789c3074a1524511882716860eb41d78d93011a01ec2e385f7144a17d43f586630cbe01b42a79105052649f47d0815d07fe032c0b4898b0036100c42f812f0d36328c13f8adb080a42bc59d408d8076209c5a183af075a1f5401b800f167e2c9c14b87ad138634d44e28cc7189e330c3218a23167202344438729005609342d48883073e36448828c0280f700ec4138b431b260ebc1d687d5006e003c59f82970f5a27146638c4f1986190c51180b906ee1fb41cc93cf073612d403d8b39011a221c01585a9019901ee25a87d5006e003c59f8b270f5a270c2a48643019e3acc06486d30da201ec58283ff0bbe3b1cb01839f12a2176a067c687096a003c59f87ad139e214c4e58bdb1da627140098b3b0eb22f7c067823d05ee42bc82a83e30a2206e433480d108c63324374861b167903466638c4f006e288c58285a5158636ac97c863e819f003c59f87ad15b601dc58284210dbe1a8a03bc7591386310c4e58bdb2c4201da064c6a5087e084411880d0817300ec4138b43075e00dc0078b3f164e0a5c3d689cb1da6271462789c30ff21c4c0469175190a100c42f816119460b02046c03b104e2d0c1d783ad006e003c59f8b27052e1eb44e28cc7189e330c1d28a231672221c12a80c9073e4c241e4824d261a058a01dc29700762d0405c808d025a2892046c3a50026023440f8b42811b02e4046803b168200dc0078b3f0f5a27146638c4f19860e943218a23075a0ebc6c993cb279e2ce425a888701924e54015807500f203362a7910505c205e2015d60301b61a3c01540c9801e2cfc01b8b270f5a27146618cc7110e272c5ed8c4f0a92288c12a883b070a03241ca40b980762d0405c87f6819307f410180dd00e502e601d8b41001e2cfc3d689c513260e940098a25103e02e2046c03b1682003c59f87ad13963b4c4e28993074a004c1bb83c9011a289405c88210fea1d3c7d240b9874a2d0c6c9836d1f4234141368b3d0806217c5f98b38811b0ddc01d87f7168100ee1c787d5001e) (q (ReplayFast.packedGroup 6 0x58486d8b87162e1fe41b682830bf103260098b43001e2cfc59b805b15e202d45a08b3d006e0ce43d589cb1da61c944e7885314464f3c25a80c90e9e1edc3c98795031a14642dd827b0edd032602d8af107364f3c5e08b43001e2cfc0098b3700b62bc47f484b506ee0ce43d589cb1da61c944e18d3517b627146638c4f14462efc384826d051212842528017016206345ea8b271046182400c82550ad22c5c267844123320c0433f937303d607ec10f4037816a2d0c02d8af1077600dc0078b3f06721eac4e7885313962f6c59e8b4114460324067874f0f6e063407187a306020c0c43f86b70d6a085c267870d164d038e0078b3f00b62bc45a093cf096a27146638b3d0672288c18b80dd00322c5a06ec2a3138a331c4e190db2ce620d2067cb41167a00dc06480cf104600dc0078b3f00262cdc19c87ab138a331c18b82a3181e016c5788b41279e12d44e6896f138634d459e8a230c1203745938873228a479416e883503fa0eca06ec05b15e20e6c31c82892571033e0078b3f00b62bc419c87ab139e214c4e6896f138634d44e58bdb0f460c04181887f17d6182406781d70c71033e0098b3714462c9c2b493e70382133a064c71300b2029602d80a515e100de3898b3d1682016c5788377006e030c052c0a50f6d030e1bb805980b62bc41b6870900b62bc47ad805917b102d606180b500322cf2062c3030765030e16c809c816b1f540078b3f00260c4c6cb40ab8b8e17e401a8b1681372cf433d8b4300262cdc3088b3d08061d8c78490cf0dfe0bb4a7b82cb07da12644948250812f103c33987a90a42386c77689c51396080c10289211a9211d417d8491290902563ad85b2803300642854093957a02061458b9880bf2e245f582890c7100ee00c800f167e00ec5a084d1052e1eb44e28c7d1702006459e803b0e2e2d0201dc00f167e004c9f98019167a00ec5a19179172a004c59b8c431a6a3454124856d16760e94028c0eb1e6500ee0078b3f00262cdc04e89c519864fcc00c8b3d0a9200ec02d8af1013a01449ea81ef03da0eec04d405193962f6c76993f300322cf402f871300a22cec7e7964b160a283456d4051801e2cfc0098b3700a22c146f894890e9e20f456d405f801e2cfc0098b37138a330c9f98019167a152401dcb3901261c541318dcd03ea00ec022c023167500ee4e58bdb138a264c3a894f71f9e085c0fc8eeb03e5006601d8037003100ee00c83a500762cec0078b3f168601149438297189101160228013001e20c42bf4045801e2cfc69f8019074a2d0c0858013166e339c9f94019801e2cfc0408b3900762cec00c8b41052e1eac4e58bdb138a31f4661804500be208c3a791f9042e1c9c65381f5071e563c4e440198026025c8bc809d012e00ec4e18c4316862cec3ac80951fd23d6cb2895ed0736006204bc03b16761ff43ea8081167219cc0078b3f0dda0764511805b0672354c57889cb1386273c7f48f5b17b6214c29a874f0f6e0ddc6798b27031a21fc22184cf06aa0c0c3e988aa8103031402f803b003a3fa41458f5b2ca21dec3db817b293e4a3c15e84250d52082c0bf833080bf00ec02d8af11fd23d6cb28817b2bda0062022c0c51eb659440d7817b003100ee011803b074a003c59f8013168601143d689c3188634d49f991790ad2203c218874f1c1d01160078b3f00260ccc11b832d27e645e4741403b9e6608dc07583290666003c59f801327e645e46104023804618240928b27001e2cfc14b87ad138634d474a80230c120494593803b00be011457883bb01fd017e007801316822cfc14b87ad139a25bc4e18d35138a31f46278b3714462c5c189919925ae079c2b691052576090c5f380f3054622041224045801e2cfc009803b16820a5c3d6813d138900ee0118013024a025c01b803b066206cc641876b0d9900ee1188adb046e085c01b800f167e004c59b82970046049404b8b270c12288c6a9805b138a272c4e18af1189e321c69a95a30a162c5c17b824703ee080c0ff8b390c6a1aa435283ff0da215346a58b050b924784095403787760312011c0c500262cdc0078b3f144612141dd8da917d61df400b818d28762c9c0118e3d06620ccc07581ab01f22f6456183771066071c9e784b50f5a270c4e689cf1a6a330442989d11b9e050a011c00f167e2fac242877d002e0eec7b48b3d0e9e085c11882370d822b6c02f825703560cac19987b113963b4c6438c0d00461c5459c402380262cdc82a8dfb21561444022845f1609004e0078b3f002600ec02d8af10102008c5f583bb1fde515c6ce40238102003c59f803706721eac4e2805b15e200ec2a483bb016a2d04011818704122b0a040c00f167e00dc19c87ab139a33044e58bdb00b62bc401d854900262d0c04080ab16761d6406e80cf019206e4561898b2b3502ae0618081168602ac0078b3f006e0ce43d589c5198e00ec00986431446224422980fb157a2b0c6be960b1c1a131403c86d116710376061803b0102162c5a180ab001e2cfc01b83390f56272c5ed8ed300b62bc4009864314461d640678ac31afa582c2e384c50cd216a4288829e8193162c06440cf8b1603ec064cabd0c761614a5484311a4e0cc2061c03b0102162c0078b3f168600dc19c87ab1386310c4e58bdb138a331c2b280130c86436c3d087a310da030c0dd81c30e3a) (ReplayFast.packedGroup 6 0x6c3b7874f21820912011c0051672003c59f87fd007602744e78853139a25bc4e58bdb138a331c19c8013166e016c00387a10f3e288c484893100462cec0188621071a1dbc0e2831910fe0f8c0df81710f221ad412886508063008c59d8a23001e2cfc0098b37000e1e8419c803b013a2714663800516721ff402d890912622cf46618887139a25bc4e58ed3057e024c1cf818d03821edc00d91890c9e09140b8838d0631006e02d83eb15e100661018a4301da0c5c0b78620800b1ff402d803b000e001437689091262011401d8b410e6e003c59f8013166e006456d803100361484582897b0dbe2c5c14a86a2806300ec5a08737013a2714663800f167e004c59b805b15e20ce400387a11446171c3fc8377279e0c5c18c84b503ea05c44fd82450dbe0a8c17a94811609006e04e89cd12de272c5ed80070f3e004c59b801b0c9a195417781c1073e07a49ad401b813a27344b789cb1da6004c59b879d012a1e6a00cc03b168202744e78853139a25bc4e58bdb1da62714663800f167e004c59b805b15e20ce400387a10f3e288c37882f700321fe42e3801b071a091428f8f23012a415200dc2f710fe0f8c0c981c5084e00c200cc377279e0f8c25a81c50489001659e80231676016402f800515b6003c59f809d13962f6c3b389c5198e001c3d086f10ffa273c4298ed300262cdc02d8af10672288c3a88baf05ee415410b81230776146413d83310326006c6cf4005847a2cf40118b3b00b200ec5a0809d13962f6c76989c5198e313c0078b3f0672001c3d08013166e288c7378751175e146c00c8b170136001438c851f010500168cc86870672001412282dd11660ec410383e72035026e10b809d138a331c0078b3f00b62bc419c80070f42076c18d898b069238f202fc03b1682016c578839b0ff205f45ec405980762d0404e89cb17b63b4c4e28993001e2cfc19c8013166e016c5118713190a058473787510126020c5d7851b0a3e0914466892724ee2ed437d403b81362cec0038a530faa4a1c7ec82970f3e003c59f8013166e288c01d80590e9e1edc41983bf0f56207c4e289cb138627344e7860903aa3e9c63e8ed317b634d44b78853164e0ddc3f4884f10fe017a01dc7d5002600ea04dc0070faa008c94340938eb641fa02cc0070faa4a1c52983bb000e003c00987d500b24a1a02fc64d0ad2139c37e405990662072003c007016a2d02003c00f167e0ce402d800700262cdc04e89c51386330c6638c431376016459d823f26ea0e7c467805f0ce6024c376809b014e0c040fe887126c609e2053c007001e2cfc04e89c30136288c4e28013166e310c4dd805916764dd402f8673067235940528b27047e0e7c6278cc311560c0c1e983e70d2a14d418780e0814b4e04267409b801e2cfc02c8b3b000e39e402f809d138a49540098b37000e1ff47f8800f167e016459d805f013a270c62189bb26ea08fc1ca8c33073e273c42989cb17b627146638cc30672288c04d80a50ede202412f8220814b085c04e89c31886003c0098b37000e016459d9375047e26ec1d2884306620ca411e9376813719cc19c9363034e0814181880517c20f4c1f38cf28127016459d805f00262cdc003809d1386310c4dd9375047e0e7c46789cb17b627144c98cc300b61ff459e8f5d0f0637a493b809a80bf003c0098b37000e02744e18c431376016459d9375047e0e54619839f1252272c5ed89c51326016c57887fd1672017c7f880a510120e940498b3d0cf6029c0618de9019308840f180091b6d030e11e83512cba37a2053c0fb21e20cc2049c737157a024c7f481110f110296003805905f9017e02c8b3b001e2cfc73c800680b302744e18d351886016c57880070ffa004c02c83a500be3fc4403874f014a2ce427c80191d660664ad18431230e1b1442f86350da24584ab28708814b001c3fe801300be3fc45938059075a003c59f8b37013a270c62189bb138a331c6278339144602946108ca324aa0e141ca8073110a034c06c80f280bf01641d280a70aca001c02c83ad001e2cfc0098b37013a270c62189bb139a25bc66089c5198e0ce451181c719960e7c1ca8885014a381c02f910501e9029600c8b1680bf381c24880f507164be202cc013166e001c04e89c3188626ec4e7885300b62bc46738809195a2c9c3a7805f158600640098b37001e2cfc5118059162d017e07d8abd1e665144707405986721dbc0e38fc707c20e2c1618911089500ee00c8312806f1a346a540198076142a003cb4300320112002c007000a0ce486d910523d2199200cc0b51682003c59f83391686006433d80370f561d4438c89c51396264c5ed8e6f175e085ca00805b15e2288c180830307760cc409f826d0dfe13b41f68149093100de0078b3f00262cdc19c8a2300b20c0c01b4059801e552459f40378cf61eac3a88083138a272c28f851913262f6c7ea86f71cde2ebc1f6849903c6052200cc05b15e22d0c1dd8b43001e2cfc05a8b41167a00dc19c87ab138a330c06480a50032030c39b8b390ce659ea00cc0a50026003c59f8b3700b62bc419c87ab13963b4c39289cf10a6270c69a8a2300320c041818beb00be182459385690ada133c0e0819d07b90066052800f167e0ce43d589c5198e330c60780cf00322c5c06985a116721cdc02c40cf801e2cfc02d8af10672))))) (q (q (q (ReplayFast.packedGroup 6 0x38c03f85491c0501fe03f86d104fe10840bd819918da045a0bdd3cf013306ac3fc405783f2015c04c8cbb046e066204cc05703f207b407180ad013214a40d580130e261fe49e7842103462e4a04cc0e5013a19ec002800f0f0a5af2038c1a309c1015e38981f903da02b4071802100ae026403881990a0608dc23f80c3035604fc3fc817b07ad030e11b847f0a0606ac09f87f906d24f3c0f98527227901c602b81770331015e06780e109c602642a480e5013a19ec3a88fcf08762f6c77789f50c12015c0078233035604143fc80c328663afc33480130a4e4f3a02bc0e500ae1ee403842338ea219ec21d8eef1f9e2634499856f033e2f6c4fa87cd1c4a02ec436867c845302ac02380d681ef0de407b421b824e2fba10ac1710b51084600e8abc815b017c02280b501ca1f343fe82110e2607b407180210159084e11889c0821f043c9e54093858e024a087c7f503764f3a037cc43194601ba056c12d019e03bc007810f1b5e171c05684630ad5084634381f8841b0084067420981de35fc4ee80ab030e03d2100c045016907160e281c102a507ee5978717166507e60728715013507de413883e83e32cbc38a8b2a83db1c5c072407f8da201fa0f5c6a30d521b7c4e941e78f522714627930c83af1e54261879a835b07440d6866883071694027848b247a14ac294888f279e0802030c061030505fe306817e805300a4133414b8f46052a0eac6572b95001e2f68006829f053c003415582aa001a0e9c5c3000d072e2de8006838716dc00341bd8946001a0ddc5eb000d06ce3118006835f187c00341ad8bca001a0d5c5e3000d069625580068347127c003419d894e001a0ccc9bf000d065e3ea800b170506463ea800b1f3906163ea800b1ae9060e26284c082ff1d642ff417982f240120bec027059905de00e85ae82df4e7437c40638dde004a02ec05d00c504ae19c8886804b0094095416980521a820b2cfeb019d057e01381f082bb35340764159867202720abcc6501d9054619c800e82935074072414587e611da0a1c33901e902fe02780be827f171400340bf8db208c431680bf24623cd209ec33901c504e69e1809d01ca026c7ae87cd19222fca09ac00b050e038a008c011228504be0088796825b00443b8406b802201aa00fc011003d04a60089196824b00441c4400d80220032091c0110bc1047e008965a823b0044aa34119802252e208bc0112abd044600894ee821f0044a64409f8022027a085c01106a103fe008882c81eb004457240ef80222d2a076c011146d03a6008883081cb00445b140e380222da2070c011161d033e0088b30818700442d840b580222c82055c0111599029e00886e8813b00445ae409b80222d52045c0110dd501be4dd8bcb070901062e587e31cea27944ef81c703823a9c69c8c431946153c2b69145179619f2016c0112b122d8a005c02d09a2002c81f402d800e002c0bb802d0a86055c14580410e22199c79f4041805a002c0bb854302ae010433585c3276901060058177005a01bc2a181570516170c3f7804080df004400787c716d10106037800b02ee00b40aa854302ae1e7c04d87c70f52272c7098bdb03ea563c7f18217011633b40208b5e813701bc0058177005a1d3c2a181570f3e2db4739949713c207d486f409580220c9a037cb570f8e34ba016c02d001605dc4df8bf50cce5942016c00b02ee00b425587070e020dd4a8b826a805b002c0bb806f0b8a26fc145870f005a2852037c00b02ee19bc4df402f84621afa00ac6f1084d004600a8183023e00440028054804314f40034015812a01bc0228197002a10ac55f40158042047c008802f002a0b4447c86d706fe0eac082833707b60ba40ac82db1c3d025608f8011005e0054010806f008a2b5c16888f92355024e0af827480bf003c002c00b0009016e0ab8006808b14dc003403b83820ebc1ee4035804a009c18f401380222bea007c01516d5001e0038005080600ec5a0809d138a331c0078b3f0026016c57883390f4200d459c87371062532460d8377279e0c5c26d81f522c100d60098b37001e2cfc003803b168202744e28cc7000a100c02d8af10f42288c0118831008a07f402f80350afe2c5a01ac1fd0b7200d202fc00f000a004c4188007080600ec5a0805b15e21cfc5e087f7001e2cfc00387a100762d0404e89c5198e008c0098b37144602aa022c00f167e00140098831000e1e8401d8b41013a27146638cc306721e7c18b8e6d0d25008e19c92fa80371e841c6876f0632200c8f24005800a2ce404e89cb1da627144c98cc71986003c59f833900262cdc02d80070f3e288c4438023271e1c5434981fd00b2006c02f8093048a098c01887510089024e04e800f167e0ce40098b37271e27344b78f5680bf02744e6896f138a331c0078b3f0672001c3d08013166e0e348f2831880632334493827526061bea00dc00f167e02744e58ed3000a2ce4011871500b2001c3cf89c519861a4c0fe8339271e331c443899300b6017c00d80310e9e2334493827509de1bea02fc0051672003c59f809d13963b4c0118715021a182402c80070f3e2714661869303fa0ce49c78cc7110e264c02d8af1073e233c494827509de47cc37d40598eae292a018c0051672003c59f8339013a27146618cc7110e273c42989cb1da6004c59b8a230342) (ReplayFast.packedGroup 6 0xd0c17b908507c205ac1bd92a11b320d5420581e7114e30d40e440a1a616159c713822e80f703943d489c31886273c42989cb124227144738cc314662d4c05180d115c60d0c17b807b014103465978b5310121d3c11881870292028495083e10f1e1e3484d8d8d0862561a051c40f195a21b443a96031a9602241cf83850c42235487f8d8d21d201463d183630919007601080511626003c02180d1008a2c943d489c31a6a272c6438ed3138a331c57f8a3f02222cd4356801d0a36463c051820b15d20bdc82a8517026e02e41d38395073e30cc126907d08d6580a09bc7a913963b4c6068713139e214c842812186ee0262051c00f1cd61b4c84780a2803b2cd400e800e80a30084028411d8da613e422b82e50425014602180d10ea6014402b80131d7e27d4769823b01c2033c3a980131d7e27cc7228fcf013a01149ab819880a3011402187530f52270c6218d551cee1d4c32b87a91386310c9a889cb1da6463c1d58a1315de3ad408e401d8e9e066400e82371c1e4ff42188a7f00a20f52068c043008a034401081bc81a31ea44e28cc30242270c62189c5198635543a993512b7a486473b40c38f9a00cc58d867500db0ce43d58e11138a272c4e1820503fa264c7698c430125010e010806d001e03840678045016a03943e68eb50ea6010c04e867b199210ec0d140438356011403680b5019e0384021826903321fe400e935702ee030c9e7845b01ea07cc17b813680db010c022806d02a22d9c3d689cb1da624840688b35162610dc28b846d07fe07e2068c1ab0f5a273c429811106a609a40cc87f9003a4d5c0bb823701860ddc4f093fd05ee42143c38193057609ea036c045008625dc3d489cb13863b4c5ed8c43035601b43f893c3067203445818b2f165a287c8c787cd0cf6086408e40d1a7861ea44e58bdb0fe20574068879f0f9a2c346598b5a81a3270c62193c31462272c5ed8ed3138a331c7eb886d136e0e9412887f9279e12d41128b0d16b6017406881f700ed08964db8a3110da0e541cf851b023a093458590db17be03120fbc6f11b3101b602180450f52271466386430faa06ac0fb87a10f9a0ce45198b0d163e017413487f906ee4f3c75e84b503ea1aa435283ff0da601b457186f10b5107de35680450f52270c62189cb190e3b4c021826b03ee2c34597833900ba21d443685df073e0e546198269033200740ec935702ee08dc061822515c64ff417b874f02fa091a0fbc04500861ea413581ab1386310c4e589211da625dc32187d51b5e1d4c9a883a504a21fe49e784b503ee2c0c50f805d0a3621b408e84b9049a16a44b0847310b235f46fe41f78356010c4bb80450f52270c6218daf26a20e9412887f9279e12d41bb81a10ea609ac4e58ed302ba26dc19c851b10da0e7c126960301b60ffc0fb411d9b5e4d440d087530239094664287ed04a109ae35687a9138634d462189cb190e3b4c58f898f16022c549a88a310bbe21b419c83a5072a30cc0cc81d926ae3ccc1128ad701d637ec82a84690add09a60cc81ab12ee32143f6814f06de52a40d78503027d054e89280aa80870d4c32180450faa06f43d489c5198e0ce413480430f421f346138b53161a2c7c86d80cc808706f419c826902a61ea44e28339198e010c3d18675184e2c3458f805d0199054e0de87a9067209a44e18c4313963b4c5158b5316122cac58d8bf1231e21d4651811d90da017428d815280871ea44e18c4313963b4c4e28993198e330c13580430066386c207802705460474264826d805616a2135c693040a07f40498b0d1b1a2c7a049cdaf26a21d4c08681a1012509a601e8102837b026c02b80e501c2003c09480cf016a00343e692190f0a06f4912811d1302330c6ff861702e2317c4d482c084cf07d44fd40c586020312132c3a72475098e12480aa84bf0e34310425b8e52378a12bd255014909460a7836e84930d2405f42439d7e01dc577414781f2051a11fc7a11da906de1dc81b68477303407a409381262fca11ccb4f07562bca119caf3113e3afa115d37f15dd082e1a18ae8840319cc3ad8c3883f3003c19c86ed0eaa0444755927b20aa2d643898eaf15d107de35481f51c01039e19189588023015c072800f013a00447ae867b29ee0bb438286f5029a184c16283ed01cd07b6105822b2b1d07ae9da819881531d84054417b8eea05ea0e9c709033a01f20dec5170ebe3a1c4db41a5829e28540cc417b834a1c22056c7591f2901fe00580e3027a331202bc20101ca015c03f8005001e02b408f817b002502b638980ad03f207b407180e50042033c02b807f000a003c3e68601013a1d4433d81ab0ff205ec00993cf0732016c0708fcf08763ad40d1ceb7130e2f0c4bf82330c2e313c1d68301060636ac200801e80b7108429584e1037a07ac1ba815500b6005c7b8964682f702743a8867b2d7901fe02b81ed01c602b403f83c103ed01fe38980ad03f207b4071802100ae01fc07081a301ea033c0bd85f50ff20bdc0f98199003a116c09bc6a9001e03943e68eb50f0a076470781ef1ba61e1c55383750576585409b81d301d61384288879b1356269c4d98d39188602f4924824b003d07cea9d8ddf0d3e066411b8e0f0d8607ca0d1ce6b0da654ec351417b8e2602b40fc81ed01c605ec35186d303561fe49e7811682f71c4c05681f903da)) (q (ReplayFast.packedGroup 6 0x11ec4e289cb1386273c12a820503fa35dc6278cc71da634d44298059014e436c03c40a788120c0c0628169072a02e4985406d814e2cbc59590f50f9a01b2053c46301422d4c58d8bf10f9a0ce43d689cb138627347698c4319463304518935110da0e541d2885b2c02118c11e8249158e367402680d92309028605380b30f5227144e589c3189e3b4c62187950f2628c4177930d06720282061c7cd1c320c540ef80928167030c58f40a782ba263c3d48339138a330c6278cc7025601cc3cf89530c0e384c34885a909a901ce3d489c51986331c09589c31886313c3b0875f24aa21d40548395070a01cc06d80d302dd028612a87c2804f24d4050401d819a009c00780b3008a0074106809d0eb2038439b843b008602640d18e4100260ddc75a8eb7014e0eac75f8617047a3b9c4f989f11c8a239c6b786bb06ba0b1442140cd803a02cc0138045008639043698116816700840228027016a0384067809b0246003c07686430faa02cc04e87591d763de44c3872b0e52313c2a682150aa102ce0138045003a02d4091803d022e033402280b5007a02ca066c333066e31d479a8147015502ce009837905fe4a0c0558231069231d40a3832880a300942d49004807b06ac0284027804200f40228027164a2c4c3d489cf10a6270c69a89cb124227146278a3f003a190c59a80cd16c233ac756843b033e389c08384611d8e580c2368471016604242e3851722ea16ec1bb914910ae228402481c906860f8a083c107074a009c59a8b130f52270c69a801d007a03345b08ead01d61cdc1ff91610d46029c12e95c4820f009c59a8045164a2c4c3d489c5189e272c490801d007a03345b0843b1c4e270c69a8ead19d6067c39b89cf10a62f6c51f8643020e0ffcab284611d8e580c23684710e1202cc08485c70a2e1d3c8ba85bb19662f7c1bb867f07be0ecc2874107804e1ea44e2801d007a331c8b081f51b46010c57f40cd808a2c9458987a913963b4c4e28cc7008639043698ae905ee03347639603020e011472086d315d22bfc51f86430faa41c42d441078a3a13243ce40cd80862bfc3d489c5198e0ffc8479160807b009c3218045007a2c94b018b59162628fc3ea80cc80a307bc028407b859e2c9451f8b352c0602e436383850c423b6a028c8ed037a05240d981af0736053c6ae8016804f008400e80270e6e01441d683ab075e1bb432180450faa1ea44e589c3139e3b4c6438c4310a6010c7208aef15d6177c1aa83950112229c619899d00f602641bb81070d5a090c11e80a6820f1a1c57b86d315a60d0c17b8c0d20fa075c1f18735008e0b5a03dc7370e9e1d64384870b15ee559491686cd22c20aa40834027803a0144010802680ef3e8403d4027875a0eac1d783a5008a1ea44e289cb1386313c7698bdb188605dc0e9802715ea2bbc50981f715d5009e4e18d3513962f6c76989c5198e313c66186430222009c50b8b09160606ac0f78b0b0ce6305c5ef8395067203145ba90db12a607aa013c9c3138a330c62789cb1da604445ed8921198e1bb43ea8fa1144a009c59585df011226740f78b51216601dc21d87a3181a389c378873483df1ddc3ba81ef027d009e62186430faa009c4038609037a34940fb857304022cb20fbc40f03ed07e61c285bb0c421e520fbc5df2c060e140f9c6210581074e0228b0116362c5473b8ebb03a62c740de87770eea07be0d9801682ef1ea44e18d35138a330c3a7875f100a02a41c281d302222bd45778a1315d6103c4829603228a18840bb41d382222bb2028c01d008a01440e98d3f1d7e2024021827283a71cdc3a7870b0e1255948b081ef0331014600e805103a61ea44e589c317b6310c75f8809101e2bd43cf8609037a008485941d3803a01440e980210c861f543d489c51396270c4e78cc3189e3b4c62188531012254c0138a1716064c4451881eb06724c2a0f5c2c10b761cac073c1a90f35009e4a9879f081e2f3c6c68e1b2c06176c395802701cd074e0228b1b004201145808b150f52272c4e18bdb18863aec73b880f163a18240dec1ab022204fe3bb8775002e055409f819d0e024f42028c02100a1068e3e78272826f190c2b981a30e39028631085230b761e72028c045003a04dc3af87590e9e1ea44e289cb1386273c62789211886214c0288a2b16122cac08881a515ea02a47fa81bd086248b41ea942901d6529405041bd96a24604366808b8462022a028c01d008a04dc3d489c318862714473874f00a204440d28aef0f9e3fd40cd9166834b185c43a81a39fea09ca028c0450ec21d7c3a786ed0c861f5405481110672233c1c287a9139e214c4e189c511ce313c661815d261618840668aeb0f9e0a341178067082209dc6a580510d2105de2468d8c826f2c6c010813682771d3c08841378eb22c745808a1b0ebe1d3c37686430faa2c543d489c51386273c621885302222bb43e78875015204dc0a481610672330c09d825b045d05265c381d28277254449488e70f4619dc246849d0276019428e8729081a1764265413b844608bc09d835e826f275c916942b04621b32088c8ed00f701ec0ce93cf034a01f2068cfe90331028e707819880f72fd40cc40438e6e02640f5819d279d007632180450086195c00e80e516ce2c3457c8b1f2b721ea44e189cf1886214c404886d1fae32b403d87bb15c6) (q (ReplayFast.packedGroup 6 0x2ac07a804f0306223c1ff83a10d221c4c387414181da033c722809d0ce6597c676821719e610c478b88771a72237402280b50dda118c321808102821e8486d815901ce0ba417b80f502a60d24027818304c20ffcac5415382a6033a0a0c0ed1c8a033c04e86732cbe02045ef8ced1e2e21dc92a80a5115a0ebc18183d31172088417b8140823700f40194075866e0cd403a80aa81030eb4177816b0f2a01e639580e680cf011405a809b01da00cc00e803d013a19cc0338333066e0cd405580f50b4a013c08d807909c61854b2f8443023e005c4c6826f12663a7203cc01d00660ccc2d2804f0236020419a8a3100f2261c676884303b2066203cca310dda330c66380790f4205da040c5a505763f9400b86090a5206b40cc8b87010105de43b8159071a036c18e81f521be066203cc86d0149019e01e809d0ce6019c30a84431ddd019e37680ed007a027409287a108c6190c3ea817711f2261c4d48ced00ce0eb4177931f02d60e2c07340678f4228c42318643070a019c40783a51f4206744c188e321b61884606879500f2210a0cec385126a19cc0d584630c8621dc0ac806502c2148c5c3807d0f3614ac0ce84e105ee0ffc42181db0d29019e1c287a11006067c01381f300ce250c5e88158833f436c62a930a82ef19cc5188cc3189e331c43b90db02b20bbc07389ab1c8a2f7c0bb84110e521a420bbc5a92252087a073c1d701cd05661cf8385049a18842088eda824b19cc518886d136e0e141ca80a5130e26a45ef80c5115624f446c90db03e502961cf8929072a19cc661925512060294062840907e21a4425e849a81bb00240198759007a027203ac24901e9002601986ed0faa01d4092800914562cac19c87ad138a272c4e18c4f198e3b4c5ed8c43146200f45a880190f3e181cb2f82c1005220d41c5808585463af2014c4c726d500663d689cb17b62f7c4e18c4314623b4c4e28cc7189e328c436839f072a031498c90db0cfe0b041e9857b2252132406e4009824a01d4019801d08c6190c3d489c51396270c4e78cc3198e3b4c5ed8c4302b2287c19c80290f3e1e8486d803d165a1ad4a488009010e1d9427984e70c42203c82a879b116e0f24b3e4009a9222f6c35a8853003202141d7880f0336067c0ca80bd07c2168417b8621116e244c110800908890066a4880191fca0afc30c895d0c4100a6661880910da49541d7803d165a0a94a4887051086080c0148c3682b334d46218cc7189e330c00e84630c8601140ae8a3102b21e844a98339008a057400e84630c861f540bb418f833a13820bbc12b21b60b740f585a9110a27446be912901e505666218a31189e328c4368385072a24d40f980652c06148c20487930d120314481414783ca0882092c075006600742318643008a286c58d8b1506721eac4e289cb1386273c6618cc71da62f6c6218853025628c401e8769163a1ad4a48965f024a1e8400c83ad05de05063cd81d7036100663d589c5198e330c1c280191086268412f9372824b21b412b4075806600743ac812500ea00f45a840758ebe1d6423186430faa1ea44e289c3139e330c6278cc71886214c0a0879f0ffe200401e8b2d145e0564985812b20ea254c03a82dd08124c820a0c7610ebe1d6401e8b2d145e05643d4887500e627141c28621198e00aa092c045007a2c72083c453118100ce0198657003a190c0228107001e2d9c5ac8d830629041e083878502525af40094107820e2fc46e08af4820f195c0838b1f15f256e43d4833906f235144e289c3198e239c621845d1d7d041e23187150672041a088c305060e063a084cebf04922aea083c7530f5620dc9c7927b138a13a425f8523132624d432d892709dd040e17d8d7c819b111411088bf1231032606480e50136573407a40c99aa60ce405989c51396270c6618cc71da6310c0648b5315c651e40958a430406481c20487a30cf2009418d40c993261f343a9879505ea57fc060d255012500ce010801d0c8601143ea803103e200cc5b3871516b100ce3ea80450c8600740188057067200cc23180c100ae1eb44e18c4313963b4c4e28cc7189e2d4c5f887cd0e361c645188ca310da361c1cf83852612436c06d88b1126a0c7c180852320aa081a060c0570f5a27146278c93198e270c38986430faa1c543958729005602843d081ab0b521a5c0bc40a19886328c43688751b3101b613680c080630d4c231806d29b600c407680e5001e02d43c2809b019e02743e695cd0f8203244f989f113ea3c5c0508ed30e3e24e418440c981ca1e143e6809d0f8203b4518886d073e02241ca8929117a02844c381251086032492d89948143330c4818bbd08120312018d4db01422d9c5928b59166a29ac5b081510f52040c04194911c2209544e289cb0822076c1028993057e148c018893481434f0c0508b2f165a1f343e083391aa6312441b87bd015d02869e194db02ba1ea44e289cb1386331c7698bdb18861e540508b5316a2016451887cd26a2310435b8339014a01e61e4937280db0d4c03680e5001e1e1404d81292b9a03d406780b50f9a03b412480ab12f203646c2840900f227cc4f889f5115a496c4c98ed3018a2fcc3ca88d117f901e63e686ad08c64d4443689b7074a0e546ce8917018a03ac223814080db01b451f8b67164a2d6459a81510cea040c3d58e110822) (ReplayFast.packedGroup 6 0x74022803d164a016c038873715fe1eb44e58ed3138a331c6278a3f0c861f5404c83771b06436c18b81f513f6458436f83ff15d2153483885a9005202fa038c03d00b62bfc0228b25166a1eb44e18d3513962f6c7698a3f003a118c3218b670cae01ec5358b610cf62ebca008c1717be146c182830700e20f4c17782f726f501ee01e805b008a2c9400e86ad0cae2d9c57f87ad139e214c4e58c87138a331c51f84631b062dd434083790d0635cc18c82f904ca034c12483b107a62ba442b88b905ee012c83e405b808a00f45928b350012016c00e40798e6e1b7c7a081cc80b71eb44e18d3513962f6c76989c5198e313c51f84630c86010c0158b6714d62d8433d8bdf1cde2ebc60b851b00e20bbc17b805b2802181c03d80830e261c6404c85bb06ee02e403c8949184101ee98681a880f32ba43d689cf10a6272c5ed89c5198e28fc32185670d0a066c0ca80bd07ba062c1bb831b1c9a02640658ad1190a16940e880b680e31eb44e78853138634d44e58ed3138a313c0eb879b01ce148c985893501720b2c1c2405b83ca28fc17782f7028e22e418183d2807b016c0d18009007a1cdc376801d008a1f5404c837700e200cc3d589c51386331c4738c4307de01e403d4081929a1b7c133407b8f56270c6218ebf14262bbc00c8af680f31d64402845d15ed00ce0d5873700660264368827f13f63c2c8ef81810332072c7068479028a19a2038c737008a50ac36f8c6d0331016e0048043007b00f402d8b2f15de1d4c9d6405b801200f40d1801d0c861eb44e289cb1386264c7698bdb1886328c0d2886d070a0e7c49a88cf1252016c9e18fd71d7e56e4adf867b28022f7c35b851b1b6e079413a405b80b658bc57c87bb1d7d016e231875326a20e9402d8d6705ee41540eb852280b71b4427c8e6b0426367416f844d02ea031a01ec01d001200f434387d5005618049e187ab138a272c4e18c4f198e3b4c5ed8c4300a21e7c3d087cd14662cbc5ad8a312cbe436c16087130052026441a83770109014601581ab12ee3f5c1d2825101320e649e7852b084201c402d403d808a2c540158b1f0f9a263c50d8b1d0f56312466289cb075e0eb430a8bdb072a2f7c0629400805709a401540338a5610840c7402b8132106c13f400980420022013c107004e1ddc3144027820e04044484009801205440158009001e01145ac8b35164a1ea44e18d3513962f6c7698033003a009c01e825500f24154574805116c219cc60b407989ce13a483a4051801e28fc124810315a100f6019800916b200ac0138aff001e011459a8b250f52273c42989cb17b63b4c4e28cc7189e330c51f801d08c6190c3ea803d031a0ea4985807915d2044c5b0812f0ce62f7c0d38d8316ea0de49b9895300a101e673982f700f100f651f84630c864374017c1eb0e520b02013c045003a190c57f802f16c219cc0078b250f52273c42989c5189e330c51f87d5004e0ea498581a71b062dd41bc89530b5205e2013c643005e2d843ae800f166a2c943d489c31a6a3bdc4e7885313963b4c4e28cc7189e330c51f86ed08c607a41c280a500f6104486e8026805f1d3c0478ae9207a003a015c00902a200240228b5900661bb400e802f007a2d84097800f166a2c943d489cb1da627146618877138634d45ed8673182e0d4c4e78853198e313c51f84630c861f5401582ef263e0e34073402f86a61bb43ea803d16c21d74339800f166a2c943d489c31a6a3bdc4e28cc7189e330c51f812b005700ac303895312120912015c00f166a2c943d489cf10a6270c69a89c5189e330c51f8b7524aa029cb57846080130074004802b0026035c0408333022e3afc4f8809b005e027433982b0805f1b6401740818056002400980d71d7e27e442989f51da6011404d80ed0346007423186430212037404380808213004c75f89f910a627d476983ab01ea0bdc60683db0e26048206ecebf13f2214c4f98e4513e2033c04d80ed047a037404e867319da2f7c088890281bb34e47538f170756033c05a80ed0db208c412486c902a610c42b48615073e0e1405240d7805600243ac874f013a00740478116817f4c3479140a5a616188411784110d221544032c0d3091900ae0048033003a00ac0d180652b7a311a032c6ed008a01940528dc115dd02960228d3f02ba068c73b8ebf034a21b44db87a915ee02944e2406580ca2bbc75f89f3197205943d58d89066602fc56040659a7e068c23186431cee3afc0d288071012284c30a83ad070a1ea442b8935138a272c4e68c4f1da633040f980650a4641543cd8ad3009a0f3406b81088057002400e804500562c6c59596f31a7e2bd4ade874f034a02a45a88a2b0f52273c42980dd044642140478ade81bb1ea44e28c4f16a200a40f38163011e57fa015c009005650343d489c318860114890815d034606941f7833900cf18543b08385100a1ea44e78853138a313c985862100e500ae3a78009003a00ac06e87ab188a019a06ec343011e2b62033caef07561d843af874f03461eac4e78853026e2bbc1d592a1011e0ae2015cd3f008a05740d2874f034600743af8761070a0ce43d589c5198e019c039802b0c41019e047942a801300cc00e80090136033c06e806713e627c44fa89f91e2e39147698853023602743398cf319da10c410b8141013601141998337066a)))) (q (q (ReplayFast.packedGroup 6 0x522450e8ad7015208c40c389510d9a2afc21881c71de641bc66985dd100a05cc67d4023962a18347fa813b15d9007e394878b038a194a008c001001203a403580110e6e306c4b187f30da62a3c5798c99279d0046004806b24be011458c8a2700022d143d489c51396270c6278ed31886004440483a50472008c00f810302b62b1200fcc0d003e2b742d58b068047497c6218809074a3e844038609075e21b45138b2903ee328c0178161029201f40dd813e80231d3c0048b45008a2c640358011020e15c43d48b071396007c490878b08da10c4366808b0d89007e3d4840f138a272c6a48cc3189e331c4908d8d22221e8c33c867702e2008cb05802501a60182008c7610ebe1d3c5a2925f1632289c3568b290f5221d44e18383073e0e1469a8919127600443109603081e10242b88447011e15a456e834300cd00463d489cb1da627146278cc300222c1c0478add007e3c8a008ca271b1a01944824001801203a40358045000203bc05a805701ca1e143e6801f013a00440158565007a27cc4f889f51c8a264c769814d1faa30346f887c1175e1c9473781e307da033201ecebf007900ae072867b0f9a015c07780cf025a34546ee805113e20ac400940118002039400f809d001201ac3e6878500ae011405a80ef013614bc3e0802b0aca00444f989f11e2e39144c98bbd1cde3f5428a891512524c0a008c045001201ac000801f0056159405a80e501de1e1404d852f013a015c3e087cd01da3afc43689bb070a215cae680c9009a061c05581c70bf60cdc06c8995022a42a4008402b8136039404e867b00ae03bc067812d1a2a2abc09c8483244a27c44fb81e305ea25bc021401f801201ac0008785003e00ac4fa8ed3009e015c606811d01e9013e01589f51da627cc69c801f001201ac000878500ae033c09685690862013a028c6872796171c2b5404f981a39ac07a402b8056007a01ec01d0025007e004806b000203943c28057008a04a404d803d13e627c44fa89f71e2e3b4c4b78ba501ea1f344c986f50dee02d4077852f01c22ef4349851b00b21e4c20481dd09ca010c10883a30162007c0b4861321b1010e3e680b501de033c096822d21b2240c05d8168807b0004072800901de01ac729820c80031ea44e18c43000200ae00480e9003a008401e40018f520ce402d87a1001201ac00093c3138a330c692802b0aca010c4e18c431d7e01440278b5313963b4c5ad94db10ee310486089cf10a6331c6278cb921b6025c320891500de0ebc1d68803084e2622037c3711a02184c2dd851507c2191c2a6405b801201ac00093c3138a330c692802b0aca010c4e18c431d7e01440278b53067200ca027c9c31886272c5ed8ed3138a1f34784851b137621b4982839f070624a42488919260e14840278b511cde1454763404f9326330c0278dcc80a3002403580450165010e9e189c318863afc4e58bdb1da627144c98cc316922d1492f89552c1e146c028402b801201ac00089c5198634944e6896f1386310c4e58ed319724f0c015804300de3c24729805b03e20f343ca406f965e2d4c5ad860d21b205fa02dd3c31386310c75f89cb17b63b4c4e289931986536c3e688370a36394c88689e303e21adc028c9a10125010e4e18c431d7e272c76989c513262d245a289550a36030a000c0090002010a027d3030cb5010e0108d3f007b01ac11981d51ca608aa000c021000100ce6618cc70256313c43689bb260a49548cc844a8063270c62189cb1da627144c987cd0181000600480e9000200769e5810f000e3212000c00901d2007400381bb279e1fd403e93cf0056002403580450faa1c4c15683390f5a270c1b6800118860e9487b910d101d0076015800901d201ac02287d500661fec19c8377279e1eb425a89c3188600c419c87ad138601ac4e28cc7006a273c4298d35189e330c000895503e200ec1209199003a00f40958621014208fc44080d301e500f630687cd0e4201bc12240338056002403580450faa1c4c19c87ad1386310c0008031968a2d4c7298b2a800301ac19c87ad139a25bc66089c31886272c4908ed3138a331c6278cc306a6032411e803308c600c412480010b122b2c7298ac0806703549ce8d110a6240048cc8ecd0c1a16fa015c00900d6011458f8b191cf62c5200ec0d925f203f470040098042002400e8045007a0ccc01580510e6e00cc021800f016a004c04e81a307561d6440489f311ba045c36f80f718da27ec35180ab041e10642d2804f087e528406f813080a3011419c800f016a03943c280131d7e27cc4f888dd00b601ea015c03d001200740158079066a050a015c03d00120074021800f00ae03943c2802b0c02027419b8335015603d42d2804f0dbe0bcc9e787cd00a202644f88c851326053c1b9814c80870ce401ec009003a011401e800f0086004c0388033013a1d6475f89f311ba1cdc009809906ee020408b4071801e004c1d580e526a227c4038807b813a19ec1584071801e004c1d580e526a227cc46e8045016a016e009811701ee098a021c009008600f40078009003a00ac30080e5008a1e14015809d0cf61f3402b80cf016a1a1c3ea805113e627c44fa89f91d4e22b44c98ed310a63f5460680f501da118c3218d3b17f636ac2a68551015612ec06580db061a169405b85a903720bd41f1403d8012) (ReplayFast.packedGroup 6 0x3b4c4e28c4f14762ccc0398ca310ea07dc93d838303ce114201ec3390f5627146618cc70256190c394800100161eac4e29255198e313c51d806c8077270c621937f002900e600580872436039a01bc0b5071e0084018c0010016003c07780e3025a0104067402f96ae533c6cb401d8f5a27146278cc718fa0bc4018802f00160072018c7ad138a1e8c011402f8cf219dc0488025006e0c6a015c3970baa0872011c00b1986313c63e92551206495c702830302d25abc2a8401f80160e5c8a88d94803b1ebc4e2925500161ea44e28c7d24ae10f498c830302d25a3c5f0401b80161eb44e18d351886092c029400b8002002a00ac9c519861c543c18030802315443a180d30a01000600280008013008459540078dca0662001c24116ea02ec0794001801203a4001801d0002002407480030e6e1fcc60d81890022011408b80150739000e0108011000e027404d86730006011405a800901de03b403580cf025a3bbc22084431a4205fc78b8d391c8a21dc1208ced01d6085c00d89f513ee27e4769896f10a6008ca52801e80470ebc1d68158803f05fc69c82411d4e400478b88771c8a19cc00f81c1143a03c41f087910b41007e2dd821f07c21e6c3259128803728c47f28158800f000c008800901de0004074806b000e258c36886d301c203d485589b310a600748d58012800f0004008800901d201ac00387cf003e004c4e38155033208d40e18f26800f001c4f988dd0022026c02280b500120004074801b004601ac00983ab0411006e015800713ee25bc4f98d3913e2004404d8045016a0024077800100d6033c86c824124b603ac00d8039075600bc009403981d6239c076802f0026459c158913522b219dc1fa402f8eea047c799819880370004008800900d600bc0048011008a02d4356801b000e27cc04d80ef007201aa015c009002203bc096803d008a02d400080e9004600ea001c001001203a43a7802b0005001e008800100060024074806b000e203c40683a50026201c00f87770eea005c021c155007f59440cc40078002000c008800901d201ac304803d10121f3c00f8013000e04fa01ec009002201ac00080e90756008c009403b802635fc0558187022d000e008809b008a02d4004800100d61d3c3ac801b000627cc017800900d603a40008011003e03bc0108039918a02740678d3d08621b3410b81b5013d006e04e80ef00ea0cd419b80e1024603d404f80ab0a421b340c38431019e04b48fa4003801201ac074800100221d3c00f8045016a000c00d401f8f9e007c009401b80020044004806b0e9e006c017c3a5075601dc009401b8012202c03540038eb202743b0875f01de03b409686130ffe201401180a9070a004c08b885706f235fc001803900920f6c1ee876f045e1e3c32385ab082203846a48c6e802b0acc1384011801203a4000801500561d3c02283390f56273c42989c31886271462787370fe6171c60d818906ee0044035801b00763afc00e8e7714260e748cc829305560acc5cc82710f12018c15d8427260d00ae39b87f318360624385870905562fa403e401b8dda1f545138b1924be2d1c8138ebf00322bcc59493cf17d24ed455e401580220004376800900d601143ea83390f5627144e589c31972330c6278cc71da6310c6928015005e00ac00d8b51233200f4662880f13123f943d083af007e14641cf8089084e1bc42dd817d117a0e2c127403d8f5627146278cc72332273c42989cb1da6184430980430f42200c9b3803d05de1c940eb8834807b0e7c01e849123e21532021c6130c2227146279199139e214c4e18c4313963b4c4049375007a00fe2e4851f260d00f66c385bb053e0e2c0b3401b8faa0114004806b00021bb40088339002a00bc01587ab1386310c00d402b86721eac4e18c4300562c6a017c7d5008a002403580010dda004419c80150f5627146618d251386310c07491210eb22d4401987cf15ee008e11a8007800e06ec9e78fa2802b1eac4e28cc31a4a270c62189cb17b62c6492f8b47204e2d14436867318921c144038019015d0046000800901d20114008801512c60ce436886d30f5601544e58ed300461d3c00e8cf080471cdc385870913a655948b0401f91da05240038234802b34fc010800900d6007c0088023003628ac595910d1462201c40787a1074a0eb419c87ad184234844e28cb901d6331c198823115be00544c4401b801201ac3d48cb9067200bc3d489cb1da643044e28c4f192627344b7801b101e43641d783ad03f1006e3d489cb1da643044e28c4f1926273c42989cd12de331c30980330036200c2dd9238805f184428c8988803f0044011800900d60ce4010874f0f52270c69a801f0d5e10c4051401f8f5227146278c93139a25bc3b0875f005e00f4395801e807b1ea44e28c4f192600bc01e8801006500f63d489cf10a627344b789c519861d843af880b12a649349b281c519b100be3ff803280470044004806b008a2c6c011802b8042286c58a87a90c1a28c44e289cb139a273c65c8807101e330c6638ed312de214c4c483ad2182146419c839f0256006c1264023808a2c6c0088001001201ac01187a90ec21d7c3a78a1b0faa272c4e689cf1da625bc4298107160255040158a1d0e561ca43c68259038a134c32a880502e60f7a015c9cd12de272c490874f0a42)) (q (ReplayFast.packedGroup 6 0x214c9aa83a50c86000c17b800101da0134068874f0eea271c8e681d70f3605541228523002e08a2004c0010006033c076804d0da633a43a7800b0026011405a8019129634e463e89f3011a0022005c00304360132003c003009a1e140164003801601d4005804500820ce4010802f0f5a270c69a8c431396321c76989c5189e015400680010d5a0204045807d00220e541aa839f110a30cc453801900560bdc83e800700ba011c001824d0052147479140038f5a270c6218081139e214c69a89c5198e0e2c0ff83e324d2000c0e4400780020ce4006800b004200bc3d689c31a6a310c008801900fa0204045839510b600cc02586d1020a042c003401989f208c47358ec30862397a008c001004e01dc5228ebe801701140108005067200043d589c518fa018c389800b0022553c00a8155077200fa008c00500160ce43d589c518fa52b4032838f00f6018c2648713198e00d44e788531386310c4e58ed319720034000852500460e94008808d0aea02a403380590122415456c81ed0331004658f80430029002e19c87ab138a31f4032838f00f6018c2648cc7006a049c65c89c300fe002c0498aee800300140008021019e011405a8019001e02743ac80ed009a04cc00889e513ce277c7538ed3188601f4518805101160f341c281d711d6091200cc001008a02d40108001019e003c04e8759009a0e3c076801113ca277c46e8e4518862f7c03e8a3101160e54062805b063219fc06983b280230004026809d001e04cc06787591f720e3c076806d00f2023416e800913e623747228bdf018a016c33f8664801301f4518808b073d000600d8001007605445b08a3f003a354c1c789c51396273c03d8c7d198e2f6c429806500c61cb40048011164a175416e8021166a2f7c01280c5215e1992008c151147e00ec1c7807b1aa6273c42989c518fa0194031872d0012272c5ed8cc70a6a2cd400c801f044e004418182f705de062a00ccd5302a228fc01d838f00f6271463e806500c61cb42a486430891002648781bf02da0932000c01b008a0024343803700aa023c01e80830082354c02b8001139606841d68bdb007200bc030801917be0e5406280728073023c02b8d5313962f6c30483a50c86159401c804901f6163c198914b0b0900e66a989c31886272c5ed8ed3138a331c627808f00ae0eb40d080d900a601a401c82f5071602b4151831e80d3079c93d84c71b55014e86d87a3011215ca01cc1a100aa01a412684b9133e0e7c7378735021900de19c804500421eac00d8643138a270c65c8c7d00ca00dc5178b1d165a01e40494037938a31f403289cf10a6270c62189cb17b63b4c6638cb90eb2015c029838f030a018c0428035099200dc036808d0aea0a64044905502be49a201bc38f004601f43ac803708920bdc11340378892007c3d183010d6e0224421401b806e01ac0108039008a006c19c87ad1386310c4e28c7d197201bc031806500e2177c0ab872d0aea2c6201cc03900d5006e19c87ad1386310c03780710672006c58c40719bea0f1c890406f86721eb44e28c7d00ca270c6218b29143e064403e808700e20e7ca73824c804b0c2c16e88b5018a01bc33f8025040e0c6a046c06500f201b41264075800a00ea01cc0750119006e3d689c5189e324c63e806d1386310c4e58ed3204e2ca403280390035024e0338574802f2a0c00b81b3039e03e40db407f8076003c1408afe806f01340228036806300c405a400b8082049c57640038016000a000c00100fd00660058018812300040fd408f800204f2046c001026900b6005802c8117002c4db408980161c12043c00b137502160059374810700044ad4081801621d203ec00b10d901ee0058d9480f3002c1b340778002559a03ac001296501ce005940080e3002c982406f80162dd2036c00b1c09019e0058ca280cb002c99b406380162e02030c00b1a75016e00588ac80b3002c4b040578016312202ac0011475014e005880680a3002c404404f800203fa026c00101c501260008ace80830004591403d80022d7a01dc00116d900ce0008b10805f0004599402b80022b9a013c00115f900760059492802b05ec129401182e205cc18f400d808a00260008009001a001408c400d8022000400580090136038c39380b5071e01d40cb800d13ca12247539390802300140008009001e026c0718727016a03b400888f9135227c41c7819706fa27940fe82051e2e3a9c00e800b10da008c00a401d803a175406d802b0aa60c0c20483d2803b078400e4023801625f200ec24d02de10440698552802b002c1cf80a912c2470a008c0010012026c07180b501da002c63e83670e4e1f7c7028cc3198e313c011814b002100260058001002a00040058009005e0ce400e83390016000400480951386310c4e28b4d14760014019806a8013002c0008009002b2c8ca498b1a8013000400a8b57071e0ce4697800100162d5c5158d950f56174c4e289c3197231f46218525266e14b44db8008802b190c01380050016524c000800b06721eac4e28cc31a4a270c62189cb17b6256c5b68b5f1d7e01fc40480150ce64dd438283af024a15ca013c005004e0ce400e402780022db400083390f5600ec5b289c51986331c09589cb124228ec321803d0082009c588805d01190106000800b0f56270c621886d1396) (q (ReplayFast.packedGroup 2 0x13c001804d071e03b4000800901ea001c08b82f7008a02d4018800b13e227d44fc8c7d1da6214c0318185011a064c1f187130b8e02a40dc80150f3606cc683400b800601341c780210ffa00340048007022e011401880b501ea0bdc06780ed0102022c03e8383070a0e7c49d808d13ca279c4f5888d1da6) (ReplayFast.packedGroup 1 0xa000c000833501ea0cdc0558187001e002400640018006017c00687fd0042))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314718 : (runProg 6 (evenMask 217) (s2314718,get4 s2314718 0) p2314718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  intro h26 h32 h44 h45 h52 h56 h58 h59 h64 h91 h105 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314718 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3226,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z3898,Z858,Z858⟩,Z1695,Z2378⟩,⟨⟨(R u7 Z286 7),Z3422,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1037,Z3979,Z1037,Z1037⟩,Z1837,(R u57 Z2505 57)⟩,⟨⟨(R u91 Z519 91),Z3619,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4102,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R u71 Z1994 71),Z2729⟩,⟨⟨(R u70 Z673 70),Z3782,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u26 Z1486 26),(R u105 Z2211 105),(R Z2853 u120 120)⟩⟩,⟨⟨⟨Z35,(R Z3261 u125 125),Z35,Z35⟩,⟨(R Z919 u27 27),Z3920,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1731,Z2411⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3469,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4001,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1881,Z2586⟩,⟨⟨Z560,Z3656,Z560,Z560⟩,⟨(R u91 Z1353 91),Z4120,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u56 Z2028 56),Z2760⟩,⟨⟨(R u7 Z706 7),Z3820,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1530 u90 90) u96 96),Z2265,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3323,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,Z3938,Z954,Z954⟩,Z1760,Z2434⟩,⟨⟨(R u65 Z399 65),Z3508,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),Z4022,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1920 6),Z2627⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3710,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R u32 Z1392 32),(R Z4138 u45 45),(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u121 (R u105 Z2106 105) 121),Z2796⟩,⟨⟨(R u32 Z749 32),Z3854,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u91 Z1578 91),Z2317,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3373,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z998,(R Z3961 u45 45),Z998,Z998⟩,Z1798,Z2475⟩,⟨⟨Z454,Z3569,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4042,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1952,Z2693⟩,⟨⟨Z633,Z3754,Z633,Z633⟩,⟨Z1453,Z4157,Z1453,Z1453⟩,Z2154,(R u56 Z2815 56)⟩,⟨⟨(R u1 Z802 1),Z3874,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R u32 Z1612 32) u64 64),Z2357,(R (R Z3180 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3233 u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3902,Z872,Z872⟩,Z1701,Z2382⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3432,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z3987,Z1045,Z1045⟩,Z1846,Z2547⟩,⟨⟨Z529,Z3629,Z529,Z529⟩,⟨(R u26 Z1272 26),Z4106,(R u26 Z1272 26),(R u26 Z1272 26)⟩,(R u71 Z2002 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3787,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1491,Z2252,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3296,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z926 91),Z3924,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1742,Z2415⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3477,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z4005,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1890,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z572,Z3663,Z572,Z572⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z4124,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,Z2042,(R u56 Z2765 56)⟩,⟨⟨(R u71 Z721 71),Z3827,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1537 32),Z2269,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z162,Z3328,Z162,Z162⟩,⟨(R Z974 u52 52),Z3943,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1772,Z2444⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3514,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u7 Z1126 7),Z4026,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1925 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z610,Z3716,Z610,Z610⟩,⟨(R u91 Z1409 91),Z4142,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2117,(R Z2802 u120 120)⟩,⟨⟨Z761,Z3861,Z761,Z761⟩,(R u32 Z1589 32),Z2340,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3380,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z3965,Z1002,Z1002⟩,Z1806,Z2483⟩,⟨⟨(R Z472 u90 90),Z3593,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨Z1163,Z4047,Z1163,Z1163⟩,(R u7 Z1967 7),(R Z2698 u120 120)⟩,⟨⟨(R u6 Z644 6),Z3759,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1462,Z4165,Z1462,Z1462⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2820⟩,⟨⟨(R u1 Z811 1),Z3878,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1647 1),Z2362,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3237 u59 59),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z892 u90 90),Z3906,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1710,Z2390⟩,⟨⟨(R u71 Z308 71),Z3437,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1054 u69 69),Z3993,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1850,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z551 u44 44),Z3641,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u26 Z1280 26),Z4111,(R u26 Z1280 26),(R u26 Z1280 26)⟩,Z2011,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3801,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1496 32),Z2257,(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3315 u96 96) u120 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z933 91),Z3928,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1746,Z2420⟩,⟨⟨Z368,Z3489,Z368,Z368⟩,⟨(R u70 Z1097 70),Z4011,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1901 u69 69),Z2607⟩,⟨⟨Z577,Z3672,Z577,Z577⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4129,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,(R Z2062 u120 120),Z2770⟩,⟨⟨(R u71 Z729 71),Z3831,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1549,Z2273,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z188,Z3337,Z188,Z188⟩,⟨Z979,Z3951,Z979,Z979⟩,Z1778,(R Z2459 u64 64)⟩,⟨⟨Z428,Z3521,Z428,Z428⟩,⟨Z1132,Z4031,Z1132,Z1132⟩,(R u70 Z1940 70),Z2676⟩,⟨⟨Z618,Z3722,Z618,Z618⟩,⟨(R (R Z1427 u90 90) u96 96),Z4147,(R (R Z1427 u90 90) u96 96),(R (R Z1427 u90 90) u96 96)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u56 Z2807 56)⟩,⟨⟨Z778,Z3865,Z778,Z778⟩,(R u32 Z1595 32),Z2345,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3386,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1019,Z3969,Z1019,Z1019⟩,(R (R Z1823 u44 44) u52 52),Z2487⟩,⟨⟨Z487,Z3610,Z487,Z487⟩,⟨(R u32 Z1174 32),(R Z4081 u45 45),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1974 7),Z2707⟩,⟨⟨(R u6 Z651 6),Z3763,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1478 u125 125),(R (R Z2195 u44 44) u59 59),Z2832⟩,⟨⟨(R u65 Z830 65),Z3882,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1661 u41 41),Z2367,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3257,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,Z3916,Z899,Z899⟩,Z1722,(R Z2404 u45 45)⟩,⟨⟨(R u71 Z312 71),Z3445,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),(R Z3997 u45 45),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1874 u5 5) u45 45),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z556,Z3651,Z556,Z556⟩,⟨(R (R u26 Z1292 26) u58 58),Z4115,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R u56 Z2019 56),(R u56 Z2756 56)⟩,⟨⟨(R u7 Z700 7),Z3808,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1516,Z2261,(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3319,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z942 91),Z3934,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1752,Z2425⟩,⟨⟨(R u1 Z379 1),Z3500,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1105,Z4015,Z1105,Z1105⟩,(R u6 Z1912 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z583,Z3691,Z583,Z583⟩,⟨(R u32 (R u26 Z1388 26) 32),(R Z4133 u45 45),(R u32 (R u26 Z1388 26) 32),(R u32 (R u26 Z1388 26) 32)⟩,(R u121 (R u105 Z2098 105) 121),Z2785⟩,⟨⟨Z739,Z3837,Z739,Z739⟩,(R u91 Z1572 91),(R u105 Z2309 105),Z3098⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3352,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z990,Z3957,Z990,Z990⟩,Z1789,Z2467⟩,⟨⟨(R u26 Z437 26),Z3563,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u71 Z1146 71),Z4038,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1947 70),Z2683⟩,⟨⟨(R Z627 u69 69),Z3746,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1439,Z4152,Z1439,Z1439⟩,(R u105 Z2145 105),(R u56 Z2811 56)⟩,⟨⟨Z792,Z3870,Z792,Z792⟩,(R u32 Z1604 32),(R Z2352 u45 45),Z3167⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3412,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1028 u5 5),Z3975,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1827,(R u57 Z2497 57)⟩,⟨⟨(R u91 Z506 91),Z3615,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R (R Z1213 u96 96) u120 120),Z4085,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,Z1979,Z2723⟩,⟨⟨(R u70 Z664 70),Z3775,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 (R u26 Z1482 26) 32),(R u105 Z2200 105),Z2846⟩,⟨⟨Z849,Z3886,Z849,Z849⟩,(R u65 Z1679 65),Z2372,(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3227,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u26 Z860 26),Z3899,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1696,Z2379⟩,⟨⟨(R u7 Z287 7),Z3424,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1039,Z3980,Z1039,Z1039⟩,Z1839,(R u57 Z2506 57)⟩,⟨⟨Z522,Z3620,Z522,Z522⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4103,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R u71 Z1997 71),Z2730⟩,⟨⟨(R u70 Z674 70),Z3783,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u26 Z1487 26),Z2214,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z923 u27 27),(R Z3921 u45 45),(R Z923 u27 27),(R Z923 u27 27)⟩,Z1733,Z2412⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3470,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z4002,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1883,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z561,Z3658,Z561,Z561⟩,⟨(R u91 Z1354 91),Z4121,(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z2033,Z2761⟩,⟨⟨(R u71 Z714 71),Z3823,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1533 u90 90) u96 96),Z2266,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3324,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z957,Z3940,Z957,Z957⟩,Z1763,Z2435⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3509,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u7 Z1120 7),(R Z4023 u45 45),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1921 6),Z2630⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3712,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨(R u32 Z1393 32),(R Z4139 u45 45),(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u121 (R u105 Z2107 105) 121),Z2797⟩,⟨⟨(R u32 Z751 32),Z3858,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u91 Z1579 91),(R u105 Z2320 105),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3375,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,(R Z3962 u45 45),Z999,Z999⟩,Z1799,Z2477⟩,⟨⟨Z460,Z3570,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4043,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1958,(R Z2694 u120 120)⟩,⟨⟨(R u6 Z635 6),Z3756,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1454,Z4159,Z1454,Z1454⟩,(R Z2169 u122 122),Z2817⟩,⟨⟨(R u1 Z804 1),Z3875,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R u32 Z1613 32) u64 64),Z2358,(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3234 u59 59) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3903,Z875,Z875⟩,Z1704,Z2387⟩,⟨⟨(R u71 Z301 71),Z3433,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z3988,Z1048,Z1048⟩,Z1847,Z2548⟩,⟨⟨Z530,Z3632,Z530,Z530⟩,⟨(R u26 Z1274 26),Z4107,(R u26 Z1274 26),(R u26 Z1274 26)⟩,(R u71 Z2003 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z682,Z3789,Z682,Z682⟩,(R u32 (R u26 Z1492 26) 32),Z2254,(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3302,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z3925,Z928,Z928⟩,Z1743,Z2416⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3483,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1091 70),Z4006,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1892,(R Z2593 u122 122)⟩,⟨⟨Z574,Z3665,Z574,Z574⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),Z4125,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,Z2048,(R u56 Z2766 56)⟩,⟨⟨(R u71 Z723 71),Z3828,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1538 32),Z2270,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z163,Z3331,Z163,Z163⟩,⟨(R Z975 u52 52),Z3944,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1774,Z2450⟩,⟨⟨Z421,Z3515,Z421,Z421⟩,⟨(R u7 Z1127 7),Z4027,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1926,(R Z2645 u123 123)⟩,⟨⟨Z612,Z3718,Z612,Z612⟩,⟨(R u91 Z1410 91),Z4144,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2135,(R Z2803 u120 120)⟩,⟨⟨Z766,Z3862,Z766,Z766⟩,(R u32 Z1590 32),Z2341,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3382,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z3966,Z1003,Z1003⟩,Z1812,Z2484⟩,⟨⟨Z474,Z3596,Z474,Z474⟩,⟨(R u32 Z1168 32),Z4078,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1968 7),(R Z2699 u120 120)⟩,⟨⟨(R u6 Z647 6),Z3760,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1468,Z4166,Z1468,Z1468⟩,(R (R Z2192 u41 41) u44 44),Z2821⟩,⟨⟨Z814,Z3879,Z814,Z814⟩,(R u1 Z1650 1),Z2363,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3245,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z896 u90 90),Z3911,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1715,Z2392⟩,⟨⟨(R u71 Z309 71),Z3439,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z3994,Z1057,Z1057⟩,Z1851,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z552 u44 44),Z3642,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u26 Z1283 26),Z4112,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R u56 Z2014 56),Z2753⟩,⟨⟨(R u7 Z694 7),Z3803,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1497 32),Z2258,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨Z88,(R (R Z3316 u96 96) u120 120),Z88,Z88⟩,⟨(R u91 Z935 91),Z3929,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1748,Z2421⟩,⟨⟨(R u1 Z370 1),Z3491,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z4012,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1903 u69 69),Z2613⟩,⟨⟨Z578,Z3683,Z578,Z578⟩,⟨Z1375,Z4130,Z1375,Z1375⟩,(R Z2063 u120 120),Z2771⟩,⟨⟨(R u71 Z730 71),Z3832,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1550,(R u105 Z2303 105),Z3095⟩⟩,⟨⟨⟨Z189,Z3339,Z189,Z189⟩,⟨Z981,Z3952,Z981,Z981⟩,Z1780,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u26 Z431 26),Z3522,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u71 Z1139 71),Z4034,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1941 70),Z2677⟩,⟨⟨Z619,Z3724,Z619,Z619⟩,⟨Z1428,Z4148,Z1428,Z1428⟩,(R (R Z2142 u41 41) u58 58),(R u56 Z2808 56)⟩,⟨⟨(R Z786 u96 96),Z3866,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1598 32),Z2346,(R Z3129 u45 45)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3388,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1022,Z3970,Z1022,Z1022⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2490 57)⟩,⟨⟨(R Z495 u27 27),Z3611,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u56 Z1176 56),Z4082,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u7 Z1976 7),Z2713⟩,⟨⟨(R u6 Z653 6),Z3764,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2196 u41 41) u59 59),Z2843⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3883,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u65 Z1670 65),Z2368,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3258 u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z3917,Z902,Z902⟩,Z1725,(R Z2406 u45 45)⟩,⟨⟨(R u71 Z313 71),Z3446,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),(R Z3998 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1876 u5 5) u45 45),Z2579⟩,⟨⟨Z557,Z3652,Z557,Z557⟩,⟨(R (R u26 Z1293 26) u58 58),Z4116,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,Z2022,(R u56 Z2757 56)⟩,⟨⟨(R u7 Z701 7),Z3811,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1517,Z2262,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3320,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z3935,Z947,Z947⟩,Z1754,Z2427⟩,⟨⟨(R u1 Z382 1),Z3501,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1110,Z4018,Z1110,Z1110⟩,(R u6 Z1914 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z586,Z3696,Z586,Z586⟩,⟨(R u26 Z1389 26),(R Z4134 u45 45),(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R u121 (R u105 Z2100 105) 121),Z2786⟩,⟨⟨(R u32 Z742 32),Z3839,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u91 Z1573 91),Z2311,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3353,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z991,Z3958,Z991,Z991⟩,Z1794,Z2469⟩,⟨⟨(R u26 Z440 26),Z3564,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u71 Z1148 71),(R Z4039 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1949 70),Z2687⟩,⟨⟨(R Z628 u69 69),Z3749,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1449,Z4153,Z1449,Z1449⟩,(R u105 Z2148 105),(R u56 Z2812 56)⟩,⟨⟨(R u1 Z795 1),Z3871,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1609 32) u64 64),(R Z2353 u45 45),Z3168⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3413,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z3976,Z1032,Z1032⟩,Z1828,(R u57 Z2499 57)⟩,⟨⟨(R u91 Z510 91),Z3616,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R (R Z1214 u96 96) u120 120),Z4087,(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,(R u71 Z1988 71),Z2724⟩,⟨⟨(R u70 Z667 70),Z3776,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1483 32),Z2203,Z2847⟩,⟨⟨(R u26 Z850 26),Z3895,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u105 (R u65 Z1681 65) 105),Z2374,(R Z3210 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3231,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z863 26),Z3900,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1698,Z2380⟩,⟨⟨(R u7 Z295 7),Z3425,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z3981,Z1041,Z1041⟩,Z1841,Z2511⟩,⟨⟨Z527,Z3623,Z527,Z527⟩,⟨(R u57 Z1234 57),(R Z4104 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1999 71),Z2736⟩,⟨⟨(R u70 Z676 70),Z3784,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1488 26),(R Z2221 u123 123),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3291,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z924 u27 27),(R Z3922 u45 45),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1736,Z2413⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3471,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z4003,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1884,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z562,Z3660,Z562,Z562⟩,⟨(R u91 Z1356 91),Z4122,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2038,Z2762⟩,⟨⟨(R u71 Z717 71),Z3825,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,Z2267,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z141,Z3325,Z141,Z141⟩,⟨Z972,Z3941,Z972,Z972⟩,Z1768,Z2437⟩,⟨⟨(R u65 Z405 65),Z3510,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z4024,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1923 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z607,Z3713,Z607,Z607⟩,⟨(R u32 Z1394 32),Z4140,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u121 (R u105 Z2109 105) 121),(R Z2800 u120 120)⟩,⟨⟨(R u32 Z755 32),Z3859,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1584 u96 96),(R Z2326 u125 125),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3376,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z3963,Z1000,Z1000⟩,Z1800,Z2478⟩,⟨⟨(R Z468 u90 90),Z3589,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u71 Z1156 71),Z4045,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1962 7),(R Z2695 u120 120)⟩,⟨⟨(R u6 Z638 6),Z3757,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1456,Z4160,Z1456,Z1456⟩,Z2170,Z2818⟩,⟨⟨(R u1 Z806 1),Z3876,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1640,Z2359,(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3235 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3904,Z878,Z878⟩,Z1705,Z2388⟩,⟨⟨(R u71 Z302 71),Z3434,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z3991,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1848,Z2551⟩,⟨⟨Z532,Z3633,Z532,Z532⟩,⟨(R u26 Z1275 26),Z4108,(R u26 Z1275 26),(R u26 Z1275 26)⟩,(R u71 Z2004 71),(R Z2750 u125 125)⟩,⟨⟨Z686,Z3791,Z686,Z686⟩,(R u32 (R u26 Z1493 26) 32),Z2255,(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3312 u96 96) u120 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z929 91),Z3926,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1744,Z2418⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3486,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1093 70),Z4009,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1895,Z2594⟩,⟨⟨Z575,Z3668,Z575,Z575⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),Z4126,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,(R Z2060 u120 120),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z726 71),Z3829,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1543 32),Z2271,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z164,Z3333,Z164,Z164⟩,⟨(R Z976 u52 52),Z3945,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1775,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u26 Z424 26),Z3517,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1129 7),Z4029,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1935 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z613,Z3719,Z613,Z613⟩,⟨(R u91 Z1411 91),Z4145,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z2805 u120 120)⟩,⟨⟨Z769,Z3863,Z769,Z769⟩,(R u32 Z1592 32),Z2342,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3384,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z3967,Z1004,Z1004⟩,(R (R Z1820 u44 44) u52 52),Z2485⟩,⟨⟨Z478,Z3606,Z478,Z478⟩,⟨(R u56 Z1170 56),Z4079,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u7 Z1971 7),Z2700⟩,⟨⟨(R u6 Z648 6),Z3761,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4167,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2823⟩,⟨⟨(R u65 Z821 65),Z3880,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1653 1),Z2365,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3246,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z897 u90 90),Z3912,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1716,Z2399⟩,⟨⟨(R u71 Z310 71),Z3441,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1060 6),Z3995,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1852,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z553 u44 44),Z3644,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u26 Z1286 26),Z4113,(R u26 Z1286 26),(R u26 Z1286 26)⟩,Z2016,(R u56 Z2754 56)⟩,⟨⟨(R u7 Z695 7),Z3805,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u26 Z1499 26),Z2259,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3317,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z3930,Z937,Z937⟩,Z1749,Z2422⟩,⟨⟨(R u1 Z373 1),Z3495,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z4013,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1905,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z579,Z3689,Z579,Z579⟩,⟨(R u32 (R u26 Z1386 26) 32),Z4131,(R u32 (R u26 Z1386 26) 32),(R u32 (R u26 Z1386 26) 32)⟩,(R u121 (R u105 Z2093 105) 121),Z2778⟩,⟨⟨(R u71 Z732 71),Z3833,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1560 u27 27),Z2304,Z3096⟩⟩,⟨⟨⟨Z190,Z3341,Z190,Z190⟩,⟨Z986,Z3955,Z986,Z986⟩,Z1784,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u26 Z433 26),Z3524,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u71 Z1142 71),Z4036,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1944 70),Z2681⟩,⟨⟨Z622,Z3742,Z622,Z622⟩,⟨Z1429,Z4150,Z1429,Z1429⟩,(R (R Z2143 u44 44) u58 58),(R u56 Z2809 56)⟩,⟨⟨(R Z789 u96 96),Z3867,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1599 32),Z2348,Z3158⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3390,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1025 u5 5),Z3973,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2493 57)⟩,⟨⟨(R Z500 u27 27),Z3613,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u56 (R u32 Z1178 32) 56),Z4083,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,(R u7 Z1977 7),Z2721⟩,⟨⟨Z656,Z3769,Z656,Z656⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2197 105),Z2844⟩,⟨⟨Z845,Z3884,Z845,Z845⟩,(R u65 Z1673 65),Z2369,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3259 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z3918,Z905,Z905⟩,Z1727,Z2409⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3456,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),Z3999,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1878 u5 5) u45 45),Z2580⟩,⟨⟨Z558,Z3653,Z558,Z558⟩,⟨(R (R u26 Z1294 26) u58 58),Z4117,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,(R u56 Z2023 56),Z2758⟩,⟨⟨(R u7 Z703 7),Z3816,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1528 u90 90) u96 96),Z2263,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3321,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z3936,Z951,Z951⟩,Z1757,Z2430⟩,⟨⟨(R Z391 u41 41),Z3505,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1113 7),Z4020,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1915 6),(R Z2620 u59 59)⟩,⟨⟨Z592,Z3707,Z592,Z592⟩,⟨(R u26 Z1390 26),(R Z4135 u45 45),(R u26 Z1390 26),(R u26 Z1390 26)⟩,(R u121 (R u105 Z2102 105) 121),Z2787⟩,⟨⟨(R u32 Z745 32),Z3840,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1575,(R u105 Z2313 105),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3359,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z992,Z3959,Z992,Z992⟩,Z1795,Z2471⟩,⟨⟨Z443,Z3566,Z443,Z443⟩,⟨(R u71 Z1150 71),Z4040,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1950 70),Z2688⟩,⟨⟨(R Z631 u69 69),Z3750,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1450,Z4155,Z1450,Z1450⟩,(R u105 Z2150 105),(R u56 Z2813 56)⟩,⟨⟨(R u1 Z798 1),Z3872,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 Z1610 32) u64 64),(R Z2354 u45 45),Z3178⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3415,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1034,Z3977,Z1034,Z1034⟩,Z1833,(R u57 Z2502 57)⟩,⟨⟨(R u91 Z512 91),Z3617,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R (R Z1215 u96 96) u120 120),Z4088,(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,(R u71 Z1991 71),Z2725⟩,⟨⟨(R u70 Z668 70),Z3778,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1484 32),(R u105 Z2207 105),Z2849⟩,⟨⟨(R u26 Z854 26),Z3896,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u105 (R u65 Z1684 65) 105),Z2376,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3232 u59 59) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3901,Z868,Z868⟩,Z1699,Z2381⟩,⟨⟨(R u7 Z297 7),Z3427,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1043,Z3982,Z1043,Z1043⟩,Z1842,Z2541⟩,⟨⟨Z528,Z3625,Z528,Z528⟩,⟨(R u57 Z1235 57),Z4105,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z2000 71),Z2742⟩,⟨⟨(R u70 Z677 70),Z3786,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1490,Z2250,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3293,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z3923,Z925,Z925⟩,Z1741,Z2414⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3472,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1086 70),Z4004,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1886,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z563,Z3661,Z563,Z563⟩,⟨(R u91 Z1365 91),(R Z4123 u45 45),(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2039,(R u56 Z2764 56)⟩,⟨⟨(R u71 Z720 71),Z3826,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1536 32),Z2268,Z3052⟩⟩,⟨⟨⟨Z161,Z3327,Z161,Z161⟩,⟨(R Z973 u52 52),Z3942,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1769,Z2439⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3512,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u7 Z1124 7),Z4025,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1924 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z609,Z3715,Z609,Z609⟩,⟨Z1395,Z4141,Z1395,Z1395⟩,(R u105 Z2112 105),(R Z2801 u120 120)⟩,⟨⟨(R u32 Z758 32),Z3860,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1588 32),Z2329,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3378,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z3964,Z1001,Z1001⟩,Z1803,Z2482⟩,⟨⟨(R Z471 u90 90),Z3591,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨Z1158,Z4046,Z1158,Z1158⟩,(R u7 Z1965 7),(R Z2696 u120 120)⟩,⟨⟨(R u6 Z642 6),Z3758,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1457,Z4161,Z1457,Z1457⟩,Z2188,Z2819⟩,⟨⟨(R u1 Z809 1),Z3877,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1644 1),Z2361,(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3236 u59 59) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3905,Z884,Z884⟩,Z1707,Z2389⟩,⟨⟨(R u71 Z303 71),Z3436,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z3992,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1849,Z2560⟩,⟨⟨(R Z550 u44 44),Z3635,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u26 Z1277 26),Z4110,(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z2005,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z688 7),Z3792,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 (R u26 Z1494 26) 32),Z2256,(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3314 u96 96) u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z3927,Z931,Z931⟩,Z1745,Z2419⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3488,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1095 70),Z4010,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1900 u69 69),Z2606⟩,⟨⟨Z576,Z3670,Z576,Z576⟩,⟨(R (R u91 Z1373 91) u123 123),Z4127,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R Z2061 u120 120),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z727 71),Z3830,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1544 32),Z2272,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z187,Z3335,Z187,Z187⟩,⟨(R Z977 u52 52),Z3946,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1777,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z425,Z3519,Z425,Z425⟩,⟨(R u7 Z1130 7),Z4030,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1938 70),Z2675⟩,⟨⟨Z616,Z3721,Z616,Z616⟩,⟨Z1421,Z4146,Z1421,Z1421⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2806⟩,⟨⟨Z772,Z3864,Z772,Z772⟩,(R u32 Z1593 32),Z2343,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3385,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1013,Z3968,Z1013,Z1013⟩,(R Z1821 u44 44),Z2486⟩,⟨⟨Z481,Z3609,Z481,Z481⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4080,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,(R u7 Z1973 7),Z2704⟩,⟨⟨(R u6 Z650 6),Z3762,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2824⟩,⟨⟨(R u65 Z824 65),Z3881,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1656 1),Z2366,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3247,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3915,Z898,Z898⟩,Z1721,Z2401⟩,⟨⟨(R u71 Z311 71),Z3443,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1063 6),Z3996,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1853,(R Z2566 u58 58)⟩,⟨⟨Z554,Z3645,Z554,Z554⟩,⟨(R (R u26 Z1291 26) u58 58),(R Z4114 u45 45),(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,(R u56 Z2017 56),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z697 7),Z3806,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1500 26),Z2260,(R u56 (R Z2882 u52 52) 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3318,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z939 91),Z3933,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1751,Z2424⟩,⟨⟨(R u1 Z376 1),Z3498,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1103 70),Z4014,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1909 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z580,Z3690,Z580,Z580⟩,⟨(R u32 (R u26 Z1387 26) 32),(R Z4132 u45 45),(R u32 (R u26 Z1387 26) 32),(R u32 (R u26 Z1387 26) 32)⟩,(R u121 (R u105 Z2096 105) 121),Z2784⟩,⟨⟨Z735,Z3835,Z735,Z735⟩,(R u91 Z1571 91),(R u105 Z2307 105),Z3097⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3351,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z987,Z3956,Z987,Z987⟩,Z1786,Z2464⟩,⟨⟨Z434,Z3539,Z434,Z434⟩,⟨(R u71 Z1144 71),Z4037,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1946 70),Z2682⟩,⟨⟨Z625,Z3743,Z625,Z625⟩,⟨Z1433,Z4151,Z1433,Z1433⟩,(R u105 Z2144 105),(R u56 Z2810 56)⟩,⟨⟨(R Z790 u96 96),Z3868,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1601 32),(R Z2351 u45 45),Z3166⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3410,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z3974,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1826,(R u57 Z2496 57)⟩,⟨⟨(R u91 Z503 91),Z3614,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u56 (R u32 Z1181 32) 56),Z4084,(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,(R u7 Z1978 7),Z2722⟩,⟨⟨(R u70 Z661 70),Z3773,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,(R u105 Z2198 105),Z2845⟩,⟨⟨(R u26 Z847 26),Z3885,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u105 (R u65 Z1675 65) 105),Z2371,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3260 u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z3919,Z911,Z911⟩,Z1730,Z2410⟩,⟨⟨Z315,Z3458,Z315,Z315⟩,⟨(R u6 Z1073 6),Z4000,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1880,Z2583⟩,⟨⟨Z559,Z3654,Z559,Z559⟩,⟨(R (R u26 Z1295 26) u58 58),Z4118,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,(R u56 Z2025 56),Z2759⟩,⟨⟨(R u7 Z704 7),Z3817,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1529 u90 90) u96 96),Z2264,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3322,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z3937,Z952,Z952⟩,Z1758,Z2433⟩,⟨⟨(R u65 Z396 65),Z3506,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),Z4021,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1918 6),Z2626⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3708,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u26 Z1391 26),(R Z4137 u45 45),(R u26 Z1391 26),(R u26 Z1391 26)⟩,(R u121 (R u105 Z2104 105) 121),Z2788⟩,⟨⟨Z746,Z3841,Z746,Z746⟩,Z1576,(R u105 Z2315 105),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3372,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z993,Z3960,Z993,Z993⟩,Z1796,Z2473⟩,⟨⟨Z448,Z3568,Z448,Z448⟩,⟨(R u71 Z1152 71),Z4041,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1951 70),Z2689⟩,⟨⟨(R Z632 u69 69),Z3752,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1451,Z4156,Z1451,Z1451⟩,(R u105 Z2152 105),(R u56 Z2814 56)⟩,⟨⟨(R u1 Z800 1),Z3873,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R u32 Z1611 32) u64 64),Z2356,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3417,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1035,Z3978,Z1035,Z1035⟩,Z1836,(R u57 Z2503 57)⟩,⟨⟨(R u91 Z516 91),Z3618,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4089,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R u71 Z1993 71),Z2726⟩,⟨⟨(R u70 Z670 70),Z3780,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1485 32),(R u105 Z2209 105),Z2850⟩,⟨⟨(R u26 Z856 26),Z3897,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1693,Z2377,Z3225⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314718 ok2314718)
