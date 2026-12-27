import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (lf 4228243499) (lf 13758980293) (lf 1117020816129425576)) (node (node (lf 954862087519273109) (lf 119859250413626) (lf 954862087519273109) (lf 954862087519273109)) (lf 2039993) (lf 120960574849172) (lf 2089195)) (node (node (lf 14832345243) (lf 139653412798566) (lf 14832345243) (lf 14832345243)) (lf 17248542909) (lf 68725718556749) (lf 3391763)) (node (lf 125906229436579) (lf 56630687948871) (lf 141302345490649) (lf 3408201))) (node (node (node (lf 368669) (lf 3408255) (lf 368669) (lf 368669)) (lf 167129056133164) (lf 100949364644900102929465414) (lf 7181475917)) (node (node (lf 18143619768341) (lf 1638472) (lf 18143619768341) (lf 18143619768341)) (lf 34638710399003) (lf 119311441764553) (lf 1720444884026638398)) (node (lf 6375858207) (lf 1153024871049330848) (lf 139103053717661) (lf 3178785)) (node (lf 127004935774371) (lf 1035945575865442498) (lf 9445746396616225063072) (lf 3473749))) (node (node (node (lf 1812111379) (lf 136349643374616) (lf 1812111379) (lf 1812111379)) (lf 11363464596172608782372) (lf 1513262256791076940) (lf 131407411994831)) (node (node (lf 119307817394325) (lf 125358687682646) (lf 119307817394325) (lf 119307817394325)) (lf 68723570810909) (lf 123709622395033) (lf 17249050849)) (node (lf 10805829785) (lf 42336097181763) (lf 69825364451359) (lf 3309867)) (node (lf 10920724719606218129416) (lf 7969930299079227113608) (lf 128108474179749) (lf 3375457))) (node (node (node (lf 46731190542357) (lf 102266661453876) (lf 46731190542357) (lf 46731190542357)) (lf 12349390998) (lf 102157552558725185994768402) (lf 25233924152)) (node (node (lf 120407060603027) (lf 126458870415456) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971869) (lf 14967070923) (lf 3383707)) (node (lf 11476967587) (lf 125908377182403) (lf 140202699579551) (lf 3522875)) (node (lf 1053937981860438178) (lf 129207314784459) (lf 131407143297191) (lf 3391851)))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 14832738501) (lf 1925227)) (node (node (lf 1252017190694215698) (lf 128655343566906) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12416622761) (lf 1540282755446358038) (lf 1925307)) (node (node (lf 12684861589) (lf 139653681234026) (lf 12684861589) (lf 12684861589)) (lf 12685025441) (lf 123709890977997) (lf 3277077)) (node (lf 125906229502117) (lf 118210990497987) (lf 123709890961617) (lf 3244363))) (node (node (node (lf 1679517) (lf 3539327) (lf 1679517) (lf 1679517)) (lf 3959857203) (lf 16040730831) (lf 8389435469)) (node (node (lf 31338296188949) (lf 117661971955796) (lf 31338296188949) (lf 31338296188949)) (lf 11584834534455804051498) (lf 136904298930391) (lf 17249067199)) (node (lf 14966595743) (lf 5570601027) (lf 53332690034775) (lf 3391779)) (node (lf 11745419427) (lf 1477224663142154308) (lf 6778806307) (lf 3408215))) (node (node (node (lf 5570224147) (lf 109962437656616) (lf 5570224147) (lf 5570224147)) (lf 101716973625493) (lf 114912791199944) (lf 1144045712696983758)) (node (node (lf 7969822190145161576596) (lf 136353804124246) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685107373) (lf 9150562459341049888920) (lf 3187075)) (node (lf 15100813469) (lf 55531042021443) (lf 123710025195735) (lf 3375413)) (node (lf 128105521160359) (lf 8560262142083443753096) (lf 15369535652) (lf 3514795))) (node (node (node (lf 10182981046451145187346) (lf 119858847760436) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 31339638497305) (lf 51132995510293) (lf 141303956185273)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 69823216705567) (lf 53332555817037) (lf 3178765)) (node (lf 29139809902627) (lf 125908377247941) (lf 9371954918371161129118) (lf 3309887)) (node (lf 368683) (lf 1053962173398221003) (lf 130857387475110) (lf 3162479)))) (node (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 5436465223) (lf 7181459499)) (node (node (lf 10671562903) (lf 139650460008506) (lf 10671562903) (lf 10671562903)) (lf 136901614280873) (lf 119311441649815) (lf 8389369917)) (node (node (lf 2214846491) (lf 138555109113976) (lf 2214846491) (lf 2214846491)) (lf 17248493745) (lf 139103053766869) (lf 3277079)) (node (lf 25841275035683) (lf 127008023060679) (lf 123709890896033) (lf 3211601))) (node (node (node (lf 647199) (lf 116558433779736) (lf 647199) (lf 647199)) (lf 3959840787) (lf 14966972615) (lf 1957999)) (node (node (lf 10330428900450345598984) (lf 126458065109076) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 855787295844155546) (lf 136903762043033) (lf 1153061708313116862)) (node (lf 14966579351) (lf 6644359235) (lf 53332690001999) (lf 3227943)) (node (lf 1035923583082487970) (lf 1477224663142137864) (lf 7181459523) (lf 3359067))) (node (node (node (lf 10403094675) (lf 123156577386536) (lf 10403094675) (lf 10403094675)) (lf 101167217803412) (lf 6107603027) (lf 1144045712428351662)) (node (node (lf 1269787) (lf 125358956118106) (lf 1269787) (lf 1269787)) (lf 103916399665309) (lf 51133398278171) (lf 3260675)) (node (lf 2885984291) (lf 11953868503918762827842) (lf 123710025162959) (lf 3506485)) (node (lf 8560118005452542083208) (lf 12175256455500821782594) (lf 61029808365607) (lf 3375461))) (node (node (node (lf 99516339626131) (lf 128654940913716) (lf 99516339626131) (lf 99516339626131)) (lf 1405154423310975000) (lf 12544200348022960848916) (lf 140754200232120)) (node (node (lf 2214830101) (lf 1867876) (lf 2214830101) (lf 2214830101)) (lf 17114325179) (lf 68725718605909) (lf 3293453)) (node (lf 55528894308389) (lf 1630279) (lf 53332555735073) (lf 3178821)) (node (lf 11879686315) (lf 630859) (lf 136904835915977) (lf 3359091)))) (node (node (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 7449731147) (lf 58830516477995)) (node (node (lf 14429642899) (lf 123158724870216) (lf 14429642899) (lf 14429642899)) (lf 16711622809) (lf 118761685827734) (lf 69826438225983)) (node (lf 2080595991) (lf 1153025970829459632) (lf 123709890928797) (lf 3162395)) (node (lf 1324083581899038754) (lf 127008023109831) (lf 9445746397716005191888) (lf 3277139))) (node (node (node (lf 1695919) (lf 125354526933016) (lf 1695919) (lf 1695919)) (lf 33538661834773) (lf 1712209) (lf 69826438324271)) (node (node (lf 119307280507029) (lf 138552693194836) (lf 119307280507029) (lf 119307280507029)) (lf 68723570860085) (lf 136903762026697) (lf 17249067257)) (node (lf 53328528793625) (lf 13624713411) (lf 69825498701855) (lf 3424553)) (node (lf 89462576903014139050622984) (lf 128107132035269) (lf 6778806341) (lf 3277149))) (node (node (node (lf 29138736029715) (lf 1376296) (lf 29138736029715) (lf 29138736029715)) (lf 12416508055) (lf 5839151171) (lf 203416228479026)) (node (node (lf 10404224882845128286226) (lf 136354072559706) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16980091061) (lf 12765561280206010400794) (lf 3449251)) (node (lf 6644097059) (lf 117111478853827) (lf 140202833862815) (lf 3359035)) (node (lf 58827831861283) (lf 120410416455883) (lf 1612349146650951718) (lf 3359079))) (node (node (node (lf 117110136316053) (lf 139650057355316) (lf 117110136316053) (lf 117110136316053)) (lf 12416622745) (lf 121510330671253) (lf 2089213)) (node (node (lf 6241624093) (lf 128658296356966) (lf 6241624093) (lf 6241624093)) (lf 12819325087) (lf 68725987057749) (lf 3244303)) (node (lf 95119098552483) (lf 47834058006599) (lf 1585320401457250336) (lf 3162439)) (node (lf 12684992677) (lf 6241755205) (lf 136904835899561) (lf 3506547))))) (node (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (lf 7449468971) (lf 14832738507) (lf 1049465172316979368)) (node (node (lf 1237015) (lf 123157785346106) (lf 1237015) (lf 1237015)) (lf 12416524441) (lf 1761367) (lf 2089179)) (node (node (lf 10805813397) (lf 1917034) (lf 10805813397) (lf 10805813397)) (lf 12819308705) (lf 68725718556701) (lf 3490067)) (node (lf 99517413531813) (lf 12027736546106405347394) (lf 123710025179297) (lf 3424585))) (node (node (node (lf 630813) (lf 3441023) (lf 630813) (lf 630813)) (lf 11879702697) (lf 14027448523) (lf 7181475885)) (node (node (lf 18143619768329) (lf 136352864600136) (lf 18143619768329) (lf 18143619768329)) (lf 33539064487963) (lf 136903762043093) (lf 1720444884026638398)) (node (lf 10805829787) (lf 1597507) (lf 9298167940976811278492) (lf 3211553)) (node (lf 11745435815) (lf 1646665) (lf 6913040483) (lf 3490133))) (node (node (node (lf 3422724115) (lf 138548666662936) (lf 3422724115) (lf 3422724115)) (lf 11363464596172608782356) (lf 114912858317001) (lf 131407411994799)) (node (node (lf 119309428007061) (lf 126458199326806) (lf 119309428007061) (lf 119309428007061)) (lf 11658617006051033448476) (lf 136904298930329) (lf 17249018081)) (node (lf 123705863954585) (lf 46734143692867) (lf 69825364418639) (lf 3178801)) (node (lf 97318121824421) (lf 8560226109437932765320) (lf 15571132612) (lf 3408225))) (node (node (node (lf 46732801155093) (lf 109963242962996) (lf 46732801155093) (lf 46732801155093)) (lf 104465954029718) (lf 1744981) (lf 25233924152)) (node (node (lf 120407194820755) (lf 128657893703776) (lf 120407194820755) (lf 120407194820755)) (lf 9298010295745849426076) (lf 999920078253801626) (lf 3178761)) (node (lf 11476983971) (lf 117111747322053) (lf 9371954918371161194702) (lf 3277117)) (node (lf 1053944579064430763) (lf 120410416439491) (lf 130857454854342) (lf 3244397)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 990906280989769924) (lf 7449960523)) (node (node (lf 1252047977422446610) (lf 1523770) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 12416622745) (lf 1540278906820018198) (lf 1794235)) (node (node (lf 14832345237) (lf 2031736) (lf 14832345237) (lf 14832345237)) (lf 17248526513) (lf 139103322218715) (lf 3162391)) (node (lf 1026915284316102818) (lf 127007083520195) (lf 141302345474265) (lf 3260747))) (node (node (node (lf 1679533) (lf 92369177608216) (lf 1679533) (lf 1679533)) (lf 3557187619) (lf 13893198023) (lf 8389435437)) (node (node (lf 10330320810210796666888) (lf 119860995244116) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11584834534455804051482) (lf 123709622509721) (lf 17114718431)) (node (lf 10671579287) (lf 6644342851) (lf 53332690034767) (lf 3457315)) (node (lf 127005338427555) (lf 12101424440460528091144) (lf 7181492323) (lf 3424599))) (node (node (node (lf 5570256915) (lf 116559507521576) (lf 5570256915) (lf 5570256915)) (lf 103915996881045) (lf 123159329751244) (lf 1144045712696983726)) (node (node (lf 7969822186296669536392) (lf 138552827412566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685107357) (lf 9150593986187843141784) (lf 3195139)) (node (lf 15100813465) (lf 46734412161093) (lf 123710025195727) (lf 3391797)) (node (lf 128104447402121) (lf 58829979623499) (lf 127558718357668) (lf 3195235))) (node (node (node (lf 10182981059645553156114) (lf 123157382692916) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 66524279119913) (lf 1531274456545771588) (lf 136904835801273)) (node (node (lf 2214830107) (lf 139653010145376) (lf 2214830107) (lf 2214830107)) (lf 1432179320012783646) (lf 68725987057755) (lf 3195149)) (node (lf 55528088969251) (lf 954875284611965122) (lf 9371954918370892693662) (lf 3350935)) (node (lf 401453) (lf 1679437) (lf 136904835916005) (lf 3285391)))) (node (node (node (node (lf 40134926082057) (lf 3391869) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 6376005711) (lf 7181262891)) (node (node (lf 118208171548823) (lf 116561655005256) (lf 118208171548823) (lf 118208171548823)) (lf 136901614280857) (lf 122609976533143) (lf 208915598639164)) (node (node (lf 2214846487) (lf 139654620758136) (lf 2214846487) (lf 2214846487)) (lf 17248493729) (lf 121510733455517) (lf 3424537)) (node (lf 56627600613411) (lf 118211393151171) (lf 141302345474209) (lf 3342673))) (node (node (node (lf 148439304618014) (lf 117657945423896) (lf 148439304618014) (lf 148439304618014)) (lf 1482805) (lf 16040714439) (lf 69826438324327)) (node (node (lf 10330428900450345582600) (lf 128657088397396) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1548349) (lf 123709622493385) (lf 141304359002361)) (node (lf 14966841503) (lf 6644392003) (lf 69825498701911) (lf 3309863)) (node (lf 1384489) (lf 119310502125765) (lf 7181459491) (lf 3391835))) (node (node (node (lf 10403111059) (lf 125355600674856) (lf 10403111059) (lf 10403111059)) (lf 103366241058964) (lf 5704933443) (lf 811091)) (node (node (lf 50031738724379) (lf 126458467762266) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021045) (lf 12765570287955625001034) (lf 3326211)) (node (lf 6644080675) (lf 11953940561512800755778) (lf 140202833862871) (lf 3522869)) (node (lf 8560118009301034123400) (lf 12175328513094859710530) (lf 1612349146651181126) (lf 3391845))) (node (node (node (lf 117110136283283) (lf 1474612) (lf 117110136283283) (lf 117110136283283)) (lf 1405189058262794264) (lf 1531274456545656852) (lf 136904768684216)) (node (node (lf 4093911069) (lf 136354743648356) (lf 4093911069) (lf 4093911069)) (lf 1564847) (lf 51133398294557) (lf 3326221)) (node (lf 55528894341157) (lf 43435608825923) (lf 1585320401457348688) (lf 3195205)) (node (lf 11611234469) (lf 5436448837) (lf 136904835915945) (lf 3391859)))) (node (node (node (node (lf 11275534473) (lf 3539325) (lf 11275534473) (lf 11275534473)) (lf 16040452263) (lf 6375989319) (lf 13355938164155175485482)) (node (node (lf 14429708439) (lf 125357748158536) (lf 14429708439) (lf 14429708439)) (lf 136901614182553) (lf 999917878962077846) (lf 210015244632158)) (node (lf 4228112411) (lf 1153025970829459616) (lf 139103322218701) (lf 3195163)) (node (lf 1324114368627277863) (lf 963883583378350274) (lf 8302034753247350751392) (lf 3375445))) (node (node (node (lf 13825851550) (lf 126454038577176) (lf 13825851550) (lf 13825851550)) (lf 29140480991253) (lf 53331750412361) (lf 69826438291535)) (node (node (lf 88520954929289) (lf 139652204838996) (lf 88520954929289) (lf 88520954929289)) (lf 68723570860077) (lf 119311307448473) (lf 17249067233)) (node (lf 53328528777241) (lf 13624729795) (lf 69825364451415) (lf 3457321)) (node (lf 10920724719606218145828) (lf 128107668906181) (lf 6778806309) (lf 3342685))) (node (node (node (lf 46730922074131) (lf 136350717116456) (lf 46730922074131) (lf 46730922074131)) (lf 12819161239) (lf 5839151123) (lf 2039929)) (node (node (lf 10404368998033204142098) (lf 138553095848026) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16980091053) (lf 12765570287405265141786) (lf 3482023)) (node (lf 6644129827) (lf 125907571876035) (lf 122610245099727) (lf 3391803)) (node (lf 10994736874783114616866) (lf 129206509478091) (lf 13208364209366475784230) (lf 3408231))) (node (node (node (lf 117110136348821) (lf 109963645616186) (lf 117110136348821) (lf 117110136348821)) (lf 16711622837) (lf 120960776315076) (lf 2072811)) (node (node (lf 10805813403) (lf 1884262) (lf 10805813403) (lf 10805813403)) (lf 17114325167) (lf 53332555767837) (lf 3260687)) (node (lf 99517145063587) (lf 56630151028807) (lf 1585320401323032608) (lf 3227975)) (node (lf 846773498580123812) (lf 630853) (lf 128108474212521) (lf 3539315))))) (node (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (lf 4228243495) (lf 14027432133) (lf 1117020816129196200)) (node (node (lf 47830433718291) (lf 125356808634426) (lf 47830433718291) (lf 47830433718291)) (lf 16711622825) (lf 52232641372183) (lf 2089147)) (node (node (lf 12684894365) (lf 136355146301546) (lf 12684894365) (lf 12684894365)) (lf 17248542881) (lf 105180088500219139439820828) (lf 3195157)) (node (lf 125905692598437) (lf 12027736550504854511682) (lf 141302345490641) (lf 3457353))) (node (node (node (lf 147339658756124) (lf 3473791) (lf 147339658756124) (lf 147339658756124)) (lf 11879686313) (lf 14027448519) (lf 8389484621)) (node (node (lf 31338296188951) (lf 138551887888456) (lf 31338296188951) (lf 31338296188951)) (lf 34638576115755) (lf 119311441764505) (lf 17249067247)) (node (lf 10805829783) (lf 4765294659) (lf 9298167940976408625308) (lf 3277089)) (node (lf 127005338443943) (lf 44535120453701) (lf 7181475939) (lf 3539285))) (node (node (node (lf 5570207763) (lf 139648178307096) (lf 5570207763) (lf 5570207763)) (lf 11363446580124630417428) (lf 123709085573321) (lf 140203773452495)) (node (node (lf 119309428072601) (lf 128657222615126) (lf 119309428072601) (lf 119309428072601)) (lf 11658900734477227884572) (lf 136903761928345) (lf 1157564759124410592)) (node (lf 15100813471) (lf 55530236715075) (lf 69825364418591) (lf 3211569)) (node (lf 128104447402149) (lf 8560262138234951729288) (lf 15571132580) (lf 3440993))) (node (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (lf 12752044182) (lf 51132995624981) (lf 25233924152)) (node (node (lf 837756402579759250) (lf 1835104) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564735) (lf 1810525) (lf 3227913)) (node (lf 93469629776035) (lf 125907840344261) (lf 8265145767599913156766) (lf 3162431)) (node (lf 1053944579064422562) (lf 129206509461699) (lf 130857454854310) (lf 3309933)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 1695823) (lf 7449960491)) (node (node (lf 87421443301523) (lf 136351925076026) (lf 87421443301523) (lf 87421443301523)) (lf 16711622837) (lf 1540282755446259734) (lf 1144052859522465978)) (node (node (lf 14832607389) (lf 2064508) (lf 14832607389) (lf 14832607389)) (lf 17248526497) (lf 123709890977949) (lf 3211543)) (node (lf 1026919682631049378) (lf 118211393167559) (lf 123709890961569) (lf 3342667))) (node (node (node (lf 13691617436) (lf 98966247473176) (lf 13691617436) (lf 13691617436)) (lf 3557187603) (lf 14966972619) (lf 1639368545190641708)) (node (node (lf 10330428900450345598996) (lf 123159530176596) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11584825526706189451290) (lf 136903762043081) (lf 17114718399)) (node (lf 12819095707) (lf 5033746499) (lf 69825498701915) (lf 3227941)) (node (lf 15503515811) (lf 1477220814650114056) (lf 6913024067) (lf 3473751))) (node (node (node (lf 82814444134824463330082835) (lf 117659019165736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103366442524836) (lf 123159329734856) (lf 1076488969238724782)) (node (node (lf 7969822190145161576584) (lf 139652339056726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980091067) (lf 9150593986187708924056) (lf 3219847)) (node (lf 1008894837821505688) (lf 55531042054213) (lf 140202833862875) (lf 3424565)) (node (lf 128104984289445) (lf 58829979639883) (lf 1892455) (lf 3228003))) (node (node (node (lf 99516071190675) (lf 125356405981236) (lf 99516071190675) (lf 99516071190675)) (lf 66524279119897) (lf 1531274456545771540) (lf 140754200363224)) (node (node (lf 1946378261) (lf 126459138850916) (lf 1946378261) (lf 1946378261)) (lf 1432213954964602910) (lf 53332555816989) (lf 3244301)) (node (lf 55528894275619) (lf 1026937276964839618) (lf 1843297) (lf 3547567)) (node (lf 368677) (lf 5436448843) (lf 128108608659657) (lf 3309935)))) (node (node (node (node (lf 145138219417609) (lf 3416479) (lf 145138219417609) (lf 145138219417609)) (lf 12819226795) (lf 7449747535) (lf 61030076801099)) (node (node (lf 14429659287) (lf 117661166649416) (lf 14429659287) (lf 14429659287)) (lf 12416524441) (lf 122060287959238) (lf 140754468700348)) (node (node (lf 4228128799) (lf 139654889193596) (lf 4228128799) (lf 4228128799)) (lf 17248428193) (lf 123709890928845) (lf 3490073)) (node (lf 56628003282983) (lf 127007486173379) (lf 141302345441489) (lf 3162451))) (node (node (node (lf 1433759) (lf 119856968712216) (lf 1433759) (lf 1433759)) (lf 33538930286643) (lf 16040845519) (lf 61030076833839)) (node (node (lf 88520954929301) (lf 1736788) (lf 88520954929301) (lf 88520954929301)) (lf 33539064504365) (lf 136904298930389) (lf 17249067261)) (node (lf 8191210140627843104918) (lf 97322144410151951708749891) (lf 53332690001951) (lf 3375401)) (node (lf 31338833174565) (lf 128106595147973) (lf 106993846205060452603936802) (lf 3440987))) (node (node (node (lf 84672462880915) (lf 126455112319016) (lf 84672462880915) (lf 84672462880915)) (lf 846777897163456660) (lf 5704933395) (lf 811059)) (node (node (lf 50031738740763) (lf 128657491050586) (lf 50031738740763) (lf 50031738740763)) (lf 12685058221) (lf 12765570287955625000986) (lf 3350935)) (node (lf 2886000675) (lf 11953940565911115702338) (lf 123710025162911) (lf 3178809)) (node (lf 8560118009301034107016) (lf 12175328519692063703115) (lf 1612349146651181094) (lf 3424613))) (node (node (node (lf 99516339658901) (lf 136351522422836) (lf 99516339658901) (lf 99516339658901)) (lf 1515701) (lf 121510599237829) (lf 1153058409375531192)) (node (node (lf 4093878293) (lf 138553766936676) (lf 4093878293) (lf 4093878293)) (lf 1564831) (lf 68725718605853) (lf 3162383)) (node (lf 10773132750418941878306) (lf 47833655337027) (lf 1585320401457348640) (lf 3227973)) (node (lf 11879686309) (lf 6241787981) (lf 128108608430249) (lf 3424627)))) (node (node (node (node (lf 13423018121) (lf 3359103) (lf 13423018121) (lf 13423018121)) (lf 16040583343) (lf 7449731143) (lf 130857655943338)) (node (node (lf 963857191877664914) (lf 126457259802696) (lf 963857191877664914) (lf 963857191877664914)) (lf 1531963) (lf 122060220711062) (lf 210015244632126)) (node (lf 6375596059) (lf 1153025970829394080) (lf 139103322218653) (lf 3244315)) (node (lf 1324114368627269666) (lf 1035941177416278210) (lf 9445746397716005191840) (lf 3391829))) (node (node (node (lf 1204243) (lf 128653061865496) (lf 1204243) (lf 1204243)) (lf 31339638464533) (lf 53331750395977) (lf 69826438291503)) (node (node (lf 119307817394327) (lf 119861129461846) (lf 119307817394327) (lf 119307817394327)) (lf 68723570860061) (lf 136903762026649) (lf 141304224751841)) (node (lf 1297054836638056472) (lf 111063963566275) (lf 52232909938719) (lf 3162411)) (node (lf 10920724715757726105608) (lf 128106595131529) (lf 55531981545509) (lf 3277151))) (node (node (node (lf 46732801122323) (lf 138549740404776) (lf 46732801122323) (lf 46732801122323)) (lf 12752191654) (lf 6107586627) (lf 3080313)) (node (node (lf 87421711769747) (lf 139652607492186) (lf 87421711769747) (lf 87421711769747)) (lf 16980091037) (lf 14967087323) (lf 3514795)) (node (lf 87650737709102135901454371) (lf 117111747289283) (lf 122610245099679) (lf 3440955)) (node (lf 129204227498147) (lf 120410282221763) (lf 131407277777063) (lf 3424615))) (node (node (node (lf 810733705035423890) (lf 116560715481146) (lf 810733705035423890) (lf 810733705035423890)) (lf 1515689) (lf 120960776315028) (lf 2072795)) (node (node (lf 10537361557) (lf 136354877866086) (lf 10537361557) (lf 10537361557)) (lf 17114325151) (lf 68725987057741) (lf 3293455)) (node (lf 125905424130211) (lf 56630687899719) (lf 141302345490653) (lf 3342663)) (node (lf 3288719399) (lf 761933) (lf 136904835670185) (lf 3252619))))) (node (node (node (node (node (lf 141841429446674) (lf 3473785) (lf 141841429446674) (lf 141841429446674)) (lf 7449468967) (lf 14832771277) (lf 1117020815994978472)) (node (node (lf 47830836387863) (lf 126456320278586) (lf 47830836387863) (lf 47830836387863)) (lf 16711622809) (lf 1540282755446358086) (lf 1925339)) (node (node (lf 14832378013) (lf 138554169589866) (lf 14832378013) (lf 14832378013)) (lf 17248526521) (lf 123709890978005) (lf 3227925)) (node (lf 125906229469349) (lf 113812943986883) (lf 123710025113761) (lf 3195211))) (node (node (node (lf 1417373) (lf 3506559) (lf 1417373) (lf 1417373)) (lf 97318457409704) (lf 14966989007) (lf 8389484589)) (node (node (lf 18143619751945) (lf 139651399532616) (lf 18143619751945) (lf 18143619751945)) (lf 34638576115739) (lf 123709622509769) (lf 17249067231)) (node (lf 12819112095) (lf 5033730115) (lf 1826911) (lf 3293473)) (node (lf 15503532199) (lf 44535120437257) (lf 6778806339) (lf 3359063))) (node (node (node (lf 1812127763) (lf 98967321215016) (lf 1812127763) (lf 1812127763)) (lf 11363464594523139899412) (lf 123709085556937) (lf 140203773452463)) (node (node (lf 6789122479188201341064) (lf 1753174) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685107381) (lf 8265118743802991411352) (lf 3162371)) (node (lf 10805813401) (lf 46734412128323) (lf 105784551419033653416149022) (lf 3309873)) (node (lf 128104984289447) (lf 8560262142083443769480) (lf 127558718357668) (lf 3490145))) (node (node (node (lf 10182836931263069331474) (lf 117659824472116) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1515577) (lf 46734814781461) (lf 141303956185305)) (node (node (lf 981871590655615122) (lf 136354475212896) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216705583) (lf 53332555817045) (lf 3293449)) (node (lf 1351717) (lf 125908377215173) (lf 9371954918371161194654) (lf 3277119)) (node (lf 1417261) (lf 1053955576194228418) (lf 127558852591782) (lf 3342701)))) (node (node (node (node (lf 13020446866) (lf 3219847) (lf 13020446866) (lf 13020446866)) (lf 12819243183) (lf 5436465227) (lf 7181459531)) (node (node (lf 10268893331) (lf 138550948364346) (lf 10268893331) (lf 10268893331)) (lf 101716973658265) (lf 122610110881943) (lf 2072701)) (node (node (lf 8117414157133615939732) (lf 2080894) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416589985) (lf 121510733455565) (lf 3227927)) (node (lf 1368103) (lf 127007486189767) (lf 141302345474257) (lf 3457359))) (node (node (node (lf 385055) (lf 109961363914776) (lf 385055) (lf 385055)) (lf 3959840803) (lf 16040714443) (lf 1639378441197944876)) (node (node (lf 10330428896601853558792) (lf 125358553464916) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11584834533905444192282) (lf 119311441666201) (lf 17114587327)) (node (lf 12819095703) (lf 5570617411) (lf 53332690034719) (lf 3162407)) (node (lf 15503581351) (lf 1477224663142154248) (lf 6913024035) (lf 3490135))) (node (node (node (lf 10134659219) (lf 119858042454056) (lf 10134659219) (lf 10134659219)) (lf 103366442524820) (lf 5839167571) (lf 1144045712696787118)) (node (node (lf 7969822190145161560200) (lf 123159932829786) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399665325) (lf 1794139) (lf 3227907)) (node (lf 2617548835) (lf 55531042086981) (lf 123710025195679) (lf 3473717)) (node (lf 6789194545579406164104) (lf 58829979607107) (lf 61029808365639) (lf 3309923))) (node (node (node (lf 117108257235091) (lf 126455917625396) (lf 117108257235091) (lf 117108257235091)) (lf 66524279021593) (lf 1531270608053633044) (lf 140754200363192)) (node (node (lf 4093878299) (lf 128658162139236) (lf 4093878299) (lf 4093878299)) (lf 1564859) (lf 51133398294605) (lf 3260685)) (node (lf 29140078370853) (lf 1026937276964864197) (lf 53332690051105) (lf 3457347)) (node (lf 499757) (lf 5167996997) (lf 128108608659625) (lf 3482023)))) (node (node (node (node (lf 145140366901257) (lf 3441021) (lf 145140366901257) (lf 145140366901257)) (lf 16040452267) (lf 5302214727) (lf 61030076801067)) (node (node (lf 10671546515) (lf 119860189937736) (lf 10671546515) (lf 10671546515)) (lf 16711622825) (lf 122060287959190) (lf 2089087)) (node (lf 6375612447) (lf 855787295642878112) (lf 139103322218709) (lf 3522841)) (node (lf 56628003266595) (lf 127008023044291) (lf 123709622460577) (lf 3195219))) (node (node (node (lf 1695903) (lf 123155503644696) (lf 1695903) (lf 1695903)) (lf 31339638579221) (lf 8781650092566125297862) (lf 69826438324303)) (node (node (lf 84122774184073) (lf 136353669906516) (lf 84122774184073) (lf 84122774184073)) (lf 33539064504349) (lf 123709622493337) (lf 141304358969569)) (node (lf 1318945) (lf 13356277955) (lf 69825498701903) (lf 3408169)) (node (lf 31338833158153) (lf 119311039013063) (lf 1876069) (lf 3490139))) (node (node (node (lf 1220629) (lf 128654135607336) (lf 1220629) (lf 1220629)) (lf 12819308695) (lf 6107619411) (lf 679987)) (node (node (lf 50031738707987) (lf 1785946) (lf 50031738707987) (lf 50031738707987)) (lf 12685058205) (lf 12765570287955624935450) (lf 3416479)) (node (lf 3422871587) (lf 112713432342723) (lf 140202833862863) (lf 3309881)) (node (lf 58827831877675) (lf 113813212455107) (lf 1612345298024710182) (lf 3457381))) (node (node (node (lf 117108525703317) (lf 138550545711156) (lf 117108525703317) (lf 117108525703317)) (lf 12416622761) (lf 119311307415701) (lf 1153058409375531192)) (node (node (lf 6241361941) (lf 139653278580836) (lf 6241361941) (lf 6241361941)) (lf 2089151) (lf 53332555767885) (lf 3211535)) (node (lf 10773348923201055662114) (lf 56629748359235) (lf 12986944728738600452128) (lf 3342661)) (node (lf 12685025453) (lf 663629) (lf 136904835899593) (lf 3473779)))) (node (node (node (node (lf 13423149193) (lf 3383707) (lf 13423149193) (lf 13423149193)) (lf 1450033) (lf 7449862223) (lf 8389484645)) (node (node (lf 1253401) (lf 128656283091016) (lf 1253401) (lf 1253401)) (lf 34638710399019) (lf 123709622509781) (lf 210015244501054)) (node (lf 4228112407) (lf 1153025970560958624) (lf 139103053717709) (lf 3277083)) (node (lf 11342766243) (lf 1035945575865450695) (lf 9445746397716005126304) (lf 3424597))) (node (node (node (lf 1543675923) (lf 1245208) (lf 1543675923) (lf 1543675923)) (lf 33538661720085) (lf 1513254010252525640) (lf 13503516619794991923246)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 68723570810925) (lf 136904298930377) (lf 17249050873)) (node (lf 1297089471455674396) (lf 1613893) (lf 69825364451407) (lf 3195179)) (node (lf 10920724719606218145800) (lf 8560262142083443769540) (lf 1603336999258325028) (lf 3318163))) (node (node (node (lf 29139004497941) (lf 139649252048936) (lf 29139004497941) (lf 29139004497941)) (lf 12752191638) (lf 6107586579) (lf 25233924152)) (node (node (lf 120407194837147) (lf 125359358771296) (lf 120407194837147) (lf 120407194837147)) (lf 139100905971885) (lf 14832853195) (lf 3547567)) (node (lf 11208532131) (lf 125907840311491) (lf 140202699579599) (lf 3506491)) (node (lf 837765199746654370) (lf 129206375243971) (lf 128108608413863) (lf 3457383))) (node (node (node (lf 954848893111279762) (lf 117660227125306) (lf 954848893111279762) (lf 954848893111279762)) (lf 1515673) (lf 118761551593620) (lf 2072763)) (node (node (lf 12684861595) (lf 138553901154406) (lf 12684861595) (lf 12684861595)) (lf 12819341473) (lf 68725987057693) (lf 3326223)) (node (lf 99517413499043) (lf 56630687883331) (lf 123710025212065) (lf 3375433)) (node (lf 7449485359) (lf 14027432139) (lf 1117020816129425608) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc0412e4ae184a20934084807e95bf0bd4048825e95bb1fcc32c4adb874a15ca56cc87d10f6220456bc45112812b56251847c91f3168c2d288f88deb203437a4ad386720f9a4f5c8d90972225a3cec6590f3a121a374c0250c7e1ba43f4c80d0fd11e9e4f587a695a308a412047a188d61e842df46dd80c61b7440c479f900a1e7a3eac8050fa91c4e4028712958f2b1c4124acf8d7219c2566c65708d91e0e4028782959712844954ac981e615d2563c7df0ba52b160c385c895870a5418b4ac186fa2afe24385d3157b1f7c3d64abb93021a6a55cca8f0d352ade318869c956b0b9412e4ab38d7e25c2558c65d144e11aa557c5ed1231261e2968a9a8f471e8c4c382428df31be40194aad935a1972555c0330df61fac3888088900720144018664955300cc37d87eb0e4a04f23e3c7c90f8d2a9e2f585c4954b0a0418f4aa38d4e0c7a550c2b90d252a7e50687c0953b01e40674a9b93da1a6a54cc8130f852a5e14380cc952b015c54a4a3b812a28ea54ac33f08fd1dee3bd803295270e442f884ad078d2a462568672951f208c3eec8050fb92a36413898d08d52a2e04a827f01992a260318a8794a2198a3cec7a9102a1fca36bc6d70f3924fe227837d069a121c49f846a950b0acc3494a83848a1d4436ec6dd0f4629ca507ca0f14e525e60b889788dc31e9c37087c10ae92a06137866294ff28343ff49d993b21eba53ec0cd0dc2020c3d3848894f7020c39d4a79889e11aa53bc5290ae50846108895a94eb0a443374a73889e11b2490c6591242198a538c1ad0bd129be0d685e694db18cc2e94a6b8a661a6a534c27b0499299e31985d494cb0f3c26d4a6388a6115449646cb901e1b2a499c93300650f4630d83f107a1298602f824294bf17d42f14a5d8dd2009252dc9ad0cc129662278a5780c611b2364c26d0cc11b1e36486c694ab0df42434a538cba018c528c809131a11b2527c2f7063d293603182428fdb00cc31f86fd0f7e1fb2525c1d703b2135426980d301ae0f3c1e5892c926b025449a4a4982be09641284993834e074a16ec2dd1325291e13e825c948b10241b5436d88120db2521c2691483004c0594a3f852a052c0664a3d85b2093a50bc38f0bc51d2e50b874a9477129424c4a3986ce12ec48b4a378722126251ac18f037908464a4865c834b06940e982110bc91b5e36b87c30ae928ce0af824c9463067c1304a2f8f3a1b5c516c8010cb91e163f7878493df18c44f7449b871a126a515c3610b8528a60c085c4944f26144004a2586ce11fa511c2870ce128861498670943f0a4c3374a1d84ce19ba50dc97f102128662588672942f205439b4a15831e0982509c53313e228464b584868f5720143d54a0f927e121a506c81f0f4d1d9e01982eb0df61fac3b34a0b831e1762504c5ab13bb0df42e9470b8e162034390441388262772503c223062d1bfe163824c8dab00cc36a86fe940b0ae41554a03866e0e72500c2e504bd27fe31d869a934309ec339481d8dc220744d084968e73201439c49fd8fae256a4fdc3690b9127e617b899a9247248c3a649f78b46175a4fac2ef04bd27ce0d385e493e314cc34f49ef8d3a27b640e89eb8dc21ffc32e49e98722178a4f3c1a71321279610c803a93c71e8c34986dd103124ee49d881c93b31b744ec49e18a6e277e2bc89dd882a1a6a4edc28d0ce12766404866093af20543a549d58a92125a3e9c8150fa5274e40487158f921c524e8c3910935176e31985da939f0d8c23d46d98db2200a38cc80d0e31260e2fe8982883f1a7c20f869c939b00cc06d86f70e37203c38d49cb86c227261eb833c938f121c20e869a938b1b8440e869e93870b6413a831a9383061c2fd85c4937f0da4016473b84f6097a36dc6db0e7526f632c8749103e1fc24ddc35d08f526e6140825e936f17cc4dac2970cdd26ce0b081e09363149c34d49af8cc61a4c4d6c8011027205440949ab8dae204c34949a98d8619b24d3c4a30ce5269625186709347069c13049a18a4e1a7a4cfc28d0cdd2676296869e933709d412f496592ca06f239ac735037926662ae849c8ea7061c2e246df8dbe1d4a4cbc79d0dae2656400866093270b6c016499184ee09824c7c46f131b1b743d1498b8d7e19c23ebc46f0f431f5c3f787a093131e8c4c3c7c90ea1261640a879c93070a4433949818ffe25fe40f881c92fb061c126497b89d61a4a4bcc5a30b7d258e4b1881c8e631ff439849778d7e25d6140866e92e70aa43acc6e10eb125c6140867092df0e444b3496592ca1cea4b6c6a312d71eac40288228ef71be43fe877a92d316ac32c4967894212624b2c6db100e198a4b1c6e10ffe198a4b0c663128f251c3a5495f84f609824aec229057209023ecc81f0fb1256e1a685be92b30da423b895784a6255616b895385aa00b24a8c4a3092d253e219894d843a00ea4a5c5a50c3525263e98947902a20023efc7ef0fbd251602b846c92871b6c3eb4941869a11aa49fc93b0f4d24f602e846c92771b843cd49398dc21e9c2434937831e099249ac4af093124ce37b8931804a1b3636686ea925f1b2402e86c78d8e001a496c007004a1b1c40686e892570e4424a492987c60cf2493c00700661b2c40786f6924b1bdc01949238db2205a490c7f1103e1ffa48fc095093124760d385e692370d842e4491986ce170a48bc07908fd) (q (ReplayFast.packedGroup 6 0x29cc12085a900ca01745a14b358cf2232a597c67910b92ca633c88da9507299c5a28b29116e239c42d88f311b2223448888c910ea139c22882291506208c41088270f3e1e3c3d787c7168229ca541c88d0452139c0b88b3b04ce09fc420806315052ca65a28a671652220c43e8861110221fc27384510cba261c40087ff101226143d78a0d12fe1f1c53984d509a6122434f857300ca017459c4b29968a299c594826704fe198440087ff101226143d78a0d12fe1f1c34f869b05d20b9c597822916922144429884b109a213c22b8b3496931a6c4eb8985169222bc45588a9106205c422b8487048a1ec420e80591663169c5984b49968e018c122817111be230446884e714e52d1e41b8add10692d16533891311ee23ac42f8891119a22ec46e887902e2115c32e84e704d608a44008ab1130a275c3d787b1069e0d24236824109aa16a402080ed16870ad44964b29965222dc473885b11e623644468911119221d4273845104522cec4118821104e1e7c3c787af0f8e11b45a0c5a70b5213542ba804101da018c59fc6c701aa2cf6390813c967708a422884e702e21a7c34d82e905ce0fac1348add0f8a1f0c3cf87ab0f1e1ebc23684870b4e16a426a8041083a249a56ec45109ce15cc2ba84130dde1c9409e80eb01e21354236879f0f690fae34f83eb0f8a1f0c3a687af15ba2b421f5c69f05ce0ba411485730aea104c09b892506361e1c15982dd15a20fac3a4876d0ede134c2d385a507a52ca6594888310fa220443f84e708a219744c388010ffe20244c287af141a25fc3e3846d09aa134c244869f0ae615d407880411673046406c840f04122cde38d892496532ca4599885110a6212c423884d109e08a422b89ed0d3e0ba4173865d166b139c4008809130a1ebc3d887c708da135426985a70b5215cc020840f124d2cce135886510d621a427384510cba261c40087ff101226143d78a0d12fe1f1c26a869f01aa0b9c5974b298cc220043ff8809130a1ebc506897f0f8e1a7c34d82e905ce2cbc1148b2910a2214c425884d109e115c24384e709a612243d8841d08d611b4193803f166316a44934b2f90ca21ac434886709ce1144243846d0aea1354244841d01e2010405089250e0a019a594c6610ffe25fc34f82e705d21a6c40487c7141a20043d78229165222bc46f88c111a2115c24384e70f62134c20e8573066618541f68b2d924a1e1c1e94b298cc220044eb82290ffe25fc34f82e705d220243e38a0d100e1b6c0b8824105660adc15a831b063204dc10f81bb031e098c0418b29115622a4595c45709112ca659388cf117e11442444b278aea278427b893295bb0a8426a4a6794ce2b74467853b117d2b7629685331179299e47588cd0a52237240fc8e709d6236240ac42708620f1a407c07b05ae093a406c26f0026070210bc217043605920d5c1ab0bd12016218842d06791ff62d58a668ff7242430f88f68ff3240c2b3c61f11e1158e2b380370ac51fde098809c8feb0d8c1e047f186b20f023f7c7eb0a4611ea3f5c47f021611ea3e7c09904bd1f360b8895c8f971f743d5837d090e123432980830bae063c13147c984a2093c0fc818a8f7f12e43dbc5f10ce51ece25c876b8bee19ca012c76b0049001e3b5800680671efc01947278f7e1c9a373c7bf0dcd1bbe3f586ee8da71fac36946d18fd61b423c5c7eb0f151ca63fe87288d9f1ff4367472d8ffa1cb2387c7fd0e1d1c1e3fe87068dcb1ff437245b5901e16d2380c80f0e011e1e40787868e7f203c39f4705901e1c1237ec80d0df91d9640687648e7b203439e472f901a1cba3c7c8050f1d1ec640a8adc8df7205437d404d902a01323d7c8150f651d6e40a875a8edf207c3b7476d903e1ec23b0c76d0ec11c5e3b687168de71f2437947998f921eda3cbc7c90f5d10863f78420866b1fbc19a415d8fde057232cc7fb0cb11e563fc86588f1f1fd432c476f8fe21962395c7f70cb116d63e585b48e531f342da47038f9e16d2230c79908c11c063cb84608dfb1e5423044218f1e108219ac76f06690576395815c8df71ca40ae404d8e020132379c703009900ce37e80328ddf1bec01940258de60092376c6ed00491b4e3778024800f1b4c00346d18da2001a367c6cf000d2c9633088e68bb716ac2ed4b0185362c02591c5f913692bf614d8afc95bf09fc56f4b218bee2a42569c40115a52c7e2fc8672963b00640664b1b88860f024b4c3990bd11fce40a87f312d12c6600c80ce962f258c535474d900a1d323f0c8150fc11bde07d831a8dd72c3c31b80330dee203c37586270c4a009258ac35b06792c4e22b88a8815b016405646f58dea00ca588c5570d610c961d783b1064a0d52587c4ff05821a4a586c5390d3d2c2e02f82c104852c2607b82428de300943df86f0960f14ec22b8486960b13ac455474590261ea2365c6cb000d1b3601286cd0e891dd63fe87749607059c2e54773901e1dca580c5fd098a19d257fc019018d2bf600c84c501992bee319869a95f30d6c2e14af78bfa2a4257ac5fd0ce52bce1f2833c95e3115c455497d84fa0b1c4be4aef86ca170a3bcc80d0ef12bb60d3825c95d719ec4594ae9835a0992573c37d15cb197453f848c9593205c3e284ff15921a4a571c655158e1a72290c5210a3e00b228ec51b0a3a00b2298c5310af210442434307860e) (ReplayFast.packedGroup 6 0x214446788e708ae09ac330867b1002238c2d287b08e57299c39588c690ab02842ba46cd837a1b340e0472b8e56235a366c1fd0d9a0882395c45711ca26e4172872b10ee217448a822902e227c4411874d0f561e3c24485a70b522ce427684e916862d04421472b85ca115c395887913e22d344118821104e1eac3c787af0f8e121c117823110aa1b3c3c4886309a615cc26a841707da034c5a9486390aa1b3c27684e90dda188c438485586fe0dd4437885510c51cae172845704522d143b787950f621cac3ce87c10e921e5c3cc882109121a7c42f817107d62d5c272852109a615d426a8a4b03ce0f3419683cb0226034c06b89310dda1b3c492819102b92d5e0b88b41108a09a45688b5585661a525a2cb450b4a0fac0b885a90b4e0b9422b89f110462ce43a687ab09da13a42448b430b4a2d0459949b9937221ca5a7c08304bd2d362d288718cf621c25a5c0d712592d162d288578cf6215a59cc5a50b52169c22b882310421eac3d7848709aa134c06b8b3916952d0e134808516862b425a0c4bd14452cce33d883c937308a422b8b330f2a1e5c4dc4a83823e0b9c34d841d0dde1bd43848725166e13542ba80d315052cde11484ed09d2297415a824715a200fc134806896672434592c5a515b319ec4814a83854204f41348ad0910b011c26d485589721dee2f8866c87070b9c34d841d0ef60e0a1f5c67b1211001e1f582e5166e001a3bcc26b0452113c273866110021ffc40489850f622834385c7c7090e19661f78572881f1c2c26a43ef86621044236846b00ba0e941f9877881d71314511400794ce03ac0038b450d3e208c41088270f3e1eac36c87c707de21544428a8308ae121c244840f1096196445b440f8f5e139c23684d3081e11aa541c8c90cb22132442c8f30cb2214a440c2290f61215642788d90cb32ccc33043ef90a2239c5998b2481d7299c441887d11222214430888110fe139c34f80eb08a2208c4c287af0f562b6453c8a7309aa134c1d1834900ca017442a400794ce001c45d88af115622a443288b90d3e115c1148823169e1e3a003ca67000e2304466884d117a219c45f869f02e211442738b411041001e227800711ba234443488db0d3e08a44118b3b0f1d001e227800711be21b447b84e704521a7c4118821104e1e7c3d5878f0f5e1f1c2358a73090e0cc4269857307de0e9402e8b54800f113c003887910d61a7c27388231042209c3cf87ab0f5e1f1c2358a73090e1224269840f8aea0d341a7834901e200fc5ab4007800e1a7c475840f10bd001e114844f104620843cf87ab0f1e1ebc243865909ce134c20b80068cb3196447443eb95060fac59bc6791172223c46d88e910ee232c42e88f50a52103a1f5ca6707d6220c43e8891110a2184440887f09ce114407589850f5e2b642358a7309aa134c1d1834900ca017442a8797141a209c3e0869f0d3615d408a841904122cdc06c4855890e12245a681190f62036411586cf0e3903ae43e88831102114427387a90f86208424384890ae615d434f869b0822044c10486d50dde1e4c38f80eb09aa1ed43cf8ad908d60e8c1a7843e81d7044c02380eb01b10fae53383eb10f22194435886d10d2219c273845110aa26143d7846b09aa134c1a6834f0692035406980d716ae121c3cb88270d3e1a6c17382a7083224943d885a90d952d5e20b8b4d0f6208bc367878916a71bb431183d2969b168c2d48b4890ab21945a6886687d708a453383eb115e22a445c88ab08ae21543d88b4f8b4a2baa5a5c41707e20f4a42ac8ab08ae2d2a1f5c22914ce0fac42988df11ee230446884e708ae21544c287af0f6211ac53984d509a60cac031805d01aa0fbc5a98487169e2d5620b877986a61dc43bc86c70b5e0e0a5a9c797141a209c3e0869f16a30b9c56e4b4f890e122420b83a50ae61f044bf869f143b0b9c555485588ae139c39b87a90f86208424485750d3e020c09b811305ce2b74140831f04d2028c131821f031e06fa1f5c22914ce235c22883eb10a2139c5a789850f6211ac2d1834d0b7a21544248b2f0be228725a7c84d169b11445a543eb88a2299c1f5840f11d219645a5c7a91373122404189b88cb308a43d885a50cf6238a207c4510452139c20787a90f86121c24485730aea1044089865904d21c2c26a87b50f3e001c3c7470b8226034c06b813d0e16022232cc41102e2114432c85a70b52001c3cd87a50eda1b7c26a84d315a2034c06b83ed1685001e2d485a70b4611ac539834d00ba001a32cc17108a208a43c787950cb21ed44c686df09aa134c5398ad101a60fb403182b50f1704f43698724881f139c2288229130a1ebc3d8846b14e6135426985a30b4e16a42d2834d069e0194031805d01aa2d242438a0d0f8215cc2ba840f027a0f4c3c587249693105c003c383000e1df21f5c17108a2233446588bf09ce2d043e188210d3e0ba4173828115ba09a41f54b41845226143d88b2f08d6168c133834d118622542f8866e9677169459ac67b11a92cbe114898513ae1ec41228ad10b4e16a4032805d056a1b1c52e84f716530d3c2354a8395062ca433c891096532a0c5948679111d2ca6594867911712ca6594867910ed2ca65948b35165e19e44744b2f88a2139c597867911e92ce63678788965f2cbc114826b02e219845588801069e0d244c289d70f62))) (q (q (ReplayFast.packedGroup 6 0x6f6172826b0cbe20044eb88090f8e201c3c287af04522dcc19281bd11350c96135822902e2090430582b305421a5427284d6837b118c24186d50eee1df41c281bd16de20e20dec013064a0eb421e835482bb1964003891511ba21e40ae852b0a5e0fac54a88f70b4a08a442f817104d6197c400880713ae064436d8241094a12843108623056e21144538a5d0026203437a81fd0379057643c891502ba2a56395891283231f4c4eb85bf152a09120aec22911ee217c0b8846304d6197c400880710121f4c4eb87c7048a09041f582b3056e0ad42d28b730f6216fc310845f0d2a1bb452e86cf09ca1c1c3ba81d90ae615d4034835102ba10ec09c81910de9196632c88e496f312945bbc095092d196632c890f16eb14b446b4b738b6211743d84abb8fbe08a42d587b108be11743b885d50c6a1be436781d902d205723b8c1950326249a32cc659121d0c962bc832502721bd43b846598cb2239246acabb0cbd196646a8007121a19644394b718c66261a59bc45d08be16ac31982290ffa174c0ca819306f61b3c3bc86c70df20ba415582b7056a29744b3c4e916c9196659b8659104e1f1c410875b10461b643ee82290cba216c46c8a4b0c6616ac5af87fd0ba606540c9837116e20d9c25089670fd611fc04c809500f92dc622e845f0d9e1b1c11488a306f61be43bc82e905560acc15b82b50d2a29742728b65887a15ca32cc5cd0cb12cde5a88b650d3618c432c89e90bc617941cb8b3715b12dae19f85c2966f1a7c17288d710b206b40078b3704fe1f3a5b2cad911ae2dac47d85ed16ca2d4434f82e5012a09fc24c85df04c52dbe13f8b6d812a097a5b5c4a509422b6446b8b6590b22cde59b8b5190461b645a4c65d12152cde11485b708c61a7c34d890b05d20b9c31b826b0cba228441f89250dea2004403880900261dcc4eb87850e2a1f1c192843d0ae215d409d893112030ad40b782408ae31c142768571126202c40b78b36829f07040df814f03390c962b984e90649235639580068ef3117c22e80d5124d1cae25189708cb3235434d400794ce001c2db872b0cb222e446d88e910ee232c42e8915089e139c114870b0d3e0ba41738779122209ac3308801101226143e3846d00c62b723bccb6512e91c2e2278823104e1e7c3d5870b0f1d19662db8a671202196448988eb10be233445d88dd0ef221e232cc90114ce196445488c9109a22f443388bf08a2139c135866110021ffc40489850f5e25fc3e3846d09aa1a7c03180d516a1196653389010cb124e649c87fe8cb321cc46b88e5045216dc5a484571046209c3cf87ab0db21e3c3e384870cba22dc27386589693115c34f82e905ce22d4273890b0cba202452987c715b924065338b6b11d6233445d88dd10f2139c2278229120219ec4848b490b561e743d8876f06e20df43d487c30f36229c24485730aea11b4235843901420cfc1df84c510892d2611488cd1176113c47584e70cda19bc1438845098e018c1d18a730f3628343b6876f090e122426985b10b6602145a44b6b918e299c5b5897496070cfc5814b6b90e62dac46b496b92d61a6a5b5c8e516cb115c2fb8b4516ca2d9c2434b658f5226145b288b516d3018c273846c96cf0df44504b658f2e283441387c10d3e0ba41738add11692d162f588fa8e57001c395890d14ce2d1446688dd10f2115c1148975120317ac2fb8901114e0df43ce85ab07d52d165a2887296c716ac5604b61853219da5a2ca67118e2d1446b4b5f8b5618cc3d88b5d90421a6a5a2cad9169a2d125adc43307352d165a285ab11f52d661b385f70b852d5e33d889e969b17ac4ba4b4588ae08a43ce87b106e2208434d86310f32235656c863311f51e662f585e28e57118c00385b714ce1cac46d88e910ee2444465885d122a115c114826b0cc220043ff89d70f5e1ec44bf87288e5721cc48788c710b2299c46a872b10461b643cc4b398bda170a442c36106791cae44287af13ae16dc48588d70d3e0b9c174869b0ca6118c394867b11c616c42d986150c6e136c37c80d70d9d1ca6135869f05ce0ba434d86530cc21ffc4048a0d0f8e121c24483310b9e107454186f902d21cac39448d58452235442d884f08ae26e63d88a2c91ab08a444287b108ae235a442c8010f332d0c4854007800e23c2395c6cf0c2a2212003c29d000e118c533872b0f32236c47488771222232c42e891508ae2d0c0b88b388f33299c3cc88c9119a2134433826b168605c411488010ffe275c4bf867b04821a7c34d8b451189218e492862112611e66533879910f221ac43a886908ae2d3432e898710021ffc3d787b1141a25fc1178231090e122434f841d023e0b9c15386f909b60cb4367479994ce08a443189b90f32237442788d902e209ac5a188010ffe19ec4eb897f11aa09045a9c69f0d362d1631b86210c460adc437c2e905ce24ca3ccc22908ae1dbc3ff879912262d0c42f47998452115c3b787ff0f32197442d479988c605c411484570f62208434f87950f321e5c3b787490f8221bc3ce4b4384d619824dcc86314ce16941f58b350b4a26e442b4b3990021ffc40489d70f5e28344bf87c7090e1224541869e93731694525826b0cc226044dc4a4b8cf624124dcc1710b4a194c231867b0d3e2414135866110021ffc40489d70f5e28343e3848710df2a0c24448638452) (ReplayFast.packedGroup 6 0x19844008985150e11cc194834f14b92786330880113ae01343ff897f130a1a6c34e85390a6e0b9c4e6c6f50df2249452e8659068e1b3c480c45500ba2a1a1a3c453068e11aa44bc2ab0dfa0aa2438c7210e461bd432c886b882615ca434c61b03b520f6462819110791c062d288c48c37114c2d8878e853f113c244404d84520adc0328242800b217448885330a6e14e4293826b0cc220044eb8571100e1b6c11480050099017e12180ed05550016465885d122209ac45c829f13ae091446588b9099e2de44218059108e232c45c863900be249400285b30e021ec214fc85d122209ac0b4885d108e017e5bc88430c6618e447f86f500662b2c3a18733114a08840ce8013037d0136465885d122222e413586611002275c2b888090f8e1ffc4bf88070fbe1b6c3ad84cf04521a7417389250dea00cc5bc87430e66210c0268241048605a402c805f0e7e1b2c49885b10f620cbc1fe83f70ba608842bd819d014e06fa026c8cb11722de4421869d05ce2494172885d1222275c2b887e104d608a415b82a1053e24c4026824500b2211c30d85b106a90136114823f108e1f8430d86530b6216ac1aa88ff007a0134041849d15d2218e1cb800e8c370fc430d473f8e361cfc0ed82ad0082036a42bc0130761211e3438906901b18e4431477d827a15da3bac17112c22b42003c0070cfa243237ec2031399001e00388728df70e4449a46cd8a8214fc5b983558b661b2c49281fd85ce18e434e4007800e23920aec5eb0b85001e487815d000e21640fe8b7506a9196627d84f7126115c6135852b845224021aac85904d622d433087ff101225fc3e3835511ad119e122865308ce16fa1aac69f05ce0ba410f8adc83fb07f445c88db122214b4295869f043e0d52295c4e708a2208c3cf8a5706ab064442141fd83fa2dd41aa4461887a0ec21f5c32b06a50e160b4816f14c50d5646b869f05ca0d5445b821f16de21021aac69b0d3e0b9c1748229116a1144273821f12e212c45a3867b0f8a1f0c41e878f0f5e1854269421f89ce1144114826900c6295c3cd87a50eda1b7c26a82a1048507f641087af104608a40fe88b711b21144273852d0f1e134c3078a4a83fb208c11481fd0a5a14e429b88ab043e23441c2835516690e163a687130f3e08a4336866f096212b41338835112e018c1228243148605a40b782b70ade295c2398329069629721aac8230fba20842f585f711a6225c2d58a6d0ffa1ec41bb84550ee107f60fe88d68653114c22a86c6864b13dc5b2421f84522cec0b888230faa20843d8821f095a256c44b421f8e9a1f5433882670b7e119c12241fd90461e7c0fe821f15d611442738a5712e212c4599421f92e212b4411879f104208a45b988270f8e1ebc10f845109ce1e3c26a8a570aea16cc06980d7167d087e11488af11260c945af821e864b209c3e388210eb6208c3ee8b37043f2d3445841fd90461e7c0fe821f04ce09a433884b1095a20c4417845109ce250210fc1710452087c3298821165e2baa10fc8210f62114457541fd82e2208c41082290b4a1ec42288971096212b4418889300261884134874d0e722b4415b82b50d99076604a80c88337018c41541918962288a0aec0070cb2057447588e910a2233c46f886b02e208a439588e704d6197c400880713ae1b6c56882b7056a19ec47185a5064a064429f8541094a1284310883711321bb452e880d070a07f437a415d8cb2001c0ae819b10da21dc43488710a5a211c39588750cba16942318801100e1ffc3e986db12fe1a7c34d82e505d20b9c31b86f900661dd43a3821f000a08bc0b581d90df616fc0c786210c4609741a8822104fe2034416421f8f5e087c32b8231054e2994367421f96e61ec40dec45f0d9d066e0ae8659000e066c0de832907d60d540b8826b0452197c40089d7048220243e387150ffe25fc40386db0d3e0b9417482e70542118446d821f0a5514be1fd8930843f09ac11482410566118c25284a110862294009880d043e0c7409b89e10af215d449286f5087a15c2295c9d7048a015c3d7847d0322139432984d488c305c413589d704820acc122848308c212942508b571666004c4068059043e0c7409b89e101621be4387808a88c3275c12280570f5e11f40c884e50ca6135459a43eb91ea19ec47743558a5a2cd446d432986521cac52541bd8336215c42e419b82ba196400381bd10a6213c0cd872b10b5066e5b889870cba0d5431c8731033620041c2c5a504521ec45b9845f0d9e05b40ec86fa86ab14b44c3865d0c7218dc3ff86f912fe0d16174869e837b057432c8007037a236c47a852d064a0ca63958910864b05c4135865f10021ffc4eb897f16a62b420decb75037a0c94194873710421a6c31983450942242c3bd88fa868b1a6c1aa86370d3e0b9c17481710c461cac45183450066004c3a3822103810ca60de832506520d561338269134a0d1642084a5012a2de424c843115be15a2194c1710b4a08a40c884a312150c9639588f2837b08a4231848304d606f429688d10b4a05c432f88010fa6275c3d885bf0482091402286210c460ca415b86fd14b906f60de84a104d608a432f880111e216940b88190837b09ac11484630906197c40087ff0fa6275c4bf869f0d360ba417386330c6e06f446888970b4a05c4377876f0b7e0914022834508c1)) (q (ReplayFast.packedGroup 6 0x1b6c38a815b154213f415c8b0f099e02b434d8a0d154213f42728b0f05ce0ba426786eb0096104c4ff841d0af20bb417382e905ca0ae40ac816f03d61cac463848d0106028c49b81b882b308a452e86f10dda1c6439787470fca0884316817102b2231c2468487010a028c22c80db03721b3c0aa82ac82b3128c23d833f037605642df42ed8d0e22ca025c2e705d21bbc492871f009502b617382e9045214dc299856f0dde249438f8711126207a415680db14ca02b20adc4cf10161d3c36d8749102e2a8427e8b0f10461d7417382e905da20f40ad869b00972a8427e82b9161e0b9c174822912621bac0b781e90c5607ac15680db00960004001876f0b6a17440dd483d85ce0ba429b8533124a24c4313868710792dc641889e11151202e40b8a1c86e7202c40b874d10321f1c408897f0eb21b643d5878306e52cde31b81da86e70ae411482430cc20dcc27f8b0b01e221042ba827f166d0dce15c8ad102d208a4121852b099e2dc427284fd06e52dc617382e904520ae44358b57924a24c4312873e837f18cc110819d833a06fa405caa1161e139427e880b0e9a1e0c3d586d906e50eae23e88b686e708a429586d30e120ae4121805712621f3417382e90cc222dc47989250a6e11f4240833f06ce228c21d8b3f00b2004c4e3837307552cfe45b80691082011401f84a509122322405c4cf143a1b7c4058823154213f458782e705d2198459f8b538d362d1e3758726967f0b9c1748537124a24c43138726943b208c3ae8aa109fa2c3c17382e904520ae4568852b0eaa05a449886f1055a24943a0853703b61bac34d4a1186ce11ea4e3cad10a5625ce0b4892c914f116c02384888ed30d8423d415982b206723aac2290a56090c36980410e3e036a393c6871209056e41187c50e46056c49245c792c215c2176c8230f8a1c7c38c86ef0e4214dc0adc413027a15e2055c4cf0452001c15c80ab11d6217c27c8aa1102e204440c879f0f561d643e385c704d609a44898845032223342278a7914e610543c7832b00ca0bb415582a902b61b3c38e80db0a6a04442ba42ed85da048430bc1150ae90bb6539806514f20cac20a844f04520bb410082ad01b61c7438c870f0d9e1c8404485a9027a122c1f7857a85db0bb43b48727006604f429845c789f22a8440b86d90e9a1e7c11482b90cc22b44026852b04861f34489816702d2017403188f7108a0644466844f14f21e3c19f832b0b8e1b1c2fb8a5d0696229a055c00701561d5447240218452205c408874d0f1e1d6415582a902b6185c0ed802102de036c02e82468ceb08a415c86ef0dea1c7c33a8aa10a02140c52e893d8a5607a44b987488ceb08a440b88110e9a1d6433a82aa90931a1c471475589f22a84408897f0d3e14dc29c869d057208a43ac82a904060aac40b874d0f3e133c20a86ef124a1c7c06d8065048e11b40a884528e370194123467584520134121805d01b5105622a893c8157001c20a80ab11c90e9e26285f10ce90d1e2a189c684e7150c50889fe81570b9c17484cf057213e45508817102220643cf87130e9a1eac3ac897f0f8e28741a382810cb608a443586f5124a1be43aa871b0e1e09cc0318a57048e11cc539845508a62134045815102da0ab442980db164204ec424857b074e02aa1a3c2e705d208a4568804d04860174031882b12fe2cfc0b68173068d287659a826909f22a8415c883f102225fc40c87c710d6205c3d5874d0f3e1f541148b3f02e22404123805d168e14cc2278a1d09112d1e0c88971098a225259fcb3f0a66113c2b9848707de1dba59fc9710962231a20ac2e705d20b94347829d082a214442d84f91542205c40888190db225fc3e386610d92099c41580e90a662db4426441585ce0ba4267841511ce09ac3308b3b84d608a415c88010ffe204c4eb875b154215c4568804d04860ff40b4805d08ca297437686cf0ede1c6439e85b101b6076c156441585ce0ba4172868f053a13e45508811103225fc3e38b3504ce09ac1348841166e03a62ba869b0ae604dc20a831b063e1bd40fb872105c603a409e4b3785ca14cc5b688c8966b13e455088190f8e20444bf88170e9a1e7c17382e904520ae4568804d0a56090c0b4805d068f0d1c435c53710d50d1e37a834712492cce1a683ac965f168c4ad4b278dea249432c8b2708a62a1a593c06100b60d1e52e83470d952bae2d485a70d952b76299829e952b0fe4237445388a611543654a65808e022a531c16303bd28761748a1c93c312c45bb46998cc220044eb852b009a20243e387ff12fe05a411f89e105d20b9c34c86d09497113c4664a3790e212742ad803a939b12bc51b4871873200ea368c871027a2c9a0ffc2290cc220044eb824500c60174295804d10121f1c3ff897f100e1b6c3ad869d0d3e14e429b81ff0da21bd449286e30e421d0c52e871b0cb204f406d857b055e10f40aa8017044206e2480c34d08d6194c4ad41ff83fe081c0dd47038f6211bc19587028da319844008985139908fe33087ff12fe1a7c29b85390d3a20044eb804d0eb626140b482290da21d6c4c2816f02d205c411484f70cb20e1437889250f6218e431e82030e060cac154823f08dd1b4648086d108a611ac19587b08da31b44367871f0df2036c10182ae912f05b4330880113ae01343ad82291202292c11f88969497) (ReplayFast.packedGroup 6 0xb9c40b881110321e7c3d5897f0f8e029c42580e910b62d044158671094615d442680a5165503a6428884f0a5a099c13680e8814f14b4133845114ae03a2051c05f002e001c135826901460bb446788e7106e2d040b788ad0d3e13c405342ed8e32236441a833302de04f438840a794362a82051c8e500be09a41358267002e001c05382ed01450cce5a088348147017c133826b04d2001c00b80a701460b9c17482e5053a1a3c40f8aa1102220644bf87c701d1029e17382e905ca0a7434780a7027a2a84408881912fe1f1c199852d01d10cce41a80e902df0644533413d89f22c12053c2e705d208a445b88d9103e11442968aa1102e204440c878f0eda25fc3e384d309aa1a6c20c86150666034c36a86ef0f1a1c941e9813d07da15da02fc0170452001c15c805f10a2213c275852d0e322a8417482e7102e204440c874d0f561b643b6897f0f8e2b44121869b0cc2216c14080a710962d04338882b094615d442680a11655029e228805d0f1e134c0a986fc80bf239400b8007014e1c64210866111b21c6402f867508c605bc41a857b0d3e2084409811082df1c640b7881112fe27c40c888bc82df1c642318110814f19d417482e70e0a196c053874f0dbe1e1440d8aa1161e0ff42758b41050220d433884a313d622f4009816f12621742053c6750e0a0b9c174822905722b44295824302d2029c275852d1542204440c876d12fe1f1c3978aa110321f1c408897f01e321ac2ba86f501e22cf2053c46310162d0405388348e0b0b9c17482e504520ae4347829d0e0a13ac5508817102220643a686d90eda25fc3e38ad10a56090c0b486610e3a1cbe2da80590e5714b44358573124a24c436583ed08ba134a38ec52d108209fc074470591b2296c4b08803143919d611482b90e0a1c6445584f9154220443ac897f05521a7434f841f040614e433a471989d614b4388caa114361a7a382cb3511691bf620c8333124d1b9652d8aa0802f005c48746138d0e24222e8c9250a0b10ec1bc83ae887f047c08a80b0802f005c472432f8a0a1b4c3dc416f82de14ac0f5874b0381056e4b0824281570ff428287bb0b8e009200bc0ab000e005c42c8229057222d421f826704d609a4051869f104620843a687ab0eb60aac1548813099e08a415c8aa1161e13f40f4832f12e217440ad432f899e210437686d30e0e1c7c309832f1191184e5bc8b6d0aba15be2ad819d85e600ea051c533033a028c420443f80be10fa088c11100bf08a415c805e887f133c11482b9087e205c408874d0eb225fc12182ab0d3e010429c80db0e3a1c1c2bd8068887f133c088c22905722a8427e85310ade1a7c4118821104e1c4c3a6875b0f8e090c15589310da601043aa87910e1200c408c811100d215e40588013087d174652e86d30dda1c64384832f914e01a406d8247023205a42468489065e1b3a02fcb0f102e20443a6875900bd16d65878923161515ee29b853904520ae42b7881710221d343ac897f04860aac154869d00b21bf22b7c5370a7208a415c8aa109fa14c449886f1124a1f942b7869d104620843a6875b0eaa0aaa2b7c229057218e410182a90c5a1d743a687cc8a6308a449e442184520ae440087ff1026275c3ad897f15422c3c155869f09fa14e43aa4017802e21621b9c8190f8e15d20dcc4fd16c9012624684870092022200bc0ab000e005c0dc88b504d20bb64b884bd107d06fe4988045124906e6003829d0156005c13588b704d22104051826705ce0ba4172822905721a3c0dc874d0f061eac0df8811103225fc3e380e909ca13f427f82ec837f09ac13488b703721eac3c1874d1082028c17382e905ca08a415c8aa1161e139427e82ed0f8225fc0df869a85db09a41358841116e0bb425d88a306e61c144988b3f075705bc12343738e46249409e843b0af10bb613582691082099c5b688c905da05c4315824712621b4c39189250e1204f4034845b0a610bb613588b711e60eac508805708f6228c123833f02de06dc49883b1087624920dfc2e705d22d1a0dcc84101460b9c174881710462d4a051c5270a662de4464401786e6133c0518017014f0ae4114874d04862c2c56881690a561ce417382e90372204440c875912fe1f1c0dd869b014e1d5452e82ad0e7a2cdc37a40a78d360b9c1748229057213f443585750066249405387330e8e06fc39f41bb85ce0ba411482b90a6e2d5a0dcc2b904521d3412180591616015c3e6852b15a20b9c1748aa109fa1d5452e86f1138e1bd43f2853703720ab43b088290d361bac31641b98e9a2c2c27e8a5d0dea14dc39e84e502d202b40ed878f0dd6184c22c832f0d362094210843b03722b5446341b9915e22a4449815985022c8200bc74d057208a412184cf02b220643e3801709fe03c42ba85270a662dc40cec97102b7128c25e8832802f056440c87c7102225fc3ac874d0a560b9c1748017008b14dc435841309fa1e2c2bc401785721d3456881690452090c29587390dde00cc37c89250e121c9439987470dca24c439f8069027a13f4022857b0f1e10f42d58221002e06720acc2b90e9a2b440b48229048614ac17382e915422c3c27e875514ba24c4369873d0e461c2409e8069008a1bd43c78537015a0ab43af87610f8e20a44ef40ad8c22076a051c4cf0eba1f1440b882310161d3c3a487511286)))) (q (q (ReplayFast.packedGroup 6 0x25fc34e822910221d6415482030556205c3a680330dde24943a0871f0042115422980db02d21c6a02cc059056a14cc2938b70856b1a7c41081bb902606ea078c5c50b9217dc1b5405980b203c434f41b792462a82078c269045216d438c857a80b308a415c88230e9a22d4022c2691499008e01180450a4e14cc2bb883e808b08a413485b50a5a0ae40888aa1102e20443a6875912ba090c295805880470bb41d481bb10321f1c408897f102e1d3417382e9004603c415a4023837620643e3881112fe1a6c11482b9102e1d343c1879f022222d4022802300ca091c0db816902e21b941f5886b014d0fae3cf877308a61e3c1f584708dcb02942368453014d011617382e9008a10f65548574875306ec40c87c7102225fc40b82b904521d3412182e705d203c608880f085db0ae411482690376205c3a6824303ff018c45a41bb9542044627c88b4809718ec1bd8ac713fd005e0028007002e14b446b804b0a66149c0ff405982d206ea025c22904d216d404f85330a6e14b429388c70af6128c24a8951014e0dc414080990ce60bb4272850f0a262a8403e802d102e11fc0f38783067e0ed449888a1087a0ea200bc005000e012c02c883f11ae12f414c84eb0e322a8417282e905ce205c408897f16da1a6c33988c708ae044400b88a111e21f2c5a244fd95422a642b941b589d62a8202cc22904d216d415c88d709d61c6455082e905ce205c40888190e9a1db44bf87c704862574295805902d21caa025c005000e0ae402586e5104620843a687dd10262a8458784e509fa08a441f84bd053211f402b82b50486091c37881b502e21f94478862d0ffa2d1433946e585021a7c172883f0dca2db446346e5907e12f4339869f05ce0ba4172869b057208a4088801f11421b943ea874d0f561f2c47d85eb11e205c41238057019611fc041833f0912194c2df46e5902e1bac1a8c6871205044625e869f05ce0ba42318229074619d43b588fb11e227fc0b885a3014e1bd43b98111102e1f543c785bf08b218a41a8411195422c3c27e80ad8c562972025c4cf000a118c00382b9045209a42da804b104620843a688130eb62574121852b154204440b4805700b2139427e82e905ce2b543aa8a5d055a1cf405687b1118e11644e3404b800a001c267804a88c3128c1a0c5eb0ce5012e34d869f045209a42da82b905021b94450801300961d343c1895d048602940b48059014e1b2c1f3834108c1012e3ae8817143a1d3c3a486db0f0a029402546e589721efc3b588fb11e227fc05380a38c52028a36fc28714311b4622784868d3317c44f44675898a1eda32cc09509622a5a2e8c4c50be215e614386728aef2784463452f895a24aa1f3c2690b8e14ac49843ab884a112a15ac229056a0eaa003c00709d20012176c4a315aa11ec176807d066e138c014868708560f9a274c6bf1219001600280070d1e1b1226bc4f90dc9001648589ed00091086218856887db208c1358802800b0014472408b8026290c05880590115001648580050d8a001a1c1c33f06e2004c1d6416f8c6e2032002c85902de00141c183ed0d3e0b9441f867d16de158a1fac57907ea15d21f6c26b0d3e0b9c36481e91002201c40489d70f5e1e143e385c70cfa235c21080a7126213a42b983ed09a6135c150877902d22b42210c5630d3610344ff85690262104c450896f11f5104e00980a4870b06bc2f4438384d6001434f816f08c608a433e838303fe235c330845710021ffc40487b113ae1ebc50687c70e52121c244817115050e0e135869f0d361b240f48801100e20244eb87850f8e171c46b83831142004c052896710dd0e0e3648801100e118c1d18383118e2b2c1c241a9835209721c2c69f05d223ec4ff8abb15b10e0e36487ff141a20043d789d70d3e0ba434d822908ae1ec424387290b4e0cce2e7838285db03f4028807c800b14b40b7846305da001446d42ed8a5a08fe33e88d6843f08a419941ff907e2de4463416f91ca05bc5ba885905da22d434f821f0ba2236427d84f7070905be0b781ff10b208fc45a84fb09ee242c1c2c06304d21a7c17382e90d3608a436481e9100226144eb824502e205a42bb86f113fe18dc1c28702847f08fc45a4333856e2c2211fc4fb12161a7c17382e903d210820ffc1ff0cfa21720ffc23f0666104c29b84cf03d2196405381fe82df05bc2978859116a174634f82e705d2242c364857710121f1c435452f899e08a429c8537047e216c425826d0d92018c400898513ae11cc0268243048a0cfc15a81670a5e1a7444b85c910a514be29b852f014d08fe11f83328b8f08a415b8a60847f133c2e3890b00c609a411486c91002275c11f82448b8f0b9c29b8539082615de031826904521b240f48801130a275c1228169164d05be42c816f05db22d4485869f05ce0ba40f482ed08432d0c40487c70da105be0b783338cfa22e20b7c16f0665104e33e89108667133c48581ff84d61a640ff42ed84d619844a3804c83d309ac2e3416f8a66231c0b7827f107d05be1728b6d107d03a615d81e90551029e17482e712490296209841d075d028e3158930800f001c439405f8d3e0b9c17486930ae621ac15d83f71265005e40b88110eda135426980d7054e1064598878e800f243c00b829d000e1a3c02f82670146214442784eb0a5a1c6455082e505d2) (q (ReplayFast.packedGroup 6 0xc7a49bc6330d3924be0418a14925714ec24449238dc60052484c8971203020c50048978a761a7a434c4570a52122242ac4f914f1214e35f866e907b1ae433746db8be61b6a08bc2f715d9045608a81170d3d20ae13f809513e920a604a84ab13a9209610c81b0903f086c0d8481b84fe052c18b480d828a166a405c27704a1200e20884408fcb0d0c49647cb89e21a4a3dec45109e211b23ddc4f915411ee6252847e8837106c2e943798a860de424347b78be619ca2bbc1710aed1e8e31b86f48ec71984379ca7f09150b1616286d30ec5185e22886f28a6b14d430b42c38da61d8c16146f380c61bca3c5c2e916191de6228846c81f303e407a8a728eeb068c17982628b7326143d885b908d51dce25487618d86276a3afc5a70b521b1a2bbc34d12b6091432985768ebb1e8c23943ab878a0eac1e447598bae021c3b84755869e0d2449647518ede20423a7c5ab157d1d2e24f847c8e8f0a4c39fc079049d1cce245872f957a175a395c37f0702249a394c2df05c200b238ec45116d10ad615a869c8e3716a411587b08e2709ec12e46fd89461252379c2b909e2090c4c4846c8dcb1ae40c8437588b20dd424546db834e0a140e8461b88fa11fc08689be8a7f203c4a945318b82102a295c363002d107e29f89fe86571a1c56984e2855312642188a02840712d44b8417788a213520b4c04f00f9054e0238858829f1b0c338411d82a605da055c44f13b21222023c047004202ac0a7832b0c2a130c25a883f116a09a415c82290a62205c408874d0eb225fc4ae82430a560aa4155869d083e05a402e811d04061be401986cf0e8221a2298c2b904522a8428085030a621bc449887e50c3618b43e687490eb225fc15482ab0d3a107c08e82031249186e114860d0e9a186c121805d138d18363ae88230c190cae0a782b9045215b417482e70c2a130c25a84a9097e20fc45a88c711420114031854306561d4437a88170e2a1c845508a430a0604fa0a7c615098612d425484bf057208a441f88b5118e22841348045089e0cac009874f0e921dbc41186db141a1a7c34d848705d20b9c2e7841d029d07a60fb82268157011c01086e5057208a42b6890b04d61dd45a181e910021ffc40989d70eb625fc550821f07fa1bc43f2862d01561836154860d0d3902ae400881315420ff44eb826b043e0ba4173886f0a7e2cec05546e5808e0ae4485826b0eea2d0c0f488010ffe204c4eb897f15421a7c34d821f07fa21bc37886370fca18b22e3c65f089e24e20ecc14b04fe0762023c04710b1114e4c6879483ff052c2ce4047808e00840ff890d0c2a12a422988c68657004c227806304d208a43cf87130e9a1e3c23780af048a171c295834b065602144b946cd8b3a1684213844889ff1f743d584fe83ff011c0ff80208c2b1b0c4b84577931211ba2a3c6c3169907fe361890d03fe231c209c4a912e107fe361867b120607f445082290e0a07fc47881710b4a1dbc3e8895b050222d425a867083ff1b0c382867b12062d7c5a688fa83fb1b0c25f8970808f011c42c416f8aaa154401d40d78aa21252023c16f0aee011c010408b80c6290a026c0af0e46044c09f40478452242c48688a104d6197c40087d3130a275c0238453118e022c4788171048a0134255849f03fe20fa026c26b045205c412280570cfa235c38888b51202256c27785a70b520132045c453118e09ac450865f1002275c2b887ff12fe261440488070ada19ec33e890311ae14fc2a08abb11f6022c255849f107e22d42e381fd0a8d022e33e88d70cf6240c2938229092e12540418399011622d422880d70d9a1ec2045c51708f616641b48448808f242c13588a10cbe202438a87ff12fe283440387851002275c00f82290ada1a7c34d82e905ce011c4638355107e171c20986f50df21c84387813f01150d560a586fc808f1a6c34f82e90f5e22843828489090e1ec41ba841d0cf6240c30a8355008e19f426d88d682df0084372816e81af1144114805d01ae1bca388c51708f916d625985b48dcb149c485890d04d6114c463899504521f4c37288b5094e19ec481867d092a235c1c884510fe623ea372c5170dca005c56588f1067e25e447d44538a7608fa0b7c57702de00821f6c0250f250cce26d84d301ae034c277892c856f08a415b871a809b08a4295804d048a24bc52e416f921624340b783ed0d3d05be172816f107e052c260827f06360b6c16e851d088e16820b7c33113ae05ba198c801168505be1d189850662231c0b783ed0d3505be13585c70a560ba41148333014e21bc0b788b500c609140b48453152a2a1a0b7c6e515b205bc47843338c6e2b62198c2e904522d0c3ff8a0d12fe1a6c38284870f620cc4199470588ae08fa2a3c6ef124a1ef42a3845112620d2c277846a8e0712ac5bb46fd89562a2a2bbc57700411b9625385b58a2e28422bdc4a7125515de360890c89ff0df4238c5d30ca6121a22ac4ff07d70af434943a98f8a2b240dc8a5c83d7208c413879f0f561f1c5398855053d053e37a86f90e861cc40a781eb0441064e2d781930ba90086010887286e716c431642ed86e62a8215ac18f1569036e228846a80b30d942e440238cfa299a010c005121d005e250847a800b00144724007898a1daa002c859000e001400b80230e320ae415a85390a6e016427c8aa11022) (ReplayFast.packedGroup 6 0x2eec61a4c3f986e30f601b800d00121a1c271864901ca00a41b583b5077210da61dc00d0012138c072802906d630e61dd83b5092930de2e08039001a1a1c2f681ad06d630d60b2802b03c530ce35f8c1298631a1c617c67d1825306660c88ae8e7f0a2c39f4c2d8cba23f2615c24d04a630a613c807e984f2454465853311d1309648788c70a66239244fc5d9113e0df44624c23918e1d3e48788fb120623e4319874e96cf243c47d8ab9120523e65b388fa91df23e447785ab11d9308661088cc983f307c4864c2191d6215445d4c1f916a242c47284f915613076464853311cd306e4f6869e983313e446f4c17849a094c147807e982b16944a44c138ff22432608c02900560b8a607c1950c6a1752606c22305e60c7a605ca7908d6114445e43ff86ae0f0c1ff833c979b00b44aa8bcc834305ec0d04c0988122552603c1870bde1712600c18304a91ee603c87b8969717bc2f240d381a62d2a5fdc5610abe00ea357c6b1180209942f08be28d5715842af86af0d5600ec0d7826517f6124c0d54c0584b617a2601c09504fe098a2c0c4a1174101f623f87eb00f915f62c0857d08f51ab64b08bfb05f61ab443885e89803026c5ea4bfb92c22ea45ea8bfb001d258617e896097ff026c17a826497fb0bd4179887097f70e5c2f44bf98b4215442244bf784fa268a5facb8d15292fce56584a1084e1fc25f8c8850b8229925f7c0d100a925360d68a6f0bd210d44a68ae9026200ec10b81810c0d253621a813312992fb611281e297d70bd40ce4be98c86190401d472d8e5a1bb22f0c5610136178424e4be784ee2bb25f2c1ad007619144b44b11835e00ec3228b1097c706bc5f0c87109392f7e1eb8437080a0cf2401c3ad10060ec25c7c277171d2f76016836908f5274e01481030892166a0c5cae100fe009c0c5466584de004c33289d3015d2596137801312c92f6e0fa822697b312dc5d5847c97af06041284bd58c8a191c01d4bd3831217225e8c20d044d1e8e31c87a2979f09fc4fa4b638c662d8a379c44f0de619725e6c075049d136627884d8950f11442738a86979701dc0164bc98bfa12e45e3c2850ce52f160cf800e9787069c59a4143835e097209ac14305fa024409a4ab98c662ae43fe41d783ae21ba5adc5e516b6179a5e0c1810b912efe00d83c0977b16ac4904bbb835a067c30242cb85960b240164bb98bda285a5dbc2ef04b92ed647384e711b10b0e0f782c28a27144c287802c97670a0c5b64bb1886210d45384baf92c6225a1dfc5f107860efc262801a971b09842f38b8d0bc92eb61bd843b075d2eae28a851900591a863508a8f16152ea604c826482fb05f410b4ba7806a00e41cd8ba580160272467c12b119d2e8e2f685e497430e3424a42a3854613525cfc13317291cf639e8a5c973b16944904b9b8346291a0d0c1a103a12e660d785e4972f10c44f24b958a9600ea5c9c97f0eda1a7c34d84d3041210643f648cf80a6039209ec13d115a13c44674b9188460ffc2254b8f834609725c6c12f129d2e2e00c81d494db086c01d464b8136125a1f7c65307dd011e0d9804682a71a5c0a9400584660012324c6490072192a199c45106650bae16082ea808f1a5c02341538466054a002c6970009185e114861694c716ac536477584fa1dd2388c49f0e21277e1098a62867710ac19d416182c2277a5c4c3c5084a0f2250bca1700752e1e1438006970b09d417b825c970713e45b58a78970300240c08ae096ff015c5bec27b049d2dee22a886e96e3025413c826096d3002403e4b6595c229940048a1c96af14dc4ff4b5380f20a3c1284b47830e2d16144824c96870a6c3394b3f8d722d0259ec07909012cee0cf825c966f00240af8ae0966b0bdc5234b3180ae0acc1274b2b8c7a1a741028b0a964f002c03e434f869e2ac2586c27904992c2e2d185d49613057c0c5433b86760e72582c4b715392bae22b853b14a92b1e009843e957b1a7c08f84889577113c5584ab58a061a4a54cc501069611aa54bc5eb0cdd0d4e2dc835294f729ec2444a9584fa2bb21a3ca0d12fe0d1a545c18104a52936411879f14992a0e55687ca923b17bc48e4a6584a2013c5704a61827215d20e4c2650392097a4a4c65d129216fa52dc8010ffe1ebc4bf84d30c161a6a52bc69f05ca266a526cb6b08d5290e03c847c93670bbc13a8027144e03f408182b1062e1a2410589b30499289e13a824e943b0984412825e8fb3042c5228765801601fa167c24d059e0b4401647598fb228342388487091a18ec329845908b61d62238c7d9141a11c238fc4a308f506f622e81bc8ddf138c345812301f6039206cc7af09a605dc34f84190236010407682090dde1be4492871f0d9e2bac06c822f0f610bae15c82bf05d61d9452e40f3837215cc2ba843b01e624ca50dc0250fce18b250cc3bb1489285629d869a940303fc07249eb8c6217a24efc1f303bd27661a68ab086070b641818103049d041e083814c93ab09f41778aec8ef712fc3bd49c7944e11ba2bbc0630aed215e04d825e84071b0c10141b7836e25723ebc01310ae200c1d64577869a1f5c2bb49898d7a12fc336497986fa25ce22b8529090d259e043853d053d15062a0869e92c3026c13249538a8627fa4a3c2e50d3d250e106831e9257115c495493d85ea02722bbc1710aee19544ad4939824a))) (q (q (ReplayFast.packedGroup 6 0x27413140818d0e00dc56980e3025a072404040e382621bda040c687025a30c4341808106ce0da42e086050a7e038c5ff855d0136177c24e40e38c0a00dc01a864f15a62f2c63b80e309c6153c627480d983a244a37bc12b09c5080652588ba810300d42e080810bf630d400780970391020601a85c104020dac61a8029001e2b7c071809700aa266c04042018b820eec1dc836504023114627432f83ee0b8a10fc21f065d08062a7880c83b70ab4155820103b503fe07f86f69903071c18b40e581ca00a407d836b18ff0eec1dc859a912722c44548a55112529fe32e8a7f053d05d63968174835700ec0d5800e98fb1a1c6094c7b89f22382328c0350ca131e60c1824c978b0724523804f178931de538800e98eb0ae41564c73893231c6027800e98cb0cac1294c61835e099262fc55b0aba31763e78bb1807606a40074b0d87760ee42cc4aad98b62a3e039800e9433138c46781c8919b23ec45088c71412240a433c8fb0c66240a380c701118104b63458687025911d643388cc84af11d450c412d825a137412b460d90be21e4022884489bf22e422788ca877b15245ca852484af30c42e0812d09ca0b9419f84df0016003419c833706b60d84341867d04ae17ac2fc83bd151e318c5f7890f10ce29e43cd879f12fe205c43985890c1a2222547cc5d09290ef627282e5172a09ec61582510566015c1de875d8d2624321dec81710221e7c4bf847311662ec445d42578cfa1a0c2e0840909ca0b9419f83bd0eba181412b8a8f155a30dc62f8589954221ca12bc6830c92125424e812f18de095c12d80950b12007421b81cf041e00ea3aec5ef067e13945708c630eba313a570cc671053243c61b886702a62aec432475d85ca0cfc414849d04b627ac570888d10ea0ae43ae4ae198ca197242dcc6f09390ef62728b950a4a30ac1de8829093a095c57043bd82ca2a1440b879f0db20ef2420cb0d00fd1d7645b888d10b6210443a806304d208a43ae4c5f91722aec4654bb1926e22c25cac10b1729137e618812d0812137c28386831762170429f8c569763144423c83670b821394628860510162ec44854c518bde141c2e084090a7e313a26fcc31025a29141da83b90bda1a0c26f4c3790fa310455844df8c920bcc17a84de97df21f445d815310c92ec6486865d1002204c5cfc8731542222a26fc4df086e00ea5cac10d04a528164cb8a788adf09e4128442392aa093a1dec65d116e29e446441659172232c55d8910825b1a1c345867d185e170417b842306d204b429f8c52825b30bc211816505ee0da41b383bd0b820b94179853f025a28142b78a8f121e2e5462f4a0585e617bc01d854b189d04b62e083690a7e0bcc1b38361077a0b940968a05151e243c486865d0ffe1b644bf88730c1a240a502cc51121a11dc0078a0501322fba096c5c106d214fc1798361077a0b942f7803b001e313c096847718ea03442718055085e10ac602453f84ea14fc126460d926e221c11482b90c190446088869296c7113c5b1442385e60bdc1de8c2f0b82059421185eb0bf217dc0d88401176230dc5cf8c56986f0a044af824d16ca094418080b914452ec62f585f90362192414085f70b82138c1958251186e315c361897109862ec261bc4e3007630dc2548a1d119e12440148c4d889a10da211c2f70846149c172890b18c21972211c2f7077a30bc2e082e518d631cc21184e301a231c2211c33f15a6108c20083bb0bf6313263aca0518c531ce61785c1077a31ac1728c3918e20344271840188020ce41b54c71921a28165028b48986f125c61b8494940b20043ad8873140a222a637c0950132003c2668337092931b646784e298d7311413a840104a20cac2714c698cba319e446891302a621d2632c7ff12fe1a744874c63911e24540a9887690cf21fc0a9886698c31ffc4bf869f121d2a3e48989051146232447e893706fa2a3c53143bd806e2b4c1de4c5f93da180262ec4a9189d312e4398153111504b60968c5915a6108c6254c5989c60cac23e4c5584ea1f22628c497092a00ec61bc0990726003a5e5c3b5073504b601b812c87370cdc1cd4bb184c2014c04e432b80a231620cec17f03f505960b2819d025b04cc096832a8c03309434f43bd826604b4271417985fa0bec01d41658d1630dc3418c5507760ef41da836706c61a1c01c8037001211f462c8bb118b605e42ad854b02ca313a0bcc47d18b612540b28c510c010596004819f04fa09840b281791796027262dcc4500f605fc0164bb194e22ec421784e298b303f40724c558d161a0c61b8c310b820da46228c5498af17e46274c558d0e00e40f180b718a717e4628c203189f008444540b78c0a2eec5f6827d04c2007405b80bf08f92fb63028bbb04fa05960b28bed039d078e01c803700121a1c0d681651762078c01380e509c610ac2178a70940b08a45024c378d16003419f8c310b8230dc1ec842b084610b4078836b077617ec3418c45092a19f4626cc1f18971664182859a938f271c32e4c498b56175261fc8b5187b113c4634c37986217043458039001a1a0c61b8c3f01e200ac61e85270d0e078c0b2818f16cd311e4598ab9116130fe3458c3100721a0c2e0833f187e156c2a58687186a17ec1b28c450cfa307e60f8021188131164aa8c4384ea0932620c87f089e21f261ac00d06d6) (ReplayFast.packedGroup 6 0x1cce5a781dd83ba1cca4cbc99714e5202e0c3880a929b026c01d4907886610bc19e800e8c9b00dc01a864c839300ec04881c888470a2421148ed844a0c5a471c6830991226e44d88ed115e0c4c46041f991022d720e7c1f903ee073a264c67d099123560c18c4491471dd401d48658f7220b4604873e8993219426488f090cb24341a8c61f06a104160818105049d218613e82ef04c5216e1798b9a90830a2428982d518f120b625d8a42905308a43b7481b8b06052c5df42db85b61a52233c7d313ae119c3d84793801201fa11dc23b138d1d0e13e8b3b0f9e003a29bc23b08dd140e3158b7a87d7140c1f542178a6e14e422a8b7b14ba085c34e4731852a052c19046f78c760e042e941dd831e09720cec1dd0339192641588608b9f173c243458b93fe21bc34f453f92aa0c6a292c275071a0e245f58c5c89bb065431e8b0a85830b0455a40f98a0603e434944c9921e132448542b5902e20443ee897f056a3122264c65d0992020434387ff12fe0dbc1728a47038a1722264c68b0d0e312c32e8275100e1ffc3ef897f06de0b9412e818f088323ec3fe8902886f2fac12f442d85ca27b41b743bb80e612021dcc08f001d0e7636a879307390ebe135826f10590e761d683af07e61102062c50701890dbe433869c84430a2c5e642178c7a1bd20b2c6f50e860882072c633157d02fe05f8409010203942f5836f0a2231f2096c5eb18250396341867d01020e7405f86870d160394609800b0812139419f85c10bde0d840968ae1172a25544208956825b0cdc24a83610bde1704204890f189604b45ca84ab0a4904b61b085ed0b8210243ec8956810319f463e867d0d0605942fc80bf0812085c3458081001a170409683b90a4a1b0c140897104ba16344a181b0877314345ca8c5682cb19f4345808106b60cdc00685c1042e0e7405f840909ca04b419f86050772242c0b283bb186d0ef656f803a877719746228801102616221dcc49d092a31bc204850d0b1a162c016822504fa0c7a10bc0bf0a22085c63e43b584f61f2210bc361042d0dbe2f585f106dd06de42c890d11e2222c439883f02e209a40db431d863a19a418b439d89ba02fe33e86830d16085c34380bf182617041af80e312aa29a2071c90f0bf2312a06fc4350c9d02fe10b812d073a1a1c33e80bf06b6304a05fc67d0d0e304c07183390d0619f400686870d16138c0058337067e17041b0835f10b6037c60f85ef017d037e4aa83b904a6093406f8c2881c7002c19c86ef18fe1a1c61783390d16138c00586ef066e0d841af83b5077600dc07184491332166c56f84c8877717bc2e08683077203ea1dac4e30dde18141da8a010c0a09f46408a468773280463243b581c607221cec67d0d16085c3438c130d0e1a0c29385c106be0ed42f7839c876b243c48589ed04ad0e764878c4518950dae43281711095066639881988627113c52a425790ce1a6a0d5c1ab1169085e34580e481e30b1c39f40c384a6030c12640bf921e309405f40e58cfa31f4040c67d01ca02043418c5301ca0da42e08c4481cb02042e08683025a03c4015868701ca30442fc828104ba2f4418c86c318ad03962fb8a450bf217ac2e0828d01ca2d943898adf18d6085c0c78527040230f4623421f89861d8210bcadf18d6149c61141fb85022b3a0f2c44f0f41078e0d488b08357243427c88e4835331ec47f40818cfa1a0c61881a9010217b46288a448353242c341808109ca30c409681a9148a181428985070d8a1974400822510262434542827d063106a612b840909ca170419f83b506ce17ec0d481ab092a152462741ab876a095c20483bd092906a66228828810319f404040e596da2d92062c4b7148502fe05f8c2d0cba241445188b716c6232205fc8010ffe26144bf869b017e18cc47f88c31162215447040bf920e23144718855116502de218839c8103020434386831862170409680bf018a039430281ab04fa1f3c00781a9016d06ae200836b00521814487890b10ce0792072c5c1025a039404c800f03c62b4c01d82170356124c2488c59187503966308a36818b17b461c8c5f04ce149c487886711aa242a05fc6830d0e30c42e0812d01ca03142f7890f03f60da413e853f07722f1423e821f0d8a132c05e808f017e30345f6800e843f133c523818f1216197440387df121a21cc18982b9043e189c48143b9825a0724062421f88c615b425b865d1002201c40989d70fbe2434439869307fa0c4c10f831584da20fa189c8890ffa221a0fdc90f10ce10041b580290392233c271852716a21a6a0f2ca9b0a4e2862062c0e50d06020461885c1025a03141b4853f01f5014e029800e81f7312c48740c58c0a0cfc0628c1f04ea266c63582510ad610c44a68c70818b0dac20280290802181406288cf09c6149c2a58bcb007606bc2f4863104ba099c13a8c6711aa243a062c02b18c203144cd803b044e30442a5881b04be1324189859a818b318401d854b0b32167c12f80c50991039634180810d0e30c42e0833f06ce17b42fd83650c9231145f78c6318ce31a423a87ff157625fc27c890f10ce1a6c29380e50042220a072c3b9076a0eec09681e5161a138c2cd843701ca03ec189830d062a00ec029802d04c6084c0fd41e587720eec5698039085a2c342cd814902960c4c1868315005a07ec0f2800902c6)) (q (ReplayFast.packedGroup 6 0x21d401d48fd82822b0a47bc4bd0e6523ce25e8293122e02fc33948eb8d7225d2473c1a7050a2fd2460c6bd0cd9062e0c587c89137170c6094675852619d2446c431086a178a444c8c7187e121a443c873116a30fc2bbc8f1107e21642bb88a090f30e3c1df4875872a24a2424c6bf136d196e577802c8a9f179c2f1821b0c9d10ce2f38a6d0bc510ae217842b0bc50ad62f284330bcd04a627081290a921a2c15a44c9897e1c9a094c4e10cb61a2c09482b50a96153c26488729077093c0168103064120360c482528e670a6c58f44e18d06001e3438c2f000e1a2c15a855d0ab60a04406881b189e2784399848f092619cc2708081067920361408b1f091e228a3cec063048d184e04a82870c262db23a9c1a303a51d4647f8b2f11e91d3e2fe8ae08e671ccc4af4745895a1c9a399c9e50e751c9e1428af48dbb0254518461393ca0982306c4f90a661a7c49d8a728b9f113c50745ad83121712003c65b0d16001a2c5c285163d153609d857489fb13142fe8b4289930a34361861517d609742c18943007506a62fc8752800f001c45b88c911fa239c22786831226132440681a90b4623cc33e891109f201fc52687a90b9e1a6a0d4c0070d06244c46481a910ea239c33e88b7089e23f448884f904ea11d4410883b0e4d01fe4c28b82800f06a4439867d0d0624344638ab5121e1d3c33e80070bee01fa23ac985102623ac3d841e3830e29920d4c90b0253223409481a903c6221c2d5888883c7153447d81e308ea1b0c591815288eb168c47843a582a60a5c2fe867683c716ac30941a991f62234094854b0a9e06a401d8c4110fe07f443d837d05020bcc39941a98cfa08a444681290a4e22d40d488cb089e1e543cb831303fa22920d4c2330a9e152c2a68527116a1b0c0d484fd03c6162c1d288c10bf211d22c5cb010bee23da0f1c1a903c617e42fe83a5118113f63618ae303c60a5c33b8583097e007401d8223063e27940e943a58452113c47c879c83c70ae4114823302a608044de860c835308a461f876f0f6220444108aa1058218ac280858b121d04a644687510cfa16b446188b111c2221c3298527046606a447f86831332078c27e8aa10252205c44e879f0f5621541d284868b5b19f444588c70d06168c2d58233004222d429386dd02521d142fc890d0b5a239236ec8490466008436e85f9121a16b6119887909f216b23a2c8f51832226c15c87450d251b7647a8c190dba20e23a8c8c7111622d433e890d11ca113c3a84129898a00642fe88150ad604c40948afc920b17f44da488d856a23f4504867d056a22344884185844a061443b488d8d0e0ad445b888d04522324227878f10461dbc40888fd120a1a0c48982c1126e254c313862510dd28262d5872689f7019427d846c9367019423640d988a20362375c6390dd5180634b8c4e86731a5c300433786720cda0e4cb8f0391206e0048a0889b3114426c42d185a226ca19bc33717e1075613a81d484e70e0413945878b0e206a4f0c27513c1274e08589d2808f08cc0234b63871a2fca5b0c5ab181d29de2738a7696bb08a463a41358ab204d25a2c27d1819076625581d8960706bc4384a8584ea28f23ecc4790fb11d4611484f90ea22a8243bc295171520ee2998afa8e9301040ed42b58cfa0ad2185c24310521d2215ac0e310760ad4254867304f620ec07182b5095219cc341828501f50ad6140883b18fa038c3378877145219cc2588b21003a075415a8a090312003c2e1840106be2554016824f01fa042c27141d5830e2d1418581d490ef243441d8c7d01c619cc25888b511ca222c27c8873173e0ae411488170f3e1d3441f8063048e2c0c239483b81c620ec43b89458d86267a43bc8c701c631f441d828d107a21dc03f8b870e9f1a1c3a7407f851a22d441e868710ce01fa475ca85128901fe47281ab184a01fc41f487781c620ec1468847907a243a41dc0e312ea1ae4361883b111e23fc45c88cb10ee24546138229089e2d7c423483b9076231a2d6c229089e2a8452688170c02254c3cf878f014e10542d685af0d9520ee439888b01c631f44ba86b90d8616dc45a88790d0e08a443388ea83c7078c41d86dd8dba2a82475c8e5035630943858a6a90f323ac45d887909f22a8440b879f16d630825a8cad30b85001e1498006961b1b0c4ba4ae38d86130c5b0457784d215da03fc1eb14d5014602880fd00fd2b862588b4291131a1c44449458cae25141274abf8b460d3422940e38cfa038a504c09914392666010888691ef054c47b445388a611aa0eec5f902a5038e47d868303ba238c0718c7c8ca300dc32843bb851a2b3a0eec1dd11c631f404085f917a6144c23d84bd07761c7c5e0827b143a027410bc03505ea06c438941dd8d06243447181dd0ee6243c343886711c631f42fc827b1116240c45a88590356085c47241dd8d0e238c63e85f7121e219c13d88c7120630fc45088f9141216ac0ee87db05ca26623a7c8c7187e30943a742b584f60ad255dcc710f91077639d808303b92ad634387f89497187c4814a478986288a522c7970f2927f61a6824f049a015c0b389fc946f057c0074a1386fa284a4f0cbeb17610ad64f08b64842f0ad434982b3049e015c312862708aa297410b88230f3e1f7423681930651085e10b8afa9433141c25a8a01817e11ea4cccae30f61) (ReplayFast.packedGroup 6 0x1ec430784d88393261423583fb082a072436343ff91221a2c46e43c7835a2e3412e418b8f92013c0c543c38a761b42100c2010d060dde1bb875311510e1e3de846f06f722941a688f486ef1d4c578437381de0b0a1abcc7900590aa625182a912a102de50186fc80fb11fc03e804f0016254405b8498860f1af452343058cb20c145b642ff831200b2169c37706f6249a115c4ed0a9904f609e88db11d2139c45c41e58ebe0dca0e4c71b045618b42d987b082d723ec2738529127e13f4450406d850e14a40f2890d09d601b427e88a1011222d449f88fb0be626d2044c2870e8e2d0425e8b530ce60714183406d83ca16dc0b58903050e01b4004800d01121d1c5a0807904a228dc1834089801a002448684eb050e14a445a8681121e022402b824f04a20acc51b87cb04ba204417289c4811329cc306879b05ca28340e4406d8b6e079448684eb02d60a1c04f84570a521f2402b807900da22d40078a7306461e6c3b684d309aa29cc3cd8a0d0b9e0a7c45384170232022438687870c520f4a0f2c16b15b10726143873b0e26020c56e88b500f20bfa0d2c5f311cd05ae0d285a5050e115c29484830f52072448783570d66288c0758a1f1682051c45088b50f3625e4273834d0c4227f43b688fb03ca0b4c26984d50be6222c1e7862310b205ac06943578c1216dc60942ff94921f220e4c8210f52115c294869f05ca29ea0d2c5b70c12304c2418985028e1afc51041a18cfe222a0a3c4cf098a12f445088b5069a139c60540c38262108a046c9f3123a0bd44a74007828e001c25d808d0342030c14a8a3d00da0b6461581c51321030e0d082d9028e001c25d808d052a00640e48225044600b417f806d034a003c1ab80c303860bd413142ff852a28f20e4c1a1150a051c43b8183005a0a5400c81d303420b64003806d018228dc50781c906ad068614a81a100ae0bfc127435786ae00ec1c383c285ff068402b808d052a2bfc17f899a8393070c0e441a1800e12bc25d84c1098a06820a3c08d052a01d40a38afe83930bd447e41a1916a242c463865d089e20044c281ab08d9001e046893b0aca15ac046849b078e15ac00c8295011a032c03680791276068451f81c90d06001c47183ff044a00b422183d90792102437743ff878e023400c8a3f052a032c03c8683000e238c03681a103a621dc0af800f03060e1c1ff802c878f068400c85f5071e0f1c221802d0306089443b41c98e4e0724046893b026e006414a80cb00f2015c51f8a3111ca1b5c32e88010ffe228c4c28a0d13c222a4455848512e51b5e45b88d911922ed44f085290dad15ae0468019052a032c03c80570ad6205421884270bea17f447183c1067e20b2451c801101226143e389e10aea04f445c482d921622d44e3845111ad15ae046893b0acb0504451443980da003a211c5650d0615aa0e4c019052a0234065806d00f206840d2800f127605040e483871145072600c8295011a032c0368079034206940078a3f0392235401641c986ae0f045c8833c811b025404641a1852a01d405cc1471631023604681a10bfa238c05c8295003202440478423105a015c03a80b50872072450488bd067e22d44858753138d2826222844700760bcc57648bd803202e40d084230bfa020c1e083710de510e616c81a5185631c40c181cd005a0c5c1ab8beb070e2c6a0e4c82d016a01d402b8423011e02340d085fd11c602e404182950032282445e82f708722cec00781c915da0d5c1c383c0905b108c04681a10bfa238c05c8083052a2c6409b814b1461108e05c807908fe108c204882c9463239451888a9116e22ac526c7a710d128c64728a3111b223245da85290dc221a2518c65d0ffe28345614a09916a242c4638a6714fd1bce45a890b0de6231a45ec8e5117a197440087ff130a28344f088a910d222aa4f0c753149a11b245ec8b711b223244348a9f14ed1d4e228844f117906960bd82d9182d068604880b9052a00640d08a09034a00ec1c3808f13c1069614a80190ea5068605c8295003201b403a80b5034a31c40d083c5070e00ec3a9c2230ea5069600689e0834331c41ab8955005a0894518408d81720a5400c85f5034a023401d838f078e10a44f9408d8bea0a5400c81a1017202340978141001e2c641c58075078e0f142028aed92aa23b40164adb871e0f0e22183c29587235c4728a6f90d2231a05cca6f052a02e405e880b15862b6c35a8ae38d02304a56dc2f706352b0e5378683095e12ec26084c501060acc16c8b4910021ffc4098a0d1586232c474886911b52b0e09e869294df020c26284c1097612bc46388b51216113c32e87ff141a30942444a4d827a139c46d4a3183a6096c18b4a0f807200d411181d313ca0c5a504c29500322c641e383c5028e10144aa8c010059278600789bd82f6067c0e849b595da069c5c64999851a203a4a1c6250c4e1bb2494c5f314e919a60d68a6f0cd209722e5c1870b9507ce0f981e0851f061c147824c91c3069c5a54411812224a2089c34d138d028627c88010ffe202436c8985141a1f1c5648a730da20a7c2b985750822044c0508aa890531694414488991422b6c444431391c222b444c8313117d24ee14a8b1c87f3243443982b911150fce1fc83f30ae524a613c825e83ff12dc0ff480d92aa2032489c2fd13c910ae2158b5090eb))))) (q (q (q (ReplayFast.packedGroup 6 0xd0421088d6837f0e9c14c86bf0d861744017c4bd068223c414d87bf1142007c36d890f121a08cc6258673057e309447288c70b9a1d140df87c30f820bac409897f005e00c430f86290c562c3c3748a6a837f0d0447882bf0db63094472890f118e173404f81b90aea06fc09b863e85d71f0c3e0881312fe18a434989f109da0baa3a2c8e5121a13942758a0111ad18fe15f80cd01061a2c56141bf8f561f144118ac90c3e18ac53584ed14ba06fc3f480310c7d17461d386bf121a0afc36188e5118e22d442a807f11e20d342e888a080ff0e9c35f86c3035622d415f86db184a239448688c7170e17ac03f87a90f86222229ac6890ff10e9e36d890f057e231c1438b41152e0e9c45a88f111420d343a2890d0e9a21cc29a8a4711c914d629984f910aa1e6c4c2879f12fe1f0c40b869f09da06e4349853505d51d3636d8745121a0a1c54b88f1074e22845a088b5069a0afc463890f13b6130c47281ab184a2154036879b130a1e7c46b897f0f86205c564868b00be222a3a2c287152e23c415f88c7116e1d14036823e8e8b0a1c1d38a97057e22dc47888a1168222d41a68c3f10e619fc44582290cf610d6481867d0b4a10d446b46db8db61cce33c890c8db71ae4309c2990bcf2a5c2acc8f10d02292a219c8b511ae243447284eb130a000c4f0442180da23c215fc28709622ddc48f84210f9e0afa210c4b1123e0e645bb81330c250fe65fe82f50bce10cc12d8be285f30b5c18b42bf90c6124c57441c98be2072209cc8b5121e0be441f82bf0be617f42fc88fb0252228447885a311ae1c742738451131a1fdc445867f0272243217cc74f116a0fe446b845109ce12c439988f10ada1f944c6855911f6168c3fb888b1766247c5bb82f908410fe6258873318610afe1428233116a243c2b6883f10a624340d587451142007409c88d702521a2c44583f9173e08a440b874d0f3a059c36d41398a5a1c743cd89850f3e25fc3e188170aea1f2c09c82bf01e505ae0b588c691ab19cc464c68b01c523162518bc6801b0a6c46284b9003a128c2f9800c853712f414d87b6839307244f4418d834a04a2006c285034e1b6c4c9800d03ea0632083c3210632049c083487590ea003a462c2850f6d23061cb85e2917b15b409e88a1157e23c245bc30711c9104e36184128c2f235c41f88730c2e222a453c179073229c22cecbf90b391fde11487948e5f0df43978a548edb097c12e876d0fed228e04e821b0edb00240d8451b8a360b722a7c8d308a222c2297c8c3157223120b2c62302c910d6273845280ab01540074097812e003a0e4c4ad0be20e44297843503910d7e04d80950132096c0d781ad160600ec007835f0bc60cdc5e9833d17a20f5c4aa802d020a0c5a1afc76d001e00ec5ea85dd0c82241c21a85c50a9e0d7c24a8bdb0312255401684cd02920c5a3b6c00f00762ee41ad8906881f097c4e181250fcd0bb622b852909d60bb4550881710221eac3b6840f10d111be5a7886883e30c5c237802703e20ac43458adf179e023c07341f783ee11be5e8825c847b256c11e846e912714742ab45af829613042d041578b5e1ec40ab85d6912317e453a407580ea09e4127407180e2003a2abc2d9082d02c62ab80b0911b1afc591466d8d6e19b243bc2ff0499196e18d8321041e089a2acc5f315c102ce2fb865a8163156401d406b84ee26d2006c00d16b500fe05880b3007e01aa41dc5f712e9206e32089688d3309f44fa4579897a15e2333c29913150716261866709060712148c90f0912219c4b641c585220b64542824d039a071418c869912bd0dce3e287c30f3e204c1c38b310f95036e14b8af701b625f443940db8cfe1a2c14e88a116ea235c06d8325121a1f943cf881715920b0c3e540db88a21f143e1879f10261ebc06d8a990f960dcc26a47e591422b5c47843138f561e7c1bb831313c2224a335c4b10cd6128c5c085eb0252199c40d8b65042e287400781890b82124419e87e710760bdc3f2483b8e2620b65e8831e8fcf04140a647e585de2fac17983e507ae2f6c3468729107501864fd8c4480b711443de846b1532018402d87e48eef18f4173869c8ea712542a881c98932072424a470d97562f72377c5c50b8606244df46d780f6146423e454f801a0d842a746b38bda10ce44684328a9f218c2f189070a9d193e0e68320856b179415a864e8d33013c49e46778d7e267a1abcbeb17cd0a26144880f12aa0d5a32cc14b098224ea197c16f093903fe18d831f01fe0cba316c1f1044d183e13c8b6c8ad711ec23e836300f600b22b2c4b3142103ce27680f28a9b238401281a7123a253c097826089db1a6c104869e89b317cc0a9449b8bf220f2242c5fb1231039629d80e4858b0a343618676848312a446040f5848a090407a81ef05890fce1f9846a887b21ac21e44598a3a1a5220bc6c10d291026495853b12d50d4e22c85b10f6108e625389d083cb1014204859e81b70dec06d88da8393124c098843282fb0a34389899b035a062a06cc0d90d35019e15987ca80870e4454986990852153a012c91d072e069c2f782b511c22ea40078ae902fa2532001c813130a11443e5846b03de03d41fd8a5d0da6009438487770fce105c0018067047207240f287b08007000c0218352882f2614228846b07f61ebc1a683430c5a072403380430082) (q (ReplayFast.packedGroup 6 0x5b4106871a8687052c13f831e86130ff41a742ed835a025a175c50107f62812153c629165624ca14fc527092627ac34d42918a7204542ba420f8a722982046c5ef011a2a52001c98500061ef2106c6530cae119a02ac18906ca0882007c097001e01520e5c27d1369035e224842501ad070e33c8ae281cf168c39740dd8ee619aa007c0dd001d026604c800e80df01bc007403d807a003a005c00b01cd002600480e6813b002404e41bf837e070c2a985610abe2fec3f389e5041a2a8a0e1c1c31226097c04d803b14da08340e586b083cb21744b288a4839706fc12f86790136072c35c890a83971a0c32e880110261aec3f3813d062e0acc3ae41c3807200dc0df8b8113f20264532800f030e0e4c0d88bd50f320d7a0dfc2f70c1d068622884ef06962ac2081c5190e96040c2ce4191805e20fa0bfc0570f79028619080a106350386070800e82ef28a4038824e82eb113c1a3406d898212bc472806d118d05ae0a584c10b3501ce08c887300e6155c485865d047e1ffc4bf88010f5e2394485867b120619e448786570a5a26744c3816b0c16136a0b5c2a7034101ce08c887305b209340b38a3d0d1e242c32b865509ca19fc4458231045e05ac47281750a3e1484288873f18f201cc62d81e703ea062446b883f10b2003c08388f104de0c8c35a86610d9e243c4a487e30a5a0fec52d862e82d728f402b86c102d505d645a811910e628f42728057121628bc566416b85b2093427285170a3a22d40fa8183031205fc1908859029616342bf883f031609bc24b8997118d013e0b5895505aa09744fc8309041a2f440588be71676070c35881e50d0219345368907009e09420b5c25d0632083412681c317b504e6241856d0a520204612411984520682036c06d097622d4017890b0ada120c04f890d02321a0c46b84330a521ea4400829f0cc2020c13389f913ea06fc43941198ada01b425d890d090622d4017890b121e3094047865c8143083c5ed408f8ffe02844bf84ec80db01b4018c8a1005e242c2b68483013e023c47d88f90061023e13f802f121615b4241865d011e1ffc4878a0d0d060bdc5a78ac2811f14cc13f802f121619743ff897f0232020c047411993ea295c625408f805e242c32e87ff141a25fc299827f0ada120c54d848d158618c41b885e3070a1a7c53880bf05ca023c4fa899b1895023e048808f10e901b6017890b008201b448780ed952a0b944f689f080db010433c890d0d06235c04f89d505ee222c5f382ed10e5010645088f9005e242c47d856d0906027c018c65d0ffe28344bc88d70d06243c612856d09062954246865308b6012c32e87ff12fe0ce4276811f155500be04f802f11f601b44508005116a04a446b8451027212c426188c711ca0df44b984e70a521ea449f88f1053210cc018849b09d100c642c88fb116a228409488d709ce0df44b987a9130a29e41a583430f561f143d687df0f5e14a42e7845102ee134c0ab80ed00821b1c36787210f1200c40b583d30236046406a860911161a141484031806210ec3be416b8f5e11440bb84d302ae010436787710f121be42ec863507a504e63338139005e001409488d700da228447d816b0f5205d4463837d15d625cc487866d11c905d609c86de82d7261401780050252235c45a890d09e2114404f81ca827305ac486802f000a04a446b88b500da228447d809f05320bac463809513ea222c30a88e5032204e42fc801f060904e6487812911ae14b445a88a1121a13c422888fb11e2180c3f288bd0b4618a41a681b302721e7c11787a10c562b240ba42eb921e13c41be853b0786173c00187a88397000c23640e586fa022622b85ab01c9020634188d6800b12f40408005122e21ca002c287097a2b3c4878081097a02244638b41074e02541438673131627d40e5888b0bf20012044c233097a0a1c3398b41005e120c59f890f0d86309404485f905d6312a274c67b1845020625e8287159e12f41438673011217042b78873005e01b427488c70102235c22b85f9121e14ec0a9888b0d12308a2b7c0790add13a604a82a888431a1c46b43a78afa2dda044c3a7011215e21d3c4bd0ccd0226036802f0c06022443981cb840623945a0806d005e180c14c809f074e231c04a8305039609821d3c90d18261a1c34488d7037f0bb4445406d805e01b446b8683025223cc1018bc9029f1a2c627406d853213140178b8711e205ac0a78873144613f430a88e500da231c04a8b7116da28741808a3282d70a64567414f805e05ac11984c50532243c0df88c70a76053c62782eb85de09740c7868916cd053e2628299029d06fe14c809513ea1854627416b970e23c40178b0109922f2435c88e5116a04e40b541478d12240a03fc67f189500be0a388e500fe0bac2108299005d01fe15f86db028e3094472807f130a1f0c3cd879f074e243c463809f116a30fc2748a0d15ba25fc56484f913e213b41a38575023e2aa20a3c6c3074d01fe1d381bf10e619d4149807f09861edc00f85d1153a164c521407f837e0afc46388e505d622d40a388f10842243403f885488431afc1d3414788420afc0df88e505d622d443986751142231c1a6814714f2235c33e81aa88430afc0df88e505d622d4439867511420a4c1d388c7068223c41a68a790d7e06aa175c87305260afc46384bd11e6) (ReplayFast.packedGroup 6 0x222a1a5c34b0bee28a42e285c3031210ea239c5f70b8a062459c85f7145210ee1b2835b12aa10ec016445380420c0c3bd434b8d12222c2fb830312e9010e2fb804285c3111c1b283c8816719fc059888b06960082059c5f70b8a17dc57c85f70b5a060405982e1087701c45be4435880e0f02217cb37031510ae14682f5085e2e94215442f851a098450e8b3702be12e4534830113b510ae04e8aba87db1a1c53343bf80f201a2190c68911150c0e3618020810f1b0c5914085810e021449342ed8d7e0a3416c83190642049c181814c82cb0a041df887907162fac0a1825d04be0bb401d40f3850203cc067884682bb0a3441e40cf819e057448640cf819e1a3c433863102ca312c4708c1282cb0a040b288b503221a5c067887300c6219c34589d513ea235c04183ed019a1ef4463879b141a24aa1f6c0f30ce5033e3478c1310ce18c40798b99145226844cf8165116a00bc4a288e5019e0fb45be83011336026404b8a17098d0fb602b8c7113360b941fc860d118d033e43386310f3200bc067838b098d059607983ed133205921f6c19101e60c34472890310e60fb43e2881710461bac107878b09d6108e445840f8d16235a1f6c0f310ce1a5c18683ed118e309414086310f56103c1b8848d160e020c46b89f518962384617440f9206219c31887990acd0fb607981c18502269a0b2c6ef0ff105764bb80f38322108c1f680f3081e057443385f1114203cc2f5867d11ae108c1f685f310b2080c00988f11206169431b86390d7e2d044638281025a21cc0b882690cfe222c44087370f5207042888164884703cc33e88d708a222d422b88c7081f128c55943ed82ba22d41f680f3081e21cc32a88670bd623c42f888a104f60b644fe43ed9206057445a88670bd623c42f885f301e619f42d2819111ae216445087b100260d343c086230c4210d4229880309e60fb2207c15d116a219c2f585f10be600bc2bb426389ce1f920aec90f0cf203ca096c40f05be0bd43f340f3825a03ca0adc4b50ec103ce48689030ace219c487805b005e18c42fc81fb05020bdc35c86b104be04c4247842300721db2061c05b03f60a0417b86b9095a1ac43b6825f0072030a076c0530d19033e3188867072e1e62052c88b0d260acc5be858880831a0c05284b102521a2c21d80f3019e0cfc40b879f121e22d462584730082015c07640f3819a128c25487f902ba1382076cc0916f9033e251868b111612a434784b1095a1a4c15986870b12304c0208b7d01ba1f642e140cd91ae12c441f84a3095a029406688a1121e216445a852d0026033c3cf87390f7a14e402b827b16fa094415981670f96204440c897f0f8e1a7c2ba82e5015228d438940cf8f8a205c411869303de033a018c0570061033e107852d01e5033625488e4814b1a3c25184a9035501061408041006e026c21b4041850213843f3804117d6050c01d404185021a2c01c855b073212745328bdb0082301421784e300a2233c16b8b7c80830a04345817d05f217ac2158c6c80630acc5be40118022231c51d8b7908622fac5b74011805e242c29088d70d06243c018801111ca03b402040118062148446b8683121e2284017890b04fe15b425b80c5010628fc008865d100e1ffc3c2897f0d3613b434f80a505ca047c131839d034e23e2062c8a112162b9c47d80c506e22b92062c1a713d62a6a018c52111ae1a0c017890b04fe216400f803111ca19740a584b7018a1ffc06680cf01f621cc506808300ae0bbc0f8826b09120acc32b815a8a4300bc485827f08ae148400f803111ca19740a584b714fa1ffa290c02f121609fc45084570a42208c2aa88fb034e2a5459a82e5112e243a2aac7a714a914863d58489090e020c4d188f8839f2fac01d88ed0346073a0fbc2f704fe052c1a181f706350b7e16c80a1049901a612881890c36093a000c06900021d22129c52105be094a2a9c665125e2592129c5210312094c290818908f2172229ec9cd095e024c35984948a73235c0c8871d10e514765938b6918e5146627a86ec80b7016c0fd44c38b460d34113c98f0fed016e17b868500b508060a2831b063e0b54113405b91161a0425a84c30d6e1a0c02d88fb0e661fe445a8a970bd6099c4cf861680b71a0448185ab0a3212fc45084c3107e1a0c46b84b5116a1a5c25482010d6e147402d87328a3b22843d487db14aa149c358863113b9016e27889850fe608bc313805a8a3312a4463451188ae14f40438488840f155432540cb8bae081c2e9406f80de032a0ffcbab03fd13a622b892089b7198424dc9811429124e144885b04fa266c59d809b013200ec1c9835d1391000e278800288cf0a0c04a89a28427151455e41f397d6183a095c0b10d61014e16382d104ea0bbc4fa825d00a60ac4109816303e61bfa029c05302560022029c0530256002a20dc6bb149d0ec624f8399092905b64ff863b083504fe1a68653129205c40b9816d06521b8c52e83fd07ee11cc1d880630029045608a813e88b717bc47142c18cba26b4160444990d61d9a21dc2850a990c3625a89a8853709ec3df829b097a2d043a3801f061a2a72219c27b035a09744af812f825e0272212c5eb0ddd0fee2d289fc87a71b0c3bd43c395f6208c3d587dd091a24bc2ed43a7850a126a1afc5290dc225e21a7c6bf01d50d2e2fb8988841b))) (q (q (ReplayFast.packedGroup 6 0x2e20e8c70f0df101be00c828300de00ec0d181d1005a0d8c1e4840708f50246048893a80df00641418435005a2e241ac81d1033e0ee403741d183a207d40e9443586c6110c1e4442f85062c62018c0310d2507561468b210bf22b8400e81d488571a04079419983321be2214cc49113d105e2ca8597014110565628369051110064ef861d0bba207a1fec2dd082d073640786ee825b09ec0a886bf05da073409643ed892e257c39d849902662e5a1e9c09914390f0e547821717490a4e25e8293077d0ef629386fd184902de2b480b687632a3c23e43978272231a1b9c0d309a90dae1cb888486a3125c4e98168852f23dc14b87b3003a0754591434380f209e4252806885ff0bfc622433180f62f4c01642fd8c62238443342fb807209f45f58a0685c3098412f818f05c10b8e313862514b90ab63e282ac85c30b9435042b986fa173a097c261025e097215bc76518e1082e105862c855b13b4564843c855715441d842a984fa15320fbc6bb03ed0a8613f82f716d90a6614186dc84b7145c2ab424789422892121c1870add07b6275869309a613540f783f101de286a0ecc4d505421a7a0ebc501165106161c8853c8217052c13e84c10bf6196400c8b19030a0244170802d0212042c507803b088a20540b541bb800226520dac18702a1066e2fd85ca830701e45a9818317b1054616c8c42827b026c15441358a5a095a095c45106e504761ac847a821b1974273845114a103fe129869481ef026c5f440d197d217a2064c8d7160e231a063c001066103160008a2c810f00b45d589ce808f018c261400181fe243c02380c511ae021c14e80ff046603ec000835111ae059c478845b0b890316000881303da0ae434983fd021a1462036c0c70192130400f400193ae08a415c824715a2021c3ad881312161a4c13683fd01ee01b43fc88f1027a182436986f114ba1c243a0800108ca01740cd406d8572275c5688087121609b441f8229048e204c07f868f0d2603dc272829d046603ec02b8267025606ac45a814b03b2119446380c500da2c62062c2b91026021c07f811d053a08cc07d845b0b86242c48788a1080203440628555010623ec3ba81a70d0e0ad2068c813057203fc34984e507fa243c3ad82290a4e150c27180d10d0e0aac5ae81d7120504ae23e84bb094a12dc6128010821b204c15c869309ea0ff43ad822902a2043208ec8d70f9622d2086c11d0f6103fe043890b01fe1a0448140ff83761aec3478233053a06d4133826b04da216441f82f702960d0c07f831b168a089409a82e3016200ec095810d0852167a0dac68311ae275c4ae881305721a4c27a894307fa1d6c15c8229036a05443d841b58b66189c0da41db85f60bf44538be104b61ab20dac75b16e618440da415189a206f40a88b5c8377204c15c808112f623920dac0d30559066e3af87b0827b18ac478411d83da1cb408e40458d0601144874087808a204c487868300b623940da88d6808b021c1018044810f204c15c80870b6e1fe4472897b0841021e4728087027a011434b8b5905720a74409897b04660a0446b88fb189617e44628c25118e23e434383c3120504f640982b912f6066a043c81305720114043897b027a066e55a88d0827b0a7411985eb11ce312a043c9d70572237c2f585c50af2059c41b8ad104d2069442840459026011404387bb11c9021e02281bb1159011645a80870252275c09e86c304520ae433785f30322011442c413d857208a4133829705322574121819b02ce018c5538838810f204c09e808713ae0ae446b83d303b6099c14b895d02ce066c55382b683370ae4114824312ba08cc3e6819b06d5076e04388d70d860ae454b82b7116a0ef40ed42b790261f2c457408793ae204c15c8229056e021c45588d1027a1b0c1e98835008a2c8c42743d38d86291a09ec68f027a2a82043c2b710260ae4119829d07a622bc34b868f0d262fbc043813c87a7204c15c87ca856f0f4c45888d30a9e076e30f86290c561d6c4eb82b90452220438d85a70b76034c0ed82b70e790f4e11485a30f62235c1dec451116904762dd811c876f13d44d743b596e220945b643b38cba20044c28415156213ec3aa434f8d06243a1a5c4a10f72005c23f87eb00362a3c016838908690b161298b3c83fb16a4117876e82b3050c1de40a583fa0a34021890f014a17c40948159116a239409e8165121a2164478819111ae23ec31584510b4618a423a87c30fb62084107822b09ba2d5c499416596ea23920acc28d0d7e0d3c067c2ed01670b6416f824d0fce00d45ed40a580860a345488673098a02942158713085e1cea052c28d0ce613140598043014a208c3cf87ab019e19045f5817c819f0a3433984c5152219dc2f185e506e22cdc1da868700ae0ddc533813d090e11b445440a5851a19cc54880a50c62178c1d983b702c902961f680a48167010c33b8c12814b1a6c4874043921e17dc059834b170e010c1468b211452033c1bb8159058a04f45338257104620843d58813042e014c50e8ba5010631c424480a511950b1625f82c482b311cc02140cf808611cc094404388760d2c5c3801b121e056402183d3116a033c533848d0d350566059883b0d8604f41a5890f02b2114a246c8230f3e14e4472445394ce095c411879f10e6064445a8a59118d10ee094868b08a6) (ReplayFast.packedGroup 6 0x16f44e3427b871a00ea134c8010ffe204c4bf86eb0d35098e1728a9484bb069c40d8beb1529087e102876681df13b4077421784ea183c4cd831701361f9a030c18100c107be13a825c83d7127c38641dd8dea248c1ce41db896e09e41df411d823a0ec20d4c27f02b106365b085ab02da24dc57d81210ecd05f60a881891125014e3448052829f09d45f583170fce049421b413b93760ec2095c01f06a901de2d1816d054d01be25d807700de02460a08090823705bc38141038052127c08140ef90121f1c021844881db1b6402182ac81bb168c4fb80cb0331017e3e2881710462b242b9869300be0fdc16140d986d20b12066c14b04f20b1c17781f0815f0f2c27784d2808720243e387ff12fe0a42020c4ed0ecd00c6021803100b6243c231828d0d861dcc0208a970252235c057881710221eac4bf88c7121224aa057c46300860a3401886c300822a5c09488d70ee61f2c46382b308c6010c018828d0d86010454b812911ae016c487853b015e1e7c5bf87bc808323c4018804300821dcc10f828d08c6016c4878ab511ae0ddc27880dd01e6182406c88170f3e033206cc4f10f960acc41f88a1118e0d344fe853b08d6168c06c879b12ce2e4a06ec4f108c60ddc45088c7069a2a3450a40cd92822282021c03100b6243c06680430d16312a021c8d708a203340178043008215dc43940cd808200bc02184630d1e063446b883f10e611442788063070e1fe43cf881715420c82057c4f108a200c402d890f0f6a208c077404390e600c402d80cd01ba17e402181dd1116064446b84f108a20104018805b121e018c42c8269050227d4041846d0f361e945068717125602bc009889481bb104c01840cd961a00c2021c4630062151c094404188c600c402d84bf00821c9c02140418062016c29a888b121e01040a984c900610106018846300b612fc4398983014900c601880410d4e0372020c0310082184c06640dd80820334143803101ba19140bc815881bb033414380410062179c06e86a9006103760768030819b010401880cd0d5603740ed80ed8d721ac206ec6450c8e00ec2f0896081b70e64602849c819b01040188463050207ec26385f1107901060668031008200bc23184c701871ae448280c2819b07ec01840a98da20fbc53b40418062156401886e500620e9c0188683107e23ac34281fb01ba21cc30b826910b100c64728463006202a409480db11ca01041ac80310152243c12b887301da118c09480cd102d03b63dd832081b7208c066c79f0a7102a6487804100620694625868b11ae0a044fa8083015203cc03540a9921e00c40d28689189501ae20488c6806300c405485f300d502a602088e509f202a441188210f3e204c34982b316fa015c61e846c8153010423180a500620d6413d890f005e1a7c21984c705ca0d040c5873a806309ec020835911ca243c23184f90252235c06680a500620ce417288a111f600bc0c88859118e23e4389835f05722d940098759031e02a40b387348063118c094835911ca1a3c27c882310420c4c4098030819b06a4020835911ca13e446380cd09fa20fc0f588e5118e118c094837711ae0d6448784f906720b9439d808315ba036447840cd89f2228447d893f11e10106472890f0d1e118c27c811b046609ec020812911ae14b406680db15ee222c0d488a104c623ec5ab869f02560b9c1748575064a1bd40c888f1027602b2066c12904f61a3c05280cd003e26844ed8603060a2e045b281890b8203b413d83d3042e268434480b917d615a4389849506761002020c11b11ca243c23181a5057e07240f7814f11ae0104131894702f9053e23181a5029d07be23181a511ca243c29688d7029f1a1c02087f88237239408d81ef102e1e7c0a7853883df046c0f7811b11ca118c27c80410ff21a245cf41ef91ca243c27c84630d2607bc16f80430ff21a24300411b91ca13e41428af702361a4c0f781a505bf2284472890f08c604a446b852d09f223ec0c885390f3626143cf897f0f860ea45ab84ed041e1bd208dc8170f3e118c0d281290a7103be0f784d501de134c1f8869f0d3613b408d84191265098e411879f04c509060318002808317ac14088eb068203343438040844f0af443741f58cfe24320e2c90d0cfe104c486867d038a080c1bb41c5921a07d40e2805b0cfa19ec35e897511e2231c2f588d7121e14ec61141c5844e056c33e877306ee25143b082d9051a19ec35e8241038a0b7c2c68556848316dc44a870113fa22a2113c203111622d4183883f114219f446b84510b6e19ec35e834d048226dc477887300c6089a120c05b0b6e243c183835d0482180c26c887286bb16dc44341dd83ba243a179c6cb014e1a8a0fac4bf1566243206cc7a90f5626144118a7908da0d2406c40df8502104c25183ed01361f9c229849503ea0bcc6028beb0c82037a0fac4a30136114c24a89990502269c4b881430cd200ec04c880506ba31144aa802d03ea0c72229cbfd16061c4a1f2c3e517be3132186c4b915e902fe46280bf09461c7c420807c826710c4130813313c9074e50c830c8187030c34082f70d72074a221c15f036110f625181fa887710ac56041e983d20c6a21acb2300410f262f588c880cb0174032892c86b30e5c47241d381d60a04482825d04be193445140b987262bca03bc077052a)) (q (ReplayFast.packedGroup 6 0x1ebc3e38bad032606e4115820f016e06541738b610baa286c32a80e8816f1be437a81bd05c607b2022c045118d012e022800d005e0a3448786b9016d011604e83a3001a00bc0ad848306b20114487834f11ae115c52a87ad170a1a043ef818f085610a2022c00d005e056c241809d074600c40d985cd008e180c1ac837d0322004c022828d0eb21dfc1d6833f0186012c411833905ca097c2e481810785012e04e800d005e056c241835906fa012a061c09d032200c4009837d001a00bc0ad8483074606cc2e680470c0602fc486835900b61d643bf83ad067e08cc5e9848109ca144c16280c8817f00bc00686bf014b0b6407f405b801a00bc0ad88e4808f0034017815b11ca0274023837d001a00bc0ad8677121a0a344d3835902ba173448780310322004c002888b0eb220443bf8bad00b6208c12b878b09da1bd434383a911ae0aec4bd405b813a011c1be800d005e056c14689a706b20574487804b8f5613fc064868701e5011e006802f051a269c4634045806206cc2e6802f001a02741d185790526180a018c19110b200c4329809f0b9a0034017815b0186243c02280d5008e231c48688e5017e235c22f845d001a00bc05288d709d6027402588f10c52016c408897f0d3e0b94249405b801a08cc02f87dd000a222c315845500b6297431e86c7032e2c2a05fc02f0b9a02741d180be81ab003401780a508ae032e61888d681870034017828d0d06235c35c8457016f26944634031813e0034017815b051a00c405b86b902ba26944268b8505ee071c4cc814c816f2164006828d005e1734018809f121e011c46389a502b624340228233013a0e8c002888b03aa239405f88d709d623c42d1805f00961e3c3ee822f046202cc3e18821041e13b416980dc8167001444588130f5e0a8c34940a58bf20a5a022c90f001a00bc0ad828d000a0d644d380e302c900c6006802f02b6120c022890f00620b94389818f06b2027407380a4808f0034017815b008d0296006802f11e2105442c4045801a1ae402285a311e2224442c4045813a0df4006802f02b6120c33c890d06b229543d687df0f521a0c46b87af008a13ac2698157000a222c26a80d515821cbc065841903310116006802f02b6120c1ac809d10a20e9c46f85a3087500c6006802f02b62394509809c805f00bc022800d051a22d4018890d0d7e0bb4052888d01650296478800d116a00c4486867d11ae114404e82d9051a2c944fe405b800a222c22a850312621a7c49288270f8e083a023c12d0ced011614381c4801b001402381c5001a00c402d86c3008a26dc5f74047808a00144458047014a01140d2800d121a00c405b80478d7201141408a97038500360238045001a011c0028c4b121e19e40028c4b121e016c472868311ae00bc48684eb036d01f60f4831e808f011c35c8045000a222c0d28302808f2d34022c0470d0e011c02288e503a604a2022c0470cfa2434341890f000a222c03e825710e60114410407d808e15b4094800506b2038c0e04047808e01f445a40b7800a2fba03ec07d121e19e405b407d816e030c03e867b10e603cc46b852d000a222c075888d11de07e422b88c681d7030c34b856d057102de03e890d0186235c47d809d000a222c43988c70002040203ec8fb0186128c559856d087a02741d18005111603ac03e833f027a02dc20681730b1600820b9c90f11ae030c48684eb0a5a0274002888b10e620fc5cf87190002205c3e188f10faa08ac0dc85a30b7e05cc43740eb8502025451d8b79086210da061c8e5008e080c45a40478062243433c88d70062243435f81c5000a222c023843511e1011e04e8451000a222c47d8191008e21ca04ec09d114102964248020813b027435c80eb050220f40fd85f1095a030a04ec09d03920294002888b05221a3c182414d8502097c0a68aa4814b02940e4c5fd12ee0a4204ec09d114212e415f88c703922f24183815b10ca006c18087130e76063c04d85250dfa0ef45b3868706190c065e48865003612e44ed8beb060216041c6842716fa1fd43f88aac861b15a401c842708861fd46224307979212e4439890f060e0014181888a860f00141d2888a860b071401042bf897207ea0b1c4a3051a23520afc52d0792235a04ec09d02be080c44c415f89720a0433886c311c90276450802f090615b418288d709720a043b5800511160c343df81fb12e2008448782bf025e057c0b18c4514d200ac180825f01060274204865101e6014c2b5430589720a0400287bf01c619ca16fc281101e109209cc139000a222c22b84eb06e50b163d5805e8047008c48642bf8f920f0c50e42b9800a313a0fac64f014104063d4897881fb10943fc406b88ae2914244405388061872002c68b0d0a07d415c82bf058a0a041778bb713ea014c0c785350f661a240358163000a0b7c251809b00fa0da416582b1001203f40808ad485bf0d645b34005800a0ae2035c281057214d43d982c5057e27d40418bb70d1203cc035818f00a61a3c0d88039006a0b7c25e882b07720e7c1b08769067a100c3f742df921e235c16f84a3016e01f216fc08306b21024297406b91ae243c58f84a300d50536092814c858b235c29a82b90d12243c14089f501e61184161c08300d50afe10182b98cfe0a464868287806222d203ac2790e5201d443b42858ca6) (ReplayFast.packedGroup 6 0x231c43985a5045214ec22b806b0ede020c3ff8bf70382198a072c90f1206231c45080e511f50856155849f15960d42032c065050a09120eac52d08a220043ff8809008626143d7897f17261f1c0ea846b09a613b420f83271659075627b83f2826712ac09940898c6614ec044838106fe0754331826705c2020c495806b0f5608bc118882305e5075640087ff0fc21ec44bf81fd0d460b9c17481d48267183c13c8132841f114427989b28407053438141f9894e17b40fc420189b6231a07ec44706ca03f20fdc121043d07c60a6849481ef07c407b864302dd03de0f880f7047107c61c8838503e107e61c8875281fb03f420541f182de15ea0f6c903187e21cc44585a5045226e20f4c349124d079e24d865c82631f4c4c287b10a6e256a012c5ef11c2009410e813083cb222c414890282e725bc56583910df6026c5388a5f02e6026400d8b6283b327b450a88c683ab08c4152894b079e0f3449341d38882243a0e8c90f112e231a0e7c963142a1a6c29688be81af101406b419f82762a3c23b8491139104be0cf812e839706b409741c9933a08fa004c2c70562002420740938282024a0e3c6c1038e146c2d7844705b9065628b84b70329024e04984af1275071e3608731044a11620e2c7ff12fe14b427580ec802f128400b87b907222b2c00d83c1080e109c22541c184d621620cac47b06d20ff209cc4e50ef204e20b2c14302c905e60c781ee82ef2854207416590ae00ea0adca2901bd04c60d382b4824b0d941ad895502ee0bfa06cc4a106ce005c5e087eb04a60d2c015819480eb036403a41018a5a017a073c9250f0e16944a583d1065a298a06dc7a30d39025e0ad8101007501a6228823e801f21cc3408679001e036c07386a51826036c03481ef035e00ec04d89f880d3036c30786ab006e00e41cc8be50bd2178c24e8259013206fc19b8bdf17a6203c016400f8cf21a0443982f717ce00c40078037007219146098bb900d229c42f4890d118e063c040865d10021ffc50688591142025c41f896502ce27e412c8ba518e2094204bc09f04f2000c12f88b50106076c43488e480d3231c040845706e219743ff8a0d0916020c4fc400f8d0219e4609887305ee003c323803b0d4a07bc3238be70bba17145ed8275127227e2007c87305ee2f9c34086790062003c53883850bd2178c2f6865d1002204c4fc803b0822063c33c808104b2025c0988125066e0cf435885c902ca059c5ed840300d205e4125831682f302041278481056625ec3e586bb1159003e007803b173206bc0a185ed04ca09e45d3400f801e0e6c44d85df03dd003e2f68b3917460e2c1b285c5035a06240168071001d036e0bc86450d56036a0dec83710d220ca034c069108506e622b8554836f09b44458001108504ce04a891f02662dda0d4c22906150696253816f174200ea0d1cb710432183a054c5290151013e13a804e811f14cc04740f385de03ca0cbc451070d065626785228323133c3464173899e15a2004c4cf0011002e267800a82cb133c1f440e181c2235a0b1c3e311ad057e28788d682bb0f7446b415b8aba235a0abc54b11ad05362a488d6827b143446b41398a16235a096c50911ad04a628388d68203156c46b40ff87b2235a07ec3e111ad02a627380a8806b00d410040f384fe07c2075c2bb044d03a613e81ce81af035c226406983ca01a2073c6ab0d5d021e2598086815f114405740e384de290206fc279076903765f581a881ab17d40e540cf84ea10da064c2771379030e28f852a817f138c46b40498cba0df43ff8a0d08e2012431d863d03a101ce381816f034602541418260800b001403940b7800a1bca059c0051775027600286c480d30014488405b800a132a029c0050999012e0028604808f00142ff4045800a181a006c00d11d100c6002890a805f001432e8910801b21a44654005808e231c02588d700a619ec486805b09d60014340890f008a222c22b800d0f521eac40987af104607644bd400d801a00bc018829b008e02741d180690c6210cc1468053034a056c16f87c9151e012c3408563121e235c583892b06e2020c1f2843680d300bc006815b11ca012c46b802f00a619ec48684eb001a00c414d804708660a340d282df0f922a3c1918681121e011446388f10d36115c315862910421ebc05987b10b5204e2029c031001a01a4494806900a6304c006802f00620a6c0ad828d019d01a66198053801a00bc16f8030809719f4486802f001a00c4343899901f900c601888fa808f00c447d800d005e128c1dd829b01bd0116017800d051a001402d80450946269c1dd890f0a5a235c47980df01c50116006802f02b60d62018c00d005e056c04e83a30b9a00c40d980470c06012c022815f11c90116006802f013a0e8c01881b30b9a011c301800500960a3402284a300d201ec05b863101e602fc3e0897f0d3e0b9417f871300560da44ef80530e3d02fe04e83a3006206cc2e680470c0600bc05b80f3009618ec31e8631017e2434006804502c6235c0ad88e509d6001414684a300d201ec0c881b9045615d410781370dea29740f3802d06d21c7c2e480530496082c0b08215063902de04e83a3006206cc2e680470c0602fc486802f001a01140b188d702b62394275804b0b6e0644009800511161a6c4118821104e1e0c3ee88130eb6)))) (q (q (ReplayFast.packedGroup 6 0x2494583878d0d960f5419a40e793aa21fa06bc16f0929034e0028c12816f19840618873100200040694093918e0216506897f08ae14ec50a8347042613b43f6406581de267201fc01310121c543ff897f12621bb43918707022a00fa00cc031116a23c405b801910e6030c0328085010211442788a2d0e3618ac1d988e4810b09b40e088e5121e20fc049865d011e021446340b7916a001400c80d711ea21b405b800511ea237c26b80d38a6a222a05bc1c101232754039c0c51115019603288728033006445a405d84ce045c0e0401991e20064073887300ba034c0e0826d00e620fa00cc8730032034c478401990e60704136883f0982052c04280910cb2006421788c70106015c22780b7138e0dc419f83c1088a111c01d80e9005a042417d40e791e2035e43980d70382275432e880101860396000888a81c303540e040d790e6034e03280c3800a2432049c26d00ba19741608801100e26140008785012613e406185b9027e21ec415882e812720dc415888280cb1984400898513ae18ac049865500c9030e27c8237046a278c566409381261982032c6530b520192057c4210ff101962d381d700c902b600289d5111d028653187fd126e0814395407f8a8a306c08f8ae680bb028402e85a30cba0b044008807130a1e1403f871b089e04fc44a405d91862274227834d0cba0b044ec81131002140402e81310ebe02b2050c00509be22941bd88ff0b4604c4400802e81272004106807f8c560b043148a5d065226e411687550476252203ac65d00062002037c14505ea0c7a002c0310cf20012026c76507a5005e1b080e0800b243c026801700de001403a8a8500ae08fc45a810d11c900961ac8010800b08fc0378017009a024c4728873116a14b422884e70142240c13f800516be23ec03f85b705fa009434d870b118d028602688e5012622d4273860903aa1972049c06f002e013447288730a5a024c0e08c4b0cf600444158aaf10ce073a049c06f009a23942968017090a0042037c23f107e005c03781b510b209bc0a88181150a015c13a804d11ca2a1c45a867b04a6203c54786ef05fe1da402d8a1d0096030c43382c280df08fc02688e5107e21cc36488090e2a1ffc4bf8801130a09b400b852d0e3a267434d84ed116a19ec481813505fa18dc557885900422284563876680b72abc02d836b07ae01ae5f58164802f23c400b827f000a01ac16c81510cf61cfc0b38903116a169410888a1000e028461f89b880d7005c13f800511e20134472868f10e601ac42c8c4b004207040b882cd105603cc32f8397026e200440489d70f8e0fd407a406b802e23c402688e5036619ec03580af11ca0e5c4ea81ed002217d4037406b8366239423380ae802f23c441f806b04ea0014049885904de19ec4818b9d01a6024c42c88f1107e09bc035827502a219ec4818167182a0cfc32e88070fbe2a1402b85531142005c0e9842d02f1005e5428057009a239400b88b5150e08fa049c06b02a22a1402688e5036605ec33d8093015f02bc32e406b80fe0134472883f10e61b240d9867b00d602ba069c705118d02be48187ff12fe201c3ef88010fc223c443388fb03a604d41b7825716ae081409080e702aa0662050c6fb0115024e5f389e706ae069c1728c71072a27bc2f4408b8346110c5b8408997d60562042c095126a024c3ba827a80d70134472865d0ffe25fc13181c880d314443b34063875e2162026c90f00d219ec026823f0cfe01ac0be8063116a240c47d888b10e6114411481c11779018e0be867b047e19fc445885b04fa219c36088b5120623ec439800508a216ac3ca87b1131a1e5c4108085118e046c072883f00c606a409c8b54810b14ec49589010d4501364878069047e1b0433f806b010a02340fc817d003e0d542b688b5111621cc45080e510b220fc228866300c6294c0098801101213bc27989d70e2a0f9c026808a810b01a411f867f0cf601ac04488b5011a05f443981c1118e240c4458859132a08a429d898513ae1d6c3d7888106a6083c2b880af0b660ccc49880d3079a186405382ae80d319ec478808500d61b0445a89030b4a035c43980e500d20282072c26d038220fc0a58b450235035e11f8a8504ea114402b80050ede1e6c09c8556810b19ec487808510ce076411f40a5918e14ec45a8201175e171c0558209083a047c3f640a190e6028448140858cf623c4052808500d619fc45a8c3f10e6240c0f281c104da16943e8879b107e071c450834d04790296478806b010a30fc4398ad9014304645ce408988a22c4a042c06b0d820b640428a8502a209d406a80a10292052c3c987650036062c2ab80cf0b1a16441b6838f0781021633d82d900d609d445a88f1120630fc1fd88a080d71b0428b806b0b6a021424f810305b61c32042c06b0b6a08fc33d8085011a0392042c06b032a1b0405285b5047e19ec33f890f1206222c4638873107e228442c853b08ae070411484e9150216c42d987ff12fe28344958379010a18e417386a280d71b0428b806b0e22022412d8169093e11ec08180d70b3216842a8814b14061472044c517011205a606183fc81130aac5f5849f040e00ec0d78c0303de1c44360810302d20992035c67b00d623bc11f867f121e23c4481888b118e23ec22b808880d7096c11f867b0cfe243c47889031116) (q (ReplayFast.packedGroup 6 0xb94058c00104ea02ac17f802b03de2dbc4cd809b14ca1f9c0c3882c8147267447240718f960acc039406b804a197c3ff897f008201ac000814d04ea080c0218b8101460b5c09e8a27168e0144038804b017e10842e1816315a5028e000820304ea2e040a682ff025a10841b782e504be0264467815d017d01ae012865f0ffe25fc40387df00820274000827500d62e0405580a30842014c1b7886704ae0b9429381ef092a063c1b885d911f502ae0008275004e0b5c0828b470cb5028e000827505fe10841b782e504be02640ae816c80d7000430782e508420dba012c00100820094035804100ff000413a880f00fe024402586ee81230364000401980260062012c041004a01fc025800104ea203c51482ff07a628740af876902ba1244442407f882a000203ec00100e705fc513406b893e1b5c386802b05fd01a6547895680cb0d0c000402580020d9c12380250661018e0fe85a30fbe1bdc118821306121ddc05081e901d1010602080c280bb0004259811c80830104478404981c611a43eb404191f6010448740438002129c103852503e1010644580ef015d00ee05188f0804b057c295401989d60402009c2330001004609680fc800300c4008800110e6017406180010d0a03944394001818621cc00081c101220042000c90f10e6009400980190002054c33087ff141a25fc463883f03a2115c29d8511068e0102000c90f007600040a58019002202dc00988c701f614ec13f89f501ba03cc5db8083059606b405583b9116a0e544e5403b90e60064012885f018e0ffa012c1370033004404680b68027004c1338109002200041548019055601aa010c2a9030a04aa009c011016e0aa4000887301f6243c42c882b05de20fc2078069116a2abc24f82ab1142081c32f803b100e1ffc0d7878512fe099414f8215092a0e0c23f40018186004c17b8873010200443428a9503821984400881300022e7c2758882802721cc0098011038227540a280c50cba004400980e100420094487401390e623940318011121e008405b86611002000402188090e2a1ffc4bf88070f0a0194024883f114221641ac88c700261a7c2768505087e1d9a024caaf081e0122031c0210cc2200400087ff141a243c13f8063110622fc4fa80831256103a031c011121e027401080b70cc2018c0398025813e0094076407384fe2abc2f6804905de27d406e8143078e0ee403e835b017a02ec56d83aa80c7008433088010002004405b890f0087275447080e7110618c458b402180e6008402181c10c92018a021c661002201cc48785cd11ca010c0bc4073802201cc133825d0a9a034a039c011055202da008c011018501a62288168802323ec43980110382197c3ff897f100e1f7c42c8131053a1a14487818d028d004643988fb002209b441f865d1002201c3ff80010fbe25fc44586851056243c4638953020500464398661100200044458011116a0554207401190e61984400800111160044342890e8023004441f86610ffe28344bf88070fbe21cc4008001016e23ec03f88c712a601cc034863d09b501ce44588fb00e604a42b288f914c6051a03fc8730cc22004000888b01ae01ca008c8730cc22004000888b00e6027c0a582950022243c04086bb05e2000c18d831f116a0b2411180b103fd0046008809f10e61984400800111161ffc4bf88070fbe1e1405b81b311f601cc2b6882b0216231c61f88a112a623e403f876303ba020c31e8a0b10c100464398661100200043ff897f100e1f7c05b88fb090a222c4158011118e150c081c151028d02a62a2834480e7030c054810310e601cc34281448207040c054c0a910e505e64878137881e312a054c073062a243c03988e5107e1b240dd817880e7030c03980a910e61a1409b8883018e214209bc073015221cc0e082f7010209fc150866110021ffc0008a0d08de21fa098c88b018e2162054c073015204260e088728153243c08480a881db1ffc4bf813706b203b2084c82b02fa1982054c90f189601ce0bd808110e6062c3428073023e04840848117045219742948457137220043ff88090372168c4c28a0d0f8e046408980a9090a04c2062c0c51105062e17b8bb282f705ec439417d82de1a24433408f8cba023c463417b921e239432e8801018600040bcc065084505c61ac825682df1ffc4bf83590d35039632f80e5100105660e280ae8093200400081591105008e01181170242046403f8048828b0514516416d87122c520b4c4f1151105564c282410f7903ae22884f105d619845d78273100203ac4d5405f90960554459404389d620243e387ff12fe1b64296869b09da010c43587ed04d2017a0acc87d0212023c43f41558cbe201c3ff87df12fe0632032c7ff12fe14b4275806482a324dc57d81fb0ff9035e06b82ef02a20e4c3a141518d32216c4a64005800a06420a2c005036d0036002800c827f00140cb4139800a1d4209bc005035500be002802e813b001404e4135800a210a098c0051171048600288fe823f0014474411b800a245208cc0051149045e00288ca8227001447a410d800a2172084c005111d040e47280810cbe200440984eb0d0a2e7a077c65f0ffe25fc40387df01de03d615e83b681df18ac2d1816d0c520a9c437854081af127c42d80d680d301a444b40e98cae08c4109872b0daa) (ReplayFast.packedGroup 6 0xcc3bb88fa80470004011890f17ce2fdc172865d18361ffc4bf869d0c620d6401dcbfd1809008e48780230cba05bc061886700ce1082011c00100322d1c4aa880b030e008c01d809d121e000c133885b001e00dc195804100a619740588a650ffe0b9440e4041801e01fc0af80ff012e02fa00cc90f11ca197436c8019019500ee00089c1121e239432e87ff0db225fc00c803b118e14cc21082568077243c472865d1002222c3ff897f0f16204c42d800f081a23ec3bb89250186115401d40198032030a011c001000e027c487804100862d1c12182b30cba008c400881302222392021c0010082001c04f890f11ca19740ac802280830004487800304ce07cc5b6809505320b9432e8c1b0a4e12741c980c30872019c40580ae807f00045b68adf16e202541728c1b0a4e2f8a01ac10d04de04d2012c0631371008642f826f1089006e3158076802f21441378836801f00044a680ce800b2f0c01240038186001400d800100860014603865f002e00b421080010006010c00b800f0cbe202438a87ff12fe201c3c28801102615b4002890f00c2222c4508903116a216401a862707d61a4c36982e312620acc3928021144e045441f805701c500d6030856d1142240c45a88590c4e0fac52e89310e461e4408a8021009220fa010c00104ea008404488c7081a02a405380da805b20044098985008222d2007c013000a003c0218005002e19843ff897f1002204c36c8001013a02ac17f802b04ea301c01688e5170204441598a270cb61d943f3812718e2266a016c00104ea022401c8adf013e027405582ff0056301c48788e5111604443c582b30d220ab4513865b0a6602d406088c710e21262012c0010d7600d200bc013000a003c00080130086017401280050006301c33180170ada118c0168061121e222c450890310b220fc31380f5007d00b6000802500d60da40168bab0fb22032016c00106d22554513800106d225541b0807b08ee2a3c0168181033a0934188830f0d9901ae0008bc10b8617245e98bab090211ec54783310492092c1ef806a804b076c0004017800201740948043002e1bbc01280718002120423e85c112b1009600080050086017400b86ef180e00945e0836918b500960008129151e009448d876906620924125815d00d7105c298405d80260174007800480c31894481405d80ba019c32f405d80860014000805d00c2009402dc0010102027413a80ab05fe057c09d848100f2016c547405d8002020404e804581561bba021c0430ff100d613a82f7170a00d458840438d020114002865f0ffe108430485cd00850156000835710b60a24320802b07b618740b081df0ade028a022c003000a0154022800104ea0f1c1fc899b02ca026432088c080ab097400240438126243a001c0050006006e009800e80070004002827500aa1fe4001801b0086108202ac5ed024a2ce2021c6610db2182400285cd00aa03dc052890e8037000400280d5003609d4557865f0842010c03384b300d6072c02e8c5517561454547847905aa31141c583c10b1e16440fa406b800212cc5578275078e017462a8a8f08f20e2c1e240678db20156035890e808725bc07b809b17d205ca001c0050086000c3fc80010bda2ce402a85c48007027c330880100061082021c001051602241c78adf000e2abc39f856f05aa2c2406887f8800b00140614003800622d2002c0710086001433188011026000435d808104ea0bdc02788b500ce0c62037c0010d7609d417b8b8513f202ac02781bf14ca0bfc20d806f030e110c1b28ba50072086c1d085870d6102f6000814b05161aec17b804f0835028e0008277025d024600086bb01560bfc015808680e302f4021800500021aec05580a28087030c472865f1002204c00280710ffe28344c28043017901c647280710cbe200440980bd000a02044bd82b300022d1c6218a27009606045158a8e80e3000405e80050102024433088010ffe26144098a0d018a01c445640c590262614021c001010209d45c289f9037e020c021409191ca02f40028001010227e44e08083012219843ff8a0d14dd02f60e1800480fb28e4000407380ea22d2028c001010227e4150808300a101a6000828b039901464728043800225ec43482b300e622a2002c005018501063e582b300f90016002890e8023000413a8203029a010c0c3880b10b631145328051065e04b419d80be800b004403480051116010405e88fb118e03ac45a40bd800209d440780a385fe0da40158087014502ee1b280ba8023000403480410022052416b8b470cc21ffc4bf84210002009c13a836f05ca0be45e881ee80230004020888b000a01a417f80110cbe201c3ef84210143219c46640118002111c1b28011025a2f04205815d0176258c01e886706de0ba433088070fbe231c47d88591206064c05040bb8336000205cc3690147000437785c9030e012a034c6610db201a4035c01911c901a600286610ffe25fc2108170804b00041b483610b8201a200bc0010252052416b807b021e12045458016800b0104445865f0ffe25fc012806b014600140008275016e2e0432f8801102616dc30480b9114222d40d083eb0f960aec50d40b9800202dc13a84a71382081c00d83d30a4a0d6c0b68495078202e41ef85870b0a2fac29f40b782660002051c09d0146))) (q (q (ReplayFast.packedGroup 5 0xbfc015865d17a220043ff8813141a25ec00c82b3042d006e000800304ce003c0088b85037e1e9c00cc001000600340098017001e27e4041808110d206f4137884c80270004006800f0102004c4fc81f70542020c08f811710d21e5c404802e8027004c006800f03ee197440087ff130a204c506805080270004009800d001e000c133807917ae0004032807d00f227e45c2801f00d20ee41b4807108060cf42ef81b100720e7a009c001001a003c040801313f207dc0418095023e293408b40138ab2003a006c001001e000c13389f9001a004c0f1801080270004007800304ce2f0c40782890022270405c40118386003a006c001001e27e40418081013e025405e80110cba1ffc50680730019004600082430385003e001800f0022004a00ac84b04de20c2008c0c3002a007c0148011001e000c133801901122b7c00d814b003a008c016865c804704b40ab80ff017d007619588cf00d9006e001826700320044487803f003500664878015003e006400880b7003a111c04f88b500ea1974210812d0ffe219c0b5897f1361007e00082ff004e088200cc001002a0044007890f013a02ac17f8019003722d404788e4803300045b880df0116056c02c80b2802b003c00180130186027c0088073015d004600780030022004e41f826f10b1004606180010006099c0078011003e004c00c807904a206245eb865d00ce0054000805b06d2088200ac001001e000c1338011003e004c00c809d00960112009c00102962c12008c00100f212ec39f895506c611fa007c0c30002004c0018267001e004406a8c070cba20043ff897f002a04bc5f382f517ee2e9401e88131116020c50688a111e222d461f88c70c5618a40fe83eb06ea24b200ac00117ce0b945fb8c0704ba00ec55b87fa802700040098011001e2f9c17281a7180e06cc001809f000e09c43ab86e7002a243c32e87ff12fe201c3c2869d0c6217a41b888a111e22ccc45a40118002003c1ab8c0700460aac02a80d2801f030c00080110036003c5a389550176007632e8807005a1f7c21080a1121d004600d800f0046004432e802d0185006e000800f168e255416b84850171003e011888b003a22d432e88070ffe25fc506800f118e113c00d81210236044c2d180248037197440387df1002204c4c287ff01f2243c4bf80a911f6006c478400f90b6003c01b81a5018622d445080af09e211444ec88f0803b243c0008289004614540018267101e00ac0438047111600cc00e80c90276197424f88c71142034c3ff8a0d0c12108457580848067000400981b3013e02dc0c18271118e22d432e87570ffe243c4bf81750152) (ReplayFast.packedGroup 4 0x9400789f5028600245ed8c7103c20c5c15881230015004e48780130066231c32f87ff12fe000c43381768027004c0068463000e000c008801b002e007c01380230099004e487800d0066197c3ff897f06de0b94000c033000e000c008801b002e007c0138019005e004c00a800f005207ac5e88009005a000404e8106801f00ac007801c801b00340614015800e000c14e80151176017c45840338d12000a000c19f000100be0f78000805b053c000402985fe0002013ca2700010096621800080472e04000401f85a2000200ec2cf0001006e4be80008033266c000401784ea0002009c24d000100461638000801f0624000400983020002003c0030d0a000400182c7000e0a3c066800100060b1c003828f0011001e0008003000e033400180070d0a002604e800105160b1c17782d101e60c640a0820b05620024207824f001610e2003c001000603c445a8007001e046414582c7053a197440087d3130a103c09f805704aa059c0568138801f000400180f1013e01cc002400d8a6a000a002c40f0007000400780810006099c0068013006a0bdc5c28011002e1aec002804f01560c7c18c82b305aa00640258a290362086c35885830e1a2a0c00a4019812201ba00bc0010022003c006800300262e1417b80350102099c00b801b101e)) (q (ReplayFast.packedGroup 1 0xc00d802105de000401988c710ce079a007c0030022001c00b801f004e008c15b89f4801700340098003000a0026019808d0022005c177801f004e) (ReplayFast.packedGroup 0 0x3100061a14006800f001a000c002800900160014231800d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438848 : (runProg 6 (evenMask 217) (s2438848,get4 s2438848 0) p2438848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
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
  intro h32 h44 h52 h54 h56 h58 h59 h64 h91 h96 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1124 7),(R u70 Z1938 70),(R Z2695 u120 120)⟩,⟨⟨(R Z473 u66 66),Z4081,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u96 (R u91 Z1408 91) 96),(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u70 Z668 70),Z4157,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1617 96),Z2346,Z3403⟩,⟨Z880,Z1763,Z2467,Z3653⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3882,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),Z1979,(R u54 Z2759 54)⟩,⟨⟨Z528,(R (R Z4109 u56 56) u120 120),Z528,Z528⟩,Z1431,Z2251,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u7 Z706 7),(R u96 Z1639 96),Z2374,Z3469⟩,⟨Z928,(R Z1798 u67 67),Z2487,Z3712⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4029,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1291 u58 58),(R (R Z2035 u8 8) u56 56),Z2844⟩,⟨⟨Z566,Z4125,Z566,Z566⟩,Z1500,Z2267,(R u96 Z3306 96)⟩,⟨(R u96 Z771 96),Z1694,Z2398,Z3524⟩,⟨(R Z977 u52 52),Z1847,Z2583,Z3758⟩⟩,⟨⟨⟨Z434,Z4049,Z434,Z434⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2086,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z613,Z4141,Z613,Z613⟩,Z1526,(R u125 Z2316 125),Z3341⟩,⟨(R u65 Z824 65),Z1727,Z2427,Z3596⟩,⟨(R Z1053 u69 69),Z1886,Z2639,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1130 7),(R u70 Z1949 70),Z2700⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z4085,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u96 Z1412 96),(R (R Z2193 u44 44) u59 59),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u70 Z676 70),Z4161,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1627 96),Z2357,Z3417⟩,⟨Z889,Z1774,Z2472,Z3665⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3886,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1223 57),(R u71 Z1994 71),(R u54 Z2770 54)⟩,⟨⟨Z539,Z4113,Z539,Z539⟩,(R Z1450 u61 61),Z2255,(R u125 Z3241 125)⟩,⟨(R u71 Z721 71),(R u1 Z1649 1),Z2383,Z3479⟩,⟨(R u91 Z935 91),(R (R Z1820 u44 44) u52 52),(R u57 Z2497 57),Z3718⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4036,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1309,(R (R Z2060 u72 72) u120 120),(R Z2853 u120 120)⟩,⟨⟨Z576,Z4129,Z576,Z576⟩,(R u96 Z1509 96),Z2273,Z3318⟩,⟨(R u96 Z781 96),Z1701,Z2409,Z3563⟩,⟨Z986,Z1851,(R (R (R Z2592 u113 113) u118 118) u122 122),Z3763⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4054,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1389,Z2135,Z3096⟩,⟨⟨Z633,Z4145,Z633,Z633⟩,Z1550,Z2331,Z3372⟩,⟨Z847,Z1736,Z2432,Z3611⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z1902 u69 69),(R (R Z2646 u113 113) u123 123),Z3818⟩⟩⟩,⟨⟨⟨⟨Z141,Z3873,Z141,Z141⟩,(R u71 Z1146 71),(R u7 Z1965 7),(R u54 Z2707 54)⟩,⟨⟨(R u91 Z506 91),Z4089,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1416,Z2205,(R u54 Z3178 54)⟩,⟨⟨(R u7 Z688 7),Z4165,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1631 96),Z2361,Z3427⟩,⟨Z899,Z1780,Z2476,Z3690⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4021,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1235 57),(R u71 Z2002 71),Z2806⟩,⟨⟨(R Z552 u44 44),Z4117,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1475 u89 89),Z2259,(R Z3262 u123 123)⟩,⟨(R u71 Z730 71),(R u1 Z1656 1),Z2387,Z3501⟩,⟨(R Z947 u67 67),(R (R Z1825 u44 44) u52 52),(R u57 Z2505 57),Z3733⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4040,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2070 57),(R Z2857 u120 120)⟩,⟨⟨Z580,Z4133,Z580,Z580⟩,Z1513,Z2283,Z3323⟩,⟨(R u1 Z798 1),(R Z1715 u2 2),Z2413,Z3569⟩,⟨Z1001,(R Z1874 u5 5),Z2607,Z3775⟩⟩,⟨⟨⟨Z453,Z4058,Z453,Z453⟩,(R (R Z1396 u27 27) u32 32),(R Z2142 u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u6 Z644 6),(R (R Z4149 u56 56) u120 120),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1564 96),Z2335,Z3378⟩,⟨Z860,Z1746,Z2450,Z3632⟩,⟨(R u70 Z1086 70),(R u54 (R u6 Z1915 6) 54),Z2681,Z3833⟩⟩⟩,⟨⟨⟨⟨Z187,Z3878,Z187,Z187⟩,(R u71 Z1153 71),(R u7 Z1974 7),Z2719⟩,⟨⟨(R u91 Z516 91),Z4105,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u96 Z1420 96),(R (R Z2220 u105 105) u123 123),Z3231⟩,⟨(R u7 Z697 7),(R u96 Z1635 96),Z2368,Z3441⟩,⟨(R (R Z919 u3 3) u27 27),Z1789,Z2482,Z3703⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4025,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1275,Z2011,Z2821⟩,⟨⟨Z557,Z4121,Z557,Z557⟩,Z1488,Z2263,(R u96 Z3297 96)⟩,⟨Z746,(R u65 Z1673 65),Z2392,Z3510⟩,⟨Z972,Z1837,(R u54 Z2547 54),Z3746⟩⟩,⟨⟨⟨Z424,(R (R Z4044 u56 56) u120 120),Z424,Z424⟩,(R u91 Z1356 91),(R u57 Z2078 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z601 u5 5),Z4137,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1520 96),(R Z2301 u61 61),Z3333⟩,⟨(R u1 Z808 1),Z1721,Z2418,Z3589⟩,⟨Z1022,Z1880,(R (R Z2619 u52 52) u59 59),Z3784⟩⟩,⟨⟨⟨Z463,Z4062,Z463,Z463⟩,(R u91 Z1404 91),Z2161,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u6 Z653 6),Z4153,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1572 91),Z2341,Z3385⟩,⟨Z872,Z1751,(R (R Z2460 u44 44) u64 64),Z3642⟩,⟨(R u70 Z1100 70),(R u6 Z1923 6),Z2688,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1126 7),(R u70 Z1940 70),(R Z2696 u120 120)⟩,⟨⟨Z474,Z4082,Z474,Z474⟩,(R u91 Z1409 91),Z2170,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u70 Z670 70),(R (R Z4158 u56 56) u120 120),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1619 96),Z2348,Z3408⟩,⟨Z882,(R Z1769 u3 3),Z2468,Z3654⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3883,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u96 Z1194 96),(R u71 Z1988 71),(R u54 Z2760 54)⟩,⟨⟨Z532,Z4110,Z532,Z532⟩,Z1434,Z2252,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u71 Z714 71),Z1640,Z2379,Z3470⟩,⟨(R u91 Z929 91),Z1799,(R u57 Z2490 57),Z3713⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4030,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1292 u58 58),Z2038,Z2845⟩,⟨⟨Z569,Z4126,Z569,Z569⟩,(R Z1502 u32 32),Z2268,(R u96 Z3309 96)⟩,⟨Z772,Z1695,Z2399,Z3545⟩,⟨Z978,Z1848,(R (R (R Z2588 u113 113) u118 118) u122 122),Z3759⟩⟩,⟨⟨⟨Z437,Z4051,Z437,Z437⟩,(R (R u91 Z1373 91) u123 123),Z2117,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z619,Z4142,Z619,Z619⟩,Z1532,(R Z2324 u105 105),Z3351⟩,⟨(R u65 Z830 65),Z1730,Z2429,Z3602⟩,⟨(R Z1054 u69 69),Z1889,(R (R Z2641 u113 113) u123 123),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1139 71),(R Z1952 u118 118),(R u54 Z2703 54)⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R (R Z4086 u56 56) u120 120),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u96 Z1413 96),(R (R Z2194 u44 44) u59 59),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u70 Z677 70),(R (R Z4162 u56 56) u120 120),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1628 96),Z2358,Z3422⟩,⟨(R Z894 u66 66),Z1775,Z2473,Z3666⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4015,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1225 57),(R u71 Z1997 71),(R u54 Z2771 54)⟩,⟨⟨(R Z549 u44 44),Z4114,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1451 u61 61),Z2256,(R u125 Z3251 125)⟩,⟨(R u71 Z723 71),(R u1 Z1650 1),Z2384,Z3483⟩,⟨Z937,(R Z1821 u44 44),(R u57 Z2499 57),Z3719⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4037,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1312,(R (R Z2061 u72 72) u120 120),(R Z2854 u120 120)⟩,⟨⟨Z577,Z4130,Z577,Z577⟩,(R u96 Z1510 96),Z2274,Z3319⟩,⟨(R u96 Z784 96),Z1704,Z2410,Z3564⟩,⟨Z987,Z1860,(R (R Z2593 u118 118) u122 122),Z3767⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4055,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1390,(R (R Z2138 u44 44) u58 58),Z3098⟩,⟨⟨(R u6 Z635 6),Z4146,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1555 u27 27) u32 32),Z2332,Z3373⟩,⟨Z849,(R Z1741 u66 66),Z2433,Z3613⟩,⟨(R u54 (R u6 Z1073 6) 54),Z1905,Z2675,Z3823⟩⟩⟩,⟨⟨⟨⟨Z161,Z3874,Z161,Z161⟩,(R u71 Z1148 71),(R u7 Z1967 7),(R u54 Z2710 54)⟩,⟨⟨Z507,Z4102,Z507,Z507⟩,Z1417,Z2214,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4166,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1632 96),Z2362,Z3434⟩,⟨Z902,Z1783,Z2477,Z3696⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4022,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1269,(R u71 Z2003 71),Z2817⟩,⟨⟨(R Z553 u44 44),Z4118,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1481,Z2260,Z3291⟩,⟨(R u71 Z732 71),(R u1 Z1659 1),Z2388,Z3505⟩,⟨Z951,Z1827,(R u57 Z2506 57),Z3735⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4041,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2072 57),(R u57 Z2926 57)⟩,⟨⟨Z590,Z4134,Z590,Z590⟩,Z1514,(R Z2297 u61 61),Z3327⟩,⟨(R u1 Z802 1),(R Z1716 u2 2),Z2414,Z3570⟩,⟨Z1002,(R Z1875 u5 5),(R (R Z2615 u52 52) u59 59),Z3776⟩⟩,⟨⟨⟨Z457,(R (R Z4059 u56 56) u120 120),Z457,Z457⟩,(R (R Z1400 u27 27) u32 32),(R (R Z2143 u44 44) u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z647 6),Z4150,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 (R u91 Z1565 91) 96),Z2336,Z3380⟩,⟨Z863,Z1747,(R (R Z2456 u44 44) u64 64),Z3633⟩,⟨(R u70 Z1089 70),(R u6 Z1918 6),Z2682,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3879,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1155 71),(R u7 Z1976 7),(R Z2726 u61 61)⟩,⟨⟨(R u91 Z519 91),Z4106,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1421,(R Z2221 u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z700 7),(R u96 Z1636 96),Z2369,Z3443⟩,⟨(R (R Z923 u3 3) u27 27),(R Z1794 u67 67),Z2483,Z3707⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4026,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1277,Z2016,Z2823⟩,⟨⟨Z558,Z4122,Z558,Z558⟩,Z1490,Z2264,(R u96 Z3300 96)⟩,⟨Z752,(R u65 Z1679 65),Z2394,Z3512⟩,⟨(R Z973 u52 52),Z1839,(R u54 Z2548 54),Z3749⟩⟩,⟨⟨⟨Z425,Z4045,Z425,Z425⟩,(R u91 Z1365 91),(R u57 Z2080 57),Z3052⟩,⟨⟨(R Z602 u5 5),Z4138,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1522 96),(R Z2302 u61 61),Z3335⟩,⟨(R u1 Z811 1),Z1722,Z2419,Z3591⟩,⟨(R Z1027 u5 5),Z1881,(R Z2620 u59 59),Z3786⟩⟩,⟨⟨⟨Z466,Z4078,Z466,Z466⟩,(R u91 Z1405 91),(R (R Z2164 u105 105) u122 122),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u70 Z661 70),(R (R Z4154 u56 56) u120 120),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1578 91),Z2342,Z3386⟩,⟨Z873,Z1752,(R (R Z2461 u44 44) u64 64),Z3645⟩,⟨(R Z1105 u118 118),(R u54 (R u6 Z1924 6) 54),Z2689,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1127 7),(R u70 Z1944 70),(R Z2698 u120 120)⟩,⟨⟨Z478,Z4083,Z478,Z478⟩,(R u91 Z1410 91),Z2188,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u70 Z673 70),Z4159,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1623 96),Z2351,Z3413⟩,⟨Z884,(R Z1772 u3 3),Z2469,Z3656⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3884,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u96 Z1200 96),(R u71 Z1991 71),(R u54 Z2761 54)⟩,⟨⟨Z533,Z4111,Z533,Z533⟩,Z1439,Z2253,(R u125 Z3239 125)⟩,⟨(R u71 Z717 71),(R u1 Z1644 1),Z2381,Z3472⟩,⟨Z931,Z1800,(R u57 Z2493 57),Z3715⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4031,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1293 u58 58),Z2042,Z2849⟩,⟨⟨Z572,Z4127,Z572,Z572⟩,(R Z1505 u32 32),Z2269,(R Z3311 u120 120)⟩,⟨(R u96 Z775 96),Z1696,Z2401,Z3546⟩,⟨Z981,Z1849,(R (R (R Z2589 u113 113) u118 118) u122 122),Z3760⟩⟩,⟨⟨⟨Z440,Z4052,Z440,Z440⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2124,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R Z627 u69 69),(R (R Z4143 u56 56) u120 120),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1534,Z2329,Z3353⟩,⟨(R (R Z840 u89 89) u113 113),Z1731,Z2430,Z3606⟩,⟨(R Z1056 u69 69),Z1890,(R (R Z2642 u113 113) u123 123),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1142 71),Z1958,(R u54 Z2704 54)⟩,⟨⟨Z501,Z4087,Z501,Z501⟩,(R u96 Z1414 96),(R (R Z2195 u44 44) u59 59),(R u125 Z3155 125)⟩,⟨⟨(R u70 Z679 70),(R (R Z4163 u56 56) u120 120),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1629 96),Z2359,Z3424⟩,⟨(R Z896 u66 66),Z1777,Z2474,Z3670⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4016,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1226 57),(R u71 Z1999 71),(R (R u54 Z2776 54) u56 56)⟩,⟨⟨(R Z550 u44 44),Z4115,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1453 u61 61),Z2257,(R u125 Z3252 125)⟩,⟨(R u71 Z726 71),(R u1 Z1653 1),Z2385,Z3491⟩,⟨(R u91 Z939 91),(R (R Z1823 u44 44) u52 52),(R u57 Z2502 57),Z3721⟩⟩,⟨⟨⟨Z391,Z4038,Z391,Z391⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2063 u72 72) u120 120),(R Z2855 u120 120)⟩,⟨⟨Z578,Z4131,Z578,Z578⟩,(R u96 Z1511 96),Z2275,Z3320⟩,⟨(R Z787 u72 72),Z1707,Z2411,Z3566⟩,⟨Z990,Z1866,Z2594,Z3769⟩⟩,⟨⟨⟨Z450,Z4056,Z450,Z450⟩,Z1391,(R (R Z2140 u44 44) u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u6 Z638 6),Z4147,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1559 u27 27) u32 32),Z2333,Z3375⟩,⟨Z854,(R Z1744 u66 66),Z2435,Z3620⟩,⟨(R u54 (R u6 Z1076 6) 54),(R u6 Z1909 6),Z2676,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3875,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1150 71),(R u7 Z1968 7),Z2712⟩,⟨⟨(R u91 Z510 91),Z4103,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u96 Z1418 96),(R (R Z2217 u105 105) u123 123),(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u7 Z694 7),Z4167,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1633 96),Z2366,Z3437⟩,⟨Z905,Z1784,Z2478,Z3697⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4023,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1270,(R u71 Z2004 71),Z2819⟩,⟨⟨Z554,(R (R Z4119 u56 56) u120 120),Z554,Z554⟩,Z1486,Z2261,(R u96 Z3294 96)⟩,⟨Z735,Z1661,Z2389,Z3508⟩,⟨Z953,Z1828,Z2511,Z3737⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4042,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1321 u122 122),(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨Z596,Z4135,Z596,Z596⟩,(R u96 Z1518 96),(R Z2299 u61 61),Z3328⟩,⟨(R u1 Z804 1),(R Z1718 u2 2),Z2415,Z3581⟩,⟨Z1003,(R Z1876 u5 5),(R (R Z2616 u52 52) u59 59),Z3778⟩⟩,⟨⟨⟨Z459,Z4060,Z459,Z459⟩,(R u96 (R u91 Z1402 91) 96),Z2154,(R Z3103 u123 123)⟩,⟨⟨(R u6 Z650 6),Z4151,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 (R u91 Z1566 91) 96),Z2339,Z3382⟩,⟨(R Z866 u2 2),Z1748,(R (R Z2458 u44 44) u64 64),Z3635⟩,⟨(R u70 Z1095 70),(R u6 Z1920 6),Z2683,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3880,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1156 71),(R u7 Z1977 7),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨(R Z522 u67 67),Z4107,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1428,(R (R Z2222 u105 105) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z701 7),(R u96 Z1637 96),Z2371,Z3445⟩,⟨(R (R Z924 u3 3) u27 27),(R Z1795 u67 67),Z2484,Z3708⟩⟩,⟨⟨⟨Z368,Z4027,Z368,Z368⟩,Z1283,Z2022,Z2824⟩,⟨⟨Z560,Z4123,Z560,Z560⟩,Z1491,Z2265,Z3302⟩,⟨(R (R Z760 u8 8) u32 32),(R (R Z1687 u105 105) u113 113),Z2395,Z3517⟩,⟨(R Z975 u52 52),Z1841,Z2551,Z3754⟩⟩,⟨⟨⟨Z431,Z4046,Z431,Z431⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u57 Z2081 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z607,Z4139,Z607,Z607⟩,(R u96 Z1523 96),(R u125 Z2305 125),Z3337⟩,⟨Z814,Z1724,Z2421,Z3593⟩,⟨Z1037,Z1883,Z2627,Z3787⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4079,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u96 (R u91 Z1406 91) 96),(R (R Z2166 u105 105) u122 122),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u70 Z664 70),Z4155,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1579 91),Z2343,Z3388⟩,⟨Z875,Z1754,Z2464,Z3651⟩,⟨(R u7 Z1116 7),(R u54 (R u6 Z1925 6) 54),Z2693,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3862,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1129 7),(R u70 Z1946 70),(R Z2699 u120 120)⟩,⟨⟨Z481,Z4084,Z481,Z481⟩,(R u91 Z1411 91),(R (R Z2191 u44 44) u59 59),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u70 Z674 70),Z4160,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1626 96),Z2356,Z3415⟩,⟨Z886,Z1773,Z2470,Z3663⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3885,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1212 u72 72) u120 120),(R u71 Z1993 71),(R u54 Z2762 54)⟩,⟨⟨Z538,Z4112,Z538,Z538⟩,Z1440,Z2254,(R u125 Z3240 125)⟩,⟨(R u71 Z720 71),(R u1 Z1647 1),Z2382,Z3473⟩,⟨(R u91 Z933 91),Z1812,(R u57 Z2496 57),Z3716⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4032,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1294 u58 58),Z2048,Z2850⟩,⟨⟨Z574,(R (R Z4128 u56 56) u120 120),Z574,Z574⟩,(R u96 Z1508 96),Z2271,Z3317⟩,⟨(R u96 Z777 96),Z1698,Z2404,Z3550⟩,⟨Z984,Z1850,(R (R Z2591 u113 113) u122 122),Z3762⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4053,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1375,Z2126,Z3095⟩,⟨⟨(R Z628 u69 69),Z4144,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1549,Z2330,Z3357⟩,⟨Z845,Z1733,Z2431,Z3610⟩,⟨Z1057,(R Z1901 u69 69),(R (R Z2644 u113 113) u123 123),Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3868,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1144 71),(R u7 Z1962 7),(R u54 Z2706 54)⟩,⟨⟨(R u91 Z503 91),Z4088,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1415,Z2203,Z3158⟩,⟨⟨Z682,(R (R Z4164 u56 56) u120 120),Z682,Z682⟩,(R u96 Z1630 96),Z2360,Z3425⟩,⟨Z898,Z1778,Z2475,Z3684⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4020,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1234 57),(R u71 Z2000 71),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨(R Z551 u44 44),Z4116,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1454 u61 61),Z2258,(R u125 Z3253 125)⟩,⟨(R u71 Z729 71),(R u1 Z1655 1),Z2386,Z3498⟩,⟨(R u91 Z942 91),(R (R Z1824 u44 44) u52 52),(R u57 Z2503 57),Z3722⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4039,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2067 57),(R Z2856 u120 120)⟩,⟨⟨Z579,Z4132,Z579,Z579⟩,Z1512,Z2276,Z3321⟩,⟨(R u1 Z795 1),Z1710,Z2412,Z3568⟩,⟨Z998,Z1869,Z2606,Z3773⟩⟩,⟨⟨⟨Z451,Z4057,Z451,Z451⟩,Z1395,(R (R Z2141 u44 44) u58 58),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z641 6),Z4148,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 (R u91 Z1561 91) 96),Z2334,Z3376⟩,⟨Z856,(R Z1745 u66 66),Z2439,Z3627⟩,⟨(R u54 (R u6 Z1077 6) 54),(R u6 Z1912 6),Z2677,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3876,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1152 71),(R u7 Z1971 7),Z2713⟩,⟨⟨(R u91 Z512 91),Z4104,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u96 Z1419 96),(R (R Z2219 u105 105) u123 123),Z3211⟩,⟨(R u7 Z695 7),(R u96 Z1634 96),Z2367,Z3439⟩,⟨Z911,Z1786,Z2479,Z3699⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4024,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1272,Z2005,Z2820⟩,⟨⟨Z555,Z4120,Z555,Z555⟩,Z1487,Z2262,Z3296⟩,⟨Z739,(R u65 Z1670 65),Z2390,Z3509⟩,⟨Z965,Z1830,Z2541,Z3739⟩⟩,⟨⟨⟨Z421,Z4043,Z421,Z421⟩,(R u91 Z1354 91),(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨Z599,(R (R Z4136 u56 56) u120 120),Z599,Z599⟩,(R u96 Z1519 96),(R Z2300 u61 61),Z3331⟩,⟨(R u1 Z806 1),Z1720,Z2416,Z3586⟩,⟨Z1013,Z1879,(R (R Z2618 u52 52) u59 59),Z3780⟩⟩,⟨⟨⟨Z460,Z4061,Z460,Z460⟩,(R u91 Z1403 91),Z2158,(R Z3104 u122 122)⟩,⟨⟨(R u6 Z651 6),Z4152,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 (R u91 Z1567 91) 96),Z2340,Z3384⟩,⟨(R Z868 u2 2),Z1749,(R Z2459 u64 64),Z3641⟩,⟨(R u70 Z1097 70),(R u54 (R u6 Z1921 6) 54),Z2687,Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3881,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1163,(R u7 Z1978 7),(R u54 Z2758 54)⟩,⟨⟨Z527,Z4108,Z527,Z527⟩,Z1430,Z2250,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z703 7),(R u96 Z1638 96),Z2372,Z3446⟩,⟨(R u91 Z926 91),(R Z1797 u67 67),Z2485,Z3710⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4028 u56 56) u120 120),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1286,(R (R Z2034 u8 8) u56 56),(R Z2829 u56 56)⟩,⟨⟨Z562,Z4124,Z562,Z562⟩,Z1499,Z2266,(R u96 Z3303 96)⟩,⟨(R (R Z763 u8 8) u32 32),Z1693,Z2396,Z3519⟩,⟨(R Z976 u52 52),Z1846,(R (R Z2565 u52 52) u58 58),Z3756⟩⟩,⟨⟨⟨Z433,Z4047,Z433,Z433⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u57 Z2083 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z610,Z4140,Z610,Z610⟩,Z1525,(R u125 Z2310 125),Z3339⟩,⟨(R u65 Z821 65),Z1725,Z2425,Z3595⟩,⟨(R Z1051 u69 69),Z1884,Z2630,Z3789⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4080,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u96 (R u91 Z1407 91) 96),(R (R Z2167 u105 105) u122 122),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u70 Z667 70),Z4156,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1616 96),Z2345,Z3390⟩,⟨Z876,Z1760,Z2465,Z3652⟩,⟨(R u7 Z1120 7),(R u70 Z1935 70),(R Z2694 u120 120),Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
