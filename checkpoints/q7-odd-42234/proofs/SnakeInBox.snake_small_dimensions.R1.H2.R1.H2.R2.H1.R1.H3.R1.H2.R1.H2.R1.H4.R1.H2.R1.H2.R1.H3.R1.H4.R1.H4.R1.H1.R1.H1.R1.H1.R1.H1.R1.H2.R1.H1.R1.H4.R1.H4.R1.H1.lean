import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2473924 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9224435015574619766954) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 3293515) (lf 15503581351) (lf 15503581351)) (lf 139101174472861) (lf 135804653068487)) (node (node (lf 927837191354318982) (lf 1080995317913796814) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 12214255623) (lf 12684992677) (lf 12684992677)) (lf 9445602264933595480224) (lf 68725987057741)) (node (node (lf 118759605141654) (lf 141303956299993) (lf 118759605141654) (lf 118759605141654)) (node (lf 33538661834773) (lf 131953475846196) (lf 33538661834773) (lf 33538661834773)) (lf 127557846040774) (lf 141302345474265)) (node (node (lf 8191210140627843104918) (lf 3244301) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526453) (lf 136354475212896) (lf 12953526453) (lf 12953526453)) (lf 16040845519) (lf 4058752127208773959718))) (node (node (node (lf 1089541) (lf 68727060930605) (lf 1089541) (lf 1089541)) (node (lf 101166882275492) (lf 3178861) (lf 101166882275492) (lf 101166882275492)) (lf 4362592311) (lf 1549304248956297302)) (node (node (lf 3025491222364862709779) (lf 132507192107217) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11745452199) (lf 15435874311) (lf 11745452199) (lf 11745452199)) (lf 15235326147) (lf 1135028616763637916)) (node (node (lf 120409073885339) (lf 16846250203) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571364) (lf 12482936890) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410416439491) (lf 7181492323)) (node (node (lf 8265006124671624773776) (lf 3277079) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 279255615845777434) (lf 138555109113976) (lf 279255615845777434) (lf 279255615845777434)) (lf 16175079633) (lf 9076870068535266164902))) (node (node (node (lf 368645) (lf 132507057823917) (lf 368645) (lf 368645)) (node (lf 96218878664867) (lf 12214255621) (lf 96218878664867) (lf 96218878664867)) (lf 864796144299262110) (lf 423388948615217178)) (node (node (lf 10537312403) (lf 9445818464106941382832) (lf 10537312403) (lf 10537312403)) (node (lf 16174686383) (lf 12885426193) (lf 16174686383) (lf 16174686383)) (lf 1026932878448541828) (lf 6376054815)) (node (node (lf 4093878293) (lf 1153060609606910172) (lf 4093878293) (lf 4093878293)) (node (lf 105015777091751) (lf 128655746220096) (lf 105015777091751) (lf 105015777091751)) (lf 7315529805) (lf 59930430972003)) (node (node (lf 12013854883) (lf 3211559) (lf 12013854883) (lf 12013854883)) (lf 1548349) (lf 14698569875) (lf 16175145191))) (node (node (node (lf 385041) (lf 62129856897071) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 15435874309) (lf 3020251173) (lf 3020251173)) (lf 106115691389089) (lf 8191345281055680184474)) (node (node (lf 100615985488019) (lf 1126035161941164210) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959840787) (lf 16107044881) (lf 3959840787) (lf 3959840787)) (lf 127008023109831) (lf 53332555800609)) (node (node (lf 2214846491) (lf 1157563659344281824) (lf 2214846491) (lf 2214846491)) (node (lf 35737953558581) (lf 126458199326806) (lf 35737953558581) (lf 35737953558581)) (lf 5436465227) (lf 128108474425509)) (node (node (lf 12148121765) (lf 3211577) (lf 12148121765) (lf 12148121765)) (lf 68723570810909) (lf 1761367) (lf 59930565173291)))) (node (node (node (node (lf 548899) (lf 68727060930667) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 3244369) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808194401697964) (lf 9076798002144061571270)) (node (node (lf 1319057) (lf 1076488969238724782) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 12885426183) (lf 1433647) (lf 1433647)) (lf 4765294659) (lf 105180088500219139439820828)) (node (node (lf 50029859676187) (lf 141303956185305) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339638464533) (lf 105565330604086) (lf 31339638464533) (lf 31339638464533)) (lf 58829979623499) (lf 141302345375905)) (node (node (lf 10625612834976808796176) (lf 3162383) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 16711622837) (lf 131956697071716) (lf 16711622837) (lf 16711622837)) (lf 62128917192781) (lf 128108608643271))) (node (node (node (lf 1220741) (lf 110016824881924623227781164) (lf 1220741) (lf 1220741)) (node (lf 127555698294950) (lf 3252619) (lf 127555698294950) (lf 127555698294950)) (lf 4228341807) (lf 16711885015)) (node (node (lf 14161191059) (lf 141303419363537) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 16107044871) (lf 16040452263) (lf 16040452263)) (lf 14161633475) (lf 53332690034767)) (node (node (lf 120409073868947) (lf 2072701) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 125356808634426) (lf 846777897163456660) (lf 846777897163456660)) (lf 981897982156300482) (lf 7181459491)) (node (node (lf 6644080675) (lf 3277083) (lf 6644080675) (lf 6644080675)) (lf 103916399648923) (lf 6107603027) (lf 66527500755045))) (node (node (node (lf 9887797121271134814212) (lf 139104127590573) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204227498147) (lf 12885426181) (lf 129204227498147) (lf 129204227498147)) (lf 35738222010417) (lf 122610379350219)) (node (node (lf 810733704834072708) (lf 679987) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132504104607917) (lf 14362001425) (lf 132504104607917) (lf 132504104607917)) (lf 56630687948871) (lf 123710025162959)) (node (node (lf 10805813403) (lf 1139548160517701820) (lf 10805813403) (lf 10805813403)) (node (lf 105015642841239) (lf 14362001492) (lf 105015642841239) (lf 105015642841239)) (lf 14027432139) (lf 59930162520101)) (node (node (lf 8338730055520019054755) (lf 3195179) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311931) (lf 51132995625029) (lf 136905372803301))) (node (node (node (lf 647199) (lf 61030076833871) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 16107044869) (lf 4094042157) (lf 4094042157)) (lf 141300197744801) (lf 9224371956382669815962)) (node (node (lf 10805764245) (lf 16577781975) (lf 10805764245) (lf 10805764245)) (node (lf 12148170915) (lf 16912449553) (lf 12148170915) (lf 12148170915)) (lf 15637995717) (lf 436900847076114464)) (node (node (lf 4228112411) (lf 1157561459784024256) (lf 4228112411) (lf 4228112411)) (node (lf 1405189058732695606) (lf 138552827412566) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 6375989323) (lf 130307497435301)) (node (node (lf 8412526040113556504708) (lf 3350935) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187757) (lf 52232641470487) (lf 486447590205374506)))) (node (node (node (node (lf 1597573) (lf 59930565189709) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 3277145) (lf 12416508069) (lf 12416508069)) (lf 9298023808193998979228) (lf 9076798002144061472918)) (node (node (lf 1543675923) (lf 62129722695729) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 14362001415) (lf 3154468903) (lf 3154468903)) (lf 5570617411) (lf 123709890977949)) (node (node (lf 10404224882845128286226) (lf 1153058410315186360) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 270245118056103956) (lf 123157516910646) (lf 270245118056103956) (lf 270245118056103956)) (lf 12175256455500821782594) (lf 9445746397716005126304)) (node (node (lf 123705863954589) (lf 3293455) (lf 123705863954589) (lf 123705863954589)) (node (lf 2039993) (lf 131956831289446) (lf 2039993) (lf 2039993)) (lf 123709085573325) (lf 135805726941383))) (node (node (node (lf 319495) (lf 132507057873069) (lf 319495) (lf 319495)) (node (lf 58827026571307) (lf 1089543) (lf 58827026571307) (lf 58827026571307)) (lf 106115691405487) (lf 1843417)) (node (node (lf 12013756563) (lf 141303419347121) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446959) (lf 16912449543) (lf 62126769446959) (lf 62126769446959)) (lf 55531042021443) (lf 6510338135)) (node (node (lf 1286173) (lf 8389361724) (lf 1286173) (lf 1286173)) (node (lf 34638441930775) (lf 136351925076026) (lf 34638441930775) (lf 34638441930775)) (lf 1053962173398212802) (lf 15369789603)) (node (node (lf 3422904355) (lf 3277089) (lf 3422904355) (lf 3422904355)) (lf 105015911211163) (lf 5839151171) (lf 1621361844068098150))) (node (node (node (lf 1286277) (lf 9298240007368015970476) (lf 1286277) (lf 1286277)) (node (lf 129205167055019) (lf 14362001413) (lf 129205167055019) (lf 129205167055019)) (lf 292768064666533920) (lf 121510733439131)) (node (node (lf 10256632915856606773254) (lf 2023635) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691421747) (lf 15033171985) (lf 3691421747) (lf 3691421747)) (lf 14430036163) (lf 1008928926708973774)) (node (node (lf 10805813397) (lf 141304224751809) (lf 10805813397) (lf 10805813397)) (node (lf 135801968320663) (lf 15435874388) (lf 135801968320663) (lf 135801968320663)) (lf 14027432133) (lf 57731139018789)) (node (node (lf 10773132750418740527108) (lf 3326251) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 68723570860077) (lf 51133264076821) (lf 16712016101))) (node (node (node (lf 1433745) (lf 7449927727) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 16912449541) (lf 7315365933) (lf 7315365933)) (lf 106115557105825) (lf 53332555816989)) (node (node (lf 12416458901) (lf 2039929) (lf 12416458901) (lf 12416458901)) (node (lf 12282388627) (lf 105565196386356) (lf 12282388627) (lf 12282388627)) (lf 14564335813) (lf 123710025212113)) (node (node (lf 12819112095) (lf 3219847) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297269) (lf 128657491050586) (lf 136901614297269) (lf 136901614297269)) (lf 14027448519) (lf 1062975421309026468)) (node (node (lf 56628540137507) (lf 3342661) (lf 56628540137507) (lf 56628540137507)) (lf 103916399665309) (lf 423386749323493398) (lf 130307900334251)))) (node (node (node (node (lf 1335443) (lf 68727060930661) (lf 1335443) (lf 1335443)) (node (lf 12416589989) (lf 3178857) (lf 12416589989) (lf 12416589989)) (lf 35738356244511) (lf 66526426882133)) (node (node (lf 1812127763) (lf 508967238012370992) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 15033171975) (lf 11879702699) (lf 11879702699)) (lf 3615931174303144902723) (lf 139103322218653)) (node (node (lf 102815008792731) (lf 1153058409375531192) (lf 102815008792731) (lf 102815008792731)) (node (lf 99517816152213) (lf 131953610063926) (lf 99517816152213) (lf 99517816152213)) (lf 129206509478091) (lf 6913040483)) (node (node (lf 12953329821) (lf 3277077) (lf 12953329821) (lf 12953329821)) (node (lf 279256166205636650) (lf 136355146301546) (lf 279256166205636650) (lf 279256166205636650)) (lf 132506252353743) (lf 9076870068535266394310))) (node (node (node (lf 1630343) (lf 139104127639757) (lf 1630343) (lf 1630343)) (node (lf 58827831861283) (lf 1089553) (lf 58827831861283) (lf 58827831861283)) (lf 105015911309487) (lf 51133398278171)) (node (node (lf 46732801122323) (lf 9445818464107210014928) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 12214255633) (lf 11879702701) (lf 11879702701)) (lf 13758931139) (lf 6376087639)) (node (node (lf 6241361947) (lf 141304224653533) (lf 6241361947) (lf 6241361947)) (node (lf 252231819058266134) (lf 119859653066816) (lf 252231819058266134) (lf 252231819058266134)) (lf 6241755211) (lf 15772442819)) (node (node (lf 11476967587) (lf 3227941) (lf 11476967587) (lf 11476967587)) (lf 9224227824150620029082) (lf 14698602707) (lf 15638257893))) (node (node (node (lf 1679517) (lf 62129856929895) (lf 1679517) (lf 1679517)) (node (lf 1053944578930204834) (lf 15033171973) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115691421873) (lf 122610245001371)) (node (node (lf 14429642899) (lf 2056371) (lf 14429642899) (lf 14429642899)) (node (lf 3959873587) (lf 15435874321) (lf 3959873587) (lf 3959873587)) (lf 15503909063) (lf 1004422578034032798)) (node (node (lf 14832345237) (lf 141303956250849) (lf 14832345237) (lf 14832345237)) (node (lf 9076626847213796245654) (lf 16912449620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906480325) (lf 468429893160960036)) (node (node (lf 15369281699) (lf 3309873) (lf 15369281699) (lf 15369281699)) (lf 68723839311925) (lf 414379549934632980) (lf 1974505))) (node (node (node (lf 1695879) (lf 132507192058063) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 1105937) (lf 15906218155) (lf 15906218155)) (lf 141300197630113) (lf 68725718605853)) (node (node (lf 101165808402580) (lf 8120893496) (lf 101165808402580) (lf 101165808402580)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (lf 1044953874766020804) (lf 141302345490649)) (node (node (lf 14966579355) (lf 3326211) (lf 14966579355) (lf 14966579355)) (node (lf 1515703) (lf 125359358771296) (lf 1515703) (lf 1515703)) (lf 14966972619) (lf 57731273482279)) (node (node (lf 11745419427) (lf 3162443) (lf 11745419427) (lf 11745419427)) (lf 106115557138605) (lf 135804250415255) (lf 9224444023324234498250))))) (node (node (node (node (node (lf 286727) (lf 9224444022773874507946) (lf 286727) (lf 286727)) (node (lf 15503646887) (lf 3342667) (lf 15503646887) (lf 15503646887)) (lf 139100905971885) (lf 122609976533143)) (node (node (lf 270353) (lf 1080995317913796782) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 12214919222) (lf 15906218149) (lf 15906218149)) (lf 9445602264933327044768) (lf 68725987057693)) (node (node (lf 118759605141652) (lf 141303956299961) (lf 118759605141652) (lf 118759605141652)) (node (lf 29140480991253) (lf 136351522422836) (lf 29140480991253) (lf 29140480991253)) (lf 127557846040772) (lf 141302345474257)) (node (node (lf 1318945) (lf 3260685) (lf 1318945) (lf 1318945)) (node (lf 136902151184565) (lf 138553498501216) (lf 136902151184565) (lf 136902151184565)) (lf 8781650092566125297862) (lf 468430992672604198))) (node (node (node (lf 172037) (lf 68726792429645) (lf 172037) (lf 172037)) (node (lf 1044936280432230564) (lf 3309933) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 4362592303) (lf 15101272279)) (node (node (lf 10134659219) (lf 132507192107185) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 15436144742) (lf 12819226795) (lf 12819226795)) (lf 13624729795) (lf 1135030266232406172)) (node (node (lf 102815008776339) (lf 16846250171) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571348) (lf 117660227125306) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206509461699) (lf 6913024067)) (node (node (lf 1335331) (lf 3162395) (lf 1335331) (lf 1335331)) (lf 105016045559979) (lf 8855446076609906966672) (lf 9076870067985174806694))) (node (node (node (lf 368669) (lf 139104396091597) (lf 368669) (lf 368669)) (node (lf 102816082665643) (lf 12214902838) (lf 102816082665643) (lf 102816082665643)) (lf 864796144030826654) (lf 414381199000682522)) (node (node (lf 12147925139) (lf 9445818463007429755056) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607919) (lf 12886089792) (lf 132504104607919) (lf 132504104607919)) (lf 1630279) (lf 123710025195735)) (node (node (lf 6241361941) (lf 1153060609606910140) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091735) (lf 131954281152576) (lf 105015777091735) (lf 105015777091735)) (lf 6241755205) (lf 57731139264581)) (node (node (lf 15235080355) (lf 3227943) (lf 15235080355) (lf 15235080355)) (lf 35738222026805) (lf 981902380672499858) (lf 16712016103))) (node (node (node (lf 647185) (lf 7584211023) (lf 647185) (lf 647185)) (node (lf 4094009387) (lf 15436128358) (lf 4094009387) (lf 4094009387)) (lf 141300197744825) (lf 9224371956933029675162)) (node (node (lf 118209782145171) (lf 16712130791) (lf 118209782145171) (lf 118209782145171)) (node (lf 92484965266054652776169490) (lf 16107315312) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 8486466157489704943750) (lf 53332555735073)) (node (node (lf 2214846487) (lf 1157563659344281792) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136309) (lf 128657222615126) (lf 66524279136309) (lf 66524279136309)) (lf 5436465223) (lf 130307497681093)) (node (node (lf 15369347237) (lf 3227961) (lf 15369347237) (lf 15369347237)) (lf 95507501207548606221221916) (lf 48934106587207) (lf 495455339820105802)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129722712141) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875364007) (lf 3293521) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808194401697948) (lf 8191327264458147414166)) (node (node (lf 1450129) (lf 1974385) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 12886007872) (lf 3288719403) (lf 3288719403)) (lf 5033730115) (lf 105181121531399715726917660)) (node (node (lf 50031738724379) (lf 141303956185273) (lf 50031738724379) (lf 50031738724379)) (node (lf 270246767524986916) (lf 12214501430) (lf 270246767524986916) (lf 270246767524986916)) (lf 58829174300739) (lf 9445746397716005191888)) (node (node (lf 10625756950164884652048) (lf 3211535) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1581241) (lf 136354743648356) (lf 1581241) (lf 1581241)) (lf 12396644407632502292496) (lf 131407277777063))) (node (node (node (lf 1351813) (lf 132507057873125) (lf 1351813) (lf 1351813)) (node (lf 127555698294948) (lf 3187075) (lf 127555698294948) (lf 127555698294948)) (lf 4228341791) (lf 1777879)) (node (node (lf 10403111059) (lf 141303419363505) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 16107233392) (lf 16040583343) (lf 16040583343)) (lf 8338874188302428700867) (lf 6510338139)) (node (node (lf 837756402579759250) (lf 68726792364093) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1499191) (lf 126456320278586) (lf 1499191) (lf 1499191)) (lf 1053955576194228418) (lf 15504023779)) (node (node (lf 2886000675) (lf 3178785) (lf 2886000675) (lf 2886000675)) (lf 103916399583387) (lf 5704933443) (lf 66528037642343))) (node (node (node (lf 1286289) (lf 9298240007368016167116) (lf 1286289) (lf 1286289)) (node (lf 129205167038635) (lf 12885991488) (lf 129205167038635) (lf 129205167038635)) (lf 35738222010401) (lf 138003676373211)) (node (node (lf 1237015) (lf 6577340466) (lf 1237015) (lf 1237015)) (node (lf 16174817457) (lf 14362484822) (lf 16174817457) (lf 16174817457)) (lf 12027664488512300269574) (lf 123710025162911)) (node (node (lf 10537361557) (lf 1153060608667254972) (lf 10537361557) (lf 10537361557)) (node (lf 100617327796375) (lf 14630469716) (lf 100617327796375) (lf 100617327796375)) (lf 13758980293) (lf 55531981545509)) (node (node (lf 1351717) (lf 3244331) (lf 1351717) (lf 1351717)) (lf 33539064504365) (lf 51132995624981) (lf 16175145189))) (node (node (node (lf 647215) (lf 7449960527) (lf 647215) (lf 647215)) (node (lf 7315267629) (lf 16107217008) (lf 7315267629) (lf 7315267629)) (lf 106115557171377) (lf 1810525)) (node (node (lf 12416376981) (lf 16577781943) (lf 12416376981) (lf 12416376981)) (node (lf 12148170899) (lf 16912621692) (lf 12148170899) (lf 12148170899)) (lf 14564335815) (lf 436900846807679008)) (node (node (lf 6375596059) (lf 3162371) (lf 6375596059) (lf 6375596059)) (node (lf 106115288719541) (lf 123159932829786) (lf 106115288719541) (lf 106115288719541)) (lf 6375989319) (lf 1062977070778040516)) (node (node (lf 1368103) (lf 3178821) (lf 1368103) (lf 1368103)) (lf 106115557187741) (lf 423386749323591750) (lf 495454789460115498)))) (node (node (node (node (lf 1204359) (lf 59930565189677) (lf 1204359) (lf 1204359)) (node (lf 15637733541) (lf 3277149) (lf 15637733541) (lf 15637733541)) (lf 1564735) (lf 9076798001593970114710)) (node (node (lf 1812111379) (lf 508967238281003088) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 14362402902) (lf 4228243499) (lf 4228243499)) (lf 6644359235) (lf 139103053766861)) (node (node (lf 10404368998033204142098) (lf 1153058410315055288) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 270246767524872212) (lf 125356540198966) (lf 270246767524872212) (lf 270246767524872212)) (lf 12175328513094859710530) (lf 9445746397715736690848)) (node (node (lf 12953329823) (lf 3326223) (lf 12953329823) (lf 12953329823)) (node (lf 1531963) (lf 136354877866086) (lf 1531963) (lf 1531963)) (lf 132505178595533) (lf 135805726941351))) (node (node (node (lf 581639) (lf 139104127639781) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 1106053) (lf 58827831877675) (lf 58827831877675)) (lf 106115691405471) (lf 16711950553)) (node (node (lf 14161240211) (lf 132507057660081) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 16912539772) (lf 62126769446957) (lf 62126769446957)) (lf 55531042086981) (lf 53332690001951)) (node (node (lf 2214830107) (lf 68726725247036) (lf 2214830107) (lf 2214830107)) (node (lf 31339772698647) (lf 138550948364346) (lf 31339772698647) (lf 31339772698647)) (lf 1679437) (lf 15772475619)) (node (node (lf 6644129827) (lf 3326241) (lf 6644129827) (lf 6644129827)) (lf 102816351084699) (lf 5839151123) (lf 1621361844068098148))) (node (node (node (lf 1417349) (lf 9298226494919463764140) (lf 1417349) (lf 1417349)) (node (lf 129205167022243) (lf 14362386518) (lf 129205167022243) (lf 129205167022243)) (lf 292768064666468384) (lf 121510733373595)) (node (node (lf 10256777031044682629126) (lf 2023603) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959857203) (lf 15033573472) (lf 3959857203) (lf 3959857203)) (lf 15503777987) (lf 1008928926708973726)) (node (node (lf 12684894365) (lf 141304224686305) (lf 12684894365) (lf 12684894365)) (node (lf 7010591510958326464662) (lf 15704342612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832771277) (lf 59930162274341)) (node (node (lf 10773348923200854310916) (lf 3178801) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 68723570860061) (lf 48933972254741) (lf 1908965))) (node (node (node (lf 1695889) (lf 132507192090855) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 16912523388) (lf 11879686315) (lf 11879686315)) (lf 141300197728433) (lf 51133398294605)) (node (node (lf 14563942549) (lf 66527500640313) (lf 14563942549) (lf 14563942549)) (node (lf 12550824099) (lf 12080283700) (lf 12550824099) (lf 12550824099)) (lf 15638077637) (lf 141302345490653)) (node (node (lf 14966595743) (lf 3227907) (lf 14966595743) (lf 14966595743)) (node (lf 12953526455) (lf 131956025983066) (lf 12953526455) (lf 12953526455)) (lf 14966989007) (lf 1062977070777794724)) (node (node (lf 56628540203047) (lf 3162439) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021045) (lf 423386199232135190) (lf 130307900137643)))) (node (node (node (node (lf 1597587) (lf 62129722662989) (lf 1597587) (lf 1597587)) (node (lf 15637815461) (lf 3211625) (lf 15637815461) (lf 15637815461)) (lf 4362592315) (lf 66526963769431)) (node (node (lf 3422740499) (lf 508966138500743216) (lf 3422740499) (lf 3422740499)) (node (lf 11879702695) (lf 15033491552) (lf 11879702695) (lf 11879702695)) (lf 13356277955) (lf 1135030266232520908)) (node (node (lf 120407194837147) (lf 16980599019) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 136351656640566) (lf 103916265447589) (lf 103916265447589)) (lf 120410282221763) (lf 7181475939)) (node (node (lf 15100813469) (lf 3326229) (lf 15100813469) (lf 15100813469)) (node (lf 279256166205636634) (lf 138554169589866) (lf 279256166205636634) (lf 279256166205636634)) (lf 15101206733) (lf 9076870068535266394278))) (node (node (node (lf 237585) (lf 139104127639725) (lf 237585) (lf 237585)) (node (lf 10994520702001000833058) (lf 1187973) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 105015911309471) (lf 50033349713947)) (node (node (lf 46732801187861) (lf 9445818464107210014896) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 12215001142) (lf 106114751783085) (lf 106114751783085)) (lf 15369543875) (lf 6376087631)) (node (node (lf 2214830101) (lf 141304224653501) (lf 2214830101) (lf 2214830101)) (node (lf 279253966913847318) (lf 123158187999296) (lf 279253966913847318) (lf 279253966913847318)) (lf 7315497035) (lf 15772442787)) (node (node (lf 12013838499) (lf 3309861) (lf 12013838499) (lf 12013838499)) (lf 9224227824150619963546) (lf 14430134467) (lf 15638257893))) (node (node (node (lf 1679533) (lf 7584211051) (lf 1679533) (lf 1679533)) (node (lf 1053944579064422562) (lf 15033475168) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691421857) (lf 138003676356763)) (node (node (lf 12282224791) (lf 1859795) (lf 12282224791) (lf 12282224791)) (node (lf 3691405347) (lf 15436226662) (lf 3691405347) (lf 3691405347)) (lf 118211393151171) (lf 1843297)) (node (node (lf 14832607389) (lf 141303956250817) (lf 14832607389) (lf 14832607389)) (node (lf 9076653869361651826838) (lf 119861129461846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906611405) (lf 486444291670442020)) (node (node (lf 99517413499043) (lf 3326257) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311917) (lf 396363501956268052) (lf 2040041))) (node (node (node (lf 1433759) (lf 132507192058031) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 1187975) (lf 11879686309) (lf 11879686309)) (lf 7121298999747529801888) (lf 53332555767885)) (node (node (lf 118757994446996) (lf 66527433523256) (lf 118757994446996) (lf 118757994446996)) (node (lf 31339638579237) (lf 125356405981236) (lf 31339638579237) (lf 31339638579237)) (lf 118761216065732) (lf 141302345490641)) (node (node (lf 12819095703) (lf 3350935) (lf 12819095703) (lf 12819095703)) (node (lf 16711622839) (lf 126458870415456) (lf 16711622839) (lf 16711622839)) (lf 16040714443) (lf 56631493189671)) (node (node (lf 12282290339) (lf 3195211) (lf 12282290339) (lf 12282290339)) (lf 106115557138589) (lf 122609976631495) (lf 9224444023324234498218))))) (node (node (node (node (node (lf 286739) (lf 1941613) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 3178833) (lf 100617059360931) (lf 100617059360931)) (lf 139100905971869) (lf 135804653068439)) (node (node (lf 401425) (lf 1080995317913600174) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 12482723847) (lf 15906349229) (lf 15906349229)) (lf 9445602263833815416992) (lf 68725718556749)) (node (node (lf 1269787) (lf 136905775456441) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 138550545711156) (lf 33538930286629) (lf 33538930286629)) (lf 1663051) (lf 123709890896033)) (node (node (lf 53330676293663) (lf 3293453) (lf 53330676293663) (lf 53330676293663)) (node (lf 1515701) (lf 126459138850916) (lf 1515701) (lf 1515701)) (lf 1712209) (lf 495453140528185382))) (node (node (node (lf 303109) (lf 68726792429613) (lf 303109) (lf 303109)) (node (lf 127555161342116) (lf 3342701) (lf 127555161342116) (lf 127555161342116)) (lf 4362592287) (lf 136904298930391)) (node (node (lf 10403094675) (lf 141303419363561) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 15704342535) (lf 16040452267) (lf 16040452267)) (lf 14161600707) (lf 1826911)) (node (node (lf 120407194820755) (lf 16846119099) (lf 120407194820755) (lf 120407194820755)) (node (lf 828761849185206420) (lf 119859250413626) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314800843) (lf 6913024035)) (node (node (lf 2617548835) (lf 3195163) (lf 2617548835) (lf 2617548835)) (lf 105016045559963) (lf 1728595) (lf 1908841))) (node (node (node (lf 630813) (lf 139104396091565) (lf 630813) (lf 630813)) (node (lf 129204361732267) (lf 12482723845) (lf 129204361732267) (lf 129204361732267)) (lf 860289795624386718) (lf 423388398255423514)) (node (node (lf 99516339626131) (lf 811091) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460909) (lf 688145) (lf 12953460909) (lf 12953460909)) (lf 47834057990211) (lf 123710025195727)) (node (node (lf 6241624093) (lf 1153060609606779068) (lf 6241624093) (lf 6241624093)) (node (lf 135802505339063) (lf 136352327729216) (lf 135802505339063) (lf 135802505339063)) (lf 7315497029) (lf 57731139264549)) (node (node (lf 12013887651) (lf 3309863) (lf 12013887651) (lf 12013887651)) (lf 35738222026797) (lf 48933972369477) (lf 16712016103))) (node (node (node (lf 253959) (lf 7584210991) (lf 253959) (lf 253959)) (node (lf 7315234859) (lf 15704342533) (lf 7315234859) (lf 7315234859)) (lf 106115691323553) (lf 9224371956933029609626)) (node (node (lf 118209782210711) (lf 16712130775) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282405043) (lf 16643981329) (lf 12282405043) (lf 12282405043)) (lf 14027382981) (lf 436900847076180048)) (node (node (lf 4228128799) (lf 1157563659344150720) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023607) (lf 131955757547606) (lf 66524816023607) (lf 66524816023607)) (lf 6376005711) (lf 130307766132933)) (node (node (lf 15369412773) (lf 3277113) (lf 15369412773) (lf 15369412773)) (lf 95509714816837451367415836) (lf 48934106587159) (lf 495455339820105770)))) (node (node (node (node (lf 1204357) (lf 62129722712109) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 3342673) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298023808194401632412) (lf 9076798002144061571222)) (node (node (lf 1712273) (lf 62129856946281) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 688135) (lf 3288719399) (lf 3288719399)) (lf 6644342851) (lf 123709890977997)) (node (node (lf 50031738740763) (lf 141303956054201) (lf 50031738740763) (lf 50031738740763)) (node (lf 270246767524986900) (lf 117659958689846) (lf 270246767524986900) (lf 270246767524986900)) (lf 58829979639883) (lf 8302034753247350751392)) (node (node (lf 10805829789) (lf 3244303) (lf 10805829789) (lf 10805829789)) (node (lf 16711688377) (lf 138553766936676) (lf 16711688377) (lf 16711688377)) (lf 12396716465226540220432) (lf 131407143526599))) (node (node (node (lf 1613957) (lf 139104396091627) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 3219847) (lf 1400875) (lf 1400875)) (lf 4228309039) (lf 16711885015)) (node (node (lf 12013723795) (lf 141303419347177) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 16643981319) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1613893) (lf 53332690034719)) (node (node (lf 981871590655615122) (lf 8389492828) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772796967) (lf 128655343566906) (lf 31339772796967) (lf 31339772796967)) (lf 1053962173398221003) (lf 15772459235)) (node (node (lf 3422871587) (lf 3211553) (lf 3422871587) (lf 3422871587)) (lf 105015911276715) (lf 5704933395) (lf 66528037642341))) (node (node (node (lf 1417361) (lf 9298240007368016167084) (lf 1417361) (lf 1417361)) (node (lf 102816082649251) (lf 688133) (lf 102816082649251) (lf 102816082649251)) (lf 35738221944865) (lf 122610379350171)) (node (node (lf 47832446984211) (lf 2056439) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855301943827497320592) (lf 14630469649) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12027736546106338197510) (lf 122610245099727)) (node (node (lf 12684861595) (lf 141304224751857) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 15033172052) (lf 105015642742935) (lf 105015642742935)) (lf 14832738507) (lf 59930430971973)) (node (node (lf 55528894275619) (lf 3260715) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 46734814781461) (lf 16175145189))) (node (node (node (lf 9961593105864873607174) (lf 7449960495) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 16643981317) (lf 4094009381) (lf 4094009381)) (lf 106115557171361) (lf 53332555817045)) (node (node (lf 14563860629) (lf 16577650871) (lf 14563860629) (lf 14563860629)) (node (lf 12550856883) (lf 100067638165556) (lf 12550856883) (lf 12550856883)) (lf 15638077639) (lf 436899747296051232)) (node (node (lf 10805829787) (lf 3187075) (lf 10805829787) (lf 10805829787)) (node (lf 12416639157) (lf 125358956118106) (lf 12416639157) (lf 12416639157)) (lf 4058707078566841499718) (lf 1062977070778040484)) (node (node (lf 30239724199971) (lf 3195205) (lf 30239724199971) (lf 30239724199971)) (lf 139101174472891) (lf 423386749323591702) (lf 131407546245323)))) (node (node (node (node (lf 1335431) (lf 68726792478797) (lf 1335431) (lf 1335431)) (node (lf 12416589991) (lf 3342685) (lf 12416589991) (lf 12416589991)) (lf 35738356244535) (lf 1777753)) (node (node (lf 3422724115) (lf 508967238281003056) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 14630469639) (lf 4228243495) (lf 4228243495)) (lf 5570650179) (lf 139103053766813)) (node (node (lf 10404369013426501156891) (lf 1121531562716496056) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101716973740197) (lf 126456051843126) (lf 101716973740197) (lf 101716973740197)) (lf 113813212455107) (lf 9445746396616225063072)) (node (node (lf 15100813471) (lf 3178773) (lf 15100813471) (lf 15100813471)) (node (lf 33539064487979) (lf 138553901154406) (lf 33539064487979) (lf 33539064487979)) (lf 15101206735) (lf 131407143297191))) (node (node (node (lf 1237127) (lf 130307900350669) (lf 1237127) (lf 1237127)) (node (lf 58827026554915) (lf 139269) (lf 58827026554915) (lf 58827026554915)) (lf 106115691372719) (lf 2040025)) (node (node (lf 7748434236364146507923) (lf 141303419314353) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 12080021521) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 11953868503918561476612) (lf 6510338127)) (node (node (lf 1946378261) (lf 141304224768189) (lf 1946378261) (lf 1946378261)) (node (lf 279253966913945638) (lf 12885590080) (lf 279253966913945638) (lf 279253966913945638)) (lf 5436448843) (lf 15504007363)) (node (node (lf 3615787041520735256611) (lf 3178789) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 7010609527555859234970) (lf 6107586627) (lf 132506789404901))) (node (node (node (lf 1679493) (lf 9298240007367613317292) (lf 1679493) (lf 1679493)) (node (lf 837765199746654370) (lf 14630469637) (lf 837765199746654370) (lf 837765199746654370)) (lf 292768064398032928) (lf 122610245066955)) (node (node (lf 10671546515) (lf 2056419) (lf 10671546515) (lf 10671546515)) (node (lf 3557187619) (lf 15301640209) (lf 3557187619) (lf 3557187619)) (lf 14430101703) (lf 1008928926708908190)) (node (node (lf 14832378013) (lf 141304224686273) (lf 14832378013) (lf 14832378013)) (node (lf 9076653869361651925158) (lf 16107044948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906513101) (lf 486445941139456068)) (node (node (lf 11611185315) (lf 3211569) (lf 11611185315) (lf 11611185315)) (lf 35738221977645) (lf 51132995510293) (lf 16712081641))) (node (node (node (lf 1302663) (lf 132507192090831) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 139271) (lf 11611234469) (lf 11611234469)) (lf 141300197728417) (lf 68725718605909)) (node (node (lf 14564139157) (lf 8121024600) (lf 14564139157) (lf 14564139157)) (node (lf 12550824083) (lf 117659824472116) (lf 12550824083) (lf 12550824083)) (lf 15638143173) (lf 123710025212065)) (node (node (lf 10671579287) (lf 3260675) (lf 10671579287) (lf 10671579287)) (node (lf 12953526455) (lf 136354072559706) (lf 12953526455) (lf 12953526455)) (lf 16040730831) (lf 1892455)) (node (node (lf 10846928735012479320070) (lf 3211591) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 139100906021037) (lf 122610110881991) (lf 131407411765419)))) (node (node (node (node (lf 1597603) (lf 62129722662957) (lf 1597603) (lf 1597603)) (node (lf 15637880997) (lf 3228009) (lf 15637880997) (lf 15637880997)) (lf 35738356211759) (lf 66526963769429)) (node (node (lf 3422773267) (lf 132507192107241) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 15301640199) (lf 12819243183) (lf 12819243183)) (lf 13624713411) (lf 1008927827197264028)) (node (node (lf 102814874558611) (lf 16980599003) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 138550679928886) (lf 103916265447573) (lf 103916265447573)) (lf 129206375243971) (lf 6778806339)) (node (node (lf 123708011454621) (lf 3162391) (lf 123708011454621) (lf 123708011454621)) (node (lf 279256166205571098) (lf 136355548954736) (lf 279256166205571098) (lf 279256166205571098)) (lf 16174948557) (lf 8781695141208057757862))) (node (node (node (lf 368657) (lf 139104396091621) (lf 368657) (lf 368657)) (node (lf 10994736874783114616866) (lf 12080021509) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 864796144299327662) (lf 423388948615282762)) (node (node (lf 10182836931262867980292) (lf 8892402629997261095088) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030849709) (lf 12482723857) (lf 132503030849709) (lf 132503030849709)) (lf 125907840311491) (lf 6376087583)) (node (node (lf 4093911069) (lf 141304224522429) (lf 4093911069) (lf 4093911069)) (node (lf 279253416822489110) (lf 125357211287616) (lf 279253416822489110) (lf 279253416822489110)) (lf 5436448837) (lf 8634112179769926238370)) (node (node (lf 15235063971) (lf 3326245) (lf 15235063971) (lf 15235063971)) (lf 9224218816401005428890) (lf 14430134419) (lf 136905372803303))) (node (node (node (lf 918828892453732484) (lf 62129856929839) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 15301640197) (lf 1417261) (lf 1417261)) (lf 141300197744829) (lf 120410684874907)) (node (node (lf 14429708439) (lf 1859763) (lf 14429708439) (lf 14429708439)) (node (lf 3691405331) (lf 15704342545) (lf 3691405331) (lf 3691405331)) (lf 127007486173379) (lf 53332689952801)) (node (node (lf 8117414157133615939732) (lf 141303956119745) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9076653868811560468630) (lf 123159664394326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8707854109071898132676) (lf 486445941139210276)) (node (node (lf 125905692565667) (lf 3227955) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311901) (lf 414377900465750036) (lf 1925227))) (node (node (node (lf 1695903) (lf 131407411994831) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 12080021511) (lf 12685025453) (lf 12685025453)) (lf 9445602264933595545776) (lf 68725987057749)) (node (node (lf 972878685320429716) (lf 66527433523256) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 31339638579221) (lf 126455917625396) (lf 31339638579221) (lf 31339638579221)) (lf 127557309087940) (lf 141302345490593)) (node (node (lf 14966579351) (lf 3178765) (lf 14966579351) (lf 14966579351)) (node (lf 16711622839) (lf 128657893703776) (lf 16711622839) (lf 16711622839)) (lf 14966972615) (lf 495453140528414790)) (node (node (lf 15503515811) (lf 3244363) (lf 15503515811) (lf 15503515811)) (lf 139101174472885) (lf 122609976631447) (lf 8781713157805590528170))))) (node (node (node (node (node (lf 548883) (lf 62129722712165) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 3211601) (lf 127005338427555) (lf 127005338427555)) (lf 7084401006900703232156) (lf 135804116066455)) (node (node (lf 663569) (lf 1080995317645164718) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 12483354682) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1597507) (lf 68725718556701)) (node (node (lf 32437673631771) (lf 136905775325369) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286613) (lf 102266795671606) (lf 33538930286613) (lf 33538930286613)) (lf 58829174317131) (lf 141302345474209)) (node (node (lf 53330676293661) (lf 3326221) (lf 53330676293661) (lf 53330676293661)) (node (lf 16711622837) (lf 128658162139236) (lf 16711622837) (lf 16711622837)) (lf 62128917192783) (lf 495452590436827174))) (node (node (node (lf 565253) (lf 110016382146554406048989228) (lf 565253) (lf 565253)) (node (lf 127555698213028) (lf 3285391) (lf 127555698213028) (lf 127555698213028)) (lf 4228341815) (lf 15101272279)) (node (node (lf 12013707411) (lf 132507192074417) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 15704580202) (lf 12819226791) (lf 12819226791)) (lf 15235342531) (lf 53332690034775)) (node (node (lf 120409073901723) (lf 1135045110511911098) (lf 120409073901723) (lf 120409073901723)) (node (lf 846776247694688404) (lf 123157785346106) (lf 846776247694688404) (lf 846776247694688404)) (lf 129207314768067) (lf 7181459523)) (node (node (lf 2885984291) (lf 3244315) (lf 2885984291) (lf 2885984291)) (lf 103916399648939) (lf 5839167571) (lf 62129454243941))) (node (node (node (lf 630829) (lf 139104127590605) (lf 630829) (lf 630829)) (node (lf 102815948431523) (lf 12483338298) (lf 102815948431523) (lf 102815948431523)) (lf 1581121) (lf 122610379350227)) (node (node (lf 12147990677) (lf 811059) (lf 12147990677) (lf 12147990677)) (node (lf 16174686381) (lf 1187924) (lf 16174686381) (lf 16174686381)) (lf 56630687883331) (lf 123710025195679)) (node (node (lf 3394471143134332141588) (lf 9445872513899808129212) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 101717107859607) (lf 138551351017536) (lf 101717107859607) (lf 101717107859607)) (lf 7315628109) (lf 59930162520133)) (node (node (lf 15235113123) (lf 3162411) (lf 15235113123) (lf 15235113123)) (lf 35738222026781) (lf 48933972369429) (lf 1908967))) (node (node (node (lf 385055) (lf 7449960551) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 15704563818) (lf 3288703013) (lf 3288703013)) (lf 141300197744817) (lf 9224362949183415074970)) (node (node (lf 7896026205551422750854) (lf 16712130743) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550840499) (lf 16644186232) (lf 12550840499) (lf 12550840499)) (lf 14564253893) (lf 436900847076180000)) (node (node (lf 2080595991) (lf 1157563658807279808) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023605) (lf 136353804124246) (lf 66524816023605) (lf 66524816023605)) (lf 5302214727) (lf 128108474179749)) (node (node (lf 125906229502117) (lf 3277117) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187765) (lf 52232641470535) (lf 495455339819909162)))) (node (node (node (node (lf 1335429) (lf 68726792478821) (lf 1335429) (lf 1335429)) (node (lf 11879637157) (lf 3178841) (lf 11879637157) (lf 11879637157)) (lf 9298010295745849426076) (lf 9076770979996205891734)) (node (node (lf 1204243) (lf 62129722695761) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 1106004) (lf 4228259887) (lf 4228259887)) (lf 5033746499) (lf 139103322218715)) (node (node (lf 50031738707987) (lf 1153058410315186392) (lf 50031738707987) (lf 50031738707987)) (node (lf 252230719546621972) (lf 119858981978166) (lf 252230719546621972) (lf 252230719546621972)) (lf 58829979607107) (lf 9445746397716005191840)) (node (node (lf 106113677910173) (lf 3260687) (lf 106113677910173) (lf 106113677910173)) (node (lf 16711688377) (lf 128658296356966) (lf 16711688377) (lf 16711688377)) (lf 14027448525) (lf 127008828350631))) (node (node (node (lf 188423) (lf 132507057873101) (lf 188423) (lf 188423)) (node (lf 32438747504683) (lf 1105925) (lf 32438747504683) (lf 32438747504683)) (lf 106115691405495) (lf 16711950553)) (node (node (lf 14161207443) (lf 141303419347153) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 16644104312) (lf 1450033) (lf 1450033)) (lf 46734412128323) (lf 53332690001999)) (node (node (lf 981886983818403986) (lf 8389492796) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772796951) (lf 131953878499386) (lf 31339772796951) (lf 31339772796951)) (lf 1053962173263995074) (lf 15369789635)) (node (node (lf 6644097059) (lf 3244321) (lf 6644097059) (lf 6644097059)) (lf 105015911276699) (lf 6107619411) (lf 1621361843598311524))) (node (node (node (lf 1679505) (lf 8855504637150434525356) (lf 1679505) (lf 1679505)) (node (lf 129204361715875) (lf 1089620) (lf 129204361715875) (lf 129204361715875)) (lf 292768064666533936) (lf 121510733439179)) (node (node (lf 47832447049751) (lf 2023651) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466419) (lf 14630920282) (lf 1466419) (lf 1466419)) (lf 13893165251) (lf 122610245099679)) (node (node (lf 14832345243) (lf 141304224751841) (lf 14832345243) (lf 14832345243)) (node (lf 135802505322647) (lf 15301640276) (lf 135802505322647) (lf 135802505322647)) (lf 15906480331) (lf 59930430971941)) (node (node (lf 55528894341157) (lf 3309867) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860085) (lf 51133264076869) (lf 16712016101))) (node (node (node (lf 1302673) (lf 7449927759) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 16644087928) (lf 7315234853) (lf 7315234853)) (lf 141300197728441) (lf 68725987057755)) (node (node (lf 14563942551) (lf 1117028512710705334) (lf 14563942551) (lf 14563942551)) (node (lf 12282388643) (lf 102266661453876) (lf 12282388643) (lf 12282388643)) (lf 15638143175) (lf 123710025212121)) (node (node (lf 10805829783) (lf 3195139) (lf 10805829783) (lf 10805829783)) (node (lf 12416639157) (lf 126458467762266) (lf 12416639157) (lf 12416639157)) (lf 14027448523) (lf 1044961022799544484)) (node (node (lf 56628003266595) (lf 3227973) (lf 56628003266595) (lf 56628003266595)) (lf 103916399665325) (lf 396364601467912214) (lf 131407546245291)))) (node (node (node (node (lf 1597575) (lf 68726792478765) (lf 1597575) (lf 1597575)) (node (lf 15637815463) (lf 3318163) (lf 15637815463) (lf 15637815463)) (lf 35738356244527) (lf 53332287348821)) (node (node (lf 5570207763) (lf 508967238280806448) (lf 5570207763) (lf 5570207763)) (node (lf 4058562945784431853606) (lf 14630838362) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 6644392003) (lf 139103322218701)) (node (node (lf 87421711769747) (lf 9445854497302006923448) (lf 87421711769747) (lf 87421711769747)) (node (lf 103915996995749) (lf 128655075131446) (lf 103915996995749) (lf 103915996995749)) (lf 120410416455883) (lf 1859683)) (node (node (lf 123708011454623) (lf 3227925) (lf 123708011454623) (lf 123708011454623)) (node (lf 2287666513556575436826) (lf 131957099724906) (lf 2287666513556575436826) (lf 2287666513556575436826)) (lf 16174948559) (lf 135805189808295))) (node (node (node (lf 1368199) (lf 130307900350637) (lf 1368199) (lf 1368199)) (node (lf 58827831894059) (lf 1187845) (lf 58827831894059) (lf 58827831894059)) (lf 106115691372703) (lf 1794139)) (node (node (lf 1220629) (lf 141303419117745) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 12080783412) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 11953940561512599404548) (lf 6510338079)) (node (node (lf 4093878299) (lf 139105067180253) (lf 4093878299) (lf 4093878299)) (node (lf 279253966913945622) (lf 117660629778496) (lf 279253966913945622) (lf 279253966913945622)) (lf 5167996997) (lf 15504007331)) (node (node (lf 11208532131) (lf 3195173) (lf 11208532131) (lf 11208532131)) (lf 9224227824150620029098) (lf 6107586579) (lf 136904835916005))) (node (node (node (lf 1417373) (lf 1957999) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 14630821978) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 292766964886405152) (lf 122610245066907)) (node (node (lf 12282159251) (lf 2056403) (lf 12282159251) (lf 12282159251)) (node (lf 3557187603) (lf 15302008932) (lf 3557187603) (lf 3557187603)) (lf 15503843527) (lf 1008928926440472734)) (node (node (lf 12684861589) (lf 141304224555201) (lf 12684861589) (lf 12684861589)) (node (lf 9076653869361651925142) (lf 16643981396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832738501) (lf 486445941139456036)) (node (node (lf 12148056227) (lf 3244337) (lf 12148056227) (lf 12148056227)) (lf 35738221977629) (lf 414379549934633028) (lf 16712081641))) (node (node (node (lf 1433735) (lf 132507192090799) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 1187847) (lf 12684992683) (lf 12684992683)) (lf 141300197695665) (lf 51133398294557)) (node (node (lf 14564139169) (lf 8121024568) (lf 14564139169) (lf 14564139169)) (node (lf 6863008549520194945170) (lf 119858847760436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15638143185) (lf 123710025179345)) (node (node (lf 12819095707) (lf 3293443) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184567) (lf 138553095848026) (lf 136902151184567) (lf 136902151184567)) (lf 13893198023) (lf 57731273482311)) (node (node (lf 10847144907794593103878) (lf 3342663) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 139100906021021) (lf 135804653084887) (lf 129207851638955)))) (node (node (node (node (lf 873787397950718084) (lf 68727060930637) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15637881009) (lf 3342697) (lf 15637881009) (lf 15637881009)) (lf 35738356211743) (lf 1549291054346977364)) (node (node (lf 5570256915) (lf 141303419363565) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 15301927012) (lf 16040468655) (lf 16040468655)) (lf 14161584323) (lf 1135030266232520860)) (node (node (lf 120407060603027) (lf 16980598971) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996881045) (lf 105565599039546) (lf 103915996881045) (lf 103915996881045)) (lf 129207314784459) (lf 6778806307)) (node (node (lf 15101075617) (lf 3211543) (lf 15101075617) (lf 15101075617)) (node (lf 270248416591036442) (lf 138554572243056) (lf 270248416591036442) (lf 270248416591036442)) (lf 132506252353741) (lf 9076843046387410583718))) (node (node (node (lf 630801) (lf 132507057823949) (lf 630801) (lf 630801)) (node (lf 10994736881380318609451) (lf 12080685108) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 864796144299327646) (lf 423388948615282714)) (node (node (lf 10182981046450943836164) (lf 9445818464107209818288) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460911) (lf 12483436602) (lf 12953460911) (lf 12953460911)) (lf 15369609413) (lf 6376054863)) (node (node (lf 6241394717) (lf 139104127525053) (lf 6241394717) (lf 6241394717)) (node (lf 101717107957911) (lf 126456722931776) (lf 101717107957911) (lf 101717107957911)) (lf 6241787981) (lf 1876069)) (node (node (lf 11476983971) (lf 3162407) (lf 11476983971) (lf 11476983971)) (lf 9224227823600260169882) (lf 14698569923) (lf 16175145191))) (node (node (node (lf 253969) (lf 7584211047) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 15301910628) (lf 3288703019) (lf 3288703019)) (lf 106115691389105) (lf 9224371956933029675210)) (node (node (lf 14429905047) (lf 1728691) (lf 14429905047) (lf 14429905047)) (node (lf 3959840803) (lf 15704662122) (lf 3959840803) (lf 3959840803)) (lf 127008023044291) (lf 53332555800657)) (node (node (lf 1302559) (lf 141303419248833) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 125358687682646) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 128108474425541)) (node (node (lf 125906229436579) (lf 3277107) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810925) (lf 414379549934518292) (lf 59930565173323))) (node (node (node (lf 1695919) (lf 131407411994799) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 12080701492) (lf 15906250925) (lf 15906250925)) (lf 9445602264933595545760) (lf 53332555767837)) (node (node (lf 118759605059732) (lf 141303956300009) (lf 118759605059732) (lf 118759605059732)) (node (lf 33538661834789) (lf 128654940913716) (lf 33538661834789) (lf 33538661834789)) (lf 127557845958852) (lf 123709890961617)) (node (node (lf 14966841503) (lf 3195149) (lf 14966841503) (lf 14966841503)) (node (lf 12953526453) (lf 131956428636256) (lf 12953526453) (lf 12953526453)) (lf 16040714439) (lf 495453140528414758)) (node (node (lf 12282355879) (lf 3260747) (lf 12282355879) (lf 12282355879)) (lf 139101174472877) (lf 118211661586583) (lf 9224444023324234301610))))))
set_option maxRecDepth 524288 in
private def p2473924 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x102e24e854b0981102620580570811361e38c871b172621cc5cc4ced8b3e33b26c2c3731b07080c1144c6f880231ba6c0c5550aa21daa6bfc5b90d4135f643d82070f3535ee1b983549af3222c26c8baa9aeb35d46bbc697108e25026bacc9d1282250c34c8c6e9a7b138469e4d738ab6017434c88529ae3155c2604d6f90f623026b6cb5f0f4e2d826b2cd61108e21246b24d6b94c6297c6b4c72b0edd359e6b08845108635965ff805d1ac710044a24d619282250c1ff8bfe9abf24743558b7497ff1a545ff4d5d8af615bc4604d5b8716067c0804d598c621c4a6abc3fd0645355626b87988deb1bd407d4c2790f6309a664c1550ab633226a9c2cb08f9354625d876e9a9f0d9c47c4d4d858223026a5c8c3053e22e26a4c1d71a8f07e41134d4583f60d626a1c8df06ad350636484d50c2134fe26b8d3d90f21e6269dc8050ed534e630c8caa9a6f1a9c3734d3583d60cd2699ca65101e2972698c28100b934be38b81eb0f3534b64a28943064605645f24d078712244a66fc7330f31322e5368c8b19be341c1af8d249a4719f44964cdf991629b469688cd11a2239447188ff1202293452885a706be032c51780270046348c66f4d2d94da322c1af8d071a4318d448a4cad900a225a645ca6d0c6a322c52088e71a5a32b2645cd21191534b66908a3d004a008c1be8d2b99122902694c1e5044d349631a89189a43348466f8d250c2a0e24693c7db123134966908d070bca18542f08389019628bc0138023122a233446888e3149a348e30b85dd14b219ac4a78a710cea295408086fd0e12197c2808503093a15dc2714d2194a2347e47283891a3b18b46564d1b919e34660f287cd0ed9345e39688e09a2b07943e6872d10561db2689c3c9073534461bf8c7a9a1f1eac47e4c97804e008c64b4d0d85ce0f9c190499386fe0b2c23d497b80da25ec4c94d0b91ce244a684c3cf0735341e3d287c50fa2298462e8a5c99c30ddc6704d0591ba1fea666c5b91999340e4728cac9a0324844704cff82520efa67ec83f00b933ee0ff835c99f30ff44a24cf786ee32b267ac2ed06f60d5a679c37b1959322e6458a3c99e320144974cef9086230a676c83f118533ae46683b899d3210c6644ce790be339638c877c99c71c643c14ce191ce31ca66fccab1499337638c885f0f4e1dfa657c42f195d336e101879a99b313643cc4cd7854e020266ac3711225334e2ee8a4c99a30e0c4894ccf8c461832666c6c30c19332e4728c729993211402e4cc7871a244a662c8670f0d330e16c833499831f6c4874cbf93a6268e51589a2997b05fc22149a5945a269265dc2ed07da0ee265cc515095532de2938666996b0b2c2414cb38d8a14943324cb187e60ee2657c2ed06ad32b63ed89149957009c0118ca4995318bc4894ca78fa61db2652c5a70bb5328e47382e506e20d5a650c3c91261327e36685250cd13276424805c99371f1464cc38d1221325e33e85de992b06e412b4c9389be184a648c8e50c4a25744874c8f8c52243a646c62918c5322e012802319130b441874c878fb6319a642c91d0cc5320e3ed8c6299030b941b5835698ff1b3c3094c7d83ca0c8263dc2cb090931e6293866898ef134c5f04c7592a231ce3ed891098e30b2c1144c6f87fe0172636c2e518d70db41ac4c6992a2244a633c8e518cb18a448a4c63870e2452630c72110ce1df262ec71918b9317e25d801e98bb009c012875898b719bc4984c598e321d624e1ca291385315e1bb891098ab0dac1ac4c53804a008c1874c519066246c4a14c4f89b21e7a626c7211195312e261877c989316a45264c4787fa1212622c2e511ce0dc41ac4c4392b2243a4e6c9a9144e2732620c2d3079e0c2a61fc723187b16c44654c3b8aae017261cc7190ead30de2d488ca982b153460a4c35851608ea619c48b0a6e144425b8c3193f228ac4f54c2f8ede1db42ac884100b9307e2bf8c1e985b094c4014c2b8e36201c3f24c2983fa1f143cf4c2790f20202612c8e311c1308e38d880f0fc530864078bdc983f0aac0404c1d8e6e007a60dc71b0fd5306612683be982f153c3334c158a9e2502609c8df0752198a608c2430775303e39888e0981b033c0668c0b83e207cc5eacbd50015302605b85d8980f04a43314c058c2a18245d24c038f4a243a5f5c00b039e2faa600c5c10b7e007a5ffc69300b92ff61fb8be497f70bcc17a801e97f31fec40182850a9e01724c5c98b17ef01244b8c97112fd2fd642c877e97e725ac0054bf18e72149c4004bef8e721cec00f4bed80162fae024896b145625f25f4c7ad0ead2f9e4fc8a2b14092f9641d883900b92f8e17383e707712f8646e88d317852f7e40c8bdd87b224ba5edc4d90c112f662678bd78a4212aa5eac06d12de28b44c54bd3931601b25e8c4a1093a1fe25e7c8f511f21eac1b28b42979b0de40804bcb8b7616f400f4bc983fa1e7a5e3c0df0c1d2f163d588f69787080c3cf4bc18f5a23da5dfcba511f12ef61b288f897771eac47a4bb995fa1eac5804bb397662eba5dbc36716112ed65a887ab16a92ece0f28bb186be0c845d7cbad16120d9c5764bad86c60d945784bab97522e2c5c987a717392ea65d48b850f562e225d4c7a90f5a2e425d2cba5174f2e9c5a4861b16992e9e30e861916b92e965ab8b670c2e2e025d1c029014a052c095806f00b9) (ReplayFast.packedGroup 6 0xd946cb8ada9d0b399c66a808d0112012c0278e849d0f253c3894e7f9cce335404680890096013c73f8e858e261a7273fc04b009e3a1273dce6700e2012c039804f1cf639fc573888711c61edc4878e85929e1a7273fce67159e023473f8adb158e16a43dc85010986136456586191d071ae42f54e818f721daa73fce7b00e201cc3ba88869cfb0bac4704e7b9cce335404680890096013c34e8e7992a61c4a73bc385156d39d639581e50f761dba739c4ad0bad170e00c801d0b8539c63e588c29cdf0f044a14e6d8e361d5a735c337181a0cd24c6c98d00d939a63da876a9ccf18c4732c04b009e1a72731c4271bb5398600d81291bcd397e404892c9cbb02dc18643b391be149c5f883b30cd1396e0e587569cb3361456d4e578f4a23da72ac8191259394e44387f89ca30b9c1dc4e4f8116022470b84849c9b20144964e11811a3842725c3cf1261391604480df06fa0402716c8590e421df2712c2d10615388617683b69c3f387c4704dc9895a13ea66ace2119aa2b1c027804b1c4a2b4c34e864b1c5a2b8c6e48e450f4a391c3ea8ae69c932b9c723c61d11e93916416808d0116390c43988c315b625344aa8ae71586187447c8dd706be0d9c56b8ab703ca08aa6e4c5b91b91390e046808b118224e445e4dc99b922b9c4a68e398faa23946474dc98c3a23d447c87a51b922b5c3d48e3915b53726046808b00e601c441e88c3117a25544448ac311d21cac1b3836511c2372455b4e2d99aa38947168ad29c831eb447a4e3f989613ea71ec37b122938b67168ac69c7720143aa4e3789b22b6a716ce2d15b638dc573861d1c73136404688f50f4a18ac2804e379c5a2b6c71ac08d09b21f0c31485009c5b38b47198c8715cd38ce30e8bba9c5b0d7c5e2839115cd389666a8ac70dde1bcc3618acf0b52389457388e51226243c7168387156e1f3c56d8ad70e320df455d8e3185a2232a717c85f0efd38b64728e278f86243a712ccd51c4a2adc3778e27158638b455d836311ee02343d285010c06356a716c0891c57037c1ba81009c5302241af8e229c4f33543618acf158e16a4377866b06ce389a712ccd50d862b3c56386f30dde388433585a91c4a2aec713808b01120d7c1b28c471585389e046808911ee1e9428085030c0612b407d80b70bb93896044836f1c47037c0804e2199aa013c02586a30d861a8266ac07300de1b5c3778cd49c3f006400d873c9c3b129c25084fc983b29ec51d87351839386e0448dbf86be040266acac7159636fc5738cd50cd6186404480fb1c3302dc6fb4dbf99aa02246df81009c2f0f044984dbf99aa0234044807314f6012c51d8dbf0de60e2407d80c90036385c48788e309c6140270bc08d00e629ec0278a3b0f9e13043e184e309f538562568e13898613ea6dfc07300de1b5a66ac07300de1b5c0658ac71596169c3528cd51c262b9a66acac70d4a1bcc66a8ab70112012c51d8dbf01ae0df406481029b7f032c044806f14f62aec07382d10146040c1af838f1b7e2b0a66ac08919aa38545738389020538560658e0f1595384e30c85ec9c231e942814cd581962b2c0378a7b0146039c66a8ae71c1f18647064cd591ce3352706c5a70bd9382e2d385d69c1317040954e0797e617aa702c71b1c07201c3ab4e0186f60d626fec6351bfa2b9c56385a7016e03d439f8615011a022c53d804d147623d43d287a91bca2b6c11481b703d2030c00f84d309fa37fe25685da9bfb18ac5654dfb870e24426fcc6b10dc937de2d385d89beb012428889f912f937ce46a88cd1be308243d14def84121e7a6f6c91d0d1e25126f5c66b0bb137a62d485d89bcf14ac3344de581161e941154de38a56199a6f0c5a70cfa17626efc2d11b6d3776045808900e201bc488848311ce11126edc2d9066d3766045837b0455375e3d488f49bab022c10182209ba71e9447a4dd186d612126e7c35f11f137362d8896c9b97105419b4dc985ca2aea6e3cd2315a5371640289489b871c6c40884b30ea93706407892e9b7f108419b4dbd85b2232a6ddc2cf11951e0648e89408ea3072c56f871b01161e0456d875115ce1f14112822b04060e1c55d8ab705a218a456588cb0b4e2b1a6dcc4c309f936de21083349b5b247432f47518f022b6c0e58adf01161d446d6822b06be36d630a88f89b67247c1db4db18e36201c3d687549b5b1c6c3d287c10eaa201c5714dab801627044b7ca2d12dd369604687c709b213f24c5c98b00d91d4630a875111e91e0656f871b0f022b8c40387a7039618543aa8dad095a1dd4046808b00e601c453d86290fb6089411584fd06f63692484c2d1066d1e060e586151b561e04484890d1b5936be3f587e50a761442484c615011608ac4848dad91ea2b9a6c7c38704551e063ba808d011601cc0388dab0f0220146c74dab8f5218d4573478183962b7c38d8755095a1e026d4c8670efd369e1e184508f03023404587d91182089427e885703d6130c3c04da5841a00742714da386ce368616983c30615367e1698abe9b3b169c35885ea9b3725f40244d93811a022c3d287ad1b25366645e8ae29b2f08a41018aba9b2b185447a4bf3898612b427e496d92da2fca6c9c8c315c536461ec89309b1f222445f4c9f924216e464f4d8d846608e431f863d0216043c287850917d9362e38d8d89901e1d524fcca2b13f1)) (q (ReplayFast.packedGroup 6 0x2b1c52787a5176a1ea45a782cb08f60fac1f4884d1e0b0174781c4bf0ed53c065638a4f090611ec4aa83c107d62d6402e882f12621fe4337851f16953bfe1df83b7029a2fe267ec35f06c62bcc1f3847a909b210467e484b9096016c4264e1f8166387a77ec36706c62cd42178b0a9df7235c0ac8949128a22b47764ef9945627ca77bc7570eba1c7425a4ef592421fea717c7191c5d3bce10183549d3b2a3c5278819100e2d645a9891b1d393bc616c842707353bbe104835c9ddb016402b884e9dd7197c142814d182a017221fc72b087b135c3cf435b887e01ec21e435386b6234c1a94cdb91d6336a6f7c73711d637ba600c92518013ba621d8c1e9dcf0ee41da8923054a095a772c6970d320172357c6af0dd6158c2f54ee380b2016c2034ee182fe110276fc6171c153b763d488f69db710dc06d83569db32cb41e48b409daf00b43b74ed591b61dac3b6802d03b22f2a769c2d9082a0cd2768c7d71bf53b3e0ec876c99af00dc66b4ecd8f921dca765c2d305a22c1a764c6630cca12a42954e8d8e321c6c5c7498994562622733c49d0a55381e56d8e0715d60c545738ad7174619ac563861911ea1e943d68e8d15c5381e18a8ba30bc2365c046866b0d1e2b4c5d28ac70b4e399c3d286b11c0e175a733c3151cce2b9a4c7c06d01a2263c51389a09d8f0b4c1854ec3819617ba18ac6351746365c18a868f15a619ac56385a70c2e1ac42f58e731b713b0608081030146039a75bc80f125936e60468e12998f1e9c3aa431595d6335404680890096013c35183150c5e1c4a18acba3062a17840468a7b00e619ac380895915c6331c72a8ad6998f1f3c28185010976138a18acd97198e28ec75b804f0b7e130418a8ad317462b1c30b85a70f861ac40468db90bd5331e6cb8ec11d6e1f0c66387331242238c66a88e11d86149c3348eaf076624e4762c635121d3b0e51d804f0982023431a85029d830c54025804f0d453ade66387c3062a2b4c3998ba30cd63adc5758833158e1dac2d386171ce53ade18a804b009e3a6e49486a2862b1f0c66387331b2e24844718cd5011a022451d804f0cd61a3c575862f0a02140c2698713098225745618915147629ec4968d91100a2adc18a876c998f1f0c31a88e30096013c663890f1d3625643514ea19cbe2b8a74dcadf0c6a331c5758ae310123a1e335892c998f2e8c6cb808d0d1e2b4c56385a70c2e1ac474d4315862a077c600cc0111c12e8e5658e8715ce18a45658e8715ce391466a8d9715963a1c5738ea10b72239430484c30c1a2474044804d009628ec53d804f1576331c56184211d8225345718eb7122a1e945d188e10e2e1e24759877d15b52e8e056810301920b9c1748ba3003e128c3344ec1957633546cb8acb0b723a1c57388e51d4218346638ac30842244c75bc35f1576032c1c48909156d331e4a88cc69d433a847438ae71596012c02786250d453a8666a8acb1d0e2b9c4728d970b722bac04680890096013c33586a30e2625644ae8ae31586364455b8e5f125a328456f8819157e3a1456b4e879596012c0278eb71d0e1a8c66a808d01123af46cb88ed0b7233543808ea097df01c40268a3b14f62fba743ce8719aa0234044804b009e1a8c75ec6230e253a1e6cb85b919aa012c0278e8711d21a8c3808bda9d0f2aec7618e8715c6012c0278ebd08423b02761ce8715c6012c02783651d831a8c4af8ac29d7b3af40658adb15d63a1c571804b009e3b04351895f158619ac4968d91100a2adc47b87a91a362b5a760cd970b723354025804f0c1a1c043514ebd95d63a1c571866b1d7a2b0c55d83651b222adc19d808b03d60e1475fc7d904513af67438ae30096013c4af86a29d6f2b2c7438ae31b2e1a3c5698ac70c3a3adc4768abb11f2311e0458089188d3ade6cb868f15a62b1c30e8acb1d0e2b8c04580891d6e2aec47c8c4786be0d941b18ac3156e25546234ebb8e5a1daa75bcd97159616e466a8eb71d7318ac3064eb781be2b2a75ac7f7077d3ace42f885b15b61ccc56f4bef838e2fbc12b4e878c563a1a758c1e504413abe037804b1d5b02c40954eab90b21df2754c72b1d4f0b944704e879b2e16e466a8e871d4723b4750c0df0c193a2617688e09d0f365c2dc8cd51d0e3a2456d4e879d4238dc6cb85b919aa3a1c3048ea315753a961c5847a9d47217c261808b147629ec47b835f06c62adc06c84d1003e075c11081eb0f093a1e3ba8ea11d0e2bac71b888b011a01c40268a3b00e6013c4668607110e13ec28084ad0fa62b5c260885517a2362c56f4ea19c6e36fe0448dbf11ed3a1e71b8e679b2e1a3c5698e439c8e2b1a714c0ab0771365e66a808d0112012c0278e671c862b5c563869d0d421c4c4a98e8712ae2b8c5738ac30f5a365c56588f706ca38a274fc0df15753a765f788e09d3717ac26185009d330b4474bc5af1d2b1c644654e2791c6389a749cadb1d231e9c6734e8f91c61f0c48a4e8d925a3a2e046808b100a203c45e887315bd3a264748bda9c5338a455d4e8585ce39fe3968e7b92462382732c7b70f35390e721804f00961a82721ce7b1cca2b8c3e58e429ccb3a1473f8ae71cce2b3c3358e6512ae2b1c5618d970b522b2c3e9808d0112140428184d9095a2b6c2ee8bc5016e0d7c0814e37811a1e943d58e370a01365e045861911ea23e43d287ab06be) (ReplayFast.packedGroup 6 0x3d5612b83b69e772fec79d801e9ea311e47a4c63502013cde337892c9e6b072c1854f278fa63482788cb4f12b63c745aa4cf197c617f42f08c951a422f8c2fe85e10fb632567938b5697c717f42f08217151e2f8c64a88d3119a33c415f82c508e63d2479b4cf1919a233c10b87d3151e2b1c5278f5116b23d3c1e083eb07d20174675c4bf19e21daa64ac21716162f8c77d8af30fa63252632c809125d2f8e2fe85e1042e2a3c63282bf058a11cc7a480e702ea2f8c4698cea97c7319415f82c508e62a3c2fe85e1042e3d24073817517c62bcc5a78f11161632566908f3497c70b9c5f183b5124632546864f5397f6134c3cc4f4980320bd40558ce7076a248c12b4c65969e3c447a48b5118ca238c6904c658bfa3d4c6328b549ea72a3c10b85fd0bc23d44527888b12c218c40cf810308f63c6e0518f1a9ea3247c1f68f4f88f6339c0b780e69e9b11ec7a5c3c1125d3d262fe8f4916aa256c632c95f18c93d265a78217161617f47a38b5718ca085c585819f19fa2f027a3c85f088e2b14526895116b238be40c8f0513de28a461c8e2f125e22544eb81f304da0ad2788c5fd0f8e1f6c3ec8b511e222d5279bc0e702ea0ee2788cb570bc23c42632cb570bc23c7a2fec21716162d242fe8b510f8e3cdc6324cdf90ae216c66f4c65949e2a3c5a485fd16a213643e38f4911d23d1c6328b571b2a183a66fccdf16a53d2647488db17922f2a7a3cf47057e2d242fe8b5111d21f1c26c8a8f158e293c31580dd0a0213fc04085510ae613042dd86089e8f293c5638a8f169217f45a88f3991d21f1c26c862b045608a428081b704022f2c307860901ba15cc04045fd9692085c5858f390bf93d160f887250efd3d0e5638a4f07820fb41f583e906162d6402e81cb097e24bc40287729e833ccc5794f3f91ae23343064f3d8c5603fc08080b708f20c3c0e5822a9a07094c1db494791a2182a2fecb4f0bfa2d24527862b0202064c4a3862b0202064c07f8151042e2c2c3ba8a8f08f211d46818b571e7a1f64114822b036e083415088f706c62bcc17380c3076e0ed4492812c9e7b293c31580ff0202054423a8d0316ae064c794821716162a3c5638b5512c2247c5e0836315e60b9c5f180c3076e04b468681b904ea2ffc00f805d1292134425c855509f53cee05283b88bfb085c5858b490bfa3ce63e98f379df62bcc6338f3596ae3cce1b188f69e5f12ec3b54efb83ca3432714c2af03d608a24a3c94716b23cbc5aa82cb0fb211f4115822907ce0fa40db81e8928f18ac5478ac7149e247c1f6847d08fe0afc16281990102017426a858f09f612e46b88559128d339e17a8e288bfb2d3c38c8b49151e293c31580d90bfa2d5416587d9045608a40e581b7003e134427f84ad0eb117f65a480d901ba2d3c5268a8d158e293c2fe88d3119a3cbc5ac83ed076e0ee44f98805100e25245a9814f04962ffc09645fd969e2d246738b571e5e2d643158b4f042e2c2c5478a4f0bfa3bec46f8bfb1e6313443044efb87da247c06c862b01ba2d3c5478a4f076e0ee46008bcb0b72094c0df81b9025a089c77d8e9d8332040a600c0d90c563a7460045fd81b218ac2fe8c011d3a0b9c579836317813cbe5a4862b10323002796c757112a1dfc0e58f0b855e07ac1104f078b722382673cc87169127ce42f87191e0a27ac515875519ce224c4f984890ac6132a600c85f0e323002782c85f0e321d5467388930a7a122425a4217958e293c1b98217119e23ac4738b5116ae3c2c3d28bb50f523c1c5a782cb033208ac42681e31e093cae0c186ea9e53067c31881009e17085c78588e716ae23b4793c8f51e4b18546ad8ba49e170dcc10b88e716ae23ac1a88f0b0f4a31c45da4f0b9e160dcc10b88e716ae23b452780d711ea18545d2819f08fe3c6c0814f0b842e239c5ab88ed1e162d544af8f1f974a23d2785c21711ce2d5c78f8b4f1e1623d262fc1d918bd3c2e785821706a2239c47688cd06e60bb45278615174a1f4c06b819f0452040c23980c902960ee278fc21711d62d444738b5711da3c4667b88f49a3b34345794cf78e32217c30a8ba512ae2d6440c8c0199ce130c3aa8893095a245e2c284fa842f0dcc10b8b571e221e946008635122d30067888d1d16920dcc176835504062d445478caf042e2d5c67b81fb0196293c4ad895112ba30045aa8b59169a007c42f87a70d6202bc0558b4f0be217b473f87770b5e2d4c5a588090fca249411683be9e2334745a482ed06e632bc10b8b5706aa33dc1018b5103d6032c7888f211e3e2d54791c7d712213c863e889109e3f0bb41b9835503d6080c5a88e2f169d3c7640c892e98030dcc65780cb05da2a3c527895b12ba2d545a687a70d622d3c39785ed18023c62788c95b12ba2d545a6885f0d6217b4462877e9a3b0dcc10b8d1d16ad33de30a8cf6842f0dcc176835503f607fc6578a8f158e293c4788f110c2a037c5d280d71db6067c00f81030102133c2ca8501042e11ec78dc3e707d6032278cc5af16953c5e4af85a111813c565638a4f090611ec4aa83c107d60fa45ac892f00ba20142ce88bc9e2720bc3fc4f1186e60bb41aa820316a207ec0ff8caf151e2b1c52788f50f4a2ed43d48b4f01ae3b6c00f8081099e12ec2cb84fc9e1f21344614f0d899e12ec27f4f0b86e60bb41f38c7c9e1304741dc4f0796a2))) (q (q (ReplayFast.packedGroup 6 0x2d547808f5307720edc7d08b570f5a2d3c3958fa704ae07f40ec879d1ad2135c25f8f578102046402e4f018bfa2ed45ab8c3f871a3d7223bcf9b031f063c78082cb16aa0b142fe87a508ee2d5c3d68b4f0e5630fc4668923123e1e6c1078d690eda3d5625f8850987f085c585847716ae3c041658b550bfa1eb45a78f15031e1cac5278a8f0f4a3d4c23982c5057e2b1c7d483b9076e23a44be8957187e095c62f81d9097e35a261fc72b1f6125f65df8b5688ef293c54785fd0f4a063c7a98f0108e60b2c5aa82c5057e2b1c4a8895d11c62d645a68f6b1eaa3ea20c7c21716163c0423982cb16aa11dc16282bf055e063c2fe87a5158a29345a88bb50f4e2d5c5a7895112ba319c7ab8efb16b22d345a48af31ed60b4461f8f7116a620243908c4d1cbe3e2c44b87e30b5e1a044be858713f214427b8ca8f158e293c7d1805d1e122014496866b0cde2d2c09083b90776237c79dc7f30ccd3c263b5876d097607645fd8f09003d3c561af83631ee13c0679d85fd0f4a2b1c5278f0107820fb41f5846f08ea0fa45ac805d1e2a2d547d589231f6d3eae5ab8f9d16b20f043d28b550f5a2d3c7d58fb798ca2d4a7d5c72b1f453e763d28ac7149e2d445da87a90b3a2d3c42688bc9e033cec2fe87a51f563e744af8b4d1e02235446689250f322d2c26184d90d562d245d28f7c9e0317f43d28a8f158e293c1c58f53076e0ee423d82291e02052410081fd117a3e547c74f9d87163e7262fc05d10a204743b58c5f0ed93ea63cd82011f513ed647488e09f3b3eac79d8b570bfa2d543d68b4f0e561e945478ac708f63e74466891f0f361e644b0820109ae3ece0cb80809f3b3cec5ab85fd16aa1eb45a7847b1f56067c7ce4fad83c61db27ceca4f151e17f43d28f53076e3e74114820103fa08ac0f182569f573cec5ab838b0bfa2d443d48b4f08f62ed43d28ac7149e3eb445e859d1f553eb65638a4f033221327d5c47b0456078c7a7c19900b93cee4ad8b55071a17f44468b4f0f4e2d44678c8e3192922364ad8b5512a22d644ae8b4d1ed617f43d28ac7149e22341e083eb07d224bc02e8805101212fc75d8b52911b0e342fe87a518ce085c5478f4f1e4e240479d418f8bfa1e945478ac7149e215c0c7888d05960b145aa8fab16ae2ed43d68b4f0e56216c5a98fa707d633c27d3c9230e563d4c77f8253058a0afc7c283b91f5a1e7441a821500ba052423f4fa191c6326a446c5fd031e215c3d28fa107d62b1c52783e900ba3dcc5aa888d1f4d3eae1c6885f16a2238c6394fa1831e3e6e1c5847c9ea723744698f52831f17f43d28fa116aa0b2c0c7846f08ea215c78a418f9f422d544af8b4d12aa2d644ad82cb10ae17f43d2818f11aa2334492892316962d4c355866f10ce2d441c5879908f613640c18ba50dcd063e7d08b550596215c2fe87a5151e2b1c527818f16a6219c5a8838b1e0222f41148f5904023e3c1db88dd11a63ea2780c2cb0b2e11ec78088dd077205b47cd80809e033c047cdc20104513c067d4808111a63e6a0c7cfa116aa0b2c42b85fd0f4a2a3c5638a4f031e2d447808f950716066423d4f018e6622f4682859d0b2e092c128805d01023ea408c88d30771063e7d08b5512b62d5c4af8b4d0596215c2fe87a5151e2b1c52787a9169e20ac39688bd1a0a16742cb824b04a20174040818f07163c027d0c8570bfa1e945478ac7149e3e8415f82c508e6217c42d8b5116a6248c3998fab16ae1eb45a78fb19f5a20d402e8fa911a2234c1dc83b7023a094c3f9801f1f0a3ebe25d84aa9f5b1ccc4918d050eda094c1078f850f393eae3d28a8f158e293c4718fa98f361e647ac8f8589ae134c7c24fa18bfa22347d08fa787820fb44978b589f4b12fc3b94fa3906a1fe42a5876a9f430e2c42b885f16a2216c5a98f9d1f3f067c23d4f9d8e66248c44585fd0f4a2a3c5638a4f1f3a2d5c4b087ad169e20cc4a48d050ff21dac2a6824b097601745fd814f07713e762fe87a5151e2b1c527838d11c611ec3cd87990402135c269808117f63e6e0b683b89f3305e41dc4f978b5e2d22664c943199225127cac82f106201727c9cbe512853e4612583b6931326240364f8f84f2095a7c6c68307c224c27c5c92f125a0f841ef868100913e260a1830c9f0b02045fd8f849f0f197c5a54f859eee0ee27c1c57f0aee1fe24c2c049142e26127c0c92f112a09a415a4f7f8d723df62d785ea9ef723143aa4f7982b21c327bbc123003d3dd63378b4a9ee722ec2aa88c09ee33bec5794f6f97f6007c1dc80b311c13db626186089ed724944918b4b16a619bc72f4f558e661cdc7aa4f698e322d3a4b7c96f001517f62fe838d16ae3d9e1af88f692e30ad4024897113a9341668283b69ecb28a44f7428f851e0a3419a4f6384a20eda794cee5128927b65038a2d13d923fe42f88948bfb23fc2fe85e11eba2d5c7b188f49e373c6c7944f63949e2e9478d8f249ec3201440c8b591ebf0fb44a14f5d8fb634927adc80716a53c6e318819f02063c6c23f4c958fb634825f1cf1f16ad23fe2fe85e117c623fc64a4f51814a052c0644f47837207a2678c05d106a3c0a47fccf1119a2f8c10b8b0b11c623fc4808b511e8e2d3c7a88f3b9df62a3c52780ff1e9208ac0a8847503b2032400d8f3a9e8f256c7a38b549eb307040df83b69eaf235446e872d0e62) (ReplayFast.packedGroup 6 0xe34639497f923e3d7a235c18f12fe11ac3e08ac7151e10cc613846308d211742338431010235540c787c1158e2a3c2198c27149e235446e87330e6e1cd400f818f151e2b1c21884330102165c45e8f8f077a029405580f892ff063c231897f16ae11ac5478ac7086210cc040842f1616104c4f78ce78f761cac77d8f1515e60b4426b8c9a99bf135c66f4c9b9a6a1e7a4f7cb55031e25fc5ab846b085e2c2c5478ac7086210cc040844707262d3c4f78b4d12ae2d64147c8190f5a2b1452684d70f8e337c496828f18bf14fc44949ef92fe2d540c7846308d6119c4f74c018a4a1ccc43e87f893df1b6c5ab87ad151e2b1c52788f51e722e924bfc18f08c611ac3c8c7c51a410a3e40c892d125e051444a82690092260c4bf8981144e28b451489e713aa27bc1f18f811dee0b44182828e88d7063c231842f1616104c2358b570f222d3c77d8f1515e62f2c3e68bfb92be0b445ab833711f2032c79e8ba497972ed447b4791831e11ac5a88a8f158e10c421980810f22257c446cb570fb2165c6eb8615174a1354280479196aa2d442358b570f5236545a8818f08d62d5c3d4842f16163d045a8846b16ae1ea40c7846308d22a3c52782e71a1a075c6eb8cf71796300408045fd831e2d5442f871916ae1ea45478ac7086210cc040855f158a2934494881912c2224c78286db13de28a45048755125a150c2c5446b96a2063c231842f1616111c5628a4d12b625445aa8b59042e3c9c5a7421790be1e9c717418f831e17f43d2821716162b1c5278ce717f60f9c1f583e915e6017462f82cb16aa11ac47188e90f222d5c1b187ad12fa2d3c2cd84bf09f911ae5fd8c5f08d60afc16583e715e6085c58582d107d22b1c52783eb00ba0f044468ce7031e17f43d28c9b169e3c8425f8b5706c633f42bf8885106a3b5267ec4bf0e561e7c1078cfc9937317c1658b55111a339c2fe87ad19362d5a62fc38b18bd33f63b9855509f9317e62f8a4f111a3c6a675c4d90c4613e262fc88d19ce3e845fd83e715e6085c5858b5706c62a3c5638a4f1e7225f25fdc88d19ce063c2fe87a5151e2b1c5278fa116ae33ac67e82cb057e0b1410a821916aa1eb45a78c5f17f623347948f2497f71cac3cf843f09a622145fd892307723d3c1db4c5f949e2b1c54785fd0f4a063c673888d19d633f47d08b5705962d543d68b4f0e56086410a82c5057e2d3462f88d3119a34f479283b9108e25146b2814f0d39317e21f8c5f110a247c419894299fb22347cd4ceb911a293c78d818f19ce223423f847d057e085c58585fd0f4a3e845ab82cb16aa1eb45a78f15058a2d346758c5f11d225f2675cac7149e247c4a189451aca211c0aa869c98bf2d545478ac7149e2d647b58f0e911b317c2fe818f19ce0f0423983ed16b2223410b8b0b16ae11d467e8ceb169e0f9c57982d10f4a3d0a675cb570f5a2d544398f00911b317c1f68b5908e60f044468f1098bf317c1c58ac7151e339c0c78c270596064c23d4c5f99d62d5c673818f0bfa1e945478ac7149e2d543d68b4f0e563c2446c88cd1246247c4b0838b1e6a0afc16288850b2a135c21f81fd1dce13f425f8c5e9eab188c3044f3599d63c2448f8f9f12c13c266738ceb16ae17f45aa87ad169e1cac0c787a5151e2b1c5278f0912ae0e2c7cf82bf058a3c3c4698d3d1e4a0edc79a81d91f1d3c3e7878f249e9f1fbc43e82530ee6020425d8f769e4b1cac69e8f251e6b20dc3f7883510fa3d5c1dd4f09842e2c2c6758b570bfa2d543d68b4f1e2a339c395818f0f4a2a3c5638a4f07163c2415f89611a7a20cc4428f3511d22efa79ac72b1e1e10fc6b481fd09763dba792c72b1a7a3d546b44f0f8e5607641078f850f3d3c26395847b12c234f442388491e9d33ae6738c9591c60e3464a4ce78bfa1e945638a4f16a2339c67583eb07d2017461f8b57176a1ea4165859d1e1e2d3a780cdc116a533ae67385fd19d62d5c5da82cb1f3533ae1c6847d05963c02673c21716162d440c785fd0f4a2b1c5278ceb16ae2ed43d4889f169e3c5467383c107ce0fac1f48af300ba0b4425f8ed59e6a1dca673cb510bfa33ac5ab87a9169e063c5da889f0f4a2a3c5638a4f19ce235446c876b0eda12ec25f81e303b2007c02e811d1dcd339e5a885fd19d62d5c3d48b4f031e2ed444f87a5151e2b1c5278ce7119e34f2673c5fd19d62d5c5da895f042e2c2c5a887a9169e3c544be818f113e1e945478ac7149e3b5469e88dd0e621cb439783b7003e0a9467388890b0215fc3094d3d8ed61db478484bf03c60172675cb51031e17f43d2895b16aa1e9c5a7888d057e221c2ba857f0c6a140223bc8e91a79063e0c785fd0f4a085c5858ac7149e33ac46a88cd124a2d2c7a98b5708ee0f9c1f583e915e6017416883631ee233643cd8799169207ac26185af0d720ce42f580cb1e493dc65da82cb1f3911de675891f16b217f43d2818f1ea62d5c46688d5151e2b1c23b82cb057e2d545da8f6b0f361e645a6821509ae3ecc23f4f53919a3262675c18f0bfa1e9410b8b0b149e3d4c1f38af319d60b2c2358b551ee23e845ab87ad06c62d3c3958cd91e3625f2675cf5307da2d641f48ac7149e0fac02e83c1031e17f43d28f7316aa3dc47d08b570f5a2d3c3958cea99b323a466c4f71831e3c027a9c18f0bfa1e945478ac7149e11dc16582bf058a)) (q (ReplayFast.packedGroup 6 0x2a0e547801e94ff2a2c00f4a7b9506007a53ccab3003d28be54d801e945b2abc00f4a2b954e007a514ca7f003d289e551801e943b2a7c00f4a17950e007a505ca97003d280653d801e93ff29e400f407780ee007a03ac075003d00e601c801e806f00dc00f49e9945e007a03cc079003d00d601a801e809327a4024400b93d2002a4edc9e913b526ce4f489b293a327a44e849bd93d226f24cdc9e9133501b650b806c92ef285c4bb49fb942e282a4f1ca17140125e6513897892eb289c4ba49df944e27fa4c1ca29130525ce514897293bb28a450e49c99452278a4dcca291371265e5148996938f28b44fd49bf945a27224dbca2d136d267651589c6932328ac4df498794562672171c9df05c5260e4ee82e280db26440364049930e01224c0c981009125e64c18048801725e4005497792ee002a4bac975001525ce4b9800a9dfb156c02e4c2d8e76248c6164efb92463bfa606c02f1819302e0188c0a9c3f2efc5c04cc981123322058c0b11c3d39862e08e609acf25546b34d0592463412480c02512010ece49083b2998b1c846624ef3923e2512777c3911eb93ba601c8ee89dcf0bbc7774edb87223d2221fc8eb087d3b064758ef29d530dd476d4cb185ce32c2733c8eb1d5135f639b8d7c9977247c65d40d3805e034a15bc085056d062604181888317020c0c540bf804602fa15ac0850569074601281d083a700940e940d1805e03420fbc03103ed07d601881f4899700cc26544cd8066133225bc027096d30ce0138c32896b009c25a458b810e162a614c73718511636043858c817b008c05e4c1391b2304a722c7cf18cd35c613a8f4692ff25444bf45fd811617f26aec37f1df534763168e4499bf00b46b844e38072138a2d1c08d0b45032601480c8986b097c61a4c1f8072307a073c03501cd0b3604582cc834302240d0420d806e08325f8c92117e1130601684c083d300ac0f44c2780523d425fdc54b1ccd102e016840a92fb1f4448a496b83ae078412b49018e321c8c392800b03a625ac51589b4911b231c16d81d10ead17f613982cc887f0bb4779428f82b61a8c10bc05b0821063e1c5821705960a3c4668ac7149e063c5ac89551e09063e10b82cb051e2334468818f151e2b1c2188433010217f45a88c270f8210fc45d88c11aba3b54402859912022d3221fc28f0bfa2d44474818f087e2d5c46988d1119e10bc5478ac7086210cc0408a4f08ba11a466f88f91dfa2bcc68683230186075c0f080c7003e017426984b9197117f60c7843f16ae085c165842f16162a3c56384310866020420985fd1e362d344468b4f1df63c5457988f911ee0b4430a8f29066e032c0cc81008bfb063c21f8b57042e10bc5858a8f158e10c421980810826257c5a6888d169e3bec78a87cd17f62bca10bc38b0bfa10fc5ab828f031e10bc5858ac70866293c10b8b5912fa2bcc1b18bcb11d22d2467e8b4d1d8223e267ec61b11f1085e21f8b5716aa0a3c0c7842f161610cc10b88e9169234745a68cfd1d83067c66f4d1d831e10fc5ab842f1616186c67e421796aa10fc5ab821716a117f65aa843f16ae0a3c0c7842f161610cc23184690bfa23a466f8cfd9c822d3c78a88f899bf2a3c30a8ec093e7149432f45fd93e62d344ab8b59087e2d5c5a88cfd0bfa2d3a4f9c43f16ae063c2318b55051e10bc58586db13e623a45d28cdf15e633de1b188f899bf0a3c474843f0db62e945ab8efb1c822d3a4f9c18f087e1b6c4b08b5716aa0a3c2178b0b16a223bc5da8cfd169e27cc5798363178927ce5478ac7031e10c4219808109aa1c642f0843f16ae118c22e828f119a234c5268a8d149e343419181cb03c227cc40289490eb223d40ac84ad0c2a017461fc58f09f52406496866b0cde3e1a21fc43f187d11ae3e88d24887f063c217828f11ca0e345478433120211a4760428f831e2a3c5638431086602042358d1d051e0b2c61387c10b2e2302147c38b16aa3474235818f085e2c2c5478ac7086210cc0408413149e33dc5ab828f169a10fc66f4ce789c21e8a66fcb571a3a11ac0c7842f16162a3c5638431086602042098b5919be3b9c6738b4e9dcf1eb440c88f5125a224c30a866b0b0a067c38a4cdf831e34745478ac7086210cc04087c719bd0a3e67b8b5716aa3474235818f085e2c2c5478ac7086210cc0408413149e0a3c5ac843f92fa2bcc1688363066a2f0447b81eb169e1e9421f497d87da247c77d897d128625146868eed0ab634b60f0805c92fb247c1738d2c851f1b6c5ab8d1d031e10bc5858a8f158e10c421980810826111c1c9828f169e1eec3958efb1e2a2bcc4be82d109c2326a68ecd1d16a211ac7738b4d1e222d5c1c58f1b9e4a2a3c563818f086210cc04082cb1e3623dc794cac7149e1e943d48e2f109a2d3a792c18f1dfa2bcc1f3819f1a213c6e1f5819d09093c461c68f229dcf0e2c7734f0f905a250a784c91f1e0b0fb466484849dcf34741658b5108d6063c5478ac7086210cc0408a4f1dce22345a787cd1c5e21341f58f0183321212446c6db11193b9e68e846b1e453b562c08573118138be45d8575118534f615788949a3b0e2c5a88b5519ee2d5c5da818f08d6085c5ac891f19fa2d3c38c8f610eae2f140e58efd1a3933f60c7842f16163c545e54217831e10bc5858447158a29345e282171e2a2d3a67bc46b13df) (ReplayFast.packedGroup 6 0x359286fc68f0d861c3a86ec58b21b7012450650d98c8a18f4087810b0ce62fb2834c2d3079a41a286bc91b18a2100454b50d58e36434e4038754a1a319cc2eb50cf91320f04157847a97b7188c5ed50cba192432c6cd8681219b207c49650cb8d060f4c49850c987a2431e410892ea18b400457950c3847a0e62860c5890a8a224a849c5a90bad41be48d9092836706cc83750bf8f9e1db285ec7d5122942ee2d885ea9f0f021c7c350b991c6239c58a50b781fe04040a881a0a0cf130c748449387860b4c30b85a70bd641ac70688cb0926059c0d9896f12e6267c4d380d106c2419a85ac6172167169c2f550b186fa1e42857c62917b542b62b885a2a1573cf433350a98aee14aa84cd0990cbd429e415876aa14b265c05f50a38b121b92850c5c105e2238284ec7b50e5620f43b646718ce2427284fcb990e362e2a607c2ef181d4276085863ea13718fc29c8644a12b1cac84a509982f2199a84bc5050ff13e261698f88a12b1ee466c4d4391da037c6a18ea2a12720cc4a44f89879a3e22848c8e92081423e1168ef4a11b16e4751508b87a224bc844c2650731421e215842917a5421655b8013002e00545144f758cfa3dd2841c6751c9542060aa8102a0ff037c4768356a0fb2d4442f8b54a0f7144c501804914ea002a83cc66f1c9541de0b380990225284e344813907351a263448979142541d600a8a2c9f9b3f3405f50738f92315a838c8671725342e1bb8d0aa0df1f8411e506d81be03fa835c5b3013217b2834c0bb0621419e169901f061a02e408950658d7e17b2831c6bf0bd5418633e8e4aa0bf1c6c57f505d9602217c57e505b95fe216c580505981960cda82bc91d128a250c4248bfea0ab1efc66c505389b2184a828c71f0e3a25ba827c6b11c194136395872d20972dec4338b7ca09316ac2d6896ea08f1cb43b65045837e0952821c97302ce269c089502da05a2f946b04fe38c6a3f8a820c62b09b2183a81fc20909c2406281ec1050cc5402e1e0900aa07716b405c85d8895f16ac25785d6a07316e481bc8ed01be3ae26b0c91d1ac140d63148e26939b044c4e6823c9ff32cf47fc87c910be2d0a819c6170b4e17ac0198fb8a0632d0442d8b42a05f1c6c5b1502d923a1a546b14ccb871e332a815c6290a0540a62d590278e4e232a812c73b04923bd2811c3c3030a1142810c5a71195407e16983cd203b02ec186501b82e6120280cc017002600da80bc7e50a761faa809c72b1056404a80ac72b20271ed43b6501190361624449500f973e217c5ca4eeb923a25144a08eeb0cc540362bc8bfaa01704141cd5009895a1772803c8730f3140163db87c916f6217c5bf50038cfe19ec5fb50018c3a23e27ffc30f1ffb23142e687589ff716ac2d6896c9ff32cf43db8b3e9fef16dc4b94bc791da2f1a7facad91542262a7f9c7271fe316d44654fef8396368a7f6c36711ed3fae0e587729fd320f445c4fe781be0d5a7f2cef913d53f8e3e7890e9f73185c2d38fb911953f862ed830f095a072c6b44fdf9e86330a7eec38f1231315e4738c569fb7265c4d34fd98e561edc47187989faf23741ab4fd58b5e232a7e9c0bf12ea26627e8c8e706fa244a7e7c10f17d93f364cb89809f97021c04186ea9f931c6c4654acf959e005c009801514153ee62f58fb90dc93f1e25b800b13e13ee624985630bb2175c05c853d1f713f1616988ca9f8732ac2d3866d0c7a159c7d84fc192e6269a7dfc7190e3e3eca7dec91b128225142008be49f7719b42d786171196175c6fb863d091a02e429b85eb0ace3ee625b89eb1df225b439284cc9f6f305425585590aae25027d8c71f0e3a1c640198df701723ec24d8c18912f226c27d9c0330ace3ec6266800b13ed3eae33d84b30bad3ea64b989fc9f4f3e9c5b586b916b93e9e35586b116b5357e6af8b809f4709143ff4f9f8ae615f42804f9d9e92129c3074f8b84a63bea7c3c5890b0e262a7c2c4f109ea22f27c0cb17101e2c4a7bbc2a5055207227b8c2070f453dbe1298f950ff53dae7ca87f89ec31f2c3b54f5d80fe15e47abc803154609527a8c7bf0f313d3e2be857909553d2601c80350c1d3d1e2be84e29b531c846d44f438836109c5844f4190b21f8a79ec17902553ce66fe8ad69b133a346c44f358e361d52773cee7172e203c5c44ed780563b5a794cb2b162a0b6421383989e4b16044438f1b80f61b5a78ac02b00520c92369c2e911c11b46369807d0da13c4603c80750dad3c2645288ad0ff13c160be80e69dff1cd43cc4ee7901220645c34e618e721cec00f4d7581c60d5a6b8ca2f0c3629fa6b3ce4b125a206457d4cbb95f22bd430d8b02996301640954c29805600a41944ab3807200dc3d14aaf8ff22a8c42a4aab86fa2c4a553c52709552a8e3fc827910052236168888c953f25547844a9b8c2e378254bc9571ae92a1e4928e60950724746b3401f94d6007a53fca53150d29ee5278a8294f3292c53f4a73948629ea52bca7314f128be52d8a2e945b29bc5164a2b94ce28aa514ca3f1451289e5318a26943b297c50e4a17948e285a505ca5714152a4e4758ee6951f247c6584a8b885e32ea51dc8e31851020651d8080940328ec50049ff947227fa4f4c02113d128ce0158d708bfb0a642fe40819466020200bc0170101005600a80808027004c040401f9556007a543ca93003d)))) (q (q (q (ReplayFast.packedGroup 6 0x124c51688dd11ee2f0451c40218022003c0068493145a00848ae8a5712a6255452d8a4b22d6452c47c515d8042457452d895f1496452c008800f001a124c51688f911ee1e942d09164a2970044007800d092628b41b383652295457649480210022003c0068493145a1b6c4b2916b22be23d41af915ca2d70044007800d092628b430e8a7aa2d309443fd51678022003c006867d14f50086010835f0022003c0068493145a23dc8af87a522ca293c30e85a114b5459601686150a051d1e3a3892ca2c71754187516190e641523a3c8cb0e8e175a8afc011001e00342498ed791f228b251cc7a506973b5c52f4021801e00440068a7b001e0034008802114520d2c51c4a538056294a8aec02b0f4a294a1a5c011001e00342498a2d005a0d2c47c88f70c2a18743d28a5b22b71684281434b8022003c0068493145a00a4015836314e60b2c11582210f4a0d2c47a861501fd28e6008800f001a124c5168021145223640168a4b06ce28e41e083d914ae250c41e8a5f11f223dc30a86190f4a1ea453f84ff09b2298a785c17f02f20eea51cc011001e00340108a2914960044007800d092628b41b38a3914e63c2c30a861920da29fa785c011001e00342498d4f145928e6008800f001a124c51684211b6a00a451c402185ce0b9461483c122b600847854a398206060c2284021a2b60084008800f001a0b945218c2907820b9c52383fd1472295a529c2cb045528e6008800f001a236446f89311de219ac0828663149e19d4505402185ce291c008800f001a124c51682e5148630a41e082cf147200843528f0b07fa295c8458931125e3bc409c85471b36293c4d1867d0cea296c50590770d86383c5294f0b8022003c0068493145a290c523802b14960d946618f0b089d456e1728a4305ce109c5234cd192ba33428abcffb215b26d40e84f1d87923c7274dc71d0e3e25b2249c4930c52003400780111d36295c8ab894f129a1f6c856515980a600ac113822b05360b328abc49311a6323e3ed8c8e9d370044007800d22ae1f3c3e187d51d36007a836c02920d936ee6dd801ea2af124c469862922ab0e4448a515387b20c2a8a8c3d90619453e317890e98e7446452b44938722124c319800f001a00446398a5711a6244c48a8959229b007c3e887c51d37297c6ddd119144d31ce24988d3129e0e44654490d820603fc0b781a08927243452984930cd631cc53188d30f2131ce52d8a4f0d6231cc3e78a5f0e3236ea518c82d0ff12436529800d001e004474d8a57092628c44a6890d121642b6016805509fe42b42814a3194b601540288a310d3936ee2d38dbaa29729cc1728a3e98e7296c30b85a7005a17ac26184fd0b0a1b92518ca4f0cd60b3c0298011001e00346398a31145145263e1879a9d37124c02880551d35451e88c801ea28b206400f4fc38cfa32824f7c4b309622fb2249ca5b001a003c008849314ae27bc5258a4f0cfa0044007800d1942285c1738d91145127be527800d001e00442498a5714b619f446e802d005627bc4ad801f125a3ec640288190ee2297a670c67d126127be46989ee892723642498ce112a2450c4a24ce194a60044007800d1f6233845144fb194b6293c30b86b100a200a4008800f001a0e2470680cb01f2060c7d886e70cda282a670ca5314b6293c24982cf00a20044007800d19c2282c7d8914511b2237c78280e702ea198a7d8c8d911be06840b691410cc528c635886170b4e28c40108fb9119617ac37285631f61338635886170b4e28c4010866d1f72232c7e185ea8927296c52986b1149e185c1678a31005200440078021001a0b941768a29148e338452583c308360dec70683990736032c24980f90cda060c3734ce192a233828a2c0290c6a03ea8a1c00f001a0ff41f682f6a28305cc0d04c73871245042028693062a017478a88d318e5450648e8c29128a0c545ff4efd91a6233419183211286251406382831df944fe41b883500b944f63ea8502a277131c2648bd4a273100c202805c9877250c4a08403080a30ea698c94312821db40ad8d30a26f168428051358936138a899c3b904ee0efa898c16d0e1944be14881ab047544b672883bd05463e3a86ec1e50ed914fe497892d07ba0f6c29f90dca2571d5c894c8c70615449e29b84b4a24b079441b883506420c940ab805ca2472b4c00a8013145d2fae0e68beaa00f1ccc803512187be447e412892ea23b1c7c16a88caa2370dc41aa511990be1e9c38c881918721d5462e8cdd125a24bc870889504da06942a1828d028a2fdc4c289d513760ad45ee81d0a22f0e0468651158e6a1cdc5155113866e0a5419c511184060dec113507392b641ca887c7d309fd2fd63908bf49eaf236446e8f56a21b005400b8034a217067c081510990e61e6a883c7bf117144162d08714a2031a9488051038b5218fa880c5a10e1543fe0d38261047906a60d481d2a1fb217c87041478216051a87dc723119543e64ae8d0aa1ef0ac422750f58d322512879c5a9189943c64038892a1df186447a50e79f7a1a6487350ed8d961b2480c50eb816e176a870c087010a226264ec8471939299e86b8b7114ce438286bd0d70e5a20cc015802d0ee143968728089011a335438a50e9833e189c71550e79f7a3e4c1ff8ee4a1cb022404687129f27246c7c950e3806600bc2f750e1923a) (ReplayFast.packedGroup 6 0x45c63e184fc996710944c54c758d7217b2529ca53145931ce35586e694c716bc35385ec94a723e4010c011001e00340108a7a948f00b452f8011001e00344a88c72810328fc316906c805719f4705402186be298c5378a3f00a200a4015802101021f6c113834d01f203fc0b8863303410206010800f001a00441af8a6314de3c54514802d14be28fc028842f086a10dc523812b0102294c52b83cf1c963704335867d0cea28ac52d8a0b124232ca529c35f147e239c63a4021947e298c53788e706be00840168a5f0022003c0068ec10fb6289c529801f22b2446452b916d92a22442529c35f14a645b45254f1580423c528b6ca3f11ce0084008800f001a3c544888a2912b2253452d919714ad444651f802b0f8a4442531c35f005a297c51f802b1bae298c1018dd3044d442e2d385eea0e7197c6b5c5810ff129ae14e82cc949f0dd4459c0df195d014e06f8627199900b6016802b116629bc0298a4f14d620f47664a4f916629bc0298a3f11ce222c5278d6b122225448ac4d6b916629bc1bd8a3e949f22cc3e78a6e80a722cc5378a4f0fa2014a527c00d001e004452b88b314de293c5148a3f005a00ac8398ecd149601564028bdc80a7014c0168055005645da459c011001e00344598a79221645b400f8d6b11e91e1642f8784a2db28fc1b987cd14a5442e51f83730c2a41b430a8011001e00348858d70916728fc1bc800f001a00448cf8a2906ce23e430a802d005645c48b687cd045622cc2815171801e0034008919f145245c45138367178a007a8cfca3f004200a4015836d06490a5614a919ea34306b40d2830aa33f0a342275171805a00ac8b8519d85ba16b446545658dda15942c6519381222fb2521c3f3064d28fe01080290056290c51f9059870a0c926d3c675126130a62d486750bb1293e010802900560e1c1924a439852292c52180290022003c006836105a210848c98337019603ec0c190591b4e293c50b51938c2a30a45258a4306c20044007800d0c6a3b5a527c011001e003448f892514ae282c8c78a4ea0b3290c82c82d11852292c1b0805100520cdc065919301f5466e6d581f6a3330f541858267089d464e0c181a102e205b46148a4b14860d840108011001e00342288da70782464a8cbc67d1b21465612883bea30f180c27d51839372074a82ccc291496290c21082d106c241640068011001e460c53f86270052461c07f51938772285a8c3c00d0022003c6148a4b1486460c53f862706c20e44516918711ed46461288802a3130aac2215183a312178431983912305463e33a8d90a31b0f64227441f85a20d8420f80cf066d40761eb901ca317247c4a451898022003c0068a2d149e18645218c2914960d8447c4da786c210546d351879ad629ac8adc02d0fb2456a8c2c74511ed460e014800d01fe040c0b780e6a2f70a941df51678cd63642614c00d001e00448bd8a571852459c537517b801e0034008917b14f54606008800f001a1f543e18dbaa2ff233c487517ba2f6297c6148a6f0c6a30a4537838f001a00a407f810303263914073517d92b61f5448c517b985229bc8bd8a630022003c006838d0f8a294c00f8819125a19f452d895d0c5e24628bdd11914d60e348a6c7d714a530a66148021005200ac8a68a3f07ce0c9a8bcc86b131145ce0498110a18f0f7c863510b8716442a8a6d14d148645e43ec9172a2f30d8c008800f001a007c5e08a5f1252014c016805500561f4c8bbc77310a21cb43b7516d805a00ac3e68772a29b0044007800d229a295a4f3c97913cd453652183630022003c006838b229a007c6b588f6a29b30a41f6800f00560b2c5298d5304421f04218820c9aa725546a94c299486291c8a6916d0022003c0068a2d1852295a8bac61911f145ce1c58a529853003c0068011185228a41b1842705b200a41c58337019636d407f51718f7635a28b3c9510c6a459a8b6c635001e0034008914d14ae25448b3c029001a0e3c665810301fe064c073514d948e459c521914d22da28fa8b7c6851259453616c8011001e00341e7916f229a28b447c830d1c960044007800d0ba229ea8a6c63312ba0e3448c87d50022003c006914ca21700a4885516f80520d7c1b18a6f0c66442a8b3ca470022003c0068a5b22da28a48b38e4aa2db0084014802b07020c928b5c48b0a21408e3d68e469f63033c2f643e392f2279c1f14d6b8f4a00b401587ad0f5635aa614c021005200ac1fe832694730abc37ac35f0441124e3e38cda8833106481140218926296c8b5802089270034008800f147229cc37a8021149e0bb41728fb10022003c0068493145a236402980510052185430c8a7f21d2037c614840701f61bf44a246f5949e0034008800f147229cc2498a2d0052008430a861914fe037c37a8c2880430044007800d092628b401088f4a2cb18646fb514b88aa04f42274c2991a6237c6674a39985228e28a1c3a704a930a61958fb10022003c0068493145a0d7c8a5836314f228fc8a18c289f630034008800f1f62295a8afc6310e1d3ec651c8fb114b6003c008800d229629e41af8493145a008401488f50c2a442a7d8cfb122ce24b28aec95712890d2e0ff843506a50086008800f001a008400f8493145a23743d287ad06953ec6008800f001a008400f88dd005a00ac7d84a398022003c0068021003e)) (q (ReplayFast.packedGroup 6 0x19ec6fc50ed830e19fc37350bb8566262a61dc489217500360068c3aa1cf003489c5057801a43b281fc00d221932760068c9ca05b003489f4f93801a3e4a811c00d224934c60068d309dd700347755019801a415a7dec00d205935860068d609f3b003481f4f95801a40627c5c00d1f793dbe0068f6e9ed700347c54077801a01da788c00d1e213d4e0068f6a80eb003403a4035801a00d203cc00d00f100de00680369e9300347a44039801a00e2559c00d15653bf60068f9c99930034664484d801a2132772c00d1dc93bee0068efa9daf00347ca4d73801a35ca674c00d19d135960068d64952f003454b4c6f801a31ba541c00d15052ffe0068bfe985f0034617405d801a01725fcc00d17f12f960068be497fb00345fe4de982b6053c1dd4d2d8a9614a262ac27722852a7e13e82cc922f003446988dd006e00e43d287ab122d282e1578224915b0534095489d8f5a3bf2199c00d006e00d454f801f113a25444ab8a2d145e0dfc19982e506b223ac76b4333801a0dfc44e8951145a255c5178a9f003e0ff403a8035007201dc03c8a731bd20ccc45689490cd6282c6878d2d110a315436a8f53119e236c46e8613064629fc6b880b71bee29ea7a9c00d145e00dc01c8f530f8e1e727a9ca2d1daf289c7198a7a9a5b00344a48a2d003e01e469688010a9a31542944d2d801a01dc03c8a0111ba1ccc191888702b21ffc2a68d2c9a1f09d412a4a47801a3b5a505ca9f113a255c4a88a2d07fa0dfc517801f06422374469800d006e00e453d8e471c661e9448bc79f144d22b61bf889d12a228b41fe88ad122e0c82199c00d145e007c03a8037006a00e403b807911aa235c466891d1236282c36a8a2b110a184c3d18a7f1ae2289c3d58d0f14c60ccc6d44917913a25445168a9f148e245c77ec1e5143937a6006837f113a25445168957145e2a7c00f83fd14020b9c48f8d0d064637a44a48a47225a052c8734de9816e19ac62a8a0b14f618746f44c55801a28045ff81e714f6408c50e489d86fe003444e8a9f07fa280462a8efd11b2250c523827f0ab60174427815903ca0ca277ec00d00722804190832304f6056402e821b03ca337c758c55309f93156006889d153e0ff4500894b1f7a251446c832104363d4c0f28eb11459227600683fd00ea00dc01a807722b222744a288d9119a31546dd489d801a0ff401b8035140222748c082e51dfa0d628c0c00d07fa227450091811f26456454f8075006e01dc6dd8943193a156c42782830441227600683fd22b201d403b838306d628b46dd889ca30300348ac83fd00ea01dc8bb848507060dac5168dbb19f2227644e8942a2ef0ff4230815502a225148adc8d9064545661fe914d86fe11f2873cc9d1d63245c50e4a9f86fe2a7a6ddc91f08892a7e0068a0100ea00dc01a8077059600344aa83fd153e11f42428dbb199233a446c8151064536ee4a188d9119a0d642224a3986fe3ac248bc01f1456216c402871b001a1eb401c875511ea224c2568615122d22b6006889d148e28ac03a8a0111be0b3c46c82e7115a32740958dbb143a153c38d86671416232c2d48a7a915b003446c889d080a25141728a7311a623745238a2b100a00dc03b8079115a007c4428eed10b62acc51387ab178a22540f28a38915b003401b883d115a255444f8a1d0f3629e4513893f86ca3b7244ec00d148e28ac01b803900ee01e42ad893f11ba0b3c4698dbb0d2a29ec50585a9189a289c3d1879f113a22126ddc00d006e280464e8ce900ba287400f828304fe1eb437ac6f511ed24fe006893f0ab628046dd8c9d19d2017450e801f05061eb47b383209b7724fc34c815914f628bc191861d1b9d291e0068a0117ca10146dd8a2d148e20cc416801f21ce2f0450e51118e6623ac3d150e786be41b60638322948f00346dd8a2d14022f94416801f106628741728a73148e29e478ac36517813b5e42b885f1566289a713c5a309f536ee006882d003e20cc5008be5148e29e41c3800d105a20ec03b8447059a003401b87db0451291e0068405123601d401b803500ee291c5168c45070625444a2815502b211fc19182e70889291e5008081143a1eb45238a2e97d71ccc52dc8e90f45291e7238a7a810300340404a3f896612c45f5408192ae439a010c373085e10fa008c37306a5003e3178e26801b0044007800d010228b40108dbb147e185430c8a7f06f241b2040cdbb0042185451f8011001e00340408a5b22220dec513915b0fb6007c8ac8a471231020651f8011001e003430b8a7f06fa02026ddc011001e003453d4a6f92461ccc43f916894bf20941ed892e94a725a44a148fd91421c42016c8730e6600a63e08cda80430044007800d147e00841bd8a52804300b452f8a3f0022003c006802111ce23ac5168dd7144d008647e802900420044007800d1dae00b452f8011001e0034888914d1b7523f601480210022003c0068a5711fa45b476b48fd91fa1f6c53748fd8f4a008447e4ca992ae37b245ac47f08f622d44b04c758b5e31d2525c58509f924362cc88b880530084008800f001a00a476b4051830603e2014ca3f0022003c00688e70052296c0288a57129e32a2028c02914b6003c00680111e2a28a4525890d12b2014400f490d8052296c0168a5f0c5e460448c4051805a2f7c52f40298db618d402880291219) (ReplayFast.packedGroup 6 0x238274fc62f12293a4e317897c9c37386c47a4e5986e63b0270dc08b0f4a1eac72c4e078b8204a449286629c07077c1934d3b9a76175a6eac04f0cc623841738eae9b330f244974c1d839630e23b0cc1d129e1d845734c478a4e197a60ec63121c92f0e3dd8bc28ec3254c3b04adf92362522500c91d12911d8e046808914021c323b0c76115ae255c5618ae3009e022c038804d00e61d8c1af836506ce2aec55b81e504563754172832104421e9456d8887126a24ec1f981eb208a36a43fd8ade94031b0c50047638ec62b2c3188db88ec7189c71b88f68ec32b8c3d68d9512ae2b0c3d688f71b721d461b28e1b1d3e2b2a027c7511b322b6c027876323f60234281878909f51d468fa8ae70ec63ce43a88ae31b6a366456d8c1d0ec22bac8fa8ae701120d7c62380f901ae2aea3a8cd9915b61ccc3b18ad70ea22b7c8fa8ae70e2e1eb47014d998ec62b5c8fa8ae70f5236543b18ad7009e47ec3b08aeb1b322b4c87289531d262b8a6ccd1f515ce2b1c3b18ad71b2f1ea47234cd5894e138a5f7c26b089d28066dc8aca8ec747d4573872b15b61cb456f8717011a1d8c3d2875f11ea18543e584fb15c6130c7554763a3ea2b9c3958adb0e5a2b7c38b808d0116280447a86150a0614043b184c30efa215c42c8d9894031cac56d872d0ec22bac8fa8ae7011a022c03880730f562b8c41e91fc8ec3381c398872f14022fbc66a8d9711aa236c02780730e5a14ac33480a5150e2afc56f804b12521a8c33588dd011a022c72f8931125a392c6508ae30782201455b8ac3064e257c3b088c29c0f47d45738bef1c0e2b6c8208ad69c0f1dd43958e06a083364c6eb4e1182520ef26c9d1e917452fbe8fa8ae7011a02245f78d930e1a2b4c7088ea18c3a2b1a708cac71d4202dc5f788db11aa01c40378073009e3844396872f0a56197c6148ace9c2347d45738d93009e47ec70888f49d432fbc044808d1b261c345698ac723ea2b9c30e8dcf0205364e5f788db11aa01c40378073009e18546c9872d0e5e14ac32f8acf158e1cbc3988a0123ea2b9c3958ea1208223e28e0c99701794106045808900e20d7c07c80d7157608341b28363158628e455b4ea1816e30a26dfc1e50fa608aa6cfc8f915cd364e30a91f515ce2b5c6cf8d929b4b208c4964d9f8e6636fa6c9c9291b262b5c38b8adf0ea2203c3ab4d9395ae47d4573808d0116013c3d287ad0f522b8c56d9205117a1e348fd84fc97df47d457389290e2e01bc039804f17de18546cf8ad71d421ccc9028adf0ea2203c3ab8d930df21b5c8fd8da49d672374467837306ad3a868fa8ae717de18546cf8ad71b7f375c56d4d9fa3ea2b9c046808b00e201cc395872d15b6222447a87a50f562b8c90388bc97df47d45738db9159636fc56f8bef15a6367c5718eb31c6e202447a892d0dbe224a6cfcdbf011a022c03880731b3e2b5c39587cb240e47f26cfcbef15a636fc8fa8ae712520134027873f10a6367c7214bef9b7e47d45738db915961a94038806f00e61b0c5f78ace9b3f47d4573808d01161e943d488bd0a021e3456d4befa1ca2b7c563867517de257c7504bef958e16a433a88dd11aa2b0c6cf8bef126232841e091c1157d367e56f91f515ce36e4565892911ba236c46a88cf011201c4037804d009601cc00c825701b203ec0619041184e42142088adb077a367c6264dbfa3ea2b9c6dc8acb011a013c399872d15b62b5c3d491fb09f6180c6df5207811a1cbc3e5876309fa140c2fa8f46a40b013402787330e56214a86dd0db0b19480e503858ca40319d449651f58c6a47d28fec889117947d6046804f23ea47ec8fe913d15c547fe4a7911915d547f602791f523f63a4c56b51fb89421302749c08d0a0613ec3c484c31d2547e60948666a3ef19f472f51f5919e47ce3e79154a3e3022403791ec9b7347a46dc51ef8116080c1bc8228a2a30b448a842e392ea0b8a8f6c1030202028c0734d3b895a34ec49647a1919e1e828f5c8eb11c136e66dc87a523d536e66dc8adb0bc202342808503093623e4045808900de0d7c08081030146039c5008209045136e68f485e111ea1dd404680730f4a479a6d6c07100de01cc0278ac70b4e17ac6dc84ad0982102c2eb849f0cfa19b45758dad159d47ae47a91e98c322b1a8f3c501226a140a8f2c9c503e9478e41a84bd0ff215fc25551e185ce0b9458483c9160d477e16588baa3bb10045f251db87e60b9c1db51d9900e1f8a8ebc92304a620028e6c3250642055c8e651d585ce0c848e9c3ef07e201728e8c2e90e62473e19283210eda1dbc0ab8559239b0a1402e50238f4a2b6c396876d0ede20ac8118b9105d20bac25d8916a3970ef432c8800a3931f1463151c7925a24c440f83d31b35471646688d307720efc0ad827700b9470e16b8beca3830ef48dfc105220546f63988770a377156c0ad805c9fef16d47fb51b9829204b28dbc65f0cc224940b691b5829204aa8d9c7bf09b2188c89b51b1a35e247c34c8ee519d20fd44a151af923e25144a083f719d146b648d8be5080a2512894d1290eb146ae3e091a984021e6a8d3cabb002a004c00b8a72a34b255416588c2a3471c6c40982330fd1467e2d0895f0e29460601380250eb945668ce82db12e5450e0248a25104d44fe30b90ec93bf144c4ef89a8a2730b4474a512585a20d8419a510d8b12))) (q (q (ReplayFast.packedGroup 6 0x4aa905c0570d4548265978819165147a6055812aa3c7012c009903e998f1c646634f759eea2d3433a8b6aa3b703640648102a3b346ac334865f029e475e2a986a2a35715bc2a485a2a2b3102c334865f029e44ee2ab86a2a24f07fc1aa51158342054407f50d982ae1042858c5a72271413e0258015002e004c52b504589c63fd627f85010aa213027dfc29d04513ece0bd8c1e9f2b0aa40374efd81ca1832037c04b00dd36fe7ba892c9b131ce477e4d558fba3622441c8cf1b7d22061788d548f43012c0a5805c8f3b1e843ce469f910201fc441469b8d36016434f4f7b8b5243627b8c8c722b128fe0128a3e9ebb00cc89d4efd8a2a478a779ca611fe9390e38d91d89c37123c7d94dd5892e3efa6e3c5811eb936fe46d8efc9b1f21ec8d54d758e6e3dc26aac8ed1ae9343e48f91da99af1cec8eb4c0192423002029c8ed00a50d2e1b9834a98ab122c89341b384ca06ca575c2a120892b9e0e28c5495c706e46874ad78e664452569c4ff0ae2140a565c04b002a004c00b8a26958f012c00a8013002e29e2561cd55146f012c0098017002a2aca3b0c17d06b901ce1018b9280e3012c66b406f802a3e52026cb591da22da2025c04b00e601c40378d8f210a28dc3b08367009a2b9a3b0d0b10ec22b9a55dc969128929de4768f06946f1d84025807300e201bc6c7908515760d848588ae68ec3363c31a91e8811b0e44722404d809a2b5c045c8e71ef5013e1f68ef28097013456b804b15ce2b1c3e78ac30ec22b4c027838d1c8a2b2c30b85a70116315c4a88aeb0cfa34ea045c04d15ae012c5738ac3071a022c4718f2680972b1c0268ad70fa62b0c039807100de363c842876115a618740258aeb011a2b8c82783631c362aea045c04d15ae1f4c045807104523754106404b8ec22b4c33e861d009a01cc038806f1b1e421453b8a3711f20d7c025862b1596169c3588fb905fa1762046c08d0116371c4aa88c29b1f363c1af804d15ae022c6df4d9f884e330a6c7ce431b1e367a903c67d1dbd390e0268ad70ec22b4c7218ae7158e185c56583891c893c1e48e8f06a40b19f42d38d3aa3ff0f64712c3611c4947f617988e0a3e325444a04c6b85ca23b406f8c6a9b8f013456b8805107a371c57551ef8c56140a88fc7d30ed5446e3588fb8a1cb032c76850b1958e413e3b0900115a53dee1be8f269b8f2b1c3b08dc69b1f013456b87d1011607946c74f15879e24ba750c42122493a2e4ad8fdc93cf0fcc4a443e593ce0f92724c2530ff5390e3b08ea115a537960fd83549bbb00640644ddb882a376a68ecf7b0bad2b6e1688338862b1c7c0d2875681131eb4702404d9bba2b9c3b08ad31c86022418a8ac30e7e01343d2838b1a3a3792044c089158d0f461e8911e811302245758ddd15ce1d84569861d0cfa395457188f51bae24b43d28e8b15b50226563831515860ff46ee8ae7011602241c0848512aa2b8c3d6876115a639246eecac70ec22b4c6ee8adb209e2bac78a8d22a09f377456d83151586393e4a88fa09bbb0c54561838d062a2b0c7278aeb12a2022c044848507da1f6c6ee4e4f862a2b0c3b08ad3223219f4571895b071a393a6ecc8051cb536b63e18798920f239c858426984d20ada18ac907062a1e946d68ae70f5247bc56d4dad920e239c18a87a50e7e01341bd8dd91baa07a431a8c829a3b37540f447518e321dfa18ac75115ce34743b0807300de1b5c5658ac70ec22b4c35883150e7e36b268ec75115ce3474483500985ca446a3a8c76115a623dc47a86150c361d4278ac81915c61ef47454ed18c2e413a71bc80f0e3637043ab83c11c6b072c1904dfd903a366a6eac08b045606dc1144abf845608a40db81e8920f2aec3b08ad3011a241c573836511ee23e43d287a90c2a186c56d850109b22b2a55bc82d1281241e4838ae30fae2aec210808b00e238dc55f8f15156e0e1c115822903ae083471a8acb1bfa2b1a55fc7d708421d84569807100de01cc35286b10d562b2c5678abf1e2a421255fc5b9062a1d845698ed11baa25344928aeb158e3f0c55f4dfd8fae1d8456980890b4e185c78a85ed156e032c63183871bfa03e278ac08b224a07ac744c391045138de18a873f0ec22b4c037807311ca2b2c36b86b1158e36b630b86351b59241e55d808d011638dc78a8ae711c62b6c7488cdd098607ac3ed8501120e08a271bcabb1c6e3c545734e379c6e0e443168c83009538de1c8863523e136e610682209b271f6c8aa47618ec22b1a5d1c2d106191e464768e888ec7221c77a47618ec20234044807100de01cc2d385a915962e8c56786270d861c323b0c6311b261e44561876115d60224038806f00e643944ae8ae71b722e8c3b18acf0cea176405b838b0205364e3c88ac30ec22bac046808900e201bc039861521ca25744af8ae715c636e46c98acb0e1a1d8c5678e370cea16a47b390088f2318c43c851f587ba39de34389308f231d84575879115ce02240468db917461c34037807100e61d8c56786750b5247d46c88e76a3eb36e45659009811a02240818101016e180c80484fa8f2318cc8f483890f22239447391f08f2318cc8f4838921ca2564571879115b647fc4be8ad6a3d30e44025c0890096040c08080a301911e461c48790a1770d9419d5041856242ea79cc63d125a141440287f89d5f31142214eab8b7e) (ReplayFast.packedGroup 6 0xb9c521533790ea21dc8f153358f9a22e2999c4b909fa1524255533180ba4b14836532f83ae48926acc5a11ab14cb63e691cea65716bc353861b0bd54ca646e8324a6131cac0fe9308a64f0784194524b8e56492a7e7c10b1f9d4b5e26c92d6a64b102c27e52a98e564aa2991c17905da0efc7cc827704ad4c8617880130416495298fc2ef00e94c6698c83bea63b25142008c9ca637037c008531985420d7298bc3cf18c94c560ff835298ef1f1c63b5313857e0882988c0db06a54c3e26f8038a61b0f64228478989c23ba421c843b0f114c2e7ca879e97871cac5e153098f761e7a97bc4e1086e10d497b530789be1e8a982c373128d4c0e21783b8a6033ecc72c52ff853a22fa97ec58102fe0aac00a52fb81c616f430952f9886e01c4172836b086a478c1ac52f7802a4ba297ad2db0f454bce43f887d23c54bc643c887b23c54bbe4dc8980a5db149c93452eb85ca0db476052e989be1384973c01300714b9600b8013002a29fa971c2e506da251a3c4d291146e1e2446d8612a5c3202444a4dc58cd6371296fcca1073640f6335903c859b08a4113827b05994b76172836d224d4b6e39b873500694b663cd820b15854b5e3e3879ca5ab135430852598d8e4962969c877247f0b0445e41a5834a0a44130923ea5a32db45a78b5f0b5217aa967c91b038f1ffc3fc81c704a945e64369178a59b1f048d252cb87e6279c19180c719d1251e10188eb06b1112e30d867d126245d4358844b0dcd18464a386109a8318c46a04fe791ee23d48778e470c2a2d7c9658b789a830b944768c6b01be3f9c7548d4100e14b2e1af92cb167a0d945898e2311da31ac06f819503fe350403752cb9ab6067c06e8103018e4b2c15f82c523c6017426a86c90b2a13ec2ab870ca597356c06c819f0206031c96690e91626032c11081eb259611ec1f3923116514b360f081d700ba28742cd84d1097213ea965cd5b01ba43a403882a709aa165422285010426445a964c8f721de391c1b18b5f16f2014c58952c78cea190a962c3fb07f20172961c6630cbe048428f805ca5830f6414a830b233248fe0fb923f03a5464e210872323254afe46587231cd54af646b88db10062a8c57552bb8c6a341a71cc95b1c713e4649183f51f21464e1ec836105a20cd419b8d9117ba466418691a10286151c8c952b9923e238295bc3fd11a62334190894319f20a0c2ad884ea56b2d9442f8b60a567075c19052b1928a250442190e6872b232c1ca87e4a55f093c00a5185a30a232a956c3bd02ee04b2955c3eb07d20172954c7b915854a9e4a492a587ee4a8e1fa805ca54325144a083f719394a7e284898aa363254c8d8529d8b3a140a94dc1d90edd2fbe1388beea533091c1db529790ea21dc00951dd970219b45ba404b809647728ddc04b2375471602591c4a39b012c8e651d5809647528d8c04b236146be02591aea3a3012c8e8408180960202006c04b0019439e02590e6a0af012c82b503f809640fa64ec04b1939299e0258a66a05b012c8164f9380963e4a86bc04b21ad34c60258d309dd7012c7755019809640626b0c04b1ac13e760258f9c9f17012c7c54f6f80963dba7b5c04b1ed53d4e0258f52802b012c00a40138096004a00bc04b002d2136025884c9dd3012c7744ee580963b9277dc04b1df53b5e0258ed69ae7012c6b94ce9809633a26b2c04b1ac92a5e0258a9698df012c6374a8380962a0a5ffc04b17fd30be0258c2e983f012c60f405d809601725fcc04b17f12f960258be497fb012c5fe43e384e20f8a94ac5ab0b5a302a949c7bf10f2135c3ce5291809601bc0098017002a00e43ce528f8e321ea43aa4e2386f2388a946c32503ae00d2945c36717894a264c0810713194a1e14081e8a50b0de47f350758096005c83a4df38afa16046f9528392421fe28e7c04b03ca473a940c421168549fe1b288f6a4fb256471c51d38096474a93dc15b081949e60258be50ff549de3158608a4eb012c2df805d17fe146c32f52738096247c1fb83f5074a01745ff851f0cc923f644f88fca4e3012c873883d1e053ece02588eb06b21e7c7d9879aa4df053c8f4526d962a2c4458d8e3316313e660bf8f98a4d7006c00c84c100b607a2934c8010ff20a9412a5267809600540098017142d49963fc87ff0e760a8c12a526380961a4c34a90e71f2546b602591ad128149860ac83229f7b012c4a88fbca4bf012c41e8f031a61497657992058c2e481292dc577094614a2291c01d0a46095a92cc04b0a3e0174348811b0cc5495e4719148989f1f1c627525581c60d72929c1d91eed494617a82f31451493e311870ea3d305d48f4524d90122bfa924c17f2491492e3dc879aa49305dc642524782420ef2922c24b0ff5490e3d48afca4831354304523f932226d291ec977137548ee0cf8712a47326746cd51738c8618f40b59172a46f1f64461523582f602d286dc67d0d62185c2d38e0b1bee17ac49689311bf212cc0a084c9104a436a919c391020548c621382d9067948be06a8074a36b05d405591b4a45b4464580522b83fe35ea914c09d0221489e11687e4a44b07f411352238c4a1822910c20b0f35487e33e8eb6a43b185c6ce521b8afa01c290cc86715fd485e0d8823ca42b126c66f521395de0b6457652118a9a14aa907c6170d4e1b926e5c3611b954836334865f029e)) (q (ReplayFast.packedGroup 6 0x4f2414e82a7055601fc27984e9095a1e949b392f50dae11843e393b503960882230c46308c14f0e05293aca5eb4da477386c325ea3a346aa875527854bd660588e901564bd29e7d3c900f601fc3ed835b0816199c27a865f09e6258c9e786d70e2a052409591e9014a0de407f53cf89ea102c33384e911da183c0558349006a128447053cd8b4e31329b1cba516ae2e845b385a726c54f2e05593ad02054f262df85c100ed4e5e3ed939688c3118438a53bf9dce24ba9cbc91d11aa13a415382ab119a1e8c46b829d09e612b43d287d909ea4efc6aa939703961bd29d4cb9322322e729cbce8d1aaa4ea49da875926ce4e5c361861d16f14ea66aa860911ea4ea45d253bf91aa0a9c15588cd0f463a3448e829d0f4a0d6c9e493bf26d14f263d2836d18da08840e580df27694f1e5ac8e4717054f165ac90ef16d14f0e7238b789fcf3f9c5a753c1a1de2d4a9dfcee70eaa24bc9ddcb3d07b22bea855c1db050d087677393bb171906f60de90ab124a08743988767277e0054093817f0cc22fec12987fb0f721f2c44353bf85e60a9c9c8c24d0391087685581bd003a12b4260840b00b213d427493910f8e1f6c10e53bb9736201c5cf421d82fe005421c829d0862093403882f3124a00649dd89e701924efc0e4821d0fb24f0407380fea78324942dc86c30cce25a41d2894aa77f249446d93bd92920e9433353bb99ae3a343d28d550fb24d9c47b8e4721de0d7c9b282210d86072c3ac8b78a7730d7c190539199ae0bcc49293610cc2197c09383b111b623442dc801500e20aac0e48d7503961f6c9dc50ab803a00649c888d511b61d7c260840b00b242ac32f53918fa64e429d8c2ab05461fea9c8c1bd09d2007425684c108164ecc02c93b10032005409582ab0cc24a0c9c8866711a216e46ba86d70fb64eec4a4894112ae075c77153bb83964ee63d293b4a723005415588cd123a1f6c00a8d7503961e949c893b59d1a4ed29c8ce8d03961e9436187d926ce35543ac8b790c3a4e429dbc8091b314ed63ac8b4f16be4e5c30c8d54a7634ec49d9c17f02ee198633088d70cc94ec600a807127620a8c46c81c8a763006400a807102560a8c33388df03914ebe5948b2b22322cba9d6c14b02554eae1698d08a7531c2c234870ca74f03fc080815101914e965aa85a716c94e8e5a9872116a106f63e981bca74324746378948a73f4b149cec36b06414e6659185a7164137ce27a84e90c1106f60de807f00fa007400c84ad0f4a1304205805900b613d40958445088237cc3ea87c327361994362858124ca342c746895127314e6e490891d1a163a344ae9399a6fe3b9c3aa892d26df4dbc5a74df3837a01fc03e840b0032007426080590256110422284ad0f4a37cc33286670d9a1b142d2937d129211744a04df391ae4e646f98660a733235c490891d0cc21b343628ba511ea35526c5cb991716362c5d04d5597322e2c6aa8ba0a72f3a349c85071a0e22e629cacb8710ce2e129c9c8f5172506f63ec81bca7231d649ad538f9c8e2d42959c38725654e361c38320a717216c3f1538996d21ac45c15371a6e22d7a9c3cb7b0d622d829c2cb650d622dfa9c1c73718494e065c88da9172d06f63ed81bc9d1b3a345c3872117094dfe5cf8b9b21a62e320dec7d303794df65d2937d11ea2e829becba511ea4d8e5ab936317014dee5b386b117014dae1628286a6b723d45c541bd924a007425684c10816016466b84f5037a16942dc935b0d8a4dac9bcc94912820fb44b4536ba6d22e949b387c726d6175c33e8b7926ef44645bd535b8816007466b935b26eb1f1c34f5373973602245c653718d622de20deccd7124a197c33386cd0d8a0ec41d287c712924da417980190f4a4dc40de821d03ae032447088ef069e03fa9b8d367174a0bcc9b881c303f623bc47053719dce0bcc0e4871726ca1d54705936f8cfa2de29b6c38506414dae5708b91171229a45b290db16fd4da65cf8ba1173636c45c65367969e2d4c5aa8db116ad4d965b38b5f16ca36c45b153638cfa175a9b0c9250cca0e944a4535f97ba24b459a935d8cfa2cea9abd35716054d6e260855109d2160a9acc36717814d5e5768b0115f62eb45e05355924a13043e792a712c54d4e1fb805c948f291c42f885b15ae289a9a8c35f06c60d648d34c0b91d2183a302c12102ae0ef22fbcc0b06690f8e09088ed11ca234c49283930b72198c35286c30d9e18142fb8013224641d49a883b912920f8c827535182a6055c07d43e3802627fc4f491a70262110c2238a7b0cfa18748008d2312621b941b1854107c54d36125934d00ba048464f825104a6233c49285b9250619a433388050d861b3c5ff80170026413c53d8d23145d4d36125825104a623a446789250b72016428f934d26964a0c41a855b17ca199c0938129002e2b2c8279147a28e28729a6c51f049624942dc86cd269a4b0c9a7c55b25054d3628f824b04a624942dc8c9f0d9a15fc09492c300f2155c255534b80ba147c7a9534985ce24943fd882f1dae4d1e8e99246a68b05ec0ba83bea6870a9c221534182ea02ac07347ff972a19d45b747fd8ffe23543fe4f6f92463dba91dc95f2475311e49085bf188d301e2e08c06a1eb07941bf8328952f255c87a8a96a67f15442ab8714a67b0afc21a8482a6770b2c3e08228a673100c42289429487) (q (ReplayFast.packedGroup 6 0x128424e85bf124a20049d88bd1076219a40bf8dc6837b06f427a84f30fb250c4250849b093a16fc53b8925095a1e9468593b30d1e50fc34f944114a610c400b86cd0b05294e5ff83f50d1e2494529543f8f4a50fca20cba526b74d9c9b2935b21de2e6486a8b9ca87f16fc3d1943ca4cb1f1c932543d91d21822a1dc8f728732c4c1b18afaa86f0bb48f5543584962002a19d34101fd342e0bf8d0aa05f40bc5af5337a3c64cdc29287fca3970b9c8e55431837a50be3e98cdea85b24949d8824b1dea2004a15c525110d50a603c8886a84f20041d88668a84b2c5c4048b18a8472ffc1fa9018a84319249418581110d507e5988e4b16050f8e2df89210036149c1f14d6592a23592a0ec69100b91e8e0bf88e90d9a01c400b82ab0f454e6ea0b939b1259506e5ac85a716d1506646982e905d63d22a0bce4b282b2c0472f8afea8270dbc190541196ae382c5b3540f82b2056c193540da58a43d253bc7d314ed4e7e172939ea817072403b540185b2313290cc36f2431371e2c0801694ef29dc49081bd280219247d1817f0aae337c8fd801d1b8e005aa00ca77124250040de54098f8e221aa03d1e901fd501650e8e55003d500e1e783c915e150062058cdf003616fc1f153ff96524fee6508b3ca7f34b1419153f5843a24b49b452ff85564bfa9eac6090c2223348f4866887c70f8c3344d0b80fa05dc5fd866894ef06f42ab84ad081613a42798cdf23f6006c2df84f507c64ecc48e868f0cd205fc53b93d50dae01fc220844512a2342a9eac8e50c1e23841a4835b12a2332a53bc17f17fe16fc53b80170882160436693d905924f5253bc17f0d1e2ffc3d2807f05560a7436b93f526ce0aac153817f00fe1b5c52d8e8d053a0a8c53b835b18de0a1c0e581e10eb22e2c9fbd2c915f529de0bf807f14ee1b5a9fad3d506b629de4768a770692183a9d9c1bd095a19ac3d293b327ea1f649b453f58cd624b43ec8ee6a7671f543e192659d1a11869bf821d12590f8e0a78177025506f6230892127661d7c9d89265037a1e949fa817f0af213d43dc84bf0f9e1f2c25d8079110e4fec9f5865507c54fd6230892127ea4eca8e5d1d3064d0f8e2bc803500f224848698f491106110c46983e300ba092c1f491caa76749942308921037a102c9d991f927ee4fe49fd8581002e1e9453d807927fa41d49f586c31c8e448a9fec7d50f86221a9fdc92125061ff446d83b10ccd4fe61558bd100ed4fde490865f0cc2236c1d88800a4cb118449092650ebe4ec40de87a527ee371c27a87cf02fe004c00b844527d616e486953f788c2248493293f58ebe4ec40de87a5188e13d427487cf27e627cc01a861127d527ce49085c113e6004a9f9c17700ea17043315265837a499423053a997164ea45d052659242102c9d98fa327e64dd432f8dc70b0247ec02d9264a7e7102c4908cb1002e199c26088db00b649a27d1c2ab1f4649929f8c3f507ee4fbe25f805ca7db249460392f50cbd15e6009857923f324942e091f8a7d728b453d90ef14fd4fa68d092c0a7cf2cc45cc8ba1173a4c5c58153b5a74a169c9da53e5926219f45a98c6516a94f8e5969399189a2caa316c62d0c114f8630c8a7aa7bf221451b53dd8d8a4f6e5d288f526c54ef65988b0305a60e6a9dac80916c511863e98460a7372cb44048b2ea6c30b4c1e1839aa5eb2fec24e8078a4330b9419251f1a4322bf2869c6cd11da005c0098f4888c70d7c2314d8b9736219c5ca4a2b870a0c8a230c1bd08164ecc23089251b1628ac9b091f121a6253c4a892f4a1a711842058a2b124a362c0de84ad2736434c1f68948a1a74d848f893b312d21b14869539b88c2102c515936123e224946c593b3037a25544a992f588864bd42df93bca5eb102c27a92f50b72170478852f5924a199c0948f1111da3d228f8c925128128ae6c58461037a1f6c5154d618026007a515c40b276612b43d287d91ac22494603865f0b7e28ac5164d619ac2434e00b801320ea28ae5158a1d1b62007a6c5c461124a102c0de82ab054e4f24333865f074a25246c54bb7976e2c6c1b08b44976f2eb45db4d8b89d212b43d284f50fb21f6c32dd36725ea4d9c869936521de427a231c8f71b15118620593b309e606f425684630cb64e6c222844108c232c49ba865f0d9a16049da91f127b31e949b387c727a54f5e1728d56a76b25549ea845912954e6e20593b30f4a1114220846119624dd432f87db1ac11186279840b0cce198446888df0b7e16e42e080351e2200dc27a846106b1196e48e865aa72f197c9bac5bf0b8201e232dc46309e613a4205939702ee196c65885830fb24dd2658c017002632c4260539788c6102c0de84ad0f4a19840bf844508824e5c27a87d50f864e6a9cbc17f119a235c25687a51ac2005c0098a7b1456287427a871b1e921f648694d618d9a1b145d288f516ae2e2c5cc8ba1243e2e02231d39708c64ed46b0845d12914f564aa88bea76b4e5c20581bd2792199c231807b06b64ed43e188e701624f464568948a76b01ec9cb840b037a4f2433384630cbe0d6c27a829d055601fc27984e9095a1e949da93670f8e4f449e9ce8d21a74d948778b8b1732434c5ce53d18d8623b44b4860f12964f3e0a691e8a76b22fc4a986d711da183c8f4814d1291118e2059397037a4f24333865f0fb24f3c3ed807b09ea) (ReplayFast.packedGroup 6 0x1a7ca6c8bd125320054519821b29d3084c1565351945a28a401b803500ee287403c8075003e4d445e054e78fb21f1c60c84e9081613cc2e085b911b609640de84ad0f4a533ca6a869f27b653645e89147253209340fc94dd84360ab2a51c07700f201d49ef4c1989ea30629f5cd3914994a069408b18a6ab2cfc2108b14a54f530c5aa529991be236ca6e4c1984b2249425f92a70f4a306425694a2983316e42e087a527d61f2c25f88df04b224940de92990d8a1b1c32b8c1900294a6627988df04b224940de870d0e164d5423a819d25315396123805ca9c7094c1df54e1967a203c5a05299a5320172a17c1fd2721196ea1784f50cb5537e19380f50641537600a81f92721196e3ed865aa9b719f45a9465b8f8e1f6432d52f5802a08149c8465ba9b61f4c12c892513ce13a40de92f523f212b43d294cf19ae1a7c9ed85b90cbe199c84c86cd228e07e432d54db8fb209640de92f529b21f4c49289e709d213cc8fc82e7095a1e94a678cd703ae1a7c5e8914729ae09340fc88db077e196c32f54d9824e1b1c33054d7a72207e48a35391a7220052a6ac92519ae01e4a69d28329a3522444352f585ce24942a5840b23a61d9c1db8e51239604a43d0824b048e4bd2a40ced116c13c6e03f8f1a8163197c33390991e4a3cf436b8019290202c2756c8d91d59533e03b807900ea451aa66d1191651532e105835484b31f6c12c54c980fa4f0a729c921291241cc72954c7a91a2d42a62d13116d1530e5cf867d16fd5236a468b949d5b237c33390991d59530646f9418a97f2c848778b22a97b2cd48778b36a97724c4a018aef1b222c7aa41d40329062bbaa5cc2eb14593b66498892d1db220245978ca1168552de2dc86c30cbd52d61aa80eb06b952ce03791e306a552c60558034a49b49345804c7f8b7231faa57c8d1119a4262a56cb33164e19f459054ab9656106c59f54a582fa5292a54cb110d622c32a53c421163d52960ba8660a94716e49ed48b5916a087c24050739242149483954a1848a527e15d8286a93b4abca05549ba55e0722a4cc035006e00426b5c9210a4a35aaa4bcb270d622c8aa4ac2e52825103e13e840ea9273d9c2415491829a3ab29e7c6c30b72198c9e78610a8af16e4490807d28ae1b3c33142598fa60962a47c9210a4a1b1432f540b9dea3e54a05888680572cd45a38b3b00562cdaa45c39902d2044aa43c39f07360a4c11e548387b22c7aa3acac724fe469aa04c4f509e61c329ecc8df1eee4f22932cfcb15a144c65ae867d169109663ec9265123a096446d840b27b201f403d913128121fe2a24d2ef03a14df69be8b0aa7b30964260805b00b2102c2e088db24ca337c48e91310ff22004a459268a26309642dc87d9095a4f626bac2d9163532c651b8d75156509669328cdf123a1f6412c807d21322fec28f894918de13d4279894112d21b1c8988c8484b309649328cdf123a1304205805909ea197c333945923d2250437e80fa84b3096493287d9196213d427494488147028c01a544999be247420594830cbd4df620a8b34996351d412cd26519be24740de944904b21b143618bfb0cce130465887c700b2016c09591e912822524058895711de101c1b6931484b3499466f9449123a1f640de84ad0f4a1f1c27a84e90982102c02c805b0cce04ac8f4801904b24df45d28e8d128202c44b488ef0022371c0f5877f27254df634f810523d23a3448e86cd289a50fc4a0894912d20f0423982ad03d6371c9b2877f1de22caa9b2cb13162e2c6c6d88b18a4cb12b49328921290e236c2e08cdf098213cc205805900b613d43fc880124d2522c9be86c726c9523633e8b7aa6fb16e42d287a526f9522e490812b255e160433254878fb2499466f89210f4a521c9d484f50982102c02c866728b247a447b835f01fd51b65a7946d16b152263fc82a51001521ea3a9264a28f004c8278acb002a451aa42c24528fe01daa41c92119be1304205805900b6199c84c91e91e7a006493488cf0c1e3c9436b94818ffa01fc12a547f83f20722a3ecb1916020d8c186528f8026413c5658015143a007c40c928ea8f707540e4545780f6221ca2b547980f6221a98fc2f1263d51de40c8f14a8eb1ccc600892119be1304205805b100242649579268a6cb1994386816d025540fe81f81ff06f20d52932c7d9095a1e949b2866b24c951ce0f08320a8e32c4c88c8b18a8df44645a15357976e4d5aa25cf1515f14d963e38e8d043a12b43d2946b28961b0c9b393650eaa43bc5c5544b89ea13cca25870d033e258aa36cb5522322d42a35c7a51aab4d9c9b48d551c8e4dde5bc937716fd51a65858e471621519e6f993daa8cb1b1c3628014a8c72c7c2108b06a8c30b64810545f879e0e7aa2ec73b255e3bd2a2dc73b04922002a2bc11b024a515c02e54598cbe514c3335457a04a01d2909cecb242551562138b0aa8a705e49e15449923a5122a28c19f233d513e7b38354a07f004c81f806f06b95136476860e99f723b467d4bad975a2edc576544b89ea13cc38554498816197aa23cb2908362cf2a22cb3308362d1aa21cb2d08362d02a1fc013025550c65a790ef16bd4ece9ff89311d6e3b626e3cdc710be216c5c74dc79722219c5cb4bd18d8a160a0dec7db037929de17688e711c106f6a1884bb0379294e151829d050d06f653b9431037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a21d3c72d050250b41d3906ea847508c4a0550387ea2ffaa80c43b08720052708c2f51c2153fe4f381e717fd53f68e983b8a9f7170451652838a4e12ac941857f29a553e666b82530392149477a82a9110d53de26884aaa9e716fca78c6630cbe048428d805ca9db130c71654e98cd6141432f54e38252301c89983b90cd250740ad854d0d452f665ec8078a9bb1c4427b870ea6630e049985075802641d2a6dc8df077d527e6f486a2a8f721dc1288ef49ec74ec47b1541d8d1a507297dc52510ea4a0a839c43120e5118647692fb08c1519e2908016a417016c9054461919e118430951fb9ca20ef415182568ecf25cc4e5465b85021042230c72f0e6200d212cc5bf002e049c33441c38f8e04ae3ed812a837b2d448778b6082571f4c20581c30aae13042df825902561a540de868f09d213d49ea865a837b1f4c20581c30aae13042df8259025624743348bff09e647ec27481bd07ea50d409387d90d3e160c00b82b90ecd04ae3ed87d3038619ac25687a502562484230412b8386155c3e984c10b7e09648ac8691081619a400d84f509e6519c8f4812b02da1c4c3ec8d5b12c511867468460a8d72d141ec8b02a8cf070c2ab87d323f6102c26085bf04b24564348805d286a3a3433584ad0f4a11863ec8460a823439ca09540b966232845a25409924a237c3289132a7ef4f345be53f59c2e0eda9b3caff1b222d021d3c925286a092c329852527ee44cc1d383baa38b203c59e4c11807200d4308464ba5560eea12cc7db04b1118e5938ca11675096623181c30c9609643ec868f095a1e9425d8a5ba6ce2f447238b7916fe36c45be4a29854a0a8452d475f87ea304232dc66b174a12b43d288f52821192e2318259038619ac25687d909764fd2323c8ed1d4d118e12c84a10386192425687a508c64dfc9e98ba50cd623d45c08b571dbe2d9a12cc1c3037a096432d85570c9a471432586470f4a13043af82f505e628a29fbc2f3048e0efa9e9c6cd0d9e005a804c8e720114f462c08884a6ff1b143638016a5472c4433e8b0aa4a3536c5be41c38fb6070a839c2c309013cf64908762916b234c1db4463924252220e1c1c3093a16fc25687a508c6197c466891d116a519a6aac71b173522d600d849d0b7e46dca044659901e3662231c1c3093a16fc00d865908c62474333909927a1118e0e184ad08c61f6425d88b50f8e2484a3548b58976248425686c326ce1f1c3d284ad12424f4a456c8cd11b248aa231c1c3093a16fc333865900363cf40a484a10ec642640de84ad0f4a12ec3ec846312c613d427987150f8e3552231c01b1e7a052445684ad0f4a118c4b088b488c71b1400b82bf08c611ea32cc1c30972196281fcaf108422bb25e8cb9917162e744038bd09beb43b46fa46598386249424e85bf0cce048432c92a3129119663e386589d6b12e402e4bd197323cd45c546f587d2090ca4f46598fb2070c24e84a1124a1d8c2df8667024242640de84ad0f4a2f4425c865900ba0f0475a82e7076e090c37a80169d6b4d9c9d48e8d043a1d549fb4bd18976070a453cb1b08422d123b3c24329d20a1a3b1c5bf213241cca4480168ebf1d7c47046599d1a4efc9bf41c38fb6070c3e38bd104b2249432d81bd0f4a229c32c87d90ece1d8c75a91f90cce01dc03c83ab110e1ff23b3c7c70ece1f640de82590386229c32c8925207e3ad44a491f9299d40fe0e18bd120e61f1c3ec81bd04b2229c32c865b0f4a494232cc92519ae19649644eb591ba249432c8eb49a070bcc6814767914e070c3e38bd10cb609640de87a50ebe1d9c83987cd28161d8e9b4854b124a4da432c92c920e60e9c1df824b04a201740ab8a29207e15e21d3c2f5074e01dc3b1540b924a502c928c92529a619641dc82f524a253c4516540b85e6094c7ac81c8a7bb055c05a5369924a199c97ac3ab10014b2617994e2a07f05f405a48a783861f1c5e88259124a06f42568c070cbe198c96194ed0a4a049c12588a70fb240fc1db82f3145a01dc947503f8496049c4928c0718260a04a05873b299d229e12c81c3124a2f44961824b0ebe3bd43b3865f0a4a1f1c81f8287114e0a7c443503f838609644928bd10cbe149433181272586092c3af8767180e1f1c60987cb2815070e3ec81c2843f4b245a741c38f8e1f4c12c94f317a2249432d81bd0f4a070c806909926d225243d281bd04b2196c3e387d329e62f440e18925201a426433393690d3e0bcc1d5821f119e4de436286c3002a23bc0fc94dd25e9087e12c892517a206f432d87c70fa653cc0e1900d0cce1e9484c9369075613d434f82f326f2006436286c3002a40fc0fc9341055a087c9d3536985e624942569369277e0f041db824d002a1bd636693dc83870bcc49287a529ee091c1db83f504fa0fa49d481c3119e51ec0fd935711ed070e9d481d50f4a23840e186f4a9ef249432f86630a96048402e54f5962e10845a054f397a2096432d81bd0f4a4fb480691f9145328b451494f191ee00d401b835f06c60d4c53954ef824e0efaa76cbd104b2249496183f5129153ae17a88e09e672e6457f8f33162d539e42d8894a85f0bcc39b942ea9b3081c00a535191a60bcca514bd18fb62f4260cc2d118992f463ec82590f8e306420585c111b653543e38c1904b22494a7384e9081613cc2e088df11a2196c0de935126f2) (ReplayFast.packedGroup 6 0x389a931c91d24c646b27f3c7a50d1e2474a5b840b0d1e2474a5b80531fce4d3481253d583c201729a6cdc70a0a390c5a0927f162d40965a1927f16313f9e1c285b90c461b0c798868f190a2474a5b851f21ce40943d08a2a837b06f43e98fe716f21f649d4928f8f4a47367238b4e9fcf1f4c3ec93a9037a37cc3d291cd22324f1a6f9cb7f0f4a35067238b54837b1f643e993a90f4a06f4a1887a5043e014ca1d421f8f4a3f9a0decd410fa61f649d4821f172a2e4440c8df30f4a06f26f9c7a51be62bf494788f69be7188c3618b9517221e941bf8df2a6271614449528f86c6014c58a4df3833e37cc49688930cd616143864df38c46067c08080dd10ae371c2dc86231e62067c08181010186031c94787391be54a3e49085b90146075c39d942b23d2327c3318acb290a50726a0c21f0fb21f4c9d487a51a8223dc9e28b9f10be1c643d28053163a0d8c582812b1d22337426181eb251d28560fc93128d17012450a868aa51f18c41bf819f020613ec06385850b36226402e82af2b19398651982209a83446438c821f0fb21f4c9d487a52b3e23d447b951b0c2a0d7c2dc86c3033e014c08181011632032c06e80d906c62c047988d41018e16e43618f312699350609595390ea21df45cb832d09863984a7b88cb09f6028c6a085c50b2a075c7bb928ea69b036406e80cb10ae371c7308d411be724842dc94f70a4e37cc9ea934d10054eb61b189089a83188c1bf819f1a82356c0818b1901b2028c73081d728562cbc9d69231193e07aca4d542b985a1494a6b51b584a6072210fc21f0fb21f4c9d491b5239b2e445c28b9516a2523472a51b5a36a2e245bc8e33169d46d63d2959f278e44647238b7e9fdb2d0c7f68b00843f1f643e993a90f4a087c361860b837a50c48e6959e843f1f643e9860b043e2e445c28b9515fa2f7c59f421f8c161f643e993a9236a1e9410f51b58c161f64acf87a50fa61f649d491cd275223dc603c0531759182e3ec89630fa64ea43d291b517222e145ca8e550cd606f4603860aa36b1f644b187d327521e94a7891b5171a2cf45948ca12b4619ac3058b5ea36b1f64acf87d327521e948da91cda1de56720a8c15102a60c8a8dac7d929e2258c8e6860b8c4616e4a6e870b09da182c30488cd236a198a798c8d31e6250628e6c7d30fb2258c31195a10e3247349d453d58b7213a420593d4a39b1e9447b835f283a19ac311812b00a6409476c8b4724fe2c72812c1e10b722484a7b94192ad6473400c873b28b64094a42942aa9e31f644b187d327521e94a7895a3180e2d7aad1d0ef169d301e2dc8623180e56841c291d4a9e31f4c3d287d92752258c47a959f0f4a185430c959d11ee16e41af95a123aa301e49281e103ae5074a788c07299d5686346859b0e15567e5aa911916b156765b2911916d13e6e1f684311f35566e04b80beab3325544a58485033233a2acbc82f2acd565617983bca03705fc80d4e0985460ee2332c65f1c121992ac9c5a71615564642283ff1295448e00b9122ab1f4aac21884809fff3ffc465558d86fe0784110558ba25e36baac2c4130836109c5a295851635526647683731bca2204a4c558987860d9c227558796460b4c57a558598de0dcc6a94de585de3792459c8ed1165434e1a590d2aa934aacaa4558383fe01baac0c3030bb5556e418955aaaff092c4908e112ae628b2abec92d1e2a52b2abdc73b25f655ec00a52ed9242007439c92ecaaf721dca2e5579964e392c57c557786c62be2abac5a50cc555ce0ea8249050d55c643b8014aadf0e2c0cf8484aadb1ce42938aa2aad73044a0c80c320b155a65958ca1167d54360908921283a54340a98710aacf147c66b55658a3e558e0ac805ca9c729ec33e8a2ea46b0bd4a7192350025558649093470a3e2002930d26100b9557e0908668a68f0b9c9a3805caabb248446d864f2869556e1f782c7049607841435551940e5542aabc9212aad55662dc892102520bd4a718c9f077e1b3c12880129ed71cec1798f6aaaaf335c681851f2555555617a94e29967108c659486f90de13243be5553887610e483a555197a616340c286e8a42f0e7490b839aa157092485554f78e72149ca7b4a4f91da293aaa7c2e723a65522aa6c083010a11529a9d5491f224d4aaa5d0e71291552649083b9076e0484aa05547a0722c42553c739154d551635a86b717a62fdc34183dd1261550e0298b08aa83092c02e553f806600c43c1553d92422ffc9614e778a3e157271dc3e11ced36963408da482571e942568e3b025532ce8fa8cb2aa7712cc4118754aa7338dc46f88d929d1179e2b585e70922132aa9bc559025535664af819f1ab154d61f6894aaa671684311870aaa6344bc3f5421f843e2beaa74ceb729d2308aa97c0cb06b10e561ca8c64aa5b134401c552b9656219c59655298a3e4e82a93d52703ce2ffc8375527850220cc39681df21ce147c934552597fe2522913d2270779548e3588b36aa431a1c3428d9a8c1716e436186230c15547e334814f2059547606b8034aa372d948778b54a7834f045b15519818e0ca2a8bc7230ef954563358e4caa272bcc1b18b0a8c8f16e43234e7d8b8239f2a88c3cf05a60e623b2c7650255543e9559302aa1b4b0c33088df0fe60ef2a85c5050fc554264b08484a6070bb498155078a5647e2a82c3af0a42)) (q (ReplayFast.packedGroup 6 0xdfc9fc54f1a74a36f458c534f8a3e4d3aa6ec2c508f5535e30a84faa94301642ad8664a90b0d7c1ac54598b825552a1fc72d25f550ae33e8b50a80f153433453cf9dae4bea847c3c91b320e64402908ea7672d6430c8b68a71f005400b8a1ca67b49445cd4de7a87e005c6f35313a76652b49b79251101e366459a921f16754a3e0ce8710a4db0e2c2415187a80624ba65fc113197e0ada3b1c7390a4e1d8a86fc6e52af1434e4698322954f16fc553508d96d2531459b8ca116453d9e06c8034957721843a8828d1129087e0b1818a837b276428840b18fa61f640de80b11716087c9478b78843f2e145c48abb167a087c4f1d28b15f527664f189d89be71c646f94f1f97ca1a5448e8e7797fa25126f9cc39147e1d526cacb6717a3169c7e24491a356168c2ba87f88257092c70840b18fb21e94248838b01622e4c5ce812b1732296e4038da929ce07ac1578c1d0441052e15081bf041904ae0588b930e32296c5818ae5155a06f42488abb170224743d2812b16ce052c402883917ca04c45ab85a71f8a2cc4090950f16361d5461c8a3f019a3b420a5cb670fb206f455d891d03862d5c2d38fc516624de41f6891d17fe0b14aae957f0e724a0a095c7d30fb206f42488abb071624742dc862b02961f6431585b901622e4c0de849115760e2c52d891d038604ac2dc94f70c562e741c5869317fe31bc1629573145a036407f8c27193e168c500d06709f502c60de8491016228020a5c83917ca1a540cc81030202052c64f8f1e94032aec5bd87a5271d04ae50083ed18de100428f866728b2501a058c1bd09222f44058812b15762e946eb412b95761e943158d951c8e217c0958b529b2b217c5be812b900e04aa058c7a51b2a1f4c3ec81bd09222aec48e8df307da31bc1ff840100961a4c28f81c30aba13b42c794d3119e236c058866723d2183a6f9c7d30fb206f42488abb071624746f98e7710722f940cc8dd7020604040a58ba5193e16e478fc5a30cce321420591869cef37cc50081bc9be706f42488abb0f4a2ffc41d82c52ae6070c78f87d9037a124455d8a5b0f4a16e4a7b8dd711ee39dca898e2b01be37cc8464e778b720e2c30e8a2f15f203641b1810124da551c6f9c19321a5301e094807897a31f640de84911be62aee1c5868f12ae067c3188d5b29ba437c36286c723da4cf48f1449194b61f4c3ec87a509222aec5568ae517262e745818b451732201c6038b811cee18543158b5726f62d9c5e885a7189a0b5c61c90ed147d39de3ec8abb173a12445cc88071726371c0954c078fb22aec5ce84911732201c5c98dc70c6204ae3d2812a9577296c3d2942b0fb2296c60387a51fda1e9455d928b166a2eb67238b3a95771e9457987819c8e2be2248ca5b037a1f643ee878117262e745818b4515760f045d6896909222ff473b44918e322c0c5568a6d1662106c16988cb19ba3a4424893bd0732027c0d5829112ee27144e781f521fe389273bc91d254a37663498940975b217c3d2868f0c622eb4402893b17ca066c9898714975b1a3c38c891d038639dc9528b5716620b4c4658e910b4e130c9e78b6695771f643c081bd123a2aec4b48bad17ca1a544a24bad837a24744a14abb8fb22e745c9885f0f4a18c455d880502552aee0de868f14011e0652d81bd0f4a2aec7b3878117ca054ca158a5b0f4a375c47b94850c2a388c5d647818fb2301c4b48dd90f0206f27b3ca5b0fb23d9a55dcdd9037a24743ec8abb180f296c3ec87a51ece50ac52d87a511ee301ca42d485251652f2a42caf31c7f43bc57a412b912616143d2871910be04ac71f4f678f4a3fb2756cbe51291376652d81bd0fb21e945ff868f1bb23ab413e8f671e5a08840f58cdd285723dc9a6cb3f06ce2bf2796cd4116fd3ab63ec81bd0d1e25a434a8f92857320ec2fe82b924f220042bd88869bb31f640de868f12d22ffc34a82811f2532a64f189ba94b7296c5c987d9173a217c0de891d0fa61e941c28ca907fa50aca50894917323bb46ec911706423ab42828e429bb320146ec4ca98fb20e1452d8b93173a217c38c81bd0f4a32a45cc88071e59376660e8b929953498c4b494192699296e0de87d30fb21e9452d94851d1a0ff4654837f123a52844a48eed1bb2445ca4a832106520bac75682e9066646ac205854f0946213c27d82c52b1a03cc10682a708f552861bf83fd0d262ffc0f082c52b1a4e7c19082e9041a0a9c150847d12720a1aa42c1bd2856296a79dc1211e764d1aa15c37f07fa2474a1589491c4e2f9417280c70332057408180f90c564d02a15d26307fa1a4c5ff893903c20b14ac694a1273e55cc1064a5b8f4a296c78f81bd14b61f4c3ec87a5070a50649a68e8d2856439ca9b90e70b360fcca0c86310d1e247427d94850aba201449d8e5b2b423d1c2df8ead28b24162a42c5170a36138aa15c68f123a25244028e5b1b8e5254190902505ce3ab42828e4327814d36347891d17ca070c9a68948a83318c41c280c70336040a9a6c91d0d1e46b4873893b1cef166c73b4e279c4e25227f3c2e707e6279c713ca2b018e2f9252dc1bd0fa61f647f381bd0fb225a493187d30f4a0e14315934d1c4e12b452d534da4c616e448e8eeb128225143678eed07e6439c0d08c1528b2040a713c62b070a16e43498bff21ce078419088dd05d60ba4a0c8bd909a2) (ReplayFast.packedGroup 6 0x2c242d382d9189a4edc5a05155ab9619646898d09208645549dbc72d070e473c31788d319054556ab591551b322014a1282d911961c5c86e53b58c660e2448c4d09ab96344c6848e3d91ce18cc71e5155a76a3662684d4571a26484c6849155148a2af45958a8527322c7c57793b7160d455631b940322aa2cfc5a18b3514922b0459b8b0915e2169c7a192df92621a1c34290c71e2a366c4d1899d2c014556a0189212426572c8aa88d108364b7a9dbd1931195455631991549a13484c9f192131a122cfc59a8b37279a2d02684d4571a264edcae586330722342448a53b796024edc57f4d09919a234420d8d08aad72d549db8b52a8af344c32c9043ab96410a9fdc63307222462821c9590c5e168448787130e16233c0cd941d185e2134735c27b1185344e32c95cb1a262ccc5ca8b5917062da430b85a720864e24a2285eb098e13249fd8b1d1cd6485a9fdc08b0cb139ae5748ab114e20b64735835f03ca3bbc793822b1162346a821cd1316b22da42d38b95168e2e0c5588a711666196439f8637160a0b4c9c494451f72232c33f804d0e461c949b080992085344e68995eca75f522457188009a27572c32c8d130c6a49461c49223922a423646788d3239d344e8468d13242f259c777508da95a52ea689c6592b9618d41c88eef122a233c46888cd11ce344c846882b2ad650fc3b684e303c6140445488b71dea2bac75f508da42652ec84693cd24a1344e5a695ef0cd6344a621c3891e4d19961c88f268cb3196433292170b72239491184c30c4a2e345ca95cb18863a445cf52178cca2d645b485a7172a2e3438c8b330cb2572c4658fc50c5e0b645828b1d070e44f647389149fbb18bc89e46658cb2572cae086250cca25747ee46658cb257049fd85b9275e57e452e8b8915aa2d3c59e83c9288e32846cc866b0d0e1a144028ee710122084623948f124219944c29457228a198c4e78289020a485aafcd3fb2bf257042dc865911ca189430680cb27f6572c71e911916862c646e58c631601372e16c8dcaab932574ae455c18cb25704b01c95d2b9657263178fdcab831964ae495c116be18bc2d38b8516522cf41e493fb17122b5452e95cb0c6e511c6cc8ca1103e20843438979130a26a44e7960127862c4ab00c2d91de2232c1cc9077036607cc91855c1a7f657049d755ff91ce0dc448855fd8e06485690a8502abf72334468865f0cc6102c9a0862f1db61c2428155c1a7f65704afccb911e3a2cfaae0c6590c5e572c9e1871927f65702afbc40b09f2128c2bb84e2abe3484c46555c9a7f651b2acfc4c30b0a13e29fdc6592b964fec89ec9590b421c2c89e9215a42a14029fdc62f0cb1284e8458a12a6fb2d3c6118b528cb30e4432c5377a6ee2e0a93dcbd116d1196632c95cb0c6a245446888cd23b245642814d25ab3e2d3a32cc39124f619645938b831a4a2cec1e4931312424df4ae58d20a6fb234447386632b9a2c4232cd3fb1a4a57b49be865916662d645c68b692b922c129becd2526fa57b65ca94c72ad14df6ae58c6726f94feeae58c66a6fb349431b8659166629c45588ae916b22e345b49389168e511438c86170b4e232c7d5804d0bd60b6416f82e121da032c26384c9163a328c622897512e60a9c4d48981088241dc1e2815f073a08bc4c646599a4a49ecae5937d295a19f432c89210c6a245446888e71a27198c0828d12a6fb349444595f127f6291455e95ed1645344e33e92a3166a4df416c8d129a4b0e3469255f58b4e1d1a692d5cb12b6349293dd27b11ca572c8aa862924f5302616788c918120c8a93dc63524f54f0e4738e3ca4f70e44777895b2416572c48a88d1119a456493d913d09fe165c45b84e3045600740f4527b919a2344905927b21a60564351854d24de19a49e1816d020157cea5d8b32abe357bc59053fba7f63284af58b36abdf2d646508b34abdb436c59455eb94922b0486d55e9abce57a435155e78ab6579aaf4c15b02aa1212af3c5531185579661380f8abc70fec0ac90d2abc324c45ac55df95f6201c57f55dd923a40646ec90e69fa318d47e855db900e539aaecc7191b79575e48e894d26722ffc95855d5972a20245a895d39a462deaae8d1e300264e9aae7c1cd139957360828ef0ab971f6c05855c98e322f42ae3c2a70419571642f8b9e9b73217c5c44245946609142fe8db8a8f301f4a3c55c38ab62152369c7310da5358600a8d60ab4300d462246659242016402d851f0d1a568433255c1a23253c2adfcb6516aa2a6c5bf538f80264e3aa66d4cd165d56f63198fd0ab7706dc01b465996b22cd45908b530cb22d3aa2ad455164156e64338b52ab6f09ec1408480ab6b18645aa4dd9908e3762937c65f24de19a2ad9c1e3050d516e5ff864f1076516aad8c0cd066d56be8108b66ab5b21240ee8770ab5715ec29555a983ca4862ad3cb4106ca2c5aad2d06f190a0a040a6c14d00b927362278451051605844e655a395f61c6457e539b97fe24f481ec1e129293426169939b207a3422abfd02d0fda1a44abf55a1a83a496432f557f82361982abcc723096d55ae623920b2a3d557613a8bf0aa3f149c623951f25d93d063908f40954714945515555967a49fc589554782e205ec0805539a7fe48264968931241220641e48b4293b3276415a5145802600548a28a1caa6f0dfc0eb8328a7f3))) (q (q (ReplayFast.packedGroup 6 0x5434ac888331a121dac25f81e317fe4e82ac8cb8120c22e82ac6c0ad2aff2d5c6ca8b3099df16746775575817619fc2ec556b8326120aa93c81d039e30e2a86c0ad05ef2cc417c82f6a38f43248e34f3b92423cea8c9c925232550461729410a6a30bd49a8532382fe4c8a965c91f2595497e3e5925ea4e31f2c93854f3924a53caa1ac92528b11e8e26f87a2a58f16a49635255911650d279ec5271e7937c64758df0a35b246c8d6523585e249526bbc95326723b949584a9792ae2a5c6bb8c6e8bef0cdc06780cd0bed14fe043853e9e773cec02e5193825248d28c0c03123253bde8c08ef69f370afc7cd54f780ae5432a69c92129a54de648f9378a047079481150638992418a446d1811119532e38095fc95771e9c55d4e279236389a8abc02522ad4d4646e9350a3f70b9c8fd53cb82ea4f2a8a3c017228d1e264768788a64701ec99152cb85ce4b2a886c617221944b6173912c83df1c940f75145802e4512a48c6c72afd517e490952697b34dd45ec4f6392463d8a12cc92504b11e8e39a87a2a7e705fc9f9462d91ca18b29c8c2f327214c864759320a69724849a552c392464b0a92cc92124b1483e336920e9e63237c7984aa392422a8a095c9230255516e48d945aa87f0b14ac654358eea371a79ec7391e7950a64919434a7b323aca6553d78b7e53da9a3c925268d118646d84608ebf247c3af531785a6517a2bcc5791c0d0f8e1f18c46a5670ba49594ab792362ada5edc8e917b5181649286049be31cdc6f852df8f5223ea929c73124a54a164769284a4eb247493a5279923649e292ac8ed24a9313e4748c4ea2ef11a48bb4a6792ae299a7cec20b1f393dbe39d8f6ea5932554ac852638e6256b26ecc91d1bb122b621a88ac9c2324947084d65923a3592681c9231a0546ee49192c8976f0be45db51b991b64f628b5c36b27ad2f0e4758bc28a4701fc29149e7923e279a86bc53722d543064ab90d687530ea4a4850bf82da46e2696c49d1a59411e14291baa0570e2c1154fbda18212da775c083010a115a684c833208d0bde31b82f690c31acc32cc1850dcd07be43081ef0efd0cfe43082950efd0bde5d28a6d155a2e4c5ab8b8116ce2c0c5a2937b0b4e0b4c1e1841b11963b443918725277a43b483b906b1f81076e415943e8377024ca4340adab96196477581db191a572c32c92df1a123bac0ed85b911ca3bac48e86290c1a245493791ab015a102c81540ad91ca1cb441990bf1e0e02b419f81bb05ed3bae4a7868f1dd623448a741db9a124b7c32c891d2b963ef493182b9071218d49f1891517fe24f449c88cf11a6434c19080c304ea076c5f88ef500ee50a27dec6591a124b7cae582448573247439688332a4e1db2122c3910c6a245446788d1048a20cc3b5876d097e078c5ff95a4848b0e4431a891511ce233c7778fbd123a4f8c349869517fe24f449c82b92ae61244122850308162002684d5cb1a120e446334d09ab963424858c8e721613a2e20d93609a13572c98b83891d16572c32c92df1dde253c98b83891a1224749f1c635122a234432f91ab2bed4c5e909931727c54fde30b93f69e53069479453179dde19644a892df1e86484c98b8d092ad62344332556b923a3214082934107360f044a48c9d02923b6aa2bcfc515e151563908fc4a82f24ec7d290e69a13196477795cb17fe24f4a0b8d08a84b07841678320a82f0e2431a891511a651caa01c5770a0132364728c8c9a1334249dbc8e72b9642c61be8d209a1319645ff8eef12724b7cae590b10722078c684876ca1630e44633931716562c845948b2315de42c4583531787223a3490988cb1d1a53c498b85a716c235b45b18a5b16bd4c5e5a88b53169e1e9c52d4ecd929a247480c883d12823b345ff52df8cb249ee4a68eee9d9b09f414088c309e23b32928c91d1bb220f469849f39346044a32cc39113e6391432c52339d3e07941158227057e08328e8c2391b5d432e2a7876aa11b397c5b1439590120e52684c8cf1e4d27ceae586591a1227cc1c18e8aa0870794a4a4dcd8b66373274fc1df23a11dee3bd833c9d17423479349f38cb2022c68496032426342432c873f1d162ccc5ca8a7115622ba45ac8b8316d22c1458e85a70c2e4e2493d8c4d071a1c947dc8b9b0cd601342f580cb019e03347ae86351db60a249d3819313e53a2e32c873f2b963a2c821872d1d3e2c84593920516453a7e74f86590e7e3a2c821872d2b96432c5a8920516f5432e32c873f1d16410c39689212b9618dc86585a7240a29645688b1116fe2be48aac427079e4b7a865c637149a2b145a68af316162d54a2a83cf2bc219ac3418f1521963bc44d1899d020a55d4b00511b8c6a48ca821d21327c63a7c88d8a6115422d44a63904316f5446e88d8af316aa4c5c5a9511b8b4e313499e9416a087446c57e4ed989e2230a74fd4c51c962bd2745d5cb1a12344e31a8e8a9a131964ae58d131a1218cc9284d099a122da468995cb1c7a2d1c5998b0507860b4c5ac85a7172a2ac458e841506c256c44658ec723322402684cd132b96342476c88e706e23a7a76cc6591a26342482195cb22aa2cac5908b2327322c1c9db8b1f165e217c8fa8a85157a291476c8b2d0d0a20246328c4d0e421f941ed82dd05b626146cd89cf12da44bc2638cc4a2ab572c32c8d131a12455459f8b35166e) (ReplayFast.packedGroup 6 0x2cdc5b48b5f25ca3664ace8805101e25645b18c7d90ee5172236c0ad0eca1b14363846d0e2e231c38c87210e461c947468b3d171a2b5452e8a9d124232846cc841b0cd61a1434388050ec6422c4c0804912e628940478827143a222c17481d7293911b63b285a708da31f4473862f1905359e44c881b0b15352ea378b3c98fb53c46de8b1d22322c4a236c765015a1b14363895908da1f54aff446d8b4e36f458491a708da2c723b2caab015a1b1c362917f166a2d64692846d9b3220146a5436b815a1b143638a3d156a2bf45798af1210a0a2420d836b118e1c8439295a315fe359c2368b0516020f246508d9910421a143438d9b133a430a1b5caf506d62bcc2d38dbd01162bb21b5c0ad15e6169c36386c5210a2bf457d836b160a253c9ae436b95e2366488c88051a962c02117c2f71b2a2d5c5b38b9316062e04058822f0e2e1c643908b8b17321d949028ba0845f36545b38b9316ae169c5988ba505ee2c0c117906326f602c45c08dc527360ff476894b905ca0dac63e54b9972617ac2638ae514da2c6c16c8427181a0cd41af9232a7372d5c2d38ba11b7a19f458d836b230137165b38b570b4e2e945c98b8b1b7a2c6c172836b27362e8448e8a8307fa45ac5d58321016e072c61c8dc50bb14e6e5b38b8115ca29b47e1d11921b50ae60f287d30ede3a7c8e784bb297108be6ca8b8105ee2c0c5988b9316ae2d14058822f0e321c847e18b8b17320ae45d0422f96062d9c5a280b126f62e4c5ab85a7174a418c20d85eb098e55fc5c08ed121da18dc7e18ba1045e57744b4883d2bba24749cd81e5282e2522117c4c716ae169c5568ae514da2e2c7d588cb05c20b7c4b689731b36269c1e29077073a097c1178453030a3d72abfc41b16ae169c5c98ae514da2c6c16c85f706be54a474a8b8aaa53079474f94468ecb20cca2f82b90eca1dc2a23c22b044e0a6c10650a78e5a429a9d0c21d1a454d764658fd12425499e17291cea303232c70b8c08a1f3265405e50bd9b324d744964d95abde02b2693c8e721790bde31b82f927421a9402a8b5716ce29b45728b931662169c16982f70d8e1b1483a80b11a4e365438c872117162e645338ba1079e43e45ce915516360afc1a5837303fe032c11185ed0396507c2e88310a1f3257c161882b10ee22ea765ce431b861442693c05527420bdc0588b3116ae2d9c2d38b931f8a1c6439087230e4a2e2c5cc89211a4e1a3c419876312823d1c37c8e3d8df61402693cb4508360f0c1698aad15ca29b45d08d991942151c343908b2a190bde02a8b3117262d5c9d08d270e2e1c643908b8b17320bdc78d959110662a0c6b594d3284254a2693c0552afd0bde02a82f694270de498a4055a74257dc36386c500aa231c5098b2b24ce1c6439087230e4a58045948b2d1ace2ccc5908abd148a2a1458f846d1a4e2cba6b3c9210d1e253c41989409a4f0f645ee91f51b22431c2a3950c942758045098aab929e3bba509c8c70d8a1b1c36d863714262aac5308ad915962cfc5ca8289295632846cc86850d0e422ca888985139e06ca555c6370db6284c363862f15563bbc37e8d2701160e448f64d278e4a1c8c38c88c705f22e34a238ad5153a29745c48d67079e38ec84595c0955718bc390871712b21f5448c8aab043220144158b9b1b322d0210cc62f12b21f5448c85a1118608643b64aab86be1c644638b8d167a2b5452e8aab180746046db446d9056352a02ad5f9274257dc36286c708da4e649338055273218bc87c8ecb1195015617c8055123a1a3c4a78941128a0a142038153100a253c17c862f220a1c54597858510be232c909889311ce300a02acb3305f20154a6687cf119638f49094055963e2ccc02a8d4a88db57dcafe891d0d1e253c4a089452c0631bc2aa862f0e2a11b46935603929e24743478941128a0a1417c840702a6055c88d51058c5e4412afed5f72bfa58063ed95c8abfb0b4c36d863714262f445648a5115222cdc5b48ca108360f0c3428687119616b42d585cb21160e641888981034e25ca6a5c9590faa16846a5545d85825172509c2d3166a2b145268b590786328420d8d990a8e284aab5c95b071a0b2cab555f996c22d442d38fc5165545f61c7863522f955ae76a86d702fe55aa8bfc013002e45faafbd3a12bdf18d43ed8f9f0dae05f40b98edaabdb172c18652518c6a33ce4738cf2a2ff005453d4fd386c2389418681cd1fa53b364a687c91d9a45fc928558d8fa22462a7dc5550b4551763eb88baa74302b4ae58b93274253ecac68d59173a2cc431b871917161c845338ba117322d9c5ab945d100a3c52a2ed5ed0c6e169c5728a6d22aa2c6c623819f06e618c438681031ab6165406d80a323c651741779252abdb5694a0e55b1923a2a5aad2c2c503c640aaa7dd3a1015a2e4cae582f92b621a3cac687190e422e2c5cc8d0920de311c77195a503b253eaaf0c631032a1c3aad8c0ad1726563438c87250e462cc45d08b4516ae56c45ce90c923ea2e745d083c305a62ab45728a6d1b32207ca8655b1815a2e4cac6872117321c645c587250e462e845988b4507860b4c5ab8aad15ca29b4ad88ca10d0a1a1ca8655c18d0a5432ad8c82b2b964e840ed825d25da138cad6c631226d54366cd898112da26e405c81d306214e860568b5716622e4cae5958d0e2e1c643908b8b1732)) (q (ReplayFast.packedGroup 6 0x40ec53b896d13d63ef253bc4c7091a1df23b3c5b318ba29dc57c8b011d9a2c1490384ad0ecd29de62e85b30b4e29dc52c8ad116fe3b345c18c03187b022c5884c0385a20d846018e3094ef169c30b8cab14ee3b3457093850bd61324263808b0bee2c6253bc6171956169c8cb8ae9271217ac04584c9098e17dc58e47678fa2199431a8eef119e259c28188af0ed516ce478822f18ba2d4453b885f11e208bc62e8b5114ee2cd47e890b111e208bc5a687cf11161d9c2d98805111e57bc12286651bf2233c468866b0eda1dac0ec93ec8ecf2bcc122808b27462c2c168842106c2232c2f283368b6723c4117888b15e62a345268393048a022c9d18b5316161f94168842106c236dc61e88cb052206ac8cc85b30ece08ea858cc5d11e208bc5a88a771fa2222c59a8b5115e62b14526824501164e8c585886f0efa131c2fb4fd18f9e2cd45a6888b15e62d644b383d917ba4f94402872d0eda072c7128fd11615376680c8dd9254933d630a91f294ef2bcc59a8b551d9a2d641ec87c9124a33d442b95b90e5a20ac0ed947b0eda1fe43fd917f0396371471285c114ee2c2a67acb4d16aa3b345ac8d910d0219ac7c68bdd0f921cfc4928cf5216220141ec826f102e38945a98b0b0e5a1d8c47390a10eda076453d50b1958a29344788bf714361eca67acb551d9a2d646c886811f1a2f741ec8ac5149a1cfc1c9863719ea09bc712808b161533d64c28049139e288c50188270e4236a4630886f225e131c6d74c5d91e208bc67a8c5d15fa2bd45798af915f62c042d386170d6217ac26384c9147a2ad47688cdd019607ac6068e0115d93176a2e8c5d167a2de49b88b5f0c2e169c56a8a5d170a17ac3ed84c9098e17dc8588b1298bb317459b8b3f19ea2d0ca2e8b3b0c2e1ac42d385eb098e1324478822f158229247688cdd019630340f58e011611317667a8c5d227a436a92ac51f2ace495290ac7db11e208bc49283910c6a48549f15255a3f229fa89ecb6116ca33740f588f1045e24943ed83912bde089c11493e304f62ffa62ed45d18ba44f28b3c1850dd544f65bd87db0d62185c2d38ed10bd6032c26183910c6a3fd400d93a698bb517462e87db0e32169c46582d121622c4262ed45d227a33d486d824518b9380647382ed1c01317692a87a718ba0214aed8adc98bb185c38c87a70efa131c2d3957518ba438c8b3513d99ea51745bf9385227a2e42122c7db2bde091289ec61715c229a42d385eb0992131c3ed85f7072218d489e8b18a8bb33d45a48b51169e2d543d38719166a2b1452687db1d2221bc26385f721622c2a2fbc2d108420d842fb539b85622252916c9251282540c4a150db99ea436c8e1cafd15f648b458250db99ea4ddc86d8b69172a2d645a38a7115622ba48e18b8c9b2718d46c952238a4e09628e1cb9f0b4e185c9c4913f0bd6131c8b3c7a70e32447446595271f56470a86dd37728da19f486d8d911679436e33e9167223251c4ace4fd3a416570a67ac8f1045e249467a894d235e1a4c34a92a519d2250a67ac88b21b6557ca4e8cf51fa64e6c2d3807f00fa222c478822f24462dec59d87191c622c4447382ed1b2219ac2bc945d26bf249429288751d5630b403c52238cfa51c48b3cd91167d3f4e67a88f1045e24945a88b35169e1c64a378fd30a4a21d447382ed185a3aac03c916723f133d644590db11e208bc9af86d702fa05fc67a94e3172a2e3438c9222a1b30bd47cc913321b202d2a71d49d111655c49cd94e30b4e1c64a388e3119ea2c42ab8cb51169e1c647e98cf591ce33d27e9cb3507b22d345468a4d161636541688e310d0616c42d98fd2a6bf222c9af90db956a28f457e8af515e62be457d90db16094d7e9af955f971a2e5438c837d24454d7e9af949da98a364459b535fa6be4e6c478822f293a538e59f94b9a98e3642a4ec5a71116249438c947116760f647188b1111ce0bb46e08b7d1d5636443358e0729c6094ca8083bf1ed6049cab85471a32e57aa9afc8f1045e24945a88b35169e1c64a37947111ce0bb4755935f1b2220143358e0729c655ec129843b29dd3aae39c8eaaa8e32c2c6ca82d10cd64d7c7038c4711962014a7185a52af60bcc7094d218faa34821bec37d1a4f18d4693545da8ba0f648cb8dc116f951be59a8c2116a55176af58b3aa76b2494292955f279d4e6e59e936f1b21488e5b48b59163a0b4481050c3a09e004c565917f002e005489192e5143a27a44ff90da9c27249403d81270cc619a42a6828f24161a8c1de815923263714295801d04ad3716293825300e9365659a8d9116b131f6ace8b5e86d751c458e40adac0202b4363836b15de31f46e287cf0c5e0e249da86fd23d931f65958b2918fa2474aeb868f129e2504597894521ce15642aa8d9498fb2cac59994cd08db1f543b2436b86d631f42364dc591ce0dc47494c7d871218cc3e892228ecb25649da446d86d611b45a88b61167e169c3b28b950d1e253c70991ad162a3a346de4765970a02b436386c5159636644028819101e2e445c7895918f911b61b5876508da2474aeb868f129e25044a291ad100a439c74685590aaa371c7098dc515222cdc5af8b6516c62c343d382d9189a539c61c8f450566455a709c94f2b7937162d38dc529e1341e4688d069b8b232c16c8b131b2b3a443178e1288db02b436286c708da) (ReplayFast.packedGroup 6 0x56fc5cf490385ba25ca1d1d217074602844788fe7045d0e8e90b812b0d5e0e8c39e88f1045e02841f982e7271a07845ff95ef29e50e8e478822f01420fcc09582e7124a0e8c2e081291c224ae48fd912d04ea250c48183208747028409586af11e208bc1f982e7124a4e340f08bff1d9a47ec4f385590a9e049c2aa83a30cbe3d3c78843a38cae4852095c8f1045e028409583a30fe30b9c492873b04a641349a48875002a049c1de959723a50e8e7fc88db119e028409595d70d5e23c411782e7124a556c757812907463c6c12886690a3e4d1a1d1c8f1045e028417386af0256575c7fc88cf07463abc3eb8739124a1fc422180130af2553ca2c8cdf0b263d1c27e47f191e208bc05082e70d5e04acaeb8ff9119e3abc09488db21610e8e39c88cf2bae23c411782e71a0e0e8c21c92dc8747401494b83870e720b9c00985790a4a1fc49c69329208e028c3fe83a319451fc68028013124a04a446d85250cd215cc94b87d7070e1ce417390091c220c8c3f880a3117a083c6225009a00a004c49281290a4a19a42b98579252e1f5c173831f208e02d499b88bd0746083c8045005887603846514d079116341a7fcc8f1045e0284095904d124a0b9c7fc90050b8204a48588129124a110c00985790772411c97d50b18186035405a500591e208bc050812b209a24941738ff92bae1abc4459005182d413643b82512691401629380a1025623c4117900500fa57bc12c5005802e110c9e780592a9d305e03b8079182d3abe44589251d56341e9af8077182f01d486143ef870e1f6c166412b91e208bc05083ef119e236c39c873b0256259c95d412b85ce0fcc60b812b1f2200dc03b8075006a3aba60bcbff13ce20e479d43ef8d5e23c411780a105ce305c1298fe712ce4014a7c88f1045e0b9c492938d07de0fc48238bf91e4a18d468392c2a00b028435781d7182d3f9e1f992b2982f23c411780a105ce3f9c8028c172719394e9a7805c982f24948e983ef0a3e394ca6785c10252305c3348d6b29a54016478822f05ce24941c381e11ca6533c2e08129182e55848028d6b0dae534c7cc851f23a5305e42a95c3182d401609485c105ce249496194350cd20e8c28f92609ca7149c2df8e5310aa570c2ac8c4721323d3e7a786d69ca716fc2938e5325065224a1091589fcf0b9c1f9938d124a07845ff8fe69ff3239c8508eab006e56827e8c05900ae21427dec72d05ce077c8da4ecda3a6249402e812123f534ee41f8f028d5f34ec478822f01421abc41f87c91e06233c6214d3b91e208bc050837105ce259c1c38763119e3c82656c72d0ec51abe1c486ae98bb1cb449288350a3e5224a698e5328423624334812929a91d8e3e88387239d1abe17391d323aa0c8c0f380c700b916ce41a934686e30b9c49295dd07e607b41b8844d127253fc9c6444d87e624944f38c9d108e21240909347151e44b4126844302fe01f4764437183da0fcc173892506e21f4474f832129fe3274090912c83db2494396883329fe1dc40e1876c8143028457a8b3703da53141d3cd9116d107b60508c5d16922bd459b8b6115222b2452888f1045e0e4c76683a703da10841688361089a2d8c3909029233a4074892919903e607c44b989cb130208ec80b444d924a1cb4419844d284624f45ff824b285250b4262c65307751136492883320de1d8c92a92a483db028462e808b1619028662e85b301422bf459f88f1045e07b41d3844c83db2dec0f6844da9722e520f6c9251d9a2e4469d86b1227e185c56c8aa114c2169c21082d106c2107c89283370bd644348cc80cd130211340f682b112e632b42448ede889b2b6453089810bd62a847798f87098a1abc3728973195a11348d04d3b81162c5267ad03b1f7230ec16a8fc6995b19ac227845507821b8c656894881433174478822f01420e9c67a8857124a217c8028867209a2dfc5be882b03b61db4a3d87f90ff6448c13a81271b8a4d2c2e082f51c263e640be93dc99eb23c41178c5d01420e9c2d98cf5168e1cfc4338ff916821cb49024cf58b6631740508cf50cfa185c2d3919723e2417439687c91a7533d6478822f18ba02841d38857124a57146c5872d1056076ca3d87f90ff6413c6e285c105ea57bc70943a79d9a371c419872d124a1f3c684876b097612fc1d392a52a4929de89982568ecf10741588454848b022c58e40a18b66317405082448ccb1c847188b08848b2cec30b85a70d623b442f584c30f9e032c59d86170cca18d4766910f095a00aa050c5b30b4e31743b3888b01422be430b86b11da217ac06584c30f9e1992050c767111616cc2d38c5d11e208bc0508245098e1c8c3c388cb03d60b4458888e71c0233d476140a18b66169c30b876701421e944458c5d0d623b442f580cb098619961c886351db6443c2809115097e01f42d14571a21e140c2b885d59b02168a050c5b30ece222c62e80a1022a09165688a590b4e022c58882d1180617dc5c19063048a4fda08ac4c72a2d028662e808b18ba16cc3b3888b11e208bc90b83910fa20e4c05082450c6a3b4458b80cb1b523b6c88a81eb00f60b32050c5a70c2e438c65595750e7e18dc168841f1f7a19ac33d80a10bb602dc1c886652bde18d44689433190902867a285a714ee175425b8fc713d6033405089a302293ef67a285a70c2e438c655873f0bae)))) (q (q (q (ReplayFast.packedGroup 6 0x1a34961421987224e9a056c24500ab0284478821900aa02b210cc0a12c020862384c92519fd0866050862f0e1225643ea85a1121e239c10c8fdd0d8e05c43894219814218bc38487d512b2243c46988cf0b423b2c4ac892504322104426941d024244140a983b89fbb46249af84429d973f7436291e69b5f2e445cb8a9f8e421f92384c0a10c5e33cca108a9f05ce02843178c83119e1d8c3ed83871232253ca368cf31b5e1c243ed862f070e24644a782e71906233c3b1884b043a24949df892d078219ac9c68e512566078409494cf1d9a12e42cd851b0ab91c2638480a09b5f0b9c3178c83119e1d8c3ed83871232253c930863716d22e545388ab1171a2e7c2d395c50e321e9c3848b9b18c2131c26488cb1b5e3b2a384c7db0c5e0e1c48c894f19062344aa793e50d1a523c3844a9f81422a7c9db9420a84724947048e1105e601da94cc07b00fe4f240ec9298a84318bc1c89547088601fc3844a9f953e01ec03f93b701421c2631787db27f60e448f3870923d92a7e9db8a9f014218bc3ed93fb0722532c48a82cd2bf65194106541583b24e429fbc72f0e6201e29f2c6c724a933fe17a8cfe953f022c3e78925014218bc9fd8391129e2a7c03d91ed0dfa50d407393a6953f0b3410681d91eb22a7c11553e391a6233c1288efaa38b3e04a7a842123894f765b18b3715ea2d7c6108b68a79f24949a494db0cc54d9e03d807f124a0a947ca83bf076e0894090865aa6bf0a74460534f90561cb4a3d53499c0e093412194f300ed0aee15d958ea67b1cb4125902d10010e8e4a783a2a5074a0c3b5854f00b94cdeac98b0c98fb31f45b052fba83a4b0a6a5cd4b167d4a0e3b782830ed549861b58b14a4ab488c0939435237601d2911c07b00fa488a923c94f0d1e37b491692a50aaa485e319870aa42b11bc7044a65ab722d424c5ca65154a2b744c5521194ba2a7456a898aa3fb156c42851f3807200d43094f23871a256c79151af841a08a28c8c441296544f6160912d83fe08a2802c67d2009449e39891fc9c1338241de50e3924a1ce429393d310ee464286dc94d245a46bc34a8ce8a187203c57f50b181ca478a850c931125e4cf4407936ea11b0b04114504d85a20f641b088cb2bda24c2802d367243e401459e500983d2511a802c92d1b224d9c4078afa9ff32c746c88aec9fcf140427f85510b453e0e19b8e63294d3d3e2e3830c9e431f441c395289e3f2cd44848af29d5f01bc1664e5b86f63c826b6c6692422198a6b2c4ff09423fd26a2c2ed0872449a050c2450141349e4a4855d2549344eaef8b0092130d844844d0796262c5c4038b1898bb1a545ff8c9d1f5929fe14f8228898b037c6a243a39e3e48b21bbc035006e0d62122c391190d04ae2629428814304ac5ae80a106ee2a0c5b4824516be2d241d1921f16c50e8e09580a106ee23c41178a8312b60b2c3eb838d2ad657a47038c4714fe1cec62e88d112210dde095824516be2d840508c3d2b390dc625e876a848b04ac0508d6516925314478822f048a35945b48b65211a35945b483770e5a0bcc17a8a7f1c9a0dc21bbc3a30e5a2d74492954906ee10cc21892e50a4a4dd469188051ad6509a62bc95b18ad3176541895b124a0b2c3eb838d2ad657a49da92c30cc620c4093947b00de3afa095c12b22fa0282095c12b014230f64a88eee825704ac050838f0fb623c411789250c6a57bc48a921511a24762095c0a1025623c46ae822e982f14949ba8666825704ac122c0a10f92344a095c12b01423594478822f182e09140c74c17972257545c7424581423594095824515f22df461e89838b4e3062122c6170b4e1cfc3588cab21c6091433e93e5282a37dc1808fb8848b169c5828b9b189a0b44122457185a23ee21d1c3a30ae104ae478822f13060bcc095498391e208bc050812b06ef1cb4492825303b20e8c1bb94f88ae31cb441a851f18ba4dd4a69412b91e208bc050812b071a1f446b2872d124a18d479395ef0ae22344a2391d90ed214047c191348d5f0e3c79343a3906a559a1bbd02d2556491a1b8c527124a0ecc79287f882571cb449288e7085e0bb41bb8eab214232bc1aa80351eb2555c1f5902c81430e8c5ae8b4902562d8c0508b690d5e487c5af40a187462d840958b630e4223c411780a105ce575c1f9837116ca2d7c6b688071cb64e32340c8cb0bae12c47b843a38d5e02841d195d702563a34478822f05ce260c5a88a4d158a2d3459a8b4f2b722d4c5ac880f1d6e1a04341892f14be4df41e08981271a3d940e58c550eb5260e35780a10746575c0958983170a2e3c5ca94c71d6d260e05083a32bae04ac69385a7070e1abc4458e8d11e208bc1c986371306296454c8ad116762de45be8b111706219c4078c4d05ba0b6c496892f23ea297c3f1866b0d0a0f044c0850523f24acc4b98487182d260e2d38e8d0c2e3abc4c18d070c2e169c538938915622e6c58e8d8b20c631347d585eb0fc6131c2888daf9ee227f24c1c6171d5e169c74689831a0e185c2d38b4714e24e245748ab11736313440988110bd643b42638f711301349e05083a3070e349a4c1ceaf13062df44078b8293073abc2d38e8d05f2341c2d38b4714e24e245748b9b1b16418c626881310223b442f590ed0136131c4c08d9b130627e40d88dae9d5f169c7468b79171a341e33e91809947) (ReplayFast.packedGroup 6 0x2494056831b00fe300446d87350e6e1ccc03c81291c0e19a42a68f8f24164566351825702b638427c7c31b124a300446d80ad0e6e1cd403c81290cd215dc2bd8e070a9a1ccc03f807d04b24a947088f8f12fe110c3e18fdd84061e72600c31b015a30043e180ad1fa7238c0fe843c9be314946f84ec58e364e2a6f8c87d185932c62bd85771be1304e12383bc98030c6c05688e318021f148824c0184b20c6c9ba80ad11c6304c60089250cbe19a490581210252017403c9159097a13742554c01924a02b447185251fba30042928fd30cbd304e9ba8925075e4ae4a82807886372494056831b1d8a236c3998cb1182604a4543d407150d3b1605687c304b20c6c05688e31a7e10cc4b380ad11c63b127fccb09163a4a8c7fc4e13924a02b451d8e12a2e31f0c0564f078b7e17045594c85824e488c03a85c1190934fe7f18071183e1e6a642c0ad124a28ec47186630cd20a3c2a685270d462acc0ac82f5076738248c9431b815a1f0c056831b0e561ccc39b8735190a304a18dc0ad0f860964056831b124a0bcc9c183b31d92238c69f879a9d930aac4424d3f815a09640fe831a946f216c72143b385e62494939945b04a625241de812117c90c6e47183af0f8a0c6a1d7c5c105ea4ae218dc92511c62acc2df92b9146e0ebc34a86690766128c9f242598636436ca1a80ad0f7a238c3af8d3f04b1393e43c8ac299334e242f58b688ebf1cd439b872b15ae28bc53d8a57243e287212cc0ad0f7a238c12c895b1931096686d80ad0f7a2494471825905e635f497a801510e6049c89983b90ebe01640ad8ec88ebf10441c48d2084b3436ca1a80ad0f7a2494471875f156616fc51b862d09460964334887b02421e6c351829b0ab6154c45e4ab3806e00e43cf4a37924a197c33181271fc6128c01c475fa86a249492a8d9510e63b5c51b8ab302424f2463c462da1b6482c05687bd124a238c3cf8799006e21ec7ca85bf04ae049c51d828f07750c6e49280ad0636393ca1a8cb111c618b43af8f07237245640fe87c30879456665880ad11c64dd4a51915917af13745eb4f0780fe482c47187b7087a3c1c8fe876d0ed606dc2ab8257293d3c1e471887d1ed63f6426e8ab2996302b446d87350e6e1cac8b8475f8c5a02b43af8cb10f860bcc056892511c64bd444282a5077e19449c14cb18ebe02b418d8e4f286a238ca5187c311c6317626993e494770b9c612475f8c5a02b418d8e4f11c61d7c7e987c31b291d7e727892511c61edc6ca8835205a55240908de911be1fcc334462d924a02b44718e07182618b43af917b2946135c51d4c13815a236c39a87370e661f14609462d8636381c05688e318ba237c2df862d29461f0c9f292f50f2a221414f838d045118b662e831b0c5a381c0569255261616fc05688e3279200e455993fd196131767038925015a238c32f8663024e31749ef8f0726a24e0ca514f0789464eda62ec31b1c0e02b44718c4725860fa4681803700722acc03b93fd0f3d18b64a8804e8637249405688e318ba47642dc862d1e0e50d47e9915926920c6c600938ca72f0bcc9c1538da71a0bcc612538da416528c98784ab0a9a1a8c6f48a2904ad3c1e05691d90c5a16e478384e10c5250f2783c6930b72238c7838733150e4d22783c69311c604ac7838a8705e64c3c3e293e48c5b24942dc8e0711c618b49a4c7350e6e47ca316c8e311c20bcc987862ca3b32494056831b23b2237439a873700f204a4a2c8e0722662ffa8ecc31b18ba249405684d723b250d451d937522b22f628ecd1d9015a0c6c471807d0f864414492869517fe0684a04938d0cd24d0476d4fb9969e2d7c5bc937114ba2a747dc8afaa3b30c6c05684d7124a381c8bd8a3b00f146e6600812b1fa545ee03f807d0b7e519c32f475f9c0e21f46238f6b00f10c6e62e8925015a1d7ca1a831b11b61cd439b9171a2b2476401c917086371d7ca1a8c5d124a02b4471831b1fa61f0c6ca93e509a64d44a5188e125ea19448bd88849b2b50d492a8a6f002e005401c8cb08cb73654579431b8ebe50d44b38925015a238c9cb87c312224f9426993512946238497a888523724f3c9a48121076e0c6c32d53e58f3e1e641548884a76f238c3e282010f3d4e5ea1a80ad11c6495462387c3196200e4985cf6b10fe0052658d30b19614d4e5aa885b16a54bd6492879b040e06fca7792908ebf317405687c50ebe236c39a87370e66304c642c69319be168c543803909f9304e4928e070cbe4fb401c91ab09f91d7e05687c5124a238c6098bff28122384095935109a61d7c3cf820104b104ae34992a517fe1a544928be5049604aa609c0ad0f8a238c7038c13190a16fca5181fd0f36221414f8e88a1971c6c8104c85924a238432f8c8521964d42609c9251826237c9a988390a3e252497a866098272494470953d182620ec4a4538d86f610fa3afcbff0946194c3cc875f11094d7e5a78b5f26e242ca1d9cbe50765432e25181271fc71e7c7ca879898bb31744b380ad11c63f8a553c4d309762a9a62ec0ad0f6e1cac49288e3219610f4882872b18ba07f49cb51058af615dc3cc50cb815a1edc471872b124a317488290cb024e04849ef8c9d25321dac89393eca20b20cc83793f10ed5432e3308ec90a96432a7eec66902520ebc9fb88e09d131f6c7444ecb92b21f5c9fd4cff80b6)) (q (ReplayFast.packedGroup 6 0x1d7e100924a8def134c27c465b84021e7232bc18708a117d639a80788af344d47f344dd9d5e3e5453f445d85d630921a0c87f23510c7647190ae863721fc401428f807200dc03b8ab30f3a1ccc4424217871233c2095c925015a096409587350e6e1ccc10b812702fe0eba10bc0ad06361ef410b8c570682085c18d90db015a1ef40958259051e1b3418e801308724c8218ec7370e6a4b6c517803714f601dc53c8a57188a465c842428f8dae15f42c08fdc842f02b418d88e31e460d0418d90db015a1ef409587330e6e1cd446e88db04b22494471875f0252137403f887b1e36382410b828f0f3a01c432d428f8c0617d405a831d1229085e10b828f2a0d0d060568c7f063702b43e18341015a04ac39987370e6a237412c892511c60c6c3668657007217d49748129121e485448a431b8dee0d04056812b0e661cdc39a88dd04b224944718f1b1e2204a42bc8a77071a3e848b6845d24160c6a37bc0ad0f8657241a0c0ad0f860d0226ec44314ed0d06056825909ba1bdc2be83408def02b409587330e6e1cd446e8259124a195c03f858100f204a453b8fdd0885195e32b80711d921e7232bc65725221e7403b865b85421c2232bd3d1054a1c2403b44dd815a238c12c812b0dee137436287330e6e1cd446e89250c5e243c48a894f0a021e3401c9291025247e4704852b070e085a1d7c07b00ea0bd453b43a39afa00521a0c4d90dad04ae0568c9504b2249405688e302561ef486d824d068200741798d7d002a1b1c367812702fe3e641df91bb078206e40df879f09860e8c2d283af214224bc316c80520290ebe6008c98874724940568a3b051e085c6f14341815a238c12c812b0f7a093486d89251e0e28ec1a08873200e20c49a581210746342c2698ab287532c3499b85ea874734fc56b9290868302b449288e302561ef47838a3b21b609641a0807b0d8e049c6858ab30746128c84c920b051e095c78543a3924a02b412c812b0682049c0bf932321b6238c3de8f071476342c363824d0f321e7c316885703d6199c282900d113e3fe41d1937d214240149dd8b3b15f230845be43a3960a3a845a3434191c61ef41268d3f06822acc00986ef0e110d0647187bd049a006c00b8a8710f6291c4ac86f7118109362be85810f3104ae12c8925015a238c1a0812b05e64e0c32b824d00f605fc8dd88850f864bd2095c0ad11c6196c1d78259025616fc2dc94a307463c42095c0ad11c6196c1d7834104b20ea4093817f00ea04ac3e18c5c825724940958cb698bb196c1a083a9015a238c1d78c5d00e92f5e5b293a50bd50ea6056892504b2238c1d792b922e2238c5598a871fc6253c34784a31bda0ea4333465b8682096449280ad11c62f5c46f86570cb6093403d817f077e46ec0df8885229109364718015049a0efc3e18d3e97af249405693970cb702b43e1865a950f1b5c9878fe28cb7196c1a08259015a238c5438bd70dae3f8c69f9559261d2f5e32d8bd704b1342e0be817f21b12f5e36795ee950f196c1a08259015a238c9f28a8700f63c6c3778d3f0e124c3a543c0ad124a0d0412c88e327be049c0bf84d326a229de53b83be8cb702b41a0825911c61b1c7f18d3f150e196c56bc92510fe094440187090a4e00e2543c6c726fe004c5594a47853e0a6c3cd46f78dee1bec48746ef85420a943cd465b84b202b436388e306824f7c69f8fe30402495c1528709150d137637786f3121d0d0605688e304b216042be8dac8637095c7084259815a238c12c831b0f7a25648a7431b84b202b467f80ad06361ccc3958259248e1cdc39a88db124a238c1a0865b15ae007c52b8a1d148e53a21a0c259248e02b418d87370e6a236c492807d00fe01e409494591c0e19a4221857b0aee1f0c471879d06822444380891486370964056831b09ba1ef44ac88790b32230445c827f283a485a26ec0ad0f8613740568fd306351376056892506364dd412c8d0b248e238c26e87b71096070c5eb935111c1137612c80ad124a0c6c9ba88e3220a19a4094807909ba1e642ba862f0a0135563ad83031195342e4928df10a4a21f45519375283a197a18dc259015a0c6c63fc9590f7a31fa418c24b10621fea18dc259015a0c6c67fc95d001d31fe471914e863702b43e180ad11c6096463f831b0c5e2454923838705e607f492b8885053e3b249b34c7f815a1f0c18d80ad11c63c1c9f2865b150f134c01c431b815a1f0c0568259248e0c6c54380ad11c631fa557c4e50e192a1e92a930a863702b43e18259248e02b44718f0719fe4bec18d89251a7e50d46ca8ab3106e149c00b887f155d0c6e05688e31e0e249491194eb00e9096649280ad0636436c12c88db0e6e1ccc3af81291c0e196c334920b00fe145c8ac465b924a04a45438e0684b302b418d87bd11c6196c6be825900fa393a642c7951179096612c831b015a238c3de8c7f9a7e301e0b8817b1db530066008b58842f016410b4c019706185c5b4465b815a0c6c3de892511c63c1c32d8879220a1e6433484dd180d196e18d90db04b202b447187bd1a7e10cc0bd81271802249451d8e131a1619a433182cf05ea19ac03a84a30f321e7c63f865b113e321430a8218990b4f747dc85a711961d1c6aa489f8f7a238c6b4876b0422227c4884c01a1b602b43de8c0126ea4ed2600c0ad11c634fc2198c848637) (ReplayFast.packedGroup 6 0x483659b8b35158e45d4100835f1a522eba8bfc73f0eea10841b288f922fe18649728b2304020b64661920d27762bd28bfc3650e7e1dd48bf8b2104020b64661920d15e64eee0f28385044d4d5e8cd87a50e5625a4aee8baf11f22e9436688e909b24f928cdc7751c6a1be65368aad16ae2e6458d88a7168a2cc49ab89690dfa1be436186c50d8e2d9c83a82892532466a9dbc72b0f760e149db91cea337169c16c8dbd20521ca48cd53b791a63f8a8cdcdb723360cda9abcb1b05b22d14453873f203257741e08b0307322edc18581a5224938d671a95dd12d21bf437c86c30d8e23dc94cc35f23d948b659b85078c322cd2226c5cd123a0e4c6ec89690dfa1be437d86f30d861b14363844d245a4a645368aad15ca2d5c5cc8b1b114e2d145b390751606216c2d38289176e0b44465833520521ca48cc901d1212107c066897712de25cc4e78bd3130244bc40585070fcd4a663d28baf25322c2c9a8d17516194a669a89175166e4b9494c8af4a6a32cd48bf8af32533108494c89090a06032c80680fb184e199a916c7751c6a29b45568b5717322c6c4538b4516ce41d458185a705122edc16888cb066a40a43948909233703348cd4f0b938a07da71acbaf11ed17362e6888d973a2d545a18b1906ca40048ba87a396fe1b0c5b245cda76e173436186c50d8e32a43d1888d1e151e8e2e686c319521b6c3d18e3516ae2e6458d8b3116ce1c6ca304e35a7821c6c403885b21aa539c47b8bb70eae1f8c3f2889304ce14dc4dec1a70ac2162c0e889bd141932a65c58b3d16262d3c5af836522e922363d287ad16ae2e6458d8b6720ea1c6c403885b0b4e080446582d10fca2c0c11683851f7e343a3d1cca90b9a1b0c3d18a6d155a2d5c5cc8b1b168a2d9c38d880721aa169ca73919d119612c4159888c8f47173436193c10e36201c47b835f175e1d5c17383f31c6917363d185cd1e162e2c5bc8b3d16262d3c799c36520013c2e3ba87ad14da2ab45ab8b991636229c598871b100e216c16c8dbd0b4a169c5b387e5046e08e482489c103ee0cf46fac0cb212117362e68ca9aaaa2e2a2e6c6a50b9a0be470986370e36201c6548a6d15ca2e045ab8b1b168a2cc442d90d529ce36f476282b3112612cc25885c50ac237d2654c8070e3618dc42d90d529ce1d5c47a87e30fca224c13391b90a6e122c11c856103a232a428845cd9c2617349a84e1396a62df47238b988b9b3c2c5a28b03166243541e185cc8f4725a448e8775245a1e8c4a283c107e63ccc9ab8e1317314d5e9ab8b8b16f22d3ca1c9000a6af1eb438d8a6d155a2d5c58d8b4516064d5c1688db7233a40a48d0829523353cce4b4894507824eec2e6cf330b9a4d46a1d8b8a8b9b1c6c7858b5716362c0c1688bb7119617341864f0b975e2f023d1c91d0c9a2ffc8238279077a3c2c1dd935108861e8c78d53bba6ca4eec86a8b8b24fe2cf29ddcb9924fe2d029dbcba1163a2d1c56b927ea72f079c3b6538d8b2a140a6b0c0171ac144d68f1806f22694e2e0899486a7071eec86e537d902a205c4c05373a2ea4d9e5e28b60a693162c449516f903e45ba992cb530c322d8a91ec9cb13fa562a446c88d05b648f2697c8cb1a5e0cd24edc58b056a276c506532385ee2c0a936c19324d93f6e7ed80bc9083210445e531596b22d5472a8b4e9e3f3c7c5854eb981ba3ae2939c38504453c8e5978b29166652b472a4aa38a4a233c4688aa310063c8c00c8254a3ef044c0d3839ea38f4324a9091c6a2db40ac0db820c97b32e948a485a722da2f6485794c3262a24b42eb880524e52f665d2916d17b247dc990ce33171d2f665ec8b7ca2db45b45ca5315963233dc580530b975623d297dcb0d06c62bd297acb1119ee2be2974cb1906c62c02889c36322e941964c08d9b12e641940669112879725b44b98d9b134e08cc1e592b982260e7a94dcb7b1bae2de2939c4ad24af07943b950af9d1a42ba923c27504ad487e0f2936c97b32dec3908bd8a42f0acc40688949a170b9468552158406492a685c0db1a15442e019802f22162a42832c98912da0334832520d8786368c8ecc1a507312f665ae8b2728c22c422fac5f517b124fe8de861d16f62c4459d893f16f146f65a88b35161624fc5a751b99642187459351a983c20c9a8bdcfef15f945c62689276a2db2eec5cf515986ca2cf28a7cb7b0f562dfa7d8cc2f03c60172359c6b31f6145265a88bbb16a90f168d59324872f0f14227825f072d44d66369084a1b72cbc7198b2aa1b30d7c98a50afa9e22cba802cb270c2e2c8a7fccdbd16353f4e3e3865a9bcf1204078847c824b04946f34fb99bae2bea757ceaf0cd13e863df80b09f1f0de489e4f2380fa14949064f11976e2ebc5814f078fa64a6a757c577094635b2752c38b0201393e0ef91bc9c271eb45c34df1973e2c041e78b2e984330845954c3198aa30c486b45438a8614f43724ded89a612aa6f1cb010f5a2bea6d6c7350e6e01da6cac46f08ea47b2612cc25162935f614c88bc9a170dbc1ab4c99858e07841154c958e6207743b64c7f993a01744a482810ed93176163822b050622f262bc385239d30965de8b3e98432bf41e78b94881f11fc2078482824b04946b64ad7973e1eb45c64211858a11ec1088286950f4dcc5cf4a7fa8962c9a51dc54f129124560c98ea4913f2e645c5880f1741))) (q (q (ReplayFast.packedGroup 6 0x6dc0f28dad258a0fec6a0859d1c3a00d439e8bcf1dae4a5c45e4d4183ae079431580ed0c6a350401a8e43097238d43054e4383ae350401a862b01da0e2c1fe8d5722d6237c073817b122a086c18b93329c6b1f642ce831709f935060f2862b01da18c431a838b05d6035c6ab860b0fb2167418b81d703ca13f425684b90ab200d41758d571a820b2c45e822905520832708cf750cda2dda6ecc62b2682075c0f081e50c6a03b407786310c2a0e2c962805d1af236b40ae82cb17560f146ec84fd095a130400d80e700fa05ec443847f12c24d6c5478939259d376631586310b4601f46ec80e705d64fe26ecc2e527f136b66bc822908f60d341064d7980fe01ec15f822900e211ea6a4c38b0206140427f81990aa22746962932700b90c5e1c5831701b2135426880dd006a35248f14317820e0e2c18b8229205606dc4e88cf91d52035c0ff91e3099e17e267cc20d00fe01ec67c49d185d60b94106807b01cd0c5e26180cb07160b2c15f831708e611e419490f52a6e446c08181cb1756274430a863111be236417582e505ce3c1401c84a3099e49bc4438fa71eae32a670992d117f22d5c7068b6697f302248574317820e0e2c6fd89d105d60b94174944701ce0c5c0bd819308fd2746165838b1aae315c305cbab0c0f182c9d445f9806a039c1fcc1d703f6089a083c38b119e234446990d3064a4fe40eb810704520afc23984711dde03e4081862b07f217e48f188ef01ae00d426793328bf318ac06d88ee87f30e2c8698107045211c4081862b0c6203e42398eef057e0b2c469832503ae0f9c1e093f91aae233c8e788cd11a20fe48f180d513a200d21fcc4d70b1e0f143ce84fd0b0212b493793db26c62b5c1a8cf751261041e1c588d3064a075c86983e727f2355c46788d1041e041c88d80f902060d4431885f904021e4c3cb933319522f3c222806f0906163c4b084fd0ab23e12083c38b11a60c9410781d70396434c1fd83f907ce4fe46ab88cf239e067c0c984751dde181c07f862b020e2fe40ff88ee97f32bac46688cf00de163c6bc84fd0afe2fe47b993a926ee51b49d08a869af312b42ac88c31a832eac9ed41078716234c9fc832503ae083c0cf819321a611d430380ff0c560fec6ab88cf239e3bbc1fc83e715d60f0446688eb04021e4c3cb806f17f23dcc1e2858f043a160c368892f020d181e077860704021e5c037858f0a01181e1a8820d00fe0aa47b98fe70c0e33e6271801b01cd17e61c5911b01f2040c2fc835111dd32a61c580352b7603e42388228979f03545d6c19301f1276646b88d513a3134c999496b91b2235476082031f6522363958e808f47072c9d787170eb11c2676c876a8df3253c4a189410beb1a5c873453591c6492a0e0c1c111b2234c46f88dd087a1e6c43f87ed21320052226c72d205a1dc40f381df24d2153402e43a9aaba4bb20dec72b1f6905960b28163066d041e08383a917322c6c5d08b8b0e3624740de86c30d1e255c5b38cf916ae169c7188b02837b2e645ce885b17161a94615822d1c86201c38d8b1b155a29b42238637170206f43ba8b57233a11343d285350d9e1b344748d7920ea3f8c1448fd31b5a3b243848b3105b236f41198239205241244b989d513fa0ad444b85870b12144229acb5714da2d9c5d285a72166232c16d8e1a889b216c6158e43100e1c6c44990d50eae161c25890d7034e3ea20decb9d10b62e2c6158e43100e2eac5c994e72022224c55d8e9104be0ad42c3848f03790ea608384470c6e11345cd8b9f171a2b5c1d4444d820e17d42268bab1e5a2eac29a8bab088e18dc1d48b5326422df22fac91d020e1b0c347895719f217d458c8b5516ca444c58045f5820e2474347895719f21b0c2fa8b4f16be50e48ba45f5888e18dc3d683a927811136083844d16322dfc5aa861d1a821e942fa86cf0d9a358415f820111f20d7c11445f597122e5c38d8b55123a3c6c9d28b651b7a2cbc1f6911316020b9c1bf8f991a1a1b5c4b581e103ae38445ff8ecd0bea15644f3444d889a1e943d68b1316f22d3c30e88f928720ff437c86cd09b218ac7f346f986be2d3c5bc861d170e297454e86a51e362d7c9af93d11c1e169c88684c3019a0cbc46590290e2e1ca43cc8fc721d6434a226c44d0a6b47345bc444d888e18dc70983a990b6435438d880729ce1d5c7218c2b1126099c2b090d705162762083c3a90162041c2268b99174214d436186c50c62479c37d8dd92bba4c8a29acb45114e2c6c5568a6d0c6e25a45c08dd9203257745ab8b310782484c5818ef107322edc80f830d061610640498113034e40a47e0444d875214d45c88b4316320d945e78b550c32113229ac107075214d458e8b47172a0d945e245359c6a1eac58a8b3f06ca14d436185cd96c245d45a84535a29e40045a84107875218dc5d585cd14da2ab45728b9916362e745a28b8b172621644038c610ea2539c76281f30566159c2478c2b112614d42888a0313a225ec024912f020e0f1c77845cd87522eac8128bab0b9a1b0c65491bd178223d4877922d06ca2c322e6cbab28d22eac8de927f17590ea61d4888c889b40043d143a987522e8458e8b4706ca11343618b6922ea2d62226c365170640045ac43a98b9a1dd422686f923361e949ab86c30d8a1b1c352920d22fe2c2c58691750c322ebc1d484c3276d) (ReplayFast.packedGroup 6 0x133c00b82bf07fa379c4a88ba51f4e134c25384a3098640ac9b682210f4a1f4c46c81eb05520a844018e1327024b447208e2d1725035e1c580ab01fe030c67c85ff06660ff46ad861101aa01740f0943f26da2374162939f20561f1c10682a10fb20a1c10682a9054201fc93c94fb1b9240ac3d287d30fb6510206ac4b909fe13ec3ec858f235653ec2a98e1081570e2c05580d501ae1f6c05880e701b233e41a783fd0bfe00d426885bb14a63cc493b8d570642233c07481e10436017423d84b906a214b427d4a538156035406b87db0162039c67c834f01b217fc01a84d107fa037406f84f323c61b5415f89572add13ce03f8573041a13eca1f8eb489d3156c34e434f869e13a41a8c0e701ba036406a80d70fb602c40558cf9025a037c1c584f314a60afc1538221287e075c02e80350972147426883510955294e8f1844509aa0f9c1738923077a092c129805d006a12e461f44f381ba037c06c838b0b7600d40eb8a15222e1112274c34f0156035c3ed80d501ce1f4c06e80d90fb21e941c5884b14a600d465481d709e613a42058a1523c651b49d4869f0b061b243054a53815633e407380df01aa035c3ed80b1003a13442dd83510a5a13ec25c92c500ba0784a1f8a53041933e61c580c71d3914b627984ab0a9215bc296435181ce16ec26880dd01aa035c3ed80b10156233c46e84a122e213ec2b98071287e1b542cd9330869f035c3ed80d501ce1f4c06e80d901621f643d280ab07160d3c65484d10b7613ec67c859b0b1e15248f184ab057e1ce410e8e3508f60f041a88ec49e0b2e745c98bf517313b169e38ba09c6b237438b87a501d24ca419181cb07821d5c1a88b8c99f302ac1c58cf9020606644e84cf98716031c07480ec9953530401a81d7142a478c26a84fb0b1e4b14190434f81ce037406f80d901aa02ac1c5834f01d2066465491e313a212e401a81d7142932a603f8ca9003a12e4106943f00b932a6a60928c869f039c06b87d309d21f6c06a80dd0fb21e94055838b0206031c07684b90146075c50a91e328da4ea41a7860b9c8e4dda1a7c6c90c15039e1c580ab01ae039c65480c701d20d3c3ed87d90fa61e9406a8606869f0ff42ff94950146078410d805d08f612e41a792f9099e30fa654c0e701aa035c3ed80b10fb21f4c3d280ab01960e2c081916b033e33e2073c0d501ae1f6c05887d90fa61e9405580cb071632a48f680e7033e03a41758d5719f132a606b87db0fa61f643d280d501560e2c03e817b0326040c05b80c701da016c65484e909da138c2518e351d8a3b943034ec59d8a2e9433595cb1db3320c2ec4ec5974a45245ab4e3582f603b40be87a50e1a52942ae83170f4a0ff45f2847b1d1a086c9b682cf17c6320c4654ca982f603b43ed87d90fa61e940658ca9014612e427d859b0aa615542a494a519f20ff4708c94911aa235c2554cf9974a33e2654c17b01da05f43ed87d30fb200743058ca899f3264c47a8cf89a93320c70885d899f32dd466aca6316cd32a63d285ff062d320e2d485a716b5264e5bf8b8316f23dd472a460b8b3613ec66f870c8bff075c17485f987fa4db218bd46d26ee391c9d440d781aa02ac1c580d700fa037406d9233062e0074822431781560e2c06b81930206031c05b80dd01aa036c919807d23ce05d40bd80a3062e511c27f831903c20c7c66a84a300ba264c2cd85530aaa17e446683b9275e2524746926128da4ddc63e86170b4e37dc6de94ac8bf3035c055838b0326040c05180d5018e0c5c27f84a300fa03748f380db288e078402e8553294a05ec18f85550b36264c2618319039648cc0658c8317562e9430593791f4e389c65440d781aa02ac1c58e35020e35246a08c830bfe478c26a84cf0bf2006417580d71aae083411482cb0c1517fe0558d49020e03541c582bf205608a40eb81ff19f2036426885ff0c0647ca71ac0d501560e2c06180c701d236b4051831709fe133c26891e301ce0afc8964dad803a075c74f8d47002a17e426a8ff4862f028c25c92c500ba0b146d640d581560e2c3e3932f1d9a03548f184d71a92140427f80c3014615d425d8d6519b6336407340d58f8e0e2c99780ab01aa05ec0c980750206134c063850109fe1544076d2c529ba0172055c38b0c2a18d431880ed062e1f1c9978e431db201f476283c107fa4b140558e349db30e2c18b87c71d9a03b408380ef0c5618c431a91e309ae3b649628f050652083c3cf88dd27f13c1696287c71d9a478c26b8e431b0a039c00d82eb1aae130424284fd0b2e258276cc3170f8e02ac7544ecd84020afc1144e3581aa01d496d84d3266613f42df859d1c693b1607683170f8e041c1c5932f01de0ca46bc91e301aa05ec03a92db08f6134c107879e9d53135c740c58f09f902ae07683171c861f1c083838b265e03bc3188635097215642ab803505d62f3c06b80af0156355c191840b0f8e18541e083e71d0208a41008445090625849788f849d030b2c15f8e3523c6198433388d50499390ea0684bf1ce938d61a88b8d173e39045d04dd9972a2e346eb8ba0862f0e2c0768d410c5618d471a831706520ff43054d41ab521f4c9194317871618d4076862b1c6a390c0f28d410c164b146ab916b05d6039c0bd891504360c5c6ec4e4391ba4ca46ab81e50c1538d607780ed07160b2c3ec8ebf2056)) (q (ReplayFast.packedGroup 6 0x7ac0e581e503c2075c02e845b22d6355c8ad852d11ba237c175807705520a8478d9333098649e41a88bab1f4e289c96888051cda384a513cfa7175625242a688032702384c70292d088b732a481581e100ba075c1c5822901ce0ff406a80c301e656ec6bc8a3909e50c5e1fe863109e213ac8d585530aaa252446a88d722b612ac0618332820f0ff465480d50c620e2c16587d9150633a4acc91a50aa61a72073c0d50c6a18c430a838b01ce02dc6a0810705d6289c18b82cb1d7e116c19143178716039c05b8d4101aa18d45d58631062d041e1c580e7016e350406a86350c6218540838a278f4a1f6405888f5144d2f665ac8b6916ee19b469b4a2793262e745ba8ba11716206479b410781560e2c07380b701f2064c65489d11a82035431a83e30396075c083822905960afc5d584f314ae289c50e8079228a30e2279c4b909e6005a083c0ab0716039c05b80f9032632a44e880370972041c03884f3899e3a02083c03701aa18d431880ab0716039c05b80f9020e0f8c107845b195227446a0862b0c2a320423e852d12c20aa478d80d70b3a22f425284a3100a156c8db8dd91eea24b222dc0e7016e0f8c107810701560e2c07c8ca913a2350406a86350c2a116c23a8c810a5a0aa47b98d6487c702ac1c580f9065211c481540e781aa18ac31886350c2a0e2c27984c301ce35041f18b6716c2294e6eb8b5e87c70f8c5ab8ba1145f37845c043e387c61dbe5a78dd716a10f8e6ce929a81cf035427984eb09ce13bc31586310c6a18541c580c301e628bc2c7876f03ae0c7c01c84cf002e28e411482cb01ce25849d48c7d08fe05fc219843707c62f6251cc20f17c608323b7c6350c6228e4815458f83ca3a7c3b78e1d007113ce654838b187e13cc67c80c30b1e1f4c529458f81aa33e407980c3195230fc279807f0c5618c431a86150716163c51c82290a5a40ac0db831f01ae25846e84cf9995230fc279807f01aa18ac31886350c2a02ac1c58d4101f2163c51c81070a5a3204172845b064532a6055838b018e066407c4c3f81560e2c61f87d324660b9421b8eb3239d30fe055838b032603e403d80d50c5618c431a86150b1e28e4815852d063e2f8e21b891494730b2c5d583168a5b0e2c8b6822889e7035431586310c6a1854055838b09e6030c0098d4113a20afc1a5852d0b1f1f6405880e68a5b004c36b822900e23e54150852d0b3a22f42ac84fc8a5b039c1e29435275231f45ec892129421ff2279c38b09e6035431a852d0b1e02c406b8a2f00de34a48a34a2f81560e2c07c82bf1af20c7c815458f81aa18ac31886350c2a163c3e987d901cd163e1c584f301aa18ac31886350c2a02ac06b80e703ca48cc815834b292a1164a5940d78716326406b805c8a5b0e2c27980d50c5618c431a861501e635044e8852d01ce1f6406b452d8c6218ac36b86350162035c8a383c5299e4f2425c8eb1236d035e1c582cb0b3a3afc27e84b9006d0356055838b01fe356c67c8ea5016e030c0c980d501ae163c2798a390a5a30fc51780a101622f8a61fc52d0b1e02ac752819307161f1c9db8ecd002e3fd2517ca2f17c7479c27f8fe70aa2326402e4a2f8fa61f643ed8a2e8a5b02ac1c580ff0186035c75281930b1e13cc51c80d5016e33e46ad803909a612942518be3187e1f6c2964c3f81563a941c580ff0186356c67c80d501ae163c0c984f3147200e426984a509462f8c00b834b0306479ca2392330b0a078402e859d1f4e31f49bb946d0c2e1baa5f1c0a1016246dc8eb91e6947318442688c108b1f035c05592d5187e03541c580ab01fe030c67c8d5b17c602840588ba5147232a4162805d0b1e140c25f8d65a6164ea2654cc3f0156356c1c580ff014202c40618cf9045240ac0db803703ca07849ba84cf1aca4ccc02e4c3f99f21f1c26b85010b1e01745fcc1e1058a40aa5f1c07f01563a940c9838b17c61f6c6798eef1b2a11e495991ae97c70354055838b01fe030c05b8d5b0a5a28e45178a53a4664fdc1728c5694730e2c1658597045240ac28081b7099e00da517cba501cf264c5d580e68a5b2e943d287d30fb2264c073c8f5174a35245ab40d781aa02ac6ad80d71f3e1e943e987d90f8e1f6c18b40d781563a940c9838b01fe030c6ad86d709e654b41c580ab1d4a064c2798d5b0dae03fc0618cf901ae039a279c1d7142a0052073c0d5071602ac07f80c31ab629ec5178883006e295c6278c6b0cfa039c3e987d92809039e9198ff481af1b5c00e80170b76220c1a58c0b0c1e239436a80b1288e4ccc9ea40d581563a940c9838b01fe030c67c8d5b07fa17fc19980d701ce035402e81e1058a40aca0887c70fb613cc05886d481cf134426786d681af0e2c05580ff018633e42ff833307fa3a940c98d5b01ae134c2678017057e0d2c1a880e71d7e0a9c6a94351814249d405881e1288d039e055838b01fe030c67c85ff06663a940c984cf002e0d2c15f84d109a6130c1fe8d5b01ce01c423484311f4e28e474482211f262e940e5834fa5a22eac7098bf9173a3a445c940e781563a941c580ff018642fc2ff83330326133c00b834b057e129c25284d109a6130c1fe8d5b151e379c4a88fa7174a23bc07381cb03ca0c645d588e112363a3470992d117c62fe464180e99ff22cc2073c38b015603fc06185ff066613446ad8ea50326) (q (ReplayFast.packedGroup 6 0x3e0458e48af96da2ddc4078b708f2f2c3c2108b388f27320c78c478f968e1a8e33a8b348bff291c6b743f187e20ed20d0c15302da06822c7cb2f16523a44595451595f22cec58884f588422422277c2f3182513ae5a08c61167d1226a39805c88e3206c6fe4469928a20ec772445b83ce017222cc203189d0f8e24484ca862b30e444a831504ce51221e2cb4f16da19b45bc435197122e446cb8b7e869f3dd45bb8b830cda2d62199c6c925a90c5e48f83168633247c4a78317928625041fa8ee484273a6c393882683d3447416a8827020f1ca446540f392f627dc2d38e0d0bd6263c00384cc81db56949f7403787163b3407686150c5618c401b40ed8a02551c26992e6806f041c1c58ecd015603b4107806f032600dc162902b0502121201bc38b1d9a02ac076820f00de05ec0c980f9016e05dc0bf8433040607ac0838eef0826035c01b88d511b61cd4399878f1ada03cc27e4037815603b41c58ecd041e01bc219825502f6064c07c80b702ee05fc10181eb020e3bbc20980d7006e234446687970f260f1427e88030cd203ce256921326ca03cc19a88f506c6378a01bc0ab01da07a4815845907163b34107806f086609540bd819301f202dc0bb817f020e3bbc10180d7042600dc0ac84d3078a13f49f28661095a3e2c4c980f31a922bcc47c83632a264cdc2ed4213816e484c0bb817f00ba032400d80a904261e64261831924f20ccc18b8fa717fe4922199cb5717162d9c8658b9886330c645ab8ba1145e2d9a18cc31727124e149b892f51caa1ac4a62431797ae39049af42138f2a0f1427e855919be252c33089931a923c8c5798b4b20f22d62107c229044e0b140f440edab4a08441c58ecd01da4a44219820e81db5694108812f020e035c1c58ecd1d92084c27e84ad097e017401b822908b2083c6288433031e413c891920725c900de03780ed006d084e108838b0f2a307c1148433058a083a108c72b19b62f0c21b8c1e841f041c777812f0e560e2c76680ab088a064c0bd817f02ee03e405b80750182017409284bf09fa130c25f872b111a4a0c2ad866101e64bd46a48b4926562d2a083c0d707163b34055846708d23614114902b00de551c0bd84330c2a18d4318862b01f22b8c4b0810703d21cac09280ed2b7604be26984bb09f9049602e8c9d1e05041e05b92130396015c0f180c9015249ac05384fd0f1e1e543cb927911c2247408380f316022bec0448afe820f0c3c079943906c6390458c40f396ae477476c40d787163b3405582cb2676361481581fd00de064c06b80f300ae0a0c13a828103c60844242954702f610cc4aa895f0c2a18ac07c80b7019202a493581070f2a13ac62e410780361a8c909817f09fa1614454812f1ea2401c38b88d5024a3e9c4658c83020e2d62097c8cd27e63e9c0838b591a922e0a083cf7521bd03ce05582cb07164cec81581fd01ae064c02e81e901da56ec26984bb09fa03cc936848502f6055c07c40f3915e2232076c38b01822f3a06bc05900b616740f484bf109a321427e40ab871602ac65480ed0f8e3b34997812f00ba03cc165933b2056041c037819301f2030c06b84d32b75041e2ce8ea910f2156445e40f381aa18d40838ca9025e017431580ab01da0e2c3e38ecd0c6203cc17580c3179e004c72180f907c6135c75483c5039612b42ac820f0452084c1e083e715d60c643fe83168633084c1e080ed195204bc02e87c707163b3407980c3179e004c75484ad07c6072c72180d50c6218d4083862b10fa0c5e9b193bf150d084e1c580f301860bac191420f88e20c8a079c107195204bc02e80ed07161f1c9978ecd01aa18d41098e751d5203cc269820e84271f1c25f84b900f2083a079c107195204bc02e80ed07161f1c9978ecd01aa18d40558e751d52083c27980f31759083e03a803714ae28b450e801f252208a48a287ad10ae34f2079c0d501e602dc654812f00ba03b43e384fd0aaa16143188e75078a041c1c586350e6a27646f688d11dfe1e7c42b8213063e083ca84421381aa041c318812f01da0e2c3e3932f0c5640ac68682af24d2087444b8ca2820f32a4097805d01da0e2c3e3932f1d9a0354083831708b6030c19984d3097213f2097c0ed0f8e2fe2076cca901aa18ac318863501560e2c07383fd020e0d3c3e984f509de04bc4e8805d01e60784a1f85ff01da5254ae3412f87fa0e2c0978d572a6e456c175833306a2153451d412f8f4a0ff430a838b018603cc2ff8333025e0afc23d82ab0546145439c9278825f030c2ff833301e602c41fe86150716084c10683190da2163c6868321044204bc46e88df11b206042338fb68b1f01f4443805b0f4a086c23d84330a2a2f9428e92ce8a2b384c47a8b9d1726296c5c54319818617fc19980f300b60ff430a838b002e04b428a835129be086c18c847a86a3237446f84aa863336ec05b83fd063211140c791fb190637ac7134213a92a086c109847b18da10dc46788d11972005a1a7c0e7020e0ff465480d50c5618c431a861501560e2c1a882c5057e017422d80c30bfe0ccc18b84b91c3a13cc27e84c3094a163c51394df0396083c1a7843706a50d3e47788e1123a246c48f8fa7069d289e1728319288d116e1fe80ab0716355c07c953705d6064c279833286a3039c08383fd1952035431586310c6a18541c582292056) (ReplayFast.packedGroup 6 0x249447a8e47048248b252bc91d081b2ce45848baf14ae2d1c48f8b1f05b2246c5a0840d186e2cd252bc4eb11ea2ebc46a8ab3167a13ac52b8b41124624a459a922d0c3a09061208b3a94af0d7c46c8e3689d72c245d7835f11b2235c46a87a5150e23cc62b8b3d0f5a2d0c52b8b3714f213ac16c832f163e249463a8b3894f32334462871b168224848038b3909863a0a275c8d511ae295c59b84eb124a3f5459c44eb91aa235c52b8b3716122c7ca308b34881b236446a87210e362cfc59e87bb18ad0906313835f175e2d1c46688d509d6090459c89270f1e103436586c9003e21fc3af8d8f24122cf2206c8d911ae2354a1e8f3f09be138406c80dd14f2075c0fe949a8483233446c88d711aa333436180d901ba50f498784e103ae07f40e4801f064a0c8412080c7081913ae1af8baf166a233446b8a8717662ce449086c31eda13aa5d9cb09167e2d1c58f82d911b216a446587191b4e2cf41e08bb2975b13445d64ab3870a1f4c0f28c571d3e54a46b488d3156531c675180df1c4605cc88a4c1f91d2485451d82031786307c0bd835909be4c7a559c2eb09762aca622c7c719b130462d48fc4981b00bc0188adb15012ff61c58cb497c7186c3734acb9f8a2bb253dc91f062e327434c83f7128929ce3968833123625043b58a178aae34c24ffcb1916261e9c58a49d99dde2b924a6c91b128a1a647c9491780fe110a252c4a509fd243e17383f3123e0e2419083230256031c061890f04ea017448b89430ab6251248bc2e707e60e2419180c70256030c4878321037209d448f895124a2276403d825717ca245c39c805d00fa253428e87f9110e27a64718d9293b30b9c0968e090886394248bc07900ee01d4009490f85ce0fcc48f92ad1a1d242e17383f3123e250c4a28c51193a21240a7940f03be47ea45bc73b255e1fea44ecf5b169d220e2a185d688d31eec395879e802f005c18b4377802641d4441889d002641d444188f8851f16843ec850080730b2c3ec8f16803f004c83a8883122d005e5fe84688027004c8428017116e01bc1f74013802e2b1c009912323c63bbc4a7904f003e469c48980b7072218cc07f401f86ee005e00996012245004e00a8013002e22dc00f828f1596217c36d8013002a005c45b828f159600e448587a5121d0a3e47187c3051d242e4ec890b25ca005400b80130b4e29ea4ecc90b25ca045435880150026005c44189ff13d2478c03790630bda27643bf8c0d14e631148428fc51c02285a4ecc6db116e005400b801300721c649c787cf121f18d47f3490b8c520054009801711ca00e48f186111e9216e436a890b0fb63fd2485ce930f9e242c48748b78faa005400b8013007201bc31a8eef1d1222dc280437786f6005c00a801311ce0ddc176919092270d848a848838432185400a8017002600e48f1806f14f6220c97286172246244c4ec81012ba2067c1f74a2d884211524ecc3910431244e3ea9136910708644898d6124fa220a489c0170c2a004c00a821911ca3d242dc8c110daa244c00b86150026005410c88e5182200e4660890b921638f2489c88b002e18540098015043223947a485b9159e244c441894f209e19d44968e452289220e00b86150026005410c88e51e9216e444142198432185400b80150026478c037907513b2234446f8a7b0c3a448c47b835f02020d640cf947493b341d44ec821911ed276630a8015002e004c01c91e313b22b1c1b28a73289a320a4ecc615002a005c009803923c62764a2691a706c62f8a4ecc615002e005400991e31ab635c2441c6d51821086630a8015002e004c01c87a511062b2c10c90750f5631c210cc8831596185400a80170026478c4ec801f0f4e4e3c6798f210431276630a8015002e004c01c87a50a021684891888323c602b453d86d50c2e184497248838f4a185400a8017002600e4037879d110628b4471890f13b2238c3d28017002600541474883802601bc00a91e3002e00e430a87a51106320e9f092e49107220c474879e98e3358428085a114f61874891491780de23e447a835f0f4a22745638c8306ce2b2c84287a9044e07949c7489d91ea1e941af806f113a2b2c5dd8c711ac122763d2835f002e005400991e300de4cec113801f113a245c8428363128e29ca641c017002a004c47c8bbd06ce29cc475913499031ee43ce4c6d80ae092c93c4c3f92aa3c3a609c83724892fe62d8902697c702ac8424bd7819613d25e7c62309b218421ddc5510aae1c421dac3bb11b20ed2519ca330bfa08825d6c62b070a037406c8dad00712a1e3d28b3f0f5254a459e43a381ba03641d18034950723a4301817d1fc5296e315876b0eda12ec0ec81e31e92017406c80c1016a052407d4a57a1224154523c0dd25e128ee5e184df04061eec474872b087a485491a8ab305de2a4c92990b090d3233446994fc8e8f15fc280421391ce0dec4be41e98a1a21a43f141c3a08e056c39c87710eda155c24e81c300ba1a8413b891b1001001e2d48da7125a175c13881410a8a366c4bc8049133227c45128007017a0c040f482131195001e00380950e8e12da0f4c5d70a8a40ec0f4896c8ad3001c04992c7220615a42894a398d561b92517d29323c5289e5ae8b690cde2d6a50ed2a316392766454850093a30ef41db817723111e4e3c98c831691264e7a19462931f))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e945aa80d5173a186c47c85d912620c1c73dc0ab160104f609e814517c51abe1738e7a81ab27a48d38eef071e27a45c892511632035416886af08d6332c5c48e9716c91abe777838f12a225745cf8b7f1f762e2435787cf1c8a233c5aa920516c93eee4f48b910e323bbc1c79251163203541688c871faa2d92796cf2d256d0356777863501aa2c02777c6351dde33cc58c4eef8fb63bbc1c88b4313d20cac8b58b7323221cfca948e4516022d545b282d11f7546468b58b7306560e448c889e917222e2438c919b235e2c046438d9316ca233c4698fd505b224b449894cd100a3b9c1f7c3c11ec64acc10683eea35f466c8c88d911685466e4f4919b234f02b45b9519ba32219d45aa51958cde36428c9c63f0c7a04d42458beca32346441228b64a3232e7c4f49193160217849d2919116862e445708aa914d2418c9288b1925020b441b092bea32717844f48b911e7e243c5c48b2f0e324944a78519196aa185c5558b7e9f772aa453486b9231e2e7c4a78fbb16fd036606c92da9a7f05fc69f467193d627c44ce898912da012461a86ad0b6e19c28bfcc9b0f390c7618e8cd8a2db18bc8ad516b93d202b28adc8e3239145261bd8e8e880f137c77f431f82ae0a0418f8406a28f253c53d51459a962d1a47fc82111fd44de08c83bea26b16a4718512d923e4a82891c1fd189d446e286929ea22f1a5c637511599921212077c0ef06a544265b785a916a143d65b685a9169d437e02d80570d3a4b22865cb0d0b5e2c3a85fc66d212542be03e807b1111417e59c841b1649353605a8074942f326c6a6801e838b417c57d40e1829e37a41dc81c504ad00d607080348f87285c4a0431d8c521f0c26c831d0b022a0a84cc19f12be1212680c5b91a0134ee3e58d3aa10324c431f83c1020a0ed283ac8eb27b20d541048256a0db18c438650558c625142829c19f0c621c52827c73323d53ab648d8eaca08b216c4495027870a5462812c957129540663d2925689d3251427489429e5b25441fe8f8b1e5a3e4a7fcc6b115e93fd67b585bc9fe3031c8404d179236345a7f3c4bd00b93cfe3e78c43119e234c7b68f23080a3cfa7bac72b03ca4e0c64e893b2a311be64a786f91eea101464e4dfb8fa237ea7f1c8cd24bd39a63958e689f830ba47dac2eb00e93ea6335863e9f0b031c7c0c36f06451136485891b106646b4628800d02b611327bac943128a21247724f73818a01d27b6c849272d3d6e2618bc29e93032c63a4f43919e234c3b1445b88b60c8279fc38920d93cb61c195e325753c8e3e781249e332494a118e09038a0bd617a80749e2f15f4787c17d003d3b66760894702f6080c3e092931d8b44f400f4eb586f24c42759c01d003256ec3c5876c90eb21d443b801e9d6313445e34e938b7a06f2741c17102de0d7248bc07d122d3a0657b920115e539b617383bc9cb70d3c4984e438ff615ec4004ce790fa339a2a7c8db0b7616e43fd88030a9e14a22dec5bd0b7601d271ec17f003d32be1b98cae9c6f248c21c91949c6b01f403f84409c3b18d43ed93a71db6006c88a807d09c63f9a709cbe1128d384638c84b10966009c2d48cdd10be3a44465953f035a440c31e90e1013a159c4b989cb13fa144c40394e71856363461a481b8f4e4354663881b0a25381e0d687a70e3219cc33b8315130227bc4e1875928920bfc70343158f4e549c40e83149c0f06b4a2482d105f60cfc0fa45f5a35a17d44a64e05877a0edc0bb844293bf185c89f8edf207630ec881863d221a218437281110ac2277a700c8e71cb5323e4728c8e9b670fb46d94dfd988e381c03a4c798b7e31e26e2c92304a656520edc9250e5a076c415934f10621fe43fd801f269637142e08e072a7a05648c94deb92be4a3a6f3cef524b61ff26f0c7231fe13766166807b09b93726a058ba09b5b1cd426f8d95a87a1b24541cc0b150650f26c7c16f0e1936169008ba09ae31cac3dc8d6f849a3f8a044c7bb011133066608b6c9adb05f48f64d6588660eda6b0c87d10fe007a6abc433003d35265bb86b916d10fee02c805707f6031c87a88548437086c2424d4180ba1a7469ec2c52add34de3cd843d110934c647490529a531704686c5bf00e933e6587866d162133063d68b7281131cac8e7407990b62e7203bcb6d16e202245b9407580ea01e403b801e9973248408d8666996b4aac21984809953067c3188ea499472d5c33a8b74993721ec43c801e990b255c637847e9907135c7a84bb38e66442253cc73312463d4a52dc9311741295e5a787ad16a91286250801d00b6156493446a396460b64586450786de41fa120c6a31686090446688d711aa2f045e288f911ee2cf459f86150f4a141c59b8b3519b213646279001261250f4154905716751a8e1208b0914ae2cdc53c86a3167224844928a5a8d4729e452b8b3704822c243518b471236247c52dcb41163e264c16c8a5b119a235426c87bf1935296e6268b3e8d471a8c5a08a57166e235452d9161167d296e1208a5b1dba2cf252dc6a3168220ac52d46a38d463adc4968b3d100a296e46a87cb1a76295c59b88cd11b2235c52d4a7994f22c7c4928a87967216a459a4a798726090447c8b350c2a232452b8b3704822c2446685a90c3a2ce459d8ccd01963e0a52bc24122ea2cd2275c631051d103641e8d1884832cd452b84eb081a) (ReplayFast.packedGroup 6 0xbdc402892d295a2eec78a8a7f068b187457942f78f564f1a0c8cb9f068a2cba00ac833001e09640568b5717422cc45c090611605004e47688811bca01d2007c00f002602c4419882b04b240b4402872d032200545cf8b9d165e0bdc1a2cf1516010bde1af926716320d941fd8b42802b06441af8015001e004c12c872d068a0bdc15c8b02868b06441af8015001e004c419882b04b240b4402834516562d445ca8b610c324e4c8118f1517710d1631b87ab0db64f143d594bf100a24b442f87ab1b32432478a8c5f10be1eac098834527d643848778688868b2cdc1fd8af483230054007801310560d141c0819126ce2d9a1c0cb57178a2d420c8c805105620cc816813104b2003c0098015032200c41a286db106a169c8ba8ba114da2b945988b9305ee217c5818d99168a067421e845d22de43245fb89d5140e13c42c584c920c617cc30a80cb018e0e0407e44f1856a225a22ecae514da1b0435f8989238d10f60f98b1b03ca4e7a1a2cb55173a07068ba8b648323003c419882b04b220dc41a880503222e7c5ce8b2f125e36646f881c11685005641b941d124240b42dc94b70d8600543318527040f047c03a41c196aa23e48ba861516ca4cc43618f30832306440098833172a0964595800f172620144978d9918422cfc47b837f204506460078259032220144198259001e081c0e08837106a36645e28f15168a2c0c1729330840f2f145d041c183222f146cf8b1a83232f145984015801e20dca0e8259124240b4419882b0e5a16e4a5b86c3291e49643f98663002a052492789630322234c0ec947e832316e43618663199e189c1c593ca80271cb400981c10a4a1fcc3f68191002a081c92588d303b207220c8c1c10fda004c41b941d205a1cb40c886c724b2234492581b70f7235a43cc824f89ca139c38641c1802620dca0e825912421cb40e0824f10062bac1a2807d0d8a2a8c9544345802a52bc925424f802621f4a4880148383093c18d4013802602d65538074802720dca0e85c1291e2484816811f001e199c3f6883304b220143dc811f283a170433186c7003e1b0c352801311a623ac0e080c5016a066c0ae83c1068a24bc5d043458d861a9449785b28383196c26181c1160a2e845b48b1d22262d620e0c1c1068a10f430c90b2887b2c0c78a8b30868b2c8478a8af283832bd478a8b2280271d7c00f400f906e507412c8921205a20cc39680130b82047c33180ad11c61174470800f014e257437e840902b9004e41b941d12421cb40098075188e149c9bf80ad11c61edc377831a80270d1441b941d04b22484816872d023602b447187b70382238432e801310fa4af421e4345906e5074816872d09e2234405687b70a6a198429287ed1cca3f641a2862f036e00546b48191155d14d649086c70d8a1954009c013255e0c6a278c837283a2484333948f24b21fb400f80ad068b081c29a4259825609641a286c70d8a40b40908837283a007c278852705ea094439687ed1df601c430286550d8620cc3528d0d174216cc05a941500e916ce5b480cb1c1e2d62278c9211ad64f243334345900a13c41a283ad9702348c5ab434589e220cc1a28259205a20143968d89125e048440283c11b8a0eb42d9892d1a4655dc50e45b38242248440285b31d0e305a1d6c121078237144908f3b02fe0eb460b86d7003e16e465b8f18875b05fc1e08921075a382400f8c9f177d0eb6324892105ea0eb45df880305564f4a79dc3c112420ed41dc825105ea4f4c5df4d89900a362273fc15509013626579892f07b2063c59a4d6ba3764bf46164d0d9242201429387f305ea3d2c1de44f1868a20cc12c902d106a2e0c5d08b5909e22c1265cccf7163913c6090892109e232e458e950f0b662d1c64f836722ea2da265cc61d19ed16ce090892105da38dc00f8f990876056c1df87f3197247e468644f19b8a4aac5a383b386ce400212cc345205a04844908835106620143968c7904b20bd41d991bb1b8a094c20983c12556056c0ab81530cc619842dc85252a0213c44978b5916d22e849c48e0f019616cc07c44f1a05a04841d98dc502b620cc4158259106a4aac4b181530e5a53dc38784f11e0d16ce1af81d9039207ac07d861511f22c0c5a2912516350ece490902d024231e417a8837106637f46c48075208e05642e083b2868b40b40908921106e20d48e985b31b8a1fcc1a2866918f2170403a4345906e40b4090883523a6371449082e71c123e6400f8d5d068916ce39685b32ac10d1639682e726ea35ac73f8835205a474caa78f3b02b2434c1a289169b1337f449293750a4a19a40a7812900ba362403a42f585e60bd274bc6310c562dfc74b8b648def12ec37b506d833e41b273dc01f10fa2b0a199c623066509e613c8e7aa0eb232430e85d897ff1aac31f4279973a0b3c16982d1165e2c641f6842f151636cc082827f12ae2dfc13c866b17fe09cc23d818320fe2d949c28be297ff19ac5ff8b7316aa1aac8814279859e0b4c59782d1163209fc4ab842f1b66247c1f68b9d129209e4419802106a30d445aa4daf8c8a426c289427984f2201411682d116320b3c83a8dc71b5d09fe217891f07da013c13f89429f770c840f08ee49ddf231449685c90ea9156e02b8a97193a078c3e988d50ed909fe2ad847f08fa055413f805c9d2f1b6c9538b9f0bc2)) (q (ReplayFast.packedGroup 6 0x430c57d49e98f7e165c45c49b3936605d400c49b3a96205d40964881919e3f5a3aecd9b08e2073c3ae47ff9f660d523e8c7bb01611e3e3138bc68e97067c4af8bfc8da71d2c8b145f5929e17d22c7c6290af30e3474745358d6e459a0a0c9e90281091626190b2828309143e785352b92050459345358a6a222c2bc4535848a02b45928b21165e49ec599867522fa24b4a5d88051a36310a235c94f19a20e0c95b438f8d5619b42d487a71c22175a122c0ad16422cac1c7824511ca163a122cb230c6a09146798b06848b2cac5948b21015a2c9431a838f0b521c647188aef071211ac1228b3288d72ca45228abd299a3f0c3ea8b2712b224621c7cb250b522ca438c838f22fa18d4a668b3318d2254429a935c82832c840568b25071e1b6c3558e4508d640144a881411665163e2bc83911a4115e61228b330fa22c9c0568b2507222cac355878f0c2a050459042458fa22c9c93d82451e7e1b4a122cb2b24f62cbc594858f19ba130c0f582450fa20e4431a87db09fe15e403f82cc8fa302b45928b2b0fa22aac59947d19d9618cc1c88b210cea53344be8f4329751e3e59989672b1a53323afc0c91a2d1b4e59086db048a0e4459190e51c3917060e685c122391b060cf83750905197610188eb023a0d7232dc5bd18d615c40ff9056828329142d4866d0bb224c40a085d7125a151455e82711b36268c31f8093022205843734569896e27b42c640698b5218fc31e8569022201a42894377859616843ec8039118620b441e884519d235cc6f5819d0b02406c24082ab06ed19660f18ee48c931b2c06e8bce8c8f1eec1088e58800f001c614460586f218ac63845f185ae02e418745c1918a23247ff45bf96261eb458c45b38e6a1cdc05141178f4a16cc5ce8b57022e2e2c5d585c116ce16fc2d382d90be22dd4490891d17322e8442d871b072917c67ea871b0e822e6448d8d848b83235c46a8459189e2c6c0f58df524610ae646b88d509b2188c6ca411796ae1e942d9839311aa045c2f8891b12422e846518dc90b820dfc15c45f1972616cc46a8b990e42181415c90dd06fe0db44028b451636366416c85f1174118165c98b990e4216cc1c98b0327ce0b4c2f8c91d186e2dd208bc73f16ae1e942d9839314da2ab446688d911ae23543ba81170f3e1e645e181eb04022c6c16c8427066a0d7c91891cf019617045cc93d127ce40a4309891d16ce2dd47ea80cd0e5225b450c87ae8b83246c4908ba11946507a08bc5b3022e0e4c3d2891b1742248465188d911aa315ca0f41178eea1cfc5ab87a50b6629b45568b9909b21ebc5b38a190b4e045c2dfcb1b06f225aa08bc99109a6135c16c84272052232c394896d022e023c1af81d92449045e3ba88cd1a5e0cd4442828903ed00d601a81171a9916ee1b9896a8b672cc449289231732247c5d08b9d1946397a2b8c6271d450c560119192808f011c18a411f9252047a29ad27b1e59141e494931289e31ac42f844e386563f7a262d27b2b0907a639081e888bb43645d7443d8b7645c21fdc2ef09890ebe09183ae87e31e9ca9340c585d203121d6c2e51f090e064398a78863716ec6d642f785ce0fc2178c2ed1c6d0bae1728506823b31dc064c2ef019101d608e8074822f045c03a4123824601d2071c0e300e9030606080748187030c03a4129825201d2053c0a700e902ce0598074815302a403a40a5814a01d2064c2f100e902be0578074811f023c03a401b80360322096c01b0259006600c812c855b1e3c59c421383061c32050c66d0cb1003e007902d106620ac40280a1011a0bac1568b050c5e58041098b47163a13d4065819b1db50ab63e895c905590bae17b834f0e7e259c70082ea85ef0d3c39f838d1e4e239c175c92d05d506260c489b313e10bae7d3834f14e22ac45828b5917062da42b88b1c855b3a045ee8b390f1e24b212cc2510559072600e84e283230bd41df40c583be072205ac7ff1259028665682e51e4100563ff8b50801f003c06280a1018a0054490872d11c61edc73e819107063a7c05a4191802a031447188331056003c4b38dfa818b0054490872d018a0b940c88e6711d617042df807503be08240e487ef249508be5dd8b94832302c400780150e5a24840628647174a0b9412c82eb045d047ea568d99217a2cd2062c015001e1cb406280b1023e2e940c888d318ad064630a872d1a020644a60411f900a003c00a82f7018a0eb4058872d023e234c175c8f906be473a08fc11f0b720054490872d1cfa1b4c03a819189764f5a08fc0c501620054007825911de08bc08f8dcf1d3d047e3968921002a39f40078259106e20ac03a8527023e3aac7928f1b1ead031617b8015001e096441b880503222e941d688f906be005447a87a51d3e031208fc9210b7e547a062c015205a2014497892d078219ac05a811f05d603140a8815c85ef0054419800f17062e8458e8b590c3a0bdc47c41918b72064217bc36501562d1a0c8c9210e5a0644293951f09be4f4c514831a8323248439688e91a021b4c7da401585ee00544198381032227a45d04341868239ea1c0c9e916050bde419800f100a0bdc5828af91a462bca17bc00f106600540c88b8316b2187465c8bc309860de460f8d9d16d10646007883304b22014abe4015906620ac0078259100a00540c8880505ee2d44ae98b9485ef) (ReplayFast.packedGroup 6 0x152445c8959069d31061e790611b4e310405689210e663432620cecb16d5022e5ee82d30836422c6c885470fa24eac09c808b18a62614620951113763a02045cd911bfe022c1b092511615022e1b0892920c23b2c5bc808b143937fe6c8841b275604e45ee85472a220b4c84587d1079e37fc0118093130a26046cd89cf132e268c05f898f0b96044c03381b311953a060d381d29bff0c4401281a701aa26145ef8e808fa31f445624a758c72232a51ac7c123bd1f467258675159a1f448b58ae48fa319d4566867d15a20f3c16987d10b4e172c564830d00a60d8c55c47d185a60f3c33a8f15100a23c4566867d15a219ac4658a3501720c34188836303961d2455c8ad500a61f4456487730c3237fa51ac2d311963c54566806100be00ec51a89a71396044c0d99316946b0b4c465880514ea28d401e83cf137206a47638da306c62b0455c8edb12e61ca4392911d15ba2b6456a8f3d0192191a76dc4870e3a1c8c0648ad50c8e2b620d4c749035114de161895f033e4264241904725fd1236246863d216614dc6ea8567099b12dc7f284cc9d8b29bc00f4eab85ea0ef26e7d0e71b9e0c82354c5870d521b92058c62b09f6140c26c80b09d3f3d9c6a646ad8916144a050c6ad014115ae2b3856b0c793a1e6ea863c9d0326ec0e94e7d8fa629ca73bc9231cee2502732c979130226a44b9848b22e538de28f88390d264da2715c6270b7a2aba707c28102ae017205ad119103202d2700c0cb0bd937ee5b08c4d16c50c7618e84d91bde16f26fac59b097e140a6f8d4d10ff133d676f8617095a1b94acf90b299573b7c30b8cab221a33d2696c72d1236342441993af0ed634b425f84bb00fe2b8c6d6418b935e062a6d6c7fb100215ec2944d9d876e10ec21c801e9b1301fc03d86d89b0b19d472f4d839c3618f26b7cb0f1616185c705920f0c6a12b42c285029ad7030c6a64a0b8396282a6a3c8db0b7a1e643cd84e129b133c61c88cf11b8d34ce2618f7e9a5f2dcc42d8b709a432ce43378b4697532ea447b4d1b9236253c00b4d0d90e61fea646cf731a992a9e03f81f9272129fe3e38d82837702fc00281ba94f323a4848862b01ba35c4a1e49ed8e6e238232dc3fb0cb5263e33a8ca0923308b41de47d782563a0237ec73501c50df65ee813d92521f5c486813d113e0df44078add0c6a3b9c3ea8e8d1a6629e405688af0b521bf471889ed0712323448c8a7f12b23f0c55346fd925204f444f86351dce1f549e1898e800f19d4003413d9dce1f6453c8d0d027a53844868e8d12521bf41bc8385131e27b47188ca38b8e244a37ecee714f2343430e8aa70b421854281861914fe56b426884c100b60164402890d11e2328c10c89ed1a3603fc0808ddd01521bf42b890089a3729e4686861914fe04f4a70890d1d1a24a406f904d131d086626884d50c2a2eb407f8101018606540eb8d470431343609e94e114f23b9c49488f511f22ef43d2835f06ce263c4f683f919e62a9c2258a7f19fb18ac2de8c7099e70fe42d086312b5a140c24d80c32a3a03fa651c6151172230c28090af0afe0a7c10c4aaf91da1b2c77e413d925204f444f917d1dcd04f648687d7155e1ea44948ca3154e04f4686900114f104f655787a5027a29fc7738be386e623b431583fb1f1e38ac2de81931d463e7c00f4aaf99462a9c7238a78827b328c553861b11ea328c4948aaf154e186c3eb890d1a6633cc773888b0f520b2c5c38ad5102e33f41af8d0d1a360f04495813d1bf22f8c5fb8183140e11ec2c6855f1451346e4948ca3214134360739438994720147738c7792be0b2c4c8c5a1246d1f5e3eb890d9252243444f916b1252243444f8ee7115e26448be94e0932326444f683d91b4e29e24c8c929121a085c44f490d921a53844948c77131e0d948e28991027f0f74498813f08a126464868c77238a5384494898f24fe1e944c8806719462a9c77385a11a662434a70892918ee263c1b2954d19e62fbc5fb89ad100a062c22a930d055e27b445e83852b5a1e5475f49919dce34340af8c9b1a662434a708c77238a24a44c783652a9a33cc5f78bf7135a366c4c8927f0f4a328c5538775100a168445e82af08aa087c0b290bb05b607da686cd33121a538463b91c51252263c1b2954d19e62fbc5fb89d5135a328c773888b03160adc22a4ca3921a53844948c77131e328c5de4d01919a1e6a486c90d00fa340406b8ee69947187453c490d98ee20147738d01121a328c53f84d919360b2c7e988bd0b2e007a651cca3015627b2651c929131e0d8c6514d018f7e3b9a679c823102a2e1a1d7c43b075d334636486cb003d32e63e08fdc996f326c038879c995b337c3854ca399fa2a9a63bcee718d30de462fc203252604743df8ec1128e05ec7624c478d9e1b3400f4c43917638bc44447d7970a203c5c7437d95aa297454e8ee7111624a4746837d131e3b2c3eb8aa714f202b487a936f115e38c44f68c8d000e185c53f437d86fa3b9a486c95f1936243464d801f058622ea083c2db020d305e4748bc90c1d302e1bc8c1681b323a45e48c0b0c12037406c8d6e979323a446d8bc90b790e8e26f84e111d20e8a610cc9b1179305e06f8e13128e137c0644aa7954e2de2557c5e10d624dc4553c80f16f92a8e335893094ff2d8c4078b5e94f32d4c4078b4e945310d421b801e93db))) (q (q (ReplayFast.packedGroup 6 0x2b04165895f0e9628a46e98096893f244447e86311ba60fe4061849f094926e63e99266922323d43d28cf315c21eac3d68ad915aa25ac73348fd958a196c564921903c2075c318941901fe0174a8e859b0972140c3d290ee8f7b0d7c3de8ac106ca0d9c55c8ab50cb6209e05f8ac88cb723b432d47bd8f7a1f4655c836301562ad23dec0bf21d22b223a4c2e507fa4e7233cc3d91dd5159656083d91569103e35886ea873f326c84a431188425532149c72b024909be30e8ac483db185456892650d6218a456441b3a2ea2b120b4c82b214e1ccc43987fb1dea1ff4466854b24b6401a0a1cd091a5a07b4a2f413984ee3b9205fc6191589027e3999160811715943734065858a0172002c94f1221000e0028e3b0005001604f83cf00ca24c40018f8906ce2cd2001c0651e2a0f3c4988547011609bc01287d105a625e40d489a9119604e4215841b151202fc001800523ed04e61e78931011654449d581a70285027e00a80651e2a0f3c4988547011609bc01282930fa20b4c5a2841b2a224eac0d38139130a288c04f88cb028718e4001409f84de1d243f0882680cb000404583cf1262019404f9511034e3c541e789310a8e022c13780250fa2260400a8aad05a606a43de80031195027e04580251e2a0f3c498854704de1f44000806512f227944cc844705a6109c0d48369061a232c2e5959a80cb00541498b9d079e24a416982f9072604c434181391f122e041cd835f12be067c209840e8003111c04581cb002a0f3c169893102860004341867902723e241cd8413059606cc6208b6b1f4240aa000cf15079e24c42a3808b04de00943e882d312f226044c289a91372273c18881a91196000405f8003000a069c1cc839f0856044a001c08b1e2a09bc1e789310a8e1f440128985139e26044dc897913520b4c0e98dc1290e027c089806702d2314a000c00100ca000c54c81d318b637049c543118116009478a83cf1262151c13787d112f226a46cd814305a61b6c4af819f0352232c5fe84132a224eac0d3809f0c721a2408980651ff5050e78a83cf1262151c045802505261f4416982f9155202fc5b9831116fe23f471d814303520c24465947d00a64e9247ec29316a90c461498929079e24c436d92a68377201463b414385a61f440458025079e24c478a85470352232c13786db061a172c3448a8d017f022c78a826f079e24c42a380250fa219e43de8980812f067c84c85991c5e230476a904711f9022e16983cf0622008c14987d11e2a24c42a3814301161cfc04b80bf12f2450c4d4899911961f841cc839f02d2024c0dd8112817f0b4c1e783111262050c78a8ec704ca422c1cf8169012602fc33a8113134e27244dd842708360da24ddc2d3079e0c4449881431e2a09941cf8093211605a405f8675022626942e8867d0826205c04b880513763b1c3e88da306c606cc2098929072633fc66582ad28862a24aa1802d210e2cdc83194aa99ff19f4209866b12520d3c5be8a991e7a00b484380c9291a4a14831913083670d8c68640bf85a60f3c1888f1504ca0e7c049908b02d2104c498814313763b1c49481b31b460d8c05f89951346044c31b8c5b19fe3436588874b161133fe59a834f19970b2c620c95f0d8106ce00a8b56812f0b4c1e783111262050c78a87d10b96025c0d9826521160e7c0b48639022642944d341b3812e172c0a1854700463f32045c2d3079e0c4449881430046022c2e58097017e0f3c4988f150a8e1f4416989951332268c4bc826521160e7c21586390225022e16988cb1e2a04f43ee83cf062224c40a185471376008c7638293002a1f4417c808b17162a748a1943904ca422c016839f170a024c392872312ea25dc4d48999139e06cc0ddcda7017d022e1e7893102863c542a380230fa20b4c890911d12f226144d48999139e06eca438675011526ee14983cf1d8e00545ce8da316860b4c1888929126202dc1af92a7033e3a5c081429398823c5440c90c7079e31944988ccb137604e498b8293034e460c4e549bb804a3c5440c83cf1262151c8638c650fa20b4c4bc8985035226a44dd89cf1196074c149809f034e522a045ce3b079e24c478a82d30b9602e4465811302d2022a665c3cf12623c542a390c718ca1f4416983110046050c4bc8985135226644e781bb0b9602e4465808b036710a421581b32571022ea8893ab011606ca620c3cf12623c542a390c718ca1f441698da70cf229345468979130a26044cc89cf0f7a06ec18847bd879e24c433c8f150a8e1f4416987bd1881314e87f951085270f3c169839b262e0a4c87f4c418352232a5eac71916bd2a1e5568a6d17a91f263e691de8f7b18e47fb81a7262d06a613792ef035109361268d3e8117019c0894015a2d6022c4948015055a392a00aca8719fe022c3e880150f7a2db45b78b39150e257452a8b4b2b7a57246658b0f0f921e4c8aa8b72950f24a41a78e4a8f7b022c1e79083166a24a44989601069d00561e789290f7a29845a88aa116de00548848933101e208c41287d1079e0b4c7e2911d0e3a1d247e7948720d248e23dec08b05a6446438c88cb0f262a1c3de8e3916e51ef62d48b551c721e4a045c2d317ba106c6c888052a224eac1168dff01161cfc09e8c410f7a2d44056871914ea2d2a3dec41b1252238c3de873310e6401c3fe908f1bce) (ReplayFast.packedGroup 6 0x2ab41b3844712c602345568edd153a20ac396849f152223e447b86150f4a429c3b681d90b4212ec2de92d301c62abc199801e87670234556836718190dee546808d07662ab2046c031011a2a741bd8cdd15510dee413808d153a256c54480310066338c24f8a91005e1e94633837b09ea2a02413c49f104e2a42481c4210675209e68f8a7c811b127c0468a90801b079400687728f8b0c1c498449f893e2a542d7802f00661ae42f94679800219bc79b89310c7a18fc138853b026e450a24fc49f155a178454686338c32442a2bcc7a919c515961b38a7c893f1dd4056440f981a29f21c6cce315390c463dc872b11d2136466c879f09f235a40db85750b7a2a0a137c2db120507b658586191619046669482071a9902fe172820325d60db49718fb30b660c8a043c86718c2123c3f140859ff22be2041c2530496048c08c851d00b9018e03d807d1b3a3812030c82d123625544a18c6f105a16743ec91a480bf0ff44a1403f8fb2477a01ec193245e3a9201dc473045208ac0fe9286802b1e546ec400590322de2000c08315d2017c030803d00c600ec01f80051de600045728391158a02b45668675002a2b443198ecb15c244640428ad512621e944be8f432b92159200ac015159200045728005015a2b345628087241d021602f8061007a018c01d803f000a43f4779408380022b9400280ad159a00545628ac9010e09bc0008ae5129e276200ac00115ca0e4405f400580022b943e288e3000a2ad463181ed00022b94002916d156900160008ae5000a2ae48a4862f00022b940028ab903da4522002c00515d200045728ac501062b3409580151579020e0418ac9010a2b040008ae50f8a021cae4826fa41e2b42042c005010a2ba2041cac500022b940418ad10c4a452455c88e30f8a318c55a800515d209bc33a8acd199a04ac0658c9113262424560426f80022b9447187c501062b443128c63156a00145748c911b222b02041c00115ca18a40008ae5010615e45604083800a020a042c3610cf1020e574800115ca2b1410b9197156900160008ae5010a3a3c30a87c511c600145688083010e103c05fc001190e2b92042c00115ca0214041835f071a0dec5608a2d15710006137803d007e017c030806300760004908849f0f5a2b843d48ad90f4a02fc1888ac100721e54ad6449f893e23da000c49f11f202fc0008ad903fa209c4e4c5bd11fb136453c4001800223f24ddc7ab10b2224a000c0011589262e4508db50e29000613787cd017e000424f9175159256b426c89bb0c030b2c01c82a90a5906ce46d85bd036e1db205fcc4115c2262c0d9807d00f622144e48ad90e66313c05f41b398822b844c589c915b21f1c30081b315ba1ccc43f8e7a83673104570898b10ae272456c849f010e314c56a872b189e06cc5644c538f5a43c24c5c9c915b2180424f806300c2017c01f803b007a492c4c54c41862227945604c1f81962f3a559c1950e29272655989bb95820c460008ab9093e0c4247ec9c915c123ee3e981e5064223743e8cd511f8118063008abd00022ae424f84270fa2017c030803d00c600ec01f88fd183d0dde63b8377108631ba300c9bb11f6104c24f806300c2017c01f803b007a1854562861d0c322b4456488e91de6272457087d90b4256b4300923b0fa1307e7798ab393922b844f2c2cb07163afa47dc06300c2017c01f803b007a23f477989bb13922b8446780011572127c47b87a915aa2b1430e8ad123622acc47d8ae9156a2b041ec91510ba224c24e4c49f1789262e5e0921091fb23a405fcac9017e26ea47dc49f0e962f1457047bd80ea0172000c49f11f2209c476826f00022b0424f837901be0fec2de8e2b0ae21b2400f8a1308265532000c00113750bbe0cf83730c621f4c65481032b4a036c6fa805d02ae05646bc801f0b2a3e7c8364001904e0004137c26f15a100061b987bd156a0bbc57488fb11fa0bb400048fd91da37942de835706aa038c07281ff20ae007c26d8f5491f71ef455a842f0003000455e42ef80be018401e8063007600fc1778373183e3bcc3de8ab52b622a5c8608acd123e262c55e872105a630dc56242ef893e018c030805f007e00ec01e921111fa0bbc47d87a9023a2b62177c0c911be18541778ad10c363ac456442ef85de0d2465442ef8c2a0bbc05f8ac906e6037c6a1931b0696415a47ec03d007e017c0308063007648441378ad111fa332c4e48ae091fb310401e803f00be0184031803b242209bc56887bd156a127c2178a29157a23f47798719178a2b842cc8fc513ca1b243628ac90b5e2b324f2c615247523f624f89e515c223f447b4c41807a00fc02f806100c600ec908849f11f64b7c47e8ad915c227961018e59252628a2137c49f04de23e24e4c49f17811ef63de89bb893e23e2488c1d10eb11f46aa68ac08f7b209c1b6865b1375127e24f8ad104de127c5688083010e1ef4207c40f15911ef63de8ac106ca2ae424f835f11da0fec67e47bd8f7a2b844e489110fa11d260f287489393127c4ddc26f15a11ef624f8ad101562ad41b18ab90f7a1a9435886ab159240e456647bd9f961f6430d8be31591127e24f8ab906c60d9455a80ab158112963e68cec893f1ef41af849f156a0d9c56084a515c2244647a88fd8f5a1eac56a8ad90c8f047432344a586be1ef424f8ab506ce)) (q (ReplayFast.packedGroup 6 0x300a53cc02f00024102345c0010d1528fe000802f1be528b6017915693ff00bc000955093bf00bc0008cb293b300040179544936700bc0008fce931b00bc74d4989805e00048bc4985800200bc944498180023f0a4bfc00125290f9600083e492f700bc7fb4979805e3dc24bbc02f000228fa4bac02f00023dea4b9c0011eb925be017904892db00bc7fd49678002400a4aec02f20a11a26000868892b700bc7c34959805e25da005c02f001525460178974929f00bc4b74935805e25ca483c02f12d9240e017800117a524060178001131923c6000802f131120fe017800112f501b6017800100d91f5600089788ecb00044c240498002012237cc001130117d60008bf688d700046cd438f805e240218cc02f0002363202ac8e511c60152095d523167502b647288e300aa239c18c8b1111ca432c09580ad163a42e4466862f071e1be43e792131a5a313458b438f91ce23940958141219642e458987191596000401788e7015a2c7493d8b19217223945868b0f1626337447189ff06322c4435c812b0282432c42f8a410bea11ac58b8b0b1612313486a8e1105c2381a18cc8e7015a2c7493d88e5161a2c3c58c90b906322c4c58583878c2e0e3a18cc8e711ca2c3436d87d4825742e447388e5161a02b458e927b070e04ac471890f15da04c402c805706322c4486587650fab1f3c5858cf91add1d9658c8a41162627fc000802f0e32217c465911d07e2045416b901117d90c6693d83191a36451c427438791ce02b458e88d1119e0e1c33587651a363ab49528e3719f22c2a3b2c02f11ce02b458e83870cd6243c57690b924f62c6442f88e5161a2904471916b162e432c39088cb05ae0b543b289ff107e04546d54765919a233c79187cf00b631fa1c3c02f11ce02b458e890f15da0e4c93d8b1911ca2c3452090b911c645ac58790cb070e1ae43b28b17189a143c16b82d512e625bc4e589c10faa0c64588883f0e7e32ac585483f96322c4c6838cdd157607d23eacb1910be201464e8a9f13fe30d4a73476591ce23940568b1d22d6432c5868b0f0d7249ec58c890f15da0e4c3ee8d1b17ca2c444bf8b0913be2c2a1c3cb0d161e432c35c863c815b24a447388e5161a42e447188d3119e02b45858b0f0cea0e1c1b587cf0ec624c4576920507b22c44b008b08870f000447388e5161a2c2c52090b9070e2c4c7658fc316210e1e473838715da1f5447288e3015a2c2c5878675161a233c9028d9116225724584438791ce1f544728b0d1616234c4678765070e1d8c58947658c2e1d945884387a1721c6447388e511c602b45858b0f0cea1e4c1c391808f6f160436c43a795ea0e9c59b411f823e24b2171c02f05c51bf609e892c8c671efc15c46299aea2cc2312c7d909f1163e5988b931716576458d4565964645d459045379fea1aba1a0c7c70e660d0219cc19f0c560ce48cf449f82f20ed222cc9b30c1d103eada8b64876723c45df438d87320e8409b907687072874498437b961643bc586433b8a0a18f219cc5a1247614dc668408d89b21f1c1b984591c2637bc37e402f951a02345508031005d0c76759879e805f00bc55686331521085e64d92d8806713643e38bc917b500c63e384d90c560362017c02f1512580418e8a9115321ac401990b5151900be0468aa1006200bc19d8a81042e29f4168836106710cee046890715410c760468aa1206a0c744a88a89011a2a8401786291a3e29f427a914915010c76558808d15420cec554895b042e2a2453e831d22d62a5218ec31d232a2a6219dc08d15420cec2c78a888677222c18e844712cd0c7618e8a9d12b2253c4ae862515522ac45448819011a2a848ad8bdd14f90c760468aa10e561edc18e8a811c8a0d7c2078e4507062a241af8031005e240a046c33b011a127c6478a9086772ab41c68a8106762aa41bd8bc486770e34540833b06f70d8c1b28a7d01562a2219dc0311dba2a741c68a81005e0cec56d842106f629f21c6c49f1522037c315856506660e345e681950766007a2b2c49f152215943c2c5bd0d8323b41bc83fa8acb127c548862b178e134426a80c906f24a145148c7088bb1cc478343b391ee1e943d58f8f15510e361af849f1522037c199838d032a04021c6c49f1522037c046801f071a0bac22e931b05361b021c6ca2900e22a24635856486f7209c544408d811a2ab43c2883f006200cc1c683b315520dec53e882786fe23ec3e681e5104d20fe1d9837b14fa023455687a50f561ea45548a9d03ca0dfc47d8827a58a15e641f8fa487670dec53e808d155a2a241d98ab10af22a041b28edd153a209c3d287ab1552103441e895303ca23743b98a99151a12fc30e8dce904f2a240468aad0af22a041b288268af3127c548837b14fa15e454e83b315620794a4a89352b520db447683fb0b7a030c3978ea68af302345568031006615e21d9c3b315020234494896506f629f424f8a9112fb0db432d43b3811a2ab45448031005e0eca413c08d11ee2ab21d9c42121750dee0468aad093e2a441bd8a8907660d7c1b18a8111662a14413800315611e1601880330f09209e0468aad12ae255454c8aa91c662a323c2c7ab0f090ece1bd8a8912fa2aa44af8a99011a2ab48008a8c86f70234556803100660d9c1bd8a99076625f45548953104e3314552497d811a2f145564827811a) (ReplayFast.packedGroup 6 0x2d7a513c379020527b65a58ecb16ea037c5ad861913da257c59c8379132e353c57b49ed969627b45b680df16b63b2c5ba837905de265c59c8af713e70d9c8ba49ed8e7e270e2d086310fb256b47c785031e2e126c65649978fb233ca4bcc863120513c626184f0801f003c6c9440582b210141914297835a06c414b49019202270c0fa490f832a48bc07d41698f6a05a2482cc6f2049239e637936a91cb210c4a548e3846e08cc54e481b82fe486a3edc80716791f5e17489ec8f9f0e14993477b87fa45723b1c7351bd90d1e06483471a991d1e7b380fa8dbf23ac3cd465788ee326c910801e8c6b061453c462f8e7620022bccaf71a1e2c92224c72110be1df42b38f4084c71eac2bc872110be24b46308bc50fc614e42b388f5125e2a7c44a88930dbe098c22489da8af3217c44a828d1b5101e667880788a771cbc39880c28a2b0db430e861916fa196c5b1446391d6485207ec2ed01fa007a216c1e506da15e48ea4391a3a638220a2c1450d110e265a28d91160503f621d8a7681cf2e6457f8363162d01e603c8b9881ab0d640f58750818b205c40a846a815b007c03882a3018901567b3860c809b061c0c289f308d5003e4728055001e3e9c1c880e7015a2e0c31a834f18022d640268bd91bee33d40658183016e241407e40ad91ca01540078fa707220354056842d1676039c5b585af11c62dec52c88e7119a234c1a78a7d08c624c431f863515f20f04082838907723824aa38442885b039c007839101aa01544728fa7015a238c2168b39167e348459a86170a2a30a457880b70712385c869442d81ce003c1c88055069e328449689311b220f041ed83dd085a2bdc5a583890c2e3864869442d801e0e4406a8055069e24c41e0814111ca1e4c7d388e7119a234c31f863d020a14ec1dc8e090886057c2168111134e26a44cb87d5017a009c669442d801e01541c8834f11ca1e4c07380ad11c60b7406688cb1da218bc5a840e791ca0e445b4805501aa2cdc0078a271f4e2d6c47388cd11a61e4c65089310c7e05041e0810507723824603844281ab01541c888e5001e3e9c47188cd119e039c5ae8b5b144e2da48be80d518fa1e4c6df8e5f0c7a20145b185050ff237c431a87cf078b15d43a3426f885a07cc19a40e78c6a003c1c883c51706039c17c805511ca3e9c05688e304de1f3c1a78cf516b118be2d7805511ca003c7d380ad119a234c498863f078204141dc84130c5d14561688fd5192e1c6481943c5a2fa003c02a8391069e035472a800f072201541a780e7015a0b444728fa711c60f145308b7b20662d421e2c0e700aa239406a800f07220d3c28a85af015a0b447d388cd11a6233c626892d12622014410881f07820f3c1f088cb1bc20504392863f0c7a0f1408287cf0ed60ee41de8e09031e1db425d843303722a84047801f14b2157c83d451581ce01541c888e5001e3e9c4718b6b16de2ddc1a78b4b22fa2dcc88c8aa081cf14541c888e301cd14568be800f07222c144718af9119e470c3e7925c872302b41c882d90282243c16888e515ea003c57c805515ee3e9c31a87db15e619b467a4391a4f6239402a800f015a239c4718c3d0f26232c32b8fa70f261d8c1c885ed0a2a185c59a84211e3d1d8e59b8af5084224241c8c0cb0722387232bc8e511c6195c79f80b48caf003c02a88e50f263e9c47180ad0cae29845bd8b6f16a2185c768866d217e03342464657a4f6003c02a80d5015a1c9439187191e7e0f165bc83c5169e297430b8ed1221a382c0668a848c5f1dec2f9446d92a226a21f7c3d70cad0b367b48b50855b233498e8940816b2f545b0400fac02239402a8793015a234c46780b5001e293459a8aab16b229f4579846d0ec63492007c00f1556015459c8a55016a23943c980ad11a6233c5bb8a7d15ee11b45b991190ec62db2007caab11ca003c52480b500aa1e4c05688e3119e2d1c15682cd15e20b4476580d5228a24c449688cb0f9e0f841ef8805103e1c94391876b0eda11ac48384bb03b2023a166c8e311a6233c23687632289003e05a862f00aa02b447288e711c6234c4678aab001e11b43b182cd0cea54e44968931100a0fbc10e42cd971a1c645388d4916d21e4c5cf900f19ba3a447ea87db0986131c26482dd09fe25e454c863d095a27f440d400f9556015405688e511c6003c166826f16d10b360078aab11c619d449883d91d96470a007caab016a3b2c3e780ad11ce238c46988cf001e0b449098b050fae369c402924d07821db47b181d907220834166400f91ce1f3c47280550f26238c46688cf189a2ad4007876b097e12ec6d6814b0bfa3a2255cc90708d52ad65cd918f15fd02d64718b3f1d962aac471805516de2d4406a88d3119e2e5405a918f170a1d8c57e4ab191e211aa556c18308a92a1e5b4891315e909be5ca8b8d16ee3a64582402f805e09ba000c001150d06a600081a8955300048a149b1800226c2552c02f00023992550c02f1955001e0178001000d1d76000875c8ce300bc0008670953b0004017911a862b00bc0008314808f00040234a99805e00047034471800211c2079c02f000203ca4f7c02f000227ba1e5c001005e0f2a54ac02f00024192548c00126f92a360178dcc951300bc000950c950b00bc7e34971800225c22fbc0010bed2a0600091548d0300bc3404a7d8002)))) (q (q (q (ReplayFast.packedGroup 6 0xaac71e44818902003c5ba821507fe16040558af711462d6c6c487b7110e3634460c00f16ea0d8c382c705161d228e0cf8481001e2dd41ff821519a20aa414f87932925228647b879396e6003c5ba87ab19822dbc3958c4e8e0b080c75a43ff8e0a2ddc4ab819f07fe457a382c48116e6003c5ba834f08ca1eac5b780331b1d120610a8c7709022ddc3c9866b069e257c0078b7513161c1447b44819142228c4af884319d231bc34c819d09021c443dec2ab02fe160400f47939c9a31da382cc77042a003c5ba819d032e213464d8dcc894b0b2c25245198b424cd2232c34f1a69085610a803916e508562328b7712ae08541ff9052810709441258083003e146429187bc842b08545bb8465801e2dd41a788c0855b08045b7421588ca08546da800f16ea255c2c2888b1a9212040ce870500ba252c41d884916e234bc6298b6c842b222c2c28793001e2dd40558af7161e0d8c4ab8465058a3b946da8d491a8e252c0328a67055a201410a924b13762dba3c9c46506e6166c032c95718de321423e819d00c911960078b7501562bdc232879306c62ddc587895714520ffc2ca905287ff255c34c8ee50d2e0ffc6a0446588ca355c0078b751183222c46044659bb2003c5ba84651b9d37660078b7512be373e5b988c1978a2dbc0078b7511ee330484a8d9288cb003c5ba84651cae23026dac59b18dd355e2d08b729a931a5c2aa894a88cf10c46ab446588ca104c0078b7501562bdc6da85a116e6352454b88cd123e2f145928b6f05a6119a6a4c465053a02ac57b8b770b2a007c2198d489b6b11942d08d47801e2dd466088f688cb003c5ba82cb16e611945e08b6c9a6b003c47b8b7488cf118c9258d35161d11960078b7505962dcc232829d08ce104c0558af71a8e05fc6da87129a8f003c5ba8bc516de118c58787bb275a23e46c980cb0c2a23a46688d470c1937365b68dbf8f522dba67fc2cb229923ee03a8cfe86ff0dfc47d45f983ca17e269fc00f16ea34961a788f88cb7166c829434f96961e4c0078b75069e34fc587434f8f2602ac1a7879306be003c5ba8b390cb62d6c30c8cad16da34944cb8b729b5b2e9c47a434f8f260d3c6df8b0e869f1e4c6d68b6d12520d3c0f28e17292936b63c9835f001e2dd439f8dad0f5233045b78dbf18be2c3a6dfc00f16ea34fe1b28d3e9b5b003c5ba8ccb96d6391c5a54aab998223d23c9c79315ed22ce0c98aaa8f27003c5ba8363161e0d9c59c835f0f2622cc6a447939696003c5ba8363161e0d9c59c8ccb0f262dbc0108d4899970d7c0078b7506ce2ce41b18b0f16b6332c5b9861900062c94217843f17762dba665cccb085e35260018b248f271e4c5a58929069e003c5ba8b5b0c3236ac47a87771a9136ae46582fd22c91f463e981e519661f426cdc7cb1b26003c5ba836706ca2bdc58781e5192256a26c9c00f16ea363e5ad8d8da2ea2d2a6bac3850fa654a26b7c581040621fc787835c9aa3003c5ba8605174d32fe65f800f16ea0d9c94588f916de2d2c30c803116b532fe1c9800f16ea111c82f813b87860b4c1b3830d07324d842289199089e04ec1458161012632fa6a4cfa70bd518063138929001e2dd452a88f911ee1e940188b6f0f561ea45b98b6d0b4256b46fa84d51a92007c7c78b0f1a9e2ce430089e49a9f45442e38a7c9a93189c36580dd032a1c3407d81590d41350e0078b750cb623dc3d2897d00620e145b795290f522db232dc00f16ea0d7c1b2865b161d34fe0558b389a4b003c5ba87ad21de2d6a690c00f16ea23d447b927f06be0d9c5878af70cb62d2c30c8b5a9a3f0e2c68dc0c101f1117e0fe81d919f2117c1124d0d85e646d267fc3b507722334377c6ef04ad33f61a68fb299f307643dd922499eb21cc45e4cf382fa363a55acf4103d2143c55a4cf185ca413a671c7330d5d33561c2810301f2185431580cb19a933668798b5699a7079464e90e7204d3126624897a883b07cc20e8334999b188c47684d90f7e37bc18d85bd01c6183a3e8c1e50fa2473a659c53b265132b617295a90a76374c8e74cab8a7656a264bc36508421b8647c86e108a13246063853b185d323e3f88dfc990f4a9483786591a1131ee28486730c7931c61c58f008c0b1e143024c6398e2318c6e3895510ae00fa638cdc712aa215c165838b2b3231bc421803e98cf0b2cab748b188f622c423f4c639b8e33a434c904b0d2a49ec838883d272a318c4339109029e0554746904718ce54ac5458b15015638c48f84c6792aa36f458a837518f5318e5c78d9716a5316e21284509883248c99e48ff926a27f219bc2b311fd02460488336987b065406d81009853006c7b34c0d992e001a603c093026a0442601c13d1e6d23ee47d8e75097e4b1231dc2d31d16232c2d4863b146e2d4a600c50f0a1208cc55c4bf7926a272a06acf4901a92fb6261921c97b3048c1dc4bd58cee176409a863e97a7162c0248a0c977f419c5e34ae98afa0d64572c17f00e11276397849d0ed50ba61748e0295c302e405d8ab895bb25647854adb96860d9458c4ad986e60474101930095ab1f6494e4ad187163a72566c1491a992b2e1bc951d06b12b26106814b10ee1fea562c003164d2b0676e8b7a957b135c2cb850082db05b40ba8100956b21647a08a9f202222543388c549557036c5e6427b844e09ec1144a9d8f52) (ReplayFast.packedGroup 6 0x18745a5446591d21ccc1018ce71452396400880c901ca4bcc983404f801e2dd40558af700ee2dac2328b4b0c3a013c21780e199ee2c3a027c00f16ea01dc5b58b4b009e38cc5b9404f869e2ddc232807721be25541f6891f09d2013c61f8cc920e6038224fcba7177511960078b7500ee2dac5a584651b2e2db2232cb4b069e2ddc3ba800f16ea01dc5b587d31a5a391c3d58b7312aa20f416590df007e310c67782ab18de017473f894a887b10f47b3434f9696003c5ba807716d60d3c800440d801e2dd403b8cca86ab34945bb42ad91da0b943998ce30b7a08241298ce71b3901de03b840c853b092c7724215839607845f48ee5100a279a03bc215053a01dc0078b750f5600cc5b74215801e2dd45a58b5b0c320a744458aab055a2bdc0078b7516962d6c30c82151672364c1af8365195a2c3a156c00f16ea2d2c5ad821513e62ce214ec29d16da2dcc10a8b391b360ab4587807705ef1e142b8429d85ee0d3c0078b73055a2c3c5a58b7506aa18645ad8ccd05390d5669f82f796ee0d5410a800f16e60ab45878b7505ee2ce21aac2ad161e2dcc4a9800f16ea2d2c03b917511f223dc5ad86150f4a16847c7871313da25f41bc819506665742156c00f16ea085459c8365055a2bdc47c8b4b001e2dd430c8b5b042a350c59c42ad96e60ab41aa8b76855b085459c800f16ea0d945a5807714aa0ab430c8b5b0842353c5b78c1f12110a7676e8b6e828b0fcc05f4077842a2ce40078b7500ee0514587829d05ef0d7c1b3899715ed05160078b75028a2d6c156861916950ab610a8b39001e2dd41b2800f11f22dd203bc07716de05145ad8b4b16e6003c5ba8619177501de10a8b3900ee0a740078b7506ca0d9c58792eb15ed0a766c9814599a20a745bb814516e60d3c0078b7511ee2f141568792828b0a745bb834f042a2ce40a282f70f4a11943cb84f907b2127a27cc92f089e2014157848191761bec45e4465842a2ce403b8465164a32fc1758af688cb334403b82ed01be33ea17bc29d08ca2dda14eccd100ee0bdc58788ed053a4b7457b429d853a0d5610a835516710bde14e821516720bdc57b8355997e46c459242f7801e2dd410a8b3906ca0a740a28d77123e2c9476988f703d612041ff8b6c853b085459c800f16ea334403b829d164a32fc57b82f7161e0d9476981eb11410bde47692dc853b003c5ba8cd100ee0a7458788ed05da07fc3c9944e853b0e4c10a8b39001e2dd4668807706ca0a740f582a11bbe15e214ec7930c0101de10a8b39001e2dd40bf807700fe0a9c14e86d90f260d5214ec077054e01fc0bf821516721b6414e8b2505ee0d6a240c00f16ea1ea496b8b6e853b085459c807702fe01fc36c848123622ddc3d2829d028a168445e880517ba127e6a18af68903085459c800f16ea0d561aa8b0f06ca34d21aac21516720a9c21c8b2505ef32fc6358af680ef05fc0a2821519a22b3c77084430afa01dc5b982f716da0d54206c2151a422ce21aac00f16ea1ea465c8b6e85ef08546cd8b3880ef0bb40078b75028a222c03b8d3519821eac2318b6e80ef085459c800f16ea0d7c1a7836716ee2bdc1f98321039607940f08ee51c4e01da0a2c5811146085459c800f16ea051417b8b2520be0d545bb834f11ee0f246cc844f100a0abc448899116e50d560078b75042a2ce417b8b25197e2bdc0a2835503ca11342068b0f06ca3b4c0f583ff0d3e4f443dd829f24e50ffe1ff8d76881b4bac382869f07ff2354206435590ae003c5ba821516720bdc5928cbf15ee05145b683ff161e4bac172836d16de1ea43a881eb06aa0d4c4e1848087ff003c5ba8b6d042a2ce465f8af706ca398c47c927f0196185466087a916de326c0b9838502010bde10a8b39001e2dd40a284f9161e1e5c1b286010f4a0bdc24f8b7714e60ffc5b688731b7d127e3d282151672003c5ba890d16de21cc4c58cc085ef051427c8b0f10ae085459c800f16ea1e5c30087a50b022dc417b87b716ee262c5b688af1982370438d87e519360f04116849e9317003c5ba877506ca1cfc395888715ee0b9c62b488787b2449416893e88f6f003c5ba8a7b23623302300c00f16ea085493f8b3885ef003c5ba821516720d945b7869f11120a7c152927f042a2ce40078b750f522db48d8899116ee2014426892d17ba19ac57b898b02920bda27cc00f16ea1604176860116ee0d3c47b87a511f218544dd888714ce2dbc85788890f521edc5b68cfb24a6168430180e3097613e2533c20311d61d8464d49bb921a2dbc4758d6e921b0d3c0078b75042a2ce45e287a916e62db443b8cd11b3518060a2891f002e0514300800f16ea23dc8d88887801e2dd434f93d1198228ec6c447059aee4bac34f4601923e085459c800f16ea0d7c1b3843f15ee35dc1f983ad1f261a7a240c8ed11d651e43db43ff801e2dd447b87a51982321c419872d1e05051642b821516721b6c0078b7514aa0ffc4a98b77069e23dc2408b6d0f52297c5b78c9b10e624343658b710dfa24bc5ad8c230a7245d40a2448192a62ddc1a782151672366c5a58d430c022bda1ffc00f16ea160410a8b3907fe2d6c6c487b7110e36340078b7506ca1c121ffc00f16ea085459c8cd105521e4c93f88f7161e0d7c06f8352842b003c5ba80ab15ee08541ff87bd0902255c5bb834f169645d43008b5a9147)) (q (ReplayFast.packedGroup 6 0x227e007889e9717003caa94b81801e56ba453c00f114d2dde007946a96eb003c5db4b73801e4ea25b8c00f27792dbe00793e696db003ca0f4b6b801e4de2039c00f00e52d9e0078cba96b7003c6af4b57801e361a4b1c00f12c52d160078b8094db003c5364b1b801e2d124b4c00f12d12c0e0078b989553003c58d4a67801e2e724b0c00f12c12596007896494ab003c5d049f3801e2d9a4ecc00f174923be0078e1e8fe3003c5ab4785801e2c0a33cc00f11dd0e260078b9285e7003c5c5426d801e2eaa0edcb2b1dba2ca2058c00f088e2e045d08b570cfa37240078b5b16ae2e04058809f172618545d0867d088e222c49181db009e16a4355826d1b2224c431f8b03078204141738e511b8a3e6470485bd0daa110c2be8bc684db003c35585a912460e4c33e8a6d088e1f746c8893123ea19e431f8b0307820f6c6d28719020a0b9c7288dc508d6232c70485bd13460274751811102be110a0edc00f17022e845ab867d071216e417387f103b6438c09480c31d3d076e3f882e712460bcc6478875241609b2058c00f16b62e045d08b570cfa111c05886a50d56013c49085b903b621d46e481270cd2198c498851f0fea482c9a3946a83b7003c5c08ba116b6076c05842f38b72248452a82f31bfa27cc4ec920b0f0a31e417a83b885e7248439d81231ede094c179883102420ef482392c293b324846fe89f324161e1463c82f513b129562dc892105ce323c3f8920b13e619a428f954f23a627624f9c9210242299c09449d99242327c7048c7914aa007a0edc00f17021aac02789210d4a2d6c5d08b570cfa29b46c88ca112622c0c0a083db05ce323c3f881db24162e2c6d289d9051227cc00f826da4aa049c9118a548163003c5ab867d166229b43ee888b181a013c6c8892d12621b941ed85850a822aa413684ad01612d6e0078b8117422d5c33e888b174a2d9c9bd8b3119c2003c33e8a6d07b6487490385430dca158c1a34b4b94ba29845268a510f5243ba0b5c63d0c8605ac9144b3991f2375c1b38afa9663061c3734b258b5e41ac31f4b0f977a2bde5898dd716292a5638e871f15292b3e3ec91e6958f1f6431891e68c7318e41cd40e9801e03a255ac00f11ee3c12555c59b09f92a1e17a8bd881071fec04187f894cf1ce4ab68e5294ab34a40bf817b0cd255946a649f39a52311c64f93b50e7204a24f6c00f167e2d0c5a29145178a0d7c3e88bae93171e941bc802b121a07ec0ec822680571e947c786310c561854563898b163e165c59d8b37166a1e9490e84c309fa12b4015883d1387247c3d284c309fa12b425f92a5129219ac76f498b8f4a3e3c1c98440921b003c3158b37166a169c3188b3b168a1e941bc88e3167e1eac5a187d115e2243421d8b1f243a1ddc7e2490d8c6218ac59b8b3506f222041a684bb097e03241ab88d11f62030401a434d91022cec3b5883d240a2d1a0c6c8e30c0a3e3c1a6898b03f6243485b8101110201f40c691e7137716747d8490d81b624324c5c22706a63ad40ec890d958e3c34a8e434d9f1e551c56390b70b2e2b4c1a685010936089c0ec951c91c7080c475811d0e561ffa460c1cb1d8d18d60c38634915f1f9447187e29147246c82748a18372491a42ecf4515691ede1ee85090c790d8659a866d16750d56168836109ea38c46db8c8b035e18fc31e809902ce125c49a89a7180e0d5408847978b523a523c9c5810aea1c3222cc24b12460edc1da88dd05ea50a45f884a308b11e265438b368f0b056c20847058e763432370cb7b29022d4203ac07507791b46263894f133e0342300c18518b505060a08b308a13143c2848ab88af33d8c40087fb1c0a15ec6ce44f9858e0a1a278c99d13f208ec86b87e689d321749cd445ba02211aa1aac3d706190d1e2fa920280ef1b84498404f80ee013c57b41238e76392207ac0df05da23a4751861309be1e2483f835d152603d41a381231f39013e0078b75009e2ce41b384f8812302540484077801e2dd40278b3906aa2c3c03b8b6b1e662d2a1aac00f16ea01dc0278d5106aa13c40f28b6d08b62c941f9800f16ea01dc0278d5109d113c61b7845b164a0b9c190845b164a01dc1e083f31cb62dda22dc00f16ea013c59c8cbf15ee116c1af8365161e15e41728077009e35440078b7511ea1e942788cb318ad13c603b804f1aa2003c5ba84f116d915e60278b39001e2dd403b8cbf15ee35440f28b6d11ea13c66eb8cc118be2dba274c8f51bae1e9405f8b6e89130b9487383ad0911116e00784f916e910361b782e521ce0eb422d43fb89aa007a1a7c0cb1bb509b62eb85df118a16b405e89990faa09b4138875a82e723fc28840e185ae24d2027c04f069e2dda027c04f16de03841fd8b5b001e2dd40558af702e610340bf817d11821eec47c861509b2305a206c04f16de03841fd8b5b11d201dc36a84e11ae105ce0278b6f01c201dc2068b7312aa05cc36a82cb0f823b520b9c95501c205fc0b98bfc881b2db40078b750f5a10321fdc0e100ee178436840e1809e2dbc0078b7500ee2dac27483fb16b6038410188f50f4a13c41088a2925263302278c2031cb200445f080cb09e10386274800f16ea02ac0708af687f713a40078b7511f2013c5b788e901562bdc0078b7506be0d8c587820301be0fec98d85bd25ee184a27cc8f909d301dc5b5800f16ea) (ReplayFast.packedGroup 6 0x2f8a4f7c3851ee903b63e980ec81af1f1c06b4027804e27ba641c631271931e686d8140950b009c5424c5b886a48aa244c36f09112af63df8abc9463246c51840ad8e6202b256cc7c715b126e61b689b8835300940d44c5385da3672553c07b154d27a643c89e887f30db41fc46f78f721bda1bbc95706ed313e4759220988f21e46414c238e66339a2a7c8d70a9d12862a584a0983f1f4cad240179246005a097c7b9025d08463dd821097731f647c742bb80b60aea418c92310610d361bc834c8247248c09147d1870a1f4256dcadb14cd07b60f68aa8976b1cdc891440791d2101a2dfc5bf1551295e52b87f096cf1cac9c14ae59bc61e1256bd14f16892b3697d89f294ff48b458d4a2fa3720502509d34d0711270e56b8a54932b4ecc52a498bab4e2c0a4b1d3eb14d92436a1c82f290c3544c3f847bd976a1fc23c7cbb90f0909061208b1a8eef34e453646618976443a2becbab00562d0c2be8149166e112c330934c8cd32d0c330c7ab21de2cd22bec57d0986112c9a687ab1c5a2d022bec44b269a2d043d58e2d08964d343d58bbb175600ac5788639166e2d04144844b269a2924195857d1b5118e636085bd0f1d15f626385e3189a0b5c16a857792b24792225c02b06a72eac08cc35f00eb18c461e82030eed00ae5d5835f00ea0d9c0158b3f02320a3a1a6c0df0d8216f431c428f8f8e112a08ccbab00ea0d9c0158b3f04060d7c3e08c471816326c59b81191d6906369428ae5183d01be330804e80572eac3028ba71ba62eac03a83670c0a19a403a8367175618145d3857700de01d45d5828f03f60d9c1af807d216e2cd43028b37174e375c47a8b3d00560d3425d84bf110203247d88357075203044688acc80df0a3c5d581ff00de01d41b38605174e15dc5d5828f03f601d41b3835f0c0a2e9c6eb88f5167a24340c6428f80ea0d9c5d58605166e0d7c2be8f8f0f7a0d4c147801f0233046421d8c2300062c7a147c35f175601d41b387bd06a615f43028ba700fa42dc147802b11e90a3e03a8367175618145d3828e8f7b1814334cba7019604ac59b8e0d166915f63028ba70aef2eec5a1407597560d7c5788af90cd22e9c57a857d0aee1ddc03a934c8eef04743e38947089644f451746698c0a2eaa31cc8ed0406251c1a988dd0192137c98387bd0c2515f65d58203269a17845d3807580ea2eec58045778aee4d341b38075160238cc57945779756036c1af811d128d0f16334804e823317845d38bab06be0d9c06d8119167e080c01687c112d6384c4a383530986237c0bb817f1efe3abc027411997560d9c2f08ba706be2cd414780db21de0464486898b03f60d4a1d4c4bb1a3504663ec81190c0a2e9c0c6828f9bae2cf208cc7d91f1e30f42d095ad12a60ea400f407597561f647c7934d06be0a3c03a8119187a1684ad68953210a0ea62bf857d11723fa462e870b105a35ca08ccbab051e4d3403a860515ea2be47fc8b670fb22bcc90e8e0d0986032c2808bcd0b0a3caa03ac62b15ea2bcc2d38af10c622be40428615147a222c5d5832b06be046457f8e0d189a418c065809b216623d459c8dd721da131c03a8aef05be253c483899f132a034405e88610a6a176c33d856880eb20f426382cf0fb23e3c1958393123e0b8c0d183a90ed634ec3b684bb254a3ec44508074875320f4467872f11022b2c21d80710b2e270a08ccaf10c2a2eac1af8119167220b448d87d90e5a34248538d3b03b212ec9528fb12a3a2524060815501f10466416862b15ea2bcc2d38af10c622be404286150fb2487470688f51672032c3bb872d1a12232c69d8d2d03b20ea41678fb101820462147caf118462eac3ec8f8f078a0a3a225c203023a29fc13d8a6b1d810f161e28bab06be18c461e90850b2a18c45d5805302922bd4611835f05463e7c9c68501095a133c2bb844b185a547407f80b715e6169c30c85da88972bc457794832976106c8c3866b100a1c2c3868963030622f41578452878b2eac1af8631054630f41e2908485471f643e991c28293037c36085bd0ae21e3c66881ff1426307c15182ab11ba236406484a31005014e5788c23269a2eac1af8aff00a6013c225814911da037c36085bd0ae233440ff8a131a8a307c2098aef29060b3c65086391899112e5788c2317560a3e302844a82930524029caff18464d340298c4e82932bd4611934d009e2bfc318814909860a3c627cb01249a098a0a4c6b91efa23cc630405395e2308c9a68bab06be014c2258af52b9656b42d0863123ce140c36285770afe3174a0e86610e1a052402e8af3097e18647dc444b95ea2be42258af280a7014c3024c478f82336c61fc8dd1db1308e5828a5506ce2d1a60fc8ed01be0de41ac4bfd9b8e299c5818c2b05e5082e46e88ed0e6e082c39a8bfc96e31cbc39880e28eff1eac3bf49cda4262eac0a08b450f0a2c6c55483c309ea36dc5b8839907de113c04c825f03562732606c0df142508be5cf822f14a9301645e88b9058625925fec0e306b92fc658e92a312592f860f8896c97b30f0c1cc400f801e41c25dbc00f19a92ebe0078cd881cf003c0734bab801e3c425d2c00f26f518a600786288003003c000458f801e163a5d0c00f213d08660078218822f003c08b4279801e09e25cec00f1b91296e0078a5a9733003c6024b93801e3c12303c00f0c0d))) (q (q (ReplayFast.packedGroup 6 0x43cc69685a713e608d42098d3f114e0bb494242358fe234b42d389f300be050411a8aa9149e08d455487f11a5a169c30289f2846b1fc469685a713e61104007838900be0504581873f19ce227c4098811100a0cac11a8d310ea20cf419a8cc50f4a032c1af84c313ee2eac315810113ce3fc48a086109a632d1435a85ab0b5a003c1c48141160629b40f8896d126a11ac4e5867f225e306c2b3856118c21e944fb8b1b030e1ba24fbc95505963e6c62142358b4e27cc2d585ad100a1c6c879881314da08d44fb81f1126a48f24fbc15f067a0cd4065835f0c5634fc85b4235a1e629b44bf85a70b56204466284cb13ea27dc4e3896f107e144411a8c1a9a5b3f2458144418fe21104581420b92aa54d207ac5b901ea350421c887b0416313a523c3a10fd6041428283c48faf29b448180010bea07348344613974a2d1435585b916b61a9447487d71f82137c3098a4709be23a43e08efe8faf16e469888e90b72238439a87d7296216cc33186950d26439c8d4805c80bf2014581881110261cfc44f8ce70fe234b4220805e9a831b3c366801e9a7f255469a4d39986e34d648e894312821a4c6374d0d91b22502605c7bf18152f661a689f2879b0f342354a359552109c5ec8b1a898b255451a44418e36232c1b4c5a7006227ca02fc8051606201c40888130e7e227c67387f11a5a1c6c5a28a6d0712003c61b891d06d22aa421388cb098a0be402f8b1b1a6a11044b7896d13aa11ac1e381871a1a0e62220c239088134d63a78f4514591316554871b2052232c409881114da1e14262896d15c211ac1e690690e9e1d440f589e51745131638d8239039a11060f881b486d31cfc44f8b030e36204c3f888051022339c6968c37123a0e2422087851a5e232c223832b14da1c6c4098c37102220141b4823912aa34d44aa891d098a1a4c4a04d35923a39bc1cc49e194da0da64b7896d13c211ac1b4901e9a5f18145c04441872631342d285a713e6110402fc95500bd34b6581871b14da232416987851a6a34b4169878505be0e4c31482e116061c6c5a28a6d1a5e34e43528ba50b7240da69ccb1b07120e4c69c85b9088323b417582a708823b8475c4d39968a29b44f989d9243a43b42638ab89a6b0b4c3c283930c520b3c38d8b4514da23ac69a8d2f1a720dbc4a388e10b722a944f989d9041254bc7064d3991d61a945d285b911c21f5c39a80e31a6134be46486ab1a5d34a669a82d30f0a23245a28a6d1a52439c4a0866b0d261aac67d4d3591922d145368b5b123a34be3368cfa9a5323245368d29128534b64aa83fd00be34a64a58b5b123a19ac67d4d2785a63f22692c65f28a6013a690d00d17f653243314d1bab9a013a5d1c78515522eac5d14ab1830e06145584d0d88a608dc15b4cfd88360b4c1cc9361063208e42da89b299f733ec287863c99f7232c88182df136533de335893d18111f6e5a187db1681339e5818a67100e0bca671cb63100e2d7a44ec89d16a9251e39b873505ca0dbca8e89468dc72c0c4048a668dbb1eec1af88e317551ab629e81850dc61b74481863d138e1ab266cc4cb13ea27dc4a781ef107d33560c3808a84b71f341638c951176096c0f184f884b70a9412d416b820e313416e850902d5332e3c288f705ee2eaa664c6750b523ce2660cea9003d0d1657c83450f0932fe3f889f3168a19b476f4cbb960631ae626838895d3233446c88d701be2f1c5748ea2988323ac39b82090ffd150644a8541113115f648e8d76854f31ac15382ea889700ac5d5857d08962cdc611cbb90f4d112e015844b167e15f4334835f0bc21f6427586310b42479c2bf84cf1e8e317461185e114fe42cc59a4c238b4218c43ec85030bc21ae453f8b3100ba23d425f87a916792cc60cd86910e1919a626184ea8afb2eac225802b0afa19a459b87a799a20bda334c669167d1b4e31884fb221e166c2ca8a33254a314a2bcc8c50f4d010e14585788083010c020416b919205aa341c68316610d2646386d28107048c041434386860d22131c80904c5249e4748c228db3015c62046378c6e1b6236ac637124d1a8631b86d48d3b18dc350469b8c6e1a7200cc637003104b631b812c8ccf18dc34d45c38c6e170a297c6370a5d14a631b85288a6318dc298404f8cce013a32fc65f009d198e331804e825304a40274207840e013a290c521009d1a5634a804e8ca7194c027411b8236013a326c64d009d0486090804e824f049c02746558caa013a328c651009d193e327804e8a37146c02746938d26013a367c6cf009d1b1e363804e8d8b1b1402746c38d86013a348c691009d1a3e347804e8d1b1a3402745258a4a013a366c6cd009d145e28b804e8a4f149c027451f8a3e013a552cd29009d16e62dc804e923b24740274925924a013a490c921009d2a56445826c8f4f231c54a467180462a92034c67500d115e612f867087971e9c708404785a60f2a020c041008d08661c2821888df248c2bc403b88de00ea01bc7c7006d181e1368606997324a48504bd58b522f5204bc95f012d32b68de87f0993f247c6934b4b969629b2647c60513b1020e491808299171f347d845698a7a15a263dc5a918f50d261a48cfc990b1ea461c48e780b6239a570c02315c1195e475865695970324565442d8f9610b201ac0c90069018e6b28062932f0dbc4cb4be38fb2) (ReplayFast.packedGroup 6 0x1bd44738d41045a091c05283b1078a14143f540a5814a233c65340a5924a329c46e80a50771013602f82f30116118458187f1071227ec2dc80451aba1e14492800f14aa013455482ed085e0dcc47683571a8a37945b880e501c6350453b801f0a42048426d865f227612aa026c80914da313471d80c5152225b44ee87b31e89011602f82f30116118400783890fe22d145818141056e2aa4022842b0e4220148ce88cb2052109c5a28a6d130e34d44aa8a67101a202c0268ef1073208dc11c896d126a10944c2867f026610a2026c427100a0f044a486950d2601740f188e7045a0e8409b8425134625b41c681f1246101160a08aa9084e1c841798b4514da201458d85671252261c81488cb233a291c02283c1078609c41e3894912861e1434a869312d2079402e888b09f228941169016808b109c7788399008a08dc1328239101624d4026898508531ad42c386e8856f050402f82f30116118458183890e421fc45a28a6d065610a458d841b2052232c2d685671252044c1cc839b008a08dc13282391016253c02689c108a607d44488da882270f041e190430f0901162d68399073608dc132823912da24d44e98a21134e0adc4148453008a06140894a479252201433585470cfe25044a489690782222c1cc82651449159e52a867d173910a60a0805f05e6022c2308b03001e1fc45a2842908572954371867d104e2db2214c7f1071220144fd88ed088e0cac39089871a6a2554533880d101631342d685ab0e921e144f082390fd6291c209842b085220fc2b38c61198a1e940f58d7b11ba3cbc0644a478b72291c3668d411452303241fc83f0002280c8e8446196062ebc1c440fd8b72249417688ed0f22449c0528e0901fa350426a846097df249489689430d264a92511c72f1f5d27ee9e689f2930f43cc48e46838e561eec7d6456387820f648c58a5487ab0f541eb8a248a8b1e1421ecd9116350e9634a8c1a86074a948c5408b8fe2017c179808b13b20c0c3028aa905a20e763e88784864b1344330431d8b7a10f4306426b8e623b3a0c3c72b0f7223a44e4909509b20c72068cd751755022e18188c7059e017c1798b45160629b440280d10ac62954045866b0a8e19b433f891d0b7225244a081bd12d2003c4458a2504d609941e085b9123a2c6c3f58bef0a0a0d7c0278105073a05041f983a520fe2eaa045c05f0ac603441818b1b05e62c0c0c3808b0a8a0c92338c5b903790c9646485d9016e0b3c5f7835f05fa1e140f283248a8b0b3c135c413250a229a0c3c8c90a8a175a045ca551636231c1798b45100a09ac3c2808b111625a44858d290281022e5368829144a288c0c389fb011509ae52a88c9168a29b440282d305aa0b5c135888b0ce109ae0a0891f168a25a45b58943254a09ac3494671aaea28922b1c3031636017c5a2867d1b222d1433e82cf05e61e1449883c1243d09aeaba85d90ce2175a068c68301a21e1402f8303160629545d289f311920bcc5a288050ac6279c135866b1bf1158e4f984af14aa231c1798805028218a4655840d0ac6222c40689691a51158e1798d3b14cd09ae2f5856313ce242c33589690bae222c61d856881a3017c52a8ba513e60c0c58d88c905e62d145818a6d100a44fc1358a05084a12bc06885eb0ac61632068c2d30282247c5d289f3168a1b9429a866b12924a9416b82d505a2232453685eb0bda03444cf894f098e0e2425f888c895f151c2a28e0a884b2034405846a84d70b445d28303163627cc5a2913f05ae0b5402f8a6d120e12bc1ea826b130e10940c28452930f261c0688ed0895f0b4c0a08a5514da20146928a250a8e12ba512c049144a20a2692c88b174a27cc5a28b6b0cd62a82341cba513e60c0c58d8b45160629b440b88150d061f544cc91970cfa1a0c3c28d2515520b7405e8df69a4b19f41b78d308607017c17988050606050431482d30f0a32ac6928a551a321b8a692c14105a61e1416785f895632474692430395622aa416883030f092ac63f8805f168a20145278ba513b22ac46968a550cfa0dd4698c8c9118e46042ec893106021e12696c925149e27cc17983ed128625244aa866b0d26299c2068bff95421e12558c7f1168a19b45588a8b020a03d2558c7f1149e27645818a6d14aa202400346678bae12b47b0430380be3574179429585a235743c24235923e199c492412d8a0a197a07ac8c917fd029609486510e5e238202fc8050e7e227c673805f0282247c05289551ebd029611a88c900be05043f88b030e7e339c44f881310221c6c5a28a6d100a2c6c052812d05a20b5416b8aa91a5a0c0418182fd01762b84300844f08a21f543b2846b004e26244d089cf2252034461a87a51da21fac4f9850f0a16123c07a8ab107120a546624d2d968a34b433f8027191e176a696cc8f0bb104b63c283850259306e349805c825b017c0a0873f113e20144f383f3046a0b3c48f83210646101422089f7284a0174349812d0032030a4fbce6d1c122282220c07b1142018a052c2cf02822c0c20988a708821e144f383f306de343c547814f06420c8c45081b9091201ec052812d0d25110658d841311920b3c5a28a6d05aa0b5c220928513b111062128423088223c4aba846a888321acaba876508d6273c483823b0a16306a11ac73f113e017c0a087f11606339c40284410712)) (q (ReplayFast.packedGroup 6 0x4dc52a891f008a20141f6895712850b262d08e7084b747d4062416b9c621e1209bc13713e61b8c09e87cd0fe219d40988045100a05ac3958b67009a11dc00f85450f9a257c165819719da32d20b5c6e30fe219d42d48131072601145818805071231dc40b8aa914da2c6c49883dd018a268c0b541378dc604f43e687f10cea2c0c40b85a902622aa453688050d7204dc1c48721226a1e1468c8d5d04d61cbc58d808f119624c416d87b6826f1ae43f886750b522aa44028b670f0a0b4431e87df119504c6581825b14aa205440b862902821fc45548a6d084e12bc12d8a55113e15bc314814115522c0c09882c911961c9c39487e10e561ed421387f114da20141d08399026e24ac3b580c5095a241c04985dc859304c458182358c5231aa098c25b113e0dc4022856f0fe220142d285a713e604c446a88d9094608d41dd87cb05910eee4028f6085931b0c3b6819f12be0eec02e82c92b6e22ec1558c42894701143f885a713e61b0c1b8856f0d2216846f54131808a1fc42d389f30d8616940a08aa9084e096c52a889f0ade0dc43148b0314da201425188cf0c66197c33181050c9a322c09880c512da08e41d0464d8a963d82319c68d0d22322a251c5a713e61b0c2d284a3078a198c34682711ea9128e2d389f30d8616944af84a3033a1a4492744a3a3d2333a138c4a32151096e1b880450ade257c31487f1100a096c5d08d3884b705045548371008a109c402856f12be34d431487f1160629b412d84af04e2422212dc805008a0dc42b7895f0a662414637825b1dc915be0a08aa906e2339c02286e314aa1fc454b891d1606299c3148a6d084e202c40684af8b5240a446587290fc226cc1d043718c5205043f88aa9160629b458d841506e21e145d583c3095e339c533873f101a202c19a9029203e159e8d08a88895f0dc43c28141095e151e0018a54895f01144028953095e137e48e868f1281136e17987cd04d61db446d88dd0e5e3532257c7f10b5205041b887851f8a050458d83710f0a0f0c55484150c522c0c3f0839886e318a43f8804506e2227c5d08ce7186e15f21b8caa9028218a43f88045100a07941b890151a320ffc46a88db163629541e48b0307121c8420a89311b4e19ac5c086c30736041433143719552050458d84150c521fc40228b03100a1b8c52a8b6707121c845d788cb1702247434785a50d8625248058662846b18cc0de408b97f601ba02fc18713b1011602f82f3008a1cac3f88b45160629b44028b670f761e1411a86e314ce2954406880b0ed6022c58d89690f86247c5ad891d028219b41e18cfc8117017c17980450f761cac40282350dc61dac256868304d629545338b670f0a1fc40458141123e2dac692866b0aae23a42de81bd00ba1bbc17a8de90d2a126c12685a91732175a045cb03046a299c402805f008a1b8c52a837105e61cac3dd876d0ed61a0c135880b16ce1e1404584af0f760e2c76644af9606072c3f8906920520bcc3dd872b168a29b42148aa9095e23a44f983cf0b4e3b4406780cd0cda041c02344af85e61cac3dd8429155234dc0f5833d019612ae25d812508d3066468f442b954a197a214c8eb040634da1b8c2f30d061cac3dd876b04d6104c3dd872b15b212ec0928aa90802109c0a082f511f508d602f8045046a022c1b843c78cfa40ca1b8c80505e601345b387850fe22d141b8867d078e0f3e5a28a6d13e62e9481943c7968a19f416582f3100a2d9c3c287bb0e5611dc00f893107820f3c0a0843312290dc616582f30f761cac52a84c5259a25543b5870910f234d43e184ad09ca235c5418cbe846b222c022805f05e620145b387850f761cac0458b1b06e208d40148aa9078e23a43cd83d583d63a821e3c7f1168a29b44f98ba513b2169c89f9033095e38c433e83d50352389211ac2af16360bcc5b387850eea1fc445583c71552229c5d58887089e29541e083c31286252c11a8140878f2d145e184c3243a2f621b8c80500be0bcc022804d11161eec39587f101162d141b883c71186259484e826b0ed6072c450842911d6080c5e1849b159510a617987bb0e5620143b584ad12522c6c5b3878514da2aa44538bab066a07ac18583c107860f540a08547123e381476f88d305ea27cc26f8468878f0bcc4548b1b16ce1e143dd872b0ed61db427281cb0dba2f0c55488a7066a454c0f58a551fc611a21b8cb1b16ce1e143dd872b005222f455488a70ed613943ce81eb224901363dd872b10f60804160879d117a13943b540458fe2022c02f82f3168a2c0c4028389001e1184022804d13f60adc52a89650dc619f41e382c11c2e0dc21e3cb450fe2003c581838913f60bcc23082b714aa10a43e6867d12ca249462182c704ae385c1e3442985e61f3413543c792620bcc5bb82e703ca525470243718f9a24944618c4311760aac15283b5076e048446e89ba856f16e43908bef12d21f3413581331a820b0413282b70d2a1a4c49e805d03c6090c27c42b7924a462c02792a50a0a12742a487eb05ea22f411682ab077d0996326812923161cbc1b892a482671f34135892502660484094872f093a1dac64585570cbd04ce3e68663078a1a54349849d0a5656ac02e856f014b0b1c420404d900a017c179808b08c201144928b0307121c8400787f113f616e402683ed23161a54349805d03c6) (q (ReplayFast.packedGroup 6 0x227a0bac17506b9031606289f283bf03dc44f880503be405210bc8eb09ca1e541ae84e719e5077e07b889f011605fc4028045011606ec07b889f042e33344f982810fe2295403e807b11420d5c73381df154a031633a80c486af01f4204841105da2e2c89b42179cd2085c24d8bc2842f0a040bf88d70f6a1cac69d8e0f00ba09ac01a417f8f6a1cac475821682e32e84465416f923a250207bc0450b422014102804512a6343404588eb01ee22fc4618c9b0f163a0c388817f0ec103de402804512a608141ab808b0582007c07b817f02fa197207bc71102de05c432e40ef8e221c2c07b80ee86af166443c9106840b0114402820506ae254c4f4804506ae1a3c3f88ee516060814335808b07120eec35c82bd13e50eee390825d14da0e841d8d1b102810e862d48c7b19f50d5e0dd889f011629543358b9d126210b45bb42bd81be0cca12dc7b51cd64052102c045040a1bc437986a50cd62c0c53688050fe20d5c3618cd10d9616a41d08ee504ba0af445f88c319360e2439087cb04b60bca1d0c80525fe06ec44f8a55173a4204152933486af2c0c022808b03762c6c10286a507421fc44f985a70cd629b40628ee506ae09741798ba104b7204412d40c596061fc40dd8b1b0116031452a43a18cd61a3c1d082e88533016c02b869c840b081414c835714aa27cc3f8866b03762c6c045832b008a2c0c06282e91b2224c43c283c123c2079ca0943a194aa32840a082ed171624948998127003e090c62983c114b503162d38a6d0d7232840a082ed171636443c2893107820f7406289a3210218fc31e81050fbe394446588cd013a04440af801f05420dbca5a832286af1fc44f981bb163601145818a6d12a61a3c772869914f609740a086b908360d5c3c282d318f612ba1abcd7703ce23543e58c2e85331fc410289f30b4e19ac0228b0314da227c1798ba10d1e204440986b904b70e8467d8140840b1fc40dd8b1b011601145818a6d040a227c179868f1022204c2b888d7236235dc0a0878508360b4c257420581160114402825b040a33344a988890a31081604580450c463b944a988050ae2037c46f85bd040a184493184e525fd096e04587f10cd606ec58d80451606201452a83b105d20d5c00f8289173a2e2c12d82a505321f2c1dd87031175096e536825a87770a243f88a6d100a1f2c12d82a51af9096e2d490810d761af4478825a840b23b41ae820505520a6c2de860d0e021bfc45f4357811606ec33580e514aa23b45ce82ed17160d5c498836d16ed0ec6335805b00ae35fc34e83b10c462aba1d8ca55003e2e741768b8b048624949fa43ab8e561ed432b42e98d1a1a4402e42878a0215fc8f3420b9f8a1e120ddc1bb008900461018010837b257c252413788ce11fa098c5990d8a1c42056c925024e1b1c1dc88df0cc5022e40280450262022c0568137124a2a5c52a86e312be1f341658e2f08ce1d2a078c5a5118a16b42d5865f0a0a1fac89781ab17ed02b6045813702620114402889f19ce1a3c105408b82620114045889f2362339a045caa901161e141688bab026e229c58d8b0302621fc40228a6d100a1cfc0568a550d1e46c42b18a67101a202c19a9029203a159a056c78505a22c6c5368817102a2ddc75089132052468405d8a88811704dc4538b1b160604c43f88aa9008a29b440282e706e2227c52a86e3011619ac346869123a601740f39015064e0c841c480b706be24c414383dd119203145f08334811720140228131026e0dc444f8a5505ce2c6c58189250fe22aa4536808b0b4a169c4f986c3037a198c32f8389001e47d4062896d03463d1409487a50939022e4028045026204dc1b88a550dc6227c1738925015a022c05b832705d2079c25189f6815b2c0c4028045026204dc1b88a55102e1b8c44f82e7124a0e4c3f88aa914da0f048e9859f01e212fc7348e4f0aba02b41c48aa50a363134498812905b61a1c1df8663018a32f40dfc99d051208ea078d1d30b3e249411683ab015a152c027806f11b62a9436386c503be06fc9c840ad960639a42ae8389001e141439087ea811720140228131026e0dc452a86e3113e2c0c49287f1155229b41dd8687152202b4116808b1cd2393c1c4800f154a1c84626802f090e03c43f58505009d022e58180ad05ce249425e80f11c12394448b8cbd011503c617389250762048409481270e62077c1748f59048e4e4419094df01e201742c986c50e1912f63978d18815b0b9c4928aa914da0edc03183bd122e02b40948487005e31341c487b51cd2126c65b43bb900a0114098813706e22954371889f05ce249414383bb076e018c1de8917015a128e090812900ba146c2cf84bd0ab90eee1438805008a04c409b837114aa1b8c44f82e7124a08b41dd90151cd206e44fb81211fce04a21ddc13714aa2c6c58187f1155229b41dd4287900a0114098813706e22954371889f05ce2c6c58189250fe22aa4536827303ce0a1c80a822d07770e240078721189a24c416d82dd07ba03142ee87eb13f2241c28590d686e31a3c4f3413782621fc45548045160620142d4813714aa0dc458d83bb19ce299c0d4878513ce19ac772869703ce472c05b85dd095a14ec3b841a98b52041c405880d05a22dd44658ff3203a2b840d4830e877704c409b8a55074346c4022427384e60af470243718262) (ReplayFast.packedGroup 6 0x3d9a1abc24d00e22eac3188d5b033e0d7c1dd835700f60afc10081f923da120c58a8f6712ae0c941b543578c62356c0cf835702fa33448f643578c62067c081835720da05642048ddd04191026318819f006207f4269803d23d90eee318819f0206356c1dd8b150f8e00c413d850323da0a8467981590aae1a7417443bb8c62067c081821b058a0a841b587d31bea1404113850300ba076424d80c08543255c7728714843708a424187d312ae0daa038c63106be2eac0cf81031ab605ec8f68031162a0a841dd850109f60d5c3e986c919a20dac03882bf12ae4cfc10d43bb97560d7c2cd8595003e0afc038821b845208843e98e0f06d6255c10d43578c6241b428084fb02b21f4c00d8cde854318c41af8bab033e356c0bd91ed00622c5426884d50c063d9c00f8071057e285411481d909da0dac4ab8712849b2eac102c74b1ab213ac40d89e482c7177c2568a0081df048402740a98db600ac0b1819300fa0d7c2c291ab0b46154c102817d01f201646ee801b015202dc75284f702f22184974861b1bee23d433687ad009e243446a80ee840b218430d85e1049a4d04907806e82c7058c2b988610b0a1b6c8d582050c360936430835f241e1ac46fc86eb0cd6060caf2806e82c74ba430d8163042f390448641638db600ac00f82bf0b4615442a9805b00b2178436b94fb23562184974835f0c361f4c0b1822905520a843fe821711aa360210bc0e70fa621842d38217024a252438b83ed2be1085e430876b11b6197c3368e5f045d058e36d802b06be33e4102818902c5081630d85e10db6032c102836329523832102c5e101963fe47064189897611a407641638fa63b3439586db02c6234444694fb00fa15d4561416399f21f4c39586db2356307c3b184691b020172089ccf91d9a307c256872b0db6383485980cb098613f48d580ef00fa3aa42ba8ac300ba23443b1846881df1b6c2ea40b38a861b9437584b70cfe058c0c4408b88ce0ee2014c7f1160600a43718a5501de27cc05983890116247c48e81410d72299c39085a7101a29b41d08117042d022e4028045011600a467386e314aa2c0c533880d01de27cc08980b307121c841958a6d040a2e2c0a0824d0cd61a3c14dc6b9074109361268948840b2014022808b0052339c3718a551606299c07780b307122164390832b040a1a3c4a4824d02824a9425f859b0aba141428d829b045a1faa14dc2ed077e1174094424d8712216439089f30b4e29b45c08fc505c20b7c3c290e7097e166c80c855d1b52045428289590fd6271411b81f4840b2014022802919ce1b8c52a8b0314ce203407789f30b4e044c059838910b21c8453686b9189a0b3c1028949049a05047e283a105c20b7c3c2867721ce109425f890720320452126d2a5097e166c2ae85310fa61272102ca6d0cd61a5c1d091030282041495283b881672014022808b0052339c3718a5502261cac3dc888d0eda12fc25d80b3039608144ab8a29120a3b940cf95b6840b050458d840d0f0a1b746d040b38192247ca1b8b8b254a25241dc84410d1e1a6400c80b2822700a4673808b00fe044c0148079160603bc5338ce70dc62954045804507121a7c102859513e6169c4028141062e0934335868f0de61c1c38086b90c7a14142c184c30be6032c5e6424d82821c842d3880d14da20148c589e7254a1e1425f8c9f0a0a145c35c8c4d05aa0b5c31e86450fd619dc21289a3133a0444033823a840b2c0c1c48721005201e407780450b2a27cc2d38a67101a1b8c52a8ce7011629b44028205049a2e047e282df0f0a552c25f90190aba045428285170d7225d2126c72111aa2f444dc8784842f3134630867705c20b7c26389070849081658183890e4200a407789f30b4e299c405880d0dc629540228a6d0cd61a3c35c8cfa83bf1a3c48e842a82271cac3dd842881df00a4673808b008a201407784d501ed03be0148ce70116011440280ef0226130c4768b0309b2188c2688389019208140ef88db16e22abcac1835c840b13641c484c30f4a31820efc0c911da318408b88e104d616f2077c02901162c0c67380ef022700a4673808b008a201407bc62311da1f4c13585bd0c1e2dc479780e281df28a458d8b8b0282104c4768a67100a130c26c84d10712032463087a5112209ac0898cc501c6113c0f5948480531fc440280450376081401480ef01ee2954581873f07122c6c53691f51522277444587b302eb19a4630416f924a197a08dc9250252198a07bcb030712254c4a0891d11aa29ec0a0894b175e0b4c938878481df08140228805113e254c077811b0b0203da08dc59912a618c438540ef80522014022889f12a603bc44480f78b421f6445c40ef8116011444f8805040a01ec4a98d0d0b424bfc07b88bf055203ba07bc9530b424bfc03d8d0d053603be07780f70c6e23b406f835c81ef254c0b740c59b4e1fc2014c80501ee227c022808b0e561ed41dd80291cd2102447582050236237c06287951d06139c10b824d0e1903163f88805011603dc44f872b0f6a0eec03e8a5511d61e7c6f781b3018a2a9208dc805008a022c07b889f0e560d5c1dd81df00f622840148e69040a2f0c03e8bfb11d61e5424d80c911c2046c21d81750769046e36a86c700de046c8f4817706b910262d0804480531cac01443bb993600a21abc0f70c5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dc1b180e7012e20145d5835f057e1f4c22f88c50e422bf40188ecd19f22bd400f88850c32064c04280cb245e0cf426981eb190102160188af50fa632a407c8af9010a02dc08985da88bf4ba401e83630fa60d7c46585a50b4e2b3447e8afd0f1e1dfc7148894880318ac20384a30206007c20481571af10afe40282cb107a2c14496867d15f224bc1e09098826f025c5d5835f0f0a04dc41e884d14aa117c0cc82cb100a3d3209bc097100a2eac1af840108f6258409b81930332007c81682bf14aa24bc5b783c108ce11f209bc40108f6258452a8785012e20145d5835f000624bc0a083c1026d12962dc866288f7100452a8785012e20145d5835f033e129400f82bf000624bc0a083c1086211ea252c40114aa20147a584a4895f48043f844a597561e1404b840114aa117c40280ad8f0a000c49681410cd612bc056445f88ce121a200c0971756327420084a508be255cab782bf003e05ec654445f9066025c2528bab193a066420094fb007a1e141688bab06be1f4c6bc8861003e128c4f985a71976117c01b44a59066039c5d5803d0f0a32740cc80790802211c53382d114da025c39f880506be019423d8b45055e0afc00f88612052225425189f313f63b442d387af019a041c4838a1889470374203c62b1d490ea63e991ee82df0b14142956e812f025c39f8805007a2eac1af816f0db60ea4533878505a21f4c4308407106632740738079033212744f98ba513b2169c7688aa1020e032c066867b205203e454290ea893b01fc01884d50c5614b428082af0945101e4028d2314a90ea60b78bab080e218430e87d30332025c974803d06c60d7c5dd8afd09ae00c467c8af51da202a406583a909f9101e04b92e9007a0d8c5d58c9d205a2c14073826315fa1eec60f80ed1d5201720b7c35f175600f40b7836315f2067c20380e7205a11163e985950c62040c7cf8f78880f218401e816f06c60d7c5d58af9080e2c1404b92e90fba3f4424e844508ff307c5d54407908e11fa0b7c097007a2eac1af8a670f0a2d14168819f080e32748168a5501ce01e4252838910c212740b7844580ba47f42c8906c82df1c8403f807d100a0b14142847b125a31343f184450cd619d42d2850502dd12965d58c1f0f7601742ac8c82893b36143624407968a2eac0cf809714ce01f4402835f00b2101c157849d0c6247b224ec35f17562d1423f8a55033e189c364849d0712217c25244afa4022182252c92d0cd61c34251c585112d12763dd84e101b1121e001814088ff01fc03e8a971b760192203cbab080e255c215c40118e1101e02c8057012e21443e98bab080e18c45d5819f00fa4a62203c07f0d9214b443e8406812f20145d5835f05961f3441e884d105610ac23f8097168911fe5d582cb007a0d7c1b1809715f110ae07387cd007a10ac1b18b0508ef348c430442b8f0a295479b84770d9a10ac1c4800f0e4224b43f1866b000614140378121028111de4f9892f060e2a6c3f8445d9a82197a220c5250ff110ae3958476884b0174208c1210cc5101e3dd8627080e23a492581fd0b7a01521c1c2e9154a0dee29286c50cbd0dae28f865e8393241c2384071820235b4387403d83922c541b5803d03922c543e3807107822eac60f872b064a0e0c58e4325880204920e4caa903924ba401e8217162105b606e81932a8e05b4367818080e32aa40e492e9007a2c440388031042e2c5210dce4710c1085e719886080e32eac10d819903260d7c10b8c1f0fa603b402e80710649085e554803d042d086e55481c925d200f41bd8b150f5636b410d8bab06be103631591db1d4910266ee8c28877718ac75280dd1af214b400f82c515a6135402e85510a010c9655481c906490dee10d81c9155200f45888bab06be1f1c0188acd06d6307c076872b19f2017475481250152258401b847e86d72aa401e8031042f2e9c0e4821725d1086e55481c925d200f458888610c3a086c10b43578c5616e40818c27009e102c8d584fa84372aa401e8b1110c218740e492e906be2eec58a8cf9155200f45888bab10c218740e48031159a52a499b80a9025e380423441c9807a0724576835f1756086c41e880517e1086e60f82a90fb22794165822b036e1f2445e89550b2e167458e8a1d01ae0174ae3819908f60fac7258b0683932eac154835f007a1f64165821b121a072455f42a993ca1f6416582a90a5a21e406b41c98fb231742cb80d703922c5210dcb111552187458541c99bae2aa203dc7d9059601fc2cb8c210a5901c67668cc0807b0d5c2ca824d00e22eac3188d5b033e0d7c03d803d0062037458a801f057e086a01ec07b049a2eac1af807106ae166c0328631033e040c6ad8acd007a072493087d30cc2089c0ec80a2839318c46ad819f23da05f49a080cb02061f1c2d9827b0f3e07b402e88d1119a31d40ac8662807b18c41af8bab033e47b45668aa9049a4ba41ab84ed044e218487785bf0f56076458a84d3007901ee5d5835f049a01c41ab859b00ca16543188d5b033e01ec00f80dd06d610240e4820c86d72eac3188d5b15520d5c2ca835f033e0934038859b00ca01ec00f80dd06d61f1c0fe84ff007a12ec0f685bf11e90dae5d586311ab62aa41ab859506be067c12680710b36019403d801f01ba0c969748b150f560dea03dc07b040207e48f69261064a) (ReplayFast.packedGroup 6 0x5040cf889300522064179847f091a019c867893080cf224c014881905e61cb4725814112462024410881f05a229b4223841308ce24c42af83e10bea1f5437c80491132267c4d48a0312e20a34033833d1c86094c04787f910fa0e240f78de112f624d428980990c85023e2828523011e044406986430bd21902246c2c507d2092cad9447f8e5a067c215846708fe0fa4a6e447f9246067c17484410a3e4aac04b805c8883248ca448cd7003e2a94363865e8857248c29286d919ae0e0a204ca6f0e66248409187f90a4a149c28f8467003e4aac543440790ca25e21b1c73310fa110210dc42b0ff102a601e8363010a2c1410d886108121f1c0188af5080e2be433e80a9243a2fcc76f440784361f1c2048085080d11ee01886312a8e47b215fc19f0c620afa204c21b00862eac192c0d700fa01ea042cbab0086086c01e8363010a2c0415484c4810b222c01e83631756010c04283c104c62be443083251c8d098e4ab956f12960b14772421b810a0f0401e836300862eac1af8afd08f64ba43c7821b121a470c4308e411c6643bc30a8af9159a067c4ab8ca90206252c0ac8408843700f41b1848d04c6039c01e836308f61e3c10d8baa84c711fc24a805d007a0d8c23d92e90f1e2bf40218bab04c62c1447a88610c2a2b447198159120a2be224ac03d06c611ec974878f15fa23d443086150fa638cc6fa8af88437430410d448d88f64ba457e88611c662be43e9840688f700f41b18afd010a0f040218bab06be0b2c23d87a50f5224341548c1f0a5a35e445e81990b3a017223dc03d06c602141e0835f17560b2c84c821b84362be222fc9210ff220c4215c51f00b90d5e4aa82a3855200fa042c03d06c6010c5d5835f10c202141518b05064a391c47a90ef15f21854566819f1952040c204815900b22412192c03d06c6010c5d5835f0f4a23cc3c78ae506ae00c43958c1f19f20c940cc8af5111a12ec0c480c101964d0463a869502b90d5e01e836317561e3c572872b183e0492151c03d06c621841ab87a51c7e0d5c01e8363125200c41514357807a0d8c1ab8af912520214203cbab033e00f41b1886106be18c42038af521de1e3c15f8ae4880f067c3188103195200c42048401088a470a1d1c44508010d5e6708860810b218401e836300862eac1af82cb010a426457c861d06ae338458243578596426457c89552b321214335818318e634d2042c861007a0d8c5d5824d15f218740428b0518de374c5d58955059633ba042c861007a0d8c1268ce115f1010e5d5835f010a010c165828a86130c243ad433191d203641d1860c85430b2c674895508550a2e3ec8abf050608aa0e6c6c909c2249ca1e81fd0b79044e06780cd0001012e4968a548087010c0428bab06be012c31881370102044c5b94137833e04dc425404b8086299c3c28a6d010a2434402803d168a0a2c02580e700f22e8471881cd0b5216bc4f990d529ce00c41c48bfd1576097c42e41cd900a1fc40e2ca6d0b4e16b42d589f300620e242248cc70eae28dc0e688ff21ad012e1458bab007a02144868043038a1e14402835f17ca012c41d891b10c20cc434a82a086632d141688a6d100a16a4355866d1d2a0e2401889f313b240ec68e848d11950a860cc8a67012e0a8431585b9080e0d5c9e586030cc50a860a08b4514da27cc4ec85a70b1e36f43e38abf1da21acc15780cd113622544ae858710ca240a145c03d010a243402181c514ce2a54018828b05410cbe34a80968543021454a803113e600f43c282d1121a2eac1af88cb17421d0c5f2804b033221844ec8e0b0bb619ac05b80f926820572145c9f304cf169c3f841c5968a1e141688a6d100a29545b9803113e607141338d23119644844978da51f1a16c4024830513e212d43ad426793e62d143a192070fe1071652a878514da2014890892f1a4636947c68049060a27c477b4043810a243401e8bab06be0d8c9748043238600c4089816f974e3902089c031033e18c465491ed2a8e05f4089904729ba570a089c7c70e1e1c3401d859b29ba2152021c085007a0d8c57292e91756044c073905b038a010c57c819f0c6204de4ab816f109e15541504043807a0d8c51e8085121a201409b83931b622fa47238a371856225444990110916099c62a828b034e161c4f5804309e104de51e921315de411451b85870b12232c6d88e47092a30ac44a8c3118aa08e40214113807a0d8c0428ae5175621840408780812f04846e2815d154a0304293804e810b00f409b8363010a044c415905d175640b404b835f065e1eec3188ecd19f253ec00f812f245e11a2197cbab03320d7c15fc1031d4a33e405184d30cc1044e042803d026e0d8c04b8bab20b6035c8f8408590c200f409b8363012e20145d5835f010a20ac816883325d2066458287d308022bd430c892d240219ac33e892115f22eec3188ca915fa47b49a0817d19f22a943314085807a04dc1b18a3d100a2eac1af80e702260afc04292e9118e232419782db05ba0cb43f1877f15fa386c0188af50c3217ba089c7d30225085e426819907d622c2089c03d026e0d8c2138aef012e2eac1af833125d2044c56684010062067c57e821715f10cc6165884d01ae14b40cc83eb1af1044e09b86191756307c01e8363084e2bbc1988ed118ea2be449286311bea2a5c4284085807a)) (q (ReplayFast.packedGroup 6 0xa45368a9f045a068c5d785a90cda0b3c18c863f0282041448f83ed0779068e5a28a670fe20e243ee80290e4229b42998f4103e616942dc8aa5119627cc5d289d903463b4483185eb0136131c0b941f383e608fe055878483e724743498a6707121f740148f410a0a013c0828c63153e1fc43908533088e07cc0a08b6b108e0bcc136875719ba539c0e581eb055e0e2c11041f394da08cc11c8fc513c225b41e68ef083ab3f140a088cb05a20084554414d923a25044a282850cbe198c60a814c836b149432f41938a9a14ba0bec7cd24ad05b66918b4481cf1c5c5ab87fa815b1f6411140a99242147c4004043824201ec7b78128806f00fc05689d9015200fc0568ba5168a2eac01b82cb0f0a010c1af83250fb20aa429682a3117a25542c2859d14aa000c0a092ab0dd6060c6bc40ad849a00da03dc9210a4e1ce43fc406990e207cc3a8403f975600dc16580a90f0a010c1af8339064a1f6415489e5007e00ec5a2852d205622f40a581f92b8e255403d859d14aa012c9438067037611da033cd05090d012e3ec8c1f00ba0664200403b8326128a01bc0a90fe202a401b803b1742243401480e702da1e1201bc0a9007601e401480e7006e29545338bab06be1f4c4308e5f0cfa2d140cf86311bea012c5b791ed255610cc056404b833e00f624e8400807702a401b8a5500862eac1af804b0d4a00f4335803b10c219f433a8b45124211fc0cf86311952019c9e584a513e500ee01e866b00961a94054803714aa299c5d5835f121a2dcc40c87c700622e940cf863108f61c3c01d91ec807b02a401b8a5514ce00f472a890c807b012c01b80a9007a2eac1af886100d200c415f8ba480d31cfc52a8a670f0a29b41c4885f05a2431c71d916f126211ac37c83071df23d9407685e7118a25b40f8878680971f74054803714aa299c01e878505a229b40218bab06be012c2f0803116e60e2439f885f10c2000c8638e3b22de11ac3ea86f91346267477c89f914223d940348b450cfa296c183830501da23142d5896d03e206d43c3823f00d6132a076c8cb2af21772034c1410fba1b6c23f86210b5219d46f080690bb1012e054803714aa299c5d5835f13e603b40cf8631195247b40bd817d009619acaf08067121a2dcc40c87c7007700ec0564067815200dc52a8a670f0a29b4021803d17560d7c15f838910c2169c33a8a8108fe0502025c0ed0c620d7c5d5819f23da01f4054803714aa299c3c28043007a012c40c82f30fa60afc396838928f2479c430885f0b0a392c0338141022e332423f404b815200dc02540ed81522d144f9803714aa1e1443089d90b4e19f43e285d8806f010c5d580ed18de00dc56f8861048a2434054878501ce00a45d0816d88ea299c2d485a7038a27cc0b1c03104d900de4308245121a2eac07680a9008612345a28a67007a1e141688a6d06be099c34a8037006210341c481830e32058c35b86b5119625fc66e416381da1a5402e804317560d7c1628245006e00c41dd88e70396243405483890e32299c54a862b02da19ac2468b4503aa1ba42c287591ffa17140b141d58d2a01740218bab11ce075448e8c6f015211d42c782930612390c00f4037975603b434a805d058a24741228c6f00861234054835f13e6169c23a9573006e163c1dd833d8612390c19e430991ba1ce409483bc85271a5402e891d00fe10c419e88dd1f2100de3e38ecd0e660d8c248801f006e2452133cb450b521a6c74a819902b20e2408180f9006218541334245975603b463780a9008612345a28785007a0d7c60f805d10c20664122869502b2040c07c86150c56099e0658a6313e5091639f8b4505a241bc4a4891d08c219b401883ce81db016c02c83090f8e0a4c0548245061200c44f9826717561f1c076805900763ab423ac0a90f0a00f4239cba11c610c260548389048a2eac076803d0f0a0b44021835f06121f4c48684731d2a16a43f84473891a247423989f304ce2dac2c7447380b2103423a89488777052c730430981520e241228bab01da016c02c8043007a1e14168835f061224741dd812512922184396847308ea039c29689fb00fe10021ddc309123a2eac076824500b6010c1af8abf08e62522184c0a907122eac076805b00b200f43c282d106be0c244868abf1d2a11cc23c85af077627ca184c1250e5a1182122cbab0152010c246803d0f0a0b4434985530aae21842d4824507120c2474a82f30fa63aea122c0a9168a1aac43087c7006213f412289f281db02a45d58043091a2d1407685530aae218424a87c7006213f45f689f2892b03b443086930b52155c02c8309092a02a40a08043007a36f42c78717223d12565d583ed1f250c26054838910c21a4c01e878505a243cc07340ed9756010c4a583ed00b601640548a67096e12b4076854b121a0c241c48a951f161c6405480290ea90c26486886101522eac021848d0f0a0d7c3e3803113e627642d3849500522e8418485da896f218425b80a91756010c24684bd0f8e00c427e89f3174a09164ec8244897b010c25b855d0a0a02a45d58a6707123e2c07380291e8112de5d580430b0a02a45338f8b01ce00a44a081172089125648d8733275e20045758226891b255c13191171b6a414a19ec24b2852119c329864a851b149423341ef92f643ec49a408f83b207f438240679c96) (ReplayFast.packedGroup 6 0x3ac04385910fe22e844f9878517a20502043c0eb05063a34136831714da00a45818a670fe20bcc1c48141010e2e0455d8b9305b211be16f82e10aed0c5e136856f286209b4285826d1b8e546c7468807062e36c487788f5112612b45b085851896535a18bc80704da2d442378631091231842cd8e15198d0a0e07582830fe22e844f985a711960a3c314428385060c5c52b87ad167a2d7c8ba831986ca0a3c2df43178ade49fc18b90ef051e2c3218bc28f08dd0a0e5aa8b6504bb45d41af807515b503ae25c891f01d6038c136825d00521404689425d923e12e407580e304da3a343118283062e0bcc3c2825d06be2dd44768d450f4d097658183890fe229b455a853b0b822aec3aa82d105ae07d4258825c862f09b418b8b3d13c62e1218bc2a5167e112c5e242a591ee0d9c5098037199618e42fd8bbe850709b47f68a6681c713643118033176a1f1c3658cd10636305c7e982f52962038c1529189077d03ae25c8623123e0b9c1f980eb04da0a0c40280290fb6279c1b8831706321bcc253927f1a0d129e2de84a6850712e40758dc70d3e09b474685a30bc20e4c1418b1b16060e242248c61010e132c4fa8b930fca485c4df912e85073a34141850b96a623d447b851513150a0e1418b3d170a49fc2d88b1285070fcc1738be911ee072c9dc40eb87e60b9c1418a43064203ac3248333212250bc2de42838a163bb4141805d0b3615643e38cea8b671c6c5f445a387e60b9c25c8623123e299c5a185a3100a279c1b883170a161bcc18c826d0b7a49fc58c84a791da1e4430484a70e79168e5c48b970e362d0c53384b90b4609b434f8dc7172249fc58c85b185d610e421d87e318c2334400f8505098616542c145a3806212e2285c3f305ce279c1b883170de60c642de8bda89731b6c25c850b0b46338c5b245a389721b6c28580291a2610cc44e91750051142e2d18e8d04da142c5368b0314ce1fc403c82f313e60e243c284490b4e16c46e18a09269116c64658f3509620382285c50b166e2d945b0928b15e9142e136850a8b4716443f88ba113e61e142cfc5a711960b4425e45918b222d945af8af50b271eb428045918b22164c5a785898b122bea2c9c7ad0a1743bc285459196aa2c042c4c6190ae310cc47c44b9897215c401482f3071209b460e83f305ce4db22b8c4b90ae2279c772826d07e60b9c47b835f28e515d68778b648ae312e413694bd04da3a341f982e70ae215d45af858791ee0d7c10a83208aeb09b48778e8d07e62d3c2378215292915c6402826d07e60b9c5c48b9124fe2c6464281cb282512e625c89e71dca0fcc17381e126d915be5a18b3d0a9f29fc7204471940a11c225cc3f3123e1f1c173838514560c8499789f70506030c3d084d309722aaa237ca5707eb49fc585429d85ce0fcc4f3829d08dd0aae48d868f0b7214742aa86c30cc606d429383f50496049c00f812905ea0edc15588b68a6f1c7438f85a90bb615448cc8ae0855b23a4399891b05ce0fcc15686af0a6e16f412989d086071ccc48d868f0a9e0c0c36386c518da086c00f83f70242094470488030a4e0bd22b3c91b0d1e147428f954a855b246c1f982ac8ac723b448d85b90a3a149c3af45559dca246c36185b90a3a198c28f812100b90c0e43f887d06061b1c00f455397a622622a7c68f0e660c0c6368542860721fc43e801f024e01bc28f87ed0605152e1b28149162514de35785370b7a245c129854e88e311c42a545518b5212cc868454b8b1629e444d421b92362f9410d45438d1e150c28f8527254a017408d8545824237122a1cc2d03bd1106396883308561a3c23184410a3e4a92231c91d0d1e2522214c72b0f76118c51d82ab085114ee5d78f410a632474282851c8a5f2474338452391ee2cd493f8367161625f4579451d8d861a3c28dc5b90cbd0c6648f89491dca1a6418c450b95e6140621988f689f719ac8c544f7923e11dc55282ed0d1e29ec64e893b02420ee4a8086c5196201ba278c47506e1046e552811a89df2c6c53688a7155244941f782d103e24664284441596462c341e18da3082a4764661435d85da4d141ae44ed83963422070c2d501c1139e01588f8882f105c87b44e587860b4c6f088cb1b460c349b083990b6e042c0d389511332566a270c71d15b913167188aa8897b0a3c55444b796521ea40188b2a894b2b045bc44a382420ee224ec7390a3a1fe224ac51f009e010e021812710e9124674a8388851f0de414744798f4a0de462044778e5650da23ac1211939118621d818088670d9c225440397822c021b6c36d12d50f3620d8b2e8743013c80686628633247c12384ef00c60062183c8c90c850c1659d927f16210a6e59e82939bae2cfa110c22704421f642fe428588061f3a133cba502560d94a54425d92b22712126c7dd005229b43f18c010fc909161d08233153d05c63ee8267174205c41268141048a0e24772825d0fe21a3c3358ccd14da0a6c4f94267848a0e2477288450d0505c612283891dca2114341824d0c521a3c3f885a90fba05c2126cee5108a254c18b42459dca21143f8868f0cd6254c39082452362097453681410c520e8416986a50d721e144f984031286188c46b8ea2848b1c8434781f3986e1fc20b5c16b1551068e0d189570d2e196a0d1cb4503e61aac0d141f3968a0e243ee8c630fe2))) (q (q (ReplayFast.packedGroup 6 0x87e38c88f119b226d42588910822f021c00a891b01c5044e58d885710be0e24156821f07aa1e12042c087002a044c0428b3d0292112c59a835f161250640188be5167e159c11587190b5203666de8b1e810b0054043814902260d9404380150a960d7c08b806d0bc21b6c0428b0b148250640188be5162a159c42f87190b5208ac58388cb1d2233741708a99008215ac06c86bd021a440a06cc2e105be240466c82b1091e0364085830684570b9c1f98fbb13cd08a62dc86c30c1108865e7821f10fe334210fc4d917d507d621d8439039b0af400f4117802a2d0c0898adb06ce25f45804113810e005447b806d8c461e9413684d90e6607345e48a8280d7155441d82aa802f11541348450802b021c36d801700da2c6c3f889f30282169c089806b06be00541958a6705e629b405f826d07121c6466e8115008221bc4658fc505be0b844838959136a28144e281d103ea30e41588d66817f1ccc47587c7040604743ff401586be0bcc48d8629006e232ca0c86310e2e1c645f283890f8e02fc3fd8801081613fc7218014817f17f4114822b03c22baa035c06d14ce2c6c00b8141022627cc3f885a705e629b436d821f044201ac20b811707820f0c3d2826d017e1e12110c32b14ce27cc3f885a705e629b4147826d07121c6466e811508de232a10fcb1b0282106c536862915520cd44658f83035e1c6438e80cd12ba26b456e816385621d9c8a5821e822701b44f982f314ce005c043885710be218c43283890e660884249873302c61e141af87f10b4e05043148aa92832232c3e392790e3e1c742fe8113045207ac91842218e6627cc3f885a705e6124c3148aa911963e0c38f871d022501b600b808704ba15bc0368b4f16be43bc8ba831904d901b648d806d04da546c1668b61178a0d7c1b3836515ea2c346728cdd11ea122426181eb0b3620e4a6b84ad081612843d19219044218bc06142cd92c62f0487788f506ce2c841668b51195a2bcc3bf877d022a122402084c30bc6166c74a94d705be0b842568907215a1d62036c06d16ca1eb45e0927f06be01d4586425d810e215c12e8b3d169e2d7c6dc8b850e6643bc8ba8365092616fa171c1af03ed097612e854f1685097612e826d256a43bc83e425d90ae021c399806d16ca2f041b28493161901b60368a570f5a0972036d0ef24fe01b2075c28f006d02d648d8be50436016caa5406d851e2c2a00bc087016a29b458d8a6705e627cc07580170f0a01b413683890e32339466e811510de130c0f585f715520b8c179891b06be1b4c51984ad08161d643aa81cb100a1c1440088cf0e722b2a171cb1b0f0a299c3f886db14da27cc1c4871910de045c08a85f719ba169c88e8b8105ae15da036c0b513e603ac00b87850fe2169c1798b1b0726021c36d83030d720854036859f051e231c3a28743114e2aa418785370ba20d52036c7f113e6169c88e82150eea01b4035828f0507169c58d8a6d114e2aa448491251c6203342704215851e2dd2036c9f3163601b420f84bc80db29b458d8a67022e27cc3f885a700d9045e21182b12296225440e80d880db44743ba8b1b00da27140fb828f1d422aa206cc5410aa5005e07580b50fe227cc2d382f314ce2c6c5368393010e0be417383f301b2005c35c811704da0e2438c8cdd022a3a5402081ad042a0d7c196832105c6072c04d809d0eb231d42e7863e842b33744f986b90b4e3a540d6871910de045467282f914da1f744948283042a057c18b8aa905c60eb404e8fa91d590c5e318832b1c4e0e1438391ec8507108c158833f229615041f2421592e6240c04e89c71b5d045e00b83f305ce1ccc14e89391c4d03ae05a87f113e6169c1798a67163629b41c980870db6215c42f886507121ccc18181170f0a44740b180eb0b3e124c463871d0e8a2aa46db85f115b9058e2498b7481d727cc3c28a6710be0e2442b8b1b01d6107c2498aa881d71e144f986b914ce217c1c487f10b4e2c6c53680eb07ae02ec1478ba2822f021c05a885714ce217c1c4873318da3b941f982e71c4d03ae4328863080e23c44d28471096619cc84d8c070bb902d62b78117016a0c5c05a8117050603aa0a2c51f0ab902d608b80eb016a2d7c87791750f4a09b41b281450b7d02d61f982e70f5a43bc5e0927f06be2c341908075016a085208bc0eb169e058c5a78a5701d60b9c1f981170e32161a18bc58916bd0a0e3d690ef17820d9c57a41638b262bca08bc0eb14ae2d3c5a88bc124fe0d7c03a8b0a81b30fcc48d868f06e2036475687ef024239b2075cb6516aa15d412e826c81b30fcc173891b0d1e0dc4756883b0242150c7048f990d8a007a043c0eb010e036458d8b0314ce0bcc5d08141022e1e1451b863b0a61045e075808701b22c6c5d082f300f21fc45338b0300521b6c17c8a3705061414136811702c6147431481f2854b16e45ed4163a5d6058c71a8ec8850728dc6e183170ead058e26c828281b303640b18b8915f610cc5e280311709058e0b182a51686112c5e042a59fda188c01882a485073f4c668803281b3188c1418b3d094e1e9413684d901b1129e93f897d16250a0e0b186db05062cd48188b4116861f6c58f8dc3146e30ac44988950ac208dc11989da85071b6c29182830a160be442d88071b8616cc51b83179856224c90b89bc850749fc4be8b18810f) (ReplayFast.packedGroup 6 0xfe0d2803f003a00543e9800d02ae246c419872d0ac603de68480f7025e4ebc26884d51dc614a20abc429014e188c0ab81b2814f188c1af80df0d8218e417b80ff06661344053818c82af2f140ab41b3967e2cac57e8a1307860b4c06f83791cba03fa0abcb4316aa0f340ab8b00834b06cc01f8015003a069439688331236188c3e9826b025e3424539876b1dc624f418f84bb18fe054c3a341b3802a00fc0d287d3028506a639688331236188c84a87b909b223a4188887d1a120c6c11484bf0a524eba0d2c03f1326007400a873f022e02bc01b921311ee1ef43c78157178a2cfc58a8b2b066a368c1e18f2882af2d0c5cb8b2f17221c84608813a822f188c84a87b909b21cac474879f1b2a4f940d98849193a3b940cd8792807f005410f801d007e03c617681f52509021e3dc84d91bde3a4a01fc01d002a021c3e8803e810f038c078808702132f1459f408781e2038c6e380af003a00540368bc50fa629ec48f8623171e2c5457e935505a20cd40f58909019637d49528109035216a44658717025e021c08b86fb05ea12ec1d4412f929219643b6411794f6247c64e80870336334407d8c271c110426361851d04e21842078c0e31b8e02bc48f8393003a2d0c5348b9716aa4a0458c8b9116021c841688335119646642d4868f0d8603c2071c91f01c60072057c7d10029007600a801d02120d7c057811710661cb43e9826b1a121dac0f184bb0c620494a8e80c101fd045e08b87f113e62c0c0a085a7001a0a3c3c294550711045e08b8145001b1f4cad481e5208626e40ab941711aa327400640af802a087c1c9801d002a1b6c0d28a6d14ce1fc44f98029160601e42d380af071204bc3c286310fa637d495281c10d72313416a8c7b1e822a7c0f4850f03910706176891f08c632740908919153d0696084801d002a045c097814588662bd4579878f21dd045e1af87b911c5042600e8015022e2c6c3f889f30b4e04240a0841b03ee06941c4814503821e141e182d31d8e3f147459199021e0e3a0e0c72d1371051641981410d1e118c0a283c121ce07043c241f782821fc44f985a716060a3c1c487211f8a0e72084c015043e0e4c08b87f113e6169c5338a6d003a005436d8029160601e4057838902121ae4626812f18f63d0454f81e90f0a143c0d881c985ae241c4ac8a05139e162c61a889682132c0c58d8a6700f202bc1c4872100520bb448f89f30fe21cfc4948b811e822a7c11687d3025e1e1408486151bea4a942318475077904262d38a6d0db6418c6198e0b0bb614e405b80bb060218c4513868b03060acc22b40af923e1ee4395810908ee170c05781f6834b07240d2421f8e5a20cc3e98f03190d02be5e18ee9015d07de4758c4f0f322b0c26983ae83931cb4419891b0f7223ac4468d09097e12ec9d791050a51070676387d309d906963478833028a118c396891b0f7222346848c7f09764ebc0a980c911462a9432a824f1bdd058e9b98bca822f007408b81c1051e4dca057c477178619742e184d3015d04be1f99042822f0a3c5e5410989ee042200ec015003a1f4401b401d802a1cfc36d801d1636299c3f889f3114e2aa409781410c52045c58181631b6e3f546ed80cd0fa21e141e191991d8e0e641c781a482c70054396883312362c6c3478463028a439c3c287d31a1231fc318831f02a62f5c07d41458b3612fc0a2411794da045a097c7f10b4e2aa44538b1b14da00541c9812f10661cb422081c9053a1ae41c4878509ea0d5471887250e460b4406686770ce6466455c412f9552229c3f88a67163629b400a86db1606045e1ce85a7020e0b444848ea117f2232c066890712b21c844d589c502c607da00ec117003a005447c8a7f043e04bc00a801d022e070410fcb5516422f145a887b9028634247f78af2822f007400a81c9022e087a0e4c0151066072210fc83316aa2f145a881c98f72223425f8c86803b00740c8cb35010b45d459b401d802a1b6c00e8085038204be5e2873f22ea1a8c20a87d115e902165aa8bc50fa2021200ec01d00da045e0898bc500d5044e8ba8b6080db2c2c3de927e803b005453d891f0db61dd43dc806b003a23e430a81ed13de10846fa806d254a02148ba8b6315ea06a475093ad03d6032c08980871f3e1bec31b812f05ea3e62089d18b0d063b92043cc9d1272066c07d870d016e16146448a0b112d007600a87b90e56007403587750db6021404393508213118c9f8888c810f1a3c39587b9123e10848ba88f915ea185475093ad1bea07ac0658c7f00ae04840cd80fb016e32240e58d69044a12ec2fe8a6b032102165268b5316922bcc58582d108420cd45fc93ad11f203342f2810715ba24d44d7816280db4d4c42d905b16c6444c58b401d8d1e247c17383f31eda13c41b88a8f23f638244238cbd122e0074295806e80d707045aa4015810e00540a4806b06be021417987f1002a021c01f941900622f941c4856704561c642d480e880d7021c00a8149010a0bcc3f88a67163600543118087114e2aa403581410c5201b41c487191196376c74885a90196130c361861080db18a40a08aa9066a07ac1a7822080d7021455482f30fe2299c58d8a6d010e005403685e100d616a4089811707121c640348e9119ba3d14465919d15320104168856b043e1af431e91030796123c08481c90ea9)) (q (ReplayFast.packedGroup 6 0x29c3f880f7021a0bcc087801d0292246c6bb878502820b4c09cc3890e322e0207bc0a70fe200544a98b0302e203dc30a818b0712003c09c801d028244040a641398fe204e41d8418b81ee029c00a8b0302e218544a985a10f7e1c540ca819b193633a445c40f7814e2c0c00a81710fe2254c00e814101ee0e240078139029a1a9435c953313e505362d48b030e4200a45368245119619dc16f82e1049904e658183890e42003c014891d0afa1e1409c950b0a3904e616989fb071103de053801d02820054581807101ee04e466680a716360f0c16987f10b52106c00a89f30d72349c179883d1cd212b40f987290e4e176c1cc8c7b04662b8209cc0a7002a01c40c5878481ef03dc00a4131919656043ad40a7802a01c40538131029a04e430c810d123635dc4168953039210cc0a481a88393045c10f8af4829b0054053810d123635dc09c814d167a2cfc22592de829b00540538139021a246c6bb81188273005408780a68263043448d8d7715e610cc5a7802d025f3b745a8410d905a254c08684de82173d3c46540e385ae009cac08758814f029c00a80e32362254c41e84df166a16a4038810b167e2d041ff8b1f28aa2bc2053c01512a6038c41e84df00e2042c8d8812f027216a405386190262087c3d285a10a32230c857829f039904c6ac38dfa814f04c405388f8826323d43d28130827300541ff80e2825f005407191b1107a254c590841b07fe04e4579410b825e1ed44a9883d0e5639a43e188d9021623e2071c071002a038c746814d003a07bc59a8b1f0b52515c6bb81f50c2a072453f41f59aee23341728b3f16822cf406a897d166d03563d4886725be0d7c06a41ef803a05340718071002a07bc0fa81f70232186411087a918462d7a110cc2316c107de74681f7043f029c47b41f78b52232c877958683eb2d3c5a88af30f5214020f7c071132e00520e4c2eb06de2ba20e1c61903672d7c3d48b60829b00544a9868f029a00542be80e303662cf459f844b14fe4b7a0d9c01d002a15f4071888b02ea046430c84eb16be2d8c5b081a589861ea4630411991f22ce450940e380e20054666801500e2069407b91b101c604640d941c1a2ea2c8a0d9c5a922ea2bd48178fc51645038e579843301c5069600a8071031735dc3e0836c81ef1f042d080f682eb2c84579841b0275042e1af8ed880e300544a980710216246c41681751282043434741759552246c6bb878505a21fc4179810f07121c6461b81b2821701c43f8801512a62c0c0b8810b107a46c40d28941123a16a411a8953107a05c44a583c12362050484e83ff03963b1c3c2410b80e22c0c3f88015174205d41c4801d0c52042c4f98baf03ed05d60388ba10fe2005400e8629021627cc61b81c2821718a48104071802a01c408581f702ea043648d8d77105a254c8d8872d18a225040868ee303823b920bac01500e207240fb810b123635dc0ba8b35167a2c2459f8af10b5244e20bac01500e20724085891b1aee20b44a991b1132600dc47b8117096e04e6ac482af1321043e48d882d10e61ccc3fd810d92a62adc09c894c8217005403881c903ee00740ba810b16162c5c58a85a90e42232c1ff92128217005403881c903ee00740858b3516822c7c59f85a92801042e00a8175034a20f403881c903ee00744c986db03ea484c47b87a5021616a419a88cb0e2e1de43b6917b1655042e5268b2116a22bcc1e18e8b066a1144085810d021e07c40f7818a83eb00541ff8175839200540fa8b13162e2c543d4817483eb072400a807103ee00740fa92131d1a30dc65641f5802a35dc0fa8365048107de4a9868f029b16e4361814c83eb0724746801d00e200542be8cad11ee16a46de84b6839301c48d980148387254c48e857d0d1e16e4361851d038609c4313943c83873b8c4724117a4862bea038c01512a601c448d882d1aee045c8d8872d18a225047718ee50d1e09dc0e0c2811c8620040e18528822f0054038891b1aee00dc4168953022e06a20d9c9530d1e2ada0d4c8f911ee18543d285a1050e22e208bc01500e2246c6bb81168263168428c8631050d01c600a8071026206961ff8036826304c400a80712362264c41e89530b421f2c28c88c3215e0abc14f801f0b0223e430a8a7f155a39e2098c01500e220f44a987b50e5639a43e188d9010e23e4097c83d12a618542d0851904b6326c7728ab2810f0d7c8e7803680e301c401b812f010e32b2097c01500e2045e01b80e391f21efc2d089530c2a038c2758c9b0a06134c45c8843098103de4a9891d0d1e25144a08ce902a604c438886c7142d038e3df85a10c2a13ac0ca850309a6337c38a40af824e1b1c3314071802a46c40388e8d1aee09042be8cad0b52021c46583650d4613ac0f68d32810f23dc8ba8a9d022501c66bb88cd11aa16844a987bf188e17fc00f807106be18c40ca84eb02023c5c73c40719aee23544668c470b42254c3df85ff003e23e430a8385032a326401fcee500e100768d88015802a007401f8a67015e021c48d88330e5a00342b187d3043e03da043c087071200343c280e301e20502071c2d3022d02be01f8a67003a005455480e3071202bc3c2803705a21f4c08b891b10661cb4684812f03960f041854117805214ec58140e3803a005407181a9022d021e31187b9063603243dc82b9010d) (ReplayFast.packedGroup 6 0x18743ba800d111600548008e471e660d7c015836713161e945868a41266e1c6c64c932f043e2c1c90e88cb1f560b8416f90ed1c3603cc3f188130e9a1be48e085da81e721ac43680f30a6a468c1a3421f923a4b2c1f982e723f61a4c3d0832283ef00540d58b0b069a00540d58b0b001a2e9c0fac13511f106ae1b2818b91f205c601889d882b7003400a8c69162202ee1b2803111dd01b600a806d0d5602ec095cb7916f61ea40b88dd6817701b435580150d722d7459d86a5001a02ec1a68b1081770d9493f87a509b22f2405d406d80da062c09581ab166904ae036818b002a1a9409585b902b640dc0f7c1ad03a318746eb8f331629056e5a98b4f16a21ea493f815b161506b67998b12831700c4095c06d0d6200545d38b5f0256375c9c3412b8d622d2400a812b001a3ccc80094a9026b0d7c62f406d8d4a00545be8b7900da16e409a8b7b0f520c140adc8ed0f5231842618b991bad04d6018806c817723e447b86150f4a0cc2036c01516f22e9c03680739bae2dea036c015174e003447c835f18be099a020c91d25624ce41d2400d801a00544b48e7d00da01cc1c4815b0fe2299c00a8b4514da00343ee82f304da074405d866d0b523a5407a809d0796337474885dd0c7a404402081ad0ad604d4247907a817702ec0368015163600343ee8969021a062c0a0841b0c0a27320c5c00d002a25a40c541d1817601cc136806d05e60e240ad87f114ce00545a28b1b001a246c4b486a50d561ad435b810d0b721e140e8814103a607bc34a841083df4a94006801512d23e4a0e9c91b0d260daa0e8c71908360b4c1e188cb0b5616b41f88cdd0732404414887d6817701b4039838905e61fc45338015168a2c6c536800d12d227644f98ba50b4e0e1c2f5810d098e1e1489f83f11f561be40708e9480e700540068969017601b4179877502b61fc45338015168a2c6c00687dd00e619b40fa407380da07dc00a800d0fba25a4039818b1636050420d834d139901ce0e8806d03ee1e1417987f114ce00545a28b1b001a27644f990ed0b4e3b44886911d019601cc0e988a7083607bc0a041d39ac2057c06585a70f0a29b40e981ef02824d847e2906b20ee1c7423641ef9ac221f448d812717160bb4549822a83a71e145368aa9006e0b4471891990af101ce006873300da2c6c0398413114e106c0a082ed03a501ce00a800d00da1fc40fb877503de1e14179873314ce2d1458d891b00e60ac4227845507820f0c0c1814118da0cbc10d41d1802a01b45a286ab174a087c0fb878505e61dd43f88b1b001a1f744b481ef03160fbc0a0834d05a60f0c9b08ba323320c2c1cc80b92b9d056e006801512d2215c0ad81d084570ee41df8aa5254a1fd4349804e843f00540368b450d562c6c00689690836062c0a041f78eea074403682f314ce005458d800d0fba25a48d6810d0cd607d601887f10b522d14355863d220629b44ec89f317aa15440508a391efe1b9c2eb86a920d629e46ea86ad1c36232c211829683a301b41798a6710ae217c43281d1002a003403683890e661e143f88b45188a01ce1c489f30b4e487488e84c3050601cc88841ef8f0a08541c441d398da246c10d83f709450746006806d14ce005442f83890e66215c3f88b45123625a48d6810d0cd616a4355863d0a0a1fe45f2815902aa2eda0adc91b10662504628815b0e5a1fec3fc8277182a01720e6cb35167606ae59e8d97167d062e73b86950d264a947c941478eee2942086d1ad0d2a1a4c8738f9281771eec539400d802a25a40368a670fe2062c1c480bb001a1814036818b071200a45338015163601e44b48b0301763d0454f87f10e7e1c845a28a6d155246740868147028218a40748239046625b44da81d30356171c3e880d1061e1e120d5d0ed08d619ec8514147802a2d1448580a70f0a00dc277410d8d561ad435b80a7028218a411b9029107d00365818721168a27cc5d289fb0b4e07d40a08629001a082a05dc06d1606062c1c48721002a01e401487f114ce2d1458d8a6d05e609b4224810d0bc23cd46e187571c5a2fd454f8f41112a485c0d383e30c6a27d44db89bf138e17d44b381d1225e435c05d83d7028d043613682f316060e24390802914ce36a45fe94e721aa06ac159810c831700c40c5873f0eea00540368b0300f200a43f88a67168a2c6c4ec89f3174a169c76890ed0bd6130c0e681ef17862aa20fac73f225a242c3358bfe83df169c53680cd020e386c3f18727129e286c3d741cd94da485c274889312b62f0c3598aa883171dd400a806d160601e40148ba10fc61f9401887f1168a29b44ec89f3174a169c76885eb1196026c0d88e1a821b1fc45a289d913e62e942d38ed121da232c04d802680db005408681c900da2cd45a18e33167d01b600a810d0392062c0f7806d0f7a1eac7999001039a2c52036c015021a07240c588f71c8e00ac006806c83df00540e48b55200203440e6c00d0055072659d8b7f16f62b5c93f8bbb191e2c420c5c10d002a09b447a818b03532cd430e8b3a831709b447a81711c8e323c0364171991e0c12087c8f90fa200aa086c031021a1cac00a8ba711ea23e43d2802b21ba211c669410d802a00c45d3810d1686390459e410d974e23d418c88f881ef247c1f98942814f44b45f78695193901c65d3801d806e23e200ac01500e2)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0c58d8a6d155242fc25681071cd217648818c7b0c7a02841c4800f01260c54286850f0e421f944a78231120501060368b03001a00543f88001017603440a080410f0a0b4c07283890c0a27ea072cb4501ca27cc7ad921c81b319ec44140d1817601b4581800d002a01143f88b4514da000439f80d10f0a04641c4800f01fa1c844f98ba513f6169c83185eb0fc6131c61980e11dbe27f433d8510817701b458d800d000220f439f88a7155202ec0a0862901b21e1401b83c326c2372c185830d020a032c0e580b709b50366000800d0f9a20f40f28d1911ba324482c40bb800200340368aa90f9a1fc458d801501a21e1416880a7107a1cfc13580bb021e2a9413283cf01b213ea068c001001a1f34098406d802a0344647806c826716a431e812b0a1e03844d3412b8b5204aa068c133001a000441e801500da27640ad818702d6293459a8b5127462c2c0b080d1084213943e88af282d718742d48b1116f61c8446587d105a20d120b0c9d9030e056c5268b4d166a29945a893a31616034421087d1068a3a841688e3107de46640f885b7189214244e59530826700540368c8f002a01b40ad800d0002222c0998a2f1326058430e8b3b02761f4457c4161966a1f440ba415b96a618745be4133801a000441e801500da27640c381330c3a412c15b8b7a82670034000883d002a01b44ec818714ca0adc5a84131907a279c34a869300ba079c6488a428233247408c909c8083010448e883d1a32410cad4817d11b624f409840fd923a16e44768c0f05da1e443978b71025203f408d8d4108724c6207ec0a7127a03f2072c8ed0b7214bc1d580c90d9e039464941319a422ac208cc72b0f6a23aca1b8aa5041206e46f786df02fe3ba41ae410f814e16e448e883d02661f341358d4104ca03648c58e090d2a1a4c46e8c8a81b324741e0893d1c4a0e847f540bb907a04cc3e6826b154901b600a810f0001018e59a8bbd1615000600a806d008a2c0c5d080630002276400a80958c0a00545a287f10cda16a43558b1b14da00344458aa91b7a38c40a08785233a041c48f83f318f6440c31e81050a1e1434736894f045a27fc43687e4800300540368b450fe2018c58182f3174200340228b1b1116025433685a90d562c0c5368389001e313407a8bd5013a3eac2eb81e9153e028437284b1068e06c41188000812b00545a287f105e602ec33685a90d5629b40068775012a1e1460589f321662c9488e8d82812b00545a287f10cda16a435582f3001a222c17c8094817719b42d486ab163629b45548dbd0d0217644d391030142301a031c06d16060bcc5d08015008a1fc45a28b1b14da018c1c4800f0176185c64788a7155203642d585ad0b8a1d6c54f81a704c225bc49a8a2d133e272c5ba8909224a034c20c912e81b303640b540bb80da018c007838905e62e845818015008a1fc408c88c913f618143f885ad0b4e232400a8b45163629b4006888b114e2aa454f80bb0f0a00dc4849125083a07c44b7899f13aa034c0c28016817716b4536888b05f202ec0a08233047228b44b7875b140e12cc2e48cd5004d04660368063001e0e241798ba11606005402287f1013616e408c8785098a40dc3668c4d059e063208cc01500da1fc4006804516062e8417980630712003c04d85b9123a010406c88cb0fc614141b782a719ee117206cc00d119602ec314409b968a29b44f98ba513f63834831809b1f5642cc54f87e3098e06c40b94063802a05c403687f106d203640368ba11606005402280310eea0bcc3f88015001a222c031878513e62c6c5a2913f14da232c88e813105ae12c44bb800b0eae287c3d8406393e61fc400a8b4511963b4485980cb25c6130c00a8b450fe23b4404d82cf0eea2474536800d155218a416d83f31c361efc3f487e3045a215c687806326861e7206cc06d002a2e945d080d9069a05aa06cc06d002a184c00640c7854e350205dc2e707e60e1451592cb0642031c34993d480db0034445801500da036405d8a49166a2cec5a08b3d06c216a430e8e470e3623e41af802b17aa232c2eb85511812440c31e86e50dce1d341f9850d0b1a058458f8a05131222ba05dc0d900da0034445801501762de45a78b870cda18742d485d70c7a1b94245850d0ad102ee0068015023202ec5be8d9720022e3c1af8c5f131502ee00a800d00da036408c85a911161c6c05d866d0c3a40041b3809597aa232c2ec85510c7a1b9404a850d0b1a02f44cd8a0c82571764603910281771c6c00a800d01b204642d4812b11960b3c05d8b1111d6323c101834d06f20d647a48b5c8233056c0d58c691615036600a80d9039a0364746806d001a00540ad81ef025618748008e4702320d7c1b387a503421ea452e860516be12242d38e0d0a66210c34988cb13ce42cc04d90ed1652131c16f8a85120e43e42ed41a1923a003400a860509122d8442186930b3a0fe44f38949154a487426184fd0dc2102c1d080cb1562068407c41ef82b607bc095415b969e2d443d4927f161603ce6478dd681b3003400a80f3166a2cec30e81f501e62cf45a0871b002a2cec59a861d001a2c2447c87bf00620d7c0158b3719324cbc2d3821f01b103ce48e801502b607dc07981ad11d64004723835f00561e944a382e511c2310455240f383ee056c036800d01e604d480040f38062) (ReplayFast.packedGroup 6 0x1043f885a9002a2d1433686ab05f200043ee86e517aa17642eb8fab220618f425880930ac2144c05e899b1405011600580410fe216a400a8b450cda005c17283f30bb202dc7c04041802e00546478017001600043ee800d1116010402d8d150089016e2d486ab0cda1b9485f853d0c7a122c2b0851317ce1632022c015001a000400b810f16f1010668a802d0edd00d664788f8802f002c00a80170e7e00d401b804114da2c6c5a287f115521e14355866d0b520b4427a8e31206636dc0d7863d2206125c04c816712a226840694041806a000400b872d001a20b400a801d0c2a27643e58d3b0ed612ec1358c8b01821d1c0a9815520dd00d600080171a2a003200bc00b001a0004416891b002a010400b8035168a1fc41798aa90d5619b42d4805b1b7900d601a804500f702541b281a8808b00d403185a9008a2cec59e8b09217e23d43a18dbc808b16a41b28b111626365c355866d162a21cc3998044808301045a287f105e62aa43c286ab0cda16a4718805b8e2e2d5c022d0970c79010601b8035817623e200bc00b0002246c00a82f9002e2d143f888a715520504355866d0b520fcc173863f020a2a3c6e28e09197a110c0af817b0082176401a80b706be0c8a020c61513b218442de84d11ad500d62d48bd50bb204ac0488fda802f005402282e7001a000441680f713ce0fcc005891b002a005c1af8bb1064610140eb869b0186153439c849d07022b244558ebe802f000400a83b3055a24fc47c400b8002003400a800b002e010402d80f50e5a20b448d87cd04d634243b58aa51a764ebc0f184bb1916149434a82071292039470780350dad016e2dc88ed1a2d010607a872d105a246c064807b0a4e21dc40093af15ce34244528c50802f0004005800d0082005c02d8785006e2c6c0a083c30f9a2304684405b801a00040058041002e0054015805b035223e202dc00d0002002c0208017002a016c4c9802b111604ec1a288f880db05a40268ae280b70054022cb07163e2c847998b26802f1f2c0a1400b8002003400a805b0fe20bcc00b80f50282002c3c282d3005a0e2438c8d2e8017016c0068001002e03d40a0832b05e62c6c416891b11160054172813107121c6405a835f00da011402c85330d26147c00585b911da074c02788e11a8247a47d1888080170e243f88b4514da27644f98b810b4e487483182e105be131c0058a0d0b1a14d407340b580b60bcc0068001002e04c41c48719163603d40a0832b002a2d14416891b01a2011434989490782180405a80c701cf0e243f88b4514da27644f98b810b4e48742f682e105be1b42022c00d0002005c416891b00890346416806d923603cc022d0e72a961a5481e805c802f016c17987f116360034000882d12361f744538aa9002e1e1401b82d1008205041e18a35045a039c712901d23323bc48ce95ce80830034000882d123603f4000800d105a010c48d92a51b8a2a940208045197a094418493b0808b4a9448d83b5049603444a44041905a246c02192a501ca0f1412585271d55005e02d8aa905e60034000882d12360104022838902821c6400b835f00da1a4c28f8949078236f42d28d1a81e71a945d285b903a501b6086882d1236439caa5869500ba0b1c14281e121560c8427c80c311ba052c2938f090445005e02d800d000201140a082f300820e2438c86291552229c3f88b1b14da222c03686151b7a138c731841d03e2032c4b7838513aa04040c1801680db016c0068001008a0504179804107121c643148aa9114e1fc400a8b45163629b43ee806d1b7a16ac2d684e31cc6107487681f1126a269c4e5838d20ee0e5c11e406d80b60034000804502820bcc02083890e3218a455487f1002a2d1453686b50d6e232c4bf84e280b70004006801500da016c59e81a9005a0a4a02dc0f3023218740998b3901e6046430e800d000201b407a882d1236122402d86930a3e02d447a87a51772071c1fc8875154a05e4027413381e6046430e801509ce03cc08c861d001a000403680f5105a246c00a813111f20d7c244805b0a3e02d447a87a50c0a2ee43708ee107f2032c4409268816b147c349882d016a074c037887511a205dc6854131905a246c439873319e21fe432a864f01690466036801516f2323c00a800d0002043e0168072816b246caa5805903a6236c05a40f3801a00040368015169e00b40798b5081eb20b448d804301ea03f6349851f092a335c55240f585e20bb448d92a51b8a0ee41de8aa50876092c00f805d0a4a1a5407740e59236074c33180d18d2a0172036c001001a005403680bb93b2027c49f409596161874588406d802a139c020829b002a0104656929b00da375c0d6406d83a22e12022c82d1236010c1f989e71cda1a54349954080830034000882d123621cc3998a3100f61fec28f8fc121ce552c34a821b049209d406183268003003400a8001107a01b40228b030082017c4ec83890e42025400a804113b2181405d404180da2c0c0068015008a1fc45a28b1b14da000441e80410d5619b42d480d101ea1e140728389001e053462680a1026503960368015168a1fc4020866d0b520034072800081eb1fc42d48b450cda1aac58182e501fa0e240078721029a313407a8141020a247c1f9922681fb1fc42d48b450cda039641e8e731cd103462d4866d0d56)) (q (ReplayFast.packedGroup 6 0xbcc38c801313e61fc42d3804500522c0c0608015002627cc3f882f3014e0e242d38001005e0dcc38c895704fe05040348099041501a600081f305a608fa022c013002a27cc3f885a714ce029c1c482f30e3200040498b45070e01140a08fc5047d00be00a8a67014e0e2405d8b0310b200a4554826d05e6004c4f98a6d0002111c6d4806929ce2ff40f8825f056a04544e989d7151a00bc62640c1968a27641c3809a81432aa4050878481770054053838905e6004c4f98a670fe2169c0498b45070e01142c740a78002029c059c8eb04062b6439b87351595029e00a80a71742005400989f300021fc42d381d5047d029e05380151552004c5d28b450eea0bcc4f98a6d00021fc44ec85a71da217ac06680ab0f0a00dc16880b3008a05042138dbd0e3e1c744ae89351382367c4d380bb05220e32059c01514da19b474388ca814f004c00a89f30002255c0208785014e0dcc475827f0406050416987c715b2047438b87371af628a426b879d0af616047ea81de814f005455480410f0a004c0498ba1014327cc16890210fe1004e009800112aa0a8401d82a28103065c21b8482807f00044aa891d1a6a211467483a51ac500f61bb800080270004055803d00020204018803d007e188c009403f802a0e2401e8b0300521e145338aa905a214ea01ec0010076028400a803f00f22c0c0148a67000200c43e9838b0346307c02e819900790286000803b002a299c179803f16061fc45d080290f0a2aa41688031071209b43cb81c51c6100fe000803b002a1fc43c28001006e2aa4018803f10661cb43e9876b04d612ec7b38188807f0054533838910be0b445a28a6d05e609b438c8797008a0504213833503e2232c1f8901f12da116a00ec0a700020fb464e8939033204840ae40158082028400080e506ea005413c80c1172e191c01d8b91274a313200ac03f01420054072801d018202fc00083750e7e111c60f87d30c8e034c30e8e471c6631e43c78b8f05a640a401d938716c21b842d390b30196232c2618717024a066407c80b70bb612b452580b281a72bcc5908b5116a61ef49d182d3177638b4465861513b2130c2d28bc6818320cc39680d2803b039400a80a1007e00043238ad711ea18544ec80df0b723a8c1a58d40802b028401f8001002a2dfc5808b550d5616a433680c1172e00741ba8279189a2e44534873f0852031e8198b64803b187400e40c1807e00545bf8b550c3a0284419872d11f2034c01b401581421cfc01f8001018e03940738647002a27640ad861d01822d443de94ec802b1aac5dd8b510b5219b400a86e716c2060c3158e2281cf191c56b88f50c2a276445988ed0d82030418e84d50d41039601f803701ca062c47b90010f79039601b803f076600c400b40c7814220cc39680c701a7000460f87d304d61dac25584bb2a39031e050872d1066000401f8037183e1f4c135876b095612ec7b383b2817f000454582ed01a604840938c9d16d60e9432986510486091c00f8129099e288a050c001018e02841ba8279171200fc05f80e516ca2e5c38d902116a903961a68350817f031c00080a1007e2dfc0728ba7017e016a072cb89000211945aa8d971721031e00080ab018d034e000842f1b65031e050803f0002031c07280d304da4732069c3750406034c3d2811d08f2083a072c0c7014200fc3d680d31b5a1b042de8e410c2a18745df8b5081a70d346d640c7814200fc5bc816f0d820d342de8b7b0c562efa01dc0df018200ec1a583fa81831b0431585bd178d02fe1b980be814300040558037007e23dc0c5826c810f16e46a08065836a198c093801e808b019400083ed008a3ab42a28aa480cb00041f6891b0d2a1a4c5f2805d04960b14ab9833c808b00041f6891b12923ab407785270a4a1fcc17a84671b6500fe01f80c7010d00fe0228615010e000454b88d912ae03040cf838b007e019438a870f0ae61f4c20040658002445c49b8262807f00041c5819f0c2a255c2ad803e8027004c47680a100020dcc4ab808d0d3e034c385869700ca28a426a85830c1212a40c9401391da00041b9895719a210d462d88ad0696004c03288dd11be180c7db40d380020dcc2ca859b01a5028648e80a081a728a403240d1806e23da043c0010102021c02240a18002255c347851d0d8608a4385854904e1021e30a80a1000101160228087018f0bbc00040c18bf2000205ec38b057d021e0008045152e236446a88f511f21e9404340b98172176a05dc2e31b3d02e63ae80b9131902d636182a4814304dc2464045808a016a04cc001123a1a3c3bd40458002020402288f90002255c04c91171a7a3b9204cc35f040600044ab87c70cb6123413d884e812b2bcc2d38af48127020400040918b523e5a02dc26d11e9011600e80418156000200bcb7f178a2dea00ac66d0d52175c353932b18760364266400d98762a12005d2b107e60b9c07b8ce9281e053c4fb4001802a0034000800b002e01040228b1b191e2d143f8866d00b60bcc39685a9105a199a02dc5a90f0a2d14536805b02820b4c016849080b719b43558393014240ec02d4045802e0054647804480b716a42eb84b1223a11b40954045808200542734041802e0054647800100b61134396800b00821fc42d48015168a19b4355891b001a01140a1833b1e11016e02082f30016) (ReplayFast.packedGroup 6 0x375c5ca402d987e2b62013caf90c3a00b401b802b008a04740134045811a00da013caf9005600dc57a8ed101964c12009c01100262d3c47c8171025d004e008801320022de2009c011002623e400ac61d1581004e0c58011804e00dc00982f300220e2438c87f1002a308c5c040158b42009c00a861500260bcc00883890e321e1417d87d90a0612b43ad804505e631641c4403d85a60b440a08a4f155100e6165803912be0dcc04080ad11da07fc0fd8f9519a216f492040278002009c008801500260bcc1c487190fe21e1452a803d16ee042a01ec07118ed009e000801300220bcc00a80270f4a1e141688aa905a605042d0861514aa01140788287007200f2022c0010f4a0b4455482d30282168430a87f114aa20140148c7712462c6c0a48379159e0a1c0918c5d231e0e0a013c785008a00041c480270fe2173c52a8c3905fe24ca013c00105aa0b5c3f885d314aa20943a9802707c20c4a022c78507121c641688aa90eb20e2438c81cb0fb213ac1bc8227098607ac3c140158022004c1c487f10f0a0bcc0228037002a3a542d285a70b5227cc31186c31d45005600085a107121c643f88a5511920b5416b82fb05fa011c3d28015104a1d6c25686311846320c567401580020e2438c8a55002a1d342ed40158eb600542ec404780020bec16b82d50e321fc452a8759008e009c4128a3e808f000471d8a54808b011c009801105e61fc4030804480e30b2c1c5828a80c31fc409c80010fe21e1452a805916ee24bc3a7830a80b3257c63b8805240224b4361866b2a65011e000801305e61e1452a912100261e141688aa91846000452a87f11c760b5c16a88c905e61fc401385db13e60b4455488c9016e18c4275837901fe130c761404587120bcc02280010f0a2954023800114aa1c64a9d87851c7629b474a85ad0b561be42e08934808f20941ef81cf2255011600082f307121c6452a878511920102021c00113e6169c1c4871914aa01062e088cb224238ec071401380262d3c0088b511dba0104579403f82423b5c0214013808a00fc2d080470f4a016431184eb0a06134466f84c120aa15640008b3d171a000c009918f1652248c969808680b300fc0228b5f0c32010447c4045807e00442d08631008201142f0805900c21e943d484eb0442140c2688b15095a337c47c9055167e47fc489874f0e8a171c6aa4061808e00fa02cc001172a1ea4023c04111ed011601f8041002223dc3d4811280830814219403f8022045c71f80d10c4623b406f804102920004582813d240100b608b88f4802300c400080110fe21e1452a89f30b4e00b430a87bf0b4200bc55484730e6621cc27580390a06134c53f840b0982463c038403d96ee24ba016c02d002227cc2d086310f7e21cc39984eb0a06130c269840b09823dfc038402d80222e843f8878513e6169c01784c4802300c401e861500222bcc3df85a1007e1ccc439802d09d600e4585850309a629fc20584c11d4201640f58d011ea500fe000861516b204f40234011806200040228619007e00440308873132a2d7c016803903da29fc3c482d107b2171c8c2830a80e32484789406991d621cc39980691a663d42034c8eb124221cc39987bf1ea22ecc269820901922a948274061807e011401880010c321854992899516be203c023cabd01ae2f7453f4045807e004447c40418d8616e430640118866004401b402f86f200ba01fc03d0c3200c457a403d91f20d7c01b802f802201d200ec65f0a4e046a00ac687004d004e0008b3d06fa2e32008c7bf12be0b2c1018ad906e600e4040878d22fd002e336903280030004009801080030004008800b107a1f348d28955059638bc1b98a29008211f446a8d8118dd004e000895505420a8a005c011007a004400a800b000225541fe8d1119fe45dc674801c8017002c0098070803b0d5c0004015800200441bb8011005e007400082cb12aa004c00a86e10fb2032c1a582a1188500be000837305961f042dd8040802b004401f87d90eea0074008802f00020dcc00582cb12aa004c00a83fd05ca37440a8804119d222b4621401580821dd446c88cd002901060008955008231bc42195e7128101060008955222900be000837307da10bc6a9401d802220b40008373059625543ec8e2f234a28a423e859d18dd00565d38a531d1a16bc00a80d515f63f1459440159bae2e1a005c001002201845d08015002627cc3f885a700220004030895501d2247c00580a0802b1fc4008800100c22e840008373002627cc2d38011059625543ec8cef18de354c242842f1452232c0a08e2f05a633a48bb8784802300bc009801513e600043f885a700d22c0c0088aa9008a0e2402087bb0f0a00dc05e82d1002a27cc3f885a70e7e29b45338b45174a27647689033019e033481481071fc219b433d867f016e011c0a0801d1a49011600a80010e422aa407482951899004600a87f1005e004c4f9800106e601141c487bb042225ac0088a9701963b445a24045802a000401787490f0a01a458187f10e7e004c4f98721012601144ab8a7b02820b4c0f940458d72299c0228b4481270054000802f0e921e1400989f30fe2169c48e8a97017e3f140a04069805e00048608013002a2d1439688330fe227cc76880cb0fa609ac0c4876a808b19b4550402f802a299c053838910be))) (q (q (ReplayFast.packedGroup 6 0x29b43c283890fe204dc58d813913e6169c53e8aa902460bb4492872d105600fc21581431716007c89991bb05d22a94016412b924a12fc25d92ab2a1e04ac09094e5025104b649687e30cd604b2052c027002204e447c86150b421f2c09d84eb0d8a15fc6fa8b31014a017200dc01b162904e6008802700aa04e431187cb0b4216e43618925166213ac1d484d509a237d45fd805d078a078c0938129003e1cc45534139804e004402a81390279050e43b916881b70bc400f86c7032a036c230413d905610ac09dc5a1158d04e601f872d124a1b0c2dc86330cc504de0138055025f257c6ac819f20aa1b1436382e90576007a02ac09900aa04bc099c131016904be036810f95e6022e8ba8af480db000c2b2406788a219ac1094055804e004431185b90d86019c467872f0e620152033c5a11a762cc464540139056004a013c08b017e009c02fcb7700cd009e04587f100da2d1453680bf0022009c097882b00be043a097c0bf03763cda036c08b168a1e1405f87f10cfa01b421e406780ce1fc2036c08b004e02fc5a287f1002201b40974131a2ea029a045c0270097004402588f880db21cc415840900da404a025c9d9176a2722013c027017e2d143f8867d009601fe58d80b100d1012e3f88b45017e1e14008804b00fe022c097c1bb1a45022e1658b45017e19f453687cd0e7e003455482d1021e022c1e7410f9116001a045c92310561cb42dc808b07824aac18584950396155c3b9408b8b7200fc491808b1b8a1b346a08ac908ce21dc12c400d968a02fc33e8a6d0e7e293c4f98ba50b4e40cc16a82d7240e0364006407f968a02fc33e8b6c80970b2c3e6861513b20e2c4f2902b00c206dc106807f009612fc56a4027804e043c5bd8af911f22cec52c80ad169a323c5888ca314f9043e013807791f218740d48c8f15e602d41ec8b0b084201da039c0730169009e1d9812f031e0e4c16580110f9a40040878027086214b2087c39305961f34013838b0a5a0aa410b807f021e1674025408b924a00fc1e285270a4a0bd4045412f825e2be456280ac825f43140978003200202d2097d001164104ae2178e20824b24841bd412380522f7208ec0930f09046617688ed195e316c858400180020a6208bc0010d39044e000822e821f000460240538002014a058c0010161043600089ec82170004af9410380020e9a080c00114b503f6000941a81f3000498a40f7800231f207ac001138503ce000926081df0004a3640e980022652073c0012711039600092a681c700046c540df80022dca06bc00129590356000821c81a70004a4640d180025112067c00114e103360008b9a819300044b240c180022c7205fc00114a902ee0008b468173000458240b580022d62059c001173d02be0008b94815b00045c140a780022da2051c00110a502860008b8c813f0004599409980021e142438a54810300fc1dc8e0908ce350429283c48027257c43a88b9117616640094041924a0d8c762402d924a02ba00dc421110d004e161801e80230004008801316e6000400982f314aa00445338819003605b43f8401b803600b40098011042a1e12016c013006e0bcc0088a67005a1e1200dc0110026299c00d87f10f0a0bcc0008a55103229b40018e3b22422f7c8b7920102822c6c23580b5004227cc55485a705a2232c4c687450be100b60008a5528ee00840a0401b8002004c1798a550022299c40c87f10f0a29b40018eef17be24b4497920102822c6c33583c100422aa401682d111962e8430a8925033e0e2c23d8103012e3a94681801b014500b68b78819125a38ec7778041069202e2009c001002200b4a368011005a004c038c00104da182a016c013005a010c015402d8316004e0008011002651b40098b4f15e600445aa9359166a010c5e04013802200b40098afb086601c45d44013802200b4009800104da14048e14013802200b400985010f5a2d0c14780311632103c5de4013805a0d4c009402d802200b413688f70002004401680370076181a016c043005a01c68ba803116bd010e0598036805b00c447c80111782103a009c403002301c401680130712004402180370fe20bcc01d8080812700042a3408d8cfa1bf2040c00114aa2d14536898113e5010e02180718002004c58d8011168a29543c291970fe1019e0008b4519c22952021c00100261e1400887f10086276452a8b450cfa020403087d905960aa403889e5071614b481583bb03f2571c94380670df902060008a55168a19f404f8069805224b2021c00100d229545a2867d0fb20b2c02182a900e227941c5852d205622f455f81f92b8e4a1c2c294dd03061bb2021c00114aa0bcc3c28b4500d219f4021803b13e6169c691874d0bad010e1798be3008501a60348784805b00b40388324805b0dcc0164069800229545a2867d05e601a45548081013e1bf2040c00105a229545a2867d2bea27ca034c00114aa2d1433e86fd013e01a44f94027949e2c9a009c0010022004c015802715e62d640c7807380062c82013c001002600dc008802b004e2e349b78b7915f6011c5f18b5f16f229749b89032804f0044009802b006e009c030cbe313b1009e008801306be00ac01b802d008a004c008802b006e00ec0098011004e00ac01b835f005a01cc0238dd70cfa57d45b040478cfa0bf483a40458002) (ReplayFast.packedGroup 6 0x299c008873f168a1e1405f802513e62e943f8803b8cfa2a82012c00b168a02fc3f8867d0002299c866800b017e29b43c2800114ce2d1400883890fe200f401d8aa9004a111c71d867d218e348c235888f008626c437486b504de23c2021c6b702ca1ba2012ce3b0cfa217c39f90c722de11ac37c8f651e8a25b446580ed0e462b82005c00b002202f4012403391d200cc26c86cb1ae100e679b8038804b0094021800a807348045a640258096002e012803700a2002a013c2ef006d009601c80270b99008e01180251a5500e65e2803880b700b4092801e80af015c125883708b2248c45a4039801601b401b82ef000200e402d406d807223e202ac9250716067c23f8837205a0ba41f5809680a30bbc00840398002103c013c00b00220e2c0cf87d30746103200bc5b906d5003621781190b725264290872f004d002e0058001006e005c005800d006e23e430e818e801b000401b805100720032028c037008f000457e8bc5160100e601b88f9000628ba005c00100162bf4580803b093d002e036800100a2293c5d3805500da0144527803900161cfc0c7867d008e01cc5308b61270e40ca039c67d174e00045dd8a69270a031a036c00100762e9c0894051800200ec5d3805100ab2b5c47a4051974e23d43de800318f100e6000826d11ea00ec5d34013800200360578bc50165002e01d83b28003000401b81350072002c000803700260042005c00b017e017c008803900161e140008037017e1fc44ec800d090d002e01c800b15fa015457c8ba715ea3fe405c800106be222c04a8af320c619f490391650bda30ec2b480b7019601443744055974e375a005c001006e00e40158011001627940f5873f174e015407380a7015a02bc05a80e3019a03f43908c4d0f0e0b5417e82d701b2131c54285da80ab000401b8bb9005627940fd8011183e00e400582570f9a2e9c445805505da10bc0c780d7124a0edc53b92ab024e13cc094405580221cfc000803901f600040398003164e2cb49cc80471899002e415872d0f9a0b2c81589e5183e1cfc02a80cf01ce029c05680b501fa002c03f866d2066231c6d5400b816a033c0fd8aeb013e01b4169800a81f729845bd8b6116a24e1c02383c680ab1f345d3888b00aa063c03f80d7828e001a03fc12b214d0156001805480db248405493af00ba149ca8e846880ab1cfc5228b23164e525c59080d7008e40ca01cc001006e0154036878500722c6c02cc14900b100e60008039006d01b602a8001006e014c01cc0110b42188c63b806d00721da43124053806e0524219805280ab0154000807f006d03465a280bf149e41e40a0407f968a02fc3f8867d17c601fa036c4d109aa28a4a4c4055800200dc5f1802a809b19bc5a6402f96124a8c6c8402789a23eba000c027009a01b4013802f00aa000402681330eea004439f80910cea23e430c8102812302445798b3516160b447508e31084206bc960406d80da02fa013c0270002031605e8010814b1cac66d8bc306f23ba421f402f804e00bc000407380e62bca02ac001004e19241cf80108003013400080bf00aa01b65bb80c480b3048c05f40018002015402680270022043c099819100b2463c5a840598322463c0488a4d14fa2c2c009c7cb0b4218c409d84eb06f215fc6fa8c5d00ba066c2224001804e00443e585a10026013431186cb032a037438680011bea558c07d4013804e004402c805515fa004c0368aff0e420134013801115e616a405c867515e228f42d08c2309d60ea4576903f098612b46268931027e24b416e82db07b62a4449a8509093101b631187cb0b421cb4415892310ea4b4c3fc9403003d01660088027009a01543e585a10bc21b6c61184eb09aa007c02c806d015e2d448c78b3e80db01b405a80c1019a16a460c406d91f201b48c785a90cca2d02036cb35149a2c2c30f8a7d1d42283c2db85b503e2241a02cc82b25a501560138013026e0042009c09900b201540098027016a04c43658623032a037417b835b01f6309c0c0405980aa0134a4180591b4e2bca02cc00300aa042c02640558026009c02c8af322ea2bd40cb895f0b42015202cc013004e0044036800312be065c2d0805500b220ac63b406d832e257c59085a1038201563658ebc8027026400980550265016604f82d302790156009810f00da004e013862300221f2c02a804d00b202e404f8013017603441e18451089e060c15784eb09aa13446fa801f022e05643a381f903b20892009c0b50b520b4c05787cb002631340664059804e0154335804d014a52ec02c8af2814b000c085838b0671015602a810f02860154013804d0c62004403680a5013d050e82a8026827b02bc05380b5279a033202ac0270022013402a813d01722bbc579898f15e104f6008802700aa188c0268011027a042e04f8b210cea042a09ec003014b0b4c3e585a1015e02ec06880b5078616a4ac48451055e060c3868c4d019a20ac43a848080ab188c2d0895f233e1c2c0ce8cd1109a0b0c164404d804e0044052804d00a904e6100908c809b04bc0268195024e1b1c03e89250f6a168431886f716621c3417a884d0d1a0ba4899843b027233d429583c5192a2a9209cc27d04e5013631885a10f6a13ac26b8503003e080402682c10ed2089209bc95f037a4aac63340a5804e004402a80a5017e)) (q (ReplayFast.packedGroup 6 0x1ec252405f803201661fa8b34803f000400c87d9191e31a45dc83f9154a1dbc47a80550192007c37e4055a6de1ea4069401f8002000c492803f00a6394421d801f10ea165c29288b92a2a013a029c00100060f048e98003124a20bc551849480a300042dc892507ce0b9c040401196a21ea45a7400380021f44001801900a20044029805500af2b6c2df87ad22b101560018019005e23d2029c0310002000c00c8051002204341b287d101e5014600c8011051e00043e88001002209b4077805112fa43bc07b4051802200de03880ee802f1a34362851700dd00460088017003700043e09419006e3b5c0214017802e0064008800100061f04023888b06be00c43e889d902724cbc64c82550036047c28388050e6621cc3fd8921000e018a026cc8d0001012e1e08cb8802f31a4008c0010032004400b8d75000600bc5878b3f167a1ea4a5e402f83da0d9453f40178002000c023835f002e1f340f28cb321ba32440178328802f005c0138b0f002e0a6c013c00109d61f6410c4017804e005a023c0bb06ca030200bc00300f60a6c1b28af6802300044cb8001003200440578c8f11ea1ea43e880a08023000400c82e500060d7c0238ba711ea005c00840478032181200bccab0055004600887a9002d00f61bf8000806719d4026400380021f440018033007723e447b840f14ae2f0430c8b5e806b00641474003806a000c3df803b007a010e00085a10c621f441c28c990a061564051403d800200ec01a94191dad00ee01a8003006f00042d087bf0c620e14275932f157a134c01b80c3121d00de64d923f003d00d61d980338062000a017c8051e9500160028b7e80574cb400040279aea0002012c9970001008e68a80008007000c010c7d10001006e0a38a4c801b030c07f400b904e0002001c00300162d7c8ba8b4e8017000c76e85cc8007003400c8003170a2d3c5e288f717121e940058b790002008c47c400b835a2cf2001c00d000600644c981db1dba2cfc47b826d0036188c2d0800b0041008e10c84ea80432cfc1e486c300ce55a200dcb5120022dea00cc0ab00010036000897d001a00d200bd36f27fd00465bd942b2ad1003647b826d00c223e2005c7a9162a0b641e48ca11b320e6c3a08a74800702bc76e80a0800300040058003001a1e1410a8011002e004439f800d00162c6c3c280bf00061dd455488a7110d005e001800d0f76005c0528140802f003408e40138cfa2d12006c0030002002c075801315e600340454013802602d40058433001a04c2009c01b0032005c009800b0866004439f80030eea36445ee90c7103e008c01086750121008e00585708043008c1ec81ed0842244c64b813f0ba21a2200dc00311d2005c009800b0866004439587b909b21e7c0f58ddf006600ba00cc00b0866008200bc00b000600041474013801610cc59a8085001b00c4001c00b002602fc536878516362ddc1c48003155229f448989310b961fc2001c0130002037c006801706be00643d28631187a02fc00587f116ee369c0008785125e2014371872d0006050421580db09ba020a00cc013003600643f8401b80261e140058b1b00b2003200bc0130002037c3c2800d0fe2024c0a0801713e60064009800d07121e1400587f1012605040008a6710be02fc58d8b771b4e249406f8a6d125e431c8b788050dc62244447842b0e5a37c4282918d13be132435f856c8033004c05f800b16360e240008a67066e27cc42f911916ee1e1453691f522de1be408a80e117021c94544401785da1fc405f800b16ee2c6c3c28001125e36448c786e30cd6249436185b9002e149c32f40138032009401380250032002c5d58013008e004439f928b0035009e0058bab0211009600c800b1756004c0238001172229a45a18b55163229f448985c711f1005e491872d0d86005c043811b004a07747bb4019801a0004005801900a6051200cc0010032058c010c00100d50066006801100160004078814902ad003600680bf0016017a006c00100160724005802b00ed002e008800b0032191c01b400b801a002c01380188017002c00080de801b006401b800d001600843c2400d80160e245a2800114ce02fc06f91190fe200ec0058019006e1e14068800b168a02fc3f8867d16da00640068036804b248c6094019804a0314000800b14ce1e1453680bf01be0e243f8801913e6169c0498141007a361435c867516064804080872d1246201440f882107c218f4025846b0a0a2aa44fc8df105a2157c6f08512807b002c3c280010fe2006406f8025007a2c0c0218389130627ca021c00b05de2aa201ec00b0f0a0004049814101be015401240198002002c5338389007a1fc406f873f004a1e1405f86230086014455480190dc64802028c5a9017e0b4471d88cb0e461c9405f86750b5229b4080920107be207c57086f91eca03b200cc00b0002037c396842f00a216f47b58d03237651e41f5801880a3248c3c8404b817e19d408083c1237e4c0a021c0010016299c42f80bf0b721b0c49280430dc62c0c390812c8087005c021828d0db1010e2dc801707d2015a00bc9230b721b0c1748017084900f6005809880772e944f980bf0002299c01d8784804b002c5a280bf0fe219f401280110e7e1e1401e802115520b441e7403d80620092010c0bf0042121a012c00b0002) (q (ReplayFast.packedGroup 6 0x2a004c00300020014006802b0022004c0038015155201e41798ba100360504022892500322c6c4968a370a72297c9df8c2b07820f741168765009238144e789f1051208ec0048107034e1d6c2e484b480370004006802b0026001c0018011000a2e841798079072a24b451b8539277e0f4461583d308d608e44b687f0802b001401a800a802300040018b028003002c001800d0026004401e8015095e000200ac00b00060034008803d163605041e48013125d004600680030022004c2574011801a002c0018013002a00c455287f1125a19ac33e801d168a1b1c6b080030fe20034001800b002200c455287c70026348c4968b450cd600b402d834127c608047df4015800e0034001801916360bcc78e81408027001c006800b0006201440c806705e5003e3ba800b800a000c01080de800f00140018a66800b0084003801b0009001e0068003168a00640138b1a800b000c00680050fe200940149200800b000c1c4801313e6001c49287f10b4e002c58d801f160600a4007800500060034015872116361fc40228393155224b462686850d0e0b6c49787e507820f6c116846b037e3812002c00500da001a005c003000e00540148003001604bc5a24015800e00bc49280150009004e0068003000a0e240038023160600a439087f1125a00fc00940078006001c58d8141006e009601180048017000c0068d230fe1001e0058005801a00ac001801916360bcc00389f3000a1ae43f88675006602c41c485a10072248c1c987190fb2369c90083c107b60f7440288230faa2e0496989a92206041404e804d0222057c0128442802f003401586850d0e17d2002c0030712006458d8039003e00a400382f3001e1f64581803b0b4201140088025027613ac3188c830086229c03e86c50afe126c66f88bd23da046c1578183002e0014229403b800627cc3f885a70e32276404d401f8006007c05840278fe202c40464007801a00ac001803b00720e24179871911161fc401f8027000d00fe001800d0d8616e4492801f160600a4007812c8077000c0068b4500322c6c3f880b10cfa01a201cc0030fe200e401d89f30b4e00942c7403b800600343f8803900322c6c0a080370792189c6d389210b721b0c2d087d909d6140c24d840b19be197a01cc00300322c6c0a080b1006f000c00680291b3100ce001800d1d6e2c0a015c00314d9003600180be800300cc49180450056019c0478835205a2a9402a812100ba0004704800c8067248c0298aa50412017a00ac03f00a20054981867880631ccc022801703fa46d2006c92300ca013c65e851f00c500161e0804a8007000c022800d000a00c407a806f006500c600280310032011c47b4031800a00c407488f4806300640358604800b000c022803700721e9401d8005006100ee3958060806300e40188019001a00ea01cc019000a00e48778058807300140188019166e49fc5864005806e0044002801900e900de0108031001a03dc07790ef00670034010826c80630084018800d006603cc136801924fe352a019c00501e2000a002c0410072001403b8036800b010401c800d00e601c400c8005006600ee02b803a8067003402080331c8e03e2037c01100dd01060018037008a0104395807b0f4a018203dc003124a00dc02280410ce236b203bc80500cd0106020892d001a4dbc072816f00e700c401b4041801a000c01b804100e616e406e909080e701c400c800d174e00ec02b88f48083201402080d480e300dc00c800d051d0076492801c806f0084006803680033a14000406f81120002036c42d000101ae4be800080cf2d9c000406390d20002030cc570001017e7de800080bb503c0004055a3a60002029ce6700010136728800080970c84000404585ce0002017c3e7000100ae0f28000802f075c0004011870a0002006c00100060b9c008800c802b00040258aa51d090046000838503ca32cc015400d8002000c00a801101420e1400c89970fb218c42d0941909d6015464c80470a06017424d80cd0266102c2ac8cd7175a003200ac011015a01140504011802a005c01787d90b4218c428184ad003600440308675212500be47a8001132e00ba00ac017009a0064445805f00ce014c00a8031174e01ac60188730e66018a035ca59000d018e00189230d563322029cb3d035a2de200ac7a9184a01ec00a404d802e00644458003191e0134302876f1696001a00bc003002e0284029801f019a015600d84eb034a02ba029c0ad008b006405a8045008e4002022c0ad016a1874001804d0089007e000892505ce556c01f804b05d22a94027805b0a3e0e4200bc00100a6000c00f8925070a1f6400d86310b42506464c850300ba0ba420580630276005c9a080ff016e1f6431885a10a0612b400d80550022018465281b280c71b0c28d40618036004401381c280ab23d4017c019004e00bc47b40538002265c00f404d80020e143e0843f25c6251c1a1404b800200fc031401f8002007c3ec838519320064001892505ce0184033804d00a604e4997825700963812029c0550df901360008003007e018c0008003007e24941738aa500a639b47048e51197a110c1e2817b0fea1fdc29387f3009a117a033c019166a00440d58b0a80c3007c02fc01900be018447a406384a6371439d91d3105e02a2030c61d02e2) (ReplayFast.packedGroup 2 0x3002600342578011001a003c00180070026006458d8c6507b624b43f880171436002439f87af001600140008003000e003401580110026006458d8079002a31941ee83db125a1fc4342846b133a2aa40048d9902820114492867113e6169c083867d25c2224c61a853f0ac21f9a00cc009007a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473924 : (runProg 6 (evenMask 217) (s2473924,get4 s2473924 0) p2473924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h58 h59 h61 h63 h64 h76 h84 h100 h106 h122 h127 h191
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u20 := (R u84 Z951 84)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u142 := (R Z3451 u206 206)
  have u145 := (R Z3479 u207 207)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2473924 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2751,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z931 84),Z3668,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1523,Z2213⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2853 u127 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z3949,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1637,Z2343⟩,⟨⟨(R u76 (R Z578 u68 68) 76),Z3084,(R u76 (R Z578 u68 68) 76),(R u76 (R Z578 u68 68) 76)⟩,⟨Z1275,Z4059,Z1275,Z1275⟩,(R u100 (R Z1850 u68 68) 100),Z2473⟩,⟨⟨Z735,Z3375,Z735,Z735⟩,⟨(R u76 Z1413 76),Z4144,(R u76 Z1413 76),(R u76 Z1413 76)⟩,(R u71 Z2004 71),(R Z2617 u179 179)⟩⟩,⟨⟨⟨Z35,Z2768,Z35,Z35⟩,⟨(R u84 (R Z998 u68 68) 84),Z3810,(R u84 (R Z998 u68 68) 84),(R u84 (R Z998 u68 68) 84)⟩,(R u63 Z1541 63),(R (R Z2248 u12 12) u36 36)⟩,⟨⟨(R Z391 u137 137),Z2888,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u71 Z1148 71),Z3967,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1676 65),(R Z2380 u106 106)⟩,⟨⟨Z616,(R u121 Z3148 121),Z616,Z616⟩,⟨(R Z1317 u122 122),(R Z4079 u106 106),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1889,(R u57 Z2499 57)⟩,⟨⟨Z789,Z3427,Z789,Z789⟩,⟨(R (R Z1454 u61 61) u157 157),Z4165,(R (R Z1454 u61 61) u157 157),(R (R Z1454 u61 61) u157 157)⟩,(R u100 Z2054 100),Z2645⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2792,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1031,Z3909,Z1031,Z1031⟩,(R Z1584 u127 127),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u76 Z448 76),Z2910,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u84 Z1196 84),Z3989,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R Z1744 u106 106),(R u63 Z2401 63)⟩,⟨⟨(R u6 Z650 6),(R Z3205 u122 122),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1353,Z4097,Z1353,Z1353⟩,(R u6 Z1921 6),Z2542⟩,⟨⟨(R u65 Z832 65),Z3500,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1481,(R u121 Z2109 121),(R u84 Z2680 84)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2813,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),Z3927,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1619,Z2324⟩,⟨⟨Z512,(R (R u121 Z2945 121) u122 122),Z512,Z512⟩,⟨(R u57 Z1235 57),Z4007,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1789,Z2448⟩,⟨⟨(R u7 Z688 7),(R Z3311 u127 127),(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1376,Z4126,Z1376,Z1376⟩,(R u7 Z1962 7),Z2571⟩,⟨⟨(R u84 Z882 84),Z3582,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1500,Z2170,Z2707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2755,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z939,Z3691,Z939,Z939⟩,Z1529,Z2217⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z2858 u127 127),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z3953,Z1110,Z1110⟩,(R u1 Z1644 1),Z2351⟩,⟨⟨Z584,Z3095,Z584,Z584⟩,⟨Z1283,Z4064,Z1283,Z1283⟩,Z1860,Z2481⟩,⟨⟨(R Z760 u12 12),Z3382,(R Z760 u12 12),(R Z760 u12 12)⟩,⟨(R u76 Z1417 76),Z4149,(R u76 Z1417 76),(R u76 Z1417 76)⟩,Z2025,Z2623⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2779,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 (R Z1002 u68 68) 84),Z3854,(R u84 (R Z1002 u68 68) 84),(R u84 (R Z1002 u68 68) 84)⟩,(R u63 Z1549 63),(R u100 Z2257 100)⟩,⟨⟨(R u65 Z403 65),Z2893,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1155 71),Z3971,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1684 65),Z2384⟩,⟨⟨Z625,Z3158,Z625,Z625⟩,⟨(R Z1321 u122 122),Z4083,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1900 u69 69),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z802 1),Z3446,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1460,(R u57 Z2070 57),Z2649⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2797,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1037,Z3913,Z1037,Z1037⟩,Z1598,Z2304⟩,⟨⟨(R Z472 u106 106),(R u57 Z2928 57),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1204,Z3995,Z1204,Z1204⟩,Z1763,Z2413⟩,⟨⟨(R u70 Z661 70),(R Z3209 u122 122),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1360,(R Z4113 u106 106),Z1360,Z1360⟩,(R u70 Z1935 70),Z2548⟩,⟨⟨Z840,Z3519,Z840,Z840⟩,Z1485,Z2122,Z2684⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2818,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),Z3931,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1623,Z2328⟩,⟨⟨(R u76 Z554 76),(R u121 Z3039 121),(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R u121 Z1251 121),Z4011,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u100 Z1828 100),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z700 7),(R Z3315 u127 127),(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1400 u12 12) u20 20),Z4130,(R (R Z1400 u12 12) u20 20),(R (R Z1400 u12 12) u20 20)⟩,(R u7 Z1973 7),Z2586⟩,⟨⟨Z896,Z3613,Z896,Z896⟩,Z1509,Z2183,(R (R Z2725 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z979 84),Z3729,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1533,Z2221⟩,⟨⟨(R u1 Z370 1),Z2872,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),Z3959,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1655 1),Z2359⟩,⟨⟨(R Z601 u5 5),(R Z3100 u122 122),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4069,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R Z1874 u5 5),Z2485⟩,⟨⟨Z769,Z3388,Z769,Z769⟩,⟨(R u84 (R u76 Z1421 76) 84),Z4154,(R u84 (R u76 Z1421 76) 84),(R u84 (R u76 Z1421 76) 84)⟩,Z2039,Z2637⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2783,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1008,Z3897,Z1008,Z1008⟩,Z1562,(R u100 (R u76 Z2267 76) 100)⟩,⟨⟨(R u65 Z411 65),Z2900,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1172,Z3975,Z1172,Z1172⟩,Z1701,(R u63 Z2388 63)⟩,⟨⟨Z633,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z633,Z633⟩,⟨Z1328,Z4087,Z1328,Z1328⟩,(R Z1904 u69 69),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z809 1),Z3472,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1468,(R u57 Z2078 57),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2803,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1045,Z3919,Z1045,Z1045⟩,(R (R Z1610 u64 64) u160 160),Z2309⟩,⟨⟨(R Z495 u12 12),(R u121 Z2937 121),(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u57 Z1220 57),Z3999,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1774 100),(R Z2429 u127 127)⟩,⟨⟨(R u70 Z670 70),Z3303,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1368,(R Z4117 u106 106),Z1368,Z1368⟩,(R u70 Z1944 70),Z2557⟩,⟨⟨(R Z866 u20 20),Z3525,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1490,Z2130,(R u84 Z2688 84)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u63 Z2824 63),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z3935,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1627,Z2333⟩,⟨⟨(R u76 Z565 76),Z3052,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R u121 Z1258 121),Z4050,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u100 Z1836 100),Z2463⟩,⟨⟨(R u71 Z720 71),Z3320,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1405,Z4135,Z1405,Z1405⟩,(R u71 Z1991 71),(R Z2592 u122 122)⟩,⟨⟨Z913,Z3641,Z913,Z913⟩,Z1513,(R (R Z2195 u59 59) u171 171),Z2733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z988 84),Z3793,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1537,Z2226⟩,⟨⟨(R u1 Z379 1),(R (R Z2884 u64 64) u184 184),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z3963,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1661 u161 161),Z2371⟩,⟨⟨Z609,(R Z3104 u122 122),Z609,Z609⟩,⟨Z1303,Z4073,Z1303,Z1303⟩,Z1881,(R u57 Z2490 57)⟩,⟨⟨(R u76 Z777 76),Z3417,(R u76 Z777 76),(R u76 Z777 76)⟩,⟨(R (R Z1450 u61 61) u157 157),Z4159,(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩,Z2045,Z2641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2787,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1022,Z3901,Z1022,Z1022⟩,Z1571,Z2283⟩,⟨⟨Z431,Z2906,Z431,Z431⟩,⟨(R u84 Z1190 84),Z3985,(R u84 Z1190 84),(R u84 Z1190 84)⟩,(R u100 Z1720 100),(R u63 Z2394 63)⟩,⟨⟨(R u6 Z642 6),Z3198,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4093,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u6 Z1914 6),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z824 65),Z3491,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1477,(R u121 Z2102 121),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2807,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1055 u69 69),Z3923,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1615,Z2317⟩,⟨⟨(R u76 Z504 76),(R u121 Z2941 121),(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R u57 Z1229 57),Z4003,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1780 100),(R Z2434 u127 127)⟩,⟨⟨(R u70 Z677 70),Z3307,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1372,(R Z4121 u106 106),Z1372,Z1372⟩,(R u70 Z1950 70),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u84 Z875 84),Z3550,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1494,(R (R Z2140 u58 58) u170 170),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2838,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),Z3941,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1633,Z2339⟩,⟨⟨(R u76 (R Z574 u68 68) 76),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u76 (R Z574 u68 68) 76),(R u76 (R Z574 u68 68) 76)⟩,⟨Z1269,Z4055,Z1269,Z1269⟩,(R u100 Z1846 100),Z2467⟩,⟨⟨(R u71 Z727 71),Z3327,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u84 (R u76 Z1409 76) 84),Z4140,(R u84 (R u76 Z1409 76) 84),(R u84 (R u76 Z1409 76) 84)⟩,(R u71 Z1999 71),Z2598⟩,⟨⟨(R u84 Z925 84),Z3661,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1518,Z2206,Z2747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2752,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z933 84),Z3670,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1525,Z2214⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z2854 u127 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z3950,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1638,Z2345⟩,⟨⟨(R u76 (R Z579 u68 68) 76),Z3085,(R u76 (R Z579 u68 68) 76),(R u76 (R Z579 u68 68) 76)⟩,⟨Z1277,Z4060,Z1277,Z1277⟩,(R u100 (R Z1851 u68 68) 100),Z2475⟩,⟨⟨Z739,Z3376,Z739,Z739⟩,⟨Z1414,Z4145,Z1414,Z1414⟩,Z2005,(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2770,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z999 84),Z3816,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u63 Z1543 63),(R u100 Z2254 100)⟩,⟨⟨(R u65 Z396 65),Z2889,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z3968,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1679 65),(R Z2381 u106 106)⟩,⟨⟨Z618,(R u121 Z3149 121),Z618,Z618⟩,⟨(R Z1318 u122 122),Z4080,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1890,(R u57 Z2502 57)⟩,⟨⟨Z792,Z3441,Z792,Z792⟩,Z1456,Z2061,Z2646⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2793,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1032,Z3910,Z1032,Z1032⟩,(R Z1585 u127 127),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u76 Z450 76),Z2911,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1198,Z3990,Z1198,Z1198⟩,Z1746,Z2409⟩,⟨⟨(R u6 Z651 6),(R Z3206 u122 122),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1354,Z4098,Z1354,Z1354⟩,(R u6 Z1923 6),Z2544⟩,⟨⟨(R u65 Z834 65),Z3501,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1482,(R Z2112 u106 106),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u63 Z2814 63),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1065 6),Z3928,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1620,Z2325⟩,⟨⟨Z516,(R u121 Z3027 121),Z516,Z516⟩,⟨Z1237,Z4008,Z1237,Z1237⟩,Z1798,Z2450⟩,⟨⟨(R u7 Z691 7),(R Z3312 u127 127),(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1379,Z4127,Z1379,Z1379⟩,(R u7 Z1965 7),Z2573⟩,⟨⟨(R u84 Z884 84),Z3583,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1502,Z2172,(R (R Z2721 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z942,Z3694,Z942,Z942⟩,Z1530,Z2218⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2859,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1113 7),Z3954,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1647 1),Z2353⟩,⟨⟨Z590,Z3096,Z590,Z590⟩,⟨(R (R Z1291 u58 58) u154 154),(R Z4066 u106 106),(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1864,Z2482⟩,⟨⟨(R Z761 u12 12),Z3384,(R Z761 u12 12),(R Z761 u12 12)⟩,⟨(R u84 (R u76 Z1418 76) 84),Z4150,(R u84 (R u76 Z1418 76) 84),(R u84 (R u76 Z1418 76) 84)⟩,(R Z2033 u36 36),Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2780,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 (R Z1003 u68 68) 84),Z3866,(R u84 (R Z1003 u68 68) 84),(R u84 (R Z1003 u68 68) 84)⟩,(R u63 Z1550 63),(R u100 (R u76 Z2258 76) 100)⟩,⟨⟨(R u65 Z405 65),Z2894,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z3972,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1687,(R u63 Z2385 63)⟩,⟨⟨(R Z627 u69 69),Z3178,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1322,Z4084,Z1322,Z1322⟩,(R Z1901 u69 69),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z804 1),Z3469,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1462,(R u57 Z2072 57),Z2652⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2800,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1039,Z3914,Z1039,Z1039⟩,Z1599,Z2305⟩,⟨⟨Z474,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z474,Z474⟩,⟨(R u84 Z1207 84),Z3996,(R u84 Z1207 84),(R u84 Z1207 84)⟩,(R Z1768 u36 36),Z2415⟩,⟨⟨(R u70 Z664 70),(R Z3210 u122 122),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1362,(R Z4114 u106 106),Z1362,Z1362⟩,(R u70 Z1938 70),Z2551⟩,⟨⟨Z845,Z3521,Z845,Z845⟩,Z1486,Z2124,(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u63 Z2820 63),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1073 6),Z3932,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1624,Z2329⟩,⟨⟨(R u76 Z556 76),(R u121 Z3040 121),(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R u121 Z1252 121),Z4012,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1830 100),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z701 7),Z3317,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1402,Z4132,Z1402,Z1402⟩,(R u7 Z1976 7),(R Z2588 u122 122)⟩,⟨⟨Z898,Z3632,Z898,Z898⟩,Z1510,(R (R Z2191 u59 59) u171 171),(R (R Z2726 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z981 84),Z3746,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1534,Z2222⟩,⟨⟨(R u1 Z373 1),(R (R Z2880 u64 64) u184 184),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z3960,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1656 1),Z2363⟩,⟨⟨(R Z602 u5 5),(R Z3101 u122 122),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4070,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R Z1875 u5 5),Z2486⟩,⟨⟨(R u76 Z771 76),Z3390,(R u76 Z771 76),(R u76 Z771 76)⟩,⟨Z1428,Z4155,Z1428,Z1428⟩,Z2040,Z2638⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2784,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1013,Z3898,Z1013,Z1013⟩,Z1563,(R u76 Z2268 76)⟩,⟨⟨(R u65 Z412 65),Z2901,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1178,Z3976,Z1178,Z1178⟩,Z1710,Z2389⟩,⟨⟨(R u6 Z635 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1330,Z4088,Z1330,Z1330⟩,Z1905,(R u121 Z2525 121)⟩,⟨⟨(R u1 Z811 1),Z3475,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1471,(R u57 Z2080 57),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2804,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1048,Z3920,Z1048,Z1048⟩,(R (R Z1611 u64 64) u160 160),Z2311⟩,⟨⟨(R Z496 u12 12),(R u121 Z2938 121),(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u57 Z1223 57),Z4000,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1775 100),(R Z2431 u127 127)⟩,⟨⟨(R u70 Z673 70),Z3304,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1369,(R Z4118 u106 106),Z1369,Z1369⟩,(R u70 Z1946 70),Z2560⟩,⟨⟨(R Z868 u20 20),Z3545,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1491,Z2132,(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2833,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z3936,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1628,Z2334⟩,⟨⟨(R u76 Z566 76),Z3072,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨(R u121 Z1260 121),(R Z4052 u106 106),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u100 Z1837 100),Z2464⟩,⟨⟨(R u71 Z721 71),Z3321,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u84 Z1406 84),Z4136,(R u84 Z1406 84),(R u84 Z1406 84)⟩,(R u71 Z1993 71),(R Z2593 u122 122)⟩,⟨⟨Z916,Z3642,Z916,Z916⟩,Z1514,(R (R Z2196 u59 59) u171 171),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2765,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z990 84),Z3794,(R u84 Z990 84),(R u84 Z990 84)⟩,(R u63 Z1538 63),Z2229⟩,⟨⟨(R u1 Z382 1),(R (R Z2885 u64 64) u184 184),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1142 71),Z3964,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1670 65),(R Z2376 u106 106)⟩,⟨⟨Z610,(R u121 Z3136 121),Z610,Z610⟩,⟨Z1306,Z4074,Z1306,Z1306⟩,Z1883,(R u57 Z2493 57)⟩,⟨⟨(R u76 Z778 76),Z3420,(R u76 Z778 76),(R u76 Z778 76)⟩,⟨(R (R Z1451 u61 61) u157 157),Z4160,(R (R Z1451 u61 61) u157 157),(R (R Z1451 u61 61) u157 157)⟩,(R u100 Z2048 100),Z2642⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2788,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1025 u5 5),Z3902,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1572,Z2294⟩,⟨⟨Z440,Z2907,Z440,Z440⟩,⟨Z1191,Z3986,Z1191,Z1191⟩,(R u100 Z1722 100),(R u63 Z2396 63)⟩,⟨⟨(R u6 Z644 6),Z3199,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4094,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u6 Z1915 6),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z826 65),Z3495,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1478,(R u121 Z2104 121),(R u84 Z2677 84)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u63 Z2808 63),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1056 u69 69),Z3924,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1616,Z2318⟩,⟨⟨(R u76 Z506 76),(R u121 Z2942 121),(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R u57 Z1231 57),Z4004,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1783,Z2435⟩,⟨⟨(R u70 Z679 70),Z3308,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1373,Z4123,Z1373,Z1373⟩,(R u70 Z1951 70),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z876,Z3551,Z876,Z876⟩,Z1496,(R (R Z2141 u58 58) u170 170),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2839,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z3942,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1634,Z2340⟩,⟨⟨(R u76 (R Z575 u68 68) 76),(R (R (R Z3076 u58 58) u59 59) u188 188),(R u76 (R Z575 u68 68) 76),(R u76 (R Z575 u68 68) 76)⟩,⟨Z1271,Z4056,Z1271,Z1271⟩,(R u100 (R Z1847 u68 68) 100),Z2469⟩,⟨⟨(R u71 Z729 71),Z3328,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u84 Z1410 84),Z4141,(R u84 Z1410 84),(R u84 Z1410 84)⟩,(R u71 Z2000 71),Z2610⟩,⟨⟨(R u84 Z926 84),Z3663,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1519,Z2207,Z2748⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z3689,Z935,Z935⟩,Z1526,Z2215⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z2856 u127 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),Z3951,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1639,Z2346⟩,⟨⟨Z580,Z3087,Z580,Z580⟩,⟨Z1280,Z4061,Z1280,Z1280⟩,Z1852,Z2476⟩,⟨⟨Z749,Z3378,Z749,Z749⟩,⟨(R u84 (R u76 Z1415 76) 84),Z4147,(R u84 (R u76 Z1415 76) 84),(R u84 (R u76 Z1415 76) 84)⟩,Z2011,(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2771,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 (R Z1000 u68 68) 84),Z3817,(R u84 (R Z1000 u68 68) 84),(R u84 (R Z1000 u68 68) 84)⟩,(R u63 Z1544 63),Z2255⟩,⟨⟨(R u65 Z399 65),Z2890,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z3969,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1681 65),Z2382⟩,⟨⟨Z619,(R u121 Z3150 121),Z619,Z619⟩,⟨(R Z1319 u122 122),Z4081,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1892,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z795 1),Z3443,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1457,Z2064,Z2647⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2794,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1034,Z3911,Z1034,Z1034⟩,(R Z1586 u127 127),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z453,(R u57 Z2926 57),Z453,Z453⟩,⟨(R u84 Z1200 84),(R Z3993 u106 106),(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1757,Z2410⟩,⟨⟨(R u6 Z653 6),(R Z3207 u122 122),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1355,Z4099,Z1355,Z1355⟩,(R u6 Z1924 6),Z2545⟩,⟨⟨(R u65 Z835 65),Z3505,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1483,Z2119,(R u84 Z2682 84)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u63 Z2815 63),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1067 6),Z3929,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1621,Z2326⟩,⟨⟨Z519,(R u121 Z3028 121),Z519,Z519⟩,⟨(R u121 Z1246 121),Z4009,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1826 100),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z694 7),(R Z3313 u127 127),(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1382,Z4128,Z1382,Z1382⟩,(R u7 Z1967 7),Z2579⟩,⟨⟨(R u84 Z886 84),Z3585,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1506,Z2174,(R (R Z2722 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,Z3696,Z950,Z950⟩,Z1531,Z2219⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2860,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),(R Z3957 u106 106),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1650 1),Z2357⟩,⟨⟨Z596,Z3097,Z596,Z596⟩,⟨(R (R Z1292 u58 58) u154 154),Z4067,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1866,Z2483⟩,⟨⟨(R u76 Z766 76),Z3385,(R u76 Z766 76),(R u76 Z766 76)⟩,⟨(R u84 Z1419 84),Z4151,(R u84 Z1419 84),(R u84 Z1419 84)⟩,(R Z2034 u36 36),Z2632⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2781,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1004,Z3868,Z1004,Z1004⟩,(R u63 Z1552 63),(R u76 Z2259 76)⟩,⟨⟨(R u65 Z408 65),Z2896,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1158,Z3973,Z1158,Z1158⟩,Z1693,Z2386⟩,⟨⟨(R Z628 u69 69),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1324,Z4085,Z1324,Z1324⟩,(R Z1902 u69 69),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z806 1),Z3470,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1465,(R u57 Z2074 57),Z2658⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2801,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1041,(R Z3917 u106 106),Z1041,Z1041⟩,Z1601,Z2306⟩,⟨⟨Z490,(R u121 Z2935 121),Z490,Z490⟩,⟨Z1213,Z3997,Z1213,Z1213⟩,(R Z1769 u36 36),Z2419⟩,⟨⟨(R u70 Z667 70),Z3301,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,(R Z4115 u106 106),Z1365,Z1365⟩,(R u70 Z1940 70),Z2553⟩,⟨⟨Z854,Z3522,Z854,Z854⟩,Z1487,Z2126,(R u84 Z2686 84)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u63 Z2821 63),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),Z3933,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1625,Z2330⟩,⟨⟨(R u76 Z557 76),(R u121 Z3041 121),(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R u121 Z1255 121),Z4048,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z1831 100),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u71 Z714 71),Z3318,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u84 Z1403 84),Z4133,(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R Z1979 u167 167),(R Z2589 u122 122)⟩,⟨⟨Z909,Z3633,Z909,Z909⟩,Z1511,(R (R Z2193 u59 59) u171 171),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z982 84),Z3749,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1535,Z2223⟩,⟨⟨(R u1 Z376 1),(R (R Z2881 u64 64) u184 184),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1127 7),Z3961,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1658 1),Z2365⟩,⟨⟨(R Z604 u5 5),(R Z3102 u122 122),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1297,Z4071,Z1297,Z1297⟩,Z1879,Z2487⟩,⟨⟨(R u76 Z772 76),Z3412,(R u76 Z772 76),(R u76 Z772 76)⟩,⟨Z1433,Z4156,Z1433,Z1433⟩,(R u100 Z2042 100),Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2785,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1017,Z3899,Z1017,Z1017⟩,Z1565,(R u100 (R u76 Z2269 76) 100)⟩,⟨⟨Z417,Z2903,Z417,Z417⟩,⟨(R Z1184 u20 20),Z3983,(R Z1184 u20 20),(R Z1184 u20 20)⟩,(R Z1715 u36 36),(R u63 Z2390 63)⟩,⟨⟨(R u6 Z638 6),Z3188,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1344 u59 59) u155 155),(R Z4091 u106 106),(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u6 Z1909 6),(R u121 Z2528 121)⟩,⟨⟨(R Z814 u145 145),Z3488,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1475,(R u57 Z2081 57),Z2674⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2805,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1051 u69 69),Z3921,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1612 u64 64) u160 160),Z2313⟩,⟨⟨(R u76 Z501 76),(R u121 Z2939 121),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u57 Z1225 57),Z4001,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1777 100),(R Z2432 u127 127)⟩,⟨⟨(R u70 Z674 70),Z3305,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1370,(R Z4119 u106 106),Z1370,Z1370⟩,(R u70 Z1947 70),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u84 Z872 84),Z3546,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1492,Z2135,(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2835,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z3939,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1629,Z2335⟩,⟨⟨(R u76 Z569 76),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R u121 Z1261 121),Z4053,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u100 Z1839 100),Z2465⟩,⟨⟨(R u71 Z723 71),Z3323,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u76 Z1407 76),Z4137,(R u76 Z1407 76),(R u76 Z1407 76)⟩,(R u71 Z1994 71),Z2594⟩,⟨⟨(R Z919 u20 20),Z3644,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1516,Z2201,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2766,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z992 84),Z3795,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1539,Z2235⟩,⟨⟨(R u1 Z385 1),Z2886,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1144 71),Z3965,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1673 65),(R Z2377 u106 106)⟩,⟨⟨Z612,(R u121 Z3137 121),Z612,Z612⟩,⟨Z1307,Z4075,Z1307,Z1307⟩,Z1884,(R u57 Z2496 57)⟩,⟨⟨Z781,Z3422,Z781,Z781⟩,⟨(R (R Z1452 u61 61) u157 157),Z4162,(R (R Z1452 u61 61) u157 157),(R (R Z1452 u61 61) u157 157)⟩,(R u100 Z2049 100),Z2643⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2790,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1027 u5 5),Z3907,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1582 u127 127),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R Z442 u12 12),Z2908,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨Z1193,Z3987,Z1193,Z1193⟩,Z1725,(R u63 Z2398 63)⟩,⟨⟨(R u6 Z647 6),Z3200,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4095,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R u6 Z1918 6),Z2537⟩,⟨⟨(R u65 Z828 65),Z3496,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1479,(R u121 Z2106 121),Z2678⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2810,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z3925,Z1057,Z1057⟩,Z1617,Z2320⟩,⟨⟨(R u76 Z507 76),(R u121 Z2943 121),(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R u57 Z1232 57),Z4005,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1784,Z2444⟩,⟨⟨Z682,Z3309,Z682,Z682⟩,⟨Z1374,Z4124,Z1374,Z1374⟩,Z1952,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z878,Z3557,Z878,Z878⟩,Z1497,(R (R Z2142 u58 58) u170 170),Z2700⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2844,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z3947,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1635,Z2341⟩,⟨⟨(R u76 Z576 76),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1272,Z4057,Z1272,Z1272⟩,(R u100 (R Z1848 u68 68) 100),Z2471⟩,⟨⟨(R u71 Z730 71),Z3372,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u76 Z1411 76),Z4142,(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u71 Z2002 71),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u84 Z928 84),Z3665,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1520,Z2209,Z2749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z937,Z3690,Z937,Z937⟩,Z1528,Z2216⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z2857 u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z3952,Z1105,Z1105⟩,Z1640,Z2348⟩,⟨⟨Z583,Z3088,Z583,Z583⟩,⟨Z1281,Z4063,Z1281,Z1281⟩,Z1855,Z2477⟩,⟨⟨Z755,Z3380,Z755,Z755⟩,⟨(R u84 Z1416 84),Z4148,(R u84 Z1416 84),(R u84 Z1416 84)⟩,Z2019,(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2776,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 (R Z1001 u68 68) 84),Z3823,(R u84 (R Z1001 u68 68) 84),(R u84 (R Z1001 u68 68) 84)⟩,(R u63 Z1547 63),(R u76 Z2256 76)⟩,⟨⟨(R u65 Z402 65),Z2892,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1153 71),Z3970,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1682 65),Z2383⟩,⟨⟨Z622,(R Z3155 u127 127),Z622,Z622⟩,⟨(R Z1320 u122 122),Z4082,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1895,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z798 1),Z3445,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1459,(R u57 Z2067 57),Z2648⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2796,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1035,Z3912,Z1035,Z1035⟩,Z1587,Z2303⟩,⟨⟨(R u76 Z459 76),(R u57 Z2927 57),(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u84 Z1202 84),(R Z3994 u106 106),(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1760,Z2412⟩,⟨⟨(R Z656 u142 142),Z3208,(R Z656 u142 142),(R Z656 u142 142)⟩,⟨Z1356,Z4100,Z1356,Z1356⟩,(R u6 Z1925 6),Z2547⟩,⟨⟨(R u65 Z837 65),Z3517,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1484,Z2121,(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u63 Z2817 63),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),Z3930,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1622,Z2327⟩,⟨⟨Z526,(R u121 Z3029 121),Z526,Z526⟩,⟨(R u121 Z1249 121),Z4010,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1827 100),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u7 Z697 7),(R Z3314 u127 127),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1388,Z4129,Z1388,Z1388⟩,(R u7 Z1971 7),Z2583⟩,⟨⟨Z889,Z3602,Z889,Z889⟩,Z1508,Z2181,(R (R Z2724 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z978 84),Z3725,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1532,Z2220⟩,⟨⟨Z368,Z2871,Z368,Z368⟩,⟨(R u7 Z1118 7),(R Z3958 u106 106),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1653 1),Z2358⟩,⟨⟨Z599,(R Z3099 u122 122),Z599,Z599⟩,⟨(R (R Z1293 u58 58) u154 154),Z4068,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1869,Z2484⟩,⟨⟨Z768,Z3386,Z768,Z768⟩,⟨(R u76 Z1420 76),Z4153,(R u76 Z1420 76),(R u76 Z1420 76)⟩,(R u100 Z2038 100),Z2636⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1006,Z3896,Z1006,Z1006⟩,Z1561,(R u100 Z2266 100)⟩,⟨⟨(R u65 Z409 65),Z2899,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1163,Z3974,Z1163,Z1163⟩,Z1698,Z2387⟩,⟨⟨(R Z631 u69 69),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1325,Z4086,Z1325,Z1325⟩,(R Z1903 u69 69),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z808 1),Z3471,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1466,(R u57 Z2076 57),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2802,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1043,(R Z3918 u106 106),Z1043,Z1043⟩,(R (R Z1609 u64 64) u160 160),Z2307⟩,⟨⟨Z493,(R u121 Z2936 121),Z493,Z493⟩,⟨Z1216,Z3998,Z1216,Z1216⟩,(R u100 Z1773 100),Z2421⟩,⟨⟨(R u70 Z668 70),Z3302,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1367,(R Z4116 u106 106),Z1367,Z1367⟩,(R u70 Z1941 70),Z2554⟩,⟨⟨Z863,Z3524,Z863,Z863⟩,Z1488,Z2128,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u63 Z2823 63),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z3934,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1626,Z2332⟩,⟨⟨(R u76 Z560 76),(R Z3050 u127 127),(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R u121 Z1257 121),Z4049,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u100 Z1833 100),Z2462⟩,⟨⟨(R u71 Z717 71),Z3319,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u76 Z1404 76),Z4134,(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u71 Z1988 71),(R Z2591 u122 122)⟩,⟨⟨Z911,Z3635,Z911,Z911⟩,Z1512,(R (R Z2194 u59 59) u171 171),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z984 84),Z3756,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1536,Z2224⟩,⟨⟨(R u1 Z377 1),(R (R Z2883 u64 64) u184 184),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1132 u151 151),Z3962,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R u1 Z1659 1),Z2369⟩,⟨⟨Z607,Z3103,Z607,Z607⟩,⟨Z1300,Z4072,Z1300,Z1300⟩,Z1880,Z2488⟩,⟨⟨Z775,Z3415,Z775,Z775⟩,⟨(R Z1449 u157 157),Z4158,(R Z1449 u157 157),(R Z1449 u157 157)⟩,(R u100 Z2043 100),Z2640⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2786,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1019,Z3900,Z1019,Z1019⟩,Z1566,Z2276⟩,⟨⟨Z421,Z2905,Z421,Z421⟩,⟨(R Z1186 u20 20),Z3984,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R Z1716 u36 36),(R u63 Z2392 63)⟩,⟨⟨(R u6 Z641 6),Z3192,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4092,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u6 Z1912 6),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z821 65),Z3489,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1476,(R u57 Z2083 57),Z2675⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2806,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z3922,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1613 u64 64) u160 160),Z2315⟩,⟨⟨(R u76 Z503 76),(R u121 Z2940 121),(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u57 Z1226 57),Z4002,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1778 100),(R Z2433 u127 127)⟩,⟨⟨(R u70 Z676 70),Z3306,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1371,(R Z4120 u106 106),Z1371,Z1371⟩,(R u70 Z1949 70),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u84 Z873 84),Z3547,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1493,(R (R Z2138 u58 58) u170 170),(R u84 Z2691 84)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2836,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z3940,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1631,Z2336⟩,⟨⟨(R u76 Z572 76),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u76 Z572 76),(R u76 Z572 76)⟩,⟨Z1263,Z4054,Z1263,Z1263⟩,(R u100 Z1842 100),Z2466⟩,⟨⟨(R u71 Z726 71),Z3325,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1408,Z4138,Z1408,Z1408⟩,(R u71 Z1997 71),Z2597⟩,⟨⟨(R Z921 u20 20),Z3651,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1517,Z2202,Z2745⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2767,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z995 84),Z3800,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1540,(R (R Z2245 u12 12) u36 36)⟩,⟨⟨(R u1 Z386 1),Z2887,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z3966,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1675 65),(R Z2378 u106 106)⟩,⟨⟨Z613,(R u121 Z3138 121),Z613,Z613⟩,⟨Z1312,Z4077,Z1312,Z1312⟩,Z1886,(R u57 Z2497 57)⟩,⟨⟨(R u76 Z784 76),Z3424,(R u76 Z784 76),(R u76 Z784 76)⟩,⟨(R (R Z1453 u61 61) u157 157),Z4163,(R (R Z1453 u61 61) u157 157),(R (R Z1453 u61 61) u157 157)⟩,Z2051,Z2644⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2791,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1028 u5 5),Z3908,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1583 u127 127),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R Z443 u12 12),Z2909,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u84 Z1194 84),Z3988,(R u84 Z1194 84),(R u84 Z1194 84)⟩,(R u100 Z1731 100),(R u63 Z2399 63)⟩,⟨⟨(R u6 Z648 6),Z3204,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1351,Z4096,Z1351,Z1351⟩,(R u6 Z1920 6),Z2541⟩,⟨⟨(R u65 Z830 65),Z3498,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1480,(R u121 Z2107 121),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u63 Z2811 63),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1060 6),Z3926,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1618,Z2323⟩,⟨⟨(R u76 Z510 76),(R u121 Z2944 121),(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R u57 Z1234 57),Z4006,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1786,Z2446⟩,⟨⟨Z686,Z3310,Z686,Z686⟩,⟨Z1375,Z4125,Z1375,Z1375⟩,Z1958,Z2570⟩,⟨⟨Z880,Z3559,Z880,Z880⟩,Z1499,(R (R Z2143 u58 58) u170 170),Z2706⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2845,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),Z3948,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1636,Z2342⟩,⟨⟨(R u76 (R Z577 u68 68) 76),Z3083,(R u76 (R Z577 u68 68) 76),(R u76 (R Z577 u68 68) 76)⟩,⟨Z1274,Z4058,Z1274,Z1274⟩,(R u100 (R Z1849 u68 68) 100),Z2472⟩,⟨⟨(R u71 Z732 71),Z3373,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u84 Z1412 84),Z4143,(R u84 Z1412 84),(R u84 Z1412 84)⟩,(R u71 Z2003 71),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u84 Z929 84),Z3666,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1522,Z2211,Z2750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473924 ok2473924)
