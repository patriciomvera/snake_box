import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2469308 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072701) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 10201636888) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665325) (lf 69825498701855)) (node (node (lf 1695879) (lf 3326211) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 14630469649) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 13134550210374361710628)) (node (node (lf 1677910037) (lf 3244337) (lf 1677910037) (lf 1677910037)) (node (lf 3959857203) (lf 138550948364346) (lf 3959857203) (lf 3959857203)) (lf 6241755211) (lf 16040960203)) (node (node (lf 6375596059) (lf 3408225) (lf 6375596059) (lf 6375596059)) (lf 66524279119897) (lf 1605780) (lf 16040911023))) (node (node (node (lf 1089541) (lf 1153060608667254972) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 15436128358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705591) (lf 140202699612367)) (node (node (lf 1812111379) (lf 3326221) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 92369177608216) (lf 11611234469) (lf 11611234469)) (lf 15369543875) (lf 61029808365607)) (node (node (lf 828750302635262088) (lf 3359035) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 31339638579237) (lf 131956697071716) (lf 31339638579237) (lf 31339638579237)) (lf 15906480325) (lf 62129722662989)) (node (node (lf 53328528793629) (lf 3539303) (lf 53328528793629) (lf 53328528793629)) (lf 12416622745) (lf 51133398278171) (lf 13577312605488510795824))) (node (node (node (lf 1630343) (lf 140754602934462) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 12080021511) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 141302345490593)) (node (node (lf 29139004465171) (lf 3162395) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243495) (lf 123156577386536) (lf 4228243495) (lf 4228243495)) (lf 13893165251) (lf 62129454243941)) (node (node (lf 120409073901723) (lf 3195205) (lf 120409073901723) (lf 120409073901723)) (lf 828761849185206420) (lf 14966989007) (lf 16980484301)) (node (node (lf 2886000675) (lf 3252619) (lf 2886000675) (lf 2886000675)) (lf 94905178124558541550665770) (lf 1810525) (lf 132506789224625))) (node (node (node (lf 1679533) (lf 141304224686305) (lf 1679533) (lf 1679533)) (node (lf 128104984289417) (lf 16643981319) (lf 128104984289417) (lf 128104984289417)) (lf 17248542881) (lf 15504023779)) (node (node (lf 10256524826167014998022) (lf 3211559) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62125695672361) (lf 139650057355316) (lf 62125695672361) (lf 62125695672361)) (lf 127557309071496) (lf 132506789404841)) (node (node (lf 10537361557) (lf 3227987) (lf 10537361557) (lf 10537361557)) (lf 100617327796375) (lf 123709085573325) (lf 69826438291535)) (node (node (lf 55528894275619) (lf 3539325) (lf 55528894275619) (lf 55528894275619)) (lf 846779546229620890) (lf 14832853149) (lf 2039929)))) (node (node (node (node (lf 548871) (lf 1711436586065690716) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 12080685108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021021) (lf 15101321435)) (node (node (lf 927837191354318982) (lf 3482023) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 15301640209) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 130307766132933)) (node (node (lf 2214797333) (lf 3424565) (lf 2214797333) (lf 2214797333)) (node (lf 3691405347) (lf 126458467762266) (lf 3691405347) (lf 3691405347)) (lf 7315529805) (lf 15906463915)) (node (node (lf 10805829787) (lf 3195235) (lf 10805829787) (lf 10805829787)) (lf 11511308765289616048152) (lf 1818822) (lf 140203773452463))) (node (node (node (lf 565253) (lf 69827243532351) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 16644087928) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 9371954918371161129118)) (node (node (lf 3422773267) (lf 3260687) (lf 3422773267) (lf 3422773267)) (node (lf 12685025453) (lf 119856968712216) (lf 12685025453) (lf 12685025453)) (lf 1679557) (lf 13208364209916567142438)) (node (node (lf 50031738740763) (lf 3178813) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661720085) (lf 131956831289446) (lf 33538661720085) (lf 33538661720085)) (lf 5436465227) (lf 68726792429645)) (node (node (lf 10805829789) (lf 3211631) (lf 10805829789) (lf 10805829789)) (lf 136901614280857) (lf 104576584825608357357895706) (lf 141303419363565))) (node (node (node (lf 237585) (lf 141304359002353) (lf 237585) (lf 237585)) (node (lf 57728185999397) (lf 12482723847) (lf 57728185999397) (lf 57728185999397)) (lf 140200551866527) (lf 1013431976714698912)) (node (node (lf 10268876947) (lf 3522845) (lf 10268876947) (lf 10268876947)) (node (lf 11879702695) (lf 136350717116456) (lf 11879702695) (lf 11879702695)) (lf 14027382981) (lf 62129454243881)) (node (node (lf 981886983952629915) (lf 3211591) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638441930775) (lf 16040714443) (lf 132507057823917)) (node (node (lf 11208532131) (lf 3449251) (lf 11208532131) (lf 11208532131)) (lf 105016045559987) (lf 68725718605901) (lf 9445818464107209818288))) (node (node (node (lf 647185) (lf 17249018097) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 17046683655) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12685025441) (lf 1892579)) (node (node (lf 100615582834835) (lf 3375401) (lf 100615582834835) (lf 100615582834835)) (node (lf 97318524526761) (lf 125356540198966) (lf 97318524526761) (lf 97318524526761)) (lf 113813212455107) (lf 136905372803301)) (node (node (lf 12684894365) (lf 3342681) (lf 12684894365) (lf 12684894365)) (lf 828762948696850582) (lf 15101206733) (lf 13503584176538181550126)) (node (node (lf 55528894341157) (lf 3441023) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504349) (lf 16980386013) (lf 17181909224)))) (node (node (node (node (lf 9518817198302440767492) (lf 1711436585126035516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 12483338298) (lf 56627600613411) (lf 56627600613411)) (lf 16980091053) (lf 15101321423)) (node (node (lf 401425) (lf 3211529) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 16107044881) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 1062977070778040516)) (node (node (lf 84122774184073) (lf 3359031) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170899) (lf 139652607492186) (lf 12148170899) (lf 12148170899)) (lf 14027432139) (lf 15235375275)) (node (node (lf 10671579287) (lf 3391845) (lf 10671579287) (lf 10671579287)) (lf 136901614297269) (lf 14899789974) (lf 62129856946257))) (node (node (node (lf 1613957) (lf 1720444884831944766) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 17046741118) (lf 100617059360931) (lf 100617059360931)) (lf 12819325103) (lf 6510338129)) (node (node (lf 10403094675) (lf 3522835) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 131951596797976) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 131407143526567)) (node (node (lf 10404369013426501156891) (lf 3162431) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464594523139899412) (lf 136355548954736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5302214727) (lf 13429788191944442740780)) (node (node (lf 10805813401) (lf 3375473) (lf 10805813401) (lf 10805813401)) (lf 136901614182553) (lf 122610379350171) (lf 132507192074417))) (node (node (node (lf 630813) (lf 141304358969569) (lf 630813) (lf 630813)) (node (lf 89464347826474012186542088) (lf 15033171975) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12819341497) (lf 1153045214430625952)) (node (node (lf 99516339658901) (lf 3277089) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 102266661453876) (lf 12819226795) (lf 12819226795)) (lf 15637995657) (lf 66527500738601)) (node (node (lf 6241361947) (lf 3195211) (lf 6241361947) (lf 6241361947)) (lf 11437260579666835947558) (lf 8781650092566125297862) (lf 139104127590573)) (node (node (lf 11476983971) (lf 3187075) (lf 11476983971) (lf 11476983971)) (lf 103916399583387) (lf 12839366271999406604316) (lf 1007699))) (node (node (node (lf 647199) (lf 3162371) (lf 647199) (lf 647199)) (node (lf 1342097980676988962) (lf 11274616849) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 855787295642878112) (lf 1859747)) (node (node (lf 12282175639) (lf 3522857) (lf 12282175639) (lf 12282175639)) (node (lf 16174686383) (lf 138550679928886) (lf 16174686383) (lf 16174686383)) (lf 120410416439491) (lf 136904835899561)) (node (node (lf 14832607389) (lf 3490139) (lf 14832607389) (lf 14832607389)) (lf 31339772813353) (lf 8855446076609906966672) (lf 16175194287)) (node (node (lf 99517145063587) (lf 57349) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 16980353229) (lf 140754200363192)))) (node (node (node (node (lf 1335443) (lf 139104127525053) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 15033475168) (lf 56628003266595) (lf 56628003266595)) (lf 9298010295745849426076) (lf 140202833862815)) (node (node (lf 1450129) (lf 3195149) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 16912449553) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 1062977070777794724)) (node (node (lf 720660063086346376) (lf 3522871) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824099) (lf 136354475212896) (lf 12550824099) (lf 12550824099)) (lf 14027432133) (lf 129757540335786)) (node (node (lf 14966579351) (lf 3359079) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 23086235672) (lf 62129722499121))) (node (node (node (lf 581639) (lf 141304358756543) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 10200743943) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12819292319) (lf 141302345490653)) (node (node (lf 12013756563) (lf 3162391) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 98967321215016) (lf 4228259887) (lf 4228259887)) (lf 15503777987) (lf 8781695141208057757862)) (node (node (lf 120407060603027) (lf 3309887) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447573) (lf 139654620758136) (lf 103916265447573) (lf 103916265447573)) (lf 7449862223) (lf 16175177901)) (node (node (lf 1335331) (lf 3482023) (lf 1335331) (lf 1335331)) (lf 34638710399003) (lf 122060556427418) (lf 141303419347153))) (node (node (node (lf 1417361) (lf 17249067233) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 15435874311) (lf 128105521160359) (lf 128105521160359)) (lf 12819308705) (lf 6778806307)) (node (node (lf 6641530511650192507012) (lf 3522851) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 126455917625396) (lf 16040583343) (lf 16040583343)) (lf 114362498449544) (lf 15638257893)) (node (node (lf 6241361941) (lf 3178833) (lf 6241361941) (lf 6241361941)) (lf 11437260579116744491030) (lf 62128917192781) (lf 62129856897103)) (node (node (lf 8338730055520019054755) (lf 3416479) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 102816351084699) (lf 139103322218715) (lf 679987))) (node (node (node (lf 1433745) (lf 3227907) (lf 1433745) (lf 1433745)) (node (lf 11745468587) (lf 12214255633) (lf 11745468587) (lf 11745468587)) (lf 1153025970560958624) (lf 59930162520101)) (node (node (lf 12282224791) (lf 3260715) (lf 12282224791) (lf 12282224791)) (node (lf 16174686377) (lf 125356808634426) (lf 16174686377) (lf 16174686377)) (lf 981897982156300482) (lf 16175145129)) (node (node (lf 4228128799) (lf 3162463) (lf 4228128799) (lf 4228128799)) (lf 66524279136297) (lf 14832672917) (lf 140203907735759)) (node (node (lf 125906229436579) (lf 1187845) (lf 125906229436579) (lf 125906229436579)) (lf 12685107381) (lf 53332690034767) (lf 8389615675))))) (node (node (node (node (node (lf 286725) (lf 68727732019261) (lf 286725) (lf 286725)) (node (lf 6641602578041397330052) (lf 11274616837) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665309) (lf 69825364451407)) (node (node (lf 1433759) (lf 3350935) (lf 1433759) (lf 1433759)) (node (lf 11745452195) (lf 14630920282) (lf 11745452195) (lf 11745452195)) (lf 5570601027) (lf 13134568226422339960868)) (node (node (lf 2214797335) (lf 3309873) (lf 2214797335) (lf 2214797335)) (node (lf 3557187619) (lf 139650460008506) (lf 3557187619) (lf 3557187619)) (lf 7315497035) (lf 16040960171)) (node (node (lf 4228112407) (lf 3440993) (lf 4228112407) (lf 4228112407)) (lf 66524279021593) (lf 14765555860) (lf 17114718415))) (node (node (node (lf 73733) (lf 139104060407996) (lf 73733) (lf 73733)) (node (lf 88859811120685952352403462) (lf 16107044869) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705583) (lf 140202699612319)) (node (node (lf 5570207763) (lf 3162383) (lf 5570207763) (lf 5570207763)) (node (lf 12684992683) (lf 98966247473176) (lf 12684992683) (lf 12684992683)) (lf 13758931139) (lf 13208364209916567371846)) (node (node (lf 1269787) (lf 3391803) (lf 1269787) (lf 1269787)) (node (lf 33538661834789) (lf 136354743648356) (lf 33538661834789) (lf 33538661834789)) (lf 15906611405) (lf 62129722662957)) (node (node (lf 53328528793625) (lf 3309933) (lf 53328528793625) (lf 53328528793625)) (lf 16711622837) (lf 52232909905947) (lf 13577312605488242360368))) (node (node (node (lf 9739988966106397196292) (lf 1153061708313116862) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26940786663461) (lf 12080701492) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309471) (lf 141302345474257)) (node (node (lf 29139004497941) (lf 3195163) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 125355600674856) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 66527500755045)) (node (node (lf 120409073868947) (lf 3227973) (lf 120409073868947) (lf 120409073868947)) (lf 846776247694688404) (lf 16040730831) (lf 16980484269)) (node (node (lf 6644097059) (lf 3375481) (lf 6644097059) (lf 6644097059)) (lf 94905178124558541550665754) (lf 53332555817037) (lf 9445818464107210014928))) (node (node (node (lf 918828892453732484) (lf 17249050865) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 16644104312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12685090993) (lf 1876195)) (node (node (lf 10256632912558071889926) (lf 3227943) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11215841098488869093392) (lf 102266795671606) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 50032947060803) (lf 16712016103)) (node (node (lf 12684861595) (lf 3277139) (lf 12684861595) (lf 12684861595)) (lf 105015642742935) (lf 15101206735) (lf 69826438291503)) (node (node (lf 29140078370853) (lf 3359103) (lf 29140078370853) (lf 29140078370853)) (lf 855786745484361882) (lf 139103053766861) (lf 8121032761)))) (node (node (node (node (lf 286739) (lf 1711436586065690684) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 12214255621) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685058221) (lf 123710025195727)) (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 15302008932) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 130307766132901)) (node (node (lf 1677893641) (lf 3473717) (lf 1677893641) (lf 1677893641)) (node (lf 12282405043) (lf 131956025983066) (lf 12282405043) (lf 12282405043)) (lf 6241755205) (lf 16040878283)) (node (node (lf 10805829783) (lf 3309923) (lf 10805829783) (lf 10805829783)) (lf 12416639157) (lf 14899789974) (lf 9372026984762097385646))) (node (node (node (lf 1122437) (lf 69826438225983) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 16912449541) (lf 100617059377319) (lf 100617059377319)) (lf 11732412989545260630046) (lf 1843297)) (node (node (lf 5570256915) (lf 3293455) (lf 5570256915) (lf 5570256915)) (node (lf 15906250925) (lf 123155503644696) (lf 15906250925) (lf 15906250925)) (lf 15369609413) (lf 131407277777123)) (node (node (lf 50031738707987) (lf 3195197) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782372) (lf 136354877866086) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436465223) (lf 68726792429613)) (node (node (lf 123705863954589) (lf 3285391) (lf 123705863954589) (lf 123705863954589)) (lf 12416524441) (lf 104576584816600607743361050) (lf 132507192107217))) (node (node (node (lf 368657) (lf 141304359002337) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 12483354682) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551833775) (lf 1153045214564941984)) (node (node (lf 99516339626131) (lf 3178785) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 138549740404776) (lf 12819243183) (lf 12819243183)) (lf 15637995717) (lf 66527500754985)) (node (node (lf 1286173) (lf 3227975) (lf 1286173) (lf 1286173)) (lf 34638307680295) (lf 14966972615) (lf 139104396091597)) (node (node (lf 11476967587) (lf 3473785) (lf 11476967587) (lf 11476967587)) (lf 105016045559979) (lf 68725718605853) (lf 9445818464106941382832))) (node (node (node (lf 253959) (lf 17249018081) (lf 253959) (lf 253959)) (node (lf 8560118009301034123400) (lf 17046757502) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17248526513) (lf 15504007363)) (node (node (lf 10268893331) (lf 3408169) (lf 10268893331) (lf 10268893331)) (node (lf 11879702701) (lf 126456051843126) (lf 11879702701) (lf 11879702701)) (lf 13893214411) (lf 16175145189)) (node (node (lf 14832378013) (lf 3359067) (lf 14832378013) (lf 14832378013)) (lf 855785096552431766) (lf 16174948557) (lf 16175194343)) (node (node (lf 88253503491431971867082756) (lf 3473791) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860085) (lf 15101304989) (lf 140754200363192)))) (node (node (node (node (lf 1204359) (lf 141304224653533) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 14630469637) (lf 30239724216359) (lf 30239724216359)) (lf 16980091037) (lf 17114603743)) (node (node (lf 663569) (lf 3227913) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 16107315312) (lf 3288703013) (lf 3288703013)) (lf 15235342531) (lf 1062977070778040484)) (node (node (lf 101715094462613) (lf 3408183) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550856883) (lf 125359358771296) (lf 12550856883) (lf 12550856883)) (lf 13758980293) (lf 130857723248842)) (node (node (lf 12819095707) (lf 3424613) (lf 12819095707) (lf 12819095707)) (lf 12416639145) (lf 14899789974) (lf 62129856946225))) (node (node (node (lf 73735) (lf 1720444884026638398) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 139271) (lf 127005338427555) (lf 127005338427555)) (lf 12819325087) (lf 6510321745)) (node (node (lf 12013707411) (lf 3195157) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 136349643374616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151012419) (lf 131407143297191)) (node (node (lf 102815008792731) (lf 3211583) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608667668) (lf 138554572243056) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449731147) (lf 16175177957)) (node (node (lf 15100813469) (lf 3408241) (lf 15100813469) (lf 15100813469)) (lf 9150418326558640242840) (lf 121510733373595) (lf 141303419347177))) (node (node (node (lf 630829) (lf 17249067257) (lf 630829) (lf 630829)) (node (lf 89464347826477860678582280) (lf 15033491552) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12819341489) (lf 1859683)) (node (node (lf 10537345173) (lf 3359011) (lf 10537345173) (lf 10537345173)) (node (lf 16040452267) (lf 119858847760436) (lf 16040452267) (lf 16040452267)) (lf 15638077637) (lf 66528037642281)) (node (node (lf 2214830101) (lf 3244363) (lf 2214830101) (lf 2214830101)) (lf 11437260579666835947542) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 12013854883) (lf 3219847) (lf 12013854883) (lf 12013854883)) (lf 105015911276715) (lf 12839492372788972978204) (lf 1007667))) (node (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (node (lf 1342104577880981547) (lf 11275477032) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1153025970829459632) (lf 1876069)) (node (node (lf 100615985488019) (lf 3162411) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879686313) (lf 139650191573046) (lf 11879686313) (lf 11879686313)) (lf 13893198019) (lf 15638241449)) (node (node (lf 8117414157133615939732) (lf 3195229) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772813337) (lf 6107586627) (lf 140203907735783)) (node (node (lf 125905424130211) (lf 1105925) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810909) (lf 16980353181) (lf 140754200363192)))) (node (node (node (node (lf 1597587) (lf 140754468831452) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 15301640197) (lf 56628540137507) (lf 56628540137507)) (lf 1564735) (lf 14967070927)) (node (node (lf 1712273) (lf 3244301) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 16912621692) (lf 7315234853) (lf 7315234853)) (lf 55530505150531) (lf 1892455)) (node (node (lf 828750302635278484) (lf 3178809) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550824083) (lf 138553498501216) (lf 12550824083) (lf 12550824083)) (lf 14832771277) (lf 130857051963562)) (node (node (lf 14966841503) (lf 3408231) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 23086432280) (lf 13577312605488510992464))) (node (node (node (lf 1122439) (lf 140203773386943) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 10201653272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17114325175) (lf 123710025212065)) (node (node (lf 801725406134829203) (lf 3211543) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7449485359) (lf 100066832859176) (lf 7449485359) (lf 7449485359)) (lf 1695943) (lf 1044962122311188646)) (node (node (lf 120409073885339) (lf 3350935) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (lf 100949364644900102929465414) (lf 16980484325)) (node (node (lf 2617548835) (lf 3359091) (lf 2617548835) (lf 2617548835)) (lf 67624193466427) (lf 999920078253801626) (lf 132507057660081))) (node (node (node (lf 1679505) (lf 141304224751857) (lf 1679505) (lf 1679505)) (node (lf 97318121808009) (lf 15436144742) (lf 97318121808009) (lf 97318121808009)) (lf 17248542905) (lf 6913024067)) (node (node (lf 1237015) (lf 3195173) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 131953475846196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044949476048404616) (lf 128108608659625)) (node (node (lf 6241624093) (lf 3211601) (lf 6241624093) (lf 6241624093)) (lf 101717107957927) (lf 12396644407632502292496) (lf 62129856897071)) (node (node (lf 1351717) (lf 3441021) (lf 1351717) (lf 1351717)) (lf 855787295844221098) (lf 123709890977949) (lf 1666398938913718322))) (node (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 12215001142) (lf 102815948431523) (lf 102815948431523)) (lf 1153024871049330848) (lf 59930430971941)) (node (node (lf 6715326495144419672198) (lf 3309867) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855234388183685070992) (lf 126456320278586) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1679437) (lf 16712016041)) (node (node (lf 6375612447) (lf 3318163) (lf 6375612447) (lf 6375612447)) (lf 66524279136281) (lf 1802436) (lf 140203907735727)) (node (node (lf 99517413531813) (lf 1089553) (lf 99517413531813) (lf 99517413531813)) (lf 12685107373) (lf 69825498701915) (lf 8523833435))))) (node (node (node (node (node (lf 155655) (lf 68727731888189) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 11275378728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021045) (lf 69825364451359)) (node (node (lf 1695903) (lf 3416479) (lf 1695903) (lf 1695903)) (node (lf 12550791339) (lf 15033171985) (lf 12550791339) (lf 12550791339)) (lf 5033746499) (lf 130307766132963)) (node (node (lf 1677910025) (lf 3375413) (lf 1677910025) (lf 1677910025)) (node (lf 3557187603) (lf 123159932829786) (lf 3557187603) (lf 3557187603)) (lf 5436448837) (lf 15906660555)) (node (node (lf 6375596055) (lf 3490145) (lf 6375596055) (lf 6375596055)) (lf 11511308765289750364184) (lf 14765555860) (lf 17114718383))) (node (node (node (lf 172037) (lf 1153060608667254972) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 16107217008) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 17114587343)) (node (node (lf 1812127763) (lf 3211535) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 100065759117336) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 13208364209916567371814)) (node (node (lf 50029859676187) (lf 3440955) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538661834773) (lf 138553766936676) (lf 33538661834773) (lf 33538661834773)) (lf 8707854109071898132676) (lf 68727060930637)) (node (node (lf 53328528777241) (lf 3342701) (lf 53328528777241) (lf 53328528777241)) (lf 101716973658265) (lf 104576584825608357357961290) (lf 13577312604388730732592))) (node (node (node (lf 11342651529) (lf 140203706269886) (lf 11342651529) (lf 11342651529)) (node (lf 31339370061863) (lf 12214255623) (lf 31339370061863) (lf 31339370061863)) (lf 140200551866551) (lf 123709890896033)) (node (node (lf 10182728842672787832836) (lf 3244315) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7449600047) (lf 126455112319016) (lf 7449600047) (lf 7449600047)) (lf 15503777987) (lf 57731273498665)) (node (node (lf 837756402579759250) (lf 3342661) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 13893198023) (lf 139104396091621)) (node (node (lf 6644129827) (lf 3408249) (lf 6644129827) (lf 6644129827)) (lf 94905178115550791936065562) (lf 68725987057755) (lf 9445818464107210014896))) (node (node (node (lf 253969) (lf 17249050849) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 16912449543) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12685090977) (lf 15369789635)) (node (node (lf 10256632915856606773254) (lf 3309863) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11216124826914795126800) (lf 119858981978166) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 50033081278531) (lf 136904835915945)) (node (node (lf 14832345243) (lf 3342675) (lf 14832345243) (lf 14832345243)) (lf 855785096552530086) (lf 16174948559) (lf 13503521126143398363182)) (node (node (lf 55528357437477) (lf 3383707) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 139103053766813) (lf 206716307046456)))) (node (node (node (node (lf 548883) (lf 1711436586065559612) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 12214902838) (lf 1368103) (lf 1368103)) (lf 12685058205) (lf 140202833862875)) (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 15435874321) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 128108474179749)) (node (node (lf 3825410069) (lf 3506485) (lf 3825410069) (lf 3825410069)) (node (lf 12550840499) (lf 136354072559706) (lf 12550840499) (lf 12550840499)) (lf 7315497029) (lf 16040878251)) (node (node (lf 12819112095) (lf 3342691) (lf 12819112095) (lf 12819112095)) (lf 101717107974313) (lf 1818774) (lf 1974385))) (node (node (node (lf 1220741) (lf 1720444884832075870) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 16912523388) (lf 127005338443943) (lf 127005338443943)) (lf 11732696719070832476190) (lf 6510338141)) (node (node (lf 82814444134824463330082835) (lf 3326223) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 125354526933016) (lf 12684992677) (lf 12684992677)) (lf 1876165) (lf 128108608643271)) (node (node (lf 10404224882845128286226) (lf 3277117) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782356) (lf 138553901154406) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6376005711) (lf 13429734148748914294828)) (node (node (lf 10805829785) (lf 3309935) (lf 10805829785) (lf 10805829785)) (lf 16711622825) (lf 104576584825607806998102042) (lf 132507192107185))) (node (node (node (lf 630801) (lf 17249067261) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582308) (lf 14630469639) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551833759) (lf 9445746397716005126304)) (node (node (lf 10537312403) (lf 3211553) (lf 10537312403) (lf 10537312403)) (node (lf 16040468655) (lf 139649252048936) (lf 16040468655) (lf 16040468655)) (lf 13356277897) (lf 66528037642341)) (node (node (lf 1946378261) (lf 3342663) (lf 1946378261) (lf 1946378261)) (lf 34638307680279) (lf 16040714439) (lf 139104396091565)) (node (node (lf 12013838499) (lf 3506553) (lf 12013838499) (lf 12013838499)) (lf 103916399648939) (lf 68725987057741) (lf 9445818463007429755056))) (node (node (node (lf 647175) (lf 17248952545) (lf 647175) (lf 647175)) (node (lf 8560118009301034107016) (lf 10200743953) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17248526497) (lf 15504007331)) (node (node (lf 100615985504407) (lf 3424553) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702697) (lf 131953610063926) (lf 11879702697) (lf 11879702697)) (lf 13758980291) (lf 132506789388457)) (node (node (lf 12684861589) (lf 3391835) (lf 12684861589) (lf 12684861589)) (lf 855784546461073558) (lf 132506252353741) (lf 17114734831)) (node (node (lf 88255274378863047984037892) (lf 3506559) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860077) (lf 139103322218701) (lf 17181909176)))) (node (node (node (node (lf 1335431) (lf 141304224653501) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 14630821978) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971885) (lf 15101321375)) (node (node (lf 1187977) (lf 3293449) (lf 1187977) (lf 1187977)) (node (lf 4094042157) (lf 16643981329) (lf 4094042157) (lf 4094042157)) (lf 15235375299) (lf 1044961022799544484)) (node (node (lf 101715631349909) (lf 3424567) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282388643) (lf 126458870415456) (lf 12282388643) (lf 12282388643)) (lf 14832738507) (lf 130857723248810)) (node (node (lf 14966579355) (lf 3457381) (lf 14966579355) (lf 14966579355)) (lf 12416639129) (lf 8120967193) (lf 62129856716849))) (node (node (node (lf 188423) (lf 141304358887647) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 1187847) (lf 127005875298467) (lf 127005875298467)) (lf 17114325179) (lf 6510321697)) (node (node (lf 10403111059) (lf 3227925) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (lf 1468216364241534982) (lf 1071984270166999238)) (node (node (lf 120407194837147) (lf 3244351) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973740181) (lf 139654083887216) (lf 101716973740181) (lf 101716973740181)) (lf 6375989319) (lf 16980517101)) (node (node (lf 15100813465) (lf 3441009) (lf 15100813465) (lf 15100813465)) (lf 1531963) (lf 122610245001371) (lf 132507057856721))) (node (node (node (lf 9887797121271134814212) (lf 141304358904033) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678565896) (lf 15301640199) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12819341473) (lf 6913040483)) (node (node (lf 12147957909) (lf 3391779) (lf 12147957909) (lf 12147957909)) (node (lf 12819226791) (lf 123157382692916) (lf 12819226791) (lf 12819226791)) (lf 15637979273) (lf 132506789404901)) (node (node (lf 4093911069) (lf 3342667) (lf 4093911069) (lf 4093911069)) (lf 11437233557518980268054) (lf 53331750412365) (lf 1957999)) (node (node (lf 12013887651) (lf 3375485) (lf 12013887651) (lf 12013887651)) (lf 105015911276699) (lf 15101305051) (lf 811091))) (node (node (node (lf 9961593105864873607174) (lf 3195139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 96218878664867) (lf 12080021521) (lf 96218878664867) (lf 96218878664867)) (lf 1153025970829459616) (lf 59930430972003)) (node (node (lf 10671546515) (lf 3195179) (lf 10671546515) (lf 10671546515)) (node (lf 132503030833321) (lf 119859250413626) (lf 132503030833321) (lf 132503030833321)) (lf 14698537163) (lf 16712081641)) (node (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (lf 66524279136309) (lf 6107586579) (lf 132507192058063)) (node (node (lf 99517413499043) (lf 1089543) (lf 99517413499043) (lf 99517413499043)) (lf 11658617006051033448476) (lf 9298167940976811278492) (lf 8523849851)))) (node (node (node (node (lf 1597603) (lf 140754468831420) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 15301910628) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148527) (lf 17114587355)) (node (node (lf 1204243) (lf 3260685) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 17046683665) (lf 7315365933) (lf 7315365933)) (lf 1459208065340948484) (lf 61029942616163)) (node (node (lf 828746454143238280) (lf 3211577) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 6863008549520194945170) (lf 139653010145376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15906513101) (lf 1941613)) (node (node (lf 8191210140627843104918) (lf 3424615) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 1794139) (lf 13577312605488510992432))) (node (node (node (lf 1237127) (lf 140754603065566) (lf 1237127) (lf 1237127)) (node (lf 8486322024707362447494) (lf 11274616839) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 17114325167) (lf 141302345490641)) (node (node (lf 1220629) (lf 3227927) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 102265856147496) (lf 4228243499) (lf 4228243499)) (lf 15503843527) (lf 1071983720075411622)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571364) (lf 14027448523) (lf 15906676941)) (node (node (lf 2885984291) (lf 3391859) (lf 2885984291) (lf 2885984291)) (lf 33539064487963) (lf 120960977551514) (lf 141303419314385))) (node (node (node (lf 1417373) (lf 141304224751841) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 16107044871) (lf 128104984289445) (lf 128104984289445)) (lf 12819243169) (lf 6913024035)) (node (node (lf 30238247673875) (lf 3227941) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 136351522422836) (lf 1450033) (lf 1450033)) (lf 127556637982856) (lf 136905372803303)) (node (node (lf 85837127663781805736280084) (lf 3342673) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107957911) (lf 12396716465226540220432) (lf 69826572574799)) (node (node (lf 29139809902627) (lf 3473789) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844221082) (lf 14832853197) (lf 1859763))) (node (node (node (lf 1302663) (lf 3260675) (lf 1302663) (lf 1302663)) (node (lf 11611234467) (lf 12482723857) (lf 11611234467) (lf 11611234467)) (lf 1597507) (lf 13134568226422340206660)) (node (node (lf 1253401) (lf 3178801) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 131953878499386) (lf 1466419) (lf 1466419)) (lf 5436448843) (lf 9150666052579048063144)) (node (node (lf 2080595991) (lf 3342687) (lf 2080595991) (lf 2080595991)) (lf 31339638497305) (lf 14765555860) (lf 17114718439)) (node (node (lf 125905692598437) (lf 1187973) (lf 125905692598437) (lf 125905692598437)) (lf 12685107357) (lf 53332690034719) (lf 8523833403))))) (node (node (node (node (node (lf 286727) (lf 68726792364093) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 12080021509) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021037) (lf 12913153249393756454942)) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (node (lf 12550758563) (lf 15033573472) (lf 12550758563) (lf 12550758563)) (lf 5570617411) (lf 128108474425541)) (node (node (lf 3825410071) (lf 3391797) (lf 3825410071) (lf 3825410071)) (node (lf 3959873587) (lf 125358956118106) (lf 3959873587) (lf 3959873587)) (lf 6241787981) (lf 15906660523)) (node (node (lf 6375858207) (lf 3514795) (lf 6375858207) (lf 6375858207)) (lf 11511308765289750265880) (lf 14966907031) (lf 140203773452495))) (node (node (node (lf 303109) (lf 2089087) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 16643981317) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 17114587295)) (node (node (lf 5570224147) (lf 3244303) (lf 5570224147) (lf 5570224147)) (node (lf 11879686309) (lf 102264782405656) (lf 11879686309) (lf 11879686309)) (lf 15369543875) (lf 13208337187768711561254)) (node (node (lf 50031738724379) (lf 3522875) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538930286629) (lf 139653278580836) (lf 33538930286629) (lf 33538930286629)) (lf 1695823) (lf 68727060930605)) (node (node (lf 10625473221738958618640) (lf 3162479) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 136901614280873) (lf 104576584825608357357961242) (lf 132507192107241))) (node (node (node (lf 6198790635083801870468) (lf 141304359002361) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061861) (lf 12214919222) (lf 31339370061861) (lf 31339370061861)) (lf 140200551866543) (lf 1153045214564942032)) (node (node (lf 86321931657363) (lf 3277083) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 131952670539816) (lf 11879702699) (lf 11879702699)) (lf 15503843527) (lf 66528037642343)) (node (node (lf 981871590655615122) (lf 3162439) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 14966972619) (lf 132507057823949)) (node (node (lf 87650737709102135901454371) (lf 3424633) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 94905178124557991190806554) (lf 53332555816989) (lf 8892402629997261095088))) (node (node (node (lf 385041) (lf 141303956250849) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 16912539772) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17248526521) (lf 15369789603)) (node (node (lf 87421443301523) (lf 3326247) (lf 87421443301523) (lf 87421443301523)) (node (lf 11216124826914660876304) (lf 123157516910646) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1486230763086635074) (lf 15638257833)) (node (node (lf 10805813397) (lf 3178841) (lf 10805813397) (lf 10805813397)) (lf 855785096552530070) (lf 132506252353743) (lf 13503584177088541343790)) (node (node (lf 55528894308389) (lf 3408255) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504365) (lf 15101305037) (lf 141303956185273)))) (node (node (node (node (lf 548899) (lf 14020088513050138345532) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 12482723845) (lf 30239321546787) (lf 30239321546787)) (lf 16980091061) (lf 123710025195679)) (node (node (lf 270353) (lf 3178761) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 15436226662) (lf 4094009387) (lf 4094009387)) (lf 15235326147) (lf 130307497435301)) (node (node (lf 84626873552489231146975240) (lf 3522869) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12148170915) (lf 138553095848026) (lf 12148170915) (lf 12148170915)) (lf 7315628109) (lf 16040681643)) (node (node (lf 14966595743) (lf 3375461) (lf 14966595743) (lf 14966595743)) (lf 101717107974297) (lf 1622166) (lf 62129856946281))) (node (node (node (lf 1351813) (lf 1720444884832075838) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 17046683653) (lf 127005875314855) (lf 127005875314855)) (lf 12819325111) (lf 53332690051153)) (node (node (lf 10134659219) (lf 3391763) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 126454038577176) (lf 15906218149) (lf 15906218149)) (lf 15369609413) (lf 131407277777063)) (node (node (lf 10404368998033204142098) (lf 3309885) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363446580124630417428) (lf 139653412798566) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449747535) (lf 13429788193594314162220)) (node (node (lf 15100813471) (lf 3342703) (lf 15100813471) (lf 15100813471)) (lf 16711622809) (lf 122610379350219) (lf 141303419363561))) (node (node (node (lf 368669) (lf 141304358969585) (lf 368669) (lf 368669)) (node (lf 89464347790445215167578120) (lf 14630838362) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9371806279240076607646) (lf 1153045214564843680)) (node (node (lf 12147925139) (lf 3244321) (lf 12147925139) (lf 12147925139)) (node (lf 11745452199) (lf 100067638165556) (lf 11745452199) (lf 11745452199)) (lf 15638077639) (lf 62129454227497)) (node (node (lf 4093878299) (lf 3162443) (lf 4093878299) (lf 4093878299)) (lf 34638307581975) (lf 16040845519) (lf 139104127590605)) (node (node (lf 15235063971) (lf 3539321) (lf 15235063971) (lf 15235063971)) (lf 103916399648923) (lf 68725987057693) (lf 1007715))) (node (node (node (lf 385055) (lf 9482770506747171700960) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 10201735192) (lf 1400875) (lf 1400875)) (lf 12416589985) (lf 1859779)) (node (node (lf 10671562903) (lf 3457321) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849705) (lf 136351656640566) (lf 132503030849705) (lf 132503030849705)) (lf 14698520779) (lf 16712016101)) (node (node (lf 14832345237) (lf 3440987) (lf 14832345237) (lf 14832345237)) (lf 1515577) (lf 16175079633) (lf 16175194319)) (node (node (lf 95119098552483) (lf 3539327) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860061) (lf 139103322218653) (lf 16712007864)))) (node (node (node (node (lf 1597575) (lf 141304224522429) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 15033171973) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971869) (lf 140202833862863)) (node (node (lf 1319057) (lf 3178765) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 16644186232) (lf 7315267629) (lf 7315267629)) (lf 1017924579749298371) (lf 1062975421309026468)) (node (node (lf 6789122479188201341064) (lf 3473719) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282388627) (lf 131956428636256) (lf 12282388627) (lf 12282388627)) (lf 15906480331) (lf 130857723052202)) (node (node (lf 12819095703) (lf 3539301) (lf 12819095703) (lf 12819095703)) (lf 16711622839) (lf 23086432352) (lf 62129722695761))) (node (node (node (lf 319495) (lf 141304358887615) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 1187975) (lf 127005875364007) (lf 127005875364007)) (lf 12819292335) (lf 12986944728738600452128)) (node (node (lf 12013723795) (lf 3277077) (lf 12013723795) (lf 12013723795)) (node (lf 3288719399) (lf 139648178307096) (lf 3288719399) (lf 3288719399)) (lf 1630403) (lf 1071984270166999206)) (node (node (lf 102814874558611) (lf 3277119) (lf 102814874558611) (lf 102814874558611)) (node (lf 99517816152213) (lf 138555109113976) (lf 99517816152213) (lf 99517816152213)) (lf 7449731143) (lf 16175177933)) (node (node (lf 8264866511433774596240) (lf 3457393) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638710399019) (lf 122060556427466) (lf 132507057856689))) (node (node (node (lf 1286289) (lf 17249067249) (lf 1286289) (lf 1286289)) (node (lf 101716168335525) (lf 15301927012) (lf 101716168335525) (lf 101716168335525)) (lf 17248542909) (lf 6778806339)) (node (node (lf 12147990677) (lf 3424547) (lf 12147990677) (lf 12147990677)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (lf 127557309087940) (lf 136904835916005)) (node (node (lf 4093878293) (lf 3457359) (lf 4093878293) (lf 4093878293)) (lf 11437260579666835849238) (lf 62128917192783) (lf 69826572574823)) (node (node (lf 15235113123) (lf 3391869) (lf 15235113123) (lf 15235113123)) (lf 105015911211163) (lf 123709890977997) (lf 811059))) (node (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 12080783412) (lf 102816082665643) (lf 102816082665643)) (lf 1153025970829394080) (lf 57731139264549)) (node (node (lf 12282159251) (lf 3244331) (lf 12282159251) (lf 12282159251)) (node (lf 16174686381) (lf 123157785346106) (lf 16174686381) (lf 16174686381)) (lf 14698504387) (lf 136905372803241)) (node (node (lf 2214846487) (lf 3342685) (lf 2214846487) (lf 2214846487)) (lf 31339772715033) (lf 1522266157645053970) (lf 132507192058031)) (node (node (lf 125905692565667) (lf 139269) (lf 125905692565667) (lf 125905692565667)) (lf 11658900734477227884572) (lf 1826911) (lf 8389615707)))) (node (node (node (node (lf 873787397950718084) (lf 140754468700348) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 15435874309) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148511) (lf 14967070879)) (node (node (lf 1543675923) (lf 3293453) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 17046839422) (lf 11879686315) (lf 11879686315)) (lf 1614019) (lf 61029942616103)) (node (node (lf 828750302635278472) (lf 3277113) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482805) (lf 126459138850916) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 68727060930661)) (node (node (lf 1318945) (lf 3457383) (lf 1318945) (lf 1318945)) (lf 12416622761) (lf 52233044189211) (lf 111225344864161882050265136))) (node (node (node (lf 1368199) (lf 140754603065534) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 11275395112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 17114325151) (lf 123710025113761)) (node (node (lf 29138736029715) (lf 3490073) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468971) (lf 119858042454056) (lf 7449468971) (lf 7449468971)) (lf 1892551) (lf 1908841)) (node (node (lf 120407194820755) (lf 3178821) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571348) (lf 14027448519) (lf 15906676909)) (node (node (lf 6644080675) (lf 3424627) (lf 6644080675) (lf 6644080675)) (lf 34638576115739) (lf 122060489179290) (lf 141303419314353))) (node (node (node (lf 1679517) (lf 17249050873) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 16107233392) (lf 128105521160357) (lf 128105521160357)) (lf 17248542897) (lf 13060754226330580041762)) (node (node (lf 30238650343447) (lf 3309861) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688745) (lf 138550545711156) (lf 62125695688745) (lf 62125695688745)) (lf 127557309087880) (lf 16175145191)) (node (node (lf 10805813403) (lf 3162451) (lf 10805813403) (lf 10805813403)) (lf 105015642841239) (lf 14027448525) (lf 69826572574767)) (node (node (lf 55528088969251) (lf 3506557) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844155546) (lf 16980353243) (lf 1851570))) (node (node (node (lf 1433735) (lf 3285391) (lf 1433735) (lf 1433735)) (node (lf 12550774955) (lf 12483436602) (lf 12550774955) (lf 12550774955)) (lf 4765294659) (lf 13134568226422340206628)) (node (node (lf 13745439023113) (lf 3211569) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 136351925076026) (lf 3691421747) (lf 3691421747)) (lf 5167996997) (lf 16040960227)) (node (node (lf 4228112411) (lf 3375457) (lf 4228112411) (lf 4228112411)) (lf 66524279119913) (lf 1802388) (lf 16040911055)) (node (node (lf 125906229469349) (lf 10200743941) (lf 125906229469349) (lf 125906229469349)) (lf 16980091067) (lf 69825498701903) (lf 8255135803))))))
set_option maxRecDepth 524288 in
private def p2469308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21de03a887711492f9e256869690ef21dc47a827097cb2164309864e97832f0448348f9881e11ea43fc8c710fe23e41384be386160e441b44be190ce1fa25efc4bf0b1d2f764d588f897b70c041f5832a97b327944cc4bd78caa19fa5eac7250e4e01525e4c51517912f4e34a86930a421d240314bcd8a9a2f325e8c2870e352f3e3b5871a979b0b640444bcb8cda007a5e4c51710352f1e1e785b8978b199c3ef4bc393222f064ec89c4977f0d443528917177b26e44cf4b8d86562e260ed8696970f2e3458e8b89170e1c3c3888285050e2a1c5298a19175202242a284f30a8e164c00f80b70fbd2ea6224862710892e365d48b1b170e2e24142828704fe2a1c5298a190ff62e3458284f709ea13bc00f808900c6050c18d85e517712eee05e832e97532e1c5c48285050e09fc5438a5314321fd43fb8b1d160a13dc27a84ef003e02240318ba902860c6c224817107b92ee61ee819b0b712ea65c38b89050a0a1c5438a5314321fd43fb8b1d160a13dc5d4801f176b050c2dc4bb388660f725d5c9cb0cfa2e5644489949717085c1a84b8797120a1413f8a8714a628645c58b87163a1fd43fd8b1b160a05040a1813b01122df45b680630e26178c2a785b6970f2e2c5c4828504fe2a1c5298a19172a2c6c3fb8b050282050c09d8ba9170e2df403185b7174b148c3894b9597122e2c1ec8b9517562e245c583d9174a2eb638687de974b2e245438a1902ca0f5c5b6828514a61c4c5be8845027a2e925c5cbb517122e545c585bf160a1fec58e87f716362eb45d9881310792ece5ca8b8b0b7e2c143fd8b1d0fee2ecc58d4bb78be2018a5dacb89172a2e2c2df8b050ff62c743fb8b1b0e062ece426881c975f1a8c2588588975b2eb4411870310892eb61e98bab90461c1c3ef4b8b972a2e24142827f17162c143fd87f7163a2c6c5d68baf17562ecc41c881e97672e2413f828517162c143fb8b1b172a1fec58e8baf1763213441f4baf8e0620d440e4bad8fba1c1c40e883907b92eae3898813107e0f4c3ef4b8b950e294c50c85bd17522c743fa8b1b171617940314b9597120a145438a5307a22e5458e83ff16361fdc58285bf1753188c3108088974f19a43ef4ba58c4a02225d1c6fb0fd12e5e35f87e8972b2e241e8827f150e28643fa87fb16362c142048ba29717178c2de4b89950e28645c48b8b0fba0f845ca8b97163a1fd43fd8b1b160a10242038ba38b7a2e762f18062972f2e545c48b8b0fba0f841f18a8714a628642248447170e022438b8ba116361fdc58286210b7d2e565c48b8b0fba0f841f18a8714a628645c68b1d0892111c04484eb09ea2e525c5cb89150e294c50c8b8b163a2e8c5c3871b173a0f841ef831906362e5c00f4b9d94a62a1c5c58b1d17462e1c38d8715171228645d08b9d16361fdc58284f50112111c5c883e297472e2c58e8b89150e294c50c844907be0f8c18c831b003e2e7438c8ba116361fdc58286230b7d2e862048b6c973b2a1c50c84f709da2e5658287f716361024203806297172e245438a5314321fd43fd8b1b160a2e2c27b8b8d07c22e4618c831b003d2e363fa8b1b08122e325c5c71916da17942de4b89950e294c50c8b8902c62e440a0814316fa2e4c5c38b1d0fea2e3458d8b6d17152e4e38a871b0562145c0314b9197222e265438a5314322e240a180b5063604dc09e8b0507b61fec3fb8b1d1636111c5b68089171615142a38592971f12642c04b89950e294c50c8b7d171e050409d8b89003e0c641ed8b930e2a1c6c5b684f5163602243fa8b94971f28645298b050ff62c745c7801f063210d41ed4b8f973a051c0b28161160a1fdc58d8b8f163228645298b7d17420f6c5c98b970e352e863e78313061a208c5738ad50e3a1cd439d8375162e2c4c3668b4b138a22144c8867d173f12642c14b9d960a1fdc58d87fb163a28645298a87026611240ca819116da0f6c5c58319003e12442c94b99817a16025c7ca1914a62df45ce831907aa007c5c48b0517321fec3fb8195163a2e3c58d4b89950e294c50c814102762dfc27b8b6d0e362c6c3fa8b88973b28645298b7d150e0f6c0c98b930e2a1c6c28b8b97003e2e6409d84f500c602241578b9b85aa07625cccb05028e1fec3fb8165163a2c6c423881e972f2a1c52984f709e62c1404487fb172b111c58e4b9383262a1c5298a1905b202243c18549163a2e2c3fa87fb16362c1409d8b6c97232c143fb83ff16352e3e4238840971b2a1c50c87f50ff62c6c582840709de018a5c5ca8714a6286438c87170cde19c400f8143027a2c143fd8b89963a2e1e3c2878301112e164528b8380aa2e0643b889890e321c40084b7f8cde13dc38c4b7d8cde19c400f4b7b8022015443889d1112d2de64e8887096ef0d445bac9c316e727944884b6f96de228a5b8c94f16df27444ac4b6d8e861d040314b6b89ea18842db4b69861a0fe41ee4b678fba2d325b2c421105d2d8e25f858896c3086c10e8b5f802201d443a89d311492d7643b8b5b914a01d25acc80916af221c4ed4b55891e12343894b538732047a5a8c0f10b1d2d3e36387e4969b08bc35d4b4b8d9a1f925a4c0cf0b012d1e0fc8311066e007c2538580968b03542c04b4395b21b1c56d4b41967e2c8c59586c116612cfe59f8b1f0d8e2c8259fc6c30d9a2ca259ec02d016205840a2807700c5) (q (ReplayFast.packedGroup 6 0x941a4885f10a621a45158a2f144622e45058c75141e0c041f58331121622244ca8ce691730dc46228a02870b038c404434986de1fba071cc1f13a90006513834f06de1fbc010800113e20d2407183851172274448d434990d2288c4298a2f06921b8c6738cdd143d339e35f86ef0dc632c21a7ca27069e008466fc9ff11d30ebc3f6434f81b6289c2c685f719be23a450387ef0d7e009c012802319ce0bfc1978905120e214c434888d110a28bc5118c4513c623ac5018831069e0942673c021000227c407188b910e633964b3859a99c727944c74cdf80420ebc4ff48e9804227fc1d487ed10d2288c4298a2f01b623a2622c6bf0de21b9466f8a1b143e0d3c32a8757188a3352670cbd9131d32c66588a1e99bf1afc37886e51436287c66a8cdd8eae336e4ca882f111227aa658ccd5143532be03a842b126f22a44d58936994b17c44114c97841a1aa2648c1ff0dda1a4a495c9d31255322e39a881a98fb198c3ef4c738e661a4a630c52d196130ee1cf8c76985f0e7c61d488b9116273a4bcc9d112f1300e18683f9067922b61cf82f908e1220e03a888311592fd61f583c293e71f7438a487b828616fa072c2ff065d008607e80db13f20084072887b144e16546458a17145e31843fe87f50ff6283c5158a130bbe050c09d857f01b22db449ac405104521ee07287d3020e036c6078bfd17ea282c4838c97110a23ac65740e5820e036c6018a270b2a322c50b8a2f18fa0394617434d8e8e018a072c9f913e6036c2c6858f0a96185404482b5097e287c2fb84b70962060c20d800113e231cc511856f069a282c0728c41181a0db445e8a07045621ec50189350d9610ac3f28bc118010d36178841b13e600841a7834d0842283c5c88c91111a26644f1882d0eaa1f2c35f86eb0d4e195450d4c9185e2009c012890513860cbc3f28a070d7e0fe43e582d307b530be63e80db191628bc2ca8a17020e30ba646c40f103d30be4fc89f30b1a163c2a58615011212fc50f85f7004231cc4188a2313c615bc178888d13861f9435f86c30f9a286c3a38749185e06cc0314c7d81b6322c5178595142e041c4368a2318e7163c64884bf0eae287a478c88b11e1300e08380db180632b45038bfd14160bfc639834f195e23ac442890717e931ce06d8107180632b450382ff18fa3292601c85310d228bc51188e997be163c25d858d143e12c42fb8757105a278c4f4888d110e23a44ce8c03141632343548c730d921fbc1d68a0298070e5c60187ef041a31ca66cc761105923b64e488ec99af33344064cd58052009c6094cd3895a1a42668c74b194d333e21d8c40999b2d5c4844ccb8eae332632a86a2998f19543534cc58caa1d5c36086a498eb10bc63a4cc3845e1ada660c313088a0f7265fc4bf0d6932f629484e699770b540444cb98dd21fa265bc6dd0fd132d625886a299670e443f64cb18a5e20b2657c7e918e7009c01186bf0df631ca656c3a30fd932ae4ec89069923163c2c684bf0bee287c648882c995318242c64bf5804e00945fa87ec98fb31f45178c8b192e289a63ecc7d144e165450b820d13f227cc2c7858d0a9612fc2fb8615143e022410b8a0305da20c44f1888d120a270c01380250fca0cbc35f86c3140e309450d4c7d804e00942c685f70fda0e8c63e8a06932327644c84ca78e9a018a652c02700461fb43f483a3075a1afc5038a0305fe09441a88b7311d132362c784bf143e085c5018c8d19470eb43f748bf930e22fa611cb4f0eae308a650c6f50fd1327e2568694993b12fc2c84c9b8bce3266254857a992f1fa4646cbdf191932565a78c93910e271a648cc21169d323e34f87e4918327444604c8d943e1bec10b8a0298531bec6144c8b8b2a30fc50b4c898b2a289a643c8310a7220ba642c30d07b9320e03a812f114a230e4e988c299030c4c1ff83dc98ff1c7c3608bd698fb0cbc63ccc79120931ee41682c5085531e644689e3106131de17c847898eb0c4c1b34c7384a2280a638c783107931be4e58bbd0d4931b6257806298d70c2c1c8836698d322244774c678fb624144f289ba98cb186c631c4f50b7d31863fa87fb1456284c2ec8c5f8c1216e262ec4a30af5316e3a8806298b3230c4e988ba98af17dc4164c558ee620fa629c5f11035314640689c5189f27644eb4c4d90d61fa2625c84f0fd131265b98904988f10d45b44c4593221a94442899a988717ec4184c4186160e2c1b34c3f8c261632608cc1111dd30f630f859298770be423d4c398eaa1ada61bc4f70b7d30d62ea85b89867222c4874c318822018a617c9f913e600842b7886d0f96193c32887cd0c2218543a387490112018c16c817108ed30b64e289d9120e0cba615c85f0fd9303e429885f181d30a61d387ee984f2e544854c25873e07fc1324c23905e30864e18c1f93ca278a60ecbd91385306e3d18c19938e27244da4c178c3a164a43fc87f025d30562e2880c982719543404c119372272a607ca2f0fea28aa606c9f30042302e18b8315003d238e4e088e298130e5c3f54c078ed61ada602c3c1124322344904c0393f227cc1cb836b087210dc0444c0186022ffe0138025065d2ff61cb87ec97f712c42c74bf98dd62fde25684e097eb0e8c1978a0697e71b5c3f44bf18e7620725f7c3a310d21faa5f6c6150c9d2fae25f86ba97d3229c4a5c9c11295) (ReplayFast.packedGroup 6 0x2541b7837506f629dc5378d6f81aa04821aec119153e125454d85f70b820d741b78d771add3256071880c86bb32541ae8a930232125454d8d97152e2a7c3fa85f70b82026c04c87e50d7e35dc6cec7cd0f961c743aa8d9b9012038c4164d779b2e2a5c31c8a871aae362a64ac35d1526046424a8a9b153e1fd42fb85c10136026404b807b00ee270c4e2888d110a278c4eb882d10622034404875508360f9438e87c90c7218a423885b1071629dc1f58d7714fd21265ac87e486bb046424a8a9b1b2e2a5c54f87f50bee170451b89fd109218e46b7836f1b360c2c1898315062e0d7453b8a7f003e163c1f584c5101a2a3c64a89da9b370dbc3fa839314e61b4c3f289c3111a278c6c9882c9adf1fd404c80971ade275444689e31062106c23c4d6f8132025c689880c9093046424a8a9b1b2e2a5c54f87f50bee2a1c4248a8f0eae1b1c41689e3111a270c3f2859506de35bc5374d9782322a7c24a85f70b8201ec03b8a3713fa0e5c3f787ed0c7218a42d786f51526365c18587df1b36115c63580f716f9366e51b89fd1b330cfc0678b7c9b2f2a6c3fa8099012e29dc6ca89e3111a275440683e507d611c42178a7e9b2b2a6c3fa8099012e016402b882d10621d543ab841b151e11c4334871b08320f343ef4d938eae2e9c5474d91872e1fba6c7c097012a03c41ce811e892b01ec03b85df0bd218a208cc05700b6184c30e85f5150e125454b81191b1b362c6b7c09b012e025408f81210b0e346e2bc84d89797026404b884d1a35212604d8095146e27f425f8bdf09b203dc24f8819803e2f2c18a87de8233184c543884900ae016c30e85f5092a2a5c04d8095023220646c68d6f0b1e136407b835d095a1f7c5e586fc9adf01ec02d84b7097e13e46b786fc9b1b0e646c541198c262a1c02b805b0c3a17d424a8a970136025c04a84e109be15e42c381191b1520663098a8700ae016c30e85f5092a2a5c40c8d8b8b2a29ba40cc6131092015c02d861d0bea125454b836f0d7e1f944e1888d122229ec04d8099012e025403d8a3713fa362c2c784d901b603ac24f801f09f219c43ef82fd03aa0d4c38c841b1026206423b4d8b952e0dbc35f87e5138a221448389c3111a244453d8099012e02542c384bf02322a3c05e80d514ee0bfc19683e51b161bcc5398217109a11dc20d83509b170eac37e4d898ce22f4224ac8470fd212546c0c6fb14e5125642387e91ad212543778a8a932b036c5fd4495951e211c3f486bf0fda12544ca8a7703ce362441f8ce38caa0dbc423839708a229ec40e821705fe1c746c08ce31af9362653b836f108e026404b883b072e11dc53d83e505fe0caa6c3c31307b526564238cac892b1afc4238495195a29da444c41b107d12564858889132a241444689990caa211c04d809503ce35f4340871d0932136424a8d41896235026c2c0bd171d360e40e871d0d053606488899906a21a9420d8755107d35fe06783429093015c02d86130c3a17d44248d449afb079c5eb4d7b99c624426bcc1e70d011c3638683e29aef0c4c1ee4d758dba1f2a6b9c2430f3935c63348a8e9adf01e402c873b0cc61c643ef8313062a0a226b6c71d0cf935ae25f8a8e97d312d45f480749ad3026c04a8d67897e1b8c26f4d658d7e1bbc37d8a8b14e619546b1c2170d4935861a88d5f93d235764e489149ab727a46acc9c91339355e04b80951aab03c41ca811e9a9f025c04a836f0702353a6a9c757151e19a43894d518e6a20726a7ca6f1a9b03c408f4d4b80b227f40e68202979728dc4fe866b179535260f383329a8f079c609449580f2016441f883d103a206c24a83cb0512075e0ea81d70fbd125603d805b0e2e1c542d7849509f1351604d80990eda350e39a87c89a831d543514c4998920d4a69fc39714f534f61d387ea9a3f026404a836f06f6347a69dcbc30cfd34e611a86bc9a6f08d435d4d358132025435f86d104da29ca5abcb57132534ce20d842108ee0ffc53f4d318e3a208a697c2170d4d34b61878311003d21d64e98874970b2e1403a4d2b85fe0d4a68ec099012e0dd468e4d2981860cb2693c6e70d6934962fb85b89a47225c02a4b5996b2271a690c43508ed347e135822f14f52d76373838314e521ce5ae889890e321cc4384d1d94f6346e21d84789a3301d43b288ab12f626b268bc9d1129d314e4318d1718621d2c6294d17903e20742f98cd09a2b1fd440689d5111a278c5b24d1387ca11ea688c0b701f5343e1c9822f04d530c62098c309a1b0e4c1b24d099a1217b43a7881a9a13316c6844d0b836617bc3254d09903620742f78c309a0f2f2427c4d05907a210421f8bcc988b131c6224d03898a340c35a85930eee1dd407c80889a07007426286b50d761ddc11c4d018eee1f2a67fc6610d2933f667e874d0e962e740318413103d33f640d881d08222e7267dc18b032e11da5cec5e5173933e63bc85650f9533de21d884099eb0eac0da811e99e7103c19f4cf1897a1ad2677c6110c8d33b63b586b491df23bc44489cb0fc9243e06a811a9117243c44587e4994f05ac2918ca699d7128434a4ce983920cf2673c22706d1337630884bb0b2131163ba86b4981f12b42c24001944e00844ff800111d1246e1d487ec8003289c6078000869f19a435a4001944e0d3c00088b986de1fb2000c34f144e00041b780db004e))) (q (ReplayFast.packedGroup 6 0x2ebc549899d153e16242588db10d9a19545a789cb1372267c3518755109a20f26a2cb7d0fbd267636687fb0bf62d8c54786550eae26725d7c11916c62eba69fc1e7065d2ebe69f8bae9a8730844164d3f90c6343a671cdbf10612ebe47c8a97151e162c54586550d86343c2f48a87150604645d78d45153d2ebe3fd85fb1a86267641689e9139226745d748f99a1e162c08c8dcb11f22a7c41e88410efa2a3c3f486bf0fda2a2c37d8a730746338c53b48f99a1e17a45438dcb023223e2699c099012e106c6998d3f08f1350e04d80991a8523e654185fb0ff623e453b87ed06de0e5c53d82ff1a6620c44f489c9122a374e1a98dd181b61632699c099012e34ca6e7cd8f14dd372e42f8d0e9b8b1b046658d5b1061354e3aa8d529a1f046404d809700ae016c2fa864f1b962a6c08c809b012e015c02d85f50c9e162c54585c115061fdc6e2886d15261c7c40489db1392267404c80950d9a35dc53d88591aae2a7c2c48a6f09620e0c6658a73151e1b9c6874dc58232026c04b805700b617d43278dc51b9721ac54b4dc58232015c02d85f50b162a2c54d85c10136025c3278a830fee2d646e4458b8232026c04b805700b62d1c2fa864f0b16216454f458b968e015c02d85f515062a6c3fb81190136025c327809900f227f403d85c1104e371454b8b63151e37346e58a771b8e1f944e289c713b227244eb89e91012203438e83e510da2a4c3c58757105e106c331871308e213e400d848d092216042c5811301b1372e2e081191b95373635f89e29b972d8c54b809b012e193c54d85890b1a21b454984b7151e27f451b84ad13c6160437980cf01aa364c539801f14de0e2c18581f907060cf45a783e518a137264368a929b8f35dc6a78a7a9b8b026c04b886b0c9d370e1898c7c9b831bbc4f14dbf98421f926b5c09b012a1afc3638d6b09bd36f64f587a3136f26e44db4dbb97220a225a3c6630e762d1a6a5c3110fbd2d1e4fe8a37095a1f7c3488697168e1bcc6a54db98cc636de3758cd2929f19840ff86db0d2923e604c8097074623e2453c8a700e9225e02a889713a2253c2734d438eaa350a6d9c8311abe0d4a6d8cd771b6229ea68fc3831a3e29ca6d8c84d19ed26164c389849b2701dc51b80d5019e03ea40bc435102d2eb63318907861a1f7a40bc853102d22163ef8daf1721205e08c8d8d102e04644228885175a0f6a442c859110922364e28b4e910b2a5c1868a77062629ec1ba831b146e27f45c887dd05fa046442287551526205c03b80571b26204c6d8814707be1c3c3be8a8f169e270c4e2888d110a26644838db3094e1a5c6dac1db17320cba6d9ca9715262a3c3638a8b0caa1a8c258849f092d36c651b89fd172204646d7c4f716fe0f642df4d93861a29dc1898a7b06ea28dc4fe8b910fba1d5454981190b82016c02c8057153617d43be84f7151e16fc3638b4f07b2270c4e28b7f111a221438e87531332275c2538809092e1f3c65a4817823228dc02d805713fa205c6c98b91079e216461b85f49b27205c08c805b00ae21646c94dad850e0f8a6cec71f0cf9364e2fa88450fbe364c0a185bf0e1e0f8a6c9ca3713fa2df26c6c76d108935be04b8095075235ba6b2c71d0d252fde4298099012e10ec1cb847897a329bc06a83a102412de63fc83eb1019125604d80990929278e04d809517ed221e38e876d0f9112563b687ca86bb00445bc88ca82332f444f181190fda2a5a08ccbd106ba29ec08c849515362a7c2fb85c11aee221a4f1cbd106ba29ec08c849515362a7c2fb85c106de359454b88878fea278c5498b59110e2a2a4f1c7f5013602646c686bf0fca270c4e2888d110a278c4eb882d10121d5438e87c89b1b1fd404d80991b392d665a5871f16b1221e3fa809b0132025c51b89fd1b1a22344f1882d10621d5420d842114fe11dc1f283f9101a29dc4eb89db05fe221444389c512121f9419686bf017a1f2c2c08a93094e2e446c94d8d813602544e187e50d7e2fda6b2ca7b0fea1fa435f8d650b1e12c46c68a8b0dd21b5c3788a93151e29cc3ab8217105a356c3544d8d8fea369c6c68dab874629da6d3c6bf13c627a4446888713aa2674404871f15261bdc36e8a73151e34be32a8d2e9acb1fa41b78a7b0fea036c6d38a8b0fea1bd46b48a93151e1c7c3ab88091aca36a65ec89d49b4f1afc37486d70de22a4c5478a730eae085c41689e9110e24544ce83550fae1a926d2c077146e044c05780fa9b1b0bfc1b787f50132025c418841b08ee0eb41f28a73101a079c4f08c3306552f461ae8119092a17dc2e0807b00ee18e431485af0b6236345e88a969b47278c6cac9e513612f4653d8a9f15361fd44348a931b2a1f9c1d683a308b6119c53b8bd113c622344ea880d10120fac38e871f14fe2a2c1ee86631a961a4a5e8ca7b00f228dc41688310eaa1d5c2108a8f14fe19a435b8bd1047136565498a9f15361fd43f78da31012275444689e31062365420d842116d229fa6d1ca9300f601e438e871f15161b5c3318da18f161c4a6c6c11900f601dc31c86290b6216bc543835d14f6125454d8a9f0bee17046bb8d8d08b6119c6d087e50b2a29bc1d58d9f14e536863fa89c3138a223444289e313ae20b441888090eaa108438e8a7f07ba1f743894d9f8136025435f86d109c212b45454d9788360f942384d77812e) (q (ReplayFast.packedGroup 6 0x38ee2e78e3987e6203271bc80b10120fcc1f885cd00a938d616282c306a138ce2148e318c0220c25eac87317a938be06183f3065938b613f82b29c5705641964e298a8a1c4a44fc05512f6227a713c71d0d2d38963e2851d0f95388e37887ee9c43121c3514e1f836611da70ec7f510150d3e25f86e7069d21d643a80109c3717dc2c94b818d52036c2588590937b0b8c02a8b8111fd267e4e589b9133e27144ec89bd0caa1a8c3ed8487096927ce4f983da9c33015424e889b128727044a14e1785720adc1a84e15850a0f6a4a0c9d31281384e1ff881c9c23072c1044e0f808a045a297c52f0f4938360e981d107b5382e38e8e098cc61a4a703c045023d38163fb85c51011380e15083da9c031df44224dff8436197435249378eb21d6c03a893708592dbe2ae8b6f00e937f614383da9bf70c341ed4df983fe300a6fbc4b70b1137d61ba8b4a9be718744224d958312057c0db47eb8dee1faa4cccd95133137c637d87ee9bdf13cc24b4ded90da15bc3e54deb989e26ca6f4c4ab0d21379e1f183db02c62e4a1a6c7490699251e4e889469bcb19fc34186570939378e11783649bbb0c1c21083c29bb708d41b64dd78bbe207c6e6c5b90b6e0ac40b18bc900c536ee0cb819b0b1934de3368d369b4f2f041954bb78be62eda6ccc5ed0bde018a6c9c46708ae0d926c7c6c30fca30743534d79887203b41b34d6f937a1f6a5dfc217177d32ee01f8cba9a8b1dec223883e9a5b00b401885809a1f0c0417f8ae299c311345d7c62710812df60f38b7d1af92e465318088914727444514b7d984e0caa4ebc6a319c219f24d3c02d0062160a4cec4351089264e4e889a6922b0c0419549118fea202247cc20d0d4d2216360867c902f27244c943cf8b16177c4428a7b1536205c54b811900b2015c2e0858d01b623e453b8911079e29fc20c8b7913b6272448a899d153e275c20d89f990a621024ebc2ff06a60dbc4e3c8530fd9267653f8b7913b6272448a8a7b05fe026404b807900ee209c210844f06a60dbc23843cf8b1604642c685890132025c4fe8a371722124424585bf0b020f3c1ea8da508e124462e0858b102e2a5c54d88850232163447c89fd146e24440758d44923321a465b491194f629dc17f858d01b601e403b805913fa28dc53780fb06e602d44ce8a9f0fea24441a989131232276449e89d713de2de4404880d105e29fc38e83e50eaa376c6dd499d8b1a02d44ce48f98b16205c54b81190b1a221403b8a370b8235bc6c980fb1a22160405a88f9153e26763ef85bf0e16214c41e48f98b1a02d453d88f91223106c210891114fd23e62c48a7b11f221a4656491187c61f7c38885be91f32a6c3fa84b111f220bc1d187f50fde0d046d3868d151523e654987571bae2a3c2628d2c910b205c54b811900ae27f451b858d0b12363c07b888501b216042458b7d1a89229632a86c51af122663fa871f199636a44044817975e205c2c581190b1a03c453785950baa2a1a442c9fd146e23e240bcddd153e2a6c40b8a930b8222144528899151e24446e687e492231fd404d8099012e27144e389d91392275c4f48809101a1c741f287c90eaa20bc20d8476914b35dc53d4885910a226608c8b62910b29ec6bb8ddd153e2a6c3fa88171526162c08c89fd146e170454789110836108453f886d150e37343f289c51396271c4ec89b91392275c4cf89831012203438e83e511322a2c452899d0ca62212452c07900b227f451b87550cc636ea44cc29d07ca29ec2108a7f084e10a420d8a35011627e432a8729133a1d844158075114a228c4e989d11132256402a81550aba18da4cec099012e11c453d86a50d46085c2588a730b260eac4ce49119222036c6874911951e29ec6ee8a9f15361fd42c5807900b227f451b85c11aee37343f289c5138e270c4ec89c913ca275c4f4891110122034417835706a61c741f28755042e0bf417f8a7314ee0e7c6cc8dba9bc324f448c4ddf8cc61a426ddc7df0e261c5427b81d51b75377640b8a930eda046440b8a9310ae20f26e6c6c31b9a2a2a6edc5bf0e220f826ecc71107c5375e3ab8d709bab02e40a24c0b872611ea5bec9fd146e302a40cc30b0fbd205e08c89fd146e17045d788170b1a03dc40c8a8f16fa23e453b4b7d8b1a03dc54d89fd146e353c5a789c513b2275c5bc8a7f16fa36c618987de9ad71d5438a4819902e04642c680f70b1227f451b84c51031205e5d78a9b1ad604642e08a7b1a1e205c5478db10b12131453d89c5138627644f289d7122219a46ea83751a5a29da6eac66901b629ec4fe8a371baa2a7c3fa880d07ca34b453b8b7905fe29fc1a98b9108360f6c4ce828701d6007a696c9fd146e34b43ef4dd58efa211420d835305fa2e9a40bca7b1a1e036c5d78a9b1ad604642e085891baa2a7c6bb87e51386375c4f287551222211441e841b06a60c1c40b8a7e9baf12c453d8077146e272c4dc899f0d461aa43298655041a085c5458a731bae34443ef4dd7813202541d586f304d537562588a7b0132025c3fa87571b6227144e589c713b226e44e489d7133e27a440686a9105e2d941f28217083629fc539899d1b970eac2384db19aee1f92687c1190b192ebe2ef858a933b01dc51b80fb1a2202d41ee48f9861635122c5c1190b162d8c547458b82322a0c2c58a8b1a1e17a454388f9152e) (ReplayFast.packedGroup 6 0x3b82506c42114193b9e05285ac941b283453d8ee09dcb1b8c3f44ee394422a3c770ced90be617c476fcb6d186220724b2ca83002e004c00a89649dbb0c044b04ecd9d9a04b276dc7fd0ffe2c4276cc81b103e104c5b648bd917a229a76bc31504753b56748896113cd3b4e0d3888111a13b4632a89609d9f23340d34ecb8cae3b2a766c8c316b53b2e32c8b5e9d933b241bc837f159d3b2655c837515753b1e3fe87fb15e93b1618383509d8709e438b4ec18b02122c2c74ebf963217145864ebd8c4a189c00b4ebb8a82152c26f44939d2e124c2c74eb9850e379a75bc5590aae2e1275ac0d7081a0cfa759ceb315760e0c5524eb386f60de45504eb1963a17145884eaf964e1b445664ead831e06da755c34d00c612bc34b4ea985a60b5c0ec4ea784661af2752caef15fe3a4459c4ea3850e390438a4ea19c821c4a74fc0870a8e3a7638d89e505113a6e36f86b49d33152c2a384969d2f010401e858e9d2b1bf45ef866b0cda00f2749c19502893a4621088309a5f2c9c5668b2f1a5e2bca747c6711d1b0c3c3ef4e8b8f5e1ecc3894e898ff21fd45814e878cde1f7a742c4a909b13a0e24f84d89d0319ac35a4e7f8d9e1b4c5914e7d867e0d1418782049cf716042bf851f0bea05ac73cc4d5024139de33184a709ee160c38989e50b7a1cf459e4e7595922bfc56e8a6b164539ce5898595155934265be8d090e3e39c658985c5160d39be5748a4b159d340e3378671003d274e66589d31a062022736ce110bea15ea735c031094e299a708c58102de15ea51dc1190bba28ea6b7c0f706cd34265be8d0390160fac56a85c515a5332e3fb87f915e9320624684a314b528de00c8311146d2df63fc8b7910121c7c56b4a6b87d61fe438f8a4b199a202a533c31d007a00fc1b54a638b7a296c02f814494bf010401f86bc94b71c4c4f2875294af2bbc4c581d106c927660e589d894a71b4c3f24a4f8cc61c5434981d513b1292e0f38bda948f1d4c521c5210a46161251fc5810afe147c51dc5af0bc227940314a37819e28461a0833f055a08124e9c9d315ea1fdc4044a018dc61fba4fec4f7092d279638982a50e352766150820293a72bdc2e28af493a307945eb49c98d8a2df24e0c66b1a0526fe4328d0893771b04665401f944a007a4dcca0d137126ae51689aa931b28644c6498b9452262a4c4ca311311261e504898692f728044bd4973944225ca4b8ca1d12e125b6502896c92d728444b54965942a259249dc42f190102264fe893a807700ac01d402f805e3842023c02b008d010e04680330085005e00b8088802b005404440138026022200fca5f003d26e6523801e9357299c00f498d94a6007a4c5ca63003d2626535801e930f290c00f497b9476007a4b9ca5b003d25c652b801e92db28fc00f496b9496007a4b2ca4f003d24ee51b801e80ff01fc00f407d80fa007a020c041003d00fe01f801e807700ec00f40818102007a01ec03d003d015649d8054802324ec00848e79276239a03ac97b00e922564bd8894913b26ac44e48819356220243ec9ab10f922c64e088b090f3270443c48dd9382237245ec9c1117922d64e088b491272704449465f93a6197a4b1c9d312e525464e9895091eb274c47a48db93a6236a459c9d31165234e4e888d29263274449848f393a223ca3edc9c90fb522be4e488ae92c327646b741c793b2071a056c9d90159257e4ec896c9247276449148d993ca2362454c9e5115124f64f2896a915724f4455415d927a0572450c93d1141249e49e892692af261c4b8453b937214ea3edc9bf0fb523664dd87da8cbf262432f48d7931a197a46ac98b0cbd15de4b1857691a7257c2bb48c992ca15da458c9610aed14ee4ab853a838f23540e348af91ae071a455c8d9038d22a646981c682bb23240ae40ad915e02b2450c8b1015901d64558074913b22a403a40559142015244dc89b00a9220644e805480232204008487d90fa004243cc879002122663608898926f1d5c49b49d78caa275a681c0171a052d8601b8b60994f025c6534d058082341267ec86319f9363e32a8d8e9bb70c546ed4d79872a35e26bec6c51af9342e4328d0a9a3b0dbc68e40e1806a0382172c09105c92f3e3348bce85cf024417341a7811e069a062c02501892d963fe8b6485c7024417141eb804e07aa0f6c02703d9088601b8220843f00dc10f4223806e088a25ac03909691276014849c8ab7024c2ad40438046010a2aec0930ab939a63fa882e9ccf1bbc3f74e1185423842709c85f1c2539961d18c029bf30e7c6fc4d11807a34422b8c09b0ae1036601680d885f7026417d40478076011a0dbc097036d2f360208bcc81f700f407d423d807e08f211cc03f0471082e017820a847f00fc11f423b807e08ea104c02f041108160178204840f00bc1034203805e080a6cac0971b29398e1898de29cc313d42db4e5f89ea1c6272ec8690fd5396e26386bc9cb306d43284da39b4620ba72bc7c50a861f3272ac4f50cd21dfc3894e538dca1fba728c4f50aa1393e02281209c9b1c0c3494e4b8e1216f2484c9c9121139260af84749c8f128424b4e458d7e1fba721c19507b9329e40e8ca7103d390639b873900c538de5b6881c97ab09fc1ed48738fea1d743af8bd51c6621cc71b48a3914601d25eac7f51c6638ec5ea4e3f89d61c4a71ec6131081)))) (q (q (ReplayFast.packedGroup 6 0x267e36889c3183e2a64532882f0846220c4a6899f1ec12e3e5658b37171e3d6c5924f658d2a1a440e48f249eb72b2c1bf8d4f1386307c4188423084a20b44e28cab1e9627344c289230b3a2a6453283011ede3d6c195832d03ba3dc43318f7316b633643ae8b2d1eca2cca7b9c8c311ea09c41e280a1025d3dc64188423084a2a645328159029a054c1e2863704e2318447a8b5a9eb73a445788831084610941f283e91eb53dbe3aa8a9b145a076c19780bd0cc6276438d871509de1cfc34780630bc2160a7b6c20d04993d6e4168f5b19b21d745968b331ed319847b2c7331ec93d6e5158a9914ca2d6c5c184fb1eb63da47b5c4ad0af53da654d8a2d0bc215e40318f678cc61cfc34b4f5b89f615fc3aa8a9b145a178403186630e7e1c5414f827904fa279454d85b309ea13dc4d583171eb53d9636a8692971f2cdc1bf8d4f1386307c7488af1105a1d544e28cab13220c040f386d1065e02f47a18b2d0cd21f7c18a8317135613dc389871d171e1a0a6a7c7e50d7e1b443658595164a2cb46a78ab49ec71f943658f6196c62cb27afc7210ab21e6a7a3c1e70caa35f43b18f469ebb069c31b4f5b802633ec05d4f139e263be41bf8ef29df33c4c2ef881f07ca206c779888b0e76177c4d38ef89117079c368888b12293d660b6857e9eaf079c3414f179dbe27a2789c5df134e29cc7704edf921231e61968a0d817a15fa4bbc52918f22b2c59d8edf12ee17dc30085ff0fd216343f680db141a3c5c59286e90dae2ccc596875716ca3c4a78bc6bf0fda3b7c5158a9914ca0c040f388e9072e2ad4578842116ca0d4c4898cab1a860cbc32b86590caa02fc43a8b2d16b61b743af8b32941b0c044f48d5d072e3c1c5784977959625dc5068b249dbf0dc479e4a0d8fd21fb436b8f17165925de5068aca8ba701544bb85d2941b1f843f486bf141a3d0263cc3b518f22a7c6eb4e93857e320a6e6c81f1b9a206a692ced90bc6179476f4c7986020ed42ef881f10360ac46eb805b0afe31e459e8d249baf177c40f881b0562269c6eb8d3302da018c5e485bd01623a4a699c5df0afd31e615883e5134e15fc2bd87ed017a05b4290836f00c60cb46998c789eab196c32e8b5e9ea712fc36f8cec9ea323a45554f4f8dae1ba47a6cb150eae2c5a7a5c37f1e370c0478d4f498eae2d9279dcc27065d3cd62c7858d098a1304314808304753cce3f487ed17fa0ebc5568aa50dae3c3c557435d86ba069a774c0f1023514a62948b1b150e28647704d838bee3742294c529141229dc7708ade950715d443c45299dd214a476d8f3b1e663cd454181e706fe0c0436887e5138a32ac19589c3183e20c41dc8d831e8a2c3a7a3c68116b614345c14f4599560cbc05e895f0afe350c2e087d50b4d360e0f3837f19560cac1f286d119560cbc05e89910b0212646c14f4383ce19546a14f3f8e5e01544d24f339e663cd650e8b249e672a0c79f86bf0d9e3cd43f48f32950717ec50a8a831dc22c3a79fcedb141a3cfc59b8f419dca2cb279fcef31dca3b8a506cf0f141a2cdc79ecbfd15e12836779865503ce0c043f6836f1a86279c418839714193cee5658a73140a3b8279cc59515423cde0788bde98433b2455d87e518423a4279ac7e9166d3cce6968a9718a62cc2798ca8d14b22e12796c2e504a93c0e0f38d429dd33ba459d4d43932232ac3408d85065d14a62948d42912f03c42c64529912e3c0c2fd8a15150614a45874f298ae6258278ac21504222d7a44bc8971e0728c454f85291675350e58d8a191e2928866a187e4912f225c76d8a2115be2b2c59b837f1e062cb436587e51386307c416875716663c8e33187331b6d3c0e76d86610db23cb44f48c930fca1b4c5998b6317be31147944a219442282453b85289a9f12b45ef84bf0b02044426e4a219442278e69684ad13c615ec5db87510d320ab440e4a2194423c0c4f48c931de634b435f87e51d92353c7704f038d363b6c3758f0294433c8c76d8a211e5f19847954f2d8cc220b43aa8cbe944334b41808b2b158a2a3c510837f13d22424256857b0b022edc05e8751065e076c34c4f2b96c62f7c65f854f1e5306643144f278d2a1a44792c2af040528865108a8f18a63c0a791c6d91dc53c861bf87e49e3f0e5478ec0f106cd3c6e1f381e306553c6612a82530376088a44bcedb0fd21fb436b8897161e2c6c56f8acb16762cb42fd8f179e1e3c4e1cb8af0912f34b444b8f13153e14a2789cf130bf63c5654385289e272a0c294c73b0a522edc40d48979a5a225c53b8ee09a0f15d42b9812916bd2d1e01b830117fe08441218879122a0fa444d48979a5a2d1c54f88970fd215ec344881a968f0c043f486d70dd234b476d8f0313d224247898b47112f2edc294c7510cc6207415682a30d2e1c5438c84a70a92341a27ec7db0b4a169c32d84fd0a52049c44b4f138fda0dbc3f4857f0af602f4344832d07ca2092781cf0310593c467488c09159d3c3e748842106e2085c6af4f0d9aba3b126afcd5f1d893c2e2108b8a9e130ebc3f94f0788420d4a782c96113ce20b2781cee30eae3c065498a251dc13bfe06985849dfb19843484efb85be1e8a50eca1d1df32a2c7704ef7884a108c5c24ef58fba0d9a779ca29152e3b8243ec0c510fa22da778c6bf0cfd3bbe1ce87ec9ddb04ac5bd4eeb916a226a774ca31153e) (q (ReplayFast.packedGroup 6 0xc041f58b79101617042e68c0511ce3efc41889e913ce24244918bff122a0f0c1e08d2303ba3eb44798fc180de09c27dfc62d16f13dbe71d89db13aa24244908f6e9f7b38ec6668e2e9f7717fc300830107d63ee44ed89d51212248460f832d07860f0441780bf1d253ee62ff860106020fac5bc880b0b9a30145c1889f16b6268c7dc882f13d2279c48489231f5a0f0a7dcc30107d60afc3af83c10e5a24944848a4a980b0c046024eeb9dd603127dbc30107d627144e18c4f1956248c60f8b791c760f0c41885cd0c023eb2010c42100422aec7d88fb597fa2b227d9c1bd051a09c27d8c4211576106c7cdc595140a0ed455083951f0f03c42c78f8706cd00861da85291d1200841b787ed1f353ebe05e83309f531ba46044f9b8a520ed4744802106fa0dfc1b7842108362bbc55980231f36275460f882d1f433e845778a290cbd2dee44e8b7b116e002c0624fa385ee1f327d0c7551452225c51dc0f106ce1f7451d4f9b88422bbc5598a290836337e5bc85c10cbd2436506833091ab078c198465f81e20d9c2c7836b062a0c5c2bd848b007d008e2fb88968043108444a802117fa29e2010c89508461084212859d06020fac0108909122a3c6c1968a4b03ba02f40118e2f021215fc2e08b7913aa277c4908c1f130a18d4606863718c22dea31aca450d422952011c4211f4100862ce892513b627a446a8b791216241448685c10c5a18d463488bf19be008432f8035006628340874021804a008c010810e8cbf20b4210865e99bf337c210869d105a197e2ce865f19b21d74767cbfd15da32dc57548d783ba09c2350c3971ccd197e2118425113a2d6c463865e8d3b23a451c465f96f217341f5880b1c7610941808b8303c60a443958297078a04bc055800b001a236432f869d0d42093246ac9db06022ffc46b4895884222544ed8c9311aa2a5453c87e50b2a1b2c5368f37151923561f58301112a276c484832d017a24540ee8a4b1e36277c4c289d5183e24846498423084210942ce8c890fca16542aa86cb0da601442e78153029a0f1446a8b6f9d9e18dc6308b6e9d9f17fc43b4c899646319e25685808aab276c64984210fca1654365855511ab28e45228f3714b115561f589db121224540ee8301065a3c6c5ff89df130a275460f8921084610942aa85cd11a915562ca8423084a15545c188cd16b6069c2ff8c610c6d15562ca8423084a0c041f58c0d16f6155431b8f731d9d3036211842506020fac2ff8b7b9ee62d6a44ac30107d62de42e088e71dbe2252473c3eb152a222c7b58a88912b2254644889511ce165453048d59f5a2352473c89513d20fac5bc8e3b084610941da85cd0b82202c2ca862d105a3dac3aa8b231cea1cac5988b8316b6336459586691f35235e4928b790b9a38ec211842506020fac48a8f1b1f5a077446ac89f1f460f1244acb790b820fac44a8ab311163dac55648c583ba2dea44acb790b82108420d83eb076a231444a8a61148a222c1ca80f114aa0d9c18a83171cd615ea462ca271416222c1ca80f114360d9c60688b1894e15ea44ac9e9124a2de42e683eb101638ec21184250b3a0c04458862d105a22541e282911706227c5ad88fb13461d74138872d038a319c5254895905a108c210842506020fac7d6890b120a31a446c8faf03c61cac14b88c5025e002c0068fb119b2235446b889511ce088c7d44fb180ea229c46a88930d423ea2462c8c5118e224c471889d19b23ea40e182229f5f2e0c44f888111c223fc5ad89a3118e33643ae812f05ca1cb400581e70cea088c1264fad86023c6c19688810142231c09748b193d224945bc85cd07d6202c71d8423060218b445883c50522227c44088fb04e23eae005800f0aed22c62118421084a02ac09788c5118e224c47188b1113a22040078cd903c63c6c14b8223121631a47d4c04304953e9e1bf837d167223a455b4d6586020fac3af8763057e2c5c58a83c10cd21b7449289271212278448a8a4b1016076c6b28b129f4b0df47a84fa391f609c2602cf1b052230144824fa191d2375e5fe8aa492ef09c41e24529876a14a44bb8a771bae2b7a7cfcadb0eae2b627cec81f103a1d445ce4f9b8dbe32fa7ccc6590cae21d24bbc529076a25dc58d8a871bad3e463318f9092fb220c4be86069f2f0b7423c4d5f8eae085c6af882e9f2b07441444f939226279c1a98d8310613e4639d86929f1f23644c7867e91f303c45ef8b2f0b1e1b2c25884b71f1a1f7c1b6865311f13e3618a831713113e2e7c582350b26186c5c74f8b846a131c5c74f89811a024412a4f87862a0c5c25b8a669f0b09bc38a4f8385760b0c1264f81857e2e1245ec3531c6a22f40704f7f87ca207a6e7cdcf14f53df604a8097024229ba7bdc6690e293de61d7839715493dde37787e89eeb198c34b4f718ab218da789c79d0f360b7c75b499f8ce209f438a49778a520ed44bb87fd153e375c59d49778a5225dc789899f16753d6e0c78476971f005c009803e933f2e3c5658b37133e17dc1bf8d4f13862dcc1808f7110563d6a7b7c32d029a0f0a7adcacb166e0dfc7b78f5a9ee32b2c59b837f1a9e270c60f8b6515e23dbe33187df062a0c5c4d584f71c8f12dc723499f8bfe18042fb8acb166e0dfc6a789c519563d2c4c88a2b153229941808b250da2222c1f4899f1e8e3d827adcdd315e1) (ReplayFast.packedGroup 6 0x3fd63688ff49ffb2b7456a8ab9076a202438e8fc70fca16541b78ec915463ed67c38897086e10e430d8fa69893008456e8529076a3a245708ad50b2a2b741da8aa31892313c7da8ffb9d2220c4567841b1fef0e547c34ff59ed62b5a7c3ca091f0d3ed62fb8897159e3b2418384211f2531265518a0915aa31242e0862d1d2220c4567841b1fd531265518add14ee282440683e51f6a3a444188acf08360e540788c49062a0d9a7e3c6bf0da21b2c56b8ff315b13ed65518ab90bee225c5678ec9060e10845b18ad916ef1b2c10b8b770fc93b2e4ed89d5127a169c2d2812b077e14cc76587da9f37203440483ed07de3e6a7d4cc090dd21b5c7cf4fa794ee004c00b8015130d3e6e56a85ff0c021c7453a8a41140e1d547cd8b5b17061ca43928ad715b61ba43318a4f949e1f7a7cdc7550ec61d7c56c8adb0cd21b7465f4f778e521c9456b8fa915b53d467628ace989303c41ca847508e60dac0d682c91f1608ea010c529004231247a844e389c616927a8cacd1f4e2b347588b7913b624245258b271fa23ddc59c4c4980420ed42948e8918920dbc7a88ac1157e3f9c20d842115763f1c502836f07023cd45504f5198920084294837106fe0df47a88f9b1f693f8e6278b789f370ed47448fe71f362c327dacae716323bbc5554f5198920dbc3f68f509f372b947778aa89ea331241b7837106fe0df4010841b076a28a45778ab31e6b03c41b58367062a0c5c79a8a669893008429483b51d1231245608abf1fce106c2108abb1f6a3e6c5604c4980420c0429483eb076a3a246248b051ea23f8c4828c331242307c4f083c31062167c5bc4fe39ea23f8c18083eb076a3a241968a4b017a2c4c7ef89d5183e20bc7a787e89fc72c1418083eb076a3a2458c888b16263fd45bc8fe3120a24847fb4ff593b627546498c1f0fca20bc35f86cb0eaa198c7fa4ff9938a270c4918ff7983e0f0c2cf88309feb32fc58a4f51876a3a242108ae717fa0fac1da8b1911162c4c7a88c3313c2273c4e987e50e3a1afc3658b151fe719846694f5187d62c644458b13122a076c7a889db19261f9435f86cb162a3ee62568cfe9ea30fac78d8b1911162c142118425150a285c52883b513a62de428785cb1706227c5ad89a30c061cb4369875d14413b3e4918f50989300841da85291d123b3c7b78fe7142629345408fb71fe22c3462489051866307c4f08fb9106131267f38a81149a284c7b7830107d60ed448a8f1b03ba23a45548fbb1062279c627892313a62de41e183c10a1e31227f8c3eb11161f9458386bf0d963cbc5844ecf88423fc47678c3313c22de42e28ff29d9f3fc42118421084a0c041f58bff122a3c6c1968a4b03ba3fd42e285fb16f2276c4ea89df127a307c4c28ff71f7a02fc08486350c6e024c6308eb716b63b3c43a857309f93fde5258f329feb10847f9cbfd15c93fc6210830107d615542e28b7913b62424649832d149602f46448fef8fca16543658fed98ce2dbe5568ae91e6e2c7a2aac423084a0c041f58a4d15022c347f689db13aa277c4848c931242307c4c289151e360cb43f281dd0aaa1b4c02885cf02a605345b783c49fdb10845728a1508362de42e0859515523fae1ca865e9fd31afc3494fe78b8a17ec5bc80e310613f96273895500aa28cc0084fd5873a399a010c021159a3e9c7ea417d82fa02940974fe387d60c047f0c32d017a3f7e5bc8fdd8b8215fa7eac021159a0c0429483eb1faa276c484832d14963f6e7e58b269fab2b347e88b3907d62de47ea890b172a17042bd84991ed63b9459388a5165d3f6632a86c50d013f562e08fd49f5b05fc7d64fd186020fac4458b271fa20fac445887f164d3f561808c789ea302841e28d65857a09c2010c59d076a14a4744802115823f547a88c83950a285c528830107d63a4c58c8c0513b627544848921183e0cb41e1882f1062321c0a680a11aca06046414fd7865a24244924c0586020fac5bc880b0b82143c6028edf1fa624940a883c29fab3f547a8c37f06fa3d4458c4fd588422b9c7498bfd16313f4e2e8888112e93a4e18083eb11162c4c7498fd193b624247e7c32d1f9702f46334e9387d6222c589887f96f217047b540218b3a14a41da8e89004221fc749836f1f9620c44f38c4f16f217047e38fcd86de28145398ec907022a8444b865f0c3e186c21b8017002600544b64fcb86de3f047e3c7ed15913f06764838100462a82749ca0314e20c041f58f6f1d2620c44f489e71212313c4918915065a2de41e183c1051a06f405085cd113e220447d88c71f8204ba749cf6f147a29c418083eb0c0217fc7df89db13aa24244908c1f065a0f0c1e0882f01423a4a7c0c301138a270c6558923183e24541e0882f05363e0243fc3b51d1221fc1b7837106fe0df47e3883113ce313c5bc85c10fda2e4211ec1d9010608f25c8caef15662a5c51488970cbe187c30d843717213f2600a898a9f8f1fb47e1caef00462aca43fc59d06020fac7b7887f1e2f0c041f58b790b823efc78b88309893227c7e1400180022ffc6248a0a9f8b18041f5880b180a2de42e68f6f06023ee44408005006a29144638353025e244c49183c29edf0c041f58f6e9f873eb447d8fc091cf167418083eb11ce21fe4ed89d51212248460f89151e360cb41e183c1105e20c40ee80a1057e180443f48e78b3a))) (q (q (ReplayFast.packedGroup 6 0xed46a78a051e723b7c56286c7169e30841b7889701e23cd42c784390a9618a276fcedf1e493ce64318ac69e4b1ff479c8c209dbf281453986bf0d9a2b0c256866119fe1a4415788130e9e3bfc0314d4f91a227a4649802106fe1f9436586d31a9e218c5944d4f8da61b4435f88631e5e2c8269fcaa106fe1f9435f86d10d9639cc7978aae943323444f48c9314322b2c59b8a3f86fe353a50cc8d113d2242418080210bbe28645648a3f15de0dc469f4a3f8042234450c8a3f20422aca6a3c57b1ed612646a38b229a7f15fc7b580bd1a7e2c8a6cfc50f0ba528fe01088d114322b244f48d5d13ce1ff4180837d10c628fc57784211e1e0d4c5958c8f81b62f7a51fcb3115920df42ef8301147e2cac3648c8e947f2cc4564837d0bbe0c0451f8c8fa0223dac3298f03164528fe56486bf1cfe198425687df19fe1a4418a8f249433177c4f48d5d0ffa0c042ca85291542408455d8ec9184210841a980db10c63dac5ef8b408a5327a464985950bbe269c180837f1dbe1f941f286d10da615fc2bd88230a52034c2568d9f19a22c82468c8d116362b0451f85f716320dfc50c8ae708422d8c6478b14943317dc50c85890b1a12dc07b901e9d4b16e4698d00b0afd2f1618a8bc496df0dfc44586d11eae0f946984a3f950e28643fe8021076a3a44418882d15ce106c3aa8863162e1d5c58a8a3f204e2aaa59ec1270b4d14062d385010b5928fe58a8a8714320ed407e8a3f16c523463fe8021076a2cf4418882d0836234459b8a29152e3a944318b310eae2cac5b78ab3204f0e5461e8f34a0231f7c2bd8317062a127c4c55001860232ac4af8331018a00340958e9f89ce16b25b7c3b50ffa3a94416802110c62cc43ab8b2b0cd22a5c514875501fa28fc3ef8317062a3a7c52f4a3f8cd228fc3ef8317062a2dbc52f4a3f8cd2177c3ef8317062a297c27b85bd201628fa468c7fd167a3a4401088d110de2bc42ca8ab5072a225c55a87fd1d222bc4516883108360ed479a8ab50ffa3a445788a9b145a20b43aa8831083603c47f6c65f06ce17842d787dd1d4123463fe8b3d105a20c420d8e9100420ed44688abb10c62b1c3ab8ac50b2a2a841ca8a051e6a28145398c3c9fd706542de4e9f898a164c1b086bc96df3a7c26286290332163a468c7fd167a20c420d882d1d220ed41bf859520021b4c3ae87570fca27144e68cab130a30047a58b6f204634b47f683e911a229b48138a7891a3108c212841b1f6a227446890111eba2b9455485c11fd53fb61bf87fd1d220c04445832d017a3fb27aeceb71eb9408e4fa8a39204e29125b7c37f0da61f944e28cab0ffa20b43ab8e910602177c2bf80bd065e079c7b58b6ea003008459e85950ffa20c420d8e91076a14a480090231a5a409e1ca8f34a04b069c44e88d0a0471ff474890012043177c4d3857b0afe127c064901f9d2e407618a901b8ce21f7a80cc2370d79405e536889714f140565759013912e2aba808ceb71706069c2e18636a01f28e444b8a44a01b08c41b2500b82c202c406c4b3d8ffa00842fb8b3d166e3c2c417886316621d5c5b18b2aa01317ec58685f71f860dc4802900799563e4a785c5f70bf62c342ef85b908423f0c57780fd0b1a3c2c2bf4b3d8b2a2cf2800c86315d93c2e07b816101b12cf62fb8b3d15962ad41bf889716c62bc45968421191f1b2c10b87e516ea3b1259ec5fb0bee0c0401083b5167a2afc7e08aa1200a225c5b1890518662aec5628b73139e10845b28c8f06a12cf62fb87fd06fe3c2c3f286cb0da6400459e900396c62c2259ec301076a177c80289a70b7216dc2bd857f120a048c289816116e624841e18b3d07ca01644118cd120053c2e2fb8301076a27144e18cab16e64014554889716c62b947858b08a00b177c4d3857f0b7202f40b080b1028a0cb403b83e516da208a800c42110c64002788c3011e21400e8008ec516c6085c59448d791ae0f12800c5291fff225c5764ffd8db232fa7d4c4211f17225c5734f858e76208a788c3e91c5534a618083e91a5132de4e58bbd0d5130f6078836706d6376c18b823714ce3e2c2628c3c98933e141e24529956a218c5584021876a14a4744802115c22ae456a8c4915a617147888fa913d2279c6ae8cb69f532b5456985fb1f513c4656a8ab9076a2b7478889e913ce324c62789d30e3a3f1c3f2859506de3b247fbcaa31f0e225c078858f086e10e42a58fa69e232b5456985fb1062106c7488acf15ba0ed42ca8ff7154531260108529076a3a245708a75140e2b5455c859d18923c444f489e71aba313c4918cb70b9a173c5fe8acf060e10841488d23118223cc7fe837706a63b140be820f042609c41e34ffd91d22a8a148c3ed10160a441e04efb8ebe3bea7dac42508462d6a65bcc4f196d3e6e1cb8ace996f1fa43f6836f072e2b3c2108ec5042e2b6465b86d716fa2b6a788c0210a520ed47448ae118922b54788862d1f513c4678889db1aba3e6c7d4ce911f69274639589d09f3717dc2c687ed01b60dbc1cb8acf1eef0c1c7834f1194ea2904503880d10120fb41f78f9b1d2220c44168f11159e10942118fa91eee2df45c18adb16b61b7466c8ad89f373e6c5b28fb597fa2b3a624c0210a520ed47448ad515ba31244f489e71926313c7fe85c11f6a3fd62ca8aa29f6b2b7455c83b51fea1f941b78fb51d91) (ReplayFast.packedGroup 6 0x2332644c7fd105a0df441883011f7a322269fc7fd105a3a44418830106fa3ef45768c89872e30865008e67191229746104c8994d61d5c58f4c2187d61ff41808a2315222ca45908cd913923ed4394872b17050426084802106ba217c56548d1875e2802466c6e3197d03ce5c7831701e60d9a2aac9490969042646889eb136e27a46ac881713ce0d7408488cd00422c3c2aa8ab5075e21a459985fb0ffa0c046108a01165a1b247338b2503ce19543ab8dc51a85308651683b50836108479a8af091a30d7408488cd00422c3c2aa8ab5075e17ec51687fd076a3a4441888d115e115562fd8c2113d2279c6ae837d0ffa0c042aa842106a63c3c06d8e768aab155469f4c2190d22ccc2fd87fd1d2220b42aa8c2098270df46948f1b17052e46270869109ba14745a3c53f0ae104261ae8301004204244668c1313d2279c4f588171aba35644db88691a9e2ad41d78b4715e20dc41a8821717212d1e59987fd1c8a008c6448e93168e37165008e67165a2c9432a8dc51ebe3314340847f048a12743d1893f0aae251c25a4e9398422cca644ce45060232226a7c30106fa353c578835306a2036c10b8e7797be2cb26a7c3971a7f39141be8c899402399c5968f431649304e3fe88310bee20bc47388691665239e3ab8f60919b0d7442f802082130d7401084250842108c47389e913d627b440b8909136e2614084836f06fa217c5788ab510d22ccc7228c8900462d1c1b78301119a0fa419880bd0b0212645008e67165a304c5924b4786de3a52466c36f1a7e28ac54c8a65168e233269fc2e10f3a1c8c74948cd86fa28ac54c8a6506de3d744668b831ebe3a4a5a3c59d0b8234fc2bf80bd11ab0c041f388d4821300841ae88e713da26144f589b713ce248c4f489090842217c57888690aaa2ccc72281090bee2d1c5fd4109953229942118425083616743fe81091912353c73b83e9122a3a560f38e939cce2c9273bcf1b06022ffc75b8f5d0f4618dc46682dd033e11c41f2832d122a07747b94d4f9e360c045ff8f111a7f367c7894c89956a10845788a9b145a106c1da8757187a2cb2084ca9914ca3c6c1808bff0846109420d8d291d6e30843d18f1305ba367c31b819f021211c41f2832c98431d5c5c8ca011659239e21087fd076a2e4447385f710be2bc45fdc89715692e4621087fd076a239c2fb8b4781fa217c2aa8af1167b16342c48a638fde03dc75285e101b228fe265858091cf20b43aa88e70bba0f3c2f085df145a2bc4031886916661d5c59686690fbe279418b831509ee26aa473c82d0eaa21a442f8b3315e21d5c59686690fbe0c5c18a89ab112b39dc27b8a630e633fac2db4555872e217c578435d8aaa2b241ae873106e22bbc1be8ab306de28a458c87fd076a22544738b0c94331ccc34848958aaa2b241ae873106e20df41b7889513ce313c5bc85c1172122562aa8ac906ba1cc41b8837d1f862bbc559836f0ffa20c4416841b1f411cc658c8ac907d60c0444a8ebf16f2276c484832d149602f4644455586ba1554560837f1d2515562aa838106fe2a845028ec906de00841ae880110de1ff41da8731157e239e7f388d188363cd2398c37f0e62279c6278b790b823f32398c37f1f820e045508a0514e63b241b787fd106220b420d875501e23fb444b455586ba0fac3fe855513d2279c4848c93189e2f6c3f2880b03b619ec35f871d0e623824561473186ba15544f38c4f16f217144f48c93112a3fc22aac35d0aaa28f45018a710ffa3ec44178831190e17dc30087310b2a1f943168aa1112e2d8c5bc8abb158a276c34f8f0c8e631ff47b783eb138a313c5bc880b0b9a3e022aac35d0ffa1cc42fd88950aaa3fc45098a811f6d22563fe88951ede1ff444a88e68e630fac44587fd06023a4441888950aaa17145bc89db1212324c19680bd1fdd0d7601088d113d2324c1ae8b1b15822c641bf87e50da6218c58b45298aae139a27ec69713b21c621aec8d113d224243fe8301076a0d742fb85fb09fa2b2459b8b0d1e1640241be900489fb23444f48c9309fa28fc56544fd91a227a41ae85fb0bee242418083b509fa3f048028abe89fb234401085291a9d0d7646889eb136e27a448487fd0602008450c8c2115922cdc5148a97161a2d1c5fd8b2b1e1e2bbc4318b3106ba1b243ab828b07ce078c1708bb706621e7405e8723181e2c8a1aecab3152a29845138b3713d626dc4f3895f124627a46ac87fd16621b243ab84fd12c22cf41ae86550cba196c2e085c31646348c44f8f8510e2268c39883e502563c4c21283c289fb1f5435184b116a10d764f6898513ce257c4f487fd12c22cf42d384fd0cba196c095812906ba18da5fdcb47156627a46ae830117f62b241b88f3715dd2fee5ef8f371d292cf62e38b3c968f2c3454a8a27159227b44c289e712be27a46ac890911da205c3fe8301004203f41be8f1b10c62cc469f8b2b0d921d5c6a385c10be6204c5fd832f017e042c084825104aa18dc27e85590ae62d1a5fdc1db03ce2c8c25685810d2e036432980af17f61a8a69fcac913d20df454b80fd008e35741808bdf1a7e3a5606d8f0715dd34fe5148bdf097e2d8c0cc80f70c5215042a78ebb1d061b644c58e951a71308650c88d113d2324c6108acb06fe1f9435f86d10d962c947978b2c984323444f48c931432165469f87fd0042)) (q (ReplayFast.packedGroup 6 0x170c44d8055116a2554062800d0aea16b429984e686bb367c2e9850b1ead09262e08f85167504262ca8b1c804700841ae8869004600841ae885f16362b0458b8109049217dc44a837d06e23e2c555489584920fac3fe830114d6320c589887316f227546278c1f1f2620bc5738f4f1b2121ce18085c10b3e15fc1e180bd1fad09261f58a85142e29443fe8301106227a44f38909189e248c5bc880b05220f0c1e0871d0e4a1c7c0a88fd31136227c02a8b131a4604ac2d088b511f6255433187db038a09c443880730cb62c5436b869303b62f6c1be90008373227c47d83eb06020922084c02106ba008c42f842115ce0e5c58b8b1b158206e408442478e4a1e6a0dcc5f703723ea455541b986fa29ac0dc410986ba0084011885f08422b9c1cb8b1716360fac3fe810913ce313c405871f0373399c58941098ffa20b43ab8a01162902de38f880b13b6205c48482471ead013e643882f03ba060415f88768047013c084835d0042008c05b8869158d02de3fe8fe7147a280c5388301112a20c4643882f0bee18043af87570b1216344538ac5098a036c47186690fbe02dc4b681b9062a088455d835910e6313c4894895940629c41f5830113d2279c4848c4f12462de471d880b07860f0414885c10b9a1c7c44d8881113e237446388fb112a04bc00580a103da0cc244ac06f04e215fc0de8fae80470d74027810907d61ff4010842115760e5c4348ac711aa2a84011889491ab013c1ae802110d2108455d8397021203f446a85f70bf62cf455f48d5958e108455d839707d61ff444ac89516f2275460f882d0eae28045624895958e108455d8423084a106c51e8a0314e220043fe83b50b8217342e785c5157e22544f389eb189e26dc40587270e3e3bdc75b889f15861d74481866305c61f7c3d18317062a39ac35f8f26912b2b1c502882d0eaa1d5c56286690fbe0c5c18a889514cd23366668b788c6b3334196424997b63eb446b42479b0a0cc2027c35d02120fac40087fd0602008443482470bee17ec0278b0b0492269c55487ef112e39ec57280bd08420dc4803832c849317ec5408a4d142617fc30087fd06020df47de8fbb084220ac4e98fb515ca276c4ee8397121226dc7228c131e361c94789404f8c0217ec43483eb0ffa0c0412488cd0c6a013c1b88fbf1ede276c4ea89091aba24841968353078602840708c5902f9013e2ff86010bf617dc1f587fd0602405c807862d16f2276c4ea89091242307c1e183c1105e1d7c03a889d11f6231c46a812f009e053413881dd0661235600580a111aa09c231ac5fb0bee1ff41808a2315222ac431a889706e23f146278f92919b17fc30085f70fc2108480b900f1199298e17087270f3928560128027066123362118ce48c6b3ffc55842498c0217ec43483eb0ffa0c041be8fbd049218d47df89db13aa2424490832d17b63c6c1e183c1017e077409788c717ba307c417875f04e118d61be8a6b0ffa0c047de83eb084223343168b7913b627744ea8909136e24845ff832d17b63c6c0ee86351056108c30085fb0ffa3adc60680911c8a1e8a466c4210ffa0c041be8fbd01fa17ec2fb83eb072e34b45228a7914f63a942e085dd0bc22de403189db13aa0a2c4848921065a2f6c0ee8c0c84931ff4180837d1f7a03f42fd85f714ba288c5488fbb0b1216342108aed072e298a123c10906ba1ff40108247049223344d38a1513ce313c7338d08942b00841ae8109048e09243fe83b510623a4420d9023119a1ff4416875d1062108c2128e9106ba042412380210492269c3f089d313be261450a8ce50126023c31b4a1588360ed42e28a1515523cd457249d38ffa0ed45bc8e3b13a617342e2872714262a0477b49a78ffa3de41d784211fce2aa2466c02106ba0424123824910d21ff41da8a2515622c2c1d78fe70836108479a8aec849321a41f5830106fa233453589a71a9e0df43fe83011f7a092441849f58b8a2de24d3c3eb06021f9c1cb8d4f0ffa3a445728ae90cc617145bc89db12122f6c0ed8c9e919b1ff4180837d1f7a2c2c2e28fe716f210844ea8aed183e0e5c124cc211059091e1ae802110d204241f587fd119a27d44f489e713d624246278923136e2de471d880b0b82173474a871f1dbe091c7b58a54848f1ff41f5880b0e4e1c745bc85cd0b8238ec18089a71e2e0f042bf80bd066209241238f070eae3a4a783c5c10afe02f419881dd004e39dc749c6330f4539de13787550ebe09c447d889f1ef62a324d3c7fd07d6202c3938b790b82269c71d83010836109421084231cee15fc75b80bd065a0cc412482470f461d743ab8e929d6f024c75b4edf8ffa0dbc7bc84211e2d3a561808a23152215fc05e88d50662373e44f81e71477268c39649f590d21ff41da88311d2220b420d8f79147627d451a8a3914ba29143ab8c3d14b128ee3fe8e911ef220c420d882d10d21f841da8a3b0eba1d5c6e78d2d1d2a29b453c8c3d15193a56211842519cb228c6724e938fde34b41f58b791c76202c2e085cd0e4e1c7c73b8f310dae2ab432f8ae89cef282c32f89fe94771ff441687551062106c7488a2515da2ac444b8a3b0cbd37163ea8680919b04241f5830106fa23346a7c9e913ce242469fcc4f1fc1322605e8fdc919b0d74084802110d21ff441687551d220df469f8a6b0eae32245748aeb0cc6) (ReplayFast.packedGroup 6 0x20b43aa875719ff17a47718ce5143a3dfc4454ce5895a198436c8cff1e4e072435b4c9f9e022cca64bc6611ff927060da8d54912b008444a89c0809f0f0c02783c0990717a47b54bfb96c62ca244ac7fd10ca2cdc5998a31138a272c4e18c1f016e20bc3ab8c13165902de2fb842115e22fec6558f4b177a2644369837f153628ac5168a9914ca0c046948c13165a320c7da8ef709f602dc59284ad112a38440314c838c0614d458789bb18b32c94610c5d51ed5304e2fb8b6293831ff44e08c13106127064e08c1393d2324c4328a31966e2ccc1bf8a5293831ff4416875508461084212841b060221945328a99166e2ccc578837f0da61d5c3ae87e5165a3ed445389c5139619a444988e3195631a40798ab5008606d41ca8f1905ba11c41f2888b065a2c9405e86d902361adc35a80e9046a12e44d540f399562644369837f14562a645328301182602dc7fe8b24816f079c390832f0cfe02fc7cc40218042270443489c1016e2b8455c8adb01e617dc5184b6f8ebe0b7c5b74b9f94122cf469185cd0e4a202259ec5cf07de2032518c7fd0b12163425884bf097612dc56c86c90eae28c441789e91ab226ec3548ad7042e3e6c7334a3188361084567839701f203dc7d3898710ff0c5480640f390fe02dc56d89c115c22b540798ab894130fb44e9c727101503ce3fe80f3106227a44f588171aba35644db8b9f146230845678b3d15b2085c6068a0913a52cf61838a0106de2cf2610ca3101e61ff441889e91aba2e7c4f589b71ab2205c1cb8a0115b2274c606ccc50e3e35cc5eb4a318ffa03cc41889e91aba1afc36486cf15b22b5c3308a31141208345f54b9f8eaa1d5c56c86690dc61adc1068a0114130dbc1cb8f5081e71ff453a8a41140e106c2128421159e0e5c51880f3105a279c4f58c4f136e298c50485cf1e261c7c4e94a099cce2df2079ca7714121d543ab8ad90cd21b8c35b86b5046a08dc25c84bd01e600fa518c6cf13a7399c56b49c190fe200405b8ae1004221bc4e08a310bee2b743fe8ab9076a30344e989c316e6307c4178c21159e3b247628217173d30863aa85890b1a12dc25d80f701f2261c7d3823105e210dc14182da981b2ae43658b9f96c62b62518c9c10ffa0ed441889e919262e7c4e9cadd13a62ae24e0cadd15aa2ae41da841b08422b3c60685f70bf62b4c4e08c2113962ef45188ff4987b0a6c40549c194ee2ae435f86cb15b212fc4e08d370b2603dc4c34c0d88422b3c20d87fd15720ed45cf8c211386307c606882c98432b7461087e4981b1084567841b15ba0ed46068c2186de0e0c7c38aa2981b10845678423084a106c3c68add14ea290456a87e5139631a42ca8aa3072a30343b088a3111e23f40218c2104a6094414982e498432a8c567820d01e20daa606caa308422b3c3c68a7514822b6460686df0eaa29dc50485270cd21adc74d8235046e12e452f8b8f062e35e2606c423084a34625eec9af0ec92e7e56e8ab9173e1ea47e34b9f95722b743658ad90da22b5c33086bf197d21fe05b802115be217c43f4b6f9b7a20ba59ecc8f06a521fe05b887f15bd28c62fb8a7714120ed420d842110562b3c1ca80f1187a164c1b58ad90962325a467c65d04221a9243fc0b715ba2ae44678ad70da20ed443f89d393a61f9243fc0b70042218c56d8ad515c2270c60f887f154628c42fb85fb15a62d8c8108ad91e922b3a518caa315c21ff41da8ffa90ff02dc43f8adc83cb25045c181e51bc9233e05b8add15720ed446789d386de3b241c18ff6919f02dc5708ab900422b743fe8ad51ed6177c4098ad31f8e17ec3f289c3183e218c4168adb0eae092456c487f8b2a2b52124c6d91fe502de01083b50602008c56682491d120fac4678b3910d22cd443f8b2703ce1b3c05b487f959a233c59c887f06de399a43fcacd119e2ce443f8b2714d621a459a487f934e30cc4f0887e934f0fac1808fce91af261431b48cf86fe3f42124c02300422cec42f824890fb177c2bd45d38ab214343cd424980462cec01088630492174c2fb802316722b341bf8b350da61f944e18b730602235c55b88971ba62bca2e9c02316722b341bf8b350da61f944e28cab13222cec5348a2f0602235c4d38b2703ce222c19783e9017a233c76d8b110ba6350c09586570cb221f24d3c023156e2b341bf8b350da61f944e28cab14620c040108f6b102612b42c080bd01920cbc0ed86970cca199c74b48f9817a160a124c02316722cd412485f7159a0dfc36987e513862dcc18088d7156e225c5798b63165e085c6e8835491af008c0848b3891ab195459748cf8bbe2e7c5b74895895a36d47b343bb83b62eea1aec1e7141a0cba124c023159a0dfc36987e5138a32ac180824911163f6c19642498836008c566837f0da61f944e28cab1e9627344c289cb177a257c59d8a9d14d228bc58e830107d20eec1dc8109156e09242e98b27095a0d7458885a70aea15cc2c080bd11f20cbc57981dd083a107c43c88cf1eb9174e65581e7065e02f46998f4516210d762ef8f6a8493008c1f483e5159a0dfc36987e5138a32ac7a589cb136e264459d8a9d145e2c742e082491f0a208c593871d03ce3d7c5b7867f1136195c4a1849c8493008c08483b907760fa41f28acd06fe1b4c3f289c519563d2c4af8991153a28bc58e830104922c9c0f3832f06ba))))) (q (q (q (ReplayFast.packedGroup 6 0x165a244c4e5091114ee43b8ae485bf10840dc8793134617dc1f587fd0c562de44058a090b821c944ba814b05bd139643588e8891321ac6eb42df8afe16342c480af0fe20362027c0c112ee249c5488a5d07d61ff4180862b05be276c4ea89091242307c5ed8f1b009d0b7e5488a2303830fac3fe8b7910e63012060c3eb0ffa0c0439680c1106227a44f389eb1212313c49189b7142a2de44058a0907820f0c392871f02a212240e082de89131ff4032806700d206e4544886b1e1e2fcc79842df92120c041f58bdb03ba054450a862b113e2e0c47d895b04e201cc3af82df189a1afc085c55b0f45030639684890ffa275460f882d0eba27744db810b06fa108c21283eb03821b3c38f84e50182024c04887a48183276c40b86cf03ce19fc32b87d51eae24241808331142a275449e892116b6030445989511d96357c2858e9e89cb21ac34e40c1902e1b3c0f3867f0cae3d5c4848301066228545ad89411f3203045bd80530939138e32d87da89131ff41f5880b0e3e042c0e0c37d0ffa21ac799410b8846108421283eb0ffa0c043c989a30372042c4ed89d51212248449e8c1f17b60cb478d882d03ba1d745ad88f504e20f140a680a117063dcc43a85c91a0e138a0dcc87714f1042e3fe83eb10161c945bc8a090842268c3c984230602070477b88811136227c3ae88b711c623ec41689e913ce27ac476890912462f6c19681b903ba3b3c43c80c50ae613943ed84890cb614ec11187970f32042c12949a390ee282a3c9c877148907062118421084a1ff41808f1102a2242c4828c691242307c1e2882d0eae1d743c9878f038209c447d88f71ba601d20e0c1dd03820932396c3eb0ffa0c045118a9112ee20c44f489e7189e248c5bc880b05220f0c396892786e2249a396c1510a1e227c4d1890914961cb24bbc421124f2bb443bc86b17f9217605b802110ba2dbc4bb85f710ee0df41b88ab3112e2bba43bc9a716de25dc54a8a61144e0fac3fe830117f6180c302859f13b627544848921183e2f6c78d83c1137e077443b459f8c0a180c1f587fd06022de4504859f0b92172c1e18b83124e2d6c4f789be97f72dbc4bb83eb06022c345fd89db12120cb405e8db497f72dbc4bb8a95144e1ff43158c04934f2dbc4bb85f708422bbc4d3837d112e2aca5f3c71f0f35269e5b78977152a298451387fd076a39d44d38c3313c22de45048c21161a180c6e8497591023bdc4ba86030ba125de1f587fd06020dfc3698a53138a272c4e18c4f1956248c4db8c1f16f2202c5048a15065626fc788871d0e4a07744bb83c1105e1d5c73b49779e220c041f58a150ffa20ac5128d23037223cc2cf897696df2cc41bf85f716de30cc4e787e50d962fea5b7c37f06020fac19680bd1116319c5904a3f8a1e28ee44f8a3a90bb02dc1f587fd06020084315885d189220c44f489e71212324c627892316f2202c50483c107861c74392871f16de0dfc1be837116462acc5778663036a28fc05e833103b62f9a5b7c15106020fac50a87fd076a2f6c52981db03ba2a5473a8b831a46198c4ad88f30d2609c435f80730ab62dba624c41b084231241b7837f06fa28a45778ab301e20d9c1b58315062e163c25b803e98930fac1808c49065a02f47228e6b13cd391618083eb18920cb405e87fd105a391454a8a53138a39ae6278fde9c8b1d5c3aa83b51c8a39d464b8b2a9c8b1d743ab8f1b06022ffc211842107d61ff43698a53138a272c6278c6916f2202c78887250f26226c77b8dd391c600cc78c4dd18b92172c77b4dbd93aa24f42d24d9f924e2782624c3eb0ffa0c041da89051866248460f89e1139e20c44168b791016282452987550eba1c743928a2714c22a5473a86631dee05446244d918da6294c60882529abf04ac09380c490bb21745984a3f872a3ba242ec37f07d6222c59083011f9e0dfc3fe89051866307c4e7882d0fca1d543658ce5165102de01080b7147e2b2c42e8d90947f02dc0108d9f10d603cc5998d5f164a079c51f47f190d606d41d7864f099e1fc251fc86b0bee1ff41808bfd189a1fb4578836f084228fc803832e947f02f451f85889b6b17542bf4d5f8ffa2ff45f98af1165a10841b88d5e9b3f02dc01080f310d61ff45fe8af11e1e3d02079c86b01e502de05b8acb004221946c8ca0514e6342676c85ef1a11361630a8611171d327e019803714aa316e0f38250944b024c04887a2937f1ff421188e78ebe20ba3a7c74f18b522567c481e7151104660da839508e903ce018802d1dc100c60798c9e805b00b401885e90b0903ce04b809b0232194205bc895004203cc2fb89bf016e28a454b8d85166d02de2fb87fd00420dfc52989c51396270c60f8a25016e239c4174a25944a00826c2cd0b1a133b6471b84111b31327e04b809b0c9d28961bf8a2511160f94518c5e9103d28966418a1c911f228c4478042937f17dc5988b33152628941bf8d0b146227143f286d1137e2c82518c9911461095612a8251056e0b92518c5e9190615ec5b18b210932229459440f3912a1ff40108c9f1a12299454c8b3714620dfc36989c51396270c6348c1f10623a44416841b084a108c57887550eae1d744538b5b165a224c471866901e62ad402181b5072a3e5c78c4d09804234247794d738bb218243254d4f8ab601544ae4d098ffa0dfc52989c3183e) (q (ReplayFast.packedGroup 6 0x34142c4490596e623641a983510cb6037406f8b609117214c474487390b238f242ec19101f5208629a87f1830e2d6a3ccc35305820d523cbc0bf060a0cb22cfc57f0b0205c463644898de60ee602284dc851b1f7474e41c58da21f9205bc5c10bee191a016c015002e00f2015c04f00420ed40168801016e21b41f58421083600ac1468119038a2bba146c02b009e00841da802d100202dc43683eb0842106c57481c5838a167c1dc41c58f2e00ae0278021076a00b440080b710da108420d848900562bbc2cf8ab280570dfc016804f004221b401883eb06020a344ed890917b60cb40ed80bd0dd60714256802b0b0a1a642f5834c8f27180c66c4489809e0084436803109110a36010804f10da00c42b783eb0ffa2de440585c10e3a19440da804705190ee65598aad02330dfc44540b7809e0084436802d07d6108420d80b70f2e0ee43c9888b02311e5e010804f10da00c401680fd008e15bc3cb87990b82276c5bc479986fa24246498a4b16461f9435f86cb09be12fc58f47978ade0df443683eb0ffa191c2fb8797121624146198b95183e27844e7882d10161d5438e87c30d7e1b7c3f28d4716551e5e1be878e816f013c010841b016d0466577811915651e4e1b7837f08ea06d4559478f86020fac63c40b78dd615bc4368031038a00ac02380b7036a1f3432882f70bd6179c03144658ace33ba16fc6cb0fc90a3643680310ade1bac26f86510f9a1f0c704854d035e0bc417b8015040502de4368031069a17ac146402d809e008405b802d10ce108479e402d85be17a401684648e5b12642bd446590ce00c4618856d0ca211943f6459f836a0e5423c82a9083205c42b786508a7715b432843b995d20464556428d90da0d340d9828c816f013c05b8a29152e314c59b43b7815e036205bc04f004202dc2fb837f076e222c2cb8b251ec60dfc18089c519563f3a1dbc37f0842106c18083e5076e0ee42cf81e70da21f944e289cb195631a41978f8905be14ec05f830119560cbc05e8db5161e180c7da8f991a85167e1f282df15362c94244853a816f013c05b859993f6022c6298a988a0327143f240b7809e008405b84210836013c01083b50a02165c5168af110da166455a81b5072a11e415484190bd6197a2ccc37f11162c9454d848981fa12222cbc861005a00c462945018842106c28082df0a772bc455a886d0231140607e837f11160b7c54d8b250913011c0e243e785ee1f220e2c56f17f102de1bf830107ca0edc1dc80b719261f9436586d107ce07143b58b2c838b17a40e243e785be2cb464b8b2487730dfc5158bff10c217a46198825139e1d143f286d114350ede53282df90c228c2146c4770f7619420e2c861104a1d1450e40b78ffa27a4416837f016e1f9436586d10eaa0a344308ee319ca287205bc7fd13d220b44b783b707720f9c1f48423084a1e3418089c5138632ac05b81c51f6a3bdc44189af0a021f542ba857310ea07744548f150ec907163fe89e9105a1d544b783b90ec214cc2d485c1141a0dfc180832f03ce0a341bf886119fd02de1f281c5016e271465583e506fe0c0419781e705be21844128ef90e8a2c1a16fcc59161d071605e81c4851b2cb46728b24838b02dc6da8b0f10c2207a060c735104102de2f485d5161d013e01080b700022b1c02780c081c72f0419640c1947a280c53883eb0ffa0c0431580c11592071407189e7137e20bc64387550eae2b1414689db13aa242449083c10786060403a88fb1f662f6c1b7886b0fd90a3633483eb0ffa202c38e871f15861b5c52741c5940629c41f587fd060220c44f489e71212313c4918b79101628241e083c302a21c9438f8fd31102227c2d088b711be1f6c0e281ed17b60cc40868d5e818328f45018a7107d61ff4180862b018220c44df8c870bee038c4e2848913b62754484892107820f0c0c088a711ba0a3416f8ec8851b2d2c19581bd051a07b2244ca3d140629c41f587fd1016167c38f8abf18422b0a060c3eb060227a44f38909189e248c5bc880b14120f041e187250e3e0544440889f1fa622dc46f85a10fb607140f6832b06620e046af404f88422aec43b8ac9009e17dc2108abb158e030416fc381112e2a820e0c6cd158503061f58301018228f45018a7107d61ff43158b7910162824392871f12ea2b0c2e58c21157d06fe3048896837306fc0f6404f95922b1c02783810846109451e8a710ffa18ac0dc89d5183e20b43ae888312d216620dccac9158e013c1c08aa106de108455d841b140a337a027c3eb0602013c060c9db1212324c19587e5169e2d2c0ed86bf158a3ee4561404f947a280c53883eb0ffa0c045bc880b14121c7438f8ac30cc6013c41689e91212324c19587e503b63fa2027c7250eba1e3c77b87e517823c42000c0b700422174060804f037200041be83710911038e1f587fd0602313c4918b79101628242cf83c30e4a05447e940018002070407140018fc20c0400083471345070653587fd15120704546886b17e5070636487571b462892071c3eb0ffa0c0431580e30382276c4ea89091aba248460f8bdb1e360f041e189bf03ba060413888fb00ea00d41a9879281c71ff43018c8701c630120dcc1b908420df424441b98182108c2108425009e1f841f583010c561e4c0dc82df13b6242419680bd1b6a14ec30188a312ce) (ReplayFast.packedGroup 6 0x1f741c983669ae3256c2ae4d4980f201dc03d861d0c2625942e28a869a431c7c690867c811719a43318a8b1a922a4c0458a8f10a62a7c317885f15353526434808a942b050c2de408b8cc61fb41b787e90d7e0f3c03c807700f62a2c0458a9b103e206c1f2871d07463e9c2bf8a15017a265c37d8c331a9229ca045c08b153e32845498a8b0c5e35c2045c7e901161bd45494887813602644434d21972a2774404408b8cc61fb46d58a8b01163ffc54d87ed06de1fa46c08a6b0d5629fa51ac7d306551aae04c80971a41022e7ff8a9b0fda1fa451a808b00f201dc02c805700f6114441f86ab0cc62a3c545871f07463e9c20c8bf7075a0ed453d8a4f14e5114622887ec9fff0f3c40f87ed10361bfc228883e9ffb0dc44e44ffb88f210d420c4ff781aa15fa7f9c6810fae0cba7f8c86510da2a6c3178a929fdf1cf425287130a9a125a7f6c42f1fd605845b44feb87160cfa7f4c2f90f893f862098b6c9bf710146fd4f1586d23c541b34fdf850e1c627e8c341067a05b47e84fdb861a0cf47ebc4010806018a7e8c2b100c52e6e3388701055e2e6c6f34fcf86320c6c4dc48e78572239a7e6c809101a1c941f78d2292af255c4f64fc78cce1a5a7e2c52302e2018a541c57315053b362d685a502fe05447664fc18ade191a7dfc6e11f7b08b435b4fbb89721aea7dcc43f10813ede53d80150026005c4dc4fb5861e0c4474b4fb1862219a41878a5f06160c341468517091a124435a86bd0472253c37087529f5f15bc43686509a5b00a4013868297f72fec2dc44179a5a105a6c2cd2d1b0900b6696802c8e9f34b43a74bf39a5a2fca71bcd2d1c6d3b866968ee0934734b44d1459f9a5a167a506cd2d141937366968dcc9f3b34b47ce465f9a5a197a692cd2d1a492e3e6968b8e9d5734b47554ed99a5a3b62751cd2d1d453ae66968eb880ff34b403f4ea19a5a3a8203ecd2d00f900f6696803c94cf34b453340819a5a020201fcd2d007d0106696804094bf34b452f44939a5a124a653cd2d194d2ede6968bb6869b34b41a64d999a5a36626f3cd2d1bcd39066968e4099a334b46684c539a5a314a618cd2d186133f66968cfc973b34b45ce4bd39a5a2f4a031cd2d00c52e4e6968b9296db34b45b64ba19a5a2e827bfcf7f06593eb60b8816507bd293e1b88a4e9f53313c4b088091c76120c2e68e189f43144c27c4d478546351a7cdc16302893e5e15082889ef334b47bc4f8b881e05ac40f4f8782ce11da7c0c16b036d3dee0b281469b4f0dd417f8da70fc91fc629687f09ef31d543ab8a5f12e53dce19f8343074e081274bcd2d1d2d3dbe33486bc9a1334b46844f63842a3e0c3524d0990ca3422731c393085e398a7b0c1e106060cba7aec39306d53d4607c83668fd70e6c3f54be18dee2f82466c8cd17b53d3e334878119fd3d1640587cf0cfd3d0e3d5864c9e83187c2c64f3d8c0a20c279cc0f906d93cd61f980c306653cce317801e9e5f10ec43947bf88ea11c43df886e9e4b16dc78dc54f0e2505ee0bc817b10613b8e11d82d71dc53c661ca8f1781e231d278ac2d504753c3e1ca81b508e13c36106836c9e1706bc3244f07887620fa480c8e312013c0620283428d7319a435c4ef991ba07b2774c5350d453b8e16787149dbf238c1104ecf850a111c1f148c583c62312765c831190e25f2752c28507c51fce43486f50fe53a7e31a880a9d3b14cc2d64e9b88520d4c0c288309d2b1ca47ab850b10113a4e050812c93a70fc44e94e7b8852037c1a94d5190c6354273bc5fb0ff620c42d3841b02460f72518c865146139d61fb88811259360e3fe8421060e307c5b98e911b060d4a722c34108a20d0a718c881125a0fd25cfc7f9173d31be10b837918de294a6ebc3f907b5374e16682fa9b471ff42128e309abf1d742ff882c9a8f0f341444d3b845610dc1b54d05884e38d44174cff850a1c52677c1b508f133b636881e719cb34ec3f24cdf833606541ef4c6d8cae19644384c599a22163a485c6131215312635a86bb0f0208e2606c86b19592d1e26e8b4709c127e621a89f8980b23644ea4bfb8a8e16f25fcc785107d2fce39f873d00c52f0606a833e882f105420b8062970f04ec2de4b7b8e661f0a5b7c3dd05460f8a527c2ff0d8219546be8217131e2f645b986a506aa0d440c18936945b1e6c60c87e4945306243244a1d83fe1a4a50ac6530e5a19f2506c7df01660c640204a05932226ca0f2c55b03ca256a4fdc817121227be33f89d78fae0caa4d7c44507b5269e27f849c934707fc39f873d067a0d040b6806292ef1fe45c38af6924f19a4676489987e21cac405462f8fea1c7c32a86c10eae25dc41689270d46275c44c899b1ab200a42858991189e26d45eb880b144a1e6c0ad829900aa3184317895d0ab5249e3ab87f512ee20b436086550e3e14d449389b51366205c627867d101211fc2aa850b128212724ccc39106c9208601c8820924f1fd43ab8977105a14d401c882f124e061c36086550e3e28943cd88a3110625644a689990cfa2e544ee88090a0e18bc2ad49998a6a11fc25a49778eae1b0432a87f50e3e27a44f389eb102e356462789b717ae19f466a8cc5181a20244058a250f3a0a6428582b702b626f24bac8ff05c520865c1882092d3313c33e8809093217042bd49278eae1b0438f82c1057233144cc879c9217))) (q (q (ReplayFast.packedGroup 6 0x282204ac7f90129274636289d09a931ddc7df47f181261fc23c9c7fb0f25351e3368ea69a771ff47484d358ffa377268ec6711fbd33c61c98d3a934f12044d349af862626ba65dc2cf1f2932d60ea8d469873072c7cb485d816a2172613c4dd0a7e13825fbc031002a004c00b8972979733c45c7c0310026005c00a8a5e953f00c465d4a9b802a2e3a545c3ff103d0f3e1c5843b06c900c61e780311ed62a2a54bc4211d892a4e18c87de94ff217c40d4a7b90a632b253bc0bf065d162e473858a94e70c4c222836494df0c2c078838f06d1221e07883951dad125600c80d8874f006c0a2435d93b21c5204dc7f907d63a7a04cc6f100f5025e2ff8cd8812b0fac405407b87621fba03bc20d1871015e4348f088063221c1ae8a9f00ae00c45378077108e23a203cc37103ce3d5c613891480ef015c1ae8a9f10a6015c0188a6f06ba2a7c1d783a680b7072c102405786ba2a7c02d884d00ad016665a84d880af02540188a6f00f201dc03d8a9b01361c7c4438fa700ae0dbc1d5839514e629ec0f382ff00b227141e7899119563d5c24a832e80af01ec03c8077110e3e9c04d8a9b0e3e2a5c1ae8a9f0132025c02b843508e20f9402c89c51386313c6558b73101620443e985c1006229bc32f8a7b1b8e29da02cc07b00f201dc4438fa701362a5c6e38b4a80af01ec03c8077110e3e9c04d8a9b0e3e2a5c1ae8a9f0132025c02c805714fe10643fc83eb08e2202c21d89db14f6324c6fa48878062221c5374a8f81e2333a04dc09b15252a1e143871481370d7454f885700b5025654b86bf0d861b345478a93097e249a02dca97012a1afc366805a812b2a5c0188a6f012a026c443c3cf1fed125624c88f881370d7454f807b00f201dc7d38d1d153600c453783a7075629cc04d8500874f026404b805900ae3fec23d409b9956313c4c8888706ba2a7c0f38a4b074e3d1204aca9700f601e403b80951f4e026c53981e7079e00c4537881f07ca369c6ab8a7a81370d7454f807b00f201dc04a8fa71a3a0f3c0188a6f01360e6453d82ff0fca2714655857f06ba2a7c03d807900ee3e9c68e83cf017a3dfa04dc35d153e01ec03c8077012a3e9c68e83cf013612541ae8bcb153d27be1138364892b02f403d807900ee3e9c53d82ff0fca27146558f7e813700c47be409586ba2a7c1e7809a8117264465589ee80b7125454940319a6a016c54d888706ba2a7c0188a87012a2e542ca8a97079e27742bd87e90afe1fb426585890b1e352430e8da51012022c665488786ba2a7c38f88871525293e38f8a4e80b700c45438595152e0d7454f8d35079e206c40f8d7507ca1c7402d8a8f00f201dc03d840f07fe2fdc7d38d0f13922e8c5394d3586ba2a7c0188a870b2a214c54b409580b62a3c32a835d153e00c454380951526405c778884f1a693bc61ae8a9f110e3bc424a5017812a2a4c1ae8a9f00f201dc03d8857092a405c7d381e70df229ca80bc35d153e0254549885700622a1c6568d34a00b1db468fc8570d5710d441f449586ba125454f409580b62a3c360809515361c7c32a867d079e1cb21d3ca7f07ca1aaa12cc3a70fd9025602d8a8f0d820d7454f83cf1a3e2a5c423881b01361c7402d8a8f00f201dc03d8fa71afa2f5c53981db0fda096404c80950df6099a12cc2590fd135d642388b881372134646408985fe0d5202dc05b1a3e2a5a02dc673079e0d7454f80890136025403c805900b61b8c6ba87e909c2137c423849f0ea61df438a86b71f2a28342bf4d9786162e9a6bac84f1ae9362e32c81bb0cfd35a621d8d0c9a6b165454b4d1f80621654543435d9ad22a5c0188a8706ba362a5e8c7631cd20b046e4435d9a3e270c5b989c5195601ec03c807717a23e9c6b48a97012e02541e78d551b8e29ec17f8a7707560d745394a778132025c04a811f0242036c53b8d9706a5347e03d807900ee2f447d38d69152e00c4543859514de347c6e387e49a3f2f446b48a970ce6016435f86d114e60eac68f8d3497a335a454b8031150e025c04a859517a13ffe00d80d89ad30f3c6b48a8f19422a4c3178a9b10be2ff43f4857f0af61fb46d284cb0b1d32864348ca09fe332544174d1f9a3e08226e4c6550d49266618589989b83076c19e4d77839208126a9c7351045347e04c809504da07241354b5d84da09ac0e482088b171d7c3d14031a00a2a6c018858b152e21444338dc1153e2a4c545862f1ad22a3a2c5c58b0062025480b8a9f1ed62a2c6a98d7714f63fc44e08a8f14de2d7468f4d53806237242c580970136192480b807b153e3ffc7b58a8b200a2a6c3fa85f7012a016402d878d0c5e2d2c3a98a8f138612fc60f8e83105a13e46a950278e3a2e2253bc0bd065a035453b50238b9617245c14c81894e3202810c289203f1e2c38a458b8baa162a76bc3671dae0daa80bc09b012e0f3c30986489aeb026c04c87731ae940463af84271cd1403e1c98de2a01b1d8c73450098e3a1c4a803c52d0a721e6a802c8650061400627b85b6969b1b6c5a64fff8136025c304864881170c4c3ef8089879e3ffc247857f0ce20224057858f0cc62a2c03d807900ee0f3c2bf8fff091e19c404480cf1f4e194c0458a970cd22a3c3618499019229bc1c087e5138a264434081e714e601641048099012a12c42658d8f041a099a7ffc3cf0af536ae0a183e09b03) (ReplayFast.packedGroup 6 0x43dc866844b089a4392866d0f7062e2114359905aa11f423c42290cd1bb644542c9508f8896113441b823521ca423c040866b22320d8c35e508f805a423a895c841107a11348668bcd0b2144a61f580951b3e0f0a893c31500f9404e2ca9012a24b03c41ca836aa247160470880d8a24303c444b83991d7a08ac1b5511f8dce12e45b3511d8c7215ea88dc2ed04c5446600b84c12195445e14181d8a22b131402050cd81f24332889cf3906da416c86690d7221e00f279cc44d1e7143fe87c90fe969b19845a6511181f210e41b650f1898e10e421b90f0a21f131435e510d885e0f72885cc31104944265ef910781ee435a882cf31201d440e07c90eea2032d8c2a08e82a1ff066c2a782d921fb004c00b8988a1f7066487750f98a9e066c16c8014a1ef03dc2c950f587de26f2879c439153e0c2c1c584371fce0da2878c01521c943be3c0877f1fcd43b646e889aa1d7189c07c86b30b2543a627b9068a1cf0c2c1c68de2a1cb13142638013008108d611a866d002a1e1c72d50e386160e3485e508fa11e2e3c3568592a1c31b4c56250df8f06211286ec30b071a3e5286dc06321b312bc2bd50d78cda19ac01e50d5989e3812869c2a705f5434637386b8a19f41e42bf50cd8f0e1e247f350cb9d7a164a864c44510894176307905ca18f0c441878988a18b0b2417d50c3872a31d2860cd45107e1de47f350bf81a20cfa85ec22f06d135e61858a6f01e23c746bc8cdd153d42ee206840b00c542e60698062a16f16e42db813b09de018a85ac9e5197542ce2038bd4a1631bec1cd87ee98971bd462550af8da628b2856c1f30d2942ae2f58e40a153144c38c50a783e20cf2811c81f10361d2c20b4fcd90be3b826e8c7ff138a270c6278c1f137e408c6e8875d0c0620b26e8c42514121ffc6e888a31f99408e4e18c1f137e27146278a090ffe20c4643860511462d6c8118fcca14b0a0c00a50a3909a3b823dec6490f7a192a850c3e10326051a84fc3fd07f6018a5e5c6d917954276204840700c5426e14381d8a13310bc1b24d19905e321c68c509796da208a84ac76f0ee2004a60ac59d199630527f0cfe115861b2c58f4fe18d861b44562403180623f827e2c0311f893f6e0188fda9a1300c468444178062105a6c2c0311b0900b6018802c8e9f00c43a74bf380622fca71bc0311c6d3b860188ee0921700c448549a38062268a2cfc0310b3d37360188dcc9f3b00c47ce4eab80623aaa76cc0311db13a8e0188ea29d7300c475c4ea180623a8200ac0310029004e0188012802f00c400b4ebd80623af25dbc031176d0d36018834c9b3300c46cc4de78062379a720c0311c8133460188cd098a700c46294c31806230c267ec03119f92e760188b9c97a700c45e940478062011a5e6c0311799018e0188062972700c45c94b6d80622db25d0c0311741424e14e8e309ef70f841ed81931ef5424636181e917ae0a74195508f80622a6c0098017002a010435c508d8caa1b0c33e4d4d87323532845c0310bc217740315089855a0822843c3991e393f2601880171f91421641f8e9f06d93f4601881ff143a1a542908fd0a1071f5c1aa508195ce085c58a4fd780623f5a83fc2b1055e0d1273ec0d1074239f27a1c7a91e853cc601883690d763cc435b4deb9bd61e6a83ec1651ff141ee05780fa9c87066c72150798062179c2f58062a0ef20cc83acd5b1b9141ce2ee85bca0e341bc59d87f7162141be3fa87fb161d41b659987f5166933963668ce4a0d700c400980171d2d41a638c871305a60a22833c7130e2e19c41688288a0cb00c42f185e5082e38da692c03110be3492831c031095a3dac34886951c22148c15780629cbb0eb472e50618d221a642708667008a080a82fc545092213e282ec03109de018c2ed81350b712fae3738beaa0b703dc1b6505983e63aa282bc31b0632261a82ac78910893fe60c88ff8a0a70b641688714a0a304ec1f0504f8c22413625d85889d4f1be4753504b86f62b3a824c86d1fd1411e10b821b03d541160da864e9d2716ac2d281811d25410e37c87cca0830bdc23d503f80621f143e182f70ada36646188824a07b03d403e503b93ce2d9281cc421060e0d6281bc0e700f9366e3fa8d9aa06b008456850338c5e2b6a818c0310c7e06cc72087c89a1b08ac68640a9815204b2817c54b153d2e6e01884f709de04ec0a18063173601fa816cc1f127a20c441685a5058a14cc68c502b95a20c1c5674c05980a2022814cafd15f22af457d8a7d15c62924527502595f2079c55e4e6f9cde2aea80bc5bf0b6e05940a24ffb95fa1c7c57c4ff9816a05127f7c03110823cc441e4fe78062004c0164fdf8caa3f7a442c65511093f7e35186c50d822b1a7dfc53d0a2215c27cbc0ef0b193e5611583649eff112c5fc4f7d8c4a31c27a2c031002a005c00989aa9e63065c5e64ef1808a09b2753c04504d53a7e16b8a9a9d2303e42c64a9b80622a6a6fac0310c4e3af400a80131f6e00fc01e836c80570c7c015400184820002027c827009d008e18f802289d319bc2744d6f862e35ba6eec03102c2018a0f2c09303c900ae120802a8003209c0004dc78ffa3fe2637c6cb18dd013e18f804e85231fe41484da58ff23f9a011c827004513a62748fee99db0dfc6764d75811e4092640c48f1901355e50f8f30967b1fe459e4a098ff2)) (q (ReplayFast.packedGroup 6 0x7bc0e982b308ce098a893c317224d481638f8094a40733f437e84cb0cd239542c48bdf0c3e3f9c87787150d7a09e465d4b5796ae0252900c1fb067947fe3048588a3fb2ba43178aeca3db0bb4239512d86de3ab417684789f6f025456a4f8185460d0a67eccfd10f6126435f91e51f6e147c2bc908b0baa132c37c82f70dbe44b485d8f8123da1ebc23b8cfb031e16428f6d12d23e2267c03e831123d303d405d4f818a3e42ec84582f70baa21ec8f487af08ee11cc1d08f80a3d3147c8458579133e47a42d7915aa3d33b0c38b828d1872465a7dbd1e509321afc7db873109de1be436f91e90f621c3c8fd912d23da15fa8fdc1af1f5d47b606b80cf2176018c8bc807ca3d33edc39886df09de1be48f284990d7e47c42dc857f0c1e44b406b80cf23d144b60108aff15f22af48c88ad115f60dfc8f64fb78df23eda84ac3eb07893ede8f2887b0d7e47ec3aa8771212a1dbc74f912d002a43f44b6898b22e646342fb8a2106de0de41b58fb6a3f7132c2bf91df09ea47dc8fcc58f015f02bc74b51f78ce2429438a51f58ce209f438c51f3a3be15fa8f8c135027e47a68f48062a3df16f47fc858ea3db1f945e18fd8a3d7163c3ef80f70ce200f28efc5b723be16f28f4c99f00f9479e8bf8342a3cb132c8ea502b9a1e40aa8f1c36706ca00f41188fe6a3bf06548bf51bb8c36187c2c78d6f1fce21fc74b51a396021084578516b83ce2b7a43dd1a3237621ea716c3a3067d0f268ed83c890f745ac71686f52346132c84586e304fe10d48e9867123be1c5c16c91a90a9e21ec04051db861a476a716d1a31c5a46ee247848d0e32414c5aa83d70b7e066c8dd51e195d20dd456b51d784fe1c62716d16b23ae38b437c91a30dce422c1fd827f23a619c43ee8dab1d2d36765938b351b3a2cea8efc5af0b1138b68d18e2d0d0e4772716d1a3086610c471686fd16c62f7c30d8fe6a3bb1f7c72fc31b06323a5a716d16b2116468c72f868d07f60bdc7164e5fa2d6422c2bc91a30a3e132c2188433085e0fec17b91dd04fe397c8c251dda1160fec186919f22b20a841f085b110ba16428edc319040d47662c4861b231300548c451d7886a468a8eac61d0b11467e186919ea3a7414c13f87150e3213d43c551d1832e3f9a7cecb9d080e3e721e4c3d307920aca8e7caff16f22b728e6c37916ed472e3ef8e8f062201f28e4c0211605471e2ed8062a38b1d5435e51c382de05c41a151b5810a46d28e0c38d232544e685d9138a37f076403f504590b241128dec38f232546ee2a780169cbf09f400a86711cbd462e185918aa373065c0c9807d062e02ea8d1d16b0996456c0cd85af0c36468c7f3858ea36f42ec19f51b5810e113a8d7c85f11d1460617b918088b3193c22c87eca1533e142038409079642a403151a78082305a8cfcfd7068545ae8bd91a7235e467c8b5849f23423a5a8d9c0171d2d46c68ab8b34a35f469c8b591ada0022ed48d5c03d008216428d4c6f50dc61e2a730ce610025469e8bd918d233e45ac8bd9188a31b46342dc519fa2d60b645aa807f0996467a8becb2316722cdc8be8b2aa34b2ba41bd8aaca3470b647619066a343004c2a38a14a33f15fc057858ea33b2ce48c787e49aff0c446bf515f8616457a894c301225145c657f8b3922e22b228ccd1991601466e5808b3b23332b2c0008adea32f42ec1a1519595fe2b7418083c298033004507519386160d028c8d02515a1463e579837515c146368bf857ea3170e2c50851898c3641aa8c3c58d0b123f9c07b84c10081461610382b2a3070c2c679518190c61f228bfc0b122c545f63178b30a2f307d4159516ba2d645ec8bc8014a2f7066c0c985b8a2f319c482951778b2a2ada140c28103b145d62238449002945ce74487fd160145c60008adca2df3b243f2516d90da1f222ddc19b032616ea8b5c67109ea1c4c87c85b6a2cf459c8b4c0211601459e0108b0315f22bec3178afca2cb0c548af80d703ea018a8b1c16102893c6e2a38f1a97eb0c045fa407987d601e2840d081158145866188822a2bf42ec8aec38b0679456e2658588a2b30e845e05157953a29a45668b27165e2b845278af2a2ab19b43ef515385e60aca8a8c3ff1045453e17f8b769ef33de43ab866912e54536186900aa297141c7e94f55827605b41f04905920a23642138f54a2931c744044f339e6625c28a3c06309de3a82828cfd720a145160cb819107c5450e2f0857ea283017c0308418a27f21b4822513d8d86372460ecc1d0fc944ee20e841f16b544e60ff839f068943f600a90fc8a7721b429d51378a32147c3285135886e11e2899c2f90dc209aa898c4150e9a2072780c30d1e0144be8638342a25b1dbc3b88fe6a17f018c85d90bea257147c85d51198ade193a65fc6e70cd21df465f511383f60d1287bc0ef1fcd3bb633086db0d6d049e0938eeca1a312fc86850cd85aa08e2842c6272109423e07580baa10b189454d4bcb8cc22f2a41cc317062a3a5a249c6610db2418a11ac9c51396313c4db8e3b13a63c4a016d08f0c4e18940168839106a08d46fa87dd171d08d63138625046a08dc24987dd062a445435e4493846e0db488985871a8d08d618b8013046e416a016d08f0c4a189c01680f7062e004c2259084805b423c31286270efa20fc2258235005a124c5c7508fa19a423c89550cd8032) (ReplayFast.packedGroup 6 0x1e4701887b09321afc5e1868d1eb225c4265925b182e376450a85bd0e62262c4c3807f12e6007c04083d124c62d3c38b89c50f16264441a881b242d305e0898513213a3d6492291bf182d496e92c868d12e2132c43d807917863d6492d8dd91046285460b525ba4b21a344b884cb10f601e45e18f591e4a496c50a8a7f0e2620d44128c16a4b749643468971099621ec03c8bc31eb216d441183dd0636305a4b8c6f91c1a21ec03c8bc31eb21a3470186bf12e13d6668e85b51b5925c61f28f590fba376450a898b130e00fc01e896d12e20db40f38da7137137663ee85b51bb13d660898513213a3d643b6871504fe0ff40314e0d80f221ec7068dfd863237f292ac1431d2d38362658e0ca4a3215c41f4e0da3f215fa65ac1b31f5d1a365e192591c0601e443d86bf0d0e1a347928cb50dda38340898513213a1874922c1130b6a36b479285f7203e0f8c13f828500c605b482b92672341415e4c5898712e6007c4c489ab24c61d5c922501f86360f3403f901e9c1b3e14706861d1ef317dc53f85b507ba0c6c82b898b003e26244d5926324a932d63758cb49c1b0c641438e0d03b132d665a8f850d0e3c945e185f724b201e4701887b0d7e187453f85b51b5a3de265ac687178601e4701887b0d7e496c65a81130a2616d46d6909d1eb317dc7ac831b06260f344c5898913563b2438a87f524a13d6608985b507c609fc7ac80628227044c2de4cb58d0e3c9403c876d0c4646fc38a91f700fe32d463e525b8d0e2f0c92c8e0300f221ec35f84ab213a3c9430e8a7f0b6a496c6d6c3191b59499e0cc80baa37f188c18d81431d9e46825e1d25900f2380c43d8499176a16dc2dc90b724be13d40a0827f24ce132c93486f9237e0f6c18c9057131601fc4b9801f24c62f0a8dfc27f02822ed45e382ad23aa46fc3388f329787485c5e18b4ea4d3499c03c90b704fe496443d86fd07f60f6c4f991db0f620aca933c079216e09fc5da887b24ce0f6c18c91aaa4cf01e45e38c7ca4cb089c1b2825f03b1498e01e803f06de0dd41b589b8a4b301e443d8e551e9e496418c8287002a49860a083e2a4b319a403c92591d2d497e03c90b724bb101c411525b8bee3de67bc925986361f7a7bcc98b130e007c4c4896d13563de43fa925786fe288292acf7924890a062a5854f0d7908ce336828104660052927c27b03b1467e2fb8a20a2d745ac5654e0380f221ec186924f0a3e15e48458fd71c06467a929c30d07f24562928c7551441493e43d80790afe035c18684a91fae49365ea8062982f00f460b8f32a4932f445c2428185020052922c7f51441479668e808114ff1c4c8c6878a82270f4438c4079822629fc08986e302261bd403c924523ca044c37d91670952044c37d924523ca0e8c85d8a37249215e4845834503ea3cce03f808100fa3cca925c62f15f149262bf84cb1d1e47e203cc1130dc601e2915c23706c901e608986f5022649142ea91e509321afc26986fb245621ac43b8651036a49245938b0316762cd45668ae100f22bca915cdb5019e49142ea84a923ca48ac9148e8f00fe3cca924d02b249649248144a7f8bbe29fa925d02b16022cb45998acb15be2bc48d182170eae2d941b88d60a493013c56d8ad915722a8c56782170eae0ddc2108d6116c9491e3ab86a8a3272ae46b18ace9b4346347928da0a05340a456840798e3e01e20e7c30b0722464c3ef81cf1421491637781129bab16f43988dd4a4873ed43ef524190721f7a91fc09515b148f605e8342a4772bf40278ada816b02d401e52399b3a20b291bc04f16ca2b3a91ac0d30afd3c9627a8f24a46709e4175c2eb056548c685291be9ebb00f401f8f5c846308c4771522f85521062916c06301ae433a907c085241e187c2dc5203862a480a915d2290c1e483c2dc51ff899647fa7c6cf8d062a0c5c4b5804f130d48a627a860b0b6d46fe38a8e9f237e1e2a913c3c524430f0490ec17f025d0a5e3d182970f3535961e28d650785484e09a8062a12b1fe484a4113895a044a901c819062e0e4c5334e4982c639227c3c16d1f0d351e1838aee94bf2e3c6a38a5ea25b13bc8b040e381c61f92514c6090b6d044e08985df09524582089c1130baa44b430785b909a628a2896c1130c1244b28c6c71305a61c62896c113204317548c64ec386ea0e045524cfd95f22d945744113a2b6187c67e92030dce456c8f2917d10de044a6cec2e90eae2bb469d8afc85d32bec69d8aea82271b9c30d8f33099612a42fb84d510f6126435f81130afe178484585af0b6209e48fa8ec30e3201fc3aa86530fba02ec075912d0fca488c4e289911b39044e30d8f332442408402e921d05d209e438a82d7242602cc2c791f901b2044c912c1ef04c5484e91092129e67004c799521380ba17dc13c87150eaa0b5c909807f019244b43f289c51322488c46acb2711aa3672911d1731441487606781fb1e6601fc187921c9e673d145fb80151e6643f290ec279243a01fa810d22100c605b406681672041488633891f8a043488400a9020a44301fc8fb82cd08ed487e04a8adca43b08940ec521b95da2b6c1ba832ca42f004c90b5219a3ee01fa90bcf4517ee00544b8801f0e3e423290acb1b0b2a2ad2909c1ef03b148461d5811ca41f020c3c591f0a41b020c3c5520b95fa2de456d5209827e01f2903c2f303aa)))) (q (q (ReplayFast.packedGroup 6 0x107c20e8c4f132a1d644518b9f18422c724cacb2f042e0de458183070d7e1f944e18b7306aa272c5de89948d131a145318be90d120c2c4dc468997d2298c1c98a630d122b74331801f15fe2cdc375868514ae279c6278095239e1c742e092731b423c94277920f1f92414c43f8d6f14ce478a52bca6317d2198c1a3868916561bac5988757003e45cc342882f105a106c2fb8d6f1eea480c52b92651eb93dd633184f724e640042df816517e52fa653186630d121bac00f8aff009e206456e4a638de61a245778b2b0dd62cc43ab86bf003e2bfc5b289e91ab235745648217207226564ca86a893730e344d1c1ff0cc6268c34b496b81d200f2344c68912d6249633188188d1325ac00f91730dd61a1435f86f30d1224943f28b451d6524968b989c3183e24945968b331e922bc2492c9c3183e26e46ce882b124a2bb43ab8aea924b1d544928bf30e7e35aa492c30713862dcc4e289231926198c93986970e2a1c4c492820103f209bc61c84ef07ca0f1c03f806302460c4406580bb067e036c1b78f769373270c60f89cb177a26dc4e28c4f16ca20bc4168abb148a282c53c8aed15d6108c53188cf13723874488879b200e0fbc2838ef693732bac5768a7914162914331871d0e4a49cc34b820103f241a44dc84ef013a018c0a5889b104221e432d86a28d132c0457d8afd157a2b8c344875718de1f943eb89cb13862ef460f8b7317d125ae00f91730dd61afc33186f3233644344b58f75004125ae35f91730de648ec3428afb157a2b443ab837f244617dc55e8ad106fe1f944e28c4f221a198c4b5510da47640ac764916f1396270c5de8c1f16e62fa40278f9f246d2fa65248a7d15f62af4571875718de085c8088e9b105a196c354853517d1409e34286630fbe0c5418b8e9724e63e767088bf29f1b32ac6278095204e2f6a4b5c7df062a0c5c4b5900124e617048a44f7985c61e8a7bac6090b121f7c25b8f8c9e370c1c8e64d6b81ae49b251fc159147d249649289e9078220bc1378d6a975b0fac18083c097130dfc1c18aa293572e24197468b8baa3fda344cabd06f22b8a342c68900f1007e00f86850d161cf45f98bad1b6226aa6d5d09f12692eb609d830d1fae470c72583e09357007c5f9873d0de604ec2f08987a13e16f438484f70fce0f842da841b0632261a4b9cadf06ea2bc24b6c3fb054a0f6a49ac31322191efe84585b88b5f46845da427b85e20b6a00fc079003e198c34b85af0f7e24d4939827b173a3e14204806309de28548f2427b8cc60ab48e9827b1f0924d633186ed0f5e0d723dfcf9d103516d618d8daa8b5f24d41008b9c803f01e435f86eb0cc61efc2d7801f24e6262418d814312e63c6c53f84ef1356414c0cd90fc8b5f16bc78d8a7f09de16d427b898b063625b44d5c9ab1fae0f724b6d05303363f223dfc66306323474143927109de13d438a81f700c61e2c09d90531b5916be93989731315007e5d686630dd61afc3df8f1b14fe16bc27b89ab20a6066c5fb91a1002a007c3ab86f312d926ae78d8a7f09ee16d42d784ef1b5a49147bc47bf8dd601e435f8f7513961efc5de87cf20da1fd459687570d4a0834331927312e647944d584ef09ea0c64143926303b13dd637586bf0cc601e493989731eea46ac0f98db122dd1efe03c86eb1eea270c60f866324e625cc8f287bf09de13d4143926383ee1c5485b80630f16414c7d649738636050c7cd8bb50b7e474c82984ef09ea018c93180128f7f01e4939808100fe47944b9801f0f1613bc3ab8715105e09fc4ec841b216e018c8e3825f02e205ac3df527389ee125c389854d14fd49c668e828703b213d438a82d70f1549be3798acc870b0e14417526da116160a935c4b7092d3e6e0a18f9b1769495e8e3864aa463191c2368648a17f276491882029f4f0e8485f496d8bee00547a280131f4e1fd492b896ca4c7065c93152698636262a7e4c0131f91499e84590b6a4c705bc05d4cff8ee233fa70ad0531c29471e2eb91c6a4bf13d43b78712982f10c460b525b8baa15ea92cc3831569453e1f8880c9153228c47e82e483bb077418182111151261e4c389b912e6262c4b68379229d48c615683dea42f1994333803ca3cf0e8c50851bf802e05042df48a596562b2459188a515b9407e27b8e9696df191423b427ba3ae09fc2d984f504f62dbc80f83de80f301e48ad51a9a13e09fc6fe82071c1b0bdc84f82b290f72b1c5998b2115fa2b6c55881e706fa23323f3d09f07bd123e23b87e708e1044e16982cf0d7901e603c848f022616bc8c68e0c84f70c6413d83e280f3044c43d80791eb225c42d88f9b87c609fc8454e0d8c36187c00b4e038c16183c00b4c1785e211da5e3c2f9072611c2175cf9b23cd044e089848f091a08ca13bc3fb04ee0baa346c22b05b51a1e0f38ac887a315042a787c884671cc4792918d002d044e346807910f638340898bb50b6e16e485b925f178e05041e882ad0466211438587de84671bd427a80790d0e19c411992308d0f1bd427a807f23521c5434391be8227383403c887b1eb2044c204840700c6144c41aca151d2d044e41a8e0d0c3a21ec03c8f59182e380c50a8113237f19a47994e0390f601e47ac868d0a8e3764371901f0fbd305e43d80791eb21a3434386d71e4a407c63e4bc387b21c624b8c31b1d2d20d637a868da4b2) (q (ReplayFast.packedGroup 6 0x1afc344909f16320f244f489e7102e313c45289d11c763a5402a8945093a120c3ed82fd05fe495c2178aee8f6b25ec03c85f724f6008457f87b5213e2eec6fe87b113163d660a1831b1f3631941f1861f050a004a75cc67106323ae2796c17b0c6d39464188e5100562bfa728c56f2406427c41688310eaa106c8b692371eb2495c1788e0324d136be18d8f9a9aa706bc3274c8b869601e44bd90bb0f6215ec2c0908b019e0bdc3d9898a97d33a3c8d54bbb886210cc7e447b58ede159425d8e508697007c35f897b06962b0c3da871d0e6a1ce47208b2521162ddc56b837f0fca27146278095130e2be23dac34b003e25ec3da85df191649cc6a992788f6b01e400f834b15861afc59286890fea1ed456b802106fe2be43f289c3183e0f2400f86bf06962b0c3da8ad706fe1f944e18c1f0d12008457c8b2500f225ec2fb91630eaa39a420d91a924cd1ed61a5801f0d1201e45a28e728f6709f48bc47b18cde13dc935434b8696177c39a80790af50d2e4bd834b0e721ecc3da8e4121161ec45bb80211776261c57d4bbb96ee0084845871d0caa261c5688ced1579261e09d83fd126a261a5bbd08b146f035c2bf47b18ca2059c6da434b8696007c35f80790d121ec45628b2d0fea28dc0108ad915f60dfc3f289c3183e0f2251bcb1500f22d144c6c595155d1ec603c897b0d7e19543d887d322e61ff43fa8a2b15322b2c4c68adf22d60dfc67687e5138a26446558fd921220cbc195850d02ae39d24c6cb4524b22dda3d8c6bf003e25ec1a580790d121ec4560898d00422af484f83c913d2324c8b7842f0626495a1e4c82d0eaa0f224c6cb450b2a2a823d8c6bf003e25ec1a580790d12263401087b10fca45bc1bf8b8914073c6456847b180421e344bd89c51396270c6558c69183e470c41688310eaa106c51b83c923222b448b4837f13962ef410a865523a627144c88cd518d2313c8f289d1140638ec07e889f0f62226a1e4c97b079215ea51bcad515ee079c1bf909f24ae0f2417e8bbb0b05263635f8079168a26343f2836f1d66160451b830b22ca298e7438e96931b195435f89c5139626445de8cd523a648544e18c1f1062106c9318cd9138a26448f289d1131a49d4501d2711f9d263620d9263150a2bdc69d8ef715ce052c1c5915f00c628dc15081f516fe26323d8c9031126010c79647af9f9e2bda344c07924b50d2e4bd85f70d121afc00f897b06962b1480a89c316e6307c4e58c69138a313c2fb927b162a18042ff8b2d0fea287c52c8a8d00f21ebc57d8021167a2d14708857b155e018c2e08383051620243948d571dee493441781db0586457c7628aea8f5f01e42fb897b22c6427c3d787b10ede1dc45fb8cfb0b1925ee39b84ef0ad612a42ee8524869717dc1a586898e72422c3df8ddd0afd0d2e00f85f700f20d2c8b987f522c61dbc3b88f450866050493191a90f7d0d2e03c801f0bee49ec35f868915820d2c3f28595154225ec44b916e86972b2c56086010bfe29c451e8a03138a272c4e18c4f23ca2ef460f8bd116b601d4453893912960d2c55e8b3d1706384414580628697307c32a83b522c61d546e4882f0d4610ac896834b11b11a2603c801f0bee1afc34489e919261f941c1897b22de225c5c4468980f2007c2fb927b0d7e1a243f2836f06fe0e0c531903512f70dbc5a28a370b023acc8b28589096e25ea531c079213e458c3aa87af0f6220bc20d84728d1301e432a801f0bee49ec35f89cb177a36bc813865513962ef48e989c5132233546348c4f105e1a24010916923862b4457b89d11c7618045f44689905e1d542fb86892116267c53152758b2a29b2531c5811e8e033c5314fcf8b2a2a9a6d7c5f7213e458c3aa882f1ac6106c92b83131b5e3f3a8b1d09f0bee49f41e490b705ee09fc4cf91848793427c845927523520bdc1e446898b724004344858323e2458a813c82b204d49f67eb830d0af649d6845827f24ea1c5a93dc5d510da3f026a9d09d1aa549e60108af8a4ef14ac35152758b660f82939c417104549c63fa89c51386264462791e5183e274459e8cd91dee20c2911cb3d1ded2dde931922308362ddc578526d92b21572932c77105e210c48188476a4c73f5c186925787ba0f6c09d920ea49b3e0c73482b905820932901c73700f2480a8f1c38b061612ec25b90f31ade478a4fec66f13f9085610a87631b914916287867ca46f15bc43692370e720f9a91bc0630366495a911d0bb061610bc7f6924ca41f09fc03152038e6e13bc2eb8524a3cb313c4c88729211a142c48851d3807200dc35351c394ea0dfc44a51a1973a42da645c5d910c2322a8a4c4ef0a4935b635f84991ada01e202dc2a100b540562fb87e506f20e0c80a512d8a6a446624384b4a21b21b40da9118a18f251424e50278d463dd62588f478bee16225f4c7611e8d298e25b804094af43cc1b34689819e160a00fc6850d121cec3318697003e295c0f981fd20d22e748964a578d0a1a2439d86630d2e295c2078201173a3e1252bc73b0cc6276438c84ef1373177c8b0499595fa2d9457646898dd6409c3448b3b003e2c0c34286bf132a198c4dc81ff073e1a5c4d1873d17e6431c89c84f702de477a4dccb3915c2463c8ce8f8d1389265600f868916062bcc18386bf0dd62ce459d8b35165e29a45178a9d159a0de43f28b77138a) (ReplayFast.packedGroup 6 0x205640a80790a4a1ed41a587b122c213bc8a48da10b7a133c3ee858f23d62172828cfbf0ae2150c3894ff59fea2b5276ecad107022a9a6b9c27f0b69178e16781d1047d14963da8d7307fe30c420980310bc613bc03c8525099e47ba6b9c01f06961bf43da83ab008a35cc5b681b101a604826b9c81510461ed2646c143010131663fe8edc91ab21940da8d7280b31afc4f489eb102e35644db879b0aa61afc32a87571ada016240ac5df0f6910063da801f06961bf440a85df073e2354207833d068a0c3c20048d58bbe0e7c0f8840119e6460c7da898b096e187c62c4401881e208c3a08b6d0e861004065901f23bd100609d8e4b080120561cf840f008a20544118b6d01a303440d88120902b235420785e3173a204c0fd82f3244648cc8af8987047d105e2ec8b6d00f2208c2ec8c8d082e20547d4c56922913d662b884d891ab419464647b5803e0d2c8be87b523ea2c7446a91768b5f0c6c0a185b507ba0b4413f8433211616ba6fbc7b11312050c7ac8c65086610c487e48d58f6a1afc00f834b23ea1bf46fb88d5233a225c078861b0c3e33c487e48d58f6a1afc00f834b22fa2c9c59a8b3b165e19548fa8b1d0dfa37dc570871f145e2a744e289cb138626446278bbd16e6235463f8d6d012a076c0f48b031e661f4c7bc8fa8a02727949334fa99e8a1ec44c44f798ce20a1c18c81d9041a089c3528af3231e1d541a8841b1bcd3d160a1831b20a13cce627880b06463ea26fbcb1d22fa36768959176976b007c1a586fd074a2ed25fbd07f211506fe8ce8381037e2ada3dad1f5003e1ed4589834b22fa1bf435f8bf715ae36743f28e7323c201149384d9d964a1fd45908b1f0eae29545448a1b04821afc4e289cb1386313c4db8c1f13a638ec4168d5f1cd217dc300841b1b3a404457483931bee3cca6cec0751d6e240c7bc4bf7a3ea007c3da834b22fa44ac7394bb59fee03545a28bb521151ed61a591f5003e45f437e8d9d0f6a49ec00f834b0dfa45f48fa886f1b3a1ed435f91db17ee2b7c80987e506ea2bc444b80f10c36187c6788f44a027007c1a586fd22fa47d44378d9d0f6a1afc8ed8bf7165a1d5c32a8045138a272c4e18991136e2ef460f8d6d137620b441984b122e6106c26c87b11eb2154c7df90570f361c7468e4bf7875618bc38f8b1515b247b43f2837515d6404c078861b0c3e33c45fb51ed8fea27144e19259189e307c30d861f1c3a20c45fb83e5083647b28edc5f7112e476c5968adf15e20dd48ff87e4a3b718bc3fa8b1515b22bac2ff860106ea1f945ac89c5138617342e78c4f183e22648088d568f6b2c5c56d927320da2ca459986bf008a1ed48ed87e506ea2bb4938c89701e235540c7861b0b1e33c400984b7002a01028edcb290caa41b45998a5d14462a444e289c31322313c8f28c1f1ada226471d882d1062336477b87550f62106c8ed8afc8f6b29745118a910bee17fc300889715da0dd43f289c51396270c62791e5177a307c44c87b49b3b49c46ce927b22572d14895849f1f6936768368b1724e62ca432a8d9d13d2205c93f4d9d905a494c895830b1b3949fe6b68b44a4e349c493c927ba4f649f64c68b14a4f718bc90a5279962e49ce2ca8ab0a4e317dc4c5912aa4d318bc58b512b968a3fdc89591589e6735bc4f78f32a4b32cb43fa89c51386313c60f8809012a20b441885c115f61d54800841b23b5134e32484d324b5446e112911aa3ff272c5de8f75137547d68ff925aa3b73ae47ac8f329bef456c3d84d2b86ea34aa0b3c16702d20cfa4c5cdf71f690d2e37c834a8d13028c062434b86961a2459c898b160618248ed8b1c9317007c1a58acd0d122c9c597865516721afc8fa926915c20dfc676897b0fca1c7484f89cb00f22ef44c5861b0c3e4962934cb1d24a645da8fac6090d131be41a5927b163a1a245818b3923b700848ed8ff722ed476e1a5802121162c7459c8595156e2d1406a83a1176b41fc03c468986961a245da4e0d87022ada5dacbb524d2400484f89890e6e2292344c34b003e422c2ee83fb0e7209fc34485b51c1a47d44c481ef23b60f82935c20d2279493e18c924ea3eb16cc0a191f5131149a65da900113120a1c18c8dfd07c2064c09d8e411969496665a90fd13120a142da524986320f825ddc13b0b7a151c5dd4f5b83363d6a5ddcbbb07b948de16883dca0630bc43b89030a4470e7c0fd8262a4070e4c7aec9ef1ade3d728e1c6810a1a1cba4f7c31513dd262e27b898b027617842de51a9862610bc8bcd09f24ad458e0f08d64a1d33e6c911508f85f20e7c43690bb08e54146064908ea04f17343948910a02b3724160882e87931ce41e44f9b8e560fb470e4cb58ce2497c65a80149ca3007433790e8996b1dc48fb4c8b90da30ba4c5c66f09ee125c6a08ea0930f07bc13e82b2928b19bc27b89e4914b13bc68e487d89de05bc031434b8df20d2a3dace3b24911a2633784f724be33fc8df4401861a414403143c988020bd413f81fb05650d2e1a5868915fe0f2439c8e410f6a2ddc01047b5a38e32d2344c3c90e72390439b908b16ee261a2bec1790c6d0f261e4807910f90f261a58b370fea007c03c8ac91646322c56e81e70f6a0f2457f802107d60c042ea8e510afa27a405e890906610f2600f834b19162b245918add0f6a25ec59b87f500f22cac32a8a95144e))) (q (q (ReplayFast.packedGroup 6 0x1fd47f85289855e0822943caf915f62c0c57e862f16014a160d98172a507198c13f8bf30e314a065578ab10c5e2ab285bd1c7216d49fe7e283e0a4f71a541578690a37f2bcc8f78aea9b5f46fc0a08daf1b5a01f28dfc083010a46fa939c435108140ce56c8ae115be40cc56b527180be01743a95269943629545448b849c470eb4711525f85de08ac1354925924a073a549c667152548de91b83e0a4b3162407584b7242e2a4c74b524b9d2e4916075858ea03703e47f34c6b8632406a28cc4df09ba14642b84be397c62a7c63551898c36187c8c44f95862611047ca5223855a082a673c0f119cd38561568e14a4232a7c1b44d619ac220ba31ac635101945d61d78e668df7050c00a91750df548362b587cc9bd31d1c6f45207859e099250ac05d04022f4a4c4ca15131147fe34b80790d252eb618983648a571124420431b88921bea0a1c52b0636050c76746fb828236b40418623237e2eb203dc6fb00f546fe27b91be8a571e14142852b0cde47f627b871aa3eb20c4416841b0eaa3ae28f7d1fd15e1460e720916ca3031fe43fe8b3a9dab1ff41838ed49433198c50c513187461fba854cba3009d2fe621e8bf88fe70ebc3f9505b8a3a15c2818c2f303fa3bc2816c4ab00c514b629c852d0f411c8e39181e917ad3cce0138f32a04701149084fed8e7642a273ec40d1cf90c5e18b905a8807100c7f6486190c244c46cc90229eb31fec81641e59a5a0792789ca251e2537966968de4807700ec7ac402b904e00aa1a5c6c1069522a604888a897371c245cd4df58c4a37d273ec05d1cf92f463618bd080030c7c00042198cba0862320c641206108563628214a20312ec8804c438ff6310a6bcc38f1af140fe436903e81370c0404d51738bc248d2295c7850a5511fe30c847e83bb19740ee474d8e9a460284ac30121292fd63fc8bf49a7319b469c50598cce41627f6c30b1fd93e2e2308f8a921721644854ea38ce23a8a5dac85717691d463338750a1ff0e2c8c1507d904e45ca41dc83b21fd3e862468fa09f8b0ac47e24ef187563bc210cc75b04321a927f7c0a11ac9134e8c684d290a316342c488511fdd349658d8b13162a49a458e44d398721c6201ec03d1a4a134a810c02115f5134e01e86ef007a16342c484d310a63fba269c03d20fa408437d84d322cd47b691d8b34a3b70b5411f51d596661d5c59d51bb96421d5c59351b7810a48328d0c5230ea5456e38f8a4a9ecf08047b351498cce3a327acc04101023d62894ccfd164d41f601e86ef007a1bec83e510b815e284283ec03d0b1212dc4c5858d1d1e02bc8f34deb9bd62022832cb0324962bf282bc1c9007d408637a803c839f0e44747830b039e1f7c78a866f015d407e4ed8e1c9b9b177c6e6501386e22b727fec5b720fa16fa7e4cba514b53ea621e843f1f911d463a881f70d2d392e10086969b43021400d84f1028a16fa6b9c0f51fcd1a16285924489ab2b5c32a8ad888ff21647dc403d89aa11fc00f87850f061a1433187b10b1a1f7c7f3819101ea00f42df81cd0e021a5a2ecc2a116fd14960ea87de88ff007c2928df308fe1632292c01f09aa1a1404285250bc217644224b9d89ea27922eccbf31739135626a85d9003d35ae0c68197023d353e0c8858c99ab43dc2c64c57873e07c41a24c0b873e46da5d2c4ef1749134e2ea8c352042062426944d589aa100437e801f0b1a456c8ea87b109a211fc6f987851fce03d40c891ab0b7e1efc3388701240e1f7a23fc43d08fe3f9a26ac40109a92eee3fc912889ab13d400f8783010e021437e8b6b0b7e1784845917f028a006417988450876116c11f8bbb055e098c26a8580977701e42c04bb58ef610f44214bad889236bc03e4ba18ff22eb2292c5250b712e7633190530e2a30e434b4b7789ea404a525c30707d63ff246ace4124bd20561bf8a4a8f6b160c508834103ea422a2f2c44b107d17668ea861d1fde163223fc61d08fd16be0d9864c8aaf0eac23c452b888e3ae403f44018802007a292d17f0b0511fe0cb858c846719bc27b82328803215c3b68400882f01746b544018c3a20f21afc0eb0079007e00f91f5163a2ce43da881516da179491a917686972ef44db875b1b920adc3ce405984fe35cc5bf8988803f016400f834b0dfa1ed4591835f1ce6016400f834b0dfa1ed45918b1f16421d5c35f8045176a177c40a8b6d036210044f48c930fca35348f0440196da06c43a18741080220b441987fd08362be409d8e4b0fcd10062fb8d55234233f21afcb1f16421d5c35f835f15ae235455683810fca272c4e189b7183e2194200871d16da11fc018879d036633f416e8c0a880321942ec80791f52442a1afc41700ba2dda02cc35f16560d2c598852508021ed440a871d16da1d0c2f280310a562bfc3fe87570af615fc26a900b00b2315c2dc452b8bca42dc09d85af177616f418c901e88ff2db42f28ba1103d0d7e1af84010a4a49f46da900b0c1230d21afc6bf0f6a10042928815173a1c745b6814b1a9e368423f87e506de3b0c2bd849f0996456c8dd858f06be47aa23fc757138a272c2958991136e2ef466a8bd7211a28943cd85d3137607a42ab805508fe253425a4da1a3ea0d2c29292788a571d5c4e289cb132226dc5de8cd517ae4234512879b137607a4282852a9a9f34247fa452b8a56353a5cec7431739) (ReplayFast.packedGroup 6 0x1dac3e242c9859234025f7c6dd17dd37362a58dbb242136d68388b3b23aa20b26b4c22b1ad1140e3fa8911101a140c0a790929b43018c6bfc0cd1d2d35ae84e8e5f07b9353e42f8ba29a8348040314c6393fa35044a24c358e863662619caf3165e085c0444be98402018a54dc22f17d51ee628d8f6a8e5b0bfc4c7899716e623c4619808904a203fc19746b38e5a423226dd03120590826135826905e6082212bc66119862d3408bc4391799039e02283ab16920be48998ef1153606b407382af05420ab46b5825681cf011489582f9075644cc77882290d6606b4031820901ce415c25c84a109b61ee4200847b032e05b408b47b98f722142073c3ab018e039a359c05f00c215ac10484ab069a1acc26d4b8f8fba125a0e9c3ab008a074c1354b7d897618942c44b6b8362393a5abc66f092d007e009801e969308b4176826a94ef021c04182ed04d62a7c2384a5fa176444c03140e781ce06b4707490187020c1453b48518cc21b64348484b8a86153c32743b18762394a268c30d067e3f6c06b82af00c506ee0dd82b70526088448082e2899b13443ee8045099a3c9a3dfc61310a11d6e0098af48df72bd404a8ad28d1b2bfc04d8adc8bb3198c5f98697040207e4834851500c50d4e2ec8e50822304442c8417982f205dc1a9462393b6202a310c6631439187610086928c1b04bc6b2455783fa2f4a200c1ad0aad0c6e3bd85e485d70dcc31a41898eb60622133c1d1047107be10b825283a73bc40e4823e83832bb41ba8ada831308746e44169845e3bb20a1c0f51662074c59040f59cfe070456440d9a08e0d4203ecb150d8e2c5a020c47308f2427c85d82b102d2106201dc6e718c5004e0a1908b00761db42f08e41133e251430e801300fa03d42c64013808200ec06c861d254a050c3b6908b0bc239040c4899f128a004c8d541898aca13d48d9414396d64a9430e803b0eda47c4730900105d5045623b811508e504fe7f087e481b31b7c20040818732011492f407f94ea2254538403d85de1a3201dc03b0c1a30d401e80b11b6900f601d860d186a308442585d516d6400401e8f81007618342ea8c3503122164325403d81061e1490c807f0ce242b201dc03b095a12a401e861d01b20c4406790a303de050c9528081027e47a2040c0131cc21e0c040908a8287099c3a940d9807600f424f80d91d1e01f206cc03b007a18740a1849f01b20bae7f38015234d050e24f84a91b9a0364256808302861e1403f91f7061e1d4c15882af05d60d0c2bc85b884cf0ac41578d7e807b187401e904d0b1a03d4959801283df050c6d041d38da22b1a01ec61d01b200f20a2cb251fb22b2a06cc6210df500f6020803b095a187452f8b410952127c24c81450c460c6c03e803d0ce240743df805d04ce2d2406c85891be61f7c2bf84b1099a1d540e985c103de2df48b74b498c4618747cb426796622c8c59b871f169107be0f782f304cd1efe90987be8c47187401d849f23564acc00a41458c3a177c2dc8d4f0c3a177c2dc803b0952051402e91730c450516031925d0289297e24f8b8f1c0219a43be8b6b22f64a5c2658a5e96932cc456e8aff16462cdc5958b57110900ee01d8b49007618743d88be89b532c946648b2c9ae736a4663403b8c3a4acc01d904d1ae616326d0c6210636004a01dc03b22452df64e289cb189e2ef46d086a30caa2c8457c8b7d164900ee30e857b25662e3c2ee803b0df615c495846fb810a13d480b403b8c421bec18d803aa5671e1421e8844a56300f42c084e10222163290cc08302860512856c05f00ba296c3a984f72431412e37990ac95473b0c8258aa2816702cc74b52af847e0992703c3ab1c0d3f1e0fc8fc6985b30b43f2403b802e00ea956cadf1b4e2bc2955cb3315b60fac57e4da19b422cb2954c4b9092d4a9e56d86cd15ad3e067f38c3e9b432ca456c8afb240a2c7a040c99f010e13d46d080810e2e0a340678c391f0147c680085b70b7213bc09a8e4123e137ce21f8df28c431e0c27a8d890c4149762ef874324b94a963c2843d1be548be4518b9ea44f09bc913521da43a0f128d9c717053e1f1a0fbc66703ee1a4a6e6c84d1b99415606a83449f7311d491784789b972c9456f8ced15952e3e3be8e010cd2422c5ce8dcb087e2e3a7dbcb330d9a2c9212bc2f308e2095c1594dcb887a4152425c84b1b9934c67db8af6991b06b46e54c71a13e0f6a631c22d0d712dde40b8c7e8c4318843c184f516ee16fc3378c8c97ef1b3c69049f98cc6418a311c7bf211634c21d4c73f0d250c7600d801d063a3a1a05ccff701aa0ea45fb83a9168a01e43f7404190a627e4020862310a62fe400940418172188c42986710cde2fe402040b990a6188c05c8bf9002a27e63108c7081731f7c311885313f202e45fc80130c42318a4fcc6231f72188404084f113f2405a7dcc62310a62fe48d9404180824762311c8530c463ee27dec7811f794a8e3c0871a9b4316fc2db81651b414a861d48a00992b1fd464a882ca53f152c2a786b4a2ab0c648aa42c9859a0b2435b529d859e0b4c35b529b84fe1ce438a46b38d661f1a94cc4f50efe362294bd291153e2f3435b403f807e010435d5295898e1622949cad705fe2ba2948c6bb1d3e1ad2947c6b70a9a1aea7f8c7551fe14a369408ab48b6b48dc2da831900fd4a2e70f834c9fe3)) (q (ReplayFast.packedGroup 6 0x49dc3cd45bb8caa1964110438590ea126c5c1418d8e661cdc72087350e3a1d543b887030ede1dac3d487ad0e021db400a8193031a16ec21c838516762c9459687a715be2bc45968b25031a106c219847b20fa0dbc4e48acb14960eb459b4a4b88362c945968cdb211a126470849c985fe35f46bd8b8a8f4f19545788b3b0e5a2c046178acb0d8a358c5de847b0746245c8778b368e5b0c341f043858eda1dac39a87330e021dc43b780150e6e16ec21c818d0f5a1ea43aa871d08360e145938b2f15e6195423d836f0e5a2c0c18387a7185e2b343628bbe8f4f2c0c5798b2f164e106c5708a4b159a0eb474492c701291cb63b8876f18890e163b6876b0e6a390439987010ee21dbc00a87370b7610e47a1818d0f5a1ea43aa871d083610cc23d838520561cb43d3871d1392025456b49c986de1d5438e8dbf13920eb490f49c98eaa1c7473786c5139139be38e80951571272632a8e6f23260fac4e44e6f933626846558de1171639ba396c36f15f22b8c5688dbf15fe0eb41d79025157a2a9c3628d7d042e1cb26dfc6c31b7d0e163fa83849e8706343d687a90eaa106c58f843308f60dbc3d38f43185e0e8c5628b2b0da236fe6df8e689e872bec38e923e8f4f275460f8e68870b06340c987550e3a106c1c285c101ae05ca2ddc18d03361ea43d387550e3a3f142dd8f4308721fa483883e5083642ec84f92c710162cec5878b3716362c945968af115be17ec1ba92c4a58f276c4ea8c93183e20bc8948b39165e1b0c8ce52c58d862882961c7150a921c6272dc77f1cb54b0638a871b0a2e13e295fc39318e90ce67eb8339202d4af628f85809d4b110475252bb875e1fba95ccc81128a422c2bd4b6796ce42f295bc7852365366e2fd8d9a82cb0f744b6816500c54ad684f83dca45f0ffc1ed4db58c0248ba0dbcdb51659059e0b381b69bdf13046f75249850e4922959c763084620ba6dec5c51b7a38122d7c86d0b5d3ca632d8f28a56310fc21e8014a09712b482552a589724a7e24f84d69e17185478552978cd6131492fc5890c22163c7ed8588a1b741e486d525d81ae17ac2bf5219802a08e414052138cc21b6489c51a1855e081289cd29f252126564ca8b3489a31344583415f8cd2145c82f815ea0cf17ec69d505d964e2c4c2fd8b069f6334b450d4f8b9996202a6a4c43307b535063bf87810029311621980149817097423d4a47956e0dec5794a4395da0dec55845219d8e20b2268c6cd161500c60188311007f148401f44cba1e6439a188c39f1d6a42ec6a040318dce00c201fc5230af500c6018830f019e19a401f849f09724aa40afc7010d6900c6334815f1f7a00c4521839f20fe44e460587530ed63ec2018c39f20fe00c45db8cf318ae0c4474b849f0b05113e0c9847082bf0e7c83f84cb02be35248518b6d00621d045db90ff068a05cc268825d08e2064c22744cb8db61b841cf907f0f0208b4523907f0cd22edc35e84cb0b05057e37086db188a0e7c00a877f1a922db40188f8b19e6057c62b8c8506223a5c279828c9a931b6c370839f20fe291a622c39f20fe06a45b68a5f234214842c242f58cd23d4a177c76b00be1cdc3e3851120cd06ae43686e10cd2352417781ab188a00520d5c76b0dc219a435b8d4905de0bd437082290ed619a40d587130f86144482e41ab9c821eec0d58d850c9d3526370876b0f8a38943e585671a92005490987390ed619a438d905da0ba249a909c6e10ed61f2c2b387c51c82352400a87391c4a19a435b81ab0452484a6a4c6691a91484e04182892423427c2198476a0bb417482f4e299c523dba900c22f0dc2301a3bbc7770eea00528f4cd850b2545365678ab91d92085c6c7512790ca30c423a48d598ca13d430d85b702ca1dfc3348e5513ca23545b691a0980f19a460350678cd23a8282cc29f05f53d8683388449dd7477c8a685bc969b0e3c78e473d808a416218bc1e100163d8419581571dd505a60b48317045e2d345e6819706d2131489342d180260b44829871b0e7a417a8d9c6270c4a00528d5c035006e022452251a7905a0b1441846e58dba1b940274c77875631da8a4c6f319a53dee22680149ee70e8c6154bf18a4215ea419c83317e220c271bc391067d0a9642f82a497e31fec3ab8b0a903f15ec2bf85211bb90a96202881f17e2177c1524bf1880a207c5f8830d003238dc02e816f1ee50a96202881d103e0c347bd82a5176d42861868405214237ea899cebb0a3139de60f893d1ced2fc62028bf0a247214c5d7cbf91efa005421f8bae9ceb1c7c702429d865e0cac0ab829d1ce943be1bc8217152d14d666c87610a6a1aa2856c7d90faa1b2c6b1882b23994276620802089fb1cec33184fca0d70f1c69a828f04e141662b786f909bd415e17c86f91bd931ce3748c72a08f15a4742502d8ade136280fc71d2119005600a906a9b7743bc8fe4daf9b76187c6d750178b02147c2bf4fe790d21fa27e8c30b1fa13f6e2c381992521376e02287ab0f5a13843478ef0862f2d34262822f0db619849478169062e00fc18a8ddb20b2406a7d3c37907062bcc55b830b1f4d314662887e49f03129c2c18fc50d2d26261198988920f2a040098a9c8bb3352c8a489071d2e129c2ec88b09d6327ec80f4e7f80ba17d2730c669120d394659d85fb161d383e7588b3a9be727a46ae8f769a03) (ReplayFast.packedGroup 6 0x2e8c7298af921ae2af48c892c715c640ac36792b3154e435c568837d16021c7c8b08ed91746283c53e8a491012335c4ed83f107e6205c48486830cfe0cbc32980bf01fe31b41068d230a0a37ac3aa86e30d6d4b1e5d192c5872e2802959c8d11745435e1d18a0117453fee74780ce9db33b6457e8f3b92322e8a76ccf3b1602217c76c4f3ba1ae2af43c685c1174628047b5857f0af60dbc1cb83a315f23fec05e849915a240ac8c886cf1e763d5a86bce5317453fe60d98ff8a0cb21ac772497189621aa230cc1db0c3115c6256905b0ae2334c34c806112e1176692e86630bb12e8e8698ba2a0531e148fb4fe78dd23f9a656c665019d2e8e6568ba321462c02656cca115f641947e68b009747214c65690d717463284814528d846620e463e5277836a0e5423c516196023f540098ccaa0fb13bc5144d338ffa41f46998d0915ed34ce763907d0ffa177c2ca91f31a662a9c27780d316da45823adc5ff0bf21d6c5814c299852359e0238ee51ace1b8c25f8d7b0c7a1622922c55b0f41485e8f28bd1170947162fb8587238a20b2807c273038d095e36d8257201d0e167cc867f0cfa07841c251eb8cd619b405751958302061c8ca511fa0f215ea6cfc0951b3e2e8250ec031143937de0098df68f4f19543d349898026262202cc01300b1442e41c91ea9d4b1f840154e979f6a442a673c01314fd00b61a3802c85a31e1416847238ffa4aca18ac31519cd0c3e360872283b30c3c0ec41898d8206226b7c3131d492d361858b4c828f447c41c40cf819e3a5a09bc1371d2d04f609e8e9681ef03dc74b40c7818e3a5a064c0c91d2d02c60588e96813b027474b401b8036051a00cc019028d03ee00c80fa889b0c2c22686270c4a2a7c6b7444d861649142268d6f86ce35bc90b8818889b113454f52458b1a0d8c86f523f969e1f943658ac6a3b32fcc8dec4ad1c212d4e0228b52836f39440db51819cbe31f28aacad3009e2bd289ac0e9156144562a0864a9d7b3af42c4452b8a56005286bc85317f9434e37789f89a9717046a541d983f20762850c7850b69352e665880894c7352c5314f8f8bf62c2207fcd5d11da0ddc12880ff06a911ee23d8f8f08e9033674b80cd0afd41b639f908b1ed504e609c8e969fab46047448b009eab2fcc09d873f211616f427b87091cbe0f847aa859e98cb319400a4649836a19227e8c16f176e177c06782a121413e3e16590d29e07035487f4d9b81b60222674cb330fee41b40098b0a98b703548de488f8b8a366a074c8d1075e33a458580131cce02e44478aed10ee42c461580e922cd223e6748b0b11a20ebc7338b2101722b6c594888f18b6340e17f865506e21b14781488f99d22c2c05c8adb05fe004c8b9888f166a1ff48368afd16da384a447c3af11a233a45858e671642004c59a8b2901fa2a4452e888f18b737c4563488f93ce266c48988eb042e0dc43628c5b042a14d474d888e99d323a41d78ce91cce2c82674c85f166621ac58b85c51a060ebc07e88d1165233a457689c7166a1fec17f8a9114ba288c32a807b158e0dc436281e719ae0fc41f98f8f1322313c65589611d2a0c5c7e84f8f8d8a085c47589131336279c1268e9b042a14d44544c5b842e0dc43628c5a9a0744ac56d4ce9875e23444458d0315b63bbc03d830b01e229bc78e8f1508ae33a2681cfd511a242c418f83af185603c463a887722cd03a61898d03003203a478a4d038626340c3ef4f4580de01c43b24f4185fe079c7c740eb81d6435a6ddc3af0fde1ab47a08f4522aa477488a858f23b2044c6dd4cd799ae0caa356d1350d5a4912206c40d08e1487e555837315cd464e3bb86b89e8303bc7a051358cd619b474b4e81898a3a02899c6131079394e1d68e52a20f0b6400a50c5a51a2ada79ccf3921871e0c3c28014a18308a45f55041802a03b421c8ed69fe30664860485b90b63b8276cc5c11db13f46541889a817702ec74b4de990a61aaa202c30d080a3c041f080b102c24282533c1b510da11ea40dc6eb1bd1104621e84788637104455c838115420dd4764881b14ce2af4010885708760c6c016888694cf2ae41c08aa11d920dbc78b41658a463f140b2481b86de3b2455c838115422ae440d80f11e3a35bc86183150f52299a208cab907022a84764836f082221b442c881b159a013c7e88abc88232a840da8ab90822206c23c847510360aa46e990c51fe220fc5664ff19036013c5d68abc903710ec2178acd009e2af2208caa1036a3dfc40d84111b31206e55081b51e86206c00a85671efe170455c8acb1fe211d420d843b085e2b3455e907d16f2275460f88310bee44fa7f8cacb154206d47a1881b002a159c7bf85c107ca3f14820841b0876114c5668ff122d941060b88aa1036a410423c481b95423dfc0da8439103611d423c817120830aa420c8fd186263c727bfc1b51f5d10462089040903706d421c91270bda1d2c40d4f4385e244d2737c377042e35826f1c865104933867be8f7f19c200526adcd5b1ac536fe3318fd09af744cc2c4495792ae169a69ec4a500c531ce3788d3c92e3199c10146178dd63e42065c0cb1d2d16d630b85b48c33198c63945b58c3200520eac5b5246e07544b84cdb83320052617c22f0dc2378c85e91071e612efe17a8b2e949721ac01049c98ede1dc400a47a9896e2d423d3c6c10eb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce42ca8ab7008a0eac78b8af3231e0bfc6ea80db011208343398209165e19a446a8b630dce3f6a104cb390d9a19cc34d8c7f0caa007c0ed8f7904113756022871f189e2b8404a8b031c0a2c444c88b390d9a2f7c08e8b2f003e31fc32a83b903b63de40644d4d96721b3458e8b4b0b2a2adc8958ae1233a0dfc44b80f116a22b3425d80451a9a33c496b4cd396722cd458e8b2720c21c74331824922922cbc5668cd319262d3c2ca837f156e44ac5704cd38cc61c7466991431c1e12b434b91491676276c2bd8e110bea018428a8dd503f235b26eacdd5040734741014d6d968a15ec2c08e11008e033c03184b71ad9455e218918d09de45e2721ce430339418659384ad16762cd458e9157162238144ed8c930af638442fa915b00c22ce458e8249165e2d3c2ca8ab70af62d1428d8ae120c20dfc937515b80be2fca8abcb271bbf41b425691431bbd2eae3668b4b16b21f3c5d551438db2007a87ad06d23fd2e363ee82fd171941968388e0f101a2cea82ec5d502823ff630785b89fdf2b340e78b0315c245c41bf88cc9f7703242c04dd59baa2c0a7d8c01d0ce22ee277ec2ad02da018a74bc39319e20d9c8c492c9259e164a6fbc7710e2a09e48a34c299a4a41745fb85fb1ca218bc5844bf7961617ec58b435b8cc60d6a37ac569095613821adc6930d22276425584a11771073e37a81cf167e3f9c0e7c1cf1f9a2cea0e7c1cf15c2328459a835b165e2b3459381e70dea2c7438f8c7f16ee2e5458889dd012a03fc43d915696ef2ddc73a435b8dc6073c37a866914021f7c1ad802101fe31ac72f84b918910d6e920835b1f75073e0e78befa5422fbc61441cf839e2fda6b6c51b09b12fde56686f5164e3dcc650912b008e2cd459d871f07461fbc59786550d8a2fdc7478e97133626444b48d6d1bee3a2274bce8f0caa1a9c6e484b10eaa163c95c8e9697ef2cec32a86c5163a2c448388e0f1cea2fdc4ed84991ab215ec70886a70bea12c428d8e84839f2cbc5668217039e2bca5bbcb7713b53bae4c491d72115376606a83409bab2de45704dc19a06266a6dac0c90afd30f60d792108deb21ac37a8c0d15c12f8e24c925a977f13b424b4339861a19c419c80cf06851bd63f486f51a1221dc5798b3521a62c9c8328b2f159a2cec8ad8b3b063e434c8d84bb98e2a1c642a484f897470f6c221844100292cfe8ba853f9cce0e8c1d680470a7d2826067833e93af231c09685aa91bb19ac33680ce81d303a443dc8dd0bba46a2074c9d70b82177c8458a09203a03a407b910b0b1a152c30f8be3216221ea504cb3300262cd474384f7128a0c2c3aa92ab192a17dc7fe858c93af03a44eb8e8709ee3754775914293af2e8c0098b352162073c91d48dd86263a1c4eb40d980261d6459f87e51386307c4e28c4f13224a1c7ea8b5914121c7c06c85c11f62202c04a91bf07ca0fbc819830b11ba2cbc3ae89bf07162ee42858dc10d052ee61c58013165e29645468d571dee05d46d18831162a17dc80092290b724b2452b801510fe02d246ec30b18fe076c8ae4759a3aa2cb206cc7e513862dcc1838e35068e307c4e28c4f1322004c2ce8b5914121c7c7d8880b012a0fbc06c8a8d14b22cbc174875d1d3636d44be40d9860e18bc63f87590caa29a454e86851706226c89d88dd01b1265659f87e51386307c94391bf1faa44a44ca87e5139626dc51289c3183e2ef44e28c4f13222d945178b3b165e2d64504871f0caa0624342879d1016358c87a49d79b6240748d692551ade16f45fd801522f6376236bc6d71df91d463b587148bcb1b0c5df459f8b3e48dc2dc85bd0a8e00522cfc14117710d161f88c3d13ad0bee0788e91112e33c43088014855310ec1ca81b524ee11d415482fb1ba617921a0c3410402167c2c0833f094e3ed21a0c3410ea20d122b8c79b0f4a0a4c15d89bc818b03140058fee8a7f12b437784e109ba14fc2b84f818ff61d743018a209c6f0c2c71b47518fba3e047da4415976e10543a84cad8cce32b23a8c5f3176e1d3c100875106861f747da92f1894e1a5a3a8cbb7040217cc3a785790d2e1d44656514f8b8a453a977caa50b2a2b9a909cbdf01de484c2c452ed81b630fa975c357041a396a295c5b50a554ba67ff849523f14b9e33491dc92e325c42c452e58b96226a8e8c2d923a1111e41f883d088e16d2971c1af00294b869648f1ca5bf19a46d852dd8cd603da4b4c99112d14b6e8058580a5b346cc8268cd4a53f12dc94f4e918c2a3a42161c6a705861a8a75dc0c902390ee625b849f0771355602280811aaa06b444b8ebb00294b5e0c78014a08721b417c856f20854b561c98f949c73172c71c52d387ce41e2968c8551a8a16d441e52cf8a9615142db43639a7203dc1b1866b0d7903ae2c7858901de03ac89c52cd8eee1f1a965c4991d314b2621b84390029295e1858a56a58f21b485d847508e606cc17b8062a56716d442147738dbe15943e146ab90ae1dcc3554ee99dd2064400c4ee9816a064400d4cd999b21d84774519183c21a0286bc37505fe3a6a715c2ff06ea0fcc7158c509e7719544c88c4f12c231fc191880a98ef06d44368c769af73b9425f886b1af6394c0234ed98cd22faa5d1c669248103fe7e680ff1c463cec5d180ff0dae313495990d7008e1b5c25684dd09c212f42b840ff974603fc48c8afc81ff) (q (ReplayFast.packedGroup 6 0xa4662787f907d603a440680950a1e274c04c8cab063e24341488027111209041bf80211e2218ac7e94889921a0a4462780950e3e1fe41f5880d13a6248c444490d989e015c04a871d0e3e1fe41f5880d0b8232ac1808b0d1fc62c8a444c88902a2425415e81bd1df223da444c027189e025438f87f907d6203428789d30132248c1808881113e073c46388df11f625840f682bd015606f49104291989e1fe41f5880d012a143c4e98099124632ac180891506620e0401281590521186662787f907d620342e580950a1e026449183010c322222479cfb317410af63fc83eb06020f0c84a82bd1f6522260e7896088ff21643be913281d303a444488591efa11fc00a488981d221645fc47eb88e6450402046e994c2289c5af46798e66395a30cc5a1150606f484a40e987d6313c3fc880d0c32004c0748e710cc612b47c6461987d60ed46278619182a1fe4406801300ae3afc2e0836f06ea0e045738679155518660098c4f0ff20fac40680571d7e170430c836f06ea0e045728aa90cf310ec32f4619989e1fe40098b051c76284c1f5880d01d239c404a850f0e3a02644918cab06022f6c196829b113e226c69188fb116a230406286630f2e3e3425784a7244e2ee2074c01301d2215c00980e9189e02543b687f907d620342e0871d12460c041378f7d111509be38b826f11120f02074cc4f07d60ed404a871f0cf1015e02b80e9189e025437487bf1896186438f8b1313ea2c1a0e7c29b21da06e202bc6e901d2015c62783eb10022c9c0e7809520ca1c7c5f08b348dd3015c50e4679962e30545854619962e27d45854291913e220447d88b7018903a665583eb0602015c71181cf138e0dbc69f4079817a313c3fc8fdd1019015e02b886b194242a202bccab07d603a403c886905222c4c30c89151f4a2b0437b87eb00ae487a30cc1e71cba2b02148cfe701d101e607480790c3203a403c86e907d632ac1a4891480f3313c3fc83eb101a170404a850f0e3a38ec1da8c1501d21e3404c892319560c0433c8b07143621a451d829b05220cc421080bd15d2160c03c8c088cf3313c04a87f907d620342878e3b076a30540748099113219e4509889f110221a447d88b711e6079c72e8abe91e7248c65587f907d60c0448a8331018a0dcc1be8ae50fd62afa33ccc4f0ff20fac40685c101d232ac180890d189e025438e87f907d620342e082331132143c71d83b5182a02644918301004e079c0f08679113e220447d88c71aca048c2dc85f711e627dc80e809d025e01bc2128271174123ce2108ed5174202ac47949f79cba2aea372c3731be634ea074c099124632ac62787f907d60ed404a880d0a1e1b94339920511322c5c89a8a23182a173c585889f110203a447d88c715da34d4210837317422f6c3cb88f39f6601bc09746e5989e1fe41f5880d0b82025438e8cab06021b9458980230de2198c34981db12191b9637288f31c46008a479cc4f0ff20fac413880d0b9e0ed460a809912462c7c50d8b212376274c5cf8023118223cc85883eb076a2ba467e8d35084227a40be8ba11aba40e410d821d04e11b963728ca30045222e7d0857a8f1f19a43a840998f1e2a54655809910d2222c5ed8e5d14e2079c65c8a8881331e3c54a8c4f152227dc53c8a910f1e2a546558c4f07d60ed404a871d0e3e2a24331809917b6076c34991ff0de22a040278c15153a1efc542409986e20dcc538809914d927de3fc83eb076a21dc5428c15012a2034540871d0e3e17049468a889117222c54e89f71cba008a4fbc86910ee29e4474837314d9222e4458e5d14da0df4538478f99560fac1808e6b017a0cb41c08a6d06ea29e4026804900ce01a402580650f1e49a419881e103b60dbc40a8a710fc228cc4fb8923189e1fe404a880d0e3a1c7c33c85c11522258417c8fef1502168454188f71ac93fbe1198d4d0192089c132478f9956313c3fc83eb06021e3c5408095101a1c742e08fe38afe02f419881db1ef3198c8ff478f9fc617042e28a850f1e0dfc1ba838114e229e470cc2fb14d91e3e655878e837319e40dc4e0f8b9631426f8c3e518a134060099061143b004c50ac1cf0aaf0eb46f8453f893e3ffc2c043b19d0e033a0fbc013076214fc0fb85df167514fe009801f1c1e073a0fbc6630a7e07dc84581fd21e907de00988010b82073c10491c720da47fc0fb81db04020ab402c8fee8a7f004c29f8a1515c114fe18f80130baa386484585e10aad0ec633080130762177c29f81cf0de2287229fc0130a7e198410486d5142b2854845453f8cc2471c10090f487630ec436a8d0107621b54330908b0bc22f4c0fe8f788763004c1d885d50bbe14fc1044d01a38e21b417b87491a013f6e7a780148763004c1d881cf1fb641862ea85df04113f6e1d885d51ef3004c0e78d9d0cc238668e4908b0bc249ec3a483fb17a6129c0fb82a124aa1b6e72f83e08763198400986db0bbe422c2f085d5076207f45e982089c1f1bc400f4dd5839e2b341bf8b389b3b1b5400f4bb382822eca6a6c6e1003d334e1f48d64868b0c2c8ae420984122ce46ce8b1c84132cd46698d4d13862dcc4e58bbd138a32ac627899116761c7c59c86cd163a2a745178ae111aa08245668f5719da0dfc3e78657068a3a5470c48d587e6173c408420996761c7c6278ae1012a2c0c7028b111322) (ReplayFast.packedGroup 6 0x82202cc1cf0cde19c492a8291015641cc845909f00b10a46337867124aa1f7438884ef213e0f820e7c1cf22ae0a4427784f5213e2ecc00a42919a3a3baa0e7ce5f063213dc77541b983722c9c0dec6f313f106e640090711d12285459c81b9163a082437c82f912f60bd484f91a9037a10c40e99176837b25ec92b8e5f093e1ec20dcc80120e23a2450a8b390baa41740dc922921fa06f40e78b2f0cd21b9c7de41cf8d861f944e2899117c642320deca1516720dbc7ca8af3231e0dec3458ab683731c7438f9043166905461798062825f018c062d079193102ae68e898880f3167c27b8e5e80df015c0748023167201bc65583eb060237541968079159a3d2c40a8027021a026462787f9012a28fc406406f848203144fb80c5048203a40118079004e02644918c4f0ff20fac18083b5163a305404a880d0536143c44081cf118e2584055806f001606f490e40c581d204340118b3500ae2ce44918cab189e1fe41f58301063e203459e81511e222c741e18381231e106c1488ab68157313c3fc83eb101a01e44918ba117ea06f42d0806e8047043401181b900f2009c04c8923189e1fe41f58095101a0a6c28780ab018a2e840de8dcf189e02543fc83eb101a143c03c829b004e026444d805714c20c040e7861900de2582062c079004e313c04a87f907d62034287829b013206e401180ab1102247c45b805701fa32ac18084210056073c1c3832d0d122582055c057021a2cc44918cab0ff20fac4008301063e0ed40a585cf02a23c4458c83c306de21b40da841b1f71008e0dc89231956313c3fc83eb060220342e080c50046173c0a88f1107860dbc20d865f0579008e62780950ff20fac406850f00f20a6c013809912460c04440889f118e23ec34380230482073c4b0860d13ea01bc00581bd07820f14212812e80df01e4627809505361fe41f5880d0a1e0264013889f11f62204463892306023594055812f00de05fc479460d8ff20ed4002806b000e294460a860c8d0f24544fb40c58372043452e800113ea03140868b17076a03a418f91ed189e02543fc83eb101a143c03c829b004e026465583011fa6056417d921a818b04340008a5d13ea2c2c1da80e9063e47b462780950ff20fac406850f0b8201e414d871d037203f40138099124632ac1808e3b1102227c45b88fb018a08cc90d883901e23a5a0dcc10d00ae06e45988a5d156200044fa86868373313c1f583b50f2e06e401182410dca1fac60a8a5113e91fae3438aa88dcb313c04a859d03721fe41f5880d0a1e01e414d80270132248c65583010dca3b0c1968f111102227c45b88fb0d0e0312372cc4f00ae1e5c04a871d0ff20fac40685c10466008c6a682f900f2076c1c9883904ca089c07b8e968d0f313c04a87f907d6203428780790536009c04c8cab06020e0471785951fa506e662780570f2e02543fc83eb101a143c2e0807905361c7401381db01d20264491830115663afc58c859d0d0e38ec44f88fb0fd62b240e782f912c21b94577839304ca089c7048b2303c208cc6b2809d03711b9603c8027189e02543fc83eb101a143c14d80991102231c02b8923063e0ed469a80ab025e05f48ca86e48fd70c7c12080208f2f01e4086805701321fe41f58301121a28743f58ab3189e076c0f38b2319560df43cb8e2f1112382c40785c9161a1ccc7bc488983ce2c8c0f18a610c56009c0ed8c4f118a22247e98a3b101d22267948f6916551fae02b8a1d15662224400831f076a2b243f58aef06e62d7a3f5c86d07261faa5afcc4f07d61fe41808057143a32ac1968b5f1912203a5afcac914671c748214a1d911232ac62787f907d620041da880d122a287478889f6943b21b418f836f1d861fac18d49f78ff20c0404c8079004e313c1f5880d012a143c0e789610536227c47d862b12463f4c4fa85a1000e359248ac079189e025414d87f907d620342878027021a026465589f6921b18ac03c8027021a02646558c4f0ff20fac4868095101a143c14d891513ef20541bf8f111475245602b891514722a844fa8d4d155127d603c8c4f012a0a6c3fc83eb101a143c01380990c324b9248ac079189e025414d87f907d620342878027013232ac18083811c5e24547e9889b00da1862486c057121a1be4564490d80ae01e40f386eb16451a1e6ce8d4d0d0e2c8a444c86d0ace222431589f500ae021403c8027021a026462787f907d60254406871d0a1e0a6c4868b0d0b9628ec4e481e70f920be456449f58a4e01e4013810d00ae026462787f907d60254406850f0536243448a8a391552172c51d889b03ce186248ac079189e025414d87f907d6203428786bf004e015c04c8cab06020e0471787e51fa6272c6e38bbd084a00ac77b8423039e474c51e86e11aad243638e8e55003d22262b3886d189e222404a48df816a164a444c71d0ede1f0a3f5c2f925921fac82142bd863e0dfc18d837515ce31dc761429185f221b493b41b99102231c2e081230b4204bc586817504662fec65a801501ee33c203cc3eb19560c0403c8330821b02644918cab189e1fe41f58301012a20344e9850f0522172c0dc891506620094440889f116e23ec08680c483730a444918c4f07d603a43c687f913a6203404a850f0132172c013889f11f60af42d088df0b8232ac1808961037209040008dd518f1))) (q (ReplayFast.packedGroup 6 0x3e220b9c40f082a3e1203bc0771f9a2a5203bc66900ee0de41bf8a79103229d203bc17315221b3c09c8669012202343f289cb136e31a4512807704a505ce09c886302e507f61068c0682e719a43b587350e261f0c2888c311aa104e609c817303970e0c1bf81bf94da44ac53a4139827205ce3718a9482cb1d54512413982ca272c634813882cb012c026806500ce01a402486d9038a49a209cc6d90d7e0904048808d00fe094c1068ba7019a3ed209ac49f0b01033633484c50d7a162487d858e819703541d083408157239c1714059942a2ce40b280ab0466016433880cb156e165458e857f015e32a2065c0590ce2059405582331b6901660658165015608cc02c8b03142a2ce41c38ae100de27140668139164e04d43f2919d06de0e0441c8ab71e4a4b8209cc1f323fd033602c8b03070e2b8403789c502ca285459c80cd02e62adc1c081390fc905ce05581651e4a0164581838715c201bc4e280cb0466285459c8173164e04d48ce88392592421a0b9c165019a47fa09cc1351ef22c9a09ac5e50d9a2cd2066c0ab02ca3c9402c8b03070e2b8403789c5019608cc4008a1509a613bc0668b3504120f2c87e905305da04d4031813918bd04d65708a15167207f41568b271696463c1c08f0f156d03360b2805909a613bc0558f2516060e1c570806f138a032c50a8b3905f2033402e81fd055a37dc59380150bca45ec6468e0d0fc903360b280ab0466033403140d9a2ee2c72065c165015608cc02c8b031002285459c8acd026a2cd410486d303ee2b841e2801f019606fc389871509de13d413c899f039605cc7d3915f01b22c9a13cd0bb04f106fe1198fb5142a200459a8b390cc619c459380cf1422462c1b780d981b22652065c3c5165e285459c805916062b3409a8b350da607dc57080ab0eaa032c32986630ce21c2c63791df23162bca065c3c5026a01640b280ab142a20041048b3916062b3459a86d303ee2b84914878b059a0b4c1198fb519ce13bc85d81bf05663aa406541bf942a2ce402c8b03159a04d459a86d303ee2b841e281650156200410491b72452339c27790bb0f160b3416982d91d3e007c597823303b60f5c0df8b2706a6032a0dfc3c5026a01640b280ab142a20041048b3916062b3459a86d303ee2b84914878b059a19cc0df820487af42ec50a8b3903b21ecc59380630caa1c7c0d9840d06de339213cc3cb21fa09e406543cba4123ff21e2ca15167201645818acd026a2cd436981f715c219a41c3c165015608cc92141738e2613bc85d871504661a4c1a981cb0197018c0658139250904d6566816500b22c0c50a8b39026a19a43b5871502e62b844ec81f70d7e1a4c7574173826a19a40b2876b0e2a3954055817304f200548c491f082e704d4334876b015628dc8a34135959a02ac0b280591606285459c8b2f003e1b2c0fb8ae1070e04d427791df02e504d611980632176105c06b912f026a32d4256820482e708cc7da8731196a272483487170cc60a24163805b14221f14233912e826b018c85d8135035205ca1c3ca15167201645818acd165e1b2c0fb8ae102ca02ac17b81be86a7198c30e41f780de0dfc28041bf80c208cc85d87b3031b033c2bf40ab82ca016458180ab142a2ce42e081f7164e06fc2f285d52116177414582f5165e007c1a983870af22b34010818d21762bcc1e1c30b1fd50d4e845828b0bba17540fb8b27142a2ce405581bf0bca17040b2805916062cbc00f8387159a00840c68af306160e2c8af87b503ea0d4c067418d942a2ce45178a69153a0c1c1bc8217239a0634628913d1b1e107420f872907de14dc5c2438785ee285459c85e5070e42ec1cf81fb068a261c91992ae870f02ac50a8b3915c20fac628918f0702355455b43359f6a0c42108c8cf0422331c29b84b4857b06bc32289c922d9073e1d08a66837f200450a81ce82cb28544008165037e073e2ea8208837f17847204165a0da2c9c38e80591606285459c81651c8217940df8ae100de02544e289db0fca205c17a8381165e2adc84684991dfd06fe0b28a371c81059650a88010412317c50a906d100208240b2907d0ea5059602c8165142a2004104805d055e102c0df81cf057a0e9c89742bd832a400489741cfa3be0cd438287de837f0aac205907f22fe06bc2274165942a2ce48368b27166a1b34400820900b22c0c570806f138a06fc3f240598156285459c8801145e2a7402c871d20da2c9c0b287dd06260c3472f8af3231e2b8427b818d0b8216dc2de813b07b2390438d8b3504121d543668b4b1c0628b44e289cb056a4a8c2838991195626dc597830f1afa38ac4de879c831b285459c8b591092179459a416580b2059433786710e0a1c1c92a927f0b79059602c8a1510020634142843107c6379c0b28b9b0ee228a4104418d80b2200450a82bd031a05948bc91ad09de1cdc2de82091c0649520c6c2bd086643f427a818d13ca1c6c1e583d72116167a0c6c4f500b22854400818d107608242df90b7039e495215ec059142a200414382bd1b120e1c87e89c90412340491443878866498215ec70109ea311475c429189ea0a4467f8014839f13dc4a2896d107634042db41b9873e300a055ce89100241c402c871d0f9e285459c81b9159a377c5938eaf19da2b849298ab707061f944e289910cfa126492d84171c82) (q (ReplayFast.packedGroup 6 0x76c2c4858d096212dc25d80f90d4620e407b80150ca6445a144c07700ca019c02580690092013402b8d5701e62a54365824115221d5c51289b5192648fa127c24f14ea0a244308a8485130194033804b00d2012402680571aae03cc54a86cb11de093c53a840f00ca019c02580690092013402b8d57012202340798a950d96094c10b8a7906163e240ed8288854b0c2c207915c849f0194033804b00d2012402680571aae03cc54a86cb04820c7c12789cb18d23e2403f81db0c2d093e0798a9500ca019c02580690092013402b82df1aad01de03b8a99049e0a8e6298a9083df15bc61f8613209a2f945da818b002901de0798a95049e2a4454e806500ce012c0348049009a015c6ab86cb03de1f941b7837f06f20e0c53a8a7914da215c03b8cf7150a16d40da8f4283df2a740798a9503de29d41518379070629e45478a6c854707bc53a89cb18d22a740328067009601a4024804d00ae355c0798a950d9602440468253041a085c53c827986160f3a0f7c9cb18d2093c5488a9d00ca019c02580690092013402b8d5701e62a543658091011a0dfc0fb81ef04a629f453c820d088a0c4c1b688571fe249ca127ca9d00ca019c02580690092013402b8d5701e62a54365809101260a8c54c82a514ea0dfc127827903ee2d3c544820d042e29f44e5866314f2111418989b70f461e941b687550e3a1c5438990c9050a151c66d42a581e62a5454e815f0f1a03cc54a824110b20a941bc838314f20aa453642a581e62a540328067009601a4024804d00ae355c3658091011a2d3c4e58f2f18d20d02151cd09153a0194033804b00d2012402680571aae03cc54a86cb0122024c542884d054629d41bf8b4f139626dc63487a303de1d547838a78854703cc03b8a9485130cf41c7927481e70a2454c80f321462a72079c0f305122a6442d82a3167e2a22151c06500ce012c0348049009a015c6ab82891532216c54887570d9228944d88c1f136a356440b82410caa33146b1820d14f20a8c53a804f1afa29f438e8e1285470a944cc8a7d08361ff441740f3851203cc54c4289854623b41a48ca115220194033804b00d2012402680571aae0a2454e83538c5e399c5444289851229ec53a4349851229d40328067009601a4024804d00ae355c6508a910d920244046836f07220d06129821714f10a8e6508a9100ca019c02580690092013402b8d570d92024404989b50f461d5c8918a9c85133284548824f15121bbc0328067009601a4024804d00ae355c364828903b60a8c4da88ed03de1a8453c42a3952202440498e0b0f490a266508a91049e2a24377831f00ca019c02580690092013402b8d570d9209040488093051223b44da87a50f461c743ab8a9d00260d6a144c3491f11093e0328067009601a4024804d00ae355c36480910126079c38f8c7f140a1e920f7c06500ce012c0348049009a015c6ab8091011a0dc40f7424b839229ba105c49f0af507362ca85e9150904e603b8d791509015e09c805722622a540af81658cd24a5c25f8b63239644e20afca8500ef16548958a6c80af01dc54c809100d2019c032804d0092024c02581cd1522015c934871f0d9e1e9403b8a9914ea0734548804b009a019403380690092015c93481e70d9e04e43348091011a26d44d988ed013222541278a7d06de0dc41068a79251e4b245d6405780ae04e4334820b02ca2a540af869304960a8c5f986b707fa32ea0b2c1cd152229d409c866902c9082e0e68a9114ea04e4334820b02be2a540b2c37f0da6294c13c89cb041a26dc0b286b682bf0734548805700ee2a6409c86690122024c0af86930eaa1c748368a810f4226cc6278e05189a2a1213cc091011a0dfc6c8415f80ae04e4334869320da057c38d420b827219a4125820b0d6d092e02b81390cd23932105c66902724a7402b824103a208e4105827f126a092c3bf87031d3e1a6409e81331a79092e33486b504962fcc09b813309860052125c6990e26122c289925520bd082e0e883a90511073602b81cd1ed22a220e6c1cd14ea04e43348241180e4a740e8823900ee2a6409c8c07041a082c475809925be29f20fec37f038907363b58a7500ee2a6409c866900d2019c032804d0092012c1a992690496073413c81fd041509e6475809914fa0ff45c9424b80960134032806700d2012409c835324d201dc54c8927180e2f3c248820d1cbe082c53e806f11d50736025804d00ca019c034804902720d4c934876b14ea01dc54c8669039a083410588eb013229f41f08bcf0e2a390409d815e8417079c048808d04960dfc1be8a950fe629b20e6c139180d015e53a8669048201a40338065009a012402581db13b20d0493482070416488c0e681c9055e015c3a88a9080af01dc54c81390cd20244049871f0d9e09e454a86b7251e1d543c0879f002a26cc02b8d4914f90d4e399878e868309044ec8a7502720d041a98a1915210d4e53a824113b20d040ed8077153204e43348091012609e454a8f270dae3d940e6871d0d6e4a3c3aa877d0f02285400a87a11366313c02b8e1d14fa0f946a443418d1e01dc54c878f0cd209041a9801300b22dfc8ee834086a719a438a87190efe3e821a0c04f14f909e61bf86d304f2294a03bc13900ee2a247c889e303b6217c4318a9515221b4c0b98a7506fe0b4e3f282799822) (ReplayFast.packedGroup 6 0x2a5402b8e5314e10236025804d00ca019c0348049062a49a404686c3151a023c54284bf0d7e03ac93a408f80960134032806700d2012418a9269011a1b3454886c3151a015c0d58a70811b0244548808d00960134032806700d2012418a92690fca270c5b9808f041a03cc53c80931aae44f43aa809914fa2a5c7628a9d0836494204cc04b009a0194033806900920c54934808d011e08340498d57227a1d5407985e301222a443f289c316e629e402b8a710132106c8ed83511d460bfc1fe8a750e5a058462b409981222a448028a9d03522a643fa809883530ffc6a8409980960134032806700d2012418a9269011a023c10680931aae44f43aa80f31d7208fc04180870bc60244548809907ca427c62887370b821c5c148888a8133012c026806500ce01a4024831524d20234047820d0126355c89e875501e6178c0488a9107be0f6c4f987dd1cbe1cdc72087390e3612346ee8fad0b05024e0488a91011a1f944e18b73011e08340798a79011a024c53e8a971d8a2a7420d885718a9024e02b8a710dc20be417789270ed619a40478229045a4a6c84f80631d02439472f8137086606a481e8e4281230234025804d00ca019c0348049062a49a43f289c316e6272c5de89b70122024c0e687a50eaa1c7438f8a9906b62a341b4808d01e629e4047820d153a2a5c53e83ff0eaa19a404c871486d3023c02b8a71045a08340798a79011a0da420d8ec5086a29f21b4c08f210a21121adc04b009a0194033806900920c5493481cd0eaa023c10680f30d36331454e85e30e2a19c48ed8bb0869312fc909431580ae06f453842a38f561942144c6ed13f107be2f3853a811f015c538808f1db22a320e6c08d0d9a2d2c60c8a2482bf0ee483184ad0cce3eea080c85525a235143bc852a816f27cc04cc27f176e208a047c08d0122023c049809914fa02dc54886c7169e272c4e689b7130a1e8c3aa8757153a241c21a883f108a213442c85f715322a142e28636816f166402b8a71011a02dc3f283150d862a1454490430e9241e47b540b780ae29c44e289c3189e307c18a8a8510da415c821856f03de1d5438e8a9d0fea244405b882c81370be4144409980ae29c40e68a9905462a4437c8099138a0d24037886d02be29d204cc05714e2073454c82a315220be437c80f314f202343f283150d862a145449057208630946ed871d14ea29b404d809903de04044898f7715390d2602b8a7105f203cc53c806900ce01940268049009627144e1899100de307c53a839f184a099493481db0d862f5c38e8fe90eaa1db45b28a9c8547023402b8a710122024c3638b4f138a272c03789b714ea1e9438e871f151209be3798620839b073415183e51862104c13741cd90c6213454881cd153909be02b8a71179209bc54886f905f23344906426f81e629e4183808d0122024c3638b4f138a272c49189b70f4a289438e87550eae2a7448387ff04dd0a8e02b8a710122024c1518a9d109a207438e8349139626dc1ad8a910d8e1e921adc84d0df20be46538cf9256211da1a4c08d169e1f9454886c30e8a2a22151c0f314f202343fe842118460a8a1a0c6f303fe0cf43ee8ceb1f690c5602b8a7105f21654536828987563a9a0e6c08d0122024c3ab86c718362d3a0b4c13700c504e686780d321b503ce0798a8502720a22079c06500ce012c0348049009a03cc02b8a71072605a46ab831515320d0409c81cc868303cc046805714e2106c217843b25923a2454e8c2315221bb417c886d0cf10c5664180f381e604e641c81390f520b4e24f82a99c2214fa079c05714e20e4c1448a8501e6073602b8a7106ce0d944f780f9045636148c340f380960134032806700d201249348289150a04e453a808d083610bc21d92c914fa2a743fe80f31aae1b0c6118a910a02159c0378a990c2221b489f8647039a29b2079d2c9011a015c5388091012608bc1548a9101e61f944e589b7144a1e943aa871d0cd238a2154c393185d0a2602b8a7124ea095e07890870b1e225c127c54b2591072e1c686f31b7d04e602b8a71027229b42ca8a851d22413c00a92c921b902361b7805714e2023453a838106ea29b453c80f1062a2d4402284b71d750236046815e837f1dd4265410f8fea21b44e18c1f105e106c61d81af139103ce02b8a710d9a1b1c5448a8d028e095a046c08d14f20dd41bd81be811b015c538808d1c32015c538838114ea326c19a408d80ae29c425b8e9116a2162453686110702005496490dd14e901fe179922480ef082c41c405781e62a540e5806500ce012c0348049009a015c6ab80770eaa024404680f3152a1b2c144824f15321f944e58c6904a6085c53c820d0482043c1c58a7500fe07dc399866314fa0c4c2178eb91bce1c4c888836d01ee0a142798014821f0aa4536806500ce012c0348049009a015c6ab8091011a03cc54a86cb0512093c54c87e5139631a4129821714f208344e688bf05a6076c04782df14fa07dc53a830b06ca0da406d810f017a391216fc31321310aa60328067009601a4024804d00ae355c048808d01e62a543658289049e2a643f289cb18d2094c10b8a79041a0e545378f1714ea07dc53e407780ca019c02580690092013402b8d57012202340798a950d9601dc144824f15321f944e58c6904a6085c53c87f5144217dc1068bbd05a6)))) (q (q (ReplayFast.packedGroup 6 0x29941248a391fee494c3458d4a8493059451e8a5504ae272c6348033006e00e453086d104a2076c12c8a41000a296407e8047097e2f7c5b190470c2a42ec8af907b1a220d0a0b2c03914c2001452c86e7062a29740468a550d9a0924520800502ca296212bc03914c2001452c829105a228f412b8a51062a2974366849314a90c5600281ab14b1095e1688a3d0072095c53042d1852200e453086d1011a2952148c0390fca2982124c03914c200d45328005049229620e6c03914c20dfc0e68a3c84931f944e289c300de2dcc5248e632355073601c8a6106ea0e0452282fb1471024e3089294806b001452c803504921cec01a408d800a124c52c4035806a342452840358072298401a808d147a0e0c1bf8379147229047818a44811b024c04682891471023601c8a61000a29641bd8381148a2904207808c806b00e45308035148207348d5891718d2096451e825784ae0a26002806d14b1096652a803914c21b4464f40358072298452a8257081e00e45308037006a03548ac90ff05fa29141aa8c531bc229744e78b4a839b00e4530800514b2165479b8a388353001452c8161897e1b9c1c98a9b16ce34dc96e40eb897e198464b86d90f0e1aec8759290812700143738a5880db1b9c25f80ea8073001452c8ee5039a1e340028a59000f1b8c4688d7a800b001c0028b97000e00e432a90d314a900e6003800523a6266c4d0899111e200e40368161147a024c64f837d1e1228e20b0c06d23a626846f0800702c20dbc1cd91aa82c3001c00287ec80db001c0028a4104b2001c52091d31342001451e806d19662912036c005000e246c51c8de111e200dc019803506ee0d54128830703b6058201cc9a11bc223c40038005006e00cc01a8039148231cc51e806d04a2076c6598a4506aa0c1c0b0ce6501fd01b600288b9000d00e64d08de1000e00143f6836f072e46aa003ca61000a001c534803900d71db40354039800e29a452e86c7007201b451c87e506f616545228f2f14a101b60038a6914ba1b1c01c806d147a48fc1bf837914822a3c5224039800a00dc01a80391396270c5de8b730d4e1aa43eb875519c220fc522841b06b101b60038a6914ba1b1c00280370072011403689cb177a331c35386a914aa194c3aa8f7d0de620f441f91330a320b448d9406d800e29a40368a4502bf03c42c68cf1236501b60b087e480d73df4958883e800f00dc01a806b148a001c52e8353052226841ba837b1bc2290451c903924a62922003c06b148a057c51c837b00da28f4365800680db0dec036828914a9057e0358a4502be05861ba912b1481057e01b80391b1e3c8c52a406b80d6057c5a884ad096e2f147dd415f94aa01ac036836f16a212dc25d883925c101b601c80371b1d01ae01b8039147201ac51e86cb070601b4520859514a2057c6c78a5482bf49746108c83095a3dac86d906f14ca16042e08201195a389c424406d94720e0c3658a390b2a294418f80370072363c3f28a55138a272c64184ad1ed6313c5de8a650b0238442e08b7923a64ba47ff8a490ca62832035ca39006e00e40358a410702363c1c3406b80d61654528904f21e501ae1c6830b06ce43744f780f9002a03dc26085950b1218445284005806e00d40d48a61000a29040af806d14aa01ac432885914ca29a43fa875706a60c544d08bbd06de37844f5882f105a106c2fb8161147a37e45249039148a310486e89ef01f2461a0b0c38306f20582035ca51000a29040d4806b14c1095e2ca8a3880db001452081a914c201b40af886510b229943178a6882bf001452081a914c22974436806d94a201ae2ca912b147100261cf83410dda07fc85d874709561a62003c037006a1f944e589c3177a2dcc84191d2800b06a4530815f14d20014363885714b900160af8a690352298442c8a51000a1f942ca825706ea0dfc51c8a45147a10ec8908838800b01240af8a69002629344268a650fee216452885c510ae29740368009000e01ac00289f1138a272c627895f01d22ef4702914f1c76474c3928fe511021f544eb425782be29a442c8a51035229843f2859506ea0dfc51c8a4504ae28f20afc1a914c2057c1c0837506fe28e4522836914790e1e0de8a5486a700dc01c835286d32d4412b835b896e20e21a9c6c7248d057e0d48a61006e00e46c7831514aa2974436886314a229940af89c51386008c5b98a491b8646aa0afc039006e06a45308d8f14aa16543f28a390d7e1b2c0af8a3c862b06a45308291806e00e43638757196e2d3a0d4c1a9039b21a452e41a9852229a40e68a550c5e06a2148c1cd14aa00dc01c8013108e1efc4278a4d14ca294452e86c11ae639d20e6c86910d62cfa0d4c85f14c9058651c8b4d148903ce8d58a408133023c83140938126297452a86bf147a327c6be837d0e3e28e48d78a6481271afc37b8a3d193e0df4434869c81231a5c047c6670cca3eea046c30b045e439c1c690e31e6247ac19f406999961ffc587406788920f746fe8e8702790196143827f027a04cc276806280af417c52d404d835a40dc703404b88d609ac1368229211100be01792890e2901260468a9500ae29c41d68049138e2a72024c0911532015c538808d152a0eb40248e5d152101260468a9500ca019c02580690092013404783531aad024602b8a71011a353c54a408f811a) (q (ReplayFast.packedGroup 6 0x4a848918b3b11d2292c58092bb09ca2c6c4f386ad1b7641c4728882d0eaa477428984c502261622357c6dd19560cbc05e858119021abc0664555895a0262167c41d0aa9099e16782668d73072411d4513a21e4772264c51f0a2616da25ec665091a1a42230c1631dd1100621f8400880b0e8482a41a983522bfa08dcf4d02362fda03cc40f1dc20c3403c846122a22edc13f90b3080a116c7e88cf288c30c34770873b16da1d0475a80d70622116c780805b1bf501e62ef9097027601e45c341479f0a4364618411b8eae3e3a088cedb1d8e2c0a025cee10f16428c684804b22a20ffc5db85f10bbe21c413f81111cbe03241af83db08c2116c08d4111893e12dc3378def0b0241443d0811109b1012e25e804b15a22bf40a384b70991051e770878b028e034c06488710d71051e8518b03028e2bd46848af70bf61fec7e68aff1dc21e2c2bf887106be2f7c57d875714420dfc8118abc89932d4418e44bd9a1212f41d5804505422db435c8871099219bc08ec0c906be047235cd097193230c2264c5f110e241442648581023a127c1af44c9819212dc68d44bda146342401042a181a6218a0a3c5df22e647cc84b84ef186101365b184bf0c3e44e2025cfcd0d7e01340a183ab2256012a03fc393028e08bc882404d8cc61cec7c88691095e129c61889b917723e141508bb68097011435f8d091dc23f345a08b490096132427092a509be12a425e8015009a06b4114807f2172393a264c6b9099212f45a3905b19491ae67df86690a32150c3c790b50d7121e63eb8303060a1a0400890c690eb12b40478db690e317c45db85df04fa3ec242fc37f10bd218e1d58b6a8ee308fc2f187710e29218625e856509bd217e36881e71859146e02283990abe0054115885f00c612a4270851b0af503b60768b528abf01141cc855f00c6309c24f885f044e25ac75d485f84d20a9c135455f8952157c270485b9552225c572484f888e41c241dd123107521368b685670ada30f400a484780c20bdc13f8fb1230920f63858808907720ec6508b0a907728542ab878d1076455450a90d3160e3f34587862f1612155c7728a010dc64b1422d8467097319a46fe8c490972477241dca1521a62c1c7e68b0f0c5e2fbc58448218eba0f5a40ed075105d205670b86b68ff312442608a7e8fe7332c4008ce90fee41c43f98c8519820f741ef8ad315ca1f7472f828506ea00545d592cb21bd1fce4008ce90fee332c83887cf07ca20444ed8817192619f45a5849921860dbc422883f223a25dc2ca83f915522b4c78b837515c91fc65c78e5e8fdb0c346eb47eb879e238c10f47c586ee2e2a3dacc311bc51ece61891528f63066c81747a9907203dc78a47a199be18a23cfc0611cfd1e5e0f891c0874b0e94889478f8efe1c6a3c5c813246a2db23c3c4a71cbd1de633592a88eeb2fa48af475188963dea3a4c311073e12bc4d1474781ae32b4725806289fb12b4331914909f91d0e0cc8d108e6319c438c46b190323bd4422836d071a1ac411d41e383c60fc46d341b983e206e2385c15b0a011c1e7f088488e0b2ce4593913d165d16b62d685a90c2e171c1c847039d922b248098aee8a0725bc4ed89e90b4e169469d85028ddf0f2c1c346e9958a18bc561404980921ba2372c04914751b660248ed28daf01248a54571809215c2002c00500923b2a1c2c049000a0e12367c005009232ba35dc049000a485a18bc049062d140e0248502853b012414e46b7809226f235ac0491e7d1a9e024800521d11a860248e308d3b01247994699800a22a2349c049000a25f2347c049000a3462345c049000a44ea093c0050092049a343c00518d908d60028049046919e600280491209191602480051ba1188602490928c3b00140248f588c3300140248ecc8c2f00145414613800a1fc2306c049173d17960028049149d168602488208b3300147cc4539800a3c4a295c049000a3bda280c0491fa5130e0028d7488d7001475b444f800a012445e4011800a004220ec00510e9105e00280491a0d104e0028878881b001443843d7800a01245ad43cf800a012445343cb8092001445143c5800a012444143c1800a012444e4075800a012403a43a9809222021cdc049113d015602480548723012444d438f80922e0a1c3c0491a450d4e0028049126d0c560248b6085d32b14561862f158d0b463a1881e858f0fe46a442919a3a14547d842899a8e2bfa12cc2e9165d095e37c84d684a32ce457f8b2b16462bbc32a8ed484931c6c2a392c0839b1ff491c41a996822cc45958b2315922ce45778757042e108483b41138352044c13341a98e36151c31492c10106007411c417d8cd619b481e406980d245820b2cee90b1d0296024800512460c1c5b28d3b08423ddc6828e9b0a7222f403a80a511f641aa09ac2c720b103ce138808d87820f1c0a7817c807300d48ac4037896e2efa01acfb501aa04d2019c6110c2a0052002c033007229840028a51039a29048958a3907060dec51e81a914890016019803914c2001452c8595147244ac1448f371d9100ce01c8a61000a296412b89c316e600cc5288595147244ac79b80f2806702340b28a3d04ae272c634803914c200dc0198a550da2094c16e824914aa00d4532800514b21c7c52e86df0ed637b2124c257139631a40b28a3d04b229044e28c4f006a) (ReplayFast.packedGroup 6 0x4c406e923d0159100e5eb86df16110f461f290bb101615b438e916c87871ca41c74357867a2c2c17882f710da15bc019864f036606bc031801509d612ec2a84341867a2c2c436883b161a1afc13d82f9157e1b44583856f16f50616156833d16161e8441d8b0d085239a441887550bee061413d82f9157e1b2c801427b8d7e0cf46f68b0a830b20ec58682ad067a2c2c3d0842910620614734875502ea089c3f289c316e63ddc1ab8af5041a0d0400a8431050a09ea1a0c2ad067a2c2c3d08429106217dc2b3913f1552021c0c282271eee2bd41fc83571cd21d5443683411612085c55f82f9191621341b1c1b31c810d0633480df25d50cf641d8b0d12162c44156822706822c2419e87e51386307c400907106c60f0c20d88310bee2bd42188433252a00521b1c36315ca20ec58682ad12162c44113834116120cf43f289c316e62004838862b076a3ddc0c580db074206d448743c395ea0d04584866907f237f43cf4167885e059a1b1c83b161a0ab44858b11044e0d04584833d0fca270c60f83d11cd21d541e18669086e4b248788e5b1a720d8c8f4433d8f1a20ec586833d09a10f4620d83c3a1ce03121a0c90b16220ab431785d9160d0cf641d8b0d0da62afc1cf8340855b3424587424b96c62f7c2bf861520f5062e57a8b73183e20ec586878b060e34120b3cc4108063ba45b440c5871603145548dd90495031641d8b0d018a1654582411787160c2c964847102ce062c52b40c587160c2c75a822710762c3442a80c517820f0c19e8047193645943ba8063019e468458382a7093e15ec2e08b5916161b748b6902d022e4b1a062c40b018a42ea113c83b161a0dbc04087f3044e2afc1c1837915522b9406a8dd918b60c2c1e182ad1aee42ec83c8d930ad23962113c0810fe620ec586822715ca0dec55483a581aa433c20583a4844f0204185874901020c2c3f983110bce219c113827916220f445858b070c5e2c2482784ca87a302043f9836f10762c3401c8aa906f60e0c5728abf06160c442f386dd10da14ec32383d108aa27bc433cc5d0319201619d857e87a30c2c18882f908e64b245f883d0807306d40f790bb0071043e3aa810e84972aa406a8c5b0496462a3f9c0810fa320ec5828b0d225605da28dcd95178d03b632a8cd90d75020641d8b0d15a60dfc1ba8381157e2aa457282a101da020458581ad0dce1bcc5848b070c5e057c58841ad854203b428d40818df20202076c1ad01d904060808b108f3f0c3453147958ca61f7a34ecedf079d0c266c5830906a1141692e8f6721b50ca64858b10864f20ec5868b4f138a313c3638a130eae244451685070e15080e41d8b0d10022c142ca8aa9095a3dac5a2879f011e3844569806320c60fac29185150de62bd4101869682472c141f2812315a620ec586859500722aa2091c655160a20ec58683eb15ea048c672859506ea2aa478c8ae4824718bc58883eb15ea10d441d8b0d0caa2c146768abf07e20fcc1f286c70f1a284c193832306522d3c4e289cb139a273c4db8bbd069626143d385d31bfa048c3d2850508d61a741c88175100a250c3f9849d08fa02d4058902302ef16545544123932233b43c682e30d6e1e5447e88ff0d0a0f2c1c2869d02ea1f443f98123114205dc0c286368ba71e742e986b690c713442498b088f431e84665485590023cbc83848538d862c1a3dfcb0700262c9a3c3c31921351bc63bb8bca8dc7199c82546ad8af615fc2548da089730a1400a445b8f0e2e32161c655198e0b0c3f543ad8d5a2bc486984b915e61efc573801315ca116c5758ae9075a2aec53d8acf03ce2ddc6258aec8d5b12e48518af289731bc4869845b15d6200465091ee88b724641d686e314023b941d1846708b6214c56784b90d590eb672983ac8de33f3457843ad875a1bc43f746f79f9618d2378c6f70de20eb44e38c2b237d213e256808e8f43200483888550eda213a3ccc9c5021a1914569478b95522bd41bd8421060e39ec002474d85fe1e622afc075120502062af808100291b761c5856d0ace4b2496346c18e9a3662357c86d0dda0be49458fe88d5b03fc0278a148a2717ec60f893d1062469c04b85a702fe1b3a255c0b90c6d073607f8a15000e07321a0c341129e12ac85d439d827a0f72109c75f0426358203dcca100f502e663083cb24d901ee05c8e53017201ec6b341b7893a1a0205cd12321a6155c5658b2516662cb43608759017221dc6068af102262b7a05cd1231676434c03d8557008e2b2c05c8b2516662cb436086550eb22c6c0db89e91ab23f7c6b18cc509622bc4106858f0b122ff41cb82df01f2459c314830b0a82364c7418e851c6e459407b43718ab601544ae40b98aae448c8698b2516662cb43608759159602e456f919b022621ec57841138caa37046b140b99596448c59d90d3164a2ccc59686c10caa1d6403d8ab5124a3a3c5788377042e358c4d08de1152e2c041868e87019e479a03dc07b01723bbc089839d06260dc21ced1232336219c8b4437181720e7444b8b5101e2373478e411381720e74869830b01aa316c1258a1081732b2c8698b2522462cec5788113165a085c27288e9163621a45998cc513362ef44f581b70172340c56f411395e24a8456f82ff15960dc48698b2522d64aec35f912311d2292c58081131a86194c35791dc8227))) (q (q (ReplayFast.packedGroup 6 0x21b436a856f0f85062e583818b01d2031458580c1161e1e84113886d010200c4569862b142615bc82b8abf03ce06fc4e289cb138626446278cab00de31a460f8b7315ea37f40fe8b11249a3a5444c825d04be11dc16e824d053e1c7441e808a853f08346fe87c313e61b7c584821715ca0c4c49a80650e2619bc05a836c84bf20ec58680c1161e031458590570ade1e84113886d010200c45698a13036a06cc0d78aa91c82005479a87c907ce1dcc293838f08de018c11d83d709d6435c7508ae50fba0d9212ec86d05e2305c1b1916c83fb21b44219265256506fe0188ad3107607f4586418b818a2c2c41d8b0d0da2062a0a8c22710761f9458640e9818a2c2c2b783e5018a2c2c43680e90e3a3f140a88b07069a06cc3284151818a2c2c0a8818ba0ae2afa0a8c0c51616030458787a1044e20ec586803115a61b440f389fb0c4503a61f280c51616030458787a1044e21b441d8b0d0f861f2435f846918a2170432840c18102031458580e910da062c06081510c7e1eec23b40c183160314585886d0181062e0628b0b10da30c42f6856d0e961f24234865081d321b40748c310bda15b43a5864d08d21f22074c86d01d2054466887bb1c3d05462b6886d207e1ed43e08b6e81d321b436088250b5e3342062c2ad00622b4c509880101d22c448388151138a1e646278cab15ea062c4e980c48317089c1f9880b02d31c7438f8b0708b631f2062c801018a02040188ad3142641bc0a889c51396270c3cc8c4f136e307c5b98af51d72062c38e871f160e198c3898715050a06fc14f880d07ca01941ee8e5f097a13cc5aa80150d2e06bc85f825f04ba11c2032c28504fe019400a84eb09e605a214fca130e4a0e1c4bc838f100241bc31585c1053e01cc30391a6853f0f5c2938f0b002906fe142827f10762c340ba90d7002a2b9427584f302d236aa0c5cc4f13222004837883b161a1e340188ad30c56202c404810f0eae1d743af8b090cd20a7c2838db115ca435c03a890303160b8c0df87a4831720ec58686d31d2a062a14fc62b14261c2a087c80120de20ec5868227142620b4734829f071e043c4ad807311ce491214fc83b161a089c3c68507064e218c3cd41bf89261342087c187070e0e3c1e588ff0c2614b485780aa818b3424587810f02a2031432181bf0c7a2d8a0dfc83b161a2c441138553161218bc3ab86c7160e28b438e86630e2614f428888b109f1054641d8b0d044e1e345a78356818b0544584810f16223424587803114261e6457a89c5189e41c40408669037e202c1f280c5036606bc14f85610a3a3f6a14fc06313ca09fc29e84f900360f7a062cd09161e043c83889c5189e202c1f2815116122c4411385530f1a020423b8c97018906fe334871d0e3e1c4c583853d1f4221420a8c10f162220ec5868d09161e00c4509879915ea272c4db8553010218bc3ab86c7160e1e6c3d1871d05ba198c38987150a2209fc84f8e1f00c5043e6848b0f01d302040188ad310b24acc08789c501d2111c57a410f90762c34113878d169e043c5298b09045a2afa056c8651862449c23981b302a1020641d8b0d00622b4c056808106ea0e045878ae51552219496481b50bd2445472c40ad883600c4569862b10762c340df8b11053e2c3c83880ad05922c2c2b392c904f62b9457a8d0f00de244c4f390d71a0a0012164c83b161a06fc588829f161e41c420d803115a618ac509878d059102b61e881bf053e41c4588841b10762c340568b0b18460cf41abc35716110f4641d8b0d037e2c4414f8b0f20e2106c0188ad30c56284c4368b0b0593308c58482c906af20ec58687e5192e134219ecb0f083600c4569862b14260b264e18799183e2dcc57a8e69085e1d7c57282ff1d360012056c83b161a06fc588829f161e41c4056841b00622b4c315916d0f961c7435f87e5138a270c6278c1f16e61bec734842f15ca0bfc74d8e3500090a7e14f82c914610b2e0d98b6c8593219461884550bda194214fca310ad230c213dc431188906fe20d843b086a2bd46848ae510762c340188ad3161e03a448992ed1a55043e41d8b0d1616294c5a787e5157e2c2477684d0815b0b2c056810f087e158c00a410f9622043c6418b1110762c34056856f1616043c20d90711846325c584410f815a154c229845f0ade031658382dd10762c3458584d10fca272c4db87a50f461c7438f8757161e2c2441286690e2a0a7c6cc40ad815a0b2c01940c18d820302056c45d08be193a018c329067a2c2c15687a1044e20ec586803115ca1b7405687e5138a313c06282f9021e45b41e88363191503161568031018a2b92056c33d16161b741c5886d10762c3435f80ad157e1b2c3688b09160e198440d82c90de210e496340ad867a2c2c41d8b0d05f209ec0df8b090012214a018c33d16160ab4113883b161a02b44f48c930fca073c55f925d20860d340188341960e1b0c58441cf90762c3436586d11612062e2498b06830b0be41cf847282631b2c3b58b08815b0ab419e8b0b0f4202b43aa882d0bee21b42b78d53139102b60c2833d16160d5c2b7883b161a0ab411383410fca270c19e8b0b0f4218ac4e28c4f07a2073c0c5830d076a2aa443687cb22da1c744248e1d015a1ccc58340ad82b6264418f8a130806076c14c86a107ea1a1449487d50fae196432b88c1081a) (ReplayFast.packedGroup 6 0x8a207dc019021a10bc07d8111160d03ee0e88b09021a046c4e18c1f13962ef41438b110032106c0c68b0b106626ec2fb843300f2012c25880fb0b21046e08681d1161219c441d8b0d1b622b9412f8111160e1b0c3f24111803219c439d88711fda15ea086cb110032106c0e88b0910762c3457a8147160e1b0c0868b0f022227a464987e504be4074572411183a22c2400c841b16222bd40a38b07021a2c3c0888031106220bc629811a821b20ec58686c300622c145098801044e01fc3f286010bfe27144e589c3189e2ef460f8b3d0491006641d8b0d021a2c1c0e88b090d86006458782270fca272c5de89c5189e26440ca86710062058c42287550eda3724585820d0e3e31fc84681db02461e1c7c54163821a2c1c0e88b0900322c3c588907102c63a3c569416390762c3436182270fca270c60f8031160a025c4e58bbd138a313c509889900de38ec57a86bb0c0247d200cd01d2146058c4e18c1f03ae2c440e88b0915ca06345858f4900322bd20c6c6710e6a21c438c87150a92222a0b1c83b161a0744584810d160e1b0c0ca8031160a1f942ca825f10b5006675c8dfd1b5a46dc2048018821b06540e88b090ce2073c0b18af5021a3a34569410d90762c348518d8d161e2c2c113810d1119058e0e781d1161219c400e883b161a0c6475c82871bfa36b43c290c30eda0f940b1914516162fcc0fe86c7052212bc0c6869715a6076c0f986b91b4e0db457241cf83a219c400e883b161a051c57a83191d720a1c6fe8dad07ca058c00c8bf303fa020c8db829100c212bc0c68eab14322b4c0ed81f30d721afc6d3911115c9051e5888edb039e2c3c8ec8871028d073e41d8b0d044e073c4e2829f8fca0a0635f89f8839f089c41d8b0d03a22c243388031160a284c627806f15a6073c3f289c3183e2dcc6d180970e460f2c3068b0b0e66324455f90ef10322b92124cc4f1f361aea0e7c1d1161220ec58681cf0d862afc3718b068453418c5834195845237f46d6819502c60062114c22903a200c412492b70a9e46dc314424995ea1d542fb8671003a27243b68b110a42279c6298b0f00de472c56942298ce20074292824883a319c400e82290efa07447008249050646ca0e8c2290efa19c400e81d116c5097e41d825f161908a61148b6284bf0dec1bc837515522afc569840f03e21012114c0310ce2007412f86290a9e152c14082491a7208a4133425f83322f7a0e8c2490336074414090a484bb21147cb90c2831b3f5c25786970676160a098c20b0d59043e105818c82030f145ee40e9850a0c4c5d1846107c5020641d8b0d0da21b0c55f90d1161101fe41d8b0d20de338a018c83b161a02043aa80e900fe17dc0808b11031600c44328639161e41bc1138a211ed61342018c03101d220ec5868101162201fc2fb80810eaa00cc16b82cd021e11e423b836f144204441ff9070806303a441d8b0d02022c44040807f0a9e17dc3aa803115a606d40d7863b15523a7c1c0810f144204445459070821f2c2c41d8b0d0da61b1c2688abf161219845f5410180fe4284040407f865200c4040875501d234245878b0b02021c7c583866300fe41bc08781310e4e1c9412e829f16121e0412f429f844e03a4585883b161a02043aa803115a6284c3638c23169e288462881871396270c1f989b7177a307c1c7838711fe3c6457284270c260f2c3d18535042e02aa12fc77f19a909760878d09161e040401880810eaa03a4585871f160e198c03f87250e4e18ac50985c10a0222c40a581fd00c2436a0fed20f177104c6018808101d22c2c11387550e3e2c1c331807f026207f45838663010200c412e907904fe475c1ef85491f424b6a12ec5e7213d07f60748b0b0e3e06fe7b58b06826320ec586841b04f6308c3bf8b0880ff089c585883b161a2b4c5098af522aa01bc3cc89e70fca2d3c5b286bf161201fc572410f90762c340188ad30e3a04045878865021e04c41c08aa9036a17a4325410f8e3a040458782cb021d04c638e8101161e03a441d8b0d0fca1344685874e821f1c740808b0f10ca03a4585883b161a02043aa89cb136e30d432685530f36320c268410181d22c2c41d8b0d01021d540188ad30c560404363900282031fd4113883b161a21243f289c51396270c62789b7183e274c40583f3021d03a604080e90f5606fc58781310b8204042d78e40820302042fb810116221dec2da4101810203a40df8b0f026217043d0822710da1d5441d8b0d0546040451041bf8f561eb4436874b19a230c42f781b308ee19340c5c2d90336153c00a41318f42089c04080e90f561eb438e886d10762c3442481010ca2212c3278fc51eb6441c23b410181d2020441d8b0d036606bc1a68777068103a641d8b0d0102410c55f813101d2165c58790430ade21b40188ad3020227140378af520f20bdc1fd87cd0dd6211a080c83b161a00c456990431e422afa074c83b161a00c45699043157e0dfc07487e50b2e2c3c0188ad3138a01bc57a80e90b2e2c3c3d0883b161a00c45699043157e0dfc2b7886d01021d54080919f0c8d03a682181cf157d03167bb8e7b01ba0c52060c2ff1a0902060188ad310762c3404080c51616030458780e903161abc55f87330cc606fc58486cb02a227140378af51bfa27cc38989d900ca0f7472f8b550d2d06fe0628b0b0316)) (q (ReplayFast.packedGroup 6 0x151c5fd883507b23a1a02bc0af1d72015c11387dd23fa397a113ce8724aa0f8a02bc0af1d72089c02b8e8701620f8a02bc0570fba397c38d848d0af5015e0578fad0452018c11a82b116da39045f983db07be1f7477480570b1d08d684f89f2844f15fc11382298a46145438b4227815e15fc7d68fcd213e0f6c4f98e5f1c8232042c040b589f23e8428a8582815f02bc1ea8c6b1d0e495409b80b501623f3413d857f202e33742fa40af98d6089c057845708a1089e21a8a151f9a01ec13d822700323a1c33784f307a61c6c38c878f0eaa062c3b785430e3a434c4478d2510d61162057c219075a10d450a82271f9a41c413d82290836397c8c091dd07c219a413f80af0176036c80b8063046a433c6509033218a30a417f83731b6508d61d784e50fde06c473c8e6c815f02bc2c6854b23f108a61868e8707f238b492480ce844f09ec5fd84f50bba422c2df909f04fe062c1f087dd173908661cb820398ea0c4c7438c6b01ed07f671f806283af19bc3d441cf81fe2bfa0bbca15167105a65db813082a30e3c6b840a58ce22a1a005cc87060e0294005844e82371994978401180222322088d1b3108900c6182841280330064584803116c503a63008f45105902060f3924c80ff10d4700403180fe20ec018801916122c14586859506922aa203fc081033605d404285f7107600c40748b0f044e0064584811b15a62c145868a13160e05dc0a889c51396270c627806f18d2307c57a81cf03ce19a40eb8b1120e2409c03f924d113238ec416811107361d543ae890312720b94215824d1b4e08341f2910f02d1075e3138080839f020455f81cf0c4e2c420e7c11b15a603a4587817702a227140378af51386307c5838081033602142fb8019161241bc41681110eaa1d7458582f90dc20bbc740909f02d105de5838081010a20ec018801916122c1458686bf0da2134455f80e702ed02062fb883b006203a400c8b09161a020458890710c52149c26381cf160e044435f892709a1044641d803101d22c3c1138b0d02362b4c5828a1302a201fc51089c513860b14627806f183e22648138e3b15ea0e3c08883d6839f00c404086290a9e006458480871795020600c8b0923661e2464b8019161246cc3c4883b01d22c3c08d8ad3161a2c1c0e7806f07d6271408c8151157e08b404041cf80322c248d9843d01d22bd435581bf8cd20a147a791dd254649c400d85170fcd05a66fe8e5f07ba0f6c09e828512c9048e28a87128033006458780e998a620ec586811b00622c140258176813f1a94354865b0969006608d8ad310762c34400822700322bd4034830100de0fac4e2815101d21b0c2e086f7160d006641d803110022c3408d8ad3160a284c04f8b1120e2006407489c51396270c6278bbd183e38ec04b8123160e226435d81119c660442091c0191ed503a641d8b0d02a21b0c0df4019907600c45828b0d0b8203a42fb80190b2a054455486c30b1a49645834019813e2c440188b050b8203a42ff8601100241c400c8b0b10762c3408d8ad3142627144e589c3189e2ef460f8e3b1012203438e83f10d7636e458340e9813e0064585811b15a603a4088cae500622c1441d8b0d0b2a3c6455440e9900241c4588883b0062089c5828b0d05fe03a42148e3300fe27a43618d5d19262c1c73d8111095a023c55440e9907600c45828b0d0b2a2aa4074815102221b0c4278b0681d320ec0188b0d160a284c4e289cb1386313c5de8c1f1c76202440680970e3a0fc443a86bb160d027e00c90051615006608d8ad3013e00643aa8757162203a417e82ff15ca0e4c6b48a73210a4322074c11b15a620ec58686c7044e027c0b480e901c6322462840e981d2046c569883b161a089c5a789c519561b1c42481230b822c1c33186f3095a303c1dd869482d300c40b488030246080c5834123844e20ec5868031169e27144c8812282d3046c569883b161a1b1c1138031169e2714627809f0482073c4e589b719562c14509832b02d220442e686330ae105a641d8b0d044e2d3c4e28cab02d1073e01881fd1609006604f824110762c3408d8ad3044e00c45a789c316e6272c5de89b7138a32ac62786c7160a073c0e881d7003207f607488d483af274c1f88293146907462ac82468033006441d8b0d0d8e089c50983910d6e0adc10c82b90d4a1f5c32d835108262b9404e83131d0d073e41d8b0d0d8e1e74074c71d0e3e2c1c3319148813f03a410683b5157e027c5728313085e00641b68e8701ed03a61da8abf013e2b9441d8b0d044e2d3c4e58bbd0d8e03a435286531b6103a65728313085e1d543ab8b112192073c6fa862501d1073e217883f18ea119c086409f90762c3408d8ad3044e00c45a789c316e6272c5de89c519561b1c5828a1305fe085c2f281e306a20d5458381830032198c1a98dff18de1f3c32d8e2b046a1c7439283910826027404f84a713550656213900c8247048c442418d87f20c341a1833f073e08120b1c6710cde1c442a3854511be1cb20a3cf75144101ae42b806a823700c43e8410d935e432407dc2852365006600c8671003a00c4582883b161a16545548b7d25b21e1414192c08033006420d81d1161219c40188b051622043414380fb161e41c408889c51386313c60f8e6923ea1d5438a871d0c5a2442088c22710762c343f286bf0d86) (ReplayFast.packedGroup 6 0x2104236819c816b004c0348e5f20e2005c8618191027a001c0099071002e1e0c03480190fee1df486184490162007c59291d91a3a3e846fe83e5165a2cdc3b68ce90d8e1a5c0ed81c903f20db495640b18ce219bc09e821880cf1c3c07d83de80b3397c1ce401f803e001c339801300321fdc83880170efa2cb459b876d19d21b1c03490c308921d542588da9177a272c0b38067016201640c880b48163001c00980190fee41c400b877d165a2cdc3b68ce90d8e19cc3aa84b10161059e003801300321fdc83880170efa2cb459b876d19d21b1c034830d0489019e009907100d2005c03390c2816b02d4578837507f22b7a088c01300d2397c8388017218603fe8a282872079016600980190fee41c400b8069218611241b780591ea22bc202cc00700b22cda07dc191219502d60038755166e0d9c1b6836f24d502c660e8da8803f004c8388017256e162200bc01320e201a407f801f002e19bc07d8714802f005c07f801300d241c472f8ecf2365005e07f8013003e005c034907100ca19bc058862523660a1405a871680cb1c54032871281ff004c838899d00d101661ba8c4715bd007e8ec871d002601a4838801f2192001c009907100d20c4c00c87f7166e1f3c0b38dcb1ad246ca00fc01300321fdc00f871d15e203fc003805919d2004c00c87f7164a2cdc3ff806920e21f4c3e78ba9002a0a143f681bf15be372c596837505da2d3c16d89c3041a2dcc89e835506a2060c1a940ff802601648388087022101660098069086a41c200fc01300d2347c8384017802601a483884351d71004e0098fd5039a005c72f9255050e19c400f871b1bce13d413d401f802601640e6801f00263f540a0801724aa397c09d80ff0e0216dc87c8dfd0562207a07fc671114a3c9403180151c2a3aa202cc7f500b1005e009801700b22cea00bc0070b3a004c7ea81cd0376090c27b866f003a050409d87cf0fea2cdc00f91ad04661c747208ce91f6e03fc4e289cb13222ef433e8499092e3a64258801713760a149518b2c81ff001c0098fd5039a06ec59b813b003e08cc7208fb7003a46b407f84f70cde05043f281d506de018413f89450a9e062c00b8e9f24c64a8c1b5903306ea46fa121cb250fea1efa0eac4f70cde004c7ea81cd028204ec03181d50b6e13242918ba5092e272426287f883ab004c7ea81cd027616c40318bf1046507360e680131faa397c12181d507ba0f84924827f0b3e31940cd81970b7e21f405d42438486004c7ea83fb213e13bc6c4908b1069090e0098fd51cbe090c27a870f07c647440c5858c848716fc0098fd51cbe062c1f18285231107360098fd509ee30dc2de908b128a153c337827f23ae0ac41ef8cdf05b2005a00fc0131faa04ec2d981cd24aa19bc0dd801f1d423f2200fc00700263f540e6925503762c9433785b302822cdc4e48fb7003e005c3c082d9231a2cb438e85230ea6090c7e2925724c609163f2831312e5090e3e789c5139626445de867d0932318a00fc00700263f540e6925503762cdc0a089c91f6e2ccc3aa8b250cde16cc09d87cf0efe1534596801f13fa126428f806323ae0aac157871d0cfa263c5ca899117b2272c4d986a50fca1e74106836f048a099456541cd800e16cc0098fd5028204ec59d87cf166e0c6414386711b121cc44e4871d0a463f148368b3300c6495c5928fb7055e493c5e6820d153e4a642a18b2d003e33144cd89910cfa126426b41bb828204ec27b866f1eaa4a0c8c6806309d2005207fc0131faa49548d68587093e27f201ec285088200f203dc3e503b60d1202bc2430375001e8918ca1000e092402b85571249015e12483a30fde1afc65080071ee6303459f912b218a01ec2ab8a15048e015c07f83ad02620c1c21081cd16522c7c562871f06ee3e4c3ca8968839b285402b80ff075a10841838ca1000e09247b98c0d167e44ac862807b0aae091c0e686e90eae39ba0e6ca1500ae03fc1d68421060e3284003824907461fbc35f8f73181a2cfc89590c50aae2b1c59082170f8a245c6ae8bbd13d2331c7ba81cc8493155c65080071f9a434c8198a150492015c52580fe8493015c85480fe848f015c07f87e10ffe1ff400c801302ed03363348ba72482131406683610b1d08d6009801882633ed44c584b70261089e19b83b082e316b42e185a882d71624098c7430b1d048e605847a815f099c86683de80af015c0578c6b024604c409b82188263127c7084123826231ac02b80af02d6018c80b81710246086672f870d23b9048e0b580631d0e128c276812282e302c4743866f09da2f0a0b5c0af02620fec0b2c27f07b60f7c3ee8e5f23ae2dfc24881648263015c37f87010fbe477424f8123896e1fc202bc0af1d72015c13f8285044e04c43ee8e5f079a05ac01f80631c22122c2c48033024505ae3898b5509da384403141239f9a048c2518c8116aa05c403188690afe05ac3f487b7091d048e2bd8e6d0a46048a0b8cfcd094632045aa806310d23e1c3db87e8826302bc75c805704fe04c4057823507ba015c13f817100c6147c2c08057015e3ae4113801904fe2edc03d87f7046a0f742e083e50fbe19a463e8e8704320eb405e8ffb019237a46509033218a0bfc175423580ae02bc75c8e8704fe04dc0588063257a02bc75c8e87016215fa113c28504fe36bc933908b002a))))) (q (q (q (ReplayFast.packedGroup 6 0x65a0f9c00706de07342468123018e15a40568563008a33d487b822d044a46fc135835e818f2a8c2468123000e011467a81b506de07cc16580c7047e0bb4116822508f22bac1af886523de09ae25b82ac847f00cc0da864f10ca01b411f86e3237d031e063826980da2baa0f9caa305ba16d482240c7808a06d4090819705e609ac8f786f30dea137c13484e100c607cc24580c684d721946cc8650832f09ac23c86f310ca47ba091c36f000e01140da812119ea065c0368aeb098e132c5f284df09b2132416586f30c2200cc8f78a9f05da219489b81228997001c1b785690ac6005495882ed05962a7c091c26b04c61bcc77e91ef10ca048a264c0451a361922263c007008a0dbc0da8cf5032e01b457584b70976161c1af8015153e4ac4176911b059609ac0f984cf23de2194327448d9546001c246910d0e7a1ec404d44bd82760062252c6c90d8e086213ac31f06fe0ac204cc6f3095a073404c8ec283b3033c92e81d904ea436a1b3d22b20360d9a1ecc3d907c6018a250c1af0eed125e0a0840908a10dce1b9813c892317dc228448f896e3eea244c42f178d1056256857b1f8e384420a8d6d00c21162225c7d90fa617ec4ab882c886f10dc1e88014888b0df409e41d78c2e0e420c9c48901d6064c22590dd0106021c38e878523ee09e41c581d71dc5064e075871d23660c2c11a8ce11d0e40747fd80f701761ac42c981930ea2111441b8545029201747b044899b2e03aa1aec6910d2e1bcc4ec42318f721382075c167121603ac118806b05ae0d7415b916f008a122425686f3011e2e42244c90b02ce2b54118806b15b60b5c96c80eb06ba0adc8b782ed008a2b645a7836f046a2b5c26a90a300262b7c05a8e7516ee34844ed81db0932356488d8263041a331c25884d924963efc5ab435d80da124c0a1916e846301ac4e28c4f12162b5411a8adb214608c456f8ad71c0a198c38e82d7037a12b496c86970f0a0d72075c90b01d61222246caa318ee001a244c06b15b50b760038859087a0bb423d40eb88761e340b38ad501d60b7456b823109121f92118c235138a428c6278e7515bd03ae0b3843b01d62b641188b4f09130b5c1b7835b96a203c41ad8366846303ac56a8235138a428c6278adf1c0a1c74331843b05ae225c89291b3045608c223dc36f19de2a8a237c31f07020b640378ab488db1e7428487a288c308b48c942d594de0b545a6445f8066225a173c3d308a502ae05582e684231b1410840038606000a054c7d901510ce6337833880cb0294032445b80ba4a0a22cc59d0be9115e2ce86288037167400d44558b3a13e20a4c59d029100662de801888a716dc00c44518b720062227d255003111262788018888f177400c44418bc2006209dc13b003105060a08018887f177c00c44378c3e0062204c60f0031100e305801887cf182400c43e38bb600621ecc5d700310f562ea801887a713d400c43d18c3600621e6c4f700310eee2778018876720040098e3a87632004009880c875f20040098b58862f1e3407d41138d8a044a108c00f0421000e001831681531f4c05440c186ea0302109c42704250e166968384875b1fdc6de4131a04e1a9a01ac035026101360268f2a87471fdc8a7439d872a41021ccd14d02cd0e5e6e5819085930b24697437980c21eca1b2d27d02650d8e37984da81cf1b9c07343618066461a1abc4371a190d263378dee86831b7c430433f8cd6443a163c30d058d0cf61898ba286770e2c52b43378cd2396a194c6f320610c9e1cf8a5e863719a47de43198cd24a8a0c5c39903150c5690a819085df17c464c41d98cce0762175c66d21810b76953816680fb01f40ff42db9f6e064216ccedd039d0b5e7fa8166859b478409642cba31e05da164ceaf02ed0ae6739812c856f2d0c0b342b186360862156c4a109110a8e3bb82a2831703c411790bd06d61f7441c84c5221e062c2c942ab8b7e0062151c6e119861f7461742938d8e1a92148c7fd1061008e69d802313cd001e00387028287001c0a14289800e1c120d4c0070351082600382088507001c1444049800e0122128c00704a1097e003868c81eb001c07a4249800e3ea2123c00722f9091600391ce8487001c8b8402b800e00aa11dc0071f8508ce0038ef28433001c56441ff800e2c620fcc007144d075600383b2839b001c57741bf800e2cc20ddc00710dd06460038b3682cf001c56e413d800e2aca099c007165504b60038b228223001c37e40fb800e2d02069ccf1086e4272054c5a50b56060405440b595be171456a40b1843637fc6c785370ecd01a60698ec080cf1f9400fc6c324f9005e09685a88027004c8388069002e430c3c2877d089202d400e801f0626019c1b68367072608ea033c01320e2005c86180f9003f001c05a801300321fdc83880170efa01a486184490162007c59291d90eda33a45968755166e1f3c57880fb00ce0c3464283db026609fc03184a50d2e07fc6378aca80cf004c00c87f7016a007c59284a7000e03ec00980190fee2cdc5788adf06ea02d483880170efa01a4596876d19d21b1c861844901621e143aa87cf0fca272c5de86a30962019c24b40fb802601a407d909f016a004c034801720e2430c22480b1006d03ee05a801300321fdc00f84a7164902d60099071002e01a486184491cbe02d41ee8111256e) (q (ReplayFast.packedGroup 6 0x342458e91772256012c05b8ab7016e342408440b7864205cc05b449195aa013c57b432180960c82207cfab0fd50d769648366864302dc0b980b70cc61cec7b584ad18ce0bbc27e843f0be60d747ff83208687198c39d914886530f3c30b8692859f076c07240b7859e02dc02582cf859e342493c40b79e0602da16ac2d50d7229ba167c0b7054a0b3a173c40f01ae10fc84b42a5854a43fc1779165044d0b3e02582cf1a120ae2167c0b7059e132c0b4c329203a4b240b484bb00ba14fc88542cf86860b9c68482cf00423f3a167c3431696270c60f82cf083602dc194c3931eba27bc194853e86870b9c69980b7068e342450b8aab15ee2b54010838100022d2c4e28cab1a520d0c0b08b1486872d2c4e18c1f137e272c5de89c513221b3418786551846331466c852b084a1fac3908d8a85cf02dc09bc93b20160c4c49d842f07fe37f48598bb7212e160c24f8136816f02dc89582e6860710dc0a042e7809602de68492791a120ae468492ef06863acc6848b4b1386307c05b830305ce0b3c2108fce85cf2dcc60f8af705ce2a5c5b28669041a1d5419f9242816f02dc21f8490816f01e41a1814322de270c60f8eb3016d0b9e5738af71e922c520a0c2e708a2050400a449187fe208c84b84bd079a0f4c3848e5f04f648ba0b5c66925ce1f7c262816a86873424268809905720efc03389c3183e136c21f83430921136e04c8d090ff602dc91c84d58bf62b9c57b8f4d16c9124669983bf0afe48e4805849089a30bbc267c03506210efe37383be816f1fec77083ff1a120d0c5db85f3102614fc05b8e5f25ce17ec8598b15162e106c61144cb97120ac2264caed15b62ca417f8ed0898f08346cd44c38eaa37241068f3885db086c80740298bf20bb2013cb710ab900960148025004e3fcc50344959a0a1a3a246cabd05f62a9a23dc7fb0c0614c42d24449889211ec3c08032890b12fc7b7447b8892440c64e44498cd212fc80c844888eb1afc07d846d897e19a492f445d8962386a1b8c46d06e100ee25f803b089300cc5b1441983ce3db21b8c3710f4510461438058860700843d74031860600c2093c3010c2e049c47b8cd30721101e8618589096e0162201c75508032f7c5b184bf1e6e442407c8d391a4e115c07b804722010b461e682d0816f20c4416841b0eaa02da1dfc6690099003600684850c310dd6043845686e719bc276871286c70eec00c826384c605044e4435fa0163ffc36d43438afe05b6805834302da101c24a81688687425c924832980ba05a2190d2c308a90c5e01a87de83e711240f9414990ce018a05dce871ff60d0a02fc05f06161e5c2c184a301ee3d7405d91b902910bce3fd85fb14410bb62fe83d685bb1f641df85a6849f225c32f824f16a10b3e621843f059e30c41ff8d33106217dc09142d1893e1de2167c2d1106234cc16e8c43087e208c16790970e8204ec25e83cd1ad50b4662185f7087e208c168845085bb310c21f8451106234cc09d9096859f106c621843f0bee20c469983ff04f6151c25e9096859b00747518d8900be1152165c1b308ba460a132c6f904c90abe7da90a7019d0a5e3ee86710cde2822135c06516d1098e09d81c91d46113a0e4c3cd0cde1c4a064c4270ec6087440e4099800e032404c40c780de40ea04cc1c9055e05dc135800706de06f404c81b510b24b641768410813307241578177046a0a5c0c881ff0b8a004c1358007008a06fc04c816705fe07e41b782cd0e3e39d44ed89dd102e35644db806d25b204cc18b82ed16ee195444287a703b60784602848304c615d410680c6855f072414b882704d6001c03681bd048d0ab614287850e290a8630b84e3082508c62108d9e83033d3c33480a50e260f4c1e683bb04f6005484f80588257397c95a40e78ebe2082056c6690efe08c2042c0e7010a02b2002c18107ae001409585a30b321f6a0e4c00701320dd4075826b0542072403681bd2065072600380c985f209ac37c809b07723bc40e4835f0192408a150cc53052f012c135426d808a1be45ae82af04d909ae04c8aa306e6059a134c75f05c508fe32a87571e0908c61e98712845b0f641e981f38806114a0e0c3fb07fa436a0cbc6010bfe20a441587a3052e239c2af80aa82470eec2294099839a2a8c003809904d104860bd84c28133048c0e68121154602640038197059a1bcc2aa41978d3619cc8df82ef1861048e0908099039a2a8c003806d024606c40cb804b237d065e5518007008a0ca437983630462018a091c1210132065c09191bf039a04840258aa28247048c0e68aa3000e01141b786f306c629dc7038c2721ed065e0e68aa300da001a091c1cd15460a840034121800e0734551836f0df203be04d804505f209b40e4804507720472056c6f905f2021c2b292cd03a502660e68aa3000e01141b7809905f21be404d8857080233e41368e9f1c4a2a7c0e48fe900821d149444099846a073455180ad15ce001c0228acf14160dbc0e090a300262bc42e287e300da2bac04c92d9059a0bb438f8e7516ee19544ed89dd03b607841908d59136e098c60287a7041a15cc2ba80c7859e331a056c007008a07341b781b5091a031c09081230ad202b40778af310b211ec23a82f302da427c20c40ef839a031c2b1848d0246001c0228cf5036a0dbc41381f300da03bc575801505da) (ReplayFast.packedGroup 6 0x13148fa903c8367004c11688090b8206ca116c6e10e3a1dac8244085810208b40258085166508b60258b33208642ac02581b316650216025808506290206040822385ea2c82040c0810141067624c88f910bd028617a8b348103014c040819d045a028209dc2f1027641e47e282f71bda1ddc67d8bde8143004c34d88490b8217140508ac105e22b1a050c0131092172c3f289c5132234b42e48c4f11320e444a1839b120623941c3838f13862dcc60f89cb18d2257c65581e719da003c92687d50d0e435c07283d70142180c74e8a20833b012c17a8b3282b3012c009815714560e6c1c388fb125e10341fb80a11d4a0f1c41782bf04e10206009871d00a61a6c11687e5044627144e589c3139a26446278cab18d2307c5b98985004a0564395872900de38e40408669071e09345638abb157a1dac86b8f4f014a019434783d70472106c2938c610c0600540ce8ac10b8a18dc2ca86d8833b0cfc01981af207a0672126c0130e561f944e28c4f1c721ca41cd890305ca0e444a188e5071e270c5b98c1f139631a44c881e7001e09346d390d7041e201c1eb86170c0618720acc01300961f944e28991195600944e18b73183e1a6c8b58af105fe435c0ac802116360a742fd850d0a1e371430e422d85ea050a111c013068e1c74029869b0fca27144e589c31322313c6558c69183e00941168e390e561ca4037839b072223944818939135a250c0078223158217ec62180e918f5088e1708ac6801f079c92682e5049a088c0078659036d0b86436876b0cd22af4189842f00ca3d3c38989351b562134275846306cd08b6025815900422c040f2cf19062905660258b330e3a04ee43686df05e215bc7d19078811b05640ad833280a7012c34d8adf140e2b5c57082e1159e023412081e5002608b41d7871f16962714627880b02b6270c60f901116e6272c4db892313221b3402985cd1c6604ec177829912823792116c013075e1c7c5a589c5189e202c0ad86cd1f02172409d8013075e17245a589c3183e40445b989cb136e27144af871f0d9a0a6414a8ce50f3a1f543eb86571d360bbc1e789510b32238c27385bb06a20d544158ee683cb2b6c04686e1010a0b5c82b82eb252e2f7c81e877683673ebc25090568277004c3f289c316e6307c4e28991071e1a84470830708422a5c6828309044102361708acf15ae04ec009804b15be0ebc55c81c5138a313c38f880b02b6281c57081e51386307c8088b73139626dc49189910da2014c31585cd1abe38cc01083cf0d42250c14c8de480a7004c0ad871f06821f5c32c8e9b05de230c47a892b12c61744029827107ea10840468f768277012c009834315b62b5c55c81c51386307c4e58c69138a313c36882e1159e2b845038adf0d360d7c424880b0b820f940ad81b300422b5456885cd1c661a8414c924d0d1e1dac20d81811c8204ec25e870907bd06ce025801315be2b5c0e289c5189e202c1f286d11092170456d89c316e6307c4c88a070d3618ac43683410ca61f5c74d8d050ed61a3c2108ad103024a6c24b8e41045a00540d98c1686bf004c56d8b73183e2b3c34d871d0ed60604568902b08423a6c24a43438026012c56d8ad715721b4456f834306be21221a1c04b00262b5c55c81c5139a26144e18c1f0da20b845678ae1140e2b7c394837118a20d0c0108ad50c4217ec7198155234e12aa1b8c04b15b60d7e2e082f101690b861af8ad700962b7c1d785c100ee2e9a0f2c013075e1c7c5a589c5189e202c0ad86cd1f02191473a85c90d422d2c4e589b7138a264436682e103ca1e921afcadb15ae480455c86d10096004c3f289c5189e2b6c56f835f15aa40d4189842f06e2202c70283e5026e0f721b8c04b00262b7c38e86690ed6060403280b51be224d21afc04b00262b6c56f834310921704178434182b619fc34282990a010bc636f8f7f23f6011c3bb83411bda0bc400a434395b621b438e876b0ade1b7c3e1432187e207a44fd42ef80260f5c0738c6117cd0b9e009807311ce0dc2076c01301d90a9678c813c8467146c49a4085a40208cc04242a395563c6457b41b590da06d47a1845e84db0c0417f81cf1e320732131c013065a3334407423f885e073a119c2f9075609b20d4c3f103d23ac20b9c0130ec640520b6c01307e631440ac80e2826f04ec7208262822715bc7e086510c8200ca084d05702262722040c0130182020455d40b787ce2d8a03cc86d05f20e4c08982a28027004c025cd090096428c62980b703fe05dc895813d00f217ec173843f0afd01e602590a318a602dc0bb8079039e04dc0e68d3b13d235740b98109035208641bb8c8f1eed05a60ef824c8097428c629804a826f314c85182a5009504266298108822706bc21c84788213042415284d082133424851804b816e0424121811300961cec1ff9151176e17cc13f835f18cd044e0898109016e012c09b8242822702dc0848177048602dc0e6812d0432059c0df804b02d604cc3ab8112821302dc0bb81ff02ce06fc0fc82330686012c09681690132073417f83bf026603ec3ab8655021210fc4098bb70ff617ec145882d047e27a44f389eb0ae635644918d43136e37fc0ed8f5f06f2049c13f81ce82130bbc61880b7025a06fc2bd857f104612640b6871d110a073c4c78c1f1e9102de85180b681a30e8406840b7816e))) (q (q (ReplayFast.packedGroup 6 0x21b408990ab208500060568001004a01fc09f89c513222cbc56681e718fe2cd40378119160501fe012862b1fc20004056813f138a26446278cab196201fc046862f158e079c7ec849913862dcc60f89cb177a02841ea857a8143004c025862f158e26440f38fd909321954676871d00de4a1c62788991fc232c471c80ed02ea435c30291bf23ea081c1b08277223d0236009889916522b141d781e71d2a0234050850080ff0094009813f138a3f844c88cb11386307c4e58bbd10da04ec32a8cd900fe004c627889902ea06bc30a86bb0c9638e41ea413b90da04fc4e2806f00da2bea056c04b004a40cc0568ad1023321b403640ad80962b840128fe115b21f944e18ab916e640cc8778acf01173a4403fc9c900af21b402b406d822641e42f3873905ee013c15e92111391015e08990ab009f15bc96981128003012c0098025165a195459d8acb15be3f8409f8397138a272c4e1899119562ef460f817319b2013c59980010eb2308c6378a21030e1b3a027c04b15be2b2c596916b1fb214343c6804f1602126438e8a2b053a0bfc5788f191d222724052836125b635ba027c04b1456013c7a586b480a71b7c09d403b85fe03940ab832a804b00ec3be834f0096004c012803b00d62c8411a8b2500ae2c4c2e280eb01ea2b0c42481f70e3a01fc57c4025802600ec0758235104e1a6c02986cd169627144e589c31322313c65589b716e60094036871f02b2274c73a8e390722250c23f8d31015a0904731808b15cd02b656081e71bc901b601d8cbf0096014c3668b4b138a264401d80eb159601b41cb8f570fae12645cc885e810b2f7c263848480db1df4334871d0e2a00b4133848480a7014c02b806d00d600ea029c03b00a601ac0a1405380ae014c01d80eb046a1f944e28c4f00de01ac57e8b171c0a1c7403fcf4f236601fa02bc47f0075014e025803b00d62cca027c3e9023100ee02580130d36014c01d804f16762c9c366871f075e2d2c4e289cb13862644627806f136e2dcc4e9880b16060fcc04285070a163a543428be70f4a1a0c56687d70576015c73182e315e623f41a880891262060c21640858026012c59d8b4b138a01bc5818c4f13a6270c5b989cb136e264451786cd075e170438f869b010a2b347318af301170bfc04588150f39022e1cd89ad1c6a1adc2978768810b3d5c0428cec8103004c2c5404f809e05f41df404f80260664045803b0f1a014c07a804f0fca27144e18c4f183e274c040819d16262be41d98d5f00262c4c3f289c3183e271462782d11cbe304c8d3883123ea106c22783dd07ca314440585cd0e3a49a40ba80ac833b004c04080530076066407a87e5138a313c4e989910f1a013c045871f036634b440583f30722250c3f289c51322313c0d982d11bca4b9c812408180960664045803b0f1a014c1ea866901020f340f98453003210246a080150e261c6c9388285074d0206009804b0cd218ac07a87e5138a313c4e9878d009e020450d8af9092e397c6a080ad0e3a2124405870b09f60672040c013009619a431580f50fca271462789d313221e34027871f075e34b4405870b09f6141c74a8a2d157a1d540408e5f033b296c3a983d304f625b20ccc17d077e012c01d878d2332022c16892e682fb02dc045c03b00a6022c0be83bf002603d43f289c5189e38e44e9819900261f944e689851386307c4e2815914362c4c1c785c50bf60bcc86a80e70f223cb20ccce75014105f6025808b00761e3459282db16362d2c17989c30eaa307c1a7804b002619a458d85fb0f1a46648fa8b6317be10040cc83752431056600987250b92212207fd2970636397c019801501fe1632050c6cd0141022e04586e708d9022e315803b0f1a014c07a804f01160284561801315f2286c3f289c5189e274c71c89c316e6307c4e589b71f0218ac0ac88490b920e3c4ad855b145a039c86b844915d10566009866914361c743928f4f070e0e3c4ad855b1df60f2c0ba90d71a820054574900900ca13ac6d540a180261f944e28c4f13a638e44e589b713223e0438f83af1a5a17241cd838f0722240c4ad89430ab637945f387a503ce09a2045c04b00262c9401d80f50fca27144c88053159645ac4e18c1f12be248c655878d009e02841cb8f5701161f543eb86590cae126442f80bd02ae16142e0907905160fdc0ac892909fe230474940a1809628ac390829d05fe1124578403b80760282056c0ad1fb502163eb819c8077021401d80b702fa01b2111d089246d06060098421152e321c184869c82fb1b847a98b63097e2f7c0be8461086d0216111804b002600ec029869b010a0bd40a18b33144647b45638b170fca079c4e289cb138626446278c69183e22640d983b3249a0e1c1c88993128603a41e585ff105a1d540c0871d1bc906ce00990271d2a2b02042c03b07aa0bc4025801300760f54315805302862ccc51191ed158e1f940f389c51322313c65588991d2a020438e8911011a1402040c1811e9e350420481408077088c050803b0102021417a806d80da49e2042c7e5035611d201dc08500a602041df89c5189e00ec0d984748077004c4e28c4f113238e44e18b73183e01bc6558991004a06cc57e8e6315da030486b8093045a20242e4838f07ae180c5108755007508b6009871d0e523d3c1c7801500660f5c2c4858d0c06) (ReplayFast.packedGroup 6 0xf47ae80e7002902b60f381dd1fb22404241840c8147004c36187e5138a01bc57b86551322313c0a389c3183e272c5de8c6905fe2b9c05183f31c72314409b85c11ade0c0a051c2ff15ce01bc57b842f05fa2f448f286c30f1a03b41c8839b02ea00c448189c908fa0b9475c80f7257e0db420c8ac0802f004c050800f0d86195400087e5138a26446278147004a32c44e6898513862dcc60f89cb177a257c3c68ae115aa479466c8bd101461f6400b8b3d0b9e2b4440683e5029e05540138137126a2b3c74d83d7078202b446d89411f5609040f586810906127205ac3cd0bee0aaa056cacf0fb22ae41cc821706aa121c0538576804f004c2e785fb0ae616a431b802709cd028e009800115aa2b8400786c3004a1f944e289911962270c62786550142258417e8017167a173c568880d07ca39dc09b83dd246e09ec21b806787a60aaa00bcad515c21b0c32a87e5138a264462781471386307c4e58bbd01da368c56880130096479456a86c301da1a847198c51159e170405a8303026e35ba007c0a100020094597800f138a019c3f2813f07561afc077400f8026003c012800115b2287c58a8c4f1956409c1d98899072222d400b86bf1fc20be405189e91926019c2ca83691de21a241678aea8147004c012800115b22c5400780171fc20be435f806f15f61f6405182b5234e02b457581d31a0a2dd403340ad872610bc7a384b71eb9028e009802500021e3456c8c4f1132287c58a902707660ea40078cab0722005c35f8fe105f2028c7d5806f15f61b441c789a91266238411080e9026e1a3c056841b0856019c6d6834707723bc40e98e5f044502b600989c316e6287c1c7893311761f643c680ac8147185c2ca8002802f004c0378afb0f1a1f944e18c1f16e6005c0608aeb1e32263200bc013189e226450f902707660e3c4d487e51386307c0748013189e226450f902707660ea44af806f071e26a41c388c1002e3eac4708391116a028c11087e513862dcc60f893311761f64056c68f08560d54053859501c1005e00987e51386307c2fd82f30aea17148d387650a663d1400b40a38fb2066442f400f804a000456c8b15001e1afc7f082f901462714033809b86d20eac04d83b9008a074c112811c8147004c0078fe1143e313c655806f204e0ecc44c8afb072202b44b086750cee2024644832e801f004c50f878d0fca27144e18c4f00de307c5b990270766226457d838f070e0e444d4800f158a028c05689610ca61a1c09b80e901e617dc2ff82ab1aae0eec0608dab15d503ce0098a2123ea1d5404e83cd0e360aac1428436815b287c17f803115d611f41c9842f1eb9028e0098c1f0bf61714074861c801f004c3f289c5189e409c44c83b30722250c1c788ff11c222441c389c3183e272c6348cab1322079c007825501ca0bfc4b08687017e010a050c04b00261e34000802515be2cb458d8b3b0d8619543f289c51396270c4c88bbd183e2dcc66c8173015a05143ec80f3076a02840ab8af11d360f0409b819d211a120c2bb80a3014e038c69583e5083649241ef809d050a0f3421b82aa833b004c36187e51386307c32a89cb177a33640b98b730fb23a6c1e289a5078224b445b89c5132232ac848872f00a20fdc19681998b2a1a220abc39304050286009804b0d861f944e289cb177a270c60f81730caa336458d80a11c66079457840f38096004c59686c30fca27144c88cab028a1f6484889cb177a270c60f81730caa33645b9892316362c046d183c100ea231c47d815715e2468c54b8f771886086c07941578096004c59686c30fca270c60f865513962ef466c81731636368c1e089c5028a09043c6834701423eac16184b116a20c52050c57301410516009804b165a1b0c3f289c51322195462c896116020bfc5788393085e3d747ca82df18ea083407c913d002a1d54073c3490932407c5aa40ad8026012c59d8025165a1b0c00087e513962ef44e18c1f02e6195466c89c512be32ac4c88b1b15be28ac8b58397004245a40a2871d0a1a0a7417f8af1015a04dc6d5844706c502b602580131456143414e83050fb217ec6218619090221e2046c01309921c7c79d40019216012c31580250002023405680fb20661f944e289911962039c0ad81571669056e00986550fca2714627889913221c7c1d78f3b18fe202c34281e102b6075c38541578096039c07d87e5138a01bc94389c316e6307c4e58bbd02ae0f541f3830308a60a1421883cd077605f672f8c7082af004c02580fb00de4a1c6278899132232c471c815701d9039e009804b0c5603ec3f289c5132232c40379287189e22644e18c1f139626dc1208b29165e1c7c1d7880b02b6039c28083410dae13ec3298be70f4a1d540558a5b11fa0f341e9868704f63ae404e40e78026012c59483af01f61f944e28c4f0e3e202c0ad8b2f00de4a1c44c89911962270c5b98c1f139626dc120815907360e3c48180ab0f3a039c0abc1750c0a435c8fa91bf25aa0d820a3c0130e56202c14c867e8277004c36187e51386307c4e58bbd138a044c1f78e0e8227004c6278f9b0d86195466c91e50d7614ac79e40ad80fe0002050c04b002632ac4c886550d8628ac1e283cf134a00c44b090910c2e07848e18bd6811b0094000804b00262cb436187e51676272c5de807f16661d640a389ba80ff)) (q (ReplayFast.packedGroup 6 0x2c7c0018b21169e27140378af9086a21cc025801300022c940018b21004a03ec01e823515ae2c7c5a789c5189e01bc57c8b130062171438e8c51086a0f94036cdfd16fa01b495b840680db2ea425c89f2807b000456b80250006004c0258b1f164203ec59391bb007a2c4c6118b25169e270c60f882d030e17dc20d89c500de2be462789d313962ef402881591c723e0493482c112e101461ea802f02820f341dd828502f900f6025801318462c945a789c3183e20b40c389c5189e274c4e58bbd136e286c04b83b303a249a41c882c10077252c04f400380d6000a018c04b164a3814589402f87aa114a001c003004a00bc03f8fe0805f012c001886d00022c9456b87e5138a01bc0368af88033039c09b909f0fce0f7413f8e5f00c60f34220801880070004589802500061afc7f082b9001f0be404d40038096004c0008b25164e1e340128b1f15ae286c3f289c5138627346278c1f130a0ecc04b800305e617ec2e28e0507461d8c37285090c6e165409040038096004c0008b27164a009458f87e51386307c04b8ad7138a01bc57c8b730f1a286c0738137001e427c9248ae92526000c0ca8e9b0ca6196c32e83d7083a027405a80f2801f039c09b8daa8007012c0008b250fca27146278025163e2b5c574929300060fc470e829b1b4d000e009804b164a1f944e289611386307c04b819516e63a6c1e08fab0796232c1eb88db1166313c1d989cd130a272c5de8c69195649a434c85cd1222142400181ed03320392001d0ad042e094c31b8355020a069a000c04b004a0004007823500062cb458a85c5075e01ac5944003809600bc01e80011636009400780eb0096004c11a86c30fca27144c88b33061e32c44918cab0caa021c028803116020c0469489611e52000c09340318096004c11a85c700a21b0c3f289c513220c3c4e6898513962ef44af8cab0caa00c457882ff031200ec4b08f2903c215d430b841d12a600a404680e3029e05540b88cbd0c6d023600985c700a2054c0a686370a5205c2043c04b00261b0c3f289c513222ccc1878cb113962ef44db8655046a023418089610aea02842ac87210696021a050c0130d861f944e283011e5219544b08991061e248c1c88127128607840db408d8096004c5808991061e1954361823500622bc417f818912c215d402085590e42021e676838512ea1e92020c2ff0caa0e441cd861711f607841764031975e1b0c0188467040500f63618025000200bc3f289c5132232c400780eb007a056c58b403d802603ac11a86c30fca27146278e390caa26440a3806f13862dcc4e58bbd0b8a028c73a920b101a0e441cd83e511f600c40468aed0fb2185c0f0821b1bfe0d440e382c504e500c618984c3021900be035800e802f15ec2c085c1017a098a007c04b00260004012800f041203ec69290330fca27144e18c4f183e2dcc00b8b2d1652028c037889907661c7c1d78e751abe4a1c40585c107ca0c0c0098087056a0a146ab833d21ae2baa00bc04b002600040078209004a03ec3f289c3183e272c5de81730caa33644e290331a4a005c8ea8a21105e36a430083c5129a00bc1da86cf05fe44b44b0402f8026012c0008025001e03ec3f289cb177a270c60f82090caa33640b98d252066005c8ea8a210c020f041798b33052620bc8b4928704820514210840e802f004c025820901f61f944e18c1f13962ef44e2899119622dcc6278d2500de22641d9862f250e03b486b91bf1e3249e2007c001004a02840078017005e2c7436180a30fca271462783b300de2c0c32a8991028e32c44e18b7313962ef46348031008202b456680c1007a2bca060ce35043a0a22056c65503ce3d8a020c6550d861f944e28991189e051c1d980a3073626b449c88fb07220e1c03780130caa1b0c3f289c512c222d458189c316e6272c5de8cab13221e341398041159a00f457980ad083609ec1a88d2b0a4e086c05387671c42104a056c6c3015a10b41a88d2b0436029c30b8413026e039c23e812a815b252c32a878d00e21d9c88c86a2807b10bc95f80f9139200f2051c0130e521734424403185fe2bcc21782fd0d861f944e289911962272c5de8c690caa0e441cd838f006226b423e9203159a079c7b1847d0d861f944e58bbd01460f5c2598d8f199208343aa836d1d7203da051c78d02ea01c44e487671d720a2407b8f0c805f004c36187e5138a01bc32a8991189e051c0128cb11386307c4e58bbd12be32ac00091e519b22f4405183b301da0e441cd805507520e1c3008e33116a238c47d8955144220c41398755083605fc0608041005e02b4074c0130ae6171427385a8815b004c36187e51386307c418841b1f5604dc073821f213e363c1ee84870fba03cc469402f95c600bc55e40418fb2217c0568688805f004c1c98f5d13de11f4273802f0b8a16a2017c04b0cde0be40e483cd1d0e00bc39b80410e360a3474592068183004c00086c30fca00944e2899119621954627814700de270c60f89cb177a028c1d980ed0c0238cc4b080e100260bf4418841b018204dc95a80e7888e1cdc1b140e18026171428940c185fa40ac78f8fce8147004c36187e513962ef44e18c1f17a227148f2806f0caa2644627814716e632ac57b80a302da2584076839b070e05d486b88fb13922b9c13982a3085e02b4560803d8726) (ReplayFast.packedGroup 6 0x16483c84690c9500ae0f3806f119a00ac47589e70b960a4408e814d006218147c183d6815f005c00080e5025a1c7c0df80490e521cac0b381330caa02bc08c816701ca07e40e78245060223344ed89d503c2051449081278ae6049a057c12d0266039438f81bf0e521cac0fc85cb006202bc0a1c119039d02be32a806f1336279c10f81730a560f5c042c6050521012643683d507ce006432584511ff2163200bc003015e005c0a18cbf01f5005e000812d02ce000c05781bf002e07fc099877d01ca04b40df82351cea276c6ae802d010a073200bc1ff046a03942e2871f1cea276c40b89dd136e275432a834b18fe22146be8d590f4e086424c81e10642277c4c289211aba07e45be8249002e0fcc1f583230ba6073c0ba8755020615d42b98617108a073402483910bee05e47b84017846a03940fc80c9039e03945be8103039a0bfc00b40c9860205d430b841711ee0662057c06b000500f60a9902707660e3a008c17702ce0394011802124020732001c0010006069c00883bf02850046000812d0006069c0b380af01ca05dc0df871f0432079c75883f307e20f940ff8011039e03bc0fc803d13b627744ea8d5d136e307c05f81cd025614e43aa8084817f10bc1898f19126a0f6c6ca813508ed00f63348e05007a0a1418c83cd23b902be1df81a6807b244470285c10605004607281bf240a01bc53589db1226279c10c881702c205dc072862f0e3e07346d189bf0301000e000812d007a02bc35f817703fe1a6c3628219001e04f436282190caa1afc0b380e503f2000c00883b5003217ec702888f21aa276c3b087630d3e244c4f3890901e6106c03a81cd05fe05741aa83cf07ae037413488f503c222bc195828f04e501d608192030aca4a7a008c13d0d8a086417c865502ce03940fc81cf04be0c040378095017e279c4ed80971b4624240a28bdb03b6078406481cd0726099411580110bf615cc0f280488023004421b847d00e903260378913018e1a7c54b4075a4064134964404181ca01bc4f382910046106c90181cc80071b1410c878d01ca07e433d8003039e006402089db13aa242460f8f3500e901062fd80e50b8a07e400181cf0e521cac32a878d07660ec401883e502b6357403a89e713da2614064852700e6040c0e682ff00820512081c313257e0d5c80d40c983f21e3407285c50bf601c40a883d70c6e067c081874d09120732038c0710346054431b4075806217ec2e287290e56025c0f2815100ea0f5c4bf80c882b7260c4f4809703ca05441eb80c982b618da001c7290e5601bc00189e70062025c6d1852b07ae1d8c08e403d800204b401e80af85ea04ca02cc669126a02bc35e8337067e439413d80588027004c064427180260b72006c0130019049e0098126800b004c002426980260a82133c0131c71012e025845884c7012c237425580964a1a126c04b0629002e009800a8173004c05c42138026084a123c0130a0508e60098706845b004c424420980960822055c013015508960098c228447004c68242218026435a10fc01319b1025e0098096843b012c3ac420d80263d02103c04b2189080e00991c483e7004c79441ed802614d20f5c01318a1079600991a683bb004c31a41d7802648e20e9c0131ac1074602591be838f012c81941bb809634920dbc01323e906ce0098dea834f012c12341a1802628820cec04b234506660098d648323012c8cd4189809645020bfc0130cf105f60098e9282f7004c6af4175802630120b8c0131a4105760098e9a82b7004c0bd41578026274a0a9c013113105360098c86828b004c3ed41418026236209bc01312c104ae0098e32824b012c5154121802620b208ec013105d041600985aa81e7004c41840ef809606ea073c04b15e10396025819081c7012c56f40e180962ad2061c04b166502d60258b2c815b012c58d40a980962cea050c04b1649026e0098808811b004c405408780962b2a033c04b160100f6009804b02ee19543c681ff02ce064401e83b5003217ec03390d51c0a223c4c089e713b627544f087610ec620c440b83210cfe19f40f0809b010e023204dc04b0026064470289d5127a07e427f849b075a05c42ba817f009102360258013032207e41c8838f0c2e0f5c71980e080cf004c02581ff02ee0ed432a878d032207e4394806713b627544ef89e11ab2307c4c28cd902e601d4043c0870796259c02580130bf606442e280b90c6e06942cd40878096004c0c883f30b8a06840928e3302ba073406182a480eb004c2fd8c1f106224f4394872b0b8a0154018895507ae38cc0bf80e90a25019e009804b03221ca439581ff0b8a0ed40bb878d03f20ecc406803100260ea446383910bf6195403389811336279c66c8173106205442be83d680cf004c4a186551322019c7948961093a464430b406792be32ac4c880a9064a0c8c4d38ff28033006409b827b07a2019a01ec04b002619540b3819103f2073c180806f07d6266c4f38cd902e6368c1e7807507ae22d447d803d010e202c12f8eb113b627547d987db124242540a68688810f004c1f583010e5600c41d985cf13aa18d466b8921029a458a01ec04b002606440b381cf07d607e400180311016097c75889db017e07a440b838480631cac1e1400380260fac18085cf018618d2000c04b007a00045928ad7004a)))) (q (q (ReplayFast.packedGroup 6 0x2a8c036403b8b2a00ea03bc00700362a8c01e401b800e004400d80eb087601dc2658001010201f456081f71b862bda040c36500f208d42e284cb0002129411681eb0e3a0f9404083130cc637f40868ee31e71020626582350b8a12940f583eb1f9d01de00d843b000e0b4c901401b800e0b5c00d80830042001c265801101de08241a38077142e3d342488b1500fa068491f82250bee061c4e289cb1386313c4db8c1f02ae02fc1f2909f03d617040918f8104ce0b9c36740778036020c0038021002208241b284cb0101006e0088209000e006c1c081bd2501006e0088209010600041c980ef012a2c545a78225138a106c037920315ee0c4c03b80c90286392400d40958106001c1b280010d8e1d5c11282f30836480c1e686651c8d020e0038079802249e203bc42f0206480c1e8805589821622003c00701c601e4073807704ea015400091d901da0004331831d0fbe4b645be8c670166020c814405581c609d40438011016a48fc4e58bbd01860bfc4e18b73042e0d5406d84a5041208740d0845d0d51001e03b80fd002201e4003803b104e08d40758095142e2c5458b807d15ce2b04840923f02b2078c17f91cd03ee27144e589c302da07cc5de8b730736015405b409581fa01dc03c803b01d608d400380010b8a02540698ac50da607dc1168afb0e3a03b633182ad086a46cc12e40d380ee01e400380fd007603ac11a85c5012a01b625281eb07d60fcc1f2822d0e4e1c740ac882701a610d403640d38022001c91f89c316e6272c5de89c5094a40ac5718a0f157a07cc1cd8055042e473405bc939129a0d540c18353085a1aa403984b4812b001c000801116522bb4563807f247e0bfc10b89c316e60d5406d858f095a2a4c247403b800e0044010820900762b5450b8f4d162a2c5c03e8ae7158242040d0923f044a0bfc0f181871396270c213816d177a307c35481ed0b420564349403b800e004404a8f9f056e2b6456d81a122de08944e5803b138502560038095016e2bac56282ff14a61b4c109816d1386078c60f812b02f6355c39285cd045902de00380818022129491f8757044a272c4e181a1007726dc5de8c1f0bfe18043ab86310102065c1e786cf042e00ea04ac00700222ca45768ac7247e1b2c17f8217239a272c4e181e30852109c6348bbd183e010e0f683cf0d32224c021825280f301e421d839506b501fe5948afd158e1b2c0fb407980ee008403c8275140501e603b802101fa0a8c78c8011041201dc01083472476408455e86c90eae08940d0841b0eb6180444382b50d9d01de1b4804480a702640088ad9159e2b6c56884210449011604c803d837a0002011cb89088a059a008c023013200f4008807900a500460358045004600f404c92010562059c1be813d068e08ec0088f19039d011601e80230132480413a80eb004600f404c920104ea132c0108a02807b01ac01e8045004602641b781b502ce04f41be80b6808b008c01e809906de06d403f84ca8083026417d8274807b00f40ff817702ce008c04c8045027a0df410c80770bf6010437c80c7253e163c2c4856501d901069018041047d01de0b38023027a0df410c809900d3031c2c4843706ae20e403b84410a7d01161b780f1112e2d442a5806908ae020c0c7819b023e011476b4069912e10dc0788f1901a6073a01ec069012a00f2063c4b709764b2490140958046132c04a8098807b01a416b803d004601a4265809906de05441898143085e040c901866f139213cc75083fd018d05461c080e115562adc265809905b2369420d9203096e127c1a4858f0b1203b607c8456807b01a401e8ff480eb313c59e8da301d900f6034802307022ab455b8aab155e008c26580990df200f42178074807b1b0c32a838113fe03845c48099068e0b6413183011336279c5e880971b460f3c1eb83c1129600f44ed81451f5644641614069804602641b780f1112e3c641278b510a964b2478e883900d2054421b839d002a012c17c81891919054604c8cf101a609d4568414d8dd6319c2568f6b02de13842b5804a8287110c7a841278e3a08b207fc1af10da15bc5f640c9872610bc0818dab09d23d72063c42f1e3208ca011cf230045025637684ad035a46f4633809525d212ec96440958dda1604708834d076e3604348402380d60252002c2ff0e3e48140378231018e008c21089db13ce0afc3ae8005177502560648017012a014e4368052819300040158133002e04b436280b780fe086204ed29b03f902560d5801680b310bc6c3402b802e00040bb8167025a03940fc802b035201640df81a7012602dc04a83b504f602bc10c81e71d620f946fe92df039a0bfc109809d07e6026c4ed89dd13aa205c4848d5d136e307c49e867f1eae0cbc0ae87d505de230c1c784ff02f902761da80b70b8217242e5839b070e0e4447d827301921a1c105809c81930bfc0f3867f041a265c30b820f115502be04986e701fd02560df817702ce03940e78243240a05844ea8d830399016601580170002059c024812d028603940fc83eb00b23ac409981e70356086202cc655060201bc1f580951336279c75889db13aa087c0b981e903c2205c0a2892101921a14093402b802e00040b3812d01ca07e438e871f037e21b402480af012606ac334876b043200ac0e78f4f059a019494d8033109a) (q (ReplayFast.packedGroup 6 0x73c262836b00de16244f382028023001400180991e5e006a002c021000a000c0168098800b00040108003013200440118004802300840088003013200040c58f190485008600080e503fe006c11a85c5000602640108dc3048a276c4848167039e0fac1808c67095a06f405e857b1c220864198804b0046076c2918090804300040ff80e5003608d42e28133002206fc09680fb0caa05c424c800102ce04b400881bf046a03940998b7703ce0864001809902be000c04c843b06de0aa47ae401b800200440d380110002000c04c8dc30035005e1fd8bd48007000c48580170042000c8c084a7004a319c2bd816f0a7d00968c084a71c222fcc076402180020394001823503fe17140b381cf004202f46338017802e242c001400582c20862001c025092600040fc80e5002206fc01580f5000605dc012816702c20734315812d000a02bc0e74025800200440d38133000605dc01281c1008608640228011037e1d5c0b38dc3007a073483c82ff007501160088001037e04cc02182190006069c01281c102ee1d5c0b3826d1e3204e40e6803b842e074c20d803a8087000400881bd034d00f62bf88b12016397c92483e11afe09fc86d4025800200440d3801b837a090a001c0030926009400880010036090c10c8177037e04cc3ab80ef0006059c6e181cd03aa0bfc10b81d3083600040b380e50022319c25680bd201615ec2e081dd07ca0f7c09a8472804b0044000801b048606fc099821902ee1d5c00180ef03fe059c1368f19039a085c10981d3083610a40088001037e04cc252800102ce09b400881bf03f2039463384ad1ed602f404785c103ba0f941f983f1022a11ac09a81b307be1c740328697054e374a010c30107d6077200dc1bd0005001e21280848003000400d836f0132001c79b84ca800f0004003822f01264b241b387dd17d5001e00080210132001a010c001005a0094010801b013209d450184ca804b000400d81610131006e000800789260092000c00700860104000803d010e004406180b501c6006c0708381169e270c60f89cb177a1b1c092821d0152068408e818700a20114073405196e6307c1c082ff042e42b40f6808901ba05fa022c00101c6006c070838100da010e000803d0022010a01ec00101c6006c07083810079006e00380450082011400880010186038c00d827500f2270c5b989cb177a021c05a86c7043a02a40d085f71e32039c10b8b810111011600880010036010e003890b0321006e00382fb0089000600d80070002026456c827507020bec557401b8036001c0758011038e000404c836f037a132c4e080f119ba4b241ce8f1f10fe13345a8401b8002006c13a8001013210bc02a80068037000404c8007003609d417d83811e5e2ada00dc04300020e041bf801b0132001c3ab86c7068e1234037899b13ce048439187930bee18142c484b100a1010e021800080a31aa435181c30fd5010e13a80690131000600d80070c5600440298001140e03ac15b8ad915c21f947cf8225138a272c4e181a1189e257c4db8bbd183e061c02181591f0201b456781951bfe0f5c1e7861712a20144039838f1ac6172c32d81eb09ce053c08240738fca270c60f81950796256447e89cb02b226dc055810a80a31c9c3ce82950119010e0008ad90036001c0758ae100220adc7cf8053044a106c0d085f700a10006029801b000e01dc000804100862bac5978073007a4382039c2ff0fca05647c0816d138a270c6278c1f16e6055c80882211aad010e00380530082000403b83b5003618ac3638b4f02b227144e589c3189e2ef45b9815704ce00f40218acd186628bc5798217071e0bfc1a889331292060c216835300e6027a021cb4f138a313c13381571386307c65586c702b21d5c7c081210c0a010c17f819517fe1bba021cb4f1386307c4e589b714160e3c499807e8003001c021800080ef014c036cdc300010156189920306ae040c019805480a70004036801b15b2001c0758ae10cc6004415b8f9f03421f944e589b7140e2b44322822508461094029862b0d26149c803871d14fe0f34920406d8036001c01e8079138a272c4e18c4f195601bc4db8c1f16e6055c6008afb157a1b1c036826702b20e3c03b902b15c6085c8e6890b01122c0c0c1879304260f5a03bc6c702b20e3c499862b068e01dc03fc6c70eae08940d0860505ce10aa036c079138a01bc57d86c7157a270c60f89cb177a00043158011046a2c0c3ab82250342061c036902b15c6085c10981ed0d2501b61f3806c80f3294c5a78ac480db08d433187df00da20e203bcf2f160501a600383e7112e01a2036c3cd08a60aac1ec83e3074e46dc4f2404387aa3daa01dc05d0e7e059200dc01115b6001c00d827500fe000401d8f6b18ce0f542f385eb20f23ffc1db8cdd08aa116a01dc01115b6006c03f800700762cd4020c859086a38f201dc0fd00222ca456d801b04ea48fc4e18b73183e272c5de8c6900fe2b1c3658f1915da085c0f181950442010a00dc011000e00f456d838100822ac2003c007049a001c008801b154601dc01d8ad5142e2c5458b807d15ce2b048408aab169e0bfc0fb81e3239a27144e589c302da313c5de8b7306aa037c06e83531ac637fc32d841307221c9404d8507215d00ee00382d7000e0d94003801b00ee00ec11a85c500f2) (ReplayFast.packedGroup 6 0x31c188856b0952135a028c5050001011673e8000801300040048669062e03340044043800200d45d3402797be112407c8d4108010086000838b089a09e2007cff700010026004890b001609340078043001208d4013807d037a013c0104027801e0a7c4e28001001208d46278e050e3a09bc20a400f8012010c07d87e5138a26440078b15162e009c589400f9322313c0078235182a0f940008235006a02ec3ef8e8f052e043c113839f0b020814254805d0095003e0008045162a2c5c0078b12808b000c11a81931c09010e0358008801744ac0004009801202d4022821d0152019c005804301ce067418381d3042e06f4043404380160024029804304990116791800a8067198c0224009801600240198b2f166a1b1c1048051000100ce004800b008600cc06c405380020e2c1858eb5007a1dd2004c0090d7e27e4005402b8bf62b9a004c0010fca002c015800900a3497486d8061004300042568f6b0042319a019c00124ba436c030877508160804436834d05ee046c1598fb50bc6465c0ec8cad0e8e00cc5e9857908ca4b8c3de40099386307c005800900a213540eb405180020c2c1c58eb50eea06f4027c0011ed6148c20a40098002002c0218009008e0532015c02b0015011640c80008087032c000402b800212b47b58c67007600863a385c1024d006e0008af70b2a44ac5534011821e0002007c71f18fe01ec046400b801e006c7f0800b016a019c05480a1010e0044073819d1e3500463f2808b1386307c4e58bbd015202d410e8cc91eea0482005c01b1fc21f944e289cb138626446348bbd16e632c4008800b165e2bcc5818b27159a0b2401383070caa085c4e88b8b01820d546b18137083e14dc24380a70d320f3c0b484128017004400d8fe10fca27144c88cb113862dcc60f800f004200ac322800700162bac12c830716ca180c11181008057095407f802a804300041ea83e70afe048c228922d021e262c8bf81f504fa19c411e401180363f843f289c51322003c0088b2f164e009c0458b348023000400780111d22006c7f087e5138a2644658925d0056191402180211651010e0008fe10fca270c60f89c5132232c4322925d02762c8443686dd0086106c9648e690c221d54165864e80870004590838b258e00f6030812e8057000492e8255004321b472089c9009d00461ea80110afd006e007801b016a02a405086550d86019c092862b0fca27144e589c3177a307c5b98723043e008407383071a762a5c0ae813704360ca2010c001061649740178357005600848af402f800207ec0f890790291007e00082f9073e423c0c28c3b0ada179c01f8805035e11948b68e9f04c9006e000800f24ba006c35f80fb025e15bc030929f0669006e00787e5138a264400d8b2f164e009c00f8b34804f0ebc38f85c10d65007e00f800080371f944e289911962270c5b98c1f005e003c013801b007a002e003813b0f262ba4894830708422a5c00581f3018900f66c18aea805f003c00d802b80020e34748830b06ae0c4401980150bce017c2c48561098248c415740278002095457d8af90d86007e17c801f0af6170483c822d08161c7415e8c8a803f1b0c3f289c513221264519908c8037003c00083d507ce00bc09183cd066900461f38e9122fe1142007c0030022007c007813f1fc227144e589c3139a324c4c88c4f12be2ef460f8985196200ac00d825515f62b8c5818abd15ee2be43c6879323ca27440958c150b8a17ec35d8155029e009a015cfe1027e27144c88cb113862dcc4e58bbd189e00ac01e8b2f15e62c743df8acd0592195418380a3167a27446b18b8b071e14dc345403d9fc204fc4e289911962270c5b98c1f13962ef401e8b1f158643bc574403d989e3e6c01e8b1515d609640518b3d1b460c1c11185ff0ddd00f66278f9b00ea2b048778ae6805700047f0813f138a264465889c3183e272c5de825515f62b8c5818abd15ee2be410b89d10256025c89e86bb0eaa052c2e78e4103d607241f28fb522b23f3a00fc0b500ce02a405080ad01ce067436187e5138a270c60f8b73023a368c2ca800a801f0044015803d00361afc07d800f003e0ae200dc7e51386307c00d8b271626419c574401b8fca27144c88cb113862dcc60f89cb177a006c1f683ef00862cbc5798209163a1954183878d0146030409b83910736185c4d680b0808704ec58a85fb04b100f60008011099e00ee2238c988057000c12a8afb141e2b8c5818af715f21e3432a86c30fca028c4e289cb138627346498991189e257c5de8c1f130a051c10f812b0d76052c2e781eb07ca05540a78e41005617ec013c027048d00ae000839f052e0be43ef8e8f1f6a1dc41e684d304c9004600880b5014202b4361802b004a1654070402b80020e343f289c3183e02a418583111d6a0d5c01082f318861d5410e841b1c820dcc90140118022008a012c00105aa316a011c0010616407474380cf2315008622384370245006e3f281eb138a272c4e185c50b962ef460f8b15142e2c740898b1280230004895838d06160c4475a80c7000a12a42c785890af603e422b85411d5a170412b84d909ae03ec07782611a2607aa002c00106160d5c06384370b11000e18f8001800a004423f800102ee000c04c8011000a0dbc0b380e501263a449648367002a1f741898839046e))) (q (q (ReplayFast.packedGroup 6 0x4cc3c6800d043200240e68283002604f402a800f008a147c0254009800608640bb81ff02660024012813c8013000c0038009025a1b140e785fb0b8a1954011888f02423254395872913d2279c1f78d5912be0e4410a88cf0d46185c23d80188047000c00381cf0bf617143b087630032000c00380090ec61d8409686c50bf6171432a8e0521aa276c4ea89e7102e24f46d180f317ae09c403983ce8033000c0038009025a1cac394801913ce27b46278985167a01c40374019800e0024394872b1b4603cc05c81310a56277c0d288d6801b001c0048003039e04b400281ff02ee17ec0998241001a07341418251084234ec2ba857313d2279c6ae8c4f21aa409c59e8f9b00620e1c48e840d04363b141ac81070055003601e80650e6e018400f82f906ae006c3b784eb0e2e30e4031400580920064002400b80ba0084217893500a60162002c003000a0a0c0e681cf03fe05dc099800d0432004c005813c8027000c0038009025a1b14009821708420ddc3e281d3122635743b08991189e27a44e89027167a368c377400d800a00d401d8064800b00140114009800607e2003c0e5000701ec00382810005001e0018fe100be03ea001c007005231f40018009000e00bc006807502d5003603380068007001c0018041005d000e00180a1016a195400680c3000e08740178067010e016463780e680eb0164003407383be185c0a0402f800600ba006c00700522e9c006402f80120932006c00300be021c05a800700b2039c10b8009005e01cc03580a9014204941da81c5138a272c4e1801312be2ef460f8d8f03da02141e7894b023202b42fd8c43042212d430b800c80e70064003400380f6000a033c02900f201942f38080802f4a6c04680a504f601f401f809c8007024c00180070052008421a8dfd002e081404740038006024c0038059000e00840048207005216540dd8067025e005c13f827b07c2217466e406f80620f5a008c02100de10cc2084003800e0064049800900b23acc09f89c5132232c41da80110b8208e40f5871d02320ae403987290296000a039c0070096018428a851f1a3a01d202cc02100b2016c0394011800e15fc01f80111d460a1c03789c880ef10c414280768127001c01487df0042007c04440539b2a014a042c605085203ca02fc007006f017c0148021003e01e4032807d01120214251803680f701ec0034001882a0002048c7470001023e05d8000811b09ac0004089852e0002042c2af0001020e0b180008103219c000407f9ff6000203ec18d000101ee7308000807300e400040798372000203bc7ed000101d66b6800080e70d14000406f858e0002036c339000101a67da800080cf497400040658622000202fc3c900010176929800080ab2d14000400380061882029c8ad0001013e6678000809b0e2c000403f81ae000201ec30b000100ae001838880530c34000402187f2000200fc39f000100260009253000f001c004801f00163acc0108007003e00240058eb31e5e0004004801f0016001c7598ccf008e0dbc03580f923c62df403481110a31007e0de8007197e007c004803d01f600ac01f8a43234a001c48580010012007c036871f0caa0194003823500be171473a817113b627744ea85951ab226dc1a5893d006a2a943d38311060e13ec0a08573093a24fc4a08d17079600a409480e88057000406a800700120dbc7fb8b450056147c7da90bb064e122c20281b101a23af412d843d08e100f60358006803f0004003830b087635a48d990df0035001e000803d00120dbc0058eb306163ad40038775095e01440038009007a002c000836f1d660c2c75a8775009e00ea003c03d0012002c759801f000e0dbc029804d012601a2029c02f25020e0c174404d80a6019c759802f003e0dbc93c805500ba18bc38f8aaf0806223a01ec03d009a01cc000806f006a092c2f3831080cb01940044073807a0134003800900e601be1d28000807b0004004804d06160dbc75a803d0621013603a806f00021b9c01a804d11ba405c188407582c201be0038009001601bc039c1bd03a20dec103406f8002072c005800703761654103406d81ce0dec070406980020c2c1ae400785ea001a017c08707060382003c0070012002c0708383010e0dec07382f906de00bc003800b0499019e5618383155900fe557837b15d500be4368108800f0004004800700ce00fa00fcacd07062ada003c00700120dbc033801d80020be4436925d005e007c13291b523b62a7c00e81af03de0cd2033c08b000d0196553837b15c5018e65d826480bf2b9c1bd8aaa80a72b041c18aaa805700041888ff70a3e2d1200dc00120360cea003c00100360024003802b007f44ac759402b8012000417c836f22561be45238035062200ec2b584a9007e4a7c3e3857b0b021d542e082af07ca34540158c94806b00d4000400780361e340298f230002002402e836f00aa0c2c3f1802505723ad45578ab713fe2aac55086550b8a17ec003898f13aa274459e8c15204e0e1c1c7839107ca251c0ad83451ab2076c02d82110d02185c24c81450af60ef4225804b0eaa08a2003c5fb0b8a195460f8bd9127a2f443c9800718860f141e78271129a0504108861680bb0e0c2ca8ac080ab0004185912b00763ad485d915f00c60a9c08b83d12099014e000830b0df2) (ReplayFast.packedGroup 3 0x13401e8d6913de03dc1a4801a8003001400181a7000212b40284001800a00240038003026605dc3ab81a703fe002c447871d0cc64524000400b800a000c0d384ad0076319c7ce80908013001400181be800b0bd40358f23000a04640018005007204f40e78133025a19540bb808b039a0a0c210800904321b143e28917177a358c3aa80568013022c00f801c800b000c00281770266002400181ff0bf604b432a800b039a00dc10c86c500221d54007800c8023356c090400f800e17ec38e8e410e72435401f89e7036e01f2006c037004201dc00b866f011201b4008805b002a020c38b40098006073c0bb800503fe)) (q (ReplayFast.packedGroup 2 0x4b407d800b0002001c00480030caa08d448581ff0b8a05c424c80350b023a1c03f400b806600240028003000e000411a8f2f03fe171421d804f026604b407d865502e21264005811101e203e402390c3108a161c26e400b8012001c002800301f604b400082351e5e07fc2e281330caa05c424c804f0876) (ReplayFast.packedGroup 1 0x1000a19a4001802d00010016002800700860002003c0270001001600082d100d22e9a000c0010cc6002c001c0350fbd000600280030266)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469308 : (runProg 6 (evenMask 217) (s2469308,get4 s2469308 0) p2469308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h64 h96 h100 h106 h107 h117 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2469308 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z889,Z3904,Z889,Z889⟩,Z1512,Z2392⟩,⟨⟨(R u71 Z310 71),Z3327,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z3997,Z1041,Z1041⟩,(R u1 Z1647 1),(R Z2565 u58 58)⟩,⟨⟨(R u44 Z531 44),Z3547,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1223 57),Z4088,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1914 6),(R u117 Z2729 117)⟩,⟨⟨(R u7 Z701 7),Z3759,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1391,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R u117 Z2845 117)⟩⟩,⟨⟨⟨Z35,(R Z3208 u125 125),Z35,Z35⟩,⟨Z921,Z3928,Z921,Z921⟩,Z1547,Z2422⟩,⟨⟨(R u1 Z373 1),Z3380,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z4015,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1722 100),Z2607⟩,⟨⟨(R Z579 u108 108),Z3589,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1271,Z4149,Z1271,Z1271⟩,(R u70 Z1950 70),Z2765⟩,⟨⟨Z743,Z3792,Z743,Z743⟩,(R u96 Z1413 96),Z2283,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z3947,Z951,Z951⟩,Z1571,Z2471⟩,⟨⟨Z427,Z3441,Z427,Z427⟩,⟨(R u7 Z1127 7),Z4040,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u107 Z1783 107),Z2648⟩,⟨⟨Z622,Z3633,Z622,Z622⟩,(R Z1319 u122 122),(R u71 Z1993 71),(R u117 Z2787 117)⟩,⟨⟨(R u1 Z804 1),Z3854,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1450,Z2329,Z2904⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3304,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z996,Z3973,Z996,Z996⟩,(R u96 Z1623 96),(R u121 Z2516 121)⟩,⟨⟨(R Z496 u43 43),Z3500,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1176,Z4062,Z1176,Z1176⟩,(R (R u100 Z1851 100) u108 108),Z2680⟩,⟨⟨(R u70 Z664 70),Z3701,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1362,Z2039,Z2823⟩,⟨⟨Z854,Z3879,Z854,Z854⟩,(R Z1479 u125 125),(R u106 Z2362 106),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3179 u58 58) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z896,Z3908,Z896,Z896⟩,Z1517,(R u107 Z2409 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3335,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z4001,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),Z2579⟩,⟨⟨(R u44 Z540 44),Z3566,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1231 57),Z4134,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1921 6),(R u117 Z2736 117)⟩,⟨⟨(R u71 Z714 71),Z3767,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1401 u32 32),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3227,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z3934,Z928,Z928⟩,Z1553,Z2432⟩,⟨⟨(R u1 Z385 1),Z3386,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1097 70),Z4023,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u106 (R u100 Z1730 100) 106),(R Z2619 u59 59)⟩,⟨⟨Z596,Z3598,Z596,Z596⟩,⟨Z1286,Z4154,Z1286,Z1286⟩,(R u7 Z1962 7),Z2770⟩,⟨⟨(R u96 Z768 96),Z3820,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1417,Z2300,Z2887⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3292,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z966,Z3951,Z966,Z966⟩,Z1576,(R Z2483 u108 108)⟩,⟨⟨(R u106 Z451 106),Z3458,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1142 71),Z4045,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1826 100),Z2654⟩,⟨⟨(R Z630 u69 69),Z3644,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1328,(R u71 Z2000 71),Z2792⟩,⟨⟨(R u65 Z821 65),Z3861,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1455,Z2337,Z2909⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u96 Z3308 96),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z3977,Z1001,Z1001⟩,(R u96 Z1627 96),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z503,Z3508,Z503,Z503⟩,⟨Z1190,Z4070,Z1190,Z1190⟩,Z1879,Z2684⟩,⟨⟨(R u70 Z673 70),Z3732,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1372 u123 123),(R u100 Z2048 100),(R Z2832 u53 53)⟩,⟨⟨Z863,Z3883,Z863,Z863⟩,Z1487,(R u106 Z2367 106),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3184 u58 58) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3912,Z902,Z902⟩,(R u96 Z1522 96),(R u107 Z2413 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3352,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),Z4007,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),(R Z2588 u122 122)⟩,⟨⟨Z555,Z3572,Z555,Z555⟩,⟨(R u121 Z1252 121),Z4139,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1935 70),(R u117 Z2745 117)⟩,⟨⟨(R u71 Z723 71),Z3776,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1405,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2862⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3234 u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z3938,Z935,Z935⟩,(R u96 Z1562 96),(R u44 Z2440 44)⟩,⟨⟨(R u65 Z399 65),Z3410,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z4028,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2633⟩,⟨⟨(R Z604 u5 5),Z3606,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1294 u58 58),Z4162,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1971 7),(R Z2778 u53 53)⟩,⟨⟨(R u96 Z777 96),Z3826,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1421,Z2306,Z2892⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3296,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z975,Z3963,Z975,Z975⟩,(R u96 Z1614 96),(R Z2487 u108 108)⟩,⟨⟨Z459,Z3472,Z459,Z459⟩,⟨(R u71 Z1150 71),Z4049,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1835 100),Z2662⟩,⟨⟨(R u6 Z642 6),Z3663,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1344 u59 59),Z2005,Z2797⟩,⟨⟨(R u65 Z830 65),Z3866,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1462,(R Z2351 u42 42),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3317,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3981,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u96 Z1634 96),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u107 Z510 107),Z3515,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u96 Z1198 96),Z4075,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1889,Z2688⟩,⟨⟨(R u70 Z679 70),Z3739,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1377,Z2061,(R u117 Z2836 117)⟩,⟨⟨Z873,Z3895,Z873,Z873⟩,Z1499,(R u106 Z2372 106),(R (R Z3103 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3204,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z3924,Z911,Z911⟩,Z1532,Z2418⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3373,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),Z4011,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,(R Z2593 u122 122)⟩,⟨⟨(R Z575 u108 108),Z3579,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1260 121),Z4144,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1944 70),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3784,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R u44 (R (R (R Z2245 u36 36) u42 42) u43 43) 44),Z2875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3247,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z3943,Z945,Z945⟩,(R u96 Z1566 96),Z2464⟩,⟨⟨(R u65 Z411 65),Z3422,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1118 7),Z4032,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1775 100),Z2643⟩,⟨⟨Z613,Z3611,Z613,Z613⟩,⟨Z1307,Z4166,Z1307,Z1307⟩,(R u7 Z1978 7),(R u117 Z2783 117)⟩,⟨⟨Z792,Z3830,Z792,Z792⟩,Z1431,(R (R Z2325 u105 105) u125 125),Z2899⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u96 Z3300 96),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z3967,Z986,Z986⟩,(R u96 Z1619 96),(R u57 Z2497 57)⟩,⟨⟨Z468,Z3486,Z468,Z468⟩,⟨(R u71 Z1156 71),Z4057,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R u100 Z1847 100) u108 108),(R u100 Z2676 100)⟩,⟨⟨(R u6 Z651 6),Z3689,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1348 u59 59),Z2025,Z2812⟩,⟨⟨Z840,Z3875,Z840,Z840⟩,Z1471,Z2358,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3321,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u117 Z1034 117),Z3985,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u96 Z1638 96),Z2548⟩,⟨⟨(R u107 Z519 107),Z3522,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u96 Z1207 96),Z4083,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R Z1900 u69 69),(R u100 Z2692 100)⟩,⟨⟨(R u7 Z694 7),Z3750,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1384,(R u106 Z2161 106),Z2840⟩,⟨⟨Z880,Z3900,Z880,Z880⟩,(R u96 Z1508 96),Z2384,(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3167,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z892,Z3905,Z892,Z892⟩,Z1513,Z2396⟩,⟨⟨(R u71 Z311 71),Z3328,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1043 117),Z3998,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u1 Z1649 1),(R Z2567 u58 58)⟩,⟨⟨(R u44 Z534 44),Z3550,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1225 57),Z4089,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1915 6),(R u117 Z2730 117)⟩,⟨⟨(R u7 Z703 7),Z3760,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1395,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z924,Z3931,Z924,Z924⟩,Z1549,Z2424⟩,⟨⟨(R u1 Z377 1),Z3382,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1091 70),Z4016,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u106 Z1724 106),(R Z2615 u59 59)⟩,⟨⟨Z580,Z3591,Z580,Z580⟩,⟨Z1274,Z4150,Z1274,Z1274⟩,(R u70 Z1951 70),Z2766⟩,⟨⟨Z746,Z3816,Z746,Z746⟩,(R u96 Z1414 96),Z2289,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3262 u123 123),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z952,Z3948,Z952,Z952⟩,Z1572,Z2475⟩,⟨⟨Z433,Z3443,Z433,Z433⟩,⟨(R u7 Z1129 7),Z4041,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,Z2649⟩,⟨⟨Z625,Z3635,Z625,Z625⟩,(R Z1320 u122 122),(R u71 Z1994 71),(R u117 Z2788 117)⟩,⟨⟨(R u1 Z808 1),Z3858,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1451,Z2331,Z2906⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z3305 96),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3974,Z998,Z998⟩,(R u96 Z1624 96),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R Z498 u43 43),Z3501,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨(R Z1184 u32 32),Z4063,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1857,(R u100 Z2681 100)⟩,⟨⟨(R u70 Z667 70),Z3703,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1365,(R u100 Z2042 100),Z2824⟩,⟨⟨Z856,Z3880,Z856,Z856⟩,(R Z1480 u125 125),Z2363,(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3180 u58 58) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z3909,Z897,Z897⟩,(R u96 Z1518 96),Z2410⟩,⟨⟨Z315,Z3339,Z315,Z315⟩,⟨Z1057,Z4002,Z1057,Z1057⟩,(R u65 Z1670 65),Z2580⟩,⟨⟨(R u44 Z542 44),Z3568,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u121 Z1246 121),Z4136,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1923 6),(R u117 Z2738 117)⟩,⟨⟨(R u71 Z717 71),Z3773,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1402 96),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3231,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z3935,Z929,Z929⟩,(R Z1555 u32 32),Z2435⟩,⟨⟨(R u1 Z386 1),Z3388,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1099 70),Z4024,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1731 100),Z2621⟩,⟨⟨Z599,Z3599,Z599,Z599⟩,⟨(R Z1291 u58 58),Z4155,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1965 7),Z2771⟩,⟨⟨Z769,Z3823,Z769,Z769⟩,(R u96 Z1418 96),Z2301,Z2888⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3293,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3952,Z972,Z972⟩,Z1578,(R Z2484 u108 108)⟩,⟨⟨Z453,Z3469,Z453,Z453⟩,⟨(R u71 Z1144 71),Z4046,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1828 100),Z2656⟩,⟨⟨Z633,Z3645,Z633,Z633⟩,Z1333,(R u71 Z2002 71),Z2793⟩,⟨⟨(R u65 Z824 65),Z3862,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1456,Z2339,Z2910⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u96 Z3309 96),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1002,Z3978,Z1002,Z1002⟩,(R u96 Z1628 96),(R u121 Z2528 121)⟩,⟨⟨(R u107 Z504 107),Z3509,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u96 Z1191 96),Z4071,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u117 Z1881 117),(R u100 Z2685 100)⟩,⟨⟨(R u70 Z674 70),Z3733,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1373 u123 123),(R u100 Z2049 100),(R u117 Z2833 117)⟩,⟨⟨Z866,Z3884,Z866,Z866⟩,Z1488,(R u106 Z2368 106),(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3198,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,Z3921,Z903,Z903⟩,(R u96 Z1523 96),(R u107 Z2414 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3353,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z4008,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1682 65),(R Z2589 u122 122)⟩,⟨⟨Z556,Z3574,Z556,Z556⟩,⟨(R u121 Z1255 121),Z4140,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1938 70),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3778,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1406 96),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z3939,Z937,Z937⟩,(R u96 Z1563 96),(R u44 Z2446 44)⟩,⟨⟨(R u65 Z402 65),Z3413,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1105,Z4029,Z1105,Z1105⟩,Z1758,Z2639⟩,⟨⟨Z609,Z3608,Z609,Z609⟩,⟨(R Z1295 u58 58),Z4163,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1974 7),(R u117 Z2780 117)⟩,⟨⟨(R u96 Z781 96),Z3827,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1425,Z2311,Z2896⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u96 Z3297 96),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z976,Z3964,Z976,Z976⟩,(R u96 Z1615 96),Z2488⟩,⟨⟨(R u106 Z460 106),Z3477,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u71 Z1152 71),Z4054,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1837 100),Z2665⟩,⟨⟨(R u6 Z644 6),Z3665,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1345 u59 59),Z2011,Z2805⟩,⟨⟨(R u65 Z832 65),Z3868,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1465,(R Z2354 u42 42),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3318,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3982,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u96 Z1635 96),Z2541⟩,⟨⟨Z512,Z3517,Z512,Z512⟩,⟨(R u96 Z1200 96),Z4076,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u117 Z1890 117),(R u100 Z2689 100)⟩,⟨⟨Z682,Z3743,Z682,Z682⟩,Z1378,(R u57 Z2081 57),Z2837⟩,⟨⟨Z875,Z3896,Z875,Z875⟩,Z1500,(R u106 Z2374 106),(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3205 u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z3925,Z913,Z913⟩,Z1534,(R u107 Z2419 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3375,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),Z4012,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1699,Z2594⟩,⟨⟨(R Z576 u108 108),Z3581,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1261 121),Z4145,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1946 70),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3786,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,(R u44 (R (R (R Z2247 u36 36) u42 42) u43 43) 44),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3257,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z3944,Z947,Z947⟩,(R u96 Z1567 96),Z2465⟩,⟨⟨(R Z417 u105 105),Z3424,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1120 7),Z4033,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u107 (R u100 Z1777 100) 107),(R Z2644 u123 123)⟩,⟨⟨Z616,Z3613,Z616,Z616⟩,⟨Z1312,Z4167,Z1312,Z1312⟩,Z1979,(R u117 Z2784 117)⟩,⟨⟨(R u1 Z795 1),Z3833,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1432,(R Z2326 u125 125),Z2901⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3301,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z989,Z3968,Z989,Z989⟩,(R u96 Z1620 96),(R u57 Z2502 57)⟩,⟨⟨Z474,Z3489,Z474,Z474⟩,⟨Z1158,Z4059,Z1158,Z1158⟩,(R u100 Z1848 100),Z2677⟩,⟨⟨(R u6 Z653 6),Z3690,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1350,(R Z2033 u36 36),Z2813⟩,⟨⟨Z845,Z3876,Z845,Z845⟩,(R Z1476 u125 125),Z2359,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3322,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z3986,Z1035,Z1035⟩,(R u96 Z1639 96),Z2554⟩,⟨⟨Z521,Z3524,Z521,Z521⟩,⟨Z1212,Z4084,Z1212,Z1212⟩,Z1905,(R u100 Z2693 100)⟩,⟨⟨(R u7 Z695 7),Z3756,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1385,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z2841⟩,⟨⟨Z882,Z3901,Z882,Z882⟩,(R u96 Z1509 96),Z2385,(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3168,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,Z3906,Z894,Z894⟩,Z1514,Z2398⟩,⟨⟨(R u71 Z312 71),Z3331,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u117 Z1045 117),Z3999,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u1 Z1653 1),Z2568⟩,⟨⟨(R u44 Z536 44),Z3563,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R u57 Z1226 57),Z4132,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1918 6),(R u117 Z2732 117)⟩,⟨⟨(R u7 Z704 7),Z3762,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1398 u32 32),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z3932,Z925,Z925⟩,Z1550,(R u107 Z2425 107)⟩,⟨⟨(R u1 Z379 1),Z3384,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z4017,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,(R Z2616 u59 59)⟩,⟨⟨Z584,Z3593,Z584,Z584⟩,⟨Z1275,Z4151,Z1275,Z1275⟩,Z1952,Z2767⟩,⟨⟨Z752,Z3817,Z752,Z752⟩,Z1415,Z2297,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z3263 u123 123) u125 125),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z956,Z3949,Z956,Z956⟩,Z1573,Z2476⟩,⟨⟨(R Z443 u42 42),Z3445,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u7 Z1130 7),Z4042,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 Z1786 107),Z2651⟩,⟨⟨(R Z627 u69 69),Z3641,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1321 u122 122),(R u71 Z1997 71),Z2790⟩,⟨⟨(R u1 Z811 1),Z3859,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1453,Z2332,Z2907⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u96 Z3306 96),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z3975,Z999,Z999⟩,(R u96 Z1625 96),(R u121 Z2522 121)⟩,⟨⟨(R Z500 u43 43),Z3505,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R Z1187 u32 32),Z4068,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1863,Z2682⟩,⟨⟨(R u70 Z668 70),Z3706,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1370 u123 123),(R u100 Z2043 100),(R Z2829 u53 53)⟩,⟨⟨Z858,Z3881,Z858,Z858⟩,Z1481,Z2365,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3181 u58 58) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z3910,Z898,Z898⟩,(R u96 Z1519 96),Z2411⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3341,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4003,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),Z2583⟩,⟨⟨(R u44 Z543 44),Z3569,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u121 Z1249 121),Z4137,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1924 6),(R u117 Z2739 117)⟩,⟨⟨(R u71 Z720 71),Z3774,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1403,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3232 u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z3936,Z931,Z931⟩,(R Z1558 u32 32),(R u44 Z2436 44)⟩,⟨⟨Z391,Z3390,Z391,Z391⟩,⟨(R u70 Z1100 70),Z4025,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u106 (R u100 Z1733 100) 106),Z2623⟩,⟨⟨(R Z601 u5 5),Z3602,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1292 u58 58),Z4156,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1967 7),(R Z2776 u53 53)⟩,⟨⟨(R u96 Z771 96),Z3824,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1419 96),Z2302,Z2889⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u96 Z3294 96),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z973,Z3961,Z973,Z973⟩,Z1579,Z2485⟩,⟨⟨(R u106 Z454 106),Z3470,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u71 Z1146 71),Z4047,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1829 100),Z2658⟩,⟨⟨(R u6 Z638 6),Z3651,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1334,(R u71 Z2003 71),Z2794⟩,⟨⟨(R u65 Z826 65),Z3863,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1459,Z2343,Z2911⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u96 Z3310 96),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1003,Z3979,Z1003,Z1003⟩,(R u96 Z1629 96),(R u121 Z2529 121)⟩,⟨⟨Z506,Z3510,Z506,Z506⟩,⟨(R u96 Z1194 96),Z4073,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u117 Z1884 117),Z2686⟩,⟨⟨(R u70 Z676 70),Z3735,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1374 u123 123),Z2051,(R u117 Z2834 117)⟩,⟨⟨Z868,Z3885,Z868,Z868⟩,Z1490,Z2369,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3199,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z3922,Z905,Z905⟩,Z1525,(R u107 Z2415 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3357,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1071 6),Z4009,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1685 65),(R Z2591 u122 122)⟩,⟨⟨Z565,Z3575,Z565,Z565⟩,⟨(R u121 Z1257 121),Z4141,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1940 70),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3780,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1407 96),(R u44 Z2242 44),Z2869⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3245,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z3940,Z939,Z939⟩,(R u96 Z1564 96),(R u44 Z2448 44)⟩,⟨⟨(R u65 Z405 65),Z3415,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z4030,Z1110,Z1110⟩,(R (R Z1768 u36 36) u43 43),(R Z2641 u123 123)⟩,⟨⟨Z610,Z3609,Z610,Z610⟩,⟨Z1298,Z4164,Z1298,Z1298⟩,(R u7 Z1976 7),(R u117 Z2781 117)⟩,⟨⟨(R u96 Z784 96),Z3828,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1428,Z2317,Z2897⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3298,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z977,Z3965,Z977,Z977⟩,(R u96 Z1616 96),(R u57 Z2490 57)⟩,⟨⟨(R u106 Z463 106),Z3479,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u71 Z1153 71),Z4055,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1841 100),Z2674⟩,⟨⟨(R u6 Z647 6),Z3670,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1346 u59 59),Z2013,Z2806⟩,⟨⟨(R u65 Z835 65),Z3873,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1466,(R u106 Z2356 106),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3319,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1031,Z3983,Z1031,Z1031⟩,(R u96 Z1636 96),Z2542⟩,⟨⟨(R u107 Z513 107),Z3519,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1202,Z4081,Z1202,Z1202⟩,(R u117 Z1892 117),(R u100 Z2690 100)⟩,⟨⟨Z686,Z3746,Z686,Z686⟩,Z1379,(R u57 Z2083 57),Z2838⟩,⟨⟨Z876,Z3897,Z876,Z876⟩,(R Z1502 u32 32),Z2379,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3206 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,Z3926,Z916,Z916⟩,Z1545,(R u107 Z2420 107)⟩,⟨⟨Z368,Z3376,Z368,Z368⟩,⟨(R u6 Z1077 6),Z4013,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1715 u36 36) u42 42),Z2595⟩,⟨⟨(R Z577 u108 108),Z3582,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1263,Z4146,Z1263,Z1263⟩,(R u70 Z1947 70),Z2753⟩,⟨⟨Z735,Z3787,Z735,Z735⟩,Z1411,Z2276,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z949,Z3945,Z949,Z949⟩,(R u96 Z1569 96),Z2469⟩,⟨⟨Z421,Z3425,Z421,Z421⟩,⟨(R u7 Z1124 7),Z4034,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1778 100),(R Z2646 u123 123)⟩,⟨⟨Z618,Z3620,Z618,Z618⟩,(R Z1317 u122 122),(R u71 Z1988 71),(R u117 Z2785 117)⟩,⟨⟨(R u1 Z798 1),Z3835,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1434,(R (R Z2327 u105 105) u125 125),Z2902⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3302,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z3971,Z990,Z990⟩,(R u96 Z1621 96),(R u57 Z2503 57)⟩,⟨⟨Z477,Z3491,Z477,Z477⟩,⟨Z1163,Z4060,Z1163,Z1163⟩,(R (R u100 Z1849 100) u108 108),Z2678⟩,⟨⟨Z656,Z3696,Z656,Z656⟩,Z1351,(R Z2034 u36 36),Z2814⟩,⟨⟨Z847,Z3877,Z847,Z847⟩,(R Z1477 u125 125),(R u106 Z2360 106),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3323,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u117 Z1037 117),Z3987,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1640,(R Z2562 u58 58)⟩,⟨⟨Z527,Z3545,Z527,Z527⟩,⟨Z1216,Z4086,Z1216,Z1216⟩,(R u6 Z1909 6),Z2695⟩,⟨⟨(R u7 Z697 7),Z3757,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1389,(R (R u106 (R Z2165 u105 105) 106) u108 108),(R u117 Z2843 117)⟩,⟨⟨Z884,Z3902,Z884,Z884⟩,(R u96 Z1510 96),Z2386,(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3178,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z895,Z3907,Z895,Z895⟩,Z1516,(R Z2404 u43 43)⟩,⟨⟨(R u71 Z313 71),Z3333,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1048 117),Z4000,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u1 Z1655 1),Z2570⟩,⟨⟨(R u44 Z537 44),Z3564,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u57 Z1229 57),Z4133,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1920 6),(R u117 Z2733 117)⟩,⟨⟨(R u7 Z706 7),Z3763,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1400 u32 32),(R u107 Z2214 107),Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3211,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z3933,Z926,Z926⟩,Z1552,(R u107 Z2427 107)⟩,⟨⟨(R u1 Z383 1),Z3385,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1095 70),Z4018,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u106 Z1727 106),(R Z2618 u59 59)⟩,⟨⟨Z590,Z3596,Z590,Z590⟩,⟨Z1280,Z4152,Z1280,Z1280⟩,Z1958,Z2768⟩,⟨⟨(R Z760 u32 32),Z3818,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1416,Z2299,Z2886⟩⟩,⟨⟨⟨Z188,Z3291,Z188,Z188⟩,⟨Z962,Z3950,Z962,Z962⟩,Z1575,(R Z2482 u108 108)⟩,⟨⟨Z448,Z3446,Z448,Z448⟩,⟨(R u71 Z1139 71),Z4044,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u107 Z1789 107),Z2652⟩,⟨⟨(R Z628 u69 69),Z3642,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1322,(R u71 Z1999 71),Z2791⟩,⟨⟨Z814,Z3860,Z814,Z814⟩,Z1454,Z2333,Z2908⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3307,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z3976,Z1000,Z1000⟩,(R u96 Z1626 96),(R u121 Z2523 121)⟩,⟨⟨Z501,Z3506,Z501,Z501⟩,⟨(R Z1189 u32 32),Z4069,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R (R Z1875 u5 5) u53 53),(R u100 Z2683 100)⟩,⟨⟨(R u70 Z670 70),Z3725,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1371 u123 123),Z2045,(R Z2830 u53 53)⟩,⟨⟨Z860,Z3882,Z860,Z860⟩,Z1486,(R u106 Z2366 106),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3183 u58 58),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z900,Z3911,Z900,Z900⟩,(R u96 Z1520 96),Z2412⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3351,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),Z4004,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1676 65),Z2586⟩,⟨⟨Z548,Z3570,Z548,Z548⟩,⟨(R u121 Z1251 121),Z4138,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1925 6),(R u117 Z2742 117)⟩,⟨⟨(R u71 Z721 71),Z3775,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1404,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2860⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3233 u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,Z3937,Z933,Z933⟩,(R u96 Z1561 96),Z2437⟩,⟨⟨(R u65 Z396 65),Z3403,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4026,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u106 Z1736 106),Z2627⟩,⟨⟨(R Z602 u5 5),Z3603,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1293 u58 58),Z4157,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1968 7),(R Z2777 u53 53)⟩,⟨⟨(R u96 Z775 96),Z3825,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1420 96),Z2304,Z2890⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3295,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z974,Z3962,Z974,Z974⟩,Z1586,(R Z2486 u108 108)⟩,⟨⟨(R u106 Z457 106),Z3471,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u71 Z1148 71),Z4048,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1831 100),Z2660⟩,⟨⟨(R u6 Z641 6),Z3661,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1339,(R u71 Z2004 71),Z2796⟩,⟨⟨(R u65 Z828 65),Z3864,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1460,Z2345,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3311,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3980,Z1004,Z1004⟩,(R u96 Z1630 96),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u107 Z507 107),Z3512,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1196,Z4074,Z1196,Z1196⟩,(R u117 Z1886 117),(R u100 Z2687 100)⟩,⟨⟨(R u70 Z677 70),Z3737,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1375,(R u100 Z2054 100),(R u117 Z2835 117)⟩,⟨⟨Z872,Z3886,Z872,Z872⟩,Z1491,Z2371,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3200,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z3923,Z907,Z907⟩,Z1526,Z2416⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3372,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),Z4010,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1687 u105 105),(R Z2592 u122 122)⟩,⟨⟨Z574,Z3577,Z574,Z574⟩,⟨(R u121 Z1258 121),Z4143,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1941 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3783,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1408 96),(R u44 (R (R (R Z2244 u36 36) u42 42) u43 43) 44),Z2871⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3246,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z3942,Z942,Z942⟩,(R u96 Z1565 96),(R Z2459 u64 64)⟩,⟨⟨(R u65 Z408 65),Z3417,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1116 7),Z4031,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u107 (R u100 Z1774 100) 107),(R Z2642 u123 123)⟩,⟨⟨Z612,Z3610,Z612,Z612⟩,⟨Z1303,Z4165,Z1303,Z1303⟩,(R u7 Z1977 7),(R u117 Z2782 117)⟩,⟨⟨Z787,Z3829,Z787,Z787⟩,Z1430,(R (R Z2323 u105 105) u125 125),Z2898⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u96 Z3299 96),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z979,Z3966,Z979,Z979⟩,(R u96 Z1617 96),(R u57 Z2496 57)⟩,⟨⟨(R u106 Z466 106),Z3481,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u71 Z1155 71),Z4056,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R u100 Z1846 100) u108 108),Z2675⟩,⟨⟨(R u6 Z650 6),Z3684,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1347 u59 59),Z2019,Z2811⟩,⟨⟨(R u65 Z837 65),Z3874,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1468,Z2357,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3320,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z3984,Z1032,Z1032⟩,(R u96 Z1637 96),Z2545⟩,⟨⟨(R u107 Z516 107),Z3521,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u96 Z1204 96),Z4082,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u117 Z1895 117),Z2691⟩,⟨⟨(R u7 Z691 7),Z3749,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1383,(R (R Z2086 u42 42) u43 43),Z2839⟩,⟨⟨Z878,Z3899,Z878,Z878⟩,(R Z1505 u32 32),Z2382,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3207 u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z3927,Z919,Z919⟩,Z1546,(R u107 Z2421 107)⟩,⟨⟨(R u1 Z370 1),Z3378,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z4014,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u106 (R u100 Z1721 100) 106),Z2601⟩,⟨⟨(R Z578 u108 108),Z3585,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1269,Z4147,Z1269,Z1269⟩,(R u70 Z1949 70),Z2764⟩,⟨⟨Z739,Z3789,Z739,Z739⟩,(R u96 Z1412 96),Z2280,Z2882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,Z3946,Z950,Z950⟩,(R u96 Z1570 96),Z2470⟩,⟨⟨Z424,Z3437,Z424,Z424⟩,⟨(R u7 Z1126 7),Z4039,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 (R u100 Z1780 100) 107),Z2647⟩,⟨⟨Z619,Z3632,Z619,Z619⟩,(R Z1318 u122 122),(R u71 Z1991 71),(R u117 Z2786 117)⟩,⟨⟨(R u1 Z802 1),Z3837,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1440,(R (R Z2328 u105 105) u125 125),Z2903⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z3303 96),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z3972,Z992,Z992⟩,(R u96 Z1622 96),(R Z2511 u53 53)⟩,⟨⟨Z480,Z3495,Z480,Z480⟩,⟨Z1170,Z4061,Z1170,Z1170⟩,(R (R u100 Z1850 100) u108 108),(R u100 Z2679 100)⟩,⟨⟨(R u70 Z661 70),Z3697,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1360,(R u100 Z2038 100),Z2815⟩,⟨⟨Z849,Z3878,Z849,Z849⟩,(R Z1478 u125 125),(R u106 Z2361 106),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3324,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u117 Z1039 117),Z3988,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u1 Z1644 1),(R Z2563 u58 58)⟩,⟨⟨Z529,Z3546,Z529,Z529⟩,⟨(R u57 Z1220 57),Z4087,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1912 6),(R u117 Z2727 117)⟩,⟨⟨(R u7 Z700 7),Z3758,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1390,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R u117 Z2844 117)⟩,⟨⟨Z886,Z3903,Z886,Z886⟩,(R u96 Z1511 96),Z2390,(R u57 Z3124 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469308 ok2469308)
