import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2477655 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 44535120453641) (lf 1908841)) (node (node (lf 12013723795) (lf 3506547) (lf 12013723795) (lf 12013723795)) (lf 31339772813337) (lf 14027448523) (lf 24831279186)) (node (node (lf 7969822186296669536392) (lf 12080783412) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115557187741) (lf 119311240331416) (lf 141304224768237)) (node (node (lf 53330676293661) (lf 12214599734) (lf 53330676293661) (lf 53330676293661)) (lf 106115691421857) (lf 69825498701855) (lf 3293453))) (node (node (node (lf 1188972293469110281) (lf 3178833) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 12550824083) (lf 128106595131529) (lf 128108608430249)) (node (node (lf 117108525670547) (lf 3473789) (lf 117108525670547) (lf 117108525670547)) (lf 66524816023577) (lf 5436448841) (lf 17114783927)) (node (node (lf 981886983952629915) (lf 15436226662) (lf 981886983952629915) (lf 981886983952629915)) (lf 9298023808194401697948) (lf 122610245001371) (lf 1720444884831944766)) (node (node (lf 127005338443943) (lf 119859653066816) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595545760) (lf 53332690051105) (lf 3375385))) (node (node (node (lf 1417373) (lf 3490139) (lf 1417373) (lf 1417373)) (lf 101716973625493) (lf 113263389532354) (lf 138554371571884)) (node (node (lf 87421443301523) (lf 12214902838) (lf 87421443301523) (lf 87421443301523)) (lf 136901614280873) (lf 14698569875) (lf 141303956185273)) (node (node (lf 14832378013) (lf 126454038577176) (lf 14832378013) (lf 14832378013)) (lf 106115691372719) (lf 68725718605853) (lf 140204310257855)) (node (node (lf 92919941079177) (lf 136353669906516) (lf 92919941079177) (lf 92919941079177)) (lf 178126521466949) (lf 15906660517) (lf 3506473))) (node (node (node (lf 1695919) (lf 3539303) (lf 1695919) (lf 1695919)) (lf 105015777091735) (lf 14832771277) (lf 139654017433774)) (node (node (lf 10330428900450345582600) (lf 12214919222) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 855787295844221082) (lf 972894631594852500) (lf 17114833147)) (node (node (lf 10805829787) (lf 100067638165556) (lf 10805829787) (lf 10805829787)) (lf 9371810785588483047582) (lf 139103053717661) (lf 3219847)) (node (node (lf 8560118009301034123400) (lf 139654620758136) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6912811079) (lf 1612349146718330950) (lf 3506487)))) (node (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (lf 106114751783085) (lf 12101424440460528091144) (lf 66527500755017)) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023607) (lf 13893198023) (lf 2023603)) (node (node (lf 155033153011739) (lf 1523857) (lf 155033153011739) (lf 155033153011739)) (lf 139100906021045) (lf 52233044189259) (lf 141304224653501)) (node (node (lf 87046201075363972919820304) (lf 139650191573046) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 141300197744825) (lf 69825364451407) (lf 3244303))) (node (node (node (lf 6198790635083801870468) (lf 3424597) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1387141674337476628) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (lf 101717107974297) (lf 114912858317001) (lf 25233924200)) (node (node (lf 2214830101) (lf 16912621692) (lf 2214830101) (lf 2214830101)) (lf 1564735) (lf 9224371956933029609626) (lf 141304358985967)) (node (node (lf 1035923583082487942) (lf 138551351017536) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 13356277955) (lf 12986944728738600452128) (lf 3490073))) (node (node (node (lf 253969) (lf 3375457) (lf 253969) (lf 253969)) (lf 828761849185206420) (lf 6241755211) (lf 909391)) (node (node (lf 711652314142883974) (lf 14228168788) (lf 711652314142883974) (lf 711652314142883974)) (lf 136902151184537) (lf 1531274456545771540) (lf 1153058410315186360)) (node (node (lf 8117414157133615939732) (lf 98967321215016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200686117023) (lf 68725987057741) (lf 9445881521099733975230)) (node (node (lf 101716705222821) (lf 126458467762266) (lf 101716705222821) (lf 101716705222821)) (lf 13490495683) (lf 15637979301) (lf 3260721))) (node (node (node (lf 270353) (lf 3285391) (lf 270353) (lf 270353)) (lf 100617327796375) (lf 15906611405) (lf 7449976881)) (node (node (lf 88520954929289) (lf 14228185172) (lf 88520954929289) (lf 88520954929289)) (lf 1126003273486450842) (lf 5570617367) (lf 17114816699)) (node (node (lf 10671579287) (lf 116560312827956) (lf 10671579287) (lf 10671579287)) (lf 35738356260913) (lf 1135028616763637916) (lf 3482023)) (node (lf 15906250925) (lf 127007083520195) (lf 131407277777095) (lf 3162431)))) (node (node (node (node (lf 1351813) (lf 3375433) (lf 1351813) (lf 1351813)) (lf 864788446912544912) (lf 119310502125765) (lf 8121032745)) (node (node (lf 46732801155093) (lf 3506553) (lf 46732801155093) (lf 46732801155093)) (lf 35737953542185) (lf 16040714439) (lf 1859795)) (node (node (lf 120407060603027) (lf 13422960712) (lf 120407060603027) (lf 120407060603027)) (lf 106115557138589) (lf 122610379350227) (lf 1153060609606910140)) (node (node (lf 864779649745649808) (lf 14631256154) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557171377) (lf 140202699612367) (lf 3195157))) (node (node (node (lf 630801) (lf 3408215) (lf 630801) (lf 630801)) (lf 169328817643540) (lf 1663051) (lf 1630370142700273738)) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136902151184567) (lf 1728595) (lf 206716307046456)) (node (node (lf 6241361941) (lf 98966247473176) (lf 6241361941) (lf 6241361941)) (lf 69823216672799) (lf 53332555817045) (lf 141304358953183)) (node (node (lf 31339370061833) (lf 13422559304) (lf 31339370061833) (lf 31339370061833)) (lf 13624729795) (lf 1585320401323032608) (lf 3277083))) (node (node (node (lf 1302673) (lf 3490145) (lf 1302673) (lf 1302673)) (lf 34638441930775) (lf 6241755205) (lf 8523735143)) (node (node (lf 1253401) (lf 16644087928) (lf 1253401) (lf 1253401)) (lf 9150418326558640242840) (lf 119311307530437) (lf 1153058409375531192)) (node (node (lf 4228128799) (lf 109962437656616) (lf 4228128799) (lf 4228128799)) (lf 140200551866543) (lf 105180088500219139439820828) (lf 141304359002361)) (node (node (lf 128105521160357) (lf 15435874400) (lf 128105521160357) (lf 128105521160357)) (lf 117111747322053) (lf 127558517031076) (lf 3424565))) (node (node (node (lf 1319057) (lf 3457393) (lf 1319057) (lf 1319057)) (lf 9076653869361651925158) (lf 5436465223) (lf 7047094321)) (node (node (lf 88520954912905) (lf 16644104312) (lf 88520954912905) (lf 88520954912905)) (lf 68723839311925) (lf 188022797254678) (lf 68727731888189)) (node (node (lf 14966579351) (lf 136351522422836) (lf 14966579351) (lf 14966579351)) (lf 35738222010401) (lf 6510338139) (lf 3178761)) (node (lf 1062952877965025444) (lf 1035937878814244998) (lf 131407143526567) (lf 3350935)))) (node (node (node (node (lf 1368199) (lf 3490121) (lf 1368199) (lf 1368199)) (lf 12550840499) (lf 128106595147913) (lf 15638257865)) (node (node (lf 86321931657363) (lf 3375485) (lf 86321931657363) (lf 86321931657363)) (lf 66524279119913) (lf 53331750412361) (lf 17114800375)) (node (node (lf 120409073901723) (lf 14630920282) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 121510733439179) (lf 2089087)) (node (node (lf 12148088997) (lf 16912957564) (lf 12148088997) (lf 12148088997)) (lf 141300197695665) (lf 139652943790238) (lf 3211543))) (node (node (node (lf 1679505) (lf 3539287) (lf 1679505) (lf 1679505)) (lf 103915996995733) (lf 113813212455107) (lf 8389501005)) (node (node (lf 2080579607) (lf 1187973) (lf 2080579607) (lf 2080579607)) (lf 106115288703145) (lf 14698586323) (lf 136905775456473)) (node (node (lf 12684861595) (lf 109961363914776) (lf 12684861595) (lf 12684861595)) (lf 106115691405495) (lf 51133398294605) (lf 141304358756543)) (node (node (lf 10920940896786848227336) (lf 139651399532616) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 8338874188302428700867) (lf 15906709731) (lf 3375401))) (node (node (node (lf 1433735) (lf 3408231) (lf 1433735) (lf 1433735)) (lf 1396149973103861782) (lf 13758980293) (lf 140203773452463)) (node (node (lf 31338296188937) (lf 1187975) (lf 31338296188937) (lf 31338296188937)) (lf 105016045559963) (lf 119311307415701) (lf 8389615707)) (node (node (lf 6375596059) (lf 126455112319016) (lf 6375596059) (lf 6375596059)) (lf 7084410014100092207262) (lf 121510733455517) (lf 141304291885304)) (node (node (lf 6789194545579406164104) (lf 136354877866086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7822338331541218279556) (lf 1612349146718330950) (lf 3359031))) (node (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (lf 9076653868811560468630) (lf 7449731147) (lf 1657385143260282928)) (node (node (lf 119309428007061) (lf 10201735192) (lf 119309428007061) (lf 119309428007061)) (lf 1423205656265465908) (lf 119311307448473) (lf 1711436586065559612)) (node (node (lf 53328528793625) (lf 105565330604086) (lf 53328528793625) (lf 53328528793625)) (lf 11806208975238511067168) (lf 6510338127) (lf 3178765)) (node (lf 12819226791) (lf 44535120453701) (lf 8781695141208057757862) (lf 3473729))))) (node (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (lf 4362477609) (lf 57729259986953) (lf 8121032807)) (node (node (lf 14161207443) (lf 3539315) (lf 14161207443) (lf 14161207443)) (lf 66524279136309) (lf 14027448519) (lf 2056439)) (node (node (lf 7969822190145161576584) (lf 12214255633) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139101174472891) (lf 136354006204568) (lf 141304224768221)) (node (node (lf 53330676293657) (lf 126456051843126) (lf 53330676293657) (lf 53330676293657)) (lf 141300197744829) (lf 6376087631) (lf 3326221))) (node (node (node (lf 1188989885655154697) (lf 3342673) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 837769598330101906) (lf 128107668971721) (lf 16712016073)) (node (node (lf 117110136283283) (lf 3506557) (lf 117110136283283) (lf 117110136283283)) (lf 66524279021593) (lf 6510223437) (lf 16577781943)) (node (node (lf 1286173) (lf 16643981329) (lf 1286173) (lf 1286173)) (lf 9298023808194401632412) (lf 9224371956933029675210) (lf 14093884496544365527102)) (node (node (lf 127005875314855) (lf 12885688384) (lf 127005875314855) (lf 127005875314855)) (lf 9445602264933595480224) (lf 53332689952801) (lf 3408153))) (node (node (node (lf 1679517) (lf 3195229) (lf 1679517) (lf 1679517)) (lf 103915996881045) (lf 119860593524939) (lf 1957999)) (node (node (lf 100615582834835) (lf 1523845) (lf 100615582834835) (lf 100615582834835)) (lf 136901614280857) (lf 981901281160872082) (lf 141303956054201)) (node (node (lf 12684861589) (lf 136349643374616) (lf 12684861589) (lf 12684861589)) (lf 106115691372703) (lf 53332555767885) (lf 140203773386943)) (node (node (lf 101716705222823) (lf 138552693194836) (lf 101716705222823) (lf 101716705222823)) (lf 1459212463857270853) (lf 15235326117) (lf 3522857))) (node (node (node (lf 927837191354318982) (lf 3391851) (lf 927837191354318982) (lf 927837191354318982)) (lf 135802505339063) (lf 15906513101) (lf 1144045712428351662)) (node (node (lf 88520954929301) (lf 1523847) (lf 88520954929301) (lf 88520954929301)) (lf 1126004373065261234) (lf 990909030104334484) (lf 16980599003)) (node (node (lf 10805829783) (lf 12483723316) (lf 10805829783) (lf 10805829783)) (lf 9371806279240076607646) (lf 1135028616763703500) (lf 3350935)) (node (node (lf 8560118009301034107016) (lf 139654889193596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6912860231) (lf 196819964190790) (lf 3522871)))) (node (node (node (node (lf 106662426886276) (lf 3211591) (lf 106662426886276) (lf 106662426886276)) (lf 106114751783081) (lf 12101532526851584983048) (lf 66527500754985)) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (lf 31339772715033) (lf 14966972619) (lf 2056419)) (node (node (lf 102815008792731) (lf 12885426193) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021037) (lf 104576584825608357357961290) (lf 141304224522429)) (node (node (lf 106113677910169) (lf 12886425664) (lf 106113677910169) (lf 106113677910169)) (lf 106115691323553) (lf 69825364451359) (lf 3260687))) (node (node (node (lf 7379382255801213173892) (lf 3490133) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 169328817668149) (lf 8560262138234951729288) (lf 1117020816129196200)) (node (node (lf 117110136348821) (lf 3408255) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297269) (lf 114912791199888) (lf 206716307046456)) (node (node (lf 4093911069) (lf 17046683665) (lf 4093911069) (lf 4093911069)) (lf 35738356211743) (lf 9224362949183415074970) (lf 141304358985951)) (node (node (lf 1035927981128999046) (lf 139650862661696) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 13624713411) (lf 1585320401457348640) (lf 3522841))) (node (node (node (lf 647185) (lf 3408225) (lf 647185) (lf 647185)) (lf 846776247694688404) (lf 5436448837) (lf 8523735143)) (node (node (lf 819738705199775878) (lf 14630821978) (lf 819738705199775878) (lf 819738705199775878)) (lf 136901614182553) (lf 1531270608053633044) (lf 1153058410315055288)) (node (node (lf 1302559) (lf 100066832859176) (lf 1302559) (lf 1302559)) (lf 105015911309487) (lf 68725987057693) (lf 9445881521099197104318)) (node (node (lf 97318121808009) (lf 136354072559706) (lf 97318121808009) (lf 97318121808009)) (lf 117111747289283) (lf 15906414757) (lf 3309873))) (node (node (node (lf 401425) (lf 3375473) (lf 401425) (lf 401425)) (lf 105015642742935) (lf 8707854109071898132676) (lf 7449747505)) (node (node (lf 119307817394327) (lf 14630838362) (lf 119307817394327) (lf 119307817394327)) (lf 1126004372998078618) (lf 6375923735) (lf 16846119099)) (node (node (lf 12819095707) (lf 119858847760436) (lf 12819095707) (lf 12819095707)) (lf 35738356260897) (lf 9298154428528259072156) (lf 3514795)) (node (lf 12684992677) (lf 127007486189767) (lf 131407277777063) (lf 3211583)))) (node (node (node (node (lf 1613957) (lf 3408201) (lf 1613957) (lf 1613957)) (lf 864788446912512144) (lf 128106595147973) (lf 7047028777)) (node (node (lf 46732801187861) (lf 3539321) (lf 46732801187861) (lf 46732801187861)) (lf 35737953542169) (lf 16040845519) (lf 1859763)) (node (node (lf 120409073885339) (lf 14227767313) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472885) (lf 122610379350219) (lf 1153060609606779068)) (node (node (lf 864779649745617040) (lf 1523808) (lf 864779649745617040) (lf 864779649745617040)) (lf 141300197728441) (lf 140202699612319) (lf 3227925))) (node (node (node (lf 147339658625040) (lf 3424599) (lf 147339658625040) (lf 147339658625040)) (lf 1387141674337476628) (lf 6107537483) (lf 1941613)) (node (node (lf 7822230220957885309060) (lf 3539327) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101717107875993) (lf 696403) (lf 141303956300009)) (node (node (lf 6241624093) (lf 100065759117336) (lf 6241624093) (lf 6241624093)) (lf 1432179870104207390) (lf 53332555817037) (lf 141304358953151)) (node (node (lf 1333122668064800809) (lf 126457259802696) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 14161600707) (lf 1892579) (lf 3178785))) (node (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (lf 170428463513655) (lf 7315497029) (lf 8523735119)) (node (node (lf 18143619768341) (lf 16912523388) (lf 18143619768341) (lf 18143619768341)) (lf 9150449853405433495704) (lf 121510330785989) (lf 2056315)) (node (node (lf 6375612447) (lf 116559507521576) (lf 6375612447) (lf 6375612447)) (lf 140200551866527) (lf 105181121531399715726917660) (lf 141304359002305)) (node (node (lf 128105521225897) (lf 16643981408) (lf 128105521225897) (lf 128105521225897)) (lf 13758963909) (lf 129757540286628) (lf 3473717))) (node (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (lf 9076653869361651925142) (lf 6376005711) (lf 1657385143260479568)) (node (node (lf 119307817394325) (lf 16912539772) (lf 119307817394325) (lf 119307817394325)) (lf 68723839311901) (lf 188021991850006) (lf 68726792364093)) (node (node (lf 14966841503) (lf 138550545711156) (lf 14966841503) (lf 14966841503)) (lf 35738221944865) (lf 53332690034767) (lf 3211529)) (node (lf 11879702695) (lf 1035941177416278150) (lf 127008828350631) (lf 3375425)))) (node (node (node (node (lf 1630343) (lf 3539273) (lf 1630343) (lf 1630343)) (lf 12148170899) (lf 128107132035269) (lf 15638257833)) (node (node (lf 99516071190675) (lf 3391869) (lf 99516071190675) (lf 99516071190675)) (lf 66524279119897) (lf 5436465225) (lf 16712130791)) (node (node (lf 120409073868947) (lf 786449) (lf 120409073868947) (lf 120409073868947)) (lf 139100905971869) (lf 121510733439131) (lf 69826438225983)) (node (node (lf 12148121765) (lf 17047175294) (lf 12148121765) (lf 12148121765)) (lf 141300197630113) (lf 139652943691934) (lf 3227927))) (node (node (node (lf 1286277) (lf 3359067) (lf 1286277) (lf 1286277)) (lf 99517816152213) (lf 120410416455883) (lf 8389501005)) (node (node (lf 3691192343) (lf 10201636888) (lf 3691192343) (lf 3691192343)) (lf 106115288703129) (lf 14295916739) (lf 136905775456441)) (node (node (lf 14832345243) (lf 116558433779736) (lf 14832345243) (lf 14832345243)) (lf 106115691405487) (lf 68725718605909) (lf 140204578824415)) (node (node (lf 10920940896786848227336) (lf 119860995244116) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 1613893) (lf 15638225093) (lf 3408169))) (node (node (node (lf 1695879) (lf 3424615) (lf 1695879) (lf 1695879)) (lf 105015777091763) (lf 14832738507) (lf 139654017630414)) (node (node (lf 10330428900450345598996) (lf 10201653272) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 138001528627387) (lf 121510330671253) (lf 1040507)) (node (node (lf 4228112407) (lf 136350717116456) (lf 4228112407) (lf 4228112407)) (lf 9371810785588751548590) (lf 139103053766861) (lf 141304291885248)) (node (node (lf 8560118009301034123428) (lf 138553901154406) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 196819964199015) (lf 3408183))) (node (node (node (lf 12013707411) (lf 3391859) (lf 12013707411) (lf 12013707411)) (lf 1515577) (lf 6375989319) (lf 1657385142991847472)) (node (node (lf 6789122479188201341064) (lf 11274616849) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1423205656064065564) (lf 136903762026649) (lf 14020088513050138345532)) (node (node (lf 53330676293663) (lf 109963377180726) (lf 53330676293663) (lf 53330676293663)) (lf 11806208974138999439392) (lf 8523620447) (lf 3195149)) (node (lf 16040452263) (lf 57729259987013) (lf 9076843046387410583718) (lf 3522881))))) (node (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (lf 1369129474381381648) (lf 44535120437257) (lf 7047274569)) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (lf 35737953558569) (lf 14966989007) (lf 2023651)) (node (node (lf 7969822190145161560200) (lf 12215001142) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399665325) (lf 136354006106264) (lf 139105067180253)) (node (node (lf 87045020344130017658339344) (lf 136351656640566) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691389105) (lf 8523604059) (lf 3162383))) (node (node (node (lf 1188989886728896521) (lf 3375445) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 1482805) (lf 8560262142083443769540) (lf 16712016041)) (node (node (lf 99516339658901) (lf 3539325) (lf 99516339658901) (lf 99516339658901)) (lf 106115288719541) (lf 6510223433) (lf 1144050661371723958)) (node (node (lf 2214830107) (lf 16644186232) (lf 2214830107) (lf 2214830107)) (lf 9298010295745849426076) (lf 8191345281055680184474) (lf 1720444884026638398)) (node (node (lf 127005875364007) (lf 126456722931776) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933327044768) (lf 53332555735073) (lf 3424537))) (node (node (node (lf 1679533) (lf 3277149) (lf 1679533) (lf 1679533)) (lf 846777897163571364) (lf 1679437) (lf 909415)) (node (node (lf 100615985504407) (lf 12885991488) (lf 100615985504407) (lf 100615985504407)) (lf 106115288604825) (lf 1744981) (lf 136904835801273)) (node (node (lf 14832345237) (lf 138548666662936) (lf 14832345237) (lf 14832345237)) (lf 140200686117047) (lf 68725987057749) (lf 9445881521099734106334)) (node (node (lf 101716168335497) (lf 139652204838996) (lf 101716168335497) (lf 101716168335497)) (lf 112713432342723) (lf 15906709701) (lf 3178801))) (node (node (node (lf 1187857) (lf 3441003) (lf 1187857) (lf 1187857)) (lf 105015642841255) (lf 14832738501) (lf 7449976937)) (node (node (lf 84122774184073) (lf 12886007872) (lf 84122774184073) (lf 84122774184073)) (lf 9224227824150620029082) (lf 990910679573102740) (lf 16980598971)) (node (node (lf 12819112095) (lf 105565196386356) (lf 12819112095) (lf 12819112095)) (lf 1581121) (lf 995415378645057692) (lf 3416479)) (node (lf 11879686309) (lf 1468229558850879559) (lf 131407277777123) (lf 3178813)))) (node (node (node (node (lf 1122437) (lf 3227975) (lf 1122437) (lf 1122437)) (lf 106114751766697) (lf 12101532530700077023240) (lf 57731273269289)) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (lf 66524279136297) (lf 16040714443) (lf 2056403)) (node (node (lf 120407194837147) (lf 12886089792) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021021) (lf 104576584825608357357961242) (lf 139104127525053)) (node (node (lf 106113677893785) (lf 13423296584) (lf 106113677893785) (lf 106113677893785)) (lf 141300197744817) (lf 8523604047) (lf 3293455))) (node (node (node (lf 7379454313395251101828) (lf 3539285) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1387141674337476628) (lf 8560262142083443769480) (lf 8255299693)) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115288719529) (lf 114912791167120) (lf 25233924152)) (node (node (lf 6241394717) (lf 17046839422) (lf 6241394717) (lf 6241394717)) (lf 69823350956087) (lf 9224371956382669815962) (lf 141304358985919)) (node (node (lf 1035927981531652230) (lf 116561655005256) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14161584323) (lf 12986944728738600452128) (lf 3195163))) (node (node (node (lf 647199) (lf 3440993) (lf 647199) (lf 647199)) (lf 846777897163456660) (lf 6241787981) (lf 7449927759)) (node (node (lf 819742003801809030) (lf 1089632) (lf 819742003801809030) (lf 819742003801809030)) (lf 7084382990303170461848) (lf 1531274456545656852) (lf 1121531562716496056)) (node (node (lf 2214846491) (lf 12483625000) (lf 2214846491) (lf 2214846491)) (lf 105015911309471) (lf 68725718556749) (lf 9445881518900173848766)) (node (node (lf 128104984289445) (lf 138553095848026) (lf 128104984289445) (lf 128104984289445)) (lf 13758931139) (lf 129757943185604) (lf 3375413))) (node (node (node (lf 663569) (lf 3408241) (lf 663569) (lf 663569)) (lf 135802505322647) (lf 1695823) (lf 7315726417)) (node (node (lf 119307280507017) (lf 1106016) (lf 119307280507017) (lf 119307280507017)) (lf 1548349) (lf 188022797254726) (lf 1144052860663316666)) (node (node (lf 14966579355) (lf 12080382004) (lf 14966579355) (lf 14966579355)) (lf 35738356228129) (lf 1135028616360984732) (lf 3547567)) (node (lf 15906218149) (lf 127007486173379) (lf 128108608413863) (lf 3277119)))) (node (node (node (node (lf 1122439) (lf 3424585) (lf 1122439) (lf 1122439)) (lf 864788446778294416) (lf 110514274869385) (lf 66527500509225)) (node (node (lf 1243022086335823893) (lf 3187075) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 66524816023605) (lf 8781650092566125297862) (lf 1728691)) (node (node (lf 102815008776339) (lf 14228267092) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472877) (lf 138003676373211) (lf 1139548160517701820)) (node (node (lf 99517413531813) (lf 15436562534) (lf 99517413531813) (lf 99517413531813)) (lf 141300197728433) (lf 139652943790286) (lf 3277077))) (node (node (node (lf 1286289) (lf 3473751) (lf 1286289) (lf 1286289)) (lf 103916265447603) (lf 6107553867) (lf 1024109)) (node (node (lf 1237015) (lf 1106053) (lf 1237015) (lf 1237015)) (lf 136901614297257) (lf 6107603027) (lf 141303956299993)) (node (node (lf 10805813403) (lf 12483493912) (lf 10805813403) (lf 10805813403)) (lf 11732696719620923899934) (lf 68725987057755) (lf 141304358887647)) (node (node (lf 1333122667527872520) (lf 136352864600136) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 15235342531) (lf 1859779) (lf 3211553))) (node (node (node (lf 1695889) (lf 3539297) (lf 1695889) (lf 1695889)) (lf 1396149973103861782) (lf 7315628109) (lf 69826438291535)) (node (node (lf 18143619768329) (lf 17046741118) (lf 18143619768329) (lf 18143619768329)) (lf 9150449853405299277976) (lf 121510599237829) (lf 8523849851)) (node (node (lf 2080595991) (lf 119858042454056) (lf 2080595991) (lf 2080595991)) (lf 140200551833775) (lf 121510733455565) (lf 141304358969537)) (node (node (lf 128104984289417) (lf 16912449632) (lf 128104984289417) (lf 128104984289417)) (lf 14295834821) (lf 129757942939812) (lf 3506485))) (node (node (node (lf 1712273) (lf 3506545) (lf 1712273) (lf 1712273)) (lf 9076626847213796245654) (lf 7449747535) (lf 1657385143260479536)) (node (node (lf 101715094446217) (lf 17046757502) (lf 101715094446217) (lf 101715094446217)) (lf 68723570810909) (lf 188022797156374) (lf 1711436586065690716)) (node (node (lf 1318945) (lf 139650057355316) (lf 1318945) (lf 1318945)) (lf 11806208975238779568176) (lf 69825498701915) (lf 3227913)) (node (lf 12819243183) (lf 1035941177349128326) (lf 9076870068535266394310) (lf 3408193)))) (node (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 128107668906181) (lf 136904835915977)) (node (node (lf 117108257235091) (lf 3416479) (lf 117108257235091) (lf 117108257235091)) (lf 35737953443865) (lf 6510223439) (lf 16712130743)) (node (node (lf 837756402579759250) (lf 1187936) (lf 837756402579759250) (lf 837756402579759250)) (lf 7084401006900703232156) (lf 121510733373595) (lf 1720444884832075870)) (node (node (lf 810742502202318980) (lf 109964048269376) (lf 810742502202318980) (lf 810742502202318980)) (lf 7121298999747529801888) (lf 1144036915530023070) (lf 3277079))) (node (node (node (lf 1417349) (lf 3391835) (lf 1417349) (lf 1417349)) (lf 103916265447589) (lf 120410282221763) (lf 16980484301)) (node (node (lf 3691241495) (lf 11275378728) (lf 3691241495) (lf 3691241495)) (lf 136902151184565) (lf 14295916691) (lf 136905775325369)) (node (node (lf 10805813397) (lf 119856968712216) (lf 10805813397) (lf 10805813397)) (lf 106115691405471) (lf 51133398294557) (lf 140204578824383)) (node (node (lf 97318121824421) (lf 14227865684) (lf 97318121824421) (lf 97318121824421)) (lf 46734412161093) (lf 15638225061) (lf 3424553))) (node (node (node (lf 1433759) (lf 3457383) (lf 1433759) (lf 1433759)) (lf 101717107957927) (lf 15906480331) (lf 139654017630382)) (node (node (lf 10330428896601853558792) (lf 11275395112) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916399648923) (lf 990910679573217476) (lf 8523833435)) (node (node (lf 6375596055) (lf 138549740404776) (lf 6375596055) (lf 6375596055)) (lf 9371810785588751548574) (lf 139103053766813) (lf 141304291852480)) (node (node (lf 8560081976655523119240) (lf 139653412798566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5302198343) (lf 1612349146718330950) (lf 3424567))) (node (node (node (lf 14161191059) (lf 3424627) (lf 14161191059) (lf 14161191059)) (lf 35737953558581) (lf 7449731143) (lf 1657384043480219696)) (node (node (lf 7969714099905612644488) (lf 11275477032) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557187765) (lf 136903761928345) (lf 14020088513050138345532)) (node (node (lf 35736342732825) (lf 116560447045686) (lf 35736342732825) (lf 35736342732825)) (lf 106115691421881) (lf 6510338079) (lf 3244301)) (node (lf 16040583343) (lf 40136939708425) (lf 9076870068535266164902) (lf 3547567))))) (node (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (lf 97318524526761) (lf 12101532530700077023300) (lf 7047274537)) (node (node (lf 14161240211) (lf 3375481) (lf 14161240211) (lf 14161240211)) (lf 35737953558553) (lf 16040730831) (lf 2023635)) (node (node (lf 1269787) (lf 1523729) (lf 1269787) (lf 1269787)) (lf 103916399665309) (lf 1794139) (lf 141304224653533)) (node (node (lf 87046200935750735069642768) (lf 138550679928886) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691389089) (lf 6376087583) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 3391829) (lf 110512261243017) (lf 110512261243017)) (lf 33538930286613) (lf 7969930299079227113608) (lf 15638012073)) (node (node (lf 117108525703317) (lf 3359103) (lf 117108525703317) (lf 117108525703317)) (lf 101717107974313) (lf 101553310987325458780586000) (lf 2039929)) (node (node (lf 1946378261) (lf 16912449553) (lf 1946378261) (lf 1946378261)) (lf 9298023808193998979228) (lf 9224371956933029675162) (lf 14093884496544365527102)) (node (node (lf 819750800968704134) (lf 136352327729216) (lf 819750800968704134) (lf 819750800968704134)) (lf 9445602263833815416992) (lf 1585320401457348688) (lf 3473689))) (node (node (node (lf 918828892453732484) (lf 3318163) (lf 918828892453732484) (lf 918828892453732484)) (lf 846777897163571348) (lf 5167996997) (lf 1040495)) (node (node (lf 100615985488019) (lf 13422862408) (lf 100615985488019) (lf 100615985488019)) (lf 136902151184553) (lf 1531274456545771588) (lf 1153058410315186392)) (node (node (lf 14832607389) (lf 139648178307096) (lf 14832607389) (lf 14832607389)) (lf 140200686117039) (lf 53332555767837) (lf 9445881521099734106302)) (node (node (lf 128105521160359) (lf 14630518874) (lf 128105521160359) (lf 128105521160359)) (lf 117111478853827) (lf 15906709669) (lf 3211569))) (node (node (node (lf 139273) (lf 3457387) (lf 139273) (lf 139273)) (lf 105015642841239) (lf 15906480325) (lf 7449976913)) (node (node (lf 119307280507029) (lf 13422878792) (lf 119307280507029) (lf 119307280507029)) (lf 1126004373065261210) (lf 6376022039) (lf 17114816731)) (node (node (lf 14966595743) (lf 109963242962996) (lf 14966595743) (lf 14966595743)) (lf 35738356260921) (lf 1135028616763703452) (lf 3449251)) (node (lf 12685025453) (lf 113812943986883) (lf 128108608643239) (lf 3277117)))) (node (node (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (lf 797232803100295312) (lf 12101532530700077006856) (lf 8121032777)) (node (node (lf 46731190542357) (lf 3473785) (lf 46731190542357) (lf 46731190542357)) (lf 66524279136281) (lf 14966972615) (lf 2056371)) (node (node (lf 102814874558611) (lf 13422362641) (lf 102814874558611) (lf 102814874558611)) (lf 106115557138605) (lf 104576584816600607743361050) (lf 1153060609606910172)) (node (node (lf 725166411895472272) (lf 14228602964) (lf 725166411895472272) (lf 725166411895472272)) (lf 141300197744801) (lf 8523603999) (lf 3326223))) (node (node (node (lf 237585) (lf 3359063) (lf 237585) (lf 237585)) (lf 169328549208084) (lf 8560262142083443753096) (lf 7449976907)) (node (node (lf 7822122132367603810436) (lf 3473791) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288719513) (lf 114912656949392) (lf 206716307046456)) (node (node (lf 4093878293) (lf 92369177608216) (lf 4093878293) (lf 4093878293)) (lf 69823350956063) (lf 1810525) (lf 141304358953199)) (node (node (lf 1384489) (lf 119860189937736) (lf 1384489) (lf 1384489)) (lf 15235326147) (lf 1585320401457250336) (lf 3244315))) (node (node (node (lf 148439304486928) (lf 3473761) (lf 148439304486928) (lf 148439304486928)) (lf 1499191) (lf 7315529805) (lf 8523735119)) (node (node (lf 819742003734659206) (lf 15436128358) (lf 819742003734659206) (lf 819742003734659206)) (lf 9150449853405433594024) (lf 121510599237843) (lf 9445854497302006923448)) (node (node (lf 2214846487) (lf 105564391079976) (lf 2214846487) (lf 2214846487)) (lf 140200551866551) (lf 68725718556701) (lf 9408965512754617893054)) (node (node (lf 101716168319113) (lf 139652607492186) (lf 101716168319113) (lf 101716168319113)) (lf 14295802051) (lf 129757943185572) (lf 3391797))) (node (node (node (lf 1187977) (lf 3441009) (lf 1187977) (lf 1187977)) (lf 7010591510958326464662) (lf 5436465227) (lf 7315529777)) (node (node (lf 119309428007063) (lf 15436144742) (lf 119309428007063) (lf 119309428007063)) (lf 35738221977629) (lf 1540282755110715414) (lf 2072701)) (node (node (lf 12819095703) (lf 126455917625396) (lf 12819095703) (lf 12819095703)) (lf 35738356162593) (lf 1826911) (lf 3383707)) (node (lf 15906349229) (lf 927851487757353094) (lf 131407143526599) (lf 3309887)))) (node (node (node (node (lf 1237127) (lf 3457353) (lf 1237127) (lf 1237127)) (lf 12282405043) (lf 128107668906183) (lf 16712016103)) (node (node (lf 1243039678521868309) (lf 3219847) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 31339638497305) (lf 1712209) (lf 1126035161941164210)) (node (node (lf 120407194820755) (lf 14630469649) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472861) (lf 122610379350171) (lf 1153060608667254972)) (node (node (lf 11611218085) (lf 16644522104) (lf 11611218085) (lf 11611218085)) (lf 141300197728417) (lf 122610177917086) (lf 3326229))) (node (node (node (lf 1417361) (lf 3490135) (lf 1417361) (lf 1417361)) (lf 101716973740197) (lf 1486237360290627659) (lf 893005)) (node (node (lf 30238650343447) (lf 1089553) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297241) (lf 745555) (lf 141303956299961)) (node (node (lf 10537361557) (lf 105563317338136) (lf 10537361557) (lf 10537361557)) (lf 1432213955031851038) (lf 53332555816989) (lf 141304358887615)) (node (node (lf 1333122668064743432) (lf 138551887888456) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 14161633475) (lf 15504007363) (lf 3277089))) (node (node (node (lf 1302663) (lf 3359079) (lf 1302663) (lf 1302663)) (lf 170428060852246) (lf 14027432139) (lf 140203773452495)) (node (node (lf 31338296188951) (lf 1105937) (lf 31338296188951) (lf 31338296188951)) (lf 105016045559987) (lf 121510599237781) (lf 1024123)) (node (node (lf 4228112411) (lf 11275075624) (lf 4228112411) (lf 4228112411)) (lf 140200551833759) (lf 139103053766869) (lf 141304224751809)) (node (node (lf 128105521160329) (lf 17046683744) (lf 128105521160329) (lf 128105521160329)) (lf 14295867589) (lf 1892455) (lf 3522869))) (node (node (node (lf 10134659219) (lf 3539313) (lf 10134659219) (lf 10134659219)) (lf 9076653869361651826838) (lf 5302214727) (lf 13577299093589848621104)) (node (node (lf 119307280490633) (lf 10200743953) (lf 119307280490633) (lf 119307280490633)) (lf 1423172670715232284) (lf 136903762026697) (lf 1711436586065690684)) (node (node (lf 35736342749209) (lf 12483739702) (lf 35736342749209) (lf 35736342749209)) (lf 11806208975238779568160) (lf 53332690034719) (lf 3326217)) (node (lf 16040468655) (lf 1646665) (lf 9076870068535266394278) (lf 3440961)))) (node (node (node (node (lf 40134926082057) (lf 3342667) (lf 40134926082057) (lf 40134926082057)) (lf 12282388627) (lf 119310502109321) (lf 136904835915945)) (node (node (lf 99516339626131) (lf 3441021) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023593) (lf 53331750395977) (lf 17114783975)) (node (node (lf 981871590655615122) (lf 15435874321) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298023808194401697964) (lf 122610245066907) (lf 1720444884832075838)) (node (node (lf 100617059377319) (lf 116561118134336) (lf 100617059377319) (lf 100617059377319)) (lf 9445602264933595545776) (lf 53332690051153) (lf 3326231))) (node (node (node (lf 1679493) (lf 3440987) (lf 1679493) (lf 1679493)) (lf 103916265447573) (lf 120410416439491) (lf 16980484269)) (node (node (lf 1252030385236410391) (lf 12080685108) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 101716973658265) (lf 14698569923) (lf 141303956185305)) (node (node (lf 12684894365) (lf 10201333784) (lf 12684894365) (lf 12684894365)) (lf 140200686117051) (lf 68725718605901) (lf 140204310388959)) (node (node (lf 101716168335525) (lf 126458065109076) (lf 101716168335525) (lf 101716168335525)) (lf 178125984563269) (lf 15906660549) (lf 3457321))) (node (node (node (lf 1695903) (lf 3506535) (lf 1695903) (lf 1695903)) (lf 105015777091751) (lf 14027432133) (lf 131407076245678)) (node (node (lf 10330428900450345598984) (lf 12080701492) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105015911276699) (lf 990910679573217428) (lf 1007707)) (node (node (lf 6375858207) (lf 139649252048936) (lf 6375858207) (lf 6375858207)) (lf 9371810785588751483038) (lf 139103053717709) (lf 141304157634752)) (node (node (lf 8560118005452542083208) (lf 138555109113976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630151028807) (lf 196819561537606) (lf 3473719))) (node (node (node (lf 10403111059) (lf 3473779) (lf 10403111059) (lf 10403111059)) (lf 31339772813353) (lf 7449862223) (lf 1007699)) (node (node (lf 7969822190145161576596) (lf 12080021521) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115557187757) (lf 136354006204616) (lf 1711436585126035516)) (node (node (lf 53328528777241) (lf 119858981978166) (lf 53328528777241) (lf 53328528777241)) (lf 106115691421873) (lf 69825498701903) (lf 3260685)) (node (lf 1071961176731410598) (lf 57729796874311) (lf 9076870067985174806694) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p2477655 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x85c15582728f7f1da43df4afd8d021f34454887887970f2c26e4afb8c3e2be616386c895ef1be457ac88915e7227444d4af1857a1b22577ca330f992bb6374833f14452bae371852695d31d9442c4ae78aea1c82572c217054a09ca55ccab90f7d1f5e3b687d695c70c540234ae1911222743e7822e95bf085c153827495bb1dac4154adb8eae1b2a56cc22f15af20ac42987d495ab204c569c89d104d2b465638810959f0b043664acd8c961ac4565c71f1593221c563c8a9114d2b162ec8ac39526221a560c67b157f222c446886e957b223c3584abb902e2ae6439888e956f087c0054ab58eae2ace15886c895630a9413a4aaf8ea61c3a556c3d5085d2aae55387c09553185c3634aa78ed62062552c4f70d8d2a8e419888d11592036442880c954312dc2c183e309d92a7e25a84ca953b16cc30c85fa94db29b43e74a9b86260e9a54cc2170d3a0aac13a4a978dc21d4c1898710952b1f34549c8a910ad2a462328046951f18ec0194a8d87ae13641258311061e011a543c6df096a1a0253fc45b14fd2a0e45388ad0ede1d9c3e687f30fba08b41bb80d304a929d62238437077e207444a87fe94c717442e7846707b1282e2488a0a94b319642488062949f1a6c34b4a2b891a282e0fe806294071b4c36f86d7138e27545058a03149e28ac36f89c711da23345224a4f8da6280c52782e89407280c5318a0b0db6275c36b89d50dbe271c369891d11da2334186830b008e296429385290d0e10ec53a874e94b31b5c4ea830d123a233418580471406298c50586db13ae1b7c4e386d311da0b6408d874f0d0e148c21e800a949f280c50586df138e1b4c53e8a5894071b7c4e38a4f0226247450586d713aa1b4c4668a870616011c54186d713aa2a1c184896d05da1b6c4eb87530ea2268c4e98a0311121d943e78a8b852a08aa544c5b500152a1e36f89c7149e147c50586d713aa1b4c515ca2b0e29293e47686df138e233452286d713aa1b6c4eb88cd123a1b4c36f89c71416298c4768a4d06a2293c2958a870e2a0c341858047087a29041754a878dae275436d89d70da61b7c4e388ed123a29341a8870905cd2a1632289d0949f293c3a3870f061a0c2c343804708ba14aa531c6db13ae247453186d713aa1b4c50587350e260c34466830b008e2a0e31e870e9503176c0d9885711521ee253dc4f1127e02ec4c04a6394161b6c4eb86d713aa1b7c4e386d3123a23b4531873714ea123429482d90e25298e50586df138e1b4c47688cd14c6123453bca450a45298e50586db13ae1b5c4ea86df138e1b4c48e88cd14ee298c186804714fa29ec343872f0a4629fe22e870e94fb1a5416e852694f71b6c4eb86d713aa1b4c3a4875313461d444e98a6305d61b5c4ea830912da0a5417686db13ae1b7c4e3891d11da0464031865913a229e651b8a0894c71b4c5314a778dae2754369830b14c70b8c52cca0b0dae275436f89c70da61a5438a8a2b0a4d282e36d89d70dae275436f89c70da6247447688cd0ab61574023830b14c61a2452c8a7514ee1d24505874e94ef145c1734a7586a60d440314a0b8dbe271c36b89d50db6275c466855b123a1574023830b0da61cdc17386430dbe271c36b89d50db6275c3a889d31416221c3b7885714b223b448e811900c619644e88a738c06176a52cca63044223b4466800b0d2a1a4c34486df138e1b5c4ea8557137a14bc36d89d70da619fc2c8843f0a5a0b7c3a78749092229641dc8a718776131a531c6d713aa1b7c4e3855b123a23342ae804706161b4c53182e294df131c1ed83bb0771298e36b89d50dbe271c2ad891d119a1574023830b0db6275c36982e90a36046c531873314d5298e47688cd00161b4c5314a6d913a2222535c63f0e2129a649f809112d9299e3ef8a6590e62172531c5b50d2d298628e82e894bf022c2644a5d811608ba52dc14705c9296641387651112282c3a889d294af046c2934a5581760952529c4f109922946524882e949f0b943448746949b164c2c8806294971d9441384c894931dbc4124a47905e13b2522c4c1097e002a521c55b008d2906110800a947f1a643a88748947b1e1c51dc0330ec31d843bd4a398c8a176a51bc8890eca1f3c1154a3584a6221c519c8a90fb128ae36d89d70236046448e88ed119a28ac03185910a4610fc0054a2b822624744668a2b08ba28c631f8046945f221c516c76f10ae176a515c6db13ae0d4433f81130236247447688cd0a4615bc17186930e26002c3a987511346274c50188870ede20bc276863f07b6011c23383b894531d443a34a2787b613b2512c8570bb1288e10c82fd05c928863498689140d287e17886f6943b1ab44e94a1b87ce286621f83b8942f1d8450ac787009d284e37a8a118ece227a507c2b3020528361ed85de94171d4c50189a29413180c3554a07834617ea502c21b0476002c1e784e094071ab413d8289053e0a8414a898112ae24fc4b686a90c02180c30789d11362068c0cc802703bd280605484e093fb27f44ffc9fb134927f63568289130627ee30186a893f306642e849f78c0625ba4f6c9ed13d527be14a897893db27b44f7819913eb25e44f9c29f129527c630189be93df27b414682890332253a4f6c27b048a27ae4f48979052a25824f4c283051225924f3c11d0002011a4f2c00f00f204dc08e8051008d) (ReplayFast.packedGroup 6 0x335e038806f006a22e466b80c3056e02c40824cd7816a2454259807100de014446c8905019e01dc082827b19ab095c3f08cd38ed620dc2784ccd80e201bc02888d9199a30044928b3b019a0b0c0824c01816a12cc03a807100de014446c84f1105e1dbc4128887098e0eec60080cd020a09ec15f8cd098030eec667821b0012030c47c8cd318022444124819911fa331e1518cc6980301d4037805511b210bc213860107ea30043574cd380ea01bc13d82a719a31abc47e86010c2a10bc4884ccf80e201bc02888d90192033c1548104999b02d40458a5296771a7459d4a538966294a665c039006a14442b24cc996fa221a663c6150d5d331630886ae98af315c4824cc3991a306660c8826998318042e64cbf810e047a65ec0bb09e132ee2168910973b20dc5ce86ae997301c4037805111b203f408282610106033a65bc82501761dbc41784f0996b02ec04884f1194608b2659cc5b0d2d32c61018674995f0bb41154cad8966131a655c4a5195315c42d34ca780e601bc652c2b51799328e5be87cc9943190c38e4c9f87b610a264ec2dd0239326e4968c758db631d264cc6430e89325e15a8274992b2f6c1d24c93845232461768714991f0b043644c8d89661322645c033086e0c843bc4c0980e601bc13d828f1811321e01c8035190d32260c18b6c990f135c2b24c85888214b2641c6e5121132061148c190f9d1bf629786d70df91fee15086ae8edb1db43fd4c7f9532241263ec4410a5531ee1f08b5098f312cc2a284c916a61bf263bc6e90e8d31d63238c3098e701cc038805300a21b241d2869d0d320d8a638c2ab042e0912637c4a50ce531b6252867c98d709ec3564c69865230b41d14c678a5e138a632c52f0776138a631cc5d0495318610d800a98bf1f6445487a098bb0c244844c5b8432242262cc7510e1d315e1a7890898ab0f6c214850098a71b8c2914c518dca0b8a627c17d011a036a626c18306f52d865b0874e9897060451eca3d009d312605d84f2988f02ec12b4c4596d6101a621c3e1094a19cc4358a2591522892620c17b06560de261fc2c103c530f60398071052a0a0c5f4890c960302445804c3b830616ba61cc85d01761da43ef8256986f1abc61ac8870ede215c619c6510bb530c62bd871c985f190c2ed4c2d86062422615ca370d5d30a63bc8032984f02441174bfd8ade15d45fe4c2580e601c413d8283073a0ce44824c238d521ab430082830532308648288fd179e307e3018920983b1b5c6084c1b852a2f945ec4c198eca305e44486ac982b227c609c7670fa208b2509ca131115304644487651136303e31a86f4981b0cfc1d14c0b8c1e1aa2604c1e103462412603c4fd11f230162598c0381221322600c621054623f250bca170ef52ffe14d86ac97fb148c48c4bfb86520b8a5fcc3bb08512fde35488870ede229c5fac6470e392fce1f084ec97e31aa45f7c88717db1dbc5f5c8790d012fa65ee890497cf224456e84c897cb227c3b3888b0d592f8e37a8be191361d945efc8890d512f761a283a497b70cfc4844bd985e21be25ebca2f0d5d2f56048822c903b024414b822e8643225440e431f8642010418f4bd38972149a5e8c2ed074d2f3e1568bcd83460782571c31715c52f2e231845f0b992f263a287490692282a5e3c46507b12f165e288dd12a2018c302865712b12f1630988e700c6181c32b89b2977b2eec31e863f17792f0e30080110026231c3068bc1919e2efe2d985d0977b290c02383170e252eee3878711062a290a5dcc01f01c1290e2ae8a42976f0d143708748976b0c4c1234bb387d617d25d8c69109c12ebe1e485d0975b0a543564bab8dba2e225d4c8ad174f2c84354481790e6205a5d2c6330b992e8e44386aa974315c42d54b9f95a622225cec76b11212e6e0f5804697330cb438f4b9785861b2a5cac2c30d91291e3b78a4697271bd45c8cac711312e3e3b788570bbd2e363198678971715ec5c4c32d0e412e1e2bd8b49170b2a8c2764b83911a20ca5c0c19903bd2dfe52884ec96fb22a44174b7b840606ea5bcc04f06661fb63c588690fd92dde3018b7587c217625b9c0a30236022259ac47316692dc63d586b10eda224a3c7c21905fa09123b1c04f0ec61e3a5b7c72506f219ac2d74b6d894a16ba5b5c857115220425b4c4b70ae214325b3c82d0fae08a25b2c827113a212a5b1c6550e392d862b785ae96bf0aac3664b5d82360baa5adc3130e25284644981b70f871db43e147bd911a1ef2119c23314221be25acc57f0e492d5e1ea85cc96ab1a841a28ae4942328443e84b53942220a25a8c64b0bb12d3e1f085de96130ce45844b4d834617da5a5c21d069e2c625a4c57b0e412d1e32b8744968b1c745a1cac710912d060fc8062967f1d9c4264a499492229a59ec3db0bb12cee15586ca96732cc43fa4b378afe16bc59ac4750e392cce15e86ca966322743e74b2f91222cb642987a896570f542e84b298ca2178a593c3d109b92c963ec8b2391521fca590c76711152c7e445888d0fed2c763148ace96371c8423f871e96331ba41724b17912e1eb258ac21d06060b9221cc5b509760f3c21c83b89627087435086e904e60e4c1724b1195921c82587c4ed08fa1c72586c64f0e392c2e18482e4961308741394b078486174a582ca650bb52c0e1eb8046960312cc2654aff8d3a)) (q (ReplayFast.packedGroup 6 0x15bc297807100de02a415d810509f2356a589cce5121a35742978d691252240461188890eca226c6bd888b0ece21343e788870ede20bc2b7805500a224742cb8d2b0b56145c4888b13120a34bc6bec67f181d34be2b5856f00ea01c403784f109da32f405a83db11f213e469780fc962724a4480890916260abc47c8b4b05da1be433f84f101a608b2589c345125201cc0388037006a0e94589839c9af7240461188890eca226c443876f105e33944868d69125235742b7852f00e601c402a8051006e00d413d8283187a241439c8597073a145c589c2ed064a1be4589867f1af302d42784c2399ca2434039806f184535de5e7892099cb35dc44d8765111233945d6890099cb35dc44d8765111215ac2b7852f123a34ac67186ad122223e427c8ccf85120a84672890511f2030c0548cce9aef35a4494852f181e35a436b89289aeb1b5c5ec4d7391121d9444d8d718dae1bd26b7cb7d109135b636b86f89ad708741754d698ad6015402885570b2d359e2ef8d659abe21626b1c4f11ac320c46afc76510f61a026aec05500a2166a6adc91d1a5624426acc64b0e39355e54988989aab22b46a9c7670fba095a6a8c6f91a9f22943eb822a9a9b19cc6a5c8a71a9322a44354d198dea346444c4d4785da0bc448089091a8b08641724d4380ea01bc3008aac9a8302a40824d3f97221be269ecb910e3934ee68d86aa9a73229c3b78899181d34de2d58d358df234ce579884a9a63197c3a34d2f89b6109a5eec07300e21d4c5ee4d2d8c8a1762695c60f1a26343a694c32904a533ee67d88509a4f028c1254d2584320b8a691ca2f0d5134861b585aa9a3f0b3c05482d28ed321743b487df04a534763548d1b910e34663b788a71a2f1b6c5fa4d1595262092689cb3f0d51344630085da9a1f12942d34ae98d02176c574887a945b28b44124d0d865a2e24685c2531a1322b4683c88d0fb934164568d03911a216a680cbed104933fe60c84c899ef1b745f54ccb8d5e21e6443876f10f22a1a635c07300e209ec1448a9b1219294e15086ac8ad70154028859b007200d42b68ccb122a12cc2b7852f00aa014446c88b90b2e144c28b856b0d0a1a2434c87310d421d04492890514a601cc0388c6b074a2434537c2890d59294e443888914de1dbc3b2882f104e13c464680b501160224005456b80a201542cb8513122a294c665856f0a5e236445c856b0d2633dc492850319fe085c10d800b019e29bc3568217120a01cc038806f04f60a2407d890d04721d4c1d34cff924a1a4c2b7852f11b222e44808cff120a087c0058a6f175a1ab4486827b0ea630f267fc901124a1a4c2b7852f11b222e414186ad14de29044844a6f8966221c444876f0eca20bc4138a6f09d933de48a891d0a5e1d4467b87510d9212cc29786170c4624844888cfd87c21294276882f0ede21242d34cf78d26245448e84b30d8a33dc16484fd172a0b2c486891111fa33e42e885cf077618cc26382030c2620ac67dcc6d0ed621d267cc0371172067267bc91511f2140467b8c5b120133de2598c07104a1dbc4178cbd19eb2414679c21d121133c605d8cbd19df095c661c837192b214c3f0456b999615ac34b805100aa165c28b8a530ade14bc039807111b222e466187530b6a002c6778503192a03e4077808899df014446c8035117233bc16482bd05620334059808899df1d4c0398071192933b6418889d10f530b6616871099871a5c4868cc3124a1d442d98915123a12cc02a88d9117224842da83f5001633b4488850107c213b441788350ede1da4412885d191a022c04480ef0d9218042ef4ced80ea01bc27e862311f210a40c183bb098e33ae4138765109616aa661c90d122a01cc0378ceb175a1ab4354890104f60a7c3008cc299d712cc46c88b9110e22243b78765105e209c2788c8d016a022c0448a8899d30d3c1754ce791b222e42db800a8b3b085c2d986968ad701540288039006a14542b586e10b393396038806f04f60a84666c10311f1330e47e819903c5294e6728915199a249452984b30ade14bc02a8051123a166c661890d19ce23e45f486ad110e22243b78765105e209c65e8c8d120a02445aa890097d301cc038827b051e2fa2673c4b300ea01c4037810301fa0b1413d808b11fa323441288270ede1d94417888909da1abc1ed86010c2a32ea661c07100de330a672c915199a2494529856f0a5e01c4037805500a200e401a891d0b3615b43a9890d1987338c47c810301fa09ec0458cc299c70a840c186ad0b562cfe59f888a999b01540288039006a33342cd87510ad9333666686cb00aa014434c859a99c30bb437c4b7f96fe323266fc01f16f53376496832d04b1336e3008b7a99b30f6c2134ccd94a62454259856f0a5e01540288039006a24742cd856d0ea233344808b3b05860af448288f9121a335e05d818309e23346417876f109216aa666c91504f601c40378ccd11f203f40458ad9191933362598091191a2094413876f0eca20bc42584f101762414158890d1803060c2d54a53922a15bc297805500a2236401c8035016a24742cd856d14a624943a88699199a1b2c4808cd704f623e4066809105623234486882703061d943d180da94a702d4259807500e201bc52984f1011620bc600876f120220944438091098e2eb447c83bb121a0414162827b19a1) (q (ReplayFast.packedGroup 6 0x244449285711b6b183c3588db3911622344268d0e9b630ffc2d34be99746229a5edc91d0ad614bc5f4892509ee244425b857117b636b26d7c6c5074936b64968dab8ae2367e25285a710a2214c4588d1697b71b843a8869917b61d226bdc3e118af13b441a887310ba17625edcbdb1af6315a5f4cdad125a23e426a891d0ad601cc038852f1b3e36bc25b85711b562ffc4468901109a16ac0c1890d0ea62fa418986b1074e184415c88fc97b72f6c4864d9f910e22a4417888b111a213425b8571197a16ac48281830d42367a6d7c6a70a0936b626a891d0aea1a9c28284b71b5622344568d9a9b5701d40378833111613b41ed84291b5318043544d9b8aea345a610c0b51b3624b461085750a5e13e448884b709e2369e41788a91092343a610cd9b125a1b742ba80b500a2236429788f9019a12dc278882f106e22a44298849110e22c46d3892500e601c45a485ab0652060c48687571841369e0398071169216ac5ff8329030624044868313054a0e726d2c07300e2183c687884d10a22234429888b11621ac4390827b06520e726d1cb430b55366e6cd89089b43060c2d58b3f0d61367e5db890c98130a8c60488fc976f1d4c5db4d9d874a24326cdc6e1016a15ac039807100a223646cd85f10e921a2434c86a10d3e24944828921019a033c25b857109f203bc03f84f112220e94585882f0c1227a45d1c8a91745366e05a805111b20ca419f834f121a241406684b70ae213ec2788925106e0a246ccc8530fc209526cbc30905d1365642988508e6700e401a87330ad1364e60e86ac8ecb1d9444d8766951314bc3b3c6d7181d1cce49485f1069e241419f890d0e660ca4374856b0a5e236401c8035117224742b684b915121a5c520821905be240429682f104fa0eac36b86f91136227c3b287670fea22243e88377045a060c04588f909c213ec6c8c6ad12492a263748035007215b425c856b00aa00e45448b138012046c6424a8991b222e45444827884e24422f8c6e90ad600e401a85f1104e1d4434c875512521d3c48685690ada36443498b1305c9364631a84b90a5e1a5c10e8219120a24046c7c27d05e2353c37f48278be21ba4413868905c53636123824b03320b4a413c5f10dd2209c1714b138a36046c58986969a8f2bd437f4827924a0884374856b0e9e17c402880351a8e1c1c413811f05cd209e10c8901043a241414188d91172290434a869300aa014c2ab89150cbe0b9c28e86ad11121d94413852f14f2362e1dd8cac9aef02d412a4d478dd200e401a856d0ad2236445c8a410d2a1a4c02a8053007200dc32f864105ce14741e78a798b9a17a41dc45f18dd215ac02a805311b200e401b803511721c2c2f886890d261a54520821905ba1d3c2b4852d0756197c32085d30b9a186c0ce45f18e161ba42b58039006e00d42f88901064e1d54492856d0ad212e46a382ed0d421a7c4828921050629e26b4c8d9117229122f8c70b0dd215ac01c80350ada15a425c85f10d32351e3a7869716ba2c4e02a805319ce197a2f8c5f1120a1c2c17e890d12520bb458989248ed71dac3d48ce58176036a589c2890a5e1dbe36b8be50df117c601a80390e1615b42b484b905fa1ba42b586a10e9e1a5c3af86a100aa014c15582710be2197a2b5c52f00a223642b7856b1aba2c4c4928d77121a1dbc4828d8b0556085c6c08d690e72247457f8d470192212c0518765048e226c6724d698ede24146c58217162624941558d771aba15ac6b4805500a200dc01a8b3b09ae165c12386e70a2e33a41914d8b8ede24146bb8d5d1ad200dc01a83271212362610e834f19b71ba4171476f9aee15ac58989251ad235742b7852f00aa014466d87390e5624742cb85170edd1eee6a78d6c8edf243449487bb1a8e2124425876f0eca20bc44d8d8111f232f433f86f912120bb46a24d8180e201bc16184fb1a81351e038806f0b4e16ac2528183122223e427b82c31a811eee486892900ea01c4037890105e209f43dd8d6d1132226c44f876f0eca1d9c417884b0fa2169c2d5822d094a060c045891111f213dc21680fd07b602d427a4cdb9aee24346ae8b13124a1a642b58d69125215bc297805500a2336c36386c909f635ec13d88f9123a165c33f80bb03061b9c28b85ab1092212c3b787650fb2226c12a86f90652351a66dc52f0ade15ac6b48929162624946ae86991aee24343dd89011b020bb448486e90432336c48c8d878a2e0ba266dc4b719b5361625b8cbc9b031a643dd89010c02189447e82850406360444d87650fea21b41ba8329121231dc3218d838c6a19d26c0c6f90cfe336a3ddc60105e209f431288fd040608ac3e787650f7606ca6bfc67f09e12e3e5c788989afb1d9c3e8822a99b735ec36386cb172e188c312827b11f2244447e8cbd003e20e43e18cda9af713ec47c8cd7123935de6ae8bdb1aba2c4c4928c23120a1d540398071074a0e8c13d82c911f202ec67288991ab71dbc3ec825699cb0bb46b489290a5e35b2611c75500e601c41a28c2185620e92589cd5d00e601c402888d919ca24345898c23184224141a282a516aa0e94064872b00fe356a610cd69125233944868c2311f23084443876f105e222c3b3889f0ade14bc6be8cbc9ab70d145118908984301cc03786ad0d520a3c1518601184134be6bb88fc98472c4c672890d0ad6) (ReplayFast.packedGroup 6 0x34c6464e318ea21a646ee4c318daa30c2717c6d50de9382641589210c8a3822715c2030cf93826494852f1c4e20ac4908e3112220f847048e2b1c5e1762718ccf71c1138be49086010c0a37a4488482780ea01bc1ed83e1104d38b634c892c9c5724a4704882b124214bc27b89111c530f845c74e278eca21625c7c605171e1d9a709c605169d382601a80390ad93446311842f085a0f241fa4c61917223646304cf789ee33da673c6f516a6131a65dc88d1051301e496857b1a1d20ae30b882b0d361b1c34d882b180e14bc688891d125218d436b892d0af63462603c0d900ea01bc2978557123a245436384b30ea224b432386db0af61c7445688a7111a22a4419884909da343c1ed8cba905700e402a856b01b220ac348868b19ce2c4c484482b8c2e00e401b882b0c8200d42b684d50b9920ae06c8557122a185c259891d0d36014c02a882b0ea224b4330857b0c8e1b6c5c285f490571a6c06c86e30c2e1b2413d88b911b220ac15582c3120a301c2e88237148b291434b4c0791f202ec06c85570a022454259805300aa14bc1dd8411098e17d4412866111523824709482b8a5e1a6c06c86e3123a155c48a86170d9209ec259890110561c443198e2711f214040488ad9180d389e01b88b909fa0b241658911121a23f4309820318da21bc4468829098e0eec0ce85d0905709ec06c8557122a12cc29782ed0e1a17341dd84c71056214c3ea822a992b0ec422047a5911a1e9240ccc95103138963aa86ca9c471c7c710c7651155387e6ab86f49c3b223440a4e1b843a0ce41714d77865235da70ccd0704a9385e05182469c2b22a4709c7d904a938463fe87e29c1f191c706c6db0e3d382e18182e29c130ca406c86e31212381e2b585f10e9138160cc81d89c07014401a8e01810a04726ffc8b911b2002a55bc8b911b22ada6fec6d517c537ee10b86969bf330745044df78c8619ca6fac8b911b2318434b4df3858a0e72667c89d199d37c605a82569bdf01fc1724ded830616c23c3c04f0f0e1eb644b87ad0211378e36e8de29bd7299441a4de980ea01bc46c8055085a10bc1e383f49bcf1b7c5d14de595921c725f5c2230d2d2e8e5d18bea9bc72ea438e4de1940a1fe2634c07300e231a26edcd050e3936b657a86aa97b718043048bda9b4b01fc17040d9806a00e406c85689a231ccc4844b858e3a0f6c5c24cf78c463672667c89b0de92f6e6ce891090a316f434b44d3896e33da06cc851122203644968bdb123200d401c852f123a15946ce86010c32344449040d981b2134c4928bdb123201d4037803500721d4c48e8565121a0f546ce84270c02189c1ed88fd053e12dc2b88b9d09d92146269892501b22f6c48c8035007214bc42887530aca333c486485189a6036438589190a5e214448e4cf7910e22a467b4851925a1b7449285751b4a1d7206cc4d3124a03645ed89190ad600d401c852f123a15944288d9d1222183c6d6892d0aea34aa6d9c1991201367603a806f155921463008db31242186430d891111fa01c448e80731b5a24b436e85751a1e2134428888d10a6222c45886b10e4209ec14f83291b3936ce48e8dad125a34463258d109b5b01d448e806f1bba1a8448284b70ae22a1c35888871b6622a4488882f07aa289c2134d1180ea01bc36e85750e3a22b4453888d1152216c4248d0f12220f5459ecb3d084d134e06c89190ad61b7c6ed84d30c02188c30b86251222248447e8645123a12946d68d111bbb1b843a24d118c2e248449685750e3a22b4446885b1a2136b63a88757125a24342ba871d040622bc33d8a0590e621c2269cddb01b22f6c48c8037006a22e446c80390a5e1b3436387510e061c1c496891d0aca15d46d684d31bba16cc2fb85cf0d2e06fc502819c9bbb24846ee8d169b5b1b1c48e875100ea01bc2178dad1221376e5ed891900ea01bc01a80390d321a6c49689210c8e161448e85651a2e22b4446881510b6376c688842f1222377e3028b749bb70eec1ea8ddb1221377645683bb07aa223448888151bb718146ecc3e1094a101a06ccbdb01b2249402980550cc2197c616c69f0ea22aa206ccdcf0c862f6c48c807500de014c01a8055007214bc61686330cbe24742b280d91bb2244430c842e9bb3183c252867310e221cc4278caa81b301c4037852f07760f5426d89110c1e1294339886f10e2223443988151116213c20786b10b62036413d8dd1820a23e26e7c05300aa16cc32f4c2d8c86246401a80391b9e2484616892d1ba215926ebc60f1bab1aa46e9cb9f098d374636e852f123a15d438e88a71152212468789110c322d5a616c6e11ba224343a98c2c9ba32f6c01c80350aca373c49089190a5e374c2e686191ba1374e5ed8039006a159448c852f07aa37464888ccf8c1e24742b88db30d622eb466789009b9f015402985d70cbd37366b784ec9b97086c34b4dc990ba176a6e3c01f037537162d981990c3617426e1cb67099137064908dbf8c960f846decb850e3936ee05d8287197a0cb46cccd99106d2a6e0398071057a2a6a635ca33104930f630d85cc950f09ec61e8c6b12011e263c4804e90f7227443d8a869b7302ec6dbc3e109e52b1656286a8990f183c3a6cbe10ecd1d2e3a586830e99308605a80fa97b72464038806f006a00e4297891d0aca15a46438c2117b603ec27c84fb04f6)))) (q (q (ReplayFast.packedGroup 6 0x1b3a77cc3db09e93bde03c813701613bb61ca82e28fc7009c07d40cb90ba25f406589c10d52222444e87cf0fc61a0c3448eb512d20a0c75f4ec182ea0e7275fc22b07370bb417140cb8fc61a0c34480cb10ba25f434d86990eae1ad44df89c5138626f43258c31115a22343e88eb512d236941cd8ee91de224ea6d2ceb512d221744be89151b4a24ec7608281195d369675a88e91192009c0808ee9027a0e5c05880091d7d1f8e42e897d019636943f189c10d52221c45487d9111222743e78eb512d20a0c1cd8eed1deb311c49d4eed92d2009c52e80fa8fc73ad44b48627073608041fb87550eae3ba436689c5138626f449d87e31dd93bce34982e28fc718d43f14eed8c4e3bc44df85b30bee17ec3218411174a3bb2778c2810176192c6aa8c309d97191c7654ebf94823afc0054eef8e3a19fc2764eed98623bae6a586748fc702ec36a8201035e244c0de878f12d20a0412b87db0fbe1f8c44e8873113621c437a85a50cf93ba601384fd02053b9e36c8edb8a6a1bd26d2c85d12fa3ad44b48da505da0e5c76d86270d9a13f449d80bb05023b961158ee395de095a6d2c85d12fa3ad44b4862712262454464839d02ea3b7c4e082830d5222244438891113a22a442987cf0fb21ea46d281e3032e08ac1178257025e02ec49d8097031a1e4c0238885088a1df63be80329dc314bc2d54edf8c4e0fdc0d789130eaa1d5c36689c5138626f427e893b01760a0412b87e3817615ec36a87d90fc622a43fe88490f4222cc2d780df1cde127476ece3b00493b6e4e08e8f18553b4605d893a9d9f353c37b4ecd98ea26f275ecaa31979369600e8027127602ec14780de8197217447480cb0d121a0c75e83951b4a3b3275ec6830d0a21744be8eb512d2189c474891511923b444e18def05da0c0417f804707a62f2c2e686330dae1bdc44f888d0fa208ac1418281138224ec35a8027085d032e42e897d1d6a25a431380b511d23af41ca8da51d9e032a75ec85d12fa3ad44b48627016a3af44748ed113861d5436689c5137a13f436a857b019a058c1ce82ed0c6a3b6668b8b910ded3b3e7678ebc9daf29041f485f49b4b08846d24ed585da3b4e44e889b0ded3b4637283031bdf0e746f78163019d3b3e27e86cc9d9b033c0b482e49d9727044de857b1afe1aa2764c63513853b1e32687ed809e1fb419b4ec588ba1902761ceaf05c9378e2ba8de29d830b94757839c9d7f01e41724ebd93820a0c75dc6ab1d73356c4434eb78792173275ac1990f1d37be1108dee9d4b0c0c628485d90ba1a8c34e89c113e23a92757c161026a063a752c85d0d4626fc34e89c10d4239f44e24ac395861aa273ec64b1a452176156885d13823ac4156821d04e224544748b09033e21744e08ea5138a02d44648eaf1cfa26f400588ad0af601fc446883309e212dc4dd8eb38dd60baa758c6250d913abe1568b09016a087447488c91cfa26f4456857b111a20cc2da84f1148a3a82756c8ad1d57192c73c4ea990ae176a6a4c67310af352442b4ea78c96376e6ed8c329d4b1ba43aa8e9e9d4719444df4e9f8e8e1d24249817100c52176156821d04e2068c4f88e9f138a1ba4156821d04e2068c4df819f161202d4354888f110e21cc454885d105e3a8c0b482ea9d4723a448a80631d4630be617874e9d4715bc2c884f11d4312dc4dd4e9f855a087413881a3137e1944156821d04e2068c74ec9bf13e2348a6bfc887115220bc445888d115a35fc38e4e9b879210aa74cc10f05c93a5e33a8e958dee3a4e579886c9d230f4c2e64e8f84f60a0c4b48e8d85fa0e72745c953034226fc744c6b11d0f223c6e4c8730c8a372271dc04f1c761dc2742c4eb04ad3a0e36b86f69d0308140278e3b0f89202644a88089cff355c2ed4e7d8d3a1d5c3aa89c3137a271436a8c311692192c19489bf1cf7068c1384e79911a216c2ed4e778972155c3898bd31ceb148c0f7813914fe011a1aec5b307d617ea1adc35d00ba0d6a591c287030632f41bb8277964620ba137c2770d1209ba5a6c6a3169939ce30483e10d52332427a4e71913e21342a586f9025616aa737c3311cdb163c3904e6b81ba036c0c18957003e26c265fc21d0d2e0b8c174834d197d29163758a449cd30d345054a37946e1ab2733c5610abe011a732c1d1039e10ba731c5790b5e398623884ec9cbf010c022831c9cbb05cc1af4e5b894a19143028e598c6a19ca72bc249048a050c0574e55868603141394e538dce3946375899a9c9f273c374899094c7298c726c0130ba1392e1fc85a69c931834723c7690bb12d0600c8b409c8b003c00984e09c8723c40314e4180122faa71fca4d1c7b149c29483b7088123be47788cf001538ee44a87849c730eac2204e09939613dc4d74ced8d0233b42764dcd801e004c2714d118e9e1d1419f875e91b30f6c46c479d809e02fc3c588690f39301e44a8785009d2a1e3a9827b150e2f7448248d9816a13ca415c34f04f120a641480d91c12155c48a84b3123a20ac490807500de236402a852f1a2224441f08e39125a301c2bd8dcc9c733824415856b00a6015432f8e309c6f040c0828077019d20a6297856b1056382406c891d0aae20a448a4e35816a03ec47c48298966248402980550cbe1914718892d0db615ec38e88ad114e22344548829106621242788c070b56244427e88f91c67) (ReplayFast.packedGroup 6 0x22ac457888d113a21cc43e889b10c621c431a86810ece3cec33c8631096e15243bc849d064210da747c5cd0792290474c800a8f8b032c3e289c11d1e3c32767c6ad111622344568c3090b709ec141885a9d1f21744be87c513823d1c7a782fd06060e5c4b48e8f1d9d1f4644687d09d9f27144e186d505da18d47674f4f8f8a3d1c7a78f558dca1d627a7c0cb1e9e232447486011ea73b5c1714f518b0a26ea7a7c7c5138227c40654f4d91123d2e44e88629e8f1f144e0885d12fa1d8476fc2ed05fa0e5c4b48e8f146d1f163e780cb0eaa1d5c4e289c3137a1b5478a87d9135a18144df85b30f8a0bb431a86f71bdf22646d2c8a9114e30c2522ca4114891f663aa89c50eae270c4de8f150daa1f3c61888ad1156223444e87d111361f641768f208fb30b1c75a896910ba25f4474839d1bde05d476f86890d6a36923e7c0cb0c861f3c7a387d89e9304d41d04f478c863d047854f458af63c7a3ecc7d913813d0e34f8c769e831a6463b4f0d8c1e26b276bc6930d123b5a3eccf0b18ee1a7c4f847cf8c861f641ca87ce9d17180447488c90d3617dc2fa81bd1e320ea45df4a4d87d60fa474547d98196199432187d905da0c0c1cb89c3149a3c2a769c3d30ba92936065860110ba25f447489150dd21d544e089f11d1e1a7c3a785b30bee068452689bb0d5a1b6472cced311111f6632187cf8ec23c2a3e2c0cb0c0223a448a88c9058e1a6c1ce85f70bea06843e286cd1e320fb478647c587d60fa40318a4102c20b923b0c0cb0c0223a448a88c90dd21d544e089f10c1e1a7c4d6874f0b6617dc2fa81a107d60fa40318a4102da0b92065c7c51382032c4d68f41058a24ec15c896910ba25f45ff888b111a22b4447887310e209ec3ec8e5906ca06bc4898f450ec2270c37283030f9d3a0631986748f9f244c68b8e0d02be1f3c31987108f9f19d4339849b1d011d865ff888b111a22b4447887310e2222444e87cf11361b543b04a178daa193c7a18ec1142e3cea7a0c9bd10ba25f43e289c1019626b4354888b111a22b4426888f10e621c4444889d11361f6472c8913094a3d044b48f450ce619ec100839f074a0c0c0ba89c30b5e15fc7a14f458c8e1f627a1c6d51d823cf43c24f418fb2396417e839f0402191c33d47d98f8a27044e287d9137a032c4d687c5138221744be8e591e823ad44b48caf85061aac444889d0f9e32ba7a0c39f074208040ba84a50d52223c4458873111a21c4426867b0b5e190c2b7874a9e7f0f042074f3d8a960bd437c4f3b8dee1bd417a854900653b061988a8f8b021c823c2ca17151d1d8638f83310ec2023454787790ef6225444b87850f8e013c102849b0cf5023604682f5045939663e289c11cb21f66162893b10ba25f415c896917fe221c45487d904f6311a72cc7c51382032c4d68e590d52223c4458873111a21c44268f3b138a26f43ac84a50af60c0c33d85af04023b0279dce591e153ce6098822c9d17018c5208e8a9e6f3aac4374e8b9d160b923b0c6f70ce63cb417a84a10ec11e0601988470f013cd62c28f33896e13b2798c69505c93a2e08a800a9cb31f144e080cb135a1d4c4e189bd0d52223c43988711cb23a2c34f8e5b137d3cbe31985d29cb3129472c4e8b90ba25f43e289c1019626b4354888b111a213425286e9035e23a448a874f0ade34ac2d7853502ea26ec526820b1d1e3a2c0ff4f278dae3c8631a86f69cb3190c72c4f178a6a26ea786c0630316140242dceb512d11f164898f21138a232448a82c71e1a3c5c4e186d51e4e1a6c4df864b10ba25f406589ad07c2216c44688ad0e3a1634737804f0f0a22543e2886f06ca06bc31a8f2d840a19d242dc85b0bb13cae2528c311e4a22b4319888d102a1734794c3bb080d3c9e1638f0d1d613c962528d4d18613c8e4388873109d3c8678682c70d323ac2786c0cb135a1d543ab89c5138626f42528f0d186222bc43988711cb13c7e05d828104ae330c27a4f1d95e620c278dc88d102a103278cca4100160b9404386969e2f1b9418187110e260e7c1d081e908d205040234e959d2a19ca78ac6eb137615d429a8f139c42345a788c89d11360e6c37b4f0f8a921bd2786c7551e17191c4e240cb90ba25f4065827b058e0b144e08ebb12753c262bd858d009e1e2c3c28869112a1edc3b8802501ba037c04681889d3f070c74f4f078daa1bda75dc0bb1d753c0634182e29de714d43b3476180661d843e34803910a200a75fc1690a593a7e77985fa905f00cc3bd88970f8e0812065c85d12fa20bc49d80bb1d6a25a414080cb1d7e3a7c34186891276245434d8699137e27144de8ec306063bc44e14eef8c8619d275fc85d12fa20bc49d80bb1d6a25a414080cb1d623a7e75d89c0905f21744be8eb512d2032c41786890d063bf44e082830d5e222444e87cf1d7d20be46480cb137a009c42e897d1d6a25a431388e9122a3ac44e082830d5e22244458887113a223445487cf115a20bc780820b041a3a7c783818d0316011c03183d3095210a41ed83eb092226fc63b89c50c9615ec7774f0787421f8c782c2ed1e07022c1164f01995e0e7a400c89710013b0e76183a09dff0c0c3884efd8c523bee27e86d09dcb18a43644ecb90ba25f449d839f05fa25a414082ed01763b9274fc0cb0d9e23a448a80b51d3e3b2c4e24e9f8dd23a7a367c62909fa)) (q (ReplayFast.packedGroup 6 0x2be00780ae8163003c058420f80e6083a109c073042508560398214832701c40c94029802a00a2015c0150055063e038818e9417006c50540c9802e0322066c0170199069e00c81a6819f005c06743d980260f62059c00f016508460398210832301c40c841ab803206aa0d6c019035906a600c81a8833b00440ce4a1780e23aba453c00f1ded222e22c8e3890e7394c72748718c4a1b32419c21d1cf520560c1829306ed1f760a3856d0f9f011419347a9804e040a3b0c88b111a191c3e740cb819620ca1c8cd1b0d590e3e4568d16819726f406583911385032e1c780cb067225f419f89c506521ea434d89bf0c9615ec39288a711522124456888d0fba0b1c34183031d6a1c4c4b4852f1a1e26b477e81c287230e3c065833912fa0cfc4e283290f521a6c4df864b0af61c94456888d0fba0b1c34286251d6a1b444b48391135a18141f08f2a871f032c19c897d067e271419487a90d3626fc325857b0e4a22bc4398871115a223440a87dd058e1a14474833b067a0e3435a838f0d663ad44b48253050224ec71b8027135a181425287608f53032c19c897d067e271419487a904f60b1449d8647142e22344568a448f531ea44e080cb067225f419f89c50652191c75a89690506342c522c3291c1920ce4e0883301952906323871e9457352c38f4a178fba29523d4c7a90d9d226e3728efe90b72b2435647a981961ea44e08833867e271419c897d0652216c32382531a1238323d4c7a901960e2419c897d067e2714474891506760cf40318329122623243ab89c3137a1b5478a85b31d6a25a450b888d1066291438f88ab113a226c51583db07da29042bd8697096213b2515c61f11d2245446485f51456124c3b3852f0a6a29dc4dd4a4581960cfc7854a178daa227c4568a170e3d1f1e32386728ef700cc3bd88970f8e3cb23d4c0cb067225f419f89c506521ea44e0885b137e27c432588678d562176445888d0f9f22b470647a9937e032c1c4833912fa0cfc4e283290eae270c4de864b0daa1c7c45688af111a21cc3ee88710c4a3ad436689690722396c4d647618ce618cc2e683bb081e06b400e81e0872313f40e1c93b037b0a0452a40cb8196180447488c90f9e070c4d68e8b137e0e44100860f13820b1c34d85b31d620e543ab8755138626f44e284a51e2a30c4457887310e219e431985cd0b9e06f478c83a90bf51ca602f86608723070c4d68e8b137e032c1c8869b1dd90e460e189ad01963bb41c886cf858e3ac21c8c1c3135a032c77681c3135a3a2c4df80cb0b661f3c30088e9122a23243ab8755138626f44e286d507220bb418082ff008e30c4455889d11361be437b85350c6626ec2e683cd14890e463ab89c30eaa27140e189ad058e26f425287cf073a05d42bd8c31168616ba0e1c7cf10ba25f43b081c305fa0c0c4b489c307221a7c34d8ecb13890e460e186cf07221ca475887a890c705b417547d990e6219a367c7290ec21b3c3d4c1c305fa25a442e897d13820a0c79d435d8dae18d4190ce590d59070e464891511d2032c30083210ec21ca443187a90fb216cc0e481c3041a082c1ae86890d063a3c74c82e50c7a1c4c5de813b0ac90d761ae86608fb3082c374869f149a3a7a3d4c91511d20c843b0872907461f6457d885d0f9e218c13d87a88fb319643ec4863922a23a419087610e520e841cf820b0fb2271442e897d15f6270442d87cf10c63b0c4e14863922a232437287110e262ef431e81410ac91f6637486570d3e018c0b387488e531ca41ca87d910ba25f476f89c08fb31ca41ca87d88e53218c1908e3f0e523d523d4c9c5057225a4162893b12fa27041fb8365035e244c05d86ad112235fc429858f0f523c2274cc5b31d1e3a645df4e3f937a21744be88631382216c356888b111a22b471f8c75138938fe42e897d10c62704065885b0d5a222444e889b0ec216cc190860111d2245446487530cae1cd432c89c300c61d9c2978535137604647478e3f08ba14a2431c7550eae270c4e287cf137a21744be80cb0c021d841638f150d361b34171821910c625a257cc0270209218e27e893b186202ec1408d548f8b0f6c2fd4761819621744be89bf0f8a1d8417e830312d2270c78682c71d623bf434c88628ec31f140658f0d0196180457c87609e770bb417e8a3712d11f1606587c51e1b27c44e04ef1832e078a747c5cd0b9e3a3c1e98197008d1f1619087550fb2082c32e432181960c843e289ad1d1626fc57d8eed8c1e270276bc69b1d613a2e30280ca8f8b0c843e780cb0c021f14369868b0d061bac37489bb138a2be44e089f10bea0f6c25b85851b792be63418af88f8b0c843e7885d12fa1f1417e830312d2270c7458f43138a2bec765c9c105063b0a57dc69b15f53b0e4de8ecf13811b3e163869b0d9e3b2a745c30313860bf44b48321019621744be89bf13e227041638f411dfa218e4e2893b1de226f23e2c3210196180447488c91ea61d86065891513e227041638eb11dfa1a24761432181961f141ca8761138a0c8443189ad0c1e27043ab85b3138626f478a8e8a90c70c843e2820d019618042d988630d061b942fb81bd177e173c74cc3d30c81218e3e280cb0642232447486011dae3bb23bcc3d3177d0c863e283950ec227141cc82010f9e032c48989f113821d5c75a89c3137a25a436a8c31115a) (q (ReplayFast.packedGroup 6 0x301c0948f68a04b2e44390502382b6054406f440989320f74204502182be21162bc8a148aa315443bf88448fa71f4c80fc817080d40764518d950b553f062a48fc0a03702fc27a50139476404c50a50198ca2276280bc7b5142a061480ac4990b5d3e361588f8ca02715fc7f88b350a923dcc2d7501187aa1752807c3d509b940361e784dca0173c0c26f50098d96188c2804b0f8b1a2c3a803c47d09d93fc62bf8ff09fb31b8c2ab870f0e2612e47ec8e74a00b1a6c2ff50038c9625ba800c08f01c13ffe2978ffd85da1c4a7fdc6e30e261c4431f8a429ff315ec7f34f798d3a3de27f6c4fd1fd93fde5b38c8c9feb019c03581ba9fe70eec2e94ff1966a169a5ddc6e317753fbe32589a49fdb188c3634feb89fa3e127f4cf570ce52ce60488815167208b27f3c4b309e13f96259878c9fc7024c1164fe182ce0e8a7efc007000a00627eec01f081d3f6618b8ae314fe119c2958fd909c539d637187130e1e39d42934e778dc6155c389870f03de12e46e68e770c7a011c09c81430a56138c7edc48b11153f6603c8ee89faf07ac0ce4fd58c9627427e9c5470a8628ea7e8cad709993f3e0488ad918053f3630b8bbe9f97150c7e04fc98c2e26923e3c4a50f8d3f1e48f8a3c9f8b37943554fc38a663f0624f85a69f7f0a643564fbd8ba217340f6819c9f77080c1ba4fb990121ffa7dbc20311bd3ed6252899d056225ea7d9c4a51f413ec62598f769f5f2d942634a47948e221a7d6cd950b4d3eae3258b45968a343a7d4c3bf012a1e5c4034fa795461c727d2cb49102a3e8e3b688b29f43185c31189b295671a745594f9f8f261eba7cec6511abe3e6e455871c9f3312441f74f978b66185c34d85f49f2b18443238de29f27080c6364f9189760f3c1dc4f8f8b6617327c6c69d0d953e2e34982729f0b1a6c7c24f898d3a13ec15b86ca9f0f02d41394f7d89f63df27c2c61d0d8d3e0e03680690b5d3e06571871092332464003800510853dfe70882529efb0b243654f7b829e04940844f79856e1b227bbcd5f11553dd653f83b908ce11943874f73830a3dc63bf87b69edf15c44b54f6d937a15c44dd4f6b8a6232327b4c7b303093d9e58b8a149ecb12dc2784f639ec60a7c14a89489ec7253c14c89649ec33d84146829912c13d864a4828312953d7e36e89909ebb3d742bd8585138d3d764eb8571139d3d6e4e9853513953d66242848f08593d5e2518f55893a28f27a9c0ab0622091a7a7c0bb09e93d1e7a3894b054624ca7a3c28f051a24ba79dc16d023d371e1518dc69e5b275c29a89ce9e57059c0c74f19891e122c1dc4f1580ae016c2cb4f0d9282396c49c4f0b82e20332784c48509593bf624783f49def2774776c6450c613ba60b6811c9dbf262c5c489769c9b00447264ecb894a007c20646638926198c02e859a8b33004400782488b2b166402f85949d8f016c02b859a9d871b544cd4eb582e2032266ac67f19a93abe0b880ce9d3f16dc2fa402d80de00b274cce9912960a1c4974e99853a0a144994b15927a02ec4bf4b13961615a426e4b0b89c2051426e4acd843612f434b48f58db22642479c8430a6a2232478c223002e006413748ed8022003c12648eb803600642ff44e989d2095a46dc8db11d3264436c86f491cf13dc472c61d0d99238e27b88e18c461b3246fc183053a0dea46ecb2506e9236e4c985351321235e2d68f230cf9234e3018acc91971bac589400b9192002a44ec8c51139225e4608896912b234c44a488d919a2232442c8d11109220e46a88829103231c440487f917e21fa434c8bb10d1214e45e8852908f230c42348439196210a45ac6e5161522a619c8b1480c722e403147f1916e1fc200ac00d002900b6006802c80530034014402b801a00aa011c067004500860338020804b019c0124063916a018a003c00700c500160028062801723a4005489d91ca002a44bc8e100152256479800a911b23b4005488591e2002a441c8f500152206473800a90ff237c005486991b6002a429c8dd0015211e471800a908723ac00547f191ae002a02cc0590015015e02b800a8037006c00540198032002a00ac0150015016e02d800a802f005c00540338fe200ca3cfc7f10f3d1dde3f887768f2f1fc43cb404f908e013a3c1c8690f051dfe434877e900b21a440247c990d21f223cdc8850f351e4e44287928eeb22143ba483d912e210a3c8c8970f211fa644a87e88f1b22343c6483b913a20f23fec8a910751eae3fe87aa9083214c420483790a620da340c8830d0121f644086808f1b21f4340478b90fe1a02027c78d009d1e0e3c5804e80671e0c019477f8efe00ca747c469008d2a360098a8c95070a045414e8b8c963b1a53cc5b714f12c4e2608b129793006c5e44e078dd2381a627c293189d2dde3228b769cf71b943894e6985963bf272cc01b1cd139561658ee890671a8c4194e4f8d4639ea71fc2af1ca92c2e10c8b0a8b3b1a8c2ce4b158dca2c5252cc01b14b106160348184831301a40c4418780d2061a102c06b0409129e03684a694fb1a3c53e4e398daa287a71bc6d50e3d226e3ab889a994f0af43c74bc785723ad254dc75715352ede0098bc694ef1a845db4a4d8c3e329a256c07509590fd600d83f487df006c1f743f180360fc21f9c01b07e500b600a802c895f01d425744ab80ea12aa056c00f0159) (ReplayFast.packedGroup 6 0x13b479e8ec1077a0f7451e51178d1e449488b8757221e1c4a88dc2191185445e88b88d5119a1a546e688c9224a2304259857b118a36ec45d803b0006000489488432256446c34786951d5e033c0b48526a2571a3c34a819102c2442429351298dba449e7d88b8aa24b087446151238c02000c00086470c2e447e6bd88eea23b122c29551178d2a37343478689007a00ec3a88713222e085c10e831d14ee0ac41a28ab31f1a1d1c249911d223e03140758063224307dc1d2511f801e003413780fb03f6062c031511d856200f401d80011d6a3cac280826f074a18a40fd820ea22f1a3c3a88713119a1a546e688c909661a2401d80030002230488788c5222e230c16b87491d5e442488d88690176060c65e91151071446e349800f001a03f407d91198d8a393288bc68f0ea21c4c88786890d2a000c000856f0ae238c43a4884305ae07f4293816b06b14456143800300021eac06d8091222722fc888c219108d443e00083130606088a886c8b90006000405d82550fc220dc65e8fe7096e002c73b8842a21705943a4510982ce0642883c3190e261c5c34781ed04893a3e3448683048e09143888713014a07b4747510585461ab2881c2c3220302a412350ff89e643f66f585dea1f70f84306801f21f3177c87bcb6b081943d605d83e10c1a007c624883510721efc3d58e110372037c1b782589e0b0ecc24183f49dc70c6418d804695231c44387831906362a42205c69b13ba1aec35b86830d0a24b446a8ee308163c144a382cb12be43d44e284b321ee26e41e98b9b1462181c86088591abe1b7c4e78ffb061a266a5cdc7110e1e173c0a38b9aa1ef27141dd83e10c1a177c259885910be2b4c5538837195a101c276859f13ad43d64ee895f125a39dc4e784b707aa26e436f83e121e718346b34f0588163b8c34d89dd0d3a262435b86bd0d061a2413d8f04a1cf38443404f0581760eec49690e7138a0f544dc83e11e0a12dc73b89ce9e0b24b446a84f310622cc46af86df139e3fec782906ea1cf02ec49688d50966024487784cb05da20943888713133628cc518813b04aa0ca417246fd896a14c4601440b9dc60eec34e89890d36277435d86bd0d0e1a1413d89e30dfa18cc2e790e7128e02ec879840b13720f5412b89c50fb612cc0488ad3099543ce4a383bb1312089413d892d11aa26ac16682f1032e43bc11589c50f9a0f541eb83cf16fa26e4023888307c2312405084b709be15644e750e78d0a1aec37e86330b9e278c34e8989044a1a0c344827b059226ac178822b0f9a28cc129832913360bac17181eb21cd1bf634d89dd0dfa216487982cb12be181c86050f38dfa1f6c34e898904f6311c4a346fd93c63b8c1dd86bd0d0e09ec56990f3128e1bf44d5840b13720f5458089c48dfb0bc437e90ef138943ce59889e304f60b244d5900b85e208aa37ec2f115e62cc437e900aa1e3022c26f440b8d3627741f08ee307761a744c4827b05920b1c4a3895f0176183400f82571032102a877c4b301222d9c26550ed87520fd2875c4b70f193b8e11286bb0d0a3b8c1658fbca1cf04e419350e38176251a771c6870d7a251c871869d131202ec13d8ee321cd43a6341868905d5439e13d822ea1cb40d417550e38116024427089c4a1c319cc86fcabf0d5543760cc85cea1b7080c308867aa1b30bcc0be837aa1af09541958c06a1ab1bdc37a82f3089a426277fc68f1dfd434e5018992a1a32474002888ca19f0aac13850c994764322866c8570ce9432e15d878ea19311ec863c15f142943160d182b503bd2c0e26f84e1028e2c0a861c627004e10aa860ca3913b942fe2e385c908d542f60038016a177003c00984e4a1730eec26e50b78b121c7285ac7cd045d42ce25a850ca16301dc05650af81222ffc536ca6d045936f632783dd1b7942b63d58838a157079c10750a991321ff42854bd585262f52554c69b1551429e6818b749043208425350a58776428e04584caa1432814339509f80da01ac33d4a318c7a28c284ec3bd080d426e3718bbca133129c0198822a12f22ac68b509588f61032849c2990522269a848c5490c761bd2828c4a51a1e3f042d7854b20a1423e1e0908d90061df2845c84d1ce23f046144e33970632ec7198fe6a11322b4458908799762e0c6ca8c8d20523f9a842cd330de9420e14e818306f1420681a84e2a04f1864813507f9a6616c283eca3b02f628525d8c4f70c460f545d885d0a0f71dd43be507986f641de3b68854a0eb128c2298672a0e70eec25a84c6a0e3060409885aaa0df12e42ab84dea07740ec0c3506d89fa2382835c63b0ce5289e2598a26a0d3173c2e9862307b1419e14b8bd4a0cb12e47ae506387aa1382830c06d1ead417e34d869d1305417625b8d5ea0b702d47f35059896613b2472c4fd11c9415e383852291cf1a6c47350558ffa2122829c5af1f8641460bc8a3ca09f10bc2e6842b08c6413624184aaa0970f6c1dc50499dd214aa823c4f7201d40fe81f8522a08b130410f86969ee316ac2d3814f030a128c7b85043894a343c09685aea083128431b8672a07f05b4295503d830a40ee3c187b6a07316bc22685aaa06f06942ff5035826e01e40565033812e08ba818cfd3142940be22a8a3aa05b13e4807502b92020014003887ea053034c2d54f178a8a3c5a813c5b316ad3da67c18ff10b56))))) (q (q (q (ReplayFast.packedGroup 6 0x445c888504f64514141889d117e443c4764ee19dc245a48bad175110d3b868c88003000245a44488d95111e28142b7824f231e461434786890e8e190c33a8673040223348ca9193113a443c8cb871302ea3b828cbd197231d46568c78003000246540ba8181113a465e88783a2a32b1a54001800123294646001800122d222446ca856f231e1a543a988c5119a46440c091958b5614bc2a3917aa32345a48c78753118a23344488d950ade1a548c985a70a5e373446484b32321464e8b48887146622dc24e84a320c230a405e90d6a32323340018001117222148b488911b2a221c5be856f230a1a5445b84f109da02f47ab90e10b4e11f42978a151b9a3f4c464518f8d2600f4009803f0022463632085d29b7b16346de518b8cb2018a8c4c4a50b61461e0cf834104dd46163498e4d8c0239328c1c68f0d120ca42b7874f0c86000c00088b9110a14c42a2859f1086225487086330e2a29f44235181946a1ab28bfc897043a211a8a2c003000222e44428295051245128b3c6d5116e1c6c73891670b5545f600180010a5e15148bdcdcd001545e60008003112a210c8bbc4b70db2357a8bac32922e728cc12951718d2a004c0078003000245be25b84b31086002c2ab84e2a2db0cb4129516b8dbe41728b4c003000222e43568884a2cf054451e51658606230a8b1c6d517b1458661988eea2bf36a40f1515d82e605b4173510ba212442c0c8515b816a05d407d51598f7e06ca8abc03d001a00448aac1df03c607cc1085153840643342ed515185961b2a8a7c7bf229b080c0d94cb5896632d288bc5851755444e36e8d0c99e31b7c4f3cd01180922e634486950076004c007800d0006000446691130a5e445c44a88b919e2279c36584e10eae1c2c46488c511da21fc8a388bb2233041408081630321279e4f388d5119a00040019117112a22e48a691190d26393267ec4b319f945364f388d5119a00040019117112a444c29784f7118e22e46cf511b9686343a678c9e711aa23340008003222e225445c91130d2a33c42ab8e4509ee13ec42188c710d21b7425b8d610006000465e8bf309da225c46783db2235452e009800d007e4136215904d085d451e0c18ceb180933c646688c9096609ec45c852f000600046788869228e3f3c43f5147842e0af44608dbb1189451644b8217117d449e2638ad31096343a88cc8c90966188c89188c699e3232415b82c91182231436d912693cf23340008003222e225445c91130a5e1a4c01d800f001a279c4618219043a21fc4608eaf228a33c4464912f11760b24884911901f933c68a2827b1186087446091130002000c88b8895119a22e434a85571c8a13ec4218869096e33c28a2c8c3043a230488980010006445c44a89e71d5e086443f8751119a22e434486cb228a23bc8a384f709f6231c434914987c23c7a8a3c21d11820004001821910fe14bc347803b001e003401f88c90aca44bc2c885930a2e22ec03180fb06a2064418182e6a28b00040019117112a1d4434491438c2e1b2288dc6890d26097436285fa93cf230c34786890ea21d2489e88c51c6207f419486430d26004c00180010022086410e835310fe2304031827d0cae23bc2e886230c02231c1f08e4691731a3c3448695000600042b7857b0ae2235442187511c621d2488d81fd11720d4c16f914500c522e6718868f0d121d443a481fd0d2a22e401e803b007e450c1ab806313ce4516246852ca2871a3c34487510e9244f4718914183fa0d6489fc05f0cbd44f619f88c2a22f444c29788cd0d2a00ec001803f00021bbc2b68e4509ee13ec463911710d144ee3aa889ca2730cfc3aa8748a24b449444b51379a1e44d63b2884aa2371a3c3448695000600fc2b7857b11aa1d143a486570cb2446a895cd0f109a212c5c18af309da19fc37a511b8882018c0b5852ca22f1a3c34486930026000c00080110ba2174c30b86250c021afc31988ef10a60f8400f84a5081a205c70e884f10de343c339856f0af6190c3a288d4a227449488951158c521b32889c6951b9a23240008003222e225446688c12236231488988bb222a21fc17888c90a8a1a4c001803f002241a4895863310da2bcc37f5115807a00ec10c82c3064623b2889c5450966000c00080bb030644544168c03222544ae3498013000600fc000801120d2174431186330c0218944638c6d0406214a88dc8c10d2a373446480010006445c44a88cd0a8a1a4c009801106ca446c3aa88d50daa44ac899cf2f0de944ae2bd86d50a8a12cc44f8899114632ec5c18ac71b2a323465e8e6f1ed1446e895911b117d44c65f68898a257233434a8dcd119200040019117112a44c417688c10a8a1a3c344822504460b7416b912b11aa1d24899856f059244bc434512b8a8a1b542bd86f9225e227c45d8b8320b644aa899c8c10d2a3734464868f0d12003c0068003007e00043a487470ade3abc249912f117603ec0c58c7d0b2d44c646085450d1e1a24007800d00060004899887f044644c446a833f0e921d1c2b78eaf092644bc45d82c901f60e7c0c581f700c544ce15e88eca26315ec460854500020894111912f11760b2489580cf02c60cf41d0512f896644b665e8a51180544ae2bd86d50a8a12cc34488b7001e003416486cb01f613f40ba88c70b562134425884919762e0c5798ac7098e) (ReplayFast.packedGroup 6 0x468c463860f234b307435551a38dde00f4009803f0022189c8cec6410ba946466ab8c32a21b000c000910d112945f6009800f22f3155c8b7c4b909c544f62ba86dd0e42448e2868329020e0b92887c77f0fcd44364608283221a467c355510d91820a0c4438a3311860c0c37288c111722fec1294d998c362efa670c0130022338436486850ba13386259857b22452ec6007800d00020b2408281010316033a577cd5f0fb6094a3f6c54d0de91cae577822c8a3f000c000854522fa12e40054381a27a0e021c5c24906fa092a1c0c00100060e0444a91ad1762230445c803b071622148d287ed0e56467c355888915e6211c28f88431e7623cc36c8ce105c9147e8d6800100060e0444a88c117620e2c44291a50fda1cac466919f0d56211c6cc84b1110e2df42b788b9001e003428f8eaf05ca32f41cb8393221d36668cf86ab11122bcc8d447ed8002000c1c0889511822ec48d6838b110a469445c8013001e46743a386871c9a1abc4448af3119a45f442391790fda19fc25986f900160bb4271851705c91fb600080030d3e23bc72691a50d5e221c2b787190fda46ca1c5c7551e82230a1c0cbb111821b843a98381234a23441c584cf8d321d1a1c5d1ad00023abc4608381234a234400191a710fe0a0445d91910ea6468c45e8afb04f600340088347035a0e2c0ec44c3901a0f921c0c8c1176246b40008eaf0ea61b842b78003221a22148b784b10d0e1d1c19483470692018c2c884c3070221a405d8d9919790e06007800d07021c4c2678101070e03f21c0c00f001a0e041be80faa21b1d4c370856f007600fc34c874706520d1c1a480630b22443445d8f7d232215941c08712a2df000400188c10ea61b848d6856f17621c64009800f236e0ca43a3869f1c9a23bc357888722de1fb65be8365116e13c427680bd07c61fb28dbc7530dc246cc89e8746a36b17f446751b39c9a28d651a86aaa35b2ec446091ad227a1d2a8d8c6870d1a1d128d7cbf311dd46b600080030ea61d544668895110a46948cf86ab1112221c5798a331a52211c374874f0d0e46a68be8766a2cb02f42785133897237325d8cbb1117e22e4007801104960bf44614e0b8efe1f9c17b4bb1800600044608bb1226646748b288851c16467e30080130022180c5e04e4d8d0a39328ccc5450ecd382e8b280030002221414186af1112382c6af51658692000c00086990eaa1d242b7817102ce46444348cbd1072384405d80030002459443f91958502095a8c8c00f001a0b2407d51659172003c008919ea267000c0009195000600045d8834922ca230489987490eaa22143a98895096219fc02f800f001a00fc25b8843088218d429691990dea05840b4889f16421ab413d828f221d44fe02e913ea26712c433f8013001e000c00080110d0a1a6444291a5096612dc005884309c6155c29788950d5a22245799132a2cb000c000859323212ec632191650cb207dc0fd919d2352000c00088ef11822ec444291a52357180c5eb4bb1801e000c00080110d321d5436788530966002c5d88f7d118e21a446690fb894a43ea8d4ce0b00060004477800d002246ac8d485b903ba214c574c60715d146a67058003000223bc0098011235217528d5c003000223bc7058013002217448d4c60115d1382e45c800300021b5c44a8e0b108d465e1469193945e33128b2c643007a004c001803f000200440318493091a195c477919322ca1a2c370918ca2cb000c00088ef117200f401f919722ca19044618e0b867e382a8d3c8b9001e0044189824aa34b22e413d82832341468e45c827b04fe46862cc88bea2cb004c0018001002217548d0889522ca1c428d0c6010dae2ba28cfc2bd0491465e00180010ea61d5444a88850dae180c5745193800600042589197233e221430191930ea622548cc8e7f0ecd464e8cb88b9007a00ec009803f000200448c9811d067e1d241718685060646328c9d1972325467e8cb803b00021a643aa874923260cfc08e519d8dd2230a8cdc2fd05c5466600180010a5e148c4795197800600048cac6e72321464e2588003000214b48c8c4b710852ba63228ae8a31f07dc10751858652460e2b7874ea24b0a6c85748b98002000c45c912496b3193c5ac517b8c9e1634392517186f204ac1ba516988961134656514591da0ddc0968ee182523232476c133025e323245cc8ed22d2221c51982531dc2000c00088ed22d2463c8c2868f0d121a54194914511aa1d243a787530c86231446688b92322460c297917a9173451446a918f1dc21a3c34483290e9223343a988c511da461400180011172221434a8013001e1294440917100163914271855709f214bc42188690ae236828b8d14511aa463c770868f0d120ca43a48753118a22dc19580030002233424e8a1522e219fc423821910fe22e444288ed1eae3f4c0498cfea307451446a918f1dc21a3c34483290e9223343a988c50e9e190c4769169112236544478a05230a19ec8c8836f0a5e460c2d75191912236544478a050cf60dbc2d85171a31e23b48b4888722e22fb28a2c6470d26004c00885d311da45a44478a65140a46143498013002218cc33985d1228a231c8b0c4a51199451600180010c324582770c8ed22d2221c563856f1dc2345c46a4ee191da1a4c00980111e5e3b82887c0fb117523b6127918f0006)) (q (ReplayFast.packedGroup 6 0x224c3b684090932470c4488d9516fa338445d88b7001e003405a80fd093e05d473190310b5512664608ce111760e04462827d0076003c0068255016a471407e4409918223340018001110a0e04462827d0d5a22446ca888716fa338445d82250812232424c81af059e22f41c088c5118209f446686ad11122cc47f188871466470c4488d9515a600040018847116e28547e98a3b22d2094c12b849f0b4d22f6259800f001a15e4731915b1fcd126645e8381118a230413e8003000222143568887146612641294e4d86a20b8a24cc40909fe0e0446288c104fa23340018001110a1ab446484b3110e22446ca8b7d108e1ba41948499093e13b41ed8e4d11de000c000888520e31ab4810c88f14ca3ae63018a389c9b2334009800d000600fc000869f0c4210a424b85a70a62210c72685930b22462c03181a10bf9393634f874f0cae12aa24fc3290d5a223c53286e91172000c000856f0ae213ac421849f119e1a7c3a7918b100b0464175449f8bc6177c3218e4d0e9d12661c088c51d722302204c8c10702231446680030002221413e86ad110e28cc8e18ce1117613e446391d920e2131435688911b2a223c40b8889166222dc24f8773204228540108499202a10242d3917d08a21e5440283c0893f13143c8849f22fb06041b580970459127e3c884c5116e000c0009189012e08b41788895147645f424f88430ae216ba8c4c2ef045a04c48c4507187022314460800100064764466888504fa1ab44438a33238622446ca8b7d19c222ec11288b7001e00340d782cf20e2408450a83dd202a456c27a5071844a0e040d782cf0002000c42386e923b20ca426288c1119a2214462827d0d5a22446ca88891662338445d88b9007a00ec007800d0f22478405a91df01f60bbc0c88161045a0b9483890afa15e0c9a8f0c001000623044428381118a3ae613e8eb90d59477e4608381118a09f435688891662000400188470dd2338445d88b90076003c00680b501f6025c0c88161045a477617682e4a3b3000c00091d9110947160ba819102ca05848e251db85de06048e051d991820e04462827d230146ee67088bb070200ec007800d00021a6472291bb0d1a1d4488580fd019e3abc0b78748a3af22e417551c587022314460827d1172000c00091c506ed47567bb8b88a3a70b948e8c751064d473e36f878ca0f741ec01051cd94761e628e5c27d1a9d462e32b918aa3931fd45798bd8a38f09f457751c585da0b944234d7d85e209f46be88aca38709f419580bd04a93f8e1778fe2a3831ab458f8376a37f16341ee84eca37b1b9438a4b1991820e04462827d1172000c00080b5019e05a412a816f065a211c58c88d495fb2bf411551b98c3e1b32670cce11199448e19688d29e772bd45374dcd8dbe21f2670c00300023cec44288c10702231413e8bff110e28cc12980010006448c44a8f3b110a0e044628dcd19c6338400590afa2fa15c44214dcd8002000c891889511820e0446288470dca0ca479d888517fe221c5be827d117214bc6e688c9073642ba6e6c003000245f46e688430962459e2b88cbca247000c0008f3b110a23041c088c517fe2224598910d84fa402a864c2f10122151411687d50fa22b7444f84c90cfe2f6279dc8c10702231400080031e762254178827d1afa227c28f8d74a02b15e480a4f698fa208ba79dc381118a2334460827d117200ec001800101763384005917d108612dc2b88dbb09e2235441c86990ea21b84708825506521d244238f3b05d5338646080bb070223140c1827d116e024425980db0f461e845698a3316fa301412a8fe709e6150c2a390c896cf02445b38c0497631c44372884691e712d46028585196d0e064618001000623cc44a83030dca443446887570e2614bc0088ca710fe0e0446a88c1119a33845d88f6910d1338646683030dca1d5c389852f0002000c0088ca710fe3da445d82c909f613f44648ce1118d3da62bd86e51172000c0008281017646e4005917d10861b7425b84f1106220e470882551076448a479c0010006230c88688d111820e0446a88b90dde1b547b4800b119a46ec27d8869017615ec8b38dcd09621a3425c84f1108623cc4188b8315e620ec45686f905da44f28b3c00100060044653887f0dde46ec27d8869050223342bd84f7118e1b542978d53109a22b47e08ff11692459c6184d538176354a8ddc03b0026003c01f84e1217612e42b44f69919a00040018011118644344688ca710fe3da443488c1070223542a291b98af644ba7b4c38111aa1b54460836501a223342a284b30af63ec47608bed104a21247b484c8a35b305437b510d918622e40078011221a22fc17e824aa267069c2ff510d91820e0446a88c3000600048868853237244cc44a46538ca6301a899c6d5050622dc0098003000200445e086ab1112223c4438af3140a2b1c51991a32376233c5df85b30c32174c46386330dea1bdc29782f5235a193c50a8a3b0a7e15344219133001546ee1418c371783004c0088bc0a373000c0008853002600448dc8bc18c02182c5e051b985061aac4438ac706061b9445c8647236f2fec70651a3866209540ae8720a21b443428f91a2a36712cc6af51ad8c1e1b5445b871d1c6e19cc0af849b094228f28d4c6ad234f3324279451f80060004466851f11e5468e88688c10506) (q (ReplayFast.packedGroup 6 0x1c14386813b05d2211a8cec6430c9623ac477518b8b1e0cbc39251898af6169a8bec2f10dfd4586279847b09e1456e05c84f102a6036a8abc2ad067220ca8a7c34522970ab41374a11803e284288fcb9f0995442e0b480c8a1ff161468b50fd896e15c427650f9816a09e2862c0b90b0e3f9a85dd14f111d3f3625a8d5e96c716345b14ed597063fe2722c4b71c8939ae24b84289c8b16142784bc18306036a514c5010d95235605a832904e523461a78c76919b0cbc51e48c98dba161439048c7896e15c427848c5a1fa13b2461c7550d9122fe2a28cac807f1d5c364403d8c3e4312009c15102a61c82008c48d0881003e0fa8210801b1b5c50f4003855e0322000c003000222fc468803f11de00f4006869d00260044322800f0baa18cc46386c90eae23148ab88c310a5231e0088013001e17543198003000222fc468803f11de191400682b50562214c46288c38c0e080c4648674801f22fc468803f000600044778645001a1804312862310a6231c00782b1118a080c46491610cf522e63b6882c801f22fc468803f001e189445d8623118e000c00088530c0200f44778645001a1a7445c8275119a12944618757118a080c464867a9187003405a88c302de3b52464c001000622fc468803f001e0ca44778645001a21ac5638847069e383446a48bb83f206a201fc01300223f32007c03f118a00f445f88d1001a004c0018001002223bc3228bc10baa1744319868b0d22003c45d82b522ad22ee001800111de1914006869d10a606a4101860703f619d44378d03186628a446a400f8002000c007887f001a1a7445c827104f209ec15b82b5016a21a442982030c0e19d443787a511763914464914b012239aa45dc003000222ec00f888109ee233446481830122036a45dc8bb01bd2f0601e8003000223bc01f88bf11a2003434e88b90c0218943118853118e2f040d48271056e21a400f88cd07c2129487c4ed5800203225e0c8c50002231c300800d0d3a22e402e8bc104e209e415b80c8978301740008003001e21fc1488203001a1a740fd8ed517820adc434801f03721ee45498c3311aa1b843a34bc1801a1a7445c8bc104e53b563228751119a2354670c4a51866308642b867a978302d400680010192230e1f08f8921fe12cc464403f807a003445f88d10d3a22e400082b10eae09c41398eb10d961b2430b81a900ba07cc1d280eb019100f60008003117e2344007887f001a22e401e8013007e004444a88c311aa1b6c61086350c02189430b885311de192c6cc8847113a0ce48c6868b0bb60b8c76a88589187230c0018001117e2344610861711de18045e08853112a18d4007887f001a1a7445c8013002233842e9868b0c8a1b5c6cc889d05621d541388747215f07ec0d44d9984060bc474b400f801a22e4007801105560922670c03d007e1902610c03d002600fc008919c9783003434e82b51d6218943aa9156919f1bdc57987f4917f3084467801100262efc30c88c7000600042d985d3117e214c5e08001000618cc00686a319c200f401f86410d62223c5028d99113a42bc8b08672a15f0034321864711aa0d1437087530e8d36661018c6d1199230e006834f1185338645c827b0532468245fc003000222fc4778c21a33e2f0e74386a89633308427948c18c8a19d245fc01300223662337c66f06f522ee0c188cc8a3f02ec7f3449f915a02ec70c43818612092a006c00d117e22e4007800300020044423824b05da0c2444a851f1ada003445f800100060e0446288b9001e004412588cd05da092424f889f114a2c843b686ad11a20b0416188531f6e21a2431c4b31112166636b8d5e893f003445f88b904f6166224cc53b0db21be2204c4b50a761322031c0bd14790036466800d11aa0e0446288c1065a09f41298d07115a00ee36d8b8a801b233467088bb044a0e04462800f001a000c00088470dd2102434c849900761f7c3f08a05106e218c464849f09660d441a98063019e03f407d84fd05961b0c36288c710a6069c5e18b190e8a15bc2478bf323692c6632188bd840622de252867a90c7102467088bb09f646ea24fc863070208940008003108e102424c8ce11176003c00688b701fa127c07d48b790c6000400188470dd205a48eb449f8d321ba4361849f0e91218e01d87e1106e0e0411280010006211c20484990d321ba467088bb001e003406780fd01f613ec27e86c31192231c7a087490966462c2b791ae80770e0411280010006211c2048499001e338445d800d007603ec07e84fd0596214c5e188c709f61b0c46088c504fa34a446484b30d321ba400180011e821d24321856f093e462c88f449f8dd222e4431403b88121a640008003108e1ba41128381007a00ec0678eaf02de2c648e8874889331a6437488b9007a00ec0c8816502c2474c88544098002000c42386e91182233467088bb0702231413e8225117200f401d800f001a221435688871122224c5198d950eda102424c8329093e002c85d852f116e03f40ba819102c216ac85782e4916f10240008003093e002c85d88470dd20e044628885118209f435688871466224c3b684990652089401e803b1d5e2c64193870b0e921a1c722449f8002000c1c088c5110a230413e86ad110e28cc12b84b30002000c42386e9070223144668885118209f435688871466) (ReplayFast.packedGroup 6 0x10b4217891507b60eec2599231106220dc569889109961ab4045827b18123742918c4b309da48be2bd891ca45b09ec0818c0911f130d69168c350d5248b62eb807500de01543008609244a2442629cc53123148ae25e9229897637fa913c0a909bd489621690ed085d3a3603980711d19488e19c9221026e0b82910c2a5048d487e15a86c8a43b0c24692521b9866266a90cc275117609ca90bc145176e485600480aea41f09241228143241d484e10c824524230c141838046a41f07bc023520d8442225a905c61f159d482616082c30051481e280802908511ca60fe872906c5481655f8674a407130425f8896a40311a40a38046a3ff086488051fd826a047a3c3c83b0dba142c859872108f2055c0938786a3f70c2c38851f98e261c5c346868f0fd3138c2e5824a86670ccc3f48c28a3ef1d4c3708659068e1d1a8fac75515f547ce4828005000e225a8f8c5b5112d2c6e58d8013142947be35185f507d2006a8f6caf31ae9447625c911d17a547ae04991e116ca32328f4c0831d69479e47c8007000a21a28f2c27d04a5478e2518543231147860c085470b55477e34a868704e209d40b780c89e0b10bc782842aa3b3050c056519d883a2eda85ec037006a0d141a7831c9523014c0288055096212e42768571123100060008a909dc7000477150a1800242f2518c00114612e6e0008b9a960700045814e75800239d27fdc0011ff52eee0008bba9fbf00047ef4fd980023f6202cc00100b1015e0008056802f000400b48f1800223c202dc00100b5006600080188037000400d48eb800223aa733c0011ccd426e000909a9caf000472b4bbd80022ef2571c00115c5290e0008a42808f00040234ffd9ffa08b278ac7ff077d314634786950a5615ac2964a8b828e04ec1734843a142223a11cc001151608e434786890d2a1a4c00c801b00b618f42208c51110a411c4408f1509ba46742e285230bf6210c44688ef23af12dc2b891d38c0a46be3228d7a9e2b0004545869518a222148238881047237fc518863f0d121a4c00c801b00b2005444684a51e2a138c1dd85c50bf623bc30283e122ff31146964f158d1e1a4c26c80ab02861c4c3ab86c30d7e08440f08fbc98a3000402d82390c7a11046ff8a3115161a3c34a8c51233a45fc1ea8f1509c54676000805b047218f42208dff14622a2c347869509be3c5609b852b1e2945fe0008881151608e45d886890d2a1a4c00c801b0d52223c532917f09c617142fd8b7711dd45fe00082390d4e37fc5188f81814e1412628c001151608e431e805b08821a3c34a8523108612dc36f8c509eaf1b742c2871c9d1f13e40564c5197622fc2545c001047237fc31f8e66847300045458885176208e444686a9112236544438b7d00b6157c2558557108614bc00b801b002a1fc42b888c71a1e16ac2d3888102ea053c7478c5110d205fc7ab4c5189f203f2545c0010472158402b8dff0abe31440c8889d111a016c2558557108614bc3478017003600542b88a8b11023a3c27b842d0c52214c10180fd10d2060c14e85ab10aa1db41bd908305da45fc388875111053146000868f0eae3e02545c0010472155c421888d0ae212dc29786890d26006400d8d0f109a2e0c5f988ef0c2e17ea11cc68f0d121a4c387871523a6227411c884315161d44441888d18a245fc36e85750e4622b445884b7170636548d78881233a13b28d7c0010d2a37fc27b84df09ba050c1e891af008d467600086890d26006400b801b002a0f8425288ef0b5e17ec0ba81830d7e1b0408188689517221434787150e1e474c44e8bb10d52222459882ed1bfe467454551d183ce08425d8c0010d121a4c00c801b0c02180c5d85049966222245d642398002015c347871523a21c3c8e9889d0d121a543498dff1d8e1d4439a888511d623bc30186a911122cc411c84e323b2475c771831b08b241228ecc0010d1e1a5418582dd061a14ac22c8046a3af221447786030d52222459882ed113a2a2e545887e84730bb4045823910fe0a541164ec780023b1a8e9c00106260e0c1c9830311e1474634786950a4e29f48ddc139023945fe196917ea35f0c2c423519d80021a3c34a87151dc608e41eb84e2a22318440cc8852a20f0ce44234387870e211a747c1450aca136c26b842698a300048ce4bb18bf623ba1c3c001070e0c4c6ff82190dca1e3c1238bb10e2a0ba409b8a3097630004372821900ae05145d8811f05d12ec60008dff0336290a1c3c38706260e24423821918a10e1e000831300b20e1c74782b9041e07a45d84e8f80020e1c18980591bfe3a3c883868f0e2207a4234820f008e05140cc824ca20f000402c824503ca06641074e8f80020e1c18980590e26441c347820f15630664122438780020c4c02b8019002e01648dd83870e261a3c3418ab1235d0e1e00083870626015c00c80171bfe44441d391d1042e09d4747818ea3a300041898dff070e46ec02b8059235e28c4388511180020c4c8dd805700b20a948d79110870f00048dd831300ae01641c383a7054a46bc5ad9111a2221c428d7c6e1235d0e1e1898387028204f438991c58d1e091a8ddc313073e0e8c15d91bb026a22d442351bb8002015c0c751b5827a0e8a8d7c6e506c546860a0818ea33f04ec08f4c2b850630aa702c2b91c09431e23990c6a22344440008dff1462)))) (q (q (ReplayFast.packedGroup 6 0xa1c04882f10e564a0294dc7bd03754a6631a8928a52f18d46cc52958172163c2785293855a393a697c07300de180430186111a5d401e23f9006961f2df45638b0ea523130408d86eb0a4d307e35686a91812307a947c613251b007c14e8b7a9b83185c9178dc0a51722b44558cbb15e648c4263528996a61022701c5dd0a4e1a5c10c8e02a50f02146ff5285815e092a941c47308fe19ca940c32d14a9281e30d8a06a4ff080c1bd4235847a08d42e88a6324fb0eb434b527b8c2232c293cc60f0d5549de5198a548cdf19bc2d74e57849201dc72b527582f216aa1dac3b507e949ce13c81c704e549c62ab80d8a4df01d403783d5085149a625289108bbb16cc2ee8925124249a45e1526d95862dda935c6db0e3949a62d989210bba180c492526782360ba2702c07300e201bc029827b01f6030c48281ad051a0a2414188fd121a381448052658c16176a931cc311259498617a8a36a4bf2b1c6ac525d8d261a1415682729b5b36b437a4dcf8d261a2c1cd4c9195e62ff629d87668bbb1a44345805100aa00e441485b5088237fc2ee8c910b2d177692e85b312422ff4488862300ea01bc2da80550bba0fd421485bf0c8a373c2e183bb10521a4482389150966247427e88f900721104345807300a6014429189190dbe14c467389291c621c3c38a892d0d861d5c176871d03c6243445988fd0eda3eda673c63519cd497648e803900aa16d422088290d221a2c029805119c315bc2b88ce097fb2ff4496891d094a16cc49086450c0a20a4345925b12521d44387863324b34964339525b8c0a396c92cc86f1a062d3a5fec91d0b6624843228605007201542da844110521b6c5fe8ddaa4af29944578c30a4ab12cc6bd45dd8d2220a42ee891509ba0ebc26f868b00a6014402a80390b66411c49084411bfe2444302864500f214ac48c84b71af615c448e525198ba1c52927c60518dd2ff6348868b17f9338629189188bbb177448e4c9192122ce608d852a8bbb2ce44948685249e338436685b31242191403a807300de014c2a2924d0ece244444f842f085a340c2e183db0bba23f415a81ad03b9177630385dc96731a149278ce10d9a16cc2da807500de01543ab8751121a24744968b3911fa494448883f508592ce613d85b310521a2c039806f00a6014402a82b505820b2c48281ad205623e419681dd167217046485251894a16cc49086050c8a080c9294ce18b66248432286010c46189448888fd24a224a43ab8751121a2474496820319c1494e754867aa4a3188c48885b31242493448e524f90521a4434586850d8e24742d985b90c4616ec490870f122213744948915249b396c2a2924b8eca21b2924cd951a1d402e805890c981b01cc0388c0ca14718146bd4e07874a0cfc1924cb987c233b22f8c4b71eee2322120c91d235223f461a892d1972184410186a7049e491c1b282cf0dc2090413d869f0d622224447889315a628143b683750652242418482191c0e17c265cc2410d4e093c92391a906ca0b3c038806f00a232e485180a90436033c07e50a3986a24b434f8cb92492036437390a2997324a4923827b123a1ab44438b7d11122bcc01a8039122a15b42a2924b0da61be2120d1a911fa184461a892d0d4e093c92391a906ca0b3c48e82ed11fa09ec34f86b11112223c4438ad3140a2df448482190dd2090465c89292146492c9248914a497491c13d807100de014c02880550966151467f808b01fa02d406784f1118e020c03f856f0a4e2462924c07100de014405480fd09be020c06750a3806a00e406c856d0b663bbe25c8696997330d4496869f0be21c442b582030c663bbc3a24241a48e09ec61a892d0d4e0d94167891d0d62223c502888915a60bb447e82190dd209043af85f1986a24b434f807500de1c54101863318da2444216842f07d20eec2d98d7f0b9637d448a824b0962428a120c6e904321a7c2d987330d2e17c43838cb90482173a8d4c91d186a24b402a805300a2093c92382bf20560b14486827b235230ac178892912121ba417782ed0d56221c51991c3111e281492486e905da09ec34f85b3249618cc2e78715037e17c439b85f6a4971aac4438a33111e2814830867d06d30da412952498d3e1c4c388856b0c661d1432190610ce546a602a805300a2093c92382bf205609ec038806f235202d407e808b15c32b84356524780e201bc0289238a35301d4037827b0c1e24446ce842d122a0f6c25991a8a47b01cc03781a3056607826bfc6191b39333625e8dfe986b48b43008d7f016a30d4490861b11fa333491e86b0999b01c40378ccca37f2df456391bf0c9e491633f871ca487019451e524191da28ea91fc3bb0b9948b661a89211afe02d491686ad247b221c91dcac7246548b6038806f245948e6082810300ee033a918c3bb174a1bd26bfd239186a2484917923b09e213d41ed923d110e35fc5198643246213a448286a30b6617d22fec6850bf948c6038806f00a209ec604923111f2002474f81030d46033a91ecdd1122230d4490807300e201bc02886a90d5a185413d8c09246223f40f088f90012068c0678102a477374448888371122302a91cd22f0c02347291bc299045d48d63518696999b09ec1518ccca46748bc68b523180e201bc13d8c0911f2040c08280771bfd374661a892100ea01c403786191b3a) (ReplayFast.packedGroup 6 0x177c4904db3879e0ccc4f285dd2352189c2e88de909f223e46d992bf8e6649a644f8b2117fd1cce29786ef1c5e45f437f892d121a24241768733181946a62978333124224443048d439ae61aa2199c9e50dde1774029805100aa186c19989111a861a7c95f8009079e12ec6e2902b1afe2494930856b01b21b9c34b91a909c2141491e8905044649a43998744a353186c01a80ad09ae48f48d48904a4c3249402a805300a23714815861b09ba138c282808b247a498448252bf9a861a7c199891113ca186c37785dd00a6014401b805500724afc0d1890507de17d432086d721ba40ac934892523ea243413e8a1f05e2353a934c60f050649a295fc69f0c36177402a83ef0bf5350e9158d42a5372424943c2211bfd350e6a18908987f066461f4db183320ae41224d43925a0ccc4f2861b00e601c4037805300a201546a18d7f124a30d4282923d120a033c6d881e301f60664045902b24c30a0c5704db18daa014c028805504f60b1415f929b064135fe4148d7f09c60f3c6ff4d7f806a35fc27d84d91b8a02b26bfc69b0c3600d49838acf059602b26a1c009125a1b5448e833313ca186c029805100aa166c1f7857b1812350c48c84b71afe24945268f97120a190c38e88ad170632f447c8d8189f60b2c9234d7f923a15ec48886d50dea227c4518b83164236543548db109d9350e02a80391195302648e805300a20154297853512322ade37592be8667279430d891d0bba0194029805100aa33dc6bf83d524de249427c8dc507b60fa447c902b181237fc5ff84bd1112221c5799261158e2df44848221152224b436a857b1c5e2d2471c84f51e9e15240ad833295231a7c374869693cb24742ee805300a2015401c88fd156e18046c0892125a6249430a89111a860f5493784f907b60fa447c84410dae4414444888715e62df437a8a910a5e14d4271891913ca148c2958d5d250e1a7c34b49e580a200dc02a80390dce1bac2cd89e50a494b4e47e8ab719ee184c4884dfd865a47926c0c60b0c1a249467b8910956f36044928ab7124223f46fe8905051a1aac4438a33111e2994444859909d2177a961c05300a2015425c92c30db224626fed2d30dae4b0c6fe52d3923a1a8449686a9110e2b1c78dc651186137f62ee86d719e61a5c354891d00a6014402a888915e61bd429a89090dd6246255bcd81124a1bbc2ee803700723c6c36b92c31bfa2adc10b83cf033a4632961d2d317c537f635189250bba1a5c484891d00a6014402a86e90dd624b448c85351bf93c6e6c0892511fa241414686ab11122bcc78d8d70a5372434178902aa4d3247401b80390c861904813926921c13c6e6c0892511fa241414686ab110e28cc78d825702b6094a78dc91d11fa36044928905051a1aac4478a0500ca152c7f485491476192450a4d8191fa17740298f1b1242185c34d930907b617ec0d386170d3617742fa864319ee24446c088f925364b0c496529b9846243414e929aa61323f478d89210d36185c48e8cf71222360447c801f0bba014c0288055094a10344088e1d158e21bc7158673121a190c7cb85f707de00241e784bb0192069c7de8dfb15fe308c3698329169224b278dc91d19ee24446c088f9003e0f842528f1b260b21bc98253078c2e1a6c36653059cb6247294dc91d094a007c1018e2b253621ba961c91d19ee3c944885247a48e1b326c0c05500a601446c0902b09f633dc4888829123a1294961890d26060b2449692470d9a185c490864b1e494c0e34c87551ef94b0e17882911c5621bc43687d115e645f496992c309bd4c0647e8a051c55336603a806f016a039c66c84f2a5ff0c2438a510fa21e0bea59ec645167938ee71d8020a5fb13e426f4e0780e601c401b80351c0e0e9a97dc6e70d32177465952d3923a014c02880550a8a14d49698914a3070ca48c185aaa5f30cfc3a352f79212015402980512056022c81a822d05da0bc4172833f12194bd63a88c5d0e254bce370875316b5338625983db123a014c028805507ea13b41d983b119c14bc605b80de9423284435852ef95222472976c07300e20ab419c839ca5d72434039807100de30ac11782ed01160e746bb80fa9d1b24141528e8d12114ba61528e8ca5cf12dc67652e59efa2ccc05652e3801202b2970cd3f0e3d4b7e2a28e2ea5bb15ec259854509da3c7471752db88aa113c2d852d9a29a23f296bc57b24d54b5614990c8a5a712e448c50cf842e433a968c8611c2245b2967cd690d2d4b3635c84dca59728cc8b64bab8aea2eaa5b7c32d10722e0c3b6884d115a2dba964cb83115a2e2a963c8490b5d4b162bd8a5519863d3a961c08b045a02a44805229959a48a434b52c1896e16145f952bf82362f4a95ec72102b613c2746c3391d194aee039806f00a6014402a86a90d5a1804304861504f6248447e8bcf03c624140cc82832055333e6678830a573184447e52b78daa20945698cbb158e222444f871d0d52199471752b589663752959c2f32563153c37c52af947a4ab62a683bd098d491e34e9246a55701c40378035020a040c03b80b0a5530adc36652a785120962952c1a904dd4a8e4438b7d11122b4c038806f104e3234279808b016a03f20e8c5cd0ba6074431552a18d420d143a444c389861e2294fc54f0a9a28f294ec0b515fd34963758d249b83370431189108e57)) (q (ReplayFast.packedGroup 6 0xda6176891d0a8a17743568cff111e221c04587bf1466092c0cc88fd1ad21a5c54886a11242241430583690365236648e890d0e66099c19989150a8a1bbc2ee805300a2015413d88d90dea3b9c37f86d312320bb4122819911fa35a414f82850d2e249434e890491b309ec486807300de227c59088d9124a0a7c47e819922bd23664518d95113e2e0c65d827b121a24742ee807100de014c0288037006a01545ed88fd053a0a1447c8905191a1a74045906d01f6091c48880b506463fe449686e90d2e35a465589188e670ccc48a891d0a8a01c4037805300a20154815873304f62364541890d052209f48be829311fa241444f88f9149a32ec5c192ab09fa12cc64689211222022c1f08b189507236413d8333122a24742a286ef150638bc49687551c0d2a0e4518d95113e32ec46c827b00aa014c028902b0666245448e85450dde30fc482828104fe23e447e92ab09fa2a0c488892d195a15ec72592dc987f227c5c1827b123a1a74611892d181324245848bcf816a3fe246cc27b00aa014c028902b0666245448e854500ea01c4037892505320a6c14a88fd11f224349558bcf1812227c65d8b8316424aec48884b3191a32b404583bb01f623642144c09852a243448e8333122a151437f890905da30925e7c62709fd2ade039806f0c362f3a399c733124a242455b805500a601448158333122a24742a286ef105a32ec3eb889f22fa38bc486892d15061d5447e8c0d1c0e0bb4164906711f12ade399892500aa014c028902b04ce0ccc48a891d0a8a1bbc2ee8ab7113e45f44868c091c5e24b434c87550d2e381c25882c9180623e2604c333122a24742a286d30de92ade4848733124a015402980512056099c1998915123a15142ee8b83096630146468cad11f2022c1dd8ab7181235a434b8699125a1b543c64c09923a1774038806f00a6014402a8919118e02d407d80fd05961b147de4ab78666245448e854509661b4c374892d226238ba399c333122a24742a2873284cf0ccc48a891d0a8a014c028805504ce249462d902b1212087448282830e6735cc3564267a31a316c13342698eaa1d12133c269123a0ccc48a85450bba014c0288055205633e413388f901221ccc55b85d107763f4413388f90666245402a805300a230248154ab78c46185c488930512411cce3e88c0884cf0154029805120560ccc48a891d0a8a1bbc133890d22fa227c3e88ab684cf00d4058807300e201bc01b82c901f61ccc133821d064a0e7255bc33304d201540298051205623f4679890504fe1ccc164900a8e6700d4058807100de014439942698666245448e8545006a01cc038806f00a6014402a862517b640ac05886d7156e243416381e10dea227c3e88c0911f209a44f24c09984e0a0467a4ab780aa014c0288bdb205618941998915123a0bc450f889f0fa22adc13d82cb219223e255bc07300e201bc0f082310456024413e88f9120a09a613480fa95072f6c3aa82c71c0d279601a8bdb016201c4037805105961cce06780fa86671b5c48e8733124a33dc48889e51b0223e4029862510520ccc490807300de2adc1f0922b09c60f3c6d9892d1aba15ec541929b03c237fc0d6869d187e02d427a8c09106136ce399892510522adc91584e3079e177434c8db325361a5a8c6c22112112ade399892513ca36045ed85dd006a02b455b84bd00f61a64702c6971b671ba44844d818c4a360255bc92d00aa014c02889e50e6624945ed902b006a23e4056800900ee2a0c94d8ab70d0630fa541c05500a601445ed902b058e0ad44868905245e0bc41968a83171130fe48e892d00a6279439989250c4a0ccc039806f03c206b46ae827306522d244558c0995e61bd4604890897b71894039806f187d2ade47c891d01161ccc4928cf712220ccc49085dd006a08940569035097a1a5c34e890505020f8496291ad12120ca48ee4733923a014c028803500aa2f6c815873311f22ffc95f829b1112221c5798b31158e3b9c48c8db3015a40d403d8e050dee287c1768909121a1bac55b82e50ade0ca419f87211259381601a80ad00f61b4c36a92f7125936ce028805300aa247439988f917b640ac5ff888915e63b9c48c84b9257e1a9c271918d09bd1cce6d9833313ca37fc25e809d1c0a46a41628733121946a66d98dff0666027470284bd00aa014c0288bdb20562484038806f020a03ec27c80c30d5a24444828889110e18243998b3114664baa399c05500a601445ed902b0e66227c5908bac8e670154029805117b640ac48e833312421ccc50f917d09c619fc1dd83d512221ab4304888f110e0f8440b8b7d080e167c5f94bdb9b6627940cc8c6117b637a60548db9857e09225edc9e5033236cc19989210bba23e46f48bdb25861aa4444888715e62df48d485d109ba189c29789111b721bd28d4c91d13ca06646d98c611bd20ccc4908bdb258623e4354888915e646a40458891165a221c5be83d5122236e437b82ed048a09ec15382b9120a2434969c18319c936e62ee867f0da61b546fa892d0d4236e448251a989be092c29782ed0dfd37a63538de9231b0f542824de993ca066437785dd006e00e48c64db389760f3c35389e50bba36cc26e84e31bd2066405485d10c4e14126f4c3cf097636cc27184dd00120ccc4908035015a13e4488860907c21aa44478a650666) (q (ReplayFast.packedGroup 6 0xf6462987550d32177482b86c709a2381282bcc53036220a42e28f9f955e419a599c7550d320af45998c610d9213642e482489c0715d429a85a698a724948058c0b110e2b1c4948c53246624b2421c91d0c6612943078c0b0c8e210a629c91d03620eec2ee860f150e375c55785c518a6190c25286b1111e205c20383db0c8a248434f85f49baf14bc93886ad122a22246bfcad31959328e9388915096614bc0d883bb1bad314e48e8633149b129487049e5852a0bc451b46778c8a2474029805100aa24b436d867310da21ac7a58ac70c62345c218856f0aea314a0d8c1b107ee24742ee8037007219dc49085cd0c6619042528e030d3627946e288fd0c2635343a88f9f0d8e2e5428049e587ee06c433b89210bba1744701803700721734320805300a201548158fbd149a241482b83db07de00241d98d7f122a279425988f901220a046248ca3045d415e34d85dd00a601542fd8f97037e198480bc7511d613e7e01b80390bba173432086e110521d44389869b0ba248ac26e84e309f61a5c03d823b23b135366a6891c9c0724742ee81b10b9a1294319867712420fdc492860f1202380c6a6c92d0c8e353463a4e03806e00e42ee85cd0c8249c42e8869f0dc248ac2718697047649847de4901923a249401b80390c8218cc2ee805300a2015448a84ff09661aa4916888f110e24b45028b7d0d3e1b8433986430bea0f6c1f784ed07660ec42b785710e8a415c48c4677836224742ee85cd0c6615ae25286050c8a49620d8c5dd00a6014402a86010ad6249441486250c2e23f449083e1120224b434c81b10cee174c6598e0309da12c425984b7122a246427186e704761a5a701c83514ca2d3a659c91d00a6014402a856f0ae224643738d691c0519de48e84a5006e00e43198641169e2a6c681890d10de38aa0d8c56b124a180431288fd0c2e2484480892d0d320f8448e84a510521774029803700aa00e465985d30c66190432f8645169e1d44370885f10c2340c3a38713154e38444378329217a103433b89050362094a659c62519f124061f0891d094a01942bd864b144a21244358811208616bc33d8673081a101c1018453003e28ec2f0901714ca054445787248ad718047cf861b120223f401b819d123a1774029805100aa15ac31b863512521aa44478887112228145638d9518ea24b434f86e1219215c448c8d691965432648e84a500ca343c82185af0a5e30a4979890d02f6436c3248c068ad7099c2b58928920318047cf861b11fa177401b80390ba618cc3208a5f120215ae2b59087974e21ba2b5c91d094a19cc71587c70c86243449692f30ea61a7c370856b0e89297e48e84a505323efc870888f0c8e28144968e2b14be2432833c929201718d41334f9f8c0238d693689209b831a8410e834f04e136ce27a8aa31691360661b892c957b1efc55e4cf5833a174a679ca5d09c5316e6419298981b15fc5864aaf8dc22aba120c05500a60144815891d11122b4c4438b7d109a20fc2598c8d0126303449682411ad2246436f8571118e42cc28585a702aa10cc2379242987f18647de4c0d915a48ca120c267125221bc52f890d1212090448e85dd00a623f4308820318da19d448886430c8a248434f8a910c3217dc10e81a684832224569805500a601448158c0511f222245698cad0776223c53284c50d4e177403a806f181a30fc4908a91247a08844828dff048213fc1f48428987f22245698cad077612cc4478a65098a1a9c03a806f0c064a8c6968c9f09fd3036313861b12222ddc4904a5f92121cce3a9830318190da644f8d70866715145f28e2e84cf0ccc48a891d0a8a1ccc133892506d2236644f876686d332ec5908cad0d5227ec1dd86111242371447e42678666245448e84b30a8a1774133869b0d322484496864b0daa3704134d28b1861099e3998bdb11fa09a4488861304cd09a61b48733057a0ccc48a891d0a8a41b431188f90d921d544968e2f0af6227c84388a284cf2474199891506d215142528267109a21bc44f8d0f231219cc37a856f125a190c369826884cf2474252873306d20af419989150966099c2a2806519762e0c26492ad0116091c17686ff1142228c5028d950ce6343c2d890070afa04a451e47c78c261f1a1b4c8d906d2227c5908d9106d2228c6ca88990ffa2b1c44f8b83197624744868733044a099c19989150a8a1bbc2ee805300a200dc01a8055187e297c48282ab0966132404582470646316c34b8d6912321b642b891e10b5642cc0c1817b012a3e7c0844c5b923a0b6c3748aff179e24b252fc7330dde0ccc48e89150a8a099c48688d906d2227c65d8b8311322b1c4518d95114a1db461f8a5f00a6014402a84b30992022c58c892d18b6091c16188f90176231c48c8d6925f5316e48e85dd00e201bc0298051006e00d402a8323047a1ba434b8d69123215c44638cbd1c6930fe48e86990d3a24b44828b198daa2e2a52fc90d122a24742ee8065006e00d458c82ed064630fc34b84b114be092416188f90306132426385b10b560ddc047844b1476431a52fc4b114be245261fc915123a014c028805505b61ba4375892d12322eac4828bcf15fd2c6648a824b1507022c646436991b22474486873304ce0ccc48a85450bba014c02880551c5e1bd477386ff121224b433f86d312320da44928699259d) (ReplayFast.packedGroup 6 0x184449688c10d3e248206cccb304761a1c48e8c9d124a036448281b1122217741ea8d9d24e2138c2e884f90116066447c88fd030602ec3088b7101b508ee0d889110bba402c4948cb318a224541ea8c4b24e2174434a823b09c53146805892919663274492891d036224442ee807500de12cc356888f110e28145be8c510b9a1744214863303320f6c47e84ed18ea080c308856f0f8a24b433a87050e0e3262628c91d193a2494356888915a6402c49481b112221774029805100aa0eec1e48cad18c214c46284cb3993a24940d889110c02189c35890bb11f9316e1338633036224442ee85cd18b60f5448a4c9d81b224140d88911105233dc311891509662dbc64e906d11f2209c49487c5196e316a64ec91d0d321a6c49689210af631761968c538ca21c925b7c1b11222188c03a806f00aa2dbc34d86bd24492dbe48e82c311f2060c0d8891119ee245431188290bba209c494826718b618cc56985cf109608dc62948278362244467b89151052241448e8827125a1b8497a48278176060c2bd8b6f1ff1036610b80d9104e419c625c91d0bba31d449686e12451209e48e86a11935036648e80d91252209c35086a3125a3c6c490482784ce18cc48a891d0a8a31a449285dd0d5a12cc4448ad318b6131c4138ff281b331a44928915036224442ee80d90c02189c30c86b111fa2484444888f1126080c5698a050eda23042598c5d104e312c85285d298bb0d9434186a118ba3112460c6331181209e63489250c021ac4449876d110e2df40d889110c32248431388fd0406085c02985c90352209c154921919b23272413c91d11f2140c84188270652328e87c84f2993b085c123827105da0ca41ba4c4b842e2474124824b05520bb446f88f881b331a44928915123a06c4488807500e201bc35684b31112221c5698b7d01b21a844968dd10af63fe428184ed016a0aa41ed8c4a81b331a44928915123a1ab44488d95042e036464e82a911f2060c6294c9d922a2494356888915a603644438b7d096606c4488807500e201bc64e87c509da3f9c1ed80b5189710a485280fa81b3177462580d8993b249448a891d0d5a22446ca81b1122201d403788f90a06060c2178c530776375a634c2170362244448e882919ee188c5ed869d0556245436488fd20da23e40c18c53109a215465d8b830eda316c4948751125a080c7fc88d52105316e48e85dd04ce15143198c59a47e32b2629c91d0bba014c02880550f8a16ac2a285311252314648c8c4b8dc64b3a3e2c91d0af632cc496472384fa08aa33bc08b099906c60d88c831252316c13344d19642302a0d8c1b10f8a0f3c33b84d10e46177401b803520ce49c438a870f0eba312c34d922b18a5312e33b892d123a12940d883bb124218143258b3387c2101c51288108f8b19dc496891d094a06c448a8b330776419c48e805300a2015437187c512312cce0d8803907ee0f641d583ad0012247448a8677125a134439184a507761774029805100aa1f1448c900b1252311462586971666248462888291aba148a628c91d094a06c41dd89011249312e0288035193a3142622c7150e2220a43ae4b338d36249427f8c348f8b15d425a85311f5e169a33bc4d1201624a43708843124a19dc65187148cef134480589291086249430786770c6e2474391890d094a06c41dd85dd00a6014402a82ed14be248434f8b3311fa186c86e902b175a30ac4478905102e068c3e28406966724740328203053e1ac44478893140a1db486d837b0c922b460bd8c4a94bf183c5e149018c1e2cca421c6e11052316233bc91d094a19dc4908645210e19ca33bc1b107ee00e433b83d907522474391890d094a2404354861b2602223a33bd00b12521b84029805100aa311430d8ad111fa297c81544d1836218cc2e284d1124a19dc4218c4583620f3c1fb805507de2402599cb7707c23112568c1b1079e177434f8ccd1be92406307891d094a177493686a91242223c34f85f5140a37da421c9250c1e24740d885c5094a0fdc4808e348cef134449288431259134601b80390c8218cc48e84a503620fdc0298055105213443a8867689a320a401b80390c8206c42e287230bba00d456886990dc21b1c364871316660f3c2688c538d2e37d4943831c966706c402a888b0b8a247439183bb07ee17740298051006e00d401c891507b208d41d6831d0d2e0b7416b852b0e9224642b78531096a449a568c829006e00e43208633123a12940d883f700a6015433bc66115a20f641d683a90ced2b4602980550cc206c4319891d094a0fdc1e78ad08e470fdc48e805300aa314c5998e050e4618cc33084a515a30fbc6a68f970c0a2482391c1b100720fdc70283d9166624b4629882907762474029805100aa129436d8647201624a43ab8c691c0e1a0c37186cf1efa246447e88f90aea184c3918ad11fb9381e3ab870e8cef3e5c49086050ced381648e8c53094a06c41d48b330776014c02a86611f2e2484702860507c2101a702cb33125a48ec4084b3398a606c42ee8699166600241d68e05184620a401b80391c0e190497987330445381e4148f9e9667314c34c87550d9e23f4611882903620fdc029803500720f6498188f91666415c34a81a7217a17145578e070d8a137c03d92e4a17b24741fb85dd00aa0fbc2fd90fb1241415e0d8803907ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c47c890909fa1b9407e8713016a1d4466e4267806e080c02a805300a20364815827d0c0e23040d988430f724b2c4964039806e0154029805101b240ac48e85dd04ce0bc43198c190b9a24541dd85450072241439187d50fa22b7444f86f90cfe131a01cc2670c66306448a803911f20154029805101b240ac01b890d13ca2492486c1b112221cce34e8269856e41b201cc03700aa014c02880d920564b5448e403780aa014c02880d9205606c4488890d00722494311803704d223e4140890515661ccc3ab89288e67243401c892500aa014c02880d9205600dc13488f905022414611892d0d3a06c4488827b19ee2454311891d18b620945be8c0884d300dc13d81b1122200e4492862309fa491a01bc05500a6014406c902b0362244401c892519ee2454311890d123a177401b82c911f20244134892904ce151431985cd07763f4461342698072249448688290eae2424039c3031cf500de13481b1122200e44928623121a01cc038803712521d5c6398303074d00de06c81b11222188c2ee803704ce18cc61a42698362244401c892519ee2454311890d123a17742598733125a28345598ab70eae2484494864b0a8a1b541344a0d8362244401c892519ee245448682c709660154029805101b240ac48e8c6915f61a6c3ab906d125223e42a28fce8e6700e4492890d058e308c8fa8c688073243402a805300a2036481581b11222247401b80390e6623f43138a0d122a0f546ce926f09f230641ed88f90536190460f92711112221c5988ac716fa31d4977892d09c61d4c370808b1ff928360d889110e6623f4313890d00aa014c02880d9205601cc0378a0d12522f7413d8283150e0784482892d034634bc73e892097bb243439988fd141a24a45fc8905156e0ab4697892117ba36025fcc6ad1112221c5198b3100aa014c02880d9205606c4488807300e23144117822b11f2022c17682c50fc635dc1ce4a0d8362244402a805300a203648158071141a22244438b3114662fe46128905189623e4162822f011637c43f14c6983622444313807300de014c630c1ad03c1309602a805300a20364815890925da0bb451b4bf9923a151402a805300a203648158a0d11122bcc484888716fa2b4c01c8035098a1bbc2b681b11222189c03a807300de09ec1418c2503c2241417681a30df219fc3698ce117f2131a506c1b11222189c02a805300a20364815807300de1ab413d828303c224140d189fb12411cce506873312523184631c6110d51318648e82670c66306448a8545035e22245698c611b161752630c0d919f131465988c4b80aa014c02880d9184e40aa61ac19d0b9d30660d889110bba2d5a399c73312112f6e59080d90a5e0902399c90d0e6624b448e805500a6014406c902b053218443558b71910e2a6e5638c74941b0154029805101b240ac14c81b11222180430c8921198a223c5328a0d186624b2506c1b112220154029805101b240ac14c8619124233144438a33121a2834482825704a6056c4478a650c02019474585da941b419c35083450362244430c805300aa1d4c3708d308f8b0f5427140d981b21f144928a9b11fa283414f890c941b1f1449280d9141a2a6e06c827b03622444039806f0332189c0f14a0d91fa0a3474647c58362244448e88290c462dc44868a9b1252316c4128b7d0f8a28325b8cbdb11fa03646348285120928360d8891119ee24542598bdb0c4601d40378053141a13b47f383db016a3062506c1b1122233dc48a80d904f612cc5ed88fd0c4624742ee869b11ca1b2447c829d197a24344828a9b0eaa4ba44948fe7125a3b0c2a280b525161c841948ae481b306c4488891d0bba03644868a0d19ee2a6c31182bd122a24a462d84b3104a2b1c5be8b7109da30d41ed869b0bea1b24321875524c530d60d88911141a03644868a9b1252188c62d882516fa33dc48a8b711fce02d42ee82670c6617342598bdb00ea01bc029805521da30660d4842d09fa23e465e8c7e96e32834414891d0f8b15ec71687c4941b28340d889110c3224843228a0d124a18040d889110d62223c53286190bb624825b7c2a5068a09c2506c925036224445b7892d16e20f541e48a0d1bfd2dc648e857b16e234ea5b7c92501b224340d889110bba01d4039807100de00dc01c8b6f085e173432092f3062649c43a9850305760e9a5b7c0d9121a2dbc97989291832316a5b7c1b112220f541dd80350072375c2b64a0d924a245406c890d123a01c40378c350d5a140c44382bb01362df45e780fa904f182c619423b8116091a06cc0d9115a2c846c888270d0603644568b210476340c5c181b1122220a467b8c6916de314448a89051242283427e88f909661f1465e4a0d8362244403a806f141a10b2413cc4b124a2dbc63481b1122233dc48a882901b222b4590823b170632ec03a806f19c2316c216892909fa209a628cb6f12422f6c30388fc96df31a406c88ad164208ec65d81b112221a6c5b78c5b20da24a4413c82711f1312e42d80d896e317742e88199257108ee0d889110c02188c358892481b3327449281b11222036449486ad1112223c56987bf18b6180431392d881b308ec3418689193a249465980d9122a12cc3568889111e2b4c5028b71077632b4265852f0116318c2e5925096e324742ee85cd0ba2066447e8c750406) (ReplayFast.packedGroup 6 0x2eea7ecc0351fb1001601a8004800f00d40034e67806a399a72cc0351cb1426e01a909a978b00d45e24bbd806a2ef25e4c03517912b8e01a8ae2948700d45214a8d806a2a3252cc03514b100a601a8028805700d40154a0b806a282a023c035008d467e17482e302d6467a921c4b3247b2fbc3564a358c1628d277fc6e50ea60cfc77f82e2a4770fac2fc5233806a28340028007003617e2917c0350ab21554023522d896e15c45f9522b815204fc0a091010d2a137a914c295141148765f78a08a4231b8437189cea3bb16d444251b983da092a8d4c035000e2212721c0350b22164c72151978e8e2a1c13c518d806a399c3205187806a066486e85d108ce483a8baca931f21457e34286871f5d45666968a6704a9449e42d88c8a21700d490850fb83d643e60a38322a1eb07bc0f6824ca193004c47250c78b6e214a85ec0350c3a10a421284fd005142ee01a84bf008e290c21e8522a14b00d40038852976700d435182750bf62ecc2fb50a193f6269453789830d5a09ec150829f052a1aa44a0895913ee183c10b81991366091412484f905da022c4df89d10dae18d463c50999d2619ca833c13b1935415e4c189fb1309412619689a9194e266281ec6890d2617ec74f901383f6069a805c5550a553ff619687249b7719fc2bd8dba9fe73fcc4f186d9139d3fce36a86dd13991e6601a8005000e211a3c8c0bf012a1e443cc4fdf828a091a7e8ca1522d228ea7d7c03507aa403c2e685d1161611a40f680469f3f1a6c8dc4f9d94ca22bc42f88370c9615ec9228bf29c4b1a647124f918c1a177a7b8c3e11c263a366f584f49c6b17542178027033938b6110887e9c0f00240644e058cb21d3a64dc16919353256293845b192937c60b98df09bff14ec7174df78c3217da6fac6db0e4137c60b58aea9baf044c1744dd18db62d226e3c5451c41368614789609b3b19b42d34d9188a604bc6c0c77d10060efa6bdc6d51eee210a6bbc8891ad31b7c6af4d5d8a1e142c0ac81089a9b45d435546af973e1aba69ec0c100ad34ee36a8d3d1c5d34c636a8e2f17222e22697ce330b5533e60d285f699ef357c455872699e7151465b4ceb8c8e25d2673c53b196d3386158827099bb3ddc68b4cd99bd6176a666c6d7196d32fe2598968996f44c437a4cb584fa0a444a54cb38a5a148c09d811c993b01042b64c9b80fe047264cc035000a428232ec96f0cba2742641c64512dd31fe78b89bd0a76271a639c45b088131a622b852d0a4604ec230856c88af120422b84aa98b705d472a4c518dbe359a625c18319d6300a622c19f04e130d604882931781064e0c88193027a009c0804c2589662bba611c171150d307e0fe865e983309f405d80910306295462f80da98130d4c4cc4bf9806a001c002889497bb07d40f04bdba3962f625d9c16f14152d061dd842a956f009c0f14a8783f6283601a8fde925b3c5c37a4929820e0baa492c723130519764a092d51349196e14392808bfb00d409b80468bf317f42fc45678cb6018432e45638ac6010c2b349218daa404a48ec06d213124567c18f7092231b5c673490d8c16465a484c28521e9241636d8f9c91fb18246bd48f9850232d2472c069207923061508da0908b18546e348438ca23832414c06d218d1dae34d88e48bbb1b9490e440b855a461a120c699081508a62da8f90836310ac241842e81b300d4002800711dd01d601a8005000e2272038cbb300a901be01a865714b201442fd406580fe442a02ac035000a001c475405392b6068c4ec4051806a2d0201bc9c31ff2278a01ac03706ca03640d88911006a180431186270c32249447e8f631242080c5048039a2b2223a01ac03700aa014c02880d92056019401a82950526249448688f8806b00e40d88911006a249467b891500aa014c02880d92056019448688f90f9a309a01cc91d007224a401a8925158e320c421891d006e00e44948035124a0154029805101b240ac0d8891119ee2454032890d11f2024434e88290d921c4c15a82ed11fa08a41018b3100dd00d60328039125200dc02a805300a2036481581b1122224742ee8035122a49bc1ed8bad110e2b1c5be8c8318ea4bbc484892d043a1a8434b4035806e0154029805101b240ac01a9049045500d601a8039125200dc48486e505da1a9c03283650d421ab43ae8c450e2618cc5ed403580ca242410e85dd007224a4372869705da00d46b48cbe80df1fd446f4065806e0154029805101b240ac482827d00e22494356888915a61dac48a806f077632b402a805300a20364815803704fa247435688871466470c2598889166222446ca8b7d00ca08ac7e991e506d6398c50a406f80aa014c02880d92056241401b827d00e2249448e86ad110e28cc0d889110ed624548e184b316fa2c842ee807500de01942e684290c660f6c12084ed1fa621123b5c03700aa014c02880d92056241413e8071124a1ab44438b7d11122cc401c8929036224441ea926f24e20f6c9778cf280e301c4482426781b61eac4164071923a00dc01c892900aa014c02880d9205606c44888cf7122a09f403888f90122060c613876b0fa901c603888ad10de24740d8891119ee036427e92ab059623f413389211552210e3a88c9a80e30154029805101b240ac0d8891119ee2454414803704fa01c403787d11a0e1c8c1178c2705da)) (q (ReplayFast.packedGroup 6 0x104ca21540780be501aa21c3a907dd510627d86c504ea01fc064543f8ca2276aa1ec2bf048d50ee35493cd138226d43289254a873187c34d9132a86f005c90c5435853e4292a19ca3901b150c636d8ea693df27bc4c2827d134d27be4f489eea85f267c144897c8d671acc34b542d842e2ed2a15c5910a4650a625f84c100b5509e8dd8714a84b1b6c4cd53fb80f24feaa11c6d7133150862598ae8a77327044ef84b32771507e25f84c100b1507602e941b80c2166aa0cc98f131626644c98963282f4b5449a541597524f4aa09c043008a0c8aa08c8ad1642500aa07c9b713b62514a058986a81b27644da89851286502e05d8f70a7e74fcc4ef9409936e297c4ed540782e605ac4458524a80b4afc3554ead9d5a210a9fec6d727f944964cb898f224a24d2a01cf610d5550064af89e112ea0a644af89dd13c228d44c453ff9d864ff636d89e28a4b14943468528a7f704dc08e53f98c0226344cd899513264fde1f08f9d16a14fd64b7896d12ea259c7ce93ea9203129448053f3a7da1aa49f8c9d9136a496c4e953ef90ae396a9f6c88f14ca26347098994a7d725bc7098966a23f447c35453e98202040c09e80b097e32fc49dc53e793be25744c389db27cb191448653058d420d1498253e3a7ba4ef29f0d2d927bf0a9412253dd8966263a9edc6e70b2214a29ecc2bb22014f5e56393d58db64f4e42193c30e414f467b186b0a79f27844f189c5276e275a9e6c6a913b14f2e5638df4a793018402f8245049602bc86582a906c14f069e089b6a78f0b0412253c593c615ec4ea53c38af627427d1c9dd134a27444ac894118ea3e8c94353c193c627544ed8f9d1c254efe4dc91d313b94ef69de89e313be27545b886a8a77b4ee43548889110e2b4c56393bb0daa38dc5a48a84a777275c45f89c4a77327049d689d2a76f15146ea53b58af6274a9d9cba90e414ec638a870f06061d729d7c24504960afc05753ad8a8a24429d5c6eb0a524ea616c8714a74f25bc4b88a5f12cd4e964bd89831cb626029d1c96d12e625c44b4896727431514643539f8fb622243548985037a250a9ceca1f0dea267c2a289a2968f1a7c5a3539b843240d29ccc44d0aa1375e8858dd6a72f05a403f80cea72b276c29d89c8864b010c0228324a7271b949c8c22105d5295e2608a56a71f066415c824c870308641c0538d89724474445852aa717138c0458c80a713011c96c8370a70f14d44bf53858d2e086c00d53838d2609229bec5b326f94e061dd8dc4a6ff183c14f820321bd4df62ff85f50c36069a9bdc195049941ee0c0818320f54de63a5874f0dc21d7a86fd0df18d94dde2d985fea6eb16cc30d85f69f770a7c7dd53738b66498a9b8c0c305a94dbe10f8238a6db16cc30c8fae9fd322244478af3140a3cf47f4536b82da35aa9b4c9451d9627529b3c61112ad4d961aa8798a6c7006413c5361869e0d541ab8798a6bf0bbc1bd45a38b460dec9aec2ef20c14d6e37482eaa6b30bc46a78bd8a6af2abc9aac71326a70c5c51853518c5e142a9a7c18f07494d3601581d8a697067c13c534986aa0d5c003534789c22c2c0565345833e09ba9a1c4e301ce13729a0c62107d2288299fc2b326754cf63708696a477195c91d533b86ae0314137533985e20dda99bc2b3005a03f299aca870bf5281e2d98a06a6670ce4172533197664a4a997ca1113714cb60028007110540060be9000a65704bc51e53298686014410b82a50682326413a4a118c2a2842993c217054e393a992c00500354c8e10b82a706d900e63088038a64314d4460531f8c22256298ec67106f54c6e3af8748963f184458f9286a6330514057421183c2077c0f28210a62f085c1538c44a62b16dc00b531395e63b9a988c2a3003e1ac459780dc8073080c01c86b094230a8c508530f83ca083a986c1a506aa381434585f6a61706941aa8270a613195c32c8c98a60b1d7c3a253018336483c2e94b1f963e1ac297dc02d09fe040297bc9dd12be37144ba52f5869e1ba43a752ef933e263c4be89bf22ae254a976c21b11054bae0f9820e8e0b1c143ab92eb07460e7c1648a1705cd4bae234870503d24ba65458046a5cb0b1c1cf83a1041a0504023509da2d2427296ec2af1611469e1a4874691fb194447e4d218966469c3544371814a091a1b6c1a30d4609d21b3c57b0daa15141b686f906ce1ab44438891158e36546908b4886cf15ec1b383711b462d221b6c5450daa15ec44f889911462c845638d950d5a2d241b685aaa5b30c44187804696370bc436a87f7113e22b41bb8e3917b22c6c096902ea3830a840c191c0a59f12fc26088eea5970adc15a8028a58b18a427b82b50d994b0e1538217241d4afe95f8937051224ca95fc2a1051e25e295dc6df1321477e00c91dea5731c44387855f1dc54aae3728696a5471844870529b8d36187401f529998824182943c20321053e662fb8f990bf54a062ff85f70c320fba938c6590e8d49be174816b023d0c0618082ff008d498e30c8070a4c31c5492cc30d0616011a928c7130e1e0c345184b2b8c4e2caa923c4331479491619c8270a403274c29889ca806b00d49005209806a4822907c035241d484e01a9212a40f00d49034001806a0002771c0351dc528c601a8a30973700d45cd4b03806a2c0a73ac0351ce93fee01a8ffa9cef00d473b4bbb806a) (q (ReplayFast.packedGroup 6 0x3b8c64d8963224b03f489254998aba1b9c232852f07760d5c1a283550d420644a4a86950982526405880af1dc60aa4122549986520984a4c549b8d5e32b2a4cc4b1132e37544de89531276267c58fc2a1163d524e23290692925525e154944ca92b4f2ca038696a92714bc1dd9491a7725236354888915a632b44c7548b9ec63a644d354418d2e0164566808101fa0b32a03c21f00b54706354888915e61be44ea89a9238225129e5d3b711160014588852ca76f017c0b593ab911614b2866cee317d52c4609d816b023923f6885824a917700148d48007276d0d6e2e4940706b61baca2088bb0e1e1c5416c830b061a0b5c181938d008e11641e983cd16724eac2958019002e15bc39c868706c209d436088fc91770d6c37585bb0652180445d83cf09724e34a41811b05be225434b86d70e822c4430b946e9623220c2b793b3110922ee2e4835b28821baca0385bb06520eec3008b110c2e1894311802d28da2ce486693fd11760d84653946f097e520c295856f1d5e0b7c453947927a64f2c9e08697115a209435d86b91a060404a3388bf28c151be4418ead11dd4f26682884291774ff445d86eb043a0ce434e8697097e50a4967889d112a220c42980170ca218d454c8d992055433659c86eb067e50ac03a8bf901b2429451c8d018406191431a90cc962317241ad94410dd6501c19483bb0c0234049fe946f0672522c2b7948f289e523425f800707920f3429582d902260b7c9e4804703e208349dc93a11622500aa46c8852766220aa45d3fd0dd6295ca418687097e50a4442888300361aa44438ac70e3e210c321937d01b1520e3758a57289e148aa37c6010b923404a03946f06c1340619f8d00a8831bac03081f5283e222c59c852b00b20b6408983cd288151be30085c91a0251bc9fe940706520d2ca41948b0c32189c1e4948d291f00142458b38a91b221444188ef1ec6234aa45c5bb043a15bc37583bb0c0223f425f86970d46515c3548889110e2b4c9e593bb13c5520e2dd821d069618042e48d0128de15bc37594070776520c47e83d32426098ca44d3ad0d2d23f62dd946d1672221402d88fd0d4651c2a41c21d0dd612fc1e6869704c6484a59cc6eb09822ce247ec8830016220447e88eea8df1baca0383290776295ca2785230a4a12c43438695097e507ca1482d9113a22544418019110a002c3f8801706c21aa413a911f164209ec0458b1b049640aa680d40707760d4468085911c86001c0028bf9276f434400584b3276d34061a783510dd6501c19483bb14ae513ca1585230a4a01d48f98007235212c434a82d900161aa4443911f1466022c12591e520550d6e1ad8d010dc61c3c1c187149a033404a3783d52906521e30b93f8a90b2784a2486aaa9073404a2854819372297c4ee5451865218044cb899b28461aa43239450a8ff4b64693c21b1a4d51f61c181f0a8f730cc4ed547993c627144dc89dd249a275aa3bd42328eb4f744ca8ae912994f8e4e093e313bd4e869d089e291fb12cc47e53a1938a27844dc93a113ad51ce4478a652437486c4ca546f9a0251bca2ec61728b951be68083290776508c30089970d5251bc4cc54718cc20152a37c889110e2b4c56393bb1692264aa36c45907560f62a35c9e313b6277c4b989450536234aa34c64b132951464438ac70e3e266a680c35b0c021b9c68084b907aa0f5c9c694510d3e1a649f95451a80e4fec1ad8347068a1b9c2e485bb28a21a5c2c88743010a015411192d9049a4e3c15e862a9a030d1c1a286e7284616ec1dd860126ca340434f86990e82148c22c83ab07b2189c9dc93e70d5222244478ad314ca519c45f898ea8cf28e44e85365897e13044234d018dce501c1dd94510b22001c0028bf921a2002c2a284b306bf3404656435b86b6501c9b2941b06bd51060f88046918b26e44ee83e1096623129f1c9b513a649344ec435ba80e4d941af80611116507c0fa81f906b6172429185250d1e1a0c37193fb27c6137c1e783d507ae510402c807f022209d402381f1063e0aa4282545793c226d44ec945390860f846828b50a6cb16ec3739365079e12e49c694530e821a5c0428846a8a71b9ca2b86a128a14d9637394070b9216ec1dd94530e7216443a187410e1e222c02894450bfe4d943128623275a1a5c295808527f63ba4021813920d24d24111824d05864f744c58977131a26544a68909126951864be89ad137e502c49d53ad896212fc260889500164eb44465365a8a61d042dd8743280e164402894450bfe222c37387390e1e15bc1dd860128c21a5c295808527f63ba409c946726ca088aa33c5bb0b920eec3008dfb06b201641e4824d277218ac13d82bf0d62503c4478887140a2df49d29465a7ba32f449a5463933a384c4d25461896212fc260945f912a002c44693b711094f8e34194530b760ca41af806103fa07e4a2285ff27c6517631193f8a7c70eec30093e284c303f41308104a8b725bc4b3896d249a25a2a2cc8431349514e373945328ae12fc260941f00ae0d62a2bc5270a4605ac445945580c20d62a29c6e70b9216ec1ab86a128a21a5425f84c10032005400b944f04ea14949fd811d008604e409a83d920d2092c20e862701fa0b52a28c6970a4e148c042944f91160eac02d544d842e0922a25c6a9132d51264c4828312e9511e9fd84dea88b) (ReplayFast.packedGroup 6 0x222aa63c0bb130d53164c5832d12ed4dc613c827126e2005aa61c523297214aaa60c9db17e626daa5fc6950d0e09e413882a923d1298653086a8a97b005c13954bb8dc64e3483794b982da4feaa45cac7194150564f489ef12c129864478a65186626521adc89f05af340c90d426d800a047212dc60106b6119412d86eb04da0b5c25f83ab075e47b42e483c9079e185ca4e8a61282a0104a458361113615b2a45c33b2972442c18587dca82b12fc375852f0652290c02393fd022614b4a3c856f0e4222b44558d0315e61d9ca3d53b79a1e26726c3c2bd048d298625f86eb282a1a649db42d786b61194136825b0dd60ca430085bb0b92185c3129069097248bc8f682d7293a522c1b082ff2976298425c86eb0c020ca430b949d297648bc1b082ff0c4612bc1f88d870ace1254465946ea9770884a37548b84b61bac136835b08ca16ec2e4862520d212e491782d72915527610e8b118d3a1a5a16bc351067e1a6410982d70d2d09b612d86eb06b6119413684bf07560ea48f685c907922c44521830b1ff652e400384af293a505439b8494962309b41e783c904b61bac25f91ed07560d6c2328601162152e60fa81f0962312fc375852f065215b4089852d0ade50549fe8b10a96f087417454b58a5a52ce09d856ca9372ea438f541586a2164400353b78a5a0b7c34b5235843a48d28e0d49b138909b61ad852f06521804136855723824edc1ea861b27fa38a4a0a946aa76f0d6c13685572382136c12d84650a5e0ca430093b7067217241ea88fd27fa51aca5989b513a6277c32386351e4952cea018887158e2902a35c9b913c2321c4f153b7a3820d6c13684b904b61194a3586eb276e522e030805d0b36232c02c546b89721bac10e85bb07aa1a5c351862aa76f0d848f6c173276d47061ad826d0aae136c12d84650a5e0ca41a7833f0b920f5447e91c10c36180471491ed0d5138a64da89d91c52277a9d2cd571c2547b64478887140a299451994a527d64e944f78252a383096c1a7835b233a09b41a983d5005a0cfc2ac819109b611942e488fd059e0414a4585570a5e0ca430091c1134e25c44ef91ed273d470612d834f06521804a01888714664704a20c973130e06f44a251c18c02096c1a79403110e28cc4448af3067e0d6c29783290dae47041769441044238b45ec889ca8830d3c375832905d2046c44b8a5510d123f610c88fc84db0d6c8ce825b0c022edc2dd85c908421864313944104d94ef6a4389de84db1bac23283bb28d609b425886950a361bac19493bd14860c2c1745491a56a002a136c6eb04da5244521830b1ff61d741c682d729631a9434b5491865252b429793fd29224f9aa56c9e11d5a2762a48cc11280551ae23282192796484c2b6800107121d72136c6eb0652087419c86970eba098c136921328d6290c1858ffaa8d74ff42b693b9028a3d8c9e88101111251ac7d18ad311a64eeaa20c35b176e189c30c85c904b61804a20548792b627644d389710dae18d4a28c6451b310b5e16b81f0a88b442c174544186a20cfc109834f07765104521830b03e1510629793e70e9a4ee28a4c99312ee266c4b1898d132a24d42bd9148a33b13548ce4b33894a2cca0ebc0fd03ae03fa1c2c28d14690df63508dfa84b7096c1e4837d290e0e125dec7571779446e4eb89c512ea26ac625894696232c444f089b513a6446c3904b118d52221c5638721137234ac4eb438584b60f3ca55835a86fb096c1e783c907520024588817306b61454288856f0b9216ec232852f07761ce43a187410b221a5c9a48051044617fc00094230ada05140a3824d06fa0b0ca30940f195a32ec44f8c0e86fb1804a48425ba95a0f5412d948704b60d6ca2894ac84b70d6ca56922f0aae135426d855907aa2c440b985150a2217242dd852f0e721d0c3a08591288a01442ff94b10c4a1b2c016825b06fa0e140f8425b8d2e096c0b9910928820d62a58d4230c02265c3548889111e2bcc53294af981e5292a56c35b0b9216ec232852f077618048349498a93b52743ae4d158966270a45dc05911752c461ad852f0776345400484bf07560f3c588852d0dc626644c784b3122152ae29783bb0c025262a49c24b048a0aa4057438b87164b6405782bb04894f2e0a28147049534561ad852f1a2a155c9e5945107aa185c4cc8993132a2634a568766a8fb0a9ca2654518aae51429e5c35b1a2a156425c85bb0dce4edca4993cb0d321a5c700852d1116123403087450eaa0d629e5d3cb06b648bc2ab84db07aa12e42e4852f0c0218aca3e899729561aa2a56ce931cb552ae10694231112223c5798a65294a1be4a54c2ed03e1529e05d8934a94b26dc70989daa9474b649c7547d8dce4edca11832906b2528c0fa868903e20bb418f8249057e47044cb53cb89721b9c9db835b245e155c2e4869f0c2e528c1a393cb168e0e34a3e54a38ebe0d64a4ac1fd0e89524e37383550d42525268ac5c90b760d6c3008bb7233a108430c86271a2a524aa4ec38d03e15266a468996a9275094a3a53e1842e4f829d5cc110d51345623290690a5e0eec373949314861574a4c949f293a022c9d594a3138227642668d1514714eae9db835927f601849d5549d877652744cb94a3896227f46ea94a1911e37244df549f8dce1d4c5de549da76e06441ac806103ea222c0f8852d05da)))) (q (q (ReplayFast.packedGroup 6 0x172410c83d900864ebc17683bb0c024f8c3548889111e2bcc40b8f271bb1075e0eb8984aa8b086437583d32a75550e10c86eb08b254ee88582e298231a3c6085513834a09c2a76d4cd24310b5e16b871c9a1334248f241d583aa188c30b822d27f1231646289c4a9bf176c4b754af8972530c9c6888b28eb017c9fd540b8c02266c32382d72a114676a8980c89f1b15bc7a447d38c4a185ca3a422d83aa1f4c30b822c8fa71b9c0ea87511cee1c3c3888465148607ac2dd9068845b0754a6f84b904b61a6437385bb0c461a5c116875526061d242b787d31f1a3d264c6940b13291f4e3aa86e7233a1b143e98c111e9214aa116c1d50c460eec300822d0a5e26344c9899507c21294203881310222bcc54994ae91e3084c0f8422d8dce075434c94df097216ec312869704b654ec31183bb0c0208b436287d3182214ac08888f0a81724d4a058976845b12e426f808b131a25344cc8993132a258c4c583e1094a0bc411647d38d7e53b2116c2910fa608b2a9dcacd108d537e30083bb03aa188c56ac98d1332264c4ca8ad5131d53264df948da9be276a75fc24b048a0b0c0574c118d2a14ac81f8e0083ab075460883bb0c02265c2ab948c9823265c75f81d50a5e18044cc86a91d86304275fc99704b607548ce953b0c322edc30084b909b6186c29786a9111e224440b8d951d7e321c4c64ebf8d3e1b9c01683bb12ba27544db8d0f094a15bc7ee85b10e9e38144a281750cae53245fc8ebf01f955064cd896322c6262aa9dd53b132d54fe4ed8b75136d54f64b18bd9131554ee0ea94ab07aa180429786a92a7322244478af314ca52ba6ecc9db13aa37644db5537a7e6258aa57d423295d54d6300948d132d54ce10d8884a91b14bca464d5b9ab62092a98c0c5193154be95a89c2aa5725344ca890d12ed546ea0f94290cbd075630081d52a361b8c38787152a56186c3ae8313132e50944cd894d1326258c323952d853215ec7e2552b932e07543009472a6df1a8c9b78696aa5304b41bd543ba87622244438ad3158e1c7432889db137e22fc4e85527941a32641374abb95763f72a92c56f1a394f964f089dd12be4f944c442d785ae22b2a91c6471f8929863008a60aa431304a7c551baa3607543008999133618d4323898d1e4a264aa8fcaa710e9547631a8998aa1f543c9dc551b877618041ea898f1332265c95a8545132554664cb9473a8e61aa2a8bc99929ba264a9e7d511279d4fb69f686a8aa2705c4a89550faa1e1aa2a8ad3b513c1543e4438ac72a1e266aa40d48113c1544e0b48524aa2312cc4e2550f8c8e5422a86d4690e39542e6189466aa1326646188992aa0f08240f85505802e00648a555038af6264aa78c975052a26aaa68c217054e09129a6c1391c0127f61568005033e102c10580c32699000e34a8687297a000ca7c4529853e2532210ca8704dd07562dd86e703aa527c38787150a525344a7895010272380434b87310a461164771869f084227f2892c98d14be26524fec99727da27f2210c41d08420f5489255018dce149c295859111154496176896302724fec9cb8191224953c637386a10d2e087ca2791bb0a55538e4e88d7996ea26c2294c6e703aa1c3c38a949f0b9216ec12d83bb0c0212c4343869509721304a6891bb0a5215bc39a88eb1af20f643158e5f29c653c44da91af13b153c64fe888716fa53c488f808b1b725192a7fccbd128135e6300841d0842189c1e98ee3132e4f444438b7d1af2033c16793e928c953f6574892e9af312c46bc94f98d2a1a1c9b145298dce1d3ca648528a9ef26f44b68b01127d0756a6881d4a4ff269493f895895ab12941f088bf15aa101aa68c59300be1b9c44585230982015a9f9c2f11315075e4bd8a5f130507560eb83d509721b9c12d8601271a4fec26f81d50d3e4fca7a4c1391e9107569fd86e70b761a5ca688e01010a010409c81350a0a53dca7c939729fa18ac16280fb03aa0e72a7ec61b11d6463ca7dc735074553e66fd82af11e153de2c886e70ebe1d1ca7385910cb21e62a7ac2cf01f553be4bd8bf31305075e12d81d709820eec300832529dd53ce51c89bea9e326fc5f989aca9df130434386e70e9e5324294811d00860f6430c941f2856197aa74ccc91fcd46d65288fe697e3050c8da48bb9f06246a0ebc6e704b60eec30081d70d1253442c8888b0a560214192c591117622520ebc25b03ae0eec300942329d21b9c2e485bb0d2e1a84192862727ce4f745f854dd8a8a263a192c6e728da0f6431585230a56530c02185910e6253741368325041653ae1cf83a3058a285a0ebd4e90dce1d7ca7685230a5616440eb8689010a1d1ca73c0590cbd075e1dd93b90c021aa44448af30dce17242dd86970d4253ac0eb841d0842189ca7354ed911653242c8874aa9cf148c29594c30ade4e5c12582cf0202539a0ebc3bb27721804a3683d909fe18ac291852b2986010c2b791091936075ca7354eba8460bb4a0983d90c4e3c849f354e98dce16ec30c869f28da0f6434b852b00863802a73c6a9110e2df4a3254e5a23e04c46ea54e3854e52f2536ca6d0d555196a328976a9c3176c4ca54df8a8a2742a6ec2b90491536e141829b12655366a0a86aaa9af087c02b54d58cb206842ff54d380fe005aa68c74f2992148aa67c1950489533603b8016a997082c1cf54c9891a) (ReplayFast.packedGroup 6 0x54ba938c0fd05a51f4e8978942864b0f3c0e385170a2a1444297825b077618040ea841d21d20c942ab956b0442002c95a8884864b119428b90e90a2a14442b783bb0c021f4c1ec956b0c320884a1d805706491f4e28b85150a5e0bac1108885112a0f54359cc871101071ea2f8009097e0eac1d781c70d6649c41e785230da6520c3e946b38dc61c54387852b207e1acc16e91baa4e3517c0e392712835516e34c87550746463c3a3541b87760f241e786010c2e2b529fcc61707924fe2867c69d219d4f3e2498660a4e3517c1d584bf0dd614ac089903f0ade071c12d927122124f3c2c88007079e506aa25c2190d2d506e34c83af077618042e483c90c2e18941e6956b293a00b4023821905ba2dac0f8945b03ee3d0435f86c12472518436b8635096644c49ce5271a8be0eac25f86eb0a56044c81f93cf0b2249c400353cfa8be0eac25f86eb207e071c9e7941b289553564c0854512f9512e375856f097e001c2499427a84e087434e956aa84f0ebc1d49439284e188ca3c5427a7fa2fd445688b11b2a180468194671d563e844df948d1a1d4f3e1e7945ea74308648cd52718b920f34774c3012a0e011a0e3d45f038e0eac25f85230dce1b8ca4183bb079e1804a874d1b85aa09ca0e3d45f075612fc00493a1038e1b8c295903f284d071e9d081c70dce346a0e3d3a128be0eac25f825b0c0240fc9e78591000e071c3af8a7b07760f241e78ad494f71a7c93841c7897e0eac81f8591000e00242958ee9026a46ec2b781c7075e0ea400483bb0c020f241e7862b27721aa4444888715e628cc5be8a7a838f071c10594fa94f71a7c32c85ff2ad607cc0d28223073a0aec13d8a7b1386261c28f894494f71d9c77a8545096629ea77acef512f94f3e9d08d1aa06f1a8c81b4d1b8ade18044cd8d1b2895071e105839d038e07fa9d0d45f075612fc375852b02264e841e69560a743517c1d586eb097e14ac089903f274216449e78006a9531a7ca6a53cf875e0ea41dd85c907920f3c1e68047279e2a4434f865905ba4ddc0f981f0a79f18049dc86a911122bccaa7862b16d619fc10394a91e414e86a2f93a1279d53ae3ac94eaa7431bac1d784bf04b618041e483cf0c360f3491a93ad274215bcabc89df138218d43238d3b0a8a274aabcc56f1a36500a9e7d45f077618041e483cf279d55de4c2832d134d55d628f8936aae712cc5f949f593ea55c6144828d129d55be0d3955caad31944aa155238d321d22a2fd45f03aa520ca9181d50dd63f6c59c95690e1e1d44763556d9f3a2dd2ab4c1d52a46107412d9568aad716ec34b55699fb62ce4ab4859110fe44ee44a86350dae016430086170c4a23bc32f88530c8a3d046cc913aaad34ff47ed856f1672220c30086171d4e23baaa5cc2b112d50ee442887f11de220c44a95650c96552a9e7c56f27fa50ec9e755638dd6148c29384590226011aaaad3fd282a1aac444888f110e2bcc5328ac72aaa191c38f85db2a8555569fe89dd12ea278caaa85daaa470754a2f94831fb62ce4442825b083a21fcab2952311de15bc300956311061914ab3c6db1f89559600b801904f60a0c1378896aac7517c0ea94832a461bac1dd86012a02164c08d8113110a23bc52f888107aa0f4c1929561aac6011a775cd170c8e3baaaaec48f092617faa91d45f03aa1bac20e85bb0c361864aae938d07ae046c08980472ac2548cab1c30b0e29548e37595232905558608d86eb246a1a7c54882dd0e2a221444088eb10a622544468f610c8618d425292a2aabb186430d81d50dd6517c2dd841d07761804a368b390a5640fc291955d27621baca91c56f2a45557e3449558aa474ff491a8601110622147b09522aabb1bac54882dd0e2a0c927d1cfa313b9517ea2f86170c460eec300955c9f47550c7d1490993ba257c4dc8989135624244a3555d89822204967888d0c8a2cca6eccae912bd2dae6ec8b6b2949556e26084b11102225496783e10dae359aaacc05900b6015ca3855578c8e278aaaac6472aa226aaaa1c9a5065a260aa2fc4c1097212c41dd86012a865554a2f42678176099aaaac4b9083a130430c83d9008602c430d86950d0e12c40ea86eb04b60eec300871506062214005887f0032005c9b8911f059e024497d8868aaa71b5c4d2955185e23c82aa7d3e30d52223c40b8dd92a9e26fc52f89acaa9f1aa44448ad31baa22fca468a5f1361550eaa184c12a932214aa3c88114be4b3aaa1c4b903aa1bac1e992610c02130425883bb28bd522610c82fd27b12cee1eb88fc883b107412d81d50dd62cea9d6c2192a752cee10c83d72a7510760ea82190dd6096c20e84652a7510760ea86eb04322cec20e85bb25fe0eec27f86b929113f264408a5f11dd2cee0ea825b2a862ce437592ff043216ec2e493ad0c2e18943119069194e010c75f82ed2a8e1d6c59d8fc8aa8f1bac97f821907761a64a445049937e52344884fc98c02551432393fd2a92551c7069049065a3c847e4889f2a9b340c51c55499306261c51c8d571e4155169fe89e313ba257c4d586350c8a3a5e1018e96a75b075412d86eb25fe55141dd82192a8616ec59c95491d8e1bac1dd93ad0a45552e36a8fc4aa934eb45485285930a269c1969456a197086417e90cb2509551e45688ab1a062bcc79094a4aa8b075412d954316721bac97f95450c56)) (q (ReplayFast.packedGroup 6 0x384c4da47d3a7fa15bc5fb41cda876189c0e386010fa61a5411085d3032e073497488851cfe4f8a974c6952932149c296845b25d1526610e82dd29d65552a10c4bf27c7149c2918113087a011a73fd22f27c51f4e3e989d913be191c9fe860105c60bb473f8f208fa750ec31393fd0c0252aca1082eb05c6046c08982ed0fa6011ca5984bf29325022a59c87f2a0a552aa4cc43d293152aea1d81c7032e174aa4cc5230a5e52465f086f8a877191c300941128761a4ca43cb5d28b347742da86930d0a08b4477801910a609e448691f0a8771804a0881c72876046412d85d2a823191c9fe9411283550eea108601038e18aca1d819ca88b12e491784e31d1e1372a1dc64727fa159c02281e503d6509c4ef948728360b5c171811b0d2a08744428a1b177706ac5dd5427a8220b8c34a8221043a06aca0181ff111e299450d8c3301b1286e50d805aa843071c2e9541b865252b2a08c32910861c7c19c941084b7096c0ce538985764e228d4c00523514f3634a82eaa66f221c563888f14ca38dca9f520d843a4832929c32905cd470675389d8a36b137427180a90a0945d610c84b92277046c7748a56a24708845ae50ef83d648ba866c43f00b541a621f80069faf046c1724c9d808a3272421cf6327a2221c5908ac710853ba6296845b288935f67eb82e2947f477434b8a35897e2212421d4590e3e400c421891f1636276a484c9db12ba277c4d48987053e28d2478c9d9134e25c44c28d7d10851f4e0f583268733225c4778885070a214a12dc1eb05cd08b62da801683ab2d444ec41c786b6185c1cc822d04b61b9c1ad869f0e9207543a981c70e16290c70285c90c3623c2331c4bf000e04642964399838e07542ab94ab04b6071c0ea8a430a360c2c2ab855d0dc60d6c11684650a5e0eec30085bb0b92186430d8ffb246a51b41ec875d0a5a002486580b103e20e649cb92fb0cc62704a8a89850fa625c2331d4031ec24704444888715a62b1c63a94f68827024c47241d5838e104c37581d50a5e0eec30083cf2931104e11681c704b6506c25c83cf03aa44ec0e3941b06b618641e781d5097208b4297852d02360fc644a86b311090eae4d382f112e10d6e116825b12120d6c3718a3f038e0d6c1f8841303aa0f2411684bf121215741d586e30a5a326c23286630c4a002408e805d0426058452185c90b76096c1dd81f105da3b8c05893f51dd24334952827b056e263c87789349dd300b435c869d01fa45221adc41303aa0eac25f83f1045a071c232835b0dce52d21adc1c7082614bc300942513320d6c6074ac1805a53d2484c413038e0fc4a5544138b9216ec1f8822d038e119412d86eb0826242431190692a4651b425f87512969242612d81c70a361bac116841d0a3a242228dc6eb0d2a146c175490988262b041e489090dd608b412d852d02363ba4344874f00b6539a774c1c714860c2c375825b05c52b0648481c714860c2c20986eb0b9208b412d86011dd21a243a781f10c8608045604ee986160b8a560cee9136627449e684a515813ba669189b513a63b1e25292529d5726f425289ac92130fc4a0d44138dd617242dd83f1045a071c2328601082618943119069005a51b425f949d0a5a04ec08c80472966198c18581911ff61afc36092391f46146436d838f08351466a888908871f3aac2bd838e883726f4a10895688271bac2e483f1045a071c232852f04b63b1c521855d06163fec3ae8ee922ea104c20d85670a320f241dd86011196448a8bac6eb28da0f6425784bf0752159c29684950232001a763c6eb038e119412d8ec725d1146624a85192277147420e512380ae52448d44ec787e2071c2328c9c9d5f277c4f189a913b6261ca0a9122977707fc0034b338fa244321f8c22d07e21b9c12d8bbb0d321d3c32184b90776180431183cf2ad60754110888111de2ccc44643f19776071c25c822d08ca096c3008623079e12bc0ea86eb083a046c28e811900b2159c1f88495265a036486886472ada2202746c3e11c5345d44434bbb838e155c29783bb0c020f54714874d16d5144618082e2883b14b41758221289d0c96545856c85af0c04173422d864a071c28a85110ade1194297825b07760b5c34c85910b261074521855d0aae198c3a8910900021c443a3830b0c862a1c1168009075e50ec05890cd0c4618047468bbb016a09bc36293371d5e26c44ce89ad12ce451c49c4eaf96ea216442f8ad31b2a343ca7b4e8d9f4227444df8d0f16ca32b25ddce8d135a2eec4df4e8da36a32b25ddcb7507c23a3256ac98d1326263c67e8994883b071c232825b064a10742b685150776180430b862315162b5220ec2d7038e164412d83250d321454288956b079e075420e8221227638b2331c75717750b5e0e386630aae0c942b786010c2e188c46286471d5e509416b4eaf838e198c2ab83250c2e15bc311860114863b1c4628625005a00242ae85170a2a096c18582eb116a087444d8ffb01623abc35f86c1020250c47d153f993aa343c4db4ec7838e145c28a825b1d8d198e19281c70a2a14442b784650c2e188c331941d29f60f64a1393f8a9f7071c28b851504b60f3c763c1d505d60884763543b8b22164c53d8006864b071ca1d83bb04b60c94a9a94619486145c28a830b05cd517e10b9492a8770c94a0dc1c70a5e0eec30093b90e9a) (q (ReplayFast.packedGroup 6 0x4ff425c85230d5215bc4438ac717ea28fa1c5d49305da55149fe86a91112221c5798ac70dee4f145fa42638432190488588fd242601041548bdf05c602bc13184b91bf507569fe86330c56520496194d108ba11a41768b3903aa293451a852283ab1dec2b78bf5115a22ac6818af30dee52920d5c003039a171c2e285b90c02075431381ab0fa62424a5641ab84320e2c320804308ba11a459c81ab21950e2e17e8219008a01042b38bdf06520e2c19e833b097251bc50d80068fa74f9432393e70d52223c4438a65158e542a0eac003039a171c2e285b90c0218ac5e381d50c8211742349481250a5204a92877b9672148c25f954683ab0864022804126020c1447e82bf17be02bc0d5c4b92961000e9fe81cd0b8a16e4300884303aa189c0d5821d0672159c320845d08d21dec4ec89e11c46000a3bdc1cd0b8a075442186010b72189c0d5821d0672159c320846908ba4ff43bd800396720ce42928523023212fc001456785fe0b8a0d5c56727fa18cc9f294110c8e06ac320845d08d21f4c291856f17ea22b46818b2128062fde51c89d88fa74f9c25886950fa62764574895a8fa7500c78888888357011417f81e917be0b8c16b86950232286c0d5942703fe46a20ead3fd039a18040ea93372902190422e84692936180429184bf2ab51dee3e9933283ab1dec0ea8a4d8ade278468b88ad1a062fda0eac56f27fa18040ea89e312e6261c32382831f8907569fe86010fa607523bdc1cd0ef6190422e84691672148c25f95488ef7210c0e686330c020bfc3bd89d913be27849fe8a4d0a5e3a9c936539d915610c4757526d93b219144da82e30d2a148c2188be38c6221946818e12949b46443b3477b90860bfc0e68bdf03d2010431593fd0b8a18cc300877b097249b4297946b0c8e2f8c4db8973130e27541418a4ca4db138c26e80ad058a03cc3ac83a697c714bc5f1477b8c021dec4ed926d136d1dee0e6884327fa18cc0ea862b019606bc1b293fd0c021aa43238889111e2bcc50286f70dea04cc2a6909f0ef54b464558eaf9e9618c2421c1cd0b8a16e430088430c4e3abc99b864100860c9c968533783de4b42757c1cd0b72171442186270c661804757533393c607560ea8974a5a3087417194810652191ca2b93370d513abe9fe92d11d5e1bdc1d594150d56223c9d38a65143e518a968c89f11322c8456394850c8e1c7ca6c8908908718cc300862b25a2191c4218641008611742348b39288a4ef49fe8f630d563f144448af3278a43843b3939d0b3e25b2421d2d1282207a40f782e3043a210a968c9e129e228fc35548438ace4ff49f288432822191c48482e70232509a933c21905d1497e10e9332921355dc4f048f1a45e2f4a421d3fd2802242442188f0a38343344db439986a60d3c1a88005073143364d6854513613f5e36b924287330ca41a8835307313f26866942a9dd3145c1754399800e0e62522c3e1136d217616f843f0a590736300885d039a189c4dc89dd24da27820e6ca4510ba16d4441811b039a4ec4521830b1ff61d7445493e4948b21745228a578c4e5202522c85d13c207340e385d3177625d44ee860112be0a64744485d8c02295c349885d23ba046ca0d82ea90bb295c32381cd0c02217431393b114860c2c3548887158e291434982e502363f2242eca570b7a16d434981cd0c024ec4521830b1ff61d7442e83870f1e046c1c482ea90bb191c774832906722174a014ee98d263f5ca2c4a57839a071c2e991c11dd207340e385d31776159c31593b1148607ac7fd8bdf0eba295c4424ee9839a071c2e98ee92383065c52193b09def1b6c92f4ee9839a071c300862b0ba62eec3238567033a07ac7fd8bdf0eba295c429888d10fe1b6ca964a57833a07ac5ef84bf1436295c19e833b000d3a9e19494569c4715bc7534da9a5a230ca5efc22124cd2eee97f819b1485295e0ce81eb03ca0b8c12d821d02322eea0e6c1cd13c218043548a3f9d0e27720eac9dd0c8a18d4495860103aa2bcc7a587671e42554477b813308921e043e58a3914ca340c447886f0d5619d414c820483ab18045ef41cda7fa18040e681d5147e15bc8e093fd0ade2fd44568b211b5128fe10c8647147e295a5c9cb930e3d28fe2de85b50d22086451f827b0f1e44ec7e4805b00ae016444e8627286928fe32386010d5628fc4438627158e3f2438f832916b928fe3558887158e1c7c194948683ab191c9fe860103aa15bc5fa88ad1a062c846d485db13b107560e681c70ba6066c10c93fd0c02388c4ef863503aa1a1c2608a3e83ab277c89d888527c644ec44282190a5e3ba428e86f50772227c1ed8d0303a9388e32393fd0c0252647115203a45e138a89dc2192275388e0cc82190c8e388c34384bf09824b3c4298017003209e448692029c470664315821916ba286c0cd86471c46149c29181130232011c21e885311de016448682e3112e08f4a934e238c0214bc35493fd1112221c5798ac717ea303c9e241cda7fa1804a1d8627039a388ca4dc56f17ea22b468187d317ed388e349864727fa526c52bc9df23ba2d7452b83290a5e388aa4dc6930c8e4ff47e48b5d29330ca4a4d4fc98b6a3f22974ca5f11010736a1d86270c8e4ff430092e9039a0ca438f88ad16421aa4a2b52e9a7fa15bc5fa88ad1a062c843548bf69cff065c9174bf793b2) (ReplayFast.packedGroup 6 0x15e4206904120f640c42d842138426265a798c347069246a264dca430e0e066c2e94213a6ca084a62ec9950c8a480a109cf3100061b9c109913f18ba563473a8aeb0a461cdc397848d150e538464d958b042e54aa64dd34d0272326c13c952aab1b3174a958f310ab6290c109913f00061b9ca70837d042e066c18c85b5049600449fd852ca9c3180462e80031e62084ca4f93d1111e299432194e084273174109952aab171c5451885c72b252c1e8b787d314622c1c38a540794621c542e981eb063946ee042822284273174798821315d6000c3738523293e1804350958b2b1a1d3c8348329280e1a5c2dc8715237601fc90c827b0d62224c3b69594a80f3804a038043088156562dc871505da25347dd898aab2704dc1254b4f932a2d3c4c64beb833251f2109c0031e623174109952a90a316d45f54213948618fc2ae855b293e1b9c350958b2b1a377413682130e1656240f8940710a156462ab9544ab1f04d40c852d39326262c4bb92d31269515602f9454ab1b1a841aa9378ab171a841ab9378ab13017c004843f023a14b2ac3c1eb2b0b04e4023558392fa25846018932ab030aa4064557f80820672abec6450c6a36644c5557b892212341dc805aaaef265431a8eec9e633cc400186012af6197cabe8999283e1aa44448f4b15e6508c37387670a5e532429186352aed55f6798957b0cbe017432180030dce55f2abdcf3100061804354888913322bcc246942928461b9cabd8522aafb508c1ad86012a8a1aa4444888f15e62994abd85db13b555ee2978c0e9e633cc44cc557788623bb2798c0030dce55a479886272a5754ac32289949e633cc430086a92adb2224579888f14ca1d9c9d5d1c11c265322798c0030dce0d6c3008f310ebe1d2caa3852f28464eaa798d56d00061b9c1ad860106ca3cc4abb874f0d0a1aa44448af32af62a24aa2557b911e29944448af309720d6c300942328ce2a248078bd30a4645bc27c810d022e40d4abd8047087a015aabdc22511122bcc3b3819b0a92152c2e986330dee55e64838e0aaaef12e4373954706920d1c2ac855504d955b600186e706b6017caa2852f2ad718043a655698d424c143a755078d421d240fe9506820705940b78102aac308341ce555b9e963bb25d3cba7113e1bd44cc5555938630144b9554f8dce0d4caa6d12300ad552e0cd922f2369552622d852caa8f2f4c8b7816b27f555165e993fb22dd33ce2598cf2aa7f0d243cc5535923e5044487552f8d4208748cb552d980e152461452f58d424bd2a92c57d2a3315e451e550f935227544c392d3128932164ca898d27ba2fca136c26d000e3212a85d0690881541e1ab8bf8a9f70b141d247d380821f4aa7bc689048d53d61a485930e9553ae00380050015245648a8fe6a9cf553445654d9a98645baa5ac8ad1a0e196aa59c4df2966509a3bbc777100d52ce81a938ca963258c14d8934a95b13e426e54ab934a0a544b7549baa06345aa4cc4ab084d524e19485dca90f43d491751df897e13048ef548585060952a37c63b28b315247175457827a04fc123544589f2489aa1dc52105d53f860b98fe0a86b12cc4be50d1800e4342a13c4b909b9356636d8d58a83715ec4d8541580da01a42d8541180da019c1f0840ca8030c140ca821904894fb602d8440a7cf008420753e5801615144464dd78432375c02353e380d201ac1bc50a5800a42929decee30e294ed636a857f0b02285451d854b05e61be2958c2f52561233695988cca66f153c47686f8a603223c35441cd812608ba001c003039a394a961c0b515c9073600186eb039a265a530d32904e5295e022930090cf4b0ca0994d089a30a7c150892e839b000c3758a608007219c0018a5713ae27844ee835b0c0219140e68313266e189c15c81991372091425286930ba618cc33984d110dd4cde433800314ae073499b93e4839b219c4cd886713c2000c52b89dd0c8a275c30081cd0c6628c408988a927ca512431390e1094a26e29d3c0a322dd295e9d3886714ad4e9e43389dd0c8a26ac4af8203274e266c43389ab13c2000c30081cd0c6628c431e85c70cea23f443780a51642294c4a353a790ce26ac4f089dd0c0225d4929ce872451219e4339253132d4cde10b82a5062609142e393338336290c38a52cf88624a167578888a4a7219c53052038cea2534101898a9e6318049f64867800607345188113061a499c00181cd14620c342ae81130c66180443386270c8e3cc44da86db13a61294339886b158e494c38f4f318db62ea45208f3117e9219e00181cd14620c342ae81130c7a180443394b7240549b63ec88aea40752b419482d71211219e3239203043a22a41728f630652219a901cf612806221c56386db0c8e3f145208f318ade0ca47988aeaa19713e450050818186005a753c2170ba6092434285b529d9388e052824c940312e45004dcba50611ec4378d0316a131763139124949b23c49179080947f259c141897a946b25a4141897c90874b3c6e588ee8fa712e405592028ef70a64151893087172534146897686b717141ad40038c02000ca8c42638602497a0eac1ab0daa276c4c38c5d135106ae39095690e39000e0e685c70b7218cc300800303560754313826300861174234838b12b61dec152878e8ef727844d38203276a3baa1c5cb3904321dec865838a8ef7))))) (q (q (q (ReplayFast.packedGroup 6 0x552a1cac2a5072937ee2ce8dfaa7df175c9f748dd84fa2372a4cc01529311076375841ca7631b949d851978d42465a688c6e91a2146fe2c691be9d4f16cc7535329854a4ca2583c6e3160d36a61488da8aabf1a4caaf54bb8dae5542988c33b05c547aea5d9426a1bf1854988470d8c1e437a382c70d0e093ba62a391ea9937326ca1b45158a2a3ba250dd4291435198e3758662abc301149d654af89b652baa90c4bf2a414c36351930c95cf1b745734ca98a6232a2037c69f00dd3bfe1818efea3b70a548ed55138d46544a6ebc6eb1bad3f263738fc8a8571b9ca15548fa91e4a42985c6a1261537de2d98df6a31b11a48c6500b8972402a85dc6e32175381634f8e04a447085c911536586ca4d92a13c557284d562e371958a97bf1bac5ef4bbd8dc62ef24f7c22513dd50b6152942ca69b123c1f74a078d46281a962c69d25894bfe37292fe886f111c21b521789b6485a8fbc69f23ed47f616e934c9c5b0864716416182c247f201ac1ef0069577e1628ab6abbb41d41df55db8126151c64655d980d201ac1bd55d78126151c7fb55d58afa574e0bd85aaaba3193450a55cf8af63562a7fc695098212fc84dc019002e09d2735c3db1cd53b4e3848ed31dc539d64b6893112c202ec7fc48b9a9fe260a0dcd50903721b8c10986990ea21b2445c82bd0556450245cc1b90ea21b8ca91909b04263de453b83291ff639d4176852f131e264c9ee898b12c624d460188b91029426e0dc87510dc6426c8a04ec58b9a3b141dc4395833253441ca81e2ab9b18143038950ab9706640f181df041606b2ae4c45d0b993b0e15e898f1186191c7618992ab8f181c4ab4ec389663b0cae2cf77186157060cc94d0ab7f181c2ed55bb8c96429e30290a6a5db06648c385d107924bb2ad8c4650b99230e34c88c29acb18146b241b983725426a848994aa83275ca3bc63519e506e60dc86990eaa1b3ca3b550993264f744cd94178af62412609c0911825504e196827d2b614d96ad98287126106e60dc89989fbf18cc33941b983722652634cf790a0106e64c781b9132649344c647b98f8621da134d42322622f620dcc21303723b0c3dc898f1326545c9ee899b26ca1a74155821704d2504c8ef8fdf0d1631a29b2c57b131625dc31a8d309fbf3f7c2934c69a51654223dcc1b91d86263c4c995171316266c4b195410af622648a38ac7126a1ccc76f41b98d3206e43dc8c2f858641b23dcd36504261a64adf8c690dce4504add86c3241257020dcc98f1316264c34c8963037209a4a0b41b99316258c1788993131e1b9c34c821312ee31a413e92d5126a41b427e82cb2b82253400e8607040606e446e87b906522a4c61755bf8dce1a64155821720da504c8ef95beab8741842d84c698dce31a43488bcb0956121cade55c1885a10bc87684912b7b51543a755bb8dce084cadd95bf28261a4c10d8e010086010409d86412b7a148aadfc5270a5a327422d856d21f219040a282470d26086caded44f0b9956ee373805f227e1d3c0b591ed0a4e14b464e845b0c8211042da85ccab730b2c83648518a4e14b422d84412b422142adbc69d05561b22adac3db092e1092ad9c27d050224da7efc52d193a116c87c8fdf0ad956c63c68b1aab5f304c58d5587938a26acacb8974a82702bc12382492826561aad6c1eb008d02be03c8137015d56ae16586ccaa7b44c4a9e5597a5aa251a9edc8a701f546769e294c08427467410995972b5639d637187512b163feca918e311cea1c3c25f8a310022307c09c93daab57084c3119597233a1d447fd8625293e0d6c37195231c62190c34c860114861c340f585d3183e4504a8d8693091a419c90c82b72b5326544c9894d131a24d4ad2c3e1094a007c87b4b6796ce24fa54aca950e45568600484c1002214b2acbd19d04261b8c5de86250c4618044ca899b0c9625344c68993131655f61f085e0a86f1b8c7fd958b1dc5502e25f9436a33b46744ca4dfb8c4a0aac7538dfaa53b0ca494e519d93324674ad282132b2e188ca0586250c02508c9f7957d04261b9c3008977131a0f84ad053ef92da259c9f793eaab4b56944cc55a790de19eaad2c21328161b9ca5e8625233a1804a1189632afb55f44a655a384fe0a5c49948dd91ba47926b3c3e11acd56863aa93032a4624d419480bb05024562acfc1f90359556e32589e2a33b084cacb84b906b6502c34c86e72b3e502c373919d0426556c36082bd2281556eacb922f06b6084c0cd94230aaa188ca0586e709721f4c30095a1014656742da95890ba60fcc319955b045156860cd938321ea174aacfc4dd2a8e1afc3a4555b8862556c42c8b4eab3b015c02d805904d9450634c952322821d12acdc2bd1c49526600d805b29314676acb84b904261a74155821706b618943e98ea714ae48bc02393a709ba13ec90c8017087a4672753c5bd0b723a9a610d59b13591786252820318421782acdd25b137943de87b85d8ab33085c90c55978426188c300898d28460f849ee8d669acb35945ba5595819a022284cd0990de952f63aa92a0970f0f845c35329842e4ca4a5e559382a22392a84c6512a111abe3578c8cab1b12e42ab8e74ab1718f42ad870ea9eb44fca7a54e184fe25c2833c52320ce14b2901c0bb0516095a818c4a513b219144918b7507c212cc42f8d0318ae2a9c6ca886f0afa) (ReplayFast.packedGroup 6 0x1a7410e82b5243e585c8ef87f904e61d6c0cf85b5069a02cc43f47778b4254d473c86050c0e16845998d070f4a32ec765895f1bfa58acb1187769d9716842598e790c0a2ccc765962f282e58c2861c2cb004e13f472a90c3085a064c1e9805f095558c64dc8733131158be3008cbb0966093c13e95bb02cf26e4adc8e6909fa1a143ad962d077632b4265852f0116059ab16c027218610bc2419161979612aa765c5a11cf218143038b3317061e9465d84b30d4e06e46f791611d9621a4b11c0910526060cb10cc05291f2c040708543004921a64a389331ff21a7410e82b50ff202d48ef82730b6a0d2c1a688690167523c08d855d01660222765c27d2b7624ac7658946ab77341c8b655358d4e06e45018fe4a98f54d439989028eef58844974167859656e4013816709fa1a1c5759397020100960128777077d45863ad919d128a00dc90f94c69667168435381b90d322ccc47f896d1cf2181c302894912ce56e44988ecb2c5a2582765c18317061e942599365017632f48b080df0afa3b726bcc3e11d952cce35381b92c521a643d285a1166639e4303860512ba26dcadc8bd593aa1a644a28091052630d4a8780b5043a0d3c15a827296671a9c0dc86990b420bc45998d790c0e18144ab89b12b722f526bcc635140635e46cc89569af31a6468195bb2b7235e2599c2f10d4e06e43e892d50a8a39e430386051666573449787330e46252a599c6990dd658bc16595b91666588c4bd562f8d3232ec2598b332b0658b610e834f056a1fe413995e7045958ae4a887331295588e10e834f29fe09cca4e80c3045956ee1788bd58fa22f526b5c1191ad537be2a292d51bde251a98ec59306a61d225eacbd5127d168635381b90b42227c456899f137a25a463a89c52c5252ec4e145a1937e19142d047f98dd658aa2d0c6a7037226fc4b4899f137a16844e295bb135a4c7463a88b1116636543b6857b1a0e19c43fc893a8ce30a4c0c185af0ce20dec1bc82ef2a5b0cbc830531d9cf226fa3fcc7331bfa25f22d0c99f137a25a448986992c52270c764931d0af215f42d086070c0a254c4d695b912760a4c0c187f90ce2378483fc54b2a59378683f917c8ff30bc41bd87f50ff22bcc502917d0b3e19e22d0c9bd0afa15e417887d11226588c49d962d12a60a441018cb11bc221b42d08af322f958b6adc8c20ac47588c149808d1479378633a8de106f54c76b14899f13860bc434c89bd1cf2181c3028953135a56e449d8293030652ec45188a51b2a1db498e85aeac57527415a91deac531d44b13cffb2c4b562c92c5623894615243398e9322f958863038e78ac3f05fc2d5561b915a21bc426961b0b5d58760bd85aeac371c941b7867aac3330d48568fe6ac2f1a7410e8c96a6bf41840c0935eac2b181c8a9561386564182133c1832baa418404782671919584660c8fff065215bca914def9bde458ab07c35106a601d2ad5c6292b55583653a8eeca8271b54a0956058966505aadfc6eb0232149c3ee82e8aa67189486e41b98372265a918c54515a62bcc91888be9d87066431385d1230e0f24a994c85833209a60f181df03e606b20dcc2690372321272ec98912be251c62e828b15ab02ec67741b9837215bc4b18bbd1cba2664a8b899b15aa188c76151218c0e257272ecbbd057a06e42b786990dce16442c987550f320d1cb02874702ea4482642c995037215bc134896327ba263c4c98c852b7e50744cd8e5d0c962bfc05a8ff9170622b4a12871cab7f1a740dc856f0dce16442c9879906aa433c57f81fb016a1d1c2788751106226643b2d5170ec932164c593dd037215bc4bb960d1336192c1968725115a2e0c6818cbd190a24d40b395bf129958364bb898b27ba06e42b786992c1a545c3a89436ac1b264c56a8cd7185e24d276aced51159582eaf2894ea62f0d5498b4ee585823b9280ec183203958260d496078332395a80fc8350776407a134c269132d4d161599344abe31b1c12086d0aa13330c0de426984d226525a9ce69136509a6af8826916a6542290fc69d243d2d4e3aa85930b221b9c34c856f131e1e641a3874703ee2d4c16483a502ea2ef4b02c99328462664a8b8635203a1bd25a9c935177a508c4cc95170c6a30145a986f4ac0330144a34c5d928e32f44c44269abe215bc13493dd13163174b00899b2c0a1a7415b906d131a50946df56058c9625dc196960384fa342c7fe5601933215bc34c87512c012d3e6f58b4eac033fb4afc8c85131a253441a83e114ca3e4262ec269133254244c9898b131e4f742b78935189614bc37186990ea23ffc387871312ee18cc1768a29129a181c1018c5d1bc2237a0b3c4fd004e18a47ac859b02e2059c72a55ff800a001c44055fda0c219ea7ffc8f91ffe44baafdc293126557e61658eb094530ad4514921f8c52487aafbc6250da157d623184aaabe741842d742698dde4f744c595170dde09a2af8c1b9132d57be10681972bbd57b60f585d4abd70f4c023447388fe11cc33c55e98126151c2644ea7812613223c3c4b50f0d37ee34e8dfa8be31b742f845bb8b763a9a583cc9b160d557e110955ea3d7155c8f5507b80d241ea9b5c17326d51c16382889aa8431baca1055e78dd6448aaf2c60714714c3632c930ca4470c1c91155e38502309a466c6d51199435603690d49d8b16d4762554b8972)) (q (ReplayFast.packedGroup 6 0x22b44558b831a062bcc0ea86850cda0b047d187f9197a579449747f9930e18d496f41d58af6345c4568b830c8e20f441581d51f4519b680486c883ab15ec25981d50cda32f43fc8936907b1d6c9fe82c30ce24f04a3c887f0c8e12cc41e89d11aca26c241ec4b30c8e57122ddc6a703721bac155869d2b6e3ac42dd862306b637ec82293c128f212fc323888d107a21fe61089be907b371c618449f9406275c49f849f27a520ae31282c1230d1fe6259857b1bde335c67e88ab128a24e436a862324611dde10c910b2426091c0cd80a5008d19c63118efa8cdb12cc3ad948d0a8a26a4aad93c5166622b45c18cbd233a251431182c31df507564c3897d130626044c485450daa12cc2bd8dbf03aa25ec311928a8cbb0864375943706121974383855d17762f7c75f465da5fe18f431f8dd68b47174c0e385ce8b43181445b4025804a1a9c0dc85a112de168cb1489db299226941788d6d113e1f4449289a512de58a44ed82f113a2532448f84b3209252ec36b8635114631e46ca80930cba1ccc4d995d51a1e0ef4a8c45e38af215f43b1881f086e18c22d1c9a513ba191c4e889dd0b4637bc1968d088b4715ec259898318ea22b44588b831b2a3fe427691e30bc619b42d1466f8a5e0dd41bc82ed0b4a2e3438a466d82f602e42d78941094a1ccc4d945e387ba398c4d981830e6625022d1cee91f8d154e5068007193247cc906882a82cf1b542bd854522c6451c44f889911462e0c5638d951ff22e24aea8f830f3900963228024816750fc4f140258b421a9c0dc80b3113e22b401289a302ce46644d44167934658a463a89aa804b02cc456889f10de1fdc2d0802512da1a9c0dc8a0302ce275cb14955113a9059e48d86a70372280c8c58b63142a059c4ea91631c724acc8174167a3161a9c0dc8a0316c6246c38f8c070f66285441e832d13020ca428386ef02ce255c14886071962080c33d844f0aa6168c1778a3a8b470dec5b380d1030e024c7fb45538aa60bbca944167843a1a7437582b504e6059c06194ff045a52720b3c2b5043a1a7413987f900ca4e4c11640258d4e06e40b396290166227c2d0866d0d4e06e40b39629004a02cc44f886f109a16842d186710cde178c1788a9516e9178eb1485e28ce30fdcae683e10966178c2a295d516ea4b5442c885f15a62a9c41b95e9255a504427991cd017d178e45e895c8b471a9c0dc81672c520094059889f0b42168c2f1866f8eee44822f1c89f0eee257413e886f0fee080c620867b26ba09f41018c412bae41822d1c6a70372059cb148025016621bc42687f70b42168c89092d50c0e19ba2d1c6a70372168c2a295d525aa19bc17885e28cdf58ac49745e38522080caeb95fc8b4758a44ae89871cf2251410188df04cf0bb46c44167816622b40b380250b4202cc437826707ee57342528e750cf6080c4af42678b4202cc456889f04ce168c3bb8b328b4722b42d192d72b2e278a2d1d631186239e22cfc2f11f6d099e01280b3115a168435381b90bc637bc4af8607115a37bc4af8203137209f4127886f109a12cc33d85a3128e39742cf82668b4721bc101867b092e32c431987f704fa310431186eb09fa19c41dd85a310de080c33d8cb104fa19bc5168cac8ce338d42e685d5085e07ac2da8bdf002919be319884d0fee14bc2d2871505da19ba2f1c84d0fee178c303895f2c5624bc2bd86708bc722b43fb86eb1d96178c2bd895f1312251c943820311be0874434c3290735178e437909f109a3ba42f181832c3216bc81c80b91ea9178e4568868804b00942d080b3113e1a9c0dc85e32c5219b68cc89728bc7009405988ad02cf573c4ba4025804a181401285a10166227c42686a70372059c43f96290bc609f454988f7128a0bc42a2917d2bae5754336863b2a32169a2f1d6291106178c41687ab25aa2f522f1c8832c52178c2b792d5180a261c29782b51b821fe494885b50031220eb1494bb1289178e2f189450a8a36748be4167816622b442685a10d4e06e40b388691526060c1498091035e12cc4418825105a2df43d58e6322b603840338edc9527060c1498091096602ec67296190f4228cc5be8e8509e5220e602852f0bc615bc2bd929113121fe42da88828bc730142a18b01096657a47c18d8082cf02cc4568ecb04fa16840b384b3104a2df45198a9321863a142f150c38c4a13b427883db016a37f486189b89d97573cb1840258b4200941f08ecb144a2092765c4b32bd20f845ba885f154e20dca08909d2a4a55ca73ac57b24a9009651686a703721684059889f115a009443f816719b239d273cc9870e6626da73ac6a7037221fcb18857b2316034425985db10be2a9ca638ff909da0f8c3ce4167849e059c6f7c57b1ff9059e31284b302cd2cce4f193c51ff921fe34c96292b7226dc8e08d74804b21fc516886903060a4c04881af004a20e43d5962090d3573c4a340259bde06bc43480910526060c6028b010a86176c42f8b2d004a0382434c947128a15ec7fe886890ff58a42ed885f165a2f543bbc2f10a8a35b2059c5a10d4e06e465d8d030166176c3bb8607129d1dde30289a312ca12cc4ce887f2b721a643bb487f934612cc49b8c050a8a26a4b148777a82e26aa059cb830b4212cc35381b916661ddc4b689750af63fe45f984ed016a259c1ed86231cf2181c4a490c31cea) (q (ReplayFast.packedGroup 6 0x185c34d8aa90a0257e47bc81a68193009430b869b29f21d6c36495e70b661bacacb8fed0e5603241668219149e12fc2d98a298d365562064d5e70c2e16cc06491ef00ba1982395d4f90eb6009434d86eb2bce565c7f686170b6628a4772872b193a3d542e683c92ab11caeaf380250c2e16cc375869b08b20464395941f0342148c2fd83b100b1565e01286170d361b2455485b30a020b0cafc8f792a8212fc7de8697079a5462abac4bf290555062d994f4a9f3009430b85b30d3653e4a9a95532a81554694893aaaa8301842d995252aa25502aa9c48d091217d2aa8c6eb0a3648d40d355418dd64a4429184bf003154d62fb84910bf554962d986eb1a7250a49488aeb0a46044ca27919ca9f30094a7c86170b661a6ca7f8a432276146c1e4955f255553fe3758459022628c42e6871507a64962a7cc0250c2e1a6ca7f94f9004a185c2d986eb0d36156c521851b246a4aac89d951987b2510c81e54f98b661baca7c44598a4a38f422c95c8a9ff009430b85b30dd61a6c69c94f9a52253d4a10863f1ac953d61f780190bf5532e9b295faa99314b408d82df27921a5aa63c48d0a5a046c9e4957a9deb0d4c1a883292056583c2a98bf91dea4292a3cc2b5188951a62448424a8b70c141744d058c0e32c25ccd3fd13b6278c4d4895d130e2e6468295e4a86f1a7415588e09deb0bc410188dc960b276c4f18ef512ba556c3ef86071609505ea5d8074a82316d402c540faaea25e2a05d55312dd4f369d593c98b6a016a9e3ca950e094eae50d83c900b54e4e19693638c9619b298ec0af05d14b8636a872117223c1a94fc6d525c1481e05d8936a3c74f34293472b80ea2fe4a75932d23e6479c395902a81931a7437595e722b60324a9051cd858e532a8e0c6051189467689d85cd08ba011a5c9c6d51725359e3028d66802f12fc00b515b843a52742da822d26c5005e00b94f8a27717440f685cc9733191c5cc512184fa08ca861c19b049540be1658870a0130cfc3a44ff7815e092a7aac4690c81198e375805f00ba046402b866308b60b5a1c7c757071d3c2e0cf81e0965322b46818b289df70f247de4ef592e626a46fe89869dd710b4215845f09551c96a3494c50e493b7631282c119093b267648a989d97263445e894c9d93014457f4ebf941a084274bd5cd12b2184c4d94e85865a19b273cc9a313aa52ec4b64e75856a3ac2639c52d18e6149a622c21d069631125a8d3c916a1397613e8285129111ae38a846b24b138e613e82549c6b49645ef4dfb832e17526f7c5af168635626ebcdf51ab2550a6e3c4890a5936a63038da89b3b343c51c89b29b03215caf24d7b887a49626b2c5cd0e2a0f3492c4d398aba290c5188d0b832e173a684c1f703c11c160f783268cdb342c38f441b867e1d541c7c70500e50096012841b057a1a9c0dc821905fa091c653819b178e1bac1c786990eaa566c19f945b01e619b2610c6d50a8a15ec3908a4919192dfe3638b5d8592140220dc025177a1a9c0dc86eb071e1a643aa833f29ea1b3c3a48c770b222a1c5bf841b12fa26fc4b4895316ce09fcaf28a2d10c2384477a441b804a2ef420d89d117aa276a20dc6a7037200941c787550d321b3c5ae8a0308352d760128bbd071e1a643aa86a703720cfc37587490ade31dc3218b5d17ab1b5ca3b4b7f856237025aec4b30d9e25cc4ae860724aa26dc3118a2d15662514ad1898701763354574438f804a2ef435381b916fe2d7406589bd12a62714303838e96ff4ff44e889dd13b6532469c8c7496bb00945de93fd16ba246c4eb89d517aa2dfc4c04bd58c6a12cc6bd8905196e0cc42c6929e96ff009435381b90dd61a7419c82b11612448c116949d097e22325aed3fd2c0a55044f14a2d859241b244ec199278d220e375931c908713c46e488348cbb216451c45bb80ca0baa11fc88313b907562598b7e804b075435381b9004a19742dd88430d2222745ae86010c4618945b3887f047e21fc34882190dd64e0c122808b01360bb4516913b0ade18d4a07489d8d4e06e4012865d033222744df899f1d92127c4a94b5d8d221a9c0dc80250cba1a645ae8bd5184208fe161823e984316d434886a703721bac9c192130d9a026c280913b07a63bf42ea8463240d2f5608d869904321bac1608eb122761ce41754b5d8b6a005400c887f0582077a44ec8430d2216ec35381b9004a075432e819916ba21fe2da889510a6227443f88ee96bb1a6435381b904321bac08d913b24ce15bc2c982ed0486022405a80cd1fce30bc418883515e62994a5293ab1ad9210e35381b9004a075432e869904321bac41588430d2d2a560218b5c945b28b450189a3150a275474b8956945b2a545168bbb8ad626da5aec0410c81210e26084bf112a214c421887f113916ee35381b9004a075410c86eb069e2bfc2dd8b5d045916ee01286a70b7606e25b3c9bf1842270a599c56b13392a564ed8a2d8dae31e245bc7b9036508fe10c86eb2276046c7859267047e022241ec2470ff302bc93345bb8d3a0aac10c86eb10565274822940a83ab1a9c0dc80250cba08643ad85bb107a1fe47d1888303aa26f44cf8953138615ec31a860704063baa441c9ab13c6257c43fc635093f1914b0a41d584321d6c41e87f903aa268c4c0832d1d32127a3fcc2c110561a1433641d5896620f43ad857b1a2e) (ReplayFast.packedGroup 6 0x4fcc11951398ade0d441aa8699154a3d22290c6990dce07f43a4852109f6338404e86c71fda12e41f9835b09ba144c6d7c22900b1148634c8aa50dce1a6425c91390d2e04fc02e864303fa2a1c6d78e770e923ad41f98521043a2bfc1379423297b0ad474b9296a7df0f3c7de86c5268d1486373869909721a5c2908748a69f48bc8b745218ade12e47a4821900b208a41e785210a26138c8e6d1d905cd44e602e864303fa2a1ca088dafabce36ba7dac4f70c521b1a7bfc4b92a0245ba6d7c6990dce1d242b78aa51b5e39d47a44f2ba7de25ba6d7c699154a04fc73b94230dce1d242b78e971e92433c94b4ce189721b1c1ad84e0978b3a546218fb51b322542599c9a51666268a09fc755027e2f145f8c6e70b222d1a5e2c6e70eaa04fc21096450d32001400385b30c2e0c92210c34714f504feb2293030eaa1a64373813f00c2164489c87450426190c46186c7058e13dc5e295a8827f108409f86932c8a4c0c3aa86990dce00141a387490e8e15bc54395e7154a33847a44aa58c462a92210d6450eaa1a6425c86e70842164489c8bf08843591498186e7084236bc02c85b5027d36be3aa86990d9e3dfa5f8c745091a32ca09fc6e70d3212e434b875517e2021409f8591223a1d142aa95a0827f12e434c87552c8a2fc43738697010a01ec5669303000a0d1c3a3813f03ee36bc3638fbd09aa4e326d7c4b906b6138c27091a11b5d2fc6b22869909721b9c5f8859100b610fc89c8cb297e34c0c2108bf09c4b1f4c0234d798c0e35e2210d6450eaa1a6437394bd068a0ac43a38eb508412fc6b2293030eaa1a643738bf1058e389427b813f23ce036432f91f32bfe1d1405d856f1ee104fe16387550d320d1c8e6820b0e920e9409f8f2a97e31b9c34c84b92c8a4c0c3aa8f7f068e01643a4874703ee591c1f98bf115e20f3c7de4bf1897208a41ad851309c613745f886c5269d591e98183c709ee566c9a34f7fa14a479c06c865f23e657943a3828b10c20ca47bf4f91868a0ac49524c3987c23e441458c38ac8b1d5437385930692548ab21c21b149d59061f78ee487b3298c7de819d008a0f62b1fc1a3056a2ecc7275297931625344cc929712c558f64c68613129958e6aa983b11dc9503ea07899eaa93006c00c80590cc217e23e7c0250d361bac06495490b26220c89c875102320d4c2c9805f0dd60bac10c87cf05cd55260128617019255242c89639000a0d44af3563b85861daab1cc0c92a92164437580250d3616cc19296331dca58ac0038a590752232c2fb56238cb201641f48e9eaa935524b1a9622ac6f515c0c856358c2e0092aa4c0250dd60324b1884c102364a44002852d0cae10ec7189548ac630d44702562381921bac012869b0b6653e2aafc461095553e619293912c0a381400353918cae0fb42fa40c9804a16cc0644e399a0e38e247cc8f9127d34fe9c8805696bb2d743644a298daa34fc38e40c9819253e40b981190dd60bac34a80250c2e0324a7c86eb004a05cc08c82eb2abe0884514838f00be1a6cafe83b12c4640fab0bc4a5213153e6012861729f158061dc95bf8a42565e21e82d6a9f3009434d80c9200a166aa4ec9a9065a261aa1cd43509d9401624784930be928a6012869b145258c4a7c80250d3628a4b18900501921baca4e959700ba015c33096012b7e50e2b00c6eb145203248029597004a1a6cb1880572bfa56fe1d8903f0ab649648ae55978b360322514d597098212fc5145597804a185c80286eb004a1a6c3ad869704420c94acb83e92bf9401606486eb004a1a6c030955d091e124c2fa861f285252740d34e3dac022712465c1a11f791f76375811b11964a423e7c7dd1c7a010c3e74e35934626048f2896c81931bac012900501921a442db805b02364a44296845b1c6a55262b6814717bd38d680286eb01921a4401285b700b6046c296929108b638d242ec2c90ed5032680280610192009434d9549067221742469553091250e242ec0c9200a50a4012869b10ba1bac291852d193a044c08d804700b60f341f683b8aa93032480286eb2852018402f949d06c12176a1486eb2c624aac42e805aa00b585c80248cbaa92232a802c0c9004a1a6c802833d067651c2802c0250c2e401406480250d365814afe95bf2c6712fc2608324ab7f046437580252c5656fc29683b12abd58167728051141617da802c0250b6603248028024abaf07f4330526d8db618c49368e0ca00b1a6cb1894f90d3658c4b0286eb2556527416f852d2ab20ec4aeb81fd03f24012b18c4c104424aaab02c6eb0d360c9425f92ab05be14b41d895fc864b006400d85fa81931bac01280c9071e585c1929604ac5f0fac85e4a1987da2862192cc9d0c2e3d542e684650649588e64e8f552c4558ae10c8a4eac471a6c30b85cd2bfa0ea400d56158eae2beab02c6eb004a1a6c94896172c2a5814aac562198ea26c2b0bc5b30049585694880250d3653e494886eb004a1a6c29195590d360ec430b95fcac1f1d5c039560580c2017c25f90690a4557f62fd85f503f61982514ca2900494cd699a88eaabf70fa481e55d78cc250e2ae6ce851301572632389d6ab8b1bac94885232906006c00a95a388ae10a2a7cc4bf2ab153d615a88329dcb17ec54385f48e57187c34d94f48193009430b85b30d3653e43ad95e701920184a9a93ab004a)))) (q (q (ReplayFast.packedGroup 6 0x37ca430c5930b221a7c03b85b322761744a648ee52a9606741ac8a590e5706849ba413f89ee4db203bc13f00ee13dc25c936c846f0fa4212413f90c201dc09f869909721b9c5e285b30c2e1a5ca2d8237079e532475f8c732886590404285fb00ba1cac0d354c98b22164cb204237897244ec2e8922f046e138ca34c07b0445516e3738699097201dc2d986970c2e58a4b158221064a0f3c89d85cd1f7a48bc7c684e3152a02b2a23c2210a294fbe10c945a978b01dc34c84b90dce2f142d98617260e0f3c34b84d5271a02141924bc580ee1a6425c86e7178a16cc30b913b0b9a1b24917875109c6190422e94c2a2b70ec474f50ed87de17d275fc6572b792f762db83ee978b01dc09f869909721b9c2d98617260e1a5cb15913b0d9213ec1108fbd245e293439a802b26ea3f242c981a11d7d2eee25c80090442046caa780cd2522135c04448dd97ba48e2430c6e7097201dc34c8861056e0ad415585b30c2e41149f7832490c31b9c25c80770d32237401585b30c2e167482283250d920f3c7de886128d12dae1aa8a7a91bb01dc27d930683bb068c108407783ba1a6446e807691c343b477548dd89ee238431183d5259606c4a644521843a145203bc5210ea201dc4ea89b7094a276c30283e1027e26a40ee86990dce52945b586451a060eec87b886f1776007445e85a112ba080431282b510c2078c0cc946880ef07742908751027e1a6425c86e711ba01dc10b82ab06fa16d484d80a3289a091c0cd85c30fa60c8a03bc6e70d320774290875111ba508c5dd813f288e16442c98739178a1afc36188612a4e01dc8228fbd079e016203bc5210d3207745dd94470dce04fc46e875128462f1436188611d2e16442c987392a4e15bc34994112432019403b8f7f0a5e1d9c44f88a31a06365451c89d11a1e26ca5e2d5a91e560bc425c824f178a0bc425c88710d9a0d6c8ad829328a30a444975447827e1484ad48f2b0dce12e434c81dd0ea22374a118bbb0056084ca2386c329962934a34913b0d264864833843128a1532e3738699027e14840ee88dd0ea2508ca2384b909aa148c2188f2b2b52514631a9450a8d329340cb81e303d21752526c4b91499514650f88a10fb23bb44ca5447842656a479582f10972093c3668bc584f60ad48ad94af09be14bc3b388a1140a18d474b8bc513a226cc8e5c4a522812f161788b730c8a2f144ab515b89ba1384297808b046523760ee84b90dce0d3caf388dc97770774290869909721b9c27d82b70d9a0d6c26e84e1013a237410985910b261ce428983f31b5e549a46ec699069e456a43fc18311b921862c885930e72549c0cf826f04e2087c75a43598b22164c00341dd83ba12e437391cb0a421d441ac89d5136e12944ed860507c2261c09f89a9124e1a64a528bbb10be218468186370c8a2cb46ca8e1110de21fc87b88bd12e641ec4ae827d238616c480a8f8d2a1e04c451e540b8c8a4262890c2f122413056178917d04fa30521acc1dd09721b9c1ac91cb89ee188c1ea8faf299216449e4811b0a5a115ca344359827e56a443f8f2b05e20d644c191cb2815450674b8e2b12b10d6643f8f2b027e56a41ac907f84fa0bc46a794ba9f1b13ec8174b738dae514243fc4b90d32077437385210ea204fc10c8a010d2e00ac2da8edd2a9e21fc0668b729e93022c73fc52f09bd215e42b8d04989b0014003801497bb064409e814109bd2376252884b202a16bc2d8857d20fd17866b78f4e86b359144c041dd827e262c0ee8f4904261a6427d86cd059614843a88a0112c626641ac8e970dce264c178899512ee26344a683e104062374194874f0c8617820eec5210ea226640ee835989ee3d24109813f0d3212e4373904707aa53247d7855509c2017ca2a93c927f656843a741dd827e262c4c9802b1e92084c290813f0d321b9c7c683590e9e44fc7a486e70d3204fc290821300563e341ac874f22821d4401582130972508c79582f129962f74030848d0a4614bc9178bd9032e06b445088a503ba28143b68201189a3c325eec21309723424543865f10a21b0c0fb93fb03ba39fc26f4359897251541ac816b11e205ac8f68c730b6a44ea1acd45509720d640288bdd03ea1b0c0ee819711e248bca23514180563b747c64d099d7e2a1c6844bdda8aa0d640288bdc9e9314843a8813f0d3216447a489991316264c8a086232991521e04e84e0a283280427d856f0972508c79582f12c8e09f431a94bb235a228c0458d9509be45044c64a0189f612e491380a90586521c27d82c31402071c36656479306591692d897aa28314bc6874f8da28226527a4c5910ade3d2431294c91f1956a631a8b32a99312e427b904707aa3ebc2aa83b5095610927a4c0291e9212e427b8623208e48942aa84aaa97b13dc58e54019ade16ba8a0c977129a2634592cc391269148634c84b90dce14842c895230e8a1234a648b24a27313ec8a84ef585825002592c5210b22563409f86990dce1d1432194232282084cadb86c70d9213dca5e4521827e1a6437385210cbe1d143a3856f0b261e6459284fb22a22e5c73b8ef4964b1a642a980d9000e00148f380bb1ee22a94440425584aa2c9499c4ce1934a24dc4ce894f187225e2290c13f0d3212e437385210e8a1d1c1a88e77284644e427d86cb172e338413d8963011652bc4cc84dd0a5e) (ReplayFast.packedGroup 6 0x4a44089811920d208e448082d91af728c438a4901a0d20b8c92c843b1201223610386e70972148c030888b00ba5514103888d0dce12e42918061111601dc8da80ad13fa149c3ee834722de137481a80f901e65914a10874093fb1d4cac6488d80ee22343af86e70972081c29180611116017405691b52a8a0d443a486a11fb1223603084ad0dce12e410385231116017429391792a8a04dc03c8d7b00b1081e03b80ad0b220fcc2c9856f0dce081c297922f0aaa155c289822904da22347bf89fd0d0a1a2435081d7226645fca578f2b25b2430a795cf2b0ece0a0c5f2517faad644ea899ce012a7229ba4fec26d226652bc1ad917f13fa4b640cd8d270e8127f67958767113e2c8435486ad1d2e09ec141820d032e075c0f189fd002945fe1368e010ece54e4537889f0d521ab40eb8d031d2e0a540cb947d27d544ce136913322fe552ca3f8740a2ff3cac3b3889f16421aa435686011d2e09ec141913b032e075c34989fd213544ce70095390d521ab43008e9704f644ec0cb86930baa483c14a89f69c0356a44d4488d815a16441f982070a2608a42ab85930e820b7c002446b857e461a103c077040e02b4235912504d911ae1038077015a1b9c8f5949f0a0a11ac1dd888d136a274c4ec83e10c0a12948bf488d840e02b489248818c1e26ca235c4b9236a45bca6180a7013a501c51885b50e2a397c9f64207815a01dc235826d040e3f6c1e78b390e83223444088ef24b62252136d3f113bd081e03b846b015a12e48da82070d421d048b784dd0a0a02742c883f30dce3f641368e009fb327ac356888f14ca52949f5946305e24e2a103d16f00ee12e426e8505013a11ac05682071c02390a103c4b90dce45bc03b84dd0a0a027407b80a701f202b42c883f30b260d4402c941104da0ee421e919d0ebe011c3158c77032e081c54381d89c03164c2c8835912034ba406c426da2de12e426e8505013a0164a08826c88d73c2405680770dce39dc39c846b07763f6c1e78b39111a2214440890111dd11ae25c916f09ba1414053809d146235ec23582392875371e3a98fd890a326d44e9856b13b1179636b832084db12e4b004117822e31ca056c8510dce1a7c2d984b90d2e09b42f280ad17ba148c2968559245e0214700913b079e015a5eec5b32aa6222c2e68a95233921462d9826d0bca02b434f807709721b9c2ab949f0a4644ccaa9888a8a3b4afc35643f18b6e015a136c5e5015a1a7c03b84b90dce18042d9861b0d2e071c1f8852f0ab215542ab94230e9a4cec5ee86430cae17a4136814b0a3a085ca6b83b9086221446e3863513bd371e3548889111e22445798b31140a36543b3892713aa26dc4ae89731a1e410414c822f045615e49954851a50a1aa46e3451d89721a5c28e86330ba6552c8dd88508a3b190c2ab94230a5e14746e3c9b513a6585c4ef451d8c86155ca11855509721474aa5947f00ae0ee421892850d5114762aa855909721a5c428851d010a08a4ace4bdd8dce01dc3a6869f09721d3c9828bdd034e09b47008dc726ed4cee03b83f10aae1b9c2f2874d0aaa156429781c70c3616cc30080ad0d3e12e43af8bf10e8a1d24136864302d60d5c428954b0ba618cc4cb86a91112223c5798a050ece17121f8c1c70dce1a7c25c85b30d2e179405680770a4e0214aa3954522de13743a785eb07e2015a2e2c95d196226a21f8c50507e203e499d41c78b8a071a899c4b90a4e46d4aa2810d280d2f7634f86e700be05ac1ab8c730a5a16dc1d891328e9b1a7c32c8e050e8a0d1c3af45e58bca1d32430c69f0cb206842fb8bdd0bf11d3634f85b310c20f3ca6445e580ee15bc30085e50a5e155c056874ca753265c895d403111222445798d950ece4fe23a6c9970e9a3dfe4ea8d2b136d17962c88593015a1e642d986590d3e02b403b84b90dce1a5c7bf85e511d53dfe25c83cf07e245bc81b83b1298529f65798999143e262a2f2c07b010a3dfa1f8c009079e46d411143c18b6e286400342df86a2511c02c40adaa9e1a7c03b84b90dce0f04b1885b30c361a5c11080ad0a5e15542ab8d110cae0fc43738077000e220c1a981192b7902b6373869f09721a5c10c82212c6201dca4185230a4e45bc26e8fc914fa046408982df015a001c22080550e9203e407985e5008a1d7c8c7839c8bcb1a7c11c8a910bca4fb43a7845d27510f06aa7869f00ee12e437385910b2616cc30d92350d2e088410c83c11c860d6486895ff00aa42947b08239094a190c5fc863525450f06373869f0b6612e434b8219044201dc91a954f0c36164c784856f0c02131432c835114f60164b1483cf22de1374045850501f2029c0798d7b0ebe5914023819d088a10f480585d3077247f431995bf07b60e7449189b513a6277c10084a5225631b42a5886f0efa387440183c1080d591617f8209073956fe2b786332b7e086430094031122365445d8f6111122cc44478a050972131428383b90bda07fc1008209008e1114b2396450cf9591e1178966ac8b129450189d512da46b464382f50aa135ee51887151af611aab14c5550aae145cadec2d70ebd553e34f84b90dce553c6f9c5b3079e37cc34b53918d3e16dc9c8554f90c21a7c373945aa9971a7c12792f5069e087432b88050aa53d367a686a8a8b712e42d985cd22761a5c8c694211be708841924bc58316)) (q (ReplayFast.packedGroup 6 0x12e416884e1063e106408d809d0a5a115c2448425084e189c014431f815a0f540bf86e70412105c31a84b902fe1f7416886e7015a0f5410484170aaa48bc29794990b6a44ec30086271ae6500a168c17f07361b9c05683d50412155c91785590a5e01dc27c851308320c7c16886330d0a1a245ab85d30c4e07ac1cc82e28a2702b427c8bba883302b41ea93c914350c7e05684f902fe1b9c1ea820900ee155c20b839b245e156429784b90fba0b44342913b0c02350a168cd11227e197c60f831f031e1d2489d875f0c4e0b44b2244178736155c91780ad07aa12e437389db0c8a105c4ae890d130e1a8410e834f0d2e448c2da8894882f065c313913b0baa16d401a8bdf11290e6e05683d50dce1a7c30c945a841312e429392910226295a0e4c6e706a620120bfc07702fe07244cb41f18c4e3bb44ad88651a0657920e4c07702fe274c72180ad07aa12e437383510392432c0f88219128645bc9d38e8f011647744ef837d0c6a261410482df2336269a16fc183050e3392104c6d71e221e8a0e4c07702fe390c1a880ad07aa12e43738dc70aaa145c290851504420b5c16f839b268d05fe05683d50b2616442b781c90a5e48bc2aa855702fe432c0cd81f104120c7ca3f8d27006a175430086a911122bcc3b3893513aa23044d4431f8b6a16cca0880d9112a30744fd4209a846066c89d85d30c0218cc5d341f18a2e48bc37393ee82ff072491785570a5e02b41ea85930b2215bc20c81f1082e468418f8005068e08240bf86a90d5a180413d839d006a57b20bfc88911222bcc6ca876713aa05fc4a2431f8b261644056879907aa504418f913a882f10640e485570aaa14bc05683d5097213e4270809d1a3e50447d7831f8c022cbc35441f1883201dc0e485570a2648bc29780ad0b2616442b784b90dce31343cc84171b5e00243cc831f0ebe508c3508355043e1d1c54381f704e24dc413d81970d5a07c4444863315e61bd473c893519c626a26d7cb2f0a39105e1ea934707aa504489d84171b5d313620c81c90aae155429780ad07aa12e427c84e1013a313468fc359293131361ea84f909c20274a088faf0c02189c9e88b2f91122bcc3b389988833072428b85550dce106419f82d6883307242908557015a0f542c9859109722cbc28e888915e610641a895e7268e0b7e289922f015a0f54a0882df2276105c1144b2f83922cbc290c34f0a412cbe0e485570b2616444f586ad11122bcc1cd841997f2505c815439b815a0f5425c84f909c20274289859300ee504416f8faf0452189c20c8d1f11b9072605683d50b26164425c86e722de07243e993a71d1e0e6ca61843108ae074c80a8b2f08524674a088c4c965f508c3008b2e9d6b32f44c34b2f8d5222247a5957713310e6e0e486e704320e6c19f919a873712e40e4821921ee3a3c056900f09f20f549d38eb522de022c2c9859100ee1b9c3af839b21a2479c03a855301b20a3c0c189fb165e33921cdc21906a2465c95f851d111222445798b2d2a1e0d441cd8f26a1ef16cc5484e8f815a0f549d387d30b2616445838a3128224bfc3cc41c9815a0f548b784b9201e13e437390350a5610c40e481d31b8e508c4ca89fb11123d2ca8e8eec9b8f1b9c25c80ad07aa45bc80784f9206a14ac6e38e8ea1870a0c4c14e8f8b2616440568359000a3a3c2204dc7815a0f5437383512185074e34f861917b9072637384b9015a0f548b7900f09f240d429585930b2201dca4f8e770e721cd439890f71196074c22080090b6a1a5c111899506b207240cf86030c8a3d8c5eb41d38c7a371a0e4c4b907aa45bc80784f90d2601ec75a822304de07fc16a81d30392174287bc6e7015a39dc39c83d52187579c86148cb8c3216cc6fb88cb26e505fe2d385ab02fe05e60bc9060a18712e426e916f09f240d48e6506991222cb4969501587623bf27ecc4510896169a7bfc88f14ca28e44ca4f2b87d20ee26e3c6e71b8e397e72f87149de300a42144e8f80860f4452b4e3b95222f8e2db805894af12e426e8e8f22dd279625c8527206a45ba2a9c5530d4247ca428c2a904e5081e36b86450c6a2f8a0e8d22915ea52ea056c20700ee0744056826c840f074410380ad00ee12e42ab8aeb13fa269c4da89d90c0a19144e984a50aae248c25c885107c2384c31b90f710be340c5538d9510de101c45e83bb20f646d48bc85af202a40d42be80d11c7522361068ef08e830ca48f242d99a4e56720e8c0ad224a0b6491786e703a20cfcaf08077015a0b6491781d10aae0bfc2978d8903ae3caca0441d185b21554917855900ee1b9c0e884d509b61d0410c910b2bc24fbc47e824706a60d3c9cb8195032200b4938474185b2155c05680770e820ca41a789e48e8302b416c855703a21b9c89183cf0e81074603b82d9245e155c2aa852f040e02b425c86e70ebe38044468329069e279410c910b13da07448ba86851fb1074652b913b03a218043198f7f0d613f6668886972792307a7bfc889111e2bcc5328d712949279670089eb1efd223610380ad0dce1d2434486a12a7627ac356888f14ca52944f293ea85b302b489280ad05b2223437384b9040e148c2939291023241a43a04f7f83ae1ab4447888714ca28cc8f293ea85b302b416c91249103180c44049019462011c38a81eb0b9d0b66103888d09721b9c2938523015a) (q (ReplayFast.packedGroup 6 0x2f4261905891974164a3185171472202e8f089b31f96200210ac21503af04740eb880b132d221683b83789017047440588438c021a7c2c985910dce183c308822310c22542405c11d03ae262c08e81d707361aa44438b7d0ade1a7c32c905907b6507c2c985910dce16cc1118ee5295217fc34b81c700a2086c53d88eb0ebe0ee464d843d277a18cc3d48992900312941ee907d0b5d1ea64c6937f12990e6e03b898e844716cc30c8ee5283e0fa49c241d78cb21a7c1a8821918ee507c3af88b5023638ea08ec077023a075c11189d312e2269c0dc89c10f522f544ec860712b6180403b81b906a2507c4e089a712e2274c2b789df28c2589c3988801004e250c5499619130a02d410e839a900301dc0dc86e70b2220041e485b51aca57d4518842902264054295480180ee06e477e888502362ce4a8095a28f531b9c1a8941f13b201dc4e0856f09660fdc32e8af32976277cb13873110862b4c32284b318ae0f8c491836b130a02f451c8a151a06200443795dd1fa632b21b5c21d0f521a5a111c1d704460dac402c60313290dae11181d704db3dfc354422380ee15bc08e83f703ae0d4413689f113ee180c308891f13a22694a558959175a12cc444888711222cc45198b7d1b2a3f9c05a82231cc6060c4a093451306094c1b5872284db075c354888f14ca09b40ff47a9abce5042136c1d7023a1aa44478a6528ce09b439fca39134909b610a86a9111e299451c826c85bb1d7ca97898684db1aa42b788911b2a22ec1a883f70d520a544438b7d1fce02d425988911b2a28cc4478a05044612743248e6321b619ec0c1836f12b2250412993451305088e82c83e51016203c3b18fd32ba9085603b94a10d5107fe64194de83af075c4cb81d70cb21a7c08e80770b2616442b786e70c3237dc2d981a503423b941678419283e588c4438b7d11961a5c20a841100f60204080946483af0474a0f869f0c32588c11090f6826b579cb11411d80ee075c08e9125037104760eb85930b2215bc373869f0cb2047429785b3026a1d7c3a38b6b03f258149ba8601275104d62d985910d3e507c03b86e7148615742ad91090d2e07fc09a899683ff16cc32c869f10c217dc7de81a52a3104d603b85930b6618fc32c84ff0ade18040e3861b0d52174c016888703d607945be8ffb0e7207fc0d282cf2472519208ec5910d3e164ca0f865903ae01dc2b786e7042a1d7ca11874716d60ca40fc93a30b664dd42fb85ff0c020fbc1d880090a56530c067811d026a2b044cc8997273e44ac5798a7d0de63c8210ac5910d3e164ca0f86590dce088c10a873903f216cc7fd93770d2e47f41f783b10a55088e32c85910d3e21842d985210be908562c8869f283e19640eb86e7038e186c2d994070d2e010c020821503fe06941118009010a31f20ebc5930b2215bc03b835105ba1cd439f8659150e075ca3087a883af4e8c5b3826d1c02075c14a821d04f21ab405a94e88f53589473d42dd8dce0d4403b82dd0d3e1cc435081d728c249420ebcb6704da38040eb940910c629ba16ec3512bce0d4463b875f28c2507ca08875f0dce0b7429583510dce016421e925905cd0b763af86e702261a5c16e8d7a8a43510c7de451793a226f4ab989b08a2b32344de4513834648ea18fc31f0a591226373811906a643a43a7443b8d3e3a7a213c1831bc110667b186ac882f1ab44cb439b86aa05fc68d42d9806a46e20edc6e70d4241120e9c94512e6261c14d8c46839327bc4f5897082ff0d549a540ada9b63684498407780ee07244cb80ad07aa076c0e4817f07361f4c05684b90dce074c10982d90d0a467489d922f0a450b6610987d309721b9c20b922f0aaa066c89d85d50b6a00d416c441789721b9c29383052a89074e34f81d30c3216cc7958acd06490e6e0ed81c902fe12e4373855715d656441cd83050d0a2c1a1cdc6e70972155c8bc808b015a4e9cac889fd21961a7c1f8933d042e4afc83486ac83b702b41ea81c900ee265c0bf86e7015a07c42aa922f03920e64109913b0ab212e42da959d0d261a1403b85570a5e076cab4913f002256849fd906709c2105c13c839b215d105e1a289990ece227c59090a087371a143a4925d0ebd076e0bf86e7015a07c42aa922f03920e64109913b0ab212e42da959d0d26155c03b81db0a5a0c7c6398457084a017c27c84d72b29076e89d8685073214bc03c84e109f2285c20b81970baa00d40f481db073609ec4f583a70e6e0e720edc7450e9e1d7c1c48347035a076a20bcf6107372cbc35643998c3216cc89d431f89123252182d13f02d61d3a104c2c50f5107c625c94ad13c907260bf80ad00ee12e4373820907aa45d41cd87d307320724291831f086247744ec89df0c6a467436b81f0839302b41ea82190dce48bc2aa819b060a0724726841911fa001c26b9498863f05fc10480ad07aa1f4c1cc831f07361b9c8ba82190972148c293916f0232105c02283051c9a1064a854417823217f421d9421112e016447795c50c8a189c48690a48733155c51892fe85a31b9c726420982fe02b403b84b90dce0f54104852f245e155c1cd831f05a2277c4ec86d70c6a1d9c322889f1142340c3ec95e50c62256c21886270a5a44ec08d91dc863f0e6c05683d500ee12e437386a12ad208741a78697298e197c891941085a305fc37380ad07aa) (ReplayFast.packedGroup 6 0x25023a6c60313a1130e13b859109861cba398c9d12332276a397c2770b2201dc283846f937a11bc4e146b38afa459232ec2f1185511be36b89bf122627c44fd86350c8a22244478af31e9628143b38eed0ce615242a5846f1915164613b80630dce1d32168c28913e509de13b82d1293e262a168c0630b2209dc16889a5134e27ec301888f14ca1cfa168c3510dce1d4c18187490d120b4213bc59104ee265403b8591042a06e21b5c21704e2560413c42778d66164402e806100c60d441b589d313b2589c398872f150e579ca0882770c0a181c4da859312b509de1a895e7282219744ec806104ee15f4421895b10c22164af2486192e2256c2598ad32bd2080c32295e51a064184ad34843835e164c81889b484ef0d44af394110cba25c432289230966018462b92551dd20f8c4da859312b609dc50a95e510be41847e98fac84ef0d94849820302f6210c4c2821d1b1209e417680b506f609dc7f34843a386299caf2436b86a2164403080632bce50441b586030c1e18444d9859312b10dae1a880630e62579ca0885dd0c861acc2c886a91112223c5698a0514ca0dac2ed8061123e27444b7857d0af2576c40588431365202e8208a3c86d7164435984b30d52221c5be888f14ca0d4403187312bce50442ee96270e5e190c37384f109da02d41b585db0d5222446ca88bb110e28cc4e8896f1306470c405436baa420daa405c6a9112236548f0888f140a018440588438b26256439ad06121b51cc61a880610dce1d3c34386890fba0b44186830b21760162359c0770b2226fc4e089f11785197610c830905a1164e3138d3929fd15b600485b70ada17fa2c8c0630dce38140fc86590d3e01842c88009044516463738e0503f21964b18869f00ba2f8c2ff80590adb12fc1d88cb2844716cc940406380ee16442c9806304461f3c3cc44158c2e16cc772422380c616442c9822301b208547214359a0562b7c852422380c6390c03b85910b260d64002869f04462fe49f28347800a006c5068a9d0d65088e2c985910446093c2a987988447164c2c887990b2616441ac800500361a7c9be87352c4d06964fd899481031514444888711222c845698b7d1b2a39c464690591fce169c2d584710445018e03b86e70102018c01287550841018e040856f00ee141c03181a513b206e41a382dd93be1b5c4e089d3277218d48cc924d113e22845c187d920b23bb41f18a74834b018c040856f034a0b7420a84c30c0618444e889db291a25648cc889f114632ec5c18b211b2a32347f386ad0b56022c06980b504f605d43f1894089871aa4444888f14ca2bcca3391991472276a20ad49f01010d1e3a983470606518473d42dd80ee141c48989bd137e27c43228ac507c6527c4e189fb0dae18d44448b2115e63d2c73887670c62152464541a580c601dc040949f026b5024ab689fb181626ca031c08123ee1a7c2c985910ade04d4a1182dd00c6274c4ef86350a8a1bd444f88a31706365468781a50b66289c77241a58c3226d2031c2dd026a196434f8063082a1ab435488431bee06940d08f60882b12cc04091f728462fba031c2dd010247dc32c869f00ee0d942c8856f00c61ab43548601108621847b085b319f10b761cd8135810247dc34f83470ade0b7409a89d313be18d436b85450dea228c6ca8d0f082a26d209ac081068e507c34f859109861ab43548601026a180432c869f10c216cc2fb81a51ec2086487b44c385ba01dc04091f70d3e0d1c1b2856f082a018e4488d951176221c5be8fe720b222245798ad30cb2018c8cc888716fa41641ed84b31fce22446ca89b7208612941ee85af0b66053c81b8eb511c9018e1ed84b30cb226c44ea85b3190e4ab41ee90370a9e018ca6a42dd80ee02048fb869f068e15bc4e080cb1386254c16e84158c3204d216ec6110d5222245798f2705da26f43b385490dae2c8473888911b2a221c519888f140a18d44898365135a3aac63685af0ce608040ba86492116382c1ce9051180e24ec0a78151055e52144be4223829e034c472417f8b32275208ec9d10c1226c2040c11d00ee009432c86990b26164437386170b663e5c0bf96050bee29ec0d281a10ea23ef4a0f9443082a104434b962307a64c1c040808500f60b34a8080fd028215b20ebd0611c5505fe03b80250cb21a643e785930b221b9c30b85b304463e5cb0294c9288629ec25f96390b9a44ec3a88a4f152a3d54608411d80ee1b9c08e81d702fe27640dc8351283e130c30086050c0e0b744da895b0d0a06642e883d32759130e0eb807702fe06e41a8941f138227644e9811d0cba2bcc16e87312c4e46644ef42dd84321b9c34b95e723b9085681089fa82ff075c08e80770ade05fc4f884b30c02180c3078611134a26cc4ac82150d424c5a10ac19913060a24356888716fa22e415f802704d105fe0eb811d0ade085416e84b30d52221c5be84f1016a223c53287bf0d42085c1aa827302fe09ec51c89a5229a256216ec1d7042a12cc03b856f0d52221c5be84f1016a22446ca88bb1112223c5328af3023a164c2c886e71196130c4c0897706a223bc398962723320b72477c6e70432507c34b95e723e1130e354888f14ca28e41fb86a9110e2df44478a05096627444d288b90986127432490db0cf6256410081990c4e0afc55b44c389661aa44438b7d09e2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c44a1895b04320c24a1e809b048a06545218fc886e7018c0fc841903fe01dc0dc83e313b226144d389d306e61e8c3ed883110b221b4af2895b083a25c410c83090f4110764ec8e13136a57944ad89d300ee270425986b300c607e41f1846d134e248c2c9882d0fae3f8c27586011526250c01387410e1a4de4248848710c610a469c851b083a1f7608d93c889d719148308a1509d619ca2c9c06314350dce03b81b906e6164a3d0c1990702091404582bf05be250a2c9c9710612086403b89d9134e274c2c9860712b606641c0824501160afc4a180af01760b7c45a87a1065238522c9c5931b921f7a2c9c9712926094a244c199057e09121b9cad308da01dc0dc89d9134e27044e9892300c61224303860512b626d445d832906e620e470891e486e712cc35991e50fbe1f846ca8a0509662b4caf48b310c8a28548308a3b1fa618dc2d8867906e608aa244c9d90c8a336403b89c115a6274c23689d9096657a43228a391a0621bc4fe43e38cbe12248d4426d87c6164a0ffc41903fe088e402826c83ff10640ff82190612088c30186110e9a27b44d2898312b21ab40cc889107020914596808b057e1cfe16f8940844707fc1848219083227b4358888f14ca1cfc184821913da1ac44478a6514720c2410c89ed00ee1ac4444888f14ca221c5be94f328ce12cc449876d140a2b4c0fc8063123e260c11186b308da1f744f59145119527ae1848219065227f445a8123030223b408d927f03324eba3eec6b111122b4c03186431a9a22d49bc81130d0a28c497f852f1b16326a0ffc41913d61ab44478a6503fe3ae44d241ff883227ac03186ad111e29944438a330fba222456981f903fe180c307861113ee260c4d989590446286e3a088bb8dce1c349bc88630a5e32b428d83bb298d218e94893cc8447197c24480d883ff10644f580630d5a223c53288870fba218c5be888915a628140fc88bb08da088c2598a1b13fa57a40ff4a1b9472260a4fed09f09661acc465ca1506de13ae31b8a3a86df427c7e886728447018c0fc841913d61ab44448ad3111e2814532888714661f7443188bb08da190c3228c83123e260c8e195db142a0dbc0eb8959044626cc386874126f1088e356888915a6576c4438a33238622446ca888f102e088c51e94851f9613ac84e470d8d0a189c69c955084470fdc111870c86df18b4921422386de3f4c11148bb8cbe1224a1948639406490a3eec077137e27c451c441983f2018c373869f08321d4c39ac749168e0cfca9f436b800a28341b5441988321cd44cb47a9842e1f7239ac41913161cd443187a905420a547b188511261218e39a85b303b6018c0fc86e70b3a12fca14805704ed214634f8a070346207c99f8a588f5301dc39a841900c61a7c0fc86e70f52017c0a5835711761d3c321898f12c61ab44478a05129a436c4448ad327ba264caf490608f531a7c13b846d0cae4de49b98329103e1ab4449876d27c62534101837922e2264c0bd88630f51207e0d193748fbb031442847358e6a10644cb47358dce018c0fc84190d3e3afc13b873513d61f744fa473588321cd44c542778b661a7c002805529f2190c30c82768e6b07e4373841900c61a7c75f879912ee264c03b93dd103e1ab44438a3304a6052c4478a050b661a7c37383290e9e190c39a87dd129a184465890db1d9618cc30c85cd20c20eeca7247dd8b66186c69c90dd0fba116239ac14b111e28144448ad312c6576c45d8735129922ee2d9861b1a7211640868a311cbe240240fc41907351f760868a308b2715e482c456d851225da20cc06303f21b9ca6580630d3e07e403b856d06520d4cb1385b30e6e01549b9846d103e1f7416788bb0832274c2c989c0917700b427f92390322157409e9291019e4bea3eec6e72852512a20cc9f309fe0b3c20c8887146622ec3ee88ca93e7183c308895091970b3c01684ff12f225940de9485126e02d497d923927d202640c847dd8832224c3b6888915a627ac37793e3119625b44b38949228a1f749bf48ef830624e2465c9eb0832224c3b693e3110e28cc4448ad3005a38d44658203163e0de48b8817502f648e450a8939147618dc9bf48cba7c6252c4a89145238628547e98a3b077a4ad245dc913137a267c4be89ad12d2254c8ed91c326fe218e31b8a3c903f186ca9247dd9f7618dc8874593934e26144b88c19128516461de8a3c8adb1a7c03186e70e9e195c2b686910b22186428d94fe8b2315b425f869f0dce018c3a786570c8607e4aa682768adb1a7c37380630e9e195c3ee856d0c3216cca2585931df60c922b6c69f0dce018c3a786570c861d240fc82770232149c38582e684ef16cc8d4807521a2001caff96411816129430d888f214a281486d42238d5222244488ad31b2a16c425290612bb6259a0fcc06100ee09dc012865900c61b9c70281f90d3201743e7856d0445130e57a9198886f0a0c4fb42dd911e2994a33427780ee141c13b8591098627644ef86d71382274c49182dd2772466431a85790afa22843b187d9103e10dc7764861804e3212261c07704ee16442618843931e26544cc886313f51cbe9fd852689871cbc25986e704ee0d44891859100ee504426186030c02276c8248731026a18441dd889f12b22c84356827b108626945e3896f0506260c3508c4490870d9452990a12c5a) (ReplayFast.packedGroup 6 0x3c2a0d6d4cd078a4b64023820d0359030607382c5004e188454980c119320fac50d842b07925332060c621058a009c07380c102de062c02b8af907d20294216842b08be4b64ab080469527068410581e095030fac254842894cf29eca5140e794ce039c1628199049a29f696c8a7b87a6371253ac02714ad27ae298857113d5299e01382c501ce295e5f586272b95294e63f8531139906b652781e1073a09ac0d64a4f80c2017410581e100a20e7250dc2c5004e2be4216842b031a117c96c937b008d1d2e03185970e95284e060818b0fc527f6347868b1c9e068c5d949ef8b6618642e649eb9112221c4488ad316fa365465690fd0b4e0eec73548cb857a3d4a45dc62309ee457a441cf8d005a218e05582c309f648ac0824805850a2a020d9c28503651fb67ae8cfc8fbf19144ee47dd896a273a3d1c0c913351e8631482c125d91e164ee8785042a27823c2c0250aae12e482347658432091c90980ab03da011a3a0c9cf1eba14d466b473180c62642397c293065a196c6838b1a8e1b12dc8b346e78dc652ba2f7c557132217a62ba89928b27544435944c382a2094a237cfd9211d1166176938a886f0a1c4a144198336173a1accc99141a0d620a6c61b21b904960a6812520750fbe31c877c87c71a841a7874886d7253c1518936868f18ec3f6426da1aa38aa0fccbe11e4d076e34f86590e8904d62d99384821b46ac4ed4077831653ea031c077026a009434c86170b6607e4136806303b647bc32b810c80c709b403b8135004a16cc30b80630d3207e41b5810d868e58cc08643478b66185c34c807114b21052136c063026a09b403b80250b66185c34c93912a6a0dac0ed801884db01dc09a80250b66185c34c81f9068e043425f84c12a81043603b8135004a1a64136861717ba16cc03186e70a4614b464e8f55021a56c4023436b8d3201dc3e780250dce2fc43aa8ebe868f001cb20431f8c3e323a136c077026a009403186e70ea2548c5a3826d02d6185c2d98ffb2b16116401a8b9a84db09b403b8135004a018c3738751168e1a6420a426d80ee04d401280631c621b9c3a88b472a461a642f78a590bd205ac363831f097e0fbc208839914861162111c11918e507fe2ed89a5136622f44ac41b9877613320bfc08b0fc504d60dc813513be1b5c03b89c128ee274a09ac1b9044609b40ff817f0446018c37383450d421d3c0dc912303f2197c03b93c9275604d20bfc22302fe06e4136c077108505fe03b81b903fe088c283846f04da1b9c19f817f2742130c35686a9086e415a0bfc4b313a227ec0bf888884db08544ed4223837207e40ff834700c61b9cab4865706d609b4111869f07c6151433185450ece227c59086a90c2225341a286e72526068c503869529ae453c1d8906687c707e44c9836b849e0dac2a943478372088c1368347284651dc4c9434784da088c03181ff0d3e06e40fc8d110cae0f8c17e8219083243440038545068d0f8e3738063067e1a7c0fc83e30a8a12cc7eb8f610c3616cc48883bb0b260464331c007068d164e8f185cd083b44ec7aa43e383f2018c3738a03130243444b68119050618d48f186ad0a5e284a1cdc28324850dae1a286e71ad509b60dc81ff13321b9c031869f03f20cfc68891230cae2fe408c866323c5088e373806303fe1a7c03b81b903f226f44e1826d068a55a432b94eb044625a415287a923be1672111c24f00ee1b9c4c785d706ca088c7df92ee84db01dc4e186e700c626f40fc826d131e018c34f81f900ee344417e82190cae1064a75426d92d228d4356898f04471b5c489869f067e032c3a789530c86195c31a861129d6052c7f441ff80ee07fc11189c10372274c4d3836b10622764136884b13be151449185070736227c4508cbb0fb232b436b924d0c6a58321cdc6d70a8a4acc1f141ff844607fc4cb436b93be01dc4e08af32331088e2c9841d00c61c34109839b044601dc0dc81f909661cc435686a904f60dac02f8741132a182c3b28a530e5e253a3b2c60b042e017c03182130d421b9ca14837d27921cbc90c80c3125d1cbe03b86e70e5e066464e90f929a11d064c586ad052a258a1b5c6ad04f6508c3508741042e1d941b587a904e2582413947658d420d5c9a4800521351d06356953d0a8a268c14a896c8e63164c20e81b900ee1d94444472f842e0a9c8c38beb0d221cba386c39b0372088c0fc80630dce164c350875f168e1d249a48357068e15148684593837210744cc439b8736107611186a10372018c373834f26351066373811906a60b921f1c6d70dea57543c243738512490a111c0770372088c1b9860313e226944c18f3b0e610dce03b81b90d52222457982230a0e11bc5e18730844706e40ff8223131509de9c089108447264c03b898f133225dc79d919883ff1b9c0dc875f00c61a7c5a381f9110609da0dcd49f044601dc0fc81ff0d4210640dc806325ea0f8c246821d0dce546c20e422388320dcc111451ba45213ae3018a2e86e710640ff834f0bba08541b9441d8d2e1f74296437383f2018c97a865f08da1234321834f00ee26fc4e889a5295625bc3568373083a22245698077137e183c30889b31176256220ec6ad11122b4caed888f140a247c46543738d5a22446ca95d50a5e50aa0ffc41900ee07fc0dc8985134e07e403183e306e609ec4f78287050a)) (q (ReplayFast.packedGroup 6 0x41a684e90d120d24cb47c891a90d5a221c56392d6a13b41a4323932ca137001c00291072a09423e36d8ec0a0fb3fc483bc8e50b5541a683390689f9f14c425a8fcea0d33e448d486a900c624648b58888a0cf3e448d48007000a006c50686010c0603642d9869f0bf541267c88853235140ee5f78852a06f018c36f89189f233e448684c518c0a0f84628503187c245627d3ce450b0a3e9a810c4b70dba16146df4f919f22408406c4f91a076018c48c85710d3240c4aff8007000a006c00a8c99141a175c8248eeb09fa13dc81b91e7001601d4298875515e240ac8978897229e3e4281bd03b00c624640038005206257fc27b800b0a6213f48f38571096e32645068cd7206d412681886232bfd40de6259036a07740c4aff8005000e4cb483480d90c964cb40028007206257fc83486db01b215ec00d801520ce1c7430088ad1dd632ec5c184fd207641248f38cbd23e541a630e9548a0cf4cb42bd90578db6376a824c007000a006c00a84b3001613dc3118eeaa07732645068a992056001c002801b002a188c3998eeb23ce13dc00580250dfa246281bc897153240aa818d02101b2181481893f7265940c681080d900c6475c48c5021800e001400d869b082940561a2826e8aa7154c4234ff9817636ec9648ff8a02715c466b50099ac23122583c32d04fa2c1a7fdc20310092ec645d88e2970316148894853800e001400a8a0d0d5a1aa413d8601176201d414f829510a62e048154bb18d522ec44fd80d89763180413d8007000a005464c8a0d1ff6214c0ef9111176240ac141836d112d3fee00380051f7e0a3481588970d464ca20bcc1790b4d3f5e56495ce89cf221c5198ac70db6222414182571abe139c38e451b800a001c19688970d461a7406c851b23513f4e3ad86ca9fa303244cc4d6593aa2c7c6b24d7b9af627527e5d4e90d590b86173868f05c13f264e2854513c53eb610b91869eff15d46254f45811e13223c3c6dd0f0e1c7279dc329253d3c8634d85b31f2e3c4680985fa9e1700a42174de58c9637944fd4f038d121a1415c91868fd31a2434380ab0fd13bf6232824b2796136c2b24efb8d3a2d7a6a3cd470d513afe04580a90992271275cc69d056a21c275ac9cf242241bca57942695ef2bdc3554ea189760f3c27180350ba53a7e48b806312553a4636c8e7a9d1f15ec2b88e7b9312018c4bf4e798dd24022735c9831312192c6bcc5750dba1c725efcbdf1af1398e30284a5003e060c2d88e5f909a1ef45bd4e3b8c96181471d4e438ca238ee92b8b749c7311942b44e358f9e25da70ac0410ad138163e78f5c9c03278c2ba89cc9bc326643e789cc9af735ec4a24741939e12dc3a04d7b935235ec4c34dc9a2b60fc4aa990ec87e30fc45f1805b2465371e79689e29b5f01fc98a4da1a9aa261a6cbd4b5163135ee4f193c51b7635ea6c5d4b5171535eea5a8b889ad738747ee4d65928a26a44c389e3139a060c2ba8da31755353625989bc9a8715ec5a48aa320b1347e2c290589a3754440318c9a9a23439c12c4cd9a98a266a12cd4a704b132764bf832d1341326e2598ea0992b26a429d899e9917267c0c1893a98fb11940234c739fe6278caad871c98c34fcc8d64c5f913e20fc4b286d50e3a14d425b850d0a16041c62f82ed0c5e1bea62fc24f1dbe0864390832905c131365c4832d1c7222b25e9c6eb17a531164c0857512fd2eee372925917760b92615d4c50e3d307ea678046982313ec25e948697e31e8c4e74bdf90222df49164bd58336011a5ddc22104712e9e1ea84f71e0613925b5c3db1f2d2d9e27d90e2968311843489046965f14dcb0f4b1f98fe27344ea853113852c1e17895ae95bf06f462f82de959b0f6c5a04ac59f3e068c1b6861f01da084255bc4b7196d2a763728d9694f7266c4bb899312c63d1449a4a75aaa6110252bc1710b2d282eaf795ea8033009c1628a93141613e400c4a0b885a040c1f49324803316cc00c869f0692581200cd5ef032a009c1628a932bae48cc19e8018832b16cc5a68a070686282a00cc0191cd2009c52985b3058a2a4c0608363031605bc0b9816b01f6022c02b8099008e284c1e9842907b60f4c2d989ef233a11a42928f5d032a22244558d1713c2512435641959eba2b4c4cd89931a2e039c45689bb170643f200cc027058a2a4c1c681e12bbe2834081834909fa1d640cb85b31426065400c8a5387d20f242144a13808e28c47484195858a026450940c18182294c0238a7b032912a634986950771102e04d8386878b270c4e685311741065606082c5004e0f140ca8a9d058a29d2060c0c1058a02940c687e2878b030416280270c4e572c10b834324ba461a1bfc2c5004e31820cac2c5004e065404d8a56832b189c01382c5032a13e406081992b96577c205945f06fe549a0cac027032a0f143138eea878b189c0608209004e0b14080809b032a062c00d83e9000e102cae54195956e0f14013862107d610b42548047032a0834aef4ab78182009c1628101153b026c31395cb2792085c23545978b2e018c2cd4a53832a083431395de943711a42b243c5858a02940d6c18d15f1030631380c08007018c00140e78966294c26440e3918e35bc65440c1858a038c06080c5004e572a071c0c1058a009c52b80c101ce0b14013809b014a038ca6681ad08560f9c64c80cf0416) (q (ReplayFast.packedGroup 6 0xa41908757021e01e4518824725fe0aac36086c30a5e15942308465085e146474b8dd7115a22c45c18d031b2a367428b483d84322a72406cb6509911ade15582468767006c3a887af1eba0c843ab831504320c24372880d09360ecc4d089a50b66590c043807d1a8a091c19482ab11922a8ca07449b8642006c10c8309097a028c693824703361b0c73384de87671b941848219062a20f4372830904320c5400d87570ea20c843d78f5d101a227400482ab0d821adc1d9849b1e420ca409a8087116920364eb89cf1356251c4ee84b70b662034b2189c500fa14c41238cd705562622406c4bd0146091c15586c31312137c2978cd68f5f0c8400d875101920d649488b391fb64e9a24dcc9b0936271c49f89811d7a232224dcc9b093624f44dd8ff912fd126e36e88c9115a22ac45888b3170620ec6ca876d09da13c405a810912763b444df928712fa4c8c4a94109a3c214c465495d50a1a11c408487af101a32ac1f243b3928227744df89831ff22742190c01b04320c241d982470d860c821d9c3090432211c18a86e526390c8618a830904322274014849b25fe211c3e7801b0ea21d5c372824707020aac36086b70b961704190869709620ecc7ae8f2108563a5c7d193bf29ce375a423c49b25fe006c1848a310c7a02ac3b283810d86172c27247f193ae198e4ee856b137117f64a089d1191226ca273c4dd09be119c2fe449b80361d4410c83090dca0d648cf4387a4fa17321acc55701910c5610c8309058647fc12387cf014a026c18a432180b6016402b8f90862b086418486e524de177206ccf591dd502e62868075820e0ba202ac84b109220ec563913c80370c2437287110e2628c409d9266802b3e641d985fa801728c42e38e22800f0c643884005800a001c00d8015214a002c06c8055265a0d6434f90670b6623ac99a86430c3257fc05c80751fb2223c50288bd21a102e600380050172225402a932d0dc2002c06c869f003616cc99a86192bfe23ac321906706b200547c891a9070e1d4c86884a521c218cc387871115c60c542328cf48173002c06c800700aa4cb434f8005003616cc99a86192bfe23ac321906700c6246450686df06b200548528f9123521fc464c88530c6a198c9518321111e221c099844d093628145be8cb1147601d450a84b70b0e13c405e80b9112e479c157901480ab3e448d48853110e2b1c0028a0d000e326400580d9108e3e448d488530e32002c06c80550c8e38b435184e723e538b600580d90b6651c2273cf9109ce46a23ccc54d0c7238ba02acf912352214c4438ac71c1e015438c866080ab40ac003832900ea1e6417e8e2d0016036481d80550d160b8a81dc00720560ca403a879905fa38b478048478db6191c4234fd99f221ab48d448478e3e211c194832d112e483435182789ecf3f642634827812248da005cf9123520054852860b0d52223c532800b265a00548528f91104e46a21acc015214a3e448d48c99000e2834002829f06b201d228dc6451a09002e00380050a36002c0318919096a00548528f912352182c6dbcd770d512fe6022819c96571aa464888888aa7223c53292648a373e448d4851b17f2214c84e88888a3700548528f912352182c28d8075053e1ac44478a652bc9146e003800504721b8400a90a51f2246a464c87530c8a243444b8345232d0d6613d828d202a225a0acc69f206d00567b3851b265a001c0028f9123521ab42a988871466005484d906923ca01d200acf67000e00140ac800b0a364cb403189191f2246a4815819906b247cc00a86850d121a7c6f480d923ce12dc05d8b9d165657fa5cec609173a36da00aca0d000e001400d903701b23e448d48853111e299400a86271c2657fa00ac88706b247cc81581991ece001c002909b002a28340ef82bf24ee479a81bc61b0b6617ea1acc51b265a06bc1ac4f678a364cb48348075035e3e448d48007000a0a2414a8359112d056628d932d00c624640ac853121a1056628d932d000e00142a98007000a211c0038f671c5a40ac83480751f2246a414481590a364cb40318919096a001467f86ad011622244438b7d19222254184943d197a479a7b3c51b265a018c48c86df0a364cb4834807500c6246484d84b5238d056628d932d000e00142a98f91235241a403a82890d5a224c3b688890a364cb40318919096a33fc84d8f6706ee04a40a990370a364cb40318919000e00143f8903b02b228f281dc51b265a018c2c18918a06f146c81b932c9ecf146c996806312321b7c28d932d00c6246425a8f91235241a403a828919fe04bc35688892076426c00380050fe242bc2c18159896a2b4c263883b088e143c6ae81591ecd42be1448cff025e1ab44438a330fe24794887503b8a364cb40318919096a3e448d486d920754286518830d05c5426e194851b265a018c00380052142225437090af21361e621acc6a106b142be28d932d00c6246436f851b265a41a403a8f9123520a540318919096e48f2850cf912352214c444851b265a427603191771231426e0038005205638b4175811f060e0b8a824c2951635146e83480751932001c50680052136225c824832904de211c153920d205609e435180d90c96146a84dd06900ea0cb4824c761209141a6003800520d22f1c42350699f2246a40038005205641a4141909b112d) (ReplayFast.packedGroup 6 0x25825a9c0d316a633c44c14b538f9e034c3c586810b42158c18a852f19fa243c4d7899d12f6259c34e821d056a2d4c426884b109232ec5c18ac7191a231c05a878704e60d3c4dc4b539dd232a424e95d5094628f2069c78b0b421f3c2b183150a5e034c6128c9b1cd231441658b53135e267489489b90d3257e25a9c24f1d621a643f689dd2a862d4a628c9c713a231444d84c3598062b4c4258c4b276d3096069824f0f161a042d087cf0ac60c54372852f193623cc7ba9123126224dc49e912919fa294449c86290f9e24f434c86c904f630d419486df184930d63e785630d321b9461a4f7592de44bc4a040d3849e1e2c34085a10f9e158c18a86e50a5e175c34d861f1dae1b1c165850101a644f47a195230cae165c0b685630dca34fc17585b707d21a542fd8f75038a12ac529513d86a60d440028657168e44b6247937ca2473ffc66b896491e725b4896893e81a71f3c64d911b2002034c4b688f3127d034e36e80d3171222b445588b1170620ec6ca810909d940064b589a1138e312c49e4e75939e12d488d47ab86a60d44002478b8d0216843e7899f0f161eac6f6c69b0c3e3b5c36382cb0a0137364d689bb137a326c6558d6f17e51eae3d5897d19e31a7473a47ab8f9e158c18a86810b42267c4df87ab06521b9419689c50d3230d6a918c7715bb124c89f85968f1726f42978e69243e24ec3c5897c8f5726ec36f89bd12d21eac34c869d138a326c4be8c4d170e3b4473489ac8f5739d43d5897c902b3c8c2d347ab93761b7c3d5893b1cd226b464d8cb88f5726f4297878b9936335a340c7cf1eda15bc2d087cf0ac60c54372852f1c0a1a646ee83e30e92190c0fe832906a60014236865719361eac869896d13022744340878b1c2229940de8e13127e39a44d847ab99363dbc3d595f90ae224f23d5c0d115ba18a4364827b0122300c678882d15a6060c3d5876d1096205406d4add9bda20b45698add0f561db442590011b9a30d4869887c9b9b373449e4c3599e230d40c1881582ba20549ae85b099e333c44d05001926225b44b2912512cd37b6ac1912311fe25bc498896d12d625944b38605094a15dc9b28ded109a213c3d28d03140a34b44059001011e0ff61fe84cca247448c60195e9127a24e44a088f70aee18146b4886d101544ce4eb89ab224b12946f6512389920244afc893e8b431f3c2b183150a5e032c163830311361d5c23492e515f615941948339067e05041d3820116a6448c4e7896b138e25fc7ae864b18a622bc50285a1135e39a4897893ca2471f3c2978563062a032c3ab8afb113611a418192e506520cfc5a984b52246275c869864b1eba33da891c7cf0ac61d5c44d846906064b9419f8f5d0196448c06887cf0a5e158c18a8757113611a418192e506520cfc19c9125115a44cc895ca5112e9449606884b519762e0c65e9582a247032c25a87cf0a5e158c18a875715f6226c234830325ca0ca419f8b532246251c2ba8904a247032c3e7852f0ac60c543ab8afb113611a418192e506520cfc5a98e691eba448c456912b106a29947099124a2671b743238726a25748b4892cc531371448e25a91ce96a727444e4896f13ba15d436e8721115a22c465d8d950dfa343c5a989409a7715d469d456785ca159c09d8046a227028402b5111a7fa2fd2639cc7313b544264e289bd13763aac70151078b662efc2e78467241d3426a2b818e8423084402e8d088147028c02b50f98b9e17340cd83d7008d12f625e84bb00ad43b6ab78004a1d3401477244cb8c36132a873c6f513c5438e7918678a1ab3aac2d350d1867a0b8a85dc33d000942be18880a5271d12a6189938f0952029451850a58bea55ecafe4ab1828a4e3a205c6930b6e102c5da44a986260ae4254821b156142762fb95350cc112a6189938f0952016c98c861b05722d6c345868f230d12a630d84a89c7b130425f805689533c0c2544cb392fe14c44c04c1f9ebe1c72254c63d0e021d4c60f805b057218cca51808b0952132e2d99186895337140cc86930432085c10d8e3d09520f24a2195fc89531a54349805f2aa640141f68cb30bea12a47ae8c9b132e190c1dd83c90056078c100909d0996345a84ec9471312271414780bb1f95132e45688af197628142658eab0cf138f6349821b2ab1307e34d861f00b1016e02d832508ce371202cc75715e1015e02b8058864b0ae47a992d9183d016e30d868904361a4c19283cf1b89016602d80590009294668d8e3d14a2317284dc9c50a76273a834c9c10a76272a833c44d1c5540ee4ef8a2913c140ae3aa8ab29fb3530c9cd852a9eb335a44554ebd80124d1a716c4b5196d36764648aa31c89349e9179444993326ac03189a08a270d541ab85130009034e4cf84b3126e15ec36e853101a621344248cbb17062b1c6018e45281e1c8494e896481a71b742bd80d311622fd2069c9370af6267c29885ab09662b7441b8c031c8a2594069840913520c544c54c85857e009c313819908d632145df868904360f241924b9ba45e536259cc1bf177d2a7631288c2941b189c5ab48eb894a14d484c48b59eae262244bc6130f7e2dea44ac4651735214e47b88fb124639a448748478cd20dea28cd4550e8e124c3a4449b857a2b6a1d9c46709b90c860308360862b20f43d7849b00360c543a883b30bae3d741848219113a)))) (q (q (ReplayFast.packedGroup 6 0x273a61cc955127a25fc61c89c88113022402b4e41804a14ac293848b088216dc7204ddd8e8e05cc6ee47dd8fba27128f8cc9b0f19225644a870ea18f1ba434c875525f12cfe17e894c8acf10f402b416188d200d42b3401792ae252414d892f1ec63d8413d91f102c2018c4af894d043a15ec00b895d060622a47808119023605d4061895100c6257c2bd86db1bca2564a8990c727560012061cc0b167e2db200bc95704f63d847b18949053624bc0b0806312be47c44a6821d0af61b546f289590d46544c71f92dd000a030c8639565002e28648ff8545079e254a8ffcd2b275625420b0c161043a25320b0c95712aa15c48f891ff109a48344ae894d06060582915c7530d421b8453b8e3f244b45143a3416192aa15c44548f0102ea05842d58b6d010e01e4297853112a24bf44a9520d913e213429a86d90b561be40ba82ed1e0225328ffcb831642231c4fd80b512b21a8c13951fd8c0607e2780c21d073a3c0402082e105c61a0c3758e3f25ba030c08f4f01843a4bac7808270a3e71a8c0d451f186722532788cf110be933ee67d91249c470afc71151ef99563c8e79188bc82f305e42d548058c0e201284bc83b212d286e3898a1b0e213dbe7b7857b23d7018c4ba4ed59daa31d28f3c21d12c5478e164803ea3bf1a643a88feca39f0f6c8e751dd81763e9a67ec57119f93f460318fd091df16cc1608199029a078c0f488eea3b72c7c46e51d7906a2994a52515592ae225e14e801f112d23be0cc9154870f23bc4ce422d818608b41c3805686e3188c61786850d1210647ba831b06e1473e3218f96918b3d7446251cd8c4a323a8e3c2bd2535470605d8cef99de1c328ddc6e512c546e610d8056a353029415482469dfb3bf438a409f813e015a20cc63f0831467eadd88aca337069c290517f8b663ef434d86c9059a3fac79083d907da510a45ec613117945de3098cb08cb7196c4be517598ea352c3e351678aea50c28b2c0b51f4d45663708751229f548c56e8746a28b124c2cb513d9a96345a895c7570d9d448e34286891055435655195cea1532f54122500194a60fa425584871f2d0dc616183709ff30e841d381f5041d3dd63118a129ceb185c8ce4e558442015a702c48f02e20012063c0c700ad37b62e184e29b57278c4eb89cf1b8e3b9c698cd3319552ef66f98fbc8a4354d429085fa96bb275c5de89cf0ae213143ab8d31137236ac367895f16ba277430688c496bb185c5ae8aa89b5726e434d91c113b934c65de89cf0ae214c425a84c50eae188c2d08d311566257c34d89dd2bca217c41b8c5d059219c2698c623145a2bc4559912a98b742a437a4c598eb61b22190c05f06412eee4b5896512ea25844b485850a7634c25c0c2ad16112b7e053814709bd2b1627d82c301520402528c2c915b5238645e89aa91bb4494309884d0f7a4a32419c56312e91fb63f687858a62273a340cda724591686314856312ea16844e292c509ee57c43ab883311ce1b343438681004e237402f8dab11c21372340c5a1138a13dc314883311ce158c4ba95f10eae26ac9628989128e1e1434048338ac625d42d089c5258a262431484f72be21d5c4d589d70596251c4cd8681284e41bc1e883c7011640d456f878b86522eea340c9d70306273c7ae84b70e1a335c41c8b830a6e384442691c32be516862b1897513ae13142d082b505960b1c4c489471356024456f80bb19b23814b0c45a1898a1e8c2628d1b0c52158c4ba89d7139e3d7429885a1135600fc3ab869d1cd229422d0c4c506ca168401289cf0d02064c05a878b09e1064e27e80270c524fa472a80090326017c1fa8eea8d03273c4eb8531098a39d22d0c4c50ed6275c2b1911b0a622fc22b1c3151335042686a89bc81a70ca4a7a40558f9e158c069870b0ea2168418a86e50a5e3d7464d8ac522362e04084899f137a26ec49d8cd7030601544be41099eba4004084893f180a209456395c91ead042636e8681115a22ac4588cbb170620ec6ca8c0509da24dc48281088d033d5c46483290d02093c1968b528d031a044bc94f51fdd1a066258681056a20cc32589409703326c4b4893112da25ac4b28ff90306258402ac5ab043a0152562c7cf1936158c06987511eba168418a852f05962b144b6896b12ca25d45c08bab1eae23244b09003184b0ca44194b81915a22c45c18d9509e2343c2d580b518b6259a562c2cb0f9e158c06987511eba14bc5628b810ed630944de89c51b3e26b2612c61f0f9e158c06987511eba1c1c2d0852f184a16cc62c912313393166687884d197631625c0cac50f9e158c069870b0ea21684372852f170230946f695b90d123dd26f6cf5d1bda448c3f689c9130644a44ee5123935e25ec89489b886c30ba4171816b06c13dd61658629004e13f46d5805f00c20d8491c958f05c936aeaaf92249703267c4dd897d17022712562c7cf1936158c06987511eba1684297869d043a51e4adc8ac51b5637344df4dab9eba36ac86989d7136236fc4e84dab9eea27244d98dab13b93dd667e8905137137b64d1899d19fa2692562c2cb158931463258f56984b271c4d1898113ae2e0613e8b8096a725944bc912f126d1e2e6b488308d0325fc4b08933096a312a069c0d30d0233c44c0468181a61e2c34085a10f9e158c18a852f184a37b45a94c259cd2487c4998979228e) (ReplayFast.packedGroup 6 0x3a4c636517f93aa26a40c18944a2f331bc658899ca2b726c44d7893912f626748a4c535202522e645c94ef09e22fcc05d8938a2873a6449b894f051625e287ac6071c5543be9ca89be83eb0e9c0fa83a0a1d3181c4aa50a59f92275a565c9e32ab62b2c4fd459b9f3e166c5544d2f93364ffca6e857b0dea228c6ca889f131e34bc49a509980c6265c83bcfeb10ba1d6a837d535042141165ff89409bbf192c4ea89b71f3a377a7c9c99b131a38ec4c94e8f8c0e18144ad8ec3136904460888056948f027c1234a038966291c35646ff8dee3c1c37f8fc9140539062598b0e9ba712cc6e986ac846f0f2411b4b5b86262d6c38881451461387e23483a1073e05040f480469c2f0c4c254871090131b8497984690e21061682c85ab0b4e061423887b310120f926f8c6850d2648620fac1f5261d304637080a925e60aec95c90f51ccd2b162d9861b0952437210dc05b0299033e05482c309f600b44318d41158a058c60880cf04360f5c88095ad0491304656282c309f635040b18c11019d372605494969a7714d469d4d438db212d489884989a7314d46a84c55a04e0f543838a31014e1392601c57b104a2b4c65d8ac7161e212c7388e6f20ed2f8e30b8f7917571a6c55495f90c2e13ec5ca917e95d71a6c8a14ad7a33e2eaa53ac1732c09207640e8ad7180914b601286cd0c0212e4008806306b2238c0e384dd0a5e14b44f189dd1372275c31a84a5281514b636680250972071c26e852f0c0200441ac852d13a2275461986351c3d14b601284b9038e1374323852f00220d64296860113b63ecc521c635213114b60318601002230cc53288af0a591fc631a86628f5f02a488c46e7858212e450084fb0152489c344943d21de092203cc07900ad1afe1ee90508b370b1c3ad452d8af64442110c6931c2e08821c6cbcd071a4c9a260d257126625841498978844725941968974822f3a3c4c0408589720214296944f268d03263758222814313ec1658f9e810b1304004805f022d0046008855b0aba290c05080250d36018c06486e30c2e16cc31f85cd0b3658cc34b86bf2c66018c04283a92b1257f2042d63314ea015c042852c8d7f50748028005279e57f42fb83a929ae069a330c3a7073e05948d045bf8c2e10622cdc5b31a71159e4d589d712be3e4c4dc43f19326262c4a6898d0c8e383c6a588bc87631a6c905431d856a3e7a008c01109820284012869b00c6032437185b3208a590c34b80850a562bac7208fdb008639d2008c0a1004a004430b82210d361b8cb19903f0a4640142cb42218b6e015a0f3cc551a85004605080250d36018c0f385670021079e0509634802300448ad83f114e900462468661002201745f1963881431b8c03183590972155c1108e7703ce509c8bc84fb0d7e13dc35a94c308620c7438a8633146218fc05580a1149a15bca0e93cf1b921fc432392d117e90c760f39427044245e473b86bf0eae1c242ea8239828607ac121831c83cf088473b87570aae1b8c03186e7271a41bc27d86bf0d8613dc35a806500560f5c1d882391dc604e418e890103d6079c34981e32432452211cc5570dc64e341e784b90e2a16fc11c8a308763155c25c86e3079e0f5c2d9890104731a5c088823884431b8c3d785570972018c1d884fb180645e44f29035223a166c6f8822123b20b82110c5570dc60882601c6e30aae42921d8c6e30aae43a21acc67f0da6300c03193fd284a0c543e783590972498427d84f707621b6c9df856f0a464a44a2789e4a4c3300c03193fd284a0d6436987cf21d312e426e90a5a71a044c1eb8a3124c1428636d89aa99ab1b6c4ba43b19806018ca1287cf09724ff41ac83150da652cc6018063284a1f3c25c93fd0da61a6c66a83590d7e088402b85b70d2e0ec41d4944f2aea40fc87443b180ae16dc25c806322f242941d88fd8844312e4031811b04424a4488e859b1be20baa66ace770f9d300e369867f0d4e1b6c95d928520620c543a8841b1806076c2b78cd514061b7c4b589a12142187ca7a929d2be225fc49e9271030626ec94084a51c114a761658ed699ab1b7c95d86d3250a40c43a88c0303b60d3c2b7841b062a25ac4d0897f214209f476b82cb162a33520edd523168e076c1a98004a50316bc6b78cbca4e31d44b0850a188361d4418a861723f616cc8bf8fbd043a0d3c8508894a0631b5c9384c0398064aec18a86df12d61b4c94286990ea201fc4bf841b134209f44e48a0320622a94940503192fe27243a88699227240c2601d2bb250a106c36f89a10d321d444e489bb061a300a94dc2ed05c147ee9288e670c7e47ea818cfb5162a45644d783290c0a40c2186c05524a101fe10e834f07c61d1c249913f232e3624175830d00fe047a601c6df12aa1b5c4e6831512d619fcaf2885924a22b4c501852f2502300c944cfed12794a1636d86df139d4a0636f864524ff26bc4aa8d8111793a162eb896512ea400c74245918b223f7293ecc7f25122f6293bd277126e51444985277a4ee0a5c149894ea4ef259414e8948a4e31b7c4e648eb8db223aa937cae912ad1e163c289c4a4cb53f44a04c27984e25b292bd3652b662592928c6e524a1491e4c8898f126a1bf44b1523b87763ef291cc435248d2b660488ad8a46f272425a89bea467255425a8952987312dc61c89aea41b12dc4bf51ff896e)) (q (ReplayFast.packedGroup 6 0x36545868a3c99fb0fdc4c9864f19fa58f476591bf10d533f64c9857f094a09040508935030646fc9634b4f898a264c29893772a2d2c362c0961c8da34ddc4cc43718b1a2c32120c241131e00944c88cfd169e188c12080251322263c1b889350da2262c4c981831a72266c6d1884d109632ec5c18af3248e15c4a328d910ea256da6d1c241004a26444c986d113160dc49ae4d398aea368c9b14bcf980a292462846d186e2090401289930da209ec15882bd12ee491c4128a331b751b46120898f06e224d44c98b4f0c4600944c889951186266c7ae908918a10dc669c8b4f09fa188c4c58bcf13263c2c4b18c2f05860dc434c875b0da13c2e4a68b4f0482263c0128991096a26549b2942315d13ac6a9b8d509a9332444554cfd8a62264a5a7c993131a09044c7802513221cc44ca4aa58a62343c4258af326591cc62988cfc84832654120894d154a3524158899317622d3c49a87311319391e3118b569a93262c6a4898d13262a94120894d132a391c4cd8f931e162662723c3e100c626445ef90fd126a2e0c7c4884d0ea232ac29a89989a932a94120873309ee0f5431180291df62fe6217842b09062c961ea95f509562fe42ea4aa5848226545928aa509ee2ec41ea862324122d06217842b090657d42558b4116ad2a964a68aa512ed1cc69bd8bdf0e612c964ca8241129a181c4bb8963164a266c3258da9131634e40148e4709ee29ec1ea86230eae10bc90d8999092e18d46a44e47932a2c949bd4d39969e264a592c241129a25dc4b1827f00c6264459287510eaa2664a1189932a6e34e2592c699048225344bb896304fe26543038a7b131a2c9498183e10c8a391c7ec832922b12c9653d898d048225344bb8b2513292a964c680cf164929ee45d8aa484834e4c53d82c112c60b2c49a82c7131625dc4c98d8b0306266c1208063132212dc2b88cd7250214d42528999131a1d445524a7b932629ec5d893931d62018c34c8a9d0ea226447c692909d634dec4ca4a7b976226349c98625132a3ac43688699224613ec1f08a7aa7271a749628f8d131a4e4c4c9899b0af626544c683e116532ca46ac539f9f5a2fac9cdc5b501454e5629a8cd0a727264c67882b5132a018c54e8751132249c49c2cd6f245936eea53825699a315c4668922c9b1736ec6c5537f89fa4d72528c4fd14a12d3e164899526fe263c0128991270a266c34c88c3145a18044c68571169e55ca9c2c9910a620b243258f5f0aea3eac38e898d115619c4579875727034cb44cc537f859226549818bb126f7266c4c68f93133240849bbc0111321405e27d86cc979f0b2c9bb8bcf0d32405a9bbc99326ee26444cc853511b24dec4cd869926ee26444c98995170656e4916898ca6f726644c9937713220b2c38c936326f622ac27d8af3265a263a5e7c99b13264ddc4c882cb132a4d8c4568b83245a26345d88371179d4dde4ca937700494dee3ad95f6a6ef018c165801113322ec47c953718dce0092785c011132626444ca894d0c0e080c3259363115e281433d8ecb092e188c39984f707aa3c2a9b2c225132a0d94012899123be266c7af9363115a2e0c5e7894d0e660a449c98976a6c73d7c2ba950c979f263c27e95ab05961a640c98bcf13354d7649a818317414d2e25b921ca6931c64a12534796fa2b1c359867f1d814d160d186a3021e09e29a0c731133511fe23f8c06a67746e41255335aa5a4a1a996c5310ecd36464cc84b5132614d4263840907ee1b6448386f91b221bd2047c08f19fd4cae356888915e615346e984531c5d4ca6959879918522334329871e9cdb0cbc73653258b02004c2d552758b0249d298ec61b263706549495319816a231a95dd2bb00c6509298bc0a309c54c5602d90dca60b0ab44fe52fd89be087c04e52fb932e1bac4e586e913c243fc45684b70da61e3297cc2b313f94bbe31a864711d54bb681a82e0a5d73bb428486f4899f1d4437084ce8bcf179c974c4bd0d2d4a5e25289d49f67185c7d989d0a3534a3c888d12512ad317e2bd8c5e9bbf377c4f1407f80c601fa073c4c501cd3f66a11929687b312f41ec4e8f8e3244426d9c57b1b65365e3018e8e973712e45cd47419b2e1d026a3c5451a8d0c160b6830496e7181c5b94d3f8d2a3f6208ac1151a7d403671e94829a4f085c8d444bf8972349a1e0c4bf0781286625f8a18843f12ec806410fa68202c202bc10f00ad045608a80568133026402b409d813a015a04dc09b00ad046e08d805680f701ec02b4087810e015a03ec07d00ad02c610f80568107020c02b4009801202c208fc009023d4a36946895ca5cb0a748a64e63853a398a946d28d136d4b5e49d893d09322512969c9550a76254a86fc94512ba437c4db52d18a76263a64acc9513414b2629895d28a7312d429c83bd1ba9112e25a853908963752507c027141d4a8e2c380bd1fcd4a7e4e6857113a9493e92789ce98e73804639524f9392271c4d7864b249d4a4625b857111722e0c426927122b626da938c571094a32ac2d7853522fd49864e789c91c7626ba92bc991126a14d4809c4b7202545264b5896112da25948a48930a417022c2044cd3a6c627223f0cc9b139a261ca2089450fc202ec2c28cd2a3b352744f14223844625828d0c62312de26947d9917d1d2645026c7c96b139a25fc6c789a087b30f641d68fbca33f) (q (ReplayFast.packedGroup 6 0xe322dfc38d148e06444bb8733126a090430e8ab3131600442df8990871b0904523861d032225dc1c6899b2056262c031899128462664399893501ba263c4c98b431df6258c5cac09124f92d0e1208a470c3a06444bb838d133640ac4c580631322508c4cc85b301ba263c237937f154b48c4425438da8462664523819112ee1ccc49a82410b66187406e898f08de241c4c993dd246215ec9458831109616ac5a492951fe20e32523ca47133626342378bab1325291e0318991131a03744c78993148e2a944cc4a47832225dc06e82410ea2185c6348aa88b7f06444bb80dd131e11bcadb8963132615c48a343f18e66185c2df821705563eb47ba802900860c6c8008a46871b060c5bc41918482185c120869b071a06441f88af0832303744c78191126a529c23789630502356c60243f18322529c1c680dd131e1d544cd8ed513250e364c5838d032311bc120869b0322258c5ca82c32c7626344c983f116861d444cd8bab8af6367a5a1c99301ba263c4cc875b00c62644552c57115490fc625282410d3603744c7846f007e1d544cc94231336462418fc84b0b6648c20c8c2410d3606444cc91e301ba263c4c581911332093c1208bab00221d444c889932252266a0c8c6ef284603744c7846f048216cc0c8885d0592264c4c688c3094a266c918884b231106463779423044a11bc4c5953717b503764c98191063e00a44a6824107e2262c49a80dd08de2c9446e898c863f09042d9861707e2262c0c8893508de1a6c4c9831f12ee4b140d1881f056a00ac83746bf897a3eba1f8c191126a03744b1824107e21d5c57d894d052e00444c886171566264c4bb94a719dd0fc60c8846f04821a6c4cc899307e20b1c8fa88e71336263435f84a52312207c42486431b490fc61208617132616cc0c8893501ba11bc4a68029164a2634b1e83f1003e1294815899b231221347de8e1d0776103a592c61709ee0f54215842f07d62c921f8c98d12ee26640c8893508de264c1f8899b00c626446558a999ade1c321f8c98d0d7e064612084fb03220adc9834191848202844a680dd12c611bc4bb827f07e2217454c824107e221744c588770ea2264c0c8899a953721dc27d8c5487e3090427d83f105924c1a1f8c2410142253406e896312ee09fc23783f115332664a118eb087e3090427d83f1185a266a1f8c98b12ee0904050832d07e106464bb82410142253406e896304fe00444c88f5f0aea343206ec24101ba064405086d1ac76033a2f0cd4b19610e5e195817706f106460c882bd131603744bb838d926a264c237831f9b16404c9a0419183222bac12041918482239c4c68993094a24d406e897708de06444a6831f13362a6c8c4431f88de090403191f51322404c4c54191932624d406e89770322018c3a887551332495c4c5419181ba25dc0d7824111ce26344c984a508de1a6c4cd86170b663c441ed91890af6178206ec241055603740c884d9260d064612082ab11ce0644015893501ba085c237869b048e51340f583970c3e0c7c9938bcd071a003a1cbc98d132612941dd894d2c7a3f741eb881b102e4b643e1884f2352262a0c8c2ab11ce085c05084fb1f1202a4881802d0202218c6a080c5072e064206ec0dd09f602a4135c4bd09c1037612082ab11ce263410b824f08de1a6c48389350da2264c69a84bd09c6022c0558d9101461b4c3458a99034625341358aff016a381c0a580dd1336394c439933d0ae2266431a8d0f10962bcc47440dd803e15ec687884d10921e9456391bf01ba2d2414e8b7884d711bc194826b1b460d5c1a1899b13162d245a191249b47090476483ed1cea0ee254cc2ab042e2a6269ac2410556239c4c68993094a085c23784d7048e513417681eb245e399c4c88999284615c469a85a6953309c454c816f1c0d364610b869b0d2e2d3e2db80a28fef12f426e46d18482185c77d453389f64b8a237c9930fee266c5a7846f0a9214cc3684b4f8a9614dc36847f793262d3c4c7852f0482018c4c8853513321b843a8870f0e2618cc25b857110ee26343fb84fb126a36449a9898a9b23129412081830b5e4a044278977140a2c344a682b51dad2c363098e2a8fef264c03189910a6a2664616824088df2d3c4c782410fee262c58689990eae11bc43bc4f71f0911be3fb898b169e263c120869b161a26643ab8f7d126a264c00889910aea21dc4a68907131a58f42528d911fba31d44588d9508dd364632389910aea20445638c1e961b264c5a7898f0a6a264425c8b0d169e263c2979046961b264c43b894d131a2ab631a917490ef1fdc4c58719169e263c120869b058e187c05088e700562a4c43b81a30b66427243bc2410c3e0b1c47380a10d3600fc4cc898d0d7f25dca5389930af624d44838647186222b44588b831b2a1afc27a47f793262d3c4c78b0d131a1fdc49a8877129a4b146c5897690ef264c49a8241035e080c014857b10ee2ab424b86471b452ab612084f70c3a2ab243bc18310ea21dc6ca876d266a16ba3fbc241169e263c473827b06ca1c6405082b7129a25dc66c82030fee364424e864f16b222bc5028da38cf218cc8134d91920e28f23fbcc412b761fda586c993169e263c12083f7161a3644050963d0c8e3b2a6c8c993094a24d40c18cfd8af616bc54dca9b10912c365a7898f19fa264c252890710ea) (ReplayFast.packedGroup 6 0x1a6c3634a85881a2aac5bd49258ea21b1a37dc6450c8e1f7c32186fb234638c42b7869911061d443638a8500c60d644e4892509f613f495e9237248e14c46d18d0e924b191c3ef86fb0d32220c8d187510c8638c436486e11bba2a144928ab5062a0aac28c8596956b250432387df00c6272432186fb2346133c19487510dc22a1434c8c8301ba01fc9488982924b250403189c904f6133c1948699156a330c4c146fb8c8e1f7c321864523524b0c32387df150a018c9a08359139218d44928941030615c425b90130b56260c4258af3107652ec37d850d132a320c17681070dd20d3c6a249258c6a191c3ef806326821a644418359239624941659017246e32da8e5c6350c8e1f7c03189c926822a1434c888306b2320c16190170d9a24b427e85711146492492349258c6a4b0c32387df150a018c9a0835905e22f6444f88a10fa2281449287332396491a9a0ca850a6a19144e45335816a041c0445295857a230a494c9290a19354e1408d52954739b45519294a65b1bac06e519f9612019492f51418af646242d586671c66227c96f48838c8e220a899c339071d220e44180110c86467c37087510d3238c42678ddd2266185c2cb8645139212dc996945523f6188c8a0532d91063dfc8cf52c7940a2c32961c64513494af632289bea52354243864cc38e1a330c52a524b9cce00d40f48660a267190c8cf88832266133a8a0c8830c8638c42b7801106b2491c54284a50c8a27244d289bf195214c4425884f0c4a20ec502850b0c5e45021a1c3431a11468618a80dca33f185c3ef48838c2e220a829c5712086414a67dc9a10a6a26a2431d19f0ecd1ebe16184fb10c61eba441c6230c020d6432391a3248e189401687df00c61a649488a85094a19144ac89c9134a18d43248535040633ec8d0924b128213ec16188830f5d4a4632386430c8a46a44ee524b939214d431a9237137e24b444f88a3122232ec6ca83bd0812343c2d8857702523f1a923c6451365486e374944aa413190c8d4d0c701b9468e32289daa2670d3c06e50b782360baa7c7c6171f1d422689989b89deb18845e64de78c16379a670c31303eb07d41224c61820e143a329c3f1180e194c85b49e992ca27a44d383590b6a16cc34884dd09c22c2c045809d00f2130477a8c610baa18943118ce098c31a4c3458633006a28c44d482e918c13bd634289e9134e16d434884e1013a01e426e8b0b0d261a2c2de86cd059a065c73383271d770ba406e49e98b6626942da869112f21a9c77a896513d23aec304899d07aa1384045809d211224da75dc6a71dea3aea844c22f166222245ff4ef58d261a446f6939b1606138426f827b0b8642241254ebb8b6625e44f48ebb07aa1aac4478a6528c53aee2da869109c202744bc893709823aea581cea103362c0c2708247079e46e2750c2491d42093264cc5710af632625fcc3d50c4613dc5fc4eef8dd61f3c34d8eee8b131b7432785891f891c9601284f70e4a50dc4bc4725849e1c9477a88ac8e4b018c4d591a3062a1c928d1c063135626a436a81aa9deb018c4d58025134a341c5c19209134615ec8d491a3219648bc49b8f4f197a486c77a898aa437093c8a184e8a4132e0c03189ab004a268c2bd83d52353093c01289a5133a46a449b9371019d478e05184dea3530f847a751a3897245bc26e80a909ee24dc7a783e1133944a64d18063134212944a7801f01a23e5c1ed840d102e213c93850ef9caa43da35bc2170d6d42264d389a90dae16cc4d2869105da14bc27083d5133a182457b4ea18d263a848dc4deda1120c6673383191bd9422625e9089146202ac18d84e30b960f3c99d5089a5fe262a6f6c5611cce28c40cd8ded04961a4c8dc8efd879e174a6f6ce670336158451884db1bd91fa637291fb04321fa473385570e0e066c77e824b1bdb4e6c2e947e984321b948fd84bd25fe28c431e875d01561fa447e8ded267940a62b89029118d41be4a5897b117a25e267ac0450c7a33d2824c6191e213da625292809d0b1b7438c8e849e6f015c1744e279ed222b211fc23f0c8e389c9698c9521de080c79b8d829c4f389c4bc894b130618d4925851a9c4f4124aa1832d1c4e582a824c647200318d45c94fd9865a383a7c9c13717653a164b2896f12c239747424d819b02360a680cd011c252dce31a8b729f17047c72a4f8592fe14ec4be4f7f883603727bace7901b93ce637480dc9e1718d428d4ce78c6a339a2ddc6e9043a16ec8cb4efba336018402e9641082a3b2e1d48fbc9d9324f404889ba9d63187c5a64e759962352e6a58f569b7714d455b4da58dd64e326d1cd5f10952a3e1978a8e9b230aa48804101813a04026b7c52f15ed356e08d8088974712dc5d14d4186524b0c7224d3595923d5a686c83b26a133be3e780dc98d3163c95e434186820d0c0024a61842e298262acad301cd30b644f889916422b1c3568721139615d44e94bdb85fa488c152833916120b845d9d4d302d2047a5d5c6851f152b462d385ab089e2b425a1cbb304e10626009818895eb186c0014a478d522bd4958461d8506468a2dfc28305ea3ce457b446f865a41221f8c58b065e1c821c6c6330e2d0906178849883230adc3b540dd948e06444bb80dd131e11bc12085b30e6624d41c685bf0ea21d5c4cd899307e2262c4b1861d132212d47bf461d8022))))) (q (q (q (ReplayFast.packedGroup 6 0x220c32185b31f2e0fac1f4857d0b4220cc112899b1f7a1b9472a83d30d2e021c92c82e890ff41646bf88308afb1a6c7188a75099d101632186fb06b24a7c7cb83db19d909de27b84bd26d906ce5b0803f0c86220c37d8277080a018c2be887f036626dc94f92970b663e5c1ed84ed106a097c40b86651e522e9212fc9cd13aa20d45c18a05109a2c34655895d01422c7a0d9c6430df600fc13b806304be220c2028b6110fe15f434d8359118626044d88635154e25b41619017163e26f437a8911113e0eec3de8dc512ae080c30981b2954f44c4a5d48c384ee018c1ac88c3135e18d46dd48c38c861bec01f827700c6097c2028b6110fe15f446185351956212c54ccaf31de5230e5538635163e230c4dd8911077637146c7487f9342268c4ce8cfb193232ac4268b8316d613b22becb61007e190c37d827704be10140318b7f22b615f44d089a312f224dc54c92708afb2d8401f827700c6097c32186fb080a2dfc8ad869b0c8e15f443f8b1f0ecd2dfe4ea89b7130e4a7c4a2917f1ed115f65b0803f0c861bec13b825f080a018c34d864722b621fc63289c712fe24f42be925712aa21cc25e8b7e98cb190c32386fb0d3600fc13b825f080a2d84031915b10fe3bcc12f827700c62d8401f864311061bec20286470d36456c43f94bb229200ac4c0893f18ca20d4477915498cb2dac624487f80c6227c4518b831b2a21fc9388981132624fc37482870176316e27891851c3121fe5798e9f138e21fc49e4b61807e190c37d827704be1014031869b0c8e12c468d920d096e271c4d089af139a1294553893d162a0a1c2be818324ae25544398b7f113e228c70c8d9506522d825bfd4bb1e4e25ac17682c1044258aa553c635138e26bc25280a1019e25544b58b0d1d2652ea202ce31099e05cc2cb848f1f2d0996704893d1912268212fc2770df6220c321825f0c86220c37d803f04ca2a143238d1b04ee018c58f88c313aa268c4d889bd12ae18d43b389110406184c44f88a10f7a281458684050369230e58f88c3133a26a464c9136950b1a6c18e8eb1034600f4280869301da325a461cb1f06b2230c58f8a8512a625544ae8d3123312a1625282030c26218c4e6929f1956212c427883b140a142c3178b0c90c718d443148c3921e26b44d789b70c9224442b886352332316c45184331b2a4b246038f1484cb09dc031803f0df61a6c441864306b21ebc015803d04be09944d8899d121e24e44a889af136e060c101829d0ae212dc29a85ab1096215441d876d0a1a142c84190d902ae48e2132c03f0c86220c37d827704be1a6c3d7802b007a09944ea89a3127e255c2d98897114252ec25e896d24360372132c03f0c86220c37d827704be1a6c3d7802b007a018c25288c304ca24bc49e894524e218d4963884e918700fc49b803f129e184c13b86fb0c8644a212fc69b1c62133c3a8835502e61b24002825f091e17e2132c4a50c86220c37d869b0f5e00ac01e806306b2060c2be89550ae216bc4258af30b66018c4aa869b0bee12f440c895d099e099499e48198c6a3b6a2bec4a50df6190c00f829d0af9204e14e801f0c26060c2528b2d154e36540708fdd224a022c63247db8c26204c2fa457d8c26206213bc03f0df61a6c3238883135626e4ae482770fb6257c2be87af128e007c14e86471372257c30984a50df6190c40ccf9710270f6c54247af856e405a2bec64713721f6c4af8613005a09dcae484a5007e26ac37d869b1106190c4c4857d128e13ec3d786c70eb600448ff8f5d0b663e5c1ed8fbd203e13b22bec2850c26080cae48647094a060c00f80bb0afa037c00887a713c6281431a8c6c8fb709dc32389b92b92129401f89ab0df6220c32180a10056251c0c1803d131215f400887db11de25d22bed1ff1eba4a0201ec69b007a3ac40d182b5179a1a4c13881e5001d09de32389b92b921bec32189c504ee00444e78f5d0f0a32ac4268b83144e3e5a13bc277007e1bec2cd875b17c6140213bd5c90c8e26e401f86fb06b2257c2be801104ed15f64dc895f0c26346c4e78f5d0f0a32ac425884f10762814285862f0acd09de4d58fc90eb623745f18946807f1bec32388830c860d641b28819007e09dcae489c512be19244dc84a50c262d742d98f971f92278c91883db0ece204c425889f081a343c2d88cbb003e15f477088e484ef1a6c3aa8b7f118500fe13b86fb0d36220c163803f1032191c68d83650c860d642d9881f153a4c1c4c489b92b9242944e289e319d6140432484a50ece48c4068889f1062212c65d85930b6257a447242778df61a6c44182c7007e20643238d1b252a42944e2827713c5206637d869b0c8e220c8e5881923ea0b1c4dc8947007e1f6c4ba8dab80b616cc86e47db8c8e278c31a86fb0d36220c32183591b56141c25c8f97103e2f741ed898901763c7c14082570ade1f6c57992469033220c37d869b2396191c3218f9707b6414c13d82b124122062948c48f1c6120664dc95c9128e257c4c484a50c26007c05d825710321032829c8830df61a6c32191cb1f2e0f6c3238359007e230c5ee89e3125626e4ae4894712be18d432484a50c26007c2068813102e2bcc427905320a2273c2b79065248f1bd429788730a45472e16490169bbb480c4c44da39caa3bba661c9cd13aa25cc4a286fd13852ad617580dc9557) (ReplayFast.packedGroup 6 0x7de09f80d906b215d40aacfb10e3904fe09f801103ee26e4311815483ef04fc00881f70c2e05520fbc4ef113e340c3f6413f93c618d427788a31b2a22843ec889f197603641ac89d70cc626e4252813f214a343c4e289d712564eec65485e2827f198c06c84ef114228144f18635137220cc309895f13ae396c4ee859b094a19e41008601027e25d444f8d0703ee251c0158ca513122d9c8ca4663836627144eb89e30c6a0d6467941b3917629ec2f98a2d0eb504fe396895f0cc613bc4508a0501b21e844dc8613027e23144eb81b300b22382462c613118904fe396895f0f4226e430984ef1142281406c813f118b278c31a883398de275a3d0c663185e1e84262813f0be51e86396895f09de227c68187a10fe357944ee47a1938a1cb43318c2f128e188c27788a31b2a227c5c18cbb0f421f743f891c713c6371c4eb8f5d277631741dd8c968fe313bc44f8b830fe256dc0aa875a8fe326247ae851e8f43198c617894709de227c68387cf0f4209ec15e82ab19b229544c447a18cc630bc4a385b31a3620cc008872d0052188c277889f170632ec36493bb0eb60eec7c7913b0c82118c676842913120f6c624472d8cc647343d080110e591e8631281550f411fb670989dc8f43198c8e6872d8eb62f1c06e415582aa04fa331c4ef113e340c342869b13ba384caf289b90f42257a2b1c2c110e113be27789c513ae04fc4f186350ac6251c2f9872d0fda1fc434d86628fe326e44af8613094a007c06c89e30c6a31bc4378e1d081a0f6c20783bb138a1fc430b86628fe3278c31a86630b662f747c7913b04523d5425e93168fdb278c31a89d70c4a0b0489186c90cc636ac3ad472d89de271409f85630be626e44a389e30c6a275c49580d906b225d44cd8f3d0dea3b9c439852f1b8e152425c8033100e1cb44af86250cc61a6c2d98bdd1be61a5c69f84e28e5b1294309801f18de547c79f45f394f62ec43ad82bd058e16860148bf88ac70d6406c84ef027e278c31a856312be16844dc86130be6271427d89d7260e198a2f9c2c9058626ac6cc89748b4313bc09f89c514f6188c45d91cb0eb5158e277813f13c6275c4e282cb176207de05087f0827f04fc4ee801101b2158c0fb895e8ac716844dc91ff1eba428a0fbc13f13ba00444e781af096e1cb209fc9c50c2e004406c85f323fe26ac4eb813f0b4202844dc802b1eba251c25281832502262415a803d179a07dc0ee413f93ae257c2b184bd0d361ebc4a387ed027e26e23f6c9ab0c26238437dc81310e9158e4c489d70ac61bec4738a9b05991bee4d5895f050a080c4dc8613116e23822f9c69b00221d5c55991cb15f6251c4af91ff1eba317441c8e111bb913be0d985f30df6055627785a102aa13143ee89dd0e5b0d646ec44ef82aa27744eb87ed1371055606c83590e5a26e44eb84c50f0a1f744e7892b1eba32ac426884b109e32ec5c1883b140a32b4646850b0a1a0eec1de8435024e3e3c3198c6f07f628f40aa84ee8e5b13142d0856316ba1cb439985b30d3613144eb87851eba3ef43d1cf1107760f6c43f472d93ae1e143ee8f5d22351bee4eb919913c517ce4eb9199106506ce30084c50c2e188c01288c481b306cc37d869b0c8e220c20286ef01b2316c2f9872d0eb621dc7348c8f2b0d1cb62f986470df606cc20286ef01b218d462d869b06b20b1c4738dbb139e1f3c5168d2e8be7316c06c840503661bec441806323ea322439682cb0be625e44bf85350f4517ce32186fb0366101406c872d05820b2c13d806318b6191c1ac85f300c61a6c321835916c22fc42978f170a6a13dc31a896b154e0bc425890f123592fc6809887318c91cb644186fb03660364644806318b6101434d86470c860d644738d1b18fe34c467c95b90d921cb43d18bf10ae224f4632c28718c934c63218063080a316c32383590be718d42f94cf980c6239c63f8d1b19121a6c32183592b721e8c5f8856f0ae221cc3a74c5b81b210140d986fb1106572462d8c898a260ad40878e4e98b71a6c031864323ea268cadc893f138e12dc4c08287017632244b694bd18fe1d9c44f8c5b0dd2264a644c9c7096e0d6455340d9880a190c06c8635191257248d489a299db0ac434d90bd2c5e0fa41a080b12a2609cc0638004992f0ac434d85a7092e42f4b1783db07d20d0427780b11f0d32260d986fb191209dc6774c89880a0364323864306b217ce6dd89cf2352268206cc1b30df61a6c32180d90be603746fb8aab034d319605d81830ece227c4518e191b2a460a62dcb8318b52fc666b8b618c6a36ec49e4aab8dd2018402e85972c611e8e08b8933203a1d9a2f9c40506ca1bbc0d986fb0c8e0d64ae486350eb621dc6dd8bf081b30d9420286ef03661bec32380d900c61d6c43b87a281b310141b286ef03661bec323888301b247fc7ae8f2d0eb621dc55595b709fa446a06cc1b30df61a6c32180d906aa0d5c9b940d99e721bec0d9864311060644014869b0e8e1d3c5b0869301b2019455a40d98d261a6c13c8bab0be61b0c06c4b618d36190c67c807126d60372586d2cb17f1230e4ea8191128a4a7c4e18b1f078a451c426885512e632ec3b68c8d01161adc1768fb712ba144c99344058c8e1014419c0630022278a202c1b30df61a6c3238883080a47fc68d84b709ee24944e64405880a06cc37d869b0c8e)) (q (ReplayFast.packedGroup 6 0x4ff44fd92cf0a5520ce02290a506d214bc6e384b909ba03e44dc84f90ace45bc0ae845d08c620cc8058b9b0a461f7481a848f178e3bc2419ce531b8d1bfe85283690a5e371c25c84dd01f226e427c856702ba11f45ab87df0786117437f81af00522a0472887dda07e165c29146ff897245bc4af9315206a394c29544e98d522afc33e40f9a14a0da42978dc7097213748b789e313ae15242a585450eb205741b289e11256183c25286a91112223c5798a05102e31b4419847d09d201149fe86f705da20bc3be81af10063cfc00f894701f203cc7fc44e993c2183c4f1852f09721374354888f140a31b4252916f0a92152c2a2820113c2183c354888f102e222457989e312560f0c9fe8af50dee257c176877d10063cfc00f894701f203cc1d343c38b9a44ec320436982ba27844eb83bb06d2371c85281c707aa26e430784a50d52223c50288171066101c1e1847d8b661f7a1e1c47d07b6190c30789e30d52223c5028c6d110e2df451985490a960d9449587df0bea1a8c4178c2913120a3460384e90d650da64f189e106d20eec59083c307aa302c4dc43c399764eea0aec9e113561f740ae89b917e20f0c37f83d5138a4294609889f19762c8426386ad0d5227ec53784b104f60a7c30089dd1312257c4fe859d29e1304e4f186d721cd1bfe4f189e113ae304c444888f11222bcc5028b2d1dce266c4e788730ace1bfc4ba8d710a5e42948b784b92196022c9cd894705be512c2e889890d4606644ee851b12bd1bfe14a86fe87870f0c4d546ff85e245f437f852f09724e2a1e1c9d713c627841dd8c1311122bcc4958d710a8a152c2a4908d0785304e35689fb052a0a7c97b4bf18fba18d44f145678c32000a0aec7dd13c618d44f087dd0c1e1aa44448af313c626ac0ae94bb12e905764f089d70fba183c354888f140a0fdc2b3888915e6278c77389cf15ea266c10c819902ba36e423588c58b6a026a0aec9e113ae1f7430786a9111e28141fb85670332222457989e31dce273c57a8c6d040222446ca8887146626ac495802b128e078c0c19089054e23142a5854913124a0c51e815d02be4a9a5edc71723f22f360558a30977715dc96447dd93361d7437289e12c4e47ec00d92850fba53c491e4b918dd24dac1f14b858d46544ca98827296cf04ac09780e096c302742704441897a135ca618079223a1102588c1eb0286011a524c0b116211c9e38e87270e3d198e02e930e847f3fcc3e793fe813f04fc0e181e706b208fc5248cef013e198c34e8bdb01b9198e7ae8b1f0cc625744e18945139a276c4c385850a3e37acaf2409f83ce29246778c9b0c46070c09f864706b2027c7ae8b851e41027e3118aa7057a441c0cd809f13de33b42318640949333bc5244b5d9c421c72524c1c3047e04fc52481c311672c7c09f83591eba198a337cae912b9027e1e983c925b2011c04f86b683cf079c3379277038604fc1ac864701ba1f3c52488b312d225ac31a8aa3a1fe2e446ff4a49939a43fc4568cbb198522ce4598c951342267c49b8c05149243fa459c2f1154626ec31a88b321fd2a8e17894bb113e22645638c131eae24f2459c8ad11562bcc37b92d71826270a337ccef0386079c31181f70cde04fa393c585193919be58f8d651eba3c4a0fbc75b2b6d079e11f81c3827e188c8d08cef0c8e0d640e18f5d03ee49dc0f3866f138e26f44b68a691c4e3d5a337d2770cde14c44b58ec91c4e31d2337cc9b133e24ec4dd8d1703062a8c29b88b11b2a57ca0fbccef1eba04fc8d080dd0dca191c0e183f70e66345c45788b3140a1db43938b5d03ee267c4be895312d20cb413f82030cdd07de298895503ee25aa5aec95716c226f2393c1c3234233bc3998f5d027e345c4568d0707ee2d74393895716c307dc4b64b5d8e6613f46778f5d03864684311813f1a2e22b44588cbb1a0e2e0c6ca8727195a0eec2d395b520b11c9e4cf897d1bfa25a20f3cf5d193600a40f389c7137a24fc4b68f57149230120f3c71d14921c7445688b1170636542d585a709da125c1ed84290776131c64541c381ba33bc8d08623027e1d5c44d838f0606583c1ac8ab30c7e28c4194852f0282191c64d8f5d0e4e3fe445688b1059232ec6838d952b0623cc2d3849703ce070c4b441e7805232b41dd81e7085d23ce47989bc960733bc7ae4aa7842e57ec8dc4a5581522c0a470c08b0d6d23165b689d690bb060c14e80de8fdb0f3c05147a1843a3bba338cf37008d178e6a5867a89df0b8c1a6834b000908fe27784c50bc6378427784c50bc604fc3998671047e33bc4bf4671898a21740128c7f138e15ec338423f827e13bc26285e301b21ccc3d0823f2c7633bc31a89a10fb22eea11fc025047e43a44e447a1ab721a6c891802512d61f644d044ef89de1e823ecc32d29762e4470647a1836626f2277c13f01b206cc27789c313761cb631a8d3a8bc704fc25a85e30aea14c483b8671120a276a338c3590cc718d468c45e3896a0d6467389d48b3744c43b344ef8d4e00943e7909883ef004409f80d906b213bc3ab81f7135e2684399829112fe327433641f789de1d5c0fb813f01b20d644d889a30e660a44ae644ef835e00441ac84ef138e26c425a8feb24de2742277c011027e13bc30086231f42459c4d744ef827e00441ac8f7903ee26bc4bf86711fd609fc1648c9d19a5) (q (ReplayFast.packedGroup 6 0xc7c429873112350c7e03b89230516242c3ab803d004a245c64d89130092012c01780311f8e019c47d806900da246c533873125020d0c487428b80ee248c18f828a8687487c481431f86ca01dc491803d004a245c4898049009600bc0188fc700ce23ec0368225063e024447b82cb1236299c6548731109a243c5c18193a0b6064a18fc077124600f401289171936244c036891b0a622034654403d868600f212ac27d04a90a2e64b88fe807b019c47d80771246187c34d806900da24ac74f891b007a249c3a8929d0d9223dc15a890314ce12dc940403d998e242c48d8e9f0db214d401e80771246019c47d827b058223fc8e4828a807b3a7c03b8923123614d436c8883007a244c03388fb0c3e01a4036831f0b6100f6663890b00ee248c48d8e9f00ce23ec30f80a111ce23dc0159013007a240a441c91b00d601b432186350cf2220c43a4cc7925601dc491806723ea23ea636c6030c8a4382632c56f10b61c7200ac6910029317618c84e307ae0f3c771933a989312f48074bafa736138a467c627033209143498baf2371058618186830d1201cc0b0871081e3233c48d4077923603c403b4a678ae215ec74f407780ee1ab248fc2a70c4e4e7a274c849158e573a03bc0770687246c034806d19f901de1a1807712160a24481829511fe246c03388fb009601240188069005e01b474f85710b5e21345c188c7016a4c8c4fd8fc68687246c078c06900da22446ca85af01e215c474f40f1923601a403688911b2a15ec2d7407781e2249c03b875312560d0c4818283051e23fc62e88f686873124663930083b3066448340f183b223fc1418903189203c20ecc06711f601ac03681d9042e240c14788f70182243c3078c6483b3019c47d819904f603c43008603220e247a078c06b00da319203bc27b00ee03c447f831306860912078c0f1123501de48d8077062623fc078c283120631b4624806900da344c2d740778d1e019c47d8077041a01ac03687110e2618cc2348047028a13a430786031892243c48f890314ce0a0c47f407784f6019c47d807712060a0c14788ff11ee0c4c1cf83a70686093412280f10d1e076470b959e8687019c0cc88fa80ef09ec03b88f7053623fc1898217073e0d0c1d340779892246c03388fb00d201b46368077125616bc4278cc7940a191c84f40778d420d143708a770e8e01dc8a24c6d8ade29dc2bd892a98bb191c03388fb0182243c307806b00da421c33d4c4980ce23ec3078603121e247c5f3c10f26392e363138fac96df246c2bd8dee957308749224907842e0c4c9ef48839b2a5052033c06717191ee6350821716dd1dae008891680cf0364024804b005e00c40338fc70c0e3aa484f45e38c96178a145c2f12bb1019e14589230ed6019c34786950d2606bc30b8907246a312472a428b851631723b5c0670432241a2d4c3c709b90a2e03387b911fe085c48185a9051623da2d4c0670f7223fc10b8903050a242c2d4892304f606bc3b5890f019e244c309891b15d601ac3ab89270a8a218a3dcc0670b52248c148890b0f721d5c493863511051ee603385a9124609ec57545a985320a3447f8217120506d63548531096a2f9a033c06b00ce16a448787b91246036430981b48f7316a4487861515721ee4495869f04f60a64146829f054623fc481890b11ee2d5498583451c7e4204002939118da48ac49347b98b52243c30a806b00ce191c0dac1b50f72427a2d4c1af19a616a45c6c9230c221aa444787bf198d16a6489806b00d201b404f80d90e323a7c48d85310ae216a4426884f1976281465683bb171a27ba669ccd304ee248a66cc4bd208d334e813863300d601b43088cc70f7a21bc33e4cc780d6019c0da48cf8ae23e0a441c359119e242c13d829711ee246c1ac869b198e244c8e5930311ce1804441892b1e4a243a663c545210a5052467c2f10522233caec4c97862a241a645c6351d2931b6035806d0c02319631a84e895e31a6c5784c5d8c222ae66628ab91fe9316e1e384e098933b2c81e4c1d842e488256fd22f0fb91b9e16580a92202489c37384e115be38e2609c625273d2fc66b0870c95772aec6634a75a226138a3a5d00514e90e8e1d1820f231e018402e874a96170b1c43849fd877e3ee41f24833983a331237fd449088111f635380d688c704fc06b4441827e27821b4ce3d0dd640347ed852a8257346c6af40f9893a15cc2d340d793c618d44f1815d13c2275c495836901f2035c4e284411372183c2528d2b1816351c444888f11222b4c5798a051b2a1bd494185b10cfe054c09592ae8883278c4f08d730d521ab44fd86010c2227744af8dc52892043c98d40d793ae27844f18441139e3b9c44f8b21181626e44518d95170603e41b486ad13f61aa44ee8611204e0e6497b80d7008e12f414d847d1615035e4e789e113ae118ca358f5d21fa231c2d586ad0d520f6c06b8601084a11f627c8946888303e41b489e313c212e422086ff27fa51ac2aa86f509ba227c27c8b21128e44144fd8bff25ed1106a3589e313c2159c6b88b57204e227c23e844113b91bfe1b489e313c24ff4a3586410dea0e6444f89dd0fbe11066818a7281f30da44f0852f1b8e429425c916f09ba03e44dc85670dfe27f441983c30c821a2c34985b503de110403c82e893fb12e48b785cd204e1a2c2da89dd00f2) (ReplayFast.packedGroup 6 0x1aee35a87248d73362c49846b59932268a2d1c69b004a22ec34d80250d321a2434280110d72168c31981ef03da07a49e086b5048a092c35d87ed22751ad634186891d76037434c869b27ea03641ac813f0d061a2434382e306524f5c5c988990a5e287c59987dd206a285c26f86b50d7a0e9a3eec699027e03645c9852f0d0e13ec26f821f00f1168e35c80110d361a6409f86830d121a142d181eb11ee14bc3ee85cd0c8e51749e082e3065240023eec6b90d0a168c0f586830d123aec34d87dd004923de34d80250d0623dc9c687dd879e046c06e46b98d36009491786830d724e341eb83cf0222011a35cc6b90d36009491786990d061a24343916f09ba13ec4f29035283a4474002817315691ae634d8025245e1a0c34388fb0d7214ac9c6845d1c491ae634d8025245e1a0c343868509ce1ae435e88ff0fa645bc8ce80790fba3c6429148ff8d120f5c2e5920e91f71a6c01286830d0a23dc0e3938d079e044487c48f78d0e1a1496685cc91eb26746c5893890a71a74429898720be1a6409f801112fe48342c2890490a7214c34e8699027e417c45d897b1c762602429d05f0d3a1a6409f869b004a25fc64d86d51eee31423c7c95d130e276c4db8a451c911cc61f095711c521aaa2e3c16d2289159e4cb8a03131d12fe2d9904884bf4854a6640a58572233a003c31319c23fe4398868f000d002e06082bb0016018c12f80a506261b843a98a1b0e22063439840a5814a002c12f86ad11122bcc03185c708fb0bf410c833f19b5102e47a86f884bf13e4054885311ee4b62005c25f001613e425f830f10a5002e12f80a50016102c3568887158e4ff49218ecc8817029412f86ad110e2b1c189800b0816383c1948d2527b9102e052825f00161b6c91e400b9a3611f43568889111e2b4c53286e3062603044af82bb2bca277420585670a5e1c5400584190c7a2a9c9c4456781820aec3538ebf176a159c55347859ce241f22e3c991131e4e044c9425f814a171c187825f09f2214a12fc2bb11f6097c0f2878e8b8f3d7405280c10d4e171c35688fb04be221c1078ac70676177468b80d684bf3d7415d8c9b0d5a22244438ad315e62b1c12f88fb04322ed43c2928529261c823c2c9d70f0a3afa47dc6ad1eba266c4438ac71ebe2fd212fc6a71fe61d6406b872106520e7c17682fd04bd171e27c80a90b8e4e2447bc3d104d5220e01788828d5f1abc4e148e18c22254a441c8ed1c15214e2e393d8846f1b5474841f5896a14c467f40818daa0202052c237051a214c060888311ee23844bf806305761a9c052875903e9029615d8bb5048a029447d48e190a64f6411b828d12fa12d44c0853110a60aec470888915a63244264898701162ed247bc853057608dc14688f7130e2ed4045898111064f644be86110d52222456988ff1ed625fa47fc237051a214c44182bb11ee261c122818d11f71b8c518933291ef220c11b828d10a64f644c088e111122bcc8cc897c91c3318c11b488381820bf41c54853818208641c5476b8c322a9a11bc0c1046e08644a64731874e07a47fc45c7a3721a540548c5a846f03043b5873112a60aec3538245048e066c04580a501364e242da82371112223c5698a65071610944ac8d9710a6000c2e3895524661024264895d0a5e4bfa429c3c90b6a284c8ce895d081225546968e3d209510961e485b50c320fa45e5842501ee10a211bc5b50d5227ec30089591796294c07b82368ed7030459f4731818252244a645e38c1e31ba2d6c84b0b4d0d860cc80010ba90d0e80881971ccd0c7e34e87ae851716d45b0425f931e266424c899083273dbc4b640f180ba017c277836080ef326c6af406d822e50e2035c7270f9e30aa034c9a9253e26dc94b825f09d9019e2e883a914c5012e34d85f5252215f2024c9d5139a26a44c39013128900f60178f3510622b4c5798499068e4902018ca3d005f00f40338e9f0092012c01780311f8e01a40368b6e80cf03c403589270092012c0178031007a3f1c03b892300ce23ec034806d0a0e1b6425b891b14ce4a0429a85ad120621344258cd119762bcc48792c512261be437e80e705da238447f40f1923601dc491803d11ee03c40128917032624ac2c2891300d6249c29d8049009600bc0188fc700ce23ec034806d19523344426890f19762e0c31484fd004e22fc5669058832723dc078891300d6249c03b8923007a009448b853b00ce23ec1658049009600bc0188fc700d201b434c891b14ce32a4668884d121e214c5c184fd163a1d540c940f180d6249c024804b005e00c401e8fc700ee248c03388fb00d20a2c078892b0d3256e448d9395121d0a2e74f80f180ee248c03388fb059601ac4938049009600bc018803d1f8e246c71d8bb1121d01ae03b89230ed60a2c024804b005e00c401e8fc700ee248c03388fb00d624ac34c875112363ed4487938501e101ae18f88f7051601dc4918049009600bc018803d1f8e019c47d86dd20421614035890f0c0213dc962890322be2c2c2b180bb1216313447f431f851601dc4918049009600bc018803d1f8e019c47d82cb09f60c7c495806b0c02181436688bb121d0c7e03b8923051613ec03388fb0d321d448a8406b8092012c0178031007a3f1c035806d0bc50a2e03b89230092012c0178031007a3f1c0338913004a245c145890b0eae)))) (q (q (ReplayFast.packedGroup 6 0x1252673c4fb058629523b4c7692bc933864d785711361336e3488b5699a7055c28643438c4e15845188342992f192c73a4c5f808a385262dc2171b21295625e8a54985312f42ce4c0980c20174b204bd5897a37ca40ac7570599204e252881518dd1f0640987c1251d1ae635c896497a712f49b74a759462399c53a40578dca28c43848057296d1ae635c8960973301d42cb8005292a548a5c3ce6709aa37ea59fd0e30b5d2c662db8f2a95eb0c4c2548e170e2e1a3c2af8324958302a415f81991d410e5603a8f8d058e238c01586cf11e20e5476e4aaf8c26456a546c9b10c26255a495c3d508d211847329010924f16cc8c68b5691e306641d882c11b8a136475048bb8f261df2429c2a7273d20865ea93e0903f00d427147c58332189c80845d991ee20822d1c9b9128e4a3c4af45518472174a26dcaaf0e22157c5714477814e0522224c4bd09c50da68dc8a8c867b17744c842cf8c060b3c36d864b1b961c7445688ab1a063d2c2ec84771dd90b3e301833d1a2e3d3430182cf02be23ec36d8eed23223c1c37a813308921f7219ec60317510b3e3018eac84b7046c1b441c58d46207a08cc6270686040e25e87c481fb04cc2a84085867a021408c84b90dd603f4acb903e81fb1bac19e81190aaa0b5a064c0ff01fa071416740859caa046402f84b9019205cc75940038dd602140018115079e16d4042800302321bac17582190206096c47841038dd644ec57a810284b712e4375922f207e138c8ae843d24b2050c1808326810b046425c86eb010a48bc478903f02e636942718115087a011c0a1915c810b046425c86eb010a0f3c72a91ed05d502163758119010a0bac349821922761894081c25b0ba607bc170408580c604fc2d1811900be12e4375832902e60d3419e8bd3117614bc2ab86170c4618941ac80c914822e649eb85b5115a2264a258d0327ea458ca3140038dd604640b988f10972136c45d8003097205cc375811911e2021426d88bb15ea13841a6833d17a6214c0b7816507322b0408144db8dd612e48f6410389aa0e64282408582320d3419e817317a61bac47888530972135c26d88bb000618640428af5005a0b3c08140858dd604645e984d7010922ee02f913b0b6a0322429c6eb27dd1d063758e3d023614aa373c6390e491a764e995150ae2018c4e5469b93be3d6c11989708d333d844ad94e1130905861a49537181102e63a9833f02c101d66148b3f18b6168c4298699027e02e44e389a3096e01d434e892712d901d634c85a31eba30a47f98c5b027e214c05c89a3171222ac41d8af3138e12dc3418689163e264c37c80750a1902e62d18c5b185202e44d086991fe63d744298c97027d02e634c8853027e0cb458c88ab15e602e42f8869d0d3613ec34c8c290b463fcc429813f0d0e25ac5ec8f4912551a7634d84fb1852168c34e86890d0e489c88180a90dce051c27080cf07a215a205cc8530d3204fc58c88ab15e622b465d869b1852168c7f98b1f0df22f6417680b912d626ec1618a8329ed02e634c8c290b463fcc4558af3163e1be417680dd193620ec7ae86830d1202e2397c77f0f611a6e34c8c2918b6168c7ae8853027e1a7434d8d7b0e5e1d0449e8937127624fc6a48b188e8302ec6698d9d1932550a397c69d0d32316c6148d7b0b463d74429813f0d3622ec6698c5f0e8225b439789a28e831d0464c89a491771a6462d8c290b463fcc429813f0d3624f449b8941127e12dc1968b87117623d262fc2250d32316c2d18853027e02ec6698cdb0e82231c5c188ad18bd336e05d89a3065a3672669c9c70e82268203ac2ed00e9316e6148c5b167f275434c85a31fe61a6c6398b3f1159324627d8c97127d16662cc883098b7324462d4cd1920a04fa663c4b71ac5326625b890498b71a6409f869b13a2316c1b285a318523fcc7ae8853192f14d464b4785909a1e1264bc4b70be2357c3c683311062212c455870d0f09324634c813f0b46316c25b8f5d1209316e34c85a31eba04fc34d89c918b6326c4824c5b9852168c4e6869b138e1a6445d9260989b06cc04f4c2986b230a2603c13f1eba301c0d54c2b93922fcc4d74c29a3421a7461486990b463d7409f869b035622b4429878d035622b46838c39096e37f44d04c298b461d5c6158c29193530e625b896a985730e406c8c2a98731d5c194816101b930ae34c85a31eba33dc09f4c2998521a0c535c55f1cce2b8c5354c298d064d543874c07a3e222b25bcc28504a52dbe742896a8f1f50fc3c74b6198720f8487983e1201224ba59fd0eb13992c6e4aa895920422542583c9c923ba2502568c20106020e7a017c02f1ee511be017846e959b00bc9cc4ab5805e2b42329c02f0ca5299e01795d0947b00bc91c4591805e164223fc02f08fd28ee0178b78942b00bc9944787805e1e1a495c02f160d1cbe017872e824b00bc0924801805e20021f7c02f07dd202e017880a8f3b00bc3ce482f805e20ba493c02f2825233601788cc924700bc9da4921805e2c6a48dc02f1fd1245e0178e0a922700bc887490f805e435a485c02f2115240e01790508aa300bc2a848ff805e248247dc02f14291e26017878891ef00bc6034763805e1d8a3c1c02f0f05013e017804e8eff00bc3bf4781805e1e02019c02f00651df6017877c8fbb00bc51d4725805e30a235ec02f1d15) (ReplayFast.packedGroup 6 0x21b428d41e380ea034c4b5825d135e188c0de813f138e059c3a889cd06ca2c741608199297a233c4dd81e305da107c2e885d5270618cc1ac808b18f10976069896b07ee0974673802b04ca0a1c1608c131db90a1e069896b04ba339c49e8955138e09a625e87c084cb06f409f89c701a625ac12e8ce7127a0fdc0158167094a0d9403a85b30c2e23bc4aa801f053a225c3ed87a70e6e217405a8aff162909760b381bd027e0d943a880d312d60fdc07b89550406273458f89c70c26218a07bc0750c4a0b040cc856303c600ac07b8db9270609348dc95330ba207bc1e6864081a70d640694211a0f216c20fecb1f1aa1034e0de813f02ce1d444e680d320fe25fa069c1fd1376034c1e78211037a04fc2d984bd0d9e2922069c1fd1376059c0de813f138e1d444e682110c2e3e3c18f8633127a287c1498183114a1db42cf933901ba034c4aa421183fa26ec03a86a71392036410889af1c12188c4718255a5960ed2108c60502ce06f409f89c7094a1d444e682f1191507f60b381bd027e1d444e689c70a8a12cc5ec889f114632ec6ca92d52bd2575449e8733135e4ab46878579006106f60de871906ca1d6c0b341f38c4613dc1da41e38332189416081df03c607cc47791d118e209a20ded1a101b206f44e486170b661c647ae896b06ca01d40fe8255059640bc1328b4d140e068c12e849101da0842132c36512fe3274b01425d8c2e16cc5a68a0703461244aeb826e84ab185c2d989c706ca24f46c5897f2c7e2d3450382b50346043c248802b042107f60de89c90e323d744e3836512aa0d6438e88af140a22f44d781e717f22a6c01441bd8e3225ac4e383650c9606f44aa82031b52181c763897f135e079c39985a0837b1a9c32587191eba271c1b28075035e06f44bf82b51d7207f449e8255109a22b41328c53183e26ec194821d1f0e586212ac93d0526060c65d87a5214e38244dd8ec9291e451a0fec1bd12fe192c38c8f5d138e01d43998f8d135e26ec30284a52ae62e0cb0d41bd8c96175c38c8f5d138e01d46c58ffd127a22b4adc8f8d1706326c615416784aa24f40b381fd027e06f44d08d8b138d09560de873b17c627220b3c1fd027e06f4353897f19e2217c55989af02ce3e245f18f5d193636fc4e4416783fa25fc6788167139a2acc03a8255139216cc30b8aeb2b6e148412e899107b24aaa12ac0dd127a25fc67881fd02ce273455989af12aa06f44d09251138e14bc731416792fe33c44aa81fd156626bc30981bd1342059c1558aeb1a0227220b3c97f19e207f455989af027e25540de89a112d652ec44f87bd12d60a44309897f02ce3e2466f893c82cf22648df89bb02ce271a0fec6cf138e06f44d08415101624f40c1840300ea1d14a9181fd0cbe0ca44f3897f0a322c541438955239a25ac12a8c19139a47ec4dd4287850e4a1c8b987f293cf100c1f180dc9017272439dc0d9138e06f44d080752bf23fb493f44158806076c06e44038d9e036439d897f082a2aa4575827b00ea16cc30b874b0ade271c0de89a10d4e1d1c8a28be3029605b458a893d0306279c8e6896b2c3226ec7048265109a213c3d28b83140a313c06f8f4f08060f7440549e78c2e16cc16680dd1a8a08f48858bbf08ce173a39dc4150b6601d430b874b0d9e1d1c8a28b9101b91b3e38c8872882b1c64439856f082a25fc4e489c7037a268403a80d90e720ca43678955050a181c8b9957d0fe626bc94392888d9f271c0de89a100ea1a9c31295f9239a1b1c49e8b1512d658647b88e09137510564e481bd134201d4678895501ba0d3c7a0849300fe44fc4e68a8716e6433c4b541bd8d9e272420a89af037a271c39d897f13ce496c4e6473b94f61b3e20a81bd00ea3dd430b92950b6601d436784210e763e5c765934c8843185c81592950b6601d43678421233529ee53d9031139227341278415135e01d43678af11efa2d82578c415135e271c92689ba94f706f43538afa882b06f403a86cf12aa29ec7f686231376326c49e9295205625ac4bf8af10dc20d647ff8ae90ade27245a3952317920d2420a4af1937601d458f912f0ade3dd20dec0750d9e1a9c0de8ab394f6027a0decab3037a2722559c9af139601d436789550c1a04fc9fb89c6837b272c06e81bd1fe604fc30b8af115662bac13d82c9127a25fc4b58f5d162a3c7c12b83db1a0e3e5c4568ca095f73dfc4e549e78dc20d1439c41bd9396271c18a841b113625ac09f8633071e0ca419c897f1c1e22b44578d07140a06f44d7924f0f8e2bec4aa41bd939601d452881bd1279217e1ac89ca8e8750045f943a380c201742cb42d78dc21d4c388871305ae47dc34e885f146218fc2b081411382279c4c28c3f0e86387c1d18e17058a25c47ff8942987f1a7c8d3912d0b2d279e1a28e1f055a0e8a42fc69f168e3cc43a442d78ea61b84389871105ae0cfc4cb42d78ea6387c4ec864500c6272c4e982d712e20aec15282b9128626144ad86070bb6217c41b870c85af1d4c70f806313961b7c2978a310ac2270425a89d915d2279a05cc6e100c602e416b82e3060a3e2a4f3c9e712b60b144a14a9d8b660f5461f4813858e2a72403c63510251ffe1dd8d6a890715bc2928f5c885723dc3ff40338066201a1dac3d5085610bc24183b51e0a3eba676c96f1906360239cc075229d12569b087370e72)) (q (ReplayFast.packedGroup 6 0x16cc26b44d993aa018c938816689af018c0b384b71026189403a8f9903462dfa034c9b70c0a276c2d98ba500d1107e0318167138612d458f841f07760d7a20fc5b31f790fee03a902707aa238c5fc84f7073200a407a8f5509c901a606c806312e618044db86130c0a25744ed8813061e2c7c4e1806302ce12d44db89d50c262574409860513b64a7c6878c35109a251465d8cad07f601a2187c9d5136e1294031816703c600ac8bf929f167e12dc1008ca516fd0bfe1f6869f26f909264fa86ac84271ba41a982ea83bb0774581812500ea15bc17f41dd83ba0494377856f083e3d7483281b3042611cc18782490d1e46e41e787d3227646745cd4249861e11cc15e807504261b341ca8a01119643e412480a309ae136489d919d1d8a149403293fb00be017453083f3034e4272124c2bd1b0e092401a85cb22dd0c3e15e86932736361c9c1830f0b864d3a239c0750dd6086417e944b2736361a109c0750c2e084c3758ca70b7a512a20fc1dd024a018cacd929509ee185c0b386cf0f36340c7098ce083bb049403a856f03ba3d7417fc7551ee90776996812503ba0b1c03a862511c63e34015888d245e12e42b78a4d2ac603720eec4b901ba1bac0ee826580ea16cc30b8bbc83bb18a40c9806301ba077408b827f024a12e4375813f06b201d49e186510cda0ca413292e91caa0f3c7de82ff05921b1475e42ff80c604fc2b7862901ba1bac9e1865103ba045c0c9835904fe19b4194807504ca4ba472a83cf11c614b4a0d84fb0c1a176c42c8af315122792132c6eb0d261d120eec6eb024a15bc19c821d05d60b8c08d82ff245e5082092c76b02ce04942c185870a82107a0c8c0d91961049646c876b01b21f440ee862902ce1b6435a8635024a14bc63f85350a1206440c982f1052236645d38a8c83231bbc0ee862919ce00a40c886010c0e2a3436783d509ee16cc132419183ba18a435a876b02ce18d406c86d919623abc43641258c6a1ad40ee8629040603643b388a1140a19e46c1865f03ba18a430986b50c6a1d9c4508a050a361b3c1018473114a1db444c87fd19761dac0b386d900ea2a3425b85870bb20344b1d819120da064c08b827b05e244841bd8129024a28f428745d98ed6059c2c381dd0c521ad431a87671142281428d86cf0b663ecc10184730dde00a42ec87a587aa13dc13245d99eda45a42ec41dd8ed6059c36c81dd0d9e12dc3c6879b8c6a1b64432889f25d51ade09c8bb28b8f0bb435b80dd069e2d2c7c98afe883f23dc29f872483bb1bbc0ee831d8332187c03a8acf11de2efc20f80f683bb15bc2e3876b1eba077408b86b520fe064a0eec61f056a4c340d1831d1912077401584fb01da2a1439b826e8ed7018c2e386ef0eb51d162da90b68e771ba41f145c78b8e0372367c65f13a118a632f89568b8f18d431486b50cbe171c031813f0c8e1f3c03a86c709ee506c36486d509721bac367873b022e1f644b685b32c551ceeadb82b512da255c5468d988d9f04fc9e1860507c234045a88957065a33c408b45c780ea15bc7ae816703b6197c4e884b70d9e1b1c27b85c68d9f059c36c8c7f196d197e2bd8571027e018c0b346298c52197c2bd813e8cbf18a4031857102cd18a635a80dd0c021bbc30b89d10c523d743e781b30c4a26c468089568c53185c4e8860100ea15bc03186e902ce1d1432186350b3e18a42e3c9b1040f0f841038509171d167e4e8895710ae519a0edc6e903b5158e47b87b28a33182c8c944a9a2f231bc4a84491894a31bca8f840e882b02b464041ad814e06b2201c31309521c521e3c2ad021e068c99842b38d220a2a0d6c2c5035909d6159908104e90e5e25b90d31abd079692c8b4a83631e6c3c4419f804e0acc0808005033e077c02383d1085e118426e40c5818a283a080c027056606c41e390810201077e0ef81e503c10c7e88e8596853b059c35489ca850f037411dc75500ea2bb473c85c7218d078e03a82cb202d06f654788f682cf01d40b381bd13421d543ab813f1fe627344e381e313762c7c06e8287178e25ac11d8a2d127a3d746028fb10e3a2b4c4259140850f059c0de89a10eae078c58f89c7139a1d547f98955013e26bc252861301b2290a11dc167037a26843aa8f5d0eae078c58f89bb138e27347f989af24c2343c2d986171549078e0b381bd1342271c3ab8755036627340f1861724c1078e0b381bd13421d5c3aa81b3135e271c4e6813f04760e540f1425d87b636ca11dc167037a26844e387570eaa06cc4e69261027e01d48e5893d12d608ec06e915712fe2c541408d5518e908ee0b381bd13421d5c4e387550366273409f89af03c72ab44aa41bd80ea1a9c069896b04ba26bc3118c2f03c600a40de8e0907aa2d020dec167037a04fc0f18955040601d4069896b04ba26bc61780290c461d4411d86c3055625fc14383bb04ca16cc4e480d910090a1e0b381bd027e1d444e689c700ea034c4b5825d135e30bc49e81e312aa2c7c4dd823b055625fc656829d0406060c4168ad30eda212c86c83972b85099689d85cd085e2f2c320423b84ca09744d78623037a04fc4e3807501a625ac617893d1376059c3a88b1f03c625544e6835901b248c431a87670fea21b444f8fb71a0a32ec17689c90ed608ec0734265993606f409f81670ea2078c4aa89cd0b6627241ac8d5f0c6a) (q (ReplayFast.packedGroup 6 0x10d603a8a2d13620b2426280630eaa2bac64d81dd23a62742143c43513ae0a1c26c44e98c4640ac94a81dd11e6260221ac93f13a2131401281670a761c647ea8435013e07745e78a2912da0bb4052443593621314012843502cd139603184c521a631fc4d8893f09ca136414389a312ae14040ee84e913020aac2e393070df23c7428b44e98a3e225c41a44e580c6271c86984c513621bbc27289d31026268c07b8b9512d913962628c7f190d136603189c7096a131463f8a6909af132465d88d8886b40844e843f192f6474c4c143c5896a1e321e0c83117062b4c456878709910e561f888fa861f158c0c3428b80ea13dc88a41e391ca16ba0d3c5211f7a0f3c60481a680930f3c12d4037806e01244f193c503c6276c5228b2883c70c3c14581e3009235ec2d987a101b90c3e02481670516078c01b89b713aa278c18783fb24e10c3e024816713c6275425b8037278a276c86a94c083c70124145830f03c6261c3ad8f7883c70124145830f278a26a44f1839512ba078c68a823f23a90e561458049072a276c3ad8be2872b0a2c4d48285035e01244f1832d049e00dc2eb878e851700dc02493c1006e26dc4ea839512ba0f144c3861700920f047f9816713c601d430983fb0516472c4a2870d017620d47d388170c862dac9b44395878a261c30b80490782059c4f18037136e01d44ea83fb0516472c1ca894512e61c341408ad487f721344248b83158e3cd48e78f56878b16cc30b804907823fcc0b389e305620f140ca8b4d0346190c8b2826e878b27540248ff30c2e01d43668037136e059c25b89e31b7a093c1e280d109f60a2c426884917062b1c4638c690f390f1601b89b712ba275430b92970b6601244f189450c2631d48ba88ad0ffe2e921e0cfd1078a276c2d98075061e472c01b802b09720fec1638a931332021677786eb010a39546f983c087f70f144ed8fd109720fec23980dc87f716cc1878fbd13320f3c6d143c5806e01246ef430f806e012430b93c08517275458f8e011a1d01a61458fae806f01241e2830f130e01a403a809f2b72251405d83fb13aa00dc4188ad313322f1c3e78cc287f701244f191d9063a33bc3f043c584ee01a2187c06904ee0f1415a804900d20c3c0f343c5809201a4187862300ea3162187c2b117ce239c04f40698092278c03a80690e66251418782b111c602cc4ea93c5004a270c11f871d09ca22b44588e331b2a0f12187c0690e66276c02489e313aa45fc18784f7004a13a41e2430f80924f144ea89a900d21ccc4a2862300ea3f4c5af92cb12e60ed401289c309ca451a034c04900ea01a4adc8c2f145a2c12034c9870092251405d806913aa0c3c27b8025006e2e0c4568c72861f01d45858c4c80d335ec024c07500c6059c4ea806909ae261c94f84b709ca0124adc8813128a335c4d4404980c601a41fd84e509ae261c18784350eaa012426c80f580ea41b427e806307aa0ed466c80f518be13848c68cda89cb14bc66c8b1e89b3018c0b389c3096a0fec4ed83590cdd135e034873307f60c3c26b84f7258a00a41da44d793aa01a4399894507f6018c0b384b7253e0c3c815917f135201d458f89c3078a312c426897319762e0c155821701ce3f9c04580b5083f2fac90c440580ea13f495443fb80d21014b1d830f00ea56e41ac841f00d21014b1d83fa880b10143aa89a9061e01a44ea806302ce01d44a284d709b252f427b895d154e2d7c4c389990e1a1ba441c876d250e21a47db44d980d20c3c202875522fe26a40318b1f1186012226bc06309ae2c7c0b384b7128a27541ac84d917e2261a26cc06911ce0c3c64492cb1649135e03184050eaa45fc4d4830f00d2012464485a111851016187806913aa018c43b8b1f13864a7c26c894509ae261cadb8973228e101226cc06900ea3fb226bc30f13aa018c0b39013225e26a494a8972886b018c0b3830f00d2275403a86c70d9213f413d91c112890c3e311806980d20c3a134d0ab074101a603489a90eaa0b241348aeb13b509a6031816700d226a498189c3096a175c94f91d7298101a64db806913b61814031816701b24a7c52284b718ad01a6134843500d2257221ac9b713aa270c0318b1f252e059c65589b70c26059c25a884d109e32ec50284c71c560eec3198f8e861f01a44ae89b713aa018c4a2830f135210d413491da886b27544db8063086a059a187c30f050e25ca187c9d5136e2514034895d00c6059c187843597be276a187c06912ba0a5c4ea806302ce09a47e789c284d301a44ae89b70c264a5c13489730c2e16cc4ea806302ce3ef41dd830f128a007c14b8fdd1022206c5be87c30e1a2dec4c38405a05626a2187c6170b6601d403482690a423ef41e78c090f5e069a134c61700d225744db89d5252a26a41878ce704d22512187c617252a26a4034895d136e27540318167163e03648f7406980c6059c18789c3096a26dc4ea8b1f253e01a46d394c080d3018c94f8167061e270c25a89b713aa2c7c40989a90c4a16cc18e8359080a32ac4b9884d1096213c6258ee91976341c41d8a05128a32b42858851077610d44c38ba500d2470c1b7430f9026189426b84d90b662e94202830e89b3018c0b384b7253e26dc31281e31026136226bc06302ce12dc94f89b70c4a078c40983cf09ae1366a608b83109a136226bc62503c6) (ReplayFast.packedGroup 6 0x5464bd8981094a32d44a58365130e1d6c11b82f100c625fc29a8bd911422294502876d20de43d442381510c7606043ee4265858613ec03a82650d99169603a85a51fda25ea2d2c981058601d47be84fb22721b1c2d289871cee25fc30b83f701b241bc4358ac71cd6171e37091fb12ed169616184fb00ea2e5c4b0913912963df44bc85a516e6260a2d2c2c309f62aa21fdc41b12ed0b0e161897d007a261c03a906d12f616943a889890b7a00444c0897f19660fec65545bd931225f44c08983004a25fc6598c450dba3eaa2d2c075058641b44bd897d0d922bac300898301b2045c92a42c392fa00f44c3898100ea09ec16482cb12f2252c10182c30ea23fb44bd80d90c2622dc83742c392fa00f44c382cb059238d44c48c450b7a25ec4be803d0386261a132c2c900ea13ec363826505861686031875a85870b2c4a582c312c20b244bc8265130e08dc101897f05e209ec4c085350df2227c45087bd0fa228142d08bf9174e007462f89271306181c0dd4265802201d427d892513122604165894b04ca18cc28b83d522ea25ea132c07509f6249416585a5097a25fc03a84fb124a262436e8c450d8e0b244c082cb05864bf4381864720de21ac56381ab04ca3b7a2dec5bd002232ca2dec3f71302343c4278a050b41169604f8b5707aa0aca2d0c0d920dd167e36a884d113e39c42d386f50df2113c48b44d18d4248949504475833228c47718e22889b09ec95f8fad06d713441b5440192aa018c4af437591122bcc74141518cd2299c1ba815106f5054e03282e0809b0a7c3088cc50406223c4438893140a2b1c3b685a104da01341ba8379089a0bb437986f11f0a32c471584750026053c0a9909b1f9636244c7404d853e080c66288930eda223c502861104da01346c1426d85e654a2026c611053e33144478a050b42080c449876d110e2df44448af31e2e167c026815b02a2057c1bd86f30de238ac13685a5080213d22d2c29f198a223c3df861116f5168631d90668b3f1924018444d853e33144478a050c22224c3b6820306ea1bcc6588e2b089a0de48b888871466130c23ac4750061061e3da818706f5100e0cc90dd1f5a461c2e884670d1e46e4a5183c9079e485401592172b96100c54a4587918a4e0a2b4c5a506f604cc94c4563934a274403189c900ea158c4df9237007a14c44ed875101b215a44a095f923be25648f789b28ad327440c18063007a276c3a886e1139214c403a86cf0e7216ac625832910aa25bc3b691cd250e25622b1c9a50b0e25042b489d100c627244ed85350ac5161e4d289d100c6272403a8f8d12b2080c2b489db01ea14d44d98e9710c515a6370875123f6265207ac62301e9158e4ed89d1030644d40ee85aa8a43081402787ca8a37138c0458c928a2f28c4053826a8a2b276c4e892691dcd143e14d850d8c8e3b3a284c8911b2a221c563932489d3439426f84e909c113f60cb901089d311942b4813b14b510764d286ef09d226ac0318167134633ec284803d133e089403a841d1d7213f458688e289fb269437784e91356018c0b389a319f6267427e89a28a1300f44cf89a309ee267427ec1dd0d01107637789a309d226ac0318cfb02ce269401e899f044a0774340899d19b20f5431189e9083a391a274c6ef007a267c4d289a30e3206cc71d899c89cb0cb44be44d991aa391223cc60d235d055e0ab8824888f16cc30b80751df510d60ba80fe885739c448a4241830200c211fd23f098d00f611f806302ce00f42a287670db20902202c14f0f390f1621583be82af2b1c3fe87210e3a142c286815708f228ea11fc0dd007a04fc37784c5047e15143e781670aea07da160c3bb0ced09061e2889e83ef03645ae419192c22f644bc40d394fa233a01ec4c500ea00f4069896d0322027cadc893f14d207dc4c0828103ba42d45be851e83ef00f403a84c50322027cadc86ef19e209043ad419181a625b401e90d3098a01d403181670322204cadc89a3172a24fa0c8c1f7032226020fbc06302ce034c4b6803d0c46434c2628405205629a493e89a2832318d44ab8063098a31fc069896d21a609fc0c8843526b2268a0c8c06302ce12d42628c7f01a625b401e8a6909d230544d140d3807a131403a8c2f032226040fb806318fe034a143c9d112ae181c06c86350b3d034e31a80d283ef00f403a8c2f0c461314377809f239a066416088cf0eb64b643bc8286832300f403a8c2f0c4613143778191013e07dc120cbe7050d0646262803d1a9a07741fb90d300c6059c63f85c70932227c44c8cbb0ffa32b428a850b0a1a111c093c127006700cc1df40d3927e07748698ccf0a3d00f60c880d3086a00f20c8c4c509b2064207bd0c70eaa01d4158873b15722c242498c22807b131409f803d0321034e06984c501ee0646677816681a725b44d184c50482064467780d28483268c4b684c5004a059c120889f1706077428b4191807a275c4d180f712da090444f87d11976136429d81910b66185c91d8cac83232144886898081ef268c377853b096a26c486980f712ae2a340ee84e513a21d9c44f88a11976281426383bb1f1e18cc0c844e5896a32e226cc03d09ca275a01ec03d0c2e13f201ec53b096a26c486981dd09b236f44e885b325163d5c46486431f2e0f6c68f803d106223ec41d8cd289fb274426cd0211361)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x284c858934506b6018c202c0591332101444f88da880b2e0c5908417015a272c4e9870d128504f630c85b3097a3ebc27c83d5071a37141cc84f70d2e1a7c09e840394260d6a09ec38d0c3216cc5ab83d50732463408184bd1f5e13dc5df8a9507a2444c09e871307621d740e781cb07390fee05686ac87e3554c22143d1828600d408141f18ade3d74375922f03e10e3630c85b3097a3ebc27c802907aa0e645ab83b114ea0e3454e43b1897a0f5430c85b316ae294c79584812be90e3630c83d5097a0e642d98b57231a2a54271919d1e56028a1adc9971336258c4cc89350a1e264a161c81f23890a2e15c840284ef12f426e84df07a2444c0234265897a478a11bc8911b2a14247f88a3a83e72c84284878483cf395417141ab8b664c5456092be80b3018c4bf86df00b213e44c081571132221c0d58819130d06ae4998025130a2ffc4b089fb0a3a1ab44c1875315ea3d1a0abc063241a018c4bf86df17d90546012851d1309021680388fa80b3009428280d1022e018c4c0897b12fe0164443889116fa365446390fd07ba10145b64059804a2614605897a809714d46954025804a012c4c180851296054402c898702ae26240c8897b0c1a390c4c04191805207ca0abc02500960544042802902ae07cc4bd415780c6012c4c180851296483408b847880b30094025898302a20214014894b126626040ab897b00b2018c5ef897e82af2fe427b83d506321fda02cc04b1306262432580851296181c4c08151126656944bd402580960214012809f0b7a25ea012c97d007a261c01283fb12f100964be803d130e099404281511d32012c4be8933004a32cc4bf84b512c22b64ac1404b822e012c031920d00b225e40c8898702ae06ac4be4157930205444998cb318960a2a02cc04b1302045c02c897d007a0fec4c340598eaa0364031897f010a252c43b897b0c2601644c38535100d01663aa88770dc21082025c08502a201d4025898702ae185c0d5805903ce0b0a0abc117010a054403a897d286a08dc1b2801112fe32cc0ab849b013e14020abc9890dba05440ab9582846f25f44c08151126625e44bb83150f9e2584659914683cf239c40a88768097262408b8981009608dc01e897d01ba000c9c381f68097079c4be803d130e012c0a8807504ee25848e38501093509de0f3897d007a05444998987002232cc042881d1295079e0258151010a00a40f388e7057a2fe20f3c97b04ee012c4c084a502a224cc2d98617058602144a58613003e01d408b8fbd07760f3c2079641102e11b40f342c3810a252c4bd861302a224cc00f89870eae260406c86170b662aa47de83bb09aa0f5c2488ae3071909de025807504ee261c30b805884ef012c03a8117130212940a88933010a252c309801f0c2e16cc94a8f1113120f6c2068811102e46fc0f3c84f1205012e0c88987130225e40a88085129624cc30b85b3002206ac4be8cb311ba25ec0f3804b0ea21b8432b8b98835709dc4bc8151126626040c18085129625ec2528897109e045c2d74191930202140a8914312f200a44a5893300ea1bbc01e897d0c2e16cc3d2897b003e129446e87db0a6a190c0b3906f09721bea042c085130e0b0c4bd807503223ed43a88989002225fc36e920d022e33720c8c085130e0a2c4be8191010a261cb0a8979022e26040a889330356451a161c98102a224cc0c88085130e58544bc8183022e0fdc25285af109a32ec161897d286a14041d881ab2b050b0e08b8151126626042528191010a261cb0a8979030616bc4248ac7058605440c88085130e585408b8933130212944bc81830b5e2124563801112fe03642e388b485871d4463a8988810b00f44be81910c3e16cc042897b09ee1afa042c03d12fa0644478896102a2260408b861f07ee129401584bd058626241ad82c7152602141f88d0e810b16cc03a853502ce021406e44279be6286472a43f190922b1c06c8c3086b712944b08237126625e40c182f10b5e34dc7d288490a92152c19791bf00610b0e0a889331302064403191f512fe18d44bc8535084d0a2e4b08265862a25da0d5ce35196506464c082c3130606440d582c70516045c4bd8265130e004490683f084cb14d471d85d902cd06ae0c8852f058633640a88933022e25e40c1898312f612943a182650b5e19fc031884913122b1c0d5419182a224cc3148979030616941ad8987046e0b0c03a81170b5621344258b8315e622e4a5e81908c5316941618151058e0a2c08b897b1b4e22e22d2c35b130e08dc16189830b4a0b1c145897b022e48347d585d980c626222d2c35b130e07740a8893312f2060c4c1920d0b56018c4248ef713110d6e1ad801124190d6e08b835b07e30b0c163828b07e10d6e0a889330586045c03a8979030616ac426884917062b1c45c8fb50ea2375c4c442c382a224cc4be802512fe12d44c08cb3058625e41ad8961022e312a1adc97d004a25fc01e8cb3058625e4312898102a224cc0c1898700ea323c18a87511a72266a161c97d007a261c03a912a84cb260408b920d0e85054613286170b4a099436082c300ea0d6c4b0815112f24c0c27d8adb11c625ec4c08989130e180429692ef02cd0d6e67382c282a3099431283650b4a099436082c309f601d44719307130626040a887511312192c837886b158e39ac0b3835b284d) (ReplayFast.packedGroup 6 0x9e40b48212880b059c4e5821d25ea1ba4b188657000a0d3c321869f034617ac4aa82eb022a18440b4827304f61ac44478a050f7e102c4b58ae5080a2682205c16713964bd40d189550c22087437496310cae001434f834f05d605a4139827b0d62223c3df8a05022a17ac0a58643138e10144d08a77139a40c431a891a880b059c4e58611138e436c5bd88bd092e007452989ae82ef0a54355888916623f8a06dc177016e036a201c5d307f70eec88f43f5897a43da121d10b07ae174c121844887e31ac41f3c88f14ca31ea1e8c5b3097a48d213bc4bd0b5209da1e5c62709f90ec604e80a305a90e6610e84ef0d6e0baa1c6c2af043a2e121adc0e702ce1aac4e5433b81ae26ba191c0e702d50c8644386ac84cb0cec85d42538ec21aaa0e0c1671396185430589af01ae27220cfc0af24bd063e0b389cb0c22183c4aa89af01a70ae4069416387ce10e202ec2a5042e0d041ce8d0902c6017453091f304dd040625e83cb04c9039e0b389cb033e255414f89a1054624f44e3810104f6039c17692d905fa070412989bb031e02a41eb888915e612f4633840a84a7151419141c192aa059c30889ca81cf04040b389cb033e2554146897f042e0a8c49e89c704f61bbc1238d91011626ec0738b9f0381067e0b3810104f6272c377819f13762c7c0cc832112fe0a241478253134224f44d78bc70b0e0d6c4448ad315e6102c47482ed0c664e3c16085d286b7059c60589ca86472f842054321820206640b389cb033e26ec3778b1f04f6085c5f594d101160bb419089a1054224f42c3846b0c021aa4a4888890cfe292a190c19929a20bb410b816713962f1c98e840b1392227c59089fa84a7059c4e58289051e2684060893c839f52244c8419f839e24f40cf8990839f2b04080419f8202059c4e582a1178e2682080c167139625ac14a829905060a6c4aa893d039e25fc4d082530c4e031627c81ad018a009c0cf81010d2212ec77583c707e903160c580c484a725fc4d0825302ce272c52f89ae84b3182435442539392455c4c841cf99361bbc58f90310b35072e31381990b0e3eb464241c182ce272c6318954831f059c4e58a5509f21aa430a89ae82d7059c35689ca82cb0afc313886082c34dac8a24151910e2df44478a05200e4a0c73090e0826b1ab444386d5161e4cac018409192ea035c4e28947012204fc4f08989015a311c51990b48193395418095ef0ce101ee162809901f501be30c85b30d3e01ec39e806f06920d4c06489f9033243741e983c923721a5c03e824b1dc607bc54a832281931c6406b85b30c3201ec0378d1b06a60d2419480c9098225dc95d8d10819318642d9807b00de0d4c1a4816502de195c39e8329026a054406441599386270460d899e82a31a7c1a985b3082e1a5a09ac0270c32032403e8a53084a12aa064c0d70d3e56e40e4802700c6186407d80c9177e0eec09a86ad110e28cc129897d1966374a09ac985138248041298c6b195903260df903707b6063a03dc5b30c321a7c3a580630e320ca406b93750bea1cac9b98d1b07d60fa40b7816506920d4c03d869500fa46c406481592b72009c0e040c981ae18642d989f90332437464291870776092c13d8709131e2c7c263882515a628cc444825902a101ee34f872b26e60d4c0b7816b0c3216cc2fa83e90e32035c68d806300f627e40cc91b9026a0eec883808910561b8413d81ca80f71a7c395937306a60d240b2816f0c3216cc2fa83eb26ea1c6406b8d1b00c60564adc81c900f605841dd84110192072e0458b1f277233fc4c741618d3e4dd430c85b30bea1cac9b9816f02ca0d2406b83eb06a64aec0ac807b2b72072401383db0396022c0b0897112d2064c501416186a6018c0b08c810d35072e59c80fa80f7009c34f95b907d218642d986e10d2e01ec0e0c0fb019206fc2088bbe82b30d4c1a4869f0bea0f6c03184c102b215f40c7c567132615c44c8415986920d4ca0c413d807a00da06bc38d07aa371430c85b3097a3ebc27c84f707322d5c319918d0206022c81a813d02b2444ca6690ef233a284c9fe848301ae063c9a282e105da3b644ef841512e5063e30c85b3097a3ebc27b83d5071a37141cc8b57231a040c0ac9113142604f48ce874121de035c27c903509064ff431983290e4222b44558d0716422bcc0c795d7038a510437a83fb1eb5063e30c85b3097a3ebc27b813d02b243bc1ea8399071a2d5c8c681032226284c06b93fd233a13e46e2903509060ca439088ad1a0e1d640238bbf0c66017c1f58a81031e281c0e781cb28820c845e892e082b304f430c85b3097a3ebc27c83d5071a37145ab8399231a040c81a8bbf07d23cac97183b106b60f440e0848d05c20564aeb413d8c3216cc5ab83d50732463408184bd08061a0c1f885b3027a186420186830e9612f47d784f907aa0e346e28b5707324634081903509ee18cc8ce8a130a4a1bb42898404880704f41c683d51b8a18642d98b57073246340818417097a3ebc27c84f70d2e1a7c351872906b6444c201435b871a18641ea8bbf07d20ec40e085f8827b0e341ea8dc50c3216cc5ab8399231a040c20b835b0279105e087946886b718642d98b5707aa0e648c68103097a1a0c1ad83f180862a5488986e307e23caa1adc6190b6612f47d784f907aa0e346e28b570732463408184f70c66)) (q (ReplayFast.packedGroup 6 0x273c073832311122bcc4c88077163e099c37c40779322039c4e7834f10e601dc4b580db139a0c8c4448af3097a0df4212939b09c614bc6e786f881cf01dc4b589910432039c4bf80db139a01dc4b581731342271c1918891165a105403b896b01b6273407384bd139e264487b89c90646222457981b724360974176910b0df20f5c633425d897a25fc0b98167139653dc125819912aa105c16940e781b627340738167139601dc4b58173134226ec58f86ad11122b4c57992b30df21bd44c882ed04320fbc04582470496066416980d11936131c229825c87df27340b389cb01ce271c3568c55111106de4bf80db139a039c03b896b02e6268434586930b6627241918889111e221c5698af30f7e2994519841f13762c7c9598d6d0dea264417683ef0eea1e4c0db88c5015e34a46a241b782ce272c4b58173048e092c0cc895505a6182c06885df036e02541fe8022883f16cc4e4832311122bcc349869112fe059c0b9939b083e264421284e30a5e35b41768d8c884b4e6c2e18b3a883f05cc0b389cb1582255420bc1c10e6226bc208c4f920c5036e06d8990878b1a4418c83d7175d04be2d98685118a4204154841e81b701dc4b589cf02ce272c0b989a106121fa406d8169169611244e480af127a180c4fd8beb111e10944aa40db80ee25ac0b38173061208644d089cb12fe27b4537888f0f7e036c49e8489082e255206dc167139605cc03b896b06121fa44dd89a1138e25fc10c89ed24221bbc06d81731342271c0c180d102ce272c4bf8a6f11261db410c89ed06ee3edc19489551a8a06647fb40db882229bc0c188911b2a2cb44448ad30b62449424e84a3122604bc26680db0789112610c86a105520d3c6938b4b176609ca210c17b048110462a185471225097645d8094830b0c246c4416b82e626844e3808b01522f0449e4077939e09744e48185139a104431f8a3102ce264403b80d71cce12f487783cf043e3e04271407782ce272c0b989a1052a05ac03b8888882309744e489cf10e610421a9c4590e290d4638a8711151604ec1a8873705d20d4c72a441182e626840b389cb132205a414a816b11122cc4208842115560d4a210c99121de12c46af43538d3e0bfc002822b06a60bb48ae93788823059c4e5817313420a540b5888f140a22244c886430cae19640028353022a01dc2d981731342271c06b83cf135e173445e861b12a90cee2da8efc84bb05cc4d081671396063e14a9070830b05cc4d081670822272a0b9c9c702ce272c22489c9030a273407381730d5a22244478af3140a264436b818f139e21cc34f833f0e9e190c31a85e3067624b20c7c719030a3fcc4e681671396039c356888915e6271c848825d138e273c2c08185139a063c4b581671396039c356888915e63fcc4438ac7181a3cf4018425d830a27340b389cb01ce11244e486ad1fe6271c4e788911b2a221c563825d002614245b6833b163d09760b38185139a272c7f980e70d5a063c4b5888915e6271c79e88911b2a097483087dd0a92169a12ec185139a059c4e580e70d5a221c56389c7139e3fcc60688fa82e706144e681671396039c12e86ad11122644579817302da4a6c793425d889227242ca83a3228a165c0b4869f091e11249be89c8830b09742ca844913921a7c3a986e108420ca43a391450296059c4e5818f12d6271c0b4897f05061ab44488d95110e2df44448ad309020d9421c835b137614bc28f95db030910860b389cb031e25ac22489c904ba16540b4897f0506460212ec481089227240b389cb031e25ac4e38479139e126c248829912aa455c7af84d1115a2c843548601084206540d192932296288405a825c8843059c4e584d1115a2c843548601170611244e481a30d460ca42109293016a3be451044d1889227248ab8c1f0c860712248c1670922272a24dc97f031e25ac0b389cb0506124622489c90d5a221c563848108f2345c4e741859a560612246c339043a3a92240c449139215bc7ae84798dc21d4c8fb869f0e6911260b38215139502e61818753067e01cc2af8561017110e6370875314d60d6e370875326ad0a762a488e50b6109de27c8276839f128c835418f839e063c21c41cf839e25fc14e89cf06b62734a1692110ea62d6a1adc1cf12fe0a744e7816913923a1c1ad429d938e2dc414e41cf9322073c4e681671396271c00d8bc70ea625544e78c75051a2fa20e7c35b110e222436b80e71466093c12b8d5f162a073c64d443b8a9218e46d644399392059c30189ca88430ca413c821d1321105604580a905be24f2109c16d042505a60b48415163e264410e83f4882b059c4e58169139a039c6c9441185e2039c51b4405aaba295a0b4c1690dc210144d083450ea613440b688a91321101637081690d3e0e8c20884051322087413c81711c0a4c242ff8daf05d5101620a8421055224f40d1895502ce272c202816b0c22223c212c7bf25c910860d1895502ce272c202896b175a223c3df84178c22453220ac41102ce272c20286e102d21a7c1d1856f1322087413980b502e238147e593091376179c21d94d305d510461a78990880b1a7c13d840512aa068c6e0899088171b841a28753202a05c426844058dc2059c4e5829f05320a8c4d0896b127a0d143a984d1042e38fa0b4c9910d3e1ba4b18821d069e4bd432b8005080a) (q (ReplayFast.packedGroup 6 0x18c09f800306520d2c0028161022607740cb816702350586008803706b2018c09f911d0a5e07740b041a18672144207bc07f007e0874375807509721a5c07b85b30b6a37c429694cd03421b240e384d504b5071e01f821d0dd601fc03a84b90d2e16d408d801100c6138c2aa82630eb506862da85b31be253340318011006e077409f84b9038e138c2978f12832f14bc0b0d025181d03de01f801100c601d415a80f70672189462c40f780ea00fc10e86eb00fe12e43a2869680af2ecc09c8d88807f00fc1a786e900fe087402b80f7099e065c733849304260c2c7268f9081ef015c01f834f01ee087462f8d89028e058457f8bb326b505860a3832680af00fc374834f00fe087403a92e900ae12f49ad94d300ca0ebc9a14057807e1ba403f8075043a4ba425e8057069e2bfc13982b721ca13a427186c3075e0f8c3a381152289015e1a786e9099e05840cb403f807e00dc372807f00ea087497485b300ae2ec427b862304a9015e01f803700ea087403f84bd0dca4ba42da85b323f644cc18a8077027e1b747ae93f503422fd415a8f8d10e2189445688b100ae2e1c3e88d031b2a1c54a3192590bfa0f5c619851b0526181449c41a1807e00dc372807f00ea087497485b31d2e03648998077027e1b747ae8bf5115a22bc6818a0529c63a5c0ff403f807e0ac403a8b09016a036403b813f02e71b747d34155a2161d9201fc6ef027e00fc03b807f03661d6c6788e9702aa05cc97789b282e71bbc09f80771d2e05542ba8e8f115a340c4578a0516363c2ca314155934627444ab8635192d00fe03b807f043a035c30b85b32c7e00fc09f807701b2055429a8a8d12ae268c31a8e74807f01d403f80d7027e1b741588b09007e45920b5cee70dee25b417889a282d34f1c17041558b0a3c4a03fc07f006e1f3c10e8155069e2c7c0ee87cf193600f44de86e900ee1b6440c88990ffa24a20aac7cf00fe22cc01b407f81b20d6410e815502d21d441a781a100fd05a63e78f6d02e604fc0b481c30e3a26fc4d690a71159055606c83590f9e05ac03f813f1eba05520b5c21d02d61d441a781a19e86065c1099144832f1d4439d41738f9e065c0d0807f02e5068615a87cf00ee08740d194f506da370419480b51b3a04fa0cbc037007a032c4cf87cf00ee1b6403a82b5043a1a9c0cb8b1f137a1be444f8b83034211041a781b7a63209ca0d0c037007a032c67887190eb5065e01e82ed05e222744b4417380ee04fc7ae8c9b0dba3d645fa416b807a00dc2628169843a1b9418a80750b66185c34b963f03860f620b3c07509764ba41d784dd0a66138a03fc6e500ea1d4403f414ba4a2052c220857500ee004434e414b86b61d444d3413781ba265a085c9651bda267a073d39b04b901de03b92850073039c4e481671396180c07389c9007225ac74381b681cf059c4e5899101ce273403b86d302d225fc09b895502d618f451892590296183c4d7806f02e6195c32c891902160b9a0b9c69f0e56065a0a5c0e7139a05ac518812302e626840b389cb138e00e44b589910c7a4964319816912fe04dc4aa861b0b6606dc4438a33111e281414a80770da6052c0d0825723ca056c19490610ce6190c0cbc2e305c2395408582ff0009052e34f85fb0bee2964321814b20c243820b5c1731342059c4e5803912d6264407389cd02d225fc09b89550c3616cc0db888916620a5403b86d30b9a173c0cb822b05da0d4463e8714826f00e44b581b711261db44478a0502ce272c0b989a1052a01dc4e386110406310409b862d26be38aa09bc1731342080c0b389cb0c2200e44b581b711261db44478a0511122b4c14a80770cfe271c86d8cb1117a15a431989af01ae27bc53889ba807305cc4d08167139604dc4aa829f007104de4c8813701ce27340cc8380826f01dc942808b01ce273403b816b0a5e0c843698a31063604dc93392ba82d7059c4e5816b137601dc33f8173134233fc264828915a625fc44481690d52180c4e4416b81ce273418c80e7139a01dc0b389cb02e6268419180a9127a0a843568891165a05ac58a92bb030a4a12191c4bd01ce273403b86d304b90c8697f92ba84bb138c62e83d70b964ef2073c6d700ef039c4b581b7110e2b1c03b87191eba2fd20dbc167139605cc5d689a081cf059c4e581731342039c49e82a1064205cc4d089c701ce24f40c1816713960a8403b8ac7151e06dc4e686ad111222445908af31b2a2cdc47b825d05f739c481c8724836f2b1c0db8329067906de4e38173134201dc54780e7127a1c8438f82fb036e273217dc1731342271c0c1816713960a8403b86ad185a22446ca825d9246070696d9458836f05cc4d089c70306059c4e582a1044a1bbc3568891112636543b6837906ee11fc3f282fb026619ac2d840e781ce25fc0b389cb02e6268403b89c714de221c5638b8a81cf264410c8167139605cc4d082a901ce255414f8777036e273412e84bd1b2202a40e083d705da35bc271425d82ce272c0db89cd02e626840738955053e01dc4e389bb163e1ab42848889110e22445798ac71b2a3fc450a40e78332039a0dbc1731322086403b871902ce1b941848d271b221d7450d40e785522644073889f16420c8c4e6830929a1039e4c882191bd209144c882ed0612273458f86f881b70aa410b8ee31a4e42a203bc0db139a) (ReplayFast.packedGroup 6 0x4fa001c03f007a0894050806b00ea000c3e78c9b00ee012435a899f02ce35a45a988592b72518a024c00300aa032cb07813c800700f411280a100d6027c27d84f70056033c01b841d058e05a409f807f0dd6000c312888d245e0124917916f024a2932067c09f09ee13ec050806b002201dc06782c70eae583c925889a819f1ad44d2899d096e474a04fc03f004a02841ac809f006e004403b80cf0d6a03d41658197126d03d600880770142033c25b806b134a1ad403a86cb0ea23342067c075058e2b6a04fc03d014201ac03a8b0b083900f6050806b00ea027c4d2896513460c5401b803d0c6a267c59994bd0d76582c07a8076813f0364035803f004a01d40b4813f013e004418a807712da4fd47ab8a51115a24c45c1870c813f05a40c88ca7033200dc1ac81dd02d204fc5fa88ab15e6027c066c03d06b21f3c06689ba813f00dc0ee8169027e027c15e9489176203640358359007e009403a852d034d027e01b803d02d204fc04f80cf03ee12e423940cf86b201ac01b81dd027e2fd44588d95007a036401f80252212033c0d3409f89ee027a0d3cb071d2e376a0c8c037007a01ac4b481b327e905a603586e90eaa0cfc39c40f5a6262162050c36500d61a9c0b484410ac61a9c0b4844100c600e405081a7006e0d6401f807501ea3e340c884b706ca359c8ad41918c4a13dc66c8bb107aa12f44958b1281eb1a9c0b4844100c600e41b280a1034e00dc0ee806b007e0094143853520261a0407a81db032207f20edc2030c0e1a9c0b484410142069c01b806b19ce2dcc67640f580d6254407a892e834f1ba43a891fa81431a9c0b48441014200f401b8315007e018c035807522b20ca43a88c9b004a0c3472e803f06b22bbc01240a180d60d9435381690882158c01f802500ea028418a91590ea225a4194830d04fa1da44a940a180c63db44de8c9b00720d6401f802500ea00dc58f80a11b9a335c0ff895282d30d94035803f06b21c640b480370022301c035835902d200fc012832d006e4f4c4568d0706ca479418a80110e3201ac01f93f516de0d0c66c41698c6a00fc012832d007a069c1b2803f004a0cb40ed88ab06b22bcc50f864702d222b468186ef0e3201ac03a822119ce17cc3ad94e311ea47345ba8fa28443341c01f8025065a0d9403a896d16f21ae47c6894883b70d6452041a78f9e17c44dd4169915a1804377871906ca01d462c803f004a09ecadd40cd903226f2050c8191aae5792035c06b0c2e035c2d980cd014200fc03a81a6824b40d418f40cd862a00dc01f80a100d61b4410c8359004a033411d82fd057a04fc11080d91dde01dc31a8169127e04947ae871c824b00dc09288ac82d315d49898f9a819b0c5401b803f014201ac368821906b200940b4813f01b21d6c43b825503b601dc25c80031dde2d3c2db80cd1ab509564d18957151a18d41968a2b1961076e283806b062a05a401b803f0eb621dc05086d103f905a6050803f00d61b4418a803700c600e40b481db03fb036401f80250c6a4c4c418886d096e05ac55784a883b7035c03541c78e1a24da0b5c70d125d05a618a80d9006e00fc050806b1346255c10180d70da224fc0318039004a2a346c1886f024b2e0c0ee8d84814301ac478861f00d6028403a812506ca585416391f511ce3e7c09f802b097a16cc5ee888d00fe1bac777842715bd01fe01b81dd01b201dc1ac803f00fe00920b0c5a70b5612941c34125838e00dc035861f02d6049425e80a1007e00940b48161027d05a62d9806b00ea1ba40ed8df30e9640142cb8f8f02da05a20b0c4c102c2345a0b5c1c70b42071c1ac803700ee18d40b5889f21d601da0e3c06b014200fc2608359004a004406c81c70ea204fc0b08726838f01ac0e1c6e523f5065e05d8cc680d700fc0128197007a00dc18a86e500d6106c3a881db0ade070c02a8ed7253a1c4c13d82ed038e23e44b641c7807a00dc18a87cf00ee0d6401f80250a622d4c03b8531096a335c57e8930838701ac0cb803d006e1d4420d8315007e0952035c197007a00dc18a806b007e070c223406b807e04fc0cb803d006e03643e78077096a0d64b0a8f7700d5065e3e78077007e00940cb899f03fa00dc18a89bd12d209f40e38ad7027d071e0fe8037032e0c5401f8751038e09565f182cd15d5071e01f802503fa00dc3a887cf1eda01dc1ac929d038d07f60cb899f0f9e01dc1ac803f004a01d437781fd137a2c7c06c8635103223ac45089ad140a32c44a98c9b024a335c0ffd5b9127507f601f802503fa25a40cb907f133d079e374806f0792079a0fec1fd12a61bbc0cb831c83fb1bbc0cb899f0f9e01dc01f802500ea07f44b48613135a30bc49d89bd163e404a0fec197133e0bc401f8025050a1bbc3e7835903f907de4d68eab137a032c4a9861301b21f3c03b83591ea24bbc38e8037115e226c5028fde838f3b446634197807e009406581970f9e01dc1ac8075145a027c49d841b137a1c3401b8f1d1031065e0658953135a065c18a823b006e04fc55689bc832f00fc065844682cf267c29889a282c322b4683916d240e095a03fc07f1f4d03de23483b280ff1b6405d8c90807f00fc375821d02c20bac01f8011006e0874375807f01ee0aac0ee806306b204fc089811b02ce14bc0fb416181ee0aac01f8011006e0d6410e86eb00fe)))) (q (q (ReplayFast.packedGroup 6 0xb461128320850b0b440fe828504a9123e354888915a645a2227c675089e19ea1e0c5850781104606c8410810315ec04043ef86720fba0d5c61b03550b0e34682c282ef183c0bb425d897a097217fc65705fd0e663958398807f1d4c01f412f8b6a04ba1bbc75306ed120628386ec88ff141c2b2411f8a0e047a221c50708850486283812080ef14ac03b44738a4601da22cc52700ed046e08d80768223044403b443f887e01da224c55500ed111e2ac8076887b157403b4113822601da21dc55700ed10de21e8076884f156c03b44259c7a01da20fc4b900ed1076371807688371bac03b44178dde036479e44158c2616421e0c4b70781104656581dc823b0474a7143958dba0e521fec6db0ca50fbe1578f008033188400c43e3908604da1f0d2bb2a1906ae42981aa87b31b5c21d415981b205621e3c70724950ed635781dc8767437c0ee43b194e607720e9c1d303b9097618c825c875f0a8c5dc42ff80c20bfa1d5c0d7076909d60588274874b185455d40f1a1a203c2169c30905a50e660e2937c8727411409c438f8c4e282a1c6c0371d6906960d2813686b31aa40ee412fa37204ba037c35900dd0e2e1a0838c835b13e40d6421b8b66086a1c3c621078d0e061538b8c802b1a1c00a4377862620221b6c75318210d66310851286a30a9c7d6434b8c4e57ba19ec61914a5065630d819483970afc0e5414d8b66053208ec11d04750c9e3a6823a86471ba4b184321a96204da18fca3f037d0c7651a8196862b0e2c09b430da6ce08ea10ac9f1032d00e64fb8190802f005c12a400f9ec6072413d8039052a0a6c4d18937042a26940d1800f133a302c4438ac718ea26ac6e0898a801f009c007410f981634ac06188871122152c2a48ac71b2a004c47f40638a4a01da01ccf63039209ec4b282a112620c344b38027007253c400794ab13ee39f2007c621001d00e618689671ec6072413d803912de043c31085131c9d00e60318c39007235dc4fd430d862a25b40e4827b03260c744b7830d110e302a186cf63039209ec5638b7d063e13c405a830c863f3d8c0e4827b0cfe30e403194f112c63094390431d84b239cc44380b5158e2df41378bf3065219fc61c8b4923d50c560e48f63034627dc5e194aa861b479c1b641b18c1209641f0888716fa289480d86550361077e1e480990fc5003e0d1810f1dea077c0078e4e859f18d4167430b81b207746f289da8007000c80c430580060ec20acc00302b1072600181c885cf000c34c42d780061a7216ac00305ad0576001815c85a7000c3f442cd80064bea165c00320750b260018ec2858f000cab442bd8006242215bc00307550ad600191b48563000ca0642ab80065202143c00326f109fe00193b080a7000c029427d8006424a134c00309fd098e00182d284b7000c16a42558006256a11dc00313a5088600189a68427000c3ae41ff8006140a0fec003130907de001875883bb000c4ef41db80061d7a0dfc003136906ce0018504834f000c50e4197800627020c8c00312e105a60018942827f000c352413d800618aa09cc00313b104964b9853512d903d6773899281bb000c95f8985086e269a067c003009a265a02bc0031a062c843558bf6809b3624350821d069e015c13982790dd203740f7864108ce01340d180cf024a2efa026c00300c61ba410e834f0d420bac1828139023e01e404380dd03de19042338f550c660bb402b827304f603d406c869709c604f438286f7054e22840268a0513b2256c78589a6827b1a84374821d01ba018c1a782eb0272047c043813f00ae09cc13c925d07264b7409e85ba827f16e434b40dd80ae04fc06e80cf8d4208741a7827304f217ac06780cc81bb000c02b821d069e1a8409f92730dd20bac1398279060a06a403080dd232d04fe10e834f0dd20bac09c82ed0d42015c139827b04f203d40b481a3054e2e040df83270baa0eec09f83cb00060d744ec89b5274a3c9a09fc0630e32346c1ae8003027d05a610e834f0dd20bac350805704f204f40b48305150e165c97a4169843a0d3c35080570dd209cc2d981250b9d04fe8348911138104f635080610352195c2d9900525e9049611e8d7c809b0364356888915e61be4969804d192904362da83ad0ba503d6350821d069e015c13980f5019a1ba417180cf8726033a02bc34f043a1ba402b40f581ea0d3c10e86e9021a015e175806300ad0436001864313be0d3c10e86a104f209cc543827b0cae043207ac34f0dd2018c02f83990dd203d49b592f481eb000c350821d069e09cc02f86e90426541c17180dd87261d7a06cd03100c64ff2067c0030ebe31da066c6a111a102861508946813f13e41da407f83461a8c08785b3168501d6304841112cd01ae189805586322f6a024c269074900fe37084da8007000c06e403d87c24b9a01bc0630071009694789ac802316bc2d585311d55000e008803703ba0124001806b06b205a409f8bf5115a340c01289d12b8e519a012c011006e01240b4835900d604fc0ee8bf511562bcc01e80cd115e2814456803f004a01d402a853500ee06cc6a98f0d059213ec2964055802200dc0248169027e0774789401180920d64008841b071e036403b813f1eba0ca425b8cf68093000c01f8025007a02840358075134a10744d1894f006e09fcb05876914ca0ca4457915918ea) (ReplayFast.packedGroup 6 0x18644f781970776225425a8531098e1d4c41682210fae1c8c17684950e29084626782e703fa0044220863503ba1b842d98633037e084409b82870e2a0cae92c83d719e90a1e0e184390d3e00dc2b0855f0e1612f487782ff079e1eac22182e114f2047c0b68286842309540c885b3006e065c108835b05aa2b8c2328cf4842308ec29884a50c6e088410184d1065608443248f2301f1084631b842111ee0844177826089a3080c29884a509a222f43248421110a16c2268c531096a21bc43a8cbb1b2a57a45dd80f90061133e2678219026d133e0088441044a000434f80370c6618d40ee86e1152e088411d85b30d2e12f40cb85310c66053412a86df05ae133c8f781bf0c321e8c4f744cf8c923f944268ab489533ddc63a40118022065c24dc6db047b1c6411e44958b9e1734232957f08fd01ee0c6807a89271a8c0d1909c8897106c9288711084e4962008c44b002112462da83cf0b99112e22586db047618cc09b8303237a14bc21d86470aea124464c8138892308ec2ba80d7168a06fa236c5b30c36342a225c63503ba1c641dbc213038604da1d6c27f026d0d5e0df80d702710d560bd8458852f107c91a4161887a0582138c11b011105960e481650509098631b8724847b0b5c2208fb11a2d08d62ba859e82f7107c81a84e3079e046a0b0c427008d048611d8575096a2412086c29702d1042e2a38f44820b05b409040e188e652e403b40839fb6222ca3a8458804b13e459340118c6a0772000c0010dd21b84a8e400180224d8432b81c500020904225801101061a849b0865706aa0d3c95d83570b3a4dcc25884bd04d20d144f986a911261db44488d95110e2df444787bf111220ec569936108da18cc01b8025137a042c75585710b5e05ec0704025868a00dc0128ca90ae243f429884970a160f6c2188494804b00b419489a312ae26c414f82031f760de417681750e2a14bc264808b04c2211449f40018482112c0088083068a1a849b086570c660d541a792bb06ae00dc38c92b900021c443878b471a360c6c297856f0b664dcc2e9802d04d227cc11e823922321aa4444888f110e224441d8a050f7e2df46ca850b004a05843178dd51346255c4d8905907f2436a041c34f25760d1411086a126c2195c11d835706aa18cc01b859d029a4dcc25884bd04aa06fc0cb82d70a62343c8f78d0d109500461208217264e112c31986a1006e167425884bd09221d4c00880db05521ea4a8982732c6e4c24840822d0e9e4dcc1db810d0c0215bc784802d04d242fc082852f0116020c354888911222b4c6ca84c90211020e0cb823b037e203465540118896090431984910ea6085c2ce84bd006e12c400889ef07a60eec1d693bd1dc601f4297824704f6020c1108169032e0b5c11d8cad16ca3002041c6ad11122b4c263810b137a24ec2b88ce28023112c120863309221d4c10b859d097a00dc25885b3264e1a840418601046a1d3c2b791e904e609ec13886ad11223654249899d136224e40c18010892709c435688911b2a221c5be888f0f7e124c4d1895719be24fa249cd0f16da13b40b3817b07ba0382138c22104aa05a40cb823b037e007c2988e5f1a1d08d612086a10c66112c2ce85b3042e00dc04184910ea64c9c32186590cae00142f5827104f209ec05a80c7021a08f438a852f046a088412a823b23de06fa11ac6ad110e22445be8d95046a124c4d8857102c1124e4488d95142244444a74235918e24fa012c10b127600944a94083897a085c2e683ad176e020c38a823504e512462d9859d0d4200043a487470b9a17aca5f4471809a2662225c04d2a391036356888915e60f96968876687bf35dc356424180de064400781f58926305a05fc47107ca203c3cf80be822b009c4f540e18c6e090204ac3e5012a1e5c407401d803a25b2064c6270ba900760c8806f12ca00e44b78037001e00744b386b1111e224450288171b2a320c25290db0ce604541ef80c90aee1e243ba80e10842060c83a93e681c316c496d80e0822b129486d840d080e41d483d8b6d0b6215dc2b980e18a6e00c2064c4a50b5e3f0c210401d822a00e40c8806f12ca03840648949003a003c55e8b7a819300dc064806f0322003c4b280270c4e24c40c186b1110e22445be8d95032643f4ada85ae81c3045400e8037007206440378965001e07d43588027112224c45968d950306038404581ff174214bc0814115806e00e40c8806f12ca032400781150d6207d431388911b2a221c5be819321fa27ac1ed8969085213e424b8c3b126107d601c819100de259400786b111261db44488d9507ee00dc4a48203032607d427c89310306237c4608b2f207214d448941f5896e064c0c886b1112236544b481ff0a6207d46548dd523c2112c0688fa8822b00dc01c819100de0324007896f022a1aac01c896f111e28145328491092e2cf2248c949032201bc4b28c8321b504560378191001e00dc313904d085e1184624896913d62822064c19107760f544b484b50a623752037c4a90322126c605896713f625bc3548601092202b41738027022a09ec549806f12c61ba406441158b660bfc8b0833c8193009c064811507a613065408004897734f400244a9893612a44b381910d5212443008611007209ec25cc07f129112a60c8849d9816126e4448493a2d600da248c6ad0321)) (q (ReplayFast.packedGroup 6 0x32a401b80630dfe229c2bd8435018501c60288485063a125c22b825b05ce02b401381e1109a2c844fd8071218625ba0f0c31d04f632a401b86ff0af646242d7852f02ea4f6c0314051801e0b9c002820b015a12b401384ab08be11842cb95f508ae0c7413d862700e207840fd805106861a2c5e5434385ce189c18e84b306861c541ad83030dfe4aec2544343863a173434286910e9e11cc37f85310ae23c4c185407188ae125c17380ad001e09ec12d830500e1096e05a939706860a0c08b8fe71706213465485a7084a14bc12d8da0868702d41208ed512e90c1601383c900f60e3a038c627004e2a4c2d983050d0e27bcafa805f090e01c2182c0270c4e16cc22b834b163201ec5e5804685bf009c549834b077616cc7f39059016a0f6c214845722c2017c540848700e2011c3438b1900f50b6606b89dd12de184414986b1110e2b1c108429381ae09ec151894109f22952081c6070c06095202cc03500b2035c03286ad110e2b1c08189dd04234f0c68b4103a0e201961128299002d016601a825501ae04e4303844105ae50c201ac3d5097a189c11c803506861374081808b00ca28344fc85d10c7a40d45888293042206440b482d700b20d6c22086db1c4e2fd202cc23b04420edc01b84b7026e2d2c02c8cbd215a0b7a108c293006a0d0c081806507aa189c4fc808b01ae2b84108429381ae08e401a83430206189c1ea806513f240d414980ad001e0d6c45492bb05b225bc4ba81931bc90b6614d8947128224fc2bd8de4852708e401a83430206189c1ea806513f240d40c8816905260a0411081fd11520c8212dc41d00ed019601a8343020612f411c86850d161a4c2da80e722265334518870f0e2a019412d819102d20a4c140822103fa0e0c92e425b84f602b4007838304e5019601a868b0686040c2da911314621c5417684bd01ce022c06b80651902084612081f1807225bc4ba896d1fae1ac2032c68b006a0d0c08185b5222628c425e80e701ae08e41ea819102d208ec16b851b0f9a2b1c5be8d17088200dc032870d02ad00d606b8239097a036412d8211006a040c23190350c8e07c4342868b0d2616d4a6682d9060a004409c81dd04760b8c29a95cf273a01da182c46301b21ab44438ac717ea4f14174c2cf27850b6606c827b05d20b64056888704e62b1c1948a4085d309ec0ee819102d208ec1718293050214d411081fd00ee1164139848b068107c606b823904b600d40819035042212f423180d90c4e0f545068ba5078611742418bf5061622b44558b2115e61bd416c823b026e14d420d8076806b14bc12d821101ae08e41ea846305c600d41e582d908c6221c5638e8f0af607c44c942d98d5200e44fd8392806b14bc23182e303ee18cc7aa803503d20b64356800f04f61982171c1dd05ae3c4a16cc4631112221c5798ac71c5e4f14747425b8c4e12f41ea87c513f21a4c9cd84e305b23d52108c037096e084412d827787be00da108c0d7048208e4108803701b204e40b484b7026e01340fe80bb1ad21e34418879b1ec9096e120823904ee05a4140825b00d109de12094db04b7013419042398c4e035c013809e80d3189c25e83d503fa016403494da84534d2c09b4211806e03640ee89db128a12dc14d921c83d710942ce41e788360b8a0f2c2a90eed067617483c90235060e0d1914a80f3047c03c412784ca0e8208cc2e50d2a1162063c28102d102c61328136807b0c0409b40118c6600442208037018e04e431a81dd0c8a1b840938439044200f40df83d500ca07f408c80b109f20aca08cc3d5027228346608ffb04a902c611d8169016214bc80940b18476060c38a82ed05ae12dc8099281164614dcb09406587aa10e437080650c4e1f141e58343023228342ea871504ee40d43498ce9047101961ea806509f20acc35084bd04224cf2032c037096e0b5c09c82550c0e10e411086e10c8a1b7c11d81690306315c1ed80650b6a0cec11484bd06fa06740f584310e2a14bc0f34065897a02c435084390dc20c1412e84e304b6157c90c813700ca0792182c0b1060a53b201ec0110882031c09c80370dbe0fdc01e4127818e18dc0088441006e1b7c093426385aa08ae1818136824f08ec0cb8531096a04e416b8fe506be20fc5f6803d216620941fb8127099100f616b803d037d079e28590550b55051e123824b0332098a063c4cf00221104319863503ba18dc0f38147018e084610e8136818f16cc31985d3018e1b8401b821119ea067402081eb08fe1c52108c6e10b661a7c97441478476084430c85c9037e12940a380b10dc216cc34f8697096206fc1dd8037047612f40cb8531098e2b4c4258caa828f0eec370803704760cec1e68197096a14c42638ad3109608ac3878711028e11fa115c0370ea603e42d884210441084606386e10b6600dc2e7822b01620f3c1e68211033908ae37085b30d3e00dc34b819d097a0114108c04108fe2402063c5b30d3e186c0e281a3140e173432b83a914b24d8405880c704f1079e00884410c6a077437084cf032216cc31982110c36173444a8753039204dc30d85b30dc21734236803703ce06fc11587151cce2edc23282ff008e1eac545422b84760bb492c83d7032e08ac29882d724921f520f3c3d324b2079a108c1fd0022110431a81dd0dc2133c0c885b3006e08ec319821101ae) (q (ReplayFast.packedGroup 6 0x128433e412783ba06fc11d82d7094a14d498985ac80f712dc2988fe7099202d40bf403d8c36009c54995f5000a0cf469e807a801300f400c800901630a0c034c24119d500f600480ad05ce00f418e80b104720c7a01ec069007902c60048019050618cc0b8896c80d3002400c8283048225d41288ed512d900f600c80090506090466a89751f62383a004c0690dfe00640c8828102d2002431982e7039209ec01e81f7024e062c002820b0296226456380b08297077406c86f7026e0bb4132839e824f00f403481f703ba03640048633039209ec0a588ab15e61bdc09b82ed024d052e03486ff01630b5c68b403d801200f405881c8807b01a437f86db039200640c8828102d228c40c68647062e0b9c1b2827b07420e7411d8707040200f425281bf006a0c747d8807d8db61c740a58136807b1b6c3198679007a28aa034c1c900fa18cc11d81dd006e14d406c8ab6801318cc00c81c900120904141807d0032090414181dd01b200dc11d8ee7114636540348535195606fa034c01904820a0c1408169006e0b9c013862700d20c742988e2c80fb28c418b82d48013006417386ff02da00240c8828102d201f40df80270c4e01a418e86db1f6231d203ec16d0012129400c819105021bfc31982e7035e07241b2827b0c8e01f40ee81df1e26152c0d641df80120b5a0d6cd171e2622bc2a48a05105e19e203ec6db094a05a4030805f0c6606bc518863d062e063401e871f115a22bc5028679059a08041d3839d0e0e01f41b140898d66078a03ec1230db60d9403e84310f1a12c4417843300c500f651883170c7a18cc1b28329007a0e8409b82010e0e19e40a5913c80fb1b6c9368631007a3d2c100886d0cf100260b6863300320a0c004831f19d605c2004c16d015a07240f082e7035a0c743138027031a006414186ff0c6609ec54a831700fa0804044896f07d63b5400480b503be10a20f0c019050602b40b686ff0c660b9c0e48a3112e633ac167896f0c3605c418f802706960e3c540804682e3302c55f85e282db006411d828312d900f6194803d0739053e16b872125c222ac176822715e6308409b8e2f032e044c297847681f70cfc09b404b8d0e11ca00cc019063e07f407d8c0b110e2b1c0258e0f0dfd04160fe8c0b110e2b1c5ac88911b2a222457984a50daa03cc20b8581053a23fa025c1fd00320c7c4b08981181622446ca888915e6129414d81c906ca00dc08289870a6a012c20b8ee70b6215dc31d802e820b00dc0fe8019063e25844c08c0b112236544448ad3094a183c14d81c906ca0d6c21c852f063a343c2d88539096a15dcaf4802e81f703ec00c831f03fa07244c08c0b110e2b1c08b8d2b0a5e0d6c68b86fe81f7006418f81fd0c1e258414d82e7035e07241b280d9130e260460584a51112223c5798a05082e03cc0af80e313120cd401b87eb1dce18ec3ee40f383fa012c0878e7a81c716042bf871b0a4219ea019c887158e15d429a81f2803307f405682e701e6260c08b862100320bb44c080330dfe258414d81c906ca0d2c2d980d7063a027c06c89871b424adc5148d371f62576c32790c8813f0c5c509406989f20eaa00cc1c903fa02b400c818d03160b9c013827b0696189c1c7804701c601a200cc01901f501a6173862703fa00cc37f89830c96180c0568981004e045c04f94350012327c62b401980d200cc0fe80ad13020b9c01381c904f618841a5838f0b66035c0238a81142600240fb8019074101a603480fb930603ce0fe898100661bfc7eb89fa80d307f405681c905ce06b418e898100661bfc01380688113180c325920513f501f613d82e7039202b40138627149e06b418e86ff06fe01a60048ed5067a02d403d403383fa02b44c080370112261c06c81c900fa06340c582e7004e0fdc4b0827b0696189c034838f008e0c7422280330c06260c071ca93098100ce25a8535148e00cc6ea4089839207f4056807d05ce1b843a9818d006e009c1a5862706b60e3c51880471426118421784291dfe1a1434886930b6a03cc0758bc9020a022203ec1fd130200dc17381c900fa022c07180fb063a12d429884c915a6222435489fb0c02260c1a5835b0b66051450940fb81c610e40e440e3806e01f4173896100d2260401b89870a6a022c18e84b509ad01f64c082e704f62be427c831d022e14c40fe80ad063a0b9c13d84b300fa038c30086a91112221c4488ad316fa36542648fe720b216ac04580b51c9605d43f1831e81c707f4004807d077607f4056831d05ce072413d8d2b063e009c21483db20b207545c188370116213444885ab13f605d44c187e307d62a4c19e84ba80fb07f4056831d05ce4ad4656887f0c02209456983db16fa212c7f385a7016a125c1ff831f004e10a40fe80ad05ce0c140e44063822601da028c14f005d002618e82e7015a003c13d849708ae014402f818b095612b40218461004e018c2b7817102da03ec004807d01c621344568ca9006e01dc37f86d317e9038e056800f00a2062c173805f095a009c13d849708ae12ac230806302e203ec021800900fa022c104842302da0c7465d8c8d0a6201dc345916080c70c7405681e1016a4e5c071806283c30c7413d80fb03c2022c453884d00c601c665d8f6a80a3115c24b831d015a09ec12d8051090a01c4134831f095e302c23088911b2a) (ReplayFast.packedGroup 6 0x4aec4c9898d0c8e183c0628fc5087615bc0394263806e1ab444492bb20b90976120827b00120a440298dc084a3094487e425b830214dc5d04251806e3f0c400423193462e244c04209836640d410484dc8457044c10484e309ba082e05381b283f70f5413541f38b6648d20f1c1131461077e87f897480e7107c03940e78dbe2e8a02ac0551dc6157c07341c78d62221c5be858913720f742c18f32815725e44d186ad1992071a041c41f0106137a02ac0ab00a9075642d8f5682ff540c1f04083883a107c070808309b905d6386898882df0fe4636416d8d62221c56390ff13350556300885313e5053e38a8125979a097202ac21300a9039e7718309097a18f41eb83c50aa2138a055c319097a1b8412e80e705a602ac51893bd0e2a0f5c2a841218ada262a08ac28513ea088207dc58d02fd031e04382ea818b1b742ba8fc4818702c423683d71cce2b8c38a409784c6110203dc23b0d52302c30080c5136101ce20e870f0e2607bc239845914fe5612034c43b083a107c13f826500e60e240d984df01ee055481a8459091601da01fc7ed1b89000e22081390006176a012c1dd036a275200cc53b1c590026004827b03920b9c063801900d20094220803f047600dc0ee831d0a7603640c880d106ca0b5c04b8409044e1be469b8af302ea20c403d4097904a2b4c65d8b7d109610aa01fc019006a0b9a012c069001207741738019006a0c7416b8f130a8a08ea004c1c900120094571803f00d20b3438a403f80d20724004823b012e00fc37f843b0aea12dc08a4097804a0724063806904f6030c04b86fe81872b8c01b875308fe063407d83a0812f0c74034849a804b031c0348019018600940e482d7012e1d4c37f81159a2e1b6c7bb4025896212cc01281968187072404b87530dfe0064297855f084e118423280c300d208ec2ba831d018e0b9c013862108520f6c1e09058812f01a40e482e7018e0064013827b012e14bc2af846108ca0c7408a8621152610a454082d707b600140ea818b01161f8c0b7822b0741045604b80c380d204e42af831d084e00240e481371dfe048437f409780d20724004822b0e2d0066034823b012e01a400c8009075a00640348115032e030c00482e708da399a08ac0970dfe01a40618019037e00241738125022a10f4213846d008d04962ba85311b3d045600c809700d200241d640c3812e1bfc03481bf027208ec034864b0c0a00446214097803200240e48eff012d02c62d98c3c803301a40088019006e01a4093409780d204da010c71d10521c7a00cc6ff00d2077406c80190322002406381c906ca0b9c010823a80eb3b0438e864f11c900860df84a501a206bc71d857b027202c401086010b66030c6878e030b5e3f042a2817500ea065c3e6846d0b9a1df401783d70f260cc40238097029e1bcc11840c38af602c4425884915e62b1c8df9347186223ec3328f0f0fb900862bd80b1094a00842d78849237e4d1c02788fb0f961f74102863b0a92235a058d0431a66105a010c57b094a01d442488111a1e3f043ee877d0a8a1dcc40180211e7d01d68df934711c901a606380d1003207241b28283048225d403480d912e601d418f896d0326183c6058d2b01864ecc443854b066246fc472409d99d638da03ac019050625b404e807501ae0c7203ac0190506031c173809d1ede0724310824112ea01a44b980d901a20d9413d84b30a8a300c2cf8cad17060b7a034c07500320a0c120800903920d940348887158e02c44ba896d0dde258c17c827f0fce10ec36e8ec1181a1e0a058c2e700320a0c1208975018e25b4034809d063a02c431081150326258c20d81f31a3902c600c828303920b9c03a896d048201a44478a050dde06bc1b2831f0c1e1294675867b05f21f9c3e4820480d300641418068813b0064141824112ea026680180391a4625ba03ac0b102da180404c82e700320a0c00480c703be03644b981e303f62bcc37c852f024a107c248809d09c601d41eb896f08da011c088820988b23f6c03b41fb80320a0c12089751156064c38e41e380320a0c4b681df01b209044ba81e311561c744b185750835078e00c828303be25cc06c8af30df2049420d896283bf05b404c81e30c02077c2b081fa83c7006414191ba83bf180400481c90e2a0c5c0fd416d8d52221c563809900320a0c1208975001207244b6896302da25cc37283030e2a35e421d416d80320a0c3548887158e09044ba896d112236544448af3018e03440e483650daa1bdc37c8ec108aa05b204cc0190506077c4b981e300d3302c18f80690d52031c1738019050609044ba80090392180401c81fb0b660d2c04f818d13de0f241828099016a4e5c0b9843d029107ce1738009018e072430781fb063e0c5c10441e380320a0c4b681f303be25cc173831d0012031c0e489630dca0c0c0f1860f03f60c7c104c115087a1c520fdc0190506031c17381c90c1e00e418f85b30696284a058c0b1003107ce00c8283048225d40f9900300320a0c0f984eb12dd07ce30d82e683c70064141824112ea064c68e41df80320a0c0ef896c83c32b1c7208e6f11f5077e1738019050609044ba86d5063a031c0e4827b0a8a1be444f8cbb17062c8460586a9063e180401c819305be22fa0d6c33111fd05fe1ee84f482db152c47f40c7803202b406381908297))))) (q (q (q (ReplayFast.packedGroup 6 0x361449f426580121ab44448b31137a0024613893e84b7015418986e504321fe45da4251aa065192116c5e91a2d001e003805483bf1dec00b40078576001a0dbc055062636c20c2c6471d39050e562805481f318444a640bf80aa12344cd406d8dba093c1b28c6914762322035c06b00ab050c09b81df0286015405f823b00da090437080f9106206141a7821d0d4200dc13d81b6830b01540ef803700da09040a18197017e099c25a818481f3065c01b8531096a2b4c14e883b069e087436f80f90aee24a207cc0370dbe4d6c51e8c60817f050c0ef806d048200dc02a81970442002411686df096a14c405f878d107e21345dd80f911f62c5c3ee84331ab908b60a1823a830b1b7c57e4165896a48f20a1c1df00da015400786ad111204ae01b8719025502fe04982ef1b8501fe29880f9098e15c487e8cab060a27f2036c06d00fe061409b40bd893e04e203fc1df006e01b436f823b00aa065c29884b503fa088416b8d5f10fa331c4258841017a478451e850a80db01fc05f806d042e077c35086e10d5a1aa413d860102860dac90c80db0c7a08b20a1c143110102fe0368185131601540ef803700da093c38c8d1b017e05944448ad30a6213244488d95044a2eec4488d95110e2df4463825b20521e420b2c06d030a264a05fc05500da06144c7407f80da093c0ef80370e3201542eb8d1b030a099404380bf0d5a1aa403f89f2817f2224443889115a62df46ca89930a621324298898b177643f44638ca9195640a405f4087842e0a9c265406d810e262c03681df006e0c6c43c8164810f021c12881df0dc200dc184821913da1ab4444883b24ce041c04ac6df16d1021e18d89a321a60dcc4c0406d810e262c0ef831b063a094401b805500da2224356851d14de092414f82eb029901b62eb84b5044a2b4c26383bb1b8a0924443889116fa36545dd8095022e01b46718d0f0b4e02fc7b24095896a2b4c26480f919560252043c08703bd0c760ef8993010f16cc370830904322a449338087063a177218dc1df006e1c6402a899f12fa0a24356888902571b7c095425183be00dc02a816704a212d429890d30636260218ec2ff0f55094602a81df006e059c4be82890d5a221c5be888f14ca26f438690fd04a224ec1ed89ad0396254caf289bf0d3e12fa04ac70d21fa096c04a4185830a077a18dcbef14dd0c162a18f6685f3109c38a42d39346573c4d242598d263adc72a41658d5a29bc28e8165130609644bd42919a9a357a0efc15d03be015414888ab0db646cc0cb429183be08ec63a815c84270af470641df83be084c4ff81df04260a4444086030c2229bc356898312b2050c007429184261aa2114c9fb13a1084e4438ac702ba084c1148d9b05be0b4a114c1df111e2994193946683bf077c4c585b303be0b4c4568b210d521ab43008611001e0a2422682eb21ba08a4148824885d728c431e831b1a4e11d44a542d3a93605720efc21302ba0b4c17586dd096a494400d852f001e1ab467f8889110e224441d8ac71b2a3d5c0ef88c905ba572438d8093065e3fc41ca87ad21650bae10982dfa4a2112c21e8a3085bb057432390a10d6a1c72169c21302ba01544de8c75115a2c84356801b001d0a7625a853d1d4d045613d8009230e045214ac603186d0a4609b800f02860a1e294898a8287189c5f581992b820e040a18ed30d1628c41b0407f84f618642d9807f1ec60dac20c80db0086284a142c7df14e62772140ca5d0291082e227820a84d7114c22a8cac84cb01544c7422998161aa4356860113e60a5486e89668417247433d41f38b1e02f47e5408f8a7a023a0c7d17704a9055e3098e748233134c35440b18dca28c43848113023101ce21281f280ab01cc110805501ae04e400880350c8a0954081915280ab01cc09b8073002206fc11d80550ad604e202ac1570dc201540c780b107a20a1a058c6e10d3e02c42d9832b237902c630d8bd50161063e1058157876e01ce02a800f02ae01cc06b9071134901ce0ab899d093a01ca0abc055001e01cc01b8157031e035c95d82291329070e4c6922d1329063e0c7815700aa01cc00782511319063e4c98157897a055c1328073031e00d406b8055006e003c0e1852f04d61ab44488d950ae2169c251888716fa2a84aea825b006109ae4ac86df198a22446ca888716fa222441d8571118e096c5d08b690b4e3dec251872e83870f5402a807304821b84007835282af0994039818f0386015400787070e121ab444788871122299459684bd02ad05ae1ea84f90a2d055e5be803501ae0f5401b900f09c613e40458d8902ae05acaf2873e84cb01cc0c780d700aa09044e8832724a5063e25e8055001e01cc140826b031e090401b8285136648a4443889116fa3654132852f0ae2096c55095d50b4e128c018428580aa003c039828104a31ab44438b7d1122365412842658dc20992128c03704b609420c7c241050a063c4d942859462048c356888711222df46ca8251806e15c4128426b80e60154007826b041601ca140c055001e01cc14089b10c1e0a0e16e86aa8503082c135c4bd04821b840f990ef079e0a1c1a9420b83861c1c51884bd21de0f3c10f820b09c509968de925907ae0d4a039c26500aa003c0ae82130386191c4ca89930c06559c062856f0bde01ca132c0d700aa003c0ae82130386) (ReplayFast.packedGroup 6 0x2cc416f8055060628c438380a280c7035c038403d802e0024356888f14ca0a1400b805500ba0b14034841d0b66186c035834b1426027c0b08715084a00f44cd841d00c6122c0f1406b8012005c4ba80770d5a221c5be888915a62714034841d00ba26244eb89b90c1e346c2c995db00d611b40b08caf0e2901ae30780090d5a22446ca841d01a201541b286330c7e05440b0806b11ca15bc5b6407780aa0174034841d002e10ec20f80350556030c5188317031a029c23b84e3079e0442034c01700121b7c03b806912be331482e888880ef1b7c0b289c480d3005c4eb80351312017406880091372302c4488d95110e2df4307805506ca15c40e384b716da410c35988e480bb005c4c4897513ae251c5ff8889111e2cc4532805d00ee257c4cd95e513ba02444dc84a5074a0eec0578055060610ec20f806925da138a03bc01712ea251c5ff88891662262403b80afabc6271203bc05d002e275c004843b006a26e4252807713ba31b4319827f133501de01a841f0876107400b8055018628c40d9822b0719017600b89d712ea251c5ff888716fa05d200bc05500ba005c1898077025e50b406d863d01360f342e686010232107417c407780ba005c02a800b015e27cc3548887158e345c2bd807680f3015415d87770c7a109c13f407780f2015415d899300ee109c3bb407980aa0aec189822d0dca08643bb9267176a03c402180788163015415d8313015247140a740af80ba015400b800b062636c40a18199271e2b04349868f1102388c04586a91462061444487150ba62b4c0b8407b8dba22247e689bc802f005c05788ad16420bbc03d89631f7e253203dc07b002e02bc4568b2118162e0c05882ef00aa2f9c0d240b1935a1aa44f98881140e506c51340af815e005c127805506ca0bbc95d8308815f0c6c00b40a3831a044c14040178012216c63a80170012255c662888900f6434c14840178012005c42d8c748107345c95d8881131a0bac520406b858a16cc30d842508b211cc453946d233a0634134939701fd005e004801700ba0154035834b02c2069c4438ac7132601de13f82df1a2e383c2b78329016101aeae481af0012005c4d880770c1e223c5028a652082264c091827f02c211b4035407b80ba005c20f843b205a01c403d89f3129a258ca8186470532559a03dc0170876017402a8365035e00d40389349010601ec092864701461aa44478887140a2994563811d1c1e1c7417596208147065410480ed030501ee00b80710012216ca4d40718876107c20e827f045628c200bc01700e20bbc0514017802e1b7402a80710c8e01ec2ba871d115a22c465d8b831b2a02bc5f385750dba37944df84b500fd02be32386dd0aea1c744568b2118163ec44d6407b8c8e26f425a807b13622f9c1938db680f734d4605401780f603140578f95002d0316ae4896d061a3d5c0328be8815f0174057816b07aa13e432382b319820312057c9f30c8e031203dc05d00aa00d403886471eae22b4590807b015e3d5c4568b2118162632092c03500aa180444092f9097a16cc50381950186060c9b783a90c7e46349a140af8c8e00d437283d11102378a03bd279136101c6004821f001257240ea406b8bb6274202ec12500aa017403581d9285a241c15280af033601c420e842502c2167403b84590916295c1d18341254901c6092805500ba01aca1680af1152022c0ec86dd132615d43238de30e3a1844456807112a501ae092806b03be1ab44438ac705de526a051c9931f2a2532035c12500aa191c0358be705de265427581a480d704940d7805506ca00ac10488810d5208044478887140a2b1c17792bb1482345c07184a513190176092805502f60c4c10b81d9285a241c152806b0632053c7a9939b0d061c0487c8821014604040dc9219027a058c703866300b906e606b81b282f704940dc843b02f64d24041825103be191c632843b083e107422c903509c60f540d94251824a06e4128817b887601540bd88a884a306e401a843b0366020a100c93f12da0a6c14141b98402077c0dc821f8aea0e42100c1b90aea1b74323871d115a22bc5908a050d5a08041904209855a16cc30d8a930925080601a812500aa1b9445483d1142e220410041b9927e57244b6829b03a905c629781b8824b04947a381710d5a221c5638b7d041243fc128801b883a0154189801b04b608641c482e502265784518816104fd08260928f470d5a221c5638c7502e209920f8c827137905c60928f4702e201ac0a7868b0dca1074380822d115a2c84358860116ae27ca0a7c31900aa0c4c0a74171824a3d1c0f886ad159205c20f8c0d700b207c20b8d49b0dca06cc87f841f0876082426f412580aa087c18981b703324e3c5e380a50d1e46e43238125242a010c0a293bd132626343198170824b049419d421f843e09942bd831c81631c1c058421f801206bc02a8365006a06cc356888f110e28145328ac729365884307821f0c8e4f5c08e82eb1a2d087e372803500aa030c25e863f146218f48c684e70456087c3c588c8824701541b28633146219d4091882e83c70154181841d08b2078c8de431d80120e4218dc2ef13250c2668b8e0f181a0c162c08a3a85df123402a420180aa0ce418182ad2ac20e743238e6704023a0413f42eb894a038a14ec949200624344b742679302)) (q (ReplayFast.packedGroup 6 0x6c411c82b2836322040d88994856709fc0d24277845a1ab44438ac704ee0ba468b42ad910e2b1c93593c307ce506a086c77b021a064213fc27f132501560a280bf00aa02ba0d8d503131a015602a81b0855714d44de429992f253540ba41c3910e2df40e189928523071c893404b88360f4c025415982ea02040ac42858dce1c9429f8d7085071ab444489bd15e6053c6a6803c82b7056c19b4281879a0ee213fc98f010200aa0bfc887158e05fa11bc887158e14d411b8ae684ef02fc0a28d5880970c0470d4011856e08840c880111a9e003200ac0150095008600a802083c300540f04019802a006203ac01500e9001e00382e2806700540194127800e049a079c01501e50096003802484eb001c240410f802a043a137c0070615099600a93b2837b00540de404d800e013212dc01505f5096600a850884a3001c6ef4237802a08da11ec01506e1056600381588467001c28a4231802a34da117c0151b5908b600384628457005499b421f800e0ed2107c0150c39082600a8c688403001c87d41f7802a2a3a0f6c0072aad02ce00380b283d3001c8d141e7802a52420f1c0150b7d077600a8e6c83b7005472041d9800e4a320eac0070765074e0038410839b001c94b41c7800e47620dbc015142906d600382ca834f005457b419d802a37920cac0071a2906360038da08313001c1d84185802a0d1a0bdc015073505d600a8c1a82e3001c1f1416b800e17120b2c0071529058e00a923082c3001caaa4151800e0b1a0a7c015256105260038866828b001c9e24143800e0d620a0c007294904ee00a8c0c826b00549594013802a004a095c01516c5049600a890a824700547d8411d802a39c2085c0151cdd041e00a8b3481ff005446940f1800e07da076c007130d039600381dc81b7001c4d440d9800e25ca067c00703b5031600389448187001c4e140bf800e276a05cc00713a902c600389e2815f001c4db40a7800e2572051c00728f5027e00a863b0a7e36b204bc5851b09024e4d18981065a2482048c00703a5022600a8f5711921c6c701823080fb455c4b14079802a46ca03bc00708e101c600a818880d712cc01e4069801201943519157070e068c2db827505a1018e00380ce80bf005417a854f012608ca02ac0150b1e4ecc0ad8e7280a7005417a8af7026229b201ec0150d5a221c5be8ac718d204d2015c0071331006e10e833903cd005606c8007802a006c0a786e5000e04da00dc007026e001c0cb823b002a017c220883d020e00ac03c801a80571b6c2988575212e42ca00ac03d002a017c09b4015807a1104015823b002a095402a83650022191c0298d1700fa15d421d4053915a22bc6818a052bca1f1c1ab402b807a065c0158037096a01541ad801504aa1b7c16a8ae915c604e4232805280bf015418182d4805700f4015844080bb0b5c081943080a716cc67a404b8af6280c35683db110e522c2fa401580aa001c04b801500571b6c003823d032d005638c800700aa0d9401a8647037e012c00a81fd0056161425b86db037e08ec63a84a502e636f445688b101762e0c6ca9043011100ae0038035037e012c09c84bd00aa107421d80c3146208ac09b4015800e04e42d9861b006a06bc02a82ad00a608240ca8a0704de4c1400a8bd3005603b41d480e509c1012e0038e131f3a08ea00bd157026d001e0318055002e00f41bb831325e61d4c01b871900be11fc0208145028204ec7fc942d000e2bb413d8d1b257601a402e804b24ca1ab44438b7d0e1901a601e801700aa4bcc54b8377006e017c23f8069028a0c4ca16804100c61d4c8fb84790d3e083c7f090ec80d31a4c2e093ca80bf018c02a8017007a017c1528069017254aa034c05500be0a9454b92f31cce07b40f483130ea647dc23c869f1fc243b43498b4f0495018e02a8017007a0ddc97980370572017c23f8055002e00f497983131561017e02a8a9725e60db41e3403d802e090402a803d00ca1ab44448439025501764a58de71305012e4ab89d121a626f425a8ae8807b005c02a803d08721c6468d800904ed00f602a8a770dc21a843a983450e8e2b7402a82ad14ee068c205401780aa005c4eb803d00ba2714031895f0c221aa44478a65009650b404581b5084a10742ce90c08097005c031895f0c221aa44478a650fe201a400b803d009601e44cd404b8b6601a420e801700c6257c4c4805d0c221aa44438b7d11122b4c4e2803d13ae251c0148d1b0b2607fc28f80bb021615bc2bc8d2107b601ac4dc861908323bac216816100be018422b848700964dca035c6110d52223c40b84a5082901a600b806312be017430886a9111e29943f889d7138a257c30886a91122365425a888716fa222456985d700fd018e00b8055007a2f1c4cd405d807a005c0a780b10d1e251c0db895f0c220a8c358888f14ca0894af282d9265d00f601e8017017d00f600b897500aa002402e8069083a00f44af899b198a0c0c444888f16622994af289dd00c61864117808b00d627bc12c819c80d70b7c02a830314621c1c0c681130291018e00b805d00d200f44cd895f131200244ba8cc5111e2994af289dd00c627144488d95110e28cc40b888916622b4c02a83030c22107406889d706ca26e4252806b0e2a14bc68785b1098601c41de81cd005d01c620384cd08f6104a035ccc51112) (q (ReplayFast.packedGroup 6 0x8b41b281ce805308b401083650d5a2224443889116422bcc5638d95005225b40c9811d010225a406b896716da004c07140298d5a2244596888716fa28cc563888916622bcc010822d06ca013c014804b130224fc107823d012e02343c188fb0f6e02b43ee8071137a18ec67280d7083e38bc04581b31cfd012e356888714662b1c4448af3045a012c06b813b016e05e44488d95022e240c4bd404b910e28cc563888915e6032c11640298d5a013c4448887158e2cc4010822d035a00a44c9893f12ae08f402580f303e1012e5be8ac7096e01b2014c04f004208b43568889035a00a412788911b2a221c5638af306ca08dc025813b020a02dc07981070b0249d448190cc81e7106c2d98296816f24e42bd810e809716cc1b280d70c3209fc0ff804b209d013e356888714662b1c4448b3115e60084116836501a2013c05b80f313020c3410781e3047a1e0c47d8795015a40ca079c6ad1112221c5198ac715e6052c06b817901e5052e4438a33158e222457980cb82f202044be40b78d5a221c5be80210b6608b435182af016e264c10e8b09071602d472284252102106c1f6843f07720f340d040b7804208b407886ad009e02dc0688365039e08b4356836501a200cc0108073883601ca05bc2af0d460d9406b861904fe087419c8b090716544c8408049079203ac0748a812099013e356888714662b1c4478a05004208b41b281af019606b405b89811362083c307823d00a6013c47d87cb0fba081431d814a816f1ab44448021045a06b406880cb035e221c5198ac715e60d940bc888f140a25ec30780b6839f540c087898c835b455c0e289930c863b3a065c6ad110e222457980210b6608b41b280d7070e09fc06581ad130202b40f041ad8d5a22240108365045a035c13f80cb110e2b1c5798545015a04ec12c88fa82f3083c0834105827624d44c681070b02240a079c98112f603cc082815f020d053e2c08107882e038e09d88fb28de1f7205bc98112f6129407980e3020902b60c2814f0fb902660839094807333145048958804f41c44ca4021804202fc4fd888f14ca02fc30181e90bb500860138365013202b4010803913a20c9c4c08957127e28241c2888f110e29945198257016e1af42ed40398042026401c824112c20a744ba40398042009c04c81ad006e08440138099004206b401b8535015a098a010c027013202b4010803700de00e44e88327130224fc504809f111e221c0298a6514661f742ed8257016e299a01cc021006e01bc01382110132008401b8535004e02b46fc4021804e0264056822d0042400c01c8bd712dd008611681af004e026405683650d5a223c53280211faa274419385da804302b435688911b2a221c563888915e6105c09d8021130625049e1908f02f215247e340218d5a221c563888f140a180c32581cf0041056e04a88c71ef62e8204cc09902b601bc013804d05a1056e04c815b044f01344c9415b813201bc01b802702b608464a086350465056e04c80370a6a37e204cc22d01320b3c4b74099845a009c04c829b059e250204cc22d049e0d943568887158e4f5404c8fd5064e089cab340998d5a221c56393d506ca093c10886ad110e2b1c09d83050339009e013809901b2019405f8a09111e299405f810314710266013836501320b9c0d68719006e01bc14a89d1064e26044ab8a09013e0e14443805314661e0412b87ef02b50a560138099035a00dc1738535052a20cc4ac4295804e026417381ad006e14d4131c103234906b6173822d035a3f544e8851912ad06b60d69003007225bc5179402835b0b9c0d6898312b233143088053110e2b1c847813b07b23f1a0d6c2e70529026604c804d004e0264037806504c50266013822d035a019404c41ad845a093c1b281ad1faa2744193956701fe089e2c7858d147506b611680990d5a22245798417110e2b1c0688365004e08443568887158e22446ca888f140a040c325819d039e160447f4027804e00240d68037044e02e405f8a091112221c5be802b055a00dc11c922d015d09de01a80ae844f06b401b8027001209dc11389d1141222244478a6510f6032c11c8b7713610ab643d80ca844f06b401b8027044d09de0d68027132600dc113c00903631ab454c8888835b009c00481ad016646ac05f41ad804e08b400481ad20063b3c4b641ad86ca034401381b101e208b400482c5035e06b47ea89d1064e03fc3558329111e221c0298a05158e00842228ad1089d00863ee882f004219ea0d6c027045a0d9406881b1001206bc0688365044e2204356888915e6105c4488d95110e2b1c09d81ad1306423c47281c11f8d06b635688911b2a221c563888f140a192c07f819d039e0bac0d6897a844f0024356888915e6105c4488d95110e2b1c0688365006a032c2a28259030a23fa0d8c963036200aa0e1c0ff017d06c64c9822d001225dc3568995111e221c44886030c9603fc5028ac71b2a014c0e781ac804f06c401b804d034a009c4c941a59102070c35440278c4e009c11c81a513d6263a0d8c22d013208b41278365036227444fd819d110e163c2c68ac714764f520d8c2c7036209dc116824f044e08c644086a90c8e0ab2113c3650472032c2a2808113f64f0c09192b727aa04ec6468a3b044e004c11842c7845a0ace0a2826e836308b412780d106ca) (ReplayFast.packedGroup 6 0x32fc356888915e604d401e4017802a1aac4478a05002e252400a800712ca090406c863519d649ea00bc015048225d400386ab110e2b1c4448af301b2005c111809c802f001c00a824112ea08f44b280d9001a07143218e371eae258c0798969030a233200ac015003a184405380170186001c00786ad110e2df40ca80510091007600a801701860074024c17b01d9007600a80490039014600680390055012600a80170186001c00786ad110e2df4563888f0f7e28144448ad3032a036c00681dd047a00ac47d8039014e080c0dd804902ee1f7413584a11c550126003800f002a005c06186ad110e2b1c06d81dd047a1e24401877511122b4c0118161160211441df4039843a1a8c0e281a3140e39641ed8ca2802f0054003800f001a035c057860f0d56221c5638017007202c40738036807303b40038fd901b5005e003800f002a003406b80af0c1e1aac4438ac7002e007603b80b0802f003401590ff01e5005600a82f1000e003c1ae4015800e003c00680150c1e267406b801702ce364a00bc007001e003400a860f133a035c4cf805f002d0056003800f0d5622245798015003a059c3b3401d800e003c00a899f00a6005e01b806b13550056003800f01ce001c007800d0d5622244c58af3110e28cc563803701e626ac4bc820f020e268a006c007002a00dc02480e5056e00346a18196801b012409c8017002a007401c804901ca001c11081c90c6a003402b889e8093005402c80bf0092014202cc05900a2001c01c81c9002a007401b82f100d226fc29d87ba80b3016402880bf002a0126024801c80b301a402c88810c2200d44ac4059802a007401c806900b2260a034c015003a074402840598cba014600389a50072180c0e48e88807300e40318014809348a44478a65017e07a40c44039802a01340158015009a265400a801d03a20054003804d131500c68c5823d11f5005e3028103006a06fa00ac22d006208b4003800f002a016401c801704522c840494017845a001c007801500b200e400b82990d5a2c842378051134900e600381c70385005e024822d000e003c00a8059002e00e2024c22d000e003c00a8059006a012202cc00712de088c07f4049800e0054116800f11021aac00bc887158e375c4448af31642053c0494015845a0b1c024822d058e001c00786ad110e2b1c00b822d000e003c3568887158e0b1c00a805913a2264c4d18c51033a05d420f841b0ade14bc1aa4059800e003c28640558c8e30c2028c0ff033a057c356888915e6221c5638106802b093c1168051058e0124003800f0d5a221c563822d002e03441168015000e003c35688930eda221c563888f140a222457983f700aa274419389a31faa255c095820302ea09b41054055800e30c402c8d751fdd0146068824f045a005411c82b30093001c00786ad110e2b1c00b8007001e1ab44438ac70092056461885451d450126003800f050500561168881002a015200bc96d200630c200ac881000e003c3568887158e2c8411e8015002e26944e893c3037a049200bc007001e0fc200ac9b11e3626ca003c069000e002402886a3002a08ec13d80e5088203c400b8255026e043419c821d16120e2ca89908100920fb407580e900de2ab40df406f8c323a6a028c0070012014400a806280db0d149494007800e01a601b801501ca08ec29a84b70c6a3332017c019032d001e00a823b0882039401781970a8a001a017c015047600bc12a80e500a2035c0df8aad088100be00a823b00a2035c0df84a508820644072836505ae005c0fe8069186222b445588b11a0e2e0c5798d95082e16bc7e084c3005e02ec07d890280d30054323844080b314bc29a841f2059014600a8441006304e4325823b0322039471d8c31037e048c02c81968053220c24c40218d5a2244596888915e6184400f802116ce35b40968131075d00864438ac7047a007c01480310d5a2244596858f0041013e115806a809708ac01e401380264bc2014c63b094208bc22883a48043408c1324015802a00240fa8021002a002401480ed017203641b2822d028a1ab44438891158e28cc6ca804b015e2db4821807501a20242025c0d702f6030a00ac029017203640108015018a2ffc444888f110e2244569881716fa365402580370dfa030c06b80af039a183c0d98571118e32ac25e8b6d01aa14bc85c840e809700a405c80d9002a03145ff8887158e31d41164015805202e41b280d1002a02bc605888711222df46ca804b006e15c44638b6d1f86410c028404b805202e400a80af181622446ca8887158e03441b2822d027605148218dd12b262db200ac02901b2008403480210d4600a405c85d70b66035c30c86ad018606544448887112200545698b7d1b2a02c403f8036805300a40278009009601f2032cee71ae214ec4de404f80da00a40378021009e01948ab82d080db00a401b806d00121ab4444804b072d01f601b86ad072e2222036c02100521a7c037834500da01940d1929303064cfc349868f261210140a8406d8052013e113804b836200da014c02100520024025804f00fa077a027c04b032625b4116836501a2013c0878966809f012c014800904f6008402786a90c02184425c404f809625b41168887158e33ac618404b80520024010806522ae264c0108029001201948ab829b00d2)))) (q (q (ReplayFast.packedGroup 6 0x7623e8006801b001c15d82fd0672488c1f7818b1c360b8420d91c5023e026a000c007004e0074000836b01ba0034ae0808705da47f406c400d8002007401380db05420312000c02b01f20034013801d0056000401b804901a900060048007004e007401580d513ea0034028806918b600041768155010500ae003801d001a00dc013827b03322b040e58587005603ac06180af17d6052425a860f0116100a015c007003a072c5608199004e010401580570c1e25ec144899c80af001c00680370a76009c13d81e70d520bb4444824d15a6482a020c00703965704043803185da22040fc402b803a50bc013401d804e003400e802b006e03d425b8599000e009c00e802b012e00347a38b55016a231c01b402b800e00740068037004e00ac0808b55016a02e446388371122029c30881428057009c00e8315001200ac00e800d006e01044f9803d0d5200040184041800e04bc00686a1042e38fc5aa802704f60104985930924c5010600e8017001a1aa4018c88f110e29945be8058805700740068027062a001c25e806901522d543dc812f0082015c84083d7013a116c1dc85ed035201841f9401d803a02dc0158007001a0074018802704f606642c38067006e1aa44448ad315e6017a033c0070332030430088811e0627e42e7806714c642bc23382ff25b2011c772820d06922f1201ec03d0d5100c6003801d158202da00ec007001a009c13d821716aa00c4b038007001a00c4013827b042e01b47a98325123e06cc00e4031800e003410b806d006e03040d2400d806200340734031800e009c00680750062037203ac00d01d201d4052c087000d01d6003800d00d606645f581cb025e052404588810ba60eec4c793dd223d01ae5608006801b00ac006806b045a01d418686110af6254c2a28f1280eb08b4006836500e9015602a89bc8083001c10b882100824e2203ac27f0d51005e301931e801b001c013827b00d6005c7a382171ea620841eb80f501920d9404b807513e61aa4006841f08920ad203ac007004e01ac06b80750d52180c149895880eb035c013806b002e05fc0644017800e01ac013827b015201a4750819b097a01d40808251017e005c13a859c80eb001c013827b00d601a40548ea1033627cc1b286a900ea029418a8017800e085c00b83d727110296035806913e651ca018c0870061020e1ba86a880d7001c013827b01e2020c05285b301a601dc0d5861b029a37140cc8a6300d61a2485784670752011c96c8399041a1ca41cf40a5800e021c041c22d004e041407b80ad04f603ec05288810d52221c563888f140a06bc1b28082814b001c0cc8627014a0a2c96c868b0d224e0c1e98647005218cc22e84691a76038207bc22d020e08c200ec00717d612f49cd83d701ee0072083c007042e0414116802704f6570448f862703320d4417692d91cae0f4c5d58029065218cc70788ab15e63a0c0e980be820b001c56081708203029c14680ec81f703b414780c481eb029c15180c481d7036c14480ec81d3048401340e7850e009a050c0a1135503664a082a11349035606d829f014d032e4a7895706ce254a064c95f0546251a05bc027126a0a3c4bb400d96420032056c981051e24fa04bc957054624fa013c027005501de00382b9099501ae003861b0515016e003814d00b602da025c0070d4602c42c286b1110e2b1c5be8d411be9009e31a802700d600da013c04b012e01dc01380ad016e27cc0b640b7800e021c0a68dc51582059423383cf008e46e401f81ef028d02b65f28635098a01dc3b3899b1e0e04cc32386ad111e28144c6860f18de2b348704097812e1ab44448af3015a0f9401b40ad816e18cc04b836500ee263435685e5190e22240998af3015902de0038077004e05344f986ab11122bcc04b83650c6a3a0c6b88133015b00244cd898f0f3255e204ec00709c6137c2e483cf06d1025e003809700ee009c10d89f30d562224579863501e9025e0038077004e086c4f986ab110e2b1c01b949b0459005e003803701e2107c00b88210892040427180a903710196319806481270ff414240918a760aaa046c0070c662e942e783d30792066c088804680ef009c03b80d7081a00da03ec1eb000d01de02580d7004d01d6590822d001a264a025c6ad11122bcc569899b131e4f74025406f807a1ab2035cbe501e9017e1b2805e80a31a840284069800e02a427c81fa80cb12d411f405f931e00460c2801080b3001c01b8b55016a231ca334057800e0aec0548ea1033612f410b86a1025e3d4c9c4869721f20f5c16140539996030a028c0070552085c6e48c5b0152080490c84bd09c60f3c84040499656263a01ec88915e6019201cc009122d00c6015899b059e2652014c0070332032200ec00721f2174c0cc813c802f001c152821700820c44a2b95c11ff10036004800c802b26f46a6804a80230024014400f924623dc12d400d8a6a08d2004c225000f001c00685d7001e06441108011001209f412a801704ba00542204011801e03940038010802f003c09b4015801a16cc007800704420644072861b169a190c09b8015032e12cc01c883117062bcc45680ad00610056007800d0b66186c5a68643026e08740d186a3140e396413c80b502e603ca007c007001e00541208975000e259406c800d002e183c4b380d712d2) (q (ReplayFast.packedGroup 6 0x3401380eb0d56223c5328031018612d4015800100ce015c0af8105015e022c696816f223d00c60068005004e03ac0008067006e00c405881c7014e01140aa81c28057003401380ed000a03ac06d80d10002019c319802b014e080c01884b70076010444488871122224c01e8ad316fa36543b680bf21ee12f406192a304d601fc02180f10fba061a021c0c30a7a23b410f812906f501060068142807b0034319802b014e00c401380ed000a03ac06d80d1111e221c74685530f7e2df4011c0af0c9a2dec034802301861dc495188f680770034319802b014e00c4002802701d60a440584031800a003406d8203004e03ac06880370286071c058888711262b1c3b6917b01da036c05881c703ba00ec8b8830f06f1009e00680050002009c01880d50d56223c502816b009a07b2018c00d000202940af80bf015e302c4438b7d0062013496080b08063003405280bf02be02bc605803707ce02c2013c049001a00040338027009a02c40a18585110e09bc1328b7d0d461362013c00d0c66009c061800102e2001406d8037083602c401880d5014e1aac4478887140a299456381db03ba1d8c411807d001a00dc0588445000a036c059826f21b615ec25383f7028100c60068633004e030c09780570242174c045819507f5009e097800d000a00040358145004e01a406a80b902c202bc2b8852f1b6900ae0008067008a015c0a58165020a174c1e6809a804b22040af8016801b00140008067004a00ac00680310b6618d401e806f0c020452018c02b004a00140008067006201046b8889f164200b4124404180620094002803702ba00340158633024a27d4124876f1112221c5698af3158e005412c80e300820bcc4cf40318002009403385b3000a00dc0ae800d006218043088111019500c631a800d0002019c0158005006e057435480831112223c44382ed02662b4c5798a05158e059c4f680cb00620052020c00506ce002a006c02b004a0014000804113ea010c03485b313e61aac4448af3009e35c4006822d097a1a7c098404f800a00ac02089f500d227cc35588911b2a221c5638043004a000403384bd21ee05747ab86670111010e04b80250002107c2d9804f09c6010c1eb85cb01f1013e224844701f201640234043883e025c03384df09c605841e780d301de09c2020c0250002019c016c04502a900ae00280cf000200ac020806102ba032c308802b0086024400080250d4600b400280cf00c2057402480670d52079c444888711220bb45698ac71b2a01b44648f5701160ca4321871b0812544c9b9810880870094019c073000100c600283331ba2267c19781d6805b0d3408f402b804a00040a282ed01d200ac034814f07ae27cc3468033021900ae0a285b301ee12f416d9234804b0014015802d004a05dc4fa863500dd0096016802b000a00dc0ae803113ea09240128887026a002c563832d27a900c601b802d027e000420d804500ae0594212811c805b00b40028001019e01840ae802b0062005c354888915a62bcc06589a3137a0a7c027402d8002001406780610062005c0ae802b019600b400286a91112223c5798a05012900b6002802b009200040b88031005a04bc319805519822ea2016c043079a0f4c01682690136446204ad2df133e3a8c6584055800a0004067806102ba00ac02a836705b901861a786a10e76033408f9144806300c40b9402b800a018403589f50d5a221c015806913e602544ab898102ea274204ac069027a1ab44438b7d111220ec57980970002019c29a8ee70c66124425e88c7266a0252015c03700560572030c0ff0002051403082ed00d204bc4f9813d025618cc04140ff80ae04b2012c005137e009407f4135910e2b1c4448af3000a25e44c0897d031a096409a80e282ef000403381670063057c01841758e6226c2003c7f9000d05ceae08006807f00fc0034147828e001a0b8c1e5000d05b6acc8006825f04bc00341678912001a0b2c587000d0586121800682bf072c0034159889a001a004c0090b3d0556265800682a33074003414f9852001a0a6c91f000d052e3bb800682934e6c003414598b6001a098d21b000d04b66e480068137026c003412ba1f2001a092c14d000d04865f58006823f1ea4003411da896001a088c46b000d043e1648006821b0ad40034107abc2001a082cdb9000d0406a44800681f323f400340f7a64e001a078c009122503a6885800681cf395c00340e1a446001a069d101000d03069098006816f499c00340b5a1ba001a056cbc7000d02a66e28006813b0a9400340978152001a043ca23000d020610b800680f7002417b40758496001a036c247000d019e10c800680c30c1c003405f85fa001a02cc19b000d015e0cc800680a30a9c00340498552001a022c2bf000d00ce29781e680572b1c1698dd727ae0cb408b4027800e07940978c5b0892090a012c4e5133d00360028535134626041969126801702044d14005800e000423e80070576000410c82fd048e022c24494890016029c06180050c220092005c007000a000417e8219091252241b280d1045a003400589f30d5200cc03d4005800e0aec000821905fa091c04d8777086e12240228245118a0f3421283b9083608b4078800d1ff24c44005818b261e27cc3548005073e221c1f6832927ad006e00382fd0035) (ReplayFast.packedGroup 6 0x3631a80048013001400081390882192c11d872d000208ec09c844100120014000864b0c6a04dc02f841b001900260028001001207f411d81390882192c0348169186222b46839203006a0952004c001000a08ec09c84410c960d9400881970a8a0b5c0da800905da32ec54181508023000409c8441029a0172007c01d000d0036000800500ce065c2a28bfb1725002e002854d0a9e1f72003c001026d00160728001800200140058601001a003c30885b3014e02d405680570152005c233815901f20eec06180e901161ab4444800715a62a7c20d400f801a002c3008005001e16cc00f801106d61ab44448ad315e6004c29d80651ae1004e002800f00220dac00686ad11222cb44438b7d158e22245798ad3003e004c2d9800b0c0200a40ed81630966082400a81b700410056019800c80230014007800d002600547a38365003e1ab44448ad315e60044002800f001a004c00a8f470002017c00f802500524cac0134029801e002c3088400804f0014007800d002600547a385e506ca007c356888915e62b4c1158038804b000420d800b001e27cc00685b30c02023405b401f8026003c470800a8027003c006800b01ae27ca007c00d000a000400986e900ae0494054801708ce003a009c0170002015c00681250152119c07c808b000a02b4052851d110e28cc4448ad301d2001c20d84090025005e0008057001a04940548467007e03e2009c0051276267c32d89c4801b002c00f800d002e002a006c00d006e002c002800100ce02b402b8025042a12d429d8013113e013424c80dd05da33fc0458074804b002c01a8880801b002c006801f8c0602fa009c00519762c84204851d01160482007c0e9000e03e2006c00b002e015c0068215110200040338327045a151401d86ad0ede0ccc44482ed0c662b4c03a82c1005100360058881006a005a005c0050002019c0058037001e1a7c87b84b10026031400f80c3001a036c15086ab1112223c4438ad3140a28cc5be804d01da431428f80bb0ade160c279832307b64df4018864306de243c13040138016000403380050dd2007c026800d01ba1aac4448af31e4e0bb4009401f8016000403383f5001f0014007801f0002002c02680fb00a600da00fc00f03d20034000800b009a03b400280c501b60a8405f8037096e1fec05d8553173a0092009c007028d003e000800b009a00340029405112236544438b7d111220ec59080dd006e02ac013809f0efe1ec400780130ae21e6c4e84013801600dc002932104cd003e002893f0a6a056a006c001003a002e002800b0162007c07d86ab110e2b1c00681c71c1d0036002800b018a004c061801f01f61aac4438ac701da02c44478a05001e1624018800d11ee23ec0f682610ce6123c3ee400f8002002c00280c50026030c00f80fb0d56221c56380ed001e16cc058841b017634841ed8e0f0652021c0898107008e109408d84370501007e00780050016031400980c30162029400a80a701ea036c3558889111e221c4498ad3140a2b1c3b6820303da383c68b90db089e20a401687dc8027002c0588005005603ec00981c704a5004e0058005005603ec076800f01ae02bc05880c5000202b4053801f0d62223c4438891140a205c5638b2d002607b468b9041013223dc39280bb015e0314053801f01be04a40ea402b8016003c06b8005018a029407a802b01b61ac444787bf03b100ae0058005001e029407a8001009603ca012c277014d003e00580b11586028a005c0050002019c005827b001e00940aa8f47002a0daa012c00f00160014012802b014100ee002802500570b3c06c402584f60014000806700be02b40368f4701c200ec90a8683299a05b2007c00b04f6001400080250016003c0028001015a0464064400f801e09ec0028001004b0dac06e8057024205cc060814905da0f5c7978082801f000420d800500be02b470d8f4680171aac4448af3001600ac0078bfd1389003e012800e8057002c00286ab007a223c3df80d700b6003c2d18025804e1aac4438ac711122bcc049400f813e1aac4448af3001d0056000805f000a1a8c04e80e102a2097c584400f9e4e00943b3400b845a003c01e86ab110e2b1c00a800a80430014563800100ce267c4bc893703b608ac0f988f70dce1ecc741807105da01046724015800203cc68b82dd1fb2045a007c22d007a000420d802b06ca1aac4438ac711122bcc569800f002a061411580391e4d00564be823d02163c9c3b388f702661f9403d400f807a000403380770d56221c56380d7000a588463a893f0042255a005c8911b2a221c563888915e62b4c590800b002a04ec0fb800f0302038a005c00b133d00f611686ab110e2b1c01e8d168083022c0a3403d986e4f0a01dc00100be00140cf8150806312d4047402d82fa23b41bd402b8002017c00286a3013a467a013c54105e6069a012c1330071003e0e0800e80471d9c2a7854d007100362c583311be900160008067001a00140128611005a029a002c00d0002009c002803101b603b40208887158e445c0588023017e019c87b802b111e2814016816b014e38ac25e80c3096e2df44448ad3254645a407588930eda080c02187dd0109008e020888716fa223c3df8a05001a00c4015802701da001407580db01a200ec053816b1d1a008a01dc06b000a))) (q (ReplayFast.packedGroup 4 0x110487f800f8002003c22086470012084c455801100f2065a008c0030002003400484410c8e003c10988af140a088406b81bf00b6063a007c001000e019c20d805f0882191c0058899158e46da005c001000a002c0cb836500463c9a005c003000200340028007088202b412a80d7037e184c3238f2504750026002800d00021104007800b0006000400680090442003c05282550882191c06b8157037d003e0018073000d002600680050002001c22080130012002e55181968013000c351809d16120ce402f810102a5000e00080050016065c31a8003003200da001c0010272191400581970006002422081230425002e0008005000604e40078255006a01ac0df8011001600da008c0010272003c12a8035037e1814001800908820af4a29400f800a000431a8009017a0882005c2070561000e00280010272000c0df925b0475000e0058001000a04e4220864b010208ec00881970a8a000c081805102e6043c00782ed0d0a3cec1394003800a0004220823b032e003496f889f1a06000a007c08100ae05340af80e68013003c004400b8002018a004c001001600240df813920421102005c001000a04e400481bf0c0a1104325863524b6415c619885914ca340c57988af10de383c82086730ece3c9c414800b01f9004e000801b026d) (q (ReplayFast.packedGroup 2 0x186406b81970a761d9c44f8cbb059a001c033804d21ee004c78883eb07d20042009c001000a000c00580d7032e14ec83980a880231eac063400f80121a7c001400b806e0026000800d000a003c01780030002003400484410c8e035c0df805b04aa184c00582210bc2084a005c01111562bcc00540118002) (ReplayFast.packedGroup 0 0x800d0016049c002800100160024001800f0b66))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477655 : (runProg 6 (evenMask 217) (s2477655,get4 s2477655 0) p2477655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h43 h44 h53 h56 h58 h59 h64 h107 h112 h114 h120 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u50 := (R u114 Z2541 114)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477655 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1163,Z1806,Z2647⟩,⟨⟨(R u65 Z408 65),Z3840,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1378,(R u71 Z1988 71),(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59)⟩,⟨⟨Z577,Z3984,Z577,Z577⟩,Z1510,(R (R Z2271 u107 107) u112 112),Z3186⟩,⟨⟨Z755,(R Z4069 u112 112),Z755,Z755⟩,Z1616,Z2392,Z3378⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3689,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u121 Z1261 121),Z1841,Z2683⟩,⟨⟨Z454,Z3877,Z454,Z454⟩,Z1394,(R u56 Z2023 56),(R u121 Z3038 121)⟩,⟨⟨(R Z630 u69 69),Z4004,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1530,Z2317,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z931,Z4093,Z931,Z931⟩,Z1636,Z2439,Z3432⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3739,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1309,(R (R Z1901 u69 69) u117 117),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z501,Z3910,Z501,Z501⟩,Z1416,(R u121 Z2109 121),Z3096⟩,⟨⟨(R u70 Z674 70),Z4026,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1565,Z2339,Z3256⟩,⟨⟨Z980,Z4120,Z980,Z980⟩,(R (R (R Z1718 u2 2) u33 33) u50 50),(R u114 Z2574 114),Z3514⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3792,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1354,(R u70 Z1946 70),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R Z553 u44 44),Z3950,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1475 u85 85),(R Z2167 u122 122),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z714 71),Z4048,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1585,Z2374,Z3320⟩,⟨⟨Z1002,Z4166,Z1002,Z1002⟩,(R u43 Z1754 43),(R (R Z2619 u19 19) u59 59),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1191,(R Z1821 u44 44),Z2655⟩,⟨⟨Z417,Z3859,Z417,Z417⟩,Z1382,(R u71 Z1997 71),(R u121 Z2938 121)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),(R Z3988 u29 29),(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1514,Z2278,Z3199⟩,⟨⟨Z763,Z4076,Z763,Z763⟩,Z1620,Z2396,Z3385⟩⟩,⟨⟨⟨Z188,Z3710,Z188,Z188⟩,(R (R Z1290 u18 18) u25 25),Z1848,Z2693⟩,⟨⟨Z463,Z3881,Z463,Z463⟩,Z1404,Z2038,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4012,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1534,Z2326,Z3239⟩,⟨⟨(R Z947 u81 81),Z4100,(R Z947 u81 81),(R Z947 u81 81)⟩,(R u65 Z1670 65),(R Z2457 u44 44),Z3437⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3758,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1319 u122 122),(R u6 Z1914 6),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R Z522 u107 107),Z3918,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1420,(R (R Z2140 u44 44) u58 58),(R Z3100 u122 122)⟩,⟨⟨Z682,Z4032,Z682,Z682⟩,Z1570,Z2343,Z3260⟩,⟨⟨Z988,Z4134,Z988,Z988⟩,(R u114 Z1722 114),(R u114 Z2583 114),Z3548⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3823,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1362,(R u70 Z1951 70),(R u56 Z2863 56)⟩,⟨⟨Z558,Z3958,Z558,Z558⟩,(R Z1479 u85 85),(R u43 Z2185 43),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z723 71),Z4052,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1589,(R Z2379 u112 112),Z3335⟩,⟨(R u70 Z1099 70),Z1775,Z2626,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3652,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1213 u120 120),Z1827,(R u56 Z2665 56)⟩,⟨⟨Z437,Z3863,Z437,Z437⟩,Z1386,(R u71 Z2003 71),(R u121 Z2942 121)⟩,⟨⟨Z613,Z3992,Z613,Z613⟩,Z1519,Z2303,(R Z3206 u122 122)⟩,⟨⟨(R Z789 u112 112),(R Z4081 u29 29),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1624,Z2422,Z3413⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3718,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R (R Z1294 u18 18) u25 25) u58 58),Z1852,(R u53 (R Z2721 u49 49) 53)⟩,⟨⟨Z472,Z3885,Z472,Z472⟩,Z1408,Z2064,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u6 Z651 6),Z4016,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1553,Z2330,Z3243⟩,⟨⟨Z968,(R Z4105 u112 112),Z968,Z968⟩,(R u65 Z1679 65),(R (R Z2461 u44 44) u64 64),Z3446⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3762,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1328,(R u6 Z1923 6),(R u53 Z2817 53)⟩,⟨⟨Z527,Z3934,Z527,Z527⟩,Z1425,Z2145,(R Z3104 u122 122)⟩,⟨⟨(R u7 Z694 7),Z4036,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1575,Z2351,Z3291⟩,⟨⟨Z992,(R Z4141 u112 112),Z992,Z992⟩,Z1730,(R (R u114 Z2591 114) u122 122),Z3566⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3829,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1370,(R u7 Z1965 7),(R u56 Z2878 56)⟩,⟨⟨Z564,Z3974,Z564,Z564⟩,Z1494,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3168⟩,⟨⟨(R u71 Z730 71),Z4060,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1599,(R u43 Z2383 43),Z3351⟩,⟨(R Z1105 u85 85),(R Z1796 u107 107),Z2633,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3658,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1249 121),Z1835,(R u114 Z2676 114)⟩,⟨⟨Z448,Z3873,Z448,Z448⟩,Z1390,Z2016,(R u121 Z3026 121)⟩,⟨⟨Z622,Z3998,Z622,Z622⟩,Z1525,Z2307,Z3211⟩,⟨⟨(R u114 Z886 114),(R Z4088 u29 29),(R u114 Z886 114),(R u114 Z886 114)⟩,Z1631,(R (R Z2431 u107 107) u112 112),Z3424⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3724,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1301,Z1879,(R u53 Z2761 53)⟩,⟨⟨(R u43 Z481 43),Z3902,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1412,(R u121 Z2096 121),Z3086⟩,⟨⟨(R u70 Z667 70),Z4020,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1561,Z2334,Z3247⟩,⟨⟨(R Z976 u19 19),Z4112,(R Z976 u19 19),(R Z976 u19 19)⟩,Z1687,(R u114 Z2568 114),Z3508⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3786,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1347 u19 19) u59 59),(R u70 Z1938 70),Z2850⟩,⟨⟨Z544,Z3942,Z544,Z544⟩,Z1457,Z2158,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z701 7),Z4042,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1581,Z2362,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z998,Z4155,Z998,Z998⟩,Z1741,(R (R Z2615 u49 49) u59 59),Z3572⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3833,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1374,(R u7 Z1974 7),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z569,Z3980,Z569,Z569⟩,(R (R Z1503 u22 22) u29 29),Z2264,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z746,Z4064,Z746,Z746⟩,(R Z1612 u64 64),(R u43 Z2387 43),Z3372⟩,⟨(R u71 Z1153 71),Z1800,Z2643,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u56 Z1181 56),Z1809,(R u56 Z2652 56)⟩,⟨⟨(R u65 Z409 65),Z3841,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1379,(R u71 Z1991 71),(R u121 Z2935 121)⟩,⟨⟨Z578,Z3985,Z578,Z578⟩,Z1511,(R (R Z2272 u107 107) u112 112),Z3187⟩,⟨⟨Z758,Z4071,Z758,Z758⟩,Z1617,(R u43 Z2393 43),Z3380⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3696,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R Z1263 u81 81),Z1842,(R u114 Z2687 114)⟩,⟨⟨Z457,Z3878,Z457,Z457⟩,Z1395,(R u56 Z2025 56),(R u121 Z3040 121)⟩,⟨⟨Z633,Z4009,Z633,Z633⟩,Z1531,Z2323,(R Z3235 u64 64)⟩,⟨⟨Z933,(R Z4094 u112 112),Z933,Z933⟩,Z1637,Z2444,Z3433⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3743,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1312,(R (R Z1902 u69 69) u117 117),Z2806⟩,⟨⟨Z503,(R Z3912 u29 29),Z503,Z503⟩,Z1417,(R Z2112 u107 107),Z3097⟩,⟨⟨(R u70 Z676 70),Z4029,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1566,Z2340,Z3257⟩,⟨⟨Z982,Z4121,Z982,Z982⟩,(R (R Z1719 u2 2) u50 50),(R u114 Z2577 114),Z3515⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3803,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1355,(R u70 Z1947 70),(R Z2857 u120 120)⟩,⟨⟨Z554,(R Z3952 u29 29),Z554,Z554⟩,(R Z1476 u85 85),(R Z2168 u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z717 71),(R Z4049 u29 29),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1586,(R Z2376 u112 112),Z3328⟩,⟨⟨Z1003,Z4167,Z1003,Z1003⟩,(R u43 Z1763 43),(R (R (R Z2620 u19 19) u49 49) u59 59),Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3644,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1194,(R Z1823 u44 44),Z2656⟩,⟨⟨Z421,Z3860,Z421,Z421⟩,Z1383,(R u71 Z1999 71),(R u121 Z2939 121)⟩,⟨⟨Z609,Z3989,Z609,Z609⟩,Z1516,Z2297,Z3200⟩,⟨⟨Z771,(R Z4077 u29 29),Z771,Z771⟩,Z1621,Z2398,Z3386⟩⟩,⟨⟨⟨Z189,Z3713,Z189,Z189⟩,(R (R (R Z1291 u18 18) u25 25) u58 58),Z1849,(R Z2698 u120 120)⟩,⟨⟨Z466,Z3882,Z466,Z466⟩,Z1405,(R (R Z2061 u112 112) u120 120),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4013,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1540,Z2327,Z3240⟩,⟨⟨(R Z948 u81 81),Z4101,(R Z948 u81 81),(R Z948 u81 81)⟩,(R u65 Z1673 65),(R (R Z2458 u44 44) u64 64),Z3439⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3759,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1320 u122 122),(R u6 Z1918 6),(R u56 Z2811 56)⟩,⟨⟨(R Z524 u107 107),Z3922,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1421,(R (R Z2141 u44 44) u58 58),(R Z3101 u122 122)⟩,⟨⟨Z686,Z4033,Z686,Z686⟩,Z1571,Z2345,Z3261⟩,⟨⟨Z989,Z4137,Z989,Z989⟩,Z1724,(R u114 Z2586 114),Z3550⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3826,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1365,Z1952,(R u56 Z2869 56)⟩,⟨⟨Z560,Z3962,Z560,Z560⟩,(R Z1480 u85 85),(R u43 Z2188 43),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z726 71),Z4054,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1590,Z2380,Z3337⟩,⟨(R u70 Z1100 70),Z1778,Z2627,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3653,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1214 u120 120),Z1828,(R u56 Z2666 56)⟩,⟨⟨Z440,Z3864,Z440,Z440⟩,Z1387,(R u71 Z2004 71),(R u121 Z2943 121)⟩,⟨⟨Z616,Z3993,Z616,Z616⟩,Z1520,Z2304,(R Z3207 u122 122)⟩,⟨⟨(R Z790 u112 112),(R (R Z4082 u29 29) u112 112),(R Z790 u112 112),(R Z790 u112 112)⟩,Z1626,Z2424,Z3415⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3719,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,(R (R Z1295 u18 18) u58 58),(R u53 Z1860 53),Z2753⟩,⟨⟨Z473,Z3886,Z473,Z473⟩,Z1409,(R u57 (R u43 Z2067 43) 57),Z3083⟩,⟨⟨(R u6 Z653 6),Z4017,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1555 u23 23) u29 29),Z2331,Z3244⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4107,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,(R u65 Z1681 65),(R u121 (R u114 Z2516 114) 121),Z3469⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3763,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R (R Z1344 u19 19) u25 25) u59 59),(R u6 Z1924 6),(R u53 Z2820 53)⟩,⟨⟨Z528,Z3936,Z528,Z528⟩,Z1426,Z2148,Z3105⟩,⟨⟨(R u7 Z695 7),Z4037,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1576,Z2353,Z3294⟩,⟨⟨Z995,(R Z4144 u112 112),Z995,Z995⟩,(R u114 Z1731 114),(R (R u114 Z2592 114) u122 122),Z3568⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3830,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1371,(R u7 Z1967 7),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z566,Z3976,Z566,Z566⟩,Z1497,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3178⟩,⟨⟨(R u71 Z732 71),Z4061,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1601,Z2384,Z3352⟩,⟨(R u71 Z1142 71),(R Z1797 u107 107),Z2636,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3660,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1252 121),Z1837,(R u114 Z2677 114)⟩,⟨⟨Z450,Z3874,Z450,Z450⟩,Z1391,(R u56 Z2017 56),(R u121 Z3027 121)⟩,⟨⟨Z625,(R Z3999 u112 112),Z625,Z625⟩,Z1526,Z2309,Z3231⟩,⟨⟨(R u114 Z889 114),(R Z4089 u29 29),(R u114 Z889 114),(R u114 Z889 114)⟩,Z1633,(R (R Z2433 u107 107) u112 112),Z3425⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3733,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1303,Z1880,(R u56 Z2767 56)⟩,⟨⟨(R u43 Z484 43),Z3904,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1413,(R u121 Z2098 121),Z3087⟩,⟨⟨(R u70 Z668 70),Z4021,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1562,Z2335,Z3251⟩,⟨⟨(R Z977 u18 18),Z4114,(R Z977 u18 18),(R Z977 u18 18)⟩,Z1693,(R u114 Z2570 114),Z3509⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3787,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1349,(R u70 Z1940 70),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R Z550 u44 44),Z3944,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1458,Z2161,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u7 Z703 7),Z4045,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1582,Z2363,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨Z999,Z4156,Z999,Z999⟩,Z1746,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3574⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3835,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1375,(R u7 Z1976 7),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z574,Z3981,Z574,Z574⟩,(R (R Z1506 u22 22) u29 29),Z2265,(R Z3182 u64 64)⟩,⟨⟨Z749,Z4065,Z749,Z749⟩,(R Z1613 u64 64),(R u43 Z2388 43),Z3373⟩,⟨(R u71 Z1155 71),Z1802,Z2644,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1184 u22 22) u23 23),Z1812,(R u56 Z2653 56)⟩,⟨⟨(R u65 Z411 65),Z3854,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1380,(R u71 Z1993 71),(R u121 Z2936 121)⟩,⟨⟨Z579,Z3986,Z579,Z579⟩,Z1512,(R (R Z2274 u107 107) u112 112),Z3192⟩,⟨⟨Z760,Z4074,Z760,Z760⟩,Z1618,(R u43 Z2394 43),Z3382⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3707,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1269,Z1846,(R u114 Z2688 114)⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,Z1402,(R u56 Z2028 56),(R Z3050 u107 107)⟩,⟨⟨(R u6 Z635 6),Z4010,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1532,Z2324,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z942,Z4096,Z942,Z942⟩,Z1638,Z2450,Z3434⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3746,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1317 u122 122),Z1905,(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨Z506,Z3914,Z506,Z506⟩,Z1418,Z2117,Z3098⟩,⟨⟨(R u70 Z677 70),Z4030,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1567,Z2341,Z3258⟩,⟨⟨Z985,Z4122,Z985,Z985⟩,Z1720,(R u114 Z2579 114),Z3545⟩⟩,⟨⟨⟨Z315,Z3805,Z315,Z315⟩,Z1359,(R u70 Z1949 70),(R u56 Z2860 56)⟩,⟨⟨Z555,Z3954,Z555,Z555⟩,Z1477,(R Z2169 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z720 71),Z4050,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1587,(R Z2377 u112 112),Z3331⟩,⟨(R u70 Z1095 70),(R (R Z1769 u3 3) u33 33),Z2621,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3645,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1200,(R Z1824 u44 44),Z2657⟩,⟨⟨Z433,Z3861,Z433,Z433⟩,Z1384,(R u71 Z2000 71),(R u121 Z2940 121)⟩,⟨⟨Z610,Z3990,Z610,Z610⟩,Z1517,Z2299,Z3204⟩,⟨⟨Z777,(R Z4078 u29 29),Z777,Z777⟩,Z1622,(R u43 Z2399 43),Z3388⟩⟩,⟨⟨⟨Z190,Z3715,Z190,Z190⟩,(R (R Z1292 u25 25) u58 58),Z1850,(R u53 Z2702 53)⟩,⟨⟨Z468,Z3883,Z468,Z468⟩,Z1406,(R (R Z2062 u112 112) u120 120),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z648 6),Z4014,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1541,Z2328,Z3241⟩,⟨⟨(R Z950 u81 81),Z4102,(R Z950 u81 81),(R Z950 u81 81)⟩,(R u65 Z1675 65),(R Z2459 u64 64),Z3443⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3760,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1321 u122 122),(R u6 Z1920 6),(R u56 Z2812 56)⟩,⟨⟨(R Z525 u107 107),(R Z3924 u112 112),(R Z525 u107 107),(R Z525 u107 107)⟩,Z1422,(R (R Z2143 u44 44) u58 58),(R Z3102 u122 122)⟩,⟨⟨(R u7 Z688 7),(R Z4034 u29 29),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1572,Z2346,Z3262⟩,⟨⟨Z990,Z4138,Z990,Z990⟩,(R u114 Z1725 114),(R (R u114 Z2588 114) u122 122),Z3563⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3827,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1367,Z1958,(R u56 Z2871 56)⟩,⟨⟨Z562,(R Z3964 u112 112),Z562,Z562⟩,Z1481,(R (R (R u43 Z2191 43) u44 44) u59 59),(R Z3155 u117 117)⟩,⟨⟨(R u71 Z727 71),(R Z4055 u112 112),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1593,(R Z2381 u112 112),Z3339⟩,⟨(R u70 Z1102 70),Z1784,Z2630,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3654,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1215 u120 120),Z1829,Z2667⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3866,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1388,Z2005,(R u121 Z2944 121)⟩,⟨⟨Z618,Z3994,Z618,Z618⟩,Z1522,Z2305,(R Z3209 u122 122)⟩,⟨⟨Z882,(R Z4084 u29 29),Z882,Z882⟩,Z1628,(R (R Z2429 u107 107) u112 112),Z3417⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3721,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1296,(R u53 Z1866 53),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨Z474,Z3898,Z474,Z474⟩,Z1410,(R u57 Z2070 57),Z3084⟩,⟨⟨(R u70 Z661 70),(R Z4018 u29 29),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1557 u29 29),Z2332,Z3245⟩,⟨⟨(R (R Z974 u18 18) u19 19),Z4110,(R (R Z974 u18 18) u19 19),(R (R Z974 u18 18) u19 19)⟩,(R u65 Z1682 65),(R u121 (R u114 Z2522 114) 121),Z3470⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3764,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1345 u25 25) u59 59),(R u6 Z1925 6),Z2823⟩,⟨⟨Z532,Z3938,Z532,Z532⟩,Z1427,Z2154,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z697 7),Z4039,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1578,Z2360,Z3297⟩,⟨⟨Z996,(R Z4145 u112 112),Z996,Z996⟩,(R u114 Z1733 114),(R (R u114 Z2593 114) u122 122),Z3569⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3831,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1372,(R u7 Z1968 7),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z567,Z3978,Z567,Z567⟩,Z1500,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z739,Z4062,Z739,Z739⟩,(R Z1609 u64 64),Z2385,Z3353⟩,⟨(R u71 Z1144 71),(R Z1798 u107 107),Z2641,Z3615⟩⟩⟩,⟨⟨⟨⟨Z141,Z3661,Z141,Z141⟩,(R u121 Z1255 121),Z1839,Z2681⟩,⟨⟨Z451,Z3875,Z451,Z451⟩,Z1392,(R u56 Z2019 56),(R u121 Z3029 121)⟩,⟨⟨(R Z627 u69 69),(R Z4000 u112 112),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1528,Z2311,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z892 u81 81),Z4090,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1634,(R Z2434 u107 107),Z3427⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3735,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1306,Z1883,(R u114 Z2796 114)⟩,⟨⟨(R u43 Z493 43),Z3906,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1414,(R u121 Z2100 121),Z3088⟩,⟨⟨(R u70 Z670 70),Z4023,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1563,Z2336,Z3252⟩,⟨⟨Z978,(R Z4115 u112 112),Z978,Z978⟩,Z1704,(R u114 Z2571 114),Z3510⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3789,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1350,(R u70 Z1941 70),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R Z551 u44 44),Z3946,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1460,(R Z2164 u122 122),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z704 7),Z4046,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1583,Z2365,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z1000,Z4157,Z1000,Z1000⟩,(R u43 Z1751 43),(R (R Z2617 u19 19) u49 49),Z3575⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3837,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1376,(R u7 Z1977 7),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z575,Z3982,Z575,Z575⟩,Z1508,Z2269,(R Z3183 u58 58)⟩,⟨⟨Z751,Z4066,Z751,Z751⟩,Z1614,(R u43 Z2389 43),Z3375⟩,⟨(R u71 Z1156 71),Z1803,Z2645,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1190,(R Z1820 u44 44),(R u56 Z2654 56)⟩,⟨⟨(R u65 Z412 65),Z3858,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1381,(R u71 Z1994 71),(R u121 Z2937 121)⟩,⟨⟨Z580,(R Z3987 u29 29),Z580,Z580⟩,Z1513,Z2276,Z3198⟩,⟨⟨Z761,Z4075,Z761,Z761⟩,Z1619,(R u43 Z2395 43),Z3384⟩⟩,⟨⟨⟨Z187,Z3708,Z187,Z187⟩,Z1281,Z1847,(R u114 Z2689 114)⟩,⟨⟨Z460,Z3880,Z460,Z460⟩,Z1403,Z2033,Z3052⟩,⟨⟨(R u6 Z638 6),Z4011,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1533,Z2325,(R Z3237 u59 59)⟩,⟨⟨(R Z945 u81 81),Z4099,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1639,(R (R Z2456 u44 44) u64 64),Z3436⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3756,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1318 u122 122),(R u6 Z1912 6),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨Z512,Z3916,Z512,Z512⟩,Z1419,(R (R Z2138 u44 44) u58 58),(R Z3099 u122 122)⟩,⟨⟨(R u70 Z679 70),Z4031,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1569,Z2342,Z3259⟩,⟨⟨Z986,(R Z4132 u112 112),Z986,Z986⟩,Z1721,(R u114 Z2580 114),Z3546⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3806,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1360,(R u70 Z1950 70),(R u56 Z2862 56)⟩,⟨⟨Z557,Z3956,Z557,Z557⟩,(R Z1478 u85 85),(R u43 Z2183 43),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z721 71),Z4051,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1588,(R Z2378 u112 112),Z3333⟩,⟨(R u70 Z1097 70),Z1773,Z2624,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3651,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1212 u120 120),(R Z1825 u44 44),(R u56 Z2664 56)⟩,⟨⟨Z434,Z3862,Z434,Z434⟩,Z1385,(R u71 Z2002 71),(R u121 Z2941 121)⟩,⟨⟨Z612,Z3991,Z612,Z612⟩,Z1518,Z2301,(R Z3205 u122 122)⟩,⟨⟨(R Z787 u112 112),(R Z4079 u29 29),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1623,(R u43 Z2401 43),Z3390⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3716,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R (R Z1293 u18 18) u25 25) u58 58),Z1851,(R u53 Z2703 53)⟩,⟨⟨Z469,Z3884,Z469,Z469⟩,Z1407,(R (R Z2063 u112 112) u120 120),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u6 Z650 6),Z4015,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1544,Z2329,Z3242⟩,⟨⟨Z951,Z4104,Z951,Z951⟩,(R u65 Z1676 65),(R (R Z2460 u44 44) u64 64),Z3445⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3761,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1322,(R u6 Z1921 6),(R u56 Z2814 56)⟩,⟨⟨(R Z526 u107 107),Z3928,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1423,Z2144,Z3103⟩,⟨⟨(R u7 Z691 7),Z4035,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1573,Z2348,Z3263⟩,⟨⟨Z991,Z4139,Z991,Z991⟩,(R u114 Z1727 114),(R (R u114 Z2589 114) u122 122),Z3564⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3828,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1369,(R u7 Z1962 7),(R u56 Z2875 56)⟩,⟨⟨Z563,Z3968,Z563,Z563⟩,Z1493,(R (R u43 Z2192 43) u44 44),Z3158⟩,⟨⟨(R u71 Z729 71),Z4057,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1595,Z2382,Z3341⟩,⟨(R u70 Z1103 70),(R Z1794 u107 107),Z2632,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3656,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1246 121),Z1833,(R u114 Z2675 114)⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3868,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1389,Z2011,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z619,Z3997,Z619,Z619⟩,Z1523,Z2306,(R Z3210 u122 122)⟩,⟨⟨(R u114 Z884 114),(R Z4087 u29 29),(R u114 Z884 114),(R u114 Z884 114)⟩,Z1629,(R (R Z2430 u107 107) u112 112),Z3420⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3722,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1297,(R (R Z1874 u5 5) u33 33),(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨Z480,Z3901,Z480,Z480⟩,Z1411,(R u57 (R u43 Z2076 43) 57),Z3085⟩,⟨⟨(R u70 Z664 70),Z4019,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1558 u23 23) u29 29),Z2333,Z3246⟩,⟨⟨(R (R Z975 u18 18) u19 19),Z4111,(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,(R u65 Z1684 65),(R u121 Z2528 121),Z3472⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3784,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R (R Z1346 u19 19) u25 25) u59 59),(R u70 Z1935 70),Z2849⟩,⟨⟨Z533,Z3941,Z533,Z533⟩,Z1455,Z2156,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u7 Z700 7),(R Z4040 u112 112),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1579,Z2361,Z3303⟩,⟨⟨Z997,(R Z4146 u112 112),Z997,Z997⟩,(R u114 Z1736 114),Z2594,Z3570⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3832,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1373,(R u7 Z1971 7),(R u56 Z2882 56)⟩,⟨⟨Z568,Z3979,Z568,Z568⟩,(R (R Z1502 u22 22) u29 29),Z2263,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z745,(R Z4063 u29 29),Z745,Z745⟩,(R Z1610 u64 64),Z2386,Z3359⟩,⟨(R u71 Z1146 71),Z1799,Z2642,Z3616⟩⟩⟩,⟨⟨⟨⟨Z161,Z3670,Z161,Z161⟩,(R u121 Z1258 121),Z1840,Z2682⟩,⟨⟨Z453,Z3876,Z453,Z453⟩,Z1393,Z2022,(R u121 Z3036 121)⟩,⟨⟨(R Z628 u69 69),Z4003,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1529,Z2315,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z929,Z4091,Z929,Z929⟩,Z1635,Z2437,Z3430⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3737,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1307,Z1889,(R u114 Z2797 114)⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3908,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1415,(R u121 Z2107 121),Z3095⟩,⟨⟨(R u70 Z673 70),(R Z4024 u112 112),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1564,Z2337,Z3254⟩,⟨⟨Z979,Z4117,Z979,Z979⟩,(R (R (R Z1716 u2 2) u33 33) u50 50),(R u114 Z2573 114),Z3512⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3791,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1353,(R u70 Z1944 70),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R Z552 u44 44),Z3948,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1466,(R Z2166 u122 122),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u7 Z706 7),Z4047,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1584,Z2372,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z1001,Z4165,Z1001,Z1001⟩,Z1752,(R (R (R Z2618 u19 19) u49 49) u59 59),Z3577⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3839,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1377,(R u7 Z1978 7),(R u57 Z2924 57)⟩,⟨⟨Z576,Z3983,Z576,Z576⟩,Z1509,(R (R Z2270 u107 107) u112 112),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z752,Z4068,Z752,Z752⟩,Z1615,Z2390,Z3376⟩,⟨(R Z1158 u85 85),Z1805,Z2646,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477655 ok2477655)
