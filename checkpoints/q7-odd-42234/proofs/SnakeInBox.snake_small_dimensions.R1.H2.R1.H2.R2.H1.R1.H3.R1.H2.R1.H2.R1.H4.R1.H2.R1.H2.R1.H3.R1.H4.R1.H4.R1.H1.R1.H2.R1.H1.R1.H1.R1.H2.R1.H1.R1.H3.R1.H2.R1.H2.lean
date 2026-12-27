import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2457631 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 2751766563) (lf 100067638165556) (lf 2751766563) (lf 2751766563)) (lf 139100906021037) (lf 52232909938767)) (node (node (lf 385041) (lf 3244369) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 128657893703776) (lf 58827831877675) (lf 58827831877675)) (lf 13624713411) (lf 130857454854310)) (node (node (lf 100615985504407) (lf 3441023) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 12175256455500821782594) (lf 16040943791)) (node (node (lf 12684894365) (lf 15033491552) (lf 12684894365) (lf 12684894365)) (lf 101717107974297) (lf 2785300) (lf 2072801))) (node (node (node (lf 1335443) (lf 3227955) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 119858981978166) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 122610245099679)) (node (node (lf 1695919) (lf 3490139) (lf 1695919) (lf 1695919)) (lf 1053944578930204834) (lf 1630279) (lf 128108608430249)) (node (node (lf 10330428900450345598984) (lf 12080685108) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339638579221) (lf 7315497035) (lf 1941737)) (node (node (lf 6375858207) (lf 12214255633) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 118761685827734) (lf 3326211))) (node (node (node (lf 319495) (lf 3522875) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 139650460008506) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866543) (lf 123709890961569)) (node (node (lf 3422740499) (lf 3424615) (lf 3422740499) (lf 3422740499)) (lf 15906218149) (lf 127007486189767) (lf 130307900137643)) (node (node (lf 32437539397651) (lf 15436128358) (lf 32437539397651) (lf 32437539397651)) (lf 34638441930775) (lf 5436465223) (lf 16712016089)) (node (node (lf 35736342732825) (lf 2031633) (lf 35736342732825) (lf 35736342732825)) (lf 105016045559963) (lf 1794139) (lf 3211535))) (node (node (node (lf 368645) (lf 3162439) (lf 368645) (lf 368645)) (node (lf 89464347826477860678565896) (lf 138551887888456) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238779568176) (lf 1603340847951921220)) (node (node (lf 99516339658901) (lf 3506547) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 114912455614601) (lf 16980484331)) (node (node (lf 837756402579759250) (lf 11275395112) (lf 837756402579759250) (lf 837756402579759250)) (lf 101167352037526) (lf 14966972615) (lf 210015244632158)) (node (node (lf 8265006124671490523280) (lf 128653061865496) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723570860061) (lf 123709890977949) (lf 3522841)))) (node (node (node (node (lf 286727) (lf 3457321) (lf 286727) (lf 286727)) (node (lf 3020234789) (lf 117659824472116) (lf 3020234789) (lf 3020234789)) (lf 9298023808193998979228) (lf 69825364418639)) (node (node (lf 385055) (lf 3424597) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 128658296356966) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4899512387) (lf 130857387475110)) (node (node (lf 118208171532435) (lf 57349) (lf 118208171532435) (lf 118208171532435)) (lf 3691421747) (lf 129206509478091) (lf 17114718415)) (node (node (lf 14832607389) (lf 2031623) (lf 14832607389) (lf 14832607389)) (lf 136902151184567) (lf 1761367) (lf 16711950529))) (node (node (node (lf 1089541) (lf 3473717) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 16644489270) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405495) (lf 140202699579551)) (node (node (lf 270353) (lf 3408225) (lf 270353) (lf 270353)) (lf 3288703013) (lf 56630151028807) (lf 136904835670185)) (node (node (lf 119307817394327) (lf 12483338298) (lf 119307817394327) (lf 119307817394327)) (lf 93089501971846011145191444) (lf 14027432139) (lf 1908913)) (node (node (lf 14966595743) (lf 12886089792) (lf 14966595743) (lf 14966595743)) (lf 34638710399003) (lf 136904298930391) (lf 3482023))) (node (node (node (lf 1368199) (lf 3277119) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 123158187999296) (lf 127005875364007) (lf 127005875364007)) (lf 7084410014100092207262) (lf 876643)) (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 127008023044291) (lf 1071986469458493610)) (node (node (lf 10404224882845128286226) (lf 2031749) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 30239992635415) (lf 6375989323) (lf 16711884985)) (node (node (lf 87045020344130017658339344) (lf 17046683665) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104466222637210) (lf 190221619118106) (lf 3326223))) (node (node (node (lf 630829) (lf 3375433) (lf 630829) (lf 630829)) (node (lf 97318121824393) (lf 126458199326806) (lf 97318121824393) (lf 97318121824393)) (lf 11806208974138999439392) (lf 1603340847951675428)) (node (node (lf 47830433718291) (lf 3187075) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 128107668906181) (lf 1957999)) (node (node (lf 2214830107) (lf 12214919222) (lf 2214830107) (lf 2214830107)) (lf 35737953558581) (lf 1712209) (lf 1720444884026638398)) (node (node (lf 2886000675) (lf 98967321215016) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 1135030266232520860) (lf 3277083)))) (node (node (node (node (lf 548899) (lf 3260715) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 128654940913716) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211759) (lf 123710025195727)) (node (node (lf 1302673) (lf 3359063) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 16644915306) (lf 129205167038635) (lf 129205167038635)) (lf 5167980613) (lf 57731273269289)) (node (node (lf 7895918115861830975622) (lf 139269) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959873587) (lf 129206509461699) (lf 131407411994799)) (node (node (lf 2214846487) (lf 17046683655) (lf 2214846487) (lf 2214846487)) (lf 106115288703145) (lf 188022327394326) (lf 3187075))) (node (node (node (lf 565253) (lf 3408183) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 109963645616186) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372719) (lf 1843297)) (node (node (lf 1319057) (lf 3375461) (lf 1319057) (lf 1319057)) (lf 7315365933) (lf 56630687948871) (lf 61030211084331)) (node (node (lf 119309428007061) (lf 13422862408) (lf 119309428007061) (lf 119309428007061)) (lf 11363464594523139899412) (lf 14027432133) (lf 24831082546)) (node (node (lf 12819095703) (lf 14630469649) (lf 12819095703) (lf 12819095703)) (lf 34638576115739) (lf 136903762043033) (lf 3178761))) (node (node (node (lf 110512261243017) (lf 3408193) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 138551351017536) (lf 1384489) (lf 1384489)) (lf 9371810785588483047582) (lf 6913024067)) (node (node (lf 3556941843) (lf 3162479) (lf 3556941843) (lf 3556941843)) (lf 4228243499) (lf 8486466157489704943750) (lf 8389501035)) (node (node (lf 120407194837147) (lf 17046741118) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579666835849238) (lf 7449862223) (lf 25502392380)) (node (node (lf 106113677910169) (lf 100065759117336) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 122610245001371) (lf 3211543))) (node (node (node (lf 1679505) (lf 3490121) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 139652339056726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7121298999747529801888) (lf 13208364209916567371846)) (node (node (lf 47832446984211) (lf 3416479) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622125) (lf 8560262138234951729288) (lf 69826438324303)) (node (node (lf 4093911069) (lf 12886007872) (lf 4093911069) (lf 4093911069)) (lf 35737953558553) (lf 12396644407632502292496) (lf 2089213)) (node (node (lf 6644129827) (lf 117659019165736) (lf 6644129827) (lf 6644129827)) (lf 95507501207548606221221916) (lf 53332690034767) (lf 3178785)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 774711505958748292) (lf 102266795671606) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823350956063) (lf 140202833862871)) (node (node (lf 1433735) (lf 3490135) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 17047683198) (lf 129205167022243) (lf 129205167022243)) (lf 918844288368394372) (lf 15638257865)) (node (node (lf 31337759301653) (lf 10201636888) (lf 31337759301653) (lf 31337759301653)) (lf 3959840787) (lf 1053955576194228418) (lf 140203773452463)) (node (node (lf 4228112411) (lf 11274616849) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 119311441649815) (lf 3252619))) (node (node (node (lf 1613957) (lf 3522871) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 126456320278586) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117023) (lf 1585320401457250336)) (node (node (lf 1543675923) (lf 3506533) (lf 1543675923) (lf 1543675923)) (lf 12684992683) (lf 113812943986883) (lf 13355938164705535475754)) (node (node (lf 7969822186296669536392) (lf 14630821978) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12148056213) (lf 15906611405) (lf 16913465524)) (node (node (lf 1318945) (lf 15435874321) (lf 1318945) (lf 1318945)) (lf 11584834534455804051482) (lf 136903761928345) (lf 3260685))) (node (node (node (lf 237585) (lf 3547567) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 123158724870216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356228129) (lf 7315677221)) (node (node (lf 83417800140907063963435012) (lf 3359091) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449600047) (lf 12101532526851584983048) (lf 68726792478765)) (node (node (lf 102815008776339) (lf 1187975) (lf 102815008776339) (lf 102815008776339)) (lf 101717107859607) (lf 16040730831) (lf 2072765)) (node (node (lf 123708011454617) (lf 117657945423896) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504365) (lf 120960977551514) (lf 3408153))) (node (node (node (lf 1679517) (lf 3260747) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 16644784218) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 13208364209366475784230)) (node (node (lf 84023517546408279781031942) (lf 3539325) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11215908654132681342992) (lf 58829979623499) (lf 13503516619794991923246)) (node (node (lf 10537361557) (lf 14362402902) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 15101206733) (lf 2089185)) (node (node (lf 11476983971) (lf 128654135607336) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 69825498701911) (lf 3227941))))) (node (node (node (node (node (lf 286725) (lf 3375401) (lf 286725) (lf 286725)) (node (lf 3020202019) (lf 102266661453876) (lf 3020202019) (lf 3020202019)) (lf 139100906021021) (lf 69825364451415)) (node (node (lf 647185) (lf 3342673) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 16644833376) (lf 58827831894059) (lf 58827831894059)) (lf 13624729795) (lf 1071984270166769830)) (node (node (lf 118208171548823) (lf 3473791) (lf 118208171548823) (lf 118208171548823)) (lf 11879686313) (lf 12175328513094859710530) (lf 17114718439)) (node (node (lf 14832378013) (lf 15435874311) (lf 14832378013) (lf 14832378013)) (lf 136901614297269) (lf 22817570836) (lf 2072769))) (node (node (node (lf 1597587) (lf 3375413) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 123157516910646) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672799) (lf 140202699612367)) (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (lf 1417261) (lf 47833655337027) (lf 16712016073)) (node (node (lf 10330428900450345582600) (lf 12214255621) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538661834789) (lf 5436448837) (lf 15906709681)) (node (node (lf 10805829787) (lf 12215001142) (lf 10805829787) (lf 10805829787)) (lf 9150449853405299277976) (lf 999917878962077846) (lf 3350935))) (node (node (node (lf 581639) (lf 3178813) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 109964048269376) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866527) (lf 15101304993)) (node (node (lf 3422773267) (lf 3457383) (lf 3422773267) (lf 3422773267)) (lf 15906349229) (lf 127008023060679) (lf 131407411765419)) (node (node (lf 50031738724379) (lf 15704342533) (lf 50031738724379) (lf 50031738724379)) (lf 31339772698647) (lf 6376005711) (lf 16711884985)) (node (node (lf 53328528777241) (lf 2031761) (lf 53328528777241) (lf 53328528777241)) (lf 103916399583387) (lf 190221820584010) (lf 3244303))) (node (node (node (lf 630789) (lf 3211591) (lf 630789) (lf 630789)) (node (lf 97318121824421) (lf 139651399532616) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779568160) (lf 1603340847951921188)) (node (node (lf 810733704834072708) (lf 3539315) (lf 810733704834072708) (lf 810733704834072708)) (lf 12819226795) (lf 128107668906183) (lf 15906726093)) (node (node (lf 981871590655615122) (lf 12080021511) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 16040714439) (lf 210015244632126)) (node (node (lf 2617548835) (lf 16644243480) (lf 2617548835) (lf 2617548835)) (lf 35738221977645) (lf 139103053766861) (lf 3162395)))) (node (node (node (node (lf 548871) (lf 3506473) (lf 548871) (lf 548871)) (node (lf 3557105701) (lf 119858847760436) (lf 3557105701) (lf 3557105701)) (lf 1564735) (lf 69825364418591)) (node (node (lf 647199) (lf 3473749) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 16644882534) (lf 102816082665643) (lf 102816082665643)) (lf 5167947843) (lf 1908841)) (node (node (lf 118209782145171) (lf 1105925) (lf 118209782145171) (lf 118209782145171)) (lf 3959857203) (lf 129206375243971) (lf 17114718383)) (node (node (lf 8117414157133615939732) (lf 2031751) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107875993) (lf 188022797295686) (lf 1843393))) (node (node (node (lf 73733) (lf 3506485) (lf 73733) (lf 73733)) (node (lf 56628540153895) (lf 138550679928886) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405487) (lf 8265145767599913156766)) (node (node (lf 401425) (lf 3440993) (lf 401425) (lf 401425)) (lf 4094042157) (lf 56630687899719) (lf 1117020816129196200)) (node (node (lf 119307280507017) (lf 12885426181) (lf 119307280507017) (lf 119307280507017)) (lf 11363464596172608782372) (lf 13758980293) (lf 1712305)) (node (node (lf 10671579287) (lf 13422960712) (lf 10671579287) (lf 10671579287)) (lf 33539064487963) (lf 123709622509721) (lf 3514795))) (node (node (node (lf 1630343) (lf 3309887) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 126456722931776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751548590) (lf 811075)) (node (node (lf 84672462880915) (lf 3441003) (lf 84672462880915) (lf 84672462880915)) (lf 3288719399) (lf 127008023109831) (lf 129758144315562)) (node (node (lf 10404368998033204142098) (lf 16912449541) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835947558) (lf 7449731147) (lf 2072701)) (node (node (lf 87046200935750735069642768) (lf 17046839422) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844155546) (lf 122610379350219) (lf 3178773))) (node (node (node (lf 9887797121271134814212) (lf 3408201) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160359) (lf 128657222615126) (lf 128105521160359) (lf 128105521160359)) (lf 12953575585) (lf 1892455)) (node (node (lf 30238650343447) (lf 3219847) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 128106595131529) (lf 69826438324327)) (node (node (lf 1946378261) (lf 12482723847) (lf 1946378261) (lf 1946378261)) (lf 31339772813353) (lf 53331750412361) (lf 17114587327)) (node (node (lf 3422871587) (lf 100066832859176) (lf 3422871587) (lf 3422871587)) (lf 68723839311901) (lf 1135030266232406172) (lf 3391773)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 16644472884) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211743) (lf 140202833862875)) (node (node (lf 1433745) (lf 3408215) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 138554169589866) (lf 102816082649251) (lf 102816082649251)) (lf 598085) (lf 7047028777)) (node (node (lf 7896026205551422750854) (lf 1187845) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405347) (lf 129207314800843) (lf 140203773485263)) (node (node (lf 4228128799) (lf 17046757502) (lf 4228128799) (lf 4228128799)) (lf 106115288703129) (lf 1540282755446259734) (lf 3195139))) (node (node (node (lf 1122437) (lf 3424567) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 117660227125306) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691372703) (lf 193520556818512)) (node (node (lf 1450129) (lf 3391845) (lf 1450129) (lf 1450129)) (lf 90673421238059478307651620) (lf 98530627489893313900199942) (lf 61030076801099)) (node (node (lf 6789122479188201341064) (lf 14362001413) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608667668) (lf 14832771277) (lf 2072825)) (node (node (lf 14966579351) (lf 14630920282) (lf 14966579351) (lf 14966579351)) (lf 34638576050203) (lf 136904298930377) (lf 3178765))) (node (node (node (lf 6198790635083801870468) (lf 3440961) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 139650862661696) (lf 26940786663461) (lf 26940786663461)) (lf 1581121) (lf 6913024035)) (node (node (lf 1946361877) (lf 3285391) (lf 1946361877) (lf 1946361877)) (lf 7449468971) (lf 1646665) (lf 7315742797)) (node (node (lf 102814874558611) (lf 139271) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579116744491030) (lf 14027448523) (lf 208915598770236)) (node (node (lf 123705863954585) (lf 102264782405656) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026805) (lf 122060556427466) (lf 3227927))) (node (node (node (lf 1286277) (lf 3162443) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 123159932829786) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 13208364209916567371814)) (node (node (lf 47832447049751) (lf 3441021) (lf 47832447049751) (lf 47832447049751)) (lf 35737416622121) (lf 8560262142083443769480) (lf 69826438324271)) (node (node (lf 4093878293) (lf 13422362631) (lf 4093878293) (lf 4093878293)) (lf 31339772715033) (lf 114912858317001) (lf 2089209)) (node (node (lf 87650737709102135901454371) (lf 119858042454056) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95509714830349899919622172) (lf 69825498701915) (lf 3211553)))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (node (lf 810740302977712260) (lf 105565330604086) (lf 810740302977712260) (lf 810740302977712260)) (lf 69823216705591) (lf 123710025162911)) (node (node (lf 1695879) (lf 3359067) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 139654889193596) (lf 837765199746654370) (lf 837765199746654370)) (lf 109964384813188) (lf 15638257833)) (node (node (lf 31338296188951) (lf 11274616837) (lf 31338296188951) (lf 31338296188951)) (lf 92484965266054652776169490) (lf 1679437) (lf 1958121)) (node (node (lf 6375596059) (lf 11275477032) (lf 6375596059) (lf 6375596059)) (lf 106115288604825) (lf 122609976533143) (lf 3260675))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 128655343566906) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 1585320401457250336)) (node (node (lf 1812111379) (lf 3539301) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 118210990497987) (lf 13355929156955920744490)) (node (node (lf 7969822190145161576584) (lf 15033171973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 8707854109071898132676) (lf 2040041)) (node (node (lf 35736342749209) (lf 15436226662) (lf 35736342749209) (lf 35736342749209)) (lf 11584834534455803985946) (lf 1117015867454570696) (lf 3293453))) (node (node (node (lf 368657) (lf 3391811) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 126457259802696) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356162593) (lf 6644342821)) (node (node (lf 86321931657363) (lf 3391859) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 12101532530700077006856) (lf 8389501005)) (node (node (lf 120407194820755) (lf 10200743943) (lf 120407194820755) (lf 120407194820755)) (lf 105015642742935) (lf 13893198023) (lf 16980484317)) (node (node (lf 7084274890716363292816) (lf 119856968712216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504349) (lf 122060489179290) (lf 3424537))) (node (node (node (lf 1679533) (lf 3342667) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 138553095848026) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 128108608413863)) (node (node (lf 87421443301523) (lf 3359103) (lf 87421443301523) (lf 87421443301523)) (lf 11879702701) (lf 58829174300739) (lf 16040943847)) (node (node (lf 12684861595) (lf 14630469639) (lf 12684861595) (lf 12684861595)) (lf 35737953443865) (lf 15101206729) (lf 2089153)) (node (node (lf 93469629776035) (lf 16644374568) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472891) (lf 53332690001951) (lf 3211559))))) (node (node (node (node (node (lf 548869) (lf 3408169) (lf 548869) (lf 548869)) (node (lf 3557072931) (lf 105565196386356) (lf 3557072931) (lf 3557072931)) (lf 106115557138605) (lf 69825364451407)) (node (node (lf 253959) (lf 3375445) (lf 253959) (lf 253959)) (node (lf 58827831861283) (lf 138553498501216) (lf 58827831861283) (lf 58827831861283)) (lf 111063963566275) (lf 127558852591782)) (node (node (lf 118209782161559) (lf 3506559) (lf 118209782161559) (lf 118209782161559)) (lf 12953460905) (lf 12175328519692063703115) (lf 16040911055)) (node (node (lf 12684861589) (lf 15436144742) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 22817570836) (lf 2040033))) (node (node (node (lf 1597603) (lf 3391797) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 126456051843126) (lf 56627600613411) (lf 56627600613411)) (lf 96111964126363120197550110) (lf 140202699612319)) (node (node (lf 1187857) (lf 3342687) (lf 1187857) (lf 1187857)) (lf 3288703019) (lf 56629748359235) (lf 16712016041)) (node (node (lf 88520954929301) (lf 12214902838) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834773) (lf 7315529805) (lf 1941713)) (node (node (lf 10805829783) (lf 12482723857) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 122060220711062) (lf 3416479))) (node (node (node (lf 1122439) (lf 3277117) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 117660629778496) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833775) (lf 8302034753247350751392)) (node (node (lf 10134659219) (lf 3342697) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 118211393151171) (lf 130857723322570)) (node (node (lf 50031738740763) (lf 15704563818) (lf 50031738740763) (lf 50031738740763)) (lf 34638307680295) (lf 7449747535) (lf 16712016089)) (node (node (lf 53330676293661) (lf 16912449553) (lf 53330676293661) (lf 53330676293661)) (lf 105015911211163) (lf 190221820583962) (lf 3260687))) (node (node (node (lf 368669) (lf 3227975) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 119861129461846) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779502624) (lf 1603338648525766692)) (node (node (lf 810733705035423876) (lf 3252619) (lf 810733705035423876) (lf 810733705035423876)) (lf 16040452267) (lf 119311039013061) (lf 15906726061)) (node (node (lf 981886983952629915) (lf 12080701492) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465886920854) (lf 16040845519) (lf 210015244501054)) (node (node (lf 2885984291) (lf 138548666662936) (lf 2885984291) (lf 2885984291)) (lf 35738221977629) (lf 139103053766813) (lf 3195163)))) (node (node (node (node (lf 286739) (lf 3522857) (lf 286739) (lf 286739)) (node (lf 3557138469) (lf 123157382692916) (lf 3557138469) (lf 3557138469)) (lf 35738356244535) (lf 105784551419033653416149022)) (node (node (lf 647215) (lf 3490133) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 138553901154406) (lf 102815948431523) (lf 102815948431523)) (lf 565315) (lf 7047274569)) (node (node (lf 118209782210711) (lf 1089543) (lf 118209782210711) (lf 118209782210711)) (lf 3557187619) (lf 129207314784459) (lf 140203773485287)) (node (node (lf 1302559) (lf 16912449543) (lf 1302559) (lf 1302559)) (lf 136901614297257) (lf 1540282755446259734) (lf 1144052860462039232))) (node (node (node (lf 172037) (lf 3522869) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 139650191573046) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405471) (lf 9371954918371161129118)) (node (node (lf 663569) (lf 3490145) (lf 663569) (lf 663569)) (lf 7315267629) (lf 56630151012419) (lf 1925227)) (node (node (lf 119309428007063) (lf 12885991488) (lf 119309428007063) (lf 119309428007063)) (lf 11363464596172608782356) (lf 14832738507) (lf 1071986469257216176)) (node (node (lf 12819095707) (lf 14362001425) (lf 12819095707) (lf 12819095707)) (lf 33539064422427) (lf 136903762043081) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 128655746220096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751548574) (lf 811043)) (node (node (lf 1220629) (lf 3457387) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 7896134315035445444742) (lf 130857655943338)) (node (node (lf 10404369013426501148690) (lf 16912523388) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11437260579666835947542) (lf 6375989319) (lf 25502392428)) (node (node (lf 87046201075363972919820304) (lf 92369177608216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 103366643761306) (lf 122610379350171) (lf 3227925))) (node (node (node (lf 1286289) (lf 3424585) (lf 1286289) (lf 1286289)) (node (lf 101716705222821) (lf 16644751446) (lf 101716705222821) (lf 101716705222821)) (lf 106115557105825) (lf 61029942616135)) (node (node (lf 47830836387863) (lf 3375485) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715651750) (lf 8560262142083443769540) (lf 61030076833871)) (node (node (lf 4093878299) (lf 12483354682) (lf 4093878299) (lf 4093878299)) (lf 31339772813337) (lf 53331750395977) (lf 140203706269886)) (node (node (lf 6644097059) (lf 102265856147496) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 1826911) (lf 3440925)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956087) (lf 123710025195679)) (node (node (lf 1695889) (lf 3424599) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 139653681234026) (lf 129204361715875) (lf 129204361715875)) (lf 630853) (lf 1621353597059530792)) (node (node (lf 1253401) (lf 1089553) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 129207314768067) (lf 140203773485231)) (node (node (lf 6375612447) (lf 10200743953) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 1540282755446259734) (lf 3219847))) (node (node (node (lf 1220741) (lf 3473719) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 119859250413626) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200686117047) (lf 1585320401457250336)) (node (node (lf 1712273) (lf 3424613) (lf 1712273) (lf 1712273)) (lf 11879686315) (lf 98531217785703672605851654) (lf 61030076801067)) (node (node (lf 7969714099905612644488) (lf 14362386518) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685090997) (lf 14832738501) (lf 2039989)) (node (node (lf 14966841503) (lf 15033171985) (lf 14966841503) (lf 14966841503)) (lf 32439015923739) (lf 123709622395033) (lf 3195149))) (node (node (node (lf 7379382255801213173892) (lf 3473729) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128487) (lf 117661166649416) (lf 57727649128487) (lf 57727649128487)) (lf 35738356260913) (lf 7181459523)) (node (node (lf 3556974613) (lf 3309935) (lf 3556974613) (lf 3556974613)) (lf 4228243495) (lf 44535120453701) (lf 7315742765)) (node (node (lf 120407060603027) (lf 1187847) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091751) (lf 14027448519) (lf 208915598770236)) (node (node (lf 106113677893785) (lf 105563317338136) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 999920078253801626) (lf 3277079))) (node (node (node (lf 1417349) (lf 3195211) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 126458467762266) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 13208337187768711561254)) (node (node (lf 84022336846697872777953286) (lf 3473789) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416605737) (lf 8560262142083443753096) (lf 69826438291535)) (node (node (lf 10478020867438799962132) (lf 13422878792) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 35737953542185) (lf 14027448521) (lf 17114800353)) (node (node (lf 11208532131) (lf 123156577386536) (lf 11208532131) (lf 11208532131)) (lf 106115557187765) (lf 53332690034719) (lf 3277089)))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 109963377180726) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216705583) (lf 122610245099727)) (node (node (lf 1433759) (lf 3391835) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 112163408068740) (lf 136904835915977)) (node (node (lf 10330428900450345598996) (lf 11275378728) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1482805) (lf 5436448843) (lf 1958097)) (node (node (lf 4228112407) (lf 12080021521) (lf 4228112407) (lf 4228112407)) (lf 136902151184553) (lf 122060287959238) (lf 3285391))) (node (node (node (lf 73735) (lf 3391803) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 16644522042) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 193520556703776)) (node (node (lf 3422724115) (lf 3359079) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 127007083520195) (lf 13355938164155175485482)) (node (node (lf 7969822190145161560200) (lf 15033475168) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1499191) (lf 1695823) (lf 2040025)) (node (node (lf 53328528793625) (lf 15704342545) (lf 53328528793625) (lf 53328528793625)) (lf 11584825526706189451290) (lf 1117015867454570648) (lf 3326221))) (node (node (node (lf 630801) (lf 3424579) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 128656283091016) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738221944865) (lf 7315726405)) (node (node (lf 99516071190675) (lf 3424627) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 128106595147973) (lf 8389500973)) (node (node (lf 120409073901723) (lf 10201653272) (lf 120409073901723) (lf 120409073901723)) (lf 104465954168998) (lf 14966972619) (lf 2089087)) (node (node (lf 8265006124671624773776) (lf 123155503644696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860085) (lf 123709890977997) (lf 3473689))) (node (node (node (lf 918828892453732484) (lf 3178833) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438747504683) (lf 139652607492186) (lf 32438747504683) (lf 32438747504683)) (lf 11880144576919061954627) (lf 131407143297191)) (node (node (lf 100615582834835) (lf 3383707) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783081) (lf 58829979639883) (lf 17114718443)) (node (node (lf 14832345243) (lf 14630838362) (lf 14832345243) (lf 14832345243)) (lf 106115288719541) (lf 8265082710607389065360) (lf 2072825)) (node (node (lf 1351717) (lf 138549740404776) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 69825498701903) (lf 3227943))))) (node (node (node (node (node (lf 155655) (lf 3424553) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 109963242962996) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138589) (lf 69825364451359)) (node (node (lf 647175) (lf 3391829) (lf 647175) (lf 647175)) (node (lf 10994520702001000833058) (lf 139653010145376) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 1071984270166769830)) (node (node (lf 100615985488019) (lf 3539327) (lf 100615985488019) (lf 100615985488019)) (lf 7084346957107568115856) (lf 120410416455883) (lf 16040911023)) (node (node (lf 14832345237) (lf 15704342535) (lf 14832345237) (lf 14832345237)) (lf 106115288719513) (lf 22817570836) (lf 2040001))) (node (node (node (lf 873787397950718084) (lf 3424565) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724216359) (lf 128655075131446) (lf 30239724216359) (lf 30239724216359)) (lf 96114251522628260181950494) (lf 140202699579599)) (node (node (lf 139273) (lf 3375457) (lf 139273) (lf 139273)) (lf 3020251173) (lf 47834058006599) (lf 15638012073)) (node (node (lf 119307280507029) (lf 12482723845) (lf 119307280507029) (lf 119307280507029)) (lf 29140480991253) (lf 7315497029) (lf 1908945)) (node (node (lf 12819112095) (lf 12885426193) (lf 12819112095) (lf 12819112095)) (lf 34638710399027) (lf 123709622509769) (lf 3449251))) (node (node (node (lf 1237127) (lf 3162431) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 119859653066816) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833759) (lf 843875)) (node (node (lf 10403094675) (lf 3359083) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 127007486173379) (lf 130857723322538)) (node (node (lf 50031738707987) (lf 2031621) (lf 50031738707987) (lf 50031738707987)) (lf 34638307680279) (lf 5302214727) (lf 16712016057)) (node (node (lf 53330676293657) (lf 16912621692) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637226) (lf 1558297154224209946) (lf 3293455))) (node (node (node (lf 630813) (lf 3342663) (lf 630813) (lf 630813)) (node (lf 101716705222823) (lf 123159664394326) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238511067168) (lf 1603340847549022244)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 128107132035269) (lf 1135037413930401964)) (node (node (lf 1286173) (lf 12214255623) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 8781650092566125297862) (lf 1720444884026638398)) (node (node (lf 3422855203) (lf 139648178307096) (lf 3422855203) (lf 3422855203)) (lf 68723839311925) (lf 1135030266232520908) (lf 3244315)))) (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 126455917625396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956091) (lf 123710025195735)) (node (node (lf 9961593105864873607174) (lf 3539285) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 139653412798566) (lf 129204227498147) (lf 129204227498147)) (lf 5167980613) (lf 7047274537)) (node (node (lf 6715326495144419672198) (lf 1106053) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557187603) (lf 120410416439491) (lf 131407411994831)) (node (node (lf 2214846491) (lf 16912539772) (lf 2214846491) (lf 2214846491)) (lf 136901614297241) (lf 188022797295638) (lf 3162371))) (node (node (node (lf 303109) (lf 3359031) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 105565599039546) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117051) (lf 9371954918370892693662)) (node (node (lf 1187977) (lf 3514795) (lf 1187977) (lf 1187977)) (lf 7315234853) (lf 56630687883331) (lf 61030211084363)) (node (node (lf 119307817394325) (lf 13422362629) (lf 119307817394325) (lf 119307817394325)) (lf 11363446580124630417428) (lf 15906480331) (lf 811059)) (node (node (lf 14966579355) (lf 14362484822) (lf 14966579355) (lf 14966579355)) (lf 34638576115755) (lf 119311441666201) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 16644571200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751483038) (lf 7181492323)) (node (node (lf 1677893651) (lf 3342701) (lf 1677893651) (lf 1677893651)) (lf 3154468903) (lf 8486430125394151096454) (lf 1941613)) (node (node (lf 102815008792731) (lf 17046683653) (lf 102815008792731) (lf 102815008792731)) (lf 11437233557518980268054) (lf 7449731143) (lf 208915598770236)) (node (node (lf 88521357631641) (lf 98966247473176) (lf 88521357631641) (lf 88521357631641)) (lf 104466155389082) (lf 121510733373595) (lf 3277077))) (node (node (node (lf 1417361) (lf 3457353) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 138552827412566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953559201) (lf 61029942616103)) (node (node (lf 47832447000599) (lf 3391869) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 8560226109437932765320) (lf 61030076833839)) (node (node (lf 2214830101) (lf 12885426183) (lf 2214830101) (lf 2214830101)) (lf 35737953558569) (lf 12396576851988690042896) (lf 17114833145)) (node (node (lf 3422904355) (lf 105564391079976) (lf 3422904355) (lf 3422904355)) (lf 68723570810909) (lf 53332690034775) (lf 3522845)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 139650057355316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956079) (lf 123710025162959)) (node (node (lf 1302663) (lf 3473751) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 16913465468) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342723) (lf 16712016103)) (node (node (lf 18143619768341) (lf 1187973) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 981897982156300482) (lf 140203773452495)) (node (node (lf 2080595991) (lf 10201735192) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 122610110881943) (lf 3227907))) (node (node (node (lf 1351813) (lf 3506487) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 123157785346106) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117039) (lf 193520556818464)) (node (node (lf 1204243) (lf 3457381) (lf 1204243) (lf 1204243)) (lf 11611234469) (lf 98531217821735768159698950) (lf 13355938164705535475786)) (node (node (lf 7969822190145161576596) (lf 14630469637) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996881045) (lf 15906480325) (lf 2072757)) (node (node (lf 8191210140627843104918) (lf 15033573472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455804051498) (lf 136904298930329) (lf 3244301))) (node (node (node (lf 7379454313395251101828) (lf 3522881) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31339370061861) (lf 119860189937736) (lf 31339370061861) (lf 31339370061861)) (lf 35738356260897) (lf 7315677253)) (node (node (lf 3557007381) (lf 3482023) (lf 3557007381) (lf 3557007381)) (lf 7449468967) (lf 57729796874311) (lf 68726792478797)) (node (node (lf 120409073885339) (lf 1105937) (lf 120409073885339) (lf 120409073885339)) (lf 105015777091735) (lf 14966989007) (lf 2072797)) (node (node (lf 123705863938201) (lf 109961363914776) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311931) (lf 122060556427418) (lf 3375385))) (node (node (node (lf 1417373) (lf 3244363) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 128657491050586) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 13208364209916567142438)) (node (node (lf 84023517438318590189256710) (lf 3506557) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11215841098488869093392) (lf 1663051) (lf 69826438291503)) (node (node (lf 10805813403) (lf 14362001415) (lf 10805813403) (lf 10805813403)) (lf 35737953542169) (lf 14027432137) (lf 17114800321)) (node (node (lf 11476967587) (lf 126455112319016) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 53332690001999) (lf 3359011)))) (node (node (node (node (lf 1597575) (lf 3195187) (lf 1597575) (lf 1597575)) (node (lf 810742502202318980) (lf 117659958689846) (lf 810742502202318980) (lf 810742502202318980)) (lf 69823216705567) (lf 140202699612375)) (node (node (lf 1695903) (lf 3440987) (lf 1695903) (lf 1695903)) (lf 1053944579064430763) (lf 112163609419908) (lf 136904835915945)) (node (node (lf 10330428896601853558792) (lf 12080021509) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339638579237) (lf 5167996997) (lf 1958065)) (node (node (lf 6375596055) (lf 12080783412) (lf 6375596055) (lf 6375596055)) (lf 136902151184537) (lf 122060287959190) (lf 3293443))) (node (node (node (lf 188423) (lf 3440955) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 138550948364346) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866551) (lf 15101321425)) (node (node (lf 1812127763) (lf 3408231) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 118211393167559) (lf 131407546245323)) (node (node (lf 1269787) (lf 15435874309) (lf 1269787) (lf 1269787)) (lf 31339772796951) (lf 5436465227) (lf 2039993)) (node (node (lf 53330676293663) (lf 15704662122) (lf 53330676293663) (lf 53330676293663)) (lf 11584834533905444192282) (lf 1117015867454455960) (lf 3162383))) (node (node (node (lf 237573) (lf 3457347) (lf 237573) (lf 237573)) (node (lf 89464347826477860678582280) (lf 16644636744) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96716463925156082222497824) (lf 7315431461)) (node (node (lf 99516339626131) (lf 3473779) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 119311039013063) (lf 13429788191944845393964)) (node (node (lf 120409073868947) (lf 11274616839) (lf 120409073868947) (lf 120409073868947)) (lf 104465954168982) (lf 16040714443) (lf 69826438225983)) (node (node (lf 8265006124671624741008) (lf 126454038577176) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860077) (lf 139103322218715) (lf 3490073))) (node (node (node (lf 253969) (lf 3211601) (lf 253969) (lf 253969)) (node (lf 58827026571307) (lf 126458870415456) (lf 58827026571307) (lf 58827026571307)) (lf 13356277955) (lf 130857454854342)) (node (node (lf 118207768879251) (lf 3408255) (lf 118207768879251) (lf 118207768879251)) (lf 11879702697) (lf 58829979607107) (lf 16040943823)) (node (node (lf 10805813397) (lf 15033171975) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 2785348) (lf 16980582593)) (node (node (lf 29139809902627) (lf 139649252048936) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 69825498701855) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p2457631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160a594c43506bd2c9e586802f005a0c24197834b164b20bc4114b1f8b522c7a591c5ed0b3d2c861be835e963f18642cf40618c421692001c0e700c2000c0778923123608844a3882d871a0d823cec5150bb50d263d6882c8007018448d82210236065c073805f00060004484879d02360d244a387ff806200bc0168735123e1ff61978b1f10551e7649180f90fa21f543ca879d0fca1ffc0a4823305aa0b3c590891f0616251c58488230f5e20ec1db83d30ffa24aa590c37f06c12c7e2c18b1d8f56223258dc583162f22dc46b888a962b0cbc589c88d161722bc415486591e2221a3fdcadf10511dfe47e88fa8c03187c2d2445d860a09da046c6470cc90186110811b032e039c030808d01de248c4a386010a7a0884588891f00be2444017802d0002242422e892702921f941b083650f2a0e24205843f0f8224ac4a7808f05ae1d8c47d87af10460ccc1f387fa88bb2c4448f877f0616208c3d7883b0ffa24ac1e9845c8ffb0e241b046019622247c58586011256249c1e9877f0616208c3d7883b08bb0edc2058364876b23943fe408d876a0184110811b032e039c02f891100022424499894708ba248c07c8b110fa21f4c3ea891f0f2a1e643ce87e50f861ffc0a4830b1612208c3d7883b011a023c16a83b707ba1fee399894a811b000c484808d0d1e08d222ec221128e08ac432893e876b0184110811b032e039c02f8911005e00ac0008909076a03bc491894708ba098440188050f5e1e9447d88250efe249c0a486010fca0d9429e8795081610fc3e0894f011e0b5c3b1477f96222c2448f445d8442248c3fd82cb1622247c02f89110002242422e808f0f821e543f2814906161dfc58b83b710e31ebc41d445d8a7a180422e89268c0321c41b2445d8a7a2c2c495845d08b62c4448f830b162e23f43004b0b9226242c1c48363086610c405148719226242c21e843b01450ed603082210236065c073805f005e00ac0008909076a248c07c87d10f2a1f940a489471622247c58488250f4a2014438826096130c2c583c02f005a0cba438c2211622247c185877f162e1ebc30087fb8816116c1b1838912551dfe22e83dd12561dfc4a5460190760edc22e84b78f0e24aa1dac9330442046c0cb8911006200ac0028909069208ac113893f128e2c2c49783b50f4a21ac25b43b5805e00b441283ad865e2c32194c4d904ab1eac438406184420b3c030825504561a3c4918197160e0eb41da811b01ce0ca21d9c4b10b161544338425580c2065c1678b07075a0ed41d982210236039c02f891100060004484893f04aa248c11a87fb0ffa1ffc3ca87990f3a1f943e187d50296023c07c860106521a2c34086850dd21c0c250894f0b161da445ec89511ce2402194c02f005a00ac13088050f4a20941944255927e088408d80ef126609544a3886596161a4c497480b89861a1212ac933127e2444018802f00560014484826110161eac4388255125e12de58484d9011e12dc3e1881191ca219212acb0b128d01860cb82cf160e0eb41da82210236039c030805f1222000c000890904aa20440a58b13124622f44998b15162e1ebc44888d91632023c3e08795101e0a24327873096331804258858a962f00bc016882306530ca448f8b11128d2c5649182cf04422444017802d0006242449f82350ffa1e643e1808f0c02251c588891f0652208c41287af0f4a22444358b170d3a162c2508684917b248c167822101ce0184488802f005a000c00089090b1203e43e887d30faa1e543cc879d101e1f0c3ff8289011e08d432786ed128e2c4448f8329104620943d787a5117a21ac58a8b17961224ba58ac5ad0b4212843384b13832e0b3c12a8221023603bc1158947126624fc58383ad076a2444018802f005a00ac0028909161624bc58a808f0f861e6443284b71626136258ac02f005a2c24589c86b0f4a20941948b0d8e6a247a584c03100562c32408c255059e0184488800312121f943f487950f3a1f043e887fb1022023c1448b09161f2c3c48f4b1187060d82587c735128d2c26110811b006200bc016802b0652208c41287af0f4a22f44358b0901de08ac499893f128e2c2c4978b0d89b2150426d4b0b89861a743424b098006000448480f9046a12c432786ed0ce12c1e030805f000600040a48287160b1fa4581c8d310212c0618583dd06552bfe47e88bc95fb124c3324afb8c8e198a57cc2c9050d2bb62b18aec95ef0a643664af58df61b32579c6490da21ada578c6490da22ab435b8aef91da231e47e88c695db0bac0514aeb8c921af2574c28b079508be07980f1045d2b9e4ee80d514192b9641a88c391ae230a117c22f04622a96552801295c7110c314876c95c3057c2eb4adf8f5222da56ec0ef06992b6e249857e95b32b344484ad78ba62b5629c86c495a71e94412832c95a31e4c0094acf8f4a221c2c04acd8f5e221255cc013041a2ae2565c5e300f92b2622083ce958f1b1c36682c30a5e01f2562c2e703f52b0e0fe81fa95831f0455fc06b0f2a1ed23c7c78f00252af628a86ca9577004c55cc06b0f1e23a43d9482f91fa20ba55bc7bf11d221f255ac5131567188c2e94ab187ea0f22557c41b0ec52ab61f3874e9557130c2ce4aa989722a9e2878484954b023c3c988eb0f812a8e3e0808e95431e9c4794a9f89021b1254ec1050b41) (ReplayFast.packedGroup 6 0x24cc3a84bdd8e9a2f6e499876097b318dc3a88bd791de22a25eac0b1015e04141c7813a97a70c241954bd188ae18da5e7c20b15f52f361058664979715fc57f8884979302d405784c30d3a16b42794bc7838e18da5e2c0d5065d2f0e115867297832404419c8e710652efe4808bbd91ce23025ddc20b06561fec57e4bb9920a2c742bf4bb7820a04ea5dac899115e20da5d9c89311e2236a5d8c22b13352ebe2558493175b162c56c857e92b302d4057809512b201c448b84d1093a13ba3ffc7ff0b012eae39a89c2912303bc2c747af910a03bc3d788910b1d2ea6374872c974f02cc057838d16dd1ece035850110e61eca5d2c2470d112e8e1238684974314642ed4857920e118c3d6c7ad10ad2e7e28c85d8973b1bac3384b9b8bf21d825ccc581104a1d4a5cbc75315432a8445a4b95816602bc1c6827897271bac3394491892219825c8c0ef171f10341a64b8d8da21d3a5c5c6490da612543304ad18dd219fa3c9c8eb0f251e563ca848d15a12b06560808e97131af435c85210a012e1e1e98462970b1ecc035479181aa16023c7c7910f1d2e0e255858a970303545bfc8f7163a16025bec0d506592dee249866116f32c5c2bf4b77811e1be43e388a311a921ce474887296eb1204295849c96e7191c3248a8b0df62a425b8c38516df090413b4b6d8e0e09143404b6b870a0d72594c4cb16512da62648b670cfe16943838705021a028a5b3c025099219fc342870704952d9629a849c96c717cc53c4acb8bca2b2a5b0c8ed11b31ebc46c873096bb0e6c0ec813a969b130433f4b43898616825a0c6990d012cfe2bd84f29677084c59bc23704e92cce25f85a0965f08e41b0486f91ae21ba594c7050cfd2c3e1238360961b128434447ab8836017a233c2cd08cd12de4a38b0f0f5612da584c9330e991eae399894b07ce1eaa499c77f11d924be3d48674923717e447dc4150ec922de2fc805f114b22f42c5483b91ce22523ffcad90b151f2647e88908f532bfc45840018002251a3d2c08f084a1f1446988488a8b150c2a247a387222cda002c8a50007023c3d187c88003039c000800301de248c002836716ba24ac3f28927169a1ebc41d8735123e1ccc185835f1296102c1ee83b8800b000c07780e712461cd448f88fb12560e243f2892706161ffa001c93301ce1e9400285ad125e1cd4595891f11160db41bc87a91246246c45b8b33127e1a34001400586ce2d840028922910f221c47888a892230f441e448fb805e00b459748438dea1d823d2c4b7168600c4016802b038e048c3ec87a5110e161a406c15f079d201e3d6880c8753239c403408d8efe22c2031c3a90ea100161b68b0c800300044a34003806200bc046400180060014077892301ce00042058b3f123e018c59d892a87532a844134063881604fc1bb806307a20ea45a047ab8f562caa412caa111110006073819700060014077892300020d9c5ae892b0fca249c5a687af11b21cd448f83790616246c1b08241127e191c39843ad8c8e19d2000c13f005a00ac09187d90f4a209439a891f00c60f4400083ad129d0006015802d02461cd448f80630fb21e94412802f000224ac1c487e5124e0eac19747e588520d7a3e8c2410d010eb63d3892707560eb23d3c43f07910006015802d02461f5c3d788fb0fb61e9c429800108cd017e2fc87648003017c488800112121d943b186090c060b345984799898619fa002c05f032e00044848843067a03e43e887950fca052400180e7128e001420583a9167e247c031836706bd18d63bf88a680c700bc016802b02460ccc5ad87d8800b251c02f819700022424421833d01f21f443ca87e5029605243e987990f8621d4499800301ce00c40168b0906ce2d744958b610b5224ec2c38885110e1ebc3d2889b11f622a40028b29129d00160318911000a24242f985c30c6a14fc04785030de61da25b0c9131216167c2d0836106be06d42b08b5f85ce028a5aec37716191eae44687510f5623da566cacd11f52c26016802b02461f643d2882516122c325a2cb5b10a1210e5a289228a8b15143b043f390860fca5adc8f110492d66307859e875b00bc01683ac96af1dfc3b14b4580062d141b68b0e916723c445947df915e1f7a194c32912092d5637586788fc723a43f14b45805a00ac5a2812296a706d42284b518b52167a5a7c7650aa21d8a5a2c7d90f4a221c5954b31811e052c3e081cd91d61f92001c19701ce046c00180ef168a24ac49181cd12762cc42058435129e17e43b288fb0f5e2d364428b2a966324ac4918b3b128d073602f8911000218c40e687f10f221f8c0a48b31128d2d2e2c5854f0ec12d263d788fb0ec92d1e1c6835e968b046c017802d128e2cbe399894b0e6a247c59783e706652d0e3c2893a96830f244934b3f87060d7a59ec3d70ea120263d48808963f1cc441188fd11b10d1e30e85130bb5000e001840b01ce251c58f892b068e248c59dc38906bd0d1e08d83470ffd2c7e49980e7038e24ec59d8b1f129d2cee0cb805f000224242078415029203e43f288eb0fa12ce626485a4966f0c1423848ef91e223ba59ac7a511de1d42593c77f1045000e4a380030236065c02f800112122c9c07c87d10f2a1f94598814896670e345964b31805e00b439a891f06160cbc597c82b0f5622345954b2d84820d82595c031005a)) (q (ReplayFast.packedGroup 6 0xdbc4e8494182160d7a49cc07902c1245e02580490d11085e0fb8216921f273c1c78a009217082c58048fd86160dd4478c20b065523ae206836f08c10aee36282bb0d99085e15b821691d3082457d48e78d1e308a013c935004d238e49688e291c3249447048df929a237a46ec93d11b9236e4a488da91af254446b48d39262234a457c921115d228e48c88a291432504450489d923a227244dc9291135226649c88988147245c0514879922a21e2022c033008900ee486803a909b00a442648e5806e318202bc03300ad014e019805280ab00cc02a402b814e00f401540a3921e028a00fc01f0145007600e80a28037006c051402792f2009a471c971004d23864b4802691bf263c01348dd9302009a46dc98b004d235e4c9802691a725d401348af92ca009a451c95d004d22864c28026913b2584013489b92da009a44cc97d004d21e64ab8026813302640134097812e009a025c04b004d01260248026808b0114013403b8076009a426c90b004d026e04d8026808f011c013406b909a01aa009c84d0025023e451808e8f3f228c3cf47b991a61ee23d0c8d30f411e6e469879a90eb234c43c47c791ca1f1a3cbc8e50f2d1fe647287f88fa723943e947cd91ca1f3218dc8eb0635217e4758874901f23ac40747eb91d21faa423c8e9108d205647388148fdb239c3f6485d91e2236a3f7c8f10fdd05d6478817490b723c444e483d91e220f20f9c8fd03e5216647e889a8f8b21643e2484190b221023f0c8590fc1208645788a0903f22bc44c447d91ae11f2159c8d705651cc64718730903b2384398481591ba1cc23fbc8df0e6111f642f847c8fdf216c23e47ed90ba11f218dc81f06351fae40e831a8f8f208418d42b3902a0aca0f9c7f703e505d63f581748f8b1fbc0ba47bd8fda05d2047c7c7011d1ee63e2808e80d71ef403547b78f6e01aa3d0c7b900d5004e3d080128f3f1e7c009479b8f36004a3cbc79700252eee3498bba983f191c60f4b7b8d1a2dea5b4c01f16d12d9e00f8b669883012c6204b558c9e2d5261fc04b187d30ee1d08c58979f0e1c61d44b58d1e2f3a07bc03f01ed0be605582f885ef02ac17b41c9815207220e5c0a90395083e017820e81f300fc07c40f5807e03d2119c041046508d602082348967010c259404f808612d2015c02b009d15c605685708adf02b42b740d9805a0362630c2b718c12f562d88bd4974f1a7c5d34b6580722d92268c04b09a1133602584cc899f012c267449b8072126a02bc04500ad15f605a857c81c700d4071430781660c1a0edc0b103b5077e05881de80a7011402941e18162078202ac04500a92be61528af895db012c576410f808e043a088c0470221092e024824a8227011c08940e5806a039210fc037043d077605881dc849f0124127424d8092093224ec0390939126601c8498893f00e424f421d806e087210cc0370431086e01b821a842f00dc10b4c63806a318a610c52b18412dd601c8b74991f16a42ce4c8d838e0ddc2314c8b831217ac644c07b0811321e028813a990b132c3444c838a261b12640c05109e531fe289856698fb0db456e48cd91ae2332464c0510279209e19587c191ce209a3dac8f111911b6663886f1011e1f0447587b50e9a1b6436b806a98f706bc1e44c798dc61b9403e4c7785220f1a3dfc7bf011d31d628486c498e70aec14e4c7187de1d42637c2d905ae0d2a636c42318d717fc3b247bb80d6228c3dd4c698c06162a633c8ef11251e4e3c9801298cb0a5c1e3489591ce22542c74c63818e05e40714c6183ee087262fc051026531760fc83c698b7128433f4c5980a216e409d4c578dd61d8255bc56f156e023a62ac299078d314e30f876c98a315d42774c4f92021d82563c3cf078e05ec563486191d22182626c24106b9230647388c10ce5312e188841b077131265578763188f103c50d444d848e0d92225c44d013a112a607c8f31156303c3a84c458846310e3058764988313342aa85630e5930fe21e8aec987b06d42274c3b886604041af4c3994760f5c5264b7b8c8e2dea61bc36f186b0c44619c40d0695236e46d873096bf01245af4c31841630be2498c18985b0c2c1848a1898571cc43308adf11bd308e1058c23179d30a64c580a2984f06c42d24c258c8e192454447bf91d21efa611c7fb065530862408518983f19c43d4866097671cc45d9858a91a323a44684c1d811e03d43e288d30fa9306e185832a983315fc58b8664982f1b443a64c158df619fa444c8e71111304e5508662916b239c45a406d93861ccc03647db91ce1f6a604cc091205304620a8c0b86122fdc1b48c0a80db270c3c2806d00e217aa5e6c6470d1e2f32436c8e710d9303e0b88636981b193c3758bc2981723cc419834c9073216441c4c09918619c2603c40b0ec52e8601180c9174130161cd8470980712ac600c58b0ce2230c44b4b0b8d161a945854bff977e1d825fec74d11e6239c44a858a97f708ec3404bf988160d725fbc3e70ea12ec63c289c296172ec4339488d911a2c2c1964bf5881e1d8a5dac0ef06e2224420a8bb506992fce3248662845f0d34117834a8f871f0c0474bf18bde22425f7c6350c6d22b645788ac97db008c0af8ba097d72bbc35c4be5838e22445f2863697d30f443a84be787ba1d425f2c7c9114d2f8e3a8820b17c323e41a4832a97bf) (ReplayFast.packedGroup 6 0xf4c6464b0d84422c326afc04d09b135760d785d89ab707243fac7b90fe9355e12486889aa713dc3624cb384860d72630c83d10a10e1e1c38a8296630c2c19683b9076e03440cd8b30870f0e1c5b18d56870f0e941c38c6113f632cc1bc8a971452106c6ad4cb38bf217f42ff85c1152e28a420d836b155e32cc1e98cfa870f0e1c4fd83791aa62a5c6adccfb1ab30c2c684438793f60e1c6abc7651aa7103c6a94b1384f61b1a1c3c3870ec627045894d5586ea33ea589cb130f8223f46a94b138dd217e42f6830b107e2c4c1ed83b707722a5c4f18a6d04f604fc08285d70bb616943ad85e30906156c36385189627214c41f85fd0bfe17041858d5307a60dd423083b905e6262455181cd0296348c5898d1c9aa72a5c67dc783149d0e1e20785f9070e29bc3c18a44870f103c6aa8cfb070e354a6aac40f0816335c6a9c9e50f0627526a8c6dd11d133361888ccc9a9f103c6a44d4d8eca107420f87510e9a18cc67783df0a4a2b026a5c0d30b0115f6294857c9a930f5c0e384629a8f34942d88a0106222c8a08bc1170b0135164cf801b003e007445746b395461b6c55f447b883a107c1858a79131227042f98be711e623b447b881510b21dfc45685c30b8a1d842a586b308f6050c00187b910f61fd428181c90a3a18e2652ccbd19de18dc3df816f194907c62f981f09a8724cc3b24d4197ce23b43bf8b630ec9254e281887b00d6254c0094d3f8a3a18ca69ec197017e052a69dc6470d1e199269cc01d113934de00e88da9a6b23dc45686369a6702e42c74d31957e33bc5514d2f8dd62a2a696c105027134ae05f858e8d6b064c31b41f19a561d92032c30b11e623b43e0881510e20ee41db81f10d6a0a24032820702960cc606883309a5723fc694c8ef17cd349e5228d258b62336a690c5fd0bfe17046904d23861633b419680d1029534865f388f3111226244e08aa3039a34740a58d1f81ae160268ec0d10b01346e46187f69a330cb4411882b06922c7447c874f11b2195c2c14d17869223e45f34b4b8c122d2a68ac54f0b15229630488a5108533fe5f388f30f82242a583c40b19fd07fe5f388f7115a23b43bf88f30f82222420e841f06160f7460d8ced07b22c1c19681ff01a226244e0848b19df17f4677412381a6048a689c6990f313446326864b0f25343e2fc858e8fe30dd41e9840f0616208c4158b5b10e21dfc58e885107720edc3b1876508c6066c169855102d21efc3f887910395122e3df87c30f2e122c5c24d0d83f20a6a685c82316b61dfc02f876514de17b42d8859f164604145154b23906223fc1a6876501ce2c8a684c3d31689341e529840d1459223644685809a0b04145a14d0395b6297a5a1c5af1685340612384cb19d13306660858e99ff17e466b8a6c84c3029c055826099fb0b3416b825a8917122c2bf4cb3861626244e08cb3104620bc438834d01ee02fc1dc4cb3861633b419680d11312270407b8cfd106103de1a68c6f196603da67ec83d07722cc41db4cfb881e293a677c5450c652c0e52789010f820f64676830b160e241c3d688ff107a103c1e98cef08c20ee41db8c1b065a0bcc0f280d1029626243f387e90f2e2c0c32a828897ab268c4cb8bd5135d2c160a58b05051133e606a8cf78926161a67ac221132533ce65e8cad0c6d195632a8814968b03546468b45065933c614786c699df0f4c0df846299db0c2c1ed8ceb81ae0cb2651c9070f5a23fc41e89010f820c2c20783d307720edc19684610176052c1648ca299d3007c00d804889b7013426d4ce7841619a2598c2d3166133962ae8c2099c715fc2498a0699c321f42b74cdf9082241a0a3c30b119e1e440ff8207110a219442c88d9115217142e186330286051c23d851d15750f6618583d8964b2c9447e4cdd8e6629e258ac8890afd233e06a8b150f2105160a3814508f62c9c324864d0f26004c3f9887b039218e428e853f0a051b7e36f806b119d26e64dc89831581336e082859e99b308a41128aa48adb15b43194cd7820a0d7a1ecc3d919ab081c1954cd3917a1d82668c31106de0d2a667c7cd0fcd333620d834c9997193c375885d199323fc3b04cc78aaa15f2662c41f083a2b02661c79b0f9d0f561888cae856708241ea82f505020aca660c0e706bd32fe46a86f8997b02b4054863a99771a5c33f4cb9947e1ccc51e49b39366007c00d801d113132de185885c996b1e5c3f342b38daa0aca659c7d30f8532c64b48caf90ba23fa656c1c90f421fd2655c0430a8e013c0098866995312542bf4ca7941617bc5044ca58fe20722593c40f11fa2c9c3b24ca3839a2a8a47ec3d311f932866508ca314e6180c5334ca38be617e45324ca1950e29c42f78a7c993f0c441a54c9d8c4e18a400f4c9b8aae15842794c99881a0f5c2304c9785322b1a272c4e509d21cb264ac6d1144d324e17282e903f53246122868898c328a451e89691531316614c8c790d8d311e63c86c4984702842ae86cd05760a6a5c9c6990cfd2c0602580470b41264e3278b9292e3262c4b8498f881e106c50d498b8eca25a4623497d92fa26163688a94930306bc0b0497d92da2a524bccc2512eb1b443304971945e23ec50c496d8c9219824b4c41b0ec9259604e862e92c3026c04b862e92bb1c6c39086c492af06cc0894057815e015a4a6c94d13d60dc44e6494d86f6))) (q (q (ReplayFast.packedGroup 6 0xda418e807500e610546ea88df081238245a78c4503fe088c1a541ff922a24341f3802910622d6c0ff885c8447006400b80151bde24642c481a507422274492822b044624544868de9125a10547048b4f188a023c46a8aa30ec60f9c1848369006a00cc014834d1bfa03c409a87930372118c42986550df138261f3841506120da4480890704a71f0441987ad06560d2c1298e088823180c6a18bf6844f006400b80151bde246470285890b6e06941d0889d124a0c246f4892d06d210441798227069620cc429839f1c130f9c2304e0787ce0e7a702c019002e005446d441386120da420980f3069933ae1f28cea894f1824253858a9c0706e409a4b8786d210345c34e0185ca028c389829c9bff205c17b4dfd924a16241848de9125a0da400c8017002a039c08981ab069a06c42068dfb8792226a0d2c0350066005409c813d034a044a6f7c019002e00546f788da9bf312343cb4df78eca2d3c0024d858f2636126fac0d5065a1f046f9c8f317ed37c637e829c9bdf24941848de9125a0da400c8017002a1ccc46f8ded87ce20ae06a832d10562c743c847af8f22180c3d74deb81aa1ff26f4c787129107662db81d89bcf23cc3a64de58d4a36da6f1c70705c21a023d8c6f10f7d00ae3d880d500553786211834d033e1d926efc6db0e9937761e382e10539376e2f987650b8a102c09f83c88947128c5524dd98c0620dc40f8890873f1ccc46f41d9873e00d401981d89baf11dc2804be997d20f226eac019002e005439988da8d6b17ec35a484581e6163a1f8c7a1108a0fc26e9c15d0bb61b0c1e74dd181aa3622635c41f18d5373e291857e82df373c231816f0b01373e0b985809b9b16bc2cf4dcb85fa0bb26e4c23d08620d8a6e3c2970d8d371620a834a8caf23bc32b874c9b871bec689465790ca217432b857e8cbf197c2c34dc18e0a1a026dbc033006e36da6dfc0e7037204ca6dec67f0d0a1c1c1254dbb80e600d4019813d0272040c0ee4db98c9619343c747fd8416124c3fe4d2d806a00cc6964db7860a09e26dac60d0f2136ce0e38791110e18da6d8c0d71b5f12542468aba9b5b224456c87909b5706e431b4da9806a00cc0e881010265369e2fc89708eab1b741f4875497e708345f94da580f201dc3734da38d4613d26d0c4af09622a926cfc47f09a12b4e56988309b3b0f2415c83ce9b370b3c0f482869b330f9c1ba820b116a1f043318d978e5e0caa6cac43f078d23764db801d003623726c9c5d70bb60624296807c9b23193418688149573081455c4bf984422fe26c7c3ed0dba1d3a6c6c64d061a21726c5c043157e36126c4c3dd1119361e0d5810e9b0b15340d08aa29b0709041c682749b03007400f804683b3076409e4d7f8c0a210a6bec6fb0d0107960f282a705112d5e5ab88ec83ff07fc5514d7b907616426bcc8ed10b2170a420c84111f135de2c1860d963a2072002c0050c1935d6241855b099935ce30d861719d135c656f87f684c3082c1304d6f808600fc2c84d6d80d6220a6acc375149d35562d38aaa9a8f1fc450b89e9141a35646aa8787140a103c6b685ed0bf2282459e88f911de1eb46b589cf1a4a351c1b78a009adb1e1c5028d69881e35a43b24d6b86f6353a6b4c8ff11de2cf212bc46304ae11926b3c3e10ea135964558c0f0ada2e1208bc83b1112045c2c74bd797ae1d3212fc2cd05ae097a6aec3df0e9d35663f88a150efa35563f88a129a8316bc66d4d358ca608943394d27890214ac24c4d178be6282a3f8c06513fe1fc454c8d1706ea3292691cbd70c71345e67f89fe994b1e1c52949ad9a6a2f9a3fac8ad0c711fc60328a9b0efa019454c4331838a18da0a2c647151d01960a2806513ea1e1c1988a4883971fd40e54331936a25fc3f888fc83ff082c1988d1080cb051418581ff07ba01944cc895f17ce23cc47687c110e21dfc4d681f107720edc3b2805f169e1d8c0cd82d30bda27c455181cd1a461e1c4f78ca306d2273469289ea96fb23bc41849ad881e1e1c4f7406583fe0f740a2830b194a07c43c38b7d17ce23cc47688f9106621c43bf87ad07721d9402f8b4f0ec6066c2f68d1700ca02ac4d388eb13592df61ee830b16f9345e01f804112b625dc1a98d2512cd019618588ed10e20edc169808f0f72204c3f4806496fb345c5be4ca587ba0c2c20f841d081e1e1c4c7896f17ce23cc47688f711121f043bf88ad16fa27542c08ca50bda17e46934b7d86f22df24d6c995134234944d64c098dea12a460488429a4323bc5914d0b97ce2f5c3194ca386ee35625b1c139027605fc0ee41ff83fe05143be89fc83ff0514185877d131a27143c38a51081e0f4c1ba8d5913ca2c9c2f985ff0bfa17e45378d0b03fe16c46768a2b19462abc591883d16612c1e34e8798960716b4555447b90b2229a1c3c40f0ec907fe2f685f91a4a29ba0a3cd5d0ba505160a2874b0f1a114c4fd8a8303fe0d9c1bc836b1452051c53c847b03e1051e5418be711ee22b4476877f10e223cc44483dd0616051c4f189891506107c20e8b07194a16020ffca8313f60f7418581ff1a822f9c47688710efe051e1dc83b70ec61d941698d20828b2a0c4fd8a971aaa0e1c4e08989128e27ec48288ad11fe216c48087c1061633b45818b6314f2051c42e85c3028a1712581c38713f62a5c2e087831605358e3248a909ac3) (ReplayFast.packedGroup 6 0xcc0148019002e005401b893d11c500de22980d5063a045401980370032005c00a891d04a2082c1d18791111e0d2470383328ffb1a4c2498b1b0ff9247648e8019002e00540148033071a236a6c1c3e3041a0cca696c5ef0b153356310859e9837133c2d24b1f8d1e12ac2498d5e92a30c2c58f494987a60c2c47349458706236a49ec38911b524d63048842806737a4019492d86163742494c40b0ec9249639484708ffb082c3fe872f15f9227637587629133088413a44358e5609e2051c6030b1d00d60e3811c8067006400a801711b600cc3c2893c806710d400b801500320e7c00b801500321cd4457892d17ee23cc47b8889107622b4019802701461e444514033806a00cc2fc87911a1e18dc6df891880e7039c03947f188322b020ecc6030ec901ce205835e807317bc2c74037913a23cc476883b0efe25243f88039006e07640394039807210d63b9895080e70d9c39a8029006e10d403940a3814600a23f8c017002a00641b389490e6a22bc451837906ee24746f288e2814716c46964073805210a4494893d002e005400c88af01461fc201bc017002a00641b38735115e00a40398035006624b41ba891d124a00da01cc017002a00641b38735115e00a41af80e7020a24d4687893d03b224b41ba891d113222843528038806f00cc01b89318d4a09d2492c35b026604e40d385b703b9227600b80150032252439a88af124a22741ba878711c524964a486a5002e005400c83670e6a22bc6db892d0e662fdc46f49158a261bfc3624039807200cc00c8017002a343c2c8893d094212ac46985b309e122660148033006e1a7c6c140a3805236a40398019002e00542058435085210c44a8816101461d9402f87630be6009c44c8105068e0d844a282410dd62282486c5d30aca1b12427c7130c461db20c9c193032a1d923b7c35b0b49186621f85718e361db22a1c43f0ed9129e173824c89471d3c233c8ef10a1104e1268364859706843d241eb85aa0b2a0f1c1eb03c60caa165c2cb08c1088e18a885c83db15042b841a58c7a150c2b740298032005c00a802911b503de432857e80eb12342bf402980521cd449040299bd224b4492807512a2105401481a501ee241c3d6822281ef24943b789351bd224b403a895101ee246c49e41a5805218643b7893501ee24f403a89510bf237a44968925082a37bc48c8073006a00cc41b8833103e214c2c780e703da04d2014c76f126a03dc49e807512a217e46f4892d124a10546f7891906120da448a890d006a00cc01481a5129216e44988413106220dc419886516b6207c4568853120205bc2c784a70ada0aa43b380e701e62afc0998aa30372119a209c925061203dc6f789191bd224b40d2807512a2186420a836900e600d4019834d01ce04cc0dc81dd0346104c48387ad109d104e6f480f700e6069401a8def123200cc49283090ede24d4496836900ea254420a834d01ce04cc0ee81a3037203c41a58413127a25242dc89310c3217e448a890d0032005c01480150f561d9c44d8c6f0792213c1e888530f8220ec19584a70b16078c25141ed837207b40ee4b878efe246a4abc901123518664ab81a71bde24640198035036218624abcde901ee1dbc6f7891900e600d4019801503ba044c30cc135026606963a48e0480eb1dbc07b8def12320c746f480350066006400b8015034a226c70280750c32110c5c346199bd20c7407b80150032005c0d2889b1c0a01d46f78919006a00cc30c8c1b013a005400c8017034a226c3b78957035636ec3b64c1b9bd20c7407b80150032005c0d2889b1c0a01d43b78def123200d40198b878226186609a8743026501d603a807303ba069c0d186188447249407b8def12320c246f4892d06d201cc01a8033069a039c11181348d0f0f8c66a42a987c60cac1548460891308fc34342a78e061db2111c1b903ba069c0f6c1a3109d06964928de9125a10343b78def12320c241b480350066006400b801503da06944a483a1113a375446f8c0b0446039c7018b8683db006400b8015129207b441888ef1be107b66f789190ede24d46f4892d129216e44988925081a0c241b48019002e005464f834d01e20e7c1e98915121a00a45f388f311da23e444487c1102a21c43d6816f0afe306c0f683b7091e12241538aba9be31ccc5f388de9b7701d400b8df1079d213e6f4892d124a0da400c8017002a118c5c383d11bf51dbe6f789191bd203dc00a8019002e2494184892d06d225242d887331b76237c1d083e717c6227230cc3c90ede1022196c297079d07fe2a6867081ef01d4039831d1bd2375420480f712a2005400c801703fe009c30c8def1232213c1968de9125a249403a8019002e0054205840d11360f1c700876c909f16ac01a803303a6040c09a432d924a37a44968369002a005c00c8dd511be37bc48c81ff004e0cb40738c0a865b0f9c2d58035006604d40dc84631bfa214207bcde9125a005400b80191baa237c1f38def123207fc01385ab124a0c241b48915121a00d401984151c120d3407381350372118c429884f0f821dfc1968763169e378405c80f69c1320c46fec8ef17ed2b2614b86cc91e30bac2284227852e2b220ffce0503fe1dd44a8422387ce214c3e088f083ff089c00c8017002a37bc48c8e050b1216dc0d283a1113a24941848de9125a)) (q (ReplayFast.packedGroup 6 0x26e24a4c37512912ec61bb8dec8d0f0dd434348e98d1e23a25d3c47919552e762b28c22972b193c5ce4b5f8d1e35425a6c7071b8d2d06386868896170e146e44b0785c2343255cc55b1c65272e0fb8ab8938f03246c348a180da007400d801f1141270e036801d0036007c47149bb969a26ba4dbc4c1172524f6064893c935f01b400d801f003a245a4d5c06d16bd26a600e8ce893472a6c6878a6e8fc31f84447499b8bee162a4cbc41b193d25661b48bd2925f10fc1ae48c1820a0e041b048958bfa210a435c3dd0e9d21a620a8d8080db01b44e5877313851df63238e0489b307dc10c44ad8f2e12b433840b585321b1a059c3e7015f3664479874e812b08e41ae40938d3609da048c703168101b603689c280e30c2463e406f97be1d8a036c06d0f0e26a2036c9c300da1a9471c406d933602444d789c3016a02bc038806d135616b43518da309e611fc24e406d9386230404989bb0efa271c323806d012226bc03786e9016a02cc70286cf0e761cb2049c06d067a270c0488bd5135e01bc46086e9160e26ac0268493012613642508cba8127270c44a886a812323044e186e9176226dc05a80b31346265c04889ab0126266c04a8b0b137502565d889b70bf221a2049c0911356270c46086e900da02d405980af174e0e344dd86470d1a12ac3528b950e5a09dc0fe86cf044224bc3314091976226dc4d18997038e17e403688c11386024c048809517c225641c18db31a892f863748bb1136e02d405986a90efa271c39686cf17572f5c31b49599346162403688c113861ba45d580910d4625640118025179304442534bab976226dc2fc869d0cfe12842c58893112b23bc44a49a39182270c37489a313762ec44db80b501662c2e34b877d0e5a19fc4e386cf094226fe2fc8bfc9347270c5d889b70bf2162405a80af012a19ac5d789ab0b721a8c6d18d9f09e5267e2ff895588321d92037c68b00de2eac4e1895513761a3c4cd838d172a38ec10e495593862e9c5e4899b0d2626aa460c8c11385244e3238672918301b419e8bb1136e024c04880950e6a22546a288f311da22243bf8b9b0f222f5244ac093012202543998735138e2fdc6a2474783ea0862036c06d13851d1620a86470d1e08ac7038672816303bc052c895120101b639989a31c5e266c1b78415176226dc229875d016a02cc0498091012a271c713899f0da226fc460872d0d161e343a2806d0d2e1d1c35189bb1356191c1158b0b0dea1bdc05289011c6a246c47d89b3135e17b42e98e330b39029620a8955016202bc052891310662ef46e283510cea0c4c18a80e7094a04ec3cb899701d61f0a585c697161626ea4cfcbb11346271c717899b17c2267c229875d0e6a1e32713c9c71386268c717899b0d9e389c5f0c36f04160c241f38be11559230637486fb0ec626ec48086470d1e08ac4604e2f934602d40598e310dd2270c352872d0efa1b3c4e38e2f1c4d38f65848e349c5f105471788f3155938ee05980af04f207d413b4e39816602bc03787350e7e38de13c827703ea087271ac5f311f538ce24184ce9c63270c4d184150ec6268c20a89010d4a268c7138e2f90661f0405980af06d20c246c0822104e609dc0fe83a1178a265a4abc83b12ad38b63b28e2b833a163a6f2c3eb0ea1123e247857e963f170c3a684f70d9e1b12434cb1f095637944344e2983f20f3a713c735133d3896076860b0b1d388e1c28c4c9a2b154468a4b4b8f921dfc5a54e2181aa387e5bf8bf69c3b0f5c3a74e1b87d2118270cc41515b9385e28a85d29c2b06f431b426b86ca09ac1af4c8d88163232709c15f0799384636886629adb35b42b74e0f90fe15ba706c46708c5382e0e38bee9c13057c2ec4b0b9616381e5df87629c0b124c701c6611c032b7c47a874c9bf721744188adc98b7316c2c54df189e6367c27a4c61885231840bc8ab098c301dc214837d06760d741e383c903f205dc10c826308e1129e1b084a706bd23ae206831111d631841db4def85321b2a6f4c3fd07fe01f2562c6bf05822b145634de58f92162a6eac8211209374629c818900f9344642d85c30b8a1d942a58199017605ac16c87b90f862a8c3f487971a22052418b885c9b2f22d43e08d970cc9371e34d8847847e1a02248c6db092110961ee83ed084a211c5c24dbf8ada18cc31b856b02e22b02470c9a3003a006c00f88e09b771a6c1254db78cb2365a6d4c0d70662364e443858090eb140c43a87e89147265c00e801f0036228a6c0c30906d20d2a23ac4750b15005600a8d929ae700546b94d01802a360267ec0151a0133a600a8ce898b3005462c4c97802a325a04cc0150131258600a8960988f00546234097802a025a023c015008d026e00a809a809300540244b01802a2c02025c0150095245e00a8916958f00545634c79802a31e2565c015159501f600a807c9637180c3b04afb8a56145a55dc17b02c12ae615b829a923317e431942ad892a123455c40378c8e246401b8945055900de57d88e9006d0ab666c8aa304b60ab455f4945845233f43394919841200de1008aba80670814186832e80530e141b1401981aa1ff200bc10d06bd00560148019002e0054019803712320e3c46d49218e22371a26dc87f03db013426d81ed09b100de00c8017002a00cc0148037128a248249ec1ab0221247634d87d0806f) (ReplayFast.packedGroup 6 0x12fc25d83d5115e1c0436686c70dc6145c63c82c70ee6285c3238733142a267448f89631cda175c2f0874d141a23cc47688f711121dfc4568c6b19de2a8c73883171b4139c6702857f06321e52736c06d0e6a338c1a28a110ee616b438086c718f21b342ce84bf09761b8c28b8e6d139e1b94163859f0e66285450b899d12c604fc06489c71602090c0fd821f04a20e343c3835d140a1e142058e1d07ae392450688ed11f217fc2fe81c710e21eb404783bb08ca206c15282f69cdb1cd473685d718c605dc7358e6f8f0a351a736c5e10306061c6a38e6b87422322457cce30b3e1cd41a28a111cd6351414b8295140622bc0858a0106223682735cce30b3e1cd41a28a110c8e1ccc50a810d0212280458082991c75368639a86470e66381450a43d599c616b42ce84bb097e167c39a834514221dcc50b86470d9e368436286cb0dd21c046a2810d02122804580829914060f545574da18d9e338c2d6859d097612fc39a86a3068a28443b98e6d0d8e1cfc4728e6b0f0e1e145068da11a8a0a5c17082db140609c46a34da18e6a1ccc50a8a0519c6167c1a28a11021a04245808299140636842338b3c9cdb338c2d6859d097e167c0738735068a28443b98a170dd21c043618d45020604340d581b1139e28041e78a0308360c44557890110660d341b88787140939ae67185ad0b3a12ec25f859f0e6a0d14508810301fe351414a8b009ccb21745914bcb9cca1b3c39e8bca8afb154c2be4e6991fe2aba5e5c735140e283c3468493068a284467186470b3a128455c86c50dd22f2a732c735141e281c34684930c8e1ccc7018a1486a7106c18883529c9703ec04b4ce38f0e1cd467185650e6628541a28a110e0235140d781b50bda28147328a010dfa392c50b4e678e9a24cc47d4e658e6a281419e8ce30aca1ba42f68735068a284438086fd0f0a351450b8a0d036606d41af87611c16243a717c2b5060d338e39a8345142238bc36786c50aba39946a281af03661ccc50a8ce30ee6285c2f6873f0f0e0d7c5028a011c9723ec47f88ef0ea22cf41e88e4a9ccb1cd41a28a111c5e1b3c36388e50ee60b8416d829714061e146a386a50e7e09c2717c7351c5e3982731c23d16d538be39a8733142a1d34476877f11ee22b447988891c5d397606181489c5f1cd43b98a170bda1d843b282d9133a258c3198cef0c6e15fc291819309262ada68bc1170c6d338e0da8735068a284436286c70aba0b8c6a243458ee60d12577c5ad15710d1639a8733142a1b443568a17068a28243c28a0d0bf22f6c4df86e9094238ba1a2c7351cc2338c72e85ad0b3e1cd41a2859d097e35140d58a171556283c3758733142a2f6c5778d169cc31e145064e5f97ea24cc70e4aef8bb613dc5798aef182d397639a8a0709261ccc50a86d11cb31d34718cb1511e5372e11d8274868b1cd43998a150da219243a688f3116a0d1450384930efa19845078693169a27a21a2c3450e6a1ccc50a86d1142e1e14506874d11da1dfc47b8e31141e1bac6e58b9b0b5a2822718cd131c622e4a6e5c735142e0d143998a150da21e14506874d11da1dfc47a88cd11e62ef404e8ce30dd622745798b9b17b6102c27b8a090be616742cf8a0b0976174c2ed817d019217ac6e4804b00f6372a1a2c7350e6628543688a170f0a28343a688ed0efe23d446688f3177a0b1c6718649133a258c37487070d722e6c5078a090efa22745ed8a07034217f42d687c30b3a0ed42508b9516aa1a3c0f48233068a381271fc4931c7d338e39a8a170e6a39743758a0f1cb21a5c33f8733142a1b443c28a0d0e9a23cc47b88891c62344c6714e5d8bda1cd43998bdb1429396e12486809cb317b439a8733142a1ba45ed4e5790ba23fc3b44bdb97b6305a726c1b50d0219fc722c561135538be39a8e2f1976283a717ca110dd638ba6e5c2930e6a1ccc3b683c7142e10246e581fb1c8a088411b8a0f1c9a264a6e5c1f51b96087a562c06d02be055c0ae85130a1a14546a2807d115e0a5456286c705d6324c72ac2bf078d394e477874c9ca312ac3758c1e958b01b428a850d02ae057c03e8ac50131393e27b86cc9c9b1a3c4f44e4b8792280a724ce1d12660e1a723c6eb0e892dde3bf88590eca1d842e182d90a962dda722c24503f525d632489749c872364442857e9c83124c2558e3f8d1a307a71dca031c730c447024e3394060c445004e318e6a282440f84a10b1617e4717c773142d389e29685189c3317bc3194b8f86d22e3a702cb610e9937b610589ec9bd70da41ba89ea9b93176c2e9817d02c1371e03b85ea9b4f03240b04da1940a28044e78a031b3f0dc42068d489a0301b400d8d009b33283c3c889de9b0f2dd42ed85d302fa14d42f54bb3847a0d7201ac0d506ee00d2563c1dd03be05fc0288138907301b414b8ac68e630614204422f97661cc425884af107208ba56ec4bf0b392b4e5698adc97972f2c3384d5b97c2162a46fc06d003a007c00d88de9aa31344686c4f109e614c424e4ce985be09da66cc1b115d932ae0288278993f014413b4c7d85d226a2611c10d0b3d26a603689a887df0f9c1f7477d8d1a1df25fec3791bd52fce2298da692f30dc470c45e98d5a25e22f3c6d517e510962f380790bd10fbe1f78424855b00bc1564be180863682032c75d00c92f560208cd897a702a46ad49b9927e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c345840b0ed63c0278dca6315362a3c4c2877c9e3325f454d4f178936127c011893889cf139c298849e9e2b137423f849a9e1f22d43304f09942e28b44ff8a8f14a62614184836b07ce239a77cc29303f52b0e7848ef9004a121c5ba849b0ba61a6435181b5003a110414989ab081637bc5618f0e9e27351c51e4f1185d60b8c3634f09804a12745ba80791e113c3e61285ed0d161994786c8b10efe1d9454c4f099e123c2e0da81ad0ba93c2601081610bb105e60bc81609e0f04e409d817f01c53c1632786729df33be404f8021004a127403c81611e072dd42ec4975952225d454b4f0195323bfe5488a8b152e227404685e89df7309477d8d2f9a5e2a4277cc0251df23bf6351849a9df30094243868b093a2dd424d807b0d321a9c77c4efb8ec6240445a86649df337bc20585d90ba60f142f686231df607ec10f873715323be454b4efb8816088454c8a8b1cfa1bac5484ef98eca240477bc8b51deb17a45484ef3931a271454689fd145628540cec30903393bc654d8a6f0bf22a12777ca7f0bf229a2776ca6d0bf22a0a201c40300f93bae0ab818507993ba603e850d188d3b9e36386e318f23b966b68e6084bb082c1ba825c87230e4419d4ee384521bbc33948d7803a235a049c305012503de24980f69dc31bfc3808d009b97084c6e54edf8e1a1db276ec2150675212e42584269d4b130c7524edb85ce092a15cc1af079e0aac15c829c9db30d6c3444ed787ba21ac76ac84107713b4e385876c9da308f41b14ecf85fa09ba764cec10c523b22405c24110153b3628a86c49d9713240254ec99d82189c00d4c3f899630fc21d843d135d3b1e63e86849d77132c21984311d753b1626486889d8710a41e44e2384820e1434d84551c45235e00d801f11ad048e0e081229d83042c2d24ebf886626ac1be84311d7b34041b04ebb803a3aca75cc7050e0e340275bc7f90f6d39e628a8e789d6b0dfc6264eb38992132c00d804a9d63007c00d801d004d3abe1bf8b2c9d5b092467e85a49d570f5c6a48b3510a13aa61bf8bb29d4f1a0412489ba9d4b1a843414ea38e023a8617f872c8f631bcc3d84e9f97a2017a202c407080a01f274ec5d70ba6055c286807c9d370e3c1c6805298ef100463b490b8ff6242a5ffc6eb17fe264a14ac29500393a661fc83f700f93a5e201840100f93a5627c8ac097d719245c686d117d53a4e3018c029d2320f46254dd18dfe1c0400d406d80da374200ac06d002935ce0368d7299fb01b467e4c5980da316264bc06d192d311e0368c46803b01b400e401b80da006a00fc06d003d30fe0368c3e98f301b463c4b6980da2da2565c06d1595014e036805280ab01b402a4aed80da2bb203ec06d00f93a3e15883f09d1b1ccc3c38a509d1701b41e383c90522055c03e4e898d321c1426086829d0f01b44d4801b003e007402586829d0b1c0c048867f098226aa5dbc38b176d38463248e109d070afc10e4e818716335a69bc06d003e34da614c06d0c4618946144c9d80da32743148627003537a6368877c993b01b43148627003a327446d4d6d80da37a269cc4671c39336631983311ad931ee2ce85a50b5e043a4a2c06d003e34e222ac06d06c21a1466c868087e7157c1a4c5db0c02174c197c17d1b4d0aae0da8c7a833b0dac115868f0c8e082c33288b111762bfc41788070692244c33a834b069e251412d832b065e153c0ce82ab08aa05cc3df83f29cff008c010849d00f6087273ec7671cf72efc4894e798d961b14172829a913701b400e801b003e226a73bc22b0d2219d273ac55b0906145a739c0250a220a72738c5e102a2175a737c69f0d01202e350880a9cdb1c643b64da78356369a730c157079938ee35384f29b431a9c64d4b33820a2cca671c6eb1421327e3538c9e9987330c06c43d580a213ba1a2ca1306531cd41ea8697068a284437d8681182a338c3b98a1706521cf43c28a0d0bf2282459484c90b3e368436786c705c207e46a28dcf8212025a6d0c735068a28441ea86fb06521dcc50b8785141a17e45048d13140e124c3998e5914292b163a688af892638c2412c1b101950ca639e806d115e1cd44128a09068a28441ea86fb1a26281c2498697182a1324250868119c61dcc50b859f0206043408481b1139e28045808c970476280c4f489690d26013419448af87aa1cd434b882514122ca41a28a110df61a043b989ab1a8a2d3441c8e6f1405209639a834514221dcc50b8733142a0f5434b8c150942162c41d89010eca102c3b0889311de219437d899d123e258c562865687ab1cd43998a150ee6285c4ce891f12c6283c1ea8a09115e17e45d78bcb00be2e6c49a86f71b4222a448c86b50006220c2b786db1b9e20943a64da18e6a0f54504834514221dcc50b88af0e66285448f899d141e2f2c5cd86e900be102c2fc864712c62194477885d158b15fc2c0874d0ea2123468886cf07a20e9c50586c514062b141e44bcb8bf22ebc48088ff120a222441d88ef115a15fc2c0858b0e9a1d4448c849502e612c436e8d6c915f1cd473043d58e6a338c50786470e6628545e585ad0b3e167425f84bb07aa22bc6d08d45021a06ac0d88a01079e38ea6d0c06d0b5a1cd4671859d097e12ec1ea88af068a284438086c70d9a1b9437185171b42280c5628015079936860368735068a28442d68ce30b3a) (ReplayFast.packedGroup 6 0x1de47bf8e090d162a642e9861111b6007477c8243149e3bfc20a8a289f0337bc46d4f7f82ba18542ea4ef99df20072797ca29149e10547974f7d8dfa3ba24b2c0a112c93dee124835c85433bf41504f79967a24cc5fa4c37845630da792c7511e4a280c5fb8a2e9ecf3c947b38a029eef04046804f7581de333268dc64f1a353dce4d48d0106c53dc606480469a0f341c5204f6f9472103c5254f6d882a28ba7a2ceed15313c8e7918bf51e8a28da486c513121900a6023804900513dae4e1889b070e235a610c5d70bb2188c6104f698c4a05e42b84f6787ce28ba7b2c24306c93d8e65e89b49d6f3adc1074f61862228a2648c9af1922245a5dac31117690316062804685cb1b1417286ca9ebf056c04b4c39822230e2435caa110d5044611e835d06ca0e2c0884f5d8e3208fc3444f578eda174c2af8c209c671a9c24d4dd1945e105450c42a196ca3d5c1508e330e02374437f801d11b538ce71982a099bf337c1db43bd87ba0ef27acc2950d8d3d5e5ba81469e97051c2868bc90bae18543c64bc982a2056c5e4807c9e47294c5228b9b149138ce5ba86c4979333c404b44e994de2a345c18a6089bb30b4719449994d62a047a5805e88270d7c1ae804704863402150c2a10f020a845b28f23093613a424e8b750bb201e434c8bc9184a1a9c26e85ed02f2104c54c84990e6e284c4a38989138228f44fd8a29151629b4616836b083608ba24ccda70b41104e5b28b750bb2127403c8981004206bc6d385a10c5e028420943af8e6e351a150cbc90d163d5c1508699184a17b42438a99147a2a4454b8a8b1dea1b4437588b10efe231c3b486b9075e30aa150cbc91eae3d645b28179090e126403c807b054217b43458e479532307e51e8a91152e28a43688969011a25b2150c60f0c22308430a84870d163d7435585d91302369c723802116160bfc11e82a105da1ba47a78c1e9ebb17646d38e471eb709241b24f599eae2f240bc868b093613a426e86990d4e3d642438f289eb32d9424e8b750bb201e44c08da7035e00842d0862f014209343c6836306fa3c4a794cf2915313c6654a8a9b1e322a8460b4f5796ca3c8a7aac05f113a2a027a9ca3f081e29427a7ca3d149e103c7804f4b9476103c5264f29947a28a420d8f009e3f082c50a4bc98ee21dec5e44e47803605825e4cac30d162a5c2438bc8987326a4680836497932a4436885e915be0f0451e4ac38d32126a273c751182e30e20bcc4e702f22a7e29a87578d46127a273cf4b09021d5c0bc8a9f1596139c275c2910d95139e54f875702f217942ef8535093e1a9c34c84eb09d2139c7a5847f09022b0c3c18f531c8e3d3c2288025004610f40ee873701c63ca41d18bc89c8f10ec54c8a9113f62a2c5148e47149d2a7e0bc8535093e1a643ab8f4b090211fc2738f530816121c3458a9f0bb60f1455e8f00953f1d5c7a5848108fe139c7a981b51e3e3c4454f86ff003d3c7e2058f1e9ea71104221801f0c461c242b34f5194d617e45404ac3836a2b0a7a7cf4f08a206c40da85a29e9f10f42ce861d1e9b00744b0407194de2854515807113c93d2e5b281789e930f142ed4f47836234025cec02512722e740da801e9e8b2e6c5194f43947a2f9c50949398046145449c4f419a8e290279fca87142e294c6d989e69e7b178403e4f39947a2a445458a130afe193c185860c9e1723b43bf876315311d5e3ab81791e16172c79c81b516ca00945ce801e9e7706c40d680cb012d3c961ee83d714092b0e04f81ad1842176a3abc1790eae05e429a849f16ca2dd42058ac31e4a3c2e0bc8b6516ea008c49cc9390bb52b0e01189390ed6176a49cc17d035a05820bcc93902f22dd436583c50bb124e6561817916ea3c2c79c8939173a174a49ccb7512713ce617586c49e2b2b8478a85d29e6f006c2ae8e089daf0c2c76b4f358b4a16742d889c69e6728f4509830b07713cc665189e49e5f2a645488a5f14da2a2c44e84ab177e2e52796c30b07a60ee2794c13506ae04f2790c0a108913c56610848101353c0e6f68a0299c7338c5074e5195222a5c52f8a6d15161b447284c1f953629c45318985151e12ac60f49618c3a007c00d8b008b7713140254111819204421e0c8f51c3a293a10dca930dd62a320bcc73b02f22dd479085d30ed617b439b8f031e162b0c3c1871b0e521e042288961003e176430e83c50782055c63181dd068a16ec24b86a700fa086c16245bb9e2a1a2c2dd8f291e57309454c8a8b1522297c53686eb18053ca634d868900ae0d6c09a8a5f13f6278c6ac801892c32dd424d84e90bb2057c58089609e433c0c39d8f2108163c7c7914f27803634da791cb750ba53c865ba8f0b1566007c00d849b0d4634da781c17916ea3c5420582eb05ce110421d85d31e061cdc39983450d1217b454c8a9114522a2c1848cca9e1b28a41b48a4e9e07121c4bac5ed0d161cec786897482f32dd478581791e063c843c1844e9e432dd47858f209e072dd4785840b1e463c0c78b85d31e4b1a8c78f4f2396ea3c8655989398bb2007c00d893909393c7e2f68a990eca23fc78ec8ef1522305c54b417982f21e0c0bc8733013a2dd456185d902f2174c3b5844b1e2e13a40508f15018e1a9c3c0862f0b420d5c6d3807702f6086419d8f1282f32dd42ec8f1d0ba5031e06381789e3b027478b84870d32)) (q (ReplayFast.packedGroup 6 0x2d24777889d1ea1349e78881b51e4d33d65848762893f057c24f8ae099cb12ec2424c9382be2b846ce83c90bb62ba40c4852d0bd500566ce80150791313e554809a98431d446338b82983f2ba474e4c1b9e2231925e6c4210f7d2ba62ee8f3c9587245455d897502ba176c55c859d0b4a040c2df4abb9e22260254fcab90b492606380883892eb007c6808c1a902f1bdc3df42f98f7e205c17c45358a1e007a262c07b1b8d127e2ed852d1ada0f241e682e305390a360af8ab08517176c0af828d0516012c262817887f72a2c5ca8a9082f3007c0ae85da811b023429a81790d32127a0bcc3fb011a14d40bc849f090e1a9c39b8974833b26244e08a8b033a27ea4bacb790eaf2a2c4fd8bcd142505e604685350eae05e46c3877902f2361c5ba848712ea25743458f190f163d3a4bac08d0a6a2dd40bc8d870bc201f427584870d16349c54b4925949e0f9c509490d931e341a485ce311679231e5088bf714991ece1498f411e4a24cc79147598096011c2d1417982f20fee54f808c878310045744179811a0fec56583c10b9a14d40bc8487093e1a646ce87371e7106760ce8a288e531bac5ed43fb811a14d41e084870d162a5c24f8b790d323bd21e0c08d0b962572172cc251e1d0a8630e8621003d0a4e6a38a3e811b1cec04641f78ec21bac1504111918633d2046c1f70902174c0fb8481011a04442ec81470e6e3c5c3b887810d4e3c4a088c11103ee1204149808d0ef6121c3458a3d152e2a4436883c115be25b2088c48702f207dc0468481028e0a4c2ec8023157626040bb811108fe1a2c1728a990f1a17b4308801f0e0e355c60f42e5890e1a2c7a78a4115363d5c1eb8a52822317b4345878b124a044434c86a71e260df47944111924a0d9c34581110d362a6451e8a97152227ec60f86d106fa25b44858a1282231a2c355830508e20e14723408d85ca1dc40fb811100f61204172829308fe00940bc808d0eb21c6c6ee86888223127c34c808d83ee12042ec82e50e6e0a4c0a385ed08e605e43458c25011a146c24b86ab04a21ca41fd8f2b003e0b1c0888947131227045488a991516297c5098a4f15061bac5ff8761120223fc48288b5115a2bf42f38331040a1edc1da8797044608ca088c60f02223cbc54c472983ee023424b851b09020a4c1728c250e6e17b423981790d1617043c18781078e09ec4a389c115222a645458a5f1426293c54186eb18121d8448088ff120a22d43da88ad0bce1af419887b285f728445268a81006a2782046c1f709020b9439b82930bda121c24f86a715322a4454589fb14261bac1058761011a34ea172c1f7090217640ab829305ca051c311801f08fe05e4243870b05f61a2417083c707a22a4454b8e3117190bee243868b184a30640fe82fb092e174654b8a9107872a2c6f48a5e85f701f414582fb058a35b439c42e583ee120414981470bb205e4243871b0e520b942e883c30e720fd43c68a990c22007c17682490a5625d22e8c2e50d321c6c23f802502f20f1c24f807b053a0b84344452b9452105452742e5890e1a2c77f82e487f308f417642e582f22a641e3827b184a121c3458a9715222a2c2f486d10dd622c446386b88543293447d8a268527051c48682e5003d07de77e81f684872b8446d41f7984205e415081f704860a4c6f785d11ed10a4e561852b1d2e0fe414988da87f32b0c2e883cf05220a5c361807d07f2236c7a58f36984307dc150817918aa07dc15081791f1614ac7454ac38bb20f0c36542938c4a057c1138f36848707dc1508e9d0522175c0ae85d30a2605e41e38ae1057e236c64b8c930039085e37e876c83ef38cc14982a1184233940a385ed1586090c78a81f702f2121c3458c4f093a0f1c62e851b15321e0c3c082171df214f430e8947131227045098a9113f6293c5458f8517fe082c11483e507c61fc477d4c4f8bda121c1e883fb1532284c54889fb189e2a2a149c2a1184233940a38ac304863c540bc84870d163bdc3538f89078e0a4c00e861d1ca22a627c4cac3090e1a2c77f4f57952a3e1c54d4ef783ee2b0c61284870d16306478f8d279dee23cc60b8a9098432b0c12182a11e2a07dc0bc85d31f1213dc14683c708020fdc54c8a1315222a5c5278a8b0dd62bc2121cf15054205e4610815d04861a9c6938ab3003a1c2c149823705fe0bb2121c2a11e2a2b0c0fb81790d163d5c3b88c2102ae0e942438c290e160a4c1e383d10ef6102417d82ed04863bcc7c38a909eaf05e47ab4f1585423c546728f8b9c12236a795c5ed0c3a3caa7c4c5d30bae14ac0ab807c848b3be4122801c9f0b2a644fd8a1315162a447a28c4f841635643758d97189d3c7e78f89fc9eff292c20a8a249ed30a641e7449b8da229320fbcb6509361a8c24d869905421cdc0bc8b751c12121c34581f711b637bc7b48f850ba6051c30e8f7e9f0f17a45508b8c9f0b1cdc2438e0911b637bc6128a99183200bc54589c1152e29b45488a831f071bac5e58b9a9f0300741218ef89ed305e41508b750d16121c39b8e0911b637bc5598f691eff007414983c71dff0f445488a971dee23cc5c641f7893a01ec1508737093605e45ba8e09090e1a2c35387791f023bfc61281fd043207dc1e383d1153219944588adf0efe23d42e985ed0ec22a443758b8d15193bfe24382a116ea1cdc7048f810f16) (ReplayFast.packedGroup 6 0x292a412c50d1bdd1f5e286818700f91d5e64988250035179e28a8915157605e22bcc1570bb50fee772807c8487067460f42298af23c520cec3fd06060a4410a82c4823b1c84545819d15221bac08e89fb0d561a2c1218bff0ec208a44808905116a2ef445683fb0f062e2c4e08989128e134c527878115061cdc50985e70a770cc43198abf0a82100e43f8d36848704743c185ed1516067454886eb023a191c4fd89c11312251c355868b149e1d1451487371426082c6ac878115063d1427180e7020a278c06a80350fb21f743eb88b316b6230c3bf8757178a00cc1fd8ee3113a12341878d84833b04743c186ab023a090c4fd8a4f033a28f4593873714250c6e5e389e2833b1aac08e8243011a14ec3a584d3074a1cdc509831b10d62a0c0ce8403036a10ec48a8f2690d718543088bc286370474355808d0a761cdc50983a504861d2c2698781150606746038402833b27ec5278a8b1382251c514852b033a08ac18487451b02125437a8831106e2d6c456868719b1090e3c185ed0f023d140468ce504860ebc51e42439e2610041488e1311b631546788c07079a0574478411d952e090c08e82cb95161ca4548411d952e2a4436889fb15161aac345811d149e0b2c51e831b142621ac25a431b95162a4418d8a2906fa3be445f88ff13262fe444e42cb951627ec548831b0c8e0e9477c8a91151627044c488bf11fe0fec771889d0a9a0b2a18dcc0d1df222fa08eca9715221b4454586eb1cbe28f408e84b515422ab208eca8b15221bac3a28a29152e3b842f686471382251c34585c1074a0c6c5368e011df2138c54187d9117e23fc07381051e960fec771889d13c6362c0e3837b01a6047218dca8b15221bac3a28a971dc2191c4e08989128e1824305831b082e2a8c4078e33050e34d40f78d1a9c671b4435c8beb11960fac45a8f2e86372a2c54886eb0c8e27044c48f01113a125448088ff177a20543da89931dc634d418d8aa29c032a442d38ef90b3a22fc25083fa98ff325c76688da980f10f421d8f270a261bfc7a486c897872aec79347ed82be324c1a383cf0c420a5c00d424384861ce2256c4170fe1090e54b808d1516191c4fd89c11312251c35584d30d16090c3c58a831e961fb451e8d6b18fe2f0c2568a6d1796017c421876105b23d3a256cd6b0c8e3d2c4e08989128e134c67286210c3a3c9c3808f5911b602dc603890111fe24145de88ef115a359c03587b71106380437a8d350959301e3b28969081628a41be894097872a0c6b589c1128e134c5e18a6d1796210c7a84bc39ad6191c7a584d3180e3ce471986f5108624045de8bc3122628a41108efa9c6735ac3238f4b1382251c7a888ff120a23bc4568d6700d6220c7194f518c8e2a0c7a589c11312251c3b087650dee3d3e79e88f311ee31de45a88ad18ed3ce64e0894708161d9448088ff120a2ef447788ad1ace01ac4418e330dea2f0c75f8a289c672a0c700c56f0c6531fe54589fb152e1aac32382430f162a0c6b587ed147a1a2c7a589c11312251c26985ed1e8a17e42fe85ff1c0231fc03c850d0bb6369c2714e018bfa27044c4894708161d7c79e841b11e628a45de837d1c66244a63fc64718fe1bdc7038f2898ff2a8c3e1881118fd35ae5af86dd1c0131fe40786ad157e059c6b383e10bd623cc47685d7177a21c409f8eff05120eea3f6c3f518fe3c6455883c70a1a1fb40ae8297122a007a63fc915085610b47934c078dfe15d425f8c7e84872a5c4fd8a4f0486301c6b48a3c980f301c3c64d37954615bc0df8638980f15ec79c8f191a6e18446934243952e02342f682430a1a15dc79c8f4519ca176c09f87ed147a103c1eb8b3d1ef223b437488710d9209ec1dd47ed9bde057c46d42438bda2a5c770808d0c8e27044c489470d161fb45418f450bfa17fc6728f4b1e9e090c51e8b3d11e623e441987ad186e35ac5148d4113c5090e78c8243180d3d3e770890111fe2ef44778f291e55090e4e08989128e1ba437b8aa3157e059c03e85eb19e2090a7a5c6db1c023bf23f6c5ed1a6e1fb2770cb5f15421d523f6ca3d07ae17b43568647138226244a3868b0b821d447bc88f311da154437b88b510663bf461b8a291dc229b43058aa311b2217c18c83170a0a1e4c5f0848d0fd934de6b68f4b15c2385c2e988db0a260a6455d83cd02ba34da7a5cae905222af470983cd11b6173c6f74ce58a2a33924a2c01b128914ee370850d0aee178c29d4c778c6e18cc0c987bf10fa15bc24a85250cc1100e7458c7708053cf66b38cc49e731b8c0468f149e5f3bf455f4ee18b4e2d640868ee10e423cba79bc56f0c793cbe2ce859f097e12ec0858f590eb13cae2fe85ff1546379455f4f2984521bdc4894f199ada3a2a78bc29100f93c56371850d0bba14ea789cacb1d393c3e286853a9c370bd470d44d9856e13623f8cde50fe13bfe0088225096619d277ec4950db6198277dc37d06b90c6e42f880f0635366e1f2846283b7068c0bb81da86370c6c00785010d6e1af436a8d9a9df323bc60b4ef782163bd625d804a9ca33afc1af4903919a240a723c0fd008d138e2d284e30b3d067e0aa85d68243067c090419587ba0c2c1db4121832a0482719c22106b937760e08ac08a5714ac54c4c6798ce2fda6e3cf3715c134ee21e843b00392b961158c0d06122b946e24b498efe))) (q (q (ReplayFast.packedGroup 6 0x118c164818f1609158e500879113a10fce2b183f295d303245d085db0a5a175a56ac51305752b0e0d381b1027518662868ad48ae30c04238441f95862a2a12bc4431926025a0c8c52d0bb502360468771011a095c20f8c29085e2a44163861f0c2617b454b8a8b1df222a444986d1150629b432389c1128e1a2c60b8baf0b1e162c31b8e0511e6297c0608191116a1a9c5f08e11040227ea217cabb18f2055c113441f84ae0234217808d0ae2023412b844108863c9c29e840b149e18645148a971516191c4e08989128e1a2c39087791506245454886d1182e1df447988f711f2297c45a8889075220cc5de88ad0f5a1a9c77e8e110bd227ec104848d06de08ac7718351069603040b7841e84af02343b8808d0ef6095a38dcc791229095e046877904ad13ae40a88f31679095e545808d0d162a5c3238a3d149e0f5c541875111e622d477e88f7115a2ef441d888911da26244a3871b04ae314c536857f0b02124c24688d9076602f418b879310fe15bc2b885ed0c65095e38d87210d162a5c3238a3d149e0f5c541875111e622d477e88f90f5a23dc4568bbd106627044c48947081622bc52f86a713f630dc5af8a29088e1114793853d19062a447718e1109d6071412b48af915e1d42561cc37145123a61eb88ef107a38741db86cf162510be217857091bb1b54474486194de291459e8a3290af03fc023482594922cf451b47fb81a20ab23f8c85711391fbe17081f9049d179e65b8cc88bbf057c04d45cf8b6a0e5407081d71191173611b8ece811b023454c45cb8dc62092275cb85157e1efc43f81bf1e6d107e3238b85157e00dc430878f10fe34dc2fd8efe88030a441e643c1996e23fa145c6650ff62562144ce6102ae084617183c882e30c2c46c411d803e2372046c08d15222a2c08e86a714be124c0b885ed051105c608e86a702e2023452f849315222a2c1e0821105132ee462b421194be08445488a8b1e8a174c55c828b08160a247408bfe87831e040b842119522297c5458acb0bbe0a2c205828d083e28f410885cd0c3a18841e08f26851b3bb45d78a6c8517124c5dc889c8423178c74b8acb0bbe102c10882898f0614aa108ce811b3a0f1c2df85cf05161672046c17105122a2c3238211011a28f414689010e6e284c1858814851b13ac046c6e1011a100414687271e1d0a363708e971d1624546934211823a1a9c52f8a8b051205c41088a3d051a13ac47f883d0bae04fc39b8a130f06293c2078f2c89d728f41c38cfa851b124c56585e5175e29b45dc8387051a293a108c2111e25100656585cb09d50a260b882890f023bb2144ca8b02e217b4370811d0d4e0a2470b85d70ba6143455c871b1792301c46d80c90b490a263538a5f0bda124c5658211147a0a24200841f881e33ea200cbb90ec50a262f68acb0d4e297c2ef8a830bfe17f41518647092627044c482510ebe1bdc3dc808f0fd2204c40d82f70f06293c1448b15107d0a261088a3d05461ab42e0873714260c2c1e9885d076e2144144800d07a63cb423281c50295084618186e10bce100410843f7827e3cb2014c385012a25040144391946e0c2c50642cb94aa17e452c419f815a02a431e4171833e05c41658a96851b1b943b0876512d21ba42058a2919e20e144a088db0a2a311a114ca03070e28120b8c6ad033e0474353868b0b82251c4c489c11516297c54b8647092630240b88a13051a224c47f87610eca1ba41c88a3d083e3d2c3be8be70dba23cc114888901ae161a1c8c40b152e297c3be8b830d9e29b43f68c7e851b124c32388b311de2bf477e8d8f18e208145c287b710e6141442e830f0f2e12943f74171952e1a9c52f8171147a0a3444988ff17061d941c3896914da102c5278a2904d62dac754810d0efa26a43678914851b191c51e868b0d4e297c24988b310ca23bc57e81fd1ad21d442c38a4f07a203341c84171952e1a9c52f8171112623fc3b087650dd2102c78c86e318fe2e0c3f68a6c82e306741d2831d0d161a9c52f86471812124c4e08947116621944778afd1dfa19840fe82af0d9e0a344808905107622b45c18a6d07ee2a0c3a886370b0e0f440b880cd1d1e0cec0e3839513c50fde3078c1e851b27044c489470ec21d9437486f708161fc463f828d149d0b5619385828487336479e419f823a1a9c52f819f15162a446f48a9684532e1466287bf0dee3c2a0cfc7210d1604744a3898913822a2c3538a5f152e090c51e8229150617b416a8bf9033d08a624986471e961df436e83f71c6208a21fbc4931771067e0468ae9033d0b561218a970bda0474353807705aa3d142628b2685ab04743538a5f092638c468d8a3c84872a5c08e86a714be2a2c4e08989128e17b43458243142603dc541872107ee307a07bc4930c8e17f42ff8f4b1c62363c6388b850f7e1bdc07b88bf11fe244c16a876287ef179c509811d0d4e297c249830304220fdc52788179c622fda121ca97023a1a9c52f8a8b04861b3c3be4243823a1a9c2f6824315863d120cec6e5033908a62fe85ff1ace3cf45c288170ec508461488e130422236a0cfc22900fa30340cf88da9a372cf43c58a4e99b31b746ae4c5581361462606ce71180f24545e1cbc300392ffe2df859c97f3009473c4bc38e023d62593c5d70ba6369c54f421184220a3c16248f18a2a0aea435ca39167a) (ReplayFast.packedGroup 6 0x2ffe1cd8caa976b02a40558468972317ec5c7c1bf0c6d194e20b86f70ecd19464a3898915162a0c5368a13149e2a647a2830b07a6103c1c3890111fe241441d8815107a22b468786510ca63ccc1988d3d1a5632d2577c6ef04623c12569c5f918ad28c617b846493db167c57785a4932b16b42cf8ef70b3925e64158a1681931ccc06449359402288c68489d0921f294c50b8a9b148237b44f3489993be2e045f3486b81aa0db456947b38b7239aa395c27904ea0bfc12746b3872e0dc44e74413960a1db20c1c183036d0fde39a8a1487830c441b88b9086f312842b484ec81931e14064401986f200621ccc1fd11310e5e1b4836d13a903263b980c887072a6c77885e681931cac3c380c907ee0e641e08a85146e29241eb8383141a0e446a38413074227721c1ca8714920e0c1cb8a2313ea30dc4188d1b0bad0e661b38a8d151e3dbc4358ecd11de34942d8839909ba2c8c51243c187ee03243c3872b078228fc54d8a511ea61acc50a829319460e844f246b38c8e28fc1c18397145627f43478c37045620d446185d70cea128479a43c187ee03243c3872b0d663c9447988890782285c7a087910742279a1e0cf2511f21eb4479883306ce0f042cf80e718ee28145018d4f199a243a359c383073233ec2eb85ad138e167a1fbc0c90f0e38041fb8a85146e2a1c5248a670c8e1acc50683910dd720546f946b387060e6451182cb13b90fde1fb87b3071a0e845da43f787060e645da40c98f0e03245428a3714920f5c1fb8735141a0e4420989dd1a4a16c4511859f01ce37cc4198b8e88270ddc6fa43f7819229fc54386470f0e29245428a37136a25fc49d8a670e6a28341c88cb7102a23fc4798f23126a0e1c3a68de50eaa1bdc30586b285970c4442e883112f103263c387350596032451c8a8d151e292c7b7886b141e0c2c5d888ef13be34942d88a2506d22c8a0bbca531a6e285a064c2cb0e6a1e1c39580c9147e2a6c5288f53142a0c2c65189e51a4a16c451583691646175c41e83f681930b2c39a87870e561cec79288f3116a22241e0859f0b3a0ca42eb8d870ba62ffc63180c91b4e06ac241855b0eb201e40bb8519180e104c3678725096a13d43c889ed00a2274a1e0c5ad0b6226545028a03183e281a165c7871c021cd43c382cb147e2a6c7788a51142a191c1dec3c1070d0b2e39a87870e561cec6058a311e4a0b2c476877f10e20ca479186eb0bae361c2e98bf30dd2385c09f851306160ef4268827b09da1c943634c0b9482294c50b830b1daa2fda518c2cb0b72191c6068bf31405263e5218de914992096440856e85970b2c518472b8f0e263c3958a85104a191c47988150e6a0e424c7ca8d151e292c7b78e0110d623cc44487350e7a0ca46cc859f1a4a039c6058a248e571e1c39587350e7a1cfc1948bff0b3a167c56e84bb065e14b428c85eb030e060c2098a3f145e3c941f388f311121f043c889d31a4a232450c8f0312b1104e6a3830b1192104c54d8d3714a5104e3238413131e38cc323830b1b09104e2cf810b021a1d642098c0708161b3c6f38e339e6229426f3c30b1c09356e3478e108e571e1c262873b0e7a1cd439f83291b0e2fcc3958e3297e7249c4d28a33148228fc51785f917963c943b0805f11e61bdc20c88891076364468e8d5a8e571e1c6a3830b0e5639e25dacde7176a2fca395c0511b4613c42ba872b09a209e4012821c9c67191c606cc0d1536294c4f38a171bdb0c2c5d84c0d981a0c2c7674c0d941228547198a04859730341654d379762279a63bc36718ee28fc5178f2507ce23cc44487c10f22274c69283a109ba37b41954c779a8e0e841c686471d522a6c5298a2d1a0e302a3d9c2931a8e3d043d986471a6e3c9449389a5146625ac4f686f50dee134c47988f70bf22f2c3478c76932b265451f89d317023c924cac995153629447a98f30932b0c2c79288f311122cac67c8bb112b6275c4ca868d13ce03dc6b44cf9948633e44ea4ed58c8e2d82767cd851d233bc45288db313c939e67488e7914de3bc45d78a609d9b28e45468a8f14fe292c7b789df10d6119c6a44ea9931e3aa44f28a5119462852754c4dd1b0b2d847924bf39536294c6c28a2c976b2fcc5158a6f1de227945da8a5097e7263c5f98ea91ad22cf42fc88f913b21eb41b88d489d53291449589a717961eaa5f9c9231342287c50d8bcb17e53a467388a629cf30b2c738c6470926390a719c5f91ad1379e49389a51bce28ca700ca39151a2a3c7778d691495379e5208a3f143228bc6c5cbcb1235361659e864706222d826aecd4714712b365668cf69a6f3d046a38a309a4f29ac6878a808593340400d8f06840b08141644d1b827e3a4267dc5d70ba62ae479a4cf185ce093a671ca3f15362a144f28a51142a33267a98ca2905720ac4f34c838926298a5e0cbc106a131fe0fa80488597290c1658d68981b303460fc3d7115d30366068a44946328cc5188c0d146d2ffe5ff859e8e771cec04646eb89321bac791497d982e2a844b642e5892625f41728a6b150230362fc8bae85cb1b441728de692fb15fc58b897c97ff167455c832e97f329c43758a6a9743338c50b4b5f86d6284a197c5d3065e176a3fdc0d70ff510de21b84391e4d2c9e18883d71c3a103476a4b138abe1462582c09f1e41058604f80230a1e05842ed42c988c2)) (q (ReplayFast.packedGroup 6 0x17b42ab85610aca08bc0578a69148a29bc5fb88f311da22243bf879111f61d9462b89d9143e102c535838f06ba325c48a824d0d9e31843be8a54815f1ccc1948773004e0b942ab8561045e15742f6853d051a17041f1871b122a055c36785d919160f2420584d7150a2a347488b7b0c8e298435185b918c213b44fe8f1f090e02ba26bcd430e990f8e61283e3150a2a34528894b131a271410d8a931b521d84665890111fe0c34187888910761ed4654858b095e1e5c43b87b70a021b5435b43e3984a135c41583e709d22a041f18c5689d32fdc5d788ed10fe1dfc32943e392662e32117c5ed151e29c43238baf1e7e298c2dc86a318c213b44ff8487041602be3478c18804f0b94399877306520a346c3822f0af215bc0578a69148a29bc5358bf717f21b4447988ed15e21df445a88890efe13dc52a84b50f2222742ed8aa913e22764205815f0eae009a057c73306521dcc172828d1b0e15e42b7822f015e2a145468a51129626344e28ef11526315c6658da91202241c186830f111220ec3d68ca909d2268c2c586a30aea039c25084af09de13b43cb8e9b0b721edc1af89e507c63232057cc250a7a0ca40578eef09af29fc5258a8917b60f9c5fb86d10de623cc47b8e05137e2e6445a8d91115a0c3c19386631232135c3ca40af815e20ae44c8a48815f0ca46128bf7015e23cc4768889169215fc20b849310fe2962057c4d306521ccc1468c251b0e2fdc47988ed11121dfc3c88f550816105c649887f015e313c4ee8757874202522b7c56f14a515e628985790e3515be54d83e7151e261478d8bf7173215d447980d5116a279c25a85b913fe14ee0288da2845f0b94050809f0e661dcc194828d08a200540ab871b184a08bc1deca9b145a26141848e0485cb1dcc399828d05ca18bc4b282ab035e06cc0da8c8b079e36742ec840900f2061406583bc85cb1ccc3b98329051a13ac2b7875710560b1c21d8289002a309461c80af14de2a145468a51129626344e2821b1de22a4c4fe87610d1e24044828c03180222d44568b8b11ba14ea057c2e514d2291453580af13e10b9661282e51dde29fc5258a8917ee2f6c36888f30de238144448d91061e2b6c3ca42e5984a239c34682e491cf21fc5248a8113ea02be1f386d10d1e02ba43fc5f9114a21fc186830f0f2a226649589a71f0629323cac5f917ee23cc47b8889107622b4654857f165635bc65e8795080521fe46c8ccb11da231a415c8df003622844d48d01003e007408e8eb106ca213443c8bcb0f9717e4494475789d62a3c46b8a53153610ec14483e70c8e005454a89850ea22e6461c8e0511e60c9c4ff88b51ab515be146873309d61dcc194856f0eae0a24612822f8f9629bc5468a511456252c4c689c51de210541b48309045d1f2e3e58a69148a287c5fb8bf9082a2d5a3e5c7cb06122894511892313423e0c513428995761b9463c8e9d19160a223e5cc2511b223b43d9c74d0da2231a3abc8df0036228400f801d1386047475888e1109a21e46c5456f8e661dcc194828d151e235c5298a9b145a0f9c1848369111a20ac066861303021ecc5318f1b03bb15bc3be418183ba0604144461394a628b41b4830907ce2a3c4ff8f0911ce15be3678aba89d702740ae85d70bb614b464584c50bd60f340c38757077b0ef428c802505390ef628a8299012d0a362758a8b0c8e13ac3098a99147a0ef45098f4515160a3439b8a96851b29b44528a83131227044a3828d17961d8463587650dee1efc43e87cb112622a42c589190cda3d2c2b747cb90ca23bc65482428ca30c4465846138ef613ac545864709d60ef451e8a4f14da2a0c5098989128e1cdc54b8475167a17dc47988f711122054456857f1952160418c8317092612343c9879b10fe1f3c2b7863d038e071406c44eb877a0ca223acb3d11e623dc444883b102a22b4595857f0b0235bc23a8319062e0cc431b878f038e1f2c06c43bd8ca21e2c44c84eb0ca2184c51e8a8b0bda191c54c83bd149d194644c8a8b0c8e226451e8d110ca128e61c58ed08ca3226451e85c1063a19446058771152d24fe45e8b8291331e14275893f0e66191c5348a7f147217b418e8a8d0ee6357444c8d0b17ce31844798a5b111220ec2bf84d50b1524fe27585ed17e6260c53f893f14720c2c3b98a8f196e205440e88a911fe23cc58e8d1f0e6634245464d3791fe0e1a5f9c78717e5346e3c889e69937279c4488a2c98c316e402886a9193618bc0d981a91875234e00d801f003a234a5f9cbf318c21ccc51f4c6189d62fcc2f687730e6629441de8a9a97e71d2c18e8c0b146e1dcc5f944eb89d61e2c63044eb98c21e040648a8b0c8e13aa640c5b50af63202275c0c9149e032454b80c9147a0c2c2754c6181922a2c32380c9147a3184688cc0b0f062a5a630c0c9147a302c064831d152e17040648a3d0ee2194236cc6f30db121ae184886a92c318844b042b9836a0ae21ffc3ff18c100de34780369a1332f46a64cfd805a3442598c551166133ee65e8dbe8eaf057c3ab4b4586ee2d1265ac7370689229625888a485f302ac17c4ae586ea2b9215cc09d057132ae3478f288693187c1a44c778d323a1249cc9391c2d2cce2d78b32986f092467e490d874a2432359c4530d6530360508e7295f7147c6eb448189022bea036c2c300d9302e1858b6117cd) (ReplayFast.packedGroup 6 0x22642508f090f6623cc5de81851496286c4f78a4d04562d520c2c8f3116a309440d8a2513d616ec51340e58e661cd419481090d46009c2d680f712ca014c0fb821f0bda295421d80e50d0e12ec27884f3090e15a40c28a8f14a627fc54d8a9507ce184a0c2c1850dbe1d441f38c1714991b7e47988ed11121dfc6cc8c570f2227820c2ca8d150a2944549818513c91a1e6868b010b363d9210fc7350e6616b44ca8add09d634ec7c088e51caa087a0fbc1f714aa0a22309c68f1f0d084610883cc8b2f14541508701159107763f6801b08160a5c3b2882b1c2506066c3859f19ca215a0bbca8d1296285452889fd138a28ac7798309045612546e2883111662d6c25a8ceb0d0e1b7a084c0f7074a009c39983290e6a060408481dd1e3627b42d8817683bb0e94084882d0bda187431081dd0593184c46b41dd874a04240ee896083031ccc39a80f7004e259408782c903021cd4399810f06520f9c3a888f31112165c6cc45bb8da212d22cbce210fb90b2639a8733004e20b430e862103ee2954150801d00361d0c47341f7887626020c0c98f149505de07b81770aba10540c08a0f13d2281c5d08a1104561a443b18bbf1325060671089df13ae27344f0869115c905de50d8a4313aa27bc502830917f9043e4f28a1513fa0064530410994c2124c77940f7804e03dc39a810903ee1ccc2cb8a9b145a043c0bb861d0c4206020fbc109004e03dc39a87330b2e16ec5668a9a8213009c07b85ad0e6a042439983290b2e043c2f6861d0c4206043948a8d13ca296c0fb41818b5a1cd41d0805105920bfc0c08c9f187604f417080ff1dd6038a087c7330b5a1cd40878add0b3a167c1d084eb097603fc6808b0105fe08dc64f4729984a24545258729149924562ae881b1cce04463688a108213009c35280f70b5a1cd439983290b2e16ec4ee82890bda187431081090222270c4c08abb0816135a084c9e514a228ac084841506120a646038b4518f20f44730428985122b742cf84eb1a0116ee39985ad0e6a0e8402885bb05122b7427582c88b77014430e86210592260417f89ab193d165e2d6838d0b2e16ec31a8add10ff043468041118aba23ec47f890511de22b4088455d940238844e8410993ca28545288a2b061210542ae8b4511560f4408485ed178d04262cf89c70eb204243f6887f05c6384a07bc7350e6603dc54d8a8f14c61df43678f1b004e20b455d89150c42235a566c177145903de39a80f6955323b43bf8b4894b33cd42ed428b8d1a2bf2088c74d0c6618dc3678569038e3a8c45140f782221ccc013828b01ee16c419489ed984a27b4525881b144927b661289ed14b2206c4c74a59943a32543be49ed94a228ac40dc41506120da473240f781ee292c51289df141e2aa454640f793ba094440d80f712eb23fc47787b29037279450a8a511456298410d80d5082a2b343b1428b8d4a1ccc0138329105a17b430e862112c20a2c1d089dd03ba206a4b0ca4b11be2a32145c1dd0515135e36784d683bb237c52181dd1385237e5fb88ed0efe23ec3b288e108162602145ca511456298446f86470d1a124c4c0829705fe2aec4d58c7904e239840fe83d1051520b61448974903729445158af111f503de40d892b12de269c50d8a43140a31b4346877d19f203dc36e88890eca210c5e68d649037191c4168b570d1a1df47a586dd1c4226744b1891f10362802416c9cf045e2742088c027071a18d44b0873306521cd42cb89750222277c5468a891702305a088c0270b76039c1c686350e661cd42cb897512c22964088890111fe1f6c4778b8a8b77165c1c6882d0b4a27b41af82390bb610f44d5815f0b75165e1c686350b2e29524bac57909d625d25c5cb8b0f66279401a8a1494b32a1452c8de91501165e1c686350b2d04460888b8b931e2942088c1110fba2d5c3d988f30fb637a417d4b579c42281a3eec9d71bd22782088c21b13ca28545308a930ec600d4346840b0fba04441ae4961871a27d44b0417782ee285a5a4c1f71efe1d92578c905115a23fc4778af10c6d27765248a85144627745548a0c965f0b8417383c695e3071c4e78bf713c92aa61848bb0869b0d346668f6c94ff351c5174a698bb6389c2eb4177861205da52dc55d1201043e2cf8add15d2043a0c2c1c70309165e30e86210b2e26a44164a558c3a18847a6463588762eca0c2c63b0c6a315a072c15f12ca042c21d80cb0792061407249c78b3a167c24189c70bb5043e2cf8add09d6043a518c43b087a26a41b042c3858610224fac105165d25862d88d2519ae10ec4b049659a4a04141c78cd70c3a34ec253492993560d82473c04700920d82013c787004d02960528c5691bb222440a857f062a0c4c6fc481b882a1d8c5a78c6d11f61bdc7958aa3011e23e455f881b0f5a07141f58a30804f1cd401348999536086c44c4795862a1e5a2e5c2990f2a3b9c37f801d02ba0f342e58d6c91332a345288a9b13fa1d14515487f82be114400d8dc7079201b448a482b87a22f7a3cac701052e3b9a3abc61900f91c6e2bb84ee8dd7367414e465397ee2a6a2b7c30910291576444879084af110c0ae8f69013a189412b84e98a2a05e21f1c2ab1b3a1cc406542e58eca1d8420586e9192d08be18486ea815f22344e4899111121f042bf87fb0655009e146873306521dcc17280a1004e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27044c48947140e305c70288f3062a0c4c41d88dd0bf61f0c5f0899a8bf717ec42242c58ee216240468e6d126611141628a3d15222a5c5148a070c9238e2162ce6d05ce02845ab80910589187e62f89fa885f008c34484831b9102363118625011a10bc4ba86de885f30a4046c7730119103601f8c1c85b71a7c388408d8ef6187c046842f051a187c0468715085e188c2f68771149e28f454b8b3d11da0b6c5788249058a1a0216dc7c9105e29b4514858b081a12845a08f5d044233444fd408d8ef61dcc16d84d30c3e023416385ed0ee226244e08a91150629b45278a8b152e305c47988f7111220ec4568ca90b1618cc5c884b1156d0b6e16d8737011a187c16385ed128e26245418a6d149e2a2c52f8a971706224c41d88ef11561d445c883e919f50b6e046861f0bda1dc45368a8b14be2a5c4928c20811b187c2f68b0d0e6e1c640468b6d12860b6c18e8a91150629b45278a97147a192423a42db8e1611040af880d07920b6c6b685770e5a01b42978e088e332c3439b871914be27ec349897d94be2a5c503849312fa2a42586c7710e711c6634d8718869720cc41d834b161a162a5ccc23f1cdd165e1778596971719240b844898d4212225abc09d014214e476f44679506284c51e8a97149e278c7a184671ac12d1656685da9603110c3b6408d8d320232578c249012109864ce826113310fe617f83f895db027c2898dc895cb3c345094acd8ab6120c5344acb8736321a564c5230c652b063248a929577014c2774aa791fa27ea12bc2571e4d2a5670b85d30bae14340a88c79179129fe1c0835e94ab0c0c10a8278944f289c50a4a398e1611043b649ed860609e4160872c908f111451c44138c3e028426584131d8227b20adc15b14d110e621c89ae858b1c344ae8515099a2d0417087210d8d0996180847104ca0b1238cc719108d289e51f8f2d14a1226644c801e942307446024a0795221b4454b4717865e146453480791b4d104e38b841293db372429a882b18a927a649e836485270f9c14949dd960a11244d58ce892eb1a5c4ba49d792ae1ca42ed47118e22211a4e6c241071a271e22a8c4c932b1ca424187dc931f1c4436641618bb6174c0be8160930f057422182aa93031dcc0a349758e063a1a4a1c719013212f433f4933888239b248ac2490d050f8e5658c8a85570274375417996da00720a3c78702f21b7c34b873312ae051c0128b6d003a18540ae81b505563da439a8c8b11be2e7a0a3c6df02f21a5c4ab87330e6a250c37d8c1509d63ba40ab89330c2a0f8c48a8515028e322c155496594a2105451549618b16287a499c53912663a1a4a1c6df02f2250c04e815d036a1baa4a1c69712ae14e44a189150036378c40649438d2e255c01187851285255e2b085650cfd250e3178ecb0fb90f8e0d981b507c51bae37583ce92671c4414b86cd101a145402549298036245248bc4cb191d240e0ae8a6882f31e140bc48e386121832275c2910dca1b1a263cecb191d06460af819115c105e636f869702f2131c5b684eb013e3704123878708a1237e03c8c888bbf29245118d811419131e36f869709d61c14394867f0bb6131c2ef44eb8e6605e436f86970a7210b427543bd942e2a5432483bc9057157c2ad8ba4832306445f644eb8e6a13aa29cc7dd13562bb434042c38d6e240c3b141798dbe1a5c1618b2902f10b0e3998c930dbe1a5c0bc809f01421c146e089bb0cfe131c04d823b03f231741e781570f0e1a5c15e8c410e6a0b0a16ecef1150a29bc5288a2b12ae162a0bcc7870dbe1a5c0bc8b6d003a057400a41798e66324c36f86971056245447188df090605e42ed870702ae1a042f582dd0a7214cc39649158092012c34248e38ba6175c0ae87dd0906012a415cc9310561bec63c891702ae1e7246fc733098a1b7c34b86850cfe1c1c63e829d02ba1cd464583ca9133131c553482d803e0074064482b992607dc490801f003a012c3f6cec719211f763428c7d0cfd1ca62af855b0cfd1b7e3c280268d0f0b0c1e346138c9e1ae22ddc309195d165e13d82ec89d31d94499874e857b0c1c15a82bd078d135e160821c8327064c231429386120da468c41f7830a05746498f69012d061604e809f09d1009e3b98026821326a475e40f797be1d82072c943130e26f456040c98096011c2d240278f0e009c07280c90bda1ccc194873501ee06142d881091a8e35747a08a2f1432191c40d4109804e039406485ed0e6a1ccc07b81850652188430e83a102120a4c5464109830a042441888ff12e23dac6838a53145a07dc17f8d810442327a149ca9b147e28ac144c6470ca103de39987350652009c07280c90c4218741448293043e03dc53f421f820a0e3c10f42898e661cd4194802701ca0324310861d0bda0e342cb823d06ba0a241b08105121e338c36f84e68513102c2cb8289121e338c26b8f108b2f113c7b942c985fe0a2e11e82768513041410fc92919ad07de5208a5314c6307c54d41dd951a191c1454185921e338c0bbc97111fe04264778f2481ef351c71089d281cb009c07b873306521cd407281090bda1874310818502ee22644ba8b4882ef188430e85ed0b2e05da0c2c2c9153505de35683a512c205dc46f81dd1436238c1848647195e0b920bbca511bd605da084c0e50e661cd41948027021216b407b82890b3a) (ReplayFast.packedGroup 6 0xdc43508dcb024e027c0948405054e120a093c05107360dc4350849f024e16bc68084c1099a101424e846706751276350849f1a0213045b881130046127462844cd86e21a8402882a70871127e11f82fd04ed120e07d8097097a1c6a094c12706e21a841cd80511b9604a419d83d51a0203ec0d8809708e212f4233c2630d0910e626084378ae613ba153c12706e21a841cd80511b96125c29b8047054e0c1475c84e4882713bc1f9c5370e590dc6094839b00a20c143538c9f17fe07d41f1840504260fcc023849700a21a9c2bb837109dd0fce1cd805101fa1a9c2bb8371042613bc29b83050e5a09dc174824e87c70f5413b847106b6093a1eac0a1013a0bf413b89ab08e10f161cd8051119213cc27881d50a620f0e2028edd00f90dc61cd805106e203fc25f84bb0206011c59d8d0086e30e6c028830504ee2ffc0fa8349179e03f411e8d0109720d5a1a4c24f014202741a44357808e044c1a5c213047209d21a4c4d10046044a177ca29151629b43118a82854f03ec0e88c5e84e30c7419441e38b3e040c0f140af8dbe0ca40a38a410e662734516878715360f745f388f30616294c1b480ae84af1ccc54d425387ce10545fb8df304a623e210bc2210d05072e1898ba6834f0dc44f1419184f6184a0a8c18f02d2072a00ac7790ee60052095c4830999023640f8590802b069c046877102a204ac00a82171e4e064430081b10871085e3898513068e2ad4576815515ae17aa0c8c19102563c9c046861f02a106460958f27032205445418771152e005451e81a7011a28a43bd86fd152a293c10b8b9d167a133c47c83c10f5a367c4f1419182a21dc454b8015147a069c095808d0b823b7c38684cb0986102c21b89af07aa293c0c681b114522cf41eb8a950b3e0c4447988ed098a16fc444883310e23df408a83b9076e059c13d86c70e4206043408587044202ec6c0814b199e03620a8ca830ee22a5c00a8a3d034e04ac046815107e6314c20581910c020d2428782570e761dec5278655167a0f5c764810506ae0d6c47c88db13c6119c3d681c71a9211941bd82ef13f6084c138425782a2069c00a81910692141c04f877b082506460d3815115221dc454b84bf09960f0a0a8ca91034e04ac0468f270696314c37482a715161dec527877115062a5c00a8a3d167a23dc45688f5119a0f5c0c689c11312069c0468de917d62bcc52f828309ee0f042e985db13c613140a881c700fa18f428d853f156d005604680150ee2069c095819104ae1c4c2898347109e2bdc0ab815f078a127c46d41918ee22a5c0d3812b011a281c3bd8191013e17443ad8a8b0efa297c3128c7b00420f8a3adc08d0256069c3b8877b0322174404f8d8711320f8c0108c7b16521a2c4be45d18eb612fc2e8475b899613244818f268e3323bc41e84e7144d1c563848542893f31e455e43e38256023404d8ae1098a0a7424f83e31c2519561f98b0518a5187e223821688731bf462943c182063732153c1a7011a04ac0f182a7069706c40d68b450c01078e00d882c8323069c095808d03221c6441641a783c60d2c146870d0e2a078c1a5808d051a3b7c49c840b0e1a28f4536812b1e4e0f5421c81b1034e28a452783110ee22a5c474865510622cf4340867f078223cc11084cd13c62224619858106ce0dbc066861e8e2b144c57a8ad512ba2c1c34044399dbe1c3421c46558e1a1a6434d8721099a1b1c5a085f783f2092a1eacedf0e1a111c4d7434b83c604ac046834b07aa095a1a5c34b1e4e110c6e98b0087ab1c4c2898ab30bb613140ab875686971c4c2898ab31e261d6c14886c883c71dec0f1433f993e2ffc0fa824e83c702340f1828d067e28a400ac5430e12005219fc1e30ee22a0c5368f1d11262a2c38a85c11522193c54b8989128e188c60b86ef11e623d444488dd119a15fc43b8afb15e50056095808d002a3c9a0f1c08d0ee2293c78e8831152e2a44153840b03c60c7419f8a3d07ae2cf447988ed111221c42c0857f0696111c63b8180869729b44c4894714520f0418883b9076e19540b580bb050a330a19fc08d0ee20a9c2058a6d1506293c54b812b1e3a22a45c8889310a22a442e0843f088628a4793853d0696305c324837106de23cc47688d913c627ec444833f0d3615fc2c88487030212842ba83d486972a5c54889c11312251c5038c170c9223cc47a88dd1112233443b87c30afe05bc6548afb0f6e09fc35d41e38ee2293c54b8a9114262fdc47681e3171628f20f1c771152e2a0c5098a4f17ee23cc4448d1d14da347c3e08925011a3c744548b9110a220c44e08989128e1c0c2a1876d14523c3420583091b020d2c15481e303d617dc245401582ba110c00a4719930e05740128a688e2b12c44cd4711820229fa217c043007e16444bb42c5847637020c0c49314bd04ae3b9812a825b1c4451b412b8ef602347698445149e1dc45418a97011a0b147698441147a2cf447c87ad11da21c4479883307ae29b4205809d14520c441dc8d9f027e278c2eb812b12721c545b2873b083e27ec4578a5f0b5e01440c084f50e4a301a095c5db088228f417382eb149e02740508a69159a10bc300859d0e76107c095812d13ba27ea312c0230c491c565ab87211e211c465428a23150229243688b268c4b12ec63d42c5811a16241628a390519188e54b8a910c9e)) (q (ReplayFast.packedGroup 6 0x14a4362460196fa38722e8cb071af91736120869b1af917065388d1b15b2326a2b8c7070ae116ce6b985a48ae7180c53d45718e0a006a2acca9701ee2a622a4c38119ad14c63818d12803f16d4028801e8a43076445e80a281ff12ec07f451994a60054523450f90b223b2283c05119b604145db81a9158d13c60da83c089cb18a4313801a85b31d8416c876488bf23cc3a842f785ee117a267c447003513360508450873f17cc1c3411d8dae1d32084c0eb06a1012e42186f50a9a19da022c72f061a0c3c3cb8bd50f861bdc339403b99de00de5e98636803f15ec71d401b80363c9a00ec0a30c06334a00dc03b02122384758801d003e006c0258045006e234c2098787138604741cf85b9114602c446b8015136617bc5f2439f803a007c00d804b008a00dc46986a31a1900ee01b88d30d46007400f801b0096011426640378ee6007400f801b099e1a5c36f89b31142042447086a5128a1e1c1cf88d713860dbc3238493003e007400d8879109a00ec3a28b7b0afe39c437a86db110a222c44483150efe2bfc56f880911e623ec73b8de50c0e129401b44df977238d2267c4930212238426788a10c8e1cd46a283091c85133e00e801f125113362d68d0c89731a5c60a4109803e007400d81090712239a084c01d003e006c3b98109071a34044d48b111a8a12e445180d513860ddc0258045099a3ac426786df09be104c2d6862d0b39137e4a28d0113522c446a287fd11a5133e00e801f0036012c4d486970d09133600e801f00361dcc25c88a3138634044d48b111a8a012c26686970fd9133646b88a10dbe26cc30180d5003a007c00d804b008a1ffc25588d3082636cc08e44138b66104a25cc01f003a006c1c788e688271a8c59f42a788262a1207fc5af00a20e5408180ff054e012a254c10301fe05e4023449f8b3606cc3ee449d8b5a130c34e859d12ae1f740d985a0892f33f43b044839a723262237cb431a26040c75c446d89fa1bb435b446b91de21943a8874d0afe0ac40b98527170a1e843e7846b01b20c946dc885c88d702f432b400f801e02ec2e485c50a92140a233c5f90bde28b400a8a2088bb2a6c2f98a7a8873071c5d540b18bf202c448d44378efe38d2093ca6b0da2049a209c9e514a228ac54d8a7b038e17cc5f78e3487e7341c4868dd087c728fc5c68a3a878b325451543c3930a2a6a1b8ca7b0da229da1abc49314c10d2630d8b50867f04040e780e102650cde6ce873107910c063a687510a4205b474742ef989237443b142bf9112134c15bcc830afd0a3625284a91549099666d836106be186c30b89aa843b1e3c1f28b8482cb0c943a841298d3e2732093ca1f14662c9c52240fd8e52146207dc46108c60bcc6ee40e383660492027c00310ce163c2c58c1d001e013a064c0510736127c024830501262ffc4d481d1019201dc16082b7057e099456181b10266038c73f80fb0cfa137c4f640fb89de1c745c940c980a20124182839b01262ffc11d821c80930e6c02880c906020124350849f1b9603f403e830501262ffc07d89a903a204cc06e8127097a31fa07dc57708721c141f940498e6e03ec2d783010b6a03241cd8129019a317c0e880490d4e0c1464f833f01960a340b287e5165e0a2a146c15f05190126353839b02520334028833704261174064839b0252033462f81d106020f0c0288049092e0bbc4d584b9086d0bbe07d85b90b6a03241cd8129019a0cdc1318301078616bc590828b058e0ba42bb872d0dc60bba19fc129019a03241cd846f18bd0cde064839b18be0cec2368bfe85fb0c1464f412981f616bc2da85b9025212843bd8a6d1e8a1ffa094c12901ba0c041cd80510d4e0c1413b8bff03ea049a094c30105fa04a405080c90736317c3538305051611ac590430181920e6c07081d518bd0bf6064805107360744099809d0d4e0c145ff828b066e10cc508428b87360cfa094c39b00a204a406e801b07860bf4353827718fa15dc20941298d4e01441cd8129024f0e6c0288a5500fa0e6c02883050aee327c2778497009103ee064839b00a204e407d8acb01ba0744093828b02520c041a4835706920a2c0648acb03a201441cd86a1093e007c68643578d4e37c4278853114aa01f21a4c6a701922b2c028839b0272037407d8127051607440948301009612f400f8b0b1be21cac10a857700f90c062d184bb0eb10a2e0648051073604e406e86a707360144182857504ee2ffc27981f509720122093c0511b42032456581d100a20e6c09c80dd16ba04940948ef500a2032456581d116ba049a094c2130b9a0072093c5a1024b18ac00a862e81fb085418086a717fd03ee1cd80e103aa2322064c6a701f6049c02880c9013e040c07e80251aa103f6093839b0192074446480fb020201440d8872b066e1e8a064c0fb024e0e6c0288125078a032468084bf09720d5c01080fd049e1172064c127078a03ec1cd805105fa2ffc13b8213047a0d2407f84bb0b360322092c0fb024e0e6c02880dd01c2049415380c5025213c425c84bb1a02044c17e828a854f00941098b37003a0d5c25f8d0c8253031424b840500fa0c041f140fb824e0e6c02886a1093e03ec68084c1078a13cc06e85590fa21e6408940fb8d420e6c0288dcb024e03ec0d881d1012e232425e80e109e613c429884050ae201f2093c39b00a2) (ReplayFast.packedGroup 6 0x2cb2334c5f90c871b44540462d8c1638b22efc6d114d516a63688a5c885310a42d1c787140d09c61388a06886710c4219801a8b373afc2a444298b3627f42148a508b3708743688a4d08530dd41948a0687ff1b444f0402387fe0df421487e51562008601181ab0041008e7b881ab004507fe42186f503fd115622a835c8acb058451e45618d360c14396878b0af914d630389548a0f1e6426185651555139e2508d2c82c3139c3c38161145e1ccc51f89a512d60f9c184836917ee0a4c03188f30ff62c5208fc0e9019e160c3f0811e89e7042c086817889cf1cd450144dd91c61e4224fc3091ce10fbe2a882cd0f7d003e2e285c3001e0524045850284ef106462141618f0a32e451e832902c223fc4778bf70f0e28ba0b0ca3d0ee632e451e83290e6a28dc50c8927134a290424f8a33098e274c06a8e21145e0e2413b835f06ba058451a88d30be619f443288890eca0b6436d88a911e61d4424c83ee82c3043436f8249048e226c085861d0a6a058213bc40b0eca17b42f98a350dbe09dc75d87410b39131e1c7821f0b62041466b86df0b42336c2b081b50c59127e5208329124e26944b585f900be102c24f89d3071e0d7c0738d0f112620ec43288ef1b1a34742bf8d8f181e36ba24fc5f9065238843c88a2f110a0e243e48cc0893317fc70a446b90ca11ac2c0446d81ce00e2233c38b0b5e141a0cac84103290ef62d58cda81f70dec07d439799da2cc216ec75d05b90e4606988e08707193c236435b8e1a26ea155c1590555058e37d8c4682a71c34362409782a6025a0acc159012d042e085809681b7036c04b40dd81ba025a0afc15f012d02de05b80968047008c0b140218042058a089c02102250cce25f85af0b4501c653d8a2b00e227946ec8a6e865f259454d412d825a2802195c941012a025a0aac155012d0bee00d870f13750be61588cac84cb0414132404b8d1e08ac4028831117e23fc12d8de11956012c17c429f86de0a7a162cdb106650226044808b0df10a862fc857f110a2194444877f115223cc3b282d90ada1d4435a83ee806f17e4442886511121dfc5a588a9181e311416c8036853f0f9c1848be280c7018c19542759be60f9c413421f871e16c466d8a9d043e250413a421f8b622a742658cdb036a087a13bcebb08661a14311835b1d5909d6765859b089909b633586de847f2e5c33442298ae21a0a0a3c39713a228041bb8a1a825b281420a8a16824f288c2338a1e818f15d427940618dbe1a7c1148b990fa200540a386df0d3e01843c3812d0036031c39a8733002a2ca44eb813f024d031e34f83a10b6e184439489d70ba60cbc0638643026d04b63c280150dbe018413182290f0e1a7c0a387330e6a00541de83f30d0219fc11084a1025a240447f883311de177c45b8860825b0ef426e849912e219246c28ef0824f0ef41f9812d0e3223fc4b8805f024e3bc2114c78700c21b7c00a81470e661ba43c287350ae208a411f82638b62040c66a423f877a0bbc47f88ef09ce0e0a114c3a102022cb20adc8790f3101863c386df045208fc0308b031d4a18842b840618dbe1cd411481290d3e098c17f806104c601540ad826d05fe00540a38303053e08fc0fd426380aa08fc39a86df045204a434f827704c6009416281790c4200540a387430e2e167a131c6df04c616a43078b59098e245c574426386ce00540a383f309ba1ccc4878ce309ce22844778749164508fe36f8735045204a434f823b047e01820adc6df0e6a08a4094869f05fe098c13a823b00c31b7c00a81470e66056c5948ecb012e006c030849f0cfe0a84073832f0b521ba427b8ce309ce23cc47a87db119a2bcc17d42638dbe098c38f8e6e84531ccc39a88e9002a051c3c28ce309ce23cc476877f093219243688903045229147108a0884531dfc444881507221e442fc82289207274c6f389ce91d31b7c34f80af802a02ba0adc02102b6006c759895711d1056e310815a91d31ca452c415b8046027c0ad4383958228fc1c18a1491cf132433f425386120dd4129465393ce294c5c0865283e3106c0f848e182462b3c3ec48db8f222792467c79113a91ace18488ce872f1acc1cb8a0491af17cc62b48d393a61e4450144fd89fa3a52171c2e31aae04ac4c748a386162072065c0cb012d228626e8a1b126a286210bc4a1042d22660be83c8820f29041858a16808f041c02348798b5a1a742618b030acb159424f487591de216c3a885c507a204fc1e5421d8da227e2019c0331b060874199484f9412329c2fc8015142d21366ea85c4860f0c1c39640df81be025a422c565024920b62b081b300350236046881c901b090434d89c68fdb1bfc380801a899b027c26647cf9416281450b8a011412180c73347a38d8e157c365475b8e1e32123acc5bb11f51cee1c287e4865b10ec1964731813e0284227472f879a0f1c0d684508a7f2e4431981490a7e21d238dca45140a286c6d689d48e27382c71a46ed9416291c5398db313b51106221844100351b5e2f98bdc8d7f385c5708096866f318c19b467d96fe1d3233bcd790e99195654b8a99149e3de451e462f899218ae2ce8617093f168424f859c84330b0410c462392ae1f72297c52f1cea188a314c42d0035026e2d2859f098616fa04cc1b5184d025e04b809b0132006a311c6bf0cfd187e37d86e30e5a))) (q (q (ReplayFast.packedGroup 6 0xea43478260814f270405380ab8e662712053c0ab133a05144da80a700b6020c02e808100b201fc07286d1033d051602d808300ba020402c807f014e039436881450f12269a0cfcbd7033d05161f3837509462ed2053c9c10e6a029a055c7351381029e4ce815b138a05146be8221014e06944d383e7101221541ba8bb4814f082c05580a704b20dd44d381a58f0e27020adc7331381051634b89c0820f34d411283ad0a9e12ca076c1a50c6d02be3c280ae8167328412b40af8e661e1c1ce80af0e6a285a057c0b30d4a1ccc3c38a5315362fdc47980af057e298c076815b028902be47b88ad11e6222408380b30d4a02bc53e8a8714e215fc70c84870ad214ec15b410788be16e43998107073b194c194410788be16e44f385ad150e1cd450b8791110a2c741ce8a17016604a451685c1020e32821cec7c901660e745388a8f0dbe191c4518a7d0b5211b4520473f826604dc2da80568e33042c06546d99312251c55246cb802a25ea083c015142e1ccc54d898114820f7408389e706da25e2341c5f5171d19a6326831711b1197e7bd8f7706bd168e2dc825686f310540ec42c599561bdc20b8e06853f180c6b442578afe121c31983790b1502ce14f89ff0e6a285c12b8991129e2724547868f194a018e105837507ce2fdc059806311e61b74187830d0f820b146cb429f93fe1cd450b820b08be134c3c2894f0cd61e1c52983750e662a6c1f3829f00c62fdc7a08a2d061e0c3447988ed1302194c41d885914fa087c5388ca10b4511b623687e48c871a5c6be43e387c61b1a22fc78714a61ccc54d8735142e0f9c22f82bf14c5186e6c481608b5316a4516455f8f12351a28bc6c70d96157c28b45df878e16de21e843b003516a618488d88b47162c2c6cba70b8503b6263856f145903a607680e9154914e613b88bd1c4914662508c6889c3292c1298a2489371a7c16d86fb16521d0c54a801a888f1bec36344378e021b1a1ffc5ef0bf214621f1cde31c5e1cb21e2cd47086d0f0e18484151a422ab21b8c2eb1e8d0d561e9886a845f1b442bf8b1712d906560ca8be6822323cc4808c6d0db10076270849b0e9600745038c25022208bc1f141118e96281c00e86df06e2138424d83550786111c29c83ff0da226f461283c50e6a044446388f311da1e1441d88150efe190c2638d27061e267c44a85f305b2103229cc4e109361d2c5038e2107c50d2e028834b0af616d464084f508fe0374723813889e7186c61142d78cea0b5c33841938832064a244ce0d0ea1111e00e8748886f26040b044298cbe2f1200ec74b140e1e143218787093600741e2835507861cd43a087b306e2104e21b88ec87c71cd408842718ae219fc2658716803b1d2c50387870e96281c34b801d0cfe1cd4088849b04e2177c3a58355078612843c286690f310d563b987d084e30f8c138874b082630dc1b2835509e5104e1f1810d06be1cfc3e843e384e23aec3a584cb0826006c223843d0852190c1f1878c885304343a58349140d104e00e82490d021d2c1aa43e38e6a0584214811086ab1a5c50342c98c2e186c00d4271803a1d2c65d8a06843b1a6c1208682803b1d2c5038571003a177c086821f0e6a0ffc08883490c8610a40b0843d06be0e24710849a803b00743e8873502221d2c38183c30dd2190c3348b9b120223fc4828889107622b47b185890f222cac217846a803b1f4439a81110ae2007409484d300ae087408085b7071e074c09d421d843a00641ff401d8b520074029c705136d00762d4801d0912177c16486990e96014c25e867f0fba1ba438183c30fa21cd43c286431a8e2e6c0b088ff087a23bc1af83890f65014e2d486990a72014c2b889150035014e164835500a61d2c138811107c6281c20981610852190a1f1c699174610f415542718e9609c21aac699174600741aa80dd07020d7c79d858c86ab00741aa874b07c60d7c1c78a0687c712242ef82c90d321d2c20584330b463d9c321858d088e0f0c02f8d4711fe23bc1f1458d8ae226ac341435586aa28c41af43558d322e8c1aa836504920aac00d435586aa10f411445398b521d2c38c858d003a1a6432187d10e6a0e3c088835f085214e421e81608fa31d2c5034719894216a43a583ff0b46281c24485df0c861cd438c81108f33319c2c54719885205843a589810f220dc444288890f9223cc6348bf707861dec24d45a38e9616363c28a06803b12243a58699003a128426084bd09c2126c2d1893d140e1cd4088878501ce177c3a5864301c629a41b885ef18ce16322d1c10102f2391a270c74b0b45007624482c90d32138408080530cfe1ba4381874b01ce177c00e8413140d00763a583c3003a0dc43a08a0689c315c45c944898d32130c5d18489021a1c62244c74b098616842d68a0685931d2c36782c9071a281a164c2411d121a646268b2d0362006c2b882df05921224270872c8e87188430e801a88531d2c3a1842919fe08723a4c6d115111d0e3a5877307861e642ef878709361d0c03083708e871d0c3a4837707fd1e6631886691ad21e1c24d47498e8624b41ff47438e961d0c1e2877303e20f0a3a1c7850ee6131a3a0c0150e6a26040308d4702c11c662b888e7021513ce26484cb09e51ad61c586b48c4716842ce81030c451c5e5a6801a8953132426584a88e1b15c439646b5820a) (ReplayFast.packedGroup 6 0x205a3bbc773015e191c66e8787148e1a9453d878514e61cf44ed85b906522fdc47988f7111220ec4568777016702cc5324777948e119c40d8a208e7b1cf419447759cf61d8a3a4c6f70ec51cf63998a7b0e5f1e1c06a8e1f148d13f60e38bd8840f081c13643b581420274092423385c60ed4119413583a6392c09a428185060a0427e472390220b8a253c10b094d1b660508709060d1b2e16e8ce08d3f10fc4f487a68d031c3c36640b181622812267c4cb045102c650080b114110d661ac80ca888b1114267415182a2118a2abc5570e5919966b682108cbb00743a645c186c20d7c11085c08ca704144238c9c8c47053c46c45ef950629b47a285ef002a29e230dc9fb16be28a230cc8ad04ad0a3e147807c807722ac01d409780d6025a30bc2fd0fd117062058e7c8603227c47989010b8a170c4b483008b530bb413642af89262bf433082af09c115ce23588fe8a9f0b74136414798361cba003c007028d016602c86d888d7001c02c846a81d3001c02c80e88a77001c02c8df680c7016400380628223001c02c811089fb016400384fc87df016400383ee8097001c0254523800e01643d24037800e00da150c059054100ce02c800700650a3600380590519125e0038059092d011602c80070089013e0038059009d142e00380591b5d03ee003805901f50c0602c830082a3001c02c815089c3016475b440d80b21032256c00711b9090e02c800704850fc602c83f08807001c02c8402800b016400380048947001c02c84ac893701640038f2a8917001c6dc446d800e01643d8445f80b22f2a21ac0591d1d10be003805916ed0ffe0038cfa855b001c02c82ac87e701646b2439d80b22f821cbc059000e0e5a1cdc059000e33121aac00700b234c21a7c00717a50d26003805909150d060038d08865f001c3cf4013800e004a17ec0070f350bee003879285f3001c3cb42ed800e1e3a175c00700b22a8a171c00700b21f0a16ec059000e1efa001c00700b2000a16dc00700b21ee2047c00700b2023a15fc0590f410ade02c87ba80d7016403542a780b21eda144c059157d09b602c8b84816302c44e7426394920ffc522426180b2001c452860316361d9462b82d90a6a000c43d82610ffe162c5d68893091a125a130c059000e191c301866d095e3d2c28186770b861b7441088f70959097650489f1148a29bc1298a1e8477283c4fb84e1151908967088ac106ae19920d2c5b51575067e4fd8a971522281c5458b971ab5060e39182ec82b71ccc515414f9ec228f2053ca99147a2a2c1448a28810f10ac1e540858b5e167201dc00705b2303c01d404381460d040ec4041979e00fe2b88ea6800f001c4c4403d8d42002e26185af0c45001e04380070f9210ba003c00712de1e24003896f0eee002c4bf873300b2221404389771a3e26442fc8007114e23b40428909008626342bf89bf0f2224643a886370a460be2003c08712ee010401f800712ce00f44bf873512c60c241b4834f106e207c01f80430b2600e42fc80a6807b001c4b380870eea2644005804110d220dc40f842e800f0ca440188ed110a001c4c18041007a04a4399895f131a09742bf865d1559029e3658990810f1ccc39e898d000e260c01f87730f0e1cd44c8896f12c6021c4af81291822259a043c00713061a5c04386930a0e25ca043c78712de1cd44b18041007a0974053880480171cd44b14009871627d2003c98906521dcc4c88647000e25dc39987870f0a26344b7873d1c42206c4ad84c712cd001e00389910ee62622003c989008601040a7897b007e180c2ca889711862d54449885b11de021c0058009000e2424399898d0b8617143a687510dba1b6c0b68952829f09b44c4414786261e520a2c47710be1b4428140e58e62113c17582e281b7055406540ad909e2832055c299052205640a7850b00f901c63c38070815315cc537409790f6140a038c69f182a1ccc3b981290e6a0ca4057869f0942025c0a380a91afa08840558981015a0cbc03840ad815a036c4ea8a450f5e291a06dc309028e0f9c434883111de2d6c42e8db70e9d02b650f89d11442035430187fe815705841f98c2d0156294451589e506aa29ba055cd291062265c50d8bb113a102a604b84c909960b6c00d81290e661dcc34f86fb1afa08ec6e7834901522604310849b1ebe112c30c81830bd502a63998dcf06921bec39a8147054e02a439e859e81531cd419487331c9a06bc06580cd066e30b430d4097894204a43b982db0d3e0e8404b86fb0d02088411d87850152239c75985b104c6040c2cf81af0352032c09d80db04d2311c30f8e7481531ccc05782dd015229145218a49092617e45d640a98652029c418889310d2049c4b040a79bfa0ca204bc4bd0df601441d085b90d3e0b6c17d8ac30e6a1ccc340823b1c9630ec09c81cf066e311c63c8b750d8e14ec4e5843480bb239426b86c680b71cd450540599382016436f89b100b626d40d289a70e660ca44e283e700ba1dcc4e4405b8f0a270202cc9c100b6025c0ad89c500b226644e080a902521cd44d0899d082a0da41f38488812f27243b989c081270e6c17e4083812e01f2040c241012501fe30b8adc80bb02a405685f31a461d4202cc9c10156016402dc787134d0166194807f0102016c041805900ba029c4dc8251063a0dd41f38bb510a6)) (q (ReplayFast.packedGroup 6 0xf9c1f68a1b13de0c241b5820b009503462f988ff11de216c3a687511bbe171415883d1027e05b41e48211051211440c682ea80e317cc07b876107a223fc42d85c5027e0f2410884f108a1009e3c3849d0d3a017426980270cd602bc3a5873504ba05dc4c0825303fa31a425084b7182a007432e86770f9e19f447980d11b222e9a02ec065015e1d2c3548329063a087c4c0825300ba051c3c3817f0b720e840288071169a197406388ed00361dfc42c813b1586376c6ce86eb066e044c20441478f0e017403280af043e260412985f306520c74354817f0b720e840288147155219720a3c147004a0b9414c8d0d11fe13442668874828f1cac74184d711ca051a02ec329044a017448088ff11de2fdc3c38a4b1436098e323856e80bb089403280af043e260412985f30652098c17280af0be6098c3b086e90eca0c7435487871efe191c0f083a100a2017439541e183c2275426e8a1a84c71e1c5a442258b5a1aa4283421f8652019405781611a5223fc10f82250be600f424e86de844b02bc3c38970843f019419480af17ce23cc4448d2911fe22a4449831d0d52009c4b485630b46287a10dc5f3139e28043898a0483c30c745fb84130ab905fe18e80af00ca009c38d8bf71c4215744768b8713b101963c38a490e6a28340328ae71c3d01963b98115015e01942d8817f098e288a0bfc735141a29241848369103609d432c83c280cb1cd45068a4914ce009c032898102c234a469b406587ce24ec1298e1f082211ac07b80d10832105420b88931a2a1034051405b87c20e6a022c17f03c1006639987850f0e29443b980450e6a285454d801900b604a403882628033011400c87730bda2c0c778405b8032086c4f285b90f0e1dcc54d8a8514a2011439a8a150cd61a8c10f8a6f00ca28fc4c0822500b5087e10d89e50f0e1dcc54d8a51008a1cd450a80191b86087c131cac10eb228aa112c4d303fa02cc58d82d90c5a23ec68a804e84371e1c3b98a8514a21cd450a826308ba36ca022c78507ee089453786df0ee62a1422e805b151a191c00c86a315360c7414689fd1e3e1a3c60c848d008a1e1c528875903fa086c51589a300be0e3c03940459296279446d80d51b6a22143ff8aff0f9212c47128044851b089453786df0ee62a1422e805b151a191c00c86a3153607f410d89a300be039c1468a2b0eb23a32146c40b168d089636f8773150a1174546864715360ca43c38a511b661d644f284c71455086e48288ad1202006405986370b72045c4f241fd912620ec43289010afe1604246849681672404059890483bb05641e4410f91fe216c48088890b0205ac2e240bf8a6a0b6417540a98afe22143bf87c910b214d416c80a30b8a02fc2064019893e00641c7810f00ae02a42d8810519ae2a7466d836115863912054c21b044a0d5c5308773153629bc0548baf175a2a3425084b8821f127c0948a8d0032089424f8a610ee61e14542845d175e131c53740198ee6127c1ab8a611536252c4f280550e6a2854087801901aa160c442888b111e2bfc56f87ad02522a342fb81dd0c8e1a34186830f03fa0834191831f071a08841d68673094a1bdc3c382fb051a294440c81bb08320bda1c6c38d1261086e39a8a61043627f43498ac11862285210dc49f0252127c1c68ac10ee6089402d8a6115362a3410d868d1d2629bc1cc85b1020a336c2f685c087332984546868d0ee62a6c10d8735142a127c1c6835713ca015406a8583110a222c3528aff15be244c1cc81dc844b127c530898102c21cd450a830b00c227f478f8693044a29843b9849f00c227f434987351e3e26040b08a1506161b7c1ab8a9b078a29447a9837507a623f46cb8829107e2b7c1db8ce704f61b3c22343c58f121dcc24f80610e6a0f12030c6df0b9a018224fc773153628ac1ab849f0abe27f4038806109bd157e3b98a9b14560d5c2af898109bf016c3c384de844b2a4c5608d710449157e1fb8251093e1dcc51581610c3229440b0831d0abd18661b5830914c21dcc54d83d311fa2eec4118ac1105e265c1108642893f28ac1fb8a8d093e298226fc78514a2137c54245f7951a191c6bb45a988da09b22a2c5450d9510de0358882871306d44d5426394a21dcc54d8981199205820e7c2e10bed009e3c3802682f701c46a34027804e1dcc650412782f60082056c0d101ae16a2013c263002a02bc4c08161004e049c0e786a50dbe1cd40568d29106221a41108d7d00c1009e01381cf802a02bc4c081610e6a019405640278252009a089c051119204e40e78112849f1a9c2bb84f48347093c3f78436818f1304063413b834606ac09d434b8e4612ca150c6a70695094e3b9805a82cb05ec196405b807a1e14539403d99ba016c53d80af144200f44f9832904a61e1c523404b90ba012a02dc63100b6337453d84c713b61cbc194405b867a29940b28a5719ba124c057893714f60a8402d4165815e29943188ca1007a1cd4194873314f6351c0b0861907121f940738d0f11262194477865702ca160230cc631007a27cc49b8a470dda018c5fb85b90d1623cc47b80b3911220ec30c403d99ba29ec3c28a730e7a276c35287870ee6291c3bb8a750e6a282c5fb88f311ee222441d88ad0f1e295c2dc803d01651e3e66e8a7b0f0e1e3c52347778f0e291c66e8a7b0eee295c3c7c05b0926) (ReplayFast.packedGroup 6 0x1b042b384bf1a0509361e6813f1c9e1722105c4e50ed631920b2c54304ba0594272403980321dc454b86cf0ef206ac00a8e05035e2a0c3a688f7115a23b442c88f310760e9463c81670dc61bf43568a6d0bde05842e2813f018600e43d387211ada082c54586330b161474257853e8417006450985ef14da2a5c17b867e807300643b88a970d9e1de40d580151c0a06bc541874d11da21642f785c5018604fc0b08a6d11ee22b4479883b111222d41d28c7902ce1b8c3568a2917e20c244f18a1301c235b41e4844300722a2c63b8d02807300645368a8314522fc44f185ef1706297c105868f13f636ac01c420b863e19820d5c0190ef6293a0d3c2070c65067e35380510b6a37c20c7c0191452069c527416980322dec52f40ab831602aa0b0c019002a06bc2f785c281c700643bd8a4f0dfa297c5418771152e038c2a18127947a0f5c3a8816111e5038e00c8771152e0cf43bd8a4f0eba251c2f684e50ed6194c163854913f6284c492875117b20dd459a88f3038a06fc42888a90f8215b4319856b05ba0b6c136884907b2109c70d40238032284c3b886fd0ef62a5c3bc8a4f1506278c01181c70bda26b2011c0190ef61db42a1840b147a1de41a040218032038c00a8779024a008c010870b0a8617b41da8105152e281c5418a4f0872278a010c43f002a0084093892f07020cd43d3869f0356139438a801a824b006439c40e3803210fc1b280e3140e2a5c124844d0dd604fc00a81af0e06150c3a685ed00c223b2071c019087e0d7c1b280e318ba08e41e8833513f6284c105819e81c7049421f836501c60932092c019087e0d7c1b282e1078e0cd439c40218dd600840b440e3887e0d7c1bf873b06ca08e414e826704d61de40c782b909ca038c2ab8124853b36946398686831f006439d8779087e0d7c1c5837f06ca09041b383a5067a150c3748709003606341b58925003200540d7875d152e2a445038a8b149e2a0c4f1874f17d6071c47a8489119a0b441c1818e80ef1dec15e872c80431bac14e807700410dae00c8a968107020c363436991e21d5a0dac1b50362176c3eb80ca86b31d0c2bc4357852e10ec1fc434180322a0c52789e314262a5c1bb8eaa866f00540d742818d720a0435b43338bfa3022194c49907fd0446480811117350c8e14b89210a5e263a18fc4770a3e14fa188c1cf1db60f2a17cc1890811049e0fc812718b90bde2508798817f31d403e40279afe02fa00cc02700310ac60df841908c502be0578a9884b70f4474b84690a36071413642078512383a0acc417133e18dc677845b05ba081c12d4131820a336c2d284c9187e335c1b2844d02620d640ac8c368527152422281050c4e0cca059c0b30a010a3618782f881030e1404042758c4a215a12ecd950a860a5c2724257803a3872129c63f0e5908ee18883d7186a32641db82210b2d049e09383ce81573c5c28b40838d8a0a5c14880ab003614246068082844b10ac314421f8db60a2210dcba51db216ca0d7c25314f105ce0b983f082d3049c1e340e3887e1c2442280e3035e05a2003c48d0cb6001c46c41e18df61cb20c7c08f1095056e0ad8a2882ff191c1d682d70465056e013815a82f722ac4798901181e18cc3a687510682149421a417791de216c58f416d964a107a0b4c2b91c520d920b0c8891a0500e61ca88c918be16bc073803914d9051e2d384c30d322e8c317810b0b4104ee2e586be825713e42e14129838a2f62089c5351afe0b72059c2f910ed02c6394812a80e32c240ec406589261a4c4b640278f0a009a030c8590b89009e3b980268097240447f8905111222b45958112804f009c19e8065015e0ca402581611302094c2f98787016601c434b8061110a229c4678adb098e290c52285b9016101863bf88590eca01843b040b38be62fdc1f388ed01ee1dfc42c82d90a6a170c2e2854b05d6073401e8e1e80e302bc0b0898104a617cc194833d149601c444288a7119e2b6c2638a43148a16e435180b183fa095a038c5f30efe21643b282d9112a17140cc852280c30b642e185c50332152c291405d8d2630c2025c329004e01946948be711fe23b4194830b0e6a02bc6a38c6b11b204a40308c2504a61ab42f98647085d00f605d816b0291009e3c38065004e012c01e898102c21b7c39a817b0e81012e02580af0be6017456d888510ca222442c88a911e6171431b874d0ea2063c158876505b2115c49583fe80bb287471a8a42809723fc47787511202222456d8a4307ce0ca2013c065015e009c36f82530be601c43c3804b131635a45228a4b1256117a025c78700ca009c05786df04a617cc269804b11e623b447b877f10b222b43b0876505b2170c2e28f7f0a96066432382eb102a0734061814900ce05a42a2863880971e1c038806500ba009c35180af0dbe094c2f9874b0ea202c42dc804b01661cd412e404b815e1d947bf804b065102c603280af0f0e01c40bf8735016104b625682e2822718dc0e3846a81a31dfc42c8dda80e3019402e802700e203444fb8a2513be0ca41b9820b0d650346032805d004e01c439a864700ca009c05786df04a61e1c0f0821a80e302bc36f82530be61d2c3c38735047605dc03886f70dea0344016892b12460a4c48f40d18c8e17cc0bb80d10eca04b4025875111e6205418489eb14361a3c031404b8c8e)))) (q (q (q (ReplayFast.packedGroup 6 0x17bc04c8d690aca008c0d7807707d200e403c851b0a1a09b40b18a8b114a117c04bc99f05b20b7203bc75117b223cc47681c7037e222441d877f169616042c78d3311f6018e16c840c807300644a38453124a0fa478c840b0eca22dc4808905111222b42bf8ac90c6613542a082068047003c05786ad0096267c3b28023085e23b44538bd10ea1008e00c800f015e012c4a38260802b020c488400f80321ab400a81af0dfa1de43b881ab007201dc011800f128e2a0c54b8a8b14da17bc04b8baf0132024424380630afd025e00c8015035e251c5418a97151629b42f7809101322ebc52f86a700c615fc24680ab115622a441d88ef10b62c643aa809702c102ae00c89470c662f1c2b489e308d6014444984e709dd018e442886511121f2445488f3163218cc3aa8206801f006400a81af0d5a251c5418a97151629b42f780ab13f602443238099175e1a3c0318ee104da0a9c23a87e310e61f342b280b5016e003c442886515fe1f2445483b3034d003e00c85ef150616042bf80d9091a2f1c23d800e818b170c2e4819b1cb902ae00c86c50a2213dc0128a9702c20ae44108083088223dc5f4409987d604a2048c6db1ca619dc4548d3e810b163c0608d2b103a20842e2407b80322a2a011c01900f601dc3b88779035600540d78a97010a02ac04c8a3d0046024407140ab8032114c492875111e6284c54586470ade28a204cc07b0dfa150c1ab84e4810b006400a87790ee22a5c03d8077035606bc0428a3d167a23cc4448d0300322a5c048c01909a62a0c51e8b3d11ee22b4479888911da2a2c323894708a6188c23389e30d0632a42bf8581038e2f1c24680d3019e03b431e85f110fa081c16e82ed04fa0c5c101822d03e5021600c807b007206ac22987710ef21bf400a80b515c6067404885ed0eda150c220809914be12fc2ba8625010a1694212856703be03147b8850900fa35b40c5409980321bf404885ed0a8628a403b831d0ee22a5c545894700f609440d588af07d60fa43be86db0155024600c86fd0ee21de40d58039152e02442a18a2900ee1db4220831d151601ec12880990ea21d343aa83eb0db600644a382a70a7a191c54180ab040e18cc25688aa8157191c3468e71185e0c4c270409980322a0c47988f7111222b456d8bc714be278c042c4bf0109024600a81af09ca082c14b822707a21b2409f875109ee143c2e3407b8dfa01ec048883900321de4541801901221bf43b881ab00ee1db42f680990156152454b8a3d057a278a055c01914260064229836b1e4a23cc3e08aa71479026600c8a97003228f44fd841f16fa2cf2048c07b00723c4203dc01900ee1bf4272876d0122026400d81b100f6138c355407b8dfa024401c81ab08a600540558e7500f614a418340ab8dfa00e43624099803201dc01c81ab08a61bf425f855b0aaa1aac364872d056a1b62048c6fd09ca1db40488099088200e40d584530dfa1b14275812681331bf4272876d0356114c04c86fd0eda1dc43bc81ab01561692093c5530db102ae20581268123006437e84e50eda102c03b80390ee21de40d584530e4e1aac04880b50156138c093c105003227ec4f1837b049902ae272876d01330264224409180321aac272876d0816114c00a84e30b3a02642d781df003610942b3851102163dc4062844900322534288850915062a5c4f181c709120f44055407780721bf400a8127016a248403b8ae309ca3acc0b285431b762d0203bc01900721bf409380b5010624840a984f70ee21de403b80b11aea1a6c5a0824b0f4e0f4454b81610a1e1d4203bc0190072049c49086fd016a054c0d584530ee21de400a89b701221a645c9835b097a11042408e7503ba1db430f88df0a5201dc41681a904d2099c12785bd01ba317a058c0b10cfd049e01c815309ee1bf436387710ef206ac00a8127160e0b840fc807b1cea305434d824b04d60ae600c8a97147a05842878b3c84d713943b7876c824f00643b881ab0122049c54b4039802a1b9401c826b0e4214bc6be8b0715e909ae01c87710ef206ac13582b9053a006454b8a3d13c617bc15ec3d709f90ae600c87790ee206ac367803904d60ae419e8115128e2a0c54b8a3d151629b42f7874d07ae191c7298bd911e623b440a8669112606fc18c858b0b1e03d425782fd0fa90ae600c8a971516053c3238e0484d7006401c86cf0ee209ac54b8a8b0e9a191c4768623003200e451e86e50dc61b3c0d584530ef21bf415c8a1301c6252423389fa8573041400a854911821dac58386cd1cea1692135c0190ee22a5c00c8015035e1de40d586cf00720a741358c7902ce1d3447988f711f2222445687ad128e28f454589e307ae071c23286370c7a1df43418ca90be203b4103887d05e20b7214ec019150509ae00c840b0ee21b3c54b86fd0eda17b472988a900320c6c0d5425d8032037c39c424d80322a0c54b8a3d1d56278a01cc019074a31e40b386cf0ee21de40d58015035e1ab45418a970e9a23cc47688f71076216445680390c8e192c545824d14da17bc0b085c504ba1a6452f8d2b0ada14fa12ec0190dfa1de42f78c5b14d9093600c86fd002a00e43238a8b15c61c840b2c3231652006a01cc0190ee22a5c00a81af0d9e1d34476885911e622243718c790dfa381401c872502ca28a41848a131ada082c3b68441049a) (ReplayFast.packedGroup 6 0x2baa05dc2e7015e02ec03d812701b201bc36a8649102a240444e80af053a01bc03d8019199617f42ff85f90c92217445f8815119605043c18079082a105c17582e3101e20440b5828703d200445aa89930d1a12ca0b5c2eb10be19245758b89002211e45ca8b550d1e08ca0a0c29d0be6332a05dc0d900de0b9c0a0829d0c92183405785f30daa1b4c32484b70b02205444f85c502d60afc3f480ba8333341400a80d5196902ee40a889f1202170c2e286af017605240cc8768828301bc17380af024e1b543698649053a12dc0a0803902c6205445589010f0601e413b83310b521d820a0c12701b21594173873705ee102c0a0833f0f06037a19fc131020a3d6c18d41418e6e0d1400a878300f2050406f42f7824e0b9c057806f0daa1b4c14e833f10a624043c1834682830d5c18d81410fb221945ad82f686af2d3421d824901320d721a3c079068a12dc3b18b4f06821ba437981bf04da036c6cd4341933e0c7e236876285f305741e442f781aa0ddc21442f182620a1618d87071cb50a0e0948b1482830a7400a809b01ce00d206cc06f05ce02bc09386d50da6192414e82f105ee17b42f985ff0bfa1cdc17c831f102a0d1403784b7107e232c06c83b706820f6c2d440d9868a0e9403784b705060a14175828901ae0f6c06c813f028209a40d4805904c211cc589878301b6223217cc0af00de192400c878305f10d061df86bd027e13dc0d4433f8c92205219ac0230b390be603c8caf17e90bde037812705ce0bc417b82f919690c8e75a8eaf0d360904398810d06e205e4762810a8637093c105801a860f364c5e342f985f202bc36a86d30c9212dc18d83070de21bcc1918039102a228c41f8b1d103e347c2c7828907360bac0cb83be86470c7c191878305f90c8e3248950860f02bc18f8306863702bc18d831f881e1e0c03c431b8d620c1e05786491cad0bf614e8079194623f400a86b50121017635a8d050122017402542f9815e19240ad841b0e6e0be43588e5685f30d143c1818582b6106c1d28079030a25c217bc12700de19241738737068a02bc00c85e685e30c2c65a41c580f22f1c14e41bf838a06fc2a740db868a036c05b891d01210b9e3b8812685cb12bc2468bac819f033c01842d1868a1cdc16842d7910e2f1a168c00f024d0af65b087508573056c1b78090856b1a6422a42a1848e115214cc69b0482133a03fc07f003509f646082e70a91075e0eb823b0c89003633a82d70466003420641fd8c0607f2083c68f020d020e05a808284d70e0419f41af8bb206ba134c5d7035d099e7af81ae82bf057c0d7415582aa06ba132c5e5035d055e0ab81ae82bb05740d742618bc606ba127c621035d093630a81ae849718440d742438c1e06ba11dc5e1035d08b62ee81ae844f144c0d7420b8c3a06ba101c515035d069628681ae8153180c05441078022041a0c4cddf0485016e1ef805a80831a6402040ad83122262016c02d01590516293814481d306942764001800203a20fcc3810541032635080c8806300c4285402f805e13820fbc4311cc5031e34c80c683e70df472841df8b56099203fc5a700fd062e7408389031506d62e981ae835717540d741a98bb606ba0d3c23906c506761de82c9047a062e082838b06c106161e98cde80330064697416d803205b20c0c01915c9059600c861a82c700642f741598032188a0a7c019029d026e00c809a80b3006402c40a78032029a0a9c0191ac5052e00c8654827700642ac412980320602093c019140d038e00c841e81bf006429540db80323c3206cc0191e6502de00c8d58815700645b9409980320e8a048c01913f501e600c8a4e80df0064548406d80321e32025c01914bd00e600c8a6c804700642df40158032278a004c01900462a0c54b800f015e114c00a85ed0be606bc00486e90fda19540fb815d0816176c2eb806f0a1a1b0c26283fb1249002600c800f08a62a0c54b8023002a02bc2f981af0bfe17f42f6803911e623b447c88890f8220cc43887ad009628f432a840f07ae002403c813f068e176c2eb806d0a1a131403e816701220bac16386f7059a0b4c00d8a8b08c20edc1b3814f021a2c3a048c1cd029602ec2c04079803228f41dc83bb06320c5c169857f091a0162036c019015e28f42078a9708a60d1c2ed879d0bae1434262807d01be036c6e788570216006c514818f089608ea004c019152e28f41eb800f015e103c54185f3035e17b42298a131a8e3ccc3c88397027e278c57285db0f3a00242e6810b08ce2a7a025c09100da1afc03c804b098a0be41e4406d816a316414c84eb02ae0f340368e9c80971afc03c84c505f2012a048c13b0b96131403c85db0a1a3c646b6804a80f3055c1b4815e80970d1c108879d036a006a01cc0191506003c05785f3035e17b40118a97128e2fdc59e8751142615941f4813b0b9613146ef849b058e0d6400d81f702ba06140da4015801e02bc3568d690aca012c4cf87610eca0b6417286e908160054047809711aa1be401c851b00f20f447458091035d01e63a888f311ee22244568ac90afd00e600c88fb14521d9420582d9133e02644a3826d07d21d445ec88f311ee071c22c83a9115a278c31981051d0215242a2836513f6284c348822102b1005667788a911de1d343a886cf0029008e00c8a83152e003c057894714da)) (q (ReplayFast.packedGroup 6 0x1ad40258065012109d644080ec84e3216c2c0803d0b890266687858b01ce12841af821d0131098e098833f06ae0c6a098c13101360d5c08685710036344c26583348473098419240a9853a00e46d981fd009e124c054423781be1d8a119c8b310ca217416a86668437090c1de41f18c0a151c2e141d184861672078c833029e056c40a834d0c9a192c07841a3834600e20dcc43b0b6e1c3c265821b0eb506c6126801a8347389400a41a1861a0a32047c08f197d06060d2835b035d059e415868082cb2f1c00a4095842608e404a836104de06c416f844e82770ae403c4111834238aa079c3b10b89028611381b4813f0a1c037804b02522de40324093850e01bc057807b0032315c3278f05172a07fc35b86130bfe0b3c23c834a80bf02ac36340438d761ae43788500807702841a08163053a00ec19b80af02ca0604182834504ea03cc0ad83670086014404f86a705d2024c145872d046e1e0c2b4857706d6017c0d1801880bf1d8415d89050aca22b474c863b03720f52021c1f101420d040b1803b066e02bc01c815b0096017c37481110df601ec3b084ab00862402088c05f0dd202841a0816300760cdc057816503020c141a280f302b608cc088807b0ae21d8447f88ef0f060dac15d874f0aca0f440e841118cd60b0202fc1f101420d0401d8337015e056c0c0805f022201ba021c83b177a010c2c94111868a1e0c1b5803906120a7425b88150221017e13a81650302059c1a0803b066e06043c1836b009607c40508163053a02bc01c8345096e09d40ad8165095609c434582ab027622ac4798901181e363c1aa805e827720ec5de813a83e302841a0816300760cdc057815b068a0c2413a80f302ca06040f8809f05d2024c03d87ef19961b1c03741f184ea05940c081530c8e02ac0b3c07b0ac21b12021c3430cf100ee0c0803b0f060daa01dc0a10302056c1a280f3022a114c3bd80af06820a7401c8603096e00ec41d85fb008623fc48288ef1ca622b46388d8f0db633ca01dc9010072180c14e8c6d007504ee323867506861652050c1810ef606043c5836703020594079827505e202840f8807b0f060dac057804b060a0d1425b815b053a04ec138868b0c8e0ccc155826302ce06541b18c6d05d60a246c786dd041a304a1b1c27503ca06043c1836b05e20d14079890111fe22246948565016a215c0af80cb019a04a42c341e584061b120cac4210dee08c43ba416798e223b43bf816708421d220b3cc7111da1dfc636864711e622d40b3833305d62bf440786ad03ca0b242b2841b0329098e323836b061212dc1318b6118e1098e2f9864705560ccc13188f31202363c63682d90a9d0aae6ef8aa1092109c618282710e5907462168a1082771e0c14e836b0dd21fb437f82bb03a2040c2b2822508e20f4415581b702ba17cc09d42ab8bda04ea138c57d0e3a1b120f8c3050d361e2c0d5cc150c3e331c0f040a1815e03cc0b2818104660d8c3c5829d03561e0c1b580a103e21ba42b887070dae040c216831b04e107c60c0816506c606ac34d88e703e2089438b8bfb055507c6265867e8143074405041ab8302059413a83630f1608cc05782f102b6159420d829d0d360c141a2878306d60aec1ee8ed703e213a4374813f0bda1cb42b0867f035614cc663436385e20b060c0806f00f6193c119804b02b60d14184812905810bc60b28181060a0d1413a80f302b6027c35382e901260a2c5ff87ef046e33c43bd8783015e0dac74186c700320bc415dcd291cd1078e2d581e284e305740db40c98e1e0aea050c69b04e1027e064809f01410b2636284eb034a01f20f1c2c903c50d6e0ae87ed010509d613a81810f060dac1acc6cf1cb10d56210842306a90d063c5818085831a34615427586ce05940798181060a04a402886a71c6e0b0413c40f382b609d41a240f181e603c402c43318c8e01ea15dc2270d8902c605882bb045a06d2193c227049606d2192c1a503690ba604986a7060a0ba41458705019102863538305014215d4386828a8643055c0d741439d2e0f22030c14300c215fa00bcf7b002d0bde0af826885e30f1c2b242e78d26357a16bc4c909090ade30180f6845b08b411d807c802f005c00d42b182ba09341344287803a0dac3c0802c850b04a42bf427586da0052119c78b005907ae2e1847b0c6d03f60d482690a5a03f20a0c01b02f2378c0a041cd96ce0a145b4417582c6332a0b5c2d70afd053666d859f078209d20a0c15f079d049e01c88ab114e20ec3bf8b4b0c5a036601c816300c6163a06bc5f302f502ee2f9884d0ec101860308884805b049c3c180bb01b2159403782e7015e049c36a86d30c920a7425b8079028208cc184830d061e056c0a6890111fe241c444883b177a1ed43d68581064a0c9c19080d701aa00b4158846108c60afc15b826d0062005423687d51026365c07a8af90d16343c35e803909fe13ec23c82f1037e01ec0f58b54829b0c7403c84b7113a1d8c4cf8b4f0eca0d040b5807b0de606fc2f9826d039a0d1c06b83e5029a05d44284233996a049a0f4c5ed013505ae3b186f3133e2d3c1754141815e01bc65a8079053a12dc186830f0832105c0a081bf05ba0b6c13687e91a3e035c1f2886511121ef4454814d0be60cc20a0c6f10bfa1d8448088ff11121ed468f82b704da204c176828709f6) (ReplayFast.packedGroup 6 0x3dec00b893d048e006c02381b3006903d604c857b0b6a0e540288a5509ea14dc07a40c7813215ec34c85b5072a014400f8dcb018e12f40c280dd0269061e0f083030df6174436341858ae23a8400d41818d3235f4123803f182a12f40238179049a099c05982690196061c63c4179813209041bf82b482eb19740b9c0990d320df41508c1500a600fc25e804703e501ce6e1807282e30a4c04c40d78172035a0b6c0b90ea205cc2c0416b843605ac052823b18f105ae2d384f303a2028c3f684bf09763d640854167832603ea0abc2270acd052e2a882cd000902e618e8098810f02e414b808681cf039c0f44143852208b20a0c2b1064e006a014c4bb097e10cc014413d8b5618ac25480a2826315ec0cf40f984860c9c0da8ab9040616940868bc3021502b65a6831b0159027659481cd044a050404e824f015b2ca4112801b02ba06a413480ad0a5a03e205fc4eb017d022e04581bd040e18e2093cc790ac102e676183110d121d6c7628eb3044a0772009c3050d3602e2004c01300110496009825c8043004c010410f8026052a036c01300d903f6009836a81f3004c2f540f580261b9a06dc6dd043d035605483c90422089418d82270351033e17f82528183080c36640b98d9e06ac00e40b78f921dfc3018b1b169618b416c808e81671bec2bd869907c502ae259867880ef004c057829d06d6058c03b80388153055c63c835a814b090c2d3857b0c8a09a43c581da8147090c2cf40998026049204bc17902bd01f61218d5480e7014c34c84c30fba07345d1824f04ce03f2034c77b015d019e1c286b500aa2dba009c7830025017e1c981d501c204f202eccef0c6618dc2a28067069d013e2198016807700ec021c4330cbd00ee26c87a302ce086201ac203035100ce30180a300e61da2009c7710f02004c01a803b0e6e01e40578345053a12dc356804f006615946a3839f0616173447f833110b900ce2f983a500ba23fc4828033008501761d285f30a6a0b643b2804310a222a467786370c66025c22d854500d232a444280d108b2096a021c8651a3a010a027c5f315b6221444588650efe2b7c454853505b233bc31b856d085e06fc323868d041a2bf2021c8650afe12346c68617005900ee01a80130dc21e0439b8079053a02bc0ad83451c6a17cc47f875910b602ac6a985c2806b004c3c08079006a1cdc1a28043009e159418580af081e00ec03d87650c8e32ba021c781053a02bc03c8013006a013c2b2840f0e6e0d1465180150bda058c66d85af0096013c2b2830b007639c403d403b809e01f42b24035815e01e400986e10d5a037c0ad8737068a00ec1848035008615941e98765030a240447f890704f61f0441e87ad00be256467582a91896088c102404380261b8402e80130dc20d6c02181431e222d4a01ac15b0e6e0d14184803b01be02bc3c0829d00f2004c2f681630bfe026401a807b0c8e010c2b2816d07a6205441f885312020edc2308bf505a60a941f78dfe80871b841ad8e970802010a01ac0130dc21e0437d80351b861b1c36285650afa351c34d8b4d17f61cb4181829a813317b411c407d8b9a0eba027c6e106b6013c02ec2610301013e1968e9707920f3421e8291003601f411382650641010e11c826904ca01f201ac0130dc21bec36281a503ca0d6c49080b505923a5c1e48b5304ca0bda019c8ad0d0500b6432827080271e0414e8013015e01bc0a9802d00f200cc01a403d853a01e40e38307038a05ac0f580cd1152121c09484f710b60b5c34c84c30b8a2e8c09f8718806b17cc03784b700f6006446b8ccb16f602ec48088ff120a043c06188890f6a22b4654857f0706184c3418633091a081c0f7827f00b100ce3c0829d00660cf405785f300f212dc3358737068a36cc00a805d007207f42c58085006a240447f88891b22216c56d858c806b0a742f9899f0ec20b6437880a8806702bc2f98079096e037c0ad87650ca2240447f8905111212b442d88ad0b021f9c2e286830079004e0578013003201ec0a9806f0f0200b414e80790056162439b834500860cf40198015006a17b41058c57120222d40c584b5012100d60828cdb0b4a16bc2508e3f009500ce6da803314b6315a019c5ff0bfa17b41bb81c7061a00d420b889d05861fc448084f707ca222401981b4806b0c3418782e300b21f4c24680f904661f6401a4043815e056c2dd823680670994130857f0b0201f415180ce80570a7425b803902c605d40528ad3114a030448088ff111220ec3da8ca90b16184c35b84af03de02ca009c13102a601bc3c0802d015e0a7403c80130e6e0d14146802b11fe0e1c3b285650816098a015c8b310ca2d6c42e8d8d04660a2c68f830f025200c400a819906ee360a009c66b015e1e0414e807900721cdc1a2828d0eb2004c44988ff0c5a343c2c587610eca0b6425086e90de2102c16d80db043a02643ea8091022a03d402780b90ff9004e01c8079053a36a43ac84b7116621945ad87b510ba36341198ca9061e123424982ad00620684009832f05da0bec3318877118a200434a8043016e0bd413f8033046a0354015812704b2100c5a5880282631e040b185ed02a601bc057829d00f21cdc1a2828d02621594207817110460bf2146c345015e01e406f815b00760c2442e88d910a223fc4428823055232a41a3428b88de))) (q (q (ReplayFast.packedGroup 6 0x43c6b48b3d0dea182c47988f511da000c40a866910f60c641ce80590a0a123423e408d81fa01e403d8091058a103c1eb815b0276038c3a2883110661bd441e885302a2312a03ac1a103bd00362b2802900f201ec32380af001a0054046815b00ea0b2c01c407581fa00a4006808d031e056c03c856500b601ec00a807500c618c4057840f07ae162405d809500961a340ca810f014b122437a81bb000902562bd80a50d4e032a046c0fd00f600a4006807500c601e42b2805b012a02342f680a70252242a053c57b0d4e029c065c22d021e1b941818ba8814f06a419381b504d2080c49e80a7003608f41b040a7835206b40d38266811b023407e40958352003403d802900ea018c31880790aca016c057858902d6015404a80a7019608b408786e5035e0c0c37486f50dee09bc0f28005047a0cac0c6844e819705ac121813701f209a4101815518f1029e07e802900f21594046cd69015d01d607e80af00f215941eb8647057a1d4418c8317021e35a447986f50dee181c444807500b1003607e84b700c602bc01480790aca103c1eb807b0c8e034401c800d029e0564053881511da182c304883f120238746f283b705de036c16982ea801b03f408a82510c8e0cf40fc804b0d1a12ac7a588a501ae182c006831702fe036406588be801b191c3fb800d0119036625b868d0c8e08343d4817e81af24fc1c340d181fa018c01480790aca0f5c03d8647033a053c15e40bb81fa01e46b48564815715ec353801f00a213d423f8b7516ca06d2054c1c10911018e01480790aca002402dc0fd015e0a1c00c8e5e80531e2c07e84b70052114c057829d00b60e940d880d1110a23b43a68ddf0dba05b202dc0fd096e00a414e80af0be6114c03d86470aca029c328808b0096016c08a80a90072117c0fe88a51a1e0214635806280b712dc07e8565053a17cc323801500b6035c07b8815075602ea054cb330415022e07e84b715b6222406b405b896e03f42b285f30dea1bdc05486dd0db6022c02d876511fe241447788ad06521d4202dc4b701fa0e6c02d81c317b102a607e85f30c8e1d3472988ed11fe21643b280f311b1022e07e84b70dba1b6c05488ff120a23bc4568d670116084a054c0fd096e1b6c36e8c6b0eca15140c4839b11ee070c3fa409381fa02bc037801917b500a63c584b701fa02bc03d829d0052024c47f845f11de00e406a865c812706c404980a901aa06fc3e58038812703f403d806f050e006432e889d11ea102c4668191078d00a614e807b0c8e02bc2b2802902b6053c060809301221a3c05540c19ce2012a049c29d0c8e134c0248015018232bc20d8c6b112a1d8c37b866f00060b74441809311e623dc4448833115a265c1a981190236161c24a80ec812703f46ef80928183191c055ccaf01fa191c7a5819518d6225416e8b61012703f425b8d6719b209b2014c0fd096e159414e845300f6191c057833d005202446b580930072058c22f817b102a229463582d9111220ec18c83170692352c06c409381fa01ec01480910d1e0a742c480ab00de197447988f511da2ef4466877f1bd2024a055c1cd015604bc2198701042232cc17080c1094d00a607e856500f600a4025877d050e045c01c8163175d045e0fb812f01571bfc09a4029896e03f414e845300f6191c0578049002a00a401c816308be05ec40a8765022e0e9c5ec402981fa134c0e6829d00f6191c0578589005207dc18d812f0a7a15d4093806f050e006432e8bdb19ea23cc2ff840b083a2ef41958b6b000611cc1108867015506ce3748216828709dc2364141828206cc0a140ad8d3602b20afcafb0d6d02d634d8243026e0ac44ca857117f60bda043c1b1010602d4043415d82ba1a647448229048a12f40af421381b60baa003c00705c502666f780dc80bf017c04c4095812a026205cc0b905a1084677d809882f702e40bd420f81720c02106c0b9055d082e2cd809883f307e404c40dd81ba0262103c549013101260248098840b09ac04c40ff81fe0262017c0b9005d07ce05c847483d7173c04c41e99d5e02620f0c4050131077675a809883b702e43e341d781721faa0e6c37d01310716203809881c3038404c41bf956202620dec0b9041d06de19d809883670ff404c41b187ea02620d7c215013106ae109809883530dfc04c41a1870202620cfc395013106661c9809883270ce404c4141845a05020a1c0a9028605060a08098803b1b3c059801c828302a40a0418b831602620a1c1430799062e34c803f087a1c4209ec69b027905060d78141034a199209bc2430369035604c83f501a903d602984450cbd03260648098818f026434d85cf018e31e407a41058132037472581368143092c05040c999ae09f43988c3d020a2ce4064418586460262033c69b10160c14033417d8bda075a006c8c30019055e12581b0826b082c050c227035202840be8c46825f026443f81f2824f1bfc0ab4121809a048412f853a824b09b41cd831e819723bc6b340c98132152446082471356037479d40b18df61a6c05840458d361bec33f88e7169a2fec759831b1b9e099c2cf81b7019609a409786410089011e04c840507260cec06e80e1051d010e04c837d002e032402140358df61a6c5a68bfb182a239c18d8eb31b9e099c06581a9024a049a00bc09906fa032421981f31df6) (ReplayFast.packedGroup 6 0xc006804b0252004402a808101221a4c117806f06b2005a008c0fd001a04a402581cd0006388c0488693045e01bc0218c79007603840e281b6801b03f414e800302ea010447988f7002a22b4006803902c6345a006c00300ce01ca002c00303522032001c0030ef20012003c16302ca0a72002c0fd096e000c19b829d00f6003c037864f050e1d3447988f511ee222446688ad07061df4008815b000a00e46548e19095a2092002c0fd096e007c008815b0006003c143807b053a00143be833700de1d3447a88cd070623cc5de88b511da01e42c480190bea0034048868f1ab62bbc00385e8803f03f425b801102b6000c007828700f60a74002877d0e9a23dc45688f3111201e4037864f002a071c65484ad04e9003607e8003001e0a1c03d829d000a1df402586a7066e01bc03c801102b6162400c85ed001a16bc0cf8051029a00940d58d0d04f203fc38f8ae316c5006607e84b70c9e381418a83130e9a23d4466838311ee22b4476885911e62ef433b812b09fe0bec431840309661bbc1188678802303f4001800f050e01ec14e80050efa012c03c806f0c9e00842b2801102e200e40b181f2802303f425b8003001e0a1c03d829d000a1df419b806f0e9a23d4466838311ee22b4479888900f2193c00a81c71a9632a434180ed050221f437782dc801b03f403d874d11da193c0ac40058ef6000e07e84b7015e01ec323802900f200341d280050072006430180930d5a000c048868f1dc20b147a5805b0022240447f883b11de216c3a68de50b8a170c06d806b05d621ec0cb8503095e1652008c0fd096e00e4301807b11f609dc0ec802705c6128c42f88f311da205442c85c50b86030c281801103b5000e07e84b7005201e40028039015e00643018093001201ec5d7804b0af600341d286470d4e000c15b8b1b17ba0f441f483eb120223fc36786db057e20ec40a885b1d461fa42e2813f01860f240a4818d034607e4228400381fa00a40028039015e006430180930d5a00341d2807900f6191c37486f50dee007c00a853903fa0b9416d800318d21fa443d866d005a3d2c47f850303b219dc36e8030803f001401c80af0032180c03d8baf009600a403c80930012003409881eb18f202fa00cc00500720034014807900f602bc00f80190056024416280930c16182403182ea805701ec0578029000a01e4006801f00de0a1c00c80390056005429c88a500c600bc175406381fa2294143806f0c8e217c32e88f311ea2224466815f0afd00be07e841700c500ae03d802900f2003400f8287000a00e405780191c82012c037802b026216d412580aa8057191c015401f82820022002c0fd096e00341d2802900f201ec32380af0b12007c00a8005005e02443478ee1058a0dec7a5805b00ea1054115807f051209b4175811301d62f0203ac4b701fa191c347805b1e960dec1628ee100ea01fc144826d054e0bac3f188730226181c48088ff102a23bc42d85c5018a030c0ed8011182e140a03ac4b701fa3b84323841909460bac17188f311f20a244088889177a20541f581c101a61f1467b80c3020e076a02dcd7f0dea240447f8bbd10b607c43384031896e03f420c84a305d623cc47680db111221640698585028a170a017c00500b6007c006802900f603f425b8251002a01e432380af005e01d40ad818f01be00c4303860500fe023437b8cf50ec61b7436d8901095a0a9a046c0fd096e01fc17182eb01b602943a6407f81fa0fac054403181fa23ec733890111fe1b74444881511de088c1898de5006215fa03ac5a7035213cc31a807e805f03f4323804b025205a4060868d0afe30bc36e86db1112079c4798de5005d001607e805b0c621624006802900f201ec32380af0282023403782870816037c20c84171ca622fc47f8c57000a15340ff8b550d1e088404881a906b9016e07e802900f2007c00a829d038e01ec32380af001201bc14380190cba024c6f48cf51ca623d42ff8417115223fc466863d0d6e14742a2401f81fa00a403c807b015e016c00f80910d1e3b84162809500ea056c3a286e900321bd407e84b70c8e3d2c04c860705c60bac1448de5014b12b4479409981fa23ec0bb88fe812b016c0068029015e086c06f808c803f03f425b805b022a0034014807900f602bc128819d02b6037c04680950c0e181404c801f08d601bc47f889c813303f4323804b02521a340ca82e305d61fe470184b701fa1b7406d8de507d623cc15e88b5062606f457e401f833e16ac2bd86a7003e01440f584f501fe12ec63c8b75013204e204ac4b701fa06740ad81150ae623ea046c0fd00f60504037828700c72c2444e405b81fa00a403c80af00f6016c048868f001201bc00c8093045e1d142f681291a82056a02dc0fd005201e4057807b00b6037c0048287003233d202dc0fd00f2119c004804b050e1df2006c0fd005201e4057856500c600e414f8063001a0244014805a80c703f425b808d002a02bc03d802900f200340488ee10d1e159420783d70c8e3d2c0318751021e35a447c86f50c0e1eb407d406381fa01ec01480790aca018c0068091011a162400a837b015e0b14318840f07ae043c0528d68811b03f4006809100c618c42b2802900f202bc08a808d00ea00e414f805b81fa12dc01c807b0d1e191c0578f4b00f20b142b2805b0d5a)) (q (ReplayFast.packedGroup 6 0x5cc094804b0b9a024405c80af0df61b6c36e86d10d9e073422980010cd61e2c0278087053a14f42b28adb0be622144458865111201841f9877f10b221bc45480db073621cc46887670b8618dc3f980890a06072423c82e680030cdc057800b00f2004c00c8015003e00e4000815b01be00140948025009600e43188337015e0504013800d0121001625b801f0072006400a800102b603bc005818f066e037c03c80af000614e40098699000a006c2b2814100de054c6fd831506260084017802308da0bb448082c308f235ea010c0df02b602bc47988ed106620ec3bf83510b2206cc11b401b81fa18047ba400581fa004c2bd80030d32002c3678287003a05040c34001800a0244010809f01fa12dc010806f003200540058079003e0014048837b066e02bc01c853900561254000801b11e623b447c88890efe1eb40b787631c3616a200dc0fd066e02bc00580790006006400f8039002a14e4009800501220dec01080290aca15ec34c802b090e03a426085b7097a0a1c3a983d107920be404b40018016004c00c801f000a15ec00186990056121c07484a1091a00840a9828700de00e419b801500f202bc20b801b11e623d4476883b102a23345a5858b0b221d7c00081ef0d7100ae07e84b7066e02bc00580790032007c01c80150a720014048837b004200a40a9828700de0cf4015802d005e23cc47c88890f5a05bc6548e1b04d900be07e84b70eaa379408e826c805b11b43b18901116a222440a86670b0602f410081d6805738c400dc0fd096e102c19b80af001601e40018019003e00e400a8539000a02441bd802100521594143806f0eaa1d4c08e84a307a214f42ef83c905f213640ae8249003500a607e84b7050e01bc12b840f1cbe23cc47a88ed11f21bc444482b30efe1eb40b78ca90249008600c8015001601e40098003030204a4010804a803f000c00c8015002618c419b800b00f202bc2c4807d009604a4014815b01be063c01580910d26007c037828700ca22c445c88bb0efe1f7c4038237024223ea00fc0fd0122056c001807d0096162400a8631028215941eb801f005900ae07e800b003200a40c7833701be056c009800300fa01542c480150c6201e4057869b005601bc143802d0aca02d4116865d19ea06bc18188f311da1bcc13988330efe14ec1108108805b03f419b80af164e120c7248e5f0336052a015c337000605042258044805303f425b8013000601f4094804b003200543188337001601e4010806f050e054c014809106f6013434980651e9622e456f87df04aa23d409181ed0eaa10da014c00303d207740c2810d053216da010c0fd096e18c419b80af000617340a080910aca0dec34983d7081e007c70e823f11e623b447c820911121dfc3d6848f169e059a00fc0fd096e1a4c1bd86db0ea201fc47980db10da136a00cc0fd00260cdc0058079015e000c33580190072007c010815b01be00a435686fb0282009c2b28091027600ac13d86c70d9e2c9c7248e5f03361824169808e805703f403c856507ae053c0ad88eb076e0bcc41f883d01e223fc5a7402981be056c03c80af004b0a1c012402781fa056c19b8039015e000c33586ad028215940a783d7004e1b3c5938e1d1c92397c0cd88ed0c12023c43882d3076d009e00186fb0d3602c406781568043006400f801300160084002809f0121008600181a1066e1bec2e681410142015c32f80e50202074c102873f06c231e412381e501b9007e07e801900720cdc009800b00f202bc00180c7003a007c0ad80df0042009607e84b702a601bc32e8cf51cce23cc37986f10c1604b2011c079015e050c11b402181fa000c06385b50af601e419b80af028202cc2b28c7902fa392200fc0fd00061a642da81a103160a8401f856503a6041472f84bd15a1006607e80130016000c237821b027a16ac02581290122074405186930996132408184a910ae078c33d801900de0a1c4b68adf11ea197200cc0030ae20cdc0a08f59052a112c0c14017853a02bc01c81631d3e01da009c00b066e01b2006c4b702b60dcc026811f0d2615940a7841b1eea37ec418883509162194437887d091e07b2005c78b01fa12dc19b8453015e0a740058129001a058c2bf888902f5003607e800b002e008c00a804b02520cdc006815b015e004c04883730d2608bc03780d50aca053c20d86571645005e07e829d001604a419b800d02b6114c0578115002e00e401b857e802f03f40cc800b0252012c00180130122015c349822f00de1bec00b86891d8a006400f805f03aa1664099401f80061bec63c8c470d8e069426c80468033000c37d80e10326037462381fb034a011a00bc0030df6066400681cf0d9a1b1c0d28c790dca07840708747036d004e07e800b001a000c009803502a602b40a78e04801703f425b829d066e00340ad8453015e002c00a80170072058c448883b02f5005e07e800d001600540018699066e056c0578dc30cba23cc47688330efe005c0488373003202742b24019800625a40738ccc802f03f419b800d015e000c6e1865d11da1dfc0ad84c30d3202b42b28ad1155d002e25b80fd00061a6414e833702b6114c057811503320124005803902c605ec01b883b0b02162c06684a1002206c40db868503ea36f2008c0fd02b615940a787ab0cae23fa006c78b01fa) (q (ReplayFast.packedGroup 4 0x1c02585310005002e3c5877b01fa00340b1829d000a00e4005845302b600040578071011607f472981110842224445488ff00b900363c580fd00160034562804a801b03f414e800b000a056c00080031b861dec0378153015e305c70285f30dae23b418a83130cee1bcc378877f09fe31b402c400b88a61e2c07e84b7000a0a1c00780af0db61b74368815b0002000c335829d0be6022c107804b1112370c01c8011016e0e94476816c800b002c002804b000f2b1407e400580160014000800d01fa00e400181790d3201e43a688f311da23dc444883b0efe22b42bf8487000e15ec3bc80e90a3202ba003c003000e005c0d080f4801b001400181790d3200046828147098600545d1803d0bda026c5b4810a801703f400280790002000c33582870da202e42e68009015e024400e804b0252004c006800a802703f425b8693050e002431886db002a0dec026857f0722222c06d886f09b500360d0820703720322002c0fd000a00043a688f3001a012c0098068801b2224006806f116a001400180651c460242009c0fd0e9a23b43bf88f3107607340018013007231a401984a10dd22e4a009c1cd0006014c027400d800605cc142400581fa000c1438173025202e405786d1000219ac002800b807215fc05b8884800b03f425b8003050e) (ReplayFast.packedGroup 3 0x1c3bc80fd096e002c03c800502b6000405780df000600e41bc852111fe03bc235400381fa002c00280df015e000c004874d19ea23cc3748d130505002607e84b70006002c00280df015e001c03c815b000219ac36782870da21b7436d86fb1b86026409486050c0e15fc44288890efe20bc42c88f30ec62cf43a88de5011e15941e8826d058e020c3f186c5079213dc26680c503c6063c637400781fa12dc0058079000a056c00080030cd60a74004828702a61d340038e3d11e623b4057883b10b2003401c81631c0a058404281cb0b15003607e8001001601e40048287000a056c14e8e3d015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457631 : (runProg 6 (evenMask 217) (s2457631,get4 s2457631 0) p2457631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h41 h42 h44 h46 h50 h58 h59 h60 h61 h120 h122 h128 h188
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457631 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u50 Z849 50),Z4048,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1516,Z2393⟩,⟨⟨(R u7 Z286 7),Z3691,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z4142,Z1013,Z1013⟩,(R u65 Z1673 65),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z506,Z3883,Z506,Z506⟩,Z1200,(R Z1874 u5 5),(R u120 Z2836 120)⟩,⟨⟨(R u70 Z673 70),Z3964,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1404,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z4068,Z898,Z898⟩,Z1552,Z2421⟩,⟨⟨(R u71 Z313 71),Z3739,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1055 u69 69),Z1746,Z2683⟩,⟨⟨(R Z552 u44 44),Z3908,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1272,(R u6 Z1915 6),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u7 Z706 7),Z3985,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,(R (R Z2220 u105 105) u123 123),Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3596,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z933,Z4089,Z933,Z933⟩,Z1575,Z2474⟩,⟨⟨(R u1 Z382 1),Z3787,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1102 70),Z1778,Z2736⟩,⟨⟨Z586,Z3928,Z586,Z586⟩,Z1328,(R u7 Z1965 7),(R u122 Z3092 122)⟩,⟨⟨Z751,(R Z4009 u60 60),Z751,Z751⟩,Z1457,Z2276,Z3384⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3642,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z977,Z4111,Z977,Z977⟩,(R Z1609 u64 64),(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z459,Z3840,Z459,Z459⟩,(R u71 Z1148 71),Z1832,(R u120 Z2781 120)⟩,⟨⟨(R Z627 u69 69),Z3946,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2002 71),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z791,Z4027,Z791,Z791⟩,Z1491,Z2359,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3512,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u50 Z858 50),Z4053,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1533,Z2399⟩,⟨⟨(R u7 Z295 7),Z3710,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z4153,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u42 Z1695 42),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z513,Z3895,Z513,Z513⟩,(R u57 Z1220 57),Z1881,(R u120 Z2840 120)⟩,⟨⟨(R u70 Z679 70),(R Z3973 u60 60),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1408,Z2170,(R u128 Z3309 128)⟩⟩,⟨⟨⟨Z35,Z3568,Z35,Z35⟩,⟨Z905,(R Z4074 u60 60),Z905,Z905⟩,Z1561,Z2427⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3759,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1069 6),Z1752,Z2693⟩,⟨⟨Z560,Z3912,Z560,Z560⟩,Z1290,(R u70 Z1935 70),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u71 Z721 71),Z3990,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1431,Z2255,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3610,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z4094,Z942,Z942⟩,Z1581,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u65 Z405 65),Z3803,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1113 7),Z1786,(R Z2750 u125 125)⟩,⟨⟨(R Z601 u5 5),(R Z3934 u60 60),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1336,(R u7 Z1973 7),(R u128 Z3097 128)⟩,⟨⟨Z760,Z4013,Z760,Z760⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2301 u41 41) u46 46) u61 61),Z3390⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3652,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z983,Z4126,Z983,Z983⟩,(R Z1613 u64 64),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,(R u71 Z1155 71),Z1839,Z2806⟩,⟨⟨(R u6 Z635 6),Z3950,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1376,Z2011,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z804 1),Z4032,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,(R Z2378 u106 106),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3522,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z4058,Z872,Z872⟩,Z1539,Z2410⟩,⟨⟨(R u71 Z301 71),Z3716,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,(R Z4159 u60 60),Z1039,Z1039⟩,(R u50 Z1705 50),Z2657⟩,⟨⟨Z522,Z3899,Z522,Z522⟩,(R u57 Z1229 57),Z1890,Z2845⟩,⟨⟨(R u7 Z691 7),Z3977,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1412,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3574,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z4078,Z916,Z916⟩,Z1565,Z2435⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3775,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1077 6),Z1763,Z2704⟩,⟨⟨Z569,Z3916,Z569,Z569⟩,(R Z1294 u58 58),(R u70 Z1944 70),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z729 71),Z3997,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1440,Z2259,Z3351⟩⟩,⟨⟨⟨Z187,Z3615,Z187,Z187⟩,⟨Z951,Z4100,Z951,Z951⟩,Z1585,(R u57 Z2502 57)⟩,⟨⟨(R u42 Z431 42),Z3818,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u7 Z1124 7),Z1798,(R u50 Z2758 50)⟩,⟨⟨Z610,Z3938,Z610,Z610⟩,(R Z1347 u59 59),(R u7 Z1978 7),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z771,Z4017,Z771,Z771⟩,Z1481,Z2317,Z3424⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3658,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,Z4131,Z999,Z999⟩,Z1634,(R Z2615 u59 59)⟩,⟨⟨Z490,Z3875,Z490,Z490⟩,Z1165,Z1849,Z2820⟩,⟨⟨(R u6 Z647 6),Z3954,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1381,(R Z2035 u56 56),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u1 Z811 1),Z4038,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1502,Z2384,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z894 u114 114),Z4063,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1544,Z2414⟩,⟨⟨(R u71 Z309 71),Z3722,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,(R Z4166 u60 60),Z1048,Z1048⟩,(R Z1742 u114 114),(R u120 Z2679 120)⟩,⟨⟨Z530,Z3904,Z530,Z530⟩,(R u57 Z1235 57),(R Z1901 u69 69),Z2850⟩,⟨⟨(R u7 Z700 7),Z3981,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,Z2205,Z3322⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3579,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,Z4084,Z926,Z926⟩,Z1570,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3782,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1091 70),Z1773,(R Z2722 u61 61)⟩,⟨⟨Z577,Z3922,Z577,Z577⟩,(R u122 Z1315 122),(R u70 Z1951 70),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨⟨Z739,Z4003,Z739,Z739⟩,(R Z1451 u61 61),Z2269,Z3376⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3620,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z4105,Z972,Z972⟩,Z1593,(R u50 Z2548 50)⟩,⟨⟨Z442,Z3833,Z442,Z442⟩,(R u7 Z1130 7),(R Z1823 u44 44),Z2762⟩,⟨⟨Z618,Z3942,Z618,Z618⟩,Z1356,(R u71 Z1994 71),(R u128 (R u122 Z3197 122) 128)⟩,⟨⟨Z784,Z4022,Z784,Z784⟩,Z1486,(R (R Z2327 u105 105) u125 125),Z3433⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3666,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,(R Z4137 u60 60),Z1003,Z1003⟩,(R u1 Z1653 1),(R Z2620 u59 59)⟩,⟨⟨Z500,Z3879,Z500,Z500⟩,(R Z1187 u56 56),Z1860,(R Z2829 u56 56)⟩,⟨⟨(R u70 Z664 70),Z3960,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R u120 Z2051 120),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R u65 Z830 65),Z4043,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,Z2388,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3508,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u50 Z852 50),Z4049,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1517,Z2394⟩,⟨⟨(R u7 Z287 7),Z3696,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,(R Z4144 u60 60),Z1019,Z1019⟩,(R u65 Z1679 65),(R Z2643 u113 113)⟩,⟨⟨Z507,Z3884,Z507,Z507⟩,(R u120 Z1202 120),(R Z1875 u5 5),(R u120 Z2837 120)⟩,⟨⟨(R u70 Z674 70),Z3967,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1405,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z900,Z4069,Z900,Z900⟩,Z1553,Z2422⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3756,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1057,Z1748,(R u120 Z2690 120)⟩,⟨⟨(R Z553 u44 44),Z3909,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1274,(R u6 Z1918 6),(R u120 Z2898 120)⟩,⟨⟨(R u71 Z714 71),Z3986,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1427,(R Z2221 u123 123),Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3598,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z4090,Z935,Z935⟩,Z1576,(R u128 Z2477 128)⟩,⟨⟨(R u1 Z385 1),Z3789,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1103 70),Z1780,Z2742⟩,⟨⟨Z590,Z3929,Z590,Z590⟩,Z1330,(R u7 Z1967 7),(R u122 Z3094 122)⟩,⟨⟨Z752,(R Z4010 u60 60),Z752,Z752⟩,Z1462,(R (R (R Z2297 u41 41) u46 46) u61 61),Z3385⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3644,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z978,Z4112,Z978,Z978⟩,(R Z1610 u64 64),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R Z472 u106 106),Z3841,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u71 Z1150 71),Z1833,(R u120 Z2782 120)⟩,⟨⟨(R Z628 u69 69),Z3947,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1373 u123 123),(R u71 Z2003 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),(R Z4029 u60 60),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1492,Z2363,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3514,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u50 Z860 50),Z4054,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1534,Z2401⟩,⟨⟨(R u7 Z296 7),Z3712,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,(R Z4155 u60 60),Z1032,Z1032⟩,(R u42 Z1698 42),Z2647⟩,⟨⟨Z516,Z3896,Z516,Z516⟩,(R u57 Z1223 57),Z1884,(R u120 Z2841 120)⟩,⟨⟨Z682,(R Z3974 u60 60),Z682,Z682⟩,Z1409,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3569,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z907,Z4075,Z907,Z907⟩,Z1562,Z2430⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3760,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1071 6),Z1754,(R Z2697 u114 114)⟩,⟨⟨Z562,Z3913,Z562,Z562⟩,(R Z1291 u58 58),(R u70 Z1938 70),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R u71 Z723 71),Z3992,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1434,Z2256,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3611,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z4096,Z945,Z945⟩,Z1582,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3805,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1116 7),Z1789,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3935,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1344 u59 59),(R u7 Z1974 7),Z3158⟩,⟨⟨Z761,Z4014,Z761,Z761⟩,(R Z1478 u125 125),Z2304,Z3412⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3653,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z986,Z4127,Z986,Z986⟩,(R u128 Z1623 128),Z2594⟩,⟨⟨Z480,Z3868,Z480,Z480⟩,(R u71 Z1156 71),Z1841,Z2817⟩,⟨⟨(R u6 Z638 6),Z3951,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1377,Z2016,(R u128 Z3247 128)⟩,⟨⟨(R u1 Z806 1),Z4033,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1497,(R Z2381 u106 106),Z3452⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,(R Z4060 u60 60),Z873,Z873⟩,Z1540,Z2411⟩,⟨⟨(R u71 Z302 71),Z3718,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z4160,Z1041,Z1041⟩,(R u50 (R u42 Z1707 42) 50),(R u50 Z2663 50)⟩,⟨⟨Z526,Z3900,Z526,Z526⟩,(R u57 Z1231 57),Z1892,Z2846⟩,⟨⟨(R u7 Z694 7),Z3978,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1413,(R (R Z2195 u44 44) u59 59),Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3575,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z4080,Z919,Z919⟩,Z1566,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3776,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1079,Z1768,Z2712⟩,⟨⟨Z574,Z3919,Z574,Z574⟩,(R Z1295 u58 58),(R u70 Z1946 70),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z730 71),Z3998,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1442,Z2266,Z3372⟩⟩,⟨⟨⟨Z188,Z3616,Z188,Z188⟩,⟨Z952,Z4101,Z952,Z952⟩,Z1587,(R u57 Z2503 57)⟩,⟨⟨(R u42 Z434 42),Z3823,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u7 Z1126 7),Z1799,(R u50 Z2759 50)⟩,⟨⟨Z612,Z3939,Z612,Z612⟩,(R Z1348 u59 59),(R u71 Z1988 71),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z772,Z4018,Z772,Z772⟩,Z1482,(R (R Z2323 u105 105) u125 125),Z3425⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3661,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z4132,Z1000,Z1000⟩,Z1640,(R Z2616 u59 59)⟩,⟨⟨Z493,Z3876,Z493,Z493⟩,Z1168,Z1850,Z2821⟩,⟨⟨(R u6 Z650 6),Z3955,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1383,Z2038,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z814,Z4039,Z814,Z814⟩,Z1505,Z2385,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z895 u114 114),Z4064,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1547,Z2415⟩,⟨⟨(R u71 Z310 71),Z3733,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z4167,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1743 u106 106) u114 114),(R u120 Z2680 120)⟩,⟨⟨Z533,Z3905,Z533,Z533⟩,Z1237,Z1905,(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u7 Z701 7),Z3982,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1418,Z2214,Z3323⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨Z928,Z4085,Z928,Z928⟩,Z1571,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3783,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1093 70),Z1774,(R Z2725 u61 61)⟩,⟨⟨Z578,Z3923,Z578,Z578⟩,(R Z1316 u89 89),Z1952,(R u128 (R u122 Z3089 122) 128)⟩,⟨⟨Z745,Z4004,Z745,Z745⟩,(R Z1452 u61 61),(R Z2270 u106 106),Z3378⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3623,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z4107,Z973,Z973⟩,Z1595,(R u50 Z2551 50)⟩,⟨⟨Z448,Z3835,Z448,Z448⟩,(R u71 Z1139 71),(R Z1825 u44 44),(R u50 Z2770 50)⟩,⟨⟨Z619,Z3943,Z619,Z619⟩,Z1365,(R u71 Z1997 71),(R u128 Z3198 128)⟩,⟨⟨Z786,Z4023,Z786,Z786⟩,Z1487,(R (R Z2328 u105 105) u125 125),Z3434⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3670,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z4138,Z1004,Z1004⟩,(R u1 Z1659 1),Z2630⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,(R u120 Z1193 120),Z1864,(R u120 Z2833 120)⟩,⟨⟨(R u70 Z667 70),Z3961,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1392,(R u120 Z2054 120),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4045 u60 60),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1511,Z2389,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3509,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u50 Z854 50),Z4050,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1518,Z2396⟩,⟨⟨(R u7 Z292 7),Z3707,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1022,Z4145,Z1022,Z1022⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z510,Z3885,Z510,Z510⟩,(R u120 Z1207 120),(R Z1876 u5 5),(R u120 Z2838 120)⟩,⟨⟨(R u70 Z676 70),Z3968,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,(R (R (R u42 (R Z2142 u41 41) 42) u46 46) u58 58),(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z4071,Z902,Z902⟩,Z1555,Z2424⟩,⟨⟨Z315,Z3757,Z315,Z315⟩,(R u6 Z1060 6),Z1749,(R u120 Z2691 120)⟩,⟨⟨Z554,Z3910,Z554,Z554⟩,Z1275,(R u6 Z1921 6),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u71 Z717 71),Z3987,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R (R Z2222 u105 105) u123 123),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3602,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4092,Z937,Z937⟩,Z1578,Z2483⟩,⟨⟨(R u65 Z396 65),Z3800,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,Z1783,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z596,Z3930,Z596,Z596⟩,Z1333,(R u7 Z1968 7),(R u128 Z3095 128)⟩,⟨⟨Z755,Z4011,Z755,Z755⟩,Z1468,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3386⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3645,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,Z4123,Z979,Z979⟩,(R Z1611 u64 64),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R Z473 u106 106),Z3854,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u71 Z1152 71),Z1836,(R u120 Z2783 120)⟩,⟨⟨(R Z630 u69 69),Z3948,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2004 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4030,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1493,Z2365,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3515,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u50 Z863 50),Z4055,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1535,Z2404⟩,⟨⟨(R u7 Z297 7),Z3713,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1035,Z4156,Z1035,Z1035⟩,(R u50 (R u42 Z1701 42) 50),(R u50 Z2650 50)⟩,⟨⟨Z519,Z3897,Z519,Z519⟩,(R u57 Z1225 57),Z1886,Z2843⟩,⟨⟨Z686,Z3975,Z686,Z686⟩,Z1410,(R (R Z2192 u41 41) u44 44),(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3570,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z4076,Z911,Z911⟩,Z1563,Z2432⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3762,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1073 6),Z1758,Z2700⟩,⟨⟨Z563,Z3914,Z563,Z563⟩,(R Z1292 u58 58),(R u70 Z1940 70),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z726 71),Z3995,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1436,Z2257,Z3339⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,⟨Z947,Z4097,Z947,Z947⟩,Z1583,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z421,Z3806,Z421,Z421⟩,(R u7 Z1120 7),Z1794,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z606 u5 5),Z3936,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1345 u59 59),(R u7 Z1976 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z763,Z4015,Z763,Z763⟩,(R (R Z1479 u89 89) u125 125),Z2306,Z3415⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3654,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z988,(R Z4129 u60 60),Z988,Z988⟩,Z1627,Z2600⟩,⟨⟨Z481,Z3873,Z481,Z481⟩,Z1158,Z1846,Z2818⟩,⟨⟨(R u6 Z641 6),Z3952,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1378,Z2022,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z808 1),Z4034,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,Z2382,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z4061,Z882,Z882⟩,Z1541,Z2412⟩,⟨⟨(R u71 Z303 71),Z3719,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z4161,Z1043,Z1043⟩,(R u50 (R u42 Z1710 42) 50),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z527,Z3901,Z527,Z527⟩,(R u57 Z1232 57),Z1895,Z2847⟩,⟨⟨(R u7 Z695 7),Z3979,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R (R Z2196 u41 41) u59 59),Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3577,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z924,Z4081,Z924,Z924⟩,Z1567,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3778,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1086 70),Z1769,Z2713⟩,⟨⟨Z575,Z3920,Z575,Z575⟩,(R u122 Z1308 122),(R u70 Z1949 70),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z732 71),Z3999,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1445,Z2267,Z3373⟩⟩,⟨⟨⟨Z189,Z3617,Z189,Z189⟩,⟨Z958,Z4103,Z958,Z958⟩,Z1589,(R u57 Z2505 57)⟩,⟨⟨(R u42 Z437 42),Z3824,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u7 Z1127 7),Z1800,(R u50 Z2760 50)⟩,⟨⟨Z613,Z3940,Z613,Z613⟩,Z1353,(R u71 Z1991 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z777,Z4019,Z777,Z777⟩,Z1483,(R Z2324 u105 105),Z3427⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3663,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,Z4134,Z1001,Z1001⟩,(R u1 Z1644 1),(R Z2618 u59 59)⟩,⟨⟨Z495,Z3877,Z495,Z495⟩,Z1174,Z1851,Z2823⟩,⟨⟨(R Z656 u46 46),Z3956,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1386,(R u120 Z2043 120),(R u128 Z3296 128)⟩,⟨⟨(R u65 Z821 65),Z4040,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1508,Z2386,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z896 u114 114),Z4065,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1549,Z2419⟩,⟨⟨(R u71 Z311 71),Z3735,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1053 u69 69),(R (R Z1744 u106 106) u114 114),Z2681⟩,⟨⟨(R Z550 u44 44),Z3906,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1269,(R u6 Z1909 6),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u7 Z703 7),Z3983,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1419,(R (R Z2217 u105 105) u123 123),Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3591,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,(R Z4087 u60 60),Z929,Z929⟩,Z1572,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3784,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1097 70),Z1775,(R Z2726 u61 61)⟩,⟨⟨Z579,Z3924,Z579,Z579⟩,Z1322,Z1958,(R u128 (R u122 Z3090 122) 128)⟩,⟨⟨Z746,Z4005,Z746,Z746⟩,(R Z1453 u61 61),(R Z2272 u106 106),Z3380⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3625,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z4108,Z975,Z975⟩,Z1601,(R u50 Z2553 50)⟩,⟨⟨Z450,Z3837,Z450,Z450⟩,(R u71 Z1142 71),Z1828,(R u50 Z2771 50)⟩,⟨⟨Z622,Z3944,Z622,Z622⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1999 71),Z3211⟩,⟨⟨Z789,Z4024,Z789,Z789⟩,Z1488,Z2357,Z3436⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3689,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1006,Z4139,Z1006,Z1006⟩,(R Z1661 u41 41),Z2639⟩,⟨⟨Z503,Z3881,Z503,Z503⟩,Z1194,Z1866,(R u120 Z2834 120)⟩,⟨⟨(R u70 Z668 70),Z3962,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1402,Z2059,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z845,Z4046,Z845,Z845⟩,Z1512,Z2390,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3510,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z856,Z4051,Z856,Z856⟩,Z1519,Z2398⟩,⟨⟨(R u7 Z294 7),Z3708,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1025 u5 5),Z4146,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,(R Z2645 u123 123)⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,Z1210,Z1880,(R u120 Z2839 120)⟩,⟨⟨(R u70 Z677 70),Z3969,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1407,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3566,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z903,Z4072,Z903,Z903⟩,Z1560,Z2425⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3758,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1063 6),Z1751,(R u120 Z2692 120)⟩,⟨⟨Z557,Z3911,Z557,Z557⟩,Z1277,(R u6 Z1924 6),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u71 Z720 71),Z3989,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1429,Z2254,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3606,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z939,Z4093,Z939,Z939⟩,Z1579,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u65 Z399 65),Z3801,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,Z1784,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z599,(R Z3933 u60 60),Z599,Z599⟩,Z1334,(R u7 Z1971 7),(R u128 Z3096 128)⟩,⟨⟨Z758,Z4012,Z758,Z758⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2300 u46 46) u61 61),Z3388⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3651,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z982,Z4124,Z982,Z982⟩,(R Z1612 u64 64),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z474,Z3861,Z474,Z474⟩,(R u71 Z1153 71),Z1837,(R Z2804 u114 114)⟩,⟨⟨Z633,Z3949,Z633,Z633⟩,Z1375,Z2005,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4031,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1494,(R Z2376 u106 106),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z4057,Z866,Z866⟩,Z1538,Z2409⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3715,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z4157,Z1037,Z1037⟩,(R u42 Z1704 42),(R u50 Z2651 50)⟩,⟨⟨Z521,Z3898,Z521,Z521⟩,(R u57 Z1226 57),Z1889,Z2844⟩,⟨⟨(R u7 Z688 7),Z3976,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1411,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3572,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z4077,Z913,Z913⟩,Z1564,Z2433⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3763,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1076 6),Z1760,Z2703⟩,⟨⟨Z566,Z3915,Z566,Z566⟩,(R Z1293 u58 58),(R u70 Z1941 70),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z727 71),Z3996,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1439,Z2258,Z3341⟩⟩,⟨⟨⟨Z163,Z3614,Z163,Z163⟩,⟨Z950,(R Z4099 u60 60),Z950,Z950⟩,Z1584,(R u57 Z2499 57)⟩,⟨⟨(R u42 Z425 42),Z3817,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u7 Z1122 7),Z1795,Z2753⟩,⟨⟨Z609,Z3937,Z609,Z609⟩,(R Z1346 u59 59),(R u7 Z1977 7),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z766,Z4016,Z766,Z766⟩,(R (R Z1480 u89 89) u125 125),Z2311,Z3417⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3656,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z4130,Z998,Z998⟩,(R u128 Z1629 128),Z2601⟩,⟨⟨Z484,Z3874,Z484,Z484⟩,Z1163,Z1848,Z2819⟩,⟨⟨(R u6 Z644 6),Z3953,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1380,(R Z2034 u56 56),(R u128 Z3291 128)⟩,⟨⟨(R u1 Z809 1),Z4035,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1500,Z2383,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z4062,Z892,Z892⟩,Z1543,Z2413⟩,⟨⟨(R u71 Z308 71),Z3721,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,(R Z4165 u60 60),Z1045,Z1045⟩,Z1720,(R u120 Z2678 120)⟩,⟨⟨Z528,Z3902,Z528,Z528⟩,(R u57 Z1234 57),(R Z1900 u69 69),Z2849⟩,⟨⟨(R u7 Z697 7),Z3980,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,Z2203,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3578,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z4082,Z925,Z925⟩,Z1569,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z368,Z3780,Z368,Z368⟩,(R u70 Z1089 70),Z1772,(R Z2721 u61 61)⟩,⟨⟨Z576,Z3921,Z576,Z576⟩,Z1312,(R u70 Z1950 70),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z735,Z4000,Z735,Z735⟩,(R Z1450 u61 61),Z2268,Z3375⟩⟩,⟨⟨⟨Z190,Z3619,Z190,Z190⟩,⟨Z962,Z4104,Z962,Z962⟩,Z1590,(R u50 Z2547 50)⟩,⟨⟨(R u42 Z440 42),Z3830,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u7 Z1129 7),Z1805,Z2761⟩,⟨⟨Z616,Z3941,Z616,Z616⟩,Z1354,(R u71 Z1993 71),(R u128 (R u122 Z3196 122) 128)⟩,⟨⟨Z778,Z4020,Z778,Z778⟩,Z1485,(R (R Z2325 u105 105) u125 125),Z3432⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3665,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z4135,Z1002,Z1002⟩,(R u1 Z1647 1),(R Z2619 u59 59)⟩,⟨⟨Z496,Z3878,Z496,Z496⟩,(R Z1186 u56 56),Z1852,Z2824⟩,⟨⟨(R u70 Z661 70),Z3959,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1387,(R u120 Z2049 120),(R u128 Z3297 128)⟩,⟨⟨(R u65 Z824 65),Z4042,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,Z2387,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3555,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z897 u114 114),Z4067,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1550,Z2420⟩,⟨⟨(R u71 Z312 71),Z3737,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1054 u69 69),(R (R Z1745 u106 106) u114 114),Z2682⟩,⟨⟨(R Z551 u44 44),Z3907,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1271,(R u6 Z1912 6),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u7 Z704 7),Z3984,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1420,(R (R Z2219 u105 105) u123 123),Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3593,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z4088,Z931,Z931⟩,Z1573,(R u128 Z2469 128)⟩,⟨⟨(R u1 Z379 1),Z3786,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1100 70),Z1777,Z2729⟩,⟨⟨Z580,Z3927,Z580,Z580⟩,Z1325,(R u7 Z1962 7),(R u128 (R u122 Z3091 122) 128)⟩,⟨⟨Z749,Z4006,Z749,Z749⟩,(R Z1454 u61 61),(R Z2275 u106 106),Z3382⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3627,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z976,(R Z4110 u60 60),Z976,Z976⟩,Z1608,(R u50 Z2560 50)⟩,⟨⟨Z453,Z3839,Z453,Z453⟩,(R u71 Z1144 71),Z1830,(R Z2777 u56 56)⟩,⟨⟨Z625,Z3945,Z625,Z625⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2000 71),Z3231⟩,⟨⟨Z790,Z4026,Z790,Z790⟩,Z1490,Z2358,Z3437⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3690,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1008,Z4141,Z1008,Z1008⟩,(R u65 Z1670 65),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z504,Z3882,Z504,Z504⟩,(R u120 Z1196 120),Z1869,(R u120 Z2835 120)⟩,⟨⟨(R u70 Z670 70),Z3963,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58),(R u128 Z3303 128)⟩,⟨⟨Z847,Z4047,Z847,Z847⟩,Z1513,Z2392,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457631 ok2457631)
