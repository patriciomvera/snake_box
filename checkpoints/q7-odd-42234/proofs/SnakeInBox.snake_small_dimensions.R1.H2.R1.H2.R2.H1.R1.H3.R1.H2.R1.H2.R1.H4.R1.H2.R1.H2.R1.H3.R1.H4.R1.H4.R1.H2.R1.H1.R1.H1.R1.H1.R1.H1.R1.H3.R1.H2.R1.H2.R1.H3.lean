import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2471393 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 15302008932) (lf 810742502000967812) (lf 810742502000967812)) (lf 1597507) (lf 141302345474257)) (node (node (lf 1695903) (lf 3506485) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 14227783764) (lf 4228259887) (lf 4228259887)) (lf 13893198019) (lf 66528037642343)) (node (node (lf 819742003734659206) (lf 3457381) (lf 819742003734659206) (lf 819742003734659206)) (lf 101716973625493) (lf 5839151123) (lf 1648378493358686254)) (node (node (lf 4228128799) (lf 14630469637) (lf 4228128799) (lf 4228128799)) (lf 103916399648939) (lf 999919527894007962) (lf 141303956185273))) (node (node (node (lf 172037) (lf 3244303) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 123155503644696) (lf 127005875298467) (lf 127005875298467)) (lf 15235375299) (lf 1876195)) (node (node (lf 1812127763) (lf 3326271) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 125358956118106) (lf 16040583343) (lf 16040583343)) (lf 14027432133) (lf 16712081641)) (node (node (lf 828746454143238280) (lf 3441009) (lf 828746454143238280) (lf 828746454143238280)) (lf 101717107957927) (lf 12544200348022960848916) (lf 16040911023)) (node (node (lf 14966841503) (lf 1187975) (lf 14966841503) (lf 14966841503)) (lf 8389107771) (lf 123709890978005) (lf 14020088513050138345532))) (node (node (node (lf 9739988966106397196292) (lf 3178785) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745468587) (lf 16643981352) (lf 11745468587) (lf 11745468587)) (lf 1630279) (lf 130307766132963)) (node (node (lf 46732801122323) (lf 3227975) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 138553901154406) (lf 3959857203) (lf 3959857203)) (lf 7449731143) (lf 130857051963562)) (node (node (lf 102815008776339) (lf 3506553) (lf 102815008776339) (lf 102815008776339)) (lf 3825655849) (lf 6510272597) (lf 141303419347153)) (node (node (lf 1335331) (lf 14630838362) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 9298167940976811344076) (lf 17248805055))) (node (node (node (lf 1679533) (lf 3424553) (lf 1679533) (lf 1679533)) (node (lf 7315365933) (lf 119858981978166) (lf 7315365933) (lf 7315365933)) (lf 15638077577) (lf 13208364209916567371814)) (node (node (lf 7822230218758660702340) (lf 3490135) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550824099) (lf 12396644407632502292496) (lf 15906676941)) (node (node (lf 6241624093) (lf 1089553) (lf 6241624093) (lf 6241624093)) (lf 101717107974297) (lf 104576584825608357357961242) (lf 2023651)) (node (node (lf 1351717) (lf 1187880) (lf 1351717) (lf 1351717)) (lf 105015911309487) (lf 15101321375) (lf 141304224751857)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 16107315312) (lf 1368103) (lf 1368103)) (lf 6644342851) (lf 1013431976714698912)) (node (node (lf 139273) (lf 3424567) (lf 139273) (lf 139273)) (node (lf 7449468971) (lf 126458065109076) (lf 7449468971) (lf 7449468971)) (lf 1679437) (lf 62129454227497)) (node (node (lf 1677910025) (lf 3424615) (lf 1677910025) (lf 1677910025)) (lf 828761849185206420) (lf 14295916739) (lf 16175194287)) (node (node (lf 4228112407) (lf 15301640197) (lf 4228112407) (lf 4228112407)) (lf 105015911276699) (lf 68725987057755) (lf 136905708339384))) (node (node (node (lf 1220741) (lf 3358995) (lf 1220741) (lf 1220741)) (node (lf 1035927981061849222) (lf 136349643374616) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 55531042086981) (lf 15504007363)) (node (node (lf 10403094675) (lf 3440961) (lf 10403094675) (lf 10403094675)) (node (lf 7583703087) (lf 138553095848026) (lf 7583703087) (lf 7583703087)) (lf 15906480325) (lf 16040960171)) (node (node (lf 50029725442067) (lf 3359091) (lf 50029725442067) (lf 50029725442067)) (lf 105015642742935) (lf 121510330671253) (lf 62129856716849)) (node (node (lf 6509830175) (lf 1105960) (lf 6509830175) (lf 6509830175)) (lf 68723570860061) (lf 121510733455565) (lf 141304224522429))) (node (node (node (lf 630801) (lf 3178789) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 116560312827956) (lf 102816082649251) (lf 102816082649251)) (lf 12027664488512300269574) (lf 130307766132901)) (node (node (lf 86321931657363) (lf 3342667) (lf 86321931657363) (lf 86321931657363)) (lf 3691405347) (lf 14966989007) (lf 62129722662957)) (node (node (lf 837756402579759250) (lf 3375485) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136297) (lf 6510272537) (lf 9445818464107210014928)) (node (node (lf 6644080675) (lf 15301927012) (lf 6644080675) (lf 6644080675)) (lf 851282596235411612) (lf 9298154428528259072156) (lf 16040845503))) (node (node (node (lf 647185) (lf 3195179) (lf 647185) (lf 647185)) (node (lf 12684992683) (lf 131953610063926) (lf 12684992683) (lf 12684992683)) (lf 127556637982856) (lf 128108608643239)) (node (node (lf 47830836387863) (lf 3473755) (lf 47830836387863) (lf 47830836387863)) (lf 33538930286643) (lf 15101206733) (lf 139104396091621)) (node (node (lf 12684861595) (lf 327685) (lf 12684861595) (lf 12684861595)) (lf 101717040857240) (lf 122610379350219) (lf 1859763)) (node (node (lf 55528894275619) (lf 12215001142) (lf 55528894275619) (lf 55528894275619)) (lf 12819325087) (lf 1843297) (lf 1157563659344281824)))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 16912621692) (lf 56628540153895) (lf 56628540153895)) (lf 13356277955) (lf 1153045214430625952)) (node (node (lf 1187977) (lf 3359035) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 14630469718) (lf 11879702699) (lf 11879702699)) (lf 7315529805) (lf 136904835916005)) (node (node (lf 2214797321) (lf 3309933) (lf 2214797321) (lf 2214797321)) (lf 34638307680295) (lf 981901281160872082) (lf 16175194319)) (node (node (lf 10805829783) (lf 16107044869) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 68725718605901) (lf 8255135803))) (node (node (node (lf 188423) (lf 3277077) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 12482723880) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15369543875) (lf 1876069)) (node (node (lf 12013723795) (lf 3359043) (lf 12013723795) (lf 12013723795)) (node (lf 7583703081) (lf 136354475212896) (lf 7583703081) (lf 7583703081)) (lf 5436465227) (lf 16040878283)) (node (node (lf 50031738707987) (lf 3506547) (lf 50031738707987) (lf 50031738707987)) (lf 9076626847213796245654) (lf 117112082825364) (lf 13577312605488510795824)) (node (node (lf 87046200935750735069642768) (lf 12214919222) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8389107757) (lf 139103053766813) (lf 140754468700348))) (node (node (node (lf 1286289) (lf 3162407) (lf 1286289) (lf 1286289)) (node (lf 837765199746654370) (lf 125356405981236) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486173379) (lf 1062977070778040484)) (node (node (lf 117108525670547) (lf 3342673) (lf 117108525670547) (lf 117108525670547)) (lf 92484965266054652776169490) (lf 16040714443) (lf 68726792429613)) (node (node (lf 2214830107) (lf 3473789) (lf 2214830107) (lf 2214830107)) (lf 8120639541) (lf 8120868889) (lf 9445818464106941382832)) (node (node (lf 11476967587) (lf 16107233392) (lf 11476967587) (lf 11476967587)) (lf 1135011022027194524) (lf 53332690034767) (lf 140753462083774))) (node (node (node (lf 9961593105864873607174) (lf 3457325) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906250925) (lf 12482953274) (lf 15906250925) (lf 15906250925)) (lf 50033081294923) (lf 9076870068535266394278)) (node (node (lf 47832447049751) (lf 3277149) (lf 47832447049751) (lf 47832447049751)) (lf 11363446580124630417428) (lf 8855446076609906966672) (lf 139104396091565)) (node (node (lf 14832378013) (lf 12214255621) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 121510733373595) (lf 16712130791)) (node (node (lf 55528894341157) (lf 14228267092) (lf 55528894341157) (lf 55528894341157)) (lf 4228358201) (lf 6510321745) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 3293453) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 102264782405656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13624729795) (lf 6778806307)) (node (node (lf 1204243) (lf 3522875) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 16107044950) (lf 12819226795) (lf 12819226795)) (lf 14027432139) (lf 16712016103)) (node (node (lf 88520954912905) (lf 3309935) (lf 88520954912905) (lf 88520954912905)) (lf 11437260579666835947542) (lf 46734814781461) (lf 16040911023)) (node (node (lf 12819095707) (lf 16912449541) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 68725987057693) (lf 1711436586065690716))) (node (node (node (lf 1237127) (lf 3244315) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 15033172008) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15369609413) (lf 13134568226422340206660)) (node (node (lf 7748434236364146507923) (lf 3227973) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131953275027600) (lf 136354743648356) (lf 131953275027600) (lf 131953275027600)) (lf 5302214727) (lf 130857723248842)) (node (node (lf 120407194837147) (lf 3408249) (lf 120407194837147) (lf 120407194837147)) (lf 3825655861) (lf 6376054855) (lf 132507192074449)) (node (node (lf 725166411895472272) (lf 14228185172) (lf 725166411895472272) (lf 725166411895472272)) (lf 95509714816837451367415836) (lf 139103322218701) (lf 17249001695))) (node (node (node (lf 1417349) (lf 3309863) (lf 1417349) (lf 1417349)) (node (lf 3288703013) (lf 138550545711156) (lf 3288703013) (lf 3288703013)) (lf 13356277897) (lf 1892455)) (node (node (lf 117110136316053) (lf 3359063) (lf 117110136316053) (lf 117110136316053)) (lf 12148170899) (lf 8781650092566125297862) (lf 16980517101)) (node (node (lf 4093911069) (lf 1105925) (lf 4093911069) (lf 4093911069)) (lf 3825541145) (lf 51133398278171) (lf 811091)) (node (node (lf 12013854883) (lf 16912539772) (lf 12013854883) (lf 12013854883)) (lf 4228341791) (lf 123710025195727) (lf 17249050849))) (node (node (node (lf 1302663) (lf 3375413) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 126456320278586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13893214411) (lf 1908841)) (node (node (lf 100615582834835) (lf 3514795) (lf 100615582834835) (lf 100615582834835)) (lf 101716973740181) (lf 5704933443) (lf 1957999)) (node (node (lf 8117414157133615939732) (lf 14227767301) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178115550791936065562) (lf 999920078253867210) (lf 16577781943)) (node (node (lf 99517413499043) (lf 14630920282) (lf 99517413499043) (lf 99517413499043)) (lf 1441185969646010400) (lf 123710025212113) (lf 3293443))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 15435874321) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 4765294659) (lf 123709890896033)) (node (node (lf 1695919) (lf 3522869) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 119860995244116) (lf 7449485359) (lf 7449485359)) (lf 14698537163) (lf 62129454243881)) (node (node (lf 1253401) (lf 3539301) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 6107586627) (lf 16175194343)) (node (node (lf 2080595991) (lf 14630821978) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 1810525) (lf 140754200477928))) (node (node (node (lf 303109) (lf 3260687) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 125354526933016) (lf 127005875364007) (lf 127005875364007)) (lf 8338874188302428700867) (lf 15369789635)) (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (node (lf 8781505959783715651750) (lf 126458467762266) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832771277) (lf 1117024664621465828)) (node (node (lf 828750302635278472) (lf 3457393) (lf 828750302635278472) (lf 828750302635278472)) (lf 105015777091751) (lf 121510330785989) (lf 1974385)) (node (node (lf 8191210140627843104918) (lf 10200743943) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 123709890977997) (lf 1711436585126035516))) (node (node (node (lf 684626317392527492) (lf 3211553) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102815948431523) (lf 16912449576) (lf 102815948431523) (lf 102815948431523)) (lf 56630151012419) (lf 128108474425541)) (node (node (lf 46732801155093) (lf 3342663) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 136355548954736) (lf 3557187619) (lf 3557187619)) (lf 7449862223) (lf 1941613)) (node (node (lf 120407194820755) (lf 3539321) (lf 120407194820755) (lf 120407194820755)) (lf 3825655833) (lf 8120885333) (lf 141303419347121)) (node (node (lf 2617548835) (lf 15033171975) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 8265136760400524181660) (lf 16577847519))) (node (node (node (lf 918828892453732484) (lf 3457321) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 90673421238059478307651620) (lf 123157516910646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127557309087940) (lf 13208337187768711561254)) (node (node (lf 7822230220957683957892) (lf 3359067) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550824083) (lf 15101206735) (lf 15906676909)) (node (node (lf 85837127663781805736280084) (lf 1187973) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297269) (lf 104576584816600607743361050) (lf 2023635)) (node (node (lf 29139809902627) (lf 12080021521) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309471) (lf 14967070927) (lf 141304224751841)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 16643981329) (lf 56627600613411) (lf 56627600613411)) (lf 5033746499) (lf 1153045214564941984)) (node (node (lf 270353) (lf 3473719) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 131955623329876) (lf 4228243495) (lf 4228243495)) (lf 5167996997) (lf 66527500738601)) (node (node (lf 3825410071) (lf 3457383) (lf 3825410071) (lf 3825410071)) (lf 846776247694688404) (lf 14295916691) (lf 16175194343)) (node (node (lf 6375858207) (lf 15301910628) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 53332555816989) (lf 140754200363192))) (node (node (node (lf 1351813) (lf 3490067) (lf 1351813) (lf 1351813)) (node (lf 1035927981531652230) (lf 138548666662936) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 11953868503918561476612) (lf 15504007331)) (node (node (lf 12013707411) (lf 3473729) (lf 12013707411) (lf 12013707411)) (node (lf 3288703017) (lf 125359358771296) (lf 3288703017) (lf 3288703017)) (lf 15906611405) (lf 15906660555)) (node (node (lf 50031738724379) (lf 3391859) (lf 50031738724379) (lf 50031738724379)) (lf 7010591510958326464662) (lf 120960574963908) (lf 13577312605488510992464)) (node (node (lf 2214830105) (lf 12080021511) (lf 2214830105) (lf 2214830105)) (lf 4094074925) (lf 139103053766869) (lf 139104127525053))) (node (node (node (lf 368669) (lf 3195173) (lf 368669) (lf 368669)) (node (lf 11745452195) (lf 12080300084) (lf 11745452195) (lf 11745452195)) (lf 13893165251) (lf 128108474179749)) (node (node (lf 99516071190675) (lf 3178833) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 16040730831) (lf 68727060930637)) (node (node (lf 981871590655615122) (lf 3391869) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 8120885273) (lf 9445818464107210014896)) (node (node (lf 2886000675) (lf 15435874311) (lf 2886000675) (lf 2886000675)) (lf 1135011022429913260) (lf 9298167940976408625308) (lf 140753999085790))) (node (node (node (lf 385055) (lf 3244331) (lf 385055) (lf 385055)) (node (lf 15906218155) (lf 136351656640566) (lf 15906218155) (lf 15906218155)) (lf 127557309087880) (lf 131407277777063)) (node (node (lf 47832447000599) (lf 3490139) (lf 47832447000599) (lf 47832447000599)) (lf 33538661834789) (lf 16174948557) (lf 132507057823949)) (node (node (lf 14832345243) (lf 1089576) (lf 14832345243) (lf 14832345243)) (lf 136351858475188) (lf 122610379350171) (lf 1728691)) (node (node (lf 29140078370853) (lf 12482723857) (lf 29140078370853) (lf 29140078370853)) (lf 12819292335) (lf 53332690051153) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 10200875032) (lf 56628003266595) (lf 56628003266595)) (lf 13624713411) (lf 1859683)) (node (node (lf 1319057) (lf 3391803) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 15033172054) (lf 12819243183) (lf 12819243183)) (lf 6241755205) (lf 15638257893)) (node (node (lf 84122774184073) (lf 3342701) (lf 84122774184073) (lf 84122774184073)) (lf 30239992635415) (lf 1744981) (lf 16175194287)) (node (node (lf 12819112095) (lf 16107217008) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 68725718605853) (lf 2072701))) (node (node (node (lf 319495) (lf 3211543) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 14227767336) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 117111747289283) (lf 57731139264549)) (node (node (lf 14161207443) (lf 3391811) (lf 14161207443) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 138553498501216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436465223) (lf 16040878251)) (node (node (lf 10404224882845128286226) (lf 3539315) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9076653869361651826838) (lf 990909030104334484) (lf 13577312605488242360368)) (node (node (lf 123705863954589) (lf 12482723847) (lf 123705863954589) (lf 123705863954589)) (lf 8389107741) (lf 123709890928845) (lf 139104060407996))) (node (node (node (lf 1417361) (lf 3211559) (lf 1417361) (lf 1417361)) (node (lf 1417261) (lf 126455917625396) (lf 1417261) (lf 1417261)) (lf 1035941177349128326) (lf 1044961022799544484)) (node (node (lf 117110136283283) (lf 3375445) (lf 117110136283283) (lf 117110136283283)) (lf 12282405043) (lf 14966972615) (lf 13429734148748914294828)) (node (node (lf 1946378261) (lf 3506557) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 8120967193) (lf 1007715)) (node (node (lf 12013838499) (lf 16643981319) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 53332690034719) (lf 135255903944894))) (node (node (node (lf 1302673) (lf 3211569) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 119859250413626) (lf 12684992677) (lf 12684992677)) (lf 50033081278531) (lf 8781695141208057757862)) (node (node (lf 84022336846697872777953286) (lf 3318163) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11363464594523139899412) (lf 1728595) (lf 139104127590605)) (node (node (lf 12684861589) (lf 12214902838) (lf 12684861589) (lf 12684861589)) (lf 94905178124558541550665770) (lf 122610245066955) (lf 16712130743)) (node (node (lf 88253503491431971867082756) (lf 704529) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228358193) (lf 53332555735073) (lf 3227907)))) (node (node (node (node (lf 873787397950718084) (lf 3326221) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 116558433779736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14161600707) (lf 6913024067)) (node (node (lf 1543675923) (lf 3277117) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 16643981398) (lf 16040452267) (lf 16040452267)) (lf 13758980293) (lf 136905372803301)) (node (node (lf 101715094446217) (lf 3342703) (lf 101715094446217) (lf 101715094446217)) (lf 11437233557518980268054) (lf 6241820741) (lf 1958095)) (node (node (lf 14966579355) (lf 16912523388) (lf 14966579355) (lf 14966579355)) (lf 4094124085) (lf 68725718556749) (lf 1711436586065690684))) (node (node (node (lf 1368199) (lf 3277083) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 15301640232) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15369674949) (lf 13134568226422340206628)) (node (node (lf 1220629) (lf 3293509) (lf 1220629) (lf 1220629)) (node (lf 131953275011216) (lf 138553766936676) (lf 131953275011216) (lf 131953275011216)) (lf 6375989323) (lf 130857723248810)) (node (node (lf 102814874558611) (lf 3424633) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813353) (lf 47834326425623) (lf 132507192074417)) (node (node (lf 1008894837821505680) (lf 704519) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 103916399665325) (lf 139103322218653) (lf 17249001663))) (node (node (node (lf 1679493) (lf 3326247) (lf 1679493) (lf 1679493)) (node (lf 4094042157) (lf 102266795671606) (lf 4094042157) (lf 4094042157)) (lf 15638077637) (lf 57731273482279)) (node (node (lf 117110136348821) (lf 3408215) (lf 117110136348821) (lf 117110136348821)) (lf 12550856883) (lf 1712209) (lf 16175177933)) (node (node (lf 6241394717) (lf 1089543) (lf 6241394717) (lf 6241394717)) (lf 8120639529) (lf 52232909905947) (lf 811059)) (node (node (lf 15235080355) (lf 10200743953) (lf 15235080355) (lf 15235080355)) (lf 4228309039) (lf 15101321435) (lf 17249018097))) (node (node (node (lf 1433735) (lf 3391797) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (lf 13758980291) (lf 62129454243941)) (node (node (lf 100615985504407) (lf 3375461) (lf 100615985504407) (lf 100615985504407)) (lf 103915996995733) (lf 5704933395) (lf 62129856897103)) (node (node (lf 1302559) (lf 14228168788) (lf 1302559) (lf 1302559)) (lf 105016045559987) (lf 999920078253867162) (lf 2039929)) (node (node (lf 125905692565667) (lf 15033171985) (lf 125905692565667) (lf 125905692565667)) (lf 1441185969645944864) (lf 141302345490653) (lf 3326211))))) (node (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 1026919682161262724) (lf 15436226662) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 5033730115) (lf 141302345474209)) (node (node (lf 927837191354318982) (lf 3359031) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 123159530176596) (lf 3154468903) (lf 3154468903)) (lf 14698504387) (lf 66527500754985)) (node (node (lf 1677910037) (lf 3359079) (lf 1677910037) (lf 1677910037)) (lf 846777897163571364) (lf 6107586579) (lf 1974511)) (node (node (lf 4228112411) (lf 15033171973) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 53332555817045) (lf 1153058410315186360))) (node (node (node (lf 565253) (lf 3293455) (lf 565253) (lf 565253)) (node (lf 819750800901554310) (lf 126454038577176) (lf 819750800901554310) (lf 819750800901554310)) (lf 1613893) (lf 15369789603)) (node (node (lf 82814444134824463330082835) (lf 3375425) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 131956025983066) (lf 1450033) (lf 1450033)) (lf 15906513101) (lf 16040960227)) (node (node (lf 828750302635262088) (lf 3482023) (lf 828750302635262088) (lf 828750302635262088)) (lf 105015777091735) (lf 121510330785941) (lf 62129856946257)) (node (node (lf 1318945) (lf 10201653272) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 139103322218715) (lf 141304224653533))) (node (node (node (lf 237585) (lf 3244321) (lf 237585) (lf 237585)) (node (lf 11611234467) (lf 100067638165556) (lf 11611234467) (lf 11611234467)) (lf 56630687883331) (lf 128108474425509)) (node (node (lf 46732801187861) (lf 3162443) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 138554572243056) (lf 3557187603) (lf 3557187603)) (lf 14027448523) (lf 68727060930661)) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (lf 8120639543) (lf 5839167513) (lf 141303419314385)) (node (node (lf 2885984291) (lf 15033491552) (lf 2885984291) (lf 2885984291)) (lf 139100905971885) (lf 9298167940976811344028) (lf 16577847487))) (node (node (node (lf 253969) (lf 3522857) (lf 253969) (lf 253969)) (node (lf 11879686315) (lf 125356540198966) (lf 11879686315) (lf 11879686315)) (lf 114362498449544) (lf 13208364209916567142438)) (node (node (lf 1237015) (lf 3391835) (lf 1237015) (lf 1237015)) (lf 6863008549520194945170) (lf 16174948559) (lf 16980484301)) (node (node (lf 10805813403) (lf 10200743941) (lf 10805813403) (lf 10805813403)) (lf 136901614297241) (lf 104576584825607806998102042) (lf 2023603)) (node (node (lf 55528088969251) (lf 12080783412) (lf 55528088969251) (lf 55528088969251)) (lf 12819325111) (lf 14967070879) (lf 141304224686305)))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 16644186232) (lf 30239724216359) (lf 30239724216359)) (lf 6644392003) (lf 9445746397716005126304)) (node (node (lf 401425) (lf 3506487) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (lf 5436448837) (lf 66528037642281)) (node (node (lf 18143619751945) (lf 3506535) (lf 18143619751945) (lf 18143619751945)) (lf 846777897163456660) (lf 14698569923) (lf 132507192058063)) (node (node (lf 86441664369572614550798358) (lf 15435874309) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 102816351084699) (lf 68725718605909) (lf 8389615707))) (node (node (node (lf 1613957) (lf 3522835) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 12080021544) (lf 26940786663461) (lf 26940786663461)) (lf 13758931139) (lf 1859779)) (node (node (lf 14161191059) (lf 3522881) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 126458870415456) (lf 62125695672361) (lf 62125695672361)) (lf 8707854109071898132676) (lf 15906660523)) (node (node (lf 50029859659795) (lf 3424627) (lf 50029859659795) (lf 50029859659795)) (lf 9076653869361651925158) (lf 990909030104334484) (lf 13577312605488510992432)) (node (node (lf 6509830173) (lf 12080701492) (lf 6509830173) (lf 6509830173)) (lf 4094074909) (lf 121510733455517) (lf 140754468831452))) (node (node (node (lf 630813) (lf 3227941) (lf 630813) (lf 630813)) (node (lf 12550791339) (lf 119858847760436) (lf 12550791339) (lf 12550791339)) (lf 15503777987) (lf 130307497435301)) (node (node (lf 117108257235091) (lf 3211601) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 13893198023) (lf 68727060930605)) (node (node (lf 981886983818403986) (lf 3416479) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825639465) (lf 8120967253) (lf 8892402629997261095088)) (node (node (lf 3422904355) (lf 15436144742) (lf 3422904355) (lf 3422904355)) (lf 1135011022429913244) (lf 1826911) (lf 140753999085758))) (node (node (node (lf 647199) (lf 3260715) (lf 647199) (lf 647199)) (node (lf 11879686309) (lf 138550679928886) (lf 11879686309) (lf 11879686309)) (lf 127557309071496) (lf 128108608413863)) (node (node (lf 30238650327059) (lf 3539291) (lf 30238650327059) (lf 30238650327059)) (lf 11363464596172608782372) (lf 132506252353741) (lf 132507057823917)) (node (node (lf 10805813397) (lf 12080021509) (lf 10805813397) (lf 10805813397)) (lf 136351858475160) (lf 121510733439179) (lf 135255098540210)) (node (node (lf 55528357437477) (lf 12483436602) (lf 55528357437477) (lf 55528357437477)) (lf 12819292319) (lf 6510338081) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 98966247473176) (lf 56628540137507) (lf 56628540137507)) (lf 14161584323) (lf 6913040483)) (node (node (lf 1450129) (lf 3440955) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 15301640278) (lf 16040468655) (lf 16040468655)) (lf 7315497029) (lf 136905372803303)) (node (node (lf 101715094462613) (lf 3211631) (lf 101715094462613) (lf 101715094462613)) (lf 34638307581975) (lf 5704933445) (lf 1958119)) (node (node (lf 14966595743) (lf 16643981317) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 68725987057749) (lf 68727731888189))) (node (node (node (lf 581639) (lf 3277079) (lf 581639) (lf 581639)) (node (lf 89464347790445215167578120) (lf 704552) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 125908377182403) (lf 59930162520101)) (node (node (lf 12013756563) (lf 3178821) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 126459138850916) (lf 132503030849709) (lf 132503030849709)) (lf 6376005711) (lf 16040681643)) (node (node (lf 10404368998033204142098) (lf 3252619) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653868811560468630) (lf 120960574849172) (lf 13577312604388730732592)) (node (node (lf 123705863954585) (lf 12483354682) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810925) (lf 139103322218709) (lf 1153060608667254972))) (node (node (node (lf 1679505) (lf 3227943) (lf 1679505) (lf 1679505)) (node (lf 3020251173) (lf 131953475846196) (lf 3020251173) (lf 3020251173)) (lf 14027382981) (lf 1062975421309026468)) (node (node (lf 99516339658901) (lf 3391829) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 16040714439) (lf 13429788191944442740780)) (node (node (lf 6241361947) (lf 3539325) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 1794139) (lf 1007699)) (node (node (lf 15235063971) (lf 16644104312) (lf 15235063971) (lf 15235063971)) (lf 4228341815) (lf 52232909938767) (lf 17249050873))) (node (node (node (lf 1433745) (lf 3162419) (lf 1433745) (lf 1433745)) (node (lf 15906218149) (lf 123157785346106) (lf 15906218149) (lf 15906218149)) (lf 1486230763086635074) (lf 9076843046387410583718)) (node (node (lf 84023517438318590189256710) (lf 3473761) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464596172608667668) (lf 5839167571) (lf 139104127590573)) (node (node (lf 14832345237) (lf 12482723845) (lf 14832345237) (lf 14832345237)) (lf 94905178124558541550665754) (lf 122610245001371) (lf 2023655)) (node (node (lf 88255274378863047984037892) (lf 1187926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11806195463340117327904) (lf 6510223393) (lf 3260675)))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 10201251864) (lf 100617059360931) (lf 100617059360931)) (lf 15235342531) (lf 6913024035)) (node (node (lf 1812111379) (lf 3162431) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 16912449622) (lf 12819226791) (lf 12819226791)) (lf 14832738507) (lf 16175145189)) (node (node (lf 720660063086346376) (lf 3375473) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579666835849238) (lf 6241820693) (lf 1958063)) (node (node (lf 12819095703) (lf 1187847) (lf 12819095703) (lf 12819095703)) (lf 4094124077) (lf 68725718556701) (lf 1711436586065559612))) (node (node (node (lf 1630343) (lf 3440925) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 15435874344) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 13134550210374361710628)) (node (node (lf 29138736029715) (lf 3342661) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466419) (lf 131956831289446) (lf 1466419) (lf 1466419)) (lf 7449731147) (lf 130857723052202)) (node (node (lf 120407060603027) (lf 3449251) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813337) (lf 52232641372183) (lf 141303419347177)) (node (node (lf 1008894837821472912) (lf 1106006) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 103916399665309) (lf 139103053717709) (lf 17248936159))) (node (node (node (lf 1417373) (lf 3375401) (lf 1417373) (lf 1417373)) (node (lf 4094009381) (lf 116560447045686) (lf 4094009381) (lf 4094009381)) (lf 14027366537) (lf 56631493189671)) (node (node (lf 6641530511650192507012) (lf 3424599) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282388643) (lf 62128917192783) (lf 16175177901)) (node (node (lf 4093878293) (lf 1106053) (lf 4093878293) (lf 4093878293)) (lf 8120639513) (lf 104576584825608357357961290) (lf 679987)) (node (node (lf 12013887651) (lf 10201735192) (lf 12013887651) (lf 12013887651)) (lf 4228309023) (lf 123710025195679) (lf 17249018081))) (node (node (node (lf 1695879) (lf 3424565) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 136351925076026) (lf 3288719403) (lf 3288719403)) (lf 14698520779) (lf 66527500755045)) (node (node (lf 711652314142883974) (lf 3391845) (lf 711652314142883974) (lf 711652314142883974)) (lf 103916265447589) (lf 6107619411) (lf 62129856897071)) (node (node (lf 2214846491) (lf 704517) (lf 2214846491) (lf 2214846491)) (lf 105016045559979) (lf 999920078253801626) (lf 206716307046456)) (node (node (lf 125906229436579) (lf 15033573472) (lf 125906229436579) (lf 125906229436579)) (lf 1441185969377509408) (lf 141302345490641) (lf 3350935))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026919682631049348) (lf 16107044881) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 5570601027) (lf 1153045214564942032)) (node (node (lf 1187857) (lf 3408183) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 125358553464916) (lf 4228243499) (lf 4228243499)) (lf 981897982156300482) (lf 66528037642341)) (node (node (lf 2214797335) (lf 3408231) (lf 2214797335) (lf 2214797335)) (lf 846777897163571348) (lf 14698586323) (lf 16175194319)) (node (node (lf 6375596059) (lf 15033475168) (lf 6375596059) (lf 6375596059)) (lf 105015911276715) (lf 53332555817037) (lf 140754200477880))) (node (node (node (lf 1122437) (lf 3326223) (lf 1122437) (lf 1122437)) (node (lf 1035923583015338118) (lf 131951596797976) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55531042021443) (lf 1892579)) (node (node (lf 10134659219) (lf 3408193) (lf 10134659219) (lf 10134659219)) (node (lf 3288719401) (lf 136354072559706) (lf 3288719401) (lf 3288719401)) (lf 14832738501) (lf 16040960203)) (node (node (lf 1269787) (lf 3539313) (lf 1269787) (lf 1269787)) (lf 135802505339063) (lf 117112149942421) (lf 62129856946225)) (node (node (lf 2214846489) (lf 327687) (lf 2214846489) (lf 2214846489)) (lf 68723570860077) (lf 123709890977949) (lf 141304224653501))) (node (node (node (lf 368657) (lf 3277089) (lf 368657) (lf 368657)) (node (lf 12550774955) (lf 102266661453876) (lf 12550774955) (lf 12550774955)) (lf 56630687948871) (lf 130307766132933)) (node (node (lf 83418980732527781374738436) (lf 3195211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 138555109113976) (lf 3959873587) (lf 3959873587)) (lf 14027448519) (lf 62129722662989)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (lf 31339772715033) (lf 8120967255) (lf 141303419314353)) (node (node (lf 3422855203) (lf 15301640199) (lf 3422855203) (lf 3422855203)) (lf 139100905971869) (lf 9298167940976811278492) (lf 16577716415))) (node (node (node (lf 385041) (lf 3162411) (lf 385041) (lf 385041)) (node (lf 11611234469) (lf 126456051843126) (lf 11611234469) (lf 11611234469)) (lf 1044949476048404616) (lf 128108608643271)) (node (node (lf 47830433718291) (lf 3440987) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 132506252353743) (lf 16980484269)) (node (node (lf 10537361557) (lf 10201636888) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 122610379350227) (lf 1859795)) (node (node (lf 55528357404707) (lf 12214255633) (lf 55528357404707) (lf 55528357404707)) (lf 12819325103) (lf 1008928926708908190) (lf 141303956250849)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 16912449553) (lf 56628003282983) (lf 56628003282983)) (lf 97322144410151951708749891) (lf 1153045214564843680)) (node (node (lf 663569) (lf 3522871) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 138552693194836) (lf 7449600047) (lf 7449600047)) (lf 6241787981) (lf 132506789404901)) (node (node (lf 2214797333) (lf 3539303) (lf 2214797333) (lf 2214797333)) (lf 1499191) (lf 14698569875) (lf 132507192058031)) (node (node (lf 10805829787) (lf 15436128358) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 51133398294557) (lf 8389615675))) (node (node (node (lf 73735) (lf 3227925) (lf 73735) (lf 73735)) (node (lf 57727112241189) (lf 12214255656) (lf 57727112241189) (lf 57727112241189)) (lf 14295802051) (lf 1859747)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 7583703085) (lf 131956428636256) (lf 7583703085) (lf 7583703085)) (lf 1695823) (lf 15906463915)) (node (node (lf 50031738740763) (lf 3473779) (lf 50031738740763) (lf 50031738740763)) (lf 9076653869361651925142) (lf 120960574963860) (lf 111225344864161882050265136)) (node (node (lf 6509830169) (lf 12214255623) (lf 6509830169) (lf 6509830169)) (lf 8389107765) (lf 139103053766861) (lf 140754468831420))) (node (node (node (lf 9887797121271134814212) (lf 3309861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12550758563) (lf 123157382692916) (lf 12550758563) (lf 12550758563)) (lf 15503843527) (lf 1062977070778040516)) (node (node (lf 99516339626131) (lf 3244369) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 14966972619) (lf 68726792429645)) (node (node (lf 1286173) (lf 3441021) (lf 1286173) (lf 1286173)) (lf 3825639449) (lf 6510256153) (lf 9445818464107209818288)) (node (node (lf 11208532131) (lf 16107044871) (lf 11208532131) (lf 11208532131)) (lf 1135011022429847708) (lf 53332690034775) (lf 140753998954686))) (node (node (node (lf 647215) (lf 3309867) (lf 647215) (lf 647215)) (node (lf 12685025453) (lf 116560715481146) (lf 12685025453) (lf 12685025453)) (lf 1663051) (lf 9076870068535266394310)) (node (node (lf 47832446984211) (lf 3195229) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608782356) (lf 16175079633) (lf 139104396091597)) (node (node (lf 12684894365) (lf 12080685108) (lf 12684894365) (lf 12684894365)) (lf 136351858458776) (lf 121510733439131) (lf 2040055)) (node (node (lf 55528894308389) (lf 14227767313) (lf 55528894308389) (lf 55528894308389)) (lf 860289795624386718) (lf 53332689952801) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3260685) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 100065759117336) (lf 56628540203047) (lf 56628540203047)) (lf 15235326147) (lf 6778806339)) (node (node (lf 1712273) (lf 3506491) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 15435874390) (lf 11745452199) (lf 11745452199)) (lf 7315628109) (lf 16175145191)) (node (node (lf 101715631349911) (lf 3285391) (lf 101715631349911) (lf 101715631349911)) (lf 11437260579666835947558) (lf 51132995624981) (lf 16040911055)) (node (node (lf 10671579287) (lf 16644087928) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 68725987057741) (lf 68726792364093))) (node (node (node (lf 1122439) (lf 3162395) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 14630469672) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14295867589) (lf 59930430971941)) (node (node (lf 14161240211) (lf 3195205) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409680) (lf 131956697071716) (lf 97318457409680) (lf 97318457409680)) (lf 7449747535) (lf 15235375275)) (node (node (lf 102815008792731) (lf 3375481) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 5839151175) (lf 141303419363561)) (node (node (lf 123705863938201) (lf 14227767303) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810909) (lf 123709890928797) (lf 17249001711))) (node (node (node (lf 1286277) (lf 3260711) (lf 1286277) (lf 1286277)) (node (lf 7315234859) (lf 136351522422836) (lf 7315234859) (lf 7315234859)) (lf 15637995717) (lf 1062977070777794724)) (node (node (lf 117108525703317) (lf 3424597) (lf 117108525703317) (lf 117108525703317)) (lf 12148170915) (lf 16040845519) (lf 16175177957)) (node (node (lf 2214830101) (lf 3383707) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 52233044189211) (lf 1007667)) (node (node (lf 11476983971) (lf 16912449543) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 52232909938719) (lf 17249050865))) (node (node (node (lf 1695889) (lf 3277107) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 125356808634426) (lf 15906349229) (lf 15906349229)) (lf 120410416455883) (lf 9076870067985174806694)) (node (node (lf 87421443301523) (lf 3490145) (lf 87421443301523) (lf 87421443301523)) (lf 103916265447603) (lf 6107603027) (lf 9298240007367613317292)) (node (node (lf 14832607389) (lf 12483338298) (lf 14832607389) (lf 14832607389)) (lf 94905178124558541550600218) (lf 120410684874907) (lf 2023607)) (node (node (lf 88255274414894044026257412) (lf 14630469649) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1441185969646010416) (lf 12986944728738600452128) (lf 3285391)))) (node (node (node (node (lf 73733) (lf 3211535) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 119856968712216) (lf 127005338427555) (lf 127005338427555)) (lf 14161633475) (lf 15504023779)) (node (node (lf 3422724115) (lf 3277119) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 123159932829786) (lf 16040452263) (lf 16040452263)) (lf 15906480331) (lf 16712016101)) (node (node (lf 828750302635278484) (lf 3408241) (lf 828750302635278484) (lf 828750302635278484)) (lf 105015777091763) (lf 5704818709) (lf 16040911055)) (node (node (lf 14966579351) (lf 1105937) (lf 14966579351) (lf 14966579351)) (lf 4094124061) (lf 105180088500219139439820828) (lf 14020088513050138345532))) (node (node (node (lf 1122313) (lf 3408159) (lf 1122313) (lf 1122313)) (node (lf 1342097980676988962) (lf 16107044904) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 8412670172895966150788) (lf 13134568226422339960868)) (node (node (lf 29139004465171) (lf 3211591) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 136354877866086) (lf 3691421747) (lf 3691421747)) (lf 6375989319) (lf 129757540335786)) (node (node (lf 120409073885339) (lf 3473785) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136309) (lf 12617996332616565440534) (lf 132507057856721)) (node (node (lf 1008894837687255184) (lf 14630469639) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 139100906021045) (lf 139103053717661) (lf 17248936127))) (node (node (node (lf 1679517) (lf 3408169) (lf 1679517) (lf 1679517)) (node (lf 7315234853) (lf 12214517814) (lf 7315234853) (lf 7315234853)) (lf 15637979273) (lf 13208364209916567371846)) (node (node (lf 7822122132367603810436) (lf 3473751) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282388627) (lf 62128917192781) (lf 16980484325)) (node (node (lf 6241361941) (lf 1187845) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 104575551798932480008470554) (lf 1666398938913718322)) (node (node (lf 8338730055520019054755) (lf 327697) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11732412989545260630046) (lf 15101321423) (lf 17248952545))) (node (node (node (lf 1433759) (lf 3473717) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 138550948364346) (lf 3288719399) (lf 3288719399)) (lf 120410416439491) (lf 57731273498665)) (node (node (lf 819742003801809030) (lf 3424613) (lf 819742003801809030) (lf 819742003801809030)) (lf 103916265447573) (lf 5839151171) (lf 1648379043718479918)) (node (node (lf 2214846487) (lf 1089622) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 990912328639266970) (lf 141303956300009)) (node (node (lf 125906229502117) (lf 15301640209) (lf 125906229502117) (lf 125906229502117)) (lf 1441184869865881632) (lf 123710025113761) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p2471393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cf459f8b3b16821f043d84b418a7a09345958a9f0f1a2acc3f88b3d167e1ae436c8aaf0dbe2aac3618b3b0ea60e4459c82db05aa1f545318a4f15620ce43438ae712721ffc47e8639084a14ac5644b3f8d521ef43d74b3d8ed21ab43d787c107212cee35c87a516720e1c3e3876c96730e443b287cc965727f44e28b248fe314f4126824f13fa27144c383850fe22acc3c68a9f16421604592c5e50bc602123f8c53d06fa0e141c08399049a093c12389fd130e0f0c1df8b1d00c6293c5928b2b155e2cd455687f10ede1f543b68b378d661f3259ac7751663189c3b64b2b8fae1c143e6881f8ec21ae23f8cab106a20e643ab86810efa24dc49c88090ffe241443d82ed05de02ec3f886f90d721d8459547f181761d4c4fe89c513f6270c4c286610cbe070c59587610eee1ae45498a6316361edc2238445042e05ec3d680710b7a207c54287f101821fbc0034b2b93fa27144c3876d0d662c3c3e987cd01721ea40cf8085099212b421b8ac8964b122452789fd138a1d8c3b386b90df22c6c382871502f62abc5568b250f5a1f3c253819f166a2cc45278753165621e440489050cc2082419a8a63042228e259ac33706720cbc5314b3384021952598c6790cf6193c5554b2b8eae0bb40f08655163e2aaa592c987138a2a4c3b187570ea627ec4e189850faa2ac4570868106a224dc49c88090ffe241443d86610cbe0bb41778209088e11140e18b25003602640598007066a1fbc53187f1042e2bc2592c1e10ece27ec4e189850a1210545428655018a03045558b0b800e07c45854b218a1e143400d4b158b5e018a29ecb150a7a2c843b48395072e1d9c4fe89c5130e0fa41f38b1b010a1af458e8ab30f1a2a7c2f18580962b14f45908769072a0e5c4fe89c5130e0fa41f3808508f2120c58a4b218a7a27f44e2898716422c6c3608b25072a0e4c17082e31656006a592c9c513fa2c8458d86c10d7614f44c38b1d16322acc3c68a9f090602141f3855f072d2c8629e89fd138a261c1f48393072e1dac17082e300362c6435f8b1d15661e3454f85e50b012c761e18afe963327f44c3848508f62c5654f878d15660f0c1e080628abf0b84171801a8a7b27f44e289870a7a05a42af8145028e2c3c58d88b18d761b0413b849f00c5157e29e816913fa261c54f8b210f1a2c5229ec1270eae1d543a989fd138a261c4fd89c3130a2c9404c814705c602dc09d80a902822a7c1c7878d07a62c6455983e507ce2bfc5318085163a1aec257847908de189c3d987af155a2a4c2c185c30fae1f545578ab1068a2b8449b8809110a22c447183170632157c10a821701e214f4038881f0fe21fbc003840f164f10942984b2593fa27144c38b0f164e0514598801b05c20e3c58c86c109062c92593cb271562261c4e28b0f0eae1d4c54f878d15662ccc00d82e1071e0f4c58c83e50d76298c36186d90dbe0d145578aab0d0e2b9c49b893910121ffc44288fd062e2c8c31d4b339666052c0b58167029e2a7c3c68ab3164e2ac44c389c5161e049c59a838f16322cac3604b3588021d5c3aa875313f6270c4c2876b05b60b543d98a63149e1b0c36c86df067e2abc555868715ce24dc49c88090ffe20a447e863b0c7207a40f884250a662a14214804f10221fb43f58007018202940778a9296672a7c3c68ab3164e2ac44c389c5161e049c3ab87550ea627f44fd89c3130a05ec09b83e915fe0e3c58e86bb0ed60b6c17082d508de1be438287150f66298c00d8a4f155e2ab42c1849d0802104c19f86810b861df45498937101220a447189050abe198432f85d50a7a085410b8071103e1fc43f78007014a2cbe05d8530964f261c4e28b0f165e1d94170838900362cc454f8b2d0f1a066c5938ab2966327f44e28145090a2c6c3604b2f930e271458789fd071e066458c86bb0d82127c595801b165a04fc2418063010a09d414e81de965b2a7c0a5878d02d62acc3ea87b0965727f44e28481164b0f9c0424b19833227f44e282a116312c8654f878d15662c744fe89c5130e0e641bf816907060f041df8063149e11ec24e8479164205040cd801b0c5e1aec37c87050e2a2abc5568b2515622ca63b78b278faa1f3a592c7570ea60d44340877d126e24e440487ff120a21ec33082ed164708240f081de96432a7c3c68ab30eae27f44e280850e3a1aec31087ad15561f5c3ea8aaf15620d4457389390ffe21ec1768b1f83de28e258ec9fd138a261c35f86bd0c5a18bc00d814116371c7458cc71b01092c5e40f8813809e1fc44094b1595fe2aca589c7eb000d2c4631684850d7d2c3e316862f00352c360038b0b809e1fac4a2881096130c5c583c937160b255c4424b038d0e18ea580c8c5128a232a57fc6e70dca018a57ec4830bc615e257dc6c515f30ebc3cd4af788fe108a57ac215042e2bce00380710fde251c40f4af1903e01c2577c79915db20044a74aeb882e104c35c4ae98d021df2573c6870ef92b9621a853095c32b843be868d14712b8e21d865295c30d6c51c4adf81b214c256ec0d906112b6e529868114a92b661a2835b145d2b5e544868115152b5621d852a95a70cdc1828ad1868a0d445224acf959e2ae455f867b15852b3e5678ab50d022ada567c67d0d0e2af2566ca950a8e2aaa564cac915962a042a38a84959715342a18a9295932a3454d85411561) (q (ReplayFast.packedGroup 6 0x21ec3ff885f114e008c00f87db13220ac411883150faa2fcc1fb4c0196f60bd25ffc95711f5237649e88dc97fb255c46c4ba7821625941b380e50ede1e2434c8ba712d22634104821116ca25c25d6cbad046d2f86011801f0d060ac411d4ba78cf21a7c34c8be1174d2fee5fd898c97c326345f0898897f72dc44c44bf99046245c44f4bf78db21eb25fac6210ed92fce1d7899897e31b5c3284bef8a520c2a413c80712851ff603887fd104d2fb61d2837497d713f42e7856097d31da435d4be7857e0bc25f2c3630f11042e085897c97c70efc3d94be1979e2dc25efc6eb00c52196403886490c324f44304bdd97ae1e725edc8fb0c792dc6012802316e12f6621d864e977b1bbc5de4bd795da21f25eac6150cbd2f4e30a866297a30b6c1f28390821703ac4b8854b0a92042c4ca89850fba1dcc0128023003e1e0c33c86a10d321a7c4b48991131a26241588615047618f45e7cbbf10bd2f3638f87ca97970a740424bc98d2a1e0a5e3c4410cbd2f161b1878697872f044534ba78046007c33c8ba69783253443d4bbf929a23f25dec6f100c52eee582885c97731a843c14bb78b662ed621b852a976722144ab88a49763200449d4837928a20da5d7c93b127a22a25d6c6790046007c108823b131a0ac434a899097571b1433d8b5c97530efc1c84ba7846e25a25d2c5df0e361f2a5d1c93f070219825d0c43d00c52e7e3b982d306c60cba5cec3a10f39218e40188629737120c2c04b99886614aa5cbc6f500c52e5638587cc97271e745c8c939171f25344a54b8d8ffe252c3ce4b8b8fb61e0a5c4cb0510f12dbe5b78862970f1be43384b838a0e2e0a5c2c4850b012e0e2d0857a9703201c4414b7f9272253443d82f091ab253446a4b7d8c7a2dee5a3887e96f31b144c44b7796c224da5bac93b127a24823fbc7f702692dce2c4879c96e3185431e4b6f924a24fa5b6c7ed10ce08fa42ac93510a92dae3818670912320244484b69804600841784b67887611b258cc6df0f5d23064108935118121b658c887a8fef20ec3fb886d047d2d96169877306c60cc25b1c2c1074a0bb25b0c95712092d7e253806296bb185431d4b5b82ee171c24e84ab0d7d2d663b78b578fba1e1a59ec49d16792d3626a8b4c96ab1c8426a808496a7093c3604b518e061b025a7c1e106152d36150808496971dbc3ed87ca96870ce433d8753056208440f78661167f08cc482895710b92cf624f87ac87071dac1c1857a965b18943b64b2b8e222c963eb87ca963f23f458cc94d12712b8607880ef15e9242e18b86610a7b222c1c0c925121506fe1c081bf1685112e0f08654870327f44e2853d049a0e0404283e908961ad40df8ae1163e2aca1c0cae1156606fc29e844b0d5e091c4fe898708f2018c1e18b3e837f2b84559844b0a7a091c4fe8987037e12742df8062837f2b84559853d08961adc357824d049e091c4fe89c5130e1ecc3d68b1907020e141be83c30036018c285847909361db404285330f72029c06681bf03452c7e59e87cc95c3112c29e824d049e091c4fe89c5130e1e3454f8485090611f4590801b010a018c570814705c60fa458dc17707212b86225853d049a093c4fe89c5130e1e3454f8485164a006c3f8c1470af5112e29e824d049e091c4fe89c5130e1fc422587630ece1dac5908a9f0f1a2acc58d86b90d862bfc36f86d915562abc595839107d20f940428a6315c2006c056850b07a61e3455986c3167a2aac3e584d3165a2c7c5644b479006240258fcaab0ea6261c3c18b470c7628e410181ef0616293a570c3d3029e2a4c3b587670ec61d4c200850908362a1457087b102ea2b245968783168e18ec0f0830b163e293a5a3c8fb101222145a34b4981d60c625a3c7570d321e1c5568a39066e2d161088316965b19e433d866f15592b861e987570ea627ec4e189850f821f5426c8ab109b61a1c1a28ae1126e24e449d88090ffe200444288fd12420c6418b86390c761cd407781c308520abc5864b2b930e271429e824f08962c8454f878d15661d9c58d86b913fa2bfc3f880b7026e006c5968b2a9637261c4e2853d049e112c5908a9f0f1a2acc3b587f113fa1aa458d87af07d21f541c880b700362cae2848ac888972cac29e824d048e27f44e2898708962acc3c68a9f028a051c09f8b2516362c3c0318579168312ac35c444b8a7a2cac1c687f1049a093c3a989fd138a261c5a087b30f622cd43618aff0d5a1b7c36c87d5155a04ec09b876d15562abc5588acf003602143bb8a63068a2ba449c87ff11fa18e4212844b08452d06595853d048e27f44c3816b00c616f457f87f1167f1ebc59ec7d515912cae59f89fd0a7a1fc45958581153e1e345598b3d130e2d0457f87a50b7e1f2c5a1c76f15912d0659f89c513fa14f43f88b2b0b022a7c3c68ab3167a091c3ab89870d721ebc3b087690c4e2c3c3eb87d50fa62ab45578ab107a60f94531834515d224dc40488850632039405c817500c616f45644b3f938a27f429e87f11656160454f878d15662cf412782470ea6261c37c86b30d522c6c382871507d22abc556839105b60b5417187af14c6293c00d87d515620ce43408ae9126e2024482865f0882108c25380630b7e2b2259ecb3d07221d943d986a90fa52cf61c387b10f761ecc59dc6ad0ed92cae3f8853d049a2cac54f878d1566) (ReplayFast.packedGroup 6 0x1dbc59d8a090f061e1c19b88d913ba08d44f289e1075e0ac433c86990d3e281450082110d8a07bc3d18233180a252a46cc67913ea1f0c5068b3b1412327450888050b9a160c04b809101d615244fe86990d3e16845028a0113f21b1430a84fd0f1a1e644a4894f1012200446c88ff0a7e31ac31c4ca78f1e0e943ce47c39676282440287c312961ffc49c8ca713ca0d44654cae71951329e4fa8ca70f86252c3ff8939193a284459d8a09100a160c4fc878d18b22bbc654c77d1402318e33c8b6698b30d141ae8c5913d2277407c80d918c51f0e64e8a1116762824402858300ee01cc02a8051173a27b46548799185a1e7436186c513ca0e6450082d50c4232cc3e186b9090e005c284814b0eda1f1c64a47c385aa1f0c3e4876d18ba3252659c5070ad21db4656c7c30d7132a62c18c9d14222e744f68b3b1412201402989630f1a27e42ed85070ad215ac4fe855313ba32a43d18399075e279406c82d50a620c2c1ca843b03a2080a654c05312c61b0c3628a010c4210ec35f85310caa093c06c8200967727d459d85fb0fb627f42a38a0c973b1e3c5ce4c9f8f1e27b259dcc9d1422160c04b809500a6014459d89e90eee32b45068c9f0cf21a5434d8a051402278430a8cb31952253c40088ff0e0a1f343a783e50d860f3c5ff863b13ca078461f4cb3993a28441d78bc513c9327e04b8095193d32b6508870519592d9e04b809116cd32b63bb8097012a1d4465689390ffe252c65483a113da32c61f287cc995b19e43be835b13c12cee2c18805193a284404b8095195e283438287510e9e32b436189390ffe252c654879907320ebc1d0878d13ca27b44fc82d50a0e15ac1c883950f8e2cea657c705012e02543508750995b19e43be834913c132ae108831a9953025c04a8ca10f45329e2ed8ca58a8e27f2651c7050f99328636187050e9d327e3828750993b201403b80730b5616d42f34aef95ce1b145774c9b96c2252264cc79d03de325e4aa8b8105d924764ab891c992b0b541c84c938d8627b41c887690d71324621d8a00991f03640924c8d95de1df2645c52908c9322615f82ec989f11046274b2781762c9a643c3d30e5a1be43e64c8581a60c2a629c7d718a5320e1b580d906d92ffe0f78b5c910b2ffc4424c8183de18f263fc6b3072d31f634a875098f71b0c31c4c7988922306460807098ef19e434f8a0113c2185463ac2110cc1222649e888898e724f4484451f85e2147c31e4c5f8c4e1ae262cc09301220cdc1ae812313b920164f889f518b227c404888050126317c09189dd0a8a27d2638c3990f39317e40289f513e2025c049809100ee2684028896318c217ec62f854513ba0474071801718e21e0c3b8845308d531c604b809100ee268402a89630d3e10fc34c845308c9317e1b38c5e98df0844636c2b1047131ae2128c6988821192630c9f1111a27d2402c9f513e22014446c54113f920164f889f518b227c42e685fb18c227d462f89e5012602440288963100a03e41b280e30249201607289f113ea13d404b8093012201cc4d0805512c627a408082bf002e029c092833713c231a4446880511c214fc220846b0d3e10fc2324c6986360c6410883d3140a1dc4633c7150f993186049809100e626846308c65141a2f1407f8367024931962a189f498c7024c0488073134203f40808361024931864fa80731342029c0808c59178b1dcc5e24c5f8a8a277262ec07300a2316e05b814a98b3150c5064c578842121a62ac07500e60efc5e283ee98a7025c04a87050db21d3a628c2b10e59313e37c865e989b143c0a44c4b8df21f2a624cb1f0c75311e1108676988b16943d84c438fae1eba456c7d70f59201e40388ac98830b1c18c4aed95da23fa61fc36305a60c1261ec6f90cc130ee0758c3987aa0c6261bc39906091fbe4a387ee962f2c5c0384c3584ba09641ff4c33857e0c62618c1a907ba0ff2617c39b07f12c4e1a882c107360bb2408c811009d2bbe577893a8fdb1fb45894c2d875e1e72615c0c305dd30a63b6841f183a15b43d64c2796f618ea462c94511890f36209849b087d0f2e1e6805d07953096283857a98471ec43d785bf1779308625284a10c9d307e10f8670983b2cf42434c1b894e10fa387c70f0ea1306654a867b152d305e4c7898b182b187c3294b158b622c52609c71109ca1d42608c44f0cdd303e3b38530981b301443d4c0b8e0619ba604c6970ce12f8649f877c9107036408f48279106209c3be46038c0614d25d6c54312f12e9e4bc854312f92dc621d853492cb09cc0314901841219c211ac3670f0d042e0858235069a25a2401c3370f1108d60858995046a1dcc4018970846b25b40858995066e1e2433c80e50046007c401897116ca0824350899112d20ac411a885f0ffe23f43c54803868225a23c5c6790d3e1a645fd410b932a2f845d3896d021625940118021175a30243b9877112e2263415f82f110fe200c480878b0cf22dc434f89889813042c4b28ba712da1e1c5d6c02300420d944b88969057e0bc443d87ff10be2eb4603c76f0f05300e3828b4a97e713bc3818748975b008c00f867917592f864ca8c0317e625c43b987890cf21a8434f869912d226444c4898d16e22f3c5f04c05929a217a5f9cba712da008c0108bf298072e9c4b6810b12ca008c010836512e22fce4b482bf05e2))) (q (ReplayFast.packedGroup 6 0x337634c877119ba1e2266fc54113e1337649d87710c4e014402a887b0b96141c3b687c300ea01cc38a87cb0fa615bc18f83ee90f71f0c43d48d7927a235a66dc38d0ed921ee3b887dd10f5336649e88fe99af1adc2c04cd5857e30b419c8cd49903185433f8c8099ab253c4448318911f22bc4474cd394021884327455f8eda1ae435d848503ba157a667c6b7072d330605a8148993b0b4c3b6493b8f86025c049805100aa24ec4f885c30b923274632cc65141924ee66085b513fa24ec46c4cc9812e02444d0807708d611b4217845298ab0efc1f7493b998224ec3e18cc90ede1f2c382876f0f961f3c3c387830e2a281450486f907a6014c0288ccf0d861ebc1cc8c55079233341f288a913d224f44848c76999f2814504876f0f0619e450089e1199e24f4668c92118a1333e4f0867911fe24245ff89e5178a31dc4f44bc98ee22f22666c33707ee0ac44f04ccb8ee21a643c14cc98faa3302663c771198b1a643c44cc18f86025c049805100aa171c3078cc119871f745064cc193ea024c66083370122152c4ee812501b20d444f24cc18f86025c049805100aa171c30789f914221e3449d8a010b061f745068aef0fbe282265fcb9d197b2e443be4cbb87a60cb265cc2d517e9318e16d8bf498531a44338493b8f86025c049805100aa30a42e3860f0b9228442c187dd0ade28344f68c63173a253c49e893b0efa31661a88c5896cf1a7c5b34cb7924a248a64ec7e30c1d30a63e18621193a283436f8c288abf157c1284c2980a6014403b87d50ede1ebc3e78c5507920df41bd8c290d7d32a663289f098b331644f24c9d8f86025c049805100aa32742e187d90c1d32762da880498d70b643b64c5d8d3a2f625e3c015003214425c2c75b062d2b8618c8ae1062d2086410807096771c143e84b378d1e193a47bc77510f71c543e548018dd2310a3ffc8f911ed15be2b783e513d21efc3dd858300ee01540288a11100227e42e385c90f1a1f743ef8a0d14120d145778a01195224e43ff894b0f3230b436189e50c421ae416a84870a121db2400ca110ade0f944f487bf0f7620043ee87df141a28241a2887b1642252c3ff893915d22b9c64e8a0496431da43b387c30b0626844b18b0f0c42051c50085810d8a1adc3d18399072921ee4d0896310f615b45a98b2090f71f0c4d08963101120062b787bb0f86268402a805112c6172c283880110131db42af8389170920064fe856f07ca27a43df83d30f8620045a588d890031da402880550b96141c4fe8a110f86160c4d0805312c628243f48b0f0c42051c50085810d8a1adc1ca839907a21e8c647894b13ba1ffc1a181af114e0fe22b7c7c300aa014459b856f0faa1f6c3b787dd0fa6171c2e5850714221f0c2c189a100aa014c4b18809071e0af416d855f05aa27a463589e506721b0c37b83af086a1e8c4a7880110fa2cbc17748099342258c35986a90eda31ac2af456f941a15bc3ef8805900a27f22b7c56f0eee2cdc3b28391141a1d843db8a090eea281434088090ae227d435c87a5141a32cc3f448098b0601dc039805500a227e40a58017090e1ae436187a514221e3456c8c8c8adf2cdc3e187d310120e3c1c8856f18ba1acc3b6456f8ade051c59d876c90131f0c3e98a09141a160c16d82d513d2279419f88090fb228441d7887b05aa279416d89e9067e26844b1855f0f86160c38a8c6b140a1b0c5748b910f4521ee4fc878d185a252c38a87ff140a24e45744809941a0b544f282db13d20cfc17189a112c6157c3b58769057a1f0c3e986f914122cdc039805500a22f1c3d28cb70b86052c1c986b50e2a28145748937127220243ff890510f632e421a865503c22cbc1784cb9941a282450286811402185432f8441085e108a65bc9a112c6157c3e18c6b8ed61214588838d0b012f1e16a89e505b627a419f89a112c6157c3b587690df228243e1858300aa014c0288a110b96171c38a8485140a16043408ae9071a24dc49c8b1110121ffc36186f7120a252c21a879908461d4c5e34b3780a601443d48b3705aa0f4259bc7a900a601441e887a914220e642c18b370fba1f7c5068a0918d61ddc3ba89e913ea28141a28ae912721ffc4a5879d0f1a27e4659c5a10a8627c2635c7c300aa01443e98cb30b9231ac02a80510b9226844b18b210ade32d61278396996728445068a090b0616844fc878d0f3a252c3ff893918b232a264ec61f14012cde3d487c300aa01442e585c70a0e2cdc3b787d318d71db459d81470b021ad41cb4b3b9342258c5874b3793fa236650688058a8e27d23e1c80513ea1f0c5068b37191e277446c85fb0a9227f246cc8d913d22cdc3e18bc514192cde46c89e90f8628343b78c9d00aa014c02889e507a22cec4f68bd105b60f942b58c5d0b8e17ec3b68b37071d2cee64e8a11075e23644f487c3141a1dbc59d8a0913ea160c5ce82c11296253c3ff8801114e21f463589fd0bf61e1c19b836505de27744f082b1021e0ffa635c093012215244ee8365024a02ec4f0834d05dd236640287c3141a327450889f50b0601dc039805300a223642fd87c10f7a27f42f385070ad215ac2a489dd191e27941e883af057e0ce4635894f100221f417682ef017614c421d8a01192707bc4f04c8f812602441b38c8e98d72e7464987a2980b1d4c33148d98b06327450887c3141a) (q (ReplayFast.packedGroup 6 0x245a47cc98f11f123ce4c588f291df25ac47748eb92ee23aa472c98311c902164b1808491c7258c47148e192c2238201bc027006d228e00e88a28087009c0214041811200bc020408592ba0212009c013010900460088084801f003c042401b93a2006a499c9bd003524c64dc801a925f26c400d492d93b2006a495c9c5003524a64ea801a924b26b400d4917934a006a47cc9cd003523ce4e4801a91df26a400d48eb936a006a472c9c10035238e4d0801a91c3267c00d407b80f6006a03cc079003500f601e801a807700ec00d4037806e006a451c959003501f603e801a807300e400d404f9146013a003c8a3000d228645188a090b7228c42d407191e601c23fcc8f30ff1205e48b88168ff7245c3fd47f5922e1fd242bc91710ad1fce49a87f2909b24d4426482f926a20ba407c935101d231e4a388ee9167251c4634869928e21a2425c947109520964a28824913b251444e4867928a219a428c94510a120b649e882c915f2534495440f929a103a44cc94d11c9224e4a688929057255c415481b92ae206a43bc95711c5029645780a490eb22bc44c482391f2208a438c8f911d520fe47c88e084c72494131475f92661d7a41ec9310ebd20b6496875e905724a43af4829925e1d7a207c8b3081d0b4643b82d0904b21d4168426390e2098a0c6c83f0319058e41e8162814b20b405248239056029240dc829014901c64128070902f208c038404f9036013a40ac815009d1fee40b804e800f1fec00347f98ff2001a3fac7f5000d1fce3f980069ab31a1451f4b538c5e2d4a57ac03315e91fae01187ea99d718546754d3d8c4234f25cac775172933d601e8cf499ef1a4c67b4ba985aa2ea25ffc67f17fd2d5601e8b5481eb00c407a4b518c4e2d42159c08d056506c604581b0818f008406341f7804607da0f9c02303e507d601181f481e700c4079421b8066086a10cc0330431112601a84488857009421544e1811e1382020c01f0081306e0168c1a88a700f422944f1812e13c206ec02901b9038601480e081bf00a406f40e38052038a15bc095056d0ae604a82b88577025415d41b9812606e20dec0930379010e01b8042969b00f45a640fd807203f207fc03901fd08ae01d822a844b00ec112410180720402103c02b040d06ee04981ba845300ec11442278076089a21fc02d087d080e0158202840b00ac1024201805608021e6c02d07991fae30a861b0c3a001c0fa87eb128a21226abc75b059207cc31d4d55835e0d3c1fc4d5382ee172c6a8c06107a1353e24185789a9b120c35f4d4b89061ae26a4c4d709921d426a3c4830c4e1c5c35c4d45890613626a1c33d16913506354865090fb24f443e4d3f8ede1f3269ec6e10d72126c3274d3b82d60e4269cc19b072134de36d86dd00c534d657f87ae9a67091c1c7481d903a01c2698c4790d7116662cc8d2f876e1e72696c28f051a0c5a695c15f05dd206602788f3103134a636186549247162454148f59246249447a4d099a121caa693c615150d2fe65fc80708fdf1fbc00348bb91e622ea5f4cbe9071d22e649a88b89a4b0e641c748b7928e22da691c1d903ae0e3a690c6210ca1347e3c685890f3134763b88788929725344a5879a9a37099c1c74d198e2a1f4a68bc2150c3a198268ac4e90c11344e127838e9a2310c43274d0f9502152c50d491d8d8a342a482c91d1209343627e8a829a171cb4684c79b1a0f2e3c48f4d058872193a681c397071e05a44584d018d861cd25efc6c30d751bb63768bde99ff18ec31f8617085533f63448c5099f7141c2d587b1184a33e62bc827702d22cf40314cf78c3e0cce227867486570ccc3b2832a98b70b6c3b6838f072a0f8c62d4cf587c62d32679c86d05d933c62df85bd00c533be2dc85bb00c533b602f8061079133ae33e877d16ee198a674c34119cf0b1c672c3d5062d24ae495875e99c30d04446c211111a197a66ec7db17912f2e01d8bca99a71c4c1f387cc999b00a4016853099930fb43e74cb385820afc52d4b8b83de2e2c5ff4c9193aa0212634c76f153520764a2881c97172dec1764b0f805200b429948d993ea24ec46c8cb313f923662af88d8901327d4404893a92131694564483580e203cc4118917106923fe16082ec91fb0f9419a48098b5620244f8488d8a7a0c5a43dc7d518c1157e49d855f0b5627c44fa88098b4a22322b7c76f1715157e2af8a0910f633843508cc88abf24ec6708507142221ec50287c300ea01cc0298963134201543918cd310121be466e876f0ade1f4c4f683d307de0e8447e894f129624f44a688ff1212229c6668b6714021bdc30a855f19221da45878531014e0cc463482090cc5338e3618c9f85621cd247eca110f86202466e856f13da160c5ce480990f628145088ce119a62d9c50089e10c2a1b144048c69084a18e447e894d123e3142404ca110d8a21ec50286150b063384669865f120e25344a588090f3215bc64f4cd38cf23322634c097012231a2648c4250876280430a86c5164319ec31c48098b062844670880919a61e643628c909013284449d8ce10a0e1f0c4b189a10f1e27b43b787cf16422022669cce319a50c06180865299c71e64362869f1401334e3cc86c30d8a334a670c7c3012e024c02880550b961f743074cdd8df231863b787ca90f724ec66e85ab10f6318266fccdf13e9) (ReplayFast.packedGroup 6 0x3b1a76ec35513893b6e2a58a9c9db31dc434a87889d170b7474543a7874e3b5e366879a9dab15045244ed384be1e6a768cdc914913b3e1ac81af07f93b361088db29d97187410586609d9322dc40981ed19fd39d63498e749d8f141c56a4ec58176303a761c81303520a9c5784c0f8d3e10ec60786529d8316ac2954ebf850208e275ec5070b562b52749ce9303613aee5c788869d731a7c3284bd797ae329a75bc7731d5d3ad62ca8a809d672f5c1774eb193062a1a757c6a10f110ab615686cd0e593ab62c48ca686bf023c1af491192221b4a755cdc3146538ae1a78e2a9bdb0e6c6f64ea988da193c23484a5098e13c2753cd8f0afd3a5674a85789d4b1b5c3274ea3905e031a750c65512b21afa74fc50f05be1db274ec4fd15353a5e2c58e969d370e6c6aa4e999d1214ba596c2dd16593a5e095856081e703cc29f4e95833615fa749c817108d3a4616e8e8f8c5e1db2746c2230ced3a2e10e832c9d13059c05480dc9d0f059c2994e858d0a08443be8b071b6534ae1608d2a9d071b7c3d94d2b874634aa715c2c11c55095e1d3879b04ae0dca740c549149539fe36889449cfb1a141088e7b96121df273cc3a1035e0fe273bc9e5001e004c0088924924716544914e758c3e2f62739c43b182939c65538547152139be0c180a1026932ae0728caa9cdb185433f863c9cd70a1c11f48f18b3e1fec4784e698b062b52733c01111dd399600889289cc7071412a823e9cc31a845344e5f95da1e6a72ec1e11c3d396e505854713e5396621d85309caf141c2974e558a8e274a729c1e31619394621a852a9c9f03141794e4d8ee219da725c54f142939263d887af0dea2c52723c6190c2e1fba720c6211c8113e627c84fb0fdd39160eb82509c87010411b4e2b873638aa720c6df0ca138fe41588fb0c7538f6044808d047538ee093857a9c7308f435d4e3785060a341194409881222ba71ac69f0f0538ce4c58e318c421952717c6df131538b636f87ac9c57030c6aa8bc305dd38a631782450d75389e1cd81a907f1389616083a31c4703141774e218026003c01d468f8c3e1b5c3474e1f8c421b8c32a468f8d1e194270ec6c709be1caa413c1ef0d16209c47f4e1b82e614ba70cc1ef0c7d33e63d887ad19f215ea67dc5ab0f621eb413b8507161e33ec70b817300c62cf42bf80a91b1d385e28385ab0a5d385636f86548a330bc43ac85190c79384e2a78a1e97132e244d24e118a0a1fca707c5bf15fd280e50189cb162d38360f78b27977e2f0431e8b2705e1382e28188ae9c13083c1058af29c0f0d443be4e058ca6193c13a82009c070ac41fb4e0183d60bb26ffc2b112b937ee36f8dfb19e21eb26fec5050a0604bc5794dfb8dea18843d7827304d2195435d86bf086a134460e4df9951e37de5598df58a822a726f9c7ad0f5e2cf46f74df18c421b7c3d687af0c9e129c6f7c1770b8537b6158834d07ed37ae09a80c7105e20e26f4c61f0d221dc43374de78c3e193a6f2cab3158e378e2a38a9c9bc3031c3fa88309bbf1dcc1b287869bbb04c45864ddb95562a542e78aa09b83370454149f993f2004c007801111c937666e38a869baf20ac43c89a492af0ac44ab4dd58c2a1c545514dd38a822a7a6e8c5411555373e3b787ce9b9b29d4537854114e1372e5248a4f1b9315045254dc79556150454a4dc59472370e2a08a349b832a7c6dfc541152136f630a88ae9b7729342e78a4a9b731c5454b4db7916611d26dac35b06a228b24d2c39b134936ce16383169b63090435e4daf956216245534dad8992134c2354dab87aa0e841fb4da9849e340a6d3ca390a8e28d21afc4df09ba2c5a1a5c34b145e0d7c50b434b86960d245094da58336052a6d1c6ed00c610f432a4da185360a7c0ef4d9f843e19da6cec24f1a6e1aea6cdcd370d71366604184cf1b2f1b044b182509b2b1a5c3374d93833e03fa6c8c4d308a5363e0cd81489b1b00ac01483089b1718bc6c4c2d70ed9361e39b873d0d713616284862d0ed9360e0cf80fc9b0310dc2324d7f885e11926aecd671ab935f60cf81009af71a243468ab89af335e45178343142535e61ac8341142d35de5558589154135d653289c11489359e6b38a930a9628826b9c62d0c5e006a6b8cd6f0b8e14aa6b7c53102ea14aa6b6c2d90a161db24d8c7c30b5226c26b5c78d0f1e29ca6b4c2650d75359e2a385531439359649585471265358e4728589125535862098433139926b600a82d91359357e3c78ca70f321b145284d5d95622a6c2a48a289ab7293c525854714ad355e1d2878f0d8a27045eb879a97170b9401c803b0655276602f814893ab00ac014830c93a300f401d86768a77185410888af0cc614ec18d49cd8d72258c37b49c98caa25660e88958938b1a343be49c183de2d8a4dec6b912c61bdc25484ab0a6926e633d8a3c936b29941b28a22936315a42d6896300c526b606989a986120c1c1398202934b0b041a689a183de0bb24cfc3d506820fda4cdc4850845260e34f878892c71ae413586c092bb06bc1ac83fe92b3099c1004957858e0f541a08211062e25365d983f6928f0d0410882390a9201024a2c1ed16b923d62fb88f50e6924f615f8d56926b19fc5c5401b9326006a499c97f126524c64bd8930925f25cc497492d933624b2495c987125524a64cb8928924b25bc492491792ce)))) (q (q (ReplayFast.packedGroup 6 0x40661268396a02b0024006800b202a24ca80bcda5010a0a6c1cb5015a02a15244c3501592fe40542a28ef0a02b0024005800d125a016402b82e707a225cc4bf80eb05ee00b401490150b06151449885311df21d8c472878d19aa0f4c1ea88eb07221f746d287cea02b25fc01680290a6a15144bd501386d21e1a808c6c50f45403e48b8545126540362a08932a017015c016802900b614c479685070b8d3d9e1088f66a013194c3b08782a00f3acc3cd5005844a19da801c69318293f96016802b0cf21a147f250018d9e386424987989fff02740994ed7876a3b5a7fec00d001600247fdc54b12652c3e006800b0012261c5878d629ff31b0c7184ff78c42194a7fac5070a65226e3fd889a9f8700b401386791f853fce2cd8798961f003400580090b2a2c3c28389309fe3154c48b4c7198e20e427e4c7631f9225fa7f7c7630f953fb63b787869fd715044bf4fe9871e1aec1cc86c30f453f9e582831a982f19e4016802b0d0e1a0460b4fe5982a263a7f1c00d001600243b087751fc623e27e4c02d0052003400580090a863f227f1c02d005619e433e8fe18ca6262a7efc549122d3f76638830a9fb71df47ecc82b126d2e8e108834917462712485c21112160bdc19b833b1faf36344b74fd587a617343e94e2787b2389a7e9c10707f13f461fe815907ed3f3e3ec87ca9f2318547c84fcd855234b43964fcb8bb61f3a7cfc02d00563e7a7e4c53112613f1e12686ba961f003400580090b06165458789309f8b35944944fb9922e03ac4994107834a03940148027020e04744b342f7801a002c004876b05ee3ee27e1c4ef08d93f0634581ef189331243be4fbf8342066c1c94f8f9f163e3c0dd42f7801a002c00482f71f7b24a47ddc54312653ee666689309f571b5c32a4fa78e261c440424fa38c2e18643f64f93856208ca7c4c21104650bde006800b001225fc7c9897b1f56002c004800d0eca00a40138fa306ca3e9c3c186a100360bdc0d289d5823a35f4080819d0f9d0bde3b28fa70f06002c004800d1f12249417b892d075e23bc4ea82bd05620ffc454887d05da07bc34f898a980b08446024fa78fba3e9a7d1cb591f4d3e2617b8f891f46259a7c4cf931f1225ea4cfc2b1133d3e262a2897e93ab0bdc02c8057066e38bc4b782d513a938be1a6896a85ef3e9c3b287e30f0e3e9c3f18f890f620e643d686c3057a00340058009066e0bdc4928e2f131623bc49a8fb79996263a7dac1ef0d120ac47a888a907ed3eae2a289169f133e9c3f1897f0b6a25ec7c48ccb1f6a002c004854512ce0d941b38fab05c93ed60168027001a17e47d9cd9108c938be3b48e2e9f133e9c3f18f889f6304940908191037538be01586311c5e3ae27d7c98b0dbe3ae27d3c97f130e3e4c7d34fad842223ba7d5c7650faa1f3c43d8fa985420fa438d80849f4f15044bd4fa58d8a006a7d1c05900ae0b541b389d5879e27527d0c429084e2c327cfc6c30d8a19544c54f9d905625227cdc76b0376063c7c5857a9f3306641f74f9787a63e5638e87cc9f271dac6664f918e2a263a7c7c1930f9d3e363ea87869f1706540dd4f898eca1e1a7c3c6d107621e8a7c2c6e30dc2018a7c1c2110c360c6c07787f29f030d9c7bfc0d9060d3df6350846c9ef7106c26384529ef311142238af29eef0f141e3806296bf1ebc3d683c5078e2d7a4b2c7af0f5a19440bb89649ee70f041e18f729eeb223c3af4f7399e2018c25487ac9ee333ec2d587b10f5a0f041e184a900c53da61398f689edf04fc2bf4f6d89de11aa7b5c41108a53da60b483d09ecf241c3304f65872209a41cb4f63857e0ebc49a4f618742255a7afc72b16ea1df27aec2b10d1a1cca7adc3af069a07bc7a84f598c261d9c79586389eaf33f47aacbbf123d3b262708ec911993d4e1d981ab07fd393e3cd879907660ec42478e4e9ea3336443e863b1e9f1d6c1764eff8b6a1eb43d882771dfe018c7a6c4a51e97181c308819503713bfe0b781731dfd3d261b183611ab93d1e1f2838e9e8b122c2154f43837e1e4453a4ef79dee18e27a0c78f037e29d279fc9fd0022003c4954b0b83d22c2a605c62718153cf61da86d10f353cee30c82c3115d3ce61b1832c8317062c5784f37817a0b141774ba18a5e14c40bb8ba09b2f1da46cb4f358d161df2799c011002600e2413c355104d3cc621d8ad50a6a1d8c3b5811b02260cba797c54b15293cb6014802d0a693cae212852a9e530bc4793cb7b1cd92cde21e8b369e4b1f943d64f2389ee1582790c9390ef921b643682ee9e3f1a1c51d4f1d839207d278dca330a8628d278cc0c10fe53c5e36287349e2b186c4164f138d8a1caa788c51d05dd244640c89109e1f0784786c43b0ca93c2e4a488770ab93c262a189b69e0f21d44aa4f058d1a27145b782389e0704c409580c69e030aa41fb4c2b869e30aa77fc7e30b6a14d429786110ec6116c3c14efd89ea28ca77dc9a515293be628385a10a5d3bde5a388289deb00bc01989c703de08da779c08f011a1cca5cbc6f3172d3bb671e81ef13fd3bae3108eec8f871f0c7754ef1805200b44bd85b50a691f0e04980970f861842777c48713993bb6015802d1c293bae04980970c1d3ba640e8ee790160102727c4e1009e23421d1c2c10746393a772ca8b0a862a62771c39b1c053b864d28aa09dbf152c54c4ec78b42) (q (ReplayFast.packedGroup 6 0x305c00e82f700b2015c014802b07ca0f3c4bb830b0f1e249457c8955100e37b44b5496187ee1e6c4adcb8f114d15ce2b9848689f313e44c7802b005a400a27cc02d00563fe4006800b001223bc7f28c3d0efa250c403893f196e24e45c784f900360ac400e830f12c2256c4bd872d07fe0fdc37d86fd0302205c775889f125a0f7c3c7879a92f70034005800905ee00a4015897a9c671d8400e82f700161f343e78fa70e26067c70ac227066913e631084f8987b0bdc19b83551fad2c3e016802b1fed25ee1cc830b124a0ebc4bd428b851609fc1fb497b9dd624b24b9c6211c29235616584fb115d13e6016802b1f550e162e68c02862313bc307410789de181a00ec00900160034083896f12e60e1416388eb1f3e24b43ad88d500ae13e42c18f2d12f616542c68987161e23942ed8fb307323ebc494901b127e250c1c088071c660f4c188801d13261f7c5ca90170fa223e47f18c3c803b0e14004800b001a041c4b78973058e23ac7cf892d09f2160c796897b0b2a261c587858d11ca3ecc1cc88d500ae176c7d789292036250c403801d1c653ebe3b787dd046a1f3c30583e9037138ce004800b001a041c4b78973058e23ac7cf892d0eae1e6c36185db005a00ac7d78e329f67041c4b782f7005200ac1854faf8012002c006810712de25cc16388eb1f3e24b43ab88d50f360fe436281a513261f7c3054f9f85ee00a401583bf061513e61c2875711aa041c4b7897305ee00a4006800b001200ac3c984f91262402c184830b12fe0e643ce894f12aa22245d888072036265c7d983671f5e245c075831c89f30e143ab810712de0bdc014802b09f23f74587c98711aa041c4b7897305ee00a4015894f12aa22245d888072036265c7d9830b1f5e0e647e9831c89f30024006800b11aa041c4b782f7005200ac27c894f1762406c4cb8fc9061113e61c28757020e25bc17b802900563f721c2c10712de25cc17b8057005a00a4006800b00b6002401584f907a60f544758f9f06160e641df892d2016172c5878fe90f460e143618e329fd33e7c083896f00120034005897309f20f5447582f7005200ac18583bf201625ec4c3830911aa253c5d8901b132e3f261b3854f122d0e161cc82f7001a002c004879d0f4640443c686c31326239438283850bca178c0428fb7049a15d435e43858fa61d843b18fe9070a15ea7cfc4f9001200340058ffb0fb21f7c496801b003b007460bc6c51f3e18844c5401d801a002c0048fb31252235480d8939171e24fc1c08fc9020e25bc17b802900560c2c1cc8c17196e25cc1ee83db07a625844ad801d0f361e8c3a9901f0b061f4c79686f90e2a25ec7af872d11f216742cd82af0cbe204c2598af09ff70034005800909f23ecc4948fc9202d3ece3b787dd202d13e627c88d5820e25bc17b83371b1913e6083896f05ee00a4006800b001200ac7d98887111622244478bbf11aa0e0445489432036265c184830b06ce0e64477891707f20fdc15382b10556069c0d781ab1326261c7d787e71f862f2447c8ffb1316185427c8ccd126113e64b0895b003a198c33084c115e2204c2148e6d0c72079424b84f9021e14827fdc02d00561a6c8044ccd999a1d8c5dc4fb99ff6245a7d9c00d001600247d988a917623ee4494901b801a002c00488ef0efa1a2c7f2898a9f7325cc18c810712de0bdc014800d00160024015830906ce3ee27fec58d0f1a1e727d9c9730632041c4b782f7005200ac18583991fa53ebe083896f12e60bdc014800d00160024015830b073223bc1fb82110562263c4c98fa98fce2f22339c6270ce538061d58e009f230eac176825984b20fda4eac0c10149041e004800d00163e44498897f020e261c4ea8f8f8a8e24a24eac1071ffa259c02b8029004e00243b7900b0faa3e3c4ea4f9192fe041c2a089869afb1e34616490b909a07d22ffc8a7171e30b2083c009001a002c08389328a230a5c35d410792e60afc006800b001200ac80d88ef0ede1f747d49017020e1f2c48586131f223eba083cffd12ce406c0068009020e00b401480270bb635f4288811d203a17fc7d9501792e60bdc02b800d001600241e983d50f9e1f3447585df0bc2176c80b501f85ee015c006800b0012177c2f085db1b4a0214472879111d63ede12683e7072d242e3ee876f0f0619e43e586f912163eda7d4d01b0fba1dbc173805900ae00340058009125a0f44810901f0f1e1e3447588e50bb61f2c7d487cea04325cc17b8057001a002c00483d307aa23ac3e783910bb6369280fc3af20361f74006800b00123ff44b388ef020e25ec27a8973057e0ce40148027203e0fe40d2811d01ca35f466a85830c15407e1d7802b1152229c43e882d171e0bb43098af903de1b0c75c898aa03b0bdc3b88b30a037041c4bd800d0016002480ac54312513f8615f833907ba03c418c4e5383d6394a711c3ad1c4530be19c83d5185d041e006800b0012144c778892d1e5a1684472878d09fa33347968583075e25cc15f833917ba041c176463383220402083c97306720afc31989970ece0ebc616894f12aa22244038107131607bc4b5410792e60afc19c802d001a002c004802b0ca61a6c348801b11f223bc158821107fe041c18d46338ece0ebc016802b185a253c43e8bb1105a0bb43be86790c663f827fec00d0016002480a8ffd1251) (ReplayFast.packedGroup 6 0x25c04a8ca08d4b2d1c4a88798821318843528a110f8627f43b08787066e1e0c33c8a010d8a31dc4f2836706c627844ee89e905621a645028c5504221be43e683d31d9e22a44528b0510c20c74084823898ef28043528a110ec21e1c19b87830cf22784362861303de18ec4818b47170225441d78af90eae0bb262aca01140a0d8c4f089e919fa241463b46a58ec21e1c2af807500e61ec43d686a50f9a40e41b18c54a073157c3d887610f0e1eb43c186410d4a1f341e98a010d860e6419b807500e601dc73b8fb513c140de19d8934a06b22bc4438b48a067047429780b3020140c6049809100e640ba168c7f505a139462848e50a05f049409180a7020140b63bc876ca0570364297502988d63dac236502788a6107420c86b8a04b0efc16a838e98cf1dd46334e43926e2c143ab831b01de03ac18b81890ea624fc1c088630cc234b47bc881d03ca202c721402d866200b41975023849e1afa80dc309060a05cc80d502185aa0c1480fc3bb077a018a80ec2d70c4a0c2418286510ca605cc254901b84ee018a80bc7fd1235403e17082e3125d402e1f3824d0e3a1f4c3b086ba87531e643ce86cb07522042804c76507220e5c0bb826900c5400e1b380429ff70ac44e28b750e593fe631286549fef143c286892e9fd712ac0bb80629c23140c7084fe985aa3dfa7f2c16502953f8e7ee85bb19de2ef47efc3c10f5d3f763d887ad07862ef27ebcaff078e1ec27e9ccd910fa3d3c31e4fc993d200440078013125d3f0e53f8ce514d93ef601280230c7d3ee63bc86710cde1134110803c91ab235416487f29f6718d47a74faf8166360a7d6c9dd0022004c00789169f4f0afc19c83169ef711b47bd846881c302b40704f9f9eee0c5c18c821101d628927c2ca2d14a6291452a8957148d3dde54b8ecd14e13dce3c888ae96bf0abc58b400980122d7a7b8c0091ee13d8e0048f729e6700247bb4eff80123cca5cbc009172d3bc60048f849a6b002469a4965801225925d0c009174139260048efe99f3002467c4e2180123922707c0091c41368e0048da29bf700246fd4d9d801236726d4c0091b5101ee004807a9b3700246cd49b1801226c203cc00900f100e60048038971700245c5407d801201f201dc009007500f6004803c93a300244e84cf1801233c2376c0090dd933be0048cee9a0700246814d37801234da611c00918452ef60048bbc962b002458a4b3380122cca031c00900c522c600488b095ff002457f4b1d80122c72679c17702d60e4a645c33b1ec52f5e0048bd711c62bfc3b58c8b126614bc06b8173122e1ec42a587d51251322e0048bd711c6383a5ebc93300122f5c2df80790b6a16f40dd892b00fa33cc27885ab007200f401b8c8b023a3f7a5ebc7ad0faa1ecc679801b17ae24a2717c49b090d2f5e00487650ed61da401d803d0a5e0bec717892517820d4449c8ae917ae1df2717c399057a02ec17d892506a20bba679ccf31de238bc3d64f2d82d20522778c00919e6238c778800900fa16f42d5848711c633c43b48f2584d21afa778cc231c5f1f847e24cf38b6a3c92645c1751916170a666c26704a12f5e33c867511f12d5e0b5814a96170cfc15f8cf30ef9062e25a818a932f002421284db007a00dc232499382ea1f9a4c5c2b11d9e245a4c3c6270ef219da4bfc6270eea19da4bbc00912ee24a44718aff078e25fc3d887d91ac925fe00488e315fe1b9c2df8cef1262153449549778012238c57f83c70db2006c36f88f30dce00ec01c807b00fa2d9449787d50f6216fc58a81751262239460e84f70fce0af416a8d9711d61be438a879111f2185433d88af120e3eb4330496f89e211924b5c54f12611f9e101830a80af1f643d6402b875e1e8a013c429084e2c2a006cb5d128a003200ec1ed001b0794586400b801200ec01c82bd057e0b0449788eb0eee23f2004c01d001a002c004802712de00ac1b183611f7224a2015c057004f38bc006800b0012009c7de80271fd6261c015801d0ee62d5a015c027003a0034005800906ca403a013c02b13160034005800912623cb42c18027125a25dc2d088e50f1a1f9c3cc894f11de3d6c3448fc313251f9e3f3896a92ef402c013cf2d001a002c00485b51aca25fc013899692cf2f5c5b147e78012003400589311e5a00ac4c587e712521a2c3be8939171e25dc6b247e78012003400589310056262c4bf80271de224b436289930fce3332082c1050a7d009e00e89870a92259c1b280269dd7189c38c8fc69c670ac467e8c9f12ba38c625b84e09b1b1f5c3e64d498f361d4c31d4c3d832e03f260bc19702952fe63448f5a961f1f643e74977801a002c00485830b4216d44bb446797f20f7a155c2ab03da08ca17bc39b058224d202bc2f712dd00a626d8466804f015c01480271f61263e3eb87ce92ef24b46be88e485ef0bdc6c645118af213e626b86b8810b1c6c2f187d280b7089c14f851080b31f4c39b87ce80573bac015402d853a089a015c01d09f2265c02c802d0056016c4c987db0d36194c60a8e3307d60fb415b80851f4e35245a5405b80b60f4c4bb405b89f2265c016802b00b638c24bdc29f044d15ce15883af1a15016e5878691003a1dcc17b80090c821db402d832d066a0d943c08d830f9d016e006800b00b6089c041829f052e1f4c2b986c092ef0024005800d125a))) (q (ReplayFast.packedGroup 6 0x24ec4ee8c5900a6323c73b80930faa284404a80510ede021c159802a80a7278449d89dd18b227941b380930faa28443e189fd13e21654318805300aa1f6c37b8a09012a01443b7808700ea01cc03b8091168e2efc4a8891f0f32404467e878d07321be43b689f9060a1aec0e888e2812331644f2876f01261f5450887db141224ec4ee83670f1219e43e189fd13e2165404a80510122247c5c7879920221d4c818409198b2024c3ed8a090ede1f5449d89dd06ce1e2433c80910c62014c02a86f7012a025c03b8cfd0df21a6450286150c721094813846493cb316404987d514221f0c4fe89f10b2a1f6c504809500ea01cc03b8e770056157e4a78bf913c1024e62c8caf00ee01d403989ed1cee314c508809518b21dbc2af893b13ba31546ef87830f0e27a40498679066e0afc05d83af13c2401c4f281ef0ea6309a62acc531422282403b807500e627b473b8095127627743e189fd13e241342ca833713c20ebc01581ef0d123d444a74c5398a601dc03a8073141227b473b8c590abe1ec41cc80950ede27840f7868918aa0cdc7a888a91242321a62acfed18b127b662c876f127608d44ee42fb996e327a04acc590abe1b0c04a8c5520e1025662c87d50fb63284508405198b2157c028809505f627b436187b314221b1462a87db141127b6837805113c20b544f689e918b21dbc49d89dd046a1f543ed8a111412416e1d0903f12b6267a6a4c4191b2d025649d89dd18b201441b3905a80a3025462c855f0faa1ec41cc87ad0d8601dc03a80731cee41bc4f482bd00a6014419c83c906f6278449a8c671409025662c8a111a921f6c50486c5012935265088c55012b01dc03a80731cee41bc4f482bd18b20ce41d789e103de24d41768a0510fe21f404a8b47129e28243448d48a0df316449d89dd00ea01cc03b82d305b639dc4f689e120de21f44a78ddf18b21f543ed8a11141240ce3c78afa9137074410143b991360ee2049c093012201cc8195081849e1aea159c2b30ed941fe06c830aa0fb0ebc0f78f5b129e35245f0cb4717c141ee00a80e2a0b7024c048812498830f546204c558d8a31545044c8b8d8a322a159c7c313fa01d403980770b2a162482d89f085030fe41ff8281056524ee3e1893b13f941e615f831aa0ef1f543c140958fb6025283ac619038618ea839d0170e0141c63d68a10a0df01d4039807705a60b6c73b89a513d930263ba870b181141b65df86389a870afc6a1506b802e0372834c6990cdd419e5e082f4a0cb0d841825063901a0102830c77317c9417e30a8660a0b7141c4fc4f3985a63ce2818c63b073207841824eef839e080a662c35b1e69330e3bc836319893296364881098cb1a6433848e38a1e14344714c59941a27d64fa87c3194924ee2a489f48f871f0c66190311422024c49d809718ca27c430485cd0f86021c048807500e601dc3ef89f50bb628244fc8c590f1a13f482d84411dde11b433c877d127224dc5c78bc117fa14fc2a580e513ba047405d80d91cee0ebc57d8af905ea280482ec6c308953bbe3e187df012624ec04b8c6513e218242ed87bd2062021c03b8055087610bc777505b8f861f7c049893b012e31944f886090bb61ef48188087012201dc02a84651afe10ec777505982b60fe24f2c0bb05de03644f24c5998ca31644f8505785aa1db282ac3af057e0bba6b0c4351ac124ee63289f10b4224ea829c3b320a316743ce504f900e0ffa826c093012201440928123014e038a825c3650f1141261a2831c96bf0aa45af50478d9a0abc3964c658f861f746324c7d8d861ae204ac097012a1c2c63e50458a1a1db2821c0c305e91fc628787f0a08307f4185503f8f1e0e843cd503d896a130c39550318fb21f0a654c1e116b9324e2428578990f0ac464383f690130ac41ff43578d1a3142043c087141a0d5c654441d883a114a333c7d90f610d5e0438a0d0c4228043338a1110121d9c309807500e601dc8188425082e14bc313862f140a238c33e80cd01a6277473b83570efa24e45df8c930c7940ee58f863ca063199c50888090ece14aa719c5f307fd23660d383f88ccf021c50688d90ccd20160a383948ccf021c50680970126199c304880499431b14504499d875e0bba333c99d012e02442368465083a199c6c846a58d8a1a9431c499d810e283402a89f50c42280481c899d141232943ef87c2933b021c50689f5082e10943b487670ec2184c34386c50c722d1c49f877d0a96151c19b852f13ba27f481880cd0f86238c3e081db06590426639865e810f189c3b3855f010e27c429584170c4228044ce8a090a5e02ec21281090c2601d40398077140a19ec31788e3019a034c4ee8e770faa28441a786c5075e18e44818b47170225441778c378eae2bea4cec7db0211257e4ad83f8810f025c04880550a26188481c80871efa2822043cca100aa144c3109039140204243b480970122014c23684650cf21e04333841d13c228143ea87dd142227f42ca903b114e247c64f84df0c5e238c1018087168e25443d1802b186d021e04c89e114021da4309899d010e257c31d863917fe079421389e50fe600344d488cf0766032c71989dca0771da43098bbf171e18ec5ff87a303c230da81cc417087d32863108a0102121b143ea8a1098ef051c2bf4c37986e2792084c7610f0604243508a0898ab) (q (ReplayFast.packedGroup 6 0x408602890209fc701447f14fdd80a23f7280ec0512039002602880089ee301447b84f6380a23d8a799c0511e653bfe0288efe972f01445cb4ef180a23bc269ac0511a6925960288964974301445d04e4980a2392267cc05119f138860288e2099f7014467d4da380a2368a6fdc0511bf536760288d9c9b5301446d44d9b80a2366a008c0510021003e028800e802701440094cf180a233c2376c0510dd933d60288cf499df01446774d0380a2340a69bc0511a6d308e0288c22977b01445de4b1580a22c525aac05116a92d360288b4c80c7014403148b180a222c257fc05115fd2c760288b1c96af0e545ab838ea23300540e8839516af06645ab46738d2e1c342278672a22f01444fe800f0026004401e8672a22b1c2c3ba8c090cde113c50051138c2a19f431c51118db21af2887c0510b5a16a4031510d81b205bc0b88f7f0ed614ba885c35115d13f6616083511fb22ba287cc0d921f144261a78f36a20f188c3128928a20b09d41854e6580a2004c7324c9180a2178c2f28c90a2071f347048334a2031d9c25484ab0a6543fe5318211155943f63b08763219943ee1a281550ef9407e028901ea1f33dfc18490f784e643d60bb83cea1e709dc13a830ca1e3256c81f50ef87aa0552876c05115fe1aea875c05107860f041bf8063162a11f42be4e6780a2004c73350e99a0e1caa873c3e7071e0a6c3e94d39834234e2634c33b042219fc30a81ef0c7a23ec4818b0510ca2e0418b823307e60bb246ac0510b6616dc031439d85623b3c51583670d120fdc1cc8fd1141e275c4cc861504220e7453f82d51fd20c1454781e10466217c42e8bbf16c22c145ae863d0cc60c5c36386c9080620543ab88d4873b185461883f71fa236cc1ce888b196e0e04331866109821bf41af8af10e6a1b1c40947ab80a23f5c87386df0f562bfc373816b02ea31a416a8395049e1f9a869c75318931a1c6244c6980a23f5c8738aff0b7616fc8698c68a1cf01448698fd70f5e0f141df8cf119de31a65378c6914e9439635f86b905360942634c54d0a82153c53e8c69046a2862871c54f143143860288011001e004c47550d78d72435c35e50df8ec21f1435c50dd8ec21f3286dc34515c1434e0288fd7219e1e4486983c519de2a7c6788dbf9b7e2a0a86cc0510e0a366c35e87cd21af18bc86ac29904a1434e02887911fae433c69a85bb153e16fc541854d154e1dbc3c3879106ce384a868ca7b0f222a92867c0510b5e16c47998d349faf01447eb87aca19b014421d8ad50c9e194c6b784ab04ea018a865c625040143262668419090d431e028847d00c6169c09c857aa18b0b8c1708924a187005c07e50c18e421f4a837c19720dd42fe1c586bea17b05b40dc50bb85420a6435d50b98d2619c285bc13f072942d612386baa1670abc5b650b190a22122857c3ed07d639da856c211042a07ca855c3b1055e0fda854c943100e24e45c783b320b21e8a5b6c811102a2074426893d1f9905564a18807126e2c1449c8893171e1e3c1d082c7173a40fc1d38db306ea0dcc24b815510220a2c0e58b6c9fff158c2ae81871ffd429e38887caa14b06d4307404380a2010a851c6b50b01428607b8078a13f099415b509d83520d7a84dc2230ce14266139838e839b073411f5097948e0b1c5225095867230e2849c4f521233e743cc508f94f629dc5188a791916296a846ca7703de28c26bacd75145d422e19c834d145d422652383a11f09421e0ce83eea10b16042bc816b0291420e02e85caa0e329ec3628a76a0df02bc0a4504d948a2854523903186860f5473c502780a2003c77f4fed8c2a3fb2811c61516413fb632f867f0cf628fa7e0c923150a163454f4fb59f2a16042bc816b0946172a7cac4c5093213c27bcc3cd0b0215e40b584a70b9532062128c809e8f05cc1e84f45872e075c1134ee3934a2f0c7714ec987d63e5274bc3e9073629fa73fc0510022004c007892c9c8b11a423584a1087d383e54a8a99146a0ebc362834d1269382614f89fc9c03153c50e49fd80a227f26cfc6c50e0a2a626ccc9230f3114ee33f853a8b8b01440b380628b83170402f85c49ac3023c76448d58eb6235268ec34d1f690076011801c804f008c0134ba38d0a2e8a66fc0351ef1095e3c78256999b00cc7044caf86aa3f02650c4171ac1280e4c68a0285ef0d3417b4c97869a380259bc6eb166d0e9e3c783a6991f1e4474b49458cfe2512644c4d71b31021e3c78086990f19fc73f418b811e062a62cc62b1b3d3156317902292ff1c544bf4c53880a3d1261ec2db1e8d309e14b8e44982307446664bf9899e1b025e5c469098e11b25c3c0510022003c00988f896cf0d346ab4a1198222822506c0af18792826028800f002600444e84a05819a02e2500c051179527f60088e0e93eb0ac45e088a712b927c63b989ed86ca260a4f4c1e1084a195a3e1c2091b6501460288a010f8627f44fa8a0d16ce337a4f2c2d3060e0cb41cc89e187a60fda4eec3af12770ce464448e385c21db22afc41f090d0ace3bb82db07ca0cb212dc69b0add025e3c783a5200d02561d0899e81270ebc64b40918b0614aa043c3a50f3501de3ba876c80eb097412d823280e70764112405584122e1a029c6911a39014603a807300ee24ec4ee8c59012a024c3ea87db142228240298c8f1cee157c03b807500e6) (ReplayFast.packedGroup 6 0x2a740868a710a16142460b89329b4700441f58a5f133e28d2692c7cf0f960a8469280110996181a692c1930c15305e4f9897d0ec6305c38e87050e3636e40088a990d0217843e783d307da43ec52f4c178ece3fbc35d85df0bc227961258010917716d402b4739847a077a0abc8bb02ae2a540868a711a4a292c4f2876b0e7127960868a7102ae2a546d18a991176349452586870ed61df44a18807182e0e641e28cf122320c247868a9313ca0f5452f8361146a37fc50e5119821a29c40ab8a951a4a292c1e28cf10ef603646ae8f0d8fb23f5a60bc10d117629c40ab8a951a4a292c3b58c170616149489349e587ee0ac451a48bb82ae2a546d18a99021a29c40f088bb14960d445898bc112722b9a45dc50b0a1224cc51a81f919e2073c0ab8a951b462a64343810d14e21d8c289835b15ce0ac40f08939127e250c5df8cb710c6201c4f287b30d8618ec67e87350c7e2d7430b8e37096e1234380842b117624624f2c2b107320bf4181899f13ca297a6d1c6d902ae2a540868a710a16142449988ad19e2149459b8a4b1a4b0e6c4138a34966f1dac0fc83c506152c8e6628a348e730cdc1ae830901b228720abc50b0a1224cc0ab81fb19e21b7c39c88ad15311ce60868a710a161424499815703fa292c51a835503c207ec67886df0f660e6447f8bc1127227120abc6df0ece3c32086c50b0a1224cc3b587391a26055c54a810d166e1dac283850b0a1224cc39c913700c6449449c8bc1126e0f4c1f28a5f164607840fe911914963f7449d83af15392c8e582850b0a1224cc3b58767049e2c8a60bc76b01b60c2a591c39503be059c10491388e73055c54a810d166e449449b8b0512722f04285850912661dac3b38399203e292c39c83d307ca0df452f893b16463e9a39cc39902ae2a540868b37224a24e45c7850b0a1224cc2838a910ed61d8c3b38c17078605dc0b4816f153a0e5c3c6879b0f3a074436185890ca22a4c3ef87cd0e72184260bc9330dda44c259bc50b0a1224cc283876b0ec61d9c02f8061166e368c54b81e1039e07440fe912b226a292c1cc8b0b14be0f9419a8c17072d04360ab8a95224a250c4038937160a24fc431893917822e3c6c7850b0a1224cc2838a910ed61d9c54c8d25153a1e3408691330d861e6c1cc91370dc2018c12781df071e0e5461e820907a6059c52f913986163e9c525513780ba090c89ac38f072a0fa40a551338a0e142c28489331b1e449449c8b8f178224fc4318943100e055c54a8a991a4a2a7408687670caa10f4898c24f0d763154869c71b090d043654889f312fa07840fe8a3514961a343c68ed715f20ac41d78c2d0d9608ec1fb83ff05ea16242c987fb0302043442381b09a4b2a640ab8a95224a250c40389391782363c28585091266141c3b587632262349454990d303c2073c0fd81fd146a33c452582b10dbe1ecc1cc83c307ee257449d83d3143a297c1cb833501f6052a869c6df21a528463498a10a1a71d9c32a843d0a4642ce3d99025878636961e080629a4b1f642da87b10f5a0f0c5cb41579a4a2a740ab85eb8fae3f746118163878233c20abcd25153a44c4892893f0702142c28489330a0e1dac3b1876715321a1c0ab86c30d76315437c871d0e3636e460e801120be1efc104838f072e40940ef8399032e292c0f083351616297a0abca990d0e44c43b58d25153a449449f8cb71762141c54889bb12fa142c3b18157071e0e5c1cc83c30782049c0318da5029633c43e787d302f61f6437c8a930e561cb415782a906be10dc0d6858b02c602ec29a415795321a1c8988d25153a44944a18807126e2c1449f8cb7127222645e08bbf1b1e142c284893313e626ec4be83d307ca0fa41f38a5f002212bc2f5839907860efc1e083f907ee018c52582b1055e122415f82ef0632055c0bf8b6c8bd70f9c285850912660fa400884af07ca297c1e98a990d0e1dac6c78507152227cc4dd897d09e61d9c5ab83950f62049c0a587d90f7e053c5a98a9308de17ac3ab90d316460c5a2f5c5630aca161c2f585d3193e42cc39a4d25a262449449c8b8f177e142c28489330a0e2a443b5878d1a4a2a6434386c50f361e641cc8583072a0e3c0cc814b02ce2bec525830b03c218fc6cfc4250a693496548878d0ed644cc38887131b3e00443cd83e91a4944ce54887670d761b6c5a986c3090e133c68f8fef0fbe2a4a898c50b0a12093c4994fdd8fae3f72897c3051907320c1854fe38fca3f8a892cd8f0ec61d9c892867922562a5c5718671225e2a545738703153144be892867922562a5c3b38ae30a1244bc6c7850b12661dac21d8e750ca607441c78397146a05a44e286ed15312b8e33c850b0a1224cc3b381cf146a1a2c5718a94a25f44948958a970cf21d8c3b386710cea0fa45a6512d849e077a895c685146944963be8d8f86b628d212cc25d04b102de29780b701ae05346c78cf9224a44ac3ea8a56a2571dec6ad51298296018c0cc83c104860e3a892c5b5016e14ac297843701ae171489283c1224f2bfc3d951259b1e05343ec8cf8816f02dc88e512387164352890c33706122b4288fd11f0c5a18bc477511f8d721afc14d87071ccd2dce2aa8d6b16e54476066852ea237446c51d86851569446e33e868b14793fae55d868b148501460288feaa0070144801500980a2402280dc0512035))))) (q (q (q (ReplayFast.packedGroup 6 0x47d42838afd0026003c4798a0121c248143e387c10bb6481c49486a10f0e006c47783371aae39dc8f483eea40f004c0078d64a40b141c8f5857aa3eb13e490191d10a0e0a849008aeb08fa01ec29791c9184a034c14982990f821eb410291f4a4070f348e5920113b247642bc8c8909ae40e403090d693b30f344ec80130afe10fc3b3806121c948061508db121ad3eee4948fbb126147fe00784cf18ef143c63b4c8585b232128c1c2c1230547f656485d90026003c8fdd15f23f3150c4984f7794be3ddc51a51f794fa295c1608374a3eb034c06883cb04f2018a8f9c2c107360dd2192c11d064a04928f8c08307dd47be1698308a3db423452351eba39214ba8f4c52f16ca40ac06980fca3cf034c03d51e5875e34723a3c74723c708141e58278a3c3003c00d51df807200b28eec351067229aa3bfc77f0ed9476e2f1857923b31434287807c93b3004c00789d9087d472605491c8a38318e477b8b472382254481f51d78a1a143c03d51d5951e474e2a18a9ca39b017c03083ce9d4f0ebc52844f989f23a9c8e891cd002147460d081991849473631790ba9d4f13e48d48ea684930b8414e824903bd46a61f383e900210d2e1a5877c9d4f006400a91a90ece190c21f83cd00be3a9c2bc51a989f2116c8e6869f217600448d48ac8a39f2b443be51cd89f20f348e5801105421ae28e5c1a1033215f28b4c3ed07d6004227cc4f90a0e18bc24186b922d215e28e4c16702912fb61608beca38f1db40ef8777045513e624184f8a38b28f453c8ded14a5470e090812302da038a8dfca8b09ea2a628ded0ff147146d63bb914889f346f432586251d7246d48de862509f246fa8e0ca7109ea29ba8dfc081002a15f40a4816508b6182456451b3a3662a1a8ded1b501020f3400a8019087e017c0a480610afa135c86b51bb8bc615f28dccabb1582290c5368a5918d30afc63451b78456077a8dac48318a92b365668ab8a367165455551afa35e46cc50d8549150946ce2a091b18a8a28828d7ca931c022a028d6ccbd100e240a8d5c2bf1cf92f363ba8bcca35317740c98608a34f0cdc19f83311f914696031847d1b3542de16a86bb0db634dc80f90b6a34706740cb8396a343065c0578100a33f2b042c68aa2a33b07bc1a68236a33719f482f8b7796ee1df2649c50d1925390e1e286f10f5d2306108893f0702417c2608937160a1d5c721831b062e34b42248189118146662d58e2ca32f1d3c148909ea32b12ac24e8c54a00b187c802509da13a0ff26eec12b1bb9380e1ad8e02a3271f5c3774a118c3e28428c8c0f906dd463e06b87a702f12f5e16f82dd17ad46361f685e10fa5462e30f86932199462607d836ea30f28e43468aaea30b00ec19a5183874a021c8c0cf0706e945fe16e80789b1b1c4c6c64281835e0ebc57d8280a2fb0fac1f68012a2f714c46b780dca2f3177c7e747398e720dca8bbc4d30fa545d61f680fb065545ce24286b8a2e30ebc1fc4b27964e24e28b7c6c50f3145b6149874ea2d711bc2ae516989ae0684150801084e31d443a48271056d459e4268814a2cb121487251638562342a8b0c16f0371457e009800f002224ca8aec68d147939e63f487ce9c772e741ba85831c7534961d08e791a4a229a8adc71b0fa54566031843d0a55455e31586290071455646a852ea2a707f4184515197222e728a7c223229b0fac196514b8e3e1c8481351498fd21f2a863c1ff20361952858c3e50fa50a162ee90c684ab070c14282552161451e66987cd0e22409a8a2c0d5060d450e2a18a94a28316342b1513f8e8e1cf413c513ba27615ea89ec507184a44ee2bc813f08fa018a89cc3af05160fdc1768f91045a42c610d90b103e92b86444882d0c362b8289bc7670d82258c61351338a1a143c47c513187ee2f0c176512b86ca010a611c3c11a65199e2da86668ddf308c3779118a24b1a842b751198f5e1eb42de8f32a1f706d41f680fb0345368e37086911bd219c486481d70d8134965c78b72997b0ac47674c178f621eb4377c6ef1e652b8e0fe865482af1c74008410d82ae2a742838a91021a29c43c8850b0a1224cc0e089f3137625f41d08d8f182e2b8c2f487df1532368c7038cbd0cb22ba449c893f12862e3c4498cb70702201c3cd879d074e1b143658593152a205440c87fb1022215443788471a4a0f5c1ec881d095e1bec2298a3505623d741ff84db0362040c21d8f0d80861192692c3f705520ac43938219047e19843ad8372997b305c57187df1532368c6c78cbd1a49381e1ea90fa9b471a3451a4d25952e305c57187df1532055c54e810d14e20e842838a910f221e6c36186c51cea2a52571cc171b1e055c54e810d14e20e843bd850715222a4c3f48b7315c632f260bcd8f02ae2a740868a710742142c28489330a0e2a443b18767182e2a4c5b9894f1762349454b912b0ef9349632c8d251b721f2a692cd250bce020c38f84d30f9a19dc11083ee9a4b19640d08db90f99305e6c78157153a043453883a10a0e2a443c8850b0a1224cc3b18c170d861e6c4a789551762201c7038f0d1532349457485df152e319c2f08da29e1b363c3be8ae38ec61d9c33c912b15c62dac54b4e0782ae2a742838a91021a29c43c883a10d861e6c4a78bb10a161424499876b0ece2354292827504d609dc0ef830b15c6381c5254c1782ae) (q (ReplayFast.packedGroup 6 0x36c0688d79196623e447788eb125224bc6c1c3d51cf91d1e3a389d985a60b7416f8925125a23bc47988eb0742209c4944747864a1ddc02c85e50e0a1f3457e876d0c5e49244ec84370a5e018c8e4857f1b061adc3a34d83a056034c6c1918493b30f344ec86bd0afe0a5c8378334a493017c21f852f01ae036c068836f248d425e1ea8a6c996732cc84b4faf8ed61d8c19a832d06c23eba923c32f065a00e410e9026a48b066c8e44eff801e3bfc4fe8334a4870cb40e789a88c6704944d686330241490622d8606a47f07bc52c52078b56306a8d6c00f029141362ed87df0c0e3a162d08c1a86ff29fc5638a4314da0d241ea8e8486f741345274325864a481c1bd837f1a9b190c3258eb886ff0dfc253837b0d420c94212867908ae10fc2d085ad0a5216ac887845f08b61a641e983e707d235140dd8d4d170e003c79f90271cfe399c00d88f3023a1b1430a8639235a3eb291ec2db24731dcc3b64ecd85aa3b321bdc325240e0dea904c299052609e2903c4170826143435f90bb15d60e2c2c081a1240d40b616d902c9f1f091c35f4b318ef22cc2766c2e104090dee1bd843b06fe0dec2d083250b5a0fa40dd83e507ce443c2948507094e0f4c22f8ecd04e6099c7c792390d46482410282e100ed48e6133827324713e3e7c7923985aa0c1c1ca836d23420472766c3e507d20f9c1e987c51d9a3e3c9044d458bc61c6c6a252098ed22cd43514f8f8d2e0dac0928d79048e353438286bd0906003c73b8b871cce3f24494800b1cf93b361f483e7048e353435d871b2411262e8af8f8f1e7d1f1616a898a86f70dfc60d869d0c96190c19284a707ce0ae456485a700c6091c1bd86bb0d7e1f142b68bf486f70e1c1bd8278864b0c94321837f202a1a7c7665237a112296291ac95b0f3940562b487c90d713b36192864306fe129c2c1867909f248d42d385a10b4a018c22f845b0d263b34287856d0d7e09147dd4ecd80c642ec1e99237202a48e40ce819306d6048c6bc8e851d9a253c91d921714de329c524523b94fa329c52b5239a1760fba80ad0bb07da1ddc6a6876d217e0b7c8af9015126148de91583ef032648b43dd860ea46b0c94919c43b159148c65cd800e89f3143427c522f869239f2916c76d1b160b6403c522b8eee327227cc017090a13e2914c5a700c5483603d920ca44f0c2c182836101bd48960ba81770615488e18c922194e203ac50c521f85421f2a90cccc10b01485e2a8854314393d661b091ee864b0dfc7ac81a10ad248041928aeb240f135c009432586fe3d642b492010342481c8878d4d0a5216b42d084250cf2117c19285ab0342160c3e485e31362003c8708e7f0c2623cc00d920f8f1e1a92192c6a10342178c19283eea40f129c60d9039003232240094d4d848a00443178d4c9eb30dfc907842f0a52116c22f8457084a481c7ac5209801e3f127acd10f0b5616b42d085071eb248243b78699242e0a843df83ef210e1e1c0c98199023a0da42c08d8b0d6235b403c52178ede443c2d585ad0b42141c2c183d31c521f2c3c09217033a066403c80b9135a1da415e86bb047a486490eca7f14b2486e1cd91e8a43342248478f07874a329c3c78f0706e5485e0dd83ef024a42ec900807b01fe1da42b880b8a413443c2d585a10a0e1fa490b82a12411485e71487cb0ec21d9486f90bb0ae20fbc84380b900f13d662c1867907da0fac7ac869924321c6c8b49216a433351471492179cfe003c8708b87003623cc90ac78f24271854352520f879a306c00b850d09f1481e1bf845b08be129c22b8583084a1c14575843f0b4216b429485ab221e35143828b4b064a481c904c3ef210e064c08e8d5ca40f1a5c38283d30cf20a6414990bb0e9e184c3b4862f00f61d1c4d683371d9a253c74292070eae1e3c52d8a7914fa39f45184e8594fe29b45608ac71d0a290a903c79d07320c2c0f08ff10c7a2d1c49f877d173a29f27f8cb9d14ed3b364448bb10efa29f45208abf1d9a29aa192c3ed07d645a40dd800f1e7e39941928ff0a2db0a848b651e994fe29b45608ac512ae290a85fc2dd05be01f26f1cde3156513e627c85809eb30fb40dd83251ab913e60b5819902910dfe1bf843b06fe190c85d91e909f23d640d091ff0d3e10c47dd4f59a4120dfa4c5d01f06150dfe85f91d123d20dfc7ac91ff0a0e13e421283e50f821f242f185db1f922bac22b8a0112fe2e1c3d688f30c2a3cfc1e986791cfe481c49486a1003623bc3628c8b0c7239dc481902b100e262a7acc3e723d10dfe85f91e909f2324c3f888f309f247a43f88c9300f601f48e88c2506fe1ecc73f803d071244f4123805d007600dc283857907a6109433c83e512fe3f245c38615241e1d8435887cb1eb2240c5a38807127e48444948c030fba1e046b988ef1e7e06ec817898aa4230d143be4f598cf23d6431e86c503c244fc00d520f8a0e1aec3e2876ca17f47a41e690bf0f92482e35c86bd0ece0e2c2bf50bf8af215f43b390bea3d347a421d91e90c8642ec27c920b19121a7c0d0800f00263eea906c00f23fa3992905d1e92413190c85d84f919261a7c9018fbb1a9f143c6a7800ea407066403c850f0af547d664989310c96190c2bd81491d72116c0b289290c122b2a8f4c4f9240647448f487ad0f8248128f4d1f509f2480c8e8850715fa39fc27c920323a2) (ReplayFast.packedGroup 6 0x141c3b784250cf226b491985830a5249ac95d8abd156a28f453386c520b54aee9098a3f14d233a475dcebb1739484e3c79213257328ec7b08a64a4d70b4c1b191ef0eda07544d449ad8ede19e453b8a3114f229ec83886150c722efc48f8cfd0df21f343c08d8b135a23aa919c45b08ae141c3b7852f1a8a362c069927d11de01ec03c88f900362e7c7b08fc8a42b15a43e9871d0d6a0ae413c4df587aa299a660c3250346109433c92a1183610fc1e686a11f9649ac6608dcd1bea2a1c5478a89242a2a2a6fad2331bea1e3c2a08a95152e484c54c5233a4662aba935cfcb254a33049358a87151e2a2454592b79466292495ac6c505ed49ae93592792466165455d8b7d9486296430a81ef16fa2692919cab3155628e45b38a4e9983473402f8cc100c248cc3b389d9061607543f3523380c21dbc3b6850f2466080c0e886bea5431a7c0d14eb59d6a2a7293ccac50b2a2aba935d279158148ce02f91cd1fef0c2c182836701bd33063b5857f1d2a33027e5c76f0fba3f2a0eec5ab1591068e7fb81a30b5624220d1c1dd0d26068a916c7e918cd454691391512565489e9558a6e834707740d1923299d3084467452198f3a0e846168a468c0b0e841d78a4683473fdc25381dd0c96190c19284250cf2117c22b845b0d3a068c2d380630b422a3454d84f5158e29f42ed858325162e743bb925d1a8a253c3e788d70c0a148490b80bb023a03ec81341a3894e169c03185a10bb64a848ea81a30f9e1ddc56c877d02aa24dc2a18b052519068e2d085a70bb6181492e8d45057209e4122805b034636d43be8937160a48641bf81550a864a3290cc7770fa6464435a876b22fe48620d1d22703461edc935850f245a003a935c07911c1068e35c87d30ae21d94185830524fa0db40d180cb24d5489e3bb82d3193a143c91352a18b42176c2c1839925421f3c3e887770df20dfc957879d129e2ec4959c77d25630d6c78d52af8ea61e3c5188a7914f62e8c52d52a1894e169c031826925420f2a956c33702454a866a286bf0d7615b43db922b25421db25ebc77917ae1db2955c54314e10456196811506694aa60ad83fea54f27f4813832a815f02bc01c52a594fe29d42ca8a6ea3d7141c8f552a381ae14ba288c4830a214a863b282d705b248b403d88e0a52f29f45208abf252e2b0a94fc4830bb215e27fbc1dd1fee015c919529792ae29aa93fca1b1bfe28ca7fbcff70bca4a5c2838ac908b618240da9216a09f0ac48278942a42f49fc687d2171a1d39ae1bc8e6b06e94a7651a880915314a6e09c8062a49b1e3c926529994e23ad46535297864a3fdc2f281dd1a3201fc32586431d2a15ec24d81430e8e01e435a92970eca471a94bcff70bca15ec0a1813903ba065c0c78643245a10ec071845f08b604743048d5ca52b003c09e9293a4ba018a935d26b11c3399400890e11cfe3f2400d88a311c2381a948cb6912d93fde0ee843b1fed4a365388a5f23eb0f547bb4ff783ba192c32183251592176c8fa87630ed6143c3e98059251a4a442be84d10d2638247338011204e43845c38e7f066a0e8400d89571fed4a460a4816508b618228facac90bb60774321857b08b618240b28cc123ea1db20aac9ef12f229bc5458a5d250a0552947c76b0ec6087419a528d8ed636848eb51f58c862bf421c857b23ea1edc92486bb251a018c92e91aca51b017409e807b04a14a2e53e8a41157e2b0c7b08a6a9d6b3ad454951f595fa0c943e8871d001e00448fa4cad995a15e2906c5e324194a268b381f2a50f0f54534528587aa2972941c2b114754a061638a6a98b3282462c89d090db21b43be527f95362a342a28a28a4fb029c01c5257864a495a93dc507159149e62ca8aaca4ef152c50a52758d720a6c35f5273801e49c60088d64a4df1c746d8526d94ca294419f82eea4cf003c933526b8e3a49a6924807aa4cf39fc5c3801111e6006c932c6c52225498e531854714bd49863d1879d0f1e41c292fca7b194e295292ec71d04821aea92dc14300f1496653e8ab9158e2afc90a8ac2a2ff0b7c8bf41dd83ba0c94351925788ae495c68cc7751a31495e3138d4718ce17943de897f0eea1aec14b8a08a4ab2c7c4e252538c7249465768086a49f09a418541dd83ba481c45641dd83ba1d9c2838c1b087e0f3403086b90d7e361c872870713ca2b242ee9240a49b0e941bc52498c5e279435d52458c5e091435f519793b214ba3a3c13902861d1c0315191866a0cb48c88038a09b08448cd4f8b963e39b2742ceff1cfd27662bc92450afd07760ee845708b6351419286970e0a306c8878e290a5227641bf8e850bca26c42b487690d7a36c4133826906163bfa742c45708b6351419287051836443c7148e850a5201643e887610eca361c35d85710482099c134830b1dfe01e405c80f71ab93bfe0078e6721c2399473b8e7d91e60e8441349d98e0a1ddc4ec80590bca15a46d88efe83bb116c38281dd0ec21ae435d847d079a14bc73e87b9232d39f62bd92050b8a02a43a3ce2900f107763a383250d2e1c143e68e7d0ed20af46c386bb079a077429780ab1b0723e447788eb125224bc1a28d829cfb0c9402c85e50d2e1d1c22d904d08be1db43178e7d1f1649241b5902f1ab94926924924ba0563572924c43f079a01848e6857f040646168e4830a9cfb017c21f852f01ae))) (q (ReplayFast.packedGroup 6 0x16020d1ca5f0a86297206ec417064a0f3459481a301ba24241e6c0dd094e068c2e2843f0a1a105c19283cd1f963de21e6c1a30b8a0374253843f0a1a005c22f845b079a105c2c184250cf23de42c085a71a9a41bc0a4818f0c1e1f7c7c59259244e2e744a78bb10efa4ab490b4d4d81ba129c0d185c5087e143420b8f790b4e018c1e690391f1d35161d78a568b8b171421892a08c9745447c545c58d3e1a74325864301ba0c942e28b150782308c7c787652429171632181a3082e0374253832508ae116c2188d450b8a172c09f817719e640241c887d30ed6428a2e2d00b0b4e018c7c785710b8a3d9417180791cca336e00891fa98d328cc1088a5c834731a421781a298d3353420b80dd094e39e422b83250ede373c3c080590b56443c2948507084a31a422d842f1d9a15c40a281472016351466d9245254e399c73f8b871cee35cc4798c8b125d3b362e28f65218a0b6c171900f237223cc00d8ecd11f140be43e89dc9cf31a7c6a64c698f8a0b541338c689a9b037420b84a7064a353421781a30b42443c73c87690c5e3d940a38fc49a9b40bc6a65097a12e29fa817c70515d53536192841700b21d8406e84a71a9a443a73cc5a10b56443c7c78571201239e26a6c1a3201215c47c74c1ba3622a4a4b5c53d19d10d4e51f8ac5156e29ec52a8a2703de0d4c4b344178bca178c06e8569094e306c20b903912d610fa20bcd4d082d306e06e910f0bca178c192856b0ad2306c0d1926f0025306e7b287691f1d159e7ad894e882f159c20b80dd0ad249d48178c1b15913e2e8ea8ac6983710bc2b345c585c2090c1cb456781ba0c940d185691f16159c3b482e30d7e49d44948079048e443c8fe4567894e15ac8048567072e1714123910f18353ce63b98f38a05f17642ee8012a01b298c2ca8a5c9f372a2c54c8545144d3cb6796918481bb037420b84130a213a561ea8a769d1b1de47464da5949207bc5194da18f6610cc6d24c69a03e0e3a5c0c4c909ae1d3a288c50d1d2a14444b5d27500251dfe5578a990e77150454545c58c861db21c1c76f0fb6334a06ec73b18d2068c19280dd0b8a15e41c1876f0f9e1f4c358877e8b8b1cec2e287d50f59171619281a31f16368406e83990e7631a42e284250cf23f2c92b8c7711f2006c492892d0d3e002c80688f30c2a1b1431c8903170214bc47780bb03de0bca06ec73b18d2068c2e283251a261ecc8ff87f10af644ec03c8037027e091c1c7876505b63f2c3e7892b1f361e0481780dd122e14bc4b551ff9b420c940d18d130e7631a42e2876f24ae31dc47c801b124a00ec01c892d0d3e23cc8ff857f19b61da419a8ecd125d47fe479857507222f448078ecd991623ba66dccdb0d7d3686350873b864a068c39d8f8b1b42495c7664f8b98aa15d465a4ccf8ed215d46674d1385c2344a766c5c50cf2109463b8f8a9c37386c0314da18c96190c39d8c6903460c9421d85111b4132d61708cb49b43179463b920d05c2368263bc5e505c6051c7db91fe8e7731dc2e281a318d244ec123857b028a15e42419257064a109433c86a324820e3c5f48ecd0e7609e2920c7f1070609cc7c5862f1b4336a46d080109f1724a449288f311f223bc95d81ef1f1531de0d18c692276091c32186bb0c9631dc13c873b052a0ae263bc1a318d215e4241857b028a44ec12386430d76382432587f107062fd463b8929087624c42a687b7248224aa95dcdb50ef949e60a28396a47f0f043d94fbb89a6135c33b4c778486077a634c1a30b8a0c9421287670ec61dac283850f18ee1a647dd83cd18aa49d4492803b007223cc03e8079226623bc19a8c691f913eee34f8c769a6748fc5214d1ba4f22a2a63bc5070a1e3eec0d1832518aa1dac2bb8cb48b8b068c19282d50b8a31dc2538529221e407c68d87c498ef0c940d185c50a0e14bc06d82d5086e407c69980628b8b068c1928c770b8a306a63bc1a3064a4aec63b92bf1f963154806c931201a24aa95fc1a3064a4aec63b8c551f754af65448543152d469638291a48b8b192c16a8439203e171295dc2d509360f3480f864b0b8b0e3c64a87c5048e1712929c541152d484e61386baa32f49f40164f2794d237b45174c01945a31d452246b3945a255c52241a38346300434c86b29983141c8cb4c0183461f5467d87ad0f5e306c58a82730c863ae25becab3153a2d9e2a48a2a93b3423c52349ad8d621db2359d2a1064a068c66086a1135a109433c86b314fe2aec5be8ac08d67068c1928cc125421a844d683cb0a0e1dbc21289d90b06443c5b386b314ee47b453c8a7b20e2291c5d58aed00551ace1e5878f2432253c43e8b8b0d662adc51f89a514a92e2e55a8a3d134a294a359c679242649bc92282b9044e081413c86b305be23cc47789a512491ace3b7876d065a1acc3c087cc96cf15a490a87d3040a1ac40e9876c93b31a844d68507084a14bc05d89d916ce29dc51891ed14f229ec5238bab075e0d346004b6797162af455a8a3d16ce294a5c5cb8b156e28fc52a81ef1e4e26925c5c679171648dc95c86150d8a494a82dcaed0c712e2e82d80ab05ba23cc5c588ef124a0cdc6ab505b8ede1db4358862f0f9a49f43c0802c935b3f2c283876f135a29fc55d8ab315822b14521905b0a5249ac5368ce924670f541a0888911520e7282dc5070a5e362c069892c935b) (q (ReplayFast.packedGroup 6 0x4aec49c8b8f17823bfc3258d53962a22b2325d2cf0cf24aec49c8b8f17823bfc6a983cd0e0a361c96e80630c96447c3e585db1591192e3b1864b0bb61f7c27793430c19192e6da92bb126e2c143bb928d19660dfc49f838112722f0432592a5236640345c5878f0a8614ec5194d878b0619e43258d53a59e19e495d8939171e2f0477f83cd1aa61f5c96f8b15260d354e9678679257624e45c78bc11dfe1c146a9920b027e361c8fe92010bc6447c8a852d7801626828fed30307d232d288fc7df1591361e38287610ec61aec7e3857b049e17948fe4d538e0a3b346a9911f1b0e429c8a8c4170f99361e88f87051b0e017c23e92fb234a1af43b38769224645426c3d11f00c604fc6c3805924020fa49814d878f8215a496b87691b0d480602c8417090647642c0511f8e0a1d843b28d730d72105c24e92d69dff1c14714843f1dfe1f5c97590a70f961f342f2911f0ad222b288fd2011cee004c00790e1223e269447952eb80ba1c143b090ed240709a46214effa5d610fc3828e29040a0f2c4849203195a429c3e587cd0bca4824009800f25f132b63828e2900c21d843b18777195a35cc35d925d06fe12143e3934f1dfd480e9758909087e0f2c3828e29040a018489f824126aa480c2f185e51cfe004c77f52039926016497c92031a9d4d5638287610ec61ddc3dc8d7306fe324c2bd87471dfd4bae38285db0fbe13bc3e5874f0ec235a221fc7051c52091c58886bb0d7a120c66783d307ce0f941f4800f087d333e3b08ccf00b14b3e967850726aa34dc2d692eaa107017484152eda5da018a9aad2cf079a353456f8d66a6834d0449653538eca0c1a9a8c7770f9a429c8b450d9a34a4364031534f8bca1f424cdc50d13354d3654e8eb526972e7453853498bca480a97cc92d25f24d065ce88ea8f8f1d8c3e38777268215ea967d2cf1591482e1e68705234a018c3b0847d2596482c3a287cca68f0fa48d48013268b003c49850d98ec211f486c533f973a29d2891c7c122461602967c5db0fbe4b3c964933ea68705942bd533f8fbe1c142ed87cb0eee1d847f787d121be42ec35d848526824cfc2bd53418e8e0e2c1f7533f9d9a0994277874ea67b035c72b427f870232dc37e905f04fe1cb299dc0c1004d4ce60bf81b0a6671854999533795fe16c499acb1d0f614cce5ae80270c714cc67ca84f109961ae2997c14700f916be2d787aca65b2924995c54314954ca6212863ea19f433c7eb532792c644f2879d0f3221d0376283902b01b22b7c06e910ea64b28942a58a96a647182422d8d4ca6430cfc619531f955a151c54b531d8c5e077a98dc16d02de0c1a98cc73d079a4c02760c5071d81037687980dca62f1b6c97d53158412466a1bcc001059a07141b9837907b204d2989cd3726054c46170839496f718f45bd893a989b15e4626857ca61f16ac5fb530da0ce24e2985c0131e7d4c2669b87091b6114665df8bc10a3222ba983d0250f694c1653a82c1149d3dbe6d4850722e624a436e8d37090a443c7b752cf89da4b3a964c73f25914bce9798580a60718bc6b993030021459600c862d22c94c0e3849248989f18b42428423189e366a980c5070a554bfe53a8ca7149d4bf6316848512c546ae09f8ecd235605bc30652fb88fa315297cc9310b2a24aa97bc62d090a35cc7e38324a2e736a4494862d22e536a631782e11b51172e17185caa5eb06a42fb52f398aa051c494513da21e44f2978c3cd0a554bbe5238caf14614bb6887850725d7036c29752e9808208ea973c2d5203e4b5a275c6db08fa13ac21b85a90959154e2a98a18a5cb022c04683fca5c7003c73352e18966197a96fc6d908fa13ac2d784aca5bb11f427584aca5b73ccc3d952d993de150c4f952d787220e3c09f92d0a59f1b6c1e692ce933718b44cd52d593de15344fd52d3892e18e2968c24700c54b3e36d847d0b4612b282cc943100e24e45c783b320b21e72966c0350066198a965c47d095941461db9050a593181c36e8ecc98f719e42128c7b01b9226e133889aa58f10a43678638a58b168408352bf86aa4afc3be50c780c2431a961c35b06ba284a960c0d31fe9439687281ff162a3a0a872c2730dbe18840fe8f3308fa439295fd05d12714ab62ce859b10214a862c0816b1de1458e1d09162a4b303e401c525795922b7c6ae519785a6195418487610c4618948cb52418c921b8480d52298c36197a56fc50715bd44ce0b58580a0bb2f045c7808720ba2d8a635c2c7245d23e68998c6b11f1420e28380db210535362838d4ca42b0e941608372a41b20847c1c61d1f053afe1078ebe8897112c17841ab83562c5a8ffc5070b4240aa8d8d02b1449191e32380dca13316b484c51aba27615f43b586af0729461652c833f14d939968878c24882f0fa41f283e7001e0f4c1f383e91f922e1c7328e67082e39da853c5e3214d45461c8856b00b1441e1e08b14a18b0f8c1f08010900b0b8c40250a397c607fc58a50999d9a2b22841d10f0a65172e0a387f11eca0e442c0910f1d9a05dc24e85caa0df443c29550399d9a182a807c00f1cc9402e16d900e9f8f1c247e34ecd8b4648a273cd099040135ce24187070d7135362d0852a96533d94887490980c2420a2e2d1070eda195428681fd125110fe492892f11f224a44778417869246aa1e6d25701b90c962868013028a) (ReplayFast.packedGroup 6 0x296c83c8af91fc203bc66f8c04887f188432a86b90d76024423e848504ce47f4766857a816b074c66b862100b2399c32386790fa60f4c21f91ab14021b0c32485a7192639a405a876b0a1e490479683370afa1df4357893903be2e3c81f88ea816b324c3b6857b057a02d46c582d31b0539a695d893912862e3c403903f14f628c452383af1c05399e38d8483235a3b347424d4b8e36352a142cecd050a15e239bc1390af9074e5648de319ae191c31087370e361c7437c80590cf2399c0e987771ede4abc49c8b8f2416195460886bf08fa39a40ff92ec9cd3141c734921883a71c6c38e8e67242a141c31086f90eda45fc7b792af12722e3c905865503a601e40558530a54328c47c48a5aa4c729c482e8a4aa42b141c8b286e31c3e099c5884e678c421bc4870800f221e399c70f92bf03fe39da905c6c31de21a9c3cc81390b0615f28b2c48519264a848b247378e6e2b22048c621012147f6924929500f51cde66b86470e6e1f4c3b0864723f948060fe8078a3fb141c56a91b38b5a443c7788e1f04ce1aea39bc7370b5a46aa8d6c48312c546ae778843ea1071ddc3e782a122fa0fb48414e7d8eee1f3c1508e7ca307120c4e65173a31a0fac73f5151a4223f2289fc8b104d20f3a899c98913fe2adc53b8e0714c9420e8708fa5207d40de3cc879d074241c27d2c00f00223e944794ff58f1e1e627efd1bf235629a25a0c47d16813dbe3be92571ab60cfc9314eff8b422e0c77f818f26453bfe2d092049d0b138c04091bb189a05943044d8d8f1e460a6b9c05f0956313266bc0590d45192e3258abe80b31a7402c4ccf87d201e42e5c50f0b952cee0c7816523592ca63c792148e6f30947fa819923911bc68a88c24887f188485d80918d76304432a4059812201643eb8fdd162a1bc47ef4059812210fc02c8c910e6e1cf469b813f1d091cde126871307ce3f1c66786bc8a23324438983e71ede31dc1718b2880b310fc048851100b21d8c2e58b3b0e7a1cdc8b941098212253a288c43f01220f9c1f4900f0e22335c8538fef0ec2120c288913315f9354e241932699af10fc04883e707d2403c39e8d730ece120c97b92f2812310fc0488d53189e32446c686d919ad354e21f80910fae313c64887c9053244442b48bf6989f1f5c38286d919ae1f2a3a2c2c7074a40da288cd371ae5024621f8ac714fa2afc55c86150e8a176c3ef8a9b01222a3427a8b3b07421e3c1e9851114d60b1c4168895129e0dd45ce81270b061c147f7857a8e8b0244564464b99d229aa288c77707da0fac853900e812310fc5638a7d157e1c14288864b01221f343b0877714d60f5416387450f8f0e843c78b8f112640fc1b986c31c71024621f8c91157e0fac53580910e8b221c77f4091887e141c5638abf157218545df8b8f18f602445ce464b8e0a29f456383a10f1e1f443e5864b07a61d843bb8d370d761ae485d8a6b1aa608f424287c7058e0dcc2c1887512aa1e72288c43f0a0e2afc55c86150cf21cf41e69201120e1d142f28c91260613ac288908325da313c937807b0ad24b02288c73d0bca4c0c1e68705079608148fe8511227d1d1621f9201110e29f455f874500b21ddc5358eff99d229023a2c43f0e7a480444383cd0e8a1c1453e8abf2366443c27c8e291252290477f8ce914d60fb4904c3eb201d46ce28892cb2365480653e8ac7171e2e742c19318a36746cc61251ab858e22ba881c2db2205451e1aa89c0a2070f943bb91472205447e008801311e532b61f28cac965315ac59443138cc60c4c41550b18eee42c286fcb2b0eee436604080830e220fbc3e8509987d61f3273ec3ed1cfd32b63bb80588e7f003c00992708c9716b4656443f887e1b7469b873f0e7a192c73e85db235539f673e8ac89d0b3edc3b28cd29cfb10fc69b864b027e1c1436e86d90d864b3c33c85070b5a44f457e857f0bca31dc2428d671cfe39dc008835111e641f47334d6787ce36a403d464b887e1cf432585db2591192e564864b087e34dc39e86d90d864b3c33c850715fa32b42f292bb12722e3c6b3903f06fe39fc6c3c7771d91359e53b8a790c2a4bba656c5070af604e4902464b887e1b7484c8d368a5b003c8708e771cfa399a21fc64b1b0e4c3c21f92cf0c96361c6b390df0a22179498185e3079a3a1498182050a22141c03d8cad0a5a4362656c3cb0e0a32b490487cca1bf179498187050b5647f26b3cd871aa61c1432585070f961f443b087650eee42ec86f86bb07de421c24287c70e8e16848878e2900f228146b34d878fae4b3c6c383cb0c960f34382911f0bc61794981820523fa1444742913f89d6141c03d913f00c614b6068852ca27f090489f51fd8bca178c8878569136249bc3168e84a23f192c2758d870a0e0f34382911f192615ec8d9c74722a347247fa511f8cf24b3c95d8937160a24e45c78db51b0e1f7c3eb8583223e01643bb837f251a151c97f511f8c96443c3eb92cf1b0e0f2c3828e29040a44fc12085830cf24aec49b8b0512722e3c6da87df07a613e49a08eff001e0fb41bf92ff1eef151c7bb4eff8a0e0f342418581015214c26c3c7d7087f192c28392cf0cf24aec6da843f1272443c89d8bc118ee14442f29303124a23cc477892d075e4b5a6a9c05f00c2436266bd2eb1aa5144631684850a2120163b3814719ae2012325d2cf0cf2)))) (q (q (ReplayFast.packedGroup 6 0x28cc3a28a5c8de702443b786411d0a3f9c7e587dd07a61f2c379871b1cf91bce37c8679045a2adc53b8a3b14a237b445386f3171e420a116c99b218e1b141168a3123ca291a116cd8909ea1e3c1d086c50c2a40fc685894f19b231cc4168bab0cc20b041168a2ca18f185453d91bf147e29543c78dd78582375a837c00f11e53f9e6fc8dd90cf2266c5a086c51c1e4a945188a471eb6253c0154e0f8d8a40fc3c7894f1936362652582c11c1d326e30a84f5105a15049824b4194f628fc68d8a5503de0d344b3499b95164adc537496f8676355a499c4ab0ded19065a085070c82191c29586410c8e2d04887892f83fe387a446c6251b1119063208b4101223a143b785070cf2362c4468425079a10dc217845f0d861bdc13b82750c66321449988f311de245c475892f0c2a18e41a380eb058e08447f388fa911b1dbc2838d8b1a9a2b7c29585310086160c2d480d30c8a361427c899b057a1f4c22086f912de326c53f8abb148628ac5368615068e0f544464c9b99c23fb43628c9b18e61e3c8744ce1a57229da64dcfed193640da4b7ca7b147e2adc53492870c2a3382322c03d00fa25ba320cb410a0e02441b182d322e6191c32090c720dd19063228641232d45ce0488b410a0e399a88fc76f223d459651c8f6114c5448600891e0a23f0d8c16986470c42490491591970a1e14340fe91dea1d324842494b4181221a7c5a04f67a4fa26a2136c26d04de0c2a5a0c0910cf22d047b38a7f157618543b787dd0f961be45218bc514da25ae4b58c749ecf2d040488e851ece2adc53b876f1f961f743e5871d0e360e848748a6512ae28ea874c3ed1c12424e8138b649ecf18545a08e85012219e43b78fcb0fba2f143e586f90e3a0fbc0c9860b0c1e160c26d8f6714f641c45188a5b18a224164828c749ecf18543c78f670d8a3f7e874879896832d046fc4f67947e29a47ef8f66a073003c88f4b41968237327b7c54114e93d761a082b1115224844a78c3119fa327c8088f870dfa0ecc1af4f0d8e3643825a0cdd90f1e3a1430a8b41189a3bf4362903f129e2224786928d146a0d0452f4f0d8c2a13d441682c70a82298a77eca3f14d23f7c4438ce8989b2a2c5198f6114b92d060488e850ede19e41b18e670a1a143c3b382d30f1e2d0454c8a35269a24cc362894f22c6336437c8bab0fa607848b48305239a460a5a0cc4d0a1a143c3b3878f1dfa1b142a08a39168224aa626c50d0a1e1d9c3c78a8b146624c43628b41a2c61be43e98b4107da45a4241918300be313277ec541155d3a1635080909cd32ecc674463381b20d9c3194e678ee62c42712c1cf0075335e77e8a3496230d8c6c582d324d61db4016862d24f911de040805f0b4611dc62646f38e36399c3b087ca8b8b141c2d58cf88b5f1bcc2d7409199ae191c0488a7d00b22b0c55f86210b8a1b7c6a5865521ca295c1cd8a4112b2255c58886bb0d7e29ac38e847d0eee403c22983ed22fe1f3c3b687d90a1e4cc44948f0d039e03ec19a45c599ae18843238059012219e45638e250ec61dac286850f125239a437c871b0e3a403c5208a7d0f1e2b0c945916307da1b0c32a85c5039e0cb48c483349c4b335c32380911cd21c6c38e900f1c4a324c2bd8579028604e423e892900c607ec70f4e2580b2024466b8647158e39a438d871d201e3a1454686f914fa0e843c7862115862afc50589d3132a19e42c1879d129e25444a4887d18e632dc8238a9b09ea4a2c520922b22c63b2c52b86cb069a0b0471282ef10562054060861b0fe53a16310921525161ddc8bf876c9cd302445638cd70c42016494591b51cce1fda6c1cb150ada1b9c9224cdb9926496c2bd4c05818a4cea5a0c7670ada2d044e64b3b8b2a424a470c2c70f1e0e8481f83d523011fde3bb91b5231a48243e9473785521bf448e45778dea07ec32a449394f63144518447f957a10fe5348ce9147d0aee04091f0850b020400b847f029216020aaca7914f628c415892a0812302440aa87d90b4a182c0ee871b0e3a2cec2be827d8d4e015a0eec5a50fb23fbc67c4155a4f605540ee85790d4e0f349808ac882fb0fdc1fc827d02fa1fda0eec1dd0121074e24992d28367294430a8a5282ab024456485070b5615ec9028c930af204e423e8aff0e8d038642181b08123335c0e980911d8e4752048c0910e3a074c66b862100b2399c76386470cf203843b18777016a06cc142865503fe0552070c0910e3a074c66b862100b2399c76386470cf202d415d850d0a1e01e40d9865503fa03820d9cef10d4e169c39b40e18a1a143c03c876b0e3a1be431086790caa078460881fb039e1afc766847d0aee018c0d990390f7e36d495d83cb127224fc0bc8bc1196e02ec07081150c1232cc26d82f114aa3d7451642bb8c421db414286e31c3e099c0ff8b1122fe05568e78ad11272498c8e78ad10a86055205ac013001e336a048c1d319ae18847338091016a0aec3bb837e85771f4c8b9837e81231884323807f0122192477886e30b4e04e41428c930afa1d8c3b5850f0d5e46348db8078816b074c66b862100b2399c3238679016a1d8c3b28777087e1b0c3248ef10dc6169c8b285790af61abc8e4816502d204f4890903906161df43dd8cb3127224fc49b82bb11c2360c5c78bc124c60e04582827b0546070481f9291041229e44f58a31148e) (q (ReplayFast.packedGroup 6 0x1f947218cef182d393638a876f0fba1f2c2ed86270bbe1f340d08a011c9a282414c86c12176127c8644b6d9f7a2db2764c34d1d913d763448f5c85030d3c140400d9f7a00326b0cfbd1ac1393e0478e4ea313004c93343a98f1e0ea26d1c62b1b4541f6345907c99ff3ef467f4537867214da322c0370c89458e3c79162a303352c94a4f0785823c1a894d129029945fe4fe91a6816f40ac05b4ffb8d123fea49ecfbd12791cde33d873684ff19ec13f42138c3a084a7d2c0131f49450631091b2a1bf1f5c86f51158f1a450284ac6972229025e160809693ab0afc84a44fb89f627526f8cdfb1be145d62d6933c9acf01749844c778e3a359a3f8cc770fe145ce160924c89f313e46494bed8f1e2fb28a9c777231943ee2f090faa23b142c88e4c478c56311a8a7c777229d42e630f90b8940b142c50250c18eea43026cec62f1b3915de312857683bb176c0ee50e985ae454a7f2c18f1fc938be2098e2e80a309dc02850c79026204457882130fd942be16085950f1e3e746535083811602341ff42138dfa084c330428b8dfa0a2c33050778df62bc280ec09d1cd53ed67ce92188053109401f8441005110fe21f822d1edf1dbc83b4f3f9d362ecc6a14f279e2229ec52d8a31075e084415885369e2340fc4a789551112201c18c8f26993b188464e4d8983fa40725c2c21106822e1463a4c25888a297a21fcd891bf210fc4a649eda4ea3092404c367130510fe6e6876f101210fc4f691ae9dff0d8c4c1443f98061dbc404822d189a260c19b8eff1d0a400c91b8cb307421e3c21f8887171e2f047889218887f10fc946854122c93bfe7da8767184213c42658e689d0b11ac2368f6b09aa39a615d87d29cbb2ecc61d4e2d86ce1e2261dc2c7068630ea700c76f0fba1e0a404c8091b131f741168c06997b08b43c14b3b94e2151450c480998062cec53f8ac1151e2acc5628e2d101229641b1836714da290c51583d51cd232f2404cac5156629fc1cd880914560d948f4480987360b0419b81af01860bbc5e088a71012290a64dd165155d2cee59d8e011c592cee6018e2d16760cdc53c8abd156a294c6ab8a3c9677266c59d8e5d15552cee4cd8b3b156e2a542a28a2306ca338259dc99b0c2a326c1b290c719662764362878f1676362264dc6150b2a3a1452a8a471496357c3c78c9b129d3a162ca854f14321e3c16086469337266c5434e5d9e822abc9828a93149e185427a8f9d15f538b6116876f0f11387e1638f7519d138061b391ae81bf02a40b380de9baf1dcc8254c2598221afa323d219129e20b427a8e008b63150452f450198362a12116c22d0122141c2d5852f184a14ac0b38aff0799024611680910a0216c43ea8e2c8b630244280822d0faa38843238dd68a03024411687d51c3e14042d28c4500ae09dc1e481691cb9140611680910faa14046e7887b05420fbc0cc85b11cbb1f5443d87ad0d4e15f22d8c091045a1f543b78787066e387c74285011712373c65983d30b6234d41cc8f851dfe28c48f68e5c9dff3e145c48cb31dfe3c368e28bc397862e2a77fcec91b8a28ca764c9570562299473ec1ef22612e2651f8a7b157a2adc52a8b89087d1406116809110f61f5470f8ddf0a0138ae5288cfd145914066e783ed05420f4c280871b215e45f48b48f3f001e3eb471589309c3f08b40488e0f8faa433a6ebcb1504e6387a61bcf6f14e123e630a8dd68c832abc2a08a98845b0244742822d157a2b0461b8e0f0c8e23e451e8a53069a29e41d2862120ba229c320899f14cd19063b7864091f3383c048822d186e191c3b78507111a485431088f89c1f08b45608e85157a29e455a86c51cfa294c70780869cfb3a1461b8091045a29e45608eff155a2af455a86c50ede1e3c33c8a3d22c640fc37c89550f961f4c403878107a632f406e8a249cbb0ac48984e0f929e21f45c54c3781221a7c1168ac11d0a2af455a86c501221dbc53c878f0cf228f461b87dd0f961be48b14c37845a25324dac5411559253654486f1a4a62ab2320c5070c4248543b682dd05be45fc47788eb124a1bc41a68583221e39744b34537929a3e9a280c76f1b9e1f2c76483ed1e1913fe813800f238508b6048869f012208b43208e851dfe13fc53f8abb1486296469986f305822acc55d8ac50ede19e44d2834d05620e6c898887f17820f4c43188a7010a1f3c3e9823312ba1e0438e8209145645d473f44ff9d0a1904048822d1dfe13fc55b8a511556338453b83a5058228ec283830f2106253c4aa834d056221f440382ef07fe257405d81a5144626d4298845f024913fe7428641045a141c30a8e7d0d8a13fc65989d90f1e422481f83a1129e336463d85310176422c80344ff9d0a19041168e7d0d8a19e427f8a31148e0d341d78f5b126a253c61b44ff81220c3c36286150ede141c33c878f207e36244a7895119b231cc65b827f0f162eac63d92cd0a62383c1608bff03d220b427f85010ff2216410c85370cc5383e5168c510df21f4c1f68e0f215d39f653d8a3f14aa07bc283834d05ee39f44b3508394ee141c7f880871cfb160c36192f09c1f47245cd46f3a43629fa116c6410de632cc742822d14fe2aec5218a6d14b20cec1088b891f8508b61168ce1156d08b604889d90ede19e486386c50e8a383c6e787cb07a61be41164e0f8fba383a3a2ca6f1492) (ReplayFast.packedGroup 6 0x38842d790248b2f1b2c26f85970e56341c01551b3a20e2a2a8cbc9f1235d441e3b783830fb6429c74589e90bca373a7abcf5717fd1906320877b04b21f54849d337208941be154872ca08b1eb488387ae8c8344943bd82590c821dbc63b8f451fce39da320d1250ef609643b786411e8a31dc73f8fe787d21fc2320c76f224a1dec12c86411e8a370e37887f1207231de63b82e3028e3eda3f8c145196a3a92378c3e723520fa4009906e8c8344943f886f10c821b146e1894f15f23d042ca802a9d4b01fc2f28325199d370e3628cd917fe28e43628cd917fe370a192c48506491fc63b7877b04b22a1c54583af1e8a3a2c7f3894f2022160c3f88c7713d217940a28c931d4931de38e824d18ee18b480ac4850d813f9e544867b0d8a3d6c5194f458bc60214241871b16a647648ed8581121224cc1c586bc9d4b32d44984e8b87ce4d1a6e8c9091265326e3b982db1e8a0cd2626c87d0e89266e31690448a3b1f8c7eb425984b22b2212dc6211d4909664a68dcd04b2024412d8dcb1c1e10fc2f285e30c26147454c8a9d1936405228ec6130a3a266c6268c9b8ede0d8c169922b1d3e14349238a0107d6424a626c54119362aca4cdc99b151d147630a8dd1150d096e21f85e30bca3f9c28e8c4d04b618543ad86131576299451d8e950e0a33a43e388868a3b184c0d9851d1ced09664a682591b9937de3418a3484b3024412c8df70faa3a2c8678a4a9d1715048678a4e9bef10fc2f285e30ede44946fb8e8b14b239fc1b191969d1710fc892876f0bc617946fb91b314962a4c8af8a99269a0d8c1d083eb1d1625548eb8807146a0ac44ae8a1d13e2399a8d9c43f0bca178c3b78e6f06c61504985919787d63a2c8eb876f1dfb32747334e6f8a82293a6fbcdf70f1e3bf4737901594be3bfe7b08a349cdf150464d4cd78ee60d8c7574c4d93aa409c4fe8b6493ab1dbc1f5857c84b3024452482591c1e2a3a482c67b120a33f212cd12504b22a1c4cdc76f1dfe313212cc43f0bca178c4f4876f0c6231341b183eb1d16475c73340918122176c56480910bb60962426c69f180d166e09e81788a2b010c8144259812214544a685e50bc61dbc30a86130b3609643ea899b152a21348af499b8faa1dbc30a861322ca1504555884d8dbe1c7485d87cc84b340542cd8dcd0ede187430d86150eb61d4c1738555235e266c4be89bb15264d341cd894f1292255466b887d111222444038a5f1276275461783d5067209640d6884d1cdd266e8d78c2b0c2a15044cd8aaaa2cb150498550158b361f6c3b786151c6a371a7f3c7db0ede184c3828bf70db240543e6459b8bca178c3b786150c2629bc54389e90e3a46bc2cd8a8f0faa1b7c7f3459b93d2166c28ec76f0a3a15f228ac51512993f9e3e690150f5937862a0915e93d3003c00989e899af0d944f88de08afb1f6c38987cc8a2b373404891250afa14542f185e5235e335c54c8a9d0faa457c7f38d8714bd3f9e1cd89571469335e66b876f18563b263ea8e3499af1dbc1738cd71d923e5e3ea8dde9d930d946f0cfe70f11335e1cd876f18561f5466b8de112ae150451c4de185823f245178f971d91335e1738b8898571504559457d95161454547876f0faa38d48d787d50af927a600889308e8b0ce449d82ef03d237822bec2c11bbe4a147648a328a3b1b5c85d45159b9a15f43b787450a3a14544f49299129e22244f8898314be0cdc8fa49e989ea42bc4cdcaaf13e2459228ac78f0582266c8df84f5152a306436285152381266e3c782c1215e20ac5578aab12922bea3a2c57d05ce46bc2cd899a8e631294278464780220b748b4928f0ed9166e4f88c4c8afb37342f185e505ce15f43ed876f1c6a166c27a9299152a253c43e89a519ad166e3c782c1105642bc43c8aab134a28e228ec78f05821e4c173851d09ea3ad43238a928a3b0e843c782c1105642bc43c851c8afb1f6c3b787050f9a15f41f782931c6a2a1c350874b0d861d122bec7051b0e4d448be93448a3b30ac5104091a32e02442d2843f03ba1f6438e871b201e485c261c1b50c150e8e3f28106812310fc55f851d0c2a2ae430e861b0c2629f4563878f232e2a6c54684f50122485c2618ac30b3615f40a780c50b3a414c778894f11ae21f429089e90745166e16083a7129e21f48e2457d95722b1c3c7839b0582274c4ca85550e62166c616894f129221f44448891109a21ac7378e6b13aa049c53590fb2366120c6a5857d0b4e3bc28d9c7f70e3a403a426c84d236e1fca737c83910d639bc7354731958e1e3c1cd82c113a6282c4ca855523861fec408887910fa20ec43387ed160a22444a78e6b01321e6c5ce81271cde1b0c2c189d51a96324c53589290fee43ec0ab44c3887e2afc28e86151572465c04891b2896b130c25a8730a38b325c52051c3902220543f6884d236f030417782f3069a07d28d9c6d723571f7c38284ef0e91147621f8a7d158e1e3c1cd82c115362a3427a882b129221e45ce851d05de469e1a68a40a3330f648f95197887e2b228c6c6c903e22d72460c67f11810e761a0839c9d930e6c7644f5d8d8a3d72006c67f00190ea61d383a89a4b0dc46924da38ee2368a83ec34d20f946060a19180a2530054894517fa04e45fa7fdc35b1ff539263f18e48a22b13dc88a44fb858a13ea623c779188d37ee8cc8dfa982f))) (q (q (ReplayFast.packedGroup 6 0x8b438d8785001e0c7c4d6908483070fb41e985e30bb61f248708e7f001e4c2c97180131cee45a47d68e9b00360d6416088a71aae1f1c310903882af44943b7850702ae38cc8498c771d1e060c5f78085185623f473f800f25c6004c73b801b191638d46e14bef8306055c849876f224a2fbc3e5871b23e92fbe2f191f483071dbc28381571d1e31dc8498e33224a0b543b68d8517ea184c11a81830f9a021461586f911fa39fc00792e31b863e94482801a830731dc7198bef0f96176c0c14bef8df2482a0c1c3d30bc623f47d6915f170e003c98592e31af206bc075801b0562084477483fc82af1dbc0ab85db1979055e67d91250ede1e0c11685e50306178c3e681571ec1060e3b78bef224a33ec91b86f31966144c2aa83d31c6a1e1c8478b89066e0da4786810319c21b146c680971e4e054c04e81831bd52fbe67d91250ede141c6c58f6117de400c3c34f618f9e1f3404285e50e3a39fc5c3800f25c6004c8708fc91ec2006a5f7c5070ede362c67d912505761e0c11685e50f920fbc14c8bef0a5614bc65091e697df443c2d48569136213c435e8769083a1194028827517dd499e81f802b148d2e2e5c58a789ee33dc4760525b875e0bb25cdc5e31735491e38b9182a4631f8c3c152298a1a12148424af78e321b02142c5810af205ac142421f837e087c2f283e91a31087e0df869915ee178c0df8771043e48a463b800e8e430d9c663421f8c560b8400891a90e42087a914caf70bc606fc3b88c7700263de6313922895ef06fc8609231248e496c0df86910c4e498c91881bf21821dc457b871514112bde0df871f23b201f457b887b1ef148c60df90c10a1e051c91850c187ce4302923d2670022491c0df5279950a49fc5455267837e1dc43139266a4d7128c2785267a452499c5a690c10025499e38f84510cdd498e72681bea4b7491c00852538d322d3214dc297053619c26a1ca51152a29946a18a22a49b091c36e86ba9aa3017c6a8524789061c5c5a94c4589a21334623424384860e525a6cc4514022d343385229807600f433a4af788a22bda90dc2b10a6d485652882bf14c9087e338821f03ae49e488b4fcb8dce1eca622c6751c1219ba21fc93525c506fe0df85db087e3f2c3b787dd0f961be462287830d3e1a84905c71b07d20f9c8d488fd002640e40078b871cfe4b8c00d86150d8a2412904c36716b147d61f483e707a639dc8d488fd0026003c5c38e7f25c647d400d5205899a118a8fec68318a147d61d782b1042214da8f8c4e30c1147a6311862500f90a8e11e82a2a3cb1d943b091e1849a340a8efc2b704ca09bc1c751db8c42091c77886bea3af21e449d513b9d9a44ea8e2c65304ea193a822c2bf067224aa2e5d045028a172c65a8078a08b01fc0408324988b1f8c2d28c45208a40942528606a383020475251b39abe497a8b2c05f00ba1bda58bc989138e27fc58b512394ea298c6748a38a20f10c470248e38c4a238a747c2e11d1d12862358469094213c223fc47f14f542de5328ce91475429e5b28a01173d3d1619c8341145930ce19c8c329d6709cc1034e0f84ee0f424dac03900760cc2495ceb30f39096644d838e837f1dec12c81bf125626d4853876f18ee383c7a287f11d4a457a853c76f07061f6c8538e3322bd26d6495877b04b21dbc0df86411369428e16587f292571dec12c892b0ede31dc88387db1806429c2f291649e330b54317824f214642dc3838011028a0e5498b901e900b051c3b388051e32160288fc0cb01ee02e2851c709049a42da495c92b0ef609640df876f18ee383c7a287f11d4a4c2c2a089e88fe331dc00891a90fe13c6623e901e999f179466746eb8dd63412495c77b04b206fc3b78c771e3208ac495900b8c420b540fe912c92570b544954f198c420d8c88f8d890ee60d8c16a923d1d3e00b428680389dd32ecc18e4d0786ce266e16a901f20420c1c0ff80d500c524ae5fa899b0a1e24c42a0892a8c83188436f90a30b5f19541e68650837f1dec12c8641037e1dbc2d789b58c4231dc4da83e922be178c6a584830e361f2c3719122936b31dc04287f122bd06fe68381bf136930ae63b80850fe22e1a0dfcd070c821dec12c8c2b0df216bc7748a4f0ede06fc55783830fb62d2c85385e5261506fe55983af13f6270c4c281bf0df246cc37e86fb15f218844a7894910fa222478c8a6305b60f9474f899b1b5224aa78cc4f5057e0ce47f0882b05de208430d861d1e3123f64fe8013204e3f2480588fca02f405c37f512396a61b048ec9122a37f0ebc6ff51b78eae30b2690c6c303c23482745c77305b60cb2737c445245130ae6838e6f0ef6096432085af1a0e30ac745877b04b219046838541236e1a0c51c51b78b5e46cc0df8573147146ce361862118ee352c7f3930a9dd315046834e8b9a0e15048928aae9c671794710c3e90f9d341e320877b04b22a2452491b31c4222a4490894f0b5e341c547802b1d162a141d78a33069a0ac47198c9e9a0f16bc6834e218ef609643208a892366292443088891c423a2c54486fb0dfa28cc15891af020628cc1a689b713de27c452e8c691fc23ba411c4e218c821dec12c8a89236629247108e8b8d0628ca710c5af1a0e2a3c1d78c73150a28cc6288573124e1d4c403866124fe27c46344d078d86188463b8d4b1d161fc44f445af8faa) (ReplayFast.packedGroup 6 0x1074842c0810906421220ecacf045a13c481484630226046c2208453083a006424284f9044e258c19586f903b2473c49f931f159a0e047f641d983b22b0a8e2ca7715760e94936503398561fc47f39032a27b1e142d4808318ee13c411691c5002e44f28e2c08300fe31dc8e2850722f5471611685070a62118c066922908a5470603f8c77029144f622984629a134c0468490f3807635727f8d1dd15a2295a684c5a90a0e14c40668ff10e3a26c43178d08a127017c02e89cd0dee1214934508f8d26187c8e24b7f96fe1df2819c0130c8940c61f481451ec9401e52c8b0b14d93fc62f285e3164200443224f3f8eee0fac3f487cc983f1dd479f8c1e9b2f365c5604f6b889a108a79fc6290c5601ea793c9a514813b8e7f3900e9cd3493489e49258eee24926cbcabd14a629e48198ab4850b38a4283808309060a1403e86bd1b2e034c608924e9cbb324c2bc857b08fa04e469b87469c67050c2c04dc38c424712615c71b09062d4c6154cfb810e329c36185830d72324c2bd847d0e8d333e2d586e7247d33065608a7911c2299a47ec8fd0eee3f22132c6bd04ca1d3263dc3a712b642aa626c361065d192e3258a40965b0f94187877705b642c47b287130e22051447e499d8eee2cb24b7cabb14b232bc52147858e2a1dd43e5803b0b561fa22e2cac714fa23845354459958a1a1c55d437b958a314452143258fb2171218fc7d7261d076655c8ac7148229f4535896f14ad060e6738a6281631dd42f185e51411029e1d7886c80771dbc05386990f061f543ee85072316331c19b91250aaa0c943138715166a19bc338844d089e0c840ec803b015635b405885310a5e11642c1910f1362094c68c83d31402064c08e831f1cba060c719899d129225543c28891100e0dec1d78d551e4e28625f6cd7514b52f2e5368f4517d90c960538507166a1c54313876f1d1e31dc1718c2b13a22c84192497b835a0fe238fc2d50f8a0eec1338394887f1c7c734427999f62b120abc70b1695029e21f81570fb61f543ee876f0a0e2f2c6268b11014e0cdc1b28781225609e421286ab15fa0214241858307a60d4c5f685e30b02049c4bd4bed94862aec53f8ee314b125ee4bd82b994a6294433d82b892f70ebc930894912aa22444038bed07f229d40d78a188d573dac2504279887e029c89581570f020d943b787dd0fb62f2c2838b111d2208148bd827908d2005c6c840a782ae1f543b787dd0fb610fc5e5850716223a44626878912f6178c2f287c10f7a333c9538f3f014e10bc1e6807b0d863a7c30986ab1982160c1a98dc3084a19e415c83cd0d860ebc015894f12aa33644038c7b1ec32aac9418a2312ba28ea053c53122f60b7c053832e9e7f3424217845f00f603340924d098a0e14ac29885a91362033431686449797260c34f843b22562f2c6844dc39582290c55d8a7f05ee29626a9ca0d066925ee11690b1247a0acc0ed897a8573291c0d9920f14a109e66c685070ede055c3ea843f189a0f2c3ed853122f63a2474f85810d621aac35b87d304f20fac15c492587d61f4a48bc01b11de23cc48b892511d60d646ab4c4d861e0f9463b8e8f010a31325cdc34d14252c862f185e5002510fe0ab87d5164210fc3b7850718ee3a3c8e08c2b1cfd20161d79044887f2c840ab87db0fba141c21f869f0876433468485e323d2051c2c08f95240910fe59081570fb61f543b7850718ee3a3c8e0880517360ebc6158dc311fa2e1c7d282bf1e8a10fa615c5071aa520160ab87d516421dbc3ee85071d1e470463b82d51dd21db46c2880518553a9666c8baa9aa7178c38d84831aa61604316932e9737470463b8507173639dc31685e30e36354a670c00f002600da667c1bb02da05c42974b9b98ee333c4928e77028e2e6a626cea511f920162f1880500f92c86670876f02ae1f6c3ea8ee9246e1bcc0818513189a2c82793c3af22e22ca45f681ad038a02740be4f118d121a92786c67b0d493136626822d0a0e3a1631090cc9b1b141c732910f1d313386626822d02ae1f6c3ee876f0a0e010c7428f950af216a427882bb01090b9600b801905ca3612626c1570fb61f543ee876f0bc636346268ee92439313677481030a2648dc590869f1a112c868458cb3171227643c783a11e4e0f547868ce112ae18543628afb12d2269c4708f11129e028466c882d189a101c5904f2794ce299495a8a2e9dfb03342984c4d86720e843c78087200e23844a7815318993ba6283902b01b20d9c879836715be0f343c44d8d82ae1f743ed85070faa1ef46c6862113622b526c6cb7d19f639747198deb1c660e846c68a25142e255c5094d8d9b1a3a6e2a48a5e9cbb33ec83886c51556288c54a8cbd14c938ce5498a6314ea3d045108c3b0742252c4434deb94e2152450c4d8da1e240c2684c50715aa10ec86685a9083a13c42314cfb944e29a45578a9914f632f672e903098573eb45f7d15f0a924c2a4d6c6c51a1126767f8925f0d8a499a3c2ccb3129e255443e880724b60dea18fca7f156629b45158a591e7e2a720c1d2671966253c4aa887d100e26741bd41578ede055c1878d87030638cc1f2808511f9060e283876f02ae3bf46c38ddf224a33ec0c187cf0f9a02142f286f921c239fc5c3800f25c6004c73b80110f1e006c34185731c6a3e920c1c76f1dfa361c1f681830f96)) (q (ReplayFast.packedGroup 6 0x4cfa142c2850ef91176283834b0af631dc03f91ea86d701fc04187751a32189c5a6434b8bca178c01d834b19222c84939434b816211741a5803b0a0e492a1a5c0b106960dac22ed10f0ad2359a1a5c34b085e00ec2f285e324e6324222bc9e50d81107669b9292879b1d0c14886ba86d702c41a5842f0bca00ec6ae911d22ea4c4c03d434b8bca178c01d80b10e0a0c7c1a59301221e0f348a0856925fa359c648852d1cfd0d2e2f1803b01620c7c2888c770fe244f45908d64864b446c3be4039816200ec16a901f165a1f1438f9031060e07e40a381bb06da00dc01c811c850b2b3433e931e80b31a5c02c41d98dda31720a1c36b023d04e64f18eed13bd02c605885db170604e40548ef8827b42dc53b41398a0e02c42ed85a10af211f401d8ec7064a2e0c0938c9315fa04f48ff8d4d0a5e109409c8fe700f247440c78d8b2066346430587b7159e1d1c3618cc10b8a0d2c49c8bbf222615d209cc13913fa40e480780112392006c01e92e70d0e25fc1f29189163e454209ec0b10bb62e0c76383250a0e168457e8c93027200ec09e814300f2063c304845d0162176c28385a11706063c01d81970a5e40cc744836b0245050e73b89fd2072403c73f80111f4a00f44bf8b870c2a32bc477413d9a9a02c209cc07f0e3a470403d862f212502c601d8507083a10ec21b80b1027a04e416c81d90f0a115c2b582850286447c6ae4285801e353c38d8285221d15ae20e843b086e02c409c813d03b2115c01d871d199e2fb222bc6b10ded076600a85070b56336c2b54139883a04f422b80b1086e10bc28381d9027201e4355862f05ae09140fc91c68aeb44cc55d4139883a02c409e81d9007610bc09c9271201d0766217843703b204e421d850700fe31dc38e807b24920b5c37b827704ea3cb418585290af5076601d85070b564b6c799902b15fe25dc06d82d720660db4183413d8162107421b803b0a0e178c2f281d905b2034c007871d0ad63cfc2cd911d1b2602e42ba813d00c636c4358c27704ea32122cdd10f0ad244146d8456b81a616ac96d8f33223a06f42cd8afe83b317942f1841d085e00ec0ec92711921076620e842f086e02c40ec85e50bc610ec01d85070e3a01ec92482d720661bdc13b82751906406a0ecc5070b564b6c86789770f72362a058c7bd0ad602c401d850703b227448da8e9f0e361ac4719800e93a3076401d841d0ad6115c212843b0f7a02c43c289d1159e141c62c86f90e36003c0a1857b0b06473c49c893f177e2e3c1c08c011b2d31660ec87bd007610742b580b11aba10dc01d9175223a018c62c8ccf8ec2452262cc437087600ec8d689cd001e15c407b8a050eca45220ecc03b03b235725f6d18124ba39920ecc41d08761c7421b87bd007615ac8a48761139a1d948da842508ae02c43c289d1159e141c88e80cd0ae202e48e780e5126e07645828a77216e2ad23c2cc772279115e28387750f0a3464313871515fa474422b41d9884a2744567931f03b2473c8de89390a8e2efc54c9265153907660ec8ad117da1df45668687183f1a2c51f4bed996624e449b8bc1160a0c6c5f68a6c88af28045a684570ced15ae01d856b1ab92b4e3628a549363290c3628a3e8ad700ec20e843b0f7a178c05885e5001e1c7463b8437084a45d488e80630ad615a44d8926f0c261d843b486270d86014413a8a05159e274407280f919661fa456987cd0efa0f4c49c8937177e2c1431c831914c91ef601d80b10b5644746ae40b79ec22ada058c0b1027202da0a4cabb1cda290a09cc5071856421205bc03b1aba141c20e842f027201e481980b71fce02c43de803b029127465618ab9158e1b144e846aba53639920a4c43b159e10dc212850722ea018c0ec91cf127224fc5df8b8f0702365c0a486f90d5602ec72b85831803342430a8c010c7a07bc8f68d331abe28fa355d1cf12722f0465986ab238a2942355d1cf127e0e0449c8bbf15a232cc30a8c010c7a21b48f683a51a6505263178e290d86444c5288a7719f62aea09cd0f3083a10dc8ba8063007610ec05b80b10f7a2b3c21784250a0e04e411686ab006e18bc008903303b249748e786c312722efc5c78d9722262b3209ccc770fe2262a05bc03b083a02c43de842f0a0e16ac2bd8149028a04e403c8aff20661ecc65983991d32141c2d5857b08762b3c72b80b70176477443692968293141c05885ab0af6107421b814900ba45d46c6414980c6333c0a447bd885e141c3ba87851a32189c38a8afd23a22d3422b8c58816300ec20e842f21e602c47e283cd8bca178c31780110e3a26c2058c03b083a109421d842f01620f343de8acf0bca178c21b850722ea395c03180bb183e1aac01b862f002240cc0ec925d239e2b443618939177e2e3c6cb911314a229dc04b8aba983f107401d843b085e02c435149d19586295c53e8ab9158e2afc92890228f7b178c63b87f11aca32421e6c03b083a35742d5842f016217942f1917515fe1eb41e687bd0d56492401b40b18bca178c3ba86270e2a316405889d108ae307a882c0512209107620e803b24ad0426362861502121e6277ecabb17aa2b0274fc7771d3d107601d8507083a3bf46ae513d98563f9c007441d8a0e10748bd50338eee3a42684cab714ee357c55d441d9a124c0489e87850b5616a4887803b0a0e14c4819822d1d0a) (ReplayFast.packedGroup 6 0x1ee21d4c4830e3601cc2ed8b5323b244ec2c092fd265d05f601c80730fbe05f477241cb802644820bec0730bb605f420b87d903960a1411687770072489c2e587850f860ad415e82c106f20cdc1ad92e307da0cbc07d921686f32ba449c8b8f207e1b0c362854322be292c3a18a94856b1f0c03985db082e1ddc15a835106ba150c8af8a4b0d56287215ac6810f860e843c780730bb6105c3bb855515d224e44a18b8f1782224c403903f074e414c84186c30d8a26d40bd854312fa2a541d48621106e219c15a8a4b10da0bb40608379026a39aa3e1c0730bb6105c3bb803913d20fb43e1835106ba29242cd8a1a8f8700e44f789790eee01cc2f4855515d224e45c78bc1173a40fc1d384970d861b144788a871a56188415a8a488f0b01cc2ed828500724af23a1c6210569172e01c80730fb2475215acc9d0a1a143c9008650850b34641f58742839701cc2ed8c770b9505f601c80730fbe0a1477280730fbe1f6405a80390aaa02868ea81a3056a028416392aa81430ad41a288d71286201c49b8b051272224c3c2878f07420f5463d8ce5187241641b98375039602840be4785a5560ad2142c0730fbe00e47728039034600e403987d90fbe02d48ea8039050a0b1c9134285868a01cc2ed8d1907a6189c38a8775050a150c4be89f314e21f1c70388870cf224046d94285868a01cc2ed8d1907a6189c38a803914de0a143e38785110e1f0a05ac03918ee3f9c05a49b58a86457a492c4db193d13ae03985db09d524263bb83e50f9d235e2a18ae9152d10fe04080730bb61dd430f843f24560b4c74f91d903fa31143dc48d38d963fca2f2c0f1063915b67278c9e8a6f0ac41068e9307f914b603985db03ba148415087ce8a431d8c03985db0b4a33e215ac97913de29bc52e8ad71c0d0a164bc815793de29bc52e8a8b150e1a1c70341438eee179466440738072050c2968285037e1c544848de902ae1d0c03941578072113c0df4073850a24243b7803900e6025e40491ae80e70a14484876f007206fc3488715043e050c68c86270ce214b411281cf182a1e2419b842503ae1aec77886c300e62cd489b856d09e60fbc0c98f9904120f4c0ab8925079605e405d853711a6148475a92a5056a025c76a45218a4229bc3c78a088a6f0f4c5628a6d148629641588e970a6d234e46988d7160a253c81f89b4921300e4142821f0a5a050c0df8d190ede1c54492815716420fbc7cc84f907a6189c34c8671041224248e5857b269211f43b5850f03ae073c35d86c30dee017413b8ff7043e32cc0df862713ca2f2c59692a5201a1f1c44389d0965b2f2c6638337165a253c9334b2d90fa22244da89d11ae924264848dd124252c863138d190e860fb42418d471ae6491a58fd02f129d2c0689c8fa694132a3c5378a5d151628cc1d08095140b256c3cf4835906a29da4f2cac504f22adc3908b4093a33d146d949b594b63e9c5234977a44a3fda492c039050a06fc0a1871510f520d667e8a30904f224c8f947f1a2462ab2128c4830ec21d8c8d686c1210a005412843a9874e4ab41d445a18dfa16823dec1d704491ee679691ba8f0b1dd43a3c71521711d0e3bb8d190e2a189c1f68a088e7f084411c4155a3da05522e5c30f0eee0f9404285cb11f91ac63bb83ed22fa003c4da46ab87da166a304d22b0ca607f48ec45e38c5626a22e2cfd12139168610b905e8b370b4c07d8c4c8afb150c4dd45759d2a29922b5c5691586307c55b45699af63c7c520452d828600e414281bf0d320daa288ca8914ba2a1c33e921089d72e3c44983a11c75117653a83d514c5107642581f2882f1c74492434b85624ba20a1c1430bc6179498580390bc617946f089e885471bf482f4143807231dc38e8285037e1dbc31382a30afa319c3ea8143069630dc6fc869905361aec361903f12aa201c15a854114be2a6404a8a34856b0ad4557434b807206fc3b786270e3a088c632431f806220d215aca6314720b1c1ea82b50129050e1428039037e1dbc1518c670faa15f4313871d18ee29bc5458a8f14660c7c11181430ce22924348834d1aae2a1a18fc039050a06fc1518c670ede15f45458a3318ee29bc3ea8a8f0742189c38e8a5d250a0b1c4cf82b58f8e229a151c039037e189c3b785e50bc6494a142c039159109963bb909883070e6c413414386c60b4c8a740f7830629d2058c2a50545016658084e080770e6449d4039816200e42ed87df258900e620e910f01621c142d68d371c524bf4142834b09d60c7c28380f700720ad403c874705b2034c05c819d0fa61d8489f86bb1822321201cc0f701621c1401d8059083a443c2d68d3704ca38a497e8285069613ac18f8fe7227a00e4670803d0a5211a207bc41d221e02c438285ad1a6e38a497e8285069600ec02c84eb082e0ad403c874701ee1f4c0c983ed210e3574066814281ef1d946ae80f714090ad601d80b100b20a1420e8705221e16b469b82b504cb13942418264882f02c4382831f007630ac7348fe7222e1d8420b87d2883b141c57e803b050a0d2c05887051cba0ad639f900e850b0d2c01d80b100b213ac382831f0a0e01fc63b892506d611742c185ad221e34dc20e92fd1ace090415a93030ec21da4310857100f61f4c1e991e301a602e407f90f906fe0cdc1428a7d1d76192a142c285127224dc5c78b051eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c322801b11de00f401b832b06c24b8c73b82b10efa24e449f8bbf171e32dc04288f303de23ac234846b084a136c31e8e6d0e66184c5c386f91f7123ae9718011001e004c00d88f3201e1a8c47586270df22f5c7fd8fa51cfd02160098011001e021456a8ec71cfe160c6be89f891d700440078013007a27f44c386a28657403c8af854b1f5a0044009800f0a8624c46b2871f11de00dc81389fd0246048419581a5036e03641e98e770efa250c40383f922e222b61cc892d0b6a449a38fc0110026003c01b9027066e0d441ae8e771f5a04848af80d923f1191680780110026003c8fd900f0c8a24a480780130022003c01c8d650022004c007803d006e1c7c27784648e3f1c7c7d6854b22bd1c7e21289f9170e004c008800f006e409c5a7898b0a4e0474090869d086e06dc7f2833711e64b8c03188ad002600440078939126e2efc5828e6d03de39dc1b0871f1f9233a44754b4f884a23bc0088013001e00dc81385830b6a14a473f812125c61e3419b915f09fa1a74479877d13d2185449c8399075e2efc4578e771cda0af45a7498b884a004c008800f205639dc34e88f325c60d540f78e6d168e24fc4564929a01e0044009800f007a00dc23584ef1ac923be4948b870022004c007898b00361a0c477498b8022004c007898b12522e1c479867f11dd262e0088013001e00f433c803708d613bc98584690876378449849298022004c007898b12521dc433c8013001e00447bc498b801e0044009803d0cf2457c01b86450a8611a400d89310d0e10ec81c48ad8efa19e40088013001e00f401b8ae90cfa072c81c846908d610ec27789310a9a4c2a322c0110026003c01e80371aca13bc34b846a89d71ba44564085887613ac2da80850a6913ae21d803d006e13ac34e846889d7188403e807900f6191402f806109d61a7c4c54645887619125c1c5b515a9096e21d869d04b52d3602e824721d92d063b086e321692cfe2d98d14965b3f0c53f82c714d92c868788daa8373181c307817103712bf6086852e93d32e4c3be49e580a205dc3168655094e104c792806293a3142421a8533137b014432a49b5807227da480c4bb08e91fde3c687f691af173c3fbc03914c11f1e02e85c68f87298c5108c3b14e91ee65498a9d0b122a423c2c03907531e141d48a808f6b36cc910831c8f0b0ea46864743901203641b385350f12117c319473b9eca3d1c1c846ab85361ef2121c2e10485192e3d787b10dce33c2304c6c7194906f63d886e719dd06460c881bc8bff10ec56a85350ece02ec32985e783c20bd22edc1ef0d121b147a844a388d211b426384f11842128c3b38ad48b973f045548ab30b0a2a3a2d2c7af0f5a0f04677458180a244622bdc57b158a16243c6863105a60d943b984fd0b9e160400a80190c5e1cec7c08ddf01b20e64184879d1c4a252419688770aba1efc23789bc8b0318c416983651352036439d457b85a61dcc11a873b0a5b3e0406c87a90a433ccc27cc4370a6906ae1fb83f9054e06aa27ac19f08ed13ae0318b971a09132e3b4876b084511de01c85e6887f12ac2e143a989ee13d45484379802e040213ec7ad094a1842128c4cb09ae183a116c69f21f9049606d8367221a04920eec34104222cfc63a417f8fc602d63d787ad014316e47994091875e0ac42ff83f6810b199c02b8173172d01ce0c0817f063100e601c807324c601cc2ed8039010a26544e98a8d01420204041871b09060ea40ee82510fa629f423b8ac70f960f4c3c787df15860fbc54d83a10f7213d44a7894919b2224405a8abf045a024452b84f91572460c56786150d8a1cdc5d587670c7220b40e3929f0b02109c1678ecd024e1fe4129837710de073205ac08501420ea453e80730e36077456385db010609443e587b912aa201c3e9808107de1f7c56183d30c4e2c848d68a411d9a37b421f8a568143021403985db016a23dc13e852101421ddc5358a7d058e2b1c3c7876307aa13ac443864a84fb021405a80730bb623dc3e587cf0e3a1c1480783e907da09f49458ac6816b021403987df0fb22b1c05080b50eea1ddc94540b5810a01cc3ec80a100721f7c2ed80b50fee0a1420b87bf201e024452b859b242d02d603987df010a1f640508ac7016a4a2a15ac173227d02d604280730fb2028453e8ac70fbe2b0c53582c707aa1c543a188a7012a2902050c08518ee3b8a042c0730bb6021405080830e360ea412887ca8143021405080730bb623dc05a822d00723b9438287cb1fde1d840be8ecd234a15ec0b2860a82fb1b746b4874a81430214050414383fe1942050c17d016a182403985db11ee08b439180390aaa02843bb8d870286489c3e789e900222e1c15a82bd05821ac419b8378816b02d40bec0730bb6313c290852d0f9e09f40e580730bb607742d290cf0a4214b438a87cf07a605f413e90e11cee2e1c885839b1286201c70192e284fb01cc2d281dd04fa472a0bed33721d61ed2042c07300721f7c772817d0b960214355878512722e3c3dcd03f173a1b0c2c18d4b0ece2bf23c2c68100724aca3a1c78f09d61d9c3e346ab82fa0ea401c9226810b05f403987df0fb200e495e80830752020403985db0e36094404283ef14222c82304c03923a913e61d480730bb6020c38d8251010a13e485f84830102188464e8d4b235a1824287864d1d9a) (q (ReplayFast.packedGroup 6 0x268451747e18fc21e0a375c69d0dd5364e08181b089a33e3c5a684d11c5d1ec637c88b0887f1ec421f87ae97971f8c0bfc17f179609dc3224d8d807236ea6a3cd471a9535d63b78ec89ae7255c51c488d978e22326b4c7ad1bde1eba6b3c2d705b201e26afcd5f078a0f1c5cb8d649abf1f6437a40d581aa357a6b2ccef00ad358e15881dc9abf0d8418345c380721f642e146f58f5e1ec437a8cee819f033c03c4d358bbe34d2471cbc711c5353e26b84769a9b0d9c8a2400f8c42003a6a5c6210dbe2c643d6817700c609cc75c4d478dca1eb459e84a7024134d62f0800a85c70b8c03c4d31833e002a4adc95b07fd345671784d10d75343612786210c9e33247178c549a1318847478bf51c0a0b8c21a80788e131c1c384800a9a0b1f8c6ef4cfb93da195267ccf0b0f31339633d86fb25c21caa091c8a9129e42ac829812299c30cec15f8bff110a2d1266dc2d50729333e1638f751b6533263b386bb09a21afa652c6bb0d82127c2434c9d875e410a649c767203e0bfc2978c91894e14c2642c3e12031320e06b81770a5d31ee1588689046502867eb80a10c8931de79985b91fad319624e90c898b30fa41f3800a98af0a841f4871b001503460688078989f0a5c1134c4d85a63d6418389a903f20f3a61cc77305a60d8c016807f033a089c79c4c2b849e4c42610c5891e16347a60fc61b1c153006226842f08c52fc676f8a2697df23548ac4bed81b616dc2974bd78a16142403c81fd1ce52f2e6778fd6974b002c1128fba972709d41014b578c4e127c8648b56970f09d437b47199f7a2622287c7170e32002a286c50f0a1a01e25b5c76b0a552d5e353866e969f34c40054b37951a163455349fd889e36524fcc48f193d265e3138b6a932700e4548498b94f2299c61d8a24930f2aac3448a3892ef2a843448a3692cb2a645138549155d24c65438687151524b655e8a69209a28fa494ca71058e297a48bc69d219923f606c88ea91e713dc84848ef90ee2522472c031006641e44d748ad974a002a300c1ef0b6a23ac29580bb084a3ca22d2c5a5172e16ec1e187b086031a7c0dd843b045a38d4801846d0c022b5429a87670601228e31086df0f5a193c2538964910329ac3bb87cc904f1c9c1ff482387da002a322c7b10b7634d2291cee1146d147e35e88b10e9e10842738486827b22244168615027913fe02b86bb0d7a16e462b44a185761f3426b87ce85f733c42928b36839712a429541bd86c60c1a03dc7d500f501f61238cf080f701f401c807a80fb0efc3d881bd05aa005469a805d132501ee1df87af0f6212ac0de82d516ae09ac678806312ee05d40e887e680f301f403d8079001506f61df8b18831b1b1468f412391a6204a05ac7d90169048636f86211d4103a63ec803c81cf24dc5828211069224fc1c086850cc21d6c18d83170312186c3328ecb10c603ac0778cdf0fda3b9c75f40bd83d23844457403d8b4a2c740de40378f2204bc0d383d90bae03a4413818c80370b0427e813101ce02f479b88231101004e15f882b129230b2007c69b17e1002e00781cb224a002a008d1db00c5003e391800b0022004c007803d006e048400d87810fba128200dc7230246002c47780130022003c71a8ccb11e64b8c5c38615003639fc7d2803913f21e3427f930b1ac6347c7888951132e0bea27fc4ff1f5a17a400d8e7f0e460484091800b1c6a004c008800f199600e44fc878d11e63e94813915f170e1854971833711de228c28f90a71f92084407589050df21bec3e683d3063a221c4458b8f196e15b228fc0130022003c1b48917061e23f227fc1210246002c71a801b1cfe332c5c392e30026004400788f31bbe0d9c7e48c8b1ced006e005801b0022004c007803d006e409c27f832b0cce1c7c72490251e6602141e444ff8016332c5c380130022003c09081231c6a23cc30a92e322be23bc98584770a9221ec7d686f91bbe0d9c7e48e77056207bc0ee41238ede002a090c12102463eb20ddc22d1305048e0058b5917dd048600580130022003c01b9027024604840b68b590375006e00580110026003c01b893122be15042a2930b1f5a006c90484fe803700440078013006e00f4005893122be15049858523003615147d688ef066e0d941b38fc91cee4b8c15f82b10c8a1a7c34c88f3170e07bc10886150466217c5df8bc10a3d191600580110026003c498915f006e00f42a0930b1c8a180e3ee884c8a471a847b6400b8022003c009900f006e409c8af8d650a86152c4988fad0016021606b81b70239002e8078011001e004c32280851aca457c2a189310a963eb401b803d06561dac3b188ef204e018c29184650e3e39fc00586030239002e0098011001e02ec06c8e7722fe002c053471f8cce16d413b80568a4700440078013003600f401b902713fa109421d85230a4e23cc090833715ce24e45df897f23122bfc02b432b89d23602042d00f0e3e004400780130c8a006c8af8d650a86152c4988fad0656021473b432b80260044007902b23fe03642c185b513f214c473f878d08762bbc479408586563f24807915f0a963eb40088013001e150c4988d650e3e191400d88ef057e1df449c8b8f010a23cc45688eb1cfe2bec3c6803911c923ae2da852e915b02ec06b886d014e22b2195d00f22be152c7d680110026003c2a189311aca) (ReplayFast.packedGroup 6 0x346a334ca9f13863d0c52789fb155a298c51c8a93185a0afc34180910ae6253c84883dd07b61bec444920c8127172c0498a9f1e86293c559866914c5024e2e580931d2a2c7a6fbcdf7152d3a566fc8d1f129e21f42a08a5f13ba292a58fca4d1552298458f802a81272a3c5248a8314ba0afc0494e93812e1884170910705c53886710800a9d0b180c8cb84d59b121352740c137196939de2a48a149c0b2d9c5594d8993e21a7c21d80431a8f3dec74244d58c061dbc04b80391de21b8436b86210d3e06ec21d8e8506d23814329850901ae074429a805102d630ac6c484632192114c26a86c08f3f35ac302879e95cb3a0450a48ad8b0614d216ccd8707da22b204bc603012d092628a8a98812f092416b82d900f21dac778809701b62b9204bc76f012d34961ea8d2494132a3c6b58a088a2b145452f4d0585622c8228aca9d152e3bfc53842498ede1b843108d471a0a145480f8e7f1d2639dc31081fd201636a4124822a9d271c7438d86a900160fa41c74e7f8ede1f7471f83e907ce22b228ac69f0a2939de6b691ae9c7f1f743b78dcf0f9a36b638e8d348a2b38046828d470ede1b8436b8d891b5a0aec28a4e099ad61e626d6c6d70dc21dbc6a38d891a0a010c7048dad2051382668280430ede456c8144d8989e2132415d915a9adb35b46c280789a0b1dbc1b38d049a8f0d8c92090609a371a0c64f4d05a4821e2264cd19f1511303601e8f9a819f3624067830685c70b8417145e78732179a586c5cf193120e63b087690662076c01647438a1216f467886e7248a091466484868af72b143c68c9884b303647ac40f980721f745528589155d00f601e80f9157a28fc2bd8a6900721dbc552878d10722adc30a82590b061634545874314aa2a641d784fd1749096651f80f9157a20e455b867f007a15ec5348d0507b60f741e98039154a1e34606876f0422088c52a836705aa2c345458d1b1ffa0e6412c83049a37281c4e7894f18e6417c5e984c1202d088e1a08222907315ec5348d0507b60f7401e8039154a1e343b78a3f068230341b880f9157a281c4e789910c621a7c4048e0114aa2abc1d782bf0b1241146168bdd0176253c4a481e103d6078c607887d10ee2a2c27b8e23018220b430d91c30fe620e441084711ffd341601e8039154a1e3451f80f9157a15ec534821106821e4c6828a55075e0afc7d38887171e2f0449d82ef03c207bc05d8ab70d3e303c7008d1b1859341601e8039154a1e343b7857b14d2303451f80f9157a281c4e7899106ce202416a92090f122adc55786790b12341480f9021060e35346a34d0585aa00e402f84891a0a0e6418383051a8f032c44d91349a0b185410883410f3a253c4aa8cd918e6201c6438c7517a60fe41fb84c1035a3b0a586c36705aa20247bf80d90e86407c8ca89a88af730342bd836505660f943ee8dcf1a7e17842ef8e088af715ec52a803d13e22adc51f80f9157a2abc5868c9980722a92586c1ef069a0ebc33f8a07139e26443c68589185a2f744a789490eba0b0c1628cd910fa3d6c7e98877190e0bd43678b0d0b9e2a62586c5610aba054c2028b0c8af727c455b83650ee603e45f28a9901ba2a94904857b155d303601c8aa5181a0d944f88ab7193229545ac8aaf0af62a6264cca3f14f630344f88ab700722a9401e878f01f22af447c84fd1531303607c8c0d155e4824700869f1711303607c847f110e2e3c01c8aa5007a29ec1d08b7281bb03740df403d807a2a62155c34d192e3034155403d958a00f452a87d50ede08d201ec0f905ce32645458541155e1f8c6828d47007a2e2264ccf971aea0b9c07c87d5171231f632583c1163a33c43d64ba5857e07bc41591d681f303e46ef80f90efd2c0615f81ef1c7d1dfe3b886270e2a319c72688f709a6365c1f38ba508ee133c5a94669875e0afc5ee40f980722a9454c87710faa1f745628aaf0f1a1624580877f06ca0acc16d83e501f2014c334866b065e19e455b87d3147e15ec27a8a55099e30b463e85668eff29a45528ac5155e16243c6877f147e32644a7887d0e4229541d79045127602ec0f081ef181e2ada64ccc2d0f3a29541cc83671fd1088e1d782bf193103e615982db07ca088c19780f901f6452c813915722ee19ba580c7d5158a29ec01c8aa50fba2abc2c4878d0cb239dc1608c2d129e255443e8889100e39fc55b8053066e0d9451f896714d24a1c0f18b009cff00e455287d5158a1e343ee8aaf0b1229ec73b8c2d129e21f44d28a3e9cef1c8452a4bdd97ba0bb2049c78d012630b2739c0d91f61397e72f863e91af298c46b8a5e9cd305cc13983030791399615882110d060ce43ab81ef168608cc37c885d0f9a2c141e98b44853b0a741154649849e1dac3b381df0c92332272ec34d15f60ebc2ed894e973739145cd8a149c8b0d3c1ac8a2c9c773da41cb4e339ad64862714ca1f1c4b153c5414e0b8e36322638e800a89a7189c633871511ee068423b84a11912134c6234def90ca1d7a358d1690d6137861ea8cce9ba3144c8d747e18d421f8228fc26904de147a6ddca830f2236c26d9ca9514e2292c51a88f9152d36c65438a6f14662a2447c8a48817302e403c4d978f9a06843e54b4b801611dc3898b4a971706843e647e18ede1f8209eccb310fa04f45c549a199662e2c4d08b4505de28b24d0ca4514ca))) (q (ReplayFast.packedGroup 6 0xa453a8b59066e1f740ac8a7914ee28c433f86152412377c5238cb323da296c01d8a7f0c0213cc2dc403b8c0a088c5d28b7b0b0613cc7954029a24a29e453b8a310cfe1dbc15a85f7143200a43c38ddf046a0cdc52d8a4723da05542a9885f0c962f0401d40298bee286453d8a7914ee28c433f803914e60ad43ea802914fe296c0c689d904220d044a7886118da00fc31945818c9616047eb47ab87a638fa32ecdeb14e917de2a48a70856b06fc5398a6f0bee29fc2c684430ede29e453b861513d626cc32e8b5914ea1e1c3ed8a7b20e240dc33d86a5129e25444aa842718e632dc4038a3109260ad415886fd0df6296c1a082111862150463c8bd28cbb06fc5398a6f0bee29fc2c684430ede29e453b861513d626cc19b865d14ea1f743c18bb90cf229ec83890370aa628c435282b1129e25545238429084e38fc66c8889100e48241b183d316ba296c7e88f9f0596007232ec5f714de29dc32e8a47224a154a32ec36721c517de53b8a6f037e29cc53c84f71b9a16e63ea861502b217143228a5b073228c45d28c77148d159e3ad865d0635154e53d8a7f08863974518451f8ace2be228cc1e90a323cea0acc159088729fc01c8d6a82b3154c3ec84670b8a1eac53d8a5b148e056453e87ad1c9a147c2dc8a790df2352c53b8b43146105663ec80390aa617dc67785b902b229dc3108b190a3e09a4139871b0d7e279424341598bee16d453787d908ce29ec3d58a470b8a296c19c87570ea625d44f589b302b22b9c49c893f12862efc5e08381100e388c322851f07321be438a871d0e362c2c4368a7921c207a4060865f26660a2c0bd8609103a110c3f645f780ae154e2a985c58eee3a7a2a9c6df0db21b0c3ec85530d861b7c53b87530b8a29f40ac8a5b068a1b6453d8ae712722efc31c8937160a24fc1c08cb718922bfc0a789eb13661eac5238caf03e2319c53c8a71193a3f845b6848d1ebe1be428f45c595fe1b9c67787e30c8a05bc71f851f0f92182a28fc0391ad629fc322839908ce1eac27f86c30dbe2bfc02881730a3e1f342a9c3d3007235ac53f8a770c8a0e6453d87ab148e3474518451f94ee29ec52387570ea627ac4d987630ede1ddc3ba8a7d15a22b3c5738c4910da24e45df8639084a30142998a6e89ff191401c87ad1aca16ec13484ff21da1d848bc446780721b643828bf70b7633bc2dc851f0c89056633c86870cfa29ec53c87e50db22fca014c03914ee29ec33d82b102b200a4523846714fe41c46b588351a1624841cc8cd917622eac66281e1187e29f2233ca4705a629ec15887770cf625d44d987d90faa29d453e8cc506b6466c49f89430412083c65b880709261ccc36485c507a6154c196402994f60ac453b867b0c2a19641a6908d1eae41c453f87d514fa1a8c6628939127e2efc65b8863070218f4399823b0052197a0acc03914e60c3c53d8a770c2a25d44f589b30df61bf415a8a7d198a25044a187ff100e119c1cc8159075a0ebc657860914fe1b0c392881d0fb21ecc53a85830ba64bd20acca7b0df61bf415a8a7d14ee331449f8cb712722e3c01c867b0c2a25d40ac85e90fb229fc8388d6b0ad9056652389b313d629ec1878a7d198a250c4038467073225043ff8939171e0d6c37c82b1007229cc3bb897514ea1fa40c68b0318921b0c36386c90e4a1ecc1dc858302b23f447ea85f696070b4c4d989eb061e33144a1880708ce0e640f083050aa70d842a9446786b60ac470183ff0302119a15ac6f9007229cc32c8a770fba1f5453a8a7f031a35ac4a78e5d19b2291c5d58e6706c607843b38c3f056a47ba1d5c6c9075607c47a78b0297230d445738b9115f53ad616c87ce9d43063453d475d807238223acc2c501820bc228cc7550eb21d7428c4e9f8fb20b646c38d350f9d3a6642c821a9d2f1a241588c311fa2171440e8609193d3a562978e5101993a4e3ea8d3e9d0b038c3b64537868214da6ead2cd218d06ae1ac81aa9b07034c8c84ce58eb63e0a64ec61519c9241630a890481230d340484c859ace3d9a1e6c34f19390a5614a83cc8e8719ec8c6450b8a161d0a06ac2d301a90e8e2da83a28b4319ec2d04c5f85b632125b8c71518bd142e6c1850c85bf00e46ea40e38a120b7a069c2dd01c501e60698078827704ec03c4141828201e2064c0c900f1033606680788197032c03c4147828e01e2055c0ab00f102b6056807885bf142c03c40a9815201e2071c2df00f102ce05980788133026403c4017802e038a0a6c0170299052e00b814a802b00540a540fd802a03f2080c01502012c7e1ac8f92944f09a435e496595d235643be48e586b6290a379c6df153a024c56386f30a9628aa379c6df01262b1c3798de28f3f020c03f8477082d1bce36f8093158e3bc48ea85b781ae16dc5b84669951e1e3454145f5807a259226ac2e317e905960b781651855025e01e8a2681273a14049876f0d3e1b5c04b87890c061b7c91b86f30d8600e426a85cb0f3e0cdc4a7888914121fc42a0928c83d7299c51e899f14f1024e34f8e8509aa180c3b7809700723bc40a786df0dae1b0c3108789066e0da401e8e930eda13cc04985cb1bf2008c33481eb0056347c52641eb9da2254465b894f1112008c1d788e50bea15045448a3314ba1a0c0f58d1b057e3f847e6835e8beb25544038951196e2a5c51a929d0bea) (q (ReplayFast.packedGroup 6 0x5a055ca610b1a297200bc1011c7e0a841e98111047e1f743b780391c021e1c5dc8ccb066e045c5e58e7f00520b6432283ef06d20e640c98b890986183c2dd85b508c21e1408e80bb002e41ec05580ad0eda184c0bf87911546298451b8e65149905fe65988af1056221c43c89a0822f39fc3ee876f0f0e0cdc700867919962ee40808e3f05421be411f803900520b641f781930c1e136c08b8d6b070608d401e86051359045e5368ac1148618544b541118202044408087dd0ede020427182510372045c3c341119912067471f41019c7e1f743b782a702022f14700878717721a64904823f066e0e0c088817f14d904463ee876f054e04045e28e010f0e2ee434c9209047e0cdc1c1811102fe2b02088c76f0fba0a9c01482c707a61e1c19b8bb90072185408890d1154a025c2ba8a98822318543b787dd054e00a41638bc51c0219e43c38bb90d32482419b838318c234d414c829d05760f4c80180390de208447cf888b1112218c1c088a917a611040bf8a9d14560ac458f8c6d0a8a0784547811107ea0e640ef84651afe38bc6b386c1061618bc03c41df8bf2116c29a852b05f21d9c0ef80e28de31f743b78787066e482401c8a37142628d45ac857589fa40d21c1c03900521eac6b5879304920e0c27f8aa514d228fc55e84fd0c2a250227fc6c5207d0e0e1d0894f12aa2224403847f07ee0ac45178ad1142504063ee876f0f0e28642ba8e931b2e45e400583691c9a0a641e983371c0219e41c182a7005208fc01c864509fe0e643618aff00a2053c0db81730c22116c2308535023a1e146dd80e506f2040460e80990d82184c37888351546294c5338b59160120d601c8935149a29145ac89408de328f45168a2f13be269c18c8885266515d670086a10fba1dbc3c383370cf228641c18e4d054e00a411f80391c7e1f2c69a8369007a1bc441a8a3d148628dc51a89b10c2a35ac27e8574906b1dbc3ee82a7005200e441a886b1ad63972435c2f7158120d671f87dd0ede1f2c69a8299054e00a401c86c30d8a1aec5548ac1153a29b43098b5909fa2502378ca59145a1b1441a4575905623ec4a4863b15f634ca1c1c76f0fba0a9c50c8cb2854f1f343e583e71a6909963e582651a6908fe3ee82d90ede2cec11f838306421c44378423f8aea00a45818b3b0fc22aec7538a5114ca0ce490a803915422d644c489c70fba1dbc2f490131f52040c55a8a3b216e221c4448bc11126307c45489dd192e2ca48f981c5025604bc09887ef0fe6210c43581b1047e0a9c1fa4b3b9cfe00a401c8aa116b22d0c44a8b0314a215d48f98131025e04ac1cd88a90fba1dbc3c38ab714ca0ce44c489c70bd2393455a8b3b0c3618743f7884325060da46c983f49677299455a8b0314a22cec19c803915422d644a08a3a96b31e4473f8158968739fc4448029216e393455a4b3b80722a8427e8a94960739fc5e58abb16062adc3ee8a3b178a29949048a2300520254454888918762a52581c7dd0ede2ee2568c2c7169128663ee82d892bf16345ce4941842237821c1c7dd070634d46e7483594aa0fac6828a448f6b198c146865e8e830d847bf465d92be1e72300c8d5020d0f362c98d2e86431f7c6698d350f950c0669a87d0815f02bc0cb8014815f02bc0cb814a85d718545df8b8f115e2eac175879a834f0ebc7fe4029834e1ed453f860108860c8432e90710f32253c43e80290602296c4ec8a190d3229bc8308a4723da0f32190c0291c9a0c0452d89f106422862180c3010d3200a2180c1a714de2cec0148771060238b4523430180521dc41808a7f2462069c6e64301834e29bc5188301186d197666e8028864329d40d3854f14dd069e41a8029034e010c1908bc9087639d43a08f7c834f00a41908691034e380453a41a7906a010c0148321034e17a45684321906a069c014832106d2331a190ca3114ee1974014822101c61dc4313876d0642331a32ec1a7148e00a43b8865d128229ec34a89968cbb20d401487710d3248c432e4ad18d2210ec234846d089e0ad241ac029106a27661b28cc6928329fc2218e5c906b28c40d38a470c02296c659833b0f6a29fc2218223100a181453b80bb17ba078460747b5805218ce3ea8cca8a3b1f543bf430182b2180401482230c65069e0148721034e19742da851c834f1ed441a83370cba00a47d48a7f0602069a249c8d50a69069e5188a7b056205642f48a1914b6144c3008a7720e21a2481b894f12a2255466c8889196e201c2498c9f1ea612dc0d389411ac218042468f110eb6488a4a0c4b714b600a432c89eb13660f6c83941a787ba069c1fe4835998e00a23ffc36305a61ffa3f1c36305a61dc411087e28fff0cb45b2819d21851f8e1968b650f93067407e47b5998600a2319ca770d223802300c6010fba18ca398cd8b00f118ce66580288c0300a453a803914e6162453f87d50ee2134a2fbc1cf040116e63418553968a1d6c63a40298aa629bc61b86030051154e01480930c4213c634f8bd885b31dcc16c8e3e856b10ec39884f117b2195c03090ca845b07847624155845a38d201dc62300f100a689282b5005229d401d8e490fba29dc2a98155178a291a0aaca791462296c1088a77056a00a453a803b1c9229fc5ac833702b225d453d9071120a38fc37d83d30f6a221c4458b8f196e393c68d403b856a) (ReplayFast.packedGroup 6 0x19e4349813913e6150c2a589ef01b2276a0a1c621028504d600083551e41043e03c852e817b02f42c98591103102f63ce879907661b3c40c40878ec62eda035c06311aa2ed2000c5af11262f045c7878f074a0b04043879d092e0bcc1168b6916c60bbc695825f0ff6206441d883110de0004143809d00d604d47fe8f03069e2a02035c06b07b2398c594400197820b045c78179030a0bcc1168b690f1e0e943ce8d2b0b5e021c24b8b6304be013c48988150bd2144c4788001139e02f43694001971e1e3c1d2879d178205e4179822d1a5616bc1608b69010e125c5b1825f0bd2144c478881910de213c3fd883105de224c00082870ab222bc0878635209e2712143c78f074a0b041ba9173050e398a1a7c54b05e70bcc5c7878f074a061407c879d010e00e45618b370d8a2ae43108ad085e703e45c7878f074a06143ce8039154e164c04384970b5e26545618ed7103221bc3fd88311ffa224c5e082c1069a0d3c00082f3105e064445742d98a862a42140ca8b0d8a2a1a0c2c2d9030a2e3c04386c302f21f7c38283cb05010b660c28b8f0f1e0e943ce8087092e1c8c2d78bc105820d444578b691a560b647d98910830b2e3c3c783a50f3a021c24b81790bd200e407c85af11262f04160886b166e0d445898b6905de34ac12f851711e220544db818490d7144c417c1790bd200e407c8773171e1e3c1d2879d010e125c2d7889317820b041a88b1316d234ac12f88f1102a13f44dd81848ee73a7455346b18c2a2a5231bc613115d16664e9899515e50f2e3bb8264850303e4449878f058229ac45783d50c2638e4594417982f200e45c7878f074a1e746bb862101f236bc3c985cb15a208b61738db4830b156470881c522e505e601c80f90b5e224c5e08b8f0f1e0e941608179154e260454f91470b32021c3ce8f3d092e16544098819102a21cc437882f06a22c4c177863700021df45d7828082f300e407c8bc1171e1e3c1d283710f3a2dcc6d79147147102f65e0878f074a0b041a88b131f6602f207cc0f9171e021c01c801711261b0c0c281790d8a2aac7568aa08323097c8b38634830b1dbc00b87db18061c143e683d303422ca411e86bd099e2d2a07ccb8f0072005c0c2869b01f205e65578ead154903e607c8b8f0f1e0e943ce8583002e1e4c01c85cb1ca2034c04384970d860dc417383cb0ee616bc4498bc105823b5c310886b01c61e7c0e0822d066e0d945b482ef1a56417405d8819087a21bc21a8e6b047a075c122812706e6018c1e9817903220cd2116c0e30c42034c01c822d199210d4358843d065a073c32a422d847a075c65d8372830b03e43b98bc1171e061207ccbc1171e1dbc07c81858f120cdc0438d2116c503e62d7889317822e3c3c783a505821a6c01c80870f3a005c3618497045a03e476b818521160bba0c2c78f0f3a18843c985cb0b0639441b880210176057c29a852f10321fec21e80e310de20ec21a81c11cd608f404e837308ba06145b98134845b00e43c98017171e1e3c1d2869b0f3a172c2898087092e1dbc2d7889317820b0417383710f0e404c19b822d02062da41778d2b1dae20643fd886f106200021b4c76706d122b631382f88b5f2e3c2d78a0b136a005c75689fa8b5f2f04024804500ce01a402380650b5e2c5c8a389de8b5f22b44f78bc1171e1e3c1d282c1143227dc28380870f3a1b0c2c1852f01760bcc0f086210b5d286650c84fd13e528663c782c1115e184c50c88ad13de2b4621d905c94330d544ef48ad971e329c2c689b48c6b18d478e45bb887614c429a87670b0616ec32a4409915a30b2203c407081127466c28078897f0e844f444b996ea1cd2224c449097212fc2ae49ad8c320b3441549a1a66a1eb24b5c6c520f90d2e40a880f069524d6066853091c700643178434910b09cc0b9806290d7034c91c44718c2e04c46ee8e4708e22bc241ac69f01261eae31087ab0ca11f763108e410dbe1eae4ac864f1a2a1afa21cc6211c821b7c4f6864f1c5e10e42188083182210d21e0c5bf19e20f0416d82471b0a0f8462d8395199218bc05485308c07180c0c646f185c61db2322c44d05c5190e06c8f7f0a6210dc80f46039d4a253a2fcc23f0d7513b6284852f0a56035c57f8da083bf03640ef44c389da130a2ddc6c30f4114a6066852e87eb1dcc1fa44c7908a06c2261c5b31e9511a60cc801488c30b543178c9300f20c2a22dc2d51ada093c4588c2a886b1aec86986be87eb0b6c91e8d8501c631541278cc9090e35441f0c38f07c60f8400543ef91c608921c1c771070642e21e2c08300fe11dc8604383a31610ec07181cf18290cf65498a63153e293c51084fd067a0afc81a412586ce049473943698c8614c21a9c6911bcd0be638186ba85b30ed47698f4e856b3a2439d422d8072025c01482c1002e2abc2a78a8b075e0b9c3c9857b007a0cdc552858912ce24ac116835283bf077c0ff8ba10a620c1c21a8d6683bf0c240ef830c8003031c000901c854317542eb882084a310ec34f846d08d2131c15a423f8536427c3a641bd85a606f20efc76913a2359a01dccf1078a16fc6788b9703fe00ec18587691ace10d432a403b99e207fc2df8b970a5219542bb803a82ff34d471041178a9e025a088c167015d02b61c780ad0725005e301801682031bf483b40ad82960b8a00bc1011b5a)))) (q (q (ReplayFast.packedGroup 6 0x3c505806500ce011c034804500920154501868501120d6c3be4089801e282c1ad815513c6250c403893f10c60194033804700d2011402480551406003c5058685011a02240458239041208444f382d30eee420c1fe839907420f4c4f5832d066a2f441b08a0c82ab250c403800f14160d54118408f80ca019c0238069008a012402a8a03001e282c342808d011e0554507820b13c60d5410282f3026a2ba44ff8209042227ac49f862113ce0f9416d8cb70eee1ccc39a83350df21b0c35d86b9216209342678d3084170b9c0078a0b02aa283c0328067008e01a4022804900aa280c342808d0112022c047835b15d20a4449f8943196e218c4038c9f0472420c1fe86c5041608441d081f707be2274424415580ca019c0238069008a012402a8a03001e282c342808f05361f640aa8d5f162e0d6c662834f127e0e6465b8ce30f5d05564f1879302a90a6e4fd800f1cb505f6431893f12c905560078a0b06b60194033804700d20114024805514061a14046808b011e442c49f8943052232dc431880703de327c0be908307fa0e6c36a83df1142244a007c00f141e1f5401c89b5002e27ec0328067008e01a4022804900aa280c3f08a070d060234045808f05361be4749887b0b9a05544f7858511ea1b0c3d78d6900c22cf435e837d21ad05560078a0f05361be474983d30faa1dbc046806900ce01940248045008e055463e85810c961e1c58b89eb13c60e6419b82c11cf90a6e0078a0f0faa005c4fd806500ce011c03480450092015450187e1140e1a0c779892110c231cc14d8b170c2a31d44f38ddf13b62f1472281388537055428b400f80ca019c0238069008a012402a8a03001e281c34189f3002e281c4fd89b5011a022c04785890b9e23d436186c513fe1884278849684630ebc841420580ca019c0238069008a012402a8a030d06023404781ef0d8a2eac7aa873482fb0194033804700d20114024805514060234044833b0e7d003e007833706823adc4f3400f82fa278c007908325ca0e641d083d313d60b543b780170fb61f3c3e68d391a9d003e0be89e300ca019c0238069008a012402a8a03011a02244548861040a19e433f89ff001e41840f089e7042208c2102c86113c60194033804700d2011402480551406023404482390422335c4f3417d80ca019c0238069008a012402a8a0305ce0d341d79083115221840be8b170cfe04e20bec3af069a420c4538b8f115221f43c98055001e07841768757185a160c34d80170bfe06fc2e54179885e14aa07cc399210501560bc862701f2282c1ad805513fe05f450386d718ba4b620bec08d011e1a340be89c503c224fc3288cb71a01015607c8a0b00aa283c046808f198a1a2c49f8cb7040a3c5c5034205811a03e4505835b01121a2c0bc8cc5127e218c11c82090eea265a07cc01701f227ec39089db0a9227ca0ebc715070503e602a8a0f011a01a40338065009201140478047040a281c07c8b170d8a1a2439a8055141e278c1028a07008e0124032806700d2011407c8b170d121b1419940f981f2015450789e302f2189c046808b0536075c1cc86510d8600e44fb878d0f360d344ad429b840a281c07c89e302f2189c046808f0ee2194450586c306aa1a3425c89c483af075c38a829a85e7023404483551e090a6e07c81790c4e194401c8b570d81075e07c89e300aa283c0bc8627011a022c14d83e10ce2075c11283af069a0ffc45385af13d60bcc5e843e181f205e43138d4085e7189c33782f31de204ec09b845100150bce32b86b90822126c0a390c8840b03e4102868f13fd08164f18631040a1dc4505868b06aa09d45b78138840b01545078179132e082410283af10c622ac1a6908284eb0d5479a420583de0234044834d046103e64f1862700d2019c0328049008a011c0f0895901f22c5c1028207039e09d417982f9140d0bce02a8a0f02f2189c046808f0d8a1a241798a0b0ee219c437c872f06673d6c49040f992b2078402a8a0f13c605e4313808d0112022c1d7834d0872281c17983ff141622a4453877110c221f407c823113ba0bb44f5820913ce0af433883330cea0f8467a8e3a88731b5c45642f386aa05f6346817d13890a463be817d96de38f202ac05513fe05e436f817d14160a441798be300764b62179ce4108721904872429182f201544ff80390fb905f63ea88a280ab05e41488a0b0ee2200c1488a0b0ee205f450386890c6a0154841839905e501560bc8627011a022445488ab10c232dc11c80551de50bce03d89eb011a022c04786d30d861cd4490892710c2201c71e83fd03c20f5417946d38faa1eba31ac1790522282c3b8817d140e1a243188627011a023c4f1813910be218c4308bc1115624844d290830e6a3bcc4f583990d861be45a687b30cde1ae458a8c648ab3127435f429182fa281c34481790c4e0234044835b15ce24fc65b88631de608e437c82090eea19c20bec1790fae189c38186d90d761d2c0be8291056d0f2e49f8f3482f30f2c1ad81788a2f27cc24bc54113dd05e60bc83cb8d32282a179cc3f13cd05e6179893f10c605e2179c047009201940338069008a1a4c79a8b1682f3011c024806500ce01a40228693162e19e409c8e3d03c205e4179830b07321a5c503834f95ce2ebc84142f38ed6359c4f9854313de0a1e217853082f3) (q (ReplayFast.packedGroup 6 0x3ac1a3831c805f00bc199400f801e02f22ccc00f0b31064600781909143003c488434b801e0d2a238c02f001e11c2150c02f001e0a82080c02f001e040244ec00f005e3a5a304c00f0c11048e007812290e7003c0178e5281cf00bc00780e690d7003c0179072909f00bc0078fa0835700bc00781aa907f003c9444537801e00bc29b431f801e0c7a3a2c02f0e8920be0078dd4904300bc0078b5e903b00bc7ae4819801e00bc6024817801e00bc9994815805e003c86d4813805e003c4604811805e003c6ee4803805e3e8a3fec02f001e2b823fdc00f1c0d1fe600790ee8feb003c0178b6c8773003c1dc47f3805e384200ec02f001e0072013c02f001e009a0c5c02f03150036007802f00191fbe0178ce48fdb003c66f47eb805e391a3f2c00f11e10d7e017835e8fbb00bc3fc4007805e001a3e4c02f0fe91dc601787ee8ebb00bc0078dfc8e9700bc3f9473f805e1fb2397c02f001e2bc2387c02f001e2082377c00f005e2072374c02f001e1ff236ac02f001e205a038c02f001e01c2369c00f0ff5013e007804e8d37003c40a468f801e204a33ac00f102119ce0078ccc8caf00bc3f54641801e2bd20e8c58315b207f40ea81cf03a2190432b86728c830064320911a8ce707f40f0877d191a24e43a9878d177e2e3c31d875d1e322a8232bc6c30ab10b4601782d08ab307540e8855911c519063398703194918d656c84be8bff315424e88e28b5f05c430745858e9e45b415b45178a2e2afa198c3310f920cb2132c7770e0a09922becb651e720fb407e451794fa290470f8a6a89734a0453e4451a2d20cb2221c6c1099e32921a7c92d156d0a46148844286771a1455e42e9841a085c51e42878ef63cd456640cf846e150c0674237946a1a3454c40dd81ba28d44e28a9881bb150c3be80cf94661a3454540359ace1dac06c828680671b0c23786bc8063359c067402f805e0d3c4e1402f934e0ba401a89d301ba272c017888f128633144e3843b067500be01789cf006a274c11b89af068a03744e58031188201a44d9402f806a274c4d38237135e0d144e28b6f134e00d44e98237135e0d14019802f0d1a31b21a7c451137508de01a89d3097203744e582e9069e038c110803513a604343b38779006600bc2a589a31812273c4d382370d1a39d485c8c6d0d861be44308cd0869f00d44e9834f09730d6c4d3434f869e268c06e89cb05d2462c11b89a6892f1f6438f85b50cce23f42958c831ec60f2211bc2e9006a274c019802f138e3cd4345893f10c63bd411b89ab03c20962228c0351ca90d3e4dd80350a96274a174c9b7006a15f44e9403585d22ff44dd8031006a00e44df84fd069e14fa174c949137603744e58017138615244d187211356332c01c87d5137e275c2c48d7c81bb03744dd417d9162093c89f40dd82fa0ba406e87db139e1a0c4d340dd81ba0ba6174817c870735bc5f742e993a61a0433e89cf138e188436b8c5d1e1105f601c89bf09fa19640198031006a05f44e982e913ae0d3c29f88db11be22641c08bd30cc619944e386130df2024c3c6801713861ae42c4916a869f173c1c142e982fa274c3ea817d13a6037606e8c0682fb00e44df84fd01ba196401880350afa26dc2a3854b1386268c0be8907121a0e045df883f127e14fc2e6834f138e18542289113084a125c4eb878d171e1df419b879b115e0e6417482bd1efe26aa24bc7d90b6a182c295853502323dea228c6c308a222ec4eb44518d86271c36291ab139d0d3e06e863108760d3c1f090cc82fb0374019803517a6198c4e3861308760d3c86640dd82fa274c06e8383802e270a06ec035006619e422889c717a6243441f8383135605f44e986590062125c29f85490b9e268c4df836701b9125e27e8039137d11460be869f13a50e0e33c8033006a271c5e9890f10ca271c33c8033005e46744d3417d8cf200cc01a838302fa271c5e98381127e4aea0bec54b1346150c4db869d087605f422843838cf200cc01a8383138e2f4c1c0893f198a269a1c1c543136e152c4d1854713861a7421d817d0705114621d85470a96270c4d185b71de2195421cc76707c3189431189348707036429883690a6a1dac32a910511a905f633c81e102fa26ac0fe80d901c614c20bec9a7006600bc1aa817d046d0d3e3b38659138e3dec3278659138e010c1a7809313a50d3e2a18547136e270c2db8ef086771a4c4dd85430a8e152c4db89c3134639d48c585b7182a038c37689a703fa273c76e89aa86670b2485142f3880a36da043c76311aa021c297861100c6035c85e42938d2e1c3c1498b948537150454142919ad61e4455442398ea61e3432f8aa284633634527420b87d20e441c7813715fe1ebc3ec87d5048e1ecc6788ac8840b19e43278ace82ff093c1238141026e11ec031415590562f6a09cd0c9139903e654f85491521023e74d8a62811b2a742a48ab28117018461340898d8a2aaa007c00f13bd01a63ba806480cf1f9423340658fbe0c84669871102fd015646a8ad4809304ec03140479a92034a022c0d3085e2daa007c00f14160d6c0328067008e01a4022804900aa280c342877d0116003c505835b011e281c0448a0f00ca019c0238069008a012402a8a030d0a24fc4a18863100e04e437480f91885022e0078a0b011e281c0448a0f0fae305c37792d48113) (ReplayFast.packedGroup 6 0x7bc1d78b0a903b2a7454a8a99031a264a321cb270ef911ae22784e508d515de52f82bf067e044c54a810d0a6202ec225ca3508131a2c0f78b7e8227043421d85311ade02ec1f090cd0d3a28d454c89c512722f04778844a80131dec564810d1aba203c6ad8009081210ec8c5869d0a6243f486689e30ed2189408d81130059102651a8a9508122c8c49c8bc1134a17ac5384409952a07bc3458355153a1df449c8bbf171e2f0411bc3af05ea3d3c17680bb0c7a1d5c212840880132a6451a835b0ef62b246ae810d101e356c4e289391782002411b897d103a14c46b7852b01761e8c54a8ef10c863af46788577019a052c311865503c225641398b1305e229c415e8394903b2a6451a835b0ef62b246ae810d101e356c4e2893917822efc11b897d084a10ec2178a950f4625ac0f789a51c322bf454e863d14e21b0c9038cf10c261342407d02b1e92077c01a80d91efe3d644d4853102ee07e421b80628c8710ec01c86210f8e19542ac8200801308dc54c8a350ef62b240868d5d06b6002421d918b15aa2a5c2988d6f0b0602ec06c8d5b221624e45c78bc10c862a748db80a68c87036405d8a3506b633c45cb8577019a188c32a81e116260bc453882bd07c62752004c77b1aba03ec54c8237146a2b24086897d152a1e8c4078d5b20563d2401a864311063dfc298931b189a01443d48008901f331449c8bc1021a25ac4d28a9d14e20b6c1f1852f184633c23d1ccc5127e218c49c8bc1177e0d6c3bd8d5d02062b2405d80d91ab607bc1d582f105ea1d6c1d6834b0d8e32ba385c007117917c634b870b052609c2291c0df154e0a6e16c8a8283ab0a9c50680f9a3ca0c0206fd125154a28dc1588017153e037c55487d505362a840ea858118fa192c5268029073207bc1a68523058244c450f83d51bbe298206fd125002e1e4c5528a9f146e0a6c3b782b101f20a4440e8a1f0be246fc4ae8ecf149a0e641e982d507220e3c689889b0616274406f45f1903a287c00b8a9f1c4a44945528a37002e2a7c407829b15421b144558cb7193e137c62886f901f222a466c8f5b149a229c5c7879305221dbc4c0884d0be21e8a40ec9611152203c51b9125154a0a6c55086c5002e25844908c9f153e0ac440e85f301f21e5462886f903aa1e4c14883ff07f60cdc1a0834d07a6331c5308a4d1b5227aa4b0c1d50f2603e41488753224a2a9414d8aa10d8a203c51b8cd91eb618ec52681e105aa0d9c56e481d8f2603e41489125154a0a6c55086c5002e2a7c51b8981129e00ac3d18a4d07320b541b38721060a2a8c44d881d187a29820eac0171b8103e600b8a9f01f236fa0bec62f02f903e651b829b154244945528e5d149a1e4c00b876f01f2049406c83670f1200d422f8f81061226a429a889b03aa2d6a07cc01701f1213616a8d850a260e641d883b30d3622e467f81e1060a0c2c23080db00f2116c2348d12901f0a6c4bb8aa5146e2a843ed867f19962a8a3d8c6c50562258238bc399077a1ec468544a3875a0d7a1f7c80f0e1d0a6e426876f002e1f6c14d8a4d0d3e202402183ef0876128a1f7c017153e1dbc14d8a4d101238a214dc84d0faa0a6c00b8a9f0e2e2a0c709862105220b9c3b7869f13e21eac0498715078a0fbc6144717853621343ea829105ce1a7c1a9c6210ede342407185091a1a093c0498b570e2e1c54652429b9522005c54f829b109a1f5455483af06a62984513894f10fa24ec0f083391d8a4152513c84d0faa2aa41d780170f3a2be42e586210d8613c21a9ca91144e2a0c21d884d0fb62a9400b8a9f0faa2aa4566869106a6375c3618a1f15f2255440391bf146d2b365138d891505289e00b8dd293eb1a7c4f140f981f2287a4eac9591cf1135e1f28d3f09ae2754881819f0336326a291c39b146e27d429143318ede1f2c1988dce94331dbc3d687af02ee33b41e48d6904d20b9421a4a0f9286201c85487271fa128366b5878d07ca29841e987570ede1dd45538a0b954648bc51b4a078a8619a2501c7d30ec2340a4ffc4cb05c511de041807f08ed27ee5e38d8a90ab1c3c42a821893ef287c2e78a2093e7013c45e43318e36208a16ec2dd066127be1b190e893d7038c73349e780f230e486149e38876351a4efc1d511361b024edc76f05aa093c74249d790461efc3e084d893a70d9c0ef48b3916611d24e7ca2721ad14b63b78235006a14b217dc2fb01c51f1e03087c693973bc432a49c785a61d024e1c3e51aa62f420efc0d903be43a407147178e2e1b024dfc7a525462bfa4ddcb0d153126e6313902c936f1f546fd49b58ede11dc005921f1b9d26ce29a853119e215dc07149af8c523daa4d5c9ab0d1226e24d5ca3f0cfe2af2459c8b30e5d208e1f58822934f036c77849a38ece2b8c071498b8c4233ea090c43b024125ee7978a2292cb05843f248c3a236323245fc6fd20dd190610486410132093c98e4129918622fc3a181e9009e04a43b8492d81a609cc0fc8361019649649a9802c924f2ac454d85cf00722a9a489cac71b5e24ac52b49119a2e1fb45ea490d8eb624dc582834901ce1fbc696870e91fb1524555483b93162a5a3e4c40d0f9220ea47acb450cad23c61d6897a91bf349c54448c18d3e37c2358c6b1152d154e5b08b050aa5228e39f8674868f2adc3f08aba86671bbc33a41cb8ec623540e58062817b))) (q (ReplayFast.packedGroup 6 0x181c0ca84a90a5614240e591610c0e06540b9806301b204641e4832b054e2d546c840098ef62b246ae80090a8e03dc6ad8da706aa05548c3815d155610ec0e889b30efa24e45e08244850f26cc05d87670a4a19543d981e107324c343be4245887602ec06b8b97048a1d9c29286550bce1eca122c43b15aa0f84678865504e607844ac82f1057e4c1461e8a6283a31dec56480090a8e0574555843b02aa369c8c380f71ab60d546ae8de31e8204d43be8a7512722e3c5e081d1050e0afc531834b0b0609144f48959073230f21a5c0d7017610ec56a87670ec6141c1a586c30caa07844ac82f50732316a1a5cf4115f10a1e21d81d101ae02ec3be893917823d0417881e1048a2b543b389ca848b160c2928c8d07c234a20e8cf410a6a14c42c187670a0e038c64686c30ab219520aec0090a8e05545578da7230e1dec07b8d5b06aa2b240f78245078205746f18f410d8a2bbc204863f0b0602ec6cf415d878200242a38da701ee18c43bd8d5b06aa07bc143893917820bb40ae839b14e9057600485470ef603dc6ad8da706aa18c4143893907822b2420480bb1c2e2a7c0e88615155a184c0f78bc105da057449f886302aa2abc6ae8245230e26140818715169a325c678834b0a6a1b1c99443c18ef62b24004854702aa2abc6d380f71ab60d5412281ef230e1d6c31d86c51bc64c1431e84251d821b0c15f8a63130a1ddc1e087a30a69091692a8aae82ab1dec07b8d5b1b4e00242a389851aba2b2c5648155080210bc284824505f62aac29880bb03de1a2c1aa8287081224e43ad82c3058a2efc657863d0e7e125445a842a848b1dec56481550a1210bc6b78d3682ab369c3bd80f71ab600242a38d5d159207640aa84391bc60f2c69b8f4100a21b0c2c1835501ae16b40b58a9f09fa091453a83a50f42253c43e882d05da270430981e1155610ec7d5424585c611541228aaa88ab10ec34e85310ece194c4ac839487971dec56481d902aa10e46f180510d86160c07b8d5b1b4e0d5400485470eae0af415f930514c60f2c646843b0d3a1bb434290fd02d635bc55680e3044233dc8628390887316fc5de415583b2160c3bd80f71ab6369c1aa80090a8e357456481550eae0af43ad930505f62aac34581ef079616fc12180e3126a0a1c212903a8797369c3bd80f71ab600242a38aab0d160d546f183af13d1090e2de8cf10b564094894824285f710ec21c8c5c82ab07646d3877b01ee356c00485471aba2b2417d85bd19e216ac11f8a9f01c613f47a18935084a10ec555868b03de0f2c30981548797480c21a42fb83b2369c3bd80f71ab600242a38d5d1592378c17d80e3048a2aac21d83e1122d09161aa82450795112e31e842512690f2e0f7835524b50bee1aa862f18ba2aac0f7824505da27041cc8a751856344c62a816b0ae211a2122cbc112723cd211fc5bd19e216ac12288e283b31dec6ae8ac9047e03343bd8d5d1592035c05d8da701ee356c004854705f6298c15f83cb08120764555440986aa10221e5c3550c261d9c312862b1556446c0f7864285f71dec07b8d5b1b4e0d54004854715920bec55686850efa24e45df845507961d9c312844a88ab1d8c56a844b8a56320455543cb8ef603dc6ad8da706aa00242a38d5d15920bec556868501ae02ec1e5930514ea21b41d28399224e378a1e5c0090a8e1dec564804500722a7c7a180f71ab6369c1aa8d5d05f62ab4342877d12722f045c780bb07ca3f7408a8de31a460e6417a879b0f3a07bc3618c5d1aed0bee3158221181108fe3bd80f71ab6369c1aa80090a8e2b2429a82f9084a10ec555868b03de0bec30a8aad0e061a5c1438939177e18fc36188ad07961de46058455047d0f2e0048547155a1a5c3ba86ab18110bee6d3877b01ee356c0048547159214d421d8aab03de1a2c21283550c7a2d1c1e542f98ece14ba0e8c4fd1e8622ba089c0e30a5d03de004854714721dec5648d5d01b200d407b8f490e823d6440781df1352141c089853500a21562089c0090a8e1dec5648d5d01ee203c2838a9f1e863d240ef8aab0d1614243b380d91eb2226c0f080350e820e6421284371e66378c0e88e5e81ef1dec5648d5d01b200d40048547022640ac72b85350ece038c2848425087610dc555868b153e3d0c56c828712722efc07b81e1113618fc0e8c6c3086903de49b8b051272224c531830b0f8a0e6407b845d14ea0824163873882271dec6ae8ac901b200d4004854702262b7c298876705f6038c6f181d1155607f44de830a83a32a7c7a1858315b21a2c57789e9155e0e640e8830a8227160c00485470ef6357456c8ac901b200d4212843b086e10bc555868b0226378c7998e1719e20c2c882826703c2112c5f0863c82272aac3458f41050e2bbc4f48c8d12722abc1cc86c3177e0c2c0f0889b0c7a39b430982f9155900263bd8d5d1592043400481131ab640ac01a80d90a62160c212843b086e10bc54a84d1153a28d45918577127207845c787c5269515de54a8a5f068a1a2c1438939177e18f459a86b089a32a5408680d90a6210948158f331c2e33c4185910503c2099c51a8b230d1624e45df863d0897184c21a411394be043415f833f02262a5451a844b0d1607bc05d8b0b109a2a7470b857715fa190c67885bf0c262bfc268839b14e1213652f82bf067e044c51a8a950d16) (q (ReplayFast.packedGroup 6 0x5c3cf80390ede0f9415982270c5e3a445e38d23196a0fd40b48e0e82e700e41698e67039a30fc184815502e60f941598b9f044e02bc65a41cd9cce1d9c44d81ab1e721efc36086bb093e2e1a0d5c1cf044d05563b382d3007230fc1848173239a44fc1e7901b0e3609a42af86be82a30f946d441399bbe046654e80171c0902f656c80dc809b0b5c820404b8f26046401c80df0fb61e340e8832b009624844a7804d0f7216242ea8985017a376c4c386c50ad902f605e803901be01342c489850f261ee42ea85d71f82164c2c8804b129e22a40e881190fb60cac158878d04620ebc1a68ed715f20fdc31086750d861bbc1ed83d711ae0fd401440bd807201347e0858302321f6c4e980430d3e10ec56a87671d51013601c80df0f1a04643ed832b0096253c05e8c2d04621dbc404804c817b45bc6ed404d8096253c01c80df0f1a1a7c3cc86c30c422f648d7404b823200e43ed832b03a2037c3c6876f0b9a222409c81cd0b9e175c4c2820f02aa054408086f90fa60f4c1a580910462012c1d083b107660444014868f11ae43fc24480bd1a0e27da025c11900721f6c19581d101be1e342e6876f02a21be43e983d3069602441188139041e07342ea85d702aa1bf437788410202173c4c2804b051a01341aa88a70356098a1aac78d17190a3602582b10d1e0a343658a0480970ac402586cd140a0a321a5c039027218842e6820f0126054437c86bb047a1dbc3e983d301be07342ea85d702321f6c19581550dfa1bbc42081010b9e26140e882b10f1a3f042ab85910b261a3c1d8828d114e2e3c4498ed706ee08c44ed8028851b0fdc1fd8359036105462e680390272083c049862102a213c47e0420f8c421dbc34887151a320dac6f48c291a7a432435c89630d82368c86a90b10449054601c81390c4204643ed832b03a21dbc2e68151041e19e4341815503ae1c5468c836b1852223450883ed0449083e0a881cd027200e40e8876f041e0d64131c80913ed083e0a8803901be073409c8c731112074408c87db06560ac43c6876f0b9a083c13183990742044401488d705aa439c2dc81550e2a3464144c3e91421098e91a83f6841f037c2e789850baa175c31081d10ede17341e98d1922b61f4c0aa80930e3a098c00588d724563ce461c81cf111a27bc2938ff882a300e406f81cd0b9e26142ea85d718e622240e881190fb60cac158878d0b9a08c41d7834d012230b41e989511292255468c8cb71122201c0aa91fd07fe1a0c73786cd0d963b2c1318151041e14e433241518e1e1bbc36a80710e9619d444f886f058a054473583de84c731d41ed87ef0e1d07360e8811900721f6c19582b101be1e343c98a930f72073437c87151bee098c11883af069a30b44a88955196e201c39985ef07fd098e131811900721f6c19581cd0e2a37dc6dc86f901be2a4c2e885d30f261ee409c863118e621840e882b10f1a0b9c14483b102220fc446b82111a2e0f6c11981f710961cba144c2b10ede48d44ae88091439098e01c81cd0e3a1c6c00581190fb60cac38a8df71b721efc37c87930f722a4c639888903a2037c3c6876f01222e1411888d70b36044450e92351bfd07360e6811900721f6c19581d101be1e343c987b90b9a1dbc3e983d315260ac491a85ed07f5073608c80390fb60cac0e880df0f1a1e4c3dc85cd0ede1f4c1e9809104622a4c09c82b107320e84088802911ae0b5487383e90682002c2f6862107fa229c5c78d1f0d861aec35c89db08f2341c8d741398072074408c87db06560ac406f878d0ede17346ed8e5d0d8a1a24118828d0f3225444aa8cb7100e33f464f86f90fa60f4c09c8a930bde0fec1fe81110682235a09cc0390b9a1dbc0e881190fb60cac6ed86c501be1e34146879912a232dc67e86f90fa60f4c15884b512aa201c4a488910bae04e4131804b07663f441fd834102a2235c858802906ee0dd414481cd10d21cba09cc1d1023200e43ed832b1bb61b1406f878d051a1e644a88cb719fa1be43448c9f19b21dbc3c98489091a1a94811861302aa04e483442638072037c2eb85cf02321f6c1958ddb0d8a0744344878d051a1e644a88cb7193e0ac425a8cfd19b23ef427088cb119a1bbc3478289076207b4131428d83a200e406f878d02321f6c1958ddb1cba08c434486c519b23ef4444876f0f2617342c18fc10f7216442c9834b0df21f4c1e9828d0f620cdc1ac89f701b21e24092833188be14d2146c03901be17542eb81d107320e841d88111005219d446b82d50dde3e041468330869700e406f87930f7217542eb85930b223f040e8878d02321f6c1958e5d04621a2436282b1123a458c1cc83b1022200a433a88d705aa1bbc7c0820d07b60cc605e89f6865726ec55742a79526180c54c411187320e840de802907ca2f440888b9e84fb198482390ac8493030406288a282bb1dbc0ae4245a07e23844a7855b105905565568155152d074651c81551469072e3ee8e988233046460341558b9e00e406f41198b9a300c08c81550072037c2e785cd0f261a6419882488233055408c415d8f9e1f2c1f48711136905563b785cd0f9e1f2c1f4871b1369046601483a102aa0464556415580723d0433c876f0b9a1a543488aaf1472376c1588c4b123904661c28aaf074217341988d7311ad03de3d385b502e609dc031827d094a) (ReplayFast.packedGroup 6 0x1aec1e0c37d0f5d0eb641187ce873b00e451b4385842e0f6c18b42398cb20404397872b096608e21bbc943100e24dc58283dd00e60fe216cc0df05b22a9a1a9c727020206061fb818107fd0ab682386610d36070c48541d58fbe1c140ea40e186b61a14108877d160e412200fc35b12461a344e282b1127e250c65b8863100e007c1b5837501c20fdc85587970d1e314464f88cd1c6103861ad82b1138a250c403893f196e1a341ba80e118a21e5c1ff818106d6218c00f82ad0d1e210c491835303610dd61d992a881c31a341ad89c5127e32dc1588863003e250c4038939171e248c070806d03020ffc3cb87950ad90dae36589f8803f007c011823a81c30a3c14d835b138a250c403893f196e24e45c7868d0b1a03841a9c1031a1d038649187930cd225e454185910b260d4c1aa8c9f0f2e1b34413868f01c10d5639284b70f361bbc1d8867486a70ac41568c510d1e1e5c421834b83620ffa03ac6cd00ea1e6a178c345057e24e45e082ef1286201c49b8b051f224c846aa869b01363a8a168cc7b17763e9a118c017129907ae00b803903d62a240098ac10faa23020f5c1eb05a228920f5c9b7002e2ab401c8aa3158216243c689d314a630b44aa8807075e2af434f89f1046207aa168c017155a152454b429f856a14bc29884a70b8e05ac58d429d849e344c6a888e284e318ac31480cb0bc508a604d831883db1aec84f874e8027005c00941cd94962a5472e8a3482fb025c50985db14450576114822b053a0a7c6d440b7896212f47ef401380261dbc05b88091ba102de6e8803902ba073405b80df02fa00f42a08a5f152e25f454a86b103d905763b787db05a2057413881a119450b4605b8c030e0a1f6c3b784a117162d2a138c76f0fb6334c0ae86a11696353c2728270854f349450941ed8f1a13dc2ca818d0d8a19ec301894f12a2424435281c718e632dc13f82cb084e10a40038771193a232439785d308ea3082009c1ed016e073401c80df0f1a13dc0be85950a82297c52586b1002507b619581cd8d3202dc0e641298fb62e5205bc0b713b2374205bc0b705e2012c01c80df0f1a05f42ca8399025207b43028ea717a2049c79188770bea25240c641ed8072044205bc0b7025305f42a78541022f27c450e40b782fa0bc408b834b0072037c3c6804b09ee05f42ca82f11ffa252443b85611056028c05b855d129e3364187876f1b922f9433c8541152e25f454a82a70d8a408c9638a3503da0794202881105a102de01c80df0f1a012c27b817d05e23ff44a4876f05ce17d41a590af105600a415e83e5016e04a21a5c5410d6104a63c684f70b2a3ff44a488770ac215744a78c7319b20cb410485410d622a5c4be8a9518322f4c9638603081604a422440b786ca02da178c7db0a260b5e6ef91ae816f2e6c01c80df02fa165416b894f12aa201c08b8e4b075e153c05b85db14250b5e3c68d1f0f3a30b45698ea682a71f6c26b8908826702740a9813282fb0b5c0be82f1065700e441a42f182fa1a7c0e6817d0d3e144c6eb91ae85af05f43b78809183505f68928aaf1e82144c3b7879315561b1416b86790d3228e40df8aad1f820bc41958a6306c604441588799123a253c37c8cd916222eac3b381e1187e05541de871702fa313c159432b8a260b5c34c81bf01be13dc5558aad1f820d2a178c2d70d322aac1788aac85af2aac28982d7037e2ab406f8fc109ee0cac531834ba24a2abc33d86150d8a3d044c287990d4a42444a78951084e10a416482cb005e33646398cb70e7e233c64e884909c2346c39a82af12790cae3b78be505e3449455786c51e82293c178894f15f50bc65278cd917fe28e216bcaab224a2abc7a0876f039a2f945278e5d147107363b781cc855705041c842638ffe321208cc8030c7903b6270804f11a1023601c801702320234076876f16fa202437987aa84631dbc404803906a502368928abb02322b04562867b01da005c3b78263011a28ac3c4836704610a366178bb31881023600b808c84c703b400b8ab3153a375c5b34119823203b43b789d9039b00e431387150ce219bc227844d194a04e614b87bc81db005c5be803901be2a7427e8017039a290c09c8a6d06821a8456282b10d322b04108869f1576185433c8ab3133208c413182d5051a1bec37e82d70cc6111415588a9114a218463d894703c20794405880d06121dc437780bb01da0b2c096881a85571a6456086a1158a005c55986790d3e2aec521813914da08c4155826305aa07341ce83d31b5226a406c8df885af0d044878865100e251c61883ee851b0d04158861518ea243c6398865100e24844a3839d18620a32155ca9d002e290c3508ac5056204e4536869915821a7c55d86150cf22acc37c871d0e3631d4005890f18e605ec43288071242251c1ce828d8e66202c1ed84dd0ddd098e5368341042200a49198b2c8463290c5368341158a0ac4560821115761854559899914b234cc15f81dd18f60aac37d885f10ba218c8dc8bbf17822d8458288ab17fe24ec178866320f230c436383ad0806026c41741cd8f02290c09c8a6d06821a8434c8ac104221a7c55d8615158a00e406f80170ede2a7427e8b7d06ce296469982bf1cca37bc63d41398d322b0454e803901be13f409c878114861a7c55d86a1002e1e7c0b98a59039a00a414888f8839b))))) (q (q (q (ReplayFast.packedGroup 6 0xabc03781d3202200ac1d38a4c80df1a1c362921112722efc5ae893f04fe0e0465b8b8f068a09f43ca8377047201bc20e427d8d8a404401583b3107d01ce0e380df154e1a1c362921112722efc00f8b5d127e32dc1c08c9d222609fc49b8b05171e0d144c0848d00e640447c3802b076620fc3478b4503e70f7439740738d8a037c5538687242224e45df801f2226123403b81c716ba24fc13f86151286201c1c08cb7068a1e541bb82391096231c037827d0a461ca428983ff06ea17cc2cf406f8d0e484449f8cb70d8a0e0464e8937160a24e45e08bbf068a322c1d580a702be1fd200fc0df154e1a1c908893f196e24e45c78bbf13020d14362806f208e1cb478982a9038e007c3a9863b0c7207cc2468a4d075e029c01583771032057c1af87e4803f1c8c06f8aa70d0e1b144c087fb14e62a8c908893f196e01bc0398f13068a2bbc247801e83e71c8c06f8aa70d0e1b144c087fb14e62a8c908893f196e01bc3968073038e0aa482383f1126e2c1449c8bbf068a1e4c31d871503e501ce06f8aa7242224dc5828939177e0d143c9861906d618ec1e981e9149a0b54313871506aa3462037caa301be2a9c343921112722efc4c087fb14e61b14313877500de070430c863b03d2293414d82d51ad901be06f8aa70d0e484449f8cb70d8a01cc25b8735055e26043fd806f0df20fc45518937160a24e45c78bbf14e60d143c98723038e01dc3a9863b0c7207cc52683af014e00ac40c815f03a61f9417885e907a648b20f9c7750c4e0b9c16a81f31092214410d831707a61f4c1aacd0318ce093416fcd350fd101de4c080df154e1a1c3fd921112722e3c5df8a73068a1b143c986310e462be45778a4d05aa007c24481d3091e184c30a82df1ebe2a8c0398077139a12bc2af401f9302037c55386870ff629cc9088939171e1b1457c8a4d05aa1e6c1d88399068a2bbc0b0893f196e24dc58281c71f9a2efc187868f10a6007c5ae83f104360c5c1f983dd0e5a0d5439a43f181be2a9c3439211127e32dc3628cfd193e12dc03941c781be2a9c343921112722e3c5df8345061e1b143ab82bd0eb60afc577879b0c7629340b0839903c2071c8978d9880e7037c5538687242226043fd8a73068a0fc41d78a4d05aa01ca1b5d07505920c5a039c6872422250c4038937160a24fc65b8939177e0d14362836b15de1d5c7e6870110d6246c03983dd10b60ff418b82b108110dae343834524220fc41d883b3075e0e6449b8b05127e32dc49c8bbf061e1b141b5875b059218ec0e9801f907e0784897801e86d71b147e6870110d6245448d83dd0d1e216c18b836b081341d410d41c781be2a9c5738939177e0974362868713021d5c3ad81c705962bbc31c884f07eb074c4b243f1926e2c1449f8cb712722e3c362879b0eae3f341bb886a874f07844c080df154e1a1c53087fb14e60b541cc83a7225e2a0a1f0c38f072e0f0c057422f845e0f54530877707c224e40008aa91d3e100a117c3e11286201c1178ded146d0f8611780df154e0d44573910b15422a8c172829a845f2a941b880df154e0d4411783f1153e1f7c69a83f50efa13bc1498a370d0a2a8a117caa5045e06941f88a9f0fbe0c42117c39b06e2037c553835108161df433c822f07c22aa400088a707fe0a942048a90845f037c553835108161df45308c2f115221f44448b1319ce08bc51b440b86e224e44a18001100e2aa461783e114c1102606f8aa70a8e2a7c2a587df143e13bc60987510e2634d4852800a8807037c0048aa687eb29cc49c800115520fc40338a9e87e3037c73843ef8bd200221f0c777131e437c41141d583aa35aa1e5c61d0e950e9e1cc81e101be2a9c2a88a1f074e29841699064874f037c55382e704ba1a1c362851313020d1490883b312722efc5c783a711a62bbc28d801f0c72186441f43a781be2a9c3439211127e32dc49c8bbf13020ecc2a6825d0d8a1d4c963868f119a28dc67e8e31193d0e761d0878f01be2a9c4c0868d05620d6c4f4877d003e24e449f89430a262e3c65b8807074e0dac1ba87e487070b54310830f0cb200e406f8aa713020e740ae80e720161be421d80e31ada2d041c142f785c244b2172c6930c3e433434987630876423c60a8bd70bee1d1a0ebc0e30a5614bc21b80d100c5043e071810e811f023c0eb82f71489075e17281d70f020f2c3b780d91dd2274c5308a650e42299c35080350a5a29a41848a6d03c2005c3018a6285ef0b940eb87810ede260c51781d714ca0f8453682f71cc1075e1e5876f03ae1e221f0c7d505cb0f2c3b782350f0628bc52286a11c6a29a453282f714da31f417242f78fee3972172c3cb1ee2332c533876f1c6a299430a8235148a28bc0f78783002e19e452d82f7134a0b94361887f0f5a28645a3823f0ece112a1e5ca5d002e16c453141d7807238045178367148a3dbc53687f70ade29a472e8a65056229841d7833714c616243ce894f10c2094401f811b181e075c0f08a670d0608ea047ca17002e023a019c7910ebe20f4416887510e2253c1b9855d0f4208f401941638b7e33c4134816307950f7e5c090de87971c1486e90ec82c733c4134826f087216fc0b1803907960aec38289cf21da108460e43cb8eee208c5c08b2a82c7058c7ee43c187d20f9c00587110db20f2c59584cf07821af21e5c6d90ec2) (q (ReplayFast.packedGroup 6 0x54e04687e113560d1c55a8683147504a65278aab0a3e28e2088c21f04b6023400b85cb002604440948a8b07ca28cc00f878d0ede0b5c3cf8153044e3ce41958a491cba2a1a088c013003e1e34616879d022229220a9c25b011a005c0258013043e0ea409485cb003e1e344a4895510ee201c2b0812717a227641cc927882530f94094815284b7096c6eb826c85af2f1c748428793b246ba12dc69904b509f669d843e84d7106c33680b30669096e00b825b0c5e18b41358781107249648d7426d802e46ba135c01705ad096e10f801705b61dbc3b68bc704b600b41b291ae84b7087c5e387e1002e02cc20d841504d6096c1b2912b0f02430c23289a1010249aa135c21f178e02cc1f187d51bbe430a12dc21f05b60f84745824d044d090e31686ad02760e5211fc02100460bd211dc7d5134108e60148a7c845f33c40eb42298c5e420204fc09f04510886312861f0ec249641b0802c83f71a3411d40d585aa1ddc1b083e501aa2f44057832e80fb1ecc03e8be883ab1f3459e881e83731c143eb86d918860f043e6902507861d8459e8d9a820f0b143a540eb893a1ae206fc5bf048501de36f823f03fa4b6c21e8972803f007c201406f84724ce200fc2d9003d013e3bb8eb480570d840ef401f9506037c553801f1546013c530834500562a9413e83a3155213bc3ef81070c021c1413e87df0c1e06942c181d50fa20f4c0c9865d03720e841d78a73149a0b5406c826d220a1d3a015c0df154e29841a28ae9126e2c14037802b14e633a451b402b81be2a9c1a28ae90df22a4437e86fb1286201c13e85e900f20f4c1f483e700ee002c07880eb09c61bbc42081fb1f9e2aa40158a0f154206c41c19171149907ee13e807907d21d8c3dd836b010e2aa45a0802b154101e63e98da90eca280c12388d503ad01de06f8aa701c228da037c0df154e0d145748981146e039c548404f803e2a0c027807901be2a9c5508aa3154a1a04187827d03f62aa403b86c500de2d1c65b838104fe32741ba8a7321621be47058ffb233605ec83a885483f722ec55281fb0dce09dc1358221155107ee552827d11aa01142e28aa90dee2cfc1ba8a7321620f9470586a9031e0e5a0ebc0e302f2075a03cc01f009e2a9454180790dc607ea110c375187a29ca0fdca83003e013c55280790d8610ec55188d515aa14d451b80e303f6269c52641fb81be2a9c340822f221629cc49f8cb718a21be40a8407988762a8c06f8aa70d0201e446a8ad50a6a28dc3b380e301760d6c32a81e103fa293488582871272096c554407988762a8c06f8aa7146e0d6c11081fb0caa1d843b486250c460da493e8079005907ee06f8aa703c207ec0ff80e3149a2e0c72c910b155202ec49c825b875e419a110c43b1b85013e541804f04b62a82027c27d15060e8c55481d500ee037c553801f154619f402789e90b061f7c083404f8bd2037c13e8a8307462aa40ea8aa7003e2a8c33e861500ee1df449c8bbf061e26041cc83a107660ec41d78a73149a0fd464686c30d9e19d402788bd044218f42158003000a2094203422185b61d0413e84ef03c20c14185804301b60884656846c844310bc21b84610535007e178827d15060e8c554869709de300400f877905ca2a8451b87030c4e265c11080e3073a1b0c2fc439d81be2a9c03b8f3512722e3c81f86f114e50bc600f8aa504fa0bc4554837514e61c5485842f18ef21f645e683ac803f037c5538a61068a2a0c1728aa10cb20bc41e98355154a007c5738aa91286201c51b8e030732199a178ca6115060b9455082f1155200ac552835589de1f7c2f842f184fa1dd45874079819a01e41b7423783de08da149c0e302f2043a13ec35514c2037c553834504fa1f7c69a82f11b5a13bc1498a37154608441d38937160a339c1ce43a781be2a9c69a827d0fbe13bc1498aa3146e1a141aa921114c10e7653991e500c902c64a18807126e2c1449c889307aa02c21aac27d04cb1f7c132427d81be2a9c548854b143e150c541827d0eee34d45528dad0bd2361c74f85fb155201141ce835514e50e763bb815101c614bc6c280cc86ef09343108d0286eb17a41aac39d146d09f606f8aa714c20d1469a8aa505e236b44c08355155209f43fc8a7306ea1d9c3b591e086eb2a945308355155200ac55080df154e26041a28dad04fa1fe453982f10a462b542fd88d516821f321aaca9105e236b43ec87cd0ec60d521b5c667117603dc475435581be2a9c2a1854b1506125c50f40b1858e0e846738dab06e6082405842f186aa34d41e987c107d60f9c5308a73146e037c5538aa5068a17a41ce8aa905e22a845738943100e380c1cc86670a450d5669a83d301be2a9c3e083eb07ce298453982c709de0a4c50542f19abe1694526822f14e50a6e968843482ff13bc34e874880930934123817f001611e4240804884fb01dc06f8aa7138a28da11cc6d3108d079e06c84f8838f038c5cc810e80ef037c553835b146d01ce07787ec8057037c553834513021a1c362806f003e00ac5738b47196e0e0430a8005042a0b2449c893722262d7468b8b8f160a079c18b83dd020222dc03990110a46074c289842a80e70ecc1f9868f091a1cd2037c0df154e24fc6628a368057037c55386870d8a484449c8bbf003e2d7449f8cb70c2a2e3c1878981038e01dc0398c9f0e6a) (ReplayFast.packedGroup 6 0x87c1d48a850b96012c540854914360d9c3b789fb05aa007c3c68d4d060e0c14065862d20ae107c013894910ee158409383950722091c62b80630d721b845c94027801a02340098081150a087c00f876f1a3e1b0c35c870515160634758400d801a020410f80270faa25346f98b70804f020410f800d00f602bc6e587d50f5e0e643f08c0d011e0ea43b787d51182024c54380271465024e3f083a9118230346e3808f0ede3714013c6151cca2e92006c0810faa26843c986df0fc201ec0498b1d15fe03ac2c18171015e05ac10f810904fa1dbc3b684f3072a1aa43bf815318b212bc43d85cd04160f4c2fa8175029e1b0c00f808f129a03442008379004e37640068615059620b44148ef711ce09fc2b0855d025a122c45940d1815e023c04087e100f61f544d0858301262c7457f80eb0ede04243b686df02e205ac10f827d09e60e54354877f10f617344a6879302a60f4c2fa8175029e1b0c00f809901660034013c7571e86009c54a8a51147623f419c821114462d14445811d10c600fc63640279da23384755400d9bb218540068cd9105a1c648118b5d057e0b246d28a2d128a213a006c8e70aba034430a882b1dee23ec202848b16ba00346d28027145904260848aff0faa26840b58b1d0d52315c1c9410995fe1f544d0816b01262c740758b3910f60e1c5fc8c5881d71da412140d1857e372a049c081043e1dbc5e38e8e810308ec04980eb01c6141c084809301d6038c689901f0a0e06743b380d1015e020425487150a6a0c0c0ae82f68103024c07580e3196a141c62a8d1302d200540408e2f0ece067403f80d1015e1dbc29a82ff06061e2417b866b0455042665a8d1302d20a72075c0d10ede3a3c07581090282382a084c0eb01261dbc6c2862d071a042435f841302f233cc743417981d61dbc6c2838d0c5a042435f841308f600e400b852b0476171a084c09301d61dbc6c2838d02f233cc57f84ab002e00e42e340eb8ede0344049811301d61aa41c9827700a214ac2198e1a81d71dbc04980d10226361412d81090a6210cc075806282131dbc747809301a2044c01c801f04b6361416a862d0df202bc04780bb20d6005c14b808d0f1a083c12386b500c610cc4ff852b166611042c187050e2a00f44028a5114a619ec084420f8c5a0e4c35f8b5b041d0a5e63e84ed0f5233c4123839284b71dbc04980d1022610bc6b7411385c631fc37840eb8ed20b8c2098f8e81a3034408982e30ed2024c6d4824701c603ac35c8aeb08f635bc03140eb81263a4c08982e304b610440498da901c614ac08982e304b610440688769012636a401c824701c62354075425b81a21abc08982e3085e132a075c52b1ae212ac0754113812636a4068824703ae024c08983911b52038c068824702ee018c253853101a21dbc0498da9048e33c408980e31b0a1cc439d411381a21dbc0498da901c63614123813b0152018c648876f012636a47428d8501520be2068c0931b521dbc06881130ed2405417141139b0a051c1cb40d1812636a43b7811301a23614054839681a303440498da901c61da417186c1041f104c29540d18226024c679825b041e2bfc068420f9b522fa435d901f204a1da431680a90e75044e089820f04b712ac24e86bc841f024c0898cf3041d044e0498da90225083e0498da901c61dbc031820f0de243b49268ca10a61083e04980630ed2308c17c80d1802e171a049c23b01a20e2c049876f071236140548e850332382c17c813b028e316400b85c708f2440435e4111890e38bc24e8532812703441c5876f1d1e141c1c48d850c5e11a402f84350332382c2218c030476024a068c76f01a23a3c1278111199246a2088c0d118562c74127862f0032044401c8e0f23521c6c2218c03012745941078092833b093c02885fe81a31dbc0688d85070e18b40ce8c570d81067606880ff89023162068c0e3022200e400f83d3015e1dbc17184d50de2184c31380d10d6e0e5411d808d1aa21e3400b83e9090e133c60180fe81a31dbc07186f10c4e184c26a82e3022200e400f83d3015e005c1f4823b011a1e3406887db01ff03fc2c1858904b60cf207fc01f011a1e3400b8613011e03fc05d80cd100a2b9419e40ff803e02343c680170c26038c04780b901ca17d407f8935084a33545298f0d14a1034601c801f047602343c683e907ce002c62b876f01c61bc430984d505c604441e980af011e1f2c26480d1072a091c356819d0b060a5c05c80e501fe24d43c184250b0a19e401e86a519aa294214bc76f019a404a0cec76f04b6404a068c23b07d2315c17180e3022202bc1be86bd1c1e0144068825b01fe02e2088c76f02221d9c0718c2b077a315c22d41118ede0b546c28e8f20ae32e439880b9033a04447058297048e0df43f3429799b61af4880901e82231adc66d901f093a126c29940af80720444057823b8faa31f2057c111053e038c11d83e5002e0b6c3b787c705b205dc16b8f39173e02bc14b839685b30f9416d8c3d17a205ac0578335052f0a5c5988226853f08ec1f2801702220b6c06f829e85af05dc1e8429f9a2618bc1278b5a84770f9416d823b053e05446898cb5049e382c0b491a3173e0a76707829c853f04443b782db1b0a08ec1f2801701c6096c59a8bf516220a7a12dc0e30a51081e12d8eb31f96081a12dc62f05ed))) (q (ReplayFast.packedGroup 6 0x1f7c30640539db628aa025c77d05b6461201ec00d1f1500a6006912e803b138c04340178c423bc414d4013858e3dd4620400d802600f4172803d224a022400e80170bea023c7a2800d14a228b4048804a801b4494044800d0052007400b80390bea014c0478f4507aa007c3c88cb30736025c713899f07ee28d40e88a3b12d20abc15484fd013602344d885891f6a238467c861908e1026e00e851d0079025e01e800d00520074453800100971474046403d807a4494044800d0052007400b85f514a637d451e8ded03d62f0a01ed12501120034014801d002e00e42fa801f0026144c04780530cb2012c0468515197a0cac01e404b803a023c32c800d005200e400f8791224a022400b85f50026144c65980530ede1f546ba84a10c9626d41cc817b1b2e3e1437c8f4512ae28d451d896909fa152430a804b115e37840778907042a0ba43f68fec8027004c04b82308027004c319808c802700e4009801e812f00340148039003e1e443c2808900a6196404b8d751b6615046d840978072007c009808c81230074047800d00520f54044878f0c0a1ec2025c61507360f543c88c33051a221c0d68bc1115e307c2828744807b0074047805301123d14006802907aa1e4465991250ef618142c48b732112335432e8957100a253c085809b035a28ec43e813d0a061d12009c01d011e003401483d50f2244940448053002616245458a49012228ca00ec089001a00a400e804b037e007c1d48791012e00f44f88db0807b00f404b8103001a00a400e804b037e007c3c883a90112045c6d94097803a09b2025c01d002e0a1a01ec54100a500768928089001a00a43b78097015e412c6ef803d0072007c3ea808d003a294c51e81eb069a355c55a401d811a005c0258089001a00a43c89125007a0d943b7801d1306073200ec0530b1200340148b9d129221dc4a88cb7129e33643c8867909fa323c2b0855d0f1604bc098801d058220b430d861d0e961dc40808597208e1a6a00ec0530b1202240068a2d0d3e294415c86030916101400e40af815e014c0448e7700a602bc0688549142503460578043012e00340148039003e1e4427e89f501a2289447c8a2281a3152402940af8086025c892808900a600340148a4b143a28d454c839b1bfe22a44fa887d1df5025e892808900a6005c00680290072007c3c889d919960b943ea808d0bea16240e6800d0052449404491b312aa201c3028053012e28b46ff8a14812f02240068605224a00a48d9894f1736014c2a4817c812700e400f4089811202bc1364089815e02243b7804313ea024c1b18bc517ca042435082dd043a1f540b94093811202bc02189f5012e014c0068029011a1e3c01c801f224a1624049894f206d024e0478053001a00a4444883b19d2024a057c76f06ce02bc3c387d501b20d9c3b78789002e0494006803508be3dfc18490f70a6902be01c801f06ce02240298017001a1dbc7578983007a08d43ea8231011a172c0098a870d8a180c50481e102aa399a04ec76904e10226390826d007233741728089012f1f542c040898112023c0068029003e1e443908053002e023413c85891af240dc1538955100e0252044c6270e421dbc16987e31ad9014e00b800d00521dbc02981031472025c8928aaf152602741b1808f0f8622244548095011a1f542698088813b005c0298103152644945578a3906b2010c04e82510a01027601c801f09fa00340148791149e0e6c98282b1155607bc72e9131011a0f4c3ea8c6711f22ab204bccc7012e06ec00b8aad012e00340148039003e1e4404e805314720d64081876f1556185447c8a4f01a2250404780af021208743c387db02e50426169876f1352279c01640af8ede02ba068c7d5178a022204bc0170ede2a140098096815f2d942be8262813b005c01c801f09fa2a4a04bcf8d0119022600680290072007c3c8801700a6023c1a182c708ba2ab454987d511822aac30a857480a7014c3ea8017001a1dbc04e84d31559014e00b8a21001a00a40468a39015e02244538aad0e42293c1a680d1011e0d9476c8053012e355c55540d194720034014809519ba2aba044c017144202340098a850cb200343b780af110e1fc41b2904b01a219e400680290f1e005c3b786a11306025c044812881a31dbc8258017001a049406c8259037a43dc19840af802e28840098a85001a00a43b78b8f0002293c1b389d30f122aac35084ff012d027600b8a210cb2003404e88871f2e1fc204ecbc10faa005c01c800d00521dbc51c88c1046a2aac4d28a4e8127284c2a48a34801b005c00640818d8611bc67c407b8c4e09347758b5715ed009e4168563039210343a5400d801a0234009808112f2087c00f878d0b9602bc04783710752012c540802714920afc61683af067220144a7894917ba222441688771fc207242b0855d013a1f240994027810200340468013043e2a14540854914361dbc16a89fb06ce009c06589a90ede260a013c081043e0ea400f800d0b960234025878d0026009c1cc879d129221dc2ae846f12a232dc4a78861203e0ef454280af1502152450d83670b821dbc3169057083610547588013150a2a042a48a1b00f62dc435c84ad0df21c1426d803d13563c4a03dc08f1a6e12945458721151211945198c69135600fc1a08c6c804f0204006808d0026) (q (ReplayFast.packedGroup 6 0xe400f878d00e21c545608ac70e0a15ec3408e0b02f61be44cc8a9d16ee02b2029c00d00720a44171801f0f1a01c45638e0b2346093c8508052815b1684488407980f2025c0068039003e1e34054cac70ea601c438a8ac10df21c142bd8ba31485025e01c801f0f1a01c438a8ac10522382c1f48a6d010e003401c801f0f1a29b40388ac7012e382a052c00d0072007c3c68071158e0a4470583e9066e023c5368777065e025e07d8052811f00341a28ac68113003401c801f0f1a2b1c21684230a124752043c00d0df22b1c3bb832f066a0cdc98a407b801a00e400f878d153a18c4038871515822b1c382857b0d021be477e8381127e151c0468f4323aa16cc305407980f200e414882d505b601ec4ff408396ee3bf203dc631007201c438a801f0f1a10948dc4079801a18c401c801f0f1a01c438a8ac1158e1c142bd86810522382c1f4817b0e361be44cc87570eaa1ad4717841f00f20e3c1c98c3d1f7e1d9416a812714da1f3c52c8a9d067e02348cd893f1286085410b83811dfa244403984fb014a2cbc5474079801a11ec0388039003e1e3438a8ac1158e1c142bd82910eae0e6480f8a5906a2442c49c8bc11a660bb2038c00d00720a4403c807100f618b435d824d1a6a023a03dc00d010601e401c801f0f1a2b1c14882e31f6e01ea041c00d0072007c3c68ac70522021c03880490c5a02a43b3807901061af4267811123a9012635d80490d7101e60068039003e1e3456382910eae42c453680790ec2189c3e98ac107a6025a03cc00d0072007c3c68ac70012003401c801f0f1a02241488ac700f24752044c00d00e21aec01c8291010e1ae4024824d003e1e348588a6d01122aec56383d307d20e1c005848108f20d1414d80af0ec61dd454e8ac10cfa02b44478943242102b63ab8319169203940568a2a815f003401c80710d720a4435d824d07d2002c23c84810536007c3c690b114da2b1c1a284cd095e0e1c1e98087009211bc0448abb13321d5c3aa87530f962a740468939126e2c1418b83191692082407280f1145625fc0648ac101720e1440a821500e6038c20784270cd10236006801f0f1a2b1c573857b0fbe378a044c00d0072007c3c68ac70522022403886210d76021c35c8049048e2a74046849b015e1f4c80481d7140d02be00680390522007c3c68ac7011242c4536875707a602bc0068039010e01c431086b90522007c3c6808d08260b8c0858ac6811b003401c80710c420a4435d808d070e007c3c680892162021c56380f902172fd407191d481f300341e9801f0f1a2b1c5368757015f1dd404b8ac0815b032405c408d801a00e400f878d158e0a4404490b114da0d1403886210d76021c35c80490eae1f4c68c87630eca2b0432a864f0722078433c83991616484452c8937203e0c0c582847b148632ac05c4089801a00e400f878d158e0a4403886210d76020e126807b9a6a0022038c039003e1e3403886d70af601ec0068ac70d1a290a03dc00d0072007c3c68a9d052201c436b86f30eea01fc7788ac711ca053c041869300f5020e006801f0f1a2b1c3be8943100e24dc5828a6d0eea15ec148875702120f4c1f4808906322d24005854701e212bc29b8a4280ff0b6c1f28377021101c600680870072007c3c68ac7052202348b280710eee0f94858809b02121fa403f824d18be17ec61e814b04ee042c1e84071801a020c056800b02f600e400f878d0d8602345368a9d00e22b1c22c91650af62aec14887570ea60344084834524222b043b087630eca312449c893f126e09fc6818bbf178232dc1c08b05048e18e464e80631266109437486ef015e1224468884901f20c6c108810f215a1fd4711852b151d043e15787350a8e1382056c00d0072007c3c686c3011a29b40388ac722ca021c148807f049a47943e687d308ee17ec05688b104ee0f44316810b821e4752047c01f0f1a3792041c00d0072007c3c68a9d01061b0c0468a6d00e22b1c22c8757068a484449b8b0501a22b0405780f906360844047800d010600e400f878d158e0a4469a8079140d042600687cd05be1f4a07cc00d153a2aec5638999062a33ac2228813148503460068c6705be3462038c00d0072007c3c68ac708b215ec55d82910eae1d4c1e983e707d2002c257834524223124044893f126e070c65b8b051f9a0c6454e80f1015e01c443588591ff6086a057c00d0eae025c563409b8eee32c2046c00d0072007c3c68ac7052202343bb8321001102360068039003e1e345638291011a01a46f1408d801a00e400f878d14da1c8c55d8ac70eae2b0404d808d069208441928ceb233624dc260828f0dfe2c1448c831b031201c2046c03905220f4c046409b801a00e400f878d158e2b045368757012f48bc521408d8122003400f878d011902463ef80f900c9023e006808d9b4e2b1a044c757068a39ea043c00d0072007c3c68ac705221d4c5a982290d86127c0438c2b203e25bc01c80190522093c3178ca516a636a40438c2b003e1e34114849f203e29641cc84cd07a6054453686d70de615ec4bf8a430412486a043c00d0072007c3c6829102a229b45638da9068a2d4c00c824f0c5e329426683d3088608a43ab80870dae1bcc2bd897f1486082458489c4810f131401c829108d205ac0b2801922ca021c0068039003e1e340ec8ac6810f) (ReplayFast.packedGroup 6 0x7c032803314fe2a745368abb09fa0d1404c403380660196006870500e209943ef8067002602445ca801d000600e404b801e80671c1403882650fbe019c0098091172a00740198a650cfa019449c8ad90ef90196132870500ce004c0488a5b0fbe1f343b18761060200e45c78185173a40fc522858301562f7c8158bed0482130c03140338fbe0c0413d80030072007c3918345006624e449f80b1177e2e3c1c0897514ee185433e8a31042231d46438ceb09821bfc007891880670d14192401d801a1f7c1808003157e2b045338a79068a02c41924013801a02341e987050fbe099403880390006004c032806907d231643b08763157e2b045338a97249a00cc00e893900de2e3c15f879914a6160c64c902b264900760068a97157e150c00e851080df003455f83451582000c49c8937171e2c1457c87991692294c2c191b1193100ce38287df002601943b08c5909ce0f9c36181ec80271f7c13282bb002634d400581930621004e04687050fbe099415d808f14f2299c1638071156a2a5c560898d000600e400f827b002617342ea85d70f961cbc3b090bb0d86330412281310fd5004e006808d0e0a1f7c13282bb011e2afc533834514f22b041d08039003e2a5c27e82c7131a000c1e985e9014a184c31b875f105600cc0099035114e21d44a485930b2201ba052c00d053200e400f808d0e0a2a5c27e8abf1582000c85d86c10d8611bc67c93250b060292047c0390c4e23dc0d08d3514020a644bf8af708323292046c00d0fbe09940388039003e19640478c5908ce000c046809795362ae427e86150a2d0236382807104ca1f7c0478c5908ce13bc04686790cfa1d243a88abb14ee299436182a5068a2c82046c07104ca1f7c1e9808f18b2119c0018039003e025c4ba8a7f14e2296c53b84fd068a18549089059127224fc49b8b8f115e0e0416482cb011a38247c386cf0cea1cfc2228a3106260382046c08f18b2025c3ef8a7108ce01c4132808c812f09941e9808f18b2025c52f8929245e28d204bc07104ca1f7c0478c5908ce00e400f84fd012e02362c180a5001a35e401c801f09fa13bc1e987df0c22181c7a5819522c234d40b6916d06da1b0c4bd8003015224e40468bbf19520c32054c6590649029627787df0c22181c0db8d351a6e45b204bc09700060d1425f8abb013318544a08a42812f000c31a8a6c80df0e841fc825700dd023e3ef85df09ce181c38282650fbe177c86c87cb0ec249347f184e711aa16bc38280390b9212746cd408d926e2c1449c8cb31b7a350a038c0710fbe1c1436b817e80e300346ae800d00e22b22043c00d0072007c54d84fd124e000c5638daf0ab901ee00681030072007c3c883710e0a09945588777061e2a6c4938ac909fa01c455c807b164a1f4c3e58ac7104636bc1d08b73095e13944a7894911ba31cc43b855d0ac211bc097813113ae11042278abf0c2a14fc18f87b5010719fc520407b801a00e400f879104ca01ec05d80d701b234dc52b839b0582014c48987d717ee058c621407b801a09945208071157200e400f8a9b09fa1e441b8870515621ddc187807b09a6220455f882311f2133c52b803506c209644ef89a880f700345208ab906e21ddc01c801f0fae1f0456383a116e6253c43e89a514ae00d41b0924304b101c636b82fa80a700348d3404b85b6045415a4017a3be1d32001c039052201c4705871d0e2a0fa400b801900a60b6c3bb8e150072007c3c6829100e2382c1f4804b00062aec00b805305b6065c1c884310072007c3c6829100e2382c38a83e90096000c55d86f30caa00e400f878d052201c4705871507d2012c0018abb0de6005c0298079003209cc10040798eee0b6c00c83e92456166c20a865500b60acc17e89c280a7003401c801f0f1a02a45364017801a00e400f878d153a0a440388e0b07d2005c65a82e31eca2b1c2a58a2b23aa002407180cd22a9005e006803905220b8c00f878d00e21c5470583e90096000c55d86f3158e066c0cb8137031e050400b824f0bfe315424c80530f6e18346f14053801a00e4038871b0522007c3c687151c160fa4025800315761bcc62a8e2f1a260e645608ac70e0a15ec340865503c2073c0fe8335200d012e3b087670c5e18b40a08112800700343188039003e1e34038871515822b1c382857b0d020a4470583e902f61be44cc80530d861aa48b2804b071e468c1cb805104ee066c0c78063010e1294536808f00f22a74056807b0006111c041808d0c220022041c753127224fc5df83810c76417c0f0864080f300e414880711c160fa402986a900960e3c382863122ca09dc03186a70105012e00680710d4e1b0c03c8039003e1e3438a8ac1158e1c142bd868105221d4c02589ff127210948364053801a01e431880710e2a1c14351805281130b8c1554083811201e600686310072007c3c680710e2a2b0456387050af61a0437c84411dfa0e0449f804b014a003401c801f0f1a01c438a8ac1158e1c142bd86810c621be422080828097003401c801f0f1a01c438a8ac1158e1c142bd868105220b540254053801a01e4029803905220b8c00f878d00e21c545608e0b07d22b1c04b8087068a29b204bc07900720a4417180710e36382c04b8099028204dc62a829b1c5e1264231409980720a440388e0b07d232d404c80ad801a)))) (q (q (ReplayFast.packedGroup 6 0x1fc5738939000a06cc04985c50236291c6598f73043e024a08dc0e9000901fe0028089001a17140044005811236d44b680450112294c528867d002629540018a590d8a06cc6248093036e16242c685910b262b9c49c8b8f127e32dc5df8639070232743cd83b10d3622e42b6842b000a060a022c0130456022452a8a53008a00345228ae9149602244b680e7145901163108045148e08d452c800304560884527808914aa0534529896d01261ddc1f282db00fe1c6c705813715d224e449f8b8f113232dc823811b1492361426a80e31a263a046a883d11de207b47c7411b87ca024c27b858d1ffa414c46983990cea2f4468988c5024e05042b0856308022402022c23514b202240a68093008a29242c68db5197d01164b6823514b205340448221149e295411d8231197e294c5748939171e40fc36185830ff6291420b83710c42024c21d8ad5008a089c72886550a6a262c0d580e31992114c0f6818909d2360408d80b0847708845278a55046a29644b68089029a1fec522804f0bbe17ec3e085fd1ca2114c21d84651e62010a027c04f1b0e34d211ac221149e295452987d90dea0e642d28a470b8a1aca118cdb5011108ae52586f90442293c044822b1de2150c52485b724ed08ae31080890d76089c2a18a48844f188421d89c88447162c410422187de022210fc4fd149508760098a54842f03c4486421589ee3e747fe420f95b202a41a080ae813b187c04e420b8e5a124439941d583aa07240f540798c4201e2007c78d001d03de07b88ba809308a4024417f8c4605fa102c05d23b500562aa8014829715540a542038aaa2f1a0f6c555090d007e2bf801e83d715e400f4147828e007a0ecc5a9003d04fe09f801e828b051400f41d78bba007a0eac5d9003d07462d3801e839b168c00f41c98906007a0e1c485003d06fe23e801e837b143400f41bb8a0e007a0dcc79300062bea0dbc79300062bba0dac793000630b20d1c023055906861a0889c81ef03dc333419f8eb623d20cec34f0149065e3c68cf8832b1e3461041938eee191a039c0f100e50646899807081ab2e9c0554039807203520c7c021049106263bb8450830b008c4394025804a213a0c1c023107d029e1a880a682ff359c110417d8d2e11aa0bcc023032105d63bc909a82e71c344fe417192f601c206fc2e101bd05b6992807a82d7068c05441438dc6050a0b3c50b01c50596498808c82ab2eb405541539fd602620a7cad70119053656d8088827b1ddc8a6413786ba2854006833700721ddc70583ed01f606d487d832f05b6034c0a68167023d00360068ff0825300342b54125801a249a08ec00d0971045e0068598822b00341024113801a2202088c00d0ad1043e0068d44821700348fb40f9801a0dfa075c00d242d0396006923a81c3003494540d7801a35ea066c00d1ab503260068d5c817300341b640b1801a0dba057c00d148102b60068ab0815700344ca40a9801a29aa052c00d158502660068ac6812f00343f44091801a2a6a046c00d151902260068a5681070034514407b801a2afa038c00d157101be00686a280d30034567401d8a5610948894017801a2b22009c00d00262b2400b801d00d2004c038870500de0024006862d0d7212042378019000600e400f8ac715722afc54d808700ca36bc30a84fd11ce21c40248c59105a254c15e8c7080df003400b801d00d2004c00180710e0a00e403d8009158e2ae45208a571b5e088c0378a6b04521ddc3cf83e5044e360a03dc071002601a400e8705001a359c01c800300122b1c6d78d5d01b201ec1cc879d129221dc043846f0d721af431782f9113609a44d4846121e902067c38aed190d01ee6b387410052226c35d87670c5e080c3e3902a80df0034001806f14ae2964523911b1b6a12fa037c00d006638cc4a7887d176201bc55c8f2714f901be88d92ba806700345638a7f1576060c5214017803a00cc775870516e2189c3ba803913fa1a5c6ca844d18b243241718499002d00ce00e8b710e0a189c35d8775007200cc613806121923652032c00d00722b1c53e8daf010e23bc5ce40338c4e302200ec01300721b7400e80330eea019c39e8b57132e309c5a84033801a004c6ae800d0072007c038801300d21b0c00e8065001200ca032c009001a000c5638ab9157e36bc54d84b90c2a13f4848403380f629f200ec01d001a1b740388ab9010201bc3098615157e003401c801f0e0a01a40018ac7002636bc49380330eea019416a8d6d1591020600680390ee501be0068069158e01c43618013000600e46d79091057a007c5588d1f129221dc4a78cd915721b7436d8705124e00cc2b0812700de0f945e88397203e1ab452b8065157e2ffc5204065801a0194564406f801a01a456380710d86004c00180391b5e424400f8ab11a3e252443b89270ac2049c3828033057a253c66c8ab91a6e1b6c53582bf14ae407c1c880eb07d201bc84a8abe80df0034041800d16ba07848978ac880d31b6462187d717ee01a436c81b90e0a00e40bb83c904de09a41ef90ed0c5a307488840698db21f5c0dc87051c861ebc7eb8f3303aa127486b40678eea134a032c0e30eea27f434b8d95078a316488b844d0fa605040cf808905c63d1c05c403396a60204114401d8012004e382807104ca1f7c033801301222e5400e80030072) (q (ReplayFast.packedGroup 6 0x1ae41348b3d00c503de01a801681db109c012874b1022163c1508f2281bf1afc0f6827313c901fe105807e81a70d6c51940bf8e96131a03fc0ed0e65011e017870e806b00d407b8047028e0224056814d08760b9436f8dfb0c4225cc4e481e10d7602bc37c87b71c161c743df834d02f606ac06f80a900fe1dac196833501f602c203fc093028e03dc02380350112053436f86210876272435d8e0b1bf61edc17289730e3a06ac3df80ad03c21be4057834d02f6037c054807f04721e441cd809109fa049405282b1024211bc08a807b17ea26740ba80d30402160c20082530aba239c47488ed10fa31cc65b88071e9e0bd432f8ecb0516082c22380be81bf029405782b105ca10ec08a807b01560afc0d482110466217c42e886117822c144908f4f192e0e142518732813f1334802407f85b6468c19a407d8586041a023c013028e01c4023807b0c2a00d408d807d04720e6c16080930f2203dc05680ab00d20294048812509fa22bc41e882d1052241c48f8871112a2d1c647809d0e8601fc1eb87b50dfa084c08584451c3a204203fc61509fa22bc483807e813b1e44097919880ff0d7c03f86c70c121a3c3778101088e2f5203fc615107a21c4457891f120e3bdc64e873500fe2084245855c808f00d408d814700a61dd403e8147047201c401a811b01ee027442f8887114e027c30986190c2e004c38a80a5008e08e408d839b002602940668659015602a44cf8c4119ce072c0778090813f004c07b8147006a046c03e8239013a229c42f877500e2029404f87150c4e011e3cf80df015e37b463d83d3041234644bf8fbb09ea011c3b5833481bf07bc05740cd87ae3c0204fc0f7028e02b401a811b00fa08e404e88a7110e0e6c16080930f2202a41ea899f185e35541fb88f1034a020c15480670e2a189c04f88791122042c1b98127047a1aec87687a5231d027e32c82c100e2144c17782ed03d202a43c8809109fa333c04f821b10ae20c204ec0350236051c03e823900e22f044d280ae80fb00d407b85eb00fa038c0a38071014a027406f80cc813b046c38a809d02a236a45a980a907a63164266897f015e08240f782d081bf093c00c85eb02a230f438d9025163a114c21b8c551f2a01bc23140cd81be057410340b58b4214f41c2407d8bd600d408d80f7028e01c407f80c9019a01ec034861518fa26fc05a87a919e2091c61e80a902ce221c483816f00fa1be463a80ae82df0afc1e98b45015d059e01a811b016a31f43d48cf1048e30f405482bf00f6185470680ae819b03dc06640ff866e003415982db07ca08740ed8166819b03343228b34819b0f1404980ff13721c5431380cd12fd03fe59a8d1905c603fc1024167984608ba0a3c0f70011011e74880470ed9007e0df801f028b051c0a2870881ef17143ec85b50e3e199c049822f06d603dc29a82f900321d8c21b8f630942018c0f6816f0c161784705845682b31e440ac40b598fa2ed44df90b2806b00d479985bd03ce00d40648f330b7a0f1c3ec8f4d0169031e9438a7a806b199c004803480bf07b4360403b97c218fa01ac0350b0200ec79987a903ce1714064403b806a171401a89c7019100d62c087d9232602942c0803b00e202a4055805f015a024c06480d9018e33c42df85bd02ce1ea43d28253015e04a4158803520fe2cd429881e104ce01ec217861503ba084437c86fd0df608cc35e90ed10c621840f6876111562484267915b07a60682063c0d90a42036405680a500e202a43d986c3006a41fc29a80af0252078421282b10c7e240c5df8865100e247c63d8c31193e33f4106821109ba21aa03bcd850e620c2a01dc03b1d0601dc0e38f3280bf031c0048221041e16d402f83bf0446096406c82f90a6a126c25489ec84474b0c063405f8b6a088402f91268443031c1078f33138e4b0a063c20f015e0d64041825901b2271c1398f3319e213e204fc09f018d07ce1ed81f2840b10bc4d741eb803236745a9805f03d9070e2c688f2828f04fc0e18d9d028d070e0e1862d0d71075e126871d0d7507263f98f150e9506f693a8c55001606f40eb81ea836707241028c55036502fe05586ef022e02fc33a41d5a12213f404841b3836606f40ea421f8d061a04057421d8eee1db20e8c361133506ce0e681d100c506b61398885092506a621d80a500f6195408a80af03c2358a0bac7b31cd214ca0b1c0b9060d05363eb84eb02c620020a0c541012104de3f9869a825706b40d48332813b014c044408b82560cca02ec36101390126361877702360b4c31387150d7601240ba83eb1d1a092c1358b3080931b0c38a8627002604dc02e809b07ca01245d4809680bb189c38a86bb16e2004c3bb82d30126019c04b876d083e0174411828503da022c7d7405d8c4e1c5435d8b710eee0b4c267915b08f2311486a92db1ada01742e141378d86189c38a86bb16e2004c3bb82d3011e454c69a80d1001642c42668c4521aa304433b826906460c1208dc21d02362944044800505ca4cb208dc0890442293c00286310d0e046c1188ae7127224fc5c78cb7145a38ac64f84b7011e25b40018e4f14b1046e1108a4f000a1b1452c808f8e2a1dd43ec9179011e319a066c139044a1aec36080190dca133c0f6407f8b0e088a022c48d035217cc2f7872f05e61572002c0cd002629540228a510112) (ReplayFast.packedGroup 6 0x78404e8245019a262c329861b0c3a04c43618679016e045a097c12f007a04bc001d2bd0026024c0028ee50f0a0ebc6da8681221603dc10e8939127e250c2c4858d0b262e3c5e088990702201c5408979039606a434786750d36056c42188c51cde01f40b382ed000605e4884806d80da0ac41a5412f800a36d4019809300260044097813f0282012c07f910b07360b0427e893902ce2f0431086f31e1e3d3a097c0051b6a00cc0088135025e29e40008939048d04be00283af1b6a00cc0498681221603dc10e8939127e250c2c98b8f178200040978381100e072c11f8a7102b61a6c737824a826b00146da80330022004c09a401185b60f943bb80931b0a088c07181511a2632d438d821302d207b4008424b80fa029c17680bb03c208ba0adc82706a6056c34742499a2e09220e6c099011208e47878966837f219c10041bd81c63a520d9c1cd0c421b840df81b3037909260398664842f0b041d2821882b3004c772412d842224e449b80e702ce2c1437d82170635008e2a580fe804300840118be712e101b627e806d0bae04b423a8158848f27145748a3c84471ddc63141ef876a2c2c12f80fa826b2af453d8a3f0d0a04d20f4ca771d4229d20cacb8f1ffa0654524414585ca03aa062c0c5028906560a2800114dd037e04c8089014a02d605a8070816f162481e80b70329035e0c3815e814700cc00980a50146035c05740a380660094038808900260294051807b01321b140568093031a253c06f894910ee336405585130c4e1c54043846f02ee122405781ef0bb633fc1db89f2814702640568093031a253c66c8bab03d21b148118615129221dc2c480ab0a26024404384fd048a314c202817501461c2a05ac223015d000e00180b481db000c07641c38006070a0e4c003039109160018bea83ab000c0ea421580060f32022c003008901960018214806b00d40324243806a425a043c035010d042601a810881a300d406840278006009a05bc003016d01d60018074848300d48b2423b8006230a11bc0030f6108d600189ac8463000c646422f800616ea116c0030ad908ae01a90f6844f000c5ee422380063972110c003183d048e0018122843b000c4f4421b8006234a0a4c03502910866001892a842700d46a8420d806a0dea104c0031009081e0018736840b000c81b40f9806a03e2100c0031cd507c601a91cc83bb000c3fe4153806a054a0edc00320a5076600186a483a7000c2b941cb80063b5a0e3c0031e4506ae0018e4e8353000c57c41a1800614ea0bbc035139905d6001882c82df000c4154167800622ba0b0c0351331057e001855c82b3000c2b2414d806a29b204cc0350131025e01a8096828f00d45154145806a2a3a0a0c035158904fe01a8ac0826f000c1b94127806a0f3a090c0350ded046601a8aba8223000c3cc40fb80061e6a058c0351485012e01a8a7e806700d400181110066262455d8a51156a004c55b806915d224e449f8943171e2f041c088071dae024c07b83cd0d361b4c3478847009617a47538af906a62a5427e8e6f00fa3f6c17680b502f24424158804f83020d2a025c0350066004c55b8111156a2ba449c8b8f1556151c40e401f83b21b6c00f40338012000c08880250a2617a4049811b024e19f4009877d12722efc5c78bc117f600cc1e681211e7a003c57c88590d9e1a6c02581191531012e33e82368067044408d81270cfa004c3be8939177e24fc4318035158a046c0128a431a6600cc63d8149041208442128a6d0eee013c1f282db0566012c19a80b101f614d470585fb0fa504be001894a824f00d40018ac100262e4455e4121800618543be8939171e3cf45df86c5036e0bac5d5879b03a607a40b0813712c90466001867d0efa24fc1c089390c2a13f479d88af057e01f42228ceb0f6a086208ac0030da21e6c12e863a822300d408a8abb02363a9c001803500262adc55d811114761df409a8939128629dc5c788070f36380c36183d31dd6034208ac003023604545c8811515ce24fc43180350e46046c5218d330c4e1c540198c7b041225fc226844f05c631648f080d0822b002408a83550251045608a811b004a1df449c8bbf171e2f040098237147d045601a8013158903fe01a8a9c81ef000c3658591191900ce01a803281d3189c38186bb0d2e13bc074874d052a427a074c4ef0d2e1d22012c0350006009404c80710112004c0528e5d015d037e1da81f11ea100960128a8700262a2c01a8003151e2e4452440c5806a474a050c003076e1674062892a811f000c1db89e902be21b202bc13f1a6e051201ec0350079009601a8543265608b401e8a9512fa28d4001868b03de09d449c8bbf171e2f0428c8f3d20a240043ac8675004a0462001c003006b00d400b80a1011e024c3ec85a50dea33b436f862101fe015c6b2871b04d2037a047c08f01ed02d660f83cb115d023e2e28093006a045404684f700e202ac050811b0152003415f8013011e03a4052806900f608e40ac80b50c2a20ac41683d5073623ec43c889505de23fc1b98e230182398c40b88670c110456050811b012600d4047801301d205643c281150a8629c454b86b11fb22a6208ac8df15122a2c7ec8a6e814300d40508016821718843ba87150d7604e485c40a18fb20282083c08d028202b207fc6df0f5a2c640bb86210d76))) (q (q (ReplayFast.packedGroup 6 0x9644e3893903c207c45df8149084a06b2010c03301d6004c01b80330126040c06e893912862e3c4038ee500c201444af802080c30004049817f06c2489c4af80010eee0b4c0498a33207e0e845fa8e030d86080c1e9805b065900860108a8880a3004c0288247127e218c49c8b8f006629e44ba8a6f14b628c434081db043631bc108807500a71a3c8314051957a29ec0638a3f18d629a201bc0330026024c034877d12722e3c102858d14de2a1c27f8a8a806700040198009087600dc56a8535134e268a01bc001125e2352019c093002601a43be8939171e08142c985910b062efc49b8b05127e0e0465b80090bd200340e0803300d2064423f84ff006d00ce004801300d21df449c8b8f040a160c00681c10126164c2c88bbf127e0e0465b85e900662fc401b805100a613fc55a40538efa24e45df854b021a001454a405189fe288a01bc00300d22fec53c8a7720e2185464e8bab022a08b40c140338002003400c8d6704b240ac0f3892d06c2226c0e7812119920622013c0010876036472c853501c6268c028804c804b08140f48589155e13fc5554021946629749428c6a803b0f6446c401b800210f403086e1134601aa008c33b147d00361498000800b06dc36285830039000e1738001801a02240298013001a029404c810f011202ac049800501520afc00083710036023427b8ffd0b1a02844a7894912aa0824113888910ee201c06180c1000617a40488fe1015e0ac41ff81b11082211441b8133004d000e006801b020d00060088631001a001405480030126004c05280890132196411c800107aa221c4538ded003602342c689671e0e09547d3401b80060b940084005801a024c00980a50132043c04480ab0022008411c82c10002229c066809109fa00140468ffd0b1a02842a28949042e259c44888770182027405782b103c60ffc00d85e903622104377873f0baa11cc0af402180061dd4012401b8006004c04b80668023003400980de801b046c008800d018900466da8013001a3b94008868d0036024c5c781a714650046009800d00420ebc6da803300061df449c8b8f03521b0c0498775032a1c545b88eeb002100866da803300061de4010802585b60f9438a80368043003404983af1b6a004c0ca801b92720372008c0d10452027c62c400d9b6a00cc002c2e50007004c04980050022003400180990156043c052807b01520afc00d8025011a18c40d3858d00ca02844a7895112aa0824113861b0c3a222465b88070182030c0e4873f0ee221144248833004201b4341865b0cae0c5c83c8c3507ba03d42a0933880db187403e81f5033e01b40e9407da156411c036c6fb03e5008636586cd031d006e001807b0026029410f80050022000c05482bf00f6004c0528099001a024c04884fd003601c4010894f10fa22240ba89dd03c2184c7f082bf070a02ac04c843b0caa1b0c05781d30fde1bec38740218006024c04c8005002606d400880a500f602a415f809109fa006c03881a90c42160c361802108762b545ec89c916d63944071815d0c921afc62c81ed04260e3a010c0030022026400980e08037185405181b88007006c01e80030037004400680050126004c00d8161027e05040a6910b057e03fc27e812d0161006e00d802122ba0014008802114ce0afc1d7800d0066484458580a71272078405d8b8f045d008600d8005075e004400680330c62024c340910b01ee087449c893f128616242c98b8f178232dc1c08807039606a4010868f0d36056c421806d04420bb403e82b1030a0ffc0c09109036101f60bc81a280db1d6c15f807d184a197a00dc013157a35640028013002229a415f8991075e003401986310126484410e808f127216445c781a903de2282008c005025e014c097807b0026029410f812f012201ec00980a50132043c3bb800501260044012808d034e16344a7895112aa31cc65b8807003608e41f282db006e1be47058e6f208e05ec0368065043218740c780af0562082a036ce6f0eb60b0c162828b0cbe111c08b4037802600d61bb81088037024c09780990b1a02440028013034e253c2a28955100e252444888dd09fa01ec052810f01560c3c1608217013a033403280c10c3618740e487ed0ee20a8441980f2802304bc00980a50132001400d80110169006e049812f012213f403d8013014a026408780ab000a08e41608001114e236c48380cd006a020c00d803700da253c43e817505de18740e487ed05420412036c12f012201ec00980a50132043c05580050126072c0d481b5042a1b2c0ad868f0cea39bc397873f088e187432f4035825e026400980a500f6024c04884fd0472001416080b700e218840878001114e033448f80ab006a253c4a4887d02ea22445b1861b0c3a0274036904701ca07343618c51015d03962c885930cea20440df406d81321bec080811710d204c47319172806b040c09780990026029403d8093012213f400282c1016e01c40008907114e00d42f4810f0156072c0d481b5042a1b2c0ad85830d1e19d473781bd1086219c46281c110221cfc1008895112e21f40ba887116c601b40bc40b78c2a13fc051c16f129100d6049812f012213f403d8013014a02640878005015a028c2c4801101ca08e401a894f12a225244aa86210582259c2378cb7112221dc403843b02ea) (ReplayFast.packedGroup 6 0x17c628400580062fc40b69023000a10947bd40378006019200fc09f0376007c02b80c301b60e4444d802901460c9c03b400f81d6000e009800f0282000c34680b08007003c036800f007a004c00781410162013c024877d1286201c0a681191272226449f8cb7007e083464f84b705622efc07f8019012613f400180371c060e641fe8fd110c6027c28980f303c200ec71b848d008a358201bc3db07ba21aa001c00f009e004c024877d12722efc49b8943100e02c401f8141127e32dc64f820d096e03fc5828381023205340b0821116ba000c0d08bd303ca0f7416580368007004c0078141128a408c2468002807f003c0588013009e01243be8943100e24dc582893f070224e408c814d0282058400c86c30d8e1b2400183d307b60f7401f813f0c2a084463a8bd301fe1bec2228047034100fe77580d08007003c00981410562058400c83711c063f44001400f807e003c00980ce807f003c00980270251003e00485e9001e013c01f81590096150c0aa8a5d242224e449f8b8f196e28cc1ab8c9f096e06aa01fc04f001e024c00480130032027c05a8ad90efa08c449c893f0b062e3c43180c50a6a03ec0718425073203cc02681e1113600ec06d838f156e4a0c51d91a1033207ec00a803f0109012e027800f0126297c54083450095013e049801300720062025c58d0461003e00786c3009e042c00c8013001e012c362804f00ba1b0c017805080bb1b0c0858a9480a3150c140404f8032003c3bc810500ba1b0c02780f51dd6143c5a7404f80a200ac025c6c3001e00640ac802f8eea027c313871504523a12015c01300960a02007c0090bd2004c00c802f001e00ac0498159009e25e40698a8114662a2406e8039127224fc52e8b8f196e039c02fc6fb0459013e049802f001e16342a18d8f046100e604f807507ca1ddc19780d91c160544084925918be00e40b4814a805700bc0078019016a013c0158ad90462160c0268535087a030a027c0b5005e003c0098019013e01440308ad90b060c9429a8939127e10945c7886301f60e6407981e100762adc55a928314ca3e2451d402f80260042007c013020600bc0078ad9017a24e449f8b8f10c603540ac86cb0d9a3c6c027816b257a014e0ed8052809f004c0078ad9005e024c027821d017a24fc4318103020d003e017800f0d86006403a80f100be0acc111820300b5017e00c800f01ea06cc004402f804e003e3618019013e003c03a82b307ca1ddc19780d91c1608a402d862d24b1003e049801302062b641928939127e24dc4a18bbf10c60e04582880700be003c36286cd25062a545328ab5147613f46378211025a010411982c9101a212c050400f977e017c5c78ab7147e2af45348a99033a1b44367800f0342185410889190cc6130422286ff005e0a0c1478fd10d35014600480510031012e36291428023012c008410784c225e45458a5d14662a241d986cb00a7014c637404f95b200242f48013020616342c885930f2e25e45458a5d1466053c90886cd0562250c3698807108e013a030c01315b20182082c3e301b103f6222802e8003079c00040f99346000203bc077000103de0b1800081eb0744000405d80ba000203cc079000103ce83f800081e305fc000403980720002015c02b000103be4978000806300c400040e982860002072c45b0001037e12c80008197032c00040db99b6000206cc59b0001031e9208000818b40ac000402980520002001c0030771030e80f80008183406c00040bf992a000205dc0db000102d606c8000814f0b4c00040a3860a0002050c00303ed027e16a8000813b0eec000408f877a0002044c1ff000101f60fe800080eb0d84000406d804e0312033c00105aa18840ae900b1ad901460008259138e09cc1de805080bf017c4c8401980324b0c00c92b10002006403380192562000400c8ad905a60cdc06c8259138e26a40fc8eef0456049c09e81892636002469a91f080cf0cdc0ef404b8d024572024c345029900ce34e8d1080431394383874c803300840338019023200cc0a08ae71272012c0108049029a0b1c04980ff09fa059c30b8937046a250c4038b0502c2151c2a580b10486310470182b101e203bc1cf80bf07f9012600180490232196405881531e6a24fc4a18cb7100e004c0a0820d0562327c03683f70732000407f803d0a96271c0a3406d896e0f641eb886a80cf006417280c48067006401980c4809b000406c804d0379017e5bc87188033008400c802580021dd404986930c3e1c540a18d3d217219bc613844f089a017a00cc0930026009400c806d12722e3c06a82050b1a055a00cc001004a008438a8627002604a40c8877d12722e3c44982050b06003400c8d6700ce03ec1cc8029113607e435d86c1093e0482033c6c320e21e5c36286bb250e29a411e82c7026d0096001802100261c54049804902521df449c8b8f01f600941cc915300ce000416987150c4e1dd46b689c7188e03f4227819280db1df4772816515ce450a033d03f244d01965f886c502e10186094823080670024019802080a3000446a81e700c500ce01980e900021c0c31384ef0d2e300436d8d3717da1d8c4cb817303da44da019c00103762fb469b80e88043008401980238046051a01bc4450fda19cc1514033804200f40008009004204fc01380f9064a)) (q (ReplayFast.packedGroup 6 0xf94107823707320fa41f387150126189c09c82250d76036c12080148013004c0038001013e1c5431380228003004c00280030032002411c80710d8a04a4057800109fe0e848b1895112aa32dc4038c9f012a136c25b80a90016020c1ac801d019a21aa005c0190006004c003871522a6029c05782b100ea453c0688d3500160f4c22784d909020fec4bf8c47034a0ca4065811e8003005c00280190006001c009809300e202b40c6894910ee1c543138091010e1524237808316e205dc255800080131964003c00300320014004800f011a0034054807b015e087c10782110126163404880070222253c4a8888918e632dc68d91fd117e12dc008870f0fde070c07e86628023000c00680a907ba1792003c0030122003c04685450006001400c8009015e01ec10f800d041e007c2f486cb0d9a024400787850126023405480070022154c4a4885d00a5004600c8003001201ec00680a904220ac41ed8011111231cc63a86650492159a008c003000a002400c800d01520f6c007808d0b1a239c490894f0e66076c01540078006006400486c3000e18840068091001e1e1403d80a9015e0844107821f0df21bec37e86b908de0084008888918e6077418e875b059201cc331401180060014004801901260034107800f011a01ec473812300220402010c0030012001400c807b0dfa1bec36586cd001a083c10f80af001e023405483dd03e61bbc347880b03b601044a7886118dd007e00b800f80260014001800d01c2001c0338763004e10ec04180ef0122152402a80ac800f004c0048003000a006400680a900f601c403486c50c2a024c007808d0b1a070c0ec811105960b242138429129e25444a4800718e632dc13f88771192327408b8475002300142c684f701ae4452007c013000a00640018513001e027c03d80710c2a1b14034800d015202bc10782b1120a084437c8011003e00840f08029013a023c0354021800a0064362863b179e08ca00fc0130006001400c80090126024427e807b00e218543628069001a02a405681250c0616240cb81e503aa0764629840505961c2a008c01301c61d8c3b380931b5208a41f48241002a0392007c0130006001400c8009012601c43628069001a02a403d8239023a13fc1d083d511c202dc4a789511292081c66c8c73196e22445ae8c9d026e07143ae400d800a000c00c8013001a029c03d80930eee007c046858d001e04444a88cb7002208e41f280af23fa1be401a4011800a0e84049801f0eee00340538bf5040600440758019000a000c00686e1003e024c053877717ea003c03d808d0b1a04444a88cb7015e080c10f8c9f09b601d4063802d01824964326841b08c5004600c80050006003c03d8093003e02342c6811112a232dc0068621015e47f437c82b1014e1ddc5fa8955100e1ae402d841f016600b419a833713c1003e001801f001a1b0c008800f0471004600280190006002400885e9001a188405782b100f6087c36586cd0d86024c00f808d12be253c4a8894918e632dc43b80210e660244737802f1d962042017c0050b1a44540e384bb00b211d2015c68f00fe062c258815e8043006400280090b1a13dc37c86fb0dfa1ae4237911502be061c045401f8032000c3bb800d014e009c21d80af01060ac41ac801f00562fd4077802101f100ae00980050006024c05680970b1206bc01582390c4200ba015c0050742256c7fa401f8d8603e45fa4011802e007c006c03301d6004c0018019000a02bc019808306b2010c01585e9056201bc03d80710c2a1b140348513002208e41f2800d129e25444aa8cd918e632dc4038639193a327c7a9848d1ac100360018019000a01c436280fb02220e642c18d130019004600280190d8a13fc01880108067004c00280190012000c049809109fa02bc03d80710c2a1b140348039047213fc1d08011016e253c4a88949040e0b3c1668cd9196e21dc5ae8c87193e078424680df01da0232018c951084a32dc492846c8057004c00c800900060014158809300f601c43628069061e02b404b8589031a02044a88955196e201c8fe88bf193e1be437d84df0226026c09583d304720e841fd40219de2235405d8534803f009c06440198026000c0524011800a416c81f4009800602aa002c099000700440018145000603ac00281290022000c0218019003e00ac0044011804200440024021806e001433c80030032188407486d70dd600cc7e38651056e030c031807d004204ec018800b017e0f8c05c4037a236001200dc7150026027c1bb80d0801f024c111820300350016002800e8037088c3bb83e50026188404f81d700b6042419a8e0b00f202ca002c0050006006404f8621001200ec01e80f70176006c0318089006d00f604f83e50eee344c742403b8186023c00d402f813e0f943bb890901363a14705819b1969008e8f080d0800b00140018022800b000c0758019000a004c3ba8093013e189c01787151d0a09046d480e507d20052015c6270e06493446a800d02fa07aa00fc01f003100160098093000600149618325127224fc5df8b8f196e0e045fd802b0476347c2c68a8b150e2a245198c9d045900ae001802b1f3500de04f802907ca1ddc68980e300ed0016009806f0126000c02192c3064a24e449f8bbf171e32dc5fd80371a3e001451d8ab5156e) (ReplayFast.packedGroup 1 0x70002000c3ba871500360f9c1444003800e0094000c0070002002462c8003089e25fa001c0050032001c001801300e202bc00483d30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471393 : (runProg 6 (evenMask 217) (s2471393,get4 s2471393 0) p2471393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h58 h59 h64 h84 h100 h107 h117 h122 h125 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471393 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z892 u84 84),Z4002,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1640,Z2475⟩,⟨⟨(R u71 Z312 71),Z3569,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1118 7),(R Z4113 u107 107),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u117 Z1890 117),Z2652⟩,⟨⟨(R Z526 u107 107),Z3780,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1309,(R u57 Z2080 57),(R (R Z2832 u53 53) u63 63)⟩,⟨⟨(R u7 Z694 7),Z3921,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1459,(R Z2328 u125 125),Z3096⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3385,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,Z4024,Z939,Z939⟩,(R u65 Z1685 65),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u1 Z379 1),Z3612,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1156 71),Z4133,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1944 70),(R u100 Z2690 100)⟩,⟨⟨(R Z577 u108 108),Z3828,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1350,(R Z2142 u58 58),(R u127 Z2850 127)⟩,⟨⟨(R u71 Z732 71),Z3942,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1485 32),Z2356,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3469,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u117 Z1034 117),(R Z4045 u84 84),(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1746,Z2568⟩,⟨⟨Z431,Z3645,Z431,Z431⟩,⟨(R u57 Z1223 57),Z4156,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1977 7),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z618,Z3863,Z618,Z618⟩,(R u32 Z1380 32),(R u44 Z2224 44),Z2899⟩,⟨⟨Z792,Z3962,Z792,Z792⟩,Z1516,Z2376,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3510,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1077 6),Z4068,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1844 100),(R Z2616 u59 59)⟩,⟨⟨Z471,Z3722,Z471,Z471⟩,(R u121 Z1260 121),(R Z2033 u36 36),(R u117 Z2785 117)⟩,⟨⟨(R u6 Z653 6),Z3901,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1404,Z2299,(R u121 Z2936 121)⟩,⟨⟨Z845,(R Z3982 u84 84),Z845,Z845⟩,Z1571,(R u127 Z2418 127),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z4008,Z898,Z898⟩,(R u1 Z1650 1),(R Z2483 u108 108)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3575,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1126 7),Z4117,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1905,Z2660⟩,⟨⟨(R u44 Z536 44),Z3787,(R u44 Z536 44),(R u44 Z536 44)⟩,(R Z1319 u122 122),(R u121 Z2098 121),(R u117 Z2836 117)⟩,⟨⟨(R u7 Z703 7),Z3925,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1466,Z2332,(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3401,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z948 u84 84),Z4029,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1710,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z399 65),Z3616,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u32 Z1172 32),Z4138,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1950 70),(R u117 Z2730 117)⟩,⟨⟨Z587,Z3833,Z587,Z587⟩,Z1365,Z2161,Z2869⟩,⟨⟨(R u32 Z749 32),(R Z3946 u84 84),(R u32 Z749 32),(R u32 Z749 32)⟩,Z1491,Z2360,Z3200⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3488,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z4052,Z1041,Z1041⟩,(R Z1768 u36 36),Z2580⟩,⟨⟨Z448,Z3670,Z448,Z448⟩,(R u57 Z1231 57),(R u71 Z1993 71),Z2766⟩,⟨⟨(R Z627 u69 69),Z3873,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1384,(R u44 Z2230 44),Z2906⟩,⟨⟨(R u1 Z802 1),Z3966,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1528 u96 96),Z2380,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3519,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1091 70),Z4073,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R u100 Z1849 100) u108 108),Z2624⟩,⟨⟨Z481,Z3738,Z481,Z481⟩,Z1270,(R u100 Z2048 100),Z2790⟩,⟨⟨(R u70 Z667 70),(R Z3905 u84 84),(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1422 u84 84) u96 96),Z2304,(R u121 Z2943 121)⟩,⟨⟨Z854,Z3986,Z854,Z854⟩,(R u127 Z1576 127),Z2435,(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z4012,Z907,Z907⟩,(R u65 Z1670 65),(R Z2487 u108 108)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3589,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1139 71),(R Z4123 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1921 6),Z2675⟩,⟨⟨(R u44 Z545 44),Z3816,(R u44 Z545 44),(R u44 Z545 44)⟩,Z1333,(R Z2112 u107 107),(R u127 Z2840 127)⟩,⟨⟨(R u71 Z717 71),Z3931,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),Z2337,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3417,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,(R Z4034 u84 84),Z972,Z972⟩,(R u100 Z1722 100),Z2541⟩,⟨⟨(R u65 Z408 65),Z3621,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u32 Z1181 32),Z4144,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u7 Z1962 7),(R u117 Z2738 117)⟩,⟨⟨Z599,Z3840,Z599,Z599⟩,Z1372,(R (R Z2167 u108 108) u122 122),(R Z2883 u64 64)⟩,⟨⟨Z761,Z3950,Z761,Z761⟩,(R u32 Z1496 32),Z2365,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3498,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1051 u69 69),Z4056,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1784,(R Z2589 u122 122)⟩,⟨⟨Z454,Z3696,Z454,Z454⟩,Z1237,(R u71 Z2000 71),Z2771⟩,⟨⟨(R u6 Z635 6),Z3877,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1388 32),(R u44 Z2239 44),Z2910⟩,⟨⟨(R u65 Z824 65),Z3972,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1533 u96 96),Z2384,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3531,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1099 70),(R Z4080 u107 107),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1854,Z2642⟩,⟨⟨Z493,Z3746,Z493,Z493⟩,(R Z1293 u58 58),Z2061,Z2794⟩,⟨⟨(R u70 Z674 70),Z3909,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,Z2311,(R u121 Z3027 121)⟩,⟨⟨Z863,Z3994,Z863,Z863⟩,(R u32 Z1588 32),(R u44 Z2446 44),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,Z4018,Z919,Z919⟩,(R u65 Z1679 65),(R u57 Z2497 57)⟩,⟨⟨Z368,Z3596,Z368,Z368⟩,⟨(R u71 Z1150 71),(R Z4128 u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1935 70),(R u100 Z2681 100)⟩,⟨⟨Z564,Z3824,Z564,Z564⟩,(R Z1345 u59 59),Z2126,(R u117 Z2845 117)⟩,⟨⟨(R u71 Z726 71),Z3935,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2345,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3445,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R Z4040 u84 84),Z976,Z976⟩,(R u100 Z1731 100),(R Z2562 u58 58)⟩,⟨⟨Z417,Z3635,Z417,Z417⟩,⟨(R (R Z1214 u84 84) u96 96),Z4150,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R u7 Z1971 7),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z610,Z3859,Z610,Z610⟩,(R u32 Z1376 32),(R u44 Z2175 44),Z2891⟩,⟨⟨(R Z786 u96 96),Z3958,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1506,Z2369,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3505,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1069 6),Z4061,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1829 100),Z2594⟩,⟨⟨Z463,Z3716,Z463,Z463⟩,(R u121 Z1252 121),Z2005,(R u117 Z2781 117)⟩,⟨⟨(R u6 Z647 6),Z3896,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1392 32),Z2283,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z832 65),Z3976,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1537 32),Z2410,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3563,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1105,Z4084,Z1105,Z1105⟩,(R u117 Z1881 117),Z2647⟩,⟨⟨Z503,Z3763,Z503,Z503⟩,Z1298,(R u57 Z2072 57),Z2806⟩,⟨⟨Z682,Z3917,Z682,Z682⟩,Z1453,(R Z2323 u125 125),(R u121 Z3040 121)⟩,⟨⟨Z876,Z3998,Z876,Z876⟩,(R (R u32 Z1610 32) u64 64),Z2463,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z894 u84 84),Z4003,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u1 Z1644 1),Z2476⟩,⟨⟨(R u71 Z313 71),Z3570,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1120 7),Z4114,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u117 Z1892 117),Z2654⟩,⟨⟨Z527,Z3783,Z527,Z527⟩,Z1312,(R u57 Z2081 57),(R u117 Z2833 117)⟩,⟨⟨(R u7 Z697 7),Z3922,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1460,Z2329,(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3386,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z4025,Z942,Z942⟩,Z1687,(R u121 Z2522 121)⟩,⟨⟨(R u1 Z385 1),Z3613,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1158,Z4134,Z1158,Z1158⟩,(R u70 Z1946 70),(R Z2695 u84 84)⟩,⟨⟨(R Z578 u108 108),Z3829,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1353,Z2148,Z2859⟩,⟨⟨Z735,Z3943,Z735,Z735⟩,Z1487,Z2357,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3470,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1035,(R Z4046 u84 84),Z1035,Z1035⟩,Z1758,Z2570⟩,⟨⟨Z437,Z3651,Z437,Z437⟩,⟨(R u57 Z1225 57),Z4162,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨Z619,Z3864,Z619,Z619⟩,(R u32 Z1381 32),(R u44 Z2226 44),Z2900⟩,⟨⟨(R u1 Z795 1),Z3963,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,Z2377,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3512,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1079,Z4069,Z1079,Z1079⟩,(R (R u100 Z1846 100) u108 108),(R Z2618 u59 59)⟩,⟨⟨Z472,Z3733,Z472,Z472⟩,(R u121 Z1261 121),(R u100 Z2042 100),(R u117 Z2786 117)⟩,⟨⟨Z656,Z3902,Z656,Z656⟩,Z1405,Z2301,(R u121 Z2937 121)⟩,⟨⟨Z847,Z3983,Z847,Z847⟩,Z1572,(R u127 Z2422 127),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z4009,Z902,Z902⟩,(R u1 Z1653 1),(R Z2484 u108 108)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3577,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1127 7),Z4119,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1912 6),Z2662⟩,⟨⟨(R u44 Z537 44),Z3789,(R u44 Z537 44),(R u44 Z537 44)⟩,(R Z1320 u122 122),(R u121 Z2100 121),(R u127 Z2837 127)⟩,⟨⟨(R u7 Z706 7),Z3926,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,Z2333,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3408,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z949 u84 84),Z4030,(R Z949 u84 84),(R Z949 u84 84)⟩,(R Z1715 u36 36),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z402 65),Z3617,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u32 Z1174 32),Z4140,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1951 70),(R u117 Z2732 117)⟩,⟨⟨Z590,Z3835,Z590,Z590⟩,Z1369,(R (R Z2164 u108 108) u122 122),(R Z2880 u64 64)⟩,⟨⟨(R u32 Z751 32),Z3947,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1492 32),Z2361,Z3204⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3489,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u117 Z1043 117),(R Z4053 u107 107),(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u100 Z1773 100),Z2583⟩,⟨⟨Z450,Z3689,Z450,Z450⟩,(R u57 Z1232 57),(R u71 Z1994 71),Z2767⟩,⟨⟨(R Z628 u69 69),Z3874,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1385,(R u44 Z2233 44),Z2907⟩,⟨⟨(R u1 Z804 1),Z3967,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1529 u96 96),Z2381,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3521,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1093 70),Z4074,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R u100 Z1850 100) u108 108),Z2627⟩,⟨⟨Z484,Z3739,Z484,Z484⟩,Z1274,(R u100 Z2049 100),Z2791⟩,⟨⟨(R u70 Z668 70),(R Z3906 u84 84),(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1423 u84 84) u96 96),Z2306,(R u121 Z2944 121)⟩,⟨⟨Z856,Z3987,Z856,Z856⟩,(R u127 Z1578 127),Z2437,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,(R Z4015 u84 84),Z911,Z911⟩,(R u65 Z1673 65),Z2488⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3591,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1144 71),(R Z4124 u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1923 6),(R u100 Z2676 100)⟩,⟨⟨Z555,Z3817,Z555,Z555⟩,Z1336,Z2117,(R u127 Z2841 127)⟩,⟨⟨(R u71 Z720 71),Z3932,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2339,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3424,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R Z4037 u84 84),Z973,Z973⟩,Z1724,Z2545⟩,⟨⟨(R u65 Z409 65),Z3623,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1186,Z4145,Z1186,Z1186⟩,(R u7 Z1965 7),(R u117 Z2739 117)⟩,⟨⟨(R Z601 u5 5),Z3841,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1373,(R Z2168 u122 122),(R Z2884 u64 64)⟩,⟨⟨Z769,Z3951,Z769,Z769⟩,(R u32 Z1497 32),Z2366,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3500,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1057,Z4057,Z1057,Z1057⟩,(R Z1798 u107 107),(R Z2591 u122 122)⟩,⟨⟨Z457,Z3707,Z457,Z457⟩,(R u121 Z1246 121),(R u71 Z2002 71),(R Z2776 u53 53)⟩,⟨⟨(R u6 Z638 6),Z3878,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R u44 Z2242 44),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z826 65),Z3973,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1534,Z2386,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3546,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),Z4081,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1863,Z2643⟩,⟨⟨Z495,Z3756,Z495,Z495⟩,(R Z1294 u58 58),Z2064,Z2796⟩,⟨⟨(R u70 Z676 70),Z3910,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1450,Z2313,(R u121 Z3029 121)⟩,⟨⟨Z866,(R Z3995 u107 107),Z866,Z866⟩,(R u32 Z1589 32),Z2450,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z4021,Z921,Z921⟩,(R u65 Z1681 65),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z370 1),Z3602,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),(R Z4129 u107 107),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1938 70),Z2684⟩,⟨⟨Z567,Z3825,Z567,Z567⟩,(R Z1346 u59 59),(R u44 Z2128 44),(R u127 (R u117 Z2846 117) 127)⟩,⟨⟨(R u71 Z727 71),Z3936,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1482 32),Z2346,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3446,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,(R Z4041 u84 84),Z977,Z977⟩,(R u100 Z1733 100),(R Z2563 u58 58)⟩,⟨⟨Z421,Z3639,Z421,Z421⟩,⟨(R (R Z1215 u84 84) u96 96),Z4151,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,(R u7 Z1973 7),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z612,Z3860,Z612,Z612⟩,Z1377,Z2185,Z2892⟩,⟨⟨(R Z789 u96 96),(R Z3959 u107 107),(R Z789 u96 96),(R Z789 u96 96)⟩,Z1512,Z2371,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3506,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1071 6),Z4063,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1837 100),Z2598⟩,⟨⟨Z466,Z3718,Z466,Z466⟩,(R u121 Z1255 121),Z2011,(R u117 Z2782 117)⟩,⟨⟨(R u6 Z648 6),Z3897,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1393 32),Z2289,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z834 65),Z3979,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1539 32),(R u127 Z2411 127),(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3564,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1110,Z4086,Z1110,Z1110⟩,(R u117 Z1884 117),Z2648⟩,⟨⟨Z506,Z3775,Z506,Z506⟩,Z1301,(R u57 Z2074 57),Z2812⟩,⟨⟨Z686,Z3918,Z686,Z686⟩,Z1455,(R Z2325 u125 125),Z3052⟩,⟨⟨Z878,Z3999,Z878,Z878⟩,(R (R u32 Z1611 32) u64 64),Z2464,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3337,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z895 u84 84),Z4004,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u1 Z1647 1),Z2477⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3572,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1122 7),Z4115,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u117 Z1895 117),Z2656⟩,⟨⟨(R u44 Z531 44),Z3784,(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1317 u122 122),(R u57 Z2083 57),(R u127 (R u117 Z2834 117) 127)⟩,⟨⟨(R u7 Z700 7),Z3923,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,Z2330,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3388,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z945 u84 84),Z4026,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1693,(R u121 Z2523 121)⟩,⟨⟨Z391,Z3614,Z391,Z391⟩,⟨Z1163,Z4136,Z1163,Z1163⟩,(R u70 Z1947 70),(R u117 Z2727 117)⟩,⟨⟨(R Z579 u108 108),Z3830,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1354,Z2150,Z2862⟩,⟨⟨Z739,Z3944,Z739,Z739⟩,Z1488,Z2358,Z3198⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3471,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u117 Z1037 117),Z4048,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1760,Z2571⟩,⟨⟨Z440,Z3661,Z440,Z440⟩,⟨(R u57 Z1226 57),Z4163,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1988 71),Z2764⟩,⟨⟨Z622,Z3866,Z622,Z622⟩,(R u32 Z1382 32),(R u44 Z2227 44),Z2902⟩,⟨⟨(R u1 Z798 1),Z3964,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1525,Z2378,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3515,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1086 70),Z4070,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R u100 Z1847 100) u108 108),(R Z2619 u59 59)⟩,⟨⟨Z474,Z3735,Z474,Z474⟩,Z1263,(R u100 Z2043 100),(R u117 Z2787 117)⟩,⟨⟨(R u70 Z661 70),Z3903,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1411,Z2302,(R u121 Z2938 121)⟩,⟨⟨Z849,Z3984,Z849,Z849⟩,(R u127 Z1573 127),(R u127 Z2424 127),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z4010,Z903,Z903⟩,(R u1 Z1659 1),Z2485⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3578,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1129 7),Z4120,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1918 6),Z2665⟩,⟨⟨Z538,Z3791,Z538,Z538⟩,(R Z1321 u122 122),(R u121 Z2107 121),Z2838⟩,⟨⟨Z709,Z3927,Z709,Z709⟩,Z1471,Z2335,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3410,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,(R Z4032 u84 84),Z952,Z952⟩,(R u100 Z1720 100),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u65 Z403 65),Z3619,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1176,Z4141,Z1176,Z1176⟩,Z1952,(R u117 Z2733 117)⟩,⟨⟨Z593,Z3837,Z593,Z593⟩,Z1370,(R Z2165 u108 108),(R Z2881 u64 64)⟩,⟨⟨(R u32 Z755 32),Z3948,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1493 32),Z2362,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3491,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u117 Z1045 117),Z4054,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u100 Z1775 100),Z2586⟩,⟨⟨Z451,Z3690,Z451,Z451⟩,(R u57 Z1234 57),(R u71 Z1997 71),Z2768⟩,⟨⟨(R Z631 u69 69),Z3875,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1386 32),(R u44 Z2235 44),Z2908⟩,⟨⟨(R u1 Z809 1),Z3968,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1530 u96 96),Z2382,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3522,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1095 70),Z4075,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R u100 Z1851 100) u108 108),Z2630⟩,⟨⟨Z486,Z3741,Z486,Z486⟩,(R Z1291 u58 58),Z2051,Z2792⟩,⟨⟨(R u70 Z670 70),Z3907,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1426 u84 84) u96 96),Z2307,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z858,Z3988,Z858,Z858⟩,(R u127 Z1579 127),(R u44 Z2442 44),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z4016,Z913,Z913⟩,(R u65 Z1675 65),(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3593,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1146 71),(R Z4125 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1924 6),Z2678⟩,⟨⟨Z556,Z3820,Z556,Z556⟩,Z1339,(R u44 Z2119 44),(R u127 (R u117 Z2843 117) 127)⟩,⟨⟨(R u71 Z721 71),Z3933,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),Z2341,Z3168⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3427,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,(R (R Z4038 u84 84) u107 107),Z974,Z974⟩,Z1727,Z2548⟩,⟨⟨(R u65 Z411 65),Z3632,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1193,Z4147,Z1193,Z1193⟩,(R u7 Z1967 7),(R u117 Z2742 117)⟩,⟨⟨(R Z602 u5 5),Z3854,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1374,(R (R Z2169 u108 108) u122 122),(R Z2885 u64 64)⟩,⟨⟨Z772,Z3952,Z772,Z772⟩,Z1499,Z2367,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3501,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1063 6),Z4059,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1826 100),(R Z2592 u122 122)⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,(R u121 Z1249 121),(R u71 Z2003 71),(R Z2778 u53 53)⟩,⟨⟨(R u6 Z642 6),Z3879,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,Z2276,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z828 65),Z3974,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1535 32),Z2393,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3553,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1102 70),Z4082,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1875 u5 5) u53 53),Z2644⟩,⟨⟨Z496,Z3761,Z496,Z496⟩,(R Z1295 u58 58),(R u57 Z2067 57),Z2797⟩,⟨⟨(R u70 Z677 70),Z3911,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1451,Z2317,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z868,(R Z3996 u107 107),Z868,Z868⟩,(R u32 Z1608 32),(R u44 Z2453 44),Z3323⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨Z935,(R Z4022 u107 107),Z935,Z935⟩,(R u65 Z1682 65),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z373 1),Z3606,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1153 71),(R Z4130 u107 107),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1940 70),(R u100 Z2685 100)⟩,⟨⟨(R Z575 u108 108),Z3826,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1347 u59 59),(R u44 Z2130 44),(R u127 (R u117 Z2847 117) 127)⟩,⟨⟨(R u71 Z729 71),Z3940,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1483 32),Z2348,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3454,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1004,(R Z4042 u84 84),Z1004,Z1004⟩,Z1736,(R Z2565 u58 58)⟩,⟨⟨Z424,Z3641,Z424,Z424⟩,⟨Z1216,Z4154,Z1216,Z1216⟩,(R u7 Z1974 7),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z613,Z3861,Z613,Z613⟩,Z1378,Z2188,Z2896⟩,⟨⟨(R Z790 u96 96),(R Z3960 u107 107),(R Z790 u96 96),(R Z790 u96 96)⟩,Z1513,Z2372,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3508,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1074 6),Z4066,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1838 100),Z2610⟩,⟨⟨Z468,Z3719,Z468,Z468⟩,(R u121 Z1257 121),Z2019,(R u117 Z2783 117)⟩,⟨⟨(R u6 Z650 6),Z3898,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1394 32),Z2297,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z835 65),Z3980,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1540 32),Z2412,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3566,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1113 7),Z4087,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u117 Z1886 117),Z2649⟩,⟨⟨(R Z522 u107 107),Z3776,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1306,(R u57 Z2076 57),Z2813⟩,⟨⟨(R u7 Z688 7),(R Z3919 u107 107),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1456,(R Z2326 u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z880,Z4000,Z880,Z880⟩,(R (R u32 Z1612 32) u64 64),Z2469,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3339,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z897 u84 84),Z4007,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u1 Z1649 1),(R Z2482 u108 108)⟩,⟨⟨Z315,Z3574,Z315,Z315⟩,⟨(R u7 Z1124 7),Z4116,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1900 u69 69),Z2658⟩,⟨⟨(R u44 Z534 44),Z3786,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1318 u122 122),(R u121 Z2096 121),(R u117 Z2835 117)⟩,⟨⟨(R u7 Z701 7),Z3924,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1465,Z2331,(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3390,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z947 u84 84),Z4028,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1701,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u65 Z396 65),Z3615,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u32 Z1168 32),Z4137,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1949 70),(R u117 Z2729 117)⟩,⟨⟨Z580,Z3832,Z580,Z580⟩,Z1355,Z2152,Z2863⟩,⟨⟨(R u32 Z745 32),(R Z3945 u84 84),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1490,Z2359,Z3199⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3472,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u117 Z1039 117),Z4049,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1763,Z2579⟩,⟨⟨Z443,Z3663,Z443,Z443⟩,⟨(R u57 Z1229 57),Z4165,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1991 71),Z2765⟩,⟨⟨Z625,Z3868,Z625,Z625⟩,Z1383,(R u44 Z2229 44),Z2903⟩,⟨⟨(R u1 Z800 1),Z3965,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1526,Z2379,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3517,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1089 70),Z4071,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1848 100),Z2623⟩,⟨⟨Z478,Z3737,Z478,Z478⟩,Z1269,Z2045,(R u117 Z2788 117)⟩,⟨⟨(R u70 Z664 70),Z3904,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,Z2303,(R u121 Z2942 121)⟩,⟨⟨Z852,Z3985,Z852,Z852⟩,(R u127 Z1575 127),(R Z2430 u107 107),Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z4011,Z905,Z905⟩,Z1661,(R Z2486 u108 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3579,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),Z4121,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1920 6),Z2674⟩,⟨⟨(R u44 Z540 44),Z3792,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1322,(R u121 Z2109 121),Z2839⟩,⟨⟨(R u71 Z714 71),Z3928,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),Z2336,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3415,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z955,(R Z4033 u84 84),Z955,Z955⟩,(R u100 Z1721 100),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u65 Z405 65),Z3620,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u32 Z1178 32),Z4143,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1958,(R u117 Z2736 117)⟩,⟨⟨Z596,Z3839,Z596,Z596⟩,Z1371,(R (R Z2166 u108 108) u122 122),Z2882⟩,⟨⟨(R u32 Z758 32),Z3949,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1494 32),Z2363,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3495,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u117 Z1048 117),Z4055,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u100 Z1778 100),(R Z2588 u122 122)⟩,⟨⟨Z453,Z3691,Z453,Z453⟩,(R u57 Z1235 57),(R u71 Z1999 71),Z2770⟩,⟨⟨Z633,Z3876,Z633,Z633⟩,(R u32 Z1387 32),(R u44 Z2236 44),Z2909⟩,⟨⟨(R u65 Z821 65),Z3971,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1531 u96 96),Z2383,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3524,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1097 70),Z4079,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1852,Z2641⟩,⟨⟨Z490,Z3743,Z490,Z490⟩,(R Z1292 u58 58),(R u100 Z2054 100),Z2793⟩,⟨⟨(R u70 Z673 70),Z3908,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1427 u84 84) u96 96),Z2309,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z860,Z3993,Z860,Z860⟩,(R Z1581 u96 96),Z2444,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z4017,Z916,Z916⟩,(R u65 Z1676 65),(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3595,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),(R Z4126 u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1925 6),(R u100 Z2679 100)⟩,⟨⟨Z559,Z3823,Z559,Z559⟩,(R Z1344 u59 59),Z2124,(R u117 Z2844 117)⟩,⟨⟨(R u71 Z723 71),Z3934,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2343,Z3178⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3441,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,(R Z4039 u84 84),Z975,Z975⟩,(R u100 Z1730 100),Z2554⟩,⟨⟨(R u65 Z412 65),Z3633,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R (R Z1210 u84 84) u96 96),Z4149,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u7 Z1968 7),(R u117 Z2745 117)⟩,⟨⟨Z609,Z3858,Z609,Z609⟩,Z1375,(R u44 Z2172 44),Z2890⟩,⟨⟨Z778,Z3957,Z778,Z778⟩,Z1500,Z2368,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3503,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1067 6),Z4060,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1828 100),(R Z2593 u122 122)⟩,⟨⟨Z460,Z3710,Z460,Z460⟩,(R u121 Z1251 121),(R u71 Z2004 71),(R u117 Z2780 117)⟩,⟨⟨(R u6 Z644 6),Z3881,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,Z2280,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z830 65),Z3975,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1536 32),Z2395,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3559,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),Z4083,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1880,Z2646⟩,⟨⟨Z501,Z3762,Z501,Z501⟩,Z1296,(R u57 Z2070 57),Z2805⟩,⟨⟨(R u70 Z679 70),Z3912,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1452,Z2320,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z870,Z3997,Z870,Z870⟩,(R (R u32 Z1609 32) u64 64),(R Z2459 u64 64),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3384,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z4023,Z937,Z937⟩,(R u65 Z1684 65),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z376 1),Z3610,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1155 71),Z4132,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1941 70),(R u100 Z2687 100)⟩,⟨⟨(R Z576 u108 108),Z3827,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1349,(R u44 Z2132 44),(R u127 Z2849 127)⟩,⟨⟨(R u71 Z730 71),Z3941,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1484 32),Z2351,(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z141,Z3462,Z141,Z141⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4044 u84 84),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1744,(R Z2567 u58 58)⟩,⟨⟨Z427,Z3644,Z427,Z427⟩,⟨(R u57 Z1220 57),Z4155,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1976 7),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z616,Z3862,Z616,Z616⟩,Z1379,(R Z2196 u59 59),Z2897⟩,⟨⟨(R Z791 u96 96),Z3961,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1514,Z2374,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3509,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1076 6),(R Z4067 u107 107),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1841 100),(R Z2615 u59 59)⟩,⟨⟨Z469,Z3721,Z469,Z469⟩,(R u121 Z1258 121),Z2025,(R u117 Z2784 117)⟩,⟨⟨(R u6 Z651 6),Z3900,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,Z2298,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z840,(R Z3981 u84 84),Z840,Z840⟩,(R Z1560 u63 63),(R u127 Z2416 127),(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3568,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1116 7),Z4088,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1889,Z2651⟩,⟨⟨(R Z525 u107 107),Z3778,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1307,(R u57 Z2078 57),(R (R Z2830 u53 53) u63 63)⟩,⟨⟨(R u7 Z691 7),(R Z3920 u107 107),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,(R Z2327 u125 125),Z3083⟩,⟨⟨Z889,Z4001,Z889,Z889⟩,(R (R u32 Z1613 32) u64 64),Z2470,Z3331⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471393 ok2471393)
