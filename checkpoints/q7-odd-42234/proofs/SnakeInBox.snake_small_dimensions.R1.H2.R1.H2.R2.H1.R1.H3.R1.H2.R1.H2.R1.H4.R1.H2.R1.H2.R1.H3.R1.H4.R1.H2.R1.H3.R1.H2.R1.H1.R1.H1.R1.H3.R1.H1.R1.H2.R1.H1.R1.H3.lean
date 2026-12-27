import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s1047691 : Store4 := (node (node (node (node (node (lf 1097860) (lf 140203907735727) (lf 1097860) (lf 1097860)) (node (lf 88521290514576) (lf 3383707) (lf 88521290514576) (lf 88521290514576)) (node (lf 136901614182553) (lf 3252619) (lf 136901614182553) (lf 136901614182553)) (node (lf 5973385241) (lf 11274879016) (lf 5973385241) (lf 5973385241))) (node (node (lf 1679533) (lf 24831279222) (lf 1679533) (lf 1679533)) (node (lf 15906218149) (lf 3391797) (lf 15906218149) (lf 15906218149)) (node (lf 1135011022027194524) (lf 3383707) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 8523604059) (lf 688200) (lf 8523604059) (lf 8523604059))) (node (node (lf 1237015) (lf 140754200363224) (lf 1237015) (lf 1237015)) (node (lf 103366442524820) (lf 3457353) (lf 103366442524820) (lf 103366442524820)) (node (lf 1613893) (lf 15436128358) (lf 1613893) (lf 1613893)) (lf 127558718357668)) (node (node (lf 10805813403) (lf 14093884496544902529086) (lf 10805813403) (lf 10805813403)) (node (lf 31339772715033) (lf 3457381) (lf 31339772715033) (lf 31339772715033)) (node (lf 7449862223) (lf 15436144742) (lf 7449862223) (lf 7449862223)) (lf 136905372803241))) (node (node (node (lf 1613957) (lf 1657386792662171728) (lf 1613957) (lf 1613957)) (node (lf 1035923583082487942) (lf 3244303) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12617998490) (lf 3449251) (lf 12617998490) (lf 12617998490)) (node (lf 8120901657) (lf 100067638165556) (lf 8120901657) (lf 8120901657))) (node (node (lf 1433735) (lf 8523800679) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 3359031) (lf 12819226791) (lf 12819226791)) (node (lf 69823216672799) (lf 1106053) (lf 69823216672799) (lf 69823216672799)) (node (lf 139652943691934) (lf 15301640282) (lf 139652943691934) (lf 139652943691934))) (node (node (lf 12282224791) (lf 8389615707) (lf 12282224791) (lf 12282224791)) (node (lf 1396180759832100919) (lf 3473749) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 44535120453701) (lf 17046741118) (lf 44535120453701) (lf 44535120453701)) (lf 196820501119079)) (node (node (lf 14832345237) (lf 140754602934462) (lf 14832345237) (lf 14832345237)) (node (lf 31339638497305) (lf 3408231) (lf 31339638497305) (lf 31339638497305)) (node (lf 114912791199888) (lf 17046757502) (lf 114912791199888) (lf 114912791199888)) (lf 8389501029))) (node (node (node (lf 1630343) (lf 132507192107241) (lf 1630343) (lf 1630343)) (node (lf 1333096279248805896) (lf 3473689) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 8389107765) (lf 3375485) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 12483739702) (lf 6241869909) (lf 6241869909))) (node (node (lf 663569) (lf 206716307161144) (lf 663569) (lf 663569)) (node (lf 797232803100295312) (lf 3522871) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 140200551833775) (lf 11275378728) (lf 140200551833775) (lf 140200551833775)) (lf 1585317652275527712)) (node (node (lf 84628054252200188107194376) (lf 1711436586065690716) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 104465954168982) (lf 3375457) (lf 104465954168982) (lf 104465954168982)) (node (lf 7315529805) (lf 11275395112) (lf 7315529805) (lf 7315529805)) (lf 132506789404901)) (node (node (lf 10805829783) (lf 141304358969585) (lf 10805829783) (lf 10805829783)) (node (lf 101717107974313) (lf 3375473) (lf 101717107974313) (lf 101717107974313)) (node (lf 1531272257522401300) (lf 1523857) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 139104396091565))) (node (node (node (lf 1679505) (lf 9445818464107210014896) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 3424553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 139100906021021) (lf 3473789) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718556749) (lf 125356540198966) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 1220629) (lf 141303956185305) (lf 1220629) (lf 1220629)) (node (lf 169328817668149) (lf 3522881) (lf 169328817668149) (lf 169328817668149)) (node (lf 1441185969646010416) (lf 1089608) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 23891583044)) (node (node (lf 7969822190145161576584) (lf 140754468831452) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3825655861) (lf 3514795) (lf 3825655861) (lf 3825655861)) (node (lf 15906513101) (lf 1105992) (lf 15906513101) (lf 15906513101)) (lf 136904835915945)) (node (node (lf 12819095703) (lf 3449251) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297257) (lf 3359091) (lf 136901614297257) (lf 136901614297257)) (node (lf 122060287819926) (lf 10201137176) (lf 122060287819926) (lf 122060287819926)) (lf 69826572574823)))) (node (node (node (node (lf 1122437) (lf 140203773452495) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 3178765) (lf 125906229469349) (lf 125906229469349)) (node (lf 833265998702641304) (lf 3375481) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 48933972287513) (lf 11274977320) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 918828892453732484) (lf 8523817079) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879702695) (lf 3424565) (lf 11879702695) (lf 11879702695)) (node (lf 1564735) (lf 3408255) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 737352) (lf 8523603999) (lf 8523603999))) (node (node (lf 152834129723415) (lf 140754200363192) (lf 152834129723415) (lf 152834129723415)) (node (lf 101167217803412) (lf 3375445) (lf 101167217803412) (lf 101167217803412)) (node (lf 55531042054213) (lf 16107217008) (lf 55531042054213) (lf 55531042054213)) (lf 129757741613220)) (node (node (lf 14832345243) (lf 14093884496544902398014) (lf 14832345243) (lf 14832345243)) (node (lf 3825639465) (lf 3506533) (lf 3825639465) (lf 3825639465)) (node (lf 7583965263) (lf 16107233392) (lf 7583965263) (lf 7583965263)) (lf 1941613))) (node (node (node (lf 1122439) (lf 1657386792662171696) (lf 1122439) (lf 1122439)) (node (lf 1035927981531652230) (lf 3227927) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12752216218) (lf 3473785) (lf 12752216218) (lf 12752216218)) (node (lf 16711884953) (lf 12483723316) (lf 16711884953) (lf 16711884953))) (node (node (lf 1695879) (lf 8523800631) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 3408183) (lf 16040452263) (lf 16040452263)) (node (lf 140200551866551) (lf 1089553) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585318752055656528) (lf 126459138850916) (lf 1585318752055656528) (lf 1585318752055656528))) (node (node (lf 1253401) (lf 1040507) (lf 1253401) (lf 1253401)) (node (lf 11437512784544570728470) (lf 3490133) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 48933166964805) (lf 1105937) (lf 48933166964805) (lf 48933166964805)) (lf 196820501061702)) (node (node (lf 14832607389) (lf 140203706269886) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119913) (lf 3424615) (lf 66524279119913) (lf 66524279119913)) (node (lf 51132995510293) (lf 10201735192) (lf 51132995510293) (lf 51132995510293)) (lf 68727060930637))) (node (node (node (lf 40134926082057) (lf 132507192107217) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 3490073) (lf 101716705222821) (lf 101716705222821)) (node (lf 8389107741) (lf 3391869) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 12214403126) (lf 8389369947) (lf 8389369947))) (node (node (lf 1319057) (lf 1693419988264353848) (lf 1319057) (lf 1319057)) (node (lf 1080961229026328720) (lf 3408193) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 140200551833759) (lf 12080685108) (lf 140200551833759) (lf 140200551833759)) (lf 195720318328900)) (node (node (lf 6789122479188201341064) (lf 1711436586065690684) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101167352037526) (lf 3408225) (lf 101167352037526) (lf 101167352037526)) (node (lf 7315628109) (lf 12080701492) (lf 7315628109) (lf 7315628109)) (lf 136904835916005)) (node (node (lf 12819112095) (lf 141304224751857) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974297) (lf 3408241) (lf 101717107974297) (lf 101717107974297)) (node (lf 12544200349672429617172) (lf 1187912) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1135039063399170220))) (node (node (node (lf 1286277) (lf 9445818464107209818288) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 3506473) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 139100905971885) (lf 3506557) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725718556701) (lf 1523784) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 46732801155093) (lf 141303956185273) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387141674337476628) (lf 3547567) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1441185969646010400) (lf 1089620) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 195720318328900)) (node (node (lf 7969822190145161560200) (lf 140754468831420) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339772813353) (lf 3539297) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832738501) (lf 1106004) (lf 14832738501) (lf 14832738501)) (lf 136905372803301)) (node (node (lf 1318945) (lf 3482023) (lf 1318945) (lf 1318945)) (node (lf 136901614297241) (lf 3391859) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777753) (lf 125354526933016) (lf 1777753) (lf 1777753)) (lf 8523735143)))) (node (node (node (node (lf 1220741) (lf 140203773452463) (lf 1220741) (lf 1220741)) (node (lf 810742502202318980) (lf 3195149) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12752224443) (lf 3408249) (lf 12752224443) (lf 12752224443)) (node (lf 66526426865689) (lf 11275026472) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 148439304486928) (lf 8121147495) (lf 148439304486928) (lf 148439304486928)) (node (lf 12819243183) (lf 3473717) (lf 12819243183) (lf 12819243183)) (node (lf 4228309023) (lf 3441023) (lf 4228309023) (lf 4228309023)) (node (lf 17114587343) (lf 15435874376) (lf 17114587343) (lf 17114587343))) (node (node (lf 10671562903) (lf 140754200232120) (lf 10671562903) (lf 10671562903)) (node (lf 103366241058964) (lf 3391829) (lf 103366241058964) (lf 103366241058964)) (node (lf 13691822212) (lf 16644087928) (lf 13691822212) (lf 13691822212)) (lf 1062977070777794724)) (node (node (lf 12684894365) (lf 140754603065566) (lf 12684894365) (lf 12684894365)) (node (lf 3825639449) (lf 3539301) (lf 3825639449) (lf 3825639449)) (node (lf 7583965261) (lf 16644104312) (lf 7583965261) (lf 7583965261)) (lf 7584194661))) (node (node (node (lf 1237127) (lf 1657386792661942320) (lf 1237127) (lf 1237127)) (node (lf 162731479400489) (lf 3408153) (lf 162731479400489) (lf 162731479400489)) (node (lf 1548349) (lf 3539321) (lf 1548349) (lf 1548349)) (node (lf 12765696389844770185242) (lf 12080283700) (lf 12765696389844770185242) (lf 12765696389844770185242))) (node (node (lf 1433759) (lf 7986798647) (lf 1433759) (lf 1433759)) (node (lf 7583703081) (lf 3424567) (lf 7583703081) (lf 7583703081)) (node (lf 140200551866543) (lf 1187973) (lf 140200551866543) (lf 140200551866543)) (lf 1585318752055656480)) (node (node (lf 84628054252200188107210772) (lf 8523833435) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105015642742935) (lf 3539285) (lf 105015642742935) (lf 105015642742935)) (node (lf 12101460473106039095304) (lf 1187975) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 127558852591782)) (node (node (lf 6375858207) (lf 141304359002361) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119897) (lf 3457383) (lf 66524279119897) (lf 66524279119897)) (node (lf 1531274456747122756) (lf 12080783412) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 139104396091621))) (node (node (node (lf 147339658625040) (lf 132507057856721) (lf 147339658625040) (lf 147339658625040)) (node (lf 6789194545579406164104) (lf 3162395) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 139100906021045) (lf 3416479) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605909) (lf 12214501430) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1450129) (lf 1693419988264353848) (lf 1450129) (lf 1450129)) (node (lf 1482805) (lf 3440961) (lf 1482805) (lf 1482805)) (node (lf 860289795624386718) (lf 12214902838) (lf 860289795624386718) (lf 860289795624386718)) (lf 23891640421)) (node (node (lf 7969714099905612644488) (lf 1711436586065559612) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104465886920854) (lf 3440993) (lf 104465886920854) (lf 104465886920854)) (node (lf 14027432133) (lf 12214919222) (lf 14027432133) (lf 14027432133)) (lf 128108608659625)) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297269) (lf 3457393) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967054535) (lf 1187924) (lf 14967054535) (lf 14967054535)) (lf 1957999))) (node (node (node (lf 1417349) (lf 9445818464106941382832) (lf 1417349) (lf 1417349)) (node (lf 11879686309) (lf 3522857) (lf 11879686309) (lf 11879686309)) (node (lf 139100905971869) (lf 3539325) (lf 139100905971869) (lf 139100905971869)) (node (lf 14832730268) (lf 1523796) (lf 14832730268) (lf 14832730268))) (node (node (lf 46732801187861) (lf 141303956054201) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328549208084) (lf 3408201) (lf 169328549208084) (lf 169328549208084)) (node (lf 1441185969377509408) (lf 1089626) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 129757943210180)) (node (node (lf 155033153011739) (lf 140754468700348) (lf 155033153011739) (lf 155033153011739)) (node (lf 3825655849) (lf 3375461) (lf 3825655849) (lf 3825655849)) (node (lf 15906480325) (lf 1106010) (lf 15906480325) (lf 15906480325)) (lf 132506789388457)) (node (node (lf 270367) (lf 3514795) (lf 270367) (lf 270367)) (node (lf 136901614280873) (lf 3473779) (lf 136901614280873) (lf 136901614280873)) (node (lf 5973385289) (lf 100066832859176) (lf 5973385289) (lf 5973385289)) (lf 140203907735783)))) (node (node (node (node (lf 1351813) (lf 1974385) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 3211535) (lf 127005875314855) (lf 127005875314855)) (node (lf 104466222637210) (lf 3424633) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901705) (lf 126455112319016) (lf 8120901705) (lf 8120901705))) (node (node (lf 1302663) (lf 8121147447) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 3522869) (lf 16040468655) (lf 16040468655)) (node (lf 8523341879) (lf 3506559) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 15435874388) (lf 17114587295) (lf 17114587295))) (node (node (lf 12282175639) (lf 1024123) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 3424597) (lf 1499191) (lf 1499191)) (node (lf 126457663250566) (lf 16912523388) (lf 126457663250566) (lf 126457663250566)) (lf 1892455)) (node (node (lf 12684861589) (lf 140754603065534) (lf 12684861589) (lf 12684861589)) (node (lf 8120639541) (lf 3359079) (lf 8120639541) (lf 8120639541)) (node (lf 7583965257) (lf 16912539772) (lf 7583965257) (lf 7583965257)) (lf 8389533805))) (node (node (node (lf 1368199) (lf 1657386792527724592) (lf 1368199) (lf 1368199)) (node (lf 1333096279248805896) (lf 3424537) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 4094074909) (lf 3187075) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 126455917625396) (lf 1810525) (lf 1810525))) (node (node (lf 927837191354318982) (lf 206716307161176) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030849705) (lf 3473719) (lf 132503030849705) (lf 132503030849705)) (node (lf 140200551866527) (lf 10201636888) (lf 140200551866527) (lf 140200551866527)) (lf 1585318751787155488)) (node (node (lf 84628054252196339615170568) (lf 1007707) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 104465954168998) (lf 3391835) (lf 104465954168998) (lf 104465954168998)) (node (lf 12101460473106039078920) (lf 10201653272) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1071984270166769830)) (node (node (lf 10805829787) (lf 141304359002353) (lf 10805829787) (lf 10805829787)) (node (lf 3825541145) (lf 3539303) (lf 3825541145) (lf 3825541145)) (node (lf 1531274456747122708) (lf 12215001142) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 139104396091597))) (node (node (node (lf 1286289) (lf 9445818464107210014928) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 3375401) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 139100906021037) (lf 3441021) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389369941) (lf 12214550582) (lf 8389369941) (lf 8389369941))) (node (node (lf 1712273) (lf 206716306915384) (lf 1712273) (lf 1712273)) (node (lf 1387141674337476628) (lf 3506497) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 4228358193) (lf 1523845) (lf 4228358193) (lf 4228358193)) (lf 195720318328900)) (node (node (lf 7969822186296669536392) (lf 141304224653501) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1515577) (lf 3490145) (lf 1515577) (lf 1515577)) (node (lf 14832771277) (lf 1523847) (lf 14832771277) (lf 14832771277)) (lf 136905372803303)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (node (lf 101717107875993) (lf 3482023) (lf 101717107875993) (lf 101717107875993)) (node (lf 14967054487) (lf 15302008932) (lf 14967054487) (lf 14967054487)) (lf 7584211047))) (node (node (node (lf 1679493) (lf 9445818463007429755056) (lf 1679493) (lf 1679493)) (node (lf 15906250925) (lf 3375413) (lf 15906250925) (lf 15906250925)) (node (lf 851282596235411612) (lf 3359103) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1826911) (lf 15302344804) (lf 1826911) (lf 1826911))) (node (node (lf 98966516703364) (lf 136904835801273) (lf 98966516703364) (lf 98966516703364)) (node (lf 1387141674337476628) (lf 3424585) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1441184869865881632) (lf 15301910628) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 129757943210148)) (node (node (lf 10604478619) (lf 14093884496544902529118) (lf 10604478619) (lf 10604478619)) (node (lf 8120639543) (lf 3391845) (lf 8120639543) (lf 8120639543)) (node (lf 6375989319) (lf 15301927012) (lf 6375989319) (lf 6375989319)) (lf 136904835899561)) (node (node (lf 270361) (lf 3547567) (lf 270361) (lf 270361)) (node (lf 136901614280857) (lf 3506547) (lf 136901614280857) (lf 136901614280857)) (node (lf 8120901717) (lf 12483625000) (lf 8120901717) (lf 8120901717)) (lf 140203907735759)))))
set_option maxRecDepth 524288 in
private def p1047691 : Prog := (q (q (ReplayFast.packedGroup 6 0x7bc0dd821b03c604bc04980a9026a008c1a0838f074a07c408e825d031e01ac1d3402384e2005c1528093025e01e410080a5026207bc09a81bb0436078c011822d07120cd41c981f1023a09740c7839500d7050c0be8310804709c400b82a5025e01e410080a5026207bc09a81bb0436078c0118393072e08541ca402384e2005c152812f00f2080405281ef026a0dfc06e8079014a0804138801704ca0a940f781bb0436078c0cf81230126032415482ab055e0c8418a82f705ba0b4417d82ed0396045c011833b03c607c4035825d031e0e840db814b029206aa08bc1bf0366050c1d14079802e0a9409780a904e200bc0d3813300f2099405b814702f2062c08b811f026b076c1cf411f84e2024c08f80170486040c0ba811a823f078412180fd0666000208bc2a5002e09c40978093022e078412180fd0715045e1528017005e069c0548079028e05e40c5817b026604bc1ce801704e2024c152802f034e099408b811e82370fbc10f811b0161047e13d83c8822f09c40c782b904ba008c1088243020604740f881910679024e05a80a904e204d414f832906be076c0f6824304b20fbc035815b023e045c0ce821302ae0214049821e853f0a9400b8271079e02a409a82a5002e04bc08f83ef02eb07b41cf40a9854a005c13881fd081e0f7c0eb8267034e05d40e7800f015104d61528271002e04d40f1825907de063c086811f05920a9c1b0835906ba0d6c14f814303c2090c12080f902f60d540b6822d059606fc16c82fe826b0a941388017026a0b2415382bb001a003c20942c9840204b413342bb836a0a9a152c1a5077d09ee0a1839a836b0d841ac835d06b609ec1aa413584e2047c1f781ed03c609740c7839f036a0b8417b82c9073a0e6c0be83f0823f04d4035811f0042067214fc35906d60d4208fc13500d602d408f421383b6071209ac271002e04d40ff8201057207b410884150486090406b818b04260a941af82ba842710540fe810d04260a941d583a906f608b401d81bf053e02ea109c415054a0e6205bc213016d04d600b827104ca099c0d281a705fa090c120818b059a03e409a80a503df086410e81ef02d10b3605a82cd02050bf6138801704ce09940d281a703ae076c0f081bb05fa0b36063813105990dae07183f706b50bf6091810d026a029410d81e305fa0eac1cc83a9045a06fc06c83f285fb0bf4071841685fb0df41c38381070a0e0c13dc22d042b050c0df81b304f60bf20ddc215016f05a40ab8258802f0dc4138801704ba043415c81e307c20ddc08a836d06de0844121824101ae062c1b9837506d606ec01d80b686df0f841bb827104ce04ac1b780d9082d0a9e017812f054d0b361ab8391057700bc09982a7834e09a2152c26f0572084412180d70482078c08682a702860a940d942a782f604341bc803b01760a9c1d182bb03220b340b74417854a06d220ac33b057207c408c839c871b0d841a08000854b0a9405c4023857209741c6833b004507e60fc81c8879305b41e481b8882704ac06a441184da0992163c309058d0a3e184828e857f0c2415f42b185760ac21a6c32d069a0002207c26f03fa0992206c1150269102e11681c885eb0bdc17a43e183da00dc01a827303b6087a0eac1d503810a261f0816e804b0a2401243fb862a0bec0df42d785b20b5a13bc2770626091c1fd440983ca06d2203c12b02090ffe06c83ff080509e613c82a30171101612383e28807091c12a440185d2088613b82fb04410ffe18e83d101710ff619082f087f7079c12843f982460322154c2a905ce03240e4812303ea099a1f2c18b07c90ab618482ac85d70c2417543f781720f3615283c0864f0c9c1e6816c87eb0a0416143f381920bec18a82aa858b0b1413b82d303590fc60a1816c8797050c1e543e781fa090a00cc3e7046d005e00c801703390fbe137825a857309bc12c427f84fe0ae2107c167041d0ee6112822e86e70dcc0a18374850b0a14012407d80fa049409e428383f6072211ac3b904690056141801487db00ec05e43eb807605ba1f4c143036503b6076823287cf0c1413b82df03690f8e0888254862306cc1e4816c82b7056c0a240e981d2004c02842f986220a0614082f904410b8e12683e285830bdc160427d859606ec13e82e287cb03fc12240b7854a02da1f1c22b024e098a048c0ad0121008e08e811b03de008a1f0c2cd07a202da1d7c3e102e50a7613f829c85330c2414c40bf817e0ebc12a43cb87960f020f8c1ef03e10ebe1d782a2879f099c1e78268815302a401743e1858e06c413c82d487bf075c12043dd85660a8618a82a0857b0af4187c31505bd07c60f8802285270b64149430784f20c1a14ac30f05290f6e113823282c3098c0b0826087b30454083429f853e0c8417c43d783fa099a1eac31506250f4e0d0826287a309fc15343cf834e080401743cd84fa0b2a1e5c17107930b8417b82c8878f0c5416242a584f60a9218fc321063d0ef61de82a0878b03d406943c386420b9a1e0c143037106fe127822082bb07040df815d02890eb61dc83ac825f04bc096802e877f07fc1378264877b0c54182428785ee0bb213dc27b05c10a161438275802a09d414243bb83ee07221dcc30504ee0a8405c43b781920c0c1dac32105510ece088825287630a1c01243af84f20c5a1d6c2250461) (ReplayFast.packedGroup 6 0x5d402bc07f00ae04ea065c0df02e901d619a80cb044e08b4115834506820d2403a834304e20f7a03ac0250666001400383350196089c1a280c5021a030c07e814901fe055c1168341015a06ac19d80d900ea0ce2082c005000e045406240cb804a0ccc0028007028e0314086811502ea064c201802506660cd40658147000a001c0628115067605d40c9810d0186049c1a4812301b20c5c18d831d060e0b5c13f8231068a03f407f814902ae06ac03f8181015a06b41a1819f04e209a2065c0d90195037e08a833681b3009419980d70369032e0128333000a001c10082ad05620ad41868231068a030c06280ff021a086c0ab40b5832a092412a40758026060c15b82d7056a0afc147807f00a2015c0ba80750002059c0fd807782d606c203ac27307bd015e159804b87aa064c2014045832a05ba017c1670419009619b833500960cbc017818b02d2089c0bd8025067603641198305078e0ce405a801d00360024003804500ea01dc0a2819102da050c19f8057024e0d2413481050242095c0e1405780960cbc017818b02d205ec19a822701b2097a022c33501b2012c197802f031605a4113817b04660c0c1da83f9021500be012804b065e0114001800500aa01cc037810b066d0096017834904960cd40178349024e012c06c8025066a00bc1a481270456006c019804b065e0364002800300aa010406582ad064a04a4131402584560cbc195817b031605a41198303063e0ed406f8161004900be02b81a5005e006c0dd8147025a042a02bc189066a080c00d801f00ae0434083811b033a0d1208dc33b066a03640bf825e80af0cd40c48203003600cc06c805702460a0c135816902360eb41c6405780960cbc19a80d9000a000c02b80cb008201540bd818b0469015e15682b1056a0c3409c805702d208cc0c2c17f034d015e0c5801700ae000408081848407089c11683450682046c208418982ea044419a833b032e0ffa08dc2030409041e0918105028d02ee09180ba81db0acc1ea83e28177041c0a3404b809605a419a822701b206240768303076a032419a81470246012c0b4822701b20cec08d80ba817b044401d819703020a22025c335009605d408880d904f20c5c0c984048097012c19c82830676060401d807f066a0364108810d0472097412d818f03c602f41a181ed067e050c13e8172817b059c05e81b0847309cc11c823d000201c40a480ad01d204f414982b680970cec025826d0692060401d807f048202f40d681298342051205ec33501b20b5409480bc848306440a2404b85060cec0c0803b00fe012c19a80d9016a09ec1228241067e040c0f080010672050c0b3821102660eba141c3350036048c0938147069209b41418268833b09b40ce825c850706ec085427b848a09040ef810282e7060c0b9417d82fa056a0f9c1f303890776004800703ba0712128c3ed067506660cc825084eb06d4199426582ce056a102c205005d097e1db823283d307a419f4235846a05a2100c0c9066907fe10081ff005d015e00d80050006015a051c339079a02f2038c01d0006001c04b809b0146020202dc1010489011e0028003008d015e02d805700e200ca0c2c0ad029105c60c881ee8213018c084415f861e0bca036c27502be01b41d84087810e03e404b40bb830a00ec07683bd0175058e01d817081df03bc03f813c806300c40b1421b80fe04ea10ac2d70359011e02380568267063c086825c8087062c0994025819600940214173828605ca108c03b02620f7405d41fb8026053a0fcc1d3038107be0c083ea814307040de80a10109072e02380d0839307ec110832304bd06fe056820e826703ec1224025826600920b2c1e304b1058e0b28163050906ee03b805e836f08a414141b5800e00140614193832605120d5c07f01de04fa000c3430001069e19d81a683470cd40d14175868e05d20b4c34502d105761a4815c82b70ce40ad4159866605620abc32f02ad052e19f814a82930cc40a44147866e051a0a2c33d028900be196802e826b0cac09a400b8006002a017c329005d00061b18000834f0d6c00041a386aa00020bac367000105a61b2800082bb0da4000415b86b200020acc3530001055e1a7800082970d7c000414986a200020a3c357000105161ae8000826b0d2c000402980520002013c027000100460088000801f003c000400b80160002015c02b00010036006800082670c04145411f862a0b3a06fc22b023d00de06f83da804700dc01140b1806e05a201fc005007d00d601a80b0816700240a24081806a02ca019c0330101022e007808a8113003c0444085800e0212098c07f01ca04ea097c0770215045e08b823282530c241514117822e0c1208fc1290346098a08ec305062a0b7c204411b821a041208bc3150626094a06ec3fd05cd02de105825307aa0bca054c22903f1024e0b381f703ce082203cc15d00120702011c15902d1005e054809300460034007802700520d4c1e28017081a0fbc0f181ed036a0d7a00bc02301260d4c1388267002e08441f7811506ad005e138826703ea02a40118361001a003c0498353078a0d54116806b03920ba418a82fb05be005c15280b70052046c1ad81e303da045c1af406b83c20f9a011c2a5002e09c41e782a504e2005c03c8201014a07bc0f08079014a08041388017054a)) (q (ReplayFast.packedGroup 6 0x4e2040c1eb033101d60e98074809b075c026407980f202840428021016501360fe804c80eb003c0e6404382ba010c1c6402b800200ac0ad4073843e085c053803480a3003c0284071801e003420981a2804708740118218805307dc014403180620832037c047045d007e037801e80c7003c00680d280c3020c07e809b012e02bc045405f85f20f8a02ec3f502d9015e15e81fa808f089c02381a2802b005414a805c808f088c023815c80a7087410b809f0069011e023812b028d014604c8097013a0202027c0ad01dd00761a6801c80130d34004404d801e00440e7404b81b608b40dc82dd05ca0ed414e83d10192023409b80b88093060403f82c503dd011e007800d01a9010e114824b039101060a98151036100de0d082e280530794014402f8226066c12a402d828206f2015c093032e09dc179402982ce08240af8024804f06541e4402583ca0fa200fc06100bd007612e825902320022001c0030051006e0018026801b000c0064019800600aa007c003001d004600180108013000c0f8400780c6017a001c003000b05f40d34003804a000c0028007065e03ec0b48237060a00241a4822304960882004c025000a001c19780f3028e007c1a0801d003604ac004834307ae09bc09084068013002419f8025000a001c19780fb02d2000c08e8236800f00b41998037000e00b41998005004a000c07a81690012006419f4007800e05d2016c1a7000600ec00480a3067d007e0028003004a007c07c80f701e205a40ab815907720c141508250803f0cdc0a28025003e048c0958349049a08a4110832307a5007e00d81c7003e017c085401f804a00b402480ca800f00240f44005867200140b4833b0006002419f8237005e0c12002c007000a0cba003c007069206d40ac80250676000c03a80d1017a05d4136824502ee09a2003c1b502b2009419d800702ea007c121800502ae0104068812302b6002419f807f0076050c02180e90662012c0f0838d0002059c05483af05de063c13f825d021a04c2021c03b051a0a3c1e382b502e604cc098404180fe00ec004833f00060104026828d061e0f1c19c814302e6063c0b281b2805f0c3c1e0401f800e05d41398001036a0564012833b000600140ab803b00fe007c16a82db051e0bac13f804d00820344091813d015202b41a0804b0661007e002815700fe001c0ba82730002007c120833a803f09940d84007836a056419d8003000a02f40ab4005800a0092001c0d7036a056400180e502ad000e01783450006007a002c18b008d000e06b81b502b2009400d80050006038c198804f000d007e06b8042800f00740018007012a025c0f0801e809f033402980730065012e0128003000e0764043402f81ae0014003802e8087072c012402f81ce030c199401f814a0202004c009000e012c1a2801f005e0d0c0f68212805f012c1a28043071a0024003820703ee013c0e281e300a201c40174051800e002402781c503c6012c1a28043071a07dc01280f9005f0524056802f0415013e02583450086077c19c8149071a07dc0b380ad041a00be0258345008600bc091838d03ee0094178831f028e04ac1a4824b04520982021c009000e07e2017c009000e070400f838d03ee012c1a2805702b200940ef8149067202b40718043011200ba021c05702b2038c056833903ee0094021802f819e035407d804102ae004c19d81830076013c14882f5005d010e02b815901c602b401280ab00a2010c07d81570026023c14b83c3036e099c1a4405183ee09b41a48167036e03741064043848a05ec02b815901c6009402181570676004c01d807f011e03a4149829a803f012c1a28009000e007c1a181db0381007e0258345040e007c0e9838d00a205240ba81e700ae05640fb8247015a044405b4057804a001400380f50185007e00e8009003e001c0f94051804a03e40ef8070809701441a080070012070419c81d10386012c0a481e30002015c0c3823706160bd40df40518096052402b8225018a0004118805106150316112804b0292015c0048005000e070c0f181ed02ea091c118830507aa094c1d9810d018a0cca065c08901a901d6012812b066d015e06b80eb04e9014614383ba8097015c0ac8051071a089407381850095015e0128005000e03c4061404b80a20e34002800704660c2c143804b021a03140ac811102ea015c0f681dc809708cc185828700a20e3402581e303ba015a025c23306160a1c028838d0096015e1dd800080a3002400381d4809707740f6805702e9009619a805102d2089c03a817b01b208cc18183b5004a032201bc105066d0096012810d020d00960288169066a01d40bd80250666051c0828175006e012c1824057848e045a028c07502f603640128333066a001400380c3018a03f407f823d021a05240ab8057000202b40288123024e051c1a4810500fe05d4134813f0326067c03bc215056d014602b8001004a0ccc0028007018603fc0ab80fd02920314086807502f6036419d833900fe004c0b3813b056a0adc14782bf05ae014403b814e80af00941998005000e031406f834901960cd409380250666001400380c301fe055c062810d01b2015a06fc075000a001c0128333018608f406f8123028e099c134812f03fd037e0128333000a001c06180ff02ae031408680d9002e) (q (ReplayFast.packedGroup 5 0x240008005028a06440058149001f0384011400b801e00240058050801f001c004800102b6059c0c58157034e001411f823d00fe003c0a2814903220f9c0d8815905aa0b1c0b8400f81ae001c0c5815702b6069c0048001000a0904011400d80c6001c0c58157034e003400783c502b200ec004800102b6059c002813501f2052403f80ad002603a4148828f05ea0b0415a82d5041e05340d5804f035e0104087806c800f005c00a800700e2051a00ac011001a05e400b8145034e06440cf8005001609141368175002a06b403d807f00b2055a00ac2490322001416a82d3058e0f5402280b507c600e408680c102b1001e00880170012069c007800704da08ec0ba81cd00560e32003c011001a05e40a281a70322067c003805b01fa055c0248158800f035c0638011001a05e40048001028a069c0c8819f000a002c0a480ad002a05d40038103003e015403d80770039007e01f806900ce097200ec07b0066007c09e80650175001e0048001015a00440068179028a069c0c8819f000a0f940ab807f035a0b6c13f804f027e048c0a3810d07b2001c12e4015801200040568011001a05e400b8145034e06440cf8005026a092400e815907ca055c03f81ad05a60b6c1ea811f04fe0204017818d00fa005200ec0ad01060f8c0888123024a0c6405f826705ea00f40fa8030802f004400681a902f100260ad8005034e00840a58143028a009c010814b002e075c1c681e10292069c0a18035034605d40a3804b0012056200bc1a70042052c0a180350346001400b827304e205d40ae8193028a0c9c01b4017834e00840a58143006a068c002801d028a00b41c6822d0086057400b81750492065402e4043803a051412680210296069c0a1802d071a00d40d1822d000a014a016c03503460014026815d00d608ac12681590486040414081570586058a00ec1450042052c0d38143006a068c002801d032207d40b682c3063e0f0c01b815d009a102c1c64021806a068c008800b00ea076c1c68145005a0564030802102ea0924021822d003a07d4200840a808709c40ae81a1008500860ed827303da06f40598155004201ca016c145034e00b40c7819502ea09cc0f68258805b069c0088075028a00d40d1838d045a076c002805702ea07b4127802d00b9015e0088075028a00d40d1838d045a092402f40538322017201ac1a700c603e4006800f078a056401a81570076069c006800f078a00140ad83cb0296076c03c403581f6018a012c1430302059c02b80248047059c009807f03620b5414c8090803b014c01180b1004200d2004c273003a045412d81090011020e08880ad01da) (ReplayFast.packedGroup 2 0x3600640018005028a00040b4806f060a011c1fd40018012000400881a7000e062c0ad81570016003403a81d9029600940a4400d80160024000815b034e0e34006814903be00a40a5400d800e069c0a28191001a068c0c5815702b600240008005001d002e00681a3000e062c0ab815b034e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1047691 : (runProg 5 (evenMask 217) (s1047691,get4 s1047691 0) p1047691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  intro h17 h21 h32 h48 h52 h53 h58 h64 h96 h100 h105 h107 h112 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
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
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s1047691 := ⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z2841,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R (R Z789 u96 96) u112 112),Z3341,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,⟨Z1421,Z3854,Z1421,Z1421⟩,⟨(R u48 Z2236 48),(R Z4036 u100 100),(R u48 Z2236 48),(R u48 Z2236 48)⟩⟩,⟨⟨(R u70 Z279 70),(R (R u57 (R (R (R Z2929 u25 25) u41 41) u49 49) 57) u58 58),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1102 70),Z3564,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R Z1533 u96 96),Z3881,(R Z1533 u96 96),(R Z1533 u96 96)⟩,⟨(R u48 Z2385 48),(R (R Z4102 u100 100) u106 106),(R u48 Z2385 48),(R u48 Z2385 48)⟩⟩,⟨⟨Z474,(R (R Z3099 u122 122) u123 123),Z474,Z474⟩,⟨(R (R Z1318 u89 89) u122 122),Z3656,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,⟨Z1693,Z3928,Z1693,Z1693⟩,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),(R Z3233 u64 64),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1383,Z3780,Z1383,Z1383⟩,⟨(R u7 Z1978 7),Z3968,(R u7 Z1978 7),(R u7 Z1978 7)⟩,Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2880 u52 52) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z947 u81 81),Z3385,(R Z947 u81 81),(R Z947 u81 81)⟩,⟨(R (R (R Z1479 u85 85) u89 89) u125 125),Z3861,(R (R (R Z1479 u85 85) u89 89) u125 125),(R (R (R Z1479 u85 85) u89 89) u125 125)⟩,⟨(R u48 Z2242 48),Z4048,(R u48 Z2242 48),(R u48 Z2242 48)⟩⟩,⟨⟨(R u71 Z309 71),(R u57 Z3010 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1153 71),Z3572,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1553,Z3898,Z1553,Z1553⟩,⟨(R (R Z2432 u109 109) u112 112),(R Z4133 u109 109),(R (R Z2432 u109 109) u112 112),(R (R Z2432 u109 109) u112 112)⟩⟩,⟨⟨(R u107 Z519 107),(R u57 Z3111 57),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R (R Z1344 u19 19) u25 25),Z3712,(R (R Z1344 u19 19) u25 25),(R (R Z1344 u19 19) u25 25)⟩,⟨Z1800,Z3938,Z1800,Z1800⟩,(R (R (R Z2616 u19 19) u49 49) u52 52)⟩,⟨⟨(R u70 Z677 70),(R (R Z3260 u123 123) u125 125),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1389,Z3786,Z1389,Z1389⟩,⟨(R (R Z2059 u100 100) u112 112),Z3978,(R (R Z2059 u100 100) u112 112),(R (R Z2059 u100 100) u112 112)⟩,(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z977 u18 18) u52 52),Z3436,(R (R Z977 u18 18) u52 52),(R (R Z977 u18 18) u52 52)⟩,⟨(R u32 Z1494 32),Z3873,(R u32 Z1494 32),(R u32 Z1494 32)⟩,⟨(R u48 Z2330 48),(R Z4063 u29 29),(R u48 Z2330 48),(R u48 Z2330 48)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3074 u52 52) u58 58) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1210 u96 96),Z3579,(R Z1210 u96 96),(R Z1210 u96 96)⟩,⟨Z1578,Z3906,Z1578,Z1578⟩,(R (R u48 Z2461 48) u64 64)⟩,⟨⟨Z553,(R (R Z3179 u58 58) u64 64),Z553,Z553⟩,⟨(R (R Z1371 u89 89) u123 123),Z3758,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,⟨(R u6 Z1921 6),Z3946,(R u6 Z1921 6),(R u6 Z1921 6)⟩,Z2674⟩,⟨⟨(R u71 Z717 71),Z3295,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1403,Z3826,Z1403,Z1403⟩,⟨(R (R Z2141 u41 41) u58 58),(R Z3988 u29 29),(R (R Z2141 u41 41) u58 58),(R (R Z2141 u41 41) u58 58)⟩,Z2794⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2907,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z3510,Z1002,Z1002⟩,⟨Z1517,Z3877,Z1517,Z1517⟩,⟨Z2346,Z4070,Z2346,Z2346⟩⟩,⟨⟨Z421,Z3095,Z421,Z421⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z3619,(R (R (R Z1291 u18 18) u25 25) u58 58),(R (R (R Z1291 u18 18) u25 25) u58 58)⟩,⟨(R (R u32 Z1609 32) u64 64),(R Z3916 u100 100),(R (R u32 Z1609 32) u64 64),(R (R u32 Z1609 32) u64 64)⟩,(R (R (R (R Z2565 u18 18) u49 49) u52 52) u58 58)⟩,⟨⟨Z578,(R (R Z3205 u122 122) u125 125),Z578,Z578⟩,⟨(R u32 Z1376 32),Z3763,(R u32 Z1376 32),(R u32 Z1376 32)⟩,⟨(R u70 Z1947 70),(R Z3956 u100 100),(R u70 Z1947 70),(R u70 Z1947 70)⟩,Z2682⟩,⟨⟨(R u71 Z729 71),Z3333,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1410,Z3833,Z1410,Z1410⟩,⟨(R (R u107 Z2221 107) u123 123),(R Z4020 u100 100),(R (R u107 Z2221 107) u123 123),(R (R u107 Z2221 107) u123 123)⟩,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2849,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z3372,Z886,Z886⟩,⟨(R Z1422 u96 96),Z3858,(R Z1422 u96 96),(R Z1422 u96 96)⟩,⟨Z2238,(R Z4037 u106 106),Z2238,Z2238⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z3000 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1142 71),Z3566,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1534,Z3882,Z1534,Z1534⟩,⟨(R u48 Z2392 48),(R (R Z4104 u100 100) u109 109),(R u48 Z2392 48),(R u48 Z2392 48)⟩⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),(R (R Z3100 u122 122) u123 123),(R (R (R Z496 u3 3) u9 9) u43 43),(R (R (R Z496 u3 3) u9 9) u43 43)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3707,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,⟨Z1707,Z3932,Z1707,Z1707⟩,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z668 70),(R Z3234 u64 64),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u32 Z1386 32),Z3782,(R u32 Z1386 32),(R u32 Z1386 32)⟩,⟨(R u48 Z2019 48),Z3972,(R u48 Z2019 48),(R u48 Z2019 48)⟩,Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2881 u52 52) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z950 u81 81),Z3425,(R Z950 u81 81),(R Z950 u81 81)⟩,⟨(R (R (R Z1480 u85 85) u89 89) u125 125),Z3862,(R (R (R Z1480 u85 85) u89 89) u125 125),(R (R (R Z1480 u85 85) u89 89) u125 125)⟩,⟨(R u107 Z2259 107),(R Z4049 u29 29),(R u107 Z2259 107),(R u107 Z2259 107)⟩⟩,⟨⟨(R u71 Z310 71),(R u57 Z3012 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1155 71),Z3574,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1573,Z3901,Z1573,Z1573⟩,⟨(R (R u48 Z2456 48) u64 64),Z4147,(R (R u48 Z2456 48) u64 64),(R (R u48 Z2456 48) u64 64)⟩⟩,⟨⟨Z527,(R u57 (R u53 Z3116 53) 57),Z527,Z527⟩,⟨(R Z1345 u25 25),Z3713,(R Z1345 u25 25),(R Z1345 u25 25)⟩,⟨Z1801,Z3941,Z1801,Z1801⟩,(R (R (R Z2618 u19 19) u49 49) u52 52)⟩,⟨⟨(R u70 Z679 70),(R (R Z3263 u123 123) u125 125),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1390,Z3787,Z1390,Z1390⟩,⟨Z2135,Z3980,Z2135,Z2135⟩,Z2767⟩⟩,⟨⟨⟨Z161,Z2888,Z161,Z161⟩,⟨Z988,Z3437,Z988,Z988⟩,⟨(R u32 Z1497 32),Z3874,(R u32 Z1497 32),(R u32 Z1497 32)⟩,⟨(R u48 Z2332 48),(R Z4065 u100 100),(R u48 Z2332 48),(R u48 Z2332 48)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3075 u58 58) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1213 u96 96),Z3615,(R Z1213 u96 96),(R Z1213 u96 96)⟩,⟨Z1579,Z3908,Z1579,Z1579⟩,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z574,(R (R Z3180 u58 58) u64 64),Z574,Z574⟩,⟨(R (R Z1372 u89 89) u123 123),Z3759,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,⟨(R u6 Z1925 6),Z3948,(R u6 Z1925 6),(R u6 Z1925 6)⟩,Z2675⟩,⟨⟨(R u71 Z720 71),Z3301,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1404,Z3827,Z1404,Z1404⟩,⟨(R Z2143 u58 58),(R Z3992 u100 100),(R Z2143 u58 58),(R Z2143 u58 58)⟩,(R Z2803 u117 117)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2909,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,Z3514,Z1003,Z1003⟩,⟨Z1525,Z3878,Z1525,Z1525⟩,⟨Z2348,(R (R Z4078 u29 29) u100 100),Z2348,Z2348⟩⟩,⟨⟨Z437,Z3096,Z437,Z437⟩,⟨(R (R Z1292 u25 25) u58 58),Z3620,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,⟨(R (R u32 Z1610 32) u64 64),(R Z3918 u106 106),(R (R u32 Z1610 32) u64 64),(R (R u32 Z1610 32) u64 64)⟩,(R (R (R Z2566 u18 18) u49 49) u58 58)⟩,⟨⟨Z579,(R (R Z3206 u122 122) u125 125),Z579,Z579⟩,⟨Z1377,Z3764,Z1377,Z1377⟩,⟨(R u70 Z1949 70),(R Z3958 u106 106),(R u70 Z1949 70),(R u70 Z1949 70)⟩,Z2684⟩,⟨⟨Z739,Z3335,Z739,Z739⟩,⟨Z1411,Z3835,Z1411,Z1411⟩,⟨Z2223,Z4025,Z2223,Z2223⟩,(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2850,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z892 u81 81),Z3373,(R Z892 u81 81),(R Z892 u81 81)⟩,⟨(R (R (R Z1476 u85 85) u89 89) u125 125),Z3859,(R (R (R Z1476 u85 85) u89 89) u125 125),(R (R (R Z1476 u85 85) u89 89) u125 125)⟩,⟨Z2239,(R Z4039 u109 109),Z2239,Z2239⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R u57 Z3001 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,⟨(R u71 Z1144 71),Z3568,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R u32 Z1540 32),Z3883,(R u32 Z1540 32),(R u32 Z1540 32)⟩,⟨(R u107 Z2425 107),(R Z4107 u100 100),(R u107 Z2425 107),(R u107 Z2425 107)⟩⟩,⟨⟨(R u107 Z507 107),(R (R Z3101 u122 122) u123 123),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3708,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,⟨(R (R (R Z1741 u97 97) u100 100) u106 106),Z3934,(R (R (R Z1741 u97 97) u100 100) u106 106),(R (R (R Z1741 u97 97) u100 100) u106 106)⟩,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z673 70),(R (R Z3258 u123 123) u125 125),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u32 Z1387 32),Z3783,(R u32 Z1387 32),(R u32 Z1387 32)⟩,⟨(R u48 Z2025 48),Z3974,(R u48 Z2025 48),(R u48 Z2025 48)⟩,(R u53 Z2754 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2884 u52 52) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z973 u18 18) u19 19) u52 52),Z3433,(R (R (R Z973 u18 18) u19 19) u52 52),(R (R (R Z973 u18 18) u19 19) u52 52)⟩,⟨Z1481,Z3864,Z1481,Z1481⟩,⟨(R Z2299 u41 41),(R Z4052 u106 106),(R Z2299 u41 41),(R Z2299 u41 41)⟩⟩,⟨⟨(R u71 Z311 71),(R u57 Z3014 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u32 Z1181 32),Z3575,(R u32 Z1181 32),(R u32 Z1181 32)⟩,⟨Z1575,Z3902,Z1575,Z1575⟩,(R (R u48 Z2458 48) u64 64)⟩,⟨⟨Z550,(R u57 Z3117 57),Z550,Z550⟩,⟨Z1365,Z3715,Z1365,Z1365⟩,⟨(R Z1824 u52 52),Z3942,(R Z1824 u52 52),(R Z1824 u52 52)⟩,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z706 7),Z3291,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1391,Z3789,Z1391,Z1391⟩,⟨(R (R Z2138 u41 41) u58 58),Z3984,(R (R Z2138 u41 41) u58 58),(R (R Z2138 u41 41) u58 58)⟩,Z2790⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z2897,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,⟨Z998,Z3441,Z998,Z998⟩,⟨Z1514,Z3875,Z1514,Z1514⟩,⟨Z2335,(R Z4066 u106 106),Z2335,Z2335⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3076 u52 52) u58 58),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1269,Z3616,Z1269,Z1269⟩,⟨(R Z1581 u96 96),Z3910,(R Z1581 u96 96),(R Z1581 u96 96)⟩,(R (R (R (R Z2563 u18 18) u49 49) u52 52) u58 58)⟩,⟨⟨Z575,(R (R Z3181 u58 58) u64 64),Z575,Z575⟩,⟨(R (R Z1374 u89 89) u123 123),Z3760,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,⟨(R u70 Z1944 70),Z3950,(R u70 Z1944 70),(R u70 Z1944 70)⟩,Z2677⟩,⟨⟨(R u71 Z726 71),Z3320,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1405,Z3829,Z1405,Z1405⟩,⟨(R u107 Z2201 107),(R Z3994 u106 106),(R u107 Z2201 107),(R u107 Z2201 107)⟩,Z2806⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2910,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1095 70),Z3515,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1526,Z3879,Z1526,Z1526⟩,⟨(R (R (R Z2377 u106 106) u109 109) u112 112),(R (R Z4079 u29 29) u106 106),(R (R (R Z2377 u106 106) u109 109) u112 112),(R (R (R Z2377 u106 106) u109 109) u112 112)⟩⟩,⟨⟨Z440,Z3097,Z440,Z440⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z3653,(R (R (R Z1293 u18 18) u25 25) u58 58),(R (R (R Z1293 u18 18) u25 25) u58 58)⟩,⟨(R (R u32 Z1612 32) u64 64),(R Z3922 u109 109),(R (R u32 Z1612 32) u64 64),(R (R u32 Z1612 32) u64 64)⟩,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),(R (R Z3207 u122 122) u125 125),(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,⟨(R u32 Z1380 32),Z3775,(R u32 Z1380 32),(R u32 Z1380 32)⟩,⟨(R u70 Z1950 70),(R Z3962 u109 109),(R u70 Z1950 70),(R u70 Z1950 70)⟩,Z2686⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3337,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,⟨Z1416,Z3839,Z1416,Z1416⟩,⟨(R u48 Z2234 48),Z4033,(R u48 Z2234 48),(R u48 Z2234 48)⟩,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2859,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,Z3384,Z933,Z933⟩,⟨(R (R Z1477 u89 89) u125 125),Z3860,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,⟨(R u48 Z2240 48),Z4042,(R u48 Z2240 48),(R u48 Z2240 48)⟩⟩,⟨⟨(R u71 Z308 71),(R u57 Z3003 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1146 71),Z3570,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨(R u32 Z1541 32),Z3885,(R u32 Z1541 32),(R u32 Z1541 32)⟩,⟨(R u107 Z2427 107),(R Z4117 u106 106),(R u107 Z2427 107),(R u107 Z2427 107)⟩⟩,⟨⟨(R u107 Z510 107),(R u57 (R u53 Z3110 53) 57),(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1322,Z3710,Z1322,Z1322⟩,⟨(R (R Z1795 u97 97) u100 100),Z3936,(R (R Z1795 u97 97) u100 100),(R (R Z1795 u97 97) u100 100)⟩,Z2594⟩,⟨⟨(R u70 Z676 70),(R (R Z3259 u123 123) u125 125),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 Z1388 32),Z3784,(R u32 Z1388 32),(R u32 Z1388 32)⟩,⟨(R u48 Z2028 48),Z3976,(R u48 Z2028 48),(R u48 Z2028 48)⟩,(R u53 Z2755 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2885 u52 52) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z976 u19 19) u52 52),Z3434,(R (R Z976 u19 19) u52 52),(R (R Z976 u19 19) u52 52)⟩,⟨(R u32 Z1493 32),Z3866,(R u32 Z1493 32),(R u32 Z1493 32)⟩,⟨Z2329,Z4057,Z2329,Z2329⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3073 u52 52) u58 58) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1196,Z3577,Z1196,Z1196⟩,⟨Z1576,Z3904,Z1576,Z1576⟩,(R (R u48 Z2460 48) u64 64)⟩,⟨⟨Z551,(R u57 (R u53 Z3122 53) 57),Z551,Z551⟩,⟨(R (R Z1370 u89 89) u123 123),Z3735,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,⟨(R Z1825 u52 52),Z3944,(R Z1825 u52 52),(R Z1825 u52 52)⟩,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3292,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u32 Z1392 32),Z3792,(R u32 Z1392 32),(R u32 Z1392 32)⟩,⟨(R (R Z2140 u41 41) u58 58),Z3986,(R (R Z2140 u41 41) u58 58),(R (R Z2140 u41 41) u58 58)⟩,Z2793⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2906,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,Z3508,Z1001,Z1001⟩,⟨Z1516,Z3876,Z1516,Z1516⟩,⟨(R u48 Z2341 48),(R Z4068 u109 109),(R u48 Z2341 48),(R u48 Z2341 48)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3078 u52 52) u58 58) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1290 u18 18) u25 25),Z3618,(R (R Z1290 u18 18) u25 25),(R (R Z1290 u18 18) u25 25)⟩,⟨(R u32 Z1589 32),(R Z3912 u29 29),(R u32 Z1589 32),(R u32 Z1589 32)⟩,(R (R (R Z2564 u18 18) u49 49) u52 52)⟩,⟨⟨Z577,Z3199,Z577,Z577⟩,⟨Z1375,Z3762,Z1375,Z1375⟩,⟨(R u70 Z1946 70),(R Z3952 u29 29),(R u70 Z1946 70),(R u70 Z1946 70)⟩,Z2678⟩,⟨⟨(R u71 Z727 71),Z3331,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1409,Z3830,Z1409,Z1409⟩,⟨(R u107 Z2203 107),Z4002,(R u107 Z2203 107),(R u107 Z2203 107)⟩,(R u53 Z2807 53)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2911,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1099 70),Z3563,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R Z1528 u96 96),Z3880,(R Z1528 u96 96),(R Z1528 u96 96)⟩,⟨Z2382,(R Z4083 u29 29),Z2382,Z2382⟩⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3098,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,⟨(R (R Z1295 u18 18) u58 58),Z3654,(R (R Z1295 u18 18) u58 58),(R (R Z1295 u18 18) u58 58)⟩,⟨(R (R u32 Z1613 32) u64 64),Z3926,(R (R u32 Z1613 32) u64 64),(R (R u32 Z1613 32) u64 64)⟩,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R Z3232 u64 64),(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,⟨(R u32 Z1382 32),Z3776,(R u32 Z1382 32),(R u32 Z1382 32)⟩,⟨(R u7 Z1976 7),Z3966,(R u7 Z1976 7),(R u7 Z1976 7)⟩,Z2688⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3339,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,⟨Z1417,Z3840,Z1417,Z1417⟩,⟨(R u48 Z2235 48),(R Z4034 u29 29),(R u48 Z2235 48),(R u48 Z2235 48)⟩,Z2840⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1047691 ok1047691)
