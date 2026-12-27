import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2307655 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211535) (lf 155655) (lf 155655)) (node (lf 1026915284316102788) (lf 128653061865496) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 13356277955) (lf 122610245099727)) (node (node (lf 9961593105864873607174) (lf 3440961) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 131956428636256) (lf 11879686315) (lf 11879686315)) (lf 120410282221763) (lf 827465)) (node (node (lf 7895918115861830975622) (lf 3506547) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387141674337337364) (lf 132505178579145) (lf 9298226494919463764140)) (node (node (lf 8117414157133615939732) (lf 1187975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124077) (lf 136903762043033) (lf 208915598770236))) (node (node (node (lf 1089541) (lf 3195163) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (lf 1026932878448541828) (lf 1585320401457250336)) (node (node (lf 1187977) (lf 3178833) (lf 1187977) (lf 1187977)) (node (lf 3154468903) (lf 138555109113976) (lf 3154468903) (lf 3154468903)) (lf 7315497029) (lf 13282196226605524254760)) (node (node (lf 101715094446217) (lf 3473789) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552431766) (lf 5973368853) (lf 132507192090831)) (node (node (lf 14966595743) (lf 15033491552) (lf 14966595743) (lf 14966595743)) (lf 138551150084252) (lf 122610379350171) (lf 1720444884026638398))) (node (node (node (lf 1368199) (lf 3227941) (lf 1368199) (lf 1368199)) (node (lf 828755251310133384) (lf 125356808634426) (lf 828755251310133384) (lf 828755251310133384)) (lf 963883583311200390) (lf 9445746397716005126304)) (node (node (lf 84672462880915) (lf 3490139) (lf 84672462880915) (lf 84672462880915)) (lf 8781505959783715651750) (lf 6376005711) (lf 129758144315562)) (node (node (lf 10404369013426366930962) (lf 1187973) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8120639513) (lf 122610110881943) (lf 13577312605488510795824)) (node (node (lf 123705863954585) (lf 11275477032) (lf 123705863954585) (lf 123705863954585)) (lf 105015911309487) (lf 1135030266232520860) (lf 141304358904033))) (node (node (node (lf 1417361) (lf 3506485) (lf 1417361) (lf 1417361)) (node (lf 129205167038635) (lf 123159664394326) (lf 129205167038635) (lf 129205167038635)) (lf 936859236700815496) (lf 59930162274341)) (node (node (lf 47832447000599) (lf 3228009) (lf 47832447000599) (lf 47832447000599)) (lf 483379) (lf 14966972615) (lf 110016382146554406048989228)) (node (node (lf 1946378261) (lf 15033475168) (lf 1946378261) (lf 1946378261)) (lf 11584834534455803985946) (lf 48934106505241) (lf 203416228479026)) (node (node (lf 11476967587) (lf 16107044881) (lf 11476967587) (lf 11476967587)) (lf 4094042145) (lf 69825364451407) (lf 3326211)))) (node (node (node (node (lf 548899) (lf 3326223) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 139648178307096) (lf 30239724216359) (lf 30239724216359)) (lf 1613893) (lf 140202699612319)) (node (node (lf 1302663) (lf 3178821) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 128658162139236) (lf 11879686309) (lf 11879686309)) (lf 129206509461699) (lf 925737)) (node (node (lf 48930482233367) (lf 3408249) (lf 48930482233367) (lf 48930482233367)) (lf 34638307581975) (lf 8855446076609906966672) (lf 69826572574827)) (node (node (lf 4228128799) (lf 11275395112) (lf 4228128799) (lf 4228128799)) (lf 499757) (lf 136903761928345) (lf 141304224653533))) (node (node (node (lf 565253) (lf 3490077) (lf 565253) (lf 565253)) (node (lf 3288670245) (lf 119858981978166) (lf 3288670245) (lf 3288670245)) (lf 47834058006599) (lf 123710025212113)) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 14832738507) (lf 61030076801067)) (node (node (lf 7969822190145161576596) (lf 3383707) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825655849) (lf 1531272257321074708) (lf 140203773485263)) (node (node (lf 12819095703) (lf 15704580202) (lf 12819095703) (lf 12819095703)) (lf 4228341791) (lf 122060556427418) (lf 141304358756543))) (node (node (node (lf 110512261243017) (lf 3195179) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827026571307) (lf 138550948364346) (lf 58827026571307) (lf 58827026571307)) (lf 4899528773) (lf 7181475939)) (node (node (lf 172051) (lf 3342687) (lf 172051) (lf 172051)) (lf 3288703017) (lf 7449731147) (lf 68727060930667)) (node (node (lf 102814874558611) (lf 11275378728) (lf 102814874558611) (lf 102814874558611)) (lf 101717107875993) (lf 118761685827734) (lf 141303419347121)) (node (node (lf 1008894837821472912) (lf 12483436602) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 140200551866527) (lf 53332690034775) (lf 141303956250849))) (node (node (node (lf 1679493) (lf 3424567) (lf 1679493) (lf 1679493)) (node (lf 129205167022243) (lf 136353804124246) (lf 129205167022243) (lf 129205167022243)) (lf 1663051) (lf 129757741613220)) (node (node (lf 84022336846697872777953286) (lf 3457387) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405347) (lf 1712209) (lf 132507057873069)) (node (node (lf 4093878293) (lf 15704563818) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 6510288921) (lf 16913465572)) (node (node (lf 2751766563) (lf 16912449553) (lf 2751766563) (lf 2751766563)) (lf 1441185969645944864) (lf 105784551419033653416149022) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 1597573) (lf 1597573)) (node (lf 3691372583) (lf 117659019165736) (lf 3691372583) (lf 3691372583)) (lf 5167980613) (lf 9371954918371161129118)) (node (node (lf 1695903) (lf 3227975) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 139653278580836) (lf 15906218149) (lf 15906218149)) (lf 1053955576194228418) (lf 8121098341)) (node (node (lf 84628054252196339615170568) (lf 3506553) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11437233557518980268054) (lf 680003) (lf 8523735147)) (node (node (lf 6375596059) (lf 12483354682) (lf 6375596059) (lf 6375596059)) (lf 8389107741) (lf 52232909905995) (lf 16980353213))) (node (node (node (lf 1613957) (lf 3211553) (lf 1613957) (lf 1613957)) (node (lf 97318121824393) (lf 131953610063926) (lf 97318121824393) (lf 97318121824393)) (lf 98530627489893313900199942) (lf 141302345490593)) (node (node (lf 1812127763) (lf 3359063) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 15906513101) (lf 13355938164155175485482)) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (lf 3825655833) (lf 52232641470535) (lf 1080995317913600174)) (node (node (lf 1318945) (lf 16644104312) (lf 1318945) (lf 1318945)) (lf 8523341879) (lf 139103322218715) (lf 140754602934462))) (node (node (node (lf 237585) (lf 3178801) (lf 237585) (lf 237585)) (node (lf 58827831861283) (lf 123158724870216) (lf 58827831861283) (lf 58827831861283)) (lf 119310502125765) (lf 811075)) (node (node (lf 237589) (lf 3490145) (lf 237589) (lf 237589)) (lf 132503030849709) (lf 100949364644900102929465414) (lf 68726792478797)) (node (node (lf 120407194820755) (lf 12483338298) (lf 120407194820755) (lf 120407194820755)) (lf 101717040758936) (lf 6510288983) (lf 1153054011731837104)) (node (node (lf 6644080675) (lf 14362484822) (lf 6644080675) (lf 6644080675)) (lf 1144019321196298414) (lf 53332690001999) (lf 1157563659344281824))) (node (node (node (lf 918828892453732484) (lf 3359035) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (lf 58829979639883) (lf 909351)) (node (node (lf 118207768879251) (lf 3342701) (lf 118207768879251) (lf 118207768879251)) (lf 3825623061) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 12684861595) (lf 16644087928) (lf 12684861595) (lf 12684861595)) (lf 104466222637210) (lf 66526963769417) (lf 17249018041)) (node (node (lf 6778363941) (lf 92369177608216) (lf 6778363941) (lf 6778363941)) (lf 4765294659) (lf 123710025195727) (lf 3227913)))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 128654135607336) (lf 100617059377319) (lf 100617059377319)) (lf 125907571876035) (lf 53332690018337)) (node (node (lf 139273) (lf 3244363) (lf 139273) (lf 139273)) (node (lf 3288719403) (lf 139653681234026) (lf 3288719403) (lf 3288719403)) (lf 5436448843) (lf 8120999977)) (node (node (lf 119307817394327) (lf 3375485) (lf 119307817394327) (lf 119307817394327)) (lf 105015642742935) (lf 5839151123) (lf 69826438324271)) (node (node (lf 86441664369572614550798358) (lf 14362402902) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021021) (lf 1558297154224275482) (lf 69826438225983))) (node (node (node (lf 319495) (lf 3457315) (lf 319495) (lf 319495)) (node (lf 101716705222793) (lf 109963645616186) (lf 101716705222793) (lf 101716705222793)) (lf 118211393151171) (lf 141302345474209)) (node (node (lf 82814444134824463330082835) (lf 3490135) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452267) (lf 8707854109071898132676) (lf 131407411765419)) (node (node (lf 50031738707987) (lf 1089543) (lf 50031738707987) (lf 50031738707987)) (lf 466969) (lf 12617996333166656897046) (lf 62129856946225)) (node (node (lf 6509830173) (lf 17046757502) (lf 6509830173) (lf 6509830173)) (lf 69823216705583) (lf 139103322218701) (lf 141304359002353))) (node (node (node (lf 630813) (lf 3309873) (lf 630813) (lf 630813)) (node (lf 102816082665643) (lf 136352864600136) (lf 102816082665643) (lf 102816082665643)) (lf 119310502125705) (lf 1876069)) (node (node (lf 1237015) (lf 3408231) (lf 1237015) (lf 1237015)) (lf 1080961229026328720) (lf 16040730831) (lf 68727060930637)) (node (node (lf 981871590655615122) (lf 14362386518) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064487963) (lf 53332287348809) (lf 1153054011597390000)) (node (node (lf 3422904355) (lf 15033573472) (lf 3422904355) (lf 3422904355)) (lf 4228358193) (lf 69825498701855) (lf 3219847))) (node (node (node (lf 385031) (lf 3277119) (lf 385031) (lf 385031)) (node (lf 3288703013) (lf 138553095848026) (lf 3288703013) (lf 3288703013)) (lf 12175328519692063703115) (lf 7449665575)) (node (node (lf 118208171532435) (lf 3359091) (lf 118208171532435) (lf 118208171532435)) (lf 1387141674337452068) (lf 123709085573321) (lf 139104396091565)) (node (node (lf 14832378013) (lf 17046741118) (lf 14832378013) (lf 14832378013)) (lf 1548349) (lf 136904298930391) (lf 2072701)) (node (node (lf 125905692598437) (lf 117657945423896) (lf 125905692598437) (lf 125905692598437)) (lf 5570617411) (lf 140202833862871) (lf 3260685))))) (node (node (node (node (node (lf 286727) (lf 3244303) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 131951596797976) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 140202699612375)) (node (node (lf 1302673) (lf 3522881) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 136354475212896) (lf 11611234469) (lf 11611234469)) (lf 129206375243971) (lf 827433)) (node (node (lf 7896026205551422750854) (lf 3539315) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 132506252353741) (lf 9298240007367613317292)) (node (node (lf 1302559) (lf 10200743943) (lf 1302559) (lf 1302559)) (lf 4094124061) (lf 136904298930377) (lf 208915598770236))) (node (node (node (lf 73733) (lf 3244315) (lf 73733) (lf 73733)) (node (lf 26940786663461) (lf 102266795671606) (lf 26940786663461) (lf 26940786663461)) (lf 1026932878649892996) (lf 12986944728738332016672)) (node (node (lf 1319057) (lf 3211601) (lf 1319057) (lf 1319057)) (node (lf 4228243499) (lf 139654620758136) (lf 4228243499) (lf 4228243499)) (lf 12249124497688531386436) (lf 1925227)) (node (node (lf 101715631349897) (lf 3506557) (lf 101715631349897) (lf 101715631349897)) (lf 104465886920854) (lf 5570600981) (lf 132507192090799)) (node (node (lf 10671579287) (lf 15301640199) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 122610245001371) (lf 1720444884026638398))) (node (node (node (lf 1630343) (lf 3227943) (lf 1630343) (lf 1630343)) (node (lf 828759099802173576) (lf 128655343566906) (lf 828759099802173576) (lf 828759099802173576)) (lf 1646665) (lf 9445746397715736690848)) (node (node (lf 1220629) (lf 3211615) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 7449747535) (lf 130857655943338)) (node (node (lf 10404369013426501148690) (lf 10200743941) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3825541145) (lf 122609976533143) (lf 141303419363565)) (node (node (lf 123705863938201) (lf 12214255633) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309471) (lf 1135028616763637916) (lf 141304224751857))) (node (node (node (lf 1679505) (lf 3522869) (lf 1679505) (lf 1679505)) (node (lf 102816082649251) (lf 125358687682646) (lf 102816082649251) (lf 102816082649251)) (lf 972888033719779464) (lf 13134568224772871192612)) (node (node (lf 30238650327059) (lf 3359083) (lf 30238650327059) (lf 30238650327059)) (lf 417827) (lf 16040714439) (lf 132507057873125)) (node (node (lf 4093878299) (lf 15301640197) (lf 4093878299) (lf 4093878299)) (lf 11584825526706189451290) (lf 66526426882073) (lf 2072825)) (node (node (lf 11476983971) (lf 16107315312) (lf 11476983971) (lf 11476983971)) (lf 11806195463340117327904) (lf 69825364451359) (lf 3350935)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490067) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3691323431) (lf 100066832859176) (lf 3691323431) (lf 3691323431)) (lf 4899512387) (lf 140202699579599)) (node (node (lf 1433735) (lf 3195205) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 131956697071716) (lf 12685025453) (lf 12685025453)) (lf 129207314800843) (lf 991305)) (node (node (lf 48932092846103) (lf 3424633) (lf 48932092846103) (lf 48932092846103)) (lf 93694038668630720082395158) (lf 8855446076609906933904) (lf 8523751535)) (node (node (lf 6375612447) (lf 12214255623) (lf 6375612447) (lf 6375612447)) (lf 499741) (lf 1117015867454570696) (lf 141304224522429))) (node (node (node (lf 1122437) (lf 3522845) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 123157516910646) (lf 97318121824421) (lf 97318121824421)) (lf 5839069255) (lf 141302345490653)) (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 15906480331) (lf 13355938164705535475786)) (node (node (lf 7969822186296669536392) (lf 3408255) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825655833) (lf 186922480205844) (lf 140203773485231)) (node (node (lf 14966579351) (lf 16107044871) (lf 14966579351) (lf 14966579351)) (lf 8523341883) (lf 120960977551514) (lf 140203773386943))) (node (node (node (lf 6198790635083801870468) (lf 3244331) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831877675) (lf 139650460008506) (lf 58827831877675) (lf 58827831877675)) (lf 5436416069) (lf 6778806339)) (node (node (lf 1946361877) (lf 3375457) (lf 1946361877) (lf 1946361877)) (lf 7583703085) (lf 6375989319) (lf 68726792478821)) (node (node (lf 120407060603027) (lf 12214255621) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297257) (lf 999917878962077846) (lf 132507057660081)) (node (node (lf 1335331) (lf 13422362641) (lf 1335331) (lf 1335331)) (lf 140200551833775) (lf 53332690034767) (lf 1157564759124410608))) (node (node (node (lf 1417373) (lf 3473719) (lf 1417373) (lf 1417373)) (node (lf 837765199746654370) (lf 138552827412566) (lf 837765199746654370) (lf 837765199746654370)) (lf 43435877294147) (lf 909411)) (node (node (lf 84023517438318590189256710) (lf 3506539) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405331) (lf 53331750412361) (lf 139104127639781)) (node (node (lf 10478020867438799962132) (lf 16107044869) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 103916399583387) (lf 8120901705) (lf 2039929)) (node (node (lf 6778298403) (lf 16912621692) (lf 6778298403) (lf 6778298403)) (lf 1441185969377509408) (lf 105785658228184424664121374) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3227927) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 119858042454056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6778593349) (lf 9371954918370892693662)) (node (node (lf 1695919) (lf 3342663) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 131957099724906) (lf 15906349229) (lf 15906349229)) (lf 1053962173398221003) (lf 7584129097)) (node (node (lf 84628054252200188107210760) (lf 3539321) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11437260579666835849238) (lf 679955) (lf 7449960527)) (node (node (lf 4228112407) (lf 13422362631) (lf 4228112407) (lf 4228112407)) (lf 8389107757) (lf 52232909905947) (lf 139104127525053))) (node (node (node (lf 1105927) (lf 3244321) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 136351656640566) (lf 101716168335497) (lf 101716168335497)) (lf 113812943986883) (lf 123709890961617)) (node (node (lf 3422740499) (lf 3408215) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 14832738501) (lf 131407546245323)) (node (node (lf 32437673631771) (lf 3539327) (lf 32437673631771) (lf 32437673631771)) (lf 8120639543) (lf 52232641470487) (lf 1144046262788145326)) (node (node (lf 2214846489) (lf 16912449543) (lf 2214846489) (lf 2214846489)) (lf 8523341871) (lf 123709890977949) (lf 1153061708313116862))) (node (node (node (lf 368657) (lf 3211569) (lf 368657) (lf 368657)) (node (lf 10994520702001000833058) (lf 125357748158536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 110514274869385) (lf 811043)) (node (node (lf 83572884127876) (lf 3514795) (lf 83572884127876) (lf 83572884127876)) (lf 132503030849705) (lf 14027448523) (lf 68726792478765)) (node (node (lf 120409073901723) (lf 13422362629) (lf 120409073901723) (lf 120409073901723)) (lf 136351858475160) (lf 5973401673) (lf 1085498367919390896)) (node (node (lf 2886000675) (lf 14630469649) (lf 2886000675) (lf 2886000675)) (lf 1144019321196298398) (lf 69825498701911) (lf 3162371))) (node (node (node (lf 253969) (lf 3391803) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 128657491050586) (lf 3288703019) (lf 3288703019)) (lf 58829979607107) (lf 7449894983)) (node (node (lf 100615985504407) (lf 3285391) (lf 100615985504407) (lf 100615985504407)) (lf 4094058517) (lf 62128917192777) (lf 132507057823949)) (node (node (lf 14832345243) (lf 16912449541) (lf 14832345243) (lf 14832345243)) (lf 855787295844155546) (lf 53332287234073) (lf 16711884985)) (node (node (lf 88255274378863047984037892) (lf 100065759117336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033730115) (lf 140202833862875) (lf 3178765)))) (node (node (node (node (lf 1597587) (lf 3490073) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 131952670539816) (lf 100617059360931) (lf 100617059360931)) (lf 125907840344261) (lf 53332689952801)) (node (node (lf 270353) (lf 3342667) (lf 270353) (lf 270353)) (node (lf 3288719399) (lf 136355548954736) (lf 3288719399) (lf 3288719399)) (lf 5167996997) (lf 6778593321)) (node (node (lf 101715094462601) (lf 3391869) (lf 101715094462601) (lf 101715094462601)) (lf 104465954168998) (lf 6107586627) (lf 8523735119)) (node (node (lf 10805829787) (lf 14630469639) (lf 10805829787) (lf 10805829787)) (lf 103916332482716) (lf 1558295504352788506) (lf 210015244632158))) (node (node (node (lf 581639) (lf 3522851) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 117660227125306) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 927851487757353094) (lf 9445746397716005191888)) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 1695823) (lf 130857723322570)) (node (node (lf 10404224882845128286226) (lf 1106053) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 991289) (lf 12617969311018801217558) (lf 7584194641)) (node (node (lf 6509830169) (lf 10200743953) (lf 6509830169) (lf 6509830169)) (lf 69823216705567) (lf 139103322218653) (lf 141304359002337))) (node (node (node (lf 630829) (lf 3375413) (lf 630829) (lf 630829)) (node (lf 129204361732267) (lf 138551887888456) (lf 129204361732267) (lf 129204361732267)) (lf 119311039013061) (lf 59930162520133)) (node (node (lf 47830433718291) (lf 3424615) (lf 47830433718291) (lf 47830433718291)) (lf 1080961229026295952) (lf 13893198023) (lf 68727060930605)) (node (node (lf 981886983952621714) (lf 14630469637) (lf 981886983952621714) (lf 981886983952621714)) (lf 94902964506261946789871642) (lf 66526963769431) (lf 811091)) (node (node (lf 6644129827) (lf 15301640209) (lf 6644129827) (lf 6644129827)) (lf 4228358177) (lf 52232909938767) (lf 3227907))) (node (node (node (lf 647175) (lf 3350935) (lf 647175) (lf 647175)) (node (lf 4094042157) (lf 139652607492186) (lf 4094042157) (lf 4094042157)) (lf 113813212455107) (lf 1612349146315407398)) (node (node (lf 118209782145171) (lf 3391859) (lf 118209782145171) (lf 118209782145171)) (lf 1387141674337452052) (lf 132505178595529) (lf 9298240007368016167116)) (node (node (lf 12684861589) (lf 139271) (lf 12684861589) (lf 12684861589)) (lf 499771) (lf 123709622509721) (lf 25502392428)) (node (node (lf 774711505958748292) (lf 119856968712216) (lf 774711505958748292) (lf 774711505958748292)) (lf 6644359235) (lf 123710025162911) (lf 3293453))))) (node (node (node (node (node (lf 548871) (lf 3260687) (lf 548871) (lf 548871)) (node (lf 30239321546787) (lf 136349643374616) (lf 30239321546787) (lf 30239321546787)) (lf 13624729795) (lf 122610245099679)) (node (node (lf 1433745) (lf 3547567) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 138553498501216) (lf 12684992683) (lf 12684992683)) (lf 129207314784459) (lf 991345)) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (lf 34638307680279) (lf 132506252353737) (lf 1957999)) (node (node (lf 2214846491) (lf 10201653272) (lf 2214846491) (lf 2214846491)) (lf 8389107771) (lf 123709622395033) (lf 17249050845))) (node (node (node (lf 172037) (lf 3277083) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 109963377180726) (lf 3288670247) (lf 3288670247)) (lf 1630279) (lf 1585320401054597152)) (node (node (lf 1450129) (lf 3342673) (lf 1450129) (lf 1450129)) (node (lf 7449468971) (lf 139654889193596) (lf 7449468971) (lf 7449468971)) (lf 14027432139) (lf 61030211084363)) (node (node (lf 6789122479188201341064) (lf 3539325) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 186922882973764) (lf 140203907735759)) (node (node (lf 12819095707) (lf 15301927012) (lf 12819095707) (lf 12819095707)) (lf 4228341815) (lf 122060556427466) (lf 141304358887647))) (node (node (node (lf 1122313) (lf 3309863) (lf 1122313) (lf 1122313)) (node (lf 828759099802157192) (lf 131953878499386) (lf 828759099802157192) (lf 828759099802157192)) (lf 44535120453701) (lf 9445746396616225063072)) (node (node (lf 1677893651) (lf 3277151) (lf 1677893651) (lf 1677893651)) (lf 3288719401) (lf 5302214727) (lf 1941613)) (node (node (lf 102815008792731) (lf 10201636888) (lf 102815008792731) (lf 102815008792731)) (lf 8120639529) (lf 122060287959238) (lf 141303419363537)) (node (node (lf 725166411895472272) (lf 12215001142) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200551866551) (lf 1135030266232406172) (lf 141304224751841))) (node (node (node (lf 1286277) (lf 3359031) (lf 1286277) (lf 1286277)) (node (lf 129204361715875) (lf 128657222615126) (lf 129204361715875) (lf 129204361715875)) (lf 972891882211819656) (lf 15906676933)) (node (node (lf 47832446984211) (lf 3391851) (lf 47832446984211) (lf 47832446984211)) (lf 417811) (lf 16040845519) (lf 139104396091627)) (node (node (lf 2214830101) (lf 15301910628) (lf 2214830101) (lf 2214830101)) (lf 11584834533905444192282) (lf 6510288969) (lf 2040037)) (node (node (lf 93469629776035) (lf 16643981329) (lf 93469629776035) (lf 93469629776035)) (lf 1441185969646010416) (lf 69825364418639) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 3522835) (lf 1204357) (lf 1204357)) (node (lf 30239724199971) (lf 102265856147496) (lf 30239724199971) (lf 30239724199971)) (lf 5167947843) (lf 140202699579551)) (node (node (lf 1695879) (lf 3342661) (lf 1695879) (lf 1695879)) (node (lf 15906250925) (lf 136354743648356) (lf 15906250925) (lf 15906250925)) (lf 129207314768067) (lf 991273)) (node (node (lf 48930482233365) (lf 3449251) (lf 48930482233365) (lf 48930482233365)) (lf 11437260579666835947558) (lf 712787) (lf 69826572574799)) (node (node (lf 2080595991) (lf 12214919222) (lf 2080595991) (lf 2080595991)) (lf 1024061) (lf 1117015867454455960) (lf 16980484317))) (node (node (node (lf 1220741) (lf 3522847) (lf 1220741) (lf 1220741)) (node (lf 101716168335525) (lf 125356540198966) (lf 101716168335525) (lf 101716168335525)) (lf 5839052867) (lf 141302345490649)) (node (node (lf 1812111379) (lf 3490133) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 14027432133) (lf 13355938164705535475754)) (node (node (lf 7969822190145161576584) (lf 3441023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120639543) (lf 186922882859028) (lf 1144046262788374734)) (node (node (lf 14966841503) (lf 16107233392) (lf 14966841503) (lf 14966841503)) (lf 4228309039) (lf 122060489179290) (lf 140754603065566))) (node (node (node (lf 7379382255801213173892) (lf 3260715) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827026554915) (lf 117661166649416) (lf 58827026554915) (lf 58827026554915)) (lf 5436416009) (lf 6778806307)) (node (node (lf 1946361877) (lf 3408225) (lf 1946361877) (lf 1946361877)) (lf 7583703081) (lf 7449731143) (lf 59930565189709)) (node (node (lf 120409073885339) (lf 12214902838) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297241) (lf 122060220711062) (lf 141303419117745)) (node (node (lf 2617548835) (lf 13422960712) (lf 2617548835) (lf 2617548835)) (lf 140200551833759) (lf 69825498701915) (lf 1157564759124410592))) (node (node (node (lf 1679517) (lf 3506487) (lf 1679517) (lf 1679517)) (node (lf 1053937981860438178) (lf 139652339056726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 58829979623499) (lf 811079)) (node (node (lf 84023517546408279781031942) (lf 3539307) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959840803) (lf 62128917192783) (lf 130307900350669)) (node (node (lf 10805813403) (lf 16107217008) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 5973286937) (lf 206716306915384)) (node (node (lf 3020234789) (lf 17046683665) (lf 3020234789) (lf 3020234789)) (lf 1441184869865881632) (lf 105785658223678075989245982) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 123156577386536) (lf 96218610196643) (lf 96218610196643)) (lf 6778626117) (lf 9371950412022486253726)) (node (node (lf 927837191354318982) (lf 3162443) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 136355146301546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053962173398212802) (lf 7584129065)) (node (node (lf 84628054252200188107194376) (lf 3187075) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11437260579116744491030) (lf 6107619411) (lf 7449960495)) (node (node (lf 6375596055) (lf 13422878792) (lf 6375596055) (lf 6375596055)) (lf 8389107741) (lf 52232909840411) (lf 1153060608667254972))) (node (node (node (lf 73735) (lf 3277089) (lf 73735) (lf 73735)) (node (lf 101716705222821) (lf 138550679928886) (lf 101716705222821) (lf 101716705222821)) (lf 118210990497987) (lf 141302345474265)) (node (node (lf 5570224147) (lf 3424599) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 15906480325) (lf 131407546245291)) (node (node (lf 50031738724379) (lf 57349) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 52232641372183) (lf 1144045712696787118)) (node (node (lf 6509830175) (lf 16912539772) (lf 6509830175) (lf 6509830175)) (lf 8523341855) (lf 139103053766861) (lf 140203706269886))) (node (node (node (lf 630801) (lf 3244337) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 128656283091016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 119311039013063) (lf 7181459523)) (node (node (lf 85771907383428) (lf 3391845) (lf 85771907383428) (lf 85771907383428)) (lf 132503030833321) (lf 14027448519) (lf 68727060930661)) (node (node (lf 120409073868947) (lf 13422862408) (lf 120409073868947) (lf 120409073868947)) (lf 136351858360472) (lf 8120901719) (lf 9445818464107209818288)) (node (node (lf 3422871587) (lf 14630920282) (lf 3422871587) (lf 3422871587)) (lf 1144019321196232862) (lf 53332690001951) (lf 3187075))) (node (node (node (lf 385041) (lf 3440955) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 131956025983066) (lf 3020251173) (lf 3020251173)) (lf 12175256455500821782594) (lf 7449894951)) (node (node (lf 118208171548823) (lf 3457393) (lf 118208171548823) (lf 118208171548823)) (lf 3422855189) (lf 101553310987325458780586000) (lf 132507057823917)) (node (node (lf 10805813397) (lf 16912523388) (lf 10805813397) (lf 10805813397)) (lf 103366643761306) (lf 66526963769369) (lf 141303956054201)) (node (node (lf 95119098552483) (lf 102264782405656) (lf 95119098552483) (lf 95119098552483)) (lf 6644342851) (lf 123710025195679) (lf 3195149)))) (node (node (node (node (lf 1597603) (lf 3522841) (lf 1597603) (lf 1597603)) (node (lf 783718705347707014) (lf 136350717116456) (lf 783718705347707014) (lf 783718705347707014)) (lf 918844288368394372) (lf 1585320401457315920)) (node (node (lf 401425) (lf 3391821) (lf 401425) (lf 401425)) (node (lf 4228259887) (lf 138554572243056) (lf 4228259887) (lf 4228259887)) (lf 7315497035) (lf 8121098313)) (node (node (lf 119307280507017) (lf 3416479) (lf 119307280507017) (lf 119307280507017)) (lf 104465954168982) (lf 6107586579) (lf 8523735087)) (node (node (lf 10805829783) (lf 14630838362) (lf 10805829783) (lf 10805829783)) (lf 138551150198956) (lf 12765570287405265141786) (lf 210015244632126))) (node (node (node (lf 1122439) (lf 3178789) (lf 1122439) (lf 1122439)) (node (lf 828759099802173604) (lf 119859250413626) (lf 828759099802173604) (lf 828759099802173604)) (lf 963880284776317062) (lf 8302034753247350751392)) (node (node (lf 10403094675) (lf 3391835) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 5436465227) (lf 130857723322538)) (node (node (lf 10404368998033204142098) (lf 1187845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825541145) (lf 12617996333166656798742) (lf 7584194609)) (node (node (lf 87046200935750735069642768) (lf 10201735192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216672799) (lf 1135030266232520908) (lf 141304358969585))) (node (node (node (lf 9887797121271134814212) (lf 3391797) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102815948431523) (lf 139651399532616) (lf 102815948431523) (lf 102815948431523)) (lf 972891882211819716) (lf 7315693637)) (node (node (lf 30238650343447) (lf 3457383) (lf 30238650343447) (lf 30238650343447)) (lf 1080961228892078224) (lf 14966972619) (lf 68726792429645)) (node (node (lf 1286173) (lf 14630821978) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 53332287348761) (lf 811059)) (node (node (lf 87650737709102135901454371) (lf 15302008932) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228325409) (lf 69825364451415) (lf 3260675))) (node (node (node (lf 647199) (lf 3375425) (lf 647199) (lf 647199)) (node (lf 4094009381) (lf 125359358771296) (lf 4094009381) (lf 4094009381)) (lf 120410416455883) (lf 925797)) (node (node (lf 118209782210711) (lf 3424627) (lf 118209782210711) (lf 118209782210711)) (lf 1387139474911428628) (lf 132506252353743) (lf 9298240007368016167084)) (node (node (lf 14832345237) (lf 1187847) (lf 14832345237) (lf 14832345237)) (lf 4094124077) (lf 136903762043081) (lf 208915598770236)) (node (node (lf 1026913085091496068) (lf 123155503644696) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 6644392003) (lf 140202833862863) (lf 3326221))))) (node (node (node (node (node (lf 548883) (lf 3293455) (lf 548883) (lf 548883)) (node (lf 2751782947) (lf 138548666662936) (lf 2751782947) (lf 2751782947)) (lf 111063963566275) (lf 140202699612367)) (node (node (lf 1695889) (lf 3391811) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 139653010145376) (lf 15906218155) (lf 15906218155)) (lf 120410416439491) (lf 925769)) (node (node (lf 18143619768341) (lf 3375481) (lf 18143619768341) (lf 18143619768341)) (lf 30239992635415) (lf 8265082710607389065360) (lf 7584211051)) (node (node (lf 2214846487) (lf 11274616839) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 136904298930329) (lf 17249050813))) (node (node (node (lf 303109) (lf 3440925) (lf 303109) (lf 303109)) (node (lf 3825541159) (lf 117659958689846) (lf 3825541159) (lf 3825541159)) (lf 47833655337027) (lf 123710025212121)) (node (node (lf 1712273) (lf 3375445) (lf 1712273) (lf 1712273)) (lf 4228243495) (lf 13758980293) (lf 59930565173323)) (node (node (lf 7969714099905612644488) (lf 3359103) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 466999) (lf 186922882973716) (lf 140203907735727)) (node (node (lf 14966579355) (lf 15704342535) (lf 14966579355) (lf 14966579355)) (lf 4228341807) (lf 999920078253801626) (lf 141304358887615))) (node (node (node (lf 79791760605864921497911300) (lf 3162411) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (lf 48933166964805) (lf 827491)) (node (node (lf 1677893651) (lf 3318163) (lf 1677893651) (lf 1677893651)) (lf 7583703087) (lf 6375989323) (lf 62129722712165)) (node (node (lf 120407194837147) (lf 11274616837) (lf 120407194837147) (lf 120407194837147)) (lf 8120639513) (lf 122060287959190) (lf 141303419347153)) (node (node (lf 1008894837821505680) (lf 12482723857) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 140200551866543) (lf 1826911) (lf 141304224686305))) (node (node (node (lf 1417349) (lf 3408183) (lf 1417349) (lf 1417349)) (node (lf 129205167055019) (lf 131955757547606) (lf 129205167055019) (lf 129205167055019)) (lf 972891882211803272) (lf 15369543845)) (node (node (lf 47832447049751) (lf 3441003) (lf 47832447049751) (lf 47832447049751)) (lf 3959873587) (lf 8781650092566125297862) (lf 132507057873101)) (node (node (lf 4093911069) (lf 15704342533) (lf 4093911069) (lf 4093911069)) (lf 105016045559979) (lf 8120967257) (lf 2072805)) (node (node (lf 1351717) (lf 16644186232) (lf 1351717) (lf 1351717)) (lf 1441185969646010400) (lf 69825364418591) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 1335429) (lf 1335429)) (node (lf 3691307043) (lf 109962437656616) (lf 3691307043) (lf 3691307043)) (lf 6778560579) (lf 8265145767599913156766)) (node (node (lf 1433759) (lf 3211591) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 138553766936676) (lf 12684992677) (lf 12684992677)) (lf 981897982156300482) (lf 598057)) (node (node (lf 84628054252200188107210772) (lf 3473785) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11437260579666835947542) (lf 745555) (lf 69826572574767)) (node (node (lf 4228112411) (lf 12482723847) (lf 4228112411) (lf 4228112411)) (lf 8389107757) (lf 1794139) (lf 16980484285))) (node (node (node (lf 1351813) (lf 3178785) (lf 1351813) (lf 1351813)) (node (lf 101716705222823) (lf 128655075131446) (lf 101716705222823) (lf 101716705222823)) (lf 5839118407) (lf 141302345490641)) (node (node (lf 3422724115) (lf 3539285) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 14832771277) (lf 13355938164705535279146)) (node (node (lf 7969822190145161560200) (lf 3473791) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655849) (lf 1761367) (lf 1144046262788374702)) (node (node (lf 8191210140627843104918) (lf 16643981319) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228309023) (lf 123709890977997) (lf 140754603065534))) (node (node (node (lf 7379454313395251101828) (lf 3309867) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831894059) (lf 119860189937736) (lf 58827831894059) (lf 58827831894059)) (lf 114912455614661) (lf 876643)) (node (node (lf 204821) (lf 3440993) (lf 204821) (lf 204821)) (lf 91882494582086001678942224) (lf 7449862223) (lf 59930565189677)) (node (node (lf 102815008776339) (lf 12482723845) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 1777753) (lf 1153054011731837136)) (node (node (lf 2885984291) (lf 14362001425) (lf 2885984291) (lf 2885984291)) (lf 860289795624386718) (lf 53332690034719) (lf 1157564759124345056))) (node (node (node (lf 1679533) (lf 3522871) (lf 1679533) (lf 1679533)) (node (lf 1053944579064430763) (lf 123159932829786) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829174300739) (lf 811047)) (node (node (lf 100615582834835) (lf 3309933) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 53331750395977) (lf 130307900350637)) (node (node (lf 10537361557) (lf 16643981317) (lf 10537361557) (lf 10537361557)) (lf 104466222637226) (lf 8120901657) (lf 17249018073)) (node (node (lf 6778331173) (lf 17046839422) (lf 6778331173) (lf 6778331173)) (lf 1597507) (lf 123710025195735) (lf 3211529)))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 125355600674856) (lf 100616656707747) (lf 100616656707747)) (lf 97926681079912863791333380) (lf 1843297)) (node (node (lf 1187857) (lf 3195211) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 138554169589866) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 8121000009)) (node (node (lf 101715631349911) (lf 3219847) (lf 101715631349911) (lf 101715631349911)) (lf 105015777091735) (lf 5839151171) (lf 69826438324303)) (node (node (lf 6375858207) (lf 14362001415) (lf 6375858207) (lf 6375858207)) (lf 139100906021037) (lf 1558297154224275530) (lf 2089087))) (node (node (node (lf 188423) (lf 3359011) (lf 188423) (lf 188423)) (node (lf 101716168319113) (lf 139650191573046) (lf 101716168319113) (lf 101716168319113)) (lf 118211393167559) (lf 141302345474257)) (node (node (lf 3422773267) (lf 3473751) (lf 3422773267) (lf 3422773267)) (lf 12819226795) (lf 15906611405) (lf 130307900137643)) (node (node (lf 50031738740763) (lf 1105925) (lf 50031738740763) (lf 50031738740763)) (lf 466985) (lf 12617996333166656897094) (lf 1974385)) (node (node (lf 2214830105) (lf 17046683655) (lf 2214830105) (lf 2214830105)) (lf 69823216705591) (lf 139103053766813) (lf 141304359002361))) (node (node (node (lf 368669) (lf 3260721) (lf 368669) (lf 368669)) (node (lf 10994736881380318609451) (lf 131954818023496) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 114912455614601) (lf 7181459491)) (node (node (lf 85772108734596) (lf 3424613) (lf 85772108734596) (lf 85772108734596)) (lf 797232803100295312) (lf 14966989007) (lf 62129722662989)) (node (node (lf 837756402579759250) (lf 14362001413) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 5973401625) (lf 1153054011731607728)) (node (node (lf 6644097059) (lf 15033171985) (lf 6644097059) (lf 6644097059)) (lf 1144019320927797406) (lf 69825498701903) (lf 3195139))) (node (node (node (lf 647185) (lf 3522875) (lf 647185) (lf 647185)) (node (lf 7315234859) (lf 136354072559706) (lf 7315234859) (lf 7315234859)) (lf 12175328513094859710530) (lf 6644359207)) (node (node (lf 118209782161559) (lf 3482023) (lf 118209782161559) (lf 118209782161559)) (lf 4094107669) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 12684894365) (lf 17046683653) (lf 12684894365) (lf 12684894365)) (lf 104466155389082) (lf 123709622509769) (lf 140754200232120)) (node (node (lf 125905424130211) (lf 109961363914776) (lf 125905424130211) (lf 125905424130211)) (lf 5033746499) (lf 123710025162959) (lf 3244301)))) (node (node (node (node (lf 873787397950718084) (lf 3162395) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 819750800901554310) (lf 138549740404776) (lf 819750800901554310) (lf 819750800901554310)) (lf 1026930679425286276) (lf 1585320401457315872)) (node (node (lf 663569) (lf 3490127) (lf 663569) (lf 663569)) (node (lf 7449485359) (lf 139654083887216) (lf 7449485359) (lf 7449485359)) (lf 5436448837) (lf 8121098281)) (node (node (lf 119309428007063) (lf 3441021) (lf 119309428007063) (lf 119309428007063)) (lf 101167352037526) (lf 5973368901) (lf 140203907735787)) (node (node (lf 12819112095) (lf 15033171975) (lf 12819112095) (lf 12819112095)) (lf 138551150198940) (lf 122610379350219) (lf 210015244501054))) (node (node (node (lf 1237127) (lf 3195173) (lf 1237127) (lf 1237127)) (node (lf 792726454291169416) (lf 123157785346106) (lf 792726454291169416) (lf 792726454291169416)) (lf 963883583378350214) (lf 9445746397716005191840)) (node (node (lf 10403111059) (lf 3440987) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 10404369013426501156891) (lf 1089553) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8120639529) (lf 12617996332616565440534) (lf 7583965233)) (node (node (lf 123705863954589) (lf 11274616849) (lf 123705863954589) (lf 123705863954589)) (lf 96114251522628260181950494) (lf 1008927827197264028) (lf 141304358969569))) (node (node (node (lf 1286289) (lf 3424565) (lf 1286289) (lf 1286289)) (node (lf 129204227498147) (lf 119861129461846) (lf 129204227498147) (lf 129204227498147)) (lf 7969930299079227113608) (lf 7315693605)) (node (node (lf 47830836387863) (lf 3539303) (lf 47830836387863) (lf 47830836387863)) (lf 450611) (lf 16040714443) (lf 68726792429613)) (node (node (lf 2214830107) (lf 15033171973) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051482) (lf 66526426882121) (lf 679987)) (node (node (lf 11208532131) (lf 15704342545) (lf 11208532131) (lf 11208532131)) (lf 4228259873) (lf 52232909938719) (lf 3293443))) (node (node (node (lf 647215) (lf 3408193) (lf 647215) (lf 647215)) (node (lf 7315365933) (lf 128657893703776) (lf 7315365933) (lf 7315365933)) (lf 129206509478091) (lf 991333)) (node (node (lf 6715326495144419672198) (lf 3473779) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1387141673934684180) (lf 123709085556937) (lf 9298240007368015970476)) (node (node (lf 14832607389) (lf 1105937) (lf 14832607389) (lf 14832607389)) (lf 8389107771) (lf 119311441666201) (lf 25502392380)) (node (node (lf 1026915284114751620) (lf 125354526933016) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 97322144410151951708749891) (lf 140202833862815) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p2307655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x308e33f89dc98430d043b64c1f87460dba60ec58515bb1a2c4e647d58faa2b7260dc42b0a6d3066365877a95772aec4554c178eb2278a60ac92316aa149a609c0cf05f5304612582510b32165c09a813908e611b456c4895922a22521cfc403094e10821cec39f00d60e72607c77f12321fb44938acc981b12cc20e4c0b94fa15e45314c09981229442bc8a4c981315f42c18a60980f12cc2104c058cfa298a601cc0314361a1c5074c038d1e1a2452b4c0180c2018c05387010eb12ffe347895497fb1a043418a0e88ab151c22a854c95d316dc57448e389be134c3ab45918f0224643f688e311f21aac2c8876097f71c9427d875697f316143214bf786761db25fac75905661d3a5f9c7e5119a187a5f8c217063d2fbe2fb84370a952fb61db8bce97d7259c365896297d30a7c1f54be7969e24225f2c3b10f392f8e101831e97c31fb4458853697bf1e7c5eec77b17b72d2c48c4bd98e3e2c725ebc7ed124e2f3a5eac5d317812f161c6877e97830ec43cf4b89967614da45ac90d11692d9657e853690bb24a4458410b82162e244b78341004e00943b689090fca217417e875f16c92d76013802505be2d72261c4c10985202646487e381021f8c4044b8986722e225dcc3a3179d2eae1c2835e97132eac0858027004a2e225d5c95701b22eac5dc857d12a61d94340896297730c945e2832b12952ec65e0852c975b22a448e88cc9757255c0858bad01b2042c4ab8027004a2eac4af8763177225cc456838d0fd221841804bad8af2257c5d5c029004a008c0dd8115102e1f94454852c96d310942a64b45880210ea085c55702152cb60aa83768de71bcc038410b9762255c06c810b168a252a39cc71b0f35042e4ab873902160e8c1d889770f6217e45d5410b81b22da4085854f01b21d8c2a38b2d12e51ce608581090e720ec45d68976973b2ae43bf4739804e009439c8977173a25cc1c683e7177e0c0239cc56912be1f143e489730e7225aa37bc6f70eb12ed637b8bb495732ae442f4bd3957222aa5e8c3c506e12f3e2e9879e979b0c9418e4bcb8f362f265a588ca978f2ef440b4b458a9e2f141a58b45128d2f1649e89370a8e152418f831d035a13845e1c2bb01292f0645586250fcf1f9c4674aeb95d6249a5dfcbbd10fd130e261879a977b247442e4bbb8aee151a5dccb3312b62ede2f7854691ab247446a4bb58df201c25d9c9111037234c40d4bb18ade25ba5d7c2b906ed2eb63df8bab8ad2257a5b4cb6912ed2ea6388867a90cb2194494887c965b171c1c68b2d0f3d2da62a7856916d2257a5d3c7e712152e961c683e6974719c43ce4ba190a2207e48a881e973f242c4868880973b1eec3db895f0aea25ba5cdc1ad07ad2e663cf84cf0f392e5e3af85289003020409e88011043245c4104b95971a216a5c9c70b0f352e465a6879e971f14dc266879a8e1b1c343cd4b8d8fda249c3cf4b8b86960c725c4c76312e62e241c68300971321843f488ad170d1ce60138025071a0c0442d885d0e72217a5c3c029004a2e1239cc7ed0fca1f9c493887f123e1e741f287390ef92e16286852897070dfc3bf4b818ec2216c49488f896ff180424585ac96fb00a4012852c96f724245bcc91d12352dde4848b758fca246c3bf4b738eda24243f2885d06012cce014802516652dc656a885a96df17343cf4b6d8b8e151a5b5c5770a0a190a5b4c5f90a8d2d9e302854c96cb00a401289090fca22a42944b6386960c7a5b0c7ed124e1e725afc48d0b59218e3f5886296b32d644544b5d85fa2d6e42e8b598fca24243b64b578a522d563f488ac96a722b45a8c8d310c12d3e48e88a8969b241c5a5c929124d2d26301854c968f0e8c1914843920a210a5a2c6830eca258a5a1c35d10e31fb44384b4185c22cfe013802505f92cf63d18b3b916a24344964891920a224259cc64f0ec12cde28a85db166b10bc29b4b338a1e14a2586cb0d10b92cc6412884d91e62132597c2e1070a0be2596c2df124e24b43f687e710b621f443482fb07ce041c1874b2b8532094a594c3f3093611d420b8895122a222258fc4e3163d2c9e13486c2964b192436586aa964719243658ac90d562c8648c892911c52c7e15f8094963b1ef43d64b1b8c921ac258cc69115012c5e25585aa962b19f45404b138e4a2c463dc87ac961f1d9c3b18aaa961b24744844b0b81ce03945604b09819e27f246ec8f711b92c1e1e4860d0f692c160aa85a895f32be45404b0381c20c3a580c20b06192bfe06785390a4e2bf657588b095f712dc35d4af98cfa29f257bc3c906e12bd62a78545154d2bce3f2885d05f52bc63dc8aef8e3e1eba576c7d700152bae3f688a695af002c0f88ad695d316d40384ae7878e0dda572c6bd0d860a4c255807095c70aec0f24ae18ec62a1256fc8010feb01743ec87f495bb1f4c0054adb891a1b0256cc00b15af01743e989150fe52b56494886495a71ffc48a88a095a3122c567c6070b492b361db879c95971b54564c38d0ef92b1e2098a50958b10cc2438406958719fc53e4ac1841e084455fc00b01021f5c48b8800957b20040404abb8ef62ae63f3891e956f0d240964ab58d0a2a02559caa70ed92ac6199876c955f2abc530857114992abe2ad855f14a12aae5558aad951a19f454d4aab8cfe1a145454aa7954e2aa62b3855514c12a9e53485511505) (ReplayFast.packedGroup 6 0x335e2a88c5c99ab0dfc5214cd38962141a668c32f199f0b9c666c3a50619332e47d8760888f111c222861c99932ff4663ca530d1e285a5e1c0411785331639383c70f5d330e16987270ead317e2b2850f18bd33061e687b0997f0b8416f8a22997b0f3430687b0997726c404a4cb98d0229323ffc9150ffd32de201849097e71d845f98536996b1f443d64cb3810203a440288f3102932c617082f8995f0f141914cad820e315a655c91f0f013156362877a80c7020c02f80630ec61d942e289dd187a1d944ee80a70146190c2c18c5499531b542098c9f8ef631ae5e985249157243445548d7921a235a62ac68113992b7634089dc8d231a1c4f14085810a279c3b186909033243440c46918d2202144f389d100be018c2bc85c48d23020c4e8808513ce151c06c8691138a27ac05380a300be018c2e286430f7e27bc1d8886985be2f141938ca88d2327ac4e8808513ce31542bc8691137a0e340678339178a247c486885f060231ac0f38c4b138102164e8805f00c602144348c9f0b8a020c05380a315ba020c31a854701ee1fa44de4c9f93d62f964848927923a246c5e24869993e27bc4f5868513c6020c05380a300be018c4e28869124e2f943b6854f0c8617125f2c0a7014a2424485891d121a246c496877b0d8a1d543828be4924f21a44e28083014e028c02f8063066a17144de857b0c8521a64e28c9f13de0ec443480d90106017c03185470c6a1712434c9c5193e27bc4f58333178a247c48c890d125221a44938ba3062532a648f8c73061d21be442886e810b274464f868513c61e140424c9f8d0a278c64f8c550d0a278c04180a701461f0456ec6430aee2b7262ac05f00c61712611c01b017e3152042c0a7014a1d6404280870dca1cd46114c3d8f9230f2653c7050f3931ee1d183ab18f523d647b88f497cf2f9c2924c538f8e190a5a8c6f1014e029462948ad915a2d4417d4ca587561e72651c70b08562e243cd4ca181c20cc463283b118f20c3a638cc7119252c2e1878b0b0619200e4018080993f1ee4638c0a7014a31c2468c8d311a13276364877a9937006c0aa8c5499332c843564c978f7e1f0464989e6992b1b143a94c938d0a278a648c3c50f5d323e42e88ca991b1dfc0f7892510c60be2645cbdb0efd32163bd8aed97b61e6a458c61f0efe1fb65bc88cc8d23028c05080f7069a04b2313c2df05f116fe2ba88b08107018c02f80830c4e17e430185be8c4f1a442e389ef0c4e276464289e315da1b9405380a518461c143ac87c313ce159c3cd89270fda241c5fb4c23814e02943ab87890ea52bb65768c23014e029404380850de21cd43a94c85990a1a42644c7050f35321e39986ba990b1a145764c83819e0bf2640c56509e61872313c6910c4e2bb263fc30d18fb24b4639c90d10d12d6649688db921a236a313c62713dd27262b787e5819e1e4e5ac85268c4f020c2f789d50a1e18ac31386910b8e029c052833b0fca1fb445d89270b321e6c3cf81310e0a0e8c1d589c906e21e4c3aa870b13c51f9648387e5120e229c05380a301421db42b589cd08ca119c2a18409024e030c295498181ee04b23f4c56f18411f963b6856f13791a46041806300be17142f785c28107171c043808313a21a444f786130c2a189c2d885a113021fa44f589e70aaa31cc3b6890712121fb43f2892712361e7c3bf83a307560de463dc37113911a46031805f0d2217142f985c28d231d8c3b387850f1a279c34889dc98f322e4469886c97e722cc48e88fa91532fcc4544c778a1a10ac2098c758a6e2bf42924c73814602841928347025a26f2638c7590de2308a637c90918db1f944548c2691630d1c0dd876d0c3e1f9e3f3890a8fd32744050898101461fa409689bd0aae14342e3806300be1d8c2e285c3019e17cc62b89ef114e1fb4458892718ca271418e83a30f3d1fa64c089d10b8e028c050805f12820c9463689bd024e0d3c06180d51382006c05380a100c625043b28c6b0842218423387e9139a22b42a98c5696cb2d9462b4c6d864a14342ab80cf18ae229c45687ed0fd222c44308c65138a0d2c4e08c6b8ec61d944f589dd071a07bc1804c6981c206ec29c8c6391621fb4465861e95ff06ec30f4aed8ec6279a4c0c0d913a214342e380a7014226044f385550a7222c43f688a70a4a10242338adc9303171c06c89d10a1a26044de855715fd260605180a100be25044c080ef069a0354097498181b2274428680a7014602840418981138a040c16f80bb025e0c941a789c115da21b43f488b90a7214fc2a9842518c5319e42e890698cb038429c4c6388ca2732630c8a701c21fb4458853898b3316417d4c5f8826149262ec50d0a49316e2e4861c98b3217442d4c578a1a149a62ac4910b59314e3e18758910724cc1f387eb8fd6220a628c5d30f35313e286852717a61e02626c2e7061d312e05280a106960912624c22307c9311e28b87d4988b0384621c3a5061d3106365877c95db082c18847d7922e1f5a3ecc7d9081e2bb256fcadf010130fe13e827907d930f633e89e298770b7c1874c398d621ab424e8474986f1c445f24c35836a0ebc1f54b85819e2e12619c37b07cd305e19d82e106f60be23f9c7f300b91a4605380a50d22305a618c5c70c8130be33f89e6985b0e3419d8c2b8efe30a65bd876c984f1434612c0cf0a4d)) (q (ReplayFast.packedGroup 6 0x22ac45f4b9587562e544ae4d4f90422af26a6c5150a71352e19f832d141525761bd895c9a9335246a58a6f0bba29826a5c5cd0ba6297a6a4ca8714da172453d4d4785ce0c326a2c60b0c1a005a6a1c4d709c211926a0c3a506fe0f9269fc2690df934f627884ed15bd116e22d87529a7728bc3658a2c9a73069c0ac4d3785720af40f24d3584d21b9c35e4d318dce1aea67ec09309ba1b0c494826a9997010c01f854898ef1a1c4fb4c4f89c211024dcc0ff0a9126a64d489b587561e7a4d8ca990d962a424d6c7070d5526a65e08a22932b265454986cb151526961db879e9343023c399499d811e184a4c4c1ab020126164c48984933306ac081404f8142013a4cac6c90daa2a224c8c9fb01c228a24c4c98914c2158c4fe498d81f60c724c4c55b0aea27e24c2ca8314d21574502497f8d7624a4381491d83c224724bac1ef165d25a6516834d13fd2576170833703de0be249dc3a5065e0f9249bc48d080d24a635d82870d850d0e0dd834307d9247614181fa922f0b9c1d2832f04160c34432c86507c924562a88c4e921b154c63b401f92da007a480c959120123fe4a688fe91fb25d447e48f992c223e247bc97111ed23ce4bc88f291c325a447048d392aa234a463c945118d23064b288c0917b252445e48bb92a222ea45cc95d117102564a08094913f24fc44f403d805600f2019c939006521ee010887a920b00bc67e4903855a34c2027c02b009d012e015804a809b00ac0264047813200d402340959276025200bc0170129005600a80948027004c04a401f935a007a480c999003d23fe4c6801e91fb26d400f48f99342007a47bc9b1003d23ce4dc801e91c326a400f48d3932a007a463c985003d23064d2801e917b262400f48bb9322007a45cc99d003d227e4bf801e8117022c00f40898112007a021c043003d0106020801e807b00f400f40338066007a43dc937003d0236046801e807f00fc00f405d90f60172005c87b0015020646380808fbf231c3ef47f991e61fe23f0c8f30fc11f7647987dc90af23cc42b47db920a1f6a44ec90511c1210648288409027241440947f1920a1fc244bc917112d212648b8848907f245c41f4847922a211a407c915101d20ae486882a910f247466544a3923a128a1ffc91d07fd221648e88bc90e724744394829925220a2405c929101521de49488ba901b22144064199910a06620b5c88502d502e644280b89077221443b481d910a2072268c8d309a1201e46988068ffb234c3fe483991a6230241bc8d31171077647b81dc8ec3240c3b0482d92021d82415c8fd0ec120a647c8760904f23fc3b044d1913e1342251c89d09450ffe44383fe83bb20e40ee480d90760772405c83703b90666416819882d720ac0b54807905205aa402c82702d502e640680b88ffb202c05c4081900e02023fcc805010101763fe805c8fef1fdc02e47e18ff20172005c7e100151f7e3ef800a8fbb1f7400547db8fb6002a560c03915812ace5598a828fa7009c3e94c01814a30025d4c64f175105be1a7816e99ef0d3c67b4b5d865a2d72699c55b17ed03ae01b80ea859f027416741bd813606f20f9c02703e503b601b80ec81d300dc07442138072084a218c03b0861105e0148416965300a459444f5813e13d227bc09f09ed011e011804699fb0a0c67e4d31814a34c2669c0a719a52d160218b44981b00c46064c078062301a285c0a70a1511060218440887b010c21e443f808610fa21dc0430875107e018841e809f00f40274507814e141a284c0a70a11034e01680d281ab00b406a42d7814a0b5a16dc0a505b50b7605282dc838b028c0e241c981460722025c03d0095013601e804c965709cc5954b1f80862c7a07fc03f01fd040601f8100820700fc081441d8062107206bc02d01ad0b6605282d8840300bc10041c78146071a10fc041043d0876020821c884300c421044238062108a0ffc02f03fd07f601781fc83f700bc0fd40bd805a02f265bc4a7196d0e7e018839e8fa7191c3288653001607cc3e98915107934c614082d89a5f06ec19c83e69a5b05fc2e28d2b80de0e8259cc48b0b4923ee48e88fb167134a624586ba9a4f139426b87569a4b1d4426c87589a4701242324d2186562c0a474c8f711d1246e48d876c9a3f01240974d1d85f2217e486885e91cb24744724d1b883619a248dc91b121134660d383708dcf1b9c37480709a2f09841b747ff8ffe020268ac28704d9344e2fc87b09a230e543bf42a985560aa41864d0f877a34362ec879e8ff7017446387fa9a1705f431e4d098d921df2683c75109621d5a682cb791165340e21285448faf1f5c0054d01853a0a6c1864cff84ce0dba445c917111505be2c48776817b02f40b780d499fb07840ff4cfb8092049267cc1e306dd33de0248589025933d618881e7040608f2679c04908cd246e48e891b0ef933c638287b499df15f43bb4ced8e221e6a675c4f715a72b4c0404ce984d20dba673c6030f692ece5d9811299cb05b41b84ce389f21192670c6e30dca1da2572c5050ead242e485890d125a1e6a37ec37706de05c457246f38dea1bca37dc6fb00de1bf21e9c2e7076e0d7a1e8c3d3011e0f4266fc91f119e1dfc0b3861e99bb179c3cf456181c2158429d4cdb942a2a045438a3f059a0eac1f24cd9857209b22ddc5b90b7601c211bc23708cd) (q (ReplayFast.packedGroup 6 0x36d26edc1e304d5375e50f8337143e0b842c78dd715420eac6ec895d1b41376642d8bbd16962f3c3cf8a6b0b8e16042a38b6d01ee28d25b6c86712560c3c3cf80d916d9375e4f489b30ace1db44848bbd075637561b28c1688ab11540ee4dcf8d062a4222ac4551b9d374e1bd84a29ba314345364dcf94421a343b18aa29b9b0e9451b4dc5915a315a22ac76308aa37126e5ca17068227c42e385d3142203dc2a3857f0d2e283a22ac4550ec60cfc3418dc69b6b159c3b68909169e36d21b2c5670eda241c5a5879f0bae17643ce8909177a36b44398b4f03d2009c17083649b931d9c4ed436588d60d94288852507ea221a1b2c7dd0fb62094401813d06c9371e3b38a8c9b8b28743b3867f142d0d9615283649b870de4098835e9b7b159c3b68909177a36b44838b4b169e1e6c3ce85d90bae0ee46dac7ff10061fcc20687db08d7144c0648792881b1444206852488ab1d8c2358dbd0b8e0b841d5837b08aa1a0c3b3878d0b522a34098856706be1db45d3887488ab0b841d5837b0946163c3b1846b1b061e743828dbd0ba6175c2ec85c71b6a32c442d8863177a21c4489887f06be0d741f383e50262057c152809b0c320b0c16682c90eda2a6c4b789af140a29a46df87550ffe28cc3f985ad01ee125c26984550a0d36d62c7876308d6360c1d5879d06f636f42eb85d905c207bc3b38a8d1346276c2b3876d1b6a24226dfc2e1135e27946df885b15aa21c41878d6b01620d7a6dfc2e11b5a0bec06489af13ca35ac6df88669ad70c3c1548d6b01d537066c98a329b7f21cc1af880106b936f66c189b49b77130c30e4db98ace1db26c1c92d10be24cc3f583ab06f6360a6dbcbbf04a911ae170858f137e261c50e856707560dec235876d0f3a1e7c48485d90bae36d65de88731b5a0bec1af835d019220026d9c13d166209526d8c4130a592efe28886551055128e0678d2f177e0bea12fc25f0d7911ae49987eb125a217c1bd83ab130e251c4df858f19621b5c251846a9b2f143429c46d786f606d41f344a383e2365a235c92d10be36b449987eb125621cc17083ab06f6353c1f2835f06ba32c417d807f015a073c09e8823104a21043ed88570fc207cc20782cf08d61b5c27884a29b5f14344154dad85c20e0c6d5c0d105f5353e49987eb125621cc496885f05c20eac1bd835f06ba0bec1f280ad027a0a646a74da5802e004c0204ae1815a04f2400c2a5100107760ee8ae11b11368e3468a1495c307745704d9b907624ca225c70b150107760ee8977136e27b45108aa514f6143c3b18aa3067e159c3b689090896356e3b38a90889707bc6ad41dd83ba112c6cd8da50b9a368a6d4c76714e1369e19f838185c20e026d2c44b067e159c3b68907169626d26d1c69914e21d9c53c4d9b9b3629e455085cd172b2e546d0c765151d2dc65b8895c9b3f19f453a4d9d8ec629da6cdc7670ec62a3453b85cd1729366628885130fa9112e50f8a130a1e17343b18a1d089636526cbc767142d36562e689b48897159c496893111562e9c46885270a4a1db4610861d0c3e030c22583251a9627c40d88a0f0afe03dc0944c258ad2309228ec51d0fb5364e07b85469b231a3453b4d8f8caa363628d88869b1713a430e4d89942a361e3468a829b0b287c3468aa09b070f946c0c229196113be277861c9aff03dc18e43818702232e0f682f883bb35240ee86590ece2a144d9897314d62a9417089b50aa214344968931115622d4465882a9afb0cfc3b64be197c2241a608c875117e30441ae4d7b8aa2154c5284d798fd624ca6bbc2cd066e0f926b8c64f0e22221c6b4c92b0f35359e3278a889ac31c445444bd797ae241a6aecd63125935563418a2093ab04e456c4917813e026c3114445910a35c42cc41dd83ba355c4ea8aa7088a297c2868d54888b143c22285c914d228444ab89cf132e245a6abca7d14c6172453849d59ad22b842e48d5c8933275400b8013002a22e20eec1dd154e12645468963142e268c53e8a63067e0b84286876d1212241c4888b4f110e2174465c8d10a6e35b430e4499954e12645348a1112ae273c4cb8a5f067e07bc28788ca89331434222850d093235564ad899b13a6284c53b891783de0cfc465c76d1ab6242224cc2e10a1a358450e86471052241c6994445942a2a0c19f82e11aad07766b381dc84130b3448b41dd9aee258c50b89a314fa298c53882e10a1a07745a78885110e149c292859707fa032424d82090a6e2174465861d097a35521fdc41700162232104c5250936149c06483fd1346258c2628d5483bb143417089db1346258c45988cd0a6e14e430e861f097e061c1fd8829105a209c45388390a4e14942cb80cf01920fc4222849f082e222440788950ffe1f540748477041207a412681dc87f7187425f89a312c60fec6b688a710ee16642cb813909323556329864f1aa935b61fd85270a4a0324222849f1ad935de6ae8d611aeb1d8c50f4d7385c2221a6b8c5390c8e0634443813b05c635be3ed88229adb105c44486530fa935ae40988029acf359c6b4c76314d5359e2a88ae0934b26946b2c8871255358e323882a9ac3191c2878d5f85c21d84431895c9abb1d8c53c4d5b85c22d3c5de888705fa32c4325864d01a203241c087d50fe6356620a85249aaf1db46a9cd531211355623b87db1131354e32388869aa3) (ReplayFast.packedGroup 6 0x2a2a1b2c33906c92e5650d87650cfa285a566c0791aea01e41708763136627a41d5837b066e0d945038b950b9a17642eb85d314d6376471285811b5a28d46a78acd16da21cc19f4e2b81b2365a714c50d0a6d35de1bd8d769c4b171c2e98dcb14d536fe26d84909b1336fc2d2407983ba01e43bc87cc9b07379c6dc40799b1201e47128a1d066e360a713c0d118ad360e03c8e251b062872712c92d1c472e9c710c56717ed387e54a8649151938761bd8d2e9c2b1a344f84deb953637863448a1c9bab04d42cc4dd381d214fa6dfc1a70b5536063fc88349afb086c18d4b5b96b61db234fc69f14cd352e3468a1e900319c4186407980f2362219fc2e105f60d7c1ae80c90322200203cc079067e26d25adc91111a2245a19fc5cd1336274c5098a7707560cfa4a3c84904a91f9e20284db087501e66c089b505c217642eb85d300f226fc4a38987143a282c2b38d4b0eda0edc566846b1212241c5a78bbd15aa35ac6a382a9019e309455e82fd039a377203cc7e7067a163c2b480cf1bc201e451983b706c901e62eb85d916b60ee403c47e79afa027c04d89e50ace1f9a6bec5d30bae17642c78d7d14660edc1948acd06f636fa6bec2e10ace35f44838ad507560cfc01b8039062a262a19fc33f0ace35f44848bbd1ba936066c082e11ba628741a085671842033c4848bbd06f60bea6e9c33d07560d961708dd280f3033c2b4833d0bae17641708c2116b6242403c8bbd06ca0bf26f0c09f0136026431281151032233a5adc0cf0ad20cf41708c2116b624244888b4f177a206c5a082fd03d2378401b8035022136066c08a1d136a37ac4f84d819b0226d26f9c2470d7936062e38dc70756360404f809b13ca1f9e31287e71af9371e2a785671be62a9a6c0cd81174e35f4550885f12ba371a6c0c5d30b8e0b8443a8d81070638541af8a0514d204c407b85ad0a8e153420284db0afe10ea6c0c88110ea175c2ec858f05c20dec19b83e506be0b146c089af157a208409e8ae116a637ea6c0cd7d12122ef46c04e15867e1db45868dac96b70cfc5ad4df38a8e03dc5024dc186ba0d84177813c92eb1294283483d86fe06ec1f341dd83ba20f44ba4d87820e187a41ec83d03ba361c50a8a130756386a6c3c337107a0b840ee83851b0e28544df8947130e284c2e68e1b17060eec1dc891f1232217c43b8b4b19620bec3cd850f019220ac2cb81d11c29361e0ee8dc11be6361a6e0c83d03ba0b841c283ab1c36266c4e98b83123221c45a5835d0f3a1e7c5cc82a50bb2370270dc5cd1bfd38665ed879e92f711dc44d805d12f6002a70bc7651345385626483fd157d02c60c680b10279384e0cb85d115793846410813c9c1f217c43a4e0d802a22f2705c01511ed2d765ae894a9c13248c468861e9c0f02ac28c85389c0b1c4454a4e0389d6188a085c0250046042c0884e0181ee04aa6fec1e915b1369e28c80b10a712d6e5ad8da6907b077441e8975950e288419b8b83123e2e9c42f8db912ea2a8c6f7c765152120f60ee83ab107a28546c48def066e37f26ffcded0f3d37f66ff879f1bfa24b26ffc2e1070a06441af88751bfb217c4ba8df49bdf37bc38e8ded0f3937be50a89d7133e163c19b8dee8d530b8448f891910be20ac438835f06ba076c354825500ae07b409e80c905fd37be6e08b991bdb37944954dc1870a1fe44128dc117052d0e5a1885a9b830b8448f891910be21c4570835e907b163c17083851706247c48c885f10e22d2c1af835d0f3a1e7c15285d90bae20f46e0854f1bda26fc4c387f9104a37bc5704ded8a9e247c2c783851bda37be19287769bdb0a9442f82e119620e0417d8ae103d21484412882b109a1aa412a4dc1970624645a5879f0bae17643ce838505c221c41ae82a506be248c468891f10be22ac5bc858f16fa37ec6e089bf130e1fe455e8825027a034417f8527039e37726e0c3371b81378e06882fe9b9716046c94dc1915637ec3cf85d90b8e1e741528bcf10be163c1708cb11b5a0e0417d8ae103d2033c41188251bda37bc426858104aa2db42a38bbf01ee262c3ed483d8bae17642e38b83123e2e9c42f88ab0b1e0b841c28dc1137e261c50e87ff157a159c6dc883d104237ec6a5813d1b96015c068865905fe073c0f94dc19706247c42f858f070a378c2a78aa70ace15a44d789e5140a2af44108ae106523702570c2e11b5a2b8417d4de39706247c42f88ab05c20e145be8de3067e26bc4f28abd104237ec09e80d105fe149c0f48ddc9bf7144c06485269bc72e0c48f88ab16fa248c468891916962e9c42f82e1070a36e46588dad07020bec4d789e503d203246f14df99ac6247a6fbc0cf1be20bea6fac76514f937ce3b28a7d12ea37c6431892517052e3e2f28b8e899b133429b4b898bca2e2439c4def932e273c6f14ded9376260c6f14deb8b8e174c50880f70a8e15fc6f4c68b141d379e4848de596f22e0a6f1cdbd1b77175c6dd4de18ace1ffc55e8de11bba1e4a6f0c0cd018e1fcc20687d69baf193432587d68f33174c6cb41dd83ba2a143b18d8888ab1c4453f41dd83ba115450f8aa51bae1e645034ddf984a377628885130fad1e663cc8aa10eca1a0c5474dbd8ffe200c3ed840d0fe51e66067833d0ad225cc4f489b305c2163c6108909120e2ef45a58dad07020bf40f483651b7a0eec1dc87990e72)))) (q (q (ReplayFast.packedGroup 6 0x193c4164ec789b20252462c011001e003478e88f7129a04141a982df064e00ac017857503763084483891315aa1fac462830d07d6080c1618ec6918b25341d6893f12720ebc008800f001a3c7447b85bf0aea06ec610891111a2189426087f9118a0ec44848b4f1e22309428785ec9e3f0b7c1938f1a9e3b253416f83270022003c006876311fa3c6e1c68f19819e3c5e17d885f1e2b247c5e24f13929a0194008800f001a0e8c1d283b1117625e43db87af0f62180c305860d1a722ebc04a4f11929a03842ae81bb064e033c0878c6d102d3c3e1c68f0d819e155c17d886116aa309a785ceff12d91e0e36a87829b6315b46d84c618a1e155c61385dd18c13c263b289649e0f136c2a64e319c621df234cc69911793c1638b87fe877b0ef418781950f3d3c0e056813a9b0f1a5c4b243938726361a780c76d18ce14ea77fc031005614142bb84669dfb17343cf859907463bee09883709df3080c1204ef78aaa1db2213c427157d3bd637886689de71d8c47e4ef18c8e2fca763c23b1d8d22b6008800f001a15e42c3858312b2231c4aa8413115939c607080cf1ce13bbe4158c109ddb0fcc23a4c2998522e0a775cba71b713a86750886c9cbb143c72e4ee981ce14e2773c32d1b053b96342801e9dc3054c77085ac9dc7054c2d44ee18d720dda72ec0cf1cb93b7e41489069d3700c40158011001e00343438e9a9dbb1a1447b4edb8cfa259236bc3a90dad3b661dd8d0c9daf0d045864ed58a1e149a769c55518ad3b463dd87ac9d9f127c62e4ecd9d9a0f9c0b28c569d9b05a462b4ecb8afe151a764c5f30f613b1e10588bc9d8b0e944a84ec383e20e2417c410983620364016802b0a9e042409389449d830ec41864ebf8cfe259275ecb790ef62d3c443865b0a493aee105894c9d7314142334eb78bfa2c4a75ac02d005607040d481249d1b3a2c74681c69d6738044804eb181b206c40924eaf8e4e1c9404a4ead80ca00b4015812f025603d40e34eab8c9619343ea4ea980ce00ac0178241048a0abc16c4e01805a00ac7004ea78d0622f2752c68312c924ee166893a9d4720b4750c8370ac131662868557019e31646324e9f825e04ac0ce81c6991f143460d8c8f19013a762a881bb1152309a74dc46111a53a6633e801e9d2f034474ac415081e2b62749c82912312ffe09381250b120d3c5ff88bc9d2306941e74e8f88761532746c19f0f613a2e0d081c69d13174c4d44e878dde1bb40384e8580da01ac3804e83885a10bc55f4e819cee0c3a73fc50f184937b628685571bd922b62868557019e22b42944e7d8a0a119273dc401088139e628286449cef221c4334e758e0a1d42739c557184d39c61878af395e6219a737c371050a0dda736c37f04110a8615081d304a539ae1878e59075e1ffa734c1a10389399e1e2836e91f3276400a801311f139962d485ad02fe12a40384e638c9a0b8c4154ad783d62b5a730c3930dbe1df272fc64d05c6221a0cbc03b0fea065a72ec38516a70bec5a985269cb7068c07f41978996065c55e4e59861e0a9c18840c5818a0b9417d4e578092118a72ac015002e00fa729c5e10e7139462f287389c9f17843cd4e4d8bba298a6bac50f0b312e566ba8b949c9738e41ae4b0d8ade033c6108b0d05f539262aa8d969c73073c13a8254972b2e5471c4db78aaa143429c8c670ed935d66ba86891b6d2d865b08918959b2d2c5664111819e04426dbcdff075627844b589ab066e0e141708b83123e246442f887116962cbc17d838106ba0d7c3ce8b9903d203240c882a5100602043ed884f1b6d391e328882a9c8b1d944ed4dff875637fa720c91910ee165a6fbc83b124935d66fb8e411ae9390e5aa882c98270b1c1f248098672304a2f4c8090bd139066fb87631c7e1d9434a8a8e9c7f1d8c54e4df79bee38e650d86851439020e71c80a3014e020c3224e3d90b6191c4144e3b8c9220a23fec50f05c2032409c87fc9c73028c05386429c6f00ec01b853a9bc70174452438385c20e0c6f14e359af21e7a6fbc6891bed38ce4ae8a709bef1a3454d4ded819e14a21c3c3871b0f1b6c3be4cad916a22ac6568d969b0324b449888ab116a234462b8d871b2d1c262bf8d9280f301e43844cdb8fda1882384ca211b9e2884346876515451aa67048b8283bb02ac075407985c2077403c86a9133e275c50a8709150a0e141d583371bda1e7c5cc879d0e3a37dc5c1891f1232249442f88710fd636b41af83e703222b866c081bc959b1c2c3ce49478daa37d2384ca1513ae267c17083570f862a041d5837b066e336c440887f10fa217c4398b4b070232c41af835d0f3e2e643ce81e903220a9455e8709128d1aa603c82e1159a0e1435489bf130e2e0c48f891910be21c45a583ab1c360d7c1ae879f179e2e643ce8191054a171c5088abd10422b841b2832713e2372c5054e2596f2219a354cacd00f20eac70d838505c237dc6ff85c70bb2175c2e98b83123e24645bc8c7316961e7471286a91376273c719858106522db2712c0370072260c4cb83151b96262a354c2e1123221c41ae82a506be247c42f8e2501021fe455e884f104a1aa42898ddd027a07a46f14e339376270c6e589ce9c632ae417d4df7870a0cf6170833d1bed38be48f885f182538b628b85369c4b009401382fe9bb32e0c3f6861c9a7b027c69e4d4f8d06) (q (ReplayFast.packedGroup 6 0x1a604a845f00d20f241858978821304241c48f2c80d302544a6806700ca0dc41bc83a11d160ec44bc860d00d21ec2745c8c5128a253419382df0022003c006845f0b0223dc2a7876d12261fac4838ad5191a0c3c0d8810880d323144a283bd012a0044007800d08be0244034857f0a0e1ee400f843b1d35361e03380650022003c006837706e209b41d0871f0f6e3b7400f4c8d929a0c9c008800f001a0f9c61983791d89117e4628945077a025407a8065005600b40938e8b0a8d02564a6809512f20ec41de896100ca071c462894505be0c9c016802b0022003c006845f11ee159c3b68909120e2de456a830f01b2049c2bf8955178a23f43b38d86861725341d883bd12c22314193830a88bf253404a897907620ef403281c7118a251416f8327005a00ac008800f001a16043b1812711fa036479a830e861714bc4a282df127e24e4008800f001a153c2c088f70eda11ac4838b4b15aa343c3ce8b991ad502564628945077a0034008800f129a0b7c193809512e216043b187651d5a23f44b2834f071a323445e4095877a25844a6800d0022003c18585c700ca071c4628945064e159c3b6890912222de4468861d09d2117c4aa869d12da025479ecbc511f93cee1b88f278f6e0e82789c2df064e3a061d28e809893099c1bb445f806200b4015857f024e150c22f4095877a0c2c305809500ca071c3dc8eaf198a1ebc4a883a306f63c2a185c30b1e260de47938c491e731d8c4b84c4987160e241de8961129a0b7c1938567189214bc1de8961118a253416f83270ace1db4484890712262d3c56a87eb061e0c341f581b508d63cb649f8939004203ac40887f5081a083c3eb4f1386160ef403281c70022003c0068f0b07463c4c3d888f70f723b92785c3bd118a25144a682df064e00b40158011001e0034785830f01b2049c2a7858111ee1db448987eb02113c2e4b08011001e003443789130ec636e447b4109929a0c9c1f383e5118a251416f802d00560044007800d01b20424093858111ee31263b6890715aa3cb4186430b877a01940e388c5128a25340338011001e003447e83a11e4e0c2c2a7858111ee2ce65f28ab086170ef44b088c5128a253416f8327005a00ac008800f001a3ab409380d9061623dc187894190de244c6dc430b871a23144a2894d0022003c006834f117a2f1416f8327123e249442f8c730fd60be4624830a877b019c032894107420ef44bc800d0022003c59c89010bf223144a28f391e163c9e4a680670022003c00683a3074a22ec1b78f270f693ce62bd802d0056070407a81269e172534193800d001e00444a088fd118a251459c89011e660e342bd802d0056049c0d88ebb87ce249c43f43bd801a003c008894111fa0e344628945167224042bd894d05be0c9c49f8939005a00ac1d88f35061e036409381b107ce220443e885f16960bec3ce8b99077a02ac6b54941928225e40068011001e2ce44808ebb0b8e25341d888c5128a15ec16f8327005a00ac5e0892d126631cc3f5830f061a036409381b11e5a0faa75dc94d128225e41d8800d0022003c59c890105be0c9c75d80d9061e21bc489876311ee3cdc3428f0b11a53cde2b5876c9d8f0ad435e4ebb918a25140068011001e2ce4480857b0a8d3ad613386c29a730afc1eb4941918a25140068011001e2ce4480857b0bf21eec3d687b1057e1d8c47b8d391282045c07a8ec70c8525062bd8941005a00ac093854b03822c7a69cc8c5128a0034008800f1d6a3abc7724b3996721d8c69c4ae784ce2b9a69ccb391d7625e43df806700ca0044007800d11fa0e8479b894d00ca0044007800d07460e9445d87b106e217cc69c4f37871a2ce4008800f001a23144a2852f0b0e3be41a788bd129a0b7c193802d00563c241f381b1024e3cce06c88689e130e34440885f05f207bc7844ebb8022003c00688c5128a2ce42c3894d05be0c9c1d88f3311fa3cd475d830c9e6b0e345ba88669d770044007800d118a25142978ef9069e3aec45e4e198bba38645e24f338ec62ce2797c38d07c92ce646289450022003c00688f7167216147974f31875a08441864dfd85be0c9c1d780e7061d07b60f68dfc9b570e2c6d54f2f8d162552796c2c3040600ac0178225047e25225cfc76d173e0f9a214c5e5085214da795c1b1024d30ce19383a518653c9e15c80950e5209b278ec94d0a5e0b7c1938011001e003406c810303460c3c0d483a51d8b0dc445d4b398022003c00688f70aaa253429788c5128a0b7c193806700ca00b40158f1d12ca1d9c47e83a1071a2ac4483891315aa1fac59c812701b2040c0d1830f03520dc47624b39918a25144a6832700ce0194008800f001a06c40e083e707460e941d888bb12f20dc41b781590be61ed43d882b90c7209b459c80949e3b0044007800d11ee0044007800d0d0a1a5c4b688d31d7300c40158eb89df300b4015800d025604bc0ce8102918b25340068011001e0c9c16f8f1d11ee231479288fc918b25341938011001e003478e88f7118a258479380cf0ade1fa4488881b1df20e8c1d883db12f2043c3dd80e11a26240277cc76712ca253416f80cf064e0044007800d1e3a23dc3f48909177a0bf40f78949120e2b540828353005600bc77c830c9e531e7c5cc85e89e4f0b7c5864f25871a2c32791c3a106e13c865bd8ab09e23) (ReplayFast.packedGroup 6 0x109421588d30b06118a59ac32500420c7406c8bed12b22cd43de8ea897db0084192831d001e003400880f717d30ce44634b359b2e26662e387b0927324e400f494d88523afa49fc50d0a7524e62148eda9197169427286ba918b1ca430387b4917b0c04171822103e522e60c4818b0f3d10a6008800f001a1d9447b84291dc919e615882d888530044007800d0eca23dc018802f117210a44ac85550eda24245bc8678885310a445cc011001e00343b2833b11ed10a6008800f001a1d9447b84290eda24245bc876711fa00c40178c550cd119e633c86688f0f03dc2bd8bb68eeb0f143da4679801a003c008876718aa23f2214c011001e00343b2842911ed162e15d821c8a6b2de443f44298ad6159c4698eff12c10ef615383bc884f07540e682f8877b0a6c1f2439b85d6144c44342a98eda01a4484410988162b6205cc6c5123502560d88c3080d32de43bd40678aae3192010c94d00ce25e41d88021012a01a449987eb073501a64a6806912b2019c4bc83bd17aa258204ac021017201a44ac83bd12c2019c4bc85d3129a0ec4462894500ca00b4015886d18e620dc44085511b2e03640848126804301a44ac83bd12c2019c4bc85d3129a0ec4462894505be0c9c49f8939005a00ac010854f012a14d469989710b12255428682a910ce21b46398b4f177a20dc4688881125a3b346cb842909de09e43d080d901ce1fd40928abd03622fa2154c94d05be0ef44628945012a019c4bc80b907620c9c032802d00560c3c06c81250362071c0cd82a912661fac64642a9877a019404a802d118a2514015894d05be01a44ac832700ce25e41d8830f01b204940e3819b036203941868dfd12c214d469989710a1a16244aa854f0172174c49f89390022003c010800d17da1e8445d82a906e232341bc888110be22d417c84290a6e0734213453581722534033897907620ef4462894505be0c9c032802d0056241c4898ad50fd60c3c06c8125021306c408481c6817314d40cf88c5128a00ac01681a9017114d61de8069118a2514032802d005600340e381030173049c0928095817202544aa40b98a9e01a44ac83bd12c2019c4bc85d3129a0ec4462894505be0c9c008800f001a162447b876d0a1a241c5a58ad510ba1e8418686790a6d025603483bd118a2514221868f12920d3c2c5406780d20ef44628945005a00ac008800f001a025445d80b90a6a019c1e4810317fd019e1de800d0022003c04a88bb017214d44628945005a00ac03381270ee60492033c067011e0034008800f012a22ec034899903461ec46c387b480cf019c4368837077a0034008800f012a22ec05c853500d225644628945005a00ac0818127024a153c2c4877512aa1ec428685c71835019e1de800d0022003c04a88bb017214d401688c5128a00ac5ff80b9001a01a44ac806700ca040c4cc81a91e3a3c9c3d8453580ce01940e3819f03363cec746439b929a0ef4462894505be0c9c032802d00560c3c06c839b024d0c261c488ca817301a41de894d12b22584008800f001a23dc2ad83270eda241c56a82df1e62253419382df00d225641de89610022003c00688f70ab61db44848bbd1b56241c56a8dfd12261fac05c830f061a039413c820f0a1a156c3b6890710ba24fc49c80211b6a1744741853684f30e2417c813f84f20f9205cc069077a253419382df12b22584008800f001a23dc2ad876d0a1a241c56a8dfd10ba025449f8939004202e40728309027e14dc74189610022003c00688f70ab61db4484850d0ca6221a09fc3a30ab61db448788dd12122d3c49f89390b8e14d47098c5d1272008409f865307ea1f5a09fccf10cf502e64a6832705be01a44ac83bd12c2156c3b68909177a36ac286890715aa37f4489885d169e24fc49c80210622365c29d85c91c261744410813f017231741f88ac08173032405c439b8362071c0cf81098336323204ac94d074a01a44ac83bd12c223144a282df064e00b40158011001e00342a880951df204244b8834f117a0e6c47e88691e1203647958c32873701a404a83bd12c225642a88f390213019c032835707360dec4a683a500d225644628945064e00b4015876d173e241c0d88ad51e3a049a04ac3bd12c201a44ac8011001e003404a8d3312e21e1c4338b7902111e1e462894500d225641de8961012a34cc4b8858912aa25341d282df064e0044007800d1a8e0c3c0728ef30aa214341bd893f127200845c1891f12322494455885f105621c43f58ecd18ba32c40eb835d0822102c22fc27515b10256008800f001a24245bc809502131d8c5c188fc812b2534193837b12122ef4658806912b20e944838ad51a8e07346fe82df1b56244c3f5885d077a25842a8850d127e24e4008800f0042003447b83e504f234046da85d1166901a61de8961118a25144a683270022003c006845f0a9e160447b876d12261fac0348951074a0dec6198ee703623c2c47e4069929a0044007800d118a251422f858111ee153c1de8095064e1db44848b4f0afe2554047806700ca01a40d281a70336054c45c850f0a4a104c4b28109076225e43d887b51d161e1c1d04e8b80ce003c1b7826d0ece0c2e38f87d082130044007800d118a251422f858111ee02542a7894d064e11ac16f876d12122ef46d589130fd6241c56a8b4f030614bc18781090619))) (q (ReplayFast.packedGroup 6 0x28613d82ce812f175c7014061985e025c32c80610d0627041a58c4b014207fa3e1c339184d1e662a88798814724b445a8d96812f025c34189c0812f271405380a50cfa278c05187050cfe279c3ab87530f861b144f583b1012e1a4648f8ac881430294050824503be090a051cc2f138a0ec43ce89c5076224b404bcc7310be0294050832705be37c4101823f0486079c1a78c831379021e45a892d17a902161c682df05f5018e0ac837080bf018c04b805e81071044292405f939a27bc04189e70d22018c05380a30142018402f808713a2021431e85c7187a2f043cf89c501ee049c1d080bd18f530f634889eb183b249c495469d881214aa041c0630b0e020c3e4869d13c52e5e1998312939b325c0318083012f161c60e89e680c726f46378c75012e020c5cb850d137a155c05380a300c6160c32089cd0b8e30f44598c1a987b155c6364b8f9d7a105a4bec1e306ed24f619880cf071a0b7c5798b508d3b19f475f44cd819e0c0206fc0df0bce14e20ccc4cf0999050642e8b4b171d025e61e8b970a1a26f42ab869113d6025c49e869d13c61f243e089e713de0d1c3f487931212241c48980c7019a2d3c5bc8b4b0a4a1dfc3bd8b83094209fc3f087f5104a05040cc897d012e394455e8ca987661c743ce419981be179c45c83b503311a764de8c6f0d3a27bc3df8c758fd2279a34ec69d139a2e5c28689bd0aae029c050868513ce018c2c18ea508ce1194204842518e91a765cb850d137a155c34889eb0d3a32a475f89e698df2e5c4de855718dd30f634889eb137a2e5c2ab8eb8972f27445cb89e7187a3afe3b289dc9d73033c759cbc51d4f2f4c76a4c3d987a3a9a5cbc9bd172e1a444f5856f1d632f943b64c938a1e2722638c37f0ef92e5e1a089bc8f8b0e3c1f246918d221f145cb89e696a30ec45814add891a1692348c69118e2279a348c0830b06273456e89cd16a21a425cbc7c719252c361a08b0d019e2e5a697c3a31a5d3abe0aa83749bc7378c27b4ead914613da64fc6c9193d3aa60aa85aa9d4f15e40414ea5814e028c2e385d30c7a2762043c52f014e0284043868b139a39ee2328e7b08cd0046008831e95c709a436046b38d660a4457186fc9d3f0f1c39587b49d3720e44984e8d8c0a05442d4451d896e05fc038451b8a3614726ebc8850b2e35d43cf84c9031e02b40b082ab0ff2200c55e88250fb6375c09d82ed110d3a2e4e280150026005c47f4e878efe247c4928ba70fd61db430c83e69ccb1e745cc88b9053e2af272ac39b05d21f6a716c05d11e21b825d6c55101a2377c5d68c56918f26f400a80170026231a700c2df1de137c616f83270619377e0dc861e9b4b0fc4716400d801a399269fc00d1ca934d60068e869a6300346d24ccb801a34d2650c00d1a7d022e006808a986300346984089801a022201fc00d007d0236006808c808300340204bb5801a332a021c00d00851bce00686f28b7700342dd46fd801a1bf2373c00d0dcd2ba60068bb495af00345744071801a01c23f7c0cf0376008408a8ddf0fde011a4b6c8c10d02234a4b2c5dd0f352586253848e92930a0c13549458a1a328249cc5e7076a1e8234cc5d30c39162e20a840f15ad10a60d8864080570034020803f05be0b8447f8caf117500860f582e305f900462c5831c801f0d2c3bb400d88522594008800f001a24e447b802b0ade2514010854f0aaa240470083490d3124e6015854f00420044007800d186225844b68949069637c44698eb9127130c60108011001e00342b48551128a24041a68c309be3153c0108011001e00342b685531d6625126dacdf1165d361e3dc87ae99e3068c0804c8d871207c41804065885614542e48536805710a44b28011001e0034010802b191a0d2c0324c8d88522594008800f001a3a9a5ffc0fd06452f8e10e82bd1d8d00c628a803092f31c443ce496d88523a924acc4e912ab0b0c3a9495189d21182456c2c307c9046606c8be280cb19fc47b40318bba14e2017c1bb021d00ae006800f002200ac018402d8e0a1af2015c011001e0034779802b12c2003c0068011005a1f2449c402d80562584008800f001a00b446985830eed00b6017802b12c2003c0068011071a10a44b284130eee22b42c3875f118e033c29488af1156218c48f83010cbe2b22015c00f001a0044010842912ca00b4015861717fe25e44a88945186201942c4811912b22554092841301e61d8c47e838d19ae22ac48f8783170625b445d87bd1d5e32424a8cbff12f2003c0068011004200bc06781bb12a20c7406c810f102e2d3c6138ef292a300841d183c506ca25425ffc00f001a00445ff8ef280cb0194016802b1d3d2ffe007800d002200bc5e2891f124622ac45a88d117fe240461888c7184f3c6c3af8c2497ff00b401585d3184e1e6430f8eb112892fa61da8ade966b17743cf49718f721ec24a6c5150b9214e208cc02100ca04640e3819f063900c64a688f6805f2ffc48f88b5129a25c45f4802f00620cdc59a8978986330c40104be9801e00340088be898631604700402f864a0084032802d00560cdc4a48c31005d00c61928021063a036407b803112b100be015802f04812cd659a894898630c64092812b033e161c0e34bff929a25c4007800d00221d8c79e4bed89161c8435d40318a1a00c40158011001e00343cc853b12c2) (q (ReplayFast.packedGroup 6 0x1ed435a83771e8f217c65f8d6d071a21a419383a505f6033c4fa4f4580be004c69f4e9f8e561ed433cc2b70d85142e02f854701b21d947a48d9301ea03c4516886907461ed472e872b1a7d107e02f83291dde1dec48f88ab1232151c06c8765083e29c47a4850f1b2603d40788a2d05be21a441483a3074a193c72e8a4115123a7c69f441f883e0ca43bd891f0eca3cb421b84350a1210842338f2d08a601247a3445391563d2c194441f86523bbc3b185bd0a8e1dc43b2806d00de0e8420f850b086a114c33c808f035203d40d182d90f6a0dc439886c10ef62414637891f04763d3233cc05f00da01bc2a387710eca071c7a28d7d0032004c0ff86789e9719f454087c3140519e619487711e9619e44f3823b0ef6247c7a6c8ab1e8e3d263b28f4914f93d2e19487710eca1ed415982bd04761dec48f88ab15f23d1c7a4c7c313fd3d1e341867d143535f602f8d3f176a35f407f4f4581e20354097445388a6115c25c4d7d9d0635f2285c50b168a12e220fcf1b09aa10e420f84b89ddf017c2a387650ec63bac25785ad0b4a068c05f81731a5a055c7a18467086e10d47778d3e9e871d9479fcf2d15163cf63438a529e5b19f4792c68114ad0ca63b28763151e0ca43de8ef29ddf00f41e3826306dd12be77785ad0b4a05cc25785c49ddf134c25285089dd70e7c2d685a502e612cc2e248a98ad206ec4548c249ce3086418d402f819e0ce401749eb838e07240ba804902551bf602f82670df91cb60bd83a086531d8c7388a850eca2a3c32389e913663cac19487af0f62139439385c71e5a3bc453581ab0342069c2868551121a296c39689eb0ec220b44318b55184a315c66b8dfb140e030c068858b0b120be4192812893d71d8c77881a703560b7c1708a3514923bac18e883b86960ddc0f1821c8e5b0de41b88f3c86531d8c5428765151e191c3b5883b13d60ca479f82df0746191c4f489b312e60c9c1bd8a49078e3bc439287ad0b8e182c76d8a6a86531d8c3b58765151e191c542883b13d60e8c3968a9706521eb415f87251de2060c0d48eef14d6151c2be8f0a9ddf0c9c16f864713d226cc4b9850d0aa23b6c3b0882d0ba2218c4378b550c4e36ac17d830d03d607c406482111b790ca616f83a30c8e171c0d68eef1de212ec3058a6b0a1a15443b08e01121a21bc216832914b53bbe2e382df074627a44d98973198a29241938edb14d6180c53c850f1ddd3b6e286855117e61d84217842d10de2c2a396c76b0eca1d8c5478647150a20ec4f58bd9035a3b6c7788cc50e593b6e2e387630eca2a3c79d8a6b121a3c92396cbd9035a171c38f82df0c8e0c9c1e78093056e1af43418a1f1986334c396816f14d6281c30180cf14f20bec2878b8090770e8c3b189e9136625cc1e683cb078a3bc4524872506f63b6c17087ad14d6171c30384dd0a1a29e43b0882b107630441ae8a971e83091c3614ef987963be279fc3c91e7b0dec5244f3b8c163ce639487ac9e5b1d8c3d88e5d0c1a3bc277cc72b0f5d0ca616f89e9136625cc58589c106523be450f4f2b8eca1d8c793cef3151d3c9652d872d8e5a281c0b78ee69e3b0afc3984f1b8c163bfe21b85449df305bc5034e718ec61d9454787bf1df23bfc3d682bf1ce23bc43928ef29e27160c22e4f0985be1434067855706562c0c4338b4f0a4d39c63df8eff07461d8c75e8a6b0eca2a3c3b583cd033e0f244f58a49197e0c9c1bd8f091ce2281a579caf316053c262c386431e123c2e3408a5a9e1314147794eff8ec63af4535850d0f7e1d94547864713d225cc3b585c70bfa06b4778829707960f1c4f58a49197e0c9c789837b0ec2221c07080e701ca218c4598a0712ba32c450f81eb02de348452d85530a6d3be63b187bf0eca2a3c3d787b10bfa17fc77887271de719f454e4ef180be005400b801311f93bae3b18765151e0c6c1a58ee78d06287a76ec46308ca12b42104ebd8f7e3af46894edb8c161d8c76d8d931d8d3b6e3b185811d8f0d945034ec58d8a1aec4ca4ebf8562090a75ec05f0af217e42a387ad0a8a3a960d48b1e9d07017c1e683cb13ce005400b8013176a34fc3b9831e9cbb182c3d887b50ede138c2a24e5b8812118a72aca630d062842701c0490485376e15e89dc9b8f03f42a34d6d9ada151c07e80f518f627ca6b6ca27063a03cc62ccc7b13f1277602f89dc96a31d6c6b6472f86622d42396c2df18b1170639680930e5d16f62de806d0b81111628a84449a631d7472a4b0d8ade2c322c5c0270b15348601d8e82995b155c6564cfd8ad2371a678c2e11cb9325e1a38f2498b30cac62c4c7b86723c6a184c337061131d62728cfc98df0ad46ed494983c22522636c0bf1cb52f0e05f8cf093d728d43b18a3293cf017c5e149dd802a34c2030caa50f3229aa02fc06113ba1d9c3b289eb13ce0cec02f8f14903b20744574c4d83ce312e2048668987b0edc6a34c2f81f60042613c38d0c4f0c9c3134c01878a0c6a4ecc57f08cd017e02f89d900c227743b28eeb13cd27be067832b05f524ee1bf893a8e73175c39c49e3876237c24e8c2690d79273610b831a853b006406a40a7874a3132052c3e707da0a74167406180c21d8c61740618cfa278c03089ef185e1ef403089ef0cb2029c05287570e3e3002188c2df0621271636e8ade93830b7c69049bd87460de413dcc8b0f39) (ReplayFast.packedGroup 6 0xcec1938a32a0872a4452e8693153d41060b88494a07f2a9c5508a690a1a401a81ec9950ef940ee548868114b940e62b58a54a06f3554548503583ea0a52819ca9b20631a1c52c502f8d16296a816c6c918e140964ca9025151d40ae15d902984c60792813c3c707920052812ca970d8e2a72811c2bf056e1af2810c3cd0796005280fc07914912abe5578a5914d215645414175825604b40ba80d4a03b291454083651405406e2868a66a033143451d501794b61a1c54e50159dce2a3a809caa514d6174c5425003a006298a808c67d1521403e54f8a670ba62a02806ca5d0d0e2a7a6b3c6471acd402e543855114d940268048a6ca00f401c54d500999ae2a1a803cc9f1529401653485d31505400e2e98a7ca00340042a8855713f94006530856913f13ffe192832d063e3a2a7fec14d02f60dd27fdcac106193a6674c88c09ff306a40d183769fef0aec1eb4103834602fc08148f3802a23ca7facc5d0a4a143c52f4ff3811e02443984bf98a0a2fe27f8c0f90a99275609a89d49fdf033c4f94fed879a17fc3da4285834e0ddc68c828504d93fae1c28c711fd337dc1af4fe781ee15ec2a58d130f5a0f3458f4fe5903e04ea6c3c7271b0d3f8e10c83229fc30f2c1e680169fb708641904fd59faa18347ed4fdf842e2ffa7eec0cf1c613f6e7ea860b00253f662b7856b13ed2ffe1e68bfe9faf0ac43aa48f38026005c4794fd581f615327e9cf45063d3f463ab874f051a0b5a7e7c6f30ea53f362468f809f9705dc0e24fc9802e004c00a890088f711ec27384ad080d3f1e1bf883d16ea21fa144c24304820a2416c4fc58e521ed26a2cd450a993dce2fa8f729f871c8c169875297972f2c3104bf38a1a2fca782c7191e093f0666287af0e4a3d127dfc5a90b4a053424280708ceb0ec433a8fb6961731cc415865116153ef61a6834b0095345e1cb8d169f771eec6894fb9868e0ccc4f94e698c8a39a431d4fb7983a1e727dac1c1079a03cc0d74e3d9c7a25727d9c2b10ea1099613280149f6306c41f34faf8d0a299a7d6c7310f693eae1cc839700e13ea62368ade934302444d0432f8d2e293213ec64918821b2c64c413f84fa04fa102c32f05d2081476046b38cfe1a3450b405f80be1aca28ec05f0a39003602f800c9a7f017c69f4d3580be34d2665c05f1995328602f8ca09863017c618401580be0052009c05f0025005e02f80169a8b017c6a246f380be1bca2ddc05f0b751b9e02f86e695d3017c5744ad780be2b5a025c05f0095013602f804c963f017c58f407180be01c27d3cfa5151e1d8c5464fa58ece1d945504edf8a1a3b7c77b4fa38a22144c5604fa180be0dbc1b88261029a01c24c0c349130104ce3fb813310053e7e14781fe9f3b0d246bf40c5867203127cdc7c11a25382e02f80171c1532ee02f86070c1232ea7ccc05f1f32183430580129f33017c306860b002a351447b4f978f5e376c1914f9587622a7a7c9c53518e13e466f38ab09f1f15142a6857f01fd383602f80171c193e3626f8f8b8b5a2d242d28f8982e612527c3c685146102ee05d80fe9f0b0f1c1b782b90f6934660d68d189f07156460d4f818d821aec15c826a9eff1a345064f7d80be0054009801711753dee1d2833316153de615b826a9eef136c202848e9eeb0074244826c9ee7017c24280710b66051c2d44f7181f60c8a69bc1f71a6d12560d184949edf06a40d28f6f0a993da60d68f689edf1f9c2d64f6d8f8e1d3a7b5c14d06e93da60d285a89ecf0e3c16583e49ecb211c3f94f038b36165c0c88f029ec71c943d64f61835203026f1c1c10c851a662e9890d0aa21434496892b126222ac45a8b7911a2317462b85370ef61dfc34c841502d210bc36f8de29ebf39ec7aec05f0472012a7adc273059d3d661a78d1e92eb134c4ba4f57835606b418e4f55816e04ea7a9c77304853d462be87e69e9f32945ed8c709e9b15e42a24f4b876e3d26443892b0f453d1e2be841e9e370a3c1b741938bce1e7c0c9853e9ddf017c2468485029a055403886b301153b1623384650802301a752c4a90921316e2a88c5a9d3f0c9c6214d7d8a1a35b6749877a99eb291433e8a408d7329040f78a0c8a170c9c19b8a0a895716b42d2817302ad107e3b287630a8a151c229841f1dd612bc77784db0fce101423384ab0f6a06a44f38e831e8a0adc15886b901e201245da81e5040201bc148850b09211ae602f8545080a136c2a384530ee21d943b18d7d009631b400c823d0b5207fc254869180d61712255c05f0ec61d942a2854708a6107c77584af1dde1f9c233840509b61dc406c852f06521e9c255808f01fa03d40d18731009616a424286b90b8a0ddc03582d90d221d9474f8cbf1ada2e0c67a891e9d3f291436a8a408d231a4465f8d6d19eb31cc42f838d064e33d431344ab9e8a1cac15c849100da01bc25483a10b520dbc24ac0bf02ad114e02f87b11d4a1eb220fc3290a8a1d943b18771178a247c24a841f1d8a138c2294495978a247c2a380d90a8a14bc26d8405092a123c036806f09560e8428587a70d721cac1b78f4501fa03d47a346b586620e9441e450b8f6a1af40d482b71e89114e2a383290eca265474f8f4501ea22ac229850a883f0ca42a387710eca1d8c3bd891f1156107c37d850b1d3e1ad47a28f1b1e591ad62a380d90a5e06a407e80f50346))))) (q (q (q (ReplayFast.packedGroup 6 0x473e078803ea39b03242c551cb830e06f2441c88312f147263af8daaa38f14346b451c5a2d229128e1c2611d5d35a66b98d68a383055404651bf876634f28b4c3ab06f60b848b451bd950a15d4503498d931a273474c51bb865a30ea8dcc6d90ef546de4fa8b83140d46d669c897ea36716bc27f863aa36319f453351af9ed605348d6c2b706e146ae1708828a353229c73951a784b20dba47cc01711f146961508c38a3473eac3ca51a1826241828cfc37b06760f928cec2e11475466e1708a3ea33329342e98a50a32f027c04d862485eb0bd42945195884e084a8c9c08d092142ce5f690b300293f3600e8fcca1671c8c8595191970628fa8c7c48d125146365c18a38a31712148c4c17d00e13d868a58f610025460e0a685ac9147228c8c1518782aa452c5bf83770c0a099c00944cb8766132a8c2c3c30782382a8c1cabd09ee06d4310514d891a45328c0c09b013a0faa706c0131c1945fe45084f6a1b343642b389d697d3098403847c592122de4688453195ae3efa164c2c90f89132e6888be887f3132c29883f9086145f62c2819b833645ee0b681c4a2f314142bb863aa2ef0b7c443517585421ac28b9c0fb086a010a8b8c56b147145be2fa85a8a2db23a449751678b5a05cc69a509181de00fa5f1cbe322ce086c848516b82e616b28b4c875125a0d743ce802d848e00b28b3c1e317c545961c282e106b9303e1c28c0ea2c71e7c3cd870b1f29458684f879ca23b4474551515f829a0e828aecd051789456e203808aa2b3181c7b1515788d21ac284dc3c3078200525c6cb4b171a25e484d515586ee0b040a98014a2a7123420386bb09c643da8a8cae304d2079424586bd057a1cca8a7cbdd0f39453621a8406a29705545828e6f06e216b4844817f09521712006ce6f001a0dc28a4cac50119382e0098e0a99ff408c67f50898b5e42228a3d0232281451678d81faa2871f9c2a651418e461bf2747c0171e8a3a3a405c1e905c6081c405513f890e005a348c06f0d2144662b39118a27b0a3c1d0513b8b5a055412e8259008610e489cc01702a616b288fd11f043944de1d58dcca26b2a8c8798a46a267344c31a90948a97010c01f854aa26328e45078cd1144944be5428dff147d447e15a911ea25b1a5450f5127a24e2a72895c6010c0a005a894ca5b143e1a6c547512794b61a4c547512594a615b44ff51118f361c4488851238a1a29a2890c3a514814286850879aa22f445c52a511f855e0a5288ec3b11465446e5e08a2ca23315ac528511794ca40e488ac50d1835444e26b84e50ea944465e08a2e9197362446590cf002d443e3de8cc4a21b2b8c2d19100a21714346b85109a13e1e6a883c3b1145d44165188695141532663648c991a113e567ca8a30a20730dc512510184d20dda87fc7110d32314287ec015043640a287dc1530bea169a814d029002943e6571808d21ef1aec8678732933b024c4ce4c87a19e232c6434e6d942e39b451650478d0e29426bdcd7b208e2932764c7bf1d9143d65a78c5ca1e72e0c5ed8ca499a3082c66850f18efe1dec66a86c9218943be2f785a4a1db428c51f50eb81260872850c79f0e224282874c9dd1e8a0c82873c0bf007d439603c8a3e9b9b37345255005a00a2a8a847cca5211e28fa465c48b1195099613281e4a1c73df44da88f2a1c3122c2f885a4a1031af46ed90810e6508ee0268353047541fe83f8a690aae28121b1c36306be0a8c12a50df970628ea86ecc1b1449436e10d832284d701ac0a5808b04d5436648b89d6a1af0e9451850d5859a285a869c2e71465434610880e51a41433e35d82b90d81433600980151d31432e12d808b219308540f250c78026005433f88c083eb07d40f250c597062912861c67f151d34fe69f904d84320c6c1918349209943063da90bb0b4942fe51690bd8cfa28c285dc4df196d42e61d88a22a16f366c1ae50b5870a0d8a859c2650d79097e0a3815100e2097c04450b194d6306c52d50af94ca29fc8508bcea15b0c7418d803f04363d1269fc0131a7e277419150ab950615a450250a987562902853cbcf12f229fa852c3ab1491428e3888ca4a1430eac5214c19a0f21dfc60c8cd4a13f1c2c3888a9289cf17c4273509d84c21b0284dca650ba629fa84cc603212a2c7c3d6509794d628d44e08a06a12b180c2a25093a0460984848c6bd0d82122c3994c75803a41d463a81ad002d167e2cf86bb09ca1cca847cc51147541ee1c2907b170542365c18a46a0eb006c2469074a1172a1c4548a08a11316cc03850878a1a29aa842ca47152a29a42868c5d0c9e0b847215083857e1eb2840c1e5011541fe2b7855513f141f65358a351e12281a83dcdf706b941e65c18a409faf0afc7eb5077950a156c53550758b5a05cc0d28156a0e7404454f5071857e1aea5accb5912f141be00984dd1d5140b65238a95154240b454d506d8d162972835ca9f0d1228827f5c2e11fd541a62a685450b0231b2253c4a708061072833caa120cb1a1454e50518a8e41442a25063948e0b841af4ca38aa6328a4a1c6871535042e0858942a0c30b841bd835ea0bf0b8482ec33b20b7193c76f505980f2292a5a0cb41129d325e1708c96a0af024c1e750558e221e8a829c601002e004c5da505181f6413e21c8042a09b02fc080504b8e222a5a824c013003d411e2b28a60a08b) (ReplayFast.packedGroup 6 0x42d43bb85470a8a16a477585a5246e02f405f84950346101426d854b00da05740b684912166148c3a38a410d06119c3e18a0d009227d285ac57d0b0249425d5cbab14922a3c5528a6b2026191c857c50d1bf326d46b9892a97571ae439b8df9225e1ddc5e28bab12322d2c438908f215e16a477585a524be1c1456e813109160b8485a8441048e11743a386bc9bf3292c5488dd105c237e45e2512f975616246d8864724fa497a763cf0b151d2eae8cc92268e9b0acc39a46b98b1e1ae4542899f13ae29f451f8a87225e4644323837f075643cc267891f12321c74438919b06be20ac0c8850d0bd11ae691d874d0ede1dc491b85450a8e3bfc21a8f89095212442e2815d02fa05e42918a49178a0e3448f88ab10be1f0c4fa8dcb1a3e288c35c86268a4701e41708d1f1b62148c92e8aa48a470eac76383ab0c8e0b84351858f178a41ec48f8919048e20ac5a588710a263b646528bab027a1c1438e88250d7a21343628e3905c22f141c28d6d123e235c42f86630a460bfa928d2511b611d3691d86910e6e1dbc3b88eeb24be1d34944525f929e271c51d8a4b1492406452085510ba61a645e2879b179e247c38e83b5115622d47318dfb128b348429b474d80f20b843a68d7b24bd20f693d9001107a25123a6c04908ce118c27d874d0882091400e81fea51336c4323927ca50f282493fc2e118f549f6170927ca4bb31ec504523ba4ba1ddc192858f2476151c06c8f89095217140ae8b2f150a267c4eb8a3f150e46448978385075643cc48f8919099e217c438833e965f0c942c78b2f14922f141c6891f1156217c3e189f51b960d3c65f86b905f12cbe1928079069e0d2c6d88647165e2a9451b8dcd10d148ee91f8e89069e400491d525d8a9e49fc297857d0b0236c49288a85181246444fe841324b949469288a49250b27d4941cbc517a61f0a928d28324a22a92941c2e118f64a0634089f6a4ff153c744923b247f2a1453e8a6123364644323850d1d2548ee93f8a3b1496290491d85d302de48fa93fc2e124be05bc6d8864724fb316493bca6b20263a745034c59978a247c415850d18b1497e93e925f23322a3a92fd19914d6404c4868a5aa47f3a744fa4e8980f249b2598d25f14812cbe1d58ec7075632fc5e28385123e246442f882b169621c428989791db21e741ae835f165e1c7471c8dad166125165528a91146e374493b483d907a28d45359013140e0b9c4a2483da47e0eac7448dff1706174c49289f90fd60cc441e4e899296270c51386991d1149f65488dd114ba191c2099270a3334664340923ea4f7253c4e38a3b149629245208a2324f31a645ea52779706191c1738e92a44f48ec520501d943629145458b71244d3e567ca901ca4eb297434d8a209b6329045488a7d13fe0eac1b24bb194ba2a1c504841309e6033c0dd8bb095d72bac6d852738d2a2882938ce430a4949be532879914fd49b6520926b8d062832934ca7d24cf1a0c50a486590ca37c2932cf45002605d2931c533161536ce0f58db29abf191c522901b1abe286a930c013118135de6bb86d7074e384a92fc68114714976067891f115614b292dc5a90b4a1f9c834525999ea2e5481b4f259e4a2a2a92bca9d0e162a9292aca8b0e162a42929ca49154a2a14928ca07214a0d92904d209140d493e25b8702a49b29b47868a089cdb39b4520524b802a4122924c4850b5e1692923c01323dd49166bd924514a62a2c53e9003191e298a922c797236219f452b900f1219490e34d8a109d470b9c751524183be010291fd0031bfd46668cc8dfea47728ec51c923b147d48f62868a10a46f48dc2a350afa15e1c44847523b8ba6243291cc579176e48de2a287e71f1148d6536871114c948ce6b08a9092db0054009801712d948be3d6922f0f6148c65898e0aa45f3e3478e5215a1de48547c4c5a51f1216b2916c0ab0a1a0dfc3bf891f115624641708e7301a220a432987db0fae208c3fb8811027a1b6c7f480e8a39b03448e6522b90ea0d7a8facfed21a620aa7f4c2e706fe31c41d28fe89fdb32d47f691f50f6936be6d78a68a427406c9098a92a3cf286432791e7142148a626f8490a44f28c46688a1aa44b3b442d887bb0b4a137c78e87b0a4470ccc51750578122415a910cc171ef936ce1f283e7053206146d94b31966204f290fc3a51d15487627184df080e023290dc1f703c948662bd80fea42f1a2c51c52158c6a2eda694c7291a513dce8448f730b49484e32791aa9f1b138c7c64c23817e308c2d684a90b51459e348848d15ba459c7e6521188d226b2709c6510ca61f5c6908e130a6d483e21b9094935b193c4d64929891624a28f0c7b1057e4782906c48b12fd3dee1738f7aa417406c8f98a3095f7121457d52099ce629aa903d1f70f5d48161e4914b0111480e25485aca4031684737516b891647ec8b58ad0a3ff1b9481151fd8f72476a8fdc6e717d947e66688a32a3ef0f341e591591c1547d61e58e0aa3e70b9c44351f18aaa29aa7e0c3c51f823e5a8f7c015002e23028f6ca5323d7445453151e9949a479e28691aaa3cb02440498725079e1eca8f1c3cb0f5d47861e68ef0a3bf285c6688a2ca3bb0f1c650808a974304f45d082cea3b3004c00b91d8a3b71c7c3d648cb891a232a8ecd1d111f9475e8c68a5aa3ab180c3d651d3a1be29aa8e8cb831175)) (q (ReplayFast.packedGroup 6 0x153280ec57d0a8e45cc2a24fdd8a1a30125d8cbb1153d3dbe93a8a909ebf19f44ff4f5985f646ac42d4f0d903e04f205fc765017d3b163d687b122b21c9c6c04cd19456334450a4ea384a230e2750caa5188f4a1c52545198a32311a63ecc7d0f392bce067832b15e539d63448a1e9cdb16247ac4d5f8b0e2eaa663c3ab06fe220448f892d07ca31c43ce82c30d8a39d2622c9f70d1e27c2604c64122f6169a5d5c34f0eed2c7647d892a960710ac2868bc5067a247c208840b115622d462b91150a76065491648698c9e3a4a22bc32705c22f146ec8869123e1744931433d98d62f1205fc0bf067a115c2bc8547151e3bcc91c89c58f92141458e877688af0cf454780bf08ae3bcc5478f0b0f071f242c187771d8a3d7a22bc329067b02fc19e84af138a33d422b8782895f15e42a38f4d0f7e114a22bc9c51e5a0cf405f8f4d086a10dc2bc854701b2271425787bf1606372c66380fb01fa152c86690ad04360ac415b9259048607d422b90890c7a45ec2d44b038cfa28c41738c088e5f1a0c50d44af867a02fc2bc89c50eee3af4663925902de12ba19ec9c5017e1cbc5458a63067a160c79e433d9482271405f833d0f7e1e0e548925521e50cf6520837f138a2a2c3bb878306060d2c4b4833d142d1e0e1928a41145a39b41739121069e27fc79a8b028e5f27143978cf488bf31c448c887106fe0e947f4835d015a117a397c72f138a3cb2397c0bf0b0627143238bab0c8e02fc4e2872f0f0602fc2c189c50eee0d3c33e901c97fb0b9c1988c448f0702fc2c189c50c8e1e0c5d5cbab0e5f1efc3978bfc998f0d2c92c4bfd870a0b84415891f207a31c436286d5238a2a7a5d5c9c50eee0d2c33e8d5e8f0727143c18b85980a299a3c1c647170a0c9432389c50a1a0e1465f882b1052247c42d82fb019e1e0c5014b85817e160c4e287770f7e143465f882b123e31c436a8a9f140624f45184b31884a13a422e49c5966202fc3e489c50af2151c91c8505163b3b14321863b02f206740e249c5817e2cc44e2834b069a2c745208a0d0d3628e42c1908f1ebd2c7659889c5070a0c0c58e896905c22eaa58ecb31138a0d3405f8325163a423c7af8fdc963b2cc44e2834b017e160c5fe49c5817e2cc44e28a412032288c58e8587069e3b14506869b14712c7651d87c913ea2e1451c85830a0a3d7c3218ec9163a45640cf87271ef92e162ab8413085615844598b4f1709271605f8b31064a27145168a63074a0b9c2868ea11d460d3c7628cc69d470c94531850d1d4227fc2ab80e11606219c4368887106e359c29d8bd908563d7c5294ea18b06161c52989ff08563a8458149c5817e2cc44e28ea31e1a0d3c762924314993c3665c87c90a0a3d7c3218ec9163a45640cf87271f913a8e323850d1d460d3c65f888710ce3b1434091309d8b1f242828bf90c76048c7624ea38c8e0c947868f5f1d464a027afc7c90a0a190c31d817921120714048808f1ebe1d643ab86e90e693c363e48ec9163a1c9c1e78385197e067c32185051e1a4a024e2c0bf1662185c4e285830b0e4a043238325216a3a8e75183ab1edd42d61928ec907463dbe65f850d0c8e221c4338b030d022892598c0bf0f921ddc2c18b311ede02fa751cdd114ba29b45048a3708563a8a7b7c7c90eee161c2bc85831ede3f7419c92809fbb0e1432382e11fb9423e3e48ec917b22c748ac83cb079a055a7eed281019e0bec42d868123d11aa648c877e817f1aa405f8f2698ef24943f586b48e5f19f480d44af8cfa1cba05fc4af017e1aa47a392370b0231dc53e8a3f1502466c4fe83850daa0ce47ee4c7798ee29047b7d27f13fd31de63b891f0d02463263bc8ab0f8631dc50144af8d5212bc53e8a8123362984323850d1aef3a4c56544af8d522f1448f8925115622d43f58f6f0eb61d74323896313462a2c4ed8a4114c631ec2a889ff1bf612bc50b83371aed12be54584af1e793dbe3548f6f05c233d27b7cbc5123e20ac2868a631caa32e42578c589c5f0b9c73b8cd09b0315f47b78e8e98a30f347e446a9817e2c74393870517b2359c3de91590f620ca40ab81a503520f342d685a9197e11a42549229080a2d2460c891f124220ac474850d14c62c9453241578026005c255922900da12a40ab85a8817f02fc354925906960d3c7ca8b2f8cfa36c2354c0bf15f21f3c3bb86a914922a3c55290a524ae191c1b28b2f0b02281a354c0bf15f21f3c3bb90b5017e2be43549258965f2a945359013238d1cbe65f8a31140643141c2832b1c5d1aa667a86a9153e2a4453686d50c8e0b846be46a9a48a12bc67a90010e5e46c433e85d3140643143548cad123d12be2c480491dd612bc233472fa4aa298c4ff90031b02314205fc0bf0e5e2a1451f837f233601e45d5834f13f91cbe39780bf216a151c06c8b2e8e5f02fc39b872f247d20f64158f148e5f1cbc03c925e8e5f0d2c1a7883c817f02fc5428a3f06fe1cbc8cd8bab13fa372c2c08a2b0a8e0364604cf1518e63a7a5d5c3391e3127163408c088e5f02fc5438a7d0c8e2a1451f89d7133e257c530850d233635cc415892b123e423c72889b50ef63444730871d0bce271235cc2e7110e219c39745238d0229420b6c32716d902fe5d586b9017e292455290a505c20d945038dcb0b0228d41938b6d0b5221cc8d040bf97561ae45e2891f1156) (q (ReplayFast.packedGroup 6 0xbfc33b89438ec62922461c6e3204519de01682ff0b8e19dc3b186f68fbf28943408a2c8def29ac8578aa48cef00b417f832889830dec170880912ba27c217fc2ff098219b63b28cf489830bfc3b291c71fba406a17fc7790e6e0bfc51d8a3f06121d9492f4309947e171c74e89f50f7a0c241b1c76514810c264868a3902de49aa17fc5c705fe0c246ff8a6c861314348e342ff8f7a1d9417f91c70a1a437c531891f0d02217c526895d02de48f217fc2e118b109ae18886770a7500b6016877904d6191c7d3426b805a1de47d386f7005a02fc5238a690cb22aac2d8837b05c214343e386811052296442d8505101218ec2c28a04805b02fc3ef864f152a191c54686530ca2291c55086f714d21434135854f0aa641fc52c802d15360c2417f815d01a2344469a891f1156217c2958c4d07050c263238a8d05c209c436d82cb070e422448f892110be23d41848a1d00920d8c274863d08ce070c20d807086c719ac3a042ff95362a841bd82e1135e27944b782ff15461c2c7a78ca50db224b442f8b0285ff2a545468aa106f60b844d7896f0b1e2f1448f891910be31cc43882ff109613041b18e9f026228cc7da866d091634a42d385b31a6919b67f6872b1c150bfe42082ff0fb51306411884b01620d8a016c0bf0fbe193c54a8647151a2a8452386f70dc6250c55183ab21e600b483d426b817e193c54a86530c8e291c37b861714d214344d789e512de163c1358a9b0982034460a8d108983194c328864f0a1a3f3436d82cb070e247c4908919116a23d4438866d0a7614dc26088c30e163d3a260c4cf09821d02461c1950bd6230c46488210fc602c41d390609f9b0dec170850d178a247c48c88ab116a21c46fd87db1046212c1b180b1027a064429c426b817e2a3452386f714d214344d789e512de1b8c4a18aa3171245a4455826b17ae43cc6fd8dff0e3a179c6de426b8dc602fc52386f712862a8c13890891f9a43cc92485a91ee61c1403890b304d61af2691c5850a0a348a581c7f30fee1f5442082ff81920bec17f833703e5250e3e091da8fbf02fc5238aa105c229a4286912e87530ea483046f7817e250c3278a950c8e2a9c52389af13ca25bc534858f0fbe35bc52c8fa70f2e1de48bd8b031535140628086f6a3ef1cdc82d4bd781a2149a4a1c0bf14d2143452391c7017e1f7c52c8aa11286163c05f8a471ade2a9c8fe8bd688bf009c22f4dd78a1e375a709c75b1c252e7e2ad8b9e9fff3d147ff4af385be2bca617c019185d414e3029052850b06b414250cd8a1e166a7fdc30f01ce03947fd445f85ce117a3f7c3390fdd375e0128dd6867f133c19f461b8136186a863c017218d3d860aa8f609ccb027473244a38672128a5a8c03b16a121961938864a0f70b8483d4fff93ba3ffa647c565191d2e262178b88a09b023c8264eef802e4332142c08f05091ade35b8eee883f3af420f405f84d2017a8b5c60722d500be2b4802e9e8f3af47a34f8b8c063e2a74fc2df1d3d33f630b8cfca22b154c88a51dd8e564772405c653101547a61e38d8684d70534135506fa0de2c1283ad07515b93ed62ff8fb49fcf17e47f340658ab20192789c5051e2544de1ab9136895f17bc2574f758be63b42776c0931ee9258624d8eec8807100c4b0451d852614728e3c2e1225f3a4c5c14b9f875206d45cf4ab3813602741f647df88862acc89787de928b273410b83cb0511186e0da861b128947162ea91a1836a187a897c0bf20b71d9c55547df817e1f7c5238d5b8d0a29123efc0bf0b1e356c35187df156a0cec6c190648fbf2a9c4b789af150629a4550838d0a1a0b845c1891f1232248c19e88ab1b5e21c446883f51bf6149c32386530fbe1f7400580d1109e2094446841700b6127c1b18625030a04f26add12f20b62ad2559c0bf1566356c8b94e2387661c743d04d5b817e2acc71191fd0dca2a9c2c78d6f1ab62a1c19d876d174e45a26adc58f067636e4484890712262e9c5de887316961fac6ad876723220cec6d6837b05c20eac4da8ca51dbe2e648c08997067d464633f8a909ab745a43238d5a9adf2a9c4b789af150629a455190050a1a0b841bd83ab136a24b44958931116a20ac43988d10f32194432990631bbe02c46d38d6e9c472acc05f8e2322e7291c851c67f0ece290277ac5d319d9388e5598e2306763bd4842c67f0ece298a77ac2e11de9417633f876715113bd676f87671acd388e05f8aa714d22a5428682e10c9e221c4958bd721462a8a5ebc0bf198e41145eb4cc78f7247dc4b84bd7952a193c1708a690a1a46ac42d837b05f632c46d580c9210a079c4f289af0812162c77a8a8c956702fc8b9905d22f61e5c3e68bd715062a1419d8ab3174e331a5ebc3ab1c462a845358bd71a65388e3cb8bc51bfe247c7119004a2f702fc553917b15062a1419d8be5156546363718beca2f745ec19d876d1b0624245358b4f177a305c0f3867f151e1b8c334840919ad45ee1708a6915422a8c2868b830e3e0cf448f84091b5e191c54686e30cd21af44a482b70f69417605f905d22e7291c5248a3f14762dee5e28b7b1a65417605f905b1506298453f919b20b9416e170912f0676360c535905b152d44be1708a6915422a542868869170542d61708c7b06f63b5c55040bf8ec602fa847cf2d14a5366e1d58ca51b3641827a8c5471ea2) (ReplayFast.packedGroup 6 0x20ac16f90bc934b2b44694899d8d22493a48bc3c70e561bf248acf450c12319241dc31d10760c8a480c32718e622d46fe8df1061e434429b40b585be0ec419387d91a1e0c3c3ce8b99016a35aa460c5891661228e3cf879b07461c1465047d985be20f230dc5d30aa214345e2891f1232248c45588b51cc62d2c4688b7d1bf6388c30e861b0c3d13ee8e682f8838f1dac0168763134a071c04984fb0b8e139445187d914c2298c5358bc5123e24644558b4b0f862f043cf8ced13f2289c1d18a65069a0c6c650821d189a32e23ecc763134a13ec0e388a309ba171c25d87370ed600b42c787d923f62fb40a686c50b5634b41b883a317be2a147d392770d02296c6268ee68fb3359c3ec8a8512e626cc4f48fa720962a5c2a88bad0a1a1e6c6b8892d12560b8c17288ab116a23946ac8537085a1f6c44c87f708ea1b3c35547d99ace23041c687d914fe240467647d9978a243448c87d91696388a480cbdb1881228e2e38a6d1ba22a44486908b14ba31346aa44fb838e1d8c4d2876b005a3bac48b894b122a13ec5308a6314d629945e29235123e2464591868111562d2c2348a4d0d061f0c4bc85ad158a28444fc83a302aa267448044fb8ec626940e3876b005a3bac4a58915122e1cdc4518a8512e626cc4f48fa720262a5c2a8850d19da35c45d6892d12660b8c17288ab116a1fac6ac90b100c214dc27d80d9084a10b4230845d0fb63ef42c487f7063a281c1c48d2e914723042868d67178a228c48f89191af622ac5c685250766104c3ec8a509147110c3b188c10ed600b46b38eeb178a247c48c88ab169639cc85383a30766452c3ec88a3229227f44cec34f1399245648a8a6c9297122c8c191fa922b2a941c68a87152226c481d891509f6033c50486830b1233cc5104917838e024c0488763134a1cdc3b5802d07ae00340a691fb1ace252c6e88aa5146e26c434cc2df1ad9071e4d287630ed600b40e38613133a34640d381ab035a34b41bb8e6f0b560e84036817b0182313a0e3c763134a1cdc3b5802d18ca071c5b08699052e0f046e2800d1a7e228c7738fa6914739546b388c10d02228a460d0031512307467648a3a4ce1f662868551171220f417182e50ba615442868bc5123e248c45588b511a2356466b8b871c6e245c3ec88a28d333bc400989dd1e8a005c00a88f91f920c8c460887b113e1a645dc4b6198ca23cc54883c1001a34fc6aa41c78ed600b43b18c65134a1cdc0e38c791b8a359c4a5c94b14d62a1451a8973136627a480983b1064e0b7c76d494b9296289c5e2923507622d824a5c50d1ade0b7c515894b138628b487f8a2e9b8b451c37486e71f7e34b48d74d6f9ace20f263ccef10026005c00a88f91f923a2c460887b113e49e20e3c763134a1dac0168a6d11e6402c5528a37071a0b7c1938dc5249a030c81b81771cda40ea0bbc1c702ee46ba632c08f02a616a42d684a91a5a1a442e2837502fa3d84627cc4f092200741364c4f891a09a404449a58ec61dac016910f0f7a0ca48ac89a50b8e18240098017002a3f2401e802b1f9a313c460890d182a162476e49a58f7a443c3d88bd9204e0f246b38013002e3f2401588c111c214343658d6c84830b9c4d2421f848a0904157821e8eb7154432986510c8e1d6c1bf877f123e248c45588b511a2335c5c38c57222a38dc6cb861d01563b3c1fd4c5998ca0ffe63c8bfc867b0f2c62c402d85fe00b419e85f3148e29a428685c707fe191c5468767154637fc55043ff9bf22a8a19ec2ff07fe191c5468a69005a171c3b38a83148e0cf455043ff85fe29a42868a47238e3e941ff4ca395aa21746fe8df10a6e083c69046a986923f6a1ffc2ff150629a4523802d0b1e35bc28691c715422aac65d82e1135e27944b785c70e4e1ee49038a33208a0e9476d4363a3fe361a17fc02d05fe0ffc354864706c52fce323875b14c62a2c6518a529677191c6f746a98ec61aa237bcb3b22291aa632385c70be637bc4da892b16f21d943238b83151d19d633a8ec088f320a435443ff805a0bfc2f985f10bea171c37b8a3b20323df4525858f0ec60a5c4e3894f131e376451c842b0aa644545f98b89116622d417182e5169e24b4041879f19da0ed43f18abd11361f5c23c840b07fd3766336858314921f245fa86c50eee2b2448f891910562d2c65f90a106961b8c93646f78ec61bda6d8c5831cf11bde01682ff0be617c42fa85c70dee29b46ff8a6a9b432e0440446f78a1a0b8437b882d1052221c41b89191256445463890e30d8a36845fa8df9153e1b546f74bf58f9214145fa4da1936a2972682c80913fd0c26169875085ff00b418482fe88af34143bf43098c8e0d8c18486470ec601e422b8c4d0eca2a3c8cc8a9088af1d946d843098ec60c242e3866d0c8e115c669c76514c5115e3238da10c8e37d419ec75b0aa22f1419e8dd9123e00a445588b516a214da184c6090c0e171c3b18457061228ea22bc6471fba31641e58765151e29f422b8a6288bf1d5c669875088af0e142a883a30ca61944323875d0eb6359c4d1896313b628b4811832708ae1b145d6833d1c6236d424f845e9fbb004c00b80150eca23027e6c8c718f63bc255dcabb1ce53ed63b28c0498b31ef439387ae989b16240248d430c2606ac0d08cf6982b004c00b801511a525763418a0a8cef0ce44f942ff805a)))) (q (q (ReplayFast.packedGroup 6 0x27da3e7c5450a8e1f9c2cf473f950a28ac78f89fc8a132f1451a446388ca118c256850882531cfc09487651d111cfe39f81291e861f3c7ca8765165d267629082fa8f9f05bc3b187ce8e7f04a439f876524b11cfe3b187cf00161d9461d8f3e843727741444129801604a42be8f4282531d8c094800b04361d94812873f202a26742e38fcd20d537d66368b178b5a3a942d4499d962e376239fc1290ec61d9479f844315f2086c3e7800b044205bc07f85c70e7e00ec4ce8d6b954a28dc63ec2df24b926768128fcd133a2a3c4b98a07184724b416ec56916c103fe2a38eff184603fa10dc1290ec61f3c2e0800b0eca3cfc61d821b0b8e0b066fe9025213e37d210dc5450a8e407421b80fd21360054131821b06de0b741604c3b869633ba5f1c1bb02f52f2630086050a8227745b1473fa0e608844ce892d126224cc455881910be236c46887eb213e359c39f8f2d088619ec33e8039150225ac50187ef8ad21fba39fc963134629f454589ff0ad21cfa16ec28b05b92f1e3008605002a414a5d8c3c11ce12c5e6fc91050762151c06c8ae3213e31f2571c327187505ee3118bc919d9035e0aa801101f60f04060837102f6035a4dccbc7005d26766b58ced220d1cce2a28547080a167e63685ac846f0f041e18eee825304a43b28f2b0ef2002c2cf857d162e08dc74c873320e626742e386010c0a3f3400a86c51f3d267658b85471dfe03fc07a8f45137226742d286b70b5126e68a88cff051e0802399c00b0afa3c9c4ce906f0a8e3bfc2d285a901fa1adc7a2459f82521d94795877900163b042cf89b91d321dcc39986010c0a00547cf86c5133a3f6c84d90ac8e67002c57191510e660804348925a95c726742d485a502a6122c35b8e8e8e6709a45f18ae30d7a0c6c24582bf0e6526e600587651e563b042cf8779230e05545bf8773087640648398bb10b8e0e344dc4bb1801605545bf925b0a9a3fc45d84ec18eca04a47958779001608dc7608fc50d8a26747ed84b120df180430290fd05220802258c5450fce169211bc7651e56167c00541299e561de43e78765001604a42be816f19de0d2c2cf8b17176a09a407f86010c0a005410a81f503ca3e7c38184b1096a08da7cfd023221903fe2a38eff18ca03fa58bd18702aa2dfc7cf8605162e004a7cfc15516fe151c5828c65176334b44ce8cff1e8926e6645916282533cac3b28779001604a4026859f1f3e26e42a7877320de429c362899d24b6171c7e68bb11521429e134801922a22b8c35e924109161ccc845c2b3048541be4c6821707820a224dcc01900163f144ce906f24b61804302843b137141be134834b131a085c84d81f50c023efa7cfce991d82461c0aa8b7f0ee6406410f89051f3e3aba80cc0fb07820f0c4ee831e8b3f1de4246859f133a2b742d5912b029a099c36182bf20170dbc7f6c29307413b0674c918702aa2dfc21d85450a9218147a28b1784ce408c7578293162d04a679587790eca002c2c0834f02523b045f88fc50d8a26747edd25b0b8e40ec7e6c77b12322d2c8b14fc584d22b8c35e848b0fce1ccc15f910d0a892fc607b8bf0825312342cf899d15ba16ac6c4912b017a05dc0948543126e12d42114ec19d823a627b0c5811b9635fc1e090529e4f002c2cf8f2704d2454457186bd0402122c399828f19fd3c9e2be8e99203a414c1e091868023372c07b834d1afe180484d80109de7279c18f4041807e010418f4ec181e205542a48b7f087531fe63f879c9c87390c61245238a4629f273cc7651e4d39d673a8a9c8147028c6764e55a48e384e3418e0c8e5f2e343978a8a971b19f45c64dfd952237e69398a9e9beb1e6c4958b790ef637be547912d153937665c68a8a9ad7427c3d04b658a1a2d925f6c15507ae004c83783710a3a2fb26aac61b002a409c4d24c8795f601c258bc703249e2c5a2cfc48d190e454c867859f1dd534f63628c4a8dff01b403586fe9a5f1a1c5264d0fa2b23bc2657c9dd1e8a32bc7454cb9871234f263cce6f04d9313e5e28aa4858f0eb416383ea989b05341bb467585be0c9c33a87d8988318245dcc3c90f611fb616f882a80171d94005473f867206ec311873f07da0fac1c4838b076a46fa278c4f10c3a1fb45644b8d8d12285a005c76300152d86455881910be1fba591c3c91349186e30d815515cd26960a9910113492b161e390270792005c93049a5811e18249028917891a44e230dc72b04ce477424686c2838f181c462848b0e522b3c2d68691249e0db435f400b838e1dac0058ef31f4d002e0e3800b15f241cc30d900324aa24065768bc48c37186c8d8400b838e24044d289950976163c005877b14c629f45458a89124214342a88c9f11d22a2c54489950d0e245659489ac80171dac01686070b1e46c458a850d097615445e2891f124222ac45a8e6311d2335c5be8dfb1c6e103c005889b12c2191c562867d078a1dd47e287051526265435549018ed600b45918a6314fa14342a88bc5123e248c45588b511a21f0c2938dfb238a030c4808a2d12d20f1418e8c0101b2245415e8d970b8e1dd2480c8b514fa276c4d1896305be20ac3298d67122e2d842e38901075a384a5b0cc651ec247ba591c1c72362071c3b5802d162a2b141e28bc5123e22ac3e1867d14061a0c1a68a1b18020c7410c8914958b191c2868bc5123e) (q (ReplayFast.packedGroup 6 0x2aee5c28abb17913c2e0b78239127a1d5c3ac82b91d0a402a63ecd3918fa0f5a754c16f047224f439187568cf316bc24290fb1a7219e41eb48cb9d52232c87c4ee38c9e1ab24d2c3d70bea054c77189a51ee52196811909307ae42242fa8fbe859b0e34166820b10c93bce5368a3714122bce1c68af29dd730748b04ec5a0e6409484f914f20293b068a790369acb0b7c6b2443389f210cc89f84e68dff1bfc7f64eb5a29210640464ea58bea107a750d14b01262ed40458e89a052313648e8c4d22792f6e1bc879f17b61df26e2cbc306ed319663285870c75360616b82811ad70a2c1b741ff852207fa69ad1a700e133467f691a69917023c04982b91bb60ddc1b7823f029a44f263ec2b10ead3196320819b0b5124f67788fc911e63a2c49e88c6988b098469a86c097e742fc8b18b85125a143416f8bf31055308e1a58b6313ce0c725f6c85b0c4d2f765ee910897c70e8c849920d0d8a1c148a7903a97bf42248e18ce916d927be16f89ee97933d7c501405f960a16948708fbf16da005402f8cff051e45425e3d0891f7d2ed62468add2112147484e4b6d9d32123456e85af084625fc49b921d087d2d8684f879d12562de4564901695ff22e41f349a5a126098428e8374922f0b7c1938f16883f107c0a9914b2202022220fc08f0122245a008c153078639bc844916e8017002c0088603017e1d8c20f8b610f7a3b1484c87b0883f180c3b1841f134a1dbc8ea87b1078e0f1458f8aff1b0126960488b07079226947f94b618122319257fc4df16d925764ee8fd291a73054706869b248d1f7e15e86c28e67322c3cd424192ce269c4ef8ade8253258c4d189db15bd00fe021803f0a9902d651a82df0169035600f868711a502d651a8a070656320a008c00b002202fc2e38763016a03542c08129203e01e482c8aeb144504a60058011017e171c3b180b501aa32fc3b286050c0204a43b5834f04821f7c60c87328fbf247c48c8c7316961f7a399caa5214a412c51a8ef11d1e0c9c63f82d30e65090665f858f0d46090406a892710ce24ac3efc9a921c6373451b903b05a637c4399c2031c0509065528fa7214a292451a89a90c8e0dec1938241125a24ac499851310be21cc3f58dad196209e42a5d0611b660d7205ac7630016004405f86050c021ccc80f854b016a43922a5c0f7069a152a399c7630eca002c00880bf0c0a18042e3834b0fbe086418d8733063e03dc750925315fe3062399c3a30fbe1ccc750925317be408a3efc3d521d11cfe169821904851cce07b854b9de635fa078ccd1147d035e3408a8e81ab3a849298c1d135102d603c9284802304a400580d50ec61d9400880b50b8e40dc06b9015183a444206bc6050c02171c7529014816b00443b18765001603c42be80d502522d846fa901524d2041481b8bc51ace14bc575895d016900463b18765025203c4005857d01aa0044025854b0e66171c5e383c101ae1cfc21a846509d240dc3ef8bc515ff247c48c88ab169633b453f87c314011f7e5428a97140e15a45f1473f9dba2ed42a190da8e671d943b1857d203a3bfc632909b21fa241478d82008a9703fc5e38b608a4746b41ba44a3891a44ac3918eb482ef3bac2a3914d239d03c606a800b0ed61d8c3b28177202a49a481d87df0b0203c20bbc0d5001600443b2876322523b0493440ff8782450207cc7590e9e0acc16b40f181aa4a0c62240d58252002c29180f101f21d8c4a98aa5146e03fc63e86010c0a035207cc0f1001604a4291876312a62bfc6b540f1801604a4291857d088608843b580f90ec6254c07f85c70c02181406a873f094625cc7d38a071366308c88840d58afa0d3c024926505a605dc7018cf7025e0ad40788ffd01a903fe3b1857d01fe3bfc2a28547069e319421a80f11e8a2ed416982151c05128e575854a81f3002c09485230afa110c3b282210ec6254c57f873f16c2171c30086050e66281c51a80f907620b7c13490b309461b9c1bc8f6a96c3371477f854718ca3d1257fc7630afa0d3c0248aff1b8a3bfc632926495ff0124300860524ca450416989e71c05254e2be834b17923cb45d88eff01fa3d12399c54b178224ac4988e8916f223444a9454ba50627ca07cc973140e2a3c51a89b30ad20b7c1d88b610946233c1bc80f90b8e2bfa07cc5470e66152c07c918717da0adc75745238a4638963b2903a96db41a42d649538ef6187430f86c509d206ec7e188c68a47148c3b281290ec6002c3b58e2512a616043efce8f0fbe2bae16f838d07620c9c5ba8b6c816b24645a5891f18e6268c4ed80b51459254e39f8b2f0442002c2978aeb183a254a575ca07151e28d452d904b019e0ec4575879c9c4b1d8c005876b1c4a171c30086051d4a3a3a5efc6c517bd3a965e2891916962f043cf8e8b07464502747cf0b1f4d38966e28e8e843f07fc10f49539d4a191c712868112a538964dd898313e62f1471280b49d4b28b478f89fe8a47002c3b18ea50eca3c9c2914f2d97920d2c5b1854d1ea20c7410b85ad0786279c0aa904e97930d2c5d88bc9178d3a3e4a58c651d1d229645284f697930d2c5d88bc89e4f3b1c760d2831d81254e4c9895314a62d8478a4ec193ee1a044ff4ea586962fc47b04e8992562de42b48bc5140d39c606781149bf3080c0f3823e9beb15142a38733086e37d2597c5650ad2) (ReplayFast.packedGroup 6 0xe7e1e4835086d32b5c6964351811e0b6a184c3b114690bfe533901b0a6d0b6e63c8376859b298c51689c113fd0b0605f8d04852b098437486bc83eb05540fa8b04846f01b469541fd950a154453541f5a406326a081c6ab22da1e7201fc017002a00fa05fc2df145900460058011095e1efc2f98ec9017e0f1c1e487630eca017c8ac924703ea10cc709405f80221d943b1800b0be602fc76483c90f7e1eb458f83c5078e12bc11b85832366017c27c872909be18ec32186fb0b5a42240aa836d02060da40cd847b05b60a540fe801d0842117202fc3c9078e3d14009805f08f607d211bc01106521d943b1800b0be61efc3d680bf1d920f141d184af058208dc39484df09b2161c81286fb0b4a16b432185af211205541b6836903620e34211921d159224943f58ba507d2142c161903485830f241e3896c846f0f142f987ad079207d439484df09b2409437d8c091d8e42241c68ac9123e249442f87eb052616b41d1836d06d208da149c3270ced08de1f282c3052a079c3138fef060107d61e483c7074632bc7788fc915e6231a02fc3c9078e0e8c8138caf002e004c7788e0d059a007a008c00b0ed6004417f85ef017d004600580110bde15e42a3876500be2714008800b0af217bc02f8eff0a8e08dc7a281f51e9a10d43b2876305820e8c7fb8d3905620a4c6fa8ec5069e380a149c937178e0a4c84942c1a17e17bc2a382371e8a452c4c4803f0b82098c78d8215202a2bac835423782a606a400641f58ec640744a980fd213643f448e8c4d06dd017e008800b0bde3d342bc87650ec612c43f385af00be1f3c0fa8433199107d62d681531dd646d44c4405f801600442f78f4d0fce16b40a98579096216cc3b28dcb038a017c3e4864309fa0354664405f801600442f78f4d0fce15e425890892276151c3b2805f046e0c6482881f51991017e2f78f4d0fce16b40a9876519920d2c06a8439131900463b287630016017c3e480110be217d416083090b0614143bb8e7b18fa0e7c1a881231b624804844439f98fa3aa478543098eca3324160800b002217d42f885c700be1f243b287630866013449e82d309ce0e7c63e8ff71a72140c11f830905221c021cfc2d30eca1d8c645839f1d0a0c22273d141228e099c1d186c50dce41f47798bdb1ed50b0600580110be2017c3e482c10b0614143bb8fbd1cf50b0600580110be217d406a82878eca332206ac43d0581004602f876500161e0c664801100161d9402f87830ec603543e4876b0866013474784e707463bcc2d085b321120b547db87050ea20a447f68287047e0dd40a98ff68b4310cc3e485a902a6066c1eb8ff70c7e0b4c7a944e788661f243b28763001a054c0a6819b073e24f427e8c650c8642243b982d5048a0a44692439f85a6322c3a88d0719a21c02008c00b0eca017c3c18cc90016004402f87c90eca10f42198783058213f41cf815503362f0c3208b630b5e422410b842305aa48743ab439f8b5216b484482d511c50b067a28c2281ab017c3b287630016252c49b80d5178e0984374909d15b6451c35e839f08821c1478982c1086640547b78e5502a6107c4de837488671f246af42c1929624f40a9841f1ee60e8c13086e920fa0dd435e8ef306f203fe382827a81ab1d9400580ff0022005c7a284410842308c78988d280bf1d943b1800b00be171c2f885f51dde0354160843d217e0b7c2199072887b0d2c5d840d58eca17d43b185f11dde0354133843d0cf2219469c86b6887b0dbc1bb814d0b42168c7f688ca80bf1d8c3b2843d1ace017c85f82df0866374454f8a911aee2a92219d0bf1ace2e14286882b076224b48b0405f887a170402f87630eca002c008870307460f0411b84331d8a002c3b2823709f2160c4d2815506da139c74c84db042e16940fa9088934b16a42d68c0709b61172381c00b0ec600443b2843d0b82017c006914b0e062692273c4f90b061d94273839f08b926963b2872e8e070d2c69f904d139a10cc74c443d8eca1d8c005843d126e26244d28865057e1ade3818293852625fc35b8522931324dc006914b029a3e845da8fed227a454474c493780de16bc7df447b80920d3c0ba443d8016017c2c187630eca0044795843d074608dc27c90e1091616bc844897f21261c1458f86c51d8211940248aba887b002c3b1801100be1d94006814d017a10f423d90e1091616bc8448fa11fda427223dceef04ce1bf41b78ddb1d4110f62c1834b1a7e1ddc18e90e10c7239b45e1405f8ec61d94005912700be171c2f885f5201a3bbc5f980d5204a2f7206ac3c10dfa099c6ed8b2d06460c6c1a6898880bf1d8c3b2912700be17048218d67204a427c5b083a307622b24006914b217e247c0a988db18060d2c06a831b084a080c33d40d58eca0d2c69f89cd1d32121c23d8423080d017e00587630eca449c5ef805f087a10fc5f18adc80bf3c7c02f8679134a219421182670e060a44149893720563abc06a405fa2963a945b6805f19d232845f18ddb1d113c7e78f8679134a219421182670e060a4414989371d5e432a78fd14b1d4a2db402f8269194242245f18ddb03e92f7e00587630eca449c008805f0b6642241308be3046e2f7c8a58fed227a2ed48404be3a11209842d985af17c6122c5ef8fed0d813c6e8aa836f06ee0a2c8af4eeba17e3b1c82183b11dd5))) (q (ReplayFast.packedGroup 6 0x2ca25b0c68d14352ca65538faf0e4e142c68344e78036139a4b3c54f223242542a384350d6d25861b183c716c222941e383630fa21ec2301c4351f1d175614b83630b1e14bc4528603005a186c1e38b6115422a5454189e5135e14bc54d8b29207e327436485d10baa24843f188e9113625844d646038a5e229455383630b1e259c5d687270a1630b4286852f052e27a44b989b3150a292451a82e706660e9477b8909120e244c5a7887315aa21743f58ccd061e2544766820f01ca348469585d10ffe1fe430188250fe60d6e058835a975b0d8c4528bad114a259c28690650d0a2914549864f238d2eb63958cb4973f19fc3b683331459259e1b183c716c2229430d852f154e1a143468a9d1526286c4b389090eda0cb41928bb114612d8639387b492a707e403849518baa3ba2452c36306fa416a303d213120d0df63938b1086b70df41f2827306b5180e6dc8909177a2d3c02d8dbd039a305a273c40509550d8e00886090c0e0d8c00a84e70026227c43d803311f2180c7e485c719762294657875b1ef922962a880150026010c01e8ab11212241c4888b4f10ba234466b91150c3a10244a88c148eb70b842a88bad1a660cec1bd8909120e24444898b9f1dae2d3c5de885d11a21fac17d8e491c5203242178cb301d20e9c408827919d1117e3b390c686c700441b1443f806e32ca1b1c603154e0d8c21f861b005a254c3018aa7087e186c0168bf70b8e180c14b843f0c362a9c01683630eb622941818c9b0a1a242422f8b790d1a2e0c18190b516c1326e51f8d33147e16fc4e3898f1212241c4888c9f169e2174468842f18ae39248e28c9a914b2294683d1d31e42289a452c737052e2294695803b085e10b45fb8909120e24445a78b7915aa23445c390d91a0d34ae64f8e290eda1fa4459868b0d1a0ccc5bc91d717062d82452ca3f131e271c5118ab11212244464f8b4f11a210bc2158cd7238a18743f1849f11491d6e3e88ef90d0a27844d5896b1502299c5228a3121ae2a743ad833305ce3b6a683cf7b19472e0c51a4363887e0d8c82d4c9b9c0e32ca594ca95154229a45538a9b207e1b2464e8687123e248445a88e91c5226b433e842f1651259e2868b4f16f223ec62b84f185e61dfa25fd20b148910fe00884f10c06171c553843f097e00b44b38a611936474c2df891f13f22e9c3b68ab1068a289c5f18a10993728ec39387b923c60cec5138cbf06f61db41d28ed71212241c34689f9177a2b548f38049182e37c41698df896c3287c5038be31469259e4b38603097e00b4553850d17ee2b4e484890716f22b4c5218b83152d2b4e3278bc516c1259e30184bf005a13c45538727052e171c3dc850d23c60cec3b6890715a621744b389df148628bc72483a501ca328a569c603097e00b448387670a1a193c8d58c78897f180c2788aa7052e171c8f484bf152a2a0c550864f14d227944b78bc5123e248c45a8daf11a2341c71444bf89e247a43018aa7097e254e6168a6a8b4719fc53144bf8c062a9c5fb85c709e21cdc3018aa723d2143421f8443052e24244838911169e21744688b871c52392471b90d90b46335c30e861f093e12fc27b818715a5168e5bc850d14fe2a142168ac911f6344436986d105ca0b8c56c445f9212241c5bc885d23ae3e0c64d443f8c062a9c21f802d12a613c439386070f72117c1588d86887f13c430185c723d210fc5348a5915420e3422b9114887f180c2d18603154e10fc5fb4af386763bda21fc4f123d2171c3018aa71212241c42e843f1935168e3458a4c887f2de45a783c70c06181c21f85c70a1a42c466b877f0812168c1bc8af2993f24244838b7910ba38a48e944f1802213c24e2ca3f0aa228ea278c603154e171c4e284431a5625bc4d78a9515362a0c534850d0c9e19f469a86c9193a35f42788c9f123e0b9417188b51b4a0fea69acfa5155534ae3018aa70b8e1a14540901b14ce2a4c6998909120e244442e88d11c5223ec540896b13c20a5c683c2e505c647146904ce98fea3b3c30e4cd1a356241a64dca51222a298263cc67f148112be19184ae8e931d2415686bc8a6b2a0c5238aa1140a423429a8e1c98cb2d8c2d64c4d84da399a611c3c90f693026024823e97e70f2c86d4be38692012439f4bdfa3be29025eec0491cf50d0e5458a7d13fe285c86a834297b7024424584aa847b0d4c11e4bb587963f8a5b6c0131dc92d8e26d8405162d2c863558b212079127e24f861c96c346ac52442cd945a44841664b2d80961182579d1af1a692b5e5918e0a84bf2b742d285a9090a051c373825e95772b742d4843b03462d224e6c2ad0ea527163e79032870f0e1c29a8f66937b1a1454949a59fe606943da498d8d1e28724c4c7d1245d25b667387430f61254e616902e92972e9c5fb493d8d022a223e7c6850f9d24de33f88e38d16294a469c68114b1232e3408a8c8b4701bc11b86070c12232c1e3852302aa0dc41b785a322b609b2148c2d5048a0a443a948cb802a098c813836e90cb0f2c35447cf8d16295a3c1ca851c3a2922381cfb90ed91c066388a3e8df7141c3a946e9952a2a343658aa08d6f3e242488b1700da125233bc677144919e60dd89fe8cef0b7c2d0c38d1c61142e1e587b489cf181c304801689630e3448b44afa43e3df210dc21b1bb6422a23dd057079e279c75f442382a6) (q (ReplayFast.packedGroup 6 0xe8c19d876d1212241c5bc8ad52376142256dc93f016a00340bb8363086e138c26d843909aa32d42d285ad0d2230340a683690de619a43a981f705ad2b3e3738ada957724fc3b4436982ee0d8c0468b050d2209b41b48eae927f1d9c49f49679f1a415c673493f816a0d8c5898aaa8eb73e3c6368b050b5a1e1426f91d4816b00340bb8363007e02d43ad893f079a0c2a3c4c3cd0f12339a4a8cb2301ea11845a48abb22ce10ea49fc0b506c605dc006803f0eb62c8c18583a320ea06a45a485470876153c23087030f0724244898b790fd646dc5e28782925315bc2b389fc914b163491b47898e3e2aaa3adc76706c61afc05a446181ea3b2a05ac36302ee003401f842319ce1ec43ad87310e8602d407e8b490a8e11843a2869103f610d42288b170cd20544920832283f72d1421d858d0cd200747ce81fa8e8b03f45a484231d1a43046c48669080a1ade9208bfe88c300341b18177007e02d407e8b49126e10d458b815100863f7c35940b5801a0d8c0bb803f0846339c3d887310e8a1d0c0fa875b12ce1adc7c58b670a8a42ec06c80f50b1a3ee43818461121224440228b79177a206c8db81130f1219a40f38bc501691e2660c81bb15091ade1b1800d02ee00fc211875b0f62339c39881f512ce1d0c3c488a5086a1adc58b854702a211442bf80430cd21c0c0fb8909124e3612452c33b0eda24245bc868b23ad1e2633f8a8f145a3c8483c4423835206946328b48807f004c01f41f5801a05dc1b181f5007e054c211801d162d1d6e006817706c613ee64d8ce6801b24fc006802c86b72d3c5de84fb0a490d4e245872917b616b40a58c30801b0d8c006893f06a61ca4462848b012224a43618f79003212aa1a9c36302ee00341a983030f1224fc18583a320ea40841e68fc91de23df400988f9113e21ec019837f0eb63a1c192804086a71e2449f8aa70b1e0d4c6168a85149228d4199835a86171ed418587b086b714343b68909120e244c5a78b7910e62b5442e87eb170e328c452874712a20b9c1d28ccd23023b341878211041e2af4072882106b636f249fc00d02ee0d8c49f8531159e2b5a298c5311c160f247708c22927f00340bb83630f122bec49f4acf8e52122c56785ad0d2205346434afb86060f14462841f195d24fe3c4800d06c624fc394916b196924fe49f83c90f1205dc5538e8b07922ce47784af795f6171249fc78906c6452c006841f02ee23143da8017002a1c7c77245318e5214c43d647898ece0d8c00686bfa3fa2aaa298c48b159e14c43c482610d7d245633e89148bdb1a34508400d927e0d8c2f6802d15ee28cc3ba83c50f621f44392800c95ef17b449f8a950c9e2bdc55049158d0e1b2448a400d82ee0d8c0068e0a95ef2f14569c2df1b5e247a2f6caa7185a24fc5358a851a6624fc53585ed0a1a2b4a2f6c5ed060624fc0bb83630eea0f143d887d10e4a2dec65745ed927e17b457b4b299f22290a57bc353154e30b44acca49152e2d8c51a45ed954e24fc3428b2902ee1e5c2c78cbb12ae273c4cb8a6114d6289c5328ab10666193c48489071222244c5bc839b15aa23443f5877f1a221dec1bc838f0d8a1b443fb805d0fe6204c4648af71f9212ec39289590ffe17b41d682110b7e03ac1894959836a30d44ac862495ef054c57b4cbb954e24fc65d8c2d146932ee49f83331dee24244938a971967193c4b0c33312c100360a983c90019314633f8a2c96f7054c0064b299502299c5bd8a9c927f1de41b18b29127e331c69a493f965205dc1b191f7196624fc533897116263142659ca9312e22c4c1e690211fc2004c470493fa3ee2ca41b1893f1626416a49fc64f06c605dc2868c9f196624fc4b883cd1efa3344699493f927e3eb2659ca8111f20f344b84c9f8eea0f1464dc9710e610a0e141826c965305dc1b18b29005a47dc54d8bb18f7231049184bad8e62308c7054b29a0ba42145948b9f8676193c65f8ede96c7193c17383331dbd2ca61b1867f20b61d9c4b88b1315892b1e33d830d085a34c23a3c42f0e8d258616f8ede927f0f348108fe12091229601d8037127e265a3a3c5d11c51180e8908a2c8bab29642098a8c88b32b1c53e4177802205da121c08f0576024c0fa808b1a6e2aaa0bbc8a506c611641e58243114a2a0c55083630baa11641e38a47170624943f5891910e2247c639837f057e32d453487ad0746023c51982e706be1ad40988a050b52180c83a88c3180e47e45468a1d0d0229642bf804902ee119c3a390b28c0716b41e38a47011e2d8c5a4854523f2047408f847b143911663d887b50e4e1f4215dc01b0c05090e2ea836312c22294121872b0a160aec1a98ce7118611644c4c5671585139e2b38a3e88b3090c15d872b0baa258445283630a160d4c67388c3173e24245bc8961114a31e45c190c286a72a9c68342bb86c6090c39588a51969090e45289610baa024c1b18b2912ce2fdc4c4896106c61c9c2ea88a51652339c158809312ce142c1d18297175a24245bc82bb120e2b545e2808f012628d46c282e706660c3c06c8b490a8e139c21d84590afe0d4c1214bad922223444838ad5121223945bc8a3f129e263c4e38a491486288c688877b0c9e0ccc1cd86c50da21b4c3a987e10ff61fcc2748815109e189430e81b503761ffc0758713098e45d4189498986c625842ea88a51312) (ReplayFast.packedGroup 6 0x51c687906486c702e40a582bb20ca310468742bb857602e400685f3244a3adc22f43538b0a18ea15dc00d0be61ec413ec5b11ed1090e1e2877509be138c89990ee83eb212c44c91a482a300342f98f75057e1ec205cc00d0be60544121817703ea02e4016424387961ec20bbd0831a2502e612181f5001a17cc0a8827d02ee2a4c53287270aaa1ecc9118cd5056202e20bbc00d0be6054412181f50ef205dc39387b305621d443ab86c50a0a0aec195c56b0aaa293215dc2bb144e28ec199830b86fe246a15dcbf712120aec5bc8c7114450aee286890911f60b9c90b40b981721d4213ec2430ef207d439b8176848700342f9815103ea090c550827d20ca1c9c8ea82a992b229aa13ec09323c2142a121c00d0be60df491241f582a200342f983c70f610546047800d0be61f043dd815103ea2a545508a9b0d9209bc0988243148e31c47f48921146623a41e5850b057a3dc44d684690955090e0a8826f001a1eec0fa8aa10f822a6c54a85f3193a090c0a6891f0f0e22ac42f8a051f0a0de437f913d1012033c3af852b18962aaa137c00d0be616a463286350a89090e0fa800d0f822a6c0a885f3078e339c3448a1d0d0e090c52c41f582a200343dd87c103ea1e1c13790650d0a291464b8a0284df07d40a8800d0be6142c15e82b90f0e1eec3e08e6718020de419290650d0a2784549896b14061fa42b782a912121b2c36886d316f22ef468887f706aa210476b80cf1179097e17181f3060107d60a8800d0f761f040fa90650d0a07ee0068a4514620b9c19981fb10ce24246218ab101b2153c5db41fb96f243120fac00d0f821eec0a890650d0a28c434687cf14360f1c67382b3071a0b7c76b8a030092322a0e3c00d0be62d2490c854482a300343e08151005a1a145338a450aaa181c5fb4151801a17cc0a8850b057a0ae41e587bb0f82399c600837706f20c948268deb20ca3ebc5bb8ef682a3054454a800d0f822a6c3dd8aa10c9e28cc5698c9c82ef3ebc8328f870aaa2ca455889090c9e1a1425f4151801a1f047d7800d0f761f042aa833b0eda24245bc8151146a28bc64e8a3082a300343e08cb31379052e00687bb0f8241920a3c609198102d639391e2801b00440bb8363001a02d40e38a4703ea2a840a381fb1c1605445a480fd01ea28cc50282e7029507ee39485c482a3051c05a81f51542071c523800d02ee0d8c705815101fa0f341c282e103f6254450280cf179a3c5a0fdc0b502a205dc705800d0f12051a0a8c177016a382c0a38a8303ea2a840e38a47001a0d8c519815115561c7c12f830b18ea2e0c21d892508c21fac35a8a0482a302d40e38a4705ce05dc705814703ea2a84006836312a228140a5c38506563c620a3c0b503ea071c0068363028e3e3467383a302962d244b380f70a69052e0068363038e051c7c68ce7016a07d40bb843709b640cc52c85ad0d023a440a58a8c828f02d454a81f5150600340bb83631c16108c673870504de28cc67e80fd1692151c398873712da051c54687450d2207ec21a8451162e19a40a886b6828f07d405a8a831542071c5238b831246234449088e906fe060c4f289af001a0d8c340827d164a2964127846908c216942d68a050d22051c0dd80710c4a125c25e8cea84df00340bb80b51c162a0c0fa8aa1038e291c1378b4901ea281463b8b8284df02d40e38a4705ce0d8c0fa8aa117060dfc1d2891910e20d7c0988c6483eb07d41b187670d7d07d605a81c7148e2a0c006836303ea3e3467383a312ce09bc5a480f706ca2812137cb13153608ae21b903083eb02d4006817706c6382c21184fa838f02d4541800d02ee0d8c2c781c70eea33f41158aa115f62a540fa84bb0e4a138c54d8b49193a03dc48f8921140a22ac47480cf122a14b20fac36302ee071c05a822b15f607d2115c3c50f621dd42988c9f09be1e142d241c7816a05dc1b1822b038e09bc56d8ad684df071c05a822b154228cc006836304de07d43928ce707460e348228bc5124a1fac1f282c305763ccc5a442bb89b613542d68753029a1bca137c22b016a00341b18cb504de024426f84e3206616b40aa8f8e84df0d8c65a81770e61071e11580b5001a05dc1378ad70e52122c5bf88c5038e2c9c0a6815506da2b3c47b426f816a2a34115800d06c607d4048826f0d02296415d8f8f00320da2137ca8d086e234a115c0b5150600340bb836317621d9c2988a95151a2a6c363822b169215141378e0b0d2629642bf875a84df03641e48b0702a6310407a87050b5a16a450284690f160dcc0178247102e2394357422b953614c45d68693086e296205ac00d02ee0d8c05a893f0a123e34673858d196a0d4c55d814b16923e2c7ea80f7063211f426984872326229411581e504de0a0411ac6f50ea508ae33381f71659052e1b18f8d012205dc21b84db0872135425585a50b5a3e243488c0d02961bcc3a9866905ae08d4115831e8b8b2dfc5688bdb02962bda2c6c363001a02d44b38509927e02d400683630a120f143ba914b0e4a137c27185a50b5a2d242a2814d01ee153c2e2858d092e12cc2218aab0cb245240e58685135625ac50180cf0fd20d043c9890908d614445a783fb0a59142649f80b506c62aec2848adb8e52463465a4509801a0d8c55d8adb0a8a153c5a480d9127e02d42848ce70f622ce639287d08a13)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d3c287877f0ef6149413f816909421fcc02e888d11e2102c00382f30d6e11ec4434007800e02bc5c7440b969e143c292840b0d6f2d3c29284a11bf6117c3ea46b5800e02b48668d75098e11da357c5d30b9228dc0068a288caf17ac00685c48c372a942e68a7888b3116426a85248c271434530460f9ba200340fd460986ea0dbc0d28d388c0f373489b90b88be734ec51a45eb93622a922e2ca7114f21b2c539459f9322297a2c6c50301f114d61d88a288a6344dc6a3452d8bf615e42a3450b903a0452284ce6f0e5a0dc227dca37010a2a92278cca521721e721f8c3f1086113565978a510ada27f225fcd93063e0c742fd85f713cd12ae3ea838b0fe511ee75586550dc1117e72f82e30dc210e632b888688470e3478b43318aa217244868a570b1201241988a31121a295c323851505be3804938837d884a396a198c5c90aa20d3c1be8763063a2a7406c833086fb15441a685c90c2e1d8c54e890d0662295c06c858919ee067c4f543318a2a191c6cb88b3169e2de444384f11da90c1663787de857706ac13ec60f001a184a121c52703f7143c2868a5e838f29d4540894d14cd062626c84e50c85055e30b8a6d1a92323a0a8c50f14f5051e2a380f5007d0476008834b146e0b7c1a78a0914f6143c3b18aa5071a202442d8b3b1051039e0068a3c81730ce4787402d8312061c187400d802200342f980b901ce0474394848b03f61eb4182802c823b039c08e800d0be602e413e87ad0f621cac70583c900590476073800d0f76051c05c811d048600b208ec0e7001a1eec5508147148e02e451982e7023a382c0a881571bca036407a886718860cc45024151801a039c3dd814700590476073800d0f76051c5238a3305ce2a843e08a9b017217cc047872b0f6a3794433887f12762874016815701b2310c192833108f62814024811d246d051e07380b90c362b5a073c0b9001a17cc0e38f390172071c342814701ce05420a3c00d0be63be40a387ad0e3e09ba073c00d0be6039c13e91db14ce291421c8a3082a300342f980b9038e054434291db1539039e0a8800d0be6476c073427d801a17cc6898177007e06a40d28bb7169216b42bb87e682a300342f991fd02a21ec413e868504dd09f613e800c838f02e400687c10f76071c24581fb060a1a145228a9d14ce0aec48f8ba715e50c1600685f324290aee63886c51a510a2627c8cf283f7122c394800d0be62c9c5e385ad231e47020e3c00d0f761f0405c81c703f6090c3428a67148a2a7419d815e84df005c9254243801a17cc115815701fa00fa115c72b0a1507ee00685f30c362bea0e3c00d0f761f0405c80e70d0a291454e8a31066607ec533815f9bce3bda0abc00d0be62edc5a485770c6a2b7421d40e78c363554591801716d902e6073815f02ae2a6c8ac80b882af02e40af8091001a17cc39b81571a261eb4917909909be138c17f830482af039c0af800d0be6055c17f802c82af039c51980e7152a1cdc0ab800d0be648920afc0b901ce2a5400687c10f762a6c55086c902be071c1218a4718e20df4490863511d2484487741c782be09bc073800d0f822a6c05c80910be6259c0aa822b038d057e073800d0f822a6c6f080e7005a039c54a80b9001a1f0454d87bb15421b24383815f14660a2449088e91dc6091c3438a590be60f148a5867d151a3ad410b921a8513039c00687bb15422a543e08c9d1535057e0738a95001a1f0454d87bb02af2a8453482df0c9e14343648d6c829706140af8ae08173039c05c800d0be6382c0a581570846344a0abc0e70172382c0a58c410059052e05c80e71c1600342f987c102962694137414b81ce2a5400687bb15421f0454d86c9017217cc534850d0296291c638891f0e62193c8fa414b8172039c70583c9001a1f042f98fac81cf00342f9828901ce055c0a58f8d0f59052e0a582890576055a0a5c28902ae052c8ac8fae8297039c14481570296456432790f1123e22ac5d38ef70a1a155429382f11055055e14480b9001a17cc0ab8d13084600fa0abc14b01ce0a2405c815714ca0d8c5218147145e10e62aa8f90863327bc4fa41578296039c14480b9001a17cc18c814702ae1eb218cc00d0be60c645cf8a3b144e0dfc1d28de5066621fc48483e70fd22ac40d889f90ad62fe452643198e621eb2073c289017200342f98c4105fe039c68987ad007e2c7c84c84df060b2d242bd859e81cf039c14480b918820d8c15dd1591379039e05c814b05121a1400685f305fe310430b87970b1e117c25d915914ce28c42aa8ab11212243c48388dd15aa21745bc89e1135625ac533901b1462155447d864f066610e4698842d05763c0446480e7060a1f8c38a831888bf3f246598cae887334443bd83698da21b4c3fb43198aaa14346988ac7085a0c1c78042ff878a1ec2144c2ff01720da4137800d0f8217cc4d2803f1f1a259c673878706fa15dc31a804d21de136c5a4831706320a24601437d801a17cc907923686d30bfc00685f3017209bc0a9803f02aa090c0e3843702961f043428a570ad630b2121c00d0be6090a1b1c0170026005447042ff801a1f0417f85551f5d0bfe616814a85770bfc78081950bd50aa62aa8a64829702e400685f302960aa468987ad084600fc58f84df21323e345a485ad0af60f1463642a98172052c15d83630552) (ReplayFast.packedGroup 6 0x1bc7bb440d801a1bb43778f771ef21b0a1fac60d0c16004a1edc03700720c444c543d98ab6187a1b1c0130bfa3ce21adca3712ca289a16cc9bb137e27940b789ca858f0b543ac428d879a004a137c60f1052216c135c37b098234120ebce3314250746639882b0c8e2f7a0c5d0570f5e13943d8417794ea29c43498a4e824b104c4fb4043969621dc77e403d8d2628b2019ca39149a27dc35b8a24805706ec2b98624803f17e40bb4017893e1492009c0131c1a01043468e0a802b0a3416c4013803e23cc00684990a1e0104705826b0e5a005c00a8013113e21ec019803d008632bc45d833b00560dec3c9876d01a224244898b4f177a2214443835b0fd6149491082790b2e0fd40e8849b1605010e00b8013002a010c45d82e7003e23cc00684990082382c199803d0a1e09ac396889f10f600cc3b68909120e2d3c5bc8885110e2b5429291d90b32165c1fa8d4708d2126c0eb86470c9e2754923836304e21bac7c04043803e23cc00b8015002600ac0208e0b0e5a010c6168ef08087007c47980411c1600f4006849904d61cb400b8015002621ec019804306c63b9400687b90dca1c7c3d786bd0d760d9c24784a90f29010e287864f10561d844169271117e21bc5aa85971be237ec33f846d07e6083c34583fa807b007c479800d0932143c0208e0b04d61cb400b8015002600f47a2804311fe32bc45d833b00560dec76b87930eda231c061891306921fac7d881248087005400b801304de23f400f88f3001a126428780411c1609ac396889f10f60c0c19987930eda24244838b4f15aa149402188bb079e029c1738d47032a02ac44383f51582176c2e58fc91f7623e2021c0411c161cb4199876d12261fac4838ad512122ef400f88f3001a1264287879304d60d5c16383e707ca05940c58043027e189a021c01f11e6003424c850f0082382c3968b4f0a4a2214199826b002e0054009889f10f600cc02183d90fe61fdc40f87ff1e0634041f98d308087007c479800d0932143c00b80150026227c43d85db098e172c7e48f0311f2209402187e108223052163c35707121cb400f88f3001a126428780411c160ccc3c981690eda24245a78525120e2b541358017002a004c44f887b00660b1c20883d9182a176c2e58fc9008623e21ecc50f169e1494442840d0936166c78180ad0322208c41087db157a34c4106830c858f0ccc3c981690eda24245a78525120e2b5444f887b00661fcc0158df108d6221c0eb83f50fa909be00f88f3001a126428780411c161cb400b80150026227c43d80330caa24245a78b79110a3b542928d1123a22e0c3bd877f195e09fc25087f30fee207c44a8f0307e6131c69884770d4e221a135c01f11e6003424c80411c161cb400b80150026227c43d8033074609ac778865512122d3c5bc88850a1e1dfc68891d10ef614941bc838f195e12841b887f3075a0ebc09887ff1aea131c866426b8082382c00f88f3095e32bc199826b1f920e8c7dd872d0eda244c3f5891111a224245de8017002a004c01588f910f600cc6d587df07b60f6430f86250b8e0b1c4b8826e8fbf007c479800d0932143c0208e0b095e32bc199872d0eda24245a78527002e0054009802b113e00cc1ad8767248d12be1d18f4513ba12ba135c01f11e6005400b80130fbe22ec65783ad075e007c4798caf002e0054009802b0082382c19d800d09321454396889f10f600cc3b68909120e221c56a885d0ca2194c59b8abd0fae039413547df87463d144ee8323243d1e2e28a85dd0b2e14dc1fb8476803f20745d3801f1e2a3bc23c3c851036e029200fcf45002e00544ee8013117a23fc5a380150026005c3c3801f103a2b344834787917a20744838b4b1e8a005c00a89dd00261f7c653878b11f2207448987eb120e2d2c0208e0b12f20d8c372833b114a126459a879f0f0e3f2245ec81d120e2b545a588ad87622e8c6f848a58f8e16c43ca875106f222b240ec0411c161cb432a478b8082382c3968655120e2d2c3c58017002a004c7a289dd17821e7c3efcb4711fd1e2e2e385d3007e3f223c3c5c7007d010e0208e0b002a005c0098043007a15dc73e8ee48f0b20dc29c475b8f3a35e4797474585c238f2020c013002a005c0208786810f22ac73f40418f0a01047458fc9002a005c0098043007a1d1460a878911f21cb4286875b0b12231c04388f3001a1e2c24c475b802a005c0098043007a1d143ad8c148f0b1d1460a8015002e004c021803d0f09021e07080870f311e2e2e48c688f0b15f43ad469b8a1e20a2020c015002e004c3c2895d0696010c01e80411f92004434d87890afa18442a2469b9c1a305434d8fdc80831e1402088c711e6004424c85dd0a1a033c3968015002e004c021803d16ca10ac60a8789115223e23c4c5831cf91e1602088c706721cb400b8015002600343de8fc1093222ec67883288083005c00a8013069a0102396c54f002a005c0098043007a1e14705868b0d0a1cb23c3c01f0cfa3f723c2c745182a153c00a80170026010c01e875b8eca3b723a2c6811fb91cb61378c1508ca14142b388f88cab3ffc3b645178a2e195444342c7986a0b1c65c83ec8e2b05fc2e14713866636e237acdd70f351b867c98d408d7f24b43d146b78aae31620e2c63b0c8605e40e2447b88e21c4c355440b93a600344f6400796f2)) (q (ReplayFast.packedGroup 6 0x28e418c8a23148249ac61d87c90cd90c6644a8011147a143c5208647060632fc414885b06320e344a148c1819e20a456c4895802223bc5258a3d0a1e290432388c1112a28fc2e688c4912b225493548c191821604511834d14460cc43cc48c1802228f42878a410c8e28ec3b188c10fb22922477c011147a143c5208647065223bc75e8a3b0fb22302477c7d90f312256219866c8d6b260438f86e515e2408c4bf83ce81cf175c2e580e71495117e267829f0ffd01f64a7850f0a4e1dfc0b485250ef612844e3827f0ff623bc3f98895103e263c2cc8597015a0fcc4d2813b00fa061464e861f08be233203ec50f0b32165c35a813b00fa11da560c76715812f6e8518ac18aaa30b45244a45876a3372387c70f07661e72460c763149223044fa89c597a639ca460c79914460d342c3866d0f921dda3cccb9f183a2e7c5db8a470eca290451f8a230f3200345228a3b138a28fc51e85c9178a3a7448f892313ea22ac45a88d119ae317c714861d0812230451c4a45801a2914741860b178a247c4558dcb158129163b28a411cba291418e87730ee2151c3068f96948b003407b80fd15823df4455833d123e2b2c5224799973e2edc5238a3f14461e6451d861100222b045e9c8ab1e2918461a6858101ee35fc00885491b2613840d686108f33292c3b28a41129e271c4c7850d0aa2174c5e783a3250627d41a6831d01b21e6445988b5169e2de472f8dfb19ae398466f8e94979b03ec2a64bc78bb222e430f4bb7973e28fc5d8cbe51c412eb65a780071da92e8e2b38eb0973f29245cec76322e52e3e1a4857f09312dee17280c905f92db61b18ef916cf23cc3d84b6398e237dc8b24b6190be2022590c57b1b252b6645385268a17142c29349a5804a2b6219fcdad067d1d263518b208a630c0c2984747834e2692266c339099911ee327847a86a315443a3415585661d220a4c14f06a102260a48088829f053c04440fb81f60222069c155011102a605480888037006c0694159803605620adc01b02b5006600c8158820300640804b49879a279a5a3c68516c12cee2fc87d0956f012455b486d94f22a142e48a6a8abb017c2ae478580be280a070c1fb14f228d484b8a0714d621b407085570bba1e12184c309154901061fa8bb900812cbe86e8539183603844fb43639df20f341b14b298f7e2c9c1e483c706c52c9e3df87b10f5e1cac4794b2583ee432258bc5470a9a15dc21d4a578a1a15545f08ef6922f1a1454f48558aaa14345f38ef6897f15dc5f740a58a5e185c2e480a5201d059e0b383d880bf017c0baca570eca1a04545404f81ee0d340278c2f02e90cc607b84be814b003453a406386e624aa02fc5891c7e1de458b834f02de029451887651516017c1c6864714ea0cc4287877f1502247c48c87bf10562d2c54f82e119ea018c2e385dd1b26299a052c7651516191c71f805f14ea2c5c11089ab12d60e3416f8327178a245c57d891f124a030c0f881eb10561fac736851b036221540524b239e6a37c258bca1b0eca353a582cc01078a1efc3d887af0bfe17f46ed4ad98b32165c0b083f315b12bf616f81ef10522fb257dcb9d05f12bde78a838d1a392bce3f68a308663185c24c833114cd115622a8a8695c30b7c85f46af94561abc513403d807a289256ec3c900252b6e2fc87ac95af28246278bd318492b4e1db8e1a895312a42cc4ad1965e3094292812513fd2b3e3058f6280572a745038a850056296a566c7290e56004a563c5cd19d92b0651e8e7f13e911c62388fa89577171c5ec4ab185c220b2549c3a5119127ae2878a7093bb2a445258745144126f65318a3b0e8a28424d8c091011e1cd24c0ceb7130202d414649ad85c228324c8c3ab1479030606080889303361c479897086330c64511497f8f5e06b43d6426f94820b84137496d82e60dc24b3c681149d25761708a4a92b30edc82a49519c9a29c20e8ccbf03a10dce5bc88850efe16641bc813106e524fe50c86cb142d24ee47c87ae9253161432244ab80423234255830091d720e4475491b84a2275248acf3b1df232f400948ff9d36166247ec1ad04f923ce2fe88f291f3139413e48f78db22752479c5ff002523c639087230025238664682fd00420c04172838b1d29234e0cf819d064523261738e771a8d231e33f8aa2918b35945e048bd835a004a266c38d099922ee1e08c4882af00440ab48a5802235221ebc589009205d467b801b13d60244220846282ef143c0bb41a586ea0dbc0d283d680cf29844fe8e7315fa019a44fc3c9078e004a279c9f314020b7c788402b89e600aa43dc681181520762e68c8481df2b74582808880c71f24884876500221e7c3cd88a307461c1418e86fd01de03cc0098089091225fc036823700c5142605e8508848722ac6bd824282133a9c3bd40838a1e15b476a85250106033406381088fbf09a41ba46ef8e3a0ee43ce46ed9c821dea375c6511b190d7e89a8aa084ef15bc501408d925242aa045cfd9140a15b452c408981120234045801283b721d445f891f06be0d742cb878103b60ff424e827713a91ade55087331545157653a8a6714062a0454e855d0b9206ec7048bc48cab1414661423d981208f2260ca3b05ce289a257c7c10bf21eca254c877123112660248d9301ee26040d089ea88231a9c2cb440d801a103435e86bb1ef2) (q (ReplayFast.packedGroup 6 0x5d6137858302e909be593858304de29543b2893c84df0a7432787bf0af2161c2c183070642088418c87970af2183c2c387650e8a09ba190c76306320a742c18587009a1e5c2bc860f0f7e0c841a3873f16cd0d1e4f891ab23510c861a58a1f135a02e44f843078c9e1e5c307854f197e20b441b8999165d0a762bc85830c2e29343b2887a8417082c54942398f7e443c5b3411395ba1ec2027c77902261ba46b380110b8a143c3ec877902261ba400885c50a1e0a742f582390f66250c36589df009e253c2c489951ace17cc1a68bc50eee247c48c87c9116a20ac5a58ad90c2249bc17282410e721734711843e853b1de408986e9009e253c11c87b30b12250c4ca8d67001a1ef42e28bab0eee143c49f834d071a2bf42f942398ef2044c3748239053a17ac2b4855715b23af4560429d8ef20a742f982390a9e155c5758ac0853b1e5c11c854f009e253c4ca877902261ba4362856915b21f242828bf50eee1d3c7de873509c61e2211cc77902261ba40088eb90b89044e08986b284630b0c3aa411382262ec456c41bf88c2004a095c1311ae9044e4ca804f129e1de409585eb0d8a14143e08cc30e9e23cc3928013022616143d987e912122de45dc8c1882271de409585eb132a013c4a787c10a0a330c47986c50e9e1c9400982c7053a00342e2850f0e0a2fbc6b38643036206fc0e0819f033a01c43d98359068e1fa4233845d1212243c4888045046208e4212888711ba206c08983210cf60c1c2f9429d8ef204ac2f589950f82013c4a785050a9e15bc32181c10f6509061da8d0c825704ac4838b4b1952243c46e890911ca359c5f58bdf0cfe2a244ed8d610da625e46768ca5076a0a743f98241032e211c263917517510a763e2812b8d662fdc3f487b31ace1de409583490be61f6410fc521096104ae027894f132a2fdc2b38ad90a0a153c3f487b30092119c2aa8ac11a4610d4210806f00da1b143cb83d9093204ac096829d0c622c8410f449997ee1554560854f0fd21ecc3bc80f715d617ca21cc34909310f662a7874f0eb211944d884e305661cb2135c5fb1b8d013e3bc8443009e238c3744119876a2bfa027c77900221714027826b0a1e1de42f9838d0f66359c5c040418f7a443c5678040809f0464027435980da140c2598e6882331de400885c502322b042a785811d721eca027c1191582110c4ca83591472013a1acc779002217143d980cf0ada3aca08cc77902322e72135c681128504661ac826b15b214543bc81190be610ac6b3899508661ecc2b09177116509ae3bc842b15e2174c2e486568233154c215877907b20d2c34089430f660ce408c8ad9002217140678cf116ca0c642ee8bfe82331a0454483d90696154c215852f0ef2185c1358439023217aa135c26b063210ac4ca8779001a1ef41e285c513322bc25ffcb050bd50f662218cc886b31a3c49f41678b922424483891116f22174468877f04fe22142ad85150a72059c1ec9197110e16640c380b30fe60d647f24bef8a0a1d625c0c2df170227ba5f6c6610a552f9e3e08cc517c323cc3d64bdf8dba1b445444af18ab214da569c771063914de28a915d0a6d1f963028601002515ce3a88d250e6909ae3bc85730fca24fc1c282e10efe2bec48f81ef10be0b844a1826a8ae71de456985eb15e22b042b98b9d80221712569c779001a17146b3850f238d15ce569857306721eca578c61715e237fa2b9cb9d129e2b4c3d9857319e12b4e4ca87790b0228e45d585f30f7a2b4c2f54b9d932a0e1417087790afa3c5c06787b302de28e43de85f315d617aa4a1c7791ace250c2f9801113d61f624a1c94300222e741c68bde973b0d344a189950f7a2eac5ce4bdf8ef217ac91987330b8e364c4a84a3988662eac3de86109287359c54486d10da6276c4d187790a9e161c2c0858915b22b04008894f0872143421585c5128628e45b288b3116e02bc5a7888511ba335c2cb89a50d4a075433d4b9d973a26525dbc6a50b2d2e763de87770b12332221cc5d31aae00342f542e985d210e25a6c44311c71a5c4714ad995b229f2120cb4d15121b7c1204b4d8da61b2c0944af18a5e174c8018ad98d9629fa560ca650d96298a51ccd7b03f649c44168413106e250a4a7ca550d96294a4a1cd5723d91f963f28337143d1f9619b893e8f67280436589fe8f3323cc3d944e789ce068c00c44e7a1ce068c0ac40078632291c0039216866b2d3459a407d8bc60ed43cf40078632291c63c800714760c645608a46800f0c645238bb7000e0c64523857700fa31e4525876715d6292203eca230aee0c64523807d0d1a28343f489f502d30d24198407d8632291c4848b7900fa31e2073c76919c23db203ec767178a2922003c319148e0cd400385f90a8a151c22987c11ab5001e19a800d147a1e645ce89430632291c2738a3f0f32143c5248303129e271c4c7876d0f2624244838b4f16f222140038ad500fa46e43bd877f0b8e039c2e7827f02d2151c3fa80d9157a32fc72c4335801a28f42a785770afe1e644fa8319148e0cd428787e492870c641968a4691fb3b4c2928dfb1d2d23be26e88fc8e1b179438643198eca0c6244ac581009d14f61b18b26823333b449688b511b614f408c8ba88cdb1724631806486330c6444a8011147a27d43b18eb914910c6644a89f50ad228fc2ab8a3b0ada) (ReplayFast.packedGroup 6 0x273a205c5c90ba6102a301c9e90cfe37222f9c5670c4917ae04d809f0b9a336c3bf45df8d0a27821ffc3ff0d1a2792230c76313d110861c68ab287ff01cc03a805300ee014402a87650d0604a20e8c567150d055e0328420823b0474548415184c20dd208ec8c700cb3894032858308c201940e887c9023901962308a870ec600440a88ad7002205443b18aa5178a247c03287651522191c1ff40659246234448f88ab02ae07440088a7b150e29b48048c5b081213a4679806514b9055e54381570afa16243b1860f15ad055e2ef858102ad177e543801102a21d8c56b415782ae29722e2c57b2245161e2fd80128af323c435e456188a615122acc64714c514f64d7896f157d13fe38f86bc89e71c943a744ed8d0a29d208ec11d0eed138633f8128896f01bc03585c2896b0d245e144b389da172c30e44998b9e4682210c9171545106e3f087f7104a1f6c1f98f0286b315ec13543058cfa2542132c4ff0836119a100ccd70aa2102430e8b311c51055e543806514ba2a1c0ab8a9e80cb1d8c552873714da15644f68977136e004453d8065175a22ca0e8ca210eca373a0b9c6bd0d82137c247412381f2048c0b941898bba1cca0b9c7630eca2f246f7838d171a286c54581ef0efe2ae4266412381f2003c3b187650b061ddc1a6805f1cea42fc6fe83b10cfa0e3492a827a82430dbc1e183c1002503e63e485050242048c03784b501f1048e09083590b061f243bb850502e636c431d81230382070c6a18789002610045fa86f3084105ce09085830f921ddc1ac834d0a0a1d8c0078765180e100400887890e2a046c09185490c86074404981891fa104863e485050b061ddc1ac84670246191424c87651e26190c270811b02420d343b1800f00223ddc38a85c300d605cc07c82011d0a074421a85fb0182004c63e9101060a09920e8c5c703f618540478d191fa2277438281d0893301bc25b80f883a3181c0e886be86b314143e4858300961e24233840106b21d942104461953e1d9480843ff8c221fb451b43879c5243d4459402b969e22ac466891f0ef600aa1a3c3870eca19f41a343d98b8e18821c3d09f0f0a2a7c0078a810ec64a0c54e434795121c1c545432189ba1b0a183c093042a40a2162c337058a0ecc38c875a853b01f43ff8f051c9d082e2ed85df1005076e3d687af078e0fd20bac8f3022504ae53a8e7f0f0900f639b803d0cfa376201ec6850d121d9450e403383f208fa007c76500660ca400788f30f561cac39382b91ace013c1048cab0f2e3af4307812b10560b8416f831903b600f4579400f8f2e3af430783290256003c3df87b102ea19f4792417580660afc3928bd90026359c02783cd079232fc6b6412b806605d4479872b1ace0ae439387ab0b8e3af400687970ec60ca4307902504121df448f8919105621dc17082df0632076c1bb812b145108261bc838506de0c620bac03302ea1efc0068209057e1d8c10583c9163e004c27c81890c7605e42e184b308b9082e18c8329071a082c11cc91f0efd082e17087971d7a183c6b1800e84131efc3d841d78daa31c2019c7bf0416003c10482391d7a0ca43d787ad0b8e23cc0198647001a0c641c287970c1e003c4158829117e247c42d829d03ae165c3c084690d8a41c4027429d870a1efc56588090caa1e12019c319070a1e5c307800f02ea1efc323882b110e247c4338033053a289c4de8b81175627e2019d13100662b2c219805e853b0c643238ab1106e445211cc7bf017108263df820b041232fa105c7af0f5a0f1c479420983b60b8418c40b98f5a478c479400f8f7e02e400783cb11e61eb405c800f07960f3400981db06320b843df853d0e4a0d1c6b38763151e40946b6400f8f7e02e40ba87b111e60cf40078dd883b71efc1e28b0505fe1ebc689834d0bfe23cc2fe82b9060d02e610480b904722f9c3928ac4817308243b18a8f017e05d43df8ebd068e298c05c89ff1756285c30183190ec62a3c1c68a2d064e02fc4b189a313b6003453881d10416359c55d81da841308243b58fa684130e3414e860315160a7418c8a2d064e0e1c0068a71017e258c4d189db04120c84351834704aa194432983d910be31cc17d82f91d3e02ac3e943d990ea247c83088f71591095619383871192221c41588290422083c43f8875123e216c619835d15920bec0b282550db23d921a3c00d13d50c861938a8b070e258c4d189db1512013c6b387070e922d8c7f4847308da246a14ec00d017e2ca46b3903d123e27ac4154175853a0c643cb85790c1e160c2c3854f0c2e05d452689f9019e0c843b28c0a8643191c2098b57156105d60ba832107960f3400988f30f7e160c3b28f631e7d0c863b28579053a0c643cb860f0b06161c1908a53145a27fc21583ff0ac10c862bc829d063205d41d187970c1e160c2c3854f001a191c1908b4f068e104c7fa4347a3e62892190c8670d0227dc4e08a24853b05d41e483c700261efc47987ad0e4a0f141d185870af20a745338a031e1228c214ec5830af234bc343858302ea0f141d1858713ee3c2451241758af2160c2c3854f0f7e2c9c14e81750f5e08e43d88ff311e617f415c83070f62171c3cb860f165e22cc5a788371ce613ca183cdc51f2d05d659387970af2183c2c185870a9e0c640ba82e10d0e29544fb864f118109be5098cf113e1)))) (q (q (ReplayFast.packedGroup 6 0x10e60008ddc884300046cc433f80a2000419f440b800201446de43ff80021f721edc0010fad0f66028800118210f5e00087da86fb00043ea43638002014455e434580020144401432d80a200043ff4313800201443f142f7800201443fc40818002014404042d980a21fea02ec05100b905de02887f482d301443f94163800211120a7c0010fa5048e3e4843302450516272861482531c9c257409b8b0a2cb2043c71f1df20d8c3cc4077948e28747178a3280eb434c523403b8aaa299a01cc4e50e9d00de77b869f1421001628785670f25000e2fb8586800300140018001132e00444cd850f006e00e44d186810d06264c4c38c3b02de262c14983db05be39da01cc765000900de00286471c2d00d63d787ad20460fd2002c035130626bc00289b70002265c001803706660d144c589871fce00e201bc035130626bc01d899f1b7200dc4c580750002265c01ccb8f010d00de4838ad5007200dc188403b806a260c4d780770002265c00289b7000600e401b803b0bf23f9c0ba898b131e0e945cb809b10d626cc46e8128806b26bc1a08035028a267a01ac035006e15d40dd8bb30ed905160008997135e00144db80771f3626bc0018005136e01dc1a081050002265c1d1814513160f341e283cb131e0fd40098b1313663f1c1bf899f09fa07142a78c2a828b26bc1a08105007200dc181831310de244c0a2899f0aea1c0a0a2c037135e000c00289b700ee0d0401c831310d623740008997007617e40ba898f013626cc094ced10d6a1c144d3864f0cf5026e01b8039062601ee6f28866800b01dc002898b00f6267c1968039000a262c01b8941062101ee002898b000600e401b803b013619fc4d1807b07620c4c4358c7311ba24b45d489a70dc6329c3a7409b8a0a021a04cc5f7164100160438001132e001407b857f013612fc3468987156e070404c8012813f0d245f8409b800a00044cb857f0d1a10e44c340998d0a1a344d58be3130d00164c1856f068200d401b8c211222206c0884003800626bc00289b70d0a26ac3e087b9133e2ec44d94005800a237448788df10de1e5c00189af0002265c345868d0cfe264c4c389a30ece1fa43e689830aee0cec0b483da800b000c4d7809916f219fc4d18767000902664848867000626bc34289ab007600e45d489a70f2e00044cb868b0d1a19fc4c9898713461b8c3b387e9130615fc3e68d230a0a10dc7e1833b002609ac1ed407b865a262a03bc685135501d6346898680071d944d1800300ea26dc00089970ec61f244d9899f0ede4a0c57589830c22262a03ac76513461ef4001c67d1355000601b803b00ee266c28a8001136e01d404c853f11662de400187b7000b2f144d9400380ee266c28a8037007601d404c853f11662d3c00089b7001e267c00189a30d021a0c4c9898702de30944c140038eca01d2000c0771336145401b803b0bba14fc4598b4f16f200044d7867f1346000c3b389b28007155428a803700763c0476a82f70efd000601d803900ee266c28a80370bba14fc45b88dd175222cc4428b7900f600140018001126a1d8c4d985970b32026c3bd877f0dbe1b740b1897a813701dc4cd8515006e00ec2ee853f116a24b445b88dd17261d8c4d98039175222cc4428b79126a01443bd877f0b2e166413f849d02c638b204cc5dd0b920194007899e810f1a2c4c94077802201d64d7803700761554286833b1e0101ce1348261029e0514241807080ab05dc568845880a724140ff86bc80470144011803515bd014604c89e500a200444e9405185b20f644e7809b013e01444eb840b0c42021c467405185b20f644e7809913ca003c4f685dd00a2153c2c189cb0856033c5b2405181322794039807500a601dc028805507fe26fc1be89c306961d943bb81290f9213821bec2d907b2273c04c89e5001e31844f642d9813227941ff89bf13760b644eb8433096a278216cc3d9139e02644f289bb0022274c16c89ed0bba0ffc4df809b013e154462d866d119e272c45588b50b12012466b837d1c510b664dd809913ca00444e983ff137e0d3c1ec89cf0136027c00789d70816154462d866d119e272c16c88b50f7a38ac1eb43d98132279423083ff137e02644f283d90696270c16f834f13760c941c6842116c222021ecc09913ca0f644e586811c890f6604c89e50022274c2b889d70ab6026c04f876313d20e345e285eb124627b446887bd07b23d1a2b8c55b01322794039807500a601dc02880550f9227843b2867d0251156e04c89e500e601d4029807700a20154677876513961a0409444e18cfa278225ac67d1c8902760e08644813302644eb8e210132275c48888d10136027c2f940998bbe180c04e888110fe21f46398b79169602644f681751706271a04cc099115a270a0bac7c117ce33143928174813b02644e1833b013a026c1f58d4107460ec44e389ed0f8233145b34089811201c204cc07300ea014c03b805100aa0cec04c876d12261fac21089e90ece1382073c50501cd0d6618d84b50645026631880990ade26ea04cc09906760ffc4df80f706b22c842e385f90bee27b400986a9074638d48c0409987fe26fc4eb80990a9e15d42b8855b1376272c21c89ce81330cec1ff89bf013a026404d876d0cae2444489840b10361fac4e783eb07463e7473889ba8caf0cec5ad46318aaa) (q (ReplayFast.packedGroup 6 0xc64008820107fb17342878779178a0e3448f89190e6622ac5a588770f3e388c03e85970b323bf41d184c9026208dc19683631cde2224410889700e20ca40ae8eb30a5604ec2b283f309360b9420b8e3b08ed06660338de5170624ac48c819910ee0b843b280651db220a400882010b9a165c2cc8e2307fa04e439c86470ca60d144b183d68333143c0cc4347819e27da194c0ad02c204ea0b7c34715da1d2209ec13d00f720841b140678eca2be403d806700220804287816f161227f43b28a7d0e6e257c1c68339178a3c5c48f892505c60b94455885f0fd614ac2668c8d081e07bc23081fd86fa1e1a0b7c57d0eca29f40b78a2b069a18443de877682df191c3ec406780f6002c30981fd150e1ef43b28a7d0c8e019c2c4816f0eee28541a6838d15fa28aa033c6470f7a298430989fd00ce39cc5158b550b262ac418c41fd80160ca40fe870512010ca653089c513f907f63b28a7d0c8e1e5c53080110402184c005895f1bfe0e3470c8bc5118a1ccc18c83a3076a0ecc48f8a2b08aa1c6c731882b069a32841a282e5063a42441f783d683330044100407b80f61354584801101e33acc10040e18fc60bfa03dc765208e2a040cc807b14a2038453e407b8f7a16045d5889500820c6403d80f08333041403281990b022bac3088a2a8333411c6bd8a610016184c008838d12be08047598e190bd61ccc06483b507620ecc4598199087e00c2070ca610016243206bc76303fa39e406b87c90b061ddc0918a070a0a0ca400882010a1e1d945478647154a03e41a58a3506120b7c5c080e1110e0dec4338a4915c6036425f85470a5a171c0098c7d1e92450482541fd8eca2a3c77386eb03fa29ac0088329150a186c100850f0eca2a3c3238aa50bbe1abc0308bcf01b21c044628a348e030e8c5c546eb80220ca4542861b0402143c3b28a8f0c8e2a9445488c5140e184451a46cb8bee3bfa357c93111a224b406b86af0c3e16246568a068bbf22cc45a8b4f125a3174293840f0bbd1abe49686cb12611a664958885125a22ac29381610b3119ee03e8e2306c5176e2ed81bc8987130c196917e8bb70bdc41a45a1835a279a2c9c00f0fc61baa06bca5b0eca035a260caa1152a2a6c32787071931029642483628017002c05287651aad12d60b884e6814b002c10080a51a921ef425a85c9162912d600580a51a921ef48d8444b8192034432b40a5814a171c22587f917b22292225c011014a171c6a4844b0dd60c62225c5c7014a35242258357197e1a8c3b281fb1add112e7b18255851a1ec2052c779014a00342ae87650cfa355a052c0a50d460d1c34c83190fee3d3c03240a5914a1fe422587f512ae029434c831906fe1fdc2e3800d0f621f7410083a30d5e1304638891f124a217c63987eb064e16847f58afb04f202b42c9867b04a9112e34c83190fee171c4af8a610896019400687b10f5a08041d1872b07aa14542ed86af05ce1c0419384b5123d112e34c83190fee112c7a746998fee00442e38d4904021ec43d682ff07921abc3df87290ff21fec53085150c9e1a623fdc0a50fea3ed23fcca7f0fea29923fbc7f7128e2a023fbc0a50daa334c3fac5d30b92019400682008dd71ec43d683c90e4a1efa2c3c909120e1bac56a85868fe719fc52947ef90260d123edc3491a3d1dae2aa8c2c8d9722ac45a86ca8403080450987650d0629c2100c7ef13f608040b787f3149d08063b28a7112ce1f6c53a87bd00ca1dac53c87f514de1fbc4fd8589178a247c49188ab116a23443fb8a5f1a9208023fbcb8f15d628a23fac7ef13f610cc53a87db8eca1f6a3f9c7650d0229c23f7c76514e2033c3f7856d0aae15a45278a5f14de1d8c53c84b1145230ec3e48d9e8fdf1d8c53c80cf06720e3478a88ab10be149c3af82fa8fdb24748a2476b8ed636723f1c3c50f5e139419e8fc10356069c41d47dd85fe2f643ee47e18f5e23bc35d47dd9df21eb41ea87b08fb719f453847d78dc61aec269874e8fab1a1453b427d8126023c13e47d3868a210c10947c5910a22ca238c24f049611c21eac3d50e520a323dbc7b708ed0f564d083d4814b029453347bf84fa004c84187b08f6f225c1b147b3810221641674789a39e049a146c3cb05191d6e00983c305b51d26027877a8e7f03dc4328f988e5b01d441447038da61b440b446f5950629a480285c9001a29da36fcdd508e11b760dc81b51e1a05a2365c8d104011afe60d8a4e8d3f0ffc412467b9602053a336cf1518e619d232bc37d02d118c646c88dd16f224bc688807d0a7b0cb40b44305970a17741828a7480a3014429e441b80a238b2000c00100a2106a105c00100a2082a310c00100a23ca214ec00100a20a72301c051000223f212ac05104a911c6028800108e1117e028800108bd17ce0008051134917ae0008051175912ae0288001095507b6028800103d917a6028800111c1020e00080510105177e00080510de9162e00080511d29052e000805102950da602883688b0f01447fd443f80a210fa28cc0010a3115d6000805116050fee00083fa85bb000416e457180021fba2adc051000217a2265c00100a2132a28dc00100a22752270c00100a23c1225ac00100a22c2a099c051000204ca257c0511f451276000851a890700047324461800201442c5445980a20004735444580a234820cbc051032d) (ReplayFast.packedGroup 6 0x1d5a0fec97116260a32091c3c50e4a23e415d81a7024506ce1008a7713f61fa44848b79169e079c1c68ac91a7a2c320d0c57b0ef2080453b876d0ad6293c02486850cfe29d453885051a46099421b81a114f606cc0098be31452021678a885f18e602142908674836715ec2fd80f5038218f4093817d0b85068628287c10bf2330c5fc81c1002506661008d90830f1a2c52741798d1a284a0b7c2010cfe29da0b6c2010fa9059e1c684c081af24244428b790ef610440b3400b8016035a096c82b07b104965b891f8822703840894123850a25f419141138dca1c7c3f087ac8213143c47d40f98ef61dfc688827f0942106a016c9130fd6241c56a83af005a0f9a078c69714e103563e084f2818b0b7c72c406788da165a02fc91111a2241c5a58bc680ab33b450c405383660ed4441404f87622c8a015c3d711310046037858c801f0704079812c8017003c143800b00221d94007843300be00ac349908e80570044005843300be1d940078f3c80231d9400780110402143c01589ff224a033c5e9852680571d9401580110402003c027805300aa04242b6908f0022080400581090ada153c00787c90eee0ce41a5867680ab0044100850f178a247c455885f0a5619842664053809e0044100850f001e04945e9852a809f003c340834680571d940078cc8802b0bf442d886110522d5432d852a801f1d94005800f00ca005418c804f02460eac01580110402386493f89f88057013c008802b0401013e005800f002a0c640328b95002a0c64170800b009e003c2c1838d00ca1dfc48f885f16f220245e48041069e0cc485f404f8016003c00a8065063237944958011060a26d200ac7790016003c027805500220804287806500ce2f1448f891911562d2c43b80c5069e0124182916302de228c2cb843d08d2322402986bb002a0912062cb851ce62f22033c00b0ef2013c02a8b8d00be2f1448f88ab10be019c73984cd14c607bc50840678f0a27c434a89fe80ab00442c181230a0a1f2402a863b0c86071425b819b02f2067c79140558b06048c3e4877700aa004400786151a32068411b87151b6101562828091038a349c7ae8d42809f0044100804f0057002c3e4800f00aa160c3bb832502461cdc03280f90442143c5e2838d123e24945bc88ab10be1fac020802b058227cc73180cf099a03142958c8d08c2103c0fe40558f9230ec07c404f8016160c00780650e5e2f145bc86cb008242fc13580d480830b7c1d8816c805700a4012852a80171d940338199001a0804015800b0a5e0104027864715c2066400682010a1e019c7218d6d0daa1e12027c50f12c628b405f8bc5064e12c463d891f123224940648c73105621dc3f586510ca60f6c1eb88111046013c2cc8055005a0ebc5d2405581d63a7c194404f9022172c2e7836301d63962020c00b0056066400682010a1e0154020804e81c3331456783f5022501060208cbe80ab1ef400682011ace2f6438f85c707ea00d43d782b7071a1b14361878108d23902027c199001a0804287882b123e010418c83850f021ef4362804f0e3e00d2005c199001a0804033800b0eca015439b8b850aa2143c5e2891f1232248c45588b510ee23445be852719ae37ec4a685990c3e369409581871056471c19482e30d3d01563b2802b03320034100850f00aa019c2a8800b03320034100850f178a0e340788537123e246449188b1115622d443b88d1036a335c2cb859918b6111c24f84c504de13dc8e388a1103e0ca202aca270ab21f62015c0550ede00ac3b9805480570664070800d0402143c01583c506321d941c682e10472217c41586471a0900ae0cc802b041103861c6802b00aa16241908a4d020a153c005830303320034100850f00ce03843bf88b1123e246445588b5048621dc2928d971c0e165c24d83f3030e03a4408888b0cfa105a070c0550b120c840cc800d0402143c02f876501c2294c18c86470efe247c170882a864301542c4854f0056002c190833d0eca115c8f6433d864201542a7802b00160664033833d00be320446788b50eca47aa19ec0e1070a0c62190c199001a08040338c5f1156247c565805f01c22e0c18c43178aa238a45c38b5118b509be2ac812b8aa238a45c38c5b0c8e2d4202ac12b0ef20664015800b001a080428780670eca157402a826f071a1dfc48c887110ee165c234831707460f143d38319238e45947a08d66862f0c7406c83170aa2301218bc77f123e22d44a68c0484df0154015819904de082202ac76502560d341a5805484df06643b2812b001a080428783a3078a0a341e58319238e41ec6b382470fba0f5419042098f623d5c49d412b8332038418c87bd0eca00ac181800d0402143c3bb8325069a0d2c800826f19e21d144b44055833200340338bc5123e249445587eb02560e343e183430d2a27c2015c4550eca066400682010a1e019c3bc80550ede15f448a8ad11ace013c453882905c20c64070802a80ab066400684770412151422987bd1e8e2f4c02a4209862e066423b800d0c160fd42a1828d067a0c6c10c82b5009608243bf8463123e22ac02a4317833211dc00687790ee23ef418b89150f62013c30583f50a860cf4231802b00a911de2a3860b0c1a0a345698f9688ab06641a6858101ee364c6bf831f0c162d22070c7bd01c1066603380650332))) (q (ReplayFast.packedGroup 6 0x73618c8a4680cb019455141b388e611b432b41a199fe1b0435e81a509be04820c3c33b1d8505be1bc8fab07da125c0dc816882db05dc756402d844600b453c41658426074c0048c38828b0eac24183e1104205dc1398dc0805700ac23a41138f72044a09ec2e507ad00b61008a77005a2ec453740f182e20062073c1a7073d00b61008a770d0a03c41008a77028a05bc53880f1040200b451480e714ee2c844fd87e9121206cc5de84cc81e3088c53c40858a0a15dc0e2403f8d061f4a016c20114ee29d40428a790ece29c40e6802d147a05d453d83b10ece29c43e382df040229dc199830301ce256c282803f0eda24244838913169e2ef456a87eb15c609e406c8bbb14be07ec2cf85850c7616ec3c68603058e0814509403f8a0a1f1c073820114ee153c2aa856f18a618ec52f89fb038607043c886cb0a8e00fc2738522810b00b451e820114ee0ccc53a80f10aaa297c042813c81e308046168a7681cf039c1008a7701e205163b58a5e81cf080453b833b034229e40788a5f0b8e061c4838b4b10ba07ec35f816d0402059453d85c70ece051467680e714e506861008a7701e2155452f418784021db453b4165840229dc0c3820114ee05b43e081a111e503c60b6822314f205942fc8a7b028a171c0788a290a6a2f04495893316f21fac1c6877d07ca1b1416181798ea218bc3a940f181e200b451e40f1800603c4104820114ee3f8c0bc42098bee000c078820114ee150c2a0818502de098c53880fb0d16293c2828238830b04840b0c4b506ed03c60b68161040229dc0c287a901e2293c0d0c505198605e2078c20114ee05140b081850f5217e452f80f1040229dc1e58a2906660f1c51e82b115ca293c2af87510d8a1bc41858a78830b080453b8187074629ec2e3816104461e7c4958b7914f20ac40a2850518aa1d4a0b0c3a30b8e23cc0018a7b172205820a2c4e50412080453b814514f623cc39384ec828b06140a285350342171c38287a1125a2e9c11441a18342051429a84e50f2e170439a82b3040229dc382867f0d1629c4527876717de29e4362914e828b080453b879709ca1c142e381650f3624b45d3876d0a9e08a42e089b10e6a19fc345814514e2293c7f18d370a0a150c07d823988321172114c20114ee1a1453a872300060582111c20104fe29da0d0c7a514f61c142e3879b125a2e9c0b6820114ee1f1c53c81650eda05843468a130ade06844fd4209857e22f20b9cbe902e50226282874e80e7099c1308073002611fc776808882db05b453a41cd8d2e293a0ccc2a70fa506160cc8a1282c305840b2c201067629da0b0c20114ee3bdc52f413d94f61f04070410d875e0d8a055c8f30fa100b60b6837b06ae080453b833b005a29ec4c880a7194a26d40558909020f2ef4439833e8157080453b802d14f60d5c4c880a7194a0dec19d89b5173203941f3876d0d1a02aa072c37b05c2220443f885f10e60bec1ae9061054a06440568161027902ae1008a77005a29ec1ab8991014e2e644da8ca514ea0dec19d88b9050e02ac43f83e508be0a7c41788510c420b3c2b18057037902ae1bd82e1177a21cc17d835d20c20434152814a814f0dec170833b125a24ac499885f10e61fac60b82fb06ba41841f3827907ca08a40b28299030a02b45d0402d94ea0d5c1008a77005a171c11c8a6f0bf223cc52f81cd05a605e2016ca7506f60b841ab820114ee0cec10482bb14520e9415b8909120e244c072802d177a2b543f58c1705f6333c053827907ca0ef411180ab020e090a15bc1b1040229dc19d82b6857708240d88357040229dc19d81fd14f2379448482b78eda153c1438a6f0f82190c2828186850f186411c420986f60b841ab820114ee0cec104828703fa29e46f2887f07da0b0c0e68a5f1dae36e44fd8a6f0f823f9a143c20114ee28a4619887f1bca29e413fc67f1b51082648489131bca1fac53c8c3303fa28a20e6c20114ee0cec0728d330eda29bc2a7855f0ac61f0452789fb0a0a2fec3ab872711e6378c00940e5947a24246f28a7912261fac4838ad5177a0dec1008a7706760b8439b80e50b8e08240fe81cd145229bc1d2802d1e621a342e882790f660f92137c851059d08261008a77067628f4170837b12122ef417d89130fd6241c5a5887314f626442f383e507ce41840b28483015a38420e6ca3d1212379453c87c70b8e241c56a820114ee0cec0fe86b5145229cc053864f0a6646aa072ca3d1212379453c820114ee0cec170837b177a0bec60b89130fd6241c56a8b4b12b608e44da8a6f14f61f1c35a820914e628a428b8ccf014e30cc5fe81cd01ca05948e583ff106908e651e820114ee09bc52f82391a6624244838de5169629e44da820914f509be1008a77067614bc6dc820114ee28f41bd833b05c21cdc484890712262ef46f28b4b15aa1fac60b82fb14f226d436b8a7b041228a41d28ccf014e09e41f28e1d04460ef4055824381d60b3c42b88148473080453b861706f628a41d282e706661cdc4ad8a5f155234cc484890712262ef456a885d0fd6305c667827907ca079c10181cd04460ef41618a13059e08f442885190d7d082651e87b9040229dc05a81fd07ea297c10487af0e3e417c539420983fa0a3426b87ab0746080453b87b9130229bc05a83f514be28f419d837b1a66244c3f583e50586) (q (ReplayFast.packedGroup 6 0x29a45418469001a00b427480f1110a233462d4159801a15fc0ac84a509a63ddc2018e57123a19a20acc57f0ea60ab414082d70092119423384370805021e0058a830e3e1b8c35d8a5902b215940434159801629645418469001a00b453486f50a2a3e0c3e280f0823f1b8c38f87b90e9d03c6005800d005a29a428a86f50b2d021e005871f0dc61aec4ba8a83010e00d407883f5023705543a940f18e3e1b8c35d87b501e2230c0e683c913a2004c080c48909b6473c2a640f180161c7c3da8b1115420dfc51982e7074600340168a590efe247c48c88ab10e20d7412380e718be2a32073c6e309fd021e005871f001a00b452c8a8301ee24543dc8aa1010e1ed43ba828d148e0dfc3bf850f123e22ac29285d50dc63c1c35d4087801624543dc8aa106061e5c4b785c707ea1cfc14b8a1d071a1dfc458833716ea247c0dc81b510fe233442f84ef0c3a13ac19682f702d221e41c083bf059101b63e08086806f002c3b48019801600dc73383c500320c8c15a81e119f2345418e80e701e205d410e83490cd20234204806d071a0402078c00b006e399c1e28019064633e415a826d00d601bc0f08d15048e2f4418e80e7001a1d1c88f8159002608cc33480ab02ce107427184d908ca153c6164037878a0064191803703c60ad41b582da806f00dc08f86fe806f047c1e2837706f2006418e83250646039c01b8bb5069208b43a380ab0cd2004c27284e30812153400587970c1e41fc615800b200d00de08f83c506ee04c41bc80190646058407887471bb61dd42e383c500320c7419280e70f2e183c01b811a81e30f140068091012603c410e4161878a0ddc191800d0e8e03c4875800b078a0c8c6ed8f9716761dd208fc3c506ee05c41bc80190646039c00686f3023e05840d3821d07ea00740ef80f10cd202442a6854708a210ea0d3c0e70032047c0b886f302ea0f14191809317e60af415787ed0ea619a425681a70a0e113c2a441a7895a116c283416182ea0f141918161043a0af413e877482c3002c0ba83c506ee0c8c006801d03be03c404881a7088219a42048af50201047e00581710de605d41bc83c5063a0c8c5da8349045a19a4204806d130a04063cb860f18d61dfa036c3f50a8e1dd42a684510e4a2d1200cc3c5001a00640b0836e803300641e2800d0202024c15c82ad0eea01b41b8811f17ce09f407d8543046e124c20384190cca1bea08fc00b001a0f1400c81010572324415a806d06e20de460083250eea091c07387d10bf2047c1a484c120fe30aa08fc00b064a130401bcb77006d01b600683c50032040415c8775055a0ad404990e709ce01b4249811f04fa150c07b84070cce10643328507009a1d4c11f8c02823f00640068131078a040415a8c01064a0ae43ba85c701ce00b43cb81750bf24134307811b006e242444285988237002c006802d152a2a6c1c684a91a11040616d826d00d6139a00cc3c5001a0404131801882033fe40784019823623cc3ba825d001a0f141148c01020203cc08b811f0032004a080c247023605d4479877501ce002c7f9873102ce04042718c2d0a9e151208dc00b01ce046c3ba82ff035603f459c80128357039c08d8775030a00341e2822918020c940e580d903561db4484890716f2217411c81c714c908e606c800d005a253453f81c781b200343bf8c9d06f2071c5e887250346004a0d5c00b001a00b44b78a9514d21bd454185151a9a22cc45a888500d216642cb86d30d4e221c66f80b7036506160058aa68237002c00683c50452300406c802d0b8e06ac1fa80130202046c08f818514d22f1448f88b51a9a350c5574185955230b2073c00b078a00340168aa101ce090c3ba818501e2098c0f188f307ea0c8c542907714d603644a68c6717ed06161e28185064608e416d82b506ed08e60058185154208e45da8d4a84730f140c2824319221dd4073801311e6135c11c836f02e202ac37982b68473090c3ba88f301ce004c26b83c5030a324468a82b6830b0f1400682390016036412187750b8e2a841e2800d0126061415a8c01064a0a140058aa1001a00b42fc80f7150a281c0678004850b36dc535424381ce0f14121828505622ebc16d42b1801a139c035817119b2399a142c00b15420f141918ddb0e4a4192121c0e7078a003412180f186de03c41bb424381ce0ae4009872505090066121817f12da00645e842858016419a073c3c5001a024404780e70356068c07980fd0eea1d6c1148c011fe6002c158835481cf0f1419180e70eea0a140d3897c81cf002c1e283231542039c0a482171a95039e048801d01ce47841e2831d0646023c398821d0e860d2411682b10cd210046a240738d7a01cc35d42b780160c74191821d045e1d4c3e840ab80161ebc05587b4835b463c64340c1835a06a42d6918b01810ac60058aa1140e00341588a8510da16fa158c00b15420c0c3e0902f0a0a0adc1588cc30e4a004a15bc7c1079a17fc3d842b1817228d209ac00b12de291c54a8139026a06ca153c2990f062fdc0058a83140a2a8419c8fc68533292461681cc850f0b9c7404283801a00b213fc6ad08e21aaa0f0c1e10505029605282528487139426c863c84730b6c273806b02e231320bfc17f074108a60f1816119f1088e729867a84130b8409b882b245508060da83b507cd07ee23484090971) (ReplayFast.packedGroup 6 0x1f043cc443382fe059c36380ee883f05fc364816685d729ac52b815a816b1ee40fe80b507e903c644282e911f60bac0d980f081af145448480d70da201a220ec50f08f1106e1708f5888230ccc009440783860e3c31e440380062c8218bc5c9062d03c63af80f085ff0bfc27d44018e421f5a039c9d100e50ffe0358c4487fb163c30a43fb8b1e170a016c5ab00590fa62d2802c87c316a401640d381a600b21ecc48700590f562db802c829b0534016415382a600b21e6c48100590f2e2da802c8793181401643c78bea00b21dfc5f100590e762f7802c871f16cc01643818b6200b21b5c5af00590d9e245802c86bf1804016435588fa00b21a7c48d00590d36242802c800300940004029805217a21a5c50f0d310d1e88b817e8037006c0c240678a1e019a1a1c0250895026e04d845c83db009c0f6433f8052162a144c58505110c1e01483fa811f023c183433da37a056a199c5770d950cc65ae8180864f1ee44c0427784ee059a190cab503210c668f8815a861745c40e64305a07205fa17fc33b00c90bf60cf8fca85833e742d082c085cf169c01642db8b5a00b216bcb210006086416042c98676056a160c0f706920c7a15dc0f70d510ade1bd90b68017002c702412580160492158c00b0de90a9e005872c80eb002c03a405180160142142c00b0b8909a60058e1e84cf002c1af426380161ada045c00b01150236005808c847b002c11e425b8016175212bc00b0dd1090e00591848477002c8fc4239801636ba11bc00b223908ce0059044845b002c55642298016418a10ec00b205907860058d8483bf002c81941c9801641fa0e3c00b047506b6005908c8357002c1aa41a980161f2a0d3c00b143906460058a828303002c4b7417f80162a520b9c00b1465059e0058a9a82c3002c3e6415b80162a820acc00b14b1047e0058a6881ff002c50240ef80162a32073c00b15550306005800d0e6e2a0c5508065023e039c2a7808d0182291c1af8dff07560dfc5c184cf0e3a171c30c85d9123e2464492832d1b2631cc43887eb10a201d48fc83e91eb60d72060c00b023e039c006808d0a9e2a8403280c100162a0c016835707f903060058aa1001a01941c6877f12322d2c0778d930182447407f40ef8b8e1f9425188a30f3e099c06983a306ed039e005811f15062a84006806501ce171c2e6802d01de1c14478835f083e05061d18fb681df002c0068a831542047c07380650b9a00b42e38141123e2464455885f10e203041af800b1542291c1bf800d00ca0eac54185cd005a171c03c90630f860cfc0988a05208a16b45af809f01f62e3c8a140c182b603bc0ac80c10d2205fc1b8415b93a2332c1348295029a0dd428e8fbe818303bc0ac869102fe03020acc14d035a034a060cb7f0a462d7c06080128283002c5e28aa081cf002c00680650d461cdc6ff8c1d178209043cf8e2314660e8c39c808102360d8c42780e700b6095c1c6800b12de1dfc458891f1232248c0dd88ab11a2281424f8f9d0a4a2874405843881cf002c5e08a330f3e0e8c711824101ce25bc0b4838f0efe22c449181bb11a2281430e8f9d131a130a08fc00b15062a840068065154e29a437a838d0225046e1208e230659044e286877f1162247c48c81bb036a22ac45a8b4b0282149c29c8e071782388c21f40f18b2e166c0c88f5481cf0e440dc88b080ef353428a80b31b4e20b441c85988037002c0468b8f22310036006801b00db002c3b440358cfe27fa006c6e50f72003438f8b11006a1f82006c11300161c7c00d806d0f822b6c07881750f3200340168a69151a145432380e70caa01da089c71f003603c43e087990d660b4c57289368203171c3d640f180161c7c3e08adb00da006c006802d01e2227c0738505020228cc03a8a69148e2a3428a8647110e01dc4338bfd01f22812080c71f003601b43e080f1113e1ad407385050cfe1d3c3ab8a8f148228b436282c306661b8207cc0490b0a39ea078c71f0f8217f43d640e7926e02ea061c90905be161c2ac88868177002c4658a588037006c3e0871f0176230c5f040bb80361f0457740878186049a00dc71f0dc61aec234800d005a1e5c39b808700362aa405d81130c1e039c3da85c70b2e252c45f40e7801a1e5c3078aa9005a0f1419d8b5d0eda242444285eb10da165a05dc0bb010e006c07382470dc61c7c3b380070f6a0e8c461894920f619a453584090676215205dc01b0e3e1b8c35d80e7001a137413e8403129219a200dc71f0dc61aec0738035003605644ba811b0e3e1b8c07386bb02b20fd43da80bb002606a48a140bb8e3e1ed437180e70d7602ec26d905701ee153205dcb0713a2099c00983f50201006e371871f006a1ee435d80e7001a006c3da88c301e20f141e4836d06ce004c0e4848909b611fc2a685bd02e602ec0c040f18e3e006c3da83a30dc600d43dc800b011a0a9a00dc6e30e3e00d43dc86bb01ce003430683f50c160724133815504b61d4c2de84a5091e01c41ce801b02b60602043c71f0dc6021c078803500161ee45508a05001a00b40468eb881e3002c0438a0515061c7c37186bb08d200340168a690a2a03c46a88c24810f002c4b7871f0dc61aec23480e70cb200343518737010e05645538161023e2a8407888bf107222ac49180f91fe90586005871f0dc6039c35d808702b2))))) (q (q (q (ReplayFast.packedGroup 6 0x309a09dc97900c902c60e6837b046605cc1d28075004605fc3bc81e907021d9c7d382690d9a1b3c09d80b103d609445a186268277073417d841b10b61434438811f04520e7409d40b1839a0dec1d2818101a20d0c0b48bbf0a22207c43a8287016208a20f4c779039a0dec0b9817f0a1e193c153885b0c4e197c7d3413b82620f8204fcdc307c101ee0f9884106d1008e01180ef1f4a01ec04f8065050605fc32780cb871a107204fc79700f6008c077819102fe0604362800b03d204ec0e9876702b6058420f86d30da2027c14b82d30eb21d4412684e9057e0de4399827b0efe175c11b8923026a0aec468808d0c49027e0c88797001605fc0e980ef0ece056c04f81610ae60b54136824f06f209ec1d182371f3a03fc04680ca813f1e5c1c6928304f603fc04f8236849f0e3460f827a849b15cc3a882bf046b0ae41b741ad85aa08d209dc1cd004603bc03d813b02fe193c00581910ece056c0d691c7070a248428985110e6609ec47485d90bae0ee4189805111363a8a09dc13b02fd07a60bf807b0046069c7d3838d0da61b443bf833715f6247c78b81e9177e0d0a0e9c11f0562442a0b5c0d1072a3c5a052c2a30149032e0dd8181071a0ce44588ebb1e2e17642eb83b3019614f203dc07b01fe008c0c892831f4d025e265897880f705ac03d8097032215940ac8185171e069c0e9815b016a1a240b3407b804605ac032800b1f4e0e3416f873302e6171c03d416b80463e9c0b580650ebe06440bf81810da60b8c1728bc5123e246449188ab169623445eb824112f236ec1d9840a8403002c133416b83a605aa0fac68f02b1074e3bc875f0eba471c0c7c2df039a00dc0b9416b80463e9a091c7b903fa048c648414385c20732057c00b04c5025e16f8172807f21dc5db40298ebe173447f879a804700fc3af809702fe02bc03286cf0d9a19240c8818100460b7c171817312f224b449589331156217c46d88e50fd600a417982f101a20d0c10083e507ce0b640b484e1109e2cac358846f07ee04d41de8ba8821f2e3c1cf40298cb2064461285270a5603fc0c2825b0cc200a45c78337034d03761208b9906c501ee2a78d930309008e032817f046e008c1d1875f0322060417182e500f6063c0c2407b876a0ecc03d8135065a0bdc0b4882517ae03441c58b4f1156201446681430b9a377a03dc7170bae1e6c496892b115623945eb82d902d2213c1be825308de2c6a011c75f032203fc04682e5076a0ecc45480230b9a175c03d81428047033c19c81bb076a0ecc4548c250a16175c4578023071605aa01fc17f015e019436786cd0322060401f85130a1a047c06e83a3046e0ec41d983b5031e03fc04681bb056e0ce406788171256043c39c87ef01d9063e7ce839e81bb03740b9817f015e01944bc892d1156217c1cf803f0a1a047c0c781b9971e06fa0c7c17f0d9e1b340c080ff011a093a06ec03f015e0194005809702fe1b3c3668191060603742eb87a3125a24ac63988e5031e08cc186418f80ca06442eb85110a26002c0bf8181041e10841eb816910960a8458d84bd03722f2a06ec50d023e1444289864902761b3c0c88181031e17643d1892b11ca037410783d703e903760c885d90f4624b446d8c73062a2ea434080d901ba10940ac80ff0afe15220c7c13b030212bc5ac850d0a221b343248ba90d02197c218888f1126225c21c831308ea093458d880d11d900fe0578065012e05fc3678649105624b44bc8065032205fc0058d710bae17642e98649110e236441588e702760ec41d98363068a2124448803f04a6074c0048ba90d0210c201fc363112e192458d8c3900120fdc01f8ba8827706442e6850f1ae102b6287882b117e24b42cb8d750d4a02b409d818f0f450ade5a78bbd049f033c19c8dab190600840b48661084214a204bc0af05c2025c0c880650bae17640bf8649001632941d5837b125a24ac4158bbf10e6144c1ae824f04a2014213ec3c906be004a099c173076e0d5c15b89a8812f05fc05782e100ca002c04b81730c922564496885f076e3d2449986cf0d9a0604099842102d2197c1c141338c9209440f5820f1019025e0bf86490d9e02bc36682e1030205fc0c88065001609f41ab90a100f235a41d5837b1b3624b449589310a2614441b286dd047221cc46880ff171e0d740ac824f04a2159404b83d7026509f6287882b1e9222fc1dc83bb0dbe165a0edc0751e9506fe3408158826b06e40da853c82030de41b040af8cb2095c21987b903221b140578185011a15940ac81010f5a1ebc7d983f482031ee4567872707ea06fa057c2830cb2143c0bf825708661ee43248101015e047c05a80e100ea197493841018f7204040c882830a1e1ee436786cd0c9206043628135023e02d40ed87af12fe07341e7843d1fae23346c541358f721b1429787ad12fe09f400984d70e9d02be0c885510cb205fc21986cf0d9a192429782b10e4e1c9400980af02690e7e34181a6815f0a0c28a817f03022d3c4428887087a315c2928d75039a02bc2f9813103960e7a09ac65908661c9c392801303220a0c2a8851502fe1b3c324852f0562060445988cd00ee197462e9271114e21dc2cb8d75026204d41cf81cb1bbe06ca09ac1cd05da04d221ec885087a11cc2cb4387885a103c1c3443d910a221c6ba82ed0a35031e063833e8877) (q (ReplayFast.packedGroup 6 0x4c42398b1b11d635d2049c64f0a1e09c40c0892d125622ac44280930b2e0a0423981b30eaa0d0c1a584e30a56153c204845d04b5019e28783ab0f4624ac4428067087902660bf864f00de0194005802301060e042dd82710f8e00fc36285c722260a04145876701de1b34049892b0f460e8c1d5836f0399024e2878181110a10f46ba81cd02620dd2041c023007e1b14041862b0071020e011817f002a00fc03780650016026431a863902520564327815b0da21b4c25d80930302025c45588b511b6071c287882b03d2047c0f58083080603fa0f5c1d51a062ea20f4c5dd2229071e0c0817f007e12ec037806502b61b4c36880971156002c011861702b601940c0838d04c609ec1d983b50ab60cb42a98e270e0504a60bf864f00de0194005815b0da21b4c011803f09fa12ec00a86170302099c04b88ab02520e34131827b07460ed428481c70766156c3ed8e7301fd071e25d809303021b140d382c51b02156c19687530a1a1c0c27180d10d3a1172094c4bb0a1e20ac0ad806521e60e345e282e505c6098c13d89210bc60ecc47480a500a211cc358409982b6019427e80930d8a099c04c811f1a4a04a40a0c38d031104a60d282c70282360204cc0650976185c0d181590252026407f80538a5e056c032838d0672098c13d80530766156a0d1c091097e03dc0424129830212ec0ad8737088604a449585eb0126100c0454129888606040ad86d30da2025c03e897907660cb4381812902932c840454129915603560688ed4812f247c4968096815f143c32788ab11b620ac041852503aa11245d4406f804600fc27e86c501a900fe011803f0c5218ac2e386c500de0e742fc80030a1e02bc2dd82d10eb102be3628fd700ca05fc0ad800b19da099c495837305721d3a037c023007e18a431585c7002a01bc1418381034a02bc032406f823e1b1403581eb07f901ae0bf864f0a1a171c00a802303021b14193803711e6056c0e687270da61b44044843d02b222cc2a98c1a807f0054011803f03de0192031c06f00d60fea01fc06302521d9c0ad811f002a008c0bf803f034a2f1400a817f02b600fc05785e50bce1e5c48f88ab040214340c086c5048639bc0a98013052e096419681210e060a3c06881c6815f056c3cb8dff039a090c7378153002609640908379015d00fe28681810bba37fc0e68243007e0de41c88703029224ac4428efb0b310526711829c807f17740c4877f007e2462094c063023e143400a802302fe095c0778269064e0e042dd80650bba02b40a1817f0d9e1b3400a818104860e5c737836f0262097412c82e505c635d400988bf0292068c455885f07de0c741a1832517da12aa056c82b117e16642cb81310d4a3d241d183ab1cde0732031c01500461b140318257064e1f1c056826b136208ea056cb210f8e03bc04281be80c71d9c00a802302fe1b140ad81e9034a02b400982970252019400582670486081407b80ff00c60ae4156824d0a8a109410686370ea1093631a823b8c661d3a031c18100c610942a2854f1d71083614b81810d8a018c15c89cc80c743cc327850f0da21b4c1068ba9036e018c3cd41b78da617842f18081065a213c38182a10722344406681b71242248c40388e90b2a1ac2106c50f11b218c42f08372840b0c8c15e82af0a8e18d43198754815b008c00a80fd015a07be3e08254815b056c0bf80650016099c121832304060e343bf891f11b602b20f4c06f00d60fec59080ff03d209ac31a8633050607ae4d8874e83d30a0c032815b0026002c133824304b20dbc1bc828f0efe247c06783391156217c17d875f038f312c2954129851a04a20d2c36b071e01c2078c46509c639ea01cc4fd007102b65b48ba880f7054c1e383e0809f13f41df8640802b05fc00a828300f605cc01186c5046e08cc16f804f04ae03bc134843307021b1c36686cf0f8e1e541bc8fab0a0602b46d5885b15aa20a4187850d01b2047c1ce854707c21904142819a815b0b7c30b818102d205dc418885301e21084415888710522204433885b061a02b418740f185be0a0c03281eb0c4e216c5de8ad5105221fc18682050a1a083408f82cf073a10a41f1404f82e608cc00a828302fe019432c8fa505be060436986d1071a3c5402784b110be2efc21380d10ae9005607880151f4a10ca00ac07b01e2056c287817f02e6008c30b81810e6e1d9c0ba80ef04d2019411b82330d9a1b3c16f88871052219c43f885b13c62b8c6d581771062214c00a8379015b27bc8e5823a802b05d411b81730a1e0b7c443886715c601943b387c706ae1b143ca85bb034a005448286090ea100560c0817301de08cc28782df110e219c414885b105a20e400a81a70d9a1b3c6d58169101e207c4f18203114e08f40ac825b038e149429581050aa6032405685e301d5005636686cf05be36ac0b4881f0a1e07bc102801516f607a20d2c28105a2069211dcafd07c60a6c16741f3810605620f4c1b31e0503c60f48065001607a4287807b06ae05fc03286d302e6060411b827b0f3a0e444958703103e03c20f4c41f00f605d40114171880a36fa09dc39d07d20f840b884951776450a058c433083e3e9203dc23302e607341d2817f0162095c0ad8de5125604ec141850f1bca219c369865906f605cc1d281811be208ec327820f2356106c42d80d100f6) (ReplayFast.packedGroup 6 0x1f9c109854d0af631b201cc767161e092c11986e50f8e072c01c811d161e24245de8233197e2cfc3038907169621cc5cc879f0b8e027c59a8a270a1e030a04fc6e50f8e0e043ca809f000d00e601c811c84a71b943e38381005a468a01ccb0f04961b943e382330396241c42e8b4b00720e8c68b85bb0f2a3eac016825301121c141d8835a84a70ec451281e9144d072e3b686b30a9e07241958505009203c43a74039961e092c37287c70f3e1e742e38705052a00e459a80890395092e3b39191161e24dc28287c70466092c483825316960e0412a90a10b8e094212ac2330496094c49b82350d65094e1198907169644442ee85e112ae289c28783b1018508d658785050f8e0e041268c7d04a20efc00982d30a021d5c7d5823484a318ec320917d07c1093e3e3854f0392070462986450f223462126c38100f5092e77b85a284631e541bc8fab07ca140c118423f80921e2211dcf9d0782100a113c339066e03fc16b81a684270e742a240a187d602841f340df823e14340e480de81b7047c2ee892d116a217c45581c901fe00c41a580cf1bda036c646833e83ab07541094225866a3bda106c3bf0025081e50782d7144908162878d5880730e0401c834d069e3eac03880b9029a1f7a100c39d0071037e06f80fe83eb219c33f82cc826f04dc1d441f3874e304a0f7c00d01cd04d609a862483db19fc85441eb8c8e2312016c34d005a0336066815311e1079610c823e83b72ba41fe84e50111072e1978a62838f0f0c0d741978bf2065a0dbca87075628fa0d5c1ab21da29fa0d5c5cd2141068e15a8d14832f15842a3410d875a04320a3c17303b607320a0c1170f8e02ec4ac81298b8e45e2033c3ab0f46019c495824b11ca3b8a08bc0ad0b761be43e38505058e069c3b3868301dd03a61b383e8819b05340588ccb01a502c61a786ba815f127472383d6813315ec04c406f86ce0ffc037409b8d760a541a680708133000c0a340978092276203fc04909f2161468f8d431a1501be0d28367077e0fa2035c34d07d1014e0a6802c809728d401b8a48802b0054058403f9f560dc201cc38107d1005600a80230d8a01bc01c804b007e1f0404c403f80ca002c3628023002a01bc3b3803902fe012c59080ff0c2e01ac029817f002a00fc03786c500461d9c0ad803900962c8407f8065001601ac03f885f09760fa465b866903ce133203fc6d10da6193c0c088e7123e24b404b8d11194a1e743cd84bb00fe131c38181cd032e1ac442382470542094c0908ba903b20de446c8bbd101101ae0328b2101fe056c36886d3030201ac04d892d1ca6025a04dc50f164203fc32781811156236c415809b04d615140f58013086e07ca04dc1810a9e15dc057815880d7056c03290f30da21b4c3278181052e01ac2f185e1036e025c318832d175222ac3818425019a15142a78ed480d7056c1c6826280971d9c0ad817f0b8e17e4001839d00ca002c676892b0a1e099c1e08373055a0ae40bc4039809600e4032404b8136047c01182830f8201aa01cc11f0d8a008c00a806f0ece056c04d85c702fe19640c0879719da24b449588b516f24454688815906d21414074804b0c5a02243ac80390e9903a644e87370d41012e08f8ced125a22d488a81590a0a0c0c0c0804b084a38a42ab80e880970884676892d116a44540ac892b16f2344442f850d1ae21b44369830303021194025810501d210b41c6833705c60d0c17281ed060103a6676892b16f23444381880f125a22d42868d710a7e068c05983b501d1026e0bf8023002a00fc0378767022e1f04032800b0252069c0fa815b00ca069c0a0811f0da21b4c32781810a0a071c212842d085e026c04b8419047206ac4bc892b16f234441b4813d85c604f20d5c1cd00ca056c36886d303020ecc1da84cb065a24643818b4b035625940e580b8838f06040ad86d30da2047c03281e51752081c0e381a283cb237446d892f1ca2025a0e3c065076a0ecc0ad86d30c9e06040d58703065a0e342f28732835701941da815b072234440c482631242179447483e9014a455a0d1c979125a24cc46d87eb175208941138f2e8283047c327818106fe0eac652892d125624cc46d8b790fd608e468882ef05da1c0c1be842d1752089411383e4825301940ad812921e60732094c11f071a06241f0815307d204a405c83d9048634fa094c21703ee07941b68358822f1b140118015007e01bc3b3815b022e0734094809900c904a600590f2822f047c3b3815b006e0194005811702b204a42ee86f712c904a61f0814d07d20564253868f0cd2069c0fc81f700e20f3405c411780ca002c28280890c8218ec3ac89b10b0a0acc0cd801309be050417340b981a60f8204cc7b101721c941464093964209ac7e5863e80df00fc01186c504ae03bc3e3879500de00e427e80910f8e190431d8fcb0b0a06fa037c0ef0d8a008c12b87c700de00541938735011206fa037c02304ae03bc36287c700dd020e3e38bef0f8e14147eb82d3055e14143e38323063606ac08b892880df1a0c34081a702b20b4c5f7403f8046005401f808302fe02640378065070216ec2dc800b0126177408f87c7034602b60ac87790d023e9a049c64f0a1e09c43e3877909fa12ec0c086c5015a019c0e687671f563e9c36682e505c6024c3d183a307660ed41b88051014a))) (q (ReplayFast.packedGroup 6 0x241c5a5867f19da2a22026c241110e130c0598623037610fa023c04d007217642eb833b0ace36e448389111696206c035867f24661e7465483a3068a1fc43598b4d0d1a3e7402389ff0cf239c2035cdb9120e2d2c33f8a89186e28b2033c3b118a1013601c85d30b4500e60088ac2806b0f2c0354031a3922f5a00ec2370f39004658787c70072007403280310dca1d9c077864700220734170837b009a00d428787450ec2069c43182d7101203fa01ac381006a08041ce87950aee1f9c1f090410a9901360e6837b05c20eac32386e50f8e047c11c850d10ea24b46b9835d1166091c03a8141013d0046587801d00ca00c437280390f8e451c03387951f56140c008811f009a154c127813902b100463e387951f56140c0018b21002219047e582fd11a6067418e822f0eb1019e58780310dca04ea026c6e504a61d9c07787c70f2a0de47d585030176022438288f1030601342c2809c809b143c32380ff1b4203fc0678339023e17740c082e505c6036c3d183b3088a2d92018c01d00ca00e458787c7022e00c42a7800b012a01340e680670b8e177431d811f0a0a0522026c01d00722c3c3bc8fa7009a2c3c01c801d00ca0254018854f022e1f1c08f81c90aa60564282863b0c8a093c0e181da812b030c04a81cc806300740328b0f022e00e43e38031039a002c06180670b8e177408f91790159019e0bf864f002a060403340c382fe193c0058117002a0b841bd80c304020e742348b210d5603fc5b088e681870b8432783ab023e08e4286887511ce3d2483086ab0b8e04c423482e6806300740328b0f00721de47d3800b012a00c4026c04d037d00c6287876704d21de47d3817f022e00543e3811f0d02056428280310f2a3eac061892b12c9030e472809303f61aaa018c11f0bba1d9c13487791f4e2ba43c7815d018622cc49580310f4603641d1832306de078c0d140c3802a047c34081590bba143c0bf818111ca042472f80930d063b8c23d82e50812103c19f81a7048e09241ed812106de0d8c14483a3167a037a04ac7791f4e030c0df409391aa2d3c44382f50cc5007600e804f8ece047201ac381073a024c3ca401d961e00e400e80fd0ade1d9c37287c7009e1acc19d81cb05ae00d2027cb0f0072007407e854f009e02543b386a31212241c5de8873169601f46548e5306c621240948c78812b1d9c37287c707021e5404a833b03960e7404940959212241c4398b4b0129013e587801d0dca013c09dc5bb0f2209840d0404f8dca451c2a787c7009d04e6478808881fb2c3c01c801d01fa1a8c5fb8909120e2ef44398b4b012a01f46548e5306c62124003812987560406170837b1c96305a04ac6e50f8e001c1d589b5194a171c3828df3012903f619d82530ece2fdc37291470f8e08c41d18d170b761e547d586b30a06125c1bc8bf7120e2d2c654807d1ca60d8c44b832d12122d3c59989130fd6217444286a301aa05a433f80fd0f16298a07ec00305ae19044ff81b1019e30fc5b9409587020f843ca81310201013e3ca8fab0732140c73486450c76070400188f101120caa00ec767003901065de899d110d00768c887670082007401c8b0f0d6624dc02785550ade19fc53189ff01072f8c201404f8a1e359c5fb89091ae631e2020c039161e010449b804d8aee09ac3e385050666004c1e0804d0c8a020c574878f19c901362dd8791234d010600e813917ee241c5a5867f14c648cc4b2401d80722c3c3e38381012a0e7410083e122f22c843f3804d03361534027864101fa004c2818491003a010409d879503fe1d2c0f286b280830e043e380412345025604a812917ee04e62aa85a282530e04484890710e62d2c85085c707c2001c09883ab20c102561c08b0f00721f1c020824d0f2a3eac00883790129030e1c087c700821e547d58503049a09441df80830025025628180c30676140c0e5890712262d2c42e87eb0129030e5f782510e9e0b4c1df8734812b02541d180c30b8e33b41a340c387c20fa41aa8d3e812b1e7c04a83e6808309341c08ae90f1e0534291820d07c100e6587803900ca08dc020876702e60b7c11986e50d461f1c0778647025207341bd80c30a1e2ac4415876115260a1c5c08209106e21d44968863042208a41ae8075196204e40758e39109a2052061c1cd02e60b7c37280c3047221d41ae809f048e05061e38578825303bc32382df0dca1f1c12991470a1e20ac3b08887125a21bc459830f01b201d408f8003177606fa03ac5dd03d21e8c0ac8705011101063b3803902fe05cc0328b0f04d2002c02081cd00ea04a408f80c3021224ac0a04129839a045c0b987c70a1a1ae40a380bb01fe171c2828352808300e40328b0f022e05cc11b87c705be010408f80c30a1e02ec0948f48808300e40b9806501de1a0c0d382df046e143405d8f490bba08d201cc76723222c3c01c80c3049608cc37287c70082181c65f825704aa28b4323869a84af08cc43e89071e6e31e48cf82c317de1fca12acb4b15aa2004278404198a21b948a38003018608cc1d882310eda143c2a782df0082151c44380d9061e31cc496866b0f3908c637287c7120e244c5a587eb0f3a1c1414a85bb0461092e3b39191161e1d9c01c80c318a2359c119824b0eda153c28782df110e0102125c9090a1e45da061c7c707020e7410083e122f2) (q (ReplayFast.packedGroup 6 0xb84172919d070e058a002c01103de0044141850f003e001404a82df1ace221c4848034800b00441418797003e00b4287852f06761db44848d67110e001400e8cbe805b183c19d876d1212359c443867f017d001619d833115c21db448888d1120e2b544848b4f0a1e00b453e8a89145a2a2c0028e7f0932363c17484b308d60f5c1ed834510220774062402d8eda24242878887177a2d3c326864b163208140c383430009007e008802d003d00ae170850f030208e4414887511ce229c09b80d504fd007e00881ef0022007c07787bb0086153c34081590d06069c0cb854f039219f40b3802b0a0a2f72021c0110506007c0bf8269002a05cc16f82330a1e03bc0c08109105220b44138867114e216c41c88e91e620354102847b007205a40bb8459065a04340c680e3032a0c342ce820f036500e60f883890c4d007e008801f005b0c9c073402b9d6e004200fc01103de00443dd802b0bf23eec56d801f005a062c1e78f1d033e2dac49b402d802200ac00e80e68057359c00887bb0f2e183c0738175197e221c0fa86b3126e01242c28505198603c45ee843b01220f3a00ec7b901c100463bc8011161e00b401c801d032201942e6850f115203fc01581850aca05645c781a70d063e9a015c7791f4e143c032819103021cdc340802b039a36541708d5c805717341ab8043125624c4028802a80870d5c28785cd00fa388c3cf802b10fe23346dd861f0c3a046c1ef84c300b60814453804307ba05ba015cb4f1bf600aa00ec039002200743b3804f80361aca00ec01d009d00ae5a7850f0a4a103c72f869f0055007600e8011005a1d9c19d876d0d462b0c01fc5cd0a1e2424483891100be2d3c4428b4b11a2005c29285971c46394c1f987b680731d9c01680110072064403280ef02e6173428781ea807304741198039007e02545e0892d174e00d201fc76d120e2d2c33f911a8073173453e8a2b0a1e0b7c6a980358e262b0a016c767005900c638989130fd6175c2ec84af00d500b600e8b0f002200e40c8806501de00b402981cd07560b841b280ff006a00c419b81a70f3e191c49681b9047100c602981cd06f60b8403283ab0d461e7c323892d125624cc02088ab10be20ac43987eb006209e417c85130a9500d601c801103220194587801d005a014c0e683ab06ca03fc07785c700ea0ac2016c03901de019400e86a3046e05cc11982df006a00b40e6837b0f3e04cc496892b1266217c43987eb0c8e189c6d5827907a60e6c6d9402d961e0074372802d003a2c3c37280cd012600fc8118b9a806b00e40b982df046608dc0778065002206440c0801d161e1cdc2e385d70bb200d43238093039a04941bd806710ea2204496835d07ca3294152827308be09ba049c6e5019a3eac0a8809c806b171c01a406798e620ac257853080730474587801d00ce014c0f68b0f003a019c02986a30072159c5fb8909120e2ef44398b4b18f21bbc04980dc80a71b940668053005b0f2c016405391763eac1b8837507860984009807106ce0f54029409d806a0f841ea8070812b159c51540678022262408e801d0d460044033860706762b0c3b68907169624244398bbd09e209045cc871d06c631e4049c849020101ae2eb85d905ee020440a8859014206ec0ee879280cf0074587833b0eda241c5a580670dca1e743cf87050b8e02c44e880b907aa026a028c8d10931011e442850f0b2e00ac239813d104500be2e68b6f044601f4410802b119a242430f83dd0ed900ae2878b4f00d500a62b38a7e80431db44838b4b186d00763b38011008e064413480ef003a008404681850aca0564008810f0022064428780650b9a23140b940218022011c0c8801d00ca03bc58780230e6e143c2e6817f0302002c5638d710d0200a4496892b12620d2c05b88ab11ca23446ac852508f63b8c24c861d081e05b40ec824900a10076023806502fe03bc1348011004606440c0800b004215a42a8802b046e05cc00e8095125a24ac49985110a26147c46b8c7311ca1fac3318ee3039e09d421c83d71022212c1198ae31be203ac36b82a0805706442b28159030a043c0464021808e019400580ef02fe00440c8802b0ebe1444286851303a600bc181802101fe1a0c0dc81a6804306040dd8339019e024c0108ced02f624b4455881910be1a0c08a844d0ae100862eb85d90041024e1d9868312f224b434082dc8043033c19c82f700a2205401080ed137100be289850d0ebe0194008819103022c3c39b823702e60074341892d126631cc3f5802f020a08cc5718df11e62083c21c881110a603ac0da80a0805f05cc3af818101fe0a4c0dd8c7f1e620284107843910a500ae0238065001603bc134817f0022008c0c8802b0a5e0254181802f01fe01d41af82c1073d01d66c9857f037d00be0c0809d005e33b4496892b1156206442f80930d0601d204ec0cf110e20a440b88a710b61a0c2948075882615c2017c5d90bae171c19c81bb05c600bc1d989790206220c4968469071622ac03a83e8805f0b8c172834500a2204c20780ed0126205c017409580ca05cc6b2801c80eb0f541e585250a4e01c413880c6805706440c0811f0562074c0518ef5171202cc496892b115622d44728d591c523b8c355842d03b200aa023c047232101ae4428527065235d2023c011008e38845614047808e) (ReplayFast.packedGroup 6 0x99420381ad00e1007e0618041017e028c0788017073a00e42828577003e1fa4346809300ce1c24203804901be027c13282df00e2029c63f401f8aee0e7448389111696206c61b809f0e121a3401680930086004403380d90ade007c0d2821905a601140194041802e0e74061808f17ca1a2c3b68a5501160e343278b212206289449582df0081023e01c8017000e030c29786170a0a2f943b687e90d1a0e340478043140227c41c781a50e2209ec39986f305aa07e41d183b107660ed42ad87530cd227cc25d89b11bb61cd415c841906462c9407d408f871a15dc282839d0e12101c00e871104f60ec40478a0a803b0074517408f9a46012404b8437086a099465b807105b607e40a980d3011e004a061c0170072001c04d80c300da3bdc4848b4f01e2005c01c806f017202d406340c381860cac75840c38186040e5f281019dee17b207cc8bb00260f1c0e080f3038d030e03780b503923ac205ac50501f1026e371806f008e0e741f082db071e06941a7809b04c223c47fc8b16800f005c01c800700ee01945258de510ce24243458a5d0a0a311c77b868d0b0a29b4510839d0e1201242038a3704ca01c466780a783f20b541018c08800f005c30b8007014300fc0e64079898e156a01fc09d1bca24ac43f838505c205ac93f83ab194a04641f38b990e3a176a003c007007e0132030c76d1212015e6f28030809b03c4010c32b004100fe00380170e6e141401f806d173e02dc77b837b014e24244da8107194900fe1c680390062379443f890912561db42a781c9075626d465283e50b8e1c1416184071f9d00c65ed8a3a800f1cdc00b803f00620e341ce8007009a37944848060809b0c2c07140078a5e185c0038de512121db404582d7009900fe02b8221017100c600b839d007e00c403c403f807e0e3400b852f0c2e001c0268577073a020c02182130a8e0dac1c78171092a0b6a01fc017073a2f9401f80799efe0186031868d14162c843f489f0807f00e41c680170a5e185c003803f009b181c6f2892b10fe1bbc08c8620807f14143718fc3002100c64848de51efd00be3468de880431db44848de5242d005e00b8079004202740328191039a0e340608bc502fe005400589210c9e453c40e873311d20e8c2e38ee30d56091c234836f016a0fa2010c0171b46005c5d180fc802f005c04e806503220e340609283002a002c07f914f0e660e8c11b8f9d0561005e00b807703a230b200bc01700f630b403d801b1456007610f866c802f1cdc01f83570442159c3b68909121e241c4888b4f11ca23745a5885d11a23ac439c802f195209041b180810626225c4228893002e14bc00e80a3017e193c0108ced02ca2ea434583f107f2149200ec7370eda24244838b4b10ba24444688ca9002e0d5c01780a1044200e402384010039005e39c8b4f00da030c066806117aa38a488a879b002e19cc026401d8eda241c5a58ca906ae00bc0598ad50a5e007406f809f0f3e0b7c186803115c5007645d801d002602d41e18370807f088401f807b036e28fc8cd84231bca2bdc064887f121204fc0a780510ed900fe110803f0ace1db4484890716f22d2c0d58100807f088435185670eda24245bc803f02032f1402b40fd8d1a019a078c68b00e9018e6f28867181e19c461e4005800a018a076c00507f503a600282ea81cf001416440c1800a0302072c005067900de00280368033001400c40ab800a02aa071c0050531037e002830881bb001428440db800a098a06ac00505fd03360029086818f001490440c5800a0c62061c005202502fe002904a8177001410e40b9800a078205bc005214901860028060816b001469640b3800a25ca056c0050351028e0028a96814300140b0409f800a28d204ec00502b5024e0028a068123001454e407b800a2a1203bc005154901d60028a5a80db0014535406b800a0e82033c005143d017e1e2904d15cd016e00282e105be292451a8b6d006d012e0028909120e221c8d582df0095015e002897314924294170837b014e32944da8b9901ca467c08c83e7053e117c42882cf00ae016c13c8e0f0289014e0c2800500ca06440ad82b10226047a028c5211079013e00282e1031d011e0a686e70199010e1ce85770a0a18f40cd83e08073001403640358eda0cc42f58908805b0e742a3402b80f639bc0d24023823e14540c28526802315dc008401f8682044200ec27d01d20f840a98012802309ac20840058ece0044141801f000a06040c8850f00460614073800d016a00740bf826902e6073465f83a506f600d4096887f0c3230ca011c01f000a064407780110506039c39b800d004605fc0218867119a00ac119802c8057007c002819100220a0c02188cd093222cc073800d02fe008c07786470a1e060418180b5023e0ac40918e9d166e01dc4a681cd087e0b841bd802b055604b2016c50f0d02191c0c0817305be3cc44138761005a49c44748863082a11ec01c816d0269010e002801101ce00340bf801f050600d405a81230286042201ac17305be0422016c0d107162d4a002c01f000a013c0088283003e0cec3b68909169e2ccc287891111a2241c002802d14fa1264073800d03fa2a246b385c72356011c47d402d803e0cec3b6890710ba242400280e700222d3c14180d51666143c00680b503fa191c09185c7110e)))) (q (q (ReplayFast.packedGroup 6 0x5c554876d000e0076141806d01461454327804a800f2aa43b68283000e006600c8034802f000c0068283002e007405180e50c9e1db4287804a803b005c00182830e6e0234016401b8c9e107200bc003001a0a0c00b80a300f6193c287804b1b71005e00b8003001a0a0c39b801b0c9e007416f80ca803f1bcc68d8070803b0254616401b805200d200bc01701fa005c001800d006e3dfc3468d831429005e5c7801b0eda242449380f0800f24245de8de5168228fc5218a3b0b92035a001c007002e00e400f801d013a01941c680210dc6000c08f85dd0a2a06245e2870512321aec43b84690b2d000e3719147013a000c2878bc50cda247c0b988ab005e00c4135854f0af63b5406780fe8063451c478801313a21aec3f38489179900be3719147002100860c0809d02fe0054005864f1592248448c88e916963b8c23d86ab00fa33b44bc82a308e60d1409e8590803b007401080f1065630b2010c01d000e005c01c8021008201da010c50f005e02cc03680c50bba08945c480e900420ecc1da842d0ce60d1409e8ede805f040c2878bc5185a247c0e4855518e6009433a8a26804b14142c280b51a4601241a484e304ca0a4403881c300fd0076003801700720074012906d0a0a143c4e4868d141200c451040258066007c003801701e200940174033802e00e4282801d000e00cc05c850f006227240494033802e00e400e8007008600cc2fd80f51775010e2bb8505006209ac28789c90cda27ca018c5770bf6070407a80490c7a00141329189024d007600e906d00ee001c00b80390a1e2f144e48c2d123e2824346885f1442018c0418a99146e035432782df00a10076018801d005d00c600e801f000e005c07880258e6e009439b823b0a1e00d42b5866d1449007600b8039000e007401880338a1e272470a40318062324c049403180c608842bb850f139228041c68bc50e2219b448f891904f6217c46d8b4b07660ed47298ced068a171c4218545084a46545d4401d8072005c003801d017200e400b8007003a15dc00f850f0d1a2f14336891914162d2c07b84bf00260f041918d93057a171c37e8054803b141411080831a46109421b8013052e00c400e80df013e028c287897905be2c7200ecbe50eda143c5e2801d0cda247c48c864f11b620ac5a58ba905c6394c03e87d280631b8c7e1402d8eda2424488881b021617aa012c50f01161db43c98909004a17aa010c90b1ded007e00b86170042007c00b802d00ee292c4ae838d1bca24243b6868d0d16153c5108a5d188e015c0e080f50092021c78b402d806203c4018802d06f60b8400f8007002e3b5c01980930bf615dc0e080f50d1a019c590804907a2049c05e81ae806300b400f8183000e37944958c29071a15bc01885dd136900c66f2892b05c2394c3bf8f17123e248c0128078805b001c00b9217008e00b4018403380da0eac11240278bf615dc321401f802e185c00f80218142019200fc01f01e2007c836801f0042011400fc007004e007c0358076803f009c02b8027002e141430b80610ade007a013c0170072001c0138077149625741c2841d0c9e018c54c4027802e15dc01c8033000e009c5cf82e10a1e02dc1bd804307ce0f9476b81b10586024c34680671a46012421b843504ca004c076817d047e08540fb8c08804f005c003852f007201341708c291bca0e145c18db51e2e24ac48f8923004e018c85085e30ade178403ccde512561bbc1a28813070a0b840ee87fd083a194c05740638a0a1b8c47880890ea60ccc0aa8012809b00b4023403380660134019906d006603c40198045802e485c614808b0d161a340318206806700cc00b800700ae01140e4806100d701b405b822480af01dc525815f14d901162c281050072141430b801f008a2e7a00fc03900ae00c41c6887f003e0eac79786e311e22552019c0170aee001c019806b188e01da035c039008e0b84022838d083a19ac879404793ea15bc0714033802e001c0198077149625741c68de5083a219c337868d0a6228840418a36806700e400b8577000e00b4019804585c2141405b837b0a1e010c8cf83e7058606c431e85c71ae2028c37188f102f1010e440887d10562d2c3358ca48067005c003802d05c20e346f2892b0066171c3cd866b083900ce2bb85050c7a06c46c98de510fe181c1f3402d973e143c336868d1446020c506401f803e379443f890912561db415483ab233e0f9c652871917320b0c0a58705192a3faa00fc0331475001e00b8039000e0d5c00f809d00ca00b408f850d0cda05cc015817f002a002c3278ac9123e248448c823911d22d2c1718ee3148a39443ce80a5048e0e8c138836f06ee0534035402b8dc6011c0379147048600ac009402d803e02741c68065000e005c30b80390a5e026c0bf80150016193c5648069124221fc49588e902321e743cd86ab076601e200fc01f00ee00b4020c76b14d900b600b8039073a00b4484868b0eda1fa43468a5d0a9e282451085050e12101c69180490de610dc132807105aa07e43a9823d057a0262016c92700ed007e00b80390186007c016403397ca3bda016c02d016601b406680c501463bdc5c4864f121e241c4b08edf11ba2d2c17182e51952291422280810d1a2ea442281d4805b2f943b681010a9e07241958505016a348c02483bf09c6) (q (ReplayFast.packedGroup 5 0x1c3c49c879d0e1a00741d1832d01ba20bc4508021092e016473980ff037a01241a4858507da04bc16181c312a60912010c4f500421b6c1658740804320fc0bb8dab01a2097a00fc01500ca002430b803f039a000c0b3870b013a0e340c4822d03021df41c991b900161b1420f873d0e76007403790f7126224cc23487eb1e5e132c21785e509a1007638789390e1a0d8a00dc00302ce1c2c04e801b123e246442f8b4b0f361e742e383a30d0e00f40ac8f9d0aee03fc13584cd038a079c27c80131fc6151421a90fd01f5006e5e2809c802b000c48b8685002a08cc003800314623c5433684b1174e14843b640158006001419d801500331a14001803b18590056342800900062f943b6827705ae2d1a004c00302ae002404e838d02ce1c2c00a8017846e09ea00ac00302ae00240b3870b032202741c68053250603fc06d85c70e12077a004c00306420cec5d180068003047c28a8191013a00046f291c71166233418b4001830a0ac408f850f013a06440c08cd700462f5c6fd800100d21bb445988cd093604ac1f98d7d05c60c1a000c6d90db601744468417001236943e28000801b0b841c28f1680170e4c8dc8d1102ed001e00180058d0a0242001c003000a0034141833b01ce0e34027801b02fd001600180050016001c002811f00ca027400b800304660c0c1928105066e069c01c802502b210ac2a9850d171200640bf80150c9e2b2448f8919116a236c11c8b4b03262ea4171819912f1006628681590aa62e2421583030dc60064459892b032607a429d802b01b2073465287050e3a0c7c058843f042e02a200cc181013a1cdc6f285eb0056073200bc007000a02741c68052800f000c1198007000a089a003c003000a001c005c33901fd001e00280030466019404e832501820054005914f074635fa002c33b0007000c006800502fe193c04e838d009e10741414005800a000c0068007003a03143b64007800a000c006828300721cdc00381c900320082003c0030506001439b801f000e0cac01a40078006001c0ba80070b0a141400f800500061f040068283002e2f742fe91e4803f00140038003001a0a0c01c8037071a005c012832b1855005e1c68b7512123dfc170876d00360aa2002c003002e001c3e080e1173e0dec02d800d014617e414180390c9e143c8d5841b0d16216c067807505f2024c8bc8bf903ce00140e1801e802f000c00387c101c217e400b8021011614140428027033e3e6a010cc29008d005e00180070f8203841c685f9001a0a0c01c8fe7197e005c90b8de512121db400d8304802f45e45fc800503862bec0f3801e800f000c00680390e6e) (ReplayFast.packedGroup 4 0x4e566822b0f6a004c2068ce2802f000c1e2805f063a02ac0798acc801b002400a80050016047c0018167013a0a0c343803d0cfa05645e2800d123e073445583c51ce6000406e801701fe2b341a480f3038233ea00bc0030dfa02aa006c0090506001404e800b023e000c5e2891f115639cc49287eb123221c445a851502ce0e340c0830305c2003409b81f3083a03243288653015e11141ed820b1022374a00ac00905060014005811f0a2a000c0bf804f006e21a405d40118c8e3a4c0eb400b800a000c0b3809d071a00245e2891f10be002c2fc868702b22c8407f8809009e08ac008400b8006001404e800905062f1448f88ab02ce064473f81df01fe1a245c781a6800b000c00280190d0a002419d82830006324c50187cf168e2e3c2fc8b208013000c00a809d071a059c032870b002e0054032800302ce1c2c116800900360c9419b8339034e03fc00f811f0d0e0564024858504ca003c0058919169632943ce81cd0746037409781c300e207e412289031ad5002e04e838d0312000c0b381810efa002c362841f003a24ac6f281cd00de03e410d8072803f005400d82270011006e00a80650006059c385809d0cfa08b41c681810012185c056803f039a006c08f86870d1200f40ac801f123e248448c89251156217c47a8b4b0fd6))) (q (ReplayFast.packedGroup 2 0x642978009071a00041198283000625ac5188bc519260b7c48f84b1083a31cc06486510ca619bc1ed830d062220441d780ea800300241418003000a02740b3800b023e145400a800d064a0cdc19c81a701fe005c0e682e1002203bc3438159009225145e2891f115600045b68585001e004c2fe862f1cf5) (q (ReplayFast.packedGroup 1 0x2f1420e816b123e24942588afb0ca2194c63988b50fd6032406780af07b620cc40886890cde053c1868311187e0ebc08680eb06a2472a002c0070d0a) (ReplayFast.packedGroup 0 0xc0048283000208cc002809d03020e340b3817305be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307655 : (runProg 6 (evenMask 217) (s2307655,get4 s2307655 0) p2307655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h26 h32 h42 h46 h51 h52 h58 h59 h61 h64 h115 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u96 := (R u32 Z1587 32)
  have u106 := (R u42 Z2117 42)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2307655 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3384,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z897 u90 90),Z4027,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u65 Z1670 65),Z2419⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3616,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4143,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1883,(R u52 (R u51 Z2650 51) 52)⟩,⟨⟨Z522,Z3840,Z522,Z522⟩,(R (R u26 Z1295 26) u58 58),Z2049,Z2804⟩,⟨⟨Z682,Z3942,Z682,Z682⟩,(R u26 Z1486 26),Z2259,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨Z35,Z3443,Z35,Z35⟩,⟨Z951,Z4047,Z951,Z951⟩,(R Z1744 u106 106),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3689,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1122 7),Z4165,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1924 6),(R u52 Z2673 52)⟩,⟨⟨Z567,Z3877,Z567,Z567⟩,(R Z1373 u123 123),(R u42 Z2121 42),Z2835⟩,⟨⟨(R u71 Z721 71),Z3964,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1533 u90 90) u96 96),Z2306,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3491,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1001 u116 116),Z4083,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R Z1798 u115 115),Z2485⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3739,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1158,(R u7 Z1967 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z605 u5 5),Z3902,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u26 Z1391 26),Z2203,(R Z2883 u64 64)⟩,⟨⟨Z772,Z3982,Z772,Z772⟩,Z1571,(R Z2378 u106 106),Z3298⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3569,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1039,Z4124,Z1039,Z1039⟩,(R Z1848 u116 116),Z2560⟩,⟨⟨Z484,Z3795,Z484,Z484⟩,(R u57 (R u26 Z1223 26) 57),(R u71 Z2002 71),Z2776⟩,⟨⟨(R u6 Z638 6),Z3924,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1452 u61 61),Z2232,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z824 65),Z4007,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1601 32),Z2396,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z903,Z4031,Z903,Z903⟩,Z1693,Z2424⟩,⟨⟨(R u71 Z308 71),Z3632,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4148,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1890,(R u52 (R u51 Z2654 51) 52)⟩,⟨⟨Z534,Z3859,Z534,Z534⟩,Z1339,Z2061,Z2808⟩,⟨⟨(R u7 Z694 7),Z3946,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 (R u26 Z1492 26) 32),Z2269,Z3198⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3456,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u52 Z964 52),Z4068,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1751,Z2463⟩,⟨⟨Z368,Z3708,Z368,Z368⟩,(R u7 Z1129 7),(R u70 Z1940 70),Z2713⟩,⟨⟨Z576,Z3881,Z576,Z576⟩,(R u26 Z1377 26),(R (R u42 Z2141 42) u58 58),Z2846⟩,⟨⟨(R u71 Z729 71),Z3970,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1537 32),(R (R Z2325 u105 105) u125 125),Z3247⟩⟩,⟨⟨⟨Z187,Z3519,Z187,Z187⟩,⟨Z1008,Z4088,Z1008,Z1008⟩,(R u52 Z1802 52),(R u57 Z2493 57)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3757,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u32 Z1174 32),(R u7 Z1974 7),Z2755⟩,⟨⟨Z612,Z3906,Z612,Z612⟩,Z1409,(R (R Z2220 u105 105) u123 123),Z2900⟩,⟨⟨(R Z790 u96 96),Z3988,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1576,Z2383,Z3307⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3575,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1048,Z4129,Z1048,Z1048⟩,Z1852,(R (R Z2590 u113 113) u116 116)⟩,⟨⟨Z495,Z3806,Z495,Z495⟩,(R u57 Z1231 57),Z2011,Z2783⟩,⟨⟨(R u6 Z650 6),Z3930,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,(R u42 Z2236 42),(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩,⟨⟨(R u26 Z847 26),Z4011,(R u26 Z847 26),(R u26 Z847 26)⟩,(R (R u32 Z1611 32) u64 64),Z2404,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u51 Z916 51),Z4038,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u42 Z1704 42),Z2432⟩,⟨⟨(R u71 Z312 71),Z3645,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z4152,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1901 u69 69),(R u52 Z2658 52)⟩,⟨⟨Z551,Z3863,Z551,Z551⟩,(R Z1346 u59 59),(R u57 (R u42 Z2072 42) 57),(R u51 Z2817 51)⟩,⟨⟨(R u7 Z701 7),Z3952,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1497 32),Z2287,(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3470,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z983,Z4073,Z983,Z983⟩,Z1768,Z2471⟩,⟨⟨(R u1 Z379 1),Z3716,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),(R u70 Z1947 70),(R Z2726 u61 61)⟩,⟨⟨Z580,Z3885,Z580,Z580⟩,(R u32 Z1381 32),Z2181,(R Z2855 u115 115)⟩,⟨⟨Z739,Z3974,Z739,Z739⟩,(R u32 Z1541 32),Z2358,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3545,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1022,Z4105,Z1022,Z1022⟩,Z1827,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3762,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,Z1193,Z1979,Z2761⟩,⟨⟨Z619,Z3912,Z619,Z619⟩,(R (R Z1422 u90 90) u96 96),(R u42 Z2224 42),(R Z2907 u116 116)⟩,⟨⟨(R u1 Z802 1),Z3996,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1582 u96 96),Z2387,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3589,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z4133,Z1057,Z1057⟩,Z1866,(R u52 (R u51 Z2601 51) 52)⟩,⟨⟨Z504,Z3817,Z504,Z504⟩,(R u26 Z1272 26),Z2025,Z2790⟩,⟨⟨(R u70 Z667 70),Z3934,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1477 u89 89) u125 125),Z2240,(R u122 Z3091 122)⟩,⟨⟨(R u26 Z863 26),Z4015,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u1 Z1644 1),Z2410,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z929,Z4043,Z929,Z929⟩,Z1722,Z2442⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3665,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1113 7),Z4161,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1909 6),(R u52 Z2662 52)⟩,⟨⟨Z560,Z3873,Z560,Z560⟩,Z1365,(R u57 Z2080 57),Z2821⟩,⟨⟨Z709,Z3960,Z709,Z709⟩,Z1517,(R (R Z2299 u46 46) u61 61),Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3483,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z994,Z4078,Z994,Z994⟩,Z1783,Z2477⟩,⟨⟨Z391,Z3722,Z391,Z391⟩,(R u71 Z1152 71),Z1952,Z2742⟩,⟨⟨Z599,Z3897,Z599,Z599⟩,(R u32 (R u26 Z1387 26) 32),(R Z2193 u59 59),Z2863⟩,⟨⟨(R u32 Z755 32),Z3978,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1549,Z2369,Z3292⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3550,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1032,Z4110,Z1032,Z1032⟩,Z1834,Z2541⟩,⟨⟨Z474,Z3786,Z474,Z474⟩,(R Z1213 u96 96),(R u71 Z1994 71),Z2767⟩,⟨⟨(R Z628 u69 69),Z3920,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1434,Z2228,(R Z2911 u116 116)⟩,⟨⟨(R u1 Z809 1),Z4000,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1589 32),Z2392,Z3320⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3610,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1069 6),Z4138,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1876 u5 5),(R u51 Z2613 51)⟩,⟨⟨Z513,Z3833,Z513,Z513⟩,(R (R u26 Z1291 26) u58 58),Z2042,Z2794⟩,⟨⟨(R u70 Z674 70),Z3938,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1481,Z2255,Z3158⟩,⟨⟨Z884,Z4022,Z884,Z884⟩,(R u1 Z1655 1),Z2414,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3385,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z898,Z4028,Z898,Z898⟩,(R u65 Z1673 65),Z2420⟩,⟨⟨(R u71 Z301 71),Z3619,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4144,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1884,(R u52 (R u51 Z2651 51) 52)⟩,⟨⟨Z526,Z3841,Z526,Z526⟩,Z1322,Z2051,Z2805⟩,⟨⟨Z686,Z3943,Z686,Z686⟩,(R u26 Z1487 26),Z2266,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3445,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z952,Z4063,Z952,Z952⟩,(R Z1745 u106 106),(R Z2460 u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3690,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1124 7),Z4166,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1926 u46 46),Z2700⟩,⟨⟨Z570,Z3878,Z570,Z570⟩,(R (R Z1374 u89 89) u123 123),(R u42 Z2126 42),Z2836⟩,⟨⟨(R u71 Z723 71),Z3965,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2317,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3501,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1002 u116 116),Z4085,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1799,Z2486⟩,⟨⟨Z421,Z3752,Z421,Z421⟩,Z1163,(R u7 Z1968 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z606 u5 5),Z3903,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u32 Z1392 32),Z2214,Z2887⟩,⟨⟨Z778,Z3985,Z778,Z778⟩,Z1572,(R Z2380 u106 106),Z3301⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3570,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1041,Z4125,Z1041,Z1041⟩,(R Z1849 u116 116),(R Z2566 u58 58)⟩,⟨⟨Z486,Z3801,Z486,Z486⟩,(R u57 (R u26 Z1225 26) 57),(R u71 Z2003 71),Z2780⟩,⟨⟨(R u6 Z641 6),Z3925,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1453 u61 61),Z2233,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u65 Z830 65),Z4008,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1608 32),Z2398,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3408,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u51 Z907 51),Z4033,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u42 Z1695 42),Z2425⟩,⟨⟨(R u71 Z309 71),Z3633,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4149,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1892,(R u52 (R u51 Z2655 51) 52)⟩,⟨⟨Z537,Z3860,Z537,Z537⟩,Z1343,Z2062,(R u51 Z2811 51)⟩,⟨⟨(R u7 Z695 7),Z3949,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 (R u26 Z1493 26) 32),(R Z2270 u106 106),Z3200⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3458,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z978,Z4069,Z978,Z978⟩,(R u51 Z1754 51),Z2464⟩,⟨⟨(R u1 Z370 1),Z3710,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),(R u70 Z1941 70),(R Z2721 u61 61)⟩,⟨⟨Z577,Z3882,Z577,Z577⟩,(R u26 Z1378 26),(R (R (R u42 Z2142 42) u46 46) u58 58),Z2847⟩,⟨⟨(R u71 Z730 71),Z3971,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1538 32),(R (R Z2327 u105 105) u125 125),Z3257⟩⟩,⟨⟨⟨Z188,Z3521,Z188,Z188⟩,⟨Z1013,Z4089,Z1013,Z1013⟩,(R u52 Z1811 52),(R u57 Z2496 57)⟩,⟨⟨(R u26 Z433 26),Z3758,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u32 Z1178 32),(R u7 Z1976 7),Z2758⟩,⟨⟨Z613,Z3909,Z613,Z613⟩,Z1410,(R Z2221 u123 123),Z2901⟩,⟨⟨Z792,Z3991,Z792,Z792⟩,Z1578,Z2384,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3577,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1051 u69 69),Z4130,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1853,(R u52 (R u51 Z2595 51) 52)⟩,⟨⟨Z496,Z3808,Z496,Z496⟩,(R u57 Z1232 57),Z2016,Z2784⟩,⟨⟨(R Z656 u46 46),Z3931,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1462,(R u42 Z2237 42),Z3052⟩,⟨⟨(R u26 Z854 26),Z4012,(R u26 Z854 26),(R u26 Z854 26)⟩,(R (R u32 Z1612 32) u64 64),Z2406,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3425,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z4039,Z919,Z919⟩,(R u42 Z1707 42),Z2433⟩,⟨⟨(R u71 Z313 71),Z3651,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),Z4158,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1902 u69 69),(R u52 Z2659 52)⟩,⟨⟨Z552,Z3864,Z552,Z552⟩,(R Z1347 u59 59),(R u57 (R u42 Z2074 42) 57),(R u51 Z2818 51)⟩,⟨⟨(R u7 Z703 7),Z3955,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1499 26),Z2289,Z3204⟩⟩,⟨⟨⟨Z88,Z3471,Z88,Z88⟩,⟨Z985,Z4074,Z985,Z985⟩,Z1773,Z2472⟩,⟨⟨(R u1 Z382 1),Z3718,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1146 71),(R u70 Z1949 70),Z2729⟩,⟨⟨Z583,Z3886,Z583,Z583⟩,(R u32 Z1382 32),Z2183,(R Z2857 u115 115)⟩,⟨⟨(R u32 Z745 32),Z3975,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1543 32),Z2359,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3546,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1025 u5 5),Z4106,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1829,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z3763,(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,Z1196,(R u71 Z1988 71),Z2762⟩,⟨⟨Z622,Z3915,Z622,Z622⟩,(R (R Z1424 u90 90) u96 96),(R u42 Z2225 42),(R Z2908 u116 116)⟩,⟨⟨(R u1 Z804 1),Z3997,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1583 u96 96),Z2388,Z3317⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3591,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1060 6),Z4135,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1869,(R u51 Z2606 51)⟩,⟨⟨Z506,Z3823,Z506,Z506⟩,(R u26 Z1275 26),Z2028,Z2791⟩,⟨⟨(R u70 Z668 70),Z3935,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1478 u125 125),Z2241,(R u122 Z3094 122)⟩,⟨⟨Z868,Z4017,Z868,Z868⟩,(R u1 Z1647 1),Z2411,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3437,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z4044,Z935,Z935⟩,Z1731,Z2444⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3670,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1116 7),Z4162,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1912 6),(R u52 Z2663 52)⟩,⟨⟨Z561,Z3874,Z561,Z561⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2081 57),(R u51 Z2823 51)⟩,⟨⟨(R u71 Z714 71),Z3961,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1528 u90 90) u96 96),(R (R Z2301 u46 46) u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3486,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z4080,Z998,Z998⟩,(R Z1795 u115 115),Z2482⟩,⟨⟨(R u65 Z396 65),Z3733,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1153 71),Z1958,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z601 u5 5),Z3898,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u26 Z1388 26) 32),(R Z2194 u59 59),(R u52 Z2871 52)⟩,⟨⟨(R u32 Z758 32),Z3979,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1550,Z2371,Z3293⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3563,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1034,Z4111,Z1034,Z1034⟩,Z1836,Z2547⟩,⟨⟨Z478,Z3787,Z478,Z478⟩,(R Z1214 u96 96),(R u71 Z1997 71),Z2768⟩,⟨⟨(R Z632 u69 69),Z3921,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1449,Z2229,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z811 1),Z4001,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1590 32),Z2393,Z3321⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3613,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1071 6),Z4139,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1879,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z516,Z3835,Z516,Z516⟩,(R (R u26 Z1292 26) u58 58),Z2043,Z2800⟩,⟨⟨(R u70 Z676 70),Z3939,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 (R u26 Z1482 26) 32),Z2256,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z892 u90 90),Z4023,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u1 Z1656 1),Z2415,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3386,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z900,Z4029,Z900,Z900⟩,(R u65 Z1679 65),Z2421⟩,⟨⟨(R u71 Z302 71),Z3620,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4145,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1886,(R u52 (R u51 Z2652 51) 52)⟩,⟨⟨Z527,Z3854,Z527,Z527⟩,Z1334,Z2054,Z2806⟩,⟨⟨(R u7 Z688 7),Z3944,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u26 Z1488 26),Z2267,(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3446,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u52 Z958 52),Z4065,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1746,(R (R Z2461 u46 46) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3696,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1126 7),Z4167,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1935 70),Z2703⟩,⟨⟨Z574,Z3879,Z574,Z574⟩,Z1375,(R (R (R u42 Z2138 42) u46 46) u58 58),Z2840⟩,⟨⟨(R u71 Z726 71),Z3966,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1535 32),(R (R Z2323 u105 105) u125 125),Z3245⟩⟩,⟨⟨⟨Z141,Z3505,Z141,Z141⟩,⟨(R Z1003 u116 116),Z4086,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1800,Z2487⟩,⟨⟨(R u26 Z424 26),Z3754,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u32 Z1168 32),(R u7 Z1971 7),Z2753⟩,⟨⟨Z609,Z3904,Z609,Z609⟩,(R u32 Z1393 32),(R (R Z2217 u105 105) u123 123),Z2893⟩,⟨⟨(R Z786 u96 96),Z3986,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1573,(R Z2381 u106 106),Z3302⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3572,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1043,Z4127,Z1043,Z1043⟩,(R Z1850 u116 116),(R u122 Z2584 122)⟩,⟨⟨Z490,Z3803,Z490,Z490⟩,(R u57 (R u26 Z1226 26) 57),(R u71 Z2004 71),Z2781⟩,⟨⟨(R u6 Z644 6),Z3926,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1454 u61 61),(R u42 Z2234 42),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4009,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R u32 Z1609 32) u64 64),Z2399,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3410,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z4034,Z909,Z909⟩,(R u42 Z1698 42),Z2427⟩,⟨⟨(R u71 Z310 71),Z3641,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1099 70),Z4150,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1895,(R u52 (R u51 Z2656 51) 52)⟩,⟨⟨Z540,Z3861,Z540,Z540⟩,(R Z1344 u59 59),(R u57 (R u42 Z2067 42) 57),Z2814⟩,⟨⟨(R u7 Z697 7),Z3950,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 (R u26 Z1494 26) 32),(R Z2275 u106 106),(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3467,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z979,Z4070,Z979,Z979⟩,(R u51 Z1760 51),Z2467⟩,⟨⟨(R u1 Z373 1),Z3713,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1139 71),(R u70 Z1944 70),(R Z2722 u61 61)⟩,⟨⟨Z578,Z3883,Z578,Z578⟩,(R u26 Z1379 26),(R (R (R u42 Z2143 42) u46 46) u58 58),(R Z2853 u115 115)⟩,⟨⟨(R u71 Z732 71),Z3972,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1539 32),(R (R Z2328 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z189,Z3522,Z189,Z189⟩,⟨Z1017,Z4103,Z1017,Z1017⟩,(R u52 Z1818 52),(R u57 Z2497 57)⟩,⟨⟨(R u42 Z434 42),Z3759,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u32 Z1181 32),(R u7 Z1977 7),Z2759⟩,⟨⟨Z616,Z3910,Z616,Z616⟩,Z1411,(R (R Z2222 u105 105) u123 123),Z2905⟩,⟨⟨(R u1 Z795 1),Z3992,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1579,Z2385,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3578,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1053 u69 69),Z4131,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1860,(R u52 (R u51 Z2597 51) 52)⟩,⟨⟨Z500,Z3809,Z500,Z500⟩,(R u57 Z1234 57),Z2019,Z2785⟩,⟨⟨(R u70 Z661 70),Z3932,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,(R u42 Z2238 42),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u26 Z856 26),Z4013,(R u26 Z856 26),(R u26 Z856 26)⟩,(R (R u32 Z1613 32) u64 64),Z2408,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z4040,Z925,Z925⟩,(R u42 Z1710 42),Z2434⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3661,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,Z4159,Z1105,Z1105⟩,(R Z1904 u69 69),(R u52 Z2660 52)⟩,⟨⟨Z553,Z3866,Z553,Z553⟩,(R Z1348 u59 59),(R u57 Z2076 57),(R u51 Z2819 51)⟩,⟨⟨(R u7 Z704 7),Z3956,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u26 Z1500 26),Z2291,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3472,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z988,Z4075,Z988,Z988⟩,Z1774,Z2473⟩,⟨⟨(R u1 Z383 1),Z3719,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1148 71),(R u70 Z1950 70),Z2730⟩,⟨⟨Z590,Z3895,Z590,Z590⟩,Z1385,Z2188,(R Z2858 u115 115)⟩,⟨⟨(R u32 Z749 32),Z3976,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1544 32),Z2363,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3547,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),Z4108,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1830,(R u57 Z2505 57)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3776,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1202,(R u71 Z1991 71),Z2764⟩,⟨⟨Z625,Z3916,Z625,Z625⟩,(R (R Z1427 u90 90) u96 96),(R u42 Z2226 42),Z2909⟩,⟨⟨(R u1 Z806 1),Z3998,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1584 u96 96),Z2389,Z3318⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3593,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),Z4136,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1874 u5 5),(R u51 Z2607 51)⟩,⟨⟨Z507,Z3829,Z507,Z507⟩,(R u26 Z1277 26),Z2033,Z2792⟩,⟨⟨(R u70 Z670 70),Z3936,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1479 u89 89) u125 125),Z2242,Z3097⟩,⟨⟨Z872,Z4018,Z872,Z872⟩,(R u1 Z1650 1),Z2412,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3439,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z947 u115 115),Z4045,(R Z947 u115 115),(R Z947 u115 115)⟩,(R Z1741 u106 106),(R (R Z2456 u46 46) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3672,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1118 7),Z4163,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1915 6),(R u52 Z2664 52)⟩,⟨⟨Z562,Z3875,Z562,Z562⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2083 57),(R u51 Z2824 51)⟩,⟨⟨(R u71 Z717 71),Z3962,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1529 u90 90) u96 96),(R Z2302 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3488,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z999 u116 116),Z4081,(R Z999 u116 116),(R Z999 u116 116)⟩,(R Z1796 u115 115),Z2483⟩,⟨⟨(R u65 Z399 65),Z3735,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1155 71),(R u7 Z1962 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3900,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1389 26),(R Z2195 u59 59),(R u52 Z2872 52)⟩,⟨⟨Z761,Z3980,Z761,Z761⟩,Z1553,(R Z2376 u106 106),Z3295⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3564,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1035,Z4112,Z1035,Z1035⟩,(R Z1846 u116 116),(R u52 Z2553 52)⟩,⟨⟨Z480,Z3789,Z480,Z480⟩,(R Z1215 u96 96),(R u71 Z1999 71),Z2770⟩,⟨⟨Z633,Z3922,Z633,Z633⟩,(R Z1450 u61 61),Z2230,(R u57 Z2927 57)⟩,⟨⟨Z814,Z4002,Z814,Z814⟩,(R u32 Z1593 32),Z2394,Z3323⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3614,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1074 6),Z4140,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1880,(R u52 (R u51 Z2648 51) 52)⟩,⟨⟨Z519,Z3837,Z519,Z519⟩,(R (R u26 Z1293 26) u58 58),Z2045,Z2801⟩,⟨⟨(R u70 Z677 70),Z3940,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1483 32),Z2257,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z895 u90 90),Z4024,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u1 Z1659 1),Z2416,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u51 Z902 51),Z4030,(R u51 Z902 51),(R u51 Z902 51)⟩,(R (R Z1687 u105 105) u113 113),Z2422⟩,⟨⟨(R u71 Z303 71),Z3623,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),Z4146,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1889,(R u52 (R u51 Z2653 51) 52)⟩,⟨⟨Z528,Z3858,Z528,Z528⟩,Z1336,Z2059,(R u51 Z2807 51)⟩,⟨⟨(R u7 Z691 7),Z3945,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,Z2268,(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3454,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u52 Z960 52),Z4067,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1748,Z2462⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3707,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1127 7),(R u70 Z1938 70),Z2706⟩,⟨⟨Z575,Z3880,Z575,Z575⟩,(R u32 (R u26 Z1376 26) 32),(R (R (R u42 Z2140 42) u46 46) u58 58),Z2841⟩,⟨⟨(R u71 Z727 71),Z3969,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1536 32),(R Z2324 u105 105),Z3246⟩⟩,⟨⟨⟨Z164,Z3517,Z164,Z164⟩,⟨Z1004,Z4087,Z1004,Z1004⟩,Z1801,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u42 Z425 42),Z3756,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u32 Z1172 32),(R u7 Z1973 7),Z2754⟩,⟨⟨Z610,Z3905,Z610,Z610⟩,(R u32 Z1394 32),(R (R Z2219 u105 105) u123 123),Z2899⟩,⟨⟨(R Z789 u96 96),Z3987,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1575,Z2382,Z3304⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3574,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1045,Z4128,Z1045,Z1045⟩,(R Z1851 u116 116),(R u122 Z2587 122)⟩,⟨⟨Z493,Z3805,Z493,Z493⟩,(R u57 Z1229 57),Z2005,Z2782⟩,⟨⟨(R u6 Z647 6),Z3929,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1456,(R u42 Z2235 42),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z845,Z4010,Z845,Z845⟩,(R (R u32 Z1610 32) u64 64),Z2401,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u51 Z913 51),Z4036,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u42 Z1701 42),Z2430⟩,⟨⟨(R u71 Z311 71),Z3644,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4151,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1900 u69 69),(R u52 (R u51 Z2657 51) 52)⟩,⟨⟨Z550,Z3862,Z550,Z550⟩,(R Z1345 u59 59),(R u57 (R u42 Z2070 42) 57),Z2815⟩,⟨⟨(R u7 Z700 7),Z3951,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1496 32),Z2276,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3469,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z982,Z4072,Z982,Z982⟩,(R u51 Z1763 51),Z2469⟩,⟨⟨(R u1 Z376 1),Z3715,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1142 71),(R u70 Z1946 70),(R Z2724 u61 61)⟩,⟨⟨Z579,Z3884,Z579,Z579⟩,(R u32 Z1380 32),Z2170,(R Z2854 u115 115)⟩,⟨⟨Z735,Z3973,Z735,Z735⟩,(R u32 Z1540 32),Z2357,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z190,Z3524,Z190,Z190⟩,⟨Z1019,Z4104,Z1019,Z1019⟩,Z1826,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3760,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,Z1186,(R u7 Z1978 7),Z2760⟩,⟨⟨Z618,Z3911,Z618,Z618⟩,Z1421,Z2223,(R Z2906 u116 116)⟩,⟨⟨(R u1 Z798 1),Z3995,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1581 u96 96),Z2386,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3579,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1054 u69 69),Z4132,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1864,(R u52 (R u51 Z2598 51) 52)⟩,⟨⟨Z503,Z3816,Z503,Z503⟩,(R u57 Z1235 57),Z2022,Z2786⟩,⟨⟨(R u70 Z664 70),Z3933,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2239 42),(R u122 Z3090 122)⟩,⟨⟨(R u26 Z860 26),Z4014,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1640,Z2409,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z4041,Z926,Z926⟩,Z1716,Z2435⟩,⟨⟨Z315,Z3663,Z315,Z315⟩,⟨Z1110,Z4160,Z1110,Z1110⟩,Z1905,(R u52 Z2661 52)⟩,⟨⟨Z559,Z3868,Z559,Z559⟩,Z1354,(R u57 Z2078 57),Z2820⟩,⟨⟨(R u7 Z706 7),Z3959,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1516,(R (R Z2297 u46 46) u61 61),Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3477,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z991,Z4076,Z991,Z991⟩,Z1777,Z2475⟩,⟨⟨(R u1 Z385 1),Z3721,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1150 71),(R u70 Z1951 70),Z2736⟩,⟨⟨Z596,Z3896,Z596,Z596⟩,(R u32 (R u26 Z1386 26) 32),(R Z2191 u59 59),Z2859⟩,⟨⟨(R u32 Z751 32),Z3977,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1547,Z2365,Z3291⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3548,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1028 u5 5),Z4109,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1832,(R u57 Z2506 57)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3778,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R Z1210 u96 96),(R u71 Z1993 71),Z2765⟩,⟨⟨(R Z627 u69 69),Z3919,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,(R u42 Z2227 42),(R Z2910 u116 116)⟩,⟨⟨(R u1 Z808 1),Z3999,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1585 u96 96),Z2390,Z3319⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3596,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1067 6),Z4137,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1875 u5 5),(R u51 Z2610 51)⟩,⟨⟨Z510,Z3830,Z510,Z510⟩,(R u26 Z1281 26),Z2034,Z2793⟩,⟨⟨(R u70 Z673 70),Z3937,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1480 u89 89) u125 125),Z2254,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z875,Z4020,Z875,Z875⟩,(R u1 Z1653 1),Z2413,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3441,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z950 u115 115),Z4046,(R Z950 u115 115),(R Z950 u115 115)⟩,(R Z1743 u106 106),(R (R Z2458 u46 46) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3686,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1120 7),Z4164,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1918 6),(R u52 Z2665 52)⟩,⟨⟨Z563,Z3876,Z563,Z563⟩,(R (R Z1372 u89 89) u123 123),(R u42 Z2119 42),Z2834⟩,⟨⟨(R u71 Z720 71),Z3963,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1530 u90 90) u96 96),Z2304,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3489,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1000 u116 116),Z4082,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R Z1797 u115 115),Z2484⟩,⟨⟨(R u65 Z405 65),Z3737,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1156 71),(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨(R Z604 u5 5),Z3901,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u26 Z1390 26),(R Z2196 u59 59),(R u52 Z2878 52)⟩,⟨⟨Z769,Z3981,Z769,Z769⟩,Z1560,(R Z2377 u106 106),Z3296⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3566,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1037,Z4123,Z1037,Z1037⟩,Z1847,(R u52 Z2554 52)⟩,⟨⟨Z481,Z3792,Z481,Z481⟩,(R u57 (R u26 Z1220 26) 57),(R u71 Z2000 71),Z2771⟩,⟨⟨(R u6 Z635 6),Z3923,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1451 u61 61),Z2231,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z821 65),Z4005,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1595 32),Z2395,Z3325⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3615,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1077 6),Z4142,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1881,(R u52 (R u51 Z2649 51) 52)⟩,⟨⟨Z521,Z3839,Z521,Z521⟩,(R (R u26 Z1294 26) u58 58),Z2048,Z2803⟩,⟨⟨(R u70 Z679 70),Z3941,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1485 32),Z2258,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z896 u90 90),Z4025,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1661,Z2418,Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307655 ok2307655)
