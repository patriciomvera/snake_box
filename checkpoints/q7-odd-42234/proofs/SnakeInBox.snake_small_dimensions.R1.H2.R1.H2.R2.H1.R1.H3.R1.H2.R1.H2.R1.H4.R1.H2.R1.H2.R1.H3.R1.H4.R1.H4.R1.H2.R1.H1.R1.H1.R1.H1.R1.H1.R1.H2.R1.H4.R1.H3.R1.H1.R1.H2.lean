import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342701) (lf 286739) (lf 286739)) (lf 8412490009117514285188) (lf 55531042054213) (lf 7047258153)) (node (node (lf 1695903) (lf 12215001142) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 981897982156300482) (lf 139104396091565)) (node (node (lf 819742003734659206) (lf 136351656640566) (lf 819742003734659206) (lf 819742003734659206)) (lf 34088619008038) (lf 14497259716) (lf 1702429936700833850)) (node (lf 4228128799) (lf 8389107765) (lf 8523604059) (lf 3211535))) (node (node (node (lf 1351813) (lf 10201636888) (lf 1351813) (lf 1351813)) (lf 100617059377319) (lf 8412670170696942895236) (lf 136905372803301)) (node (node (lf 14295127719955) (lf 16644186232) (lf 14295127719955) (lf 14295127719955)) (lf 7449485359) (lf 1062963875027697860) (lf 17114718415)) (node (node (lf 119307280490633) (lf 131954818023496) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136297) (lf 136903762026649) (lf 8523735103)) (node (lf 8191210140627843104918) (lf 1135011022429847708) (lf 53332690051153) (lf 3277083))) (node (node (node (lf 110512261243017) (lf 1187975) (lf 110512261243017) (lf 110512261243017)) (lf 101716168335497) (lf 40136939708425) (lf 16040960171)) (node (node (lf 10182981046451145187346) (lf 138548666662936) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3288719401) (lf 16040714439) (lf 141303419347177)) (node (node (lf 102815008792731) (lf 139652607492186) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297257) (lf 122060489179290) (lf 141304358969585)) (node (lf 1008894837687255184) (lf 140200551866551) (lf 1153045214564909264) (lf 3309867))) (node (node (node (lf 1417373) (lf 15301927012) (lf 1417373) (lf 1417373)) (lf 102815948431523) (lf 8560226109437932765320) (lf 13429734148748914294828)) (node (node (lf 30238247673875) (lf 109963242962996) (lf 30238247673875) (lf 30238247673875)) (lf 32989107363876) (lf 123709085556937) (lf 17047683254)) (node (lf 2214830101) (lf 103916399583387) (lf 68725718556749) (lf 3227907)) (node (lf 55528357437477) (lf 1597507) (lf 129757943210180) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 112713432342723) (lf 8121032777)) (node (node (lf 139273) (lf 13422960712) (lf 139273) (lf 139273)) (lf 15906218155) (lf 6241787981) (lf 1957999)) (node (node (lf 18143619768329) (lf 116560715481146) (lf 18143619768329) (lf 18143619768329)) (lf 12819308727) (lf 14295793812) (lf 8389369917)) (node (lf 6375596055) (lf 68723570810909) (lf 105785658228184424664121374) (lf 3326223))) (node (node (node (lf 188423) (lf 12483338298) (lf 188423) (lf 188423)) (lf 1384489) (lf 5302198343) (lf 136904835899561)) (node (node (lf 84672462880915) (lf 17046839422) (lf 84672462880915) (lf 84672462880915)) (lf 11879702699) (lf 7449747535) (lf 62129856946257)) (node (node (lf 119309428007049) (lf 119860995244116) (lf 119309428007049) (lf 119309428007049)) (lf 8120639541) (lf 136903761928345) (lf 17249067231)) (node (lf 6509830175) (lf 4228341807) (lf 53332622934096) (lf 3244321))) (node (node (node (lf 237585) (lf 12080021511) (lf 237585) (lf 237585)) (lf 101716705222793) (lf 468418346611163144) (lf 15973843114)) (node (node (lf 99516339626131) (lf 102265856147496) (lf 99516339626131) (lf 99516339626131)) (lf 62125695672361) (lf 53331750412361) (lf 141303419314385)) (node (node (lf 120409073885339) (lf 138553498501216) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280857) (lf 53332555817037) (lf 141304224751841)) (node (lf 23092294615075) (lf 140200551833759) (lf 1153045214162190496) (lf 3277117))) (node (node (node (lf 253969) (lf 16644104312) (lf 253969) (lf 253969)) (lf 11745452195) (lf 1663051) (lf 16980517101)) (node (node (lf 3691192343) (lf 125356405981236) (lf 3691192343) (lf 3691192343)) (lf 270246767524872212) (lf 8265082710607389065360) (lf 17249018041)) (node (lf 6241361941) (lf 103366643761306) (lf 105181121531399715726917660) (lf 3178761)) (node (lf 10773348923201055662114) (lf 13356277955) (lf 1062977070777794724) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 3154452519) (lf 125907840311491) (lf 62129454227529)) (node (node (lf 1187977) (lf 14630920282) (lf 1187977) (lf 1187977)) (lf 12684992677) (lf 7315628109) (lf 69826572574799)) (node (node (lf 252219172996694024) (lf 131953878499386) (lf 252219172996694024) (lf 252219172996694024)) (lf 1515577) (lf 770070) (lf 17181941996)) (node (lf 12819112095) (lf 139100906021045) (lf 140202833862863) (lf 3277077))) (node (node (node (lf 1237127) (lf 15033475168) (lf 1237127) (lf 1237127)) (lf 57727649128487) (lf 581699) (lf 132506789159081)) (node (node (lf 29139004465171) (lf 102264782405656) (lf 29139004465171) (lf 29139004465171)) (lf 11745452199) (lf 14027448523) (lf 508967238281003088)) (node (node (lf 7969822190145161576584) (lf 136353669906516) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825541145) (lf 1117015867454455960) (lf 17114718431)) (node (lf 6509830169) (lf 4228309023) (lf 53332488618016) (lf 3227941))) (node (node (node (lf 630829) (lf 12482723847) (lf 630829) (lf 630829)) (lf 8560118005452542083208) (lf 128107132035269) (lf 1941613)) (node (node (lf 117108525703317) (lf 123156577386536) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 62127843418185) (lf 9445818464107210014896)) (node (node (lf 120409073868947) (lf 138553766936676) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424628740248) (lf 68725718605909) (lf 1157564759124410592)) (node (lf 93469629776035) (lf 4228358193) (lf 59380608049188) (lf 3178821))) (node (node (node (lf 9961593105864873607174) (lf 17046757502) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1417261) (lf 113813212455107) (lf 15906676941)) (node (node (lf 3691241495) (lf 139650057355316) (lf 3691241495) (lf 3691241495)) (lf 846777897163456660) (lf 8855446076609772716176) (lf 141303956185305)) (node (lf 12684861595) (lf 4094124077) (lf 53332690034767) (lf 3326217)) (node (lf 99517413499043) (lf 1613893) (lf 7382827046) (lf 3342685)))) (node (node (node (node (lf 1597603) (lf 1089543) (lf 1597603) (lf 1597603)) (lf 3691372583) (lf 125908377215173) (lf 66528037642313)) (node (node (lf 1204243) (lf 15302008932) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 15906480331) (lf 17114734831)) (node (node (lf 119307280507017) (lf 116561655005256) (lf 119307280507017) (lf 119307280507017)) (lf 66524279136309) (lf 136904298930389) (lf 16980476092)) (node (lf 14966579355) (lf 139100905971869) (lf 1008928926708908190) (lf 3277079))) (node (node (node (lf 40134926082057) (lf 16912523388) (lf 40134926082057) (lf 40134926082057)) (lf 3837174995301750325256) (lf 113263121064070) (lf 1080992018976014504)) (node (node (lf 46731190542357) (lf 123155503644696) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 13893198023) (lf 508966138500743216)) (node (node (lf 10404224882845128286226) (lf 125358956118106) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974313) (lf 423388948615217178) (lf 1153061708313116862)) (node (lf 123705863938201) (lf 69823216705591) (lf 141302345490593) (lf 3309863))) (node (node (node (lf 1679505) (lf 14228185172) (lf 1679505) (lf 1679505)) (lf 1342097980676988962) (lf 128106595131529) (lf 68727060930637)) (node (node (lf 7822122132367603810436) (lf 138549740404776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1080961229026328720) (lf 101553901283135817486237712) (lf 9445818463007429755056)) (node (node (lf 981886983952621714) (lf 139654083887216) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228358203) (lf 68725987057749) (lf 3162371)) (node (lf 29140078338083) (lf 34088887451696) (lf 130307766132933) (lf 3162443))) (node (node (node (lf 1302663) (lf 11275477032) (lf 1302663) (lf 1302663)) (lf 4094042157) (lf 14698520779) (lf 139104396091621)) (node (node (lf 100615985504407) (lf 119858981978166) (lf 100615985504407) (lf 100615985504407)) (lf 103366241058964) (lf 6174711828) (lf 1024059)) (node (lf 846764701413228692) (lf 33539064504349) (lf 6510338079) (lf 3260685)) (node (lf 125905692598437) (lf 55530505150531) (lf 1908841) (lf 3342687))))) (node (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (lf 8412526037914533249156) (lf 55531042086981) (lf 8121098345)) (node (node (lf 1695919) (lf 12482723857) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 1679437) (lf 139104127590605)) (node (node (lf 1253401) (lf 138550679928886) (lf 1253401) (lf 1253401)) (lf 34088619008022) (lf 118761551593620) (lf 2072701)) (node (lf 6375612447) (lf 8389107757) (lf 6376087583) (lf 3244303))) (node (node (node (lf 1613957) (lf 11275378728) (lf 1613957) (lf 1613957)) (lf 783718705347707014) (lf 8412670172895966150788) (lf 132506789388489)) (node (node (lf 10134659219) (lf 16912449553) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 1695823) (lf 17114718383)) (node (node (lf 119309428007061) (lf 136352864600136) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136281) (lf 136904298930377) (lf 8523604031)) (node (lf 1318945) (lf 1135011022027194524) (lf 53332690051105) (lf 3326235))) (node (node (node (lf 6198790635083801870468) (lf 10201653272) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128105521160359) (lf 44535120437257) (lf 15906463915)) (node (node (lf 86321931657363) (lf 139648178307096) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 16040845519) (lf 132507057856721)) (node (node (lf 120407194837147) (lf 125359358771296) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297241) (lf 14698496154) (lf 141304358969569)) (node (lf 1335331) (lf 140200551866543) (lf 1013431976446263456) (lf 3178801))) (node (node (node (lf 1679517) (lf 16107044871) (lf 1679517) (lf 1679517)) (lf 11611234467) (lf 8560262138234951729288) (lf 13429788193594314162220)) (node (node (lf 1677910035) (lf 116560312827956) (lf 1677910035) (lf 1677910035)) (lf 32989107363860) (lf 132505178579145) (lf 2039929)) (node (lf 4093911069) (lf 105015911211163) (lf 68725718556701) (lf 3260675)) (node (lf 55528894308389) (lf 4765294659) (lf 129757943210148) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3162491) (lf 1335429) (lf 1335429)) (lf 30239321546787) (lf 117111478853827) (lf 8121032745)) (node (node (lf 270353) (lf 14227767313) (lf 270353) (lf 270353)) (lf 11879686309) (lf 7315529805) (lf 8523751535)) (node (node (lf 18143619751945) (lf 119859250413626) (lf 18143619751945) (lf 18143619751945)) (lf 105015642742935) (lf 118761551593620) (lf 68726792364093)) (node (lf 6375858207) (lf 95509714816837451367415836) (lf 123710025195727) (lf 3178773))) (node (node (node (lf 319495) (lf 13422862408) (lf 319495) (lf 319495)) (lf 26940786663461) (lf 5302198343) (lf 128108474212521)) (node (node (lf 1220629) (lf 92369177608216) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 6375989319) (lf 62129856946225)) (node (node (lf 6789122479188201341064) (lf 123159530176596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638497305) (lf 1117015867454554312) (lf 17249067199)) (node (lf 2214830105) (lf 4228341791) (lf 53332622934048) (lf 3277089))) (node (node (node (lf 368657) (lf 12080701492) (lf 368657) (lf 368657)) (lf 6789194545579406164104) (lf 468418346611146760) (lf 130857723052202)) (node (node (lf 117108525670547) (lf 109962437656616) (lf 117108525670547) (lf 117108525670547)) (lf 7583703085) (lf 62127843434569) (lf 141303419314353)) (node (node (lf 102815008776339) (lf 139653010145376) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 68725987057755) (lf 141304224686305)) (node (lf 11208532131) (lf 860289795624386718) (lf 1876069) (lf 3277119))) (node (node (node (lf 385041) (lf 16912449543) (lf 385041) (lf 385041)) (lf 12550791339) (lf 1486230763086635074) (lf 16175177933)) (node (node (lf 30238650327059) (lf 131953475846196) (lf 30238650327059) (lf 30238650327059)) (lf 103916265447589) (lf 8855378520966094717072) (lf 16712016089)) (node (lf 6241624093) (lf 104466155389082) (lf 105181121517887267174711324) (lf 3211529)) (node (lf 95119098552483) (lf 13624713411) (lf 7047012391) (lf 3195229)))) (node (node (node (node (lf 1597575) (lf 3277179) (lf 1597575) (lf 1597575)) (lf 3691323431) (lf 125908377182403) (lf 62129454227497)) (node (node (lf 1319057) (lf 15033171985) (lf 1319057) (lf 1319057)) (lf 15906218149) (lf 3984911095072614334532) (lf 8523735119)) (node (node (lf 252219172996677640) (lf 136351925076026) (lf 252219172996677640) (lf 252219172996677640)) (lf 3825655861) (lf 573462) (lf 140754468831420)) (node (lf 14966595743) (lf 139100906021037) (lf 140202833862815) (lf 3326229))) (node (node (node (lf 1368199) (lf 15301910628) (lf 1368199) (lf 1368199)) (lf 26940786647049) (lf 647239) (lf 136904835670185)) (node (node (lf 46731190509587) (lf 109961363914776) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 14027448519) (lf 508967238281003056)) (node (node (lf 7969822190145161560200) (lf 138552693194836) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639529) (lf 1794139) (lf 17114718399)) (node (lf 87046200935750735069642768) (lf 8523341879) (lf 123710025179345) (lf 3162407))) (node (node (node (lf 1207006484530167824) (lf 12483354682) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 8560118009301034123400) (lf 114912455598217) (lf 68727060930661)) (node (node (lf 117110136316053) (lf 125355600674856) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849705) (lf 62128917192781) (lf 8892402629997261095088)) (node (node (lf 837756402579759250) (lf 139653278580836) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116994424628641944) (lf 51133398294557) (lf 1157564759124345056)) (node (lf 1351717) (lf 4228358177) (lf 57181383196708) (lf 3195205))) (node (node (node (lf 1302673) (lf 10200743953) (lf 1302673) (lf 1302673)) (lf 3288703019) (lf 13893214411) (lf 15906676909)) (node (node (lf 84022336846697872777953286) (lf 102266795671606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366442524836) (lf 1744981) (lf 1153058409375531192)) (node (lf 10805813397) (lf 4094124061) (lf 53332690034719) (lf 3178765)) (node (lf 125905692565667) (lf 46734143692867) (lf 6979895334) (lf 3162463)))) (node (node (node (node (lf 873787397950718084) (lf 1106053) (lf 873787397950718084) (lf 873787397950718084)) (lf 88858040197222780681601030) (lf 125908377247941) (lf 66528037642281)) (node (node (lf 1543675923) (lf 16107044881) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 14027432133) (lf 16175194319)) (node (node (lf 119309428007063) (lf 119860189937736) (lf 119309428007063) (lf 119309428007063)) (lf 3825655849) (lf 123709622493337) (lf 140754468831420)) (node (lf 12819095703) (lf 851282596235411612) (lf 1144037465621381278) (lf 3162395))) (node (node (node (lf 9740061028098951421958) (lf 17046741118) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 3837174995301750308872) (lf 113263053914246) (lf 1117020815994978472)) (node (node (lf 46732801155093) (lf 125354526933016) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 14966972619) (lf 141303419363561)) (node (node (lf 10404368998033204142098) (lf 131956025983066) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 122610245001371) (lf 141304359002361)) (node (lf 725166411895472272) (lf 96114251522628260181950494) (lf 141302345441489) (lf 3162411))) (node (node (node (lf 1286277) (lf 14630838362) (lf 1286277) (lf 1286277)) (lf 1342104577880981547) (lf 128107668971721) (lf 68727060930605)) (node (node (lf 7822230218758660702340) (lf 139649252048936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1080961228892078224) (lf 101553901350691461298487312) (lf 2089209)) (node (node (lf 1286173) (lf 138555109113976) (lf 1286173) (lf 1286173)) (lf 279256166205571098) (lf 53332555767837) (lf 3187075)) (node (lf 55528357404707) (lf 34088887451680) (lf 130307766132901) (lf 3195211))) (node (node (node (lf 1433735) (lf 12080021521) (lf 1433735) (lf 1433735)) (lf 7315267629) (lf 13893198019) (lf 132507057823949)) (node (node (lf 100615985488019) (lf 123157516910646) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163456660) (lf 5704810516) (lf 1040475)) (node (lf 1302559) (lf 68723570860085) (lf 69825498701903) (lf 3293453)) (node (lf 125906229469349) (lf 55531042021443) (lf 7584161893) (lf 3178861))))) (node (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (lf 8412526040113556504708) (lf 11953868503918762827842) (lf 7584161865)) (node (node (lf 927837191354318982) (lf 12483436602) (lf 927837191354318982) (lf 927837191354318982)) (lf 11611234469) (lf 7315497035) (lf 139104127590573)) (node (node (lf 18143619768341) (lf 139650191573046) (lf 18143619768341) (lf 18143619768341)) (lf 30790016876566) (lf 14497259668) (lf 8389501021)) (node (lf 2080595991) (lf 8389107741) (lf 8523604047) (lf 3260687))) (node (node (node (lf 1105927) (lf 12080685108) (lf 1105927) (lf 1105927)) (lf 819750800968704134) (lf 1630279) (lf 132506789388457)) (node (node (lf 10403094675) (lf 16912621692) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 5436465223) (lf 1144046262788145326)) (node (node (lf 101715631349897) (lf 138551887888456) (lf 101715631349897) (lf 101715631349897)) (lf 3825639465) (lf 123709622395033) (lf 69826371108926)) (node (lf 2214846489) (lf 1564735) (lf 53332689952801) (lf 3178785))) (node (node (node (lf 7379382255801213173892) (lf 11274616839) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521160357) (lf 468418346611163204) (lf 16040681643)) (node (node (lf 99516071190675) (lf 98967321215016) (lf 99516071190675) (lf 99516071190675)) (lf 7583703087) (lf 8781650092566125297862) (lf 132507057856689)) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (lf 101716973658265) (lf 122060489179290) (lf 141304358904033)) (node (lf 2617548835) (lf 140200551866527) (lf 1153045214564909216) (lf 3211569))) (node (node (node (lf 1679533) (lf 16107233392) (lf 1679533) (lf 1679533)) (lf 12550774955) (lf 8560262142083443769480) (lf 13429788191944442740780)) (node (node (lf 30238650343447) (lf 119858847760436) (lf 30238650343447) (lf 30238650343447)) (lf 30789882642452) (lf 132506252353741) (lf 17249018089)) (node (lf 6241394717) (lf 104466222637226) (lf 105180088500219139439820828) (lf 3326211)) (node (lf 55528894341157) (lf 5033730115) (lf 127558718357668) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 2751782947) (lf 125907571876035) (lf 7047028777)) (node (node (lf 401425) (lf 14228267092) (lf 401425) (lf 401425)) (lf 12685025453) (lf 6241755205) (lf 7584211023)) (node (node (lf 252219172996694036) (lf 123157785346106) (lf 252219172996694036) (lf 252219172996694036)) (lf 12282290327) (lf 6375923735) (lf 68726725247036)) (node (lf 10805829787) (lf 103916399665325) (lf 140202833862875) (lf 3195157))) (node (node (node (lf 581639) (lf 14228168788) (lf 581639) (lf 581639)) (lf 22542605918217) (lf 598087) (lf 136905372803273)) (node (node (lf 29138736029715) (lf 98966247473176) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 7449731143) (lf 62129856716849)) (node (node (lf 7969714099905612644488) (lf 125358553464916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119913) (lf 1117015867454554264) (lf 141304358887647)) (node (lf 53328528777241) (lf 8523341883) (lf 436900847076114464) (lf 3178789))) (node (node (node (lf 630801) (lf 12214255623) (lf 630801) (lf 630801)) (lf 8560118009301034123428) (lf 128106595147973) (lf 15839346858)) (node (node (lf 117110136283283) (lf 116559507521576) (lf 117110136283283) (lf 117110136283283)) (lf 7583703081) (lf 62128917192783) (lf 141303419117745)) (node (node (lf 120407194820755) (lf 131956697071716) (lf 120407194820755) (lf 120407194820755)) (lf 833265998702641304) (lf 53332555816989) (lf 141303956250849)) (node (lf 11476967587) (lf 1144019321196232862) (lf 59930162274341) (lf 3309887))) (node (node (node (lf 647185) (lf 16912539772) (lf 647185) (lf 647185)) (lf 12550758563) (lf 1486237360290627659) (lf 16175177901)) (node (node (lf 2080563219) (lf 136351522422836) (lf 2080563219) (lf 2080563219)) (lf 103916265447573) (lf 8855446076609906966672) (lf 16712016057)) (node (lf 10805813403) (lf 1548349) (lf 1826911) (lf 3227913)) (node (lf 99517145063587) (lf 13624729795) (lf 7449665575) (lf 3244381)))) (node (node (node (node (lf 1335443) (lf 3309947) (lf 1335443) (lf 1335443)) (lf 3154436131) (lf 117111747322053) (lf 66527500738633)) (node (node (lf 1450129) (lf 15033573472) (lf 1450129) (lf 1450129)) (lf 15906349229) (lf 14027432139) (lf 8523735087)) (node (node (lf 119307817394327) (lf 138550948364346) (lf 119307817394327) (lf 119307817394327)) (lf 31339772813353) (lf 6308806678) (lf 17181941948)) (node (lf 10671579287) (lf 139100906021021) (lf 140202699612367) (lf 3162391))) (node (node (node (lf 1630343) (lf 16107217008) (lf 1630343) (lf 1630343)) (lf 3837174995301750325284) (lf 113812943986883) (lf 1117024664621449416)) (node (node (lf 46732801122323) (lf 116558433779736) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 14966989007) (lf 508967238280806448)) (node (node (lf 1269787) (lf 139652204838996) (lf 1269787) (lf 1269787)) (lf 8120639513) (lf 6376104027) (lf 17114587327)) (node (lf 88521357631641) (lf 8523341871) (lf 141302345490649) (lf 3211559))) (node (node (node (lf 1286289) (lf 13422878792) (lf 1286289) (lf 1286289)) (lf 8560118009301034107016) (lf 128107668906181) (lf 62129722662989)) (node (node (lf 117110136348821) (lf 131952670539816) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833321) (lf 62128917192777) (lf 9445818464107209818288)) (node (node (lf 981871590655615122) (lf 136355548954736) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116994424494424216) (lf 68725718605901) (lf 1157564758855909600)) (node (lf 29139809902627) (lf 4228259873) (lf 59380406452260) (lf 3227973))) (node (node (node (lf 1433745) (lf 10201735192) (lf 1433745) (lf 1433745)) (lf 3020251173) (lf 120410282221763) (lf 16980484301)) (node (node (lf 87421443301523) (lf 109963377180726) (lf 87421443301523) (lf 87421443301523)) (lf 103366442524820) (lf 51132995510293) (lf 1040509)) (node (lf 12684894365) (lf 8389107771) (lf 6510338127) (lf 3195149)) (node (lf 125906229436579) (lf 55530236715075) (lf 60480119423014) (lf 3277151)))) (node (node (node (node (lf 1122437) (lf 1089553) (lf 1122437) (lf 1122437)) (lf 96218610196643) (lf 7822338331541218279556) (lf 62129453998121)) (node (node (lf 1812111379) (lf 16107315312) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 15906513101) (lf 16175194287)) (node (node (lf 88520954912905) (lf 123158724870216) (lf 88520954912905) (lf 88520954912905)) (lf 3825655833) (lf 136903762026697) (lf 2089087)) (node (lf 14966579351) (lf 1135011022429913260) (lf 1144036915530023070) (lf 3195163))) (node (node (node (lf 9740205143287027277830) (lf 1187847) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 92919941079177) (lf 1646665) (lf 1117024664621220008)) (node (node (lf 46732801187861) (lf 131951596797976) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 16040714443) (lf 132507192074449)) (node (node (lf 10404369013426501156891) (lf 136354072559706) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614297269) (lf 14899962058) (lf 141304359002353)) (node (lf 1008894837821505680) (lf 105015911309487) (lf 141302345441441) (lf 3195179))) (node (node (node (lf 1417349) (lf 15033491552) (lf 1417349) (lf 1417349)) (lf 102816082665643) (lf 8560262142083443769540) (lf 68726792429645)) (node (node (lf 7822230220957683957892) (lf 100067638165556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482805) (lf 123709085573321) (lf 2039991)) (node (node (lf 2214830107) (lf 139654620758136) (lf 2214830107) (lf 2214830107)) (lf 105016045559979) (lf 68725987057741) (lf 3195139)) (node (lf 55528894275619) (lf 34088618950688) (lf 128108474179749) (lf 3244363))) (node (node (node (lf 1695879) (lf 12080783412) (lf 1695879) (lf 1695879)) (lf 4094009381) (lf 14698537163) (lf 132507057823917)) (node (node (lf 711652314142883974) (lf 125356540198966) (lf 711652314142883974) (lf 711652314142883974)) (lf 1499191) (lf 50583239688212) (lf 1040443)) (node (lf 2214846491) (lf 4094074925) (lf 69825498701855) (lf 3326221)) (node (lf 125906229502117) (lf 46734412161093) (lf 8121032805) (lf 3195245))))) (node (node (node (node (node (lf 1161964990027153414) (lf 3342703) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 8412526040113757855876) (lf 11953940561512800755778) (lf 7584161833)) (node (node (lf 1187857) (lf 13422362641) (lf 1187857) (lf 1187857)) (lf 12684992683) (lf 5436448837) (lf 9298240007367613317292)) (node (node (lf 13745439023113) (lf 109963645616186) (lf 13745439023113) (lf 13745439023113)) (lf 279253966913847318) (lf 118761551593620) (lf 8389500989)) (node (lf 4228112407) (lf 68723570810925) (lf 8523603999) (lf 3293455))) (node (node (node (lf 73735) (lf 12214902838) (lf 73735) (lf 73735)) (lf 819750800901554310) (lf 4899528771) (lf 136904835899593)) (node (node (lf 10403111059) (lf 17046683665) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 6376005711) (lf 1974385)) (node (node (lf 119309428072601) (lf 139651399532616) (lf 119309428072601) (lf 119309428072601)) (lf 3825639449) (lf 136904298930329) (lf 17249067247)) (node (lf 53328528793625) (lf 4228341815) (lf 53332555735073) (lf 3211553))) (node (node (node (lf 7379454313395251101828) (lf 11275395112) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104447385737) (lf 468414498119122952) (lf 15973843146)) (node (node (lf 117108257235091) (lf 100066832859176) (lf 117108257235091) (lf 117108257235091)) (lf 3288703017) (lf 1712209) (lf 141303419347153)) (node (node (lf 120407060603027) (lf 136354475212896) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280873) (lf 53332555817045) (lf 141304224751857)) (node (lf 2885984291) (lf 140200551833775) (lf 1153045214564843680) (lf 3309873))) (node (node (node (lf 918828892453732484) (lf 16643981319) (lf 918828892453732484) (lf 918828892453732484)) (lf 102816082649251) (lf 8560262142083443753096) (lf 16175177957)) (node (node (lf 2080579607) (lf 123157382692916) (lf 2080579607) (lf 2080579607)) (lf 32988905898004) (lf 132506252353737) (lf 17249018073)) (node (lf 4093878293) (lf 104466222637210) (lf 105181121531399715726983196) (lf 3350935)) (node (lf 10773132750418941878306) (lf 40686628405315) (lf 129757741613220) (lf 3260753)))) (node (node (node (node (lf 1204359) (lf 3195259) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 117111747289283) (lf 66528037642341)) (node (node (lf 663569) (lf 14630469649) (lf 663569) (lf 663569)) (lf 15906250925) (lf 7315497029) (lf 7584210991)) (node (node (lf 252215324504653832) (lf 125356808634426) (lf 252215324504653832) (lf 252215324504653832)) (lf 855785096552431766) (lf 770118) (lf 141304224653501)) (node (lf 10805829783) (lf 103916399665309) (lf 123710025195679) (lf 3227925))) (node (node (node (lf 1122439) (lf 14630821978) (lf 1122439) (lf 1122439)) (lf 26940786663433) (lf 5302181955) (lf 136905372803241)) (node (node (lf 46730922074131) (lf 100065759117336) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 7449862223) (lf 62129722499121)) (node (node (lf 7969822186296669536392) (lf 131955623329876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119897) (lf 1117012018828214424) (lf 141304358756543)) (node (lf 6509830173) (lf 4228309039) (lf 53332622835744) (lf 3195173))) (node (node (node (lf 368669) (lf 12214919222) (lf 368669) (lf 368669)) (lf 8560081976655523119240) (lf 119311039013061) (lf 15973564586)) (node (node (lf 99516339658901) (lf 119858042454056) (lf 99516339658901) (lf 99516339658901)) (lf 91882494582086001678942224) (lf 53331750395977) (lf 9445818464107210014928)) (node (node (lf 120409073901723) (lf 136354743648356) (lf 120409073901723) (lf 120409073901723)) (lf 1116994424628740264) (lf 51133398294605) (lf 1157564759124410608)) (node (lf 11476983971) (lf 1144019320927797406) (lf 59380608049220) (lf 3350935))) (node (node (node (lf 385055) (lf 17046683655) (lf 385055) (lf 385055)) (lf 837765199746654370) (lf 1486237360290619458) (lf 16980484325)) (node (node (lf 3691175955) (lf 138550545711156) (lf 3691175955) (lf 3691175955)) (lf 103915996881045) (lf 8855446076609906933904) (lf 16711884985)) (node (lf 10537361557) (lf 4094124085) (lf 6510338139) (lf 3260681)) (node (lf 125905424130211) (lf 111063963566275) (lf 7382827078) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 3342715) (lf 1597587) (lf 1597587)) (lf 3691307043) (lf 125907840344261) (lf 66527500738601)) (node (node (lf 1712273) (lf 15301640209) (lf 1712273) (lf 1712273)) (lf 8707709976289488486564) (lf 13758980293) (lf 13503584177088541343790)) (node (node (lf 101715094462601) (lf 139650460008506) (lf 101715094462601) (lf 101715094462601)) (lf 31339772813337) (lf 123709622493385) (lf 140754468831420)) (node (lf 12819095707) (lf 139100905971885) (lf 140202699612319) (lf 3227927))) (node (node (node (lf 1122313) (lf 16644087928) (lf 1122313) (lf 1122313)) (lf 3837174991453258285064) (lf 109964519030918) (lf 1117024664621449384)) (node (node (lf 29139004497941) (lf 119856968712216) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 16040730831) (lf 508967238012370992)) (node (node (lf 50029725442067) (lf 123159932829786) (lf 50029725442067) (lf 50029725442067)) (lf 66524279021593) (lf 6241869851) (lf 140203773386943)) (node (lf 123705863954585) (lf 8523341855) (lf 123710025113761) (lf 3227943))) (node (node (node (lf 1417361) (lf 14227767303) (lf 1417361) (lf 1417361)) (lf 1400875) (lf 119310502109321) (lf 62129722662957)) (node (node (lf 6641530511650192507012) (lf 136350717116456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 797232803100295312) (lf 101553310987325458780586000) (lf 9445818464106941382832)) (node (node (lf 981886983952629915) (lf 138554572243056) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 53332555767885) (lf 1157563659344281824)) (node (lf 55528088969251) (lf 4094042145) (lf 486445941139210276) (lf 3342661))) (node (node (node (lf 1695889) (lf 11274616849) (lf 1695889) (lf 1695889)) (lf 3288703013) (lf 13758980291) (lf 16980484269)) (node (node (lf 100615582834835) (lf 116560447045686) (lf 100615582834835) (lf 100615582834835)) (lf 101167217803412) (lf 6174711876) (lf 1024091)) (node (lf 12684861589) (lf 33539064504365) (lf 8523620447) (lf 3244301)) (node (lf 99517413531813) (lf 46734412128323) (lf 7382548518) (lf 3318163)))) (node (node (node (node (lf 1220741) (lf 1187973) (lf 1220741) (lf 1220741)) (lf 100616656707747) (lf 8412634141899923931268) (lf 66527500509225)) (node (node (lf 1812127763) (lf 16643981329) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 15906480325) (lf 140203907735727)) (node (node (lf 101715094446217) (lf 125357748158536) (lf 101715094446217) (lf 101715094446217)) (lf 8120639543) (lf 119311307448473) (lf 8523735135)) (node (lf 14966841503) (lf 1135011022429913244) (lf 1843297) (lf 3244315))) (node (node (node (lf 9740205152083120300038) (lf 1105937) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 128104447402149) (lf 44535120453701) (lf 16040960203)) (node (node (lf 10182836931263069331474) (lf 136349643374616) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1450033) (lf 14966972615) (lf 132507192074417)) (node (node (lf 87421711769747) (lf 138553095848026) (lf 87421711769747) (lf 87421711769747)) (lf 101717107875993) (lf 14899962010) (lf 141304359002337)) (node (lf 1008894837821472912) (lf 105015911309471) (lf 141302345375905) (lf 3244331))) (node (node (node (lf 1679493) (lf 15301640199) (lf 1679493) (lf 1679493)) (lf 11745468587) (lf 7969930299079227113608) (lf 68726792429613)) (node (node (lf 1237015) (lf 102266661453876) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 132506252353743) (lf 2089143)) (node (node (lf 1946378261) (lf 139654889193596) (lf 1946378261) (lf 1946378261)) (lf 105016045559963) (lf 68725987057693) (lf 3219847)) (node (lf 29140078370853) (lf 32989107322912) (lf 130307497435301) (lf 3342667))) (node (node (node (lf 1433759) (lf 12214255633) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 14698504387) (lf 139104396091597)) (node (node (lf 819742003801809030) (lf 131953610063926) (lf 819742003801809030) (lf 819742003801809030)) (lf 34638307581975) (lf 119311307415701) (lf 745531)) (node (lf 2214846487) (lf 4094074909) (lf 6376087631) (lf 3162383)) (node (lf 6641602578041397330052) (lf 55530505183301) (lf 7047258185) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x263453cc6df110129de1d9830094eb084c539c2cd047129c60d885aa94df1b6c4504a6d812e025434c8a6b8cd21b52534c2cd0d65299e36e888094cb1a242f74a6386da1c62530c1a70b5d297e39e871294bb1cf43884a5b8ab213e24fac40113e9296626a86b894af0ffc2e74a5587ea294e213844694a30e9c1814a4f81a60bda526c3f10a11292e32887189493084c2f94a478806173a522c0ab05ed290e0d580b702191d76408875c948306c41ef4a3f835e1dd63ba8070947b03a42894a3b84fa09dc1ef4a3989aa1ac251bc1a907620f7251ac0b705c528ce05d84fa946306c42d74a2f86de0f6a516c2090be128ae1948a2986de0b823b9c77300a51d6e30a8a208eb31d6c3ac4a27885a143a512c0bb09f1288e05d82e2944310042e747d9901a1f621cfc3eb092e108a1cec39f00c20e724f5c4e513d5287e24e849b0bc128764cb8480943717944194a198db2285e15786ce942b08741284a138ade16aa508c4190a15283e1048300941b0e4438a4a0b8d161c92504c6510d69281e0698504940b0b3411d47818f021faa501c6690e21280621685ee93ff07ec31289fd8cce178a3f9c80d0fe51e263fc876780e21d9c3c449fb87ba1ab42d749f989aa16ba4fbc1b1022527d626a844a93e70e4438c49f182a20daa4f7c67b00cd27b620c85e093d719ec36c46818cfe1a024f4c68b0bdd279e21685f293cb1a2c2fd85f093c70f041b349e1856e02124efc4250bdd1a06340806693bb10642f249db882a14023cdc80d0f3527660cf83ce8f3b20443ce49d78ca617ec2e849d587220d9a4e9c2ef0bcd274623e8544939f103c28049cd8d0a019a4e5c42b0bdd1ede40487b69393106423349c78cde1c4a4e2c4330a1e12bc2f749c38afe2706219850e937f0dec17049bd8802174a4ddc5e50bc6127c33e8066937309b432749b78156074c17c49b58932150a4d3c2130be1265e24c8710931f03c40778978931702ac27c41c1931e252c0e089b5125510d60e985e68383269c4a4898f1296262c21a864304d609b4132889510ba20c438c8711132e0d841ae83950036019c2398497010a142439480a3018e07040d0498f886a262c135826d112a217441886fb131e24dc23f847d003602140a889b0936b269c4a4898b086a09ac1368265112a217441889b506da265c1b083950722006c03388e708e6021436d894706520b8c05580bb015203d445c49b5934e25244c584350c861c624d9c0ab05c926c61b3819f0a7d269e21a898b04d609b444a885d10621bd437b894b126e11fc4d3801b135f054429f49ad81d20c0a4d5c40109ed268e1098300931b03a42884435931609ac44a885d1062268c21a894b0dea1bec4a48937029e0524042897f12f7191c261853c886b262c135889510ba10d44a486f7126e269c29e44359316268c4c6826b04da225442e88310e321c54328897f0cde19a439d814502de05044a18963003602142e783f107de142421a897b125526a63938712934726344d18545126e1bec4a586f712920d9c3958714934726342a189370df6252c39a8366931b262c135889510ba0d844c6894b1346252437b89370a8a269e2cb85950109268e4c6894b112a20c44cc89a2934b1a2432349a38c8e1c9c388499b816a13e24cac5e70bc218a40ff4983800e07944c1498d93160d8437d8543126d262e4c5836910ba22544ca894b133626343278649131620c44cc89490dee24dc23e8085133f0f0c1b5499b932a252c4c583c506d526661ca897e932f2254418847f08ee24dc37b8949072a0e4c03349959316225441886f5129226541b4898f8dea25241ca898e932b19344bf839506d1262e44a885d106226540b8898b029e264c4c6894b0dea263c4a4897f0c99264e324864f052a1264033498b932a05c444a8831126e264c37b898a932b2254418899502a2051449b83650dee265c4a4897f0c91265644a885d106226540a7814906ca265c324864f12fe11f44a480850dea26624cac99f128e20c442e89370df61bdc4a589491336006c1b283a5132e0f0432488fb0ca219a4337831f128a250c3078301132a17424cdc9a306ca265c4cd864e934724dc37d894b078a0d924cfc83110ba22541b28197132e192432784991336006c4cf814908fa019c042829313430adc0e8499f926e1bec37b894b1292267639d87149337225442e847f08f624dc04286fb13330f0c4a54997832e225442e88310576021435084bd1296193437a86fb129224dc0a4897e932724dc37b89490df6252c326889510ba20c41b6817107260e4403388e708ee11cc4c9814b003619243448699128a265c36d8946932f0ca430185f105c2265610481d303a1264e49b86fb1296225442e808513231a8c324498f912a20c437a86fb129224dc1c9847900cd263635186a101091e0640887a68eeb1e043afc0530ebe1dd24c5c97f129126263ad80b50eb31d64003498788fe19324c2c0071307014c3ac880d0ee5260630785d092ff19dc33a806692fb11f42ca853c92f7100448e4979842e08644bbc00700e21d74408878092eb1e04038497387d6191a4b8c33f026125be069850692db180c475496792ca259c18f81fb12d70ccc46349698c0624ba4b3c31105e6259618f832911b9258e4b1894f0bf625524b1c5fd0c0625324b0c01f014a05bc0a9807300cd) (ReplayFast.packedGroup 6 0x130c3528b8580fe166a5c1c021003e0bda5c0c07d00f2166a5bfc6bb0d82191a5bec6f916f71bd448b4b79833a03f25bbc41508bd2dd6205845e96e7184c30d894e808f02440234b71916e03a447c4b6f8dee1be44854b6d850619225b3c3eb081e2cbe32388550d0d21c6324886d8bce212e0e6884a90d3078c4df486588fe11e420f850090c30c9453f485d874e0c6c1ec485b8826216623f83ee90ab191c144864e90a706c419883de90970a140ff4847874e0c6c4d1484383c2174200dc83500352106416884a907f209c42348399072210a417c8311081207e41b883e902f20ec40b481590562052409c825102520464108810901f20cc407480d90462032404c8291011200e4178802810b207c04247f7903e1fda3e7c81d0f9d00be00e802e804b2064012484f80422cba40dc2a916cd011e00e8046808700740214045803a011201ec089007900ee044803a807f022401f403d804e00f201dc027007500fe013803e810b206c042401380260212008c0110109003e00780848037219400d484b90b2006a423c84f0035210e436801a9083217400d483f90d2006a40bc8710035205642a801a9027212c00d48119086006a407c86100352036423801a9013214c00d480390b6006a3fbc84100351f3e41f801a80f701ec00d407980f2006a01ac035003500ce019801a805f00bc00d4025804a006a03ec07d003500c6018801a80a71f3c02940078f9e001a3b8c7cf0ee11e4e3e787928f471f3c3d140718fee01c23bcc8030ef11d9640187648ec7200c3b147e790061f9a3b7c8030edd1d8640487608f6320243d8479790121e5a3c7c8090f1d1db6404876c9017204440547fd90221ff23f5c8110fd51f6e40887da8f7b20443de47af90221eba3c6c8110f191e1e40687868f7720343dd47b3901a1eca3cac80d0f291c0640987009017203c380478790161c023c2c8170e011df640a870080e31e1c03847798f0a01c2029c77d00a51dde3bb80528ecb1de402940078eca001a3b1c763000d1d863b0800696d717fc510498f8052263a4bcc02b12f12b5e3028ad694870c9c5214b3186962cc2594c34b16512da63008a86859f023416741b3811606ca079c02901e5086e015821a89af023c26b44db811e136a26cc08f09b12cbe1428b2e96cf02545b344ef812e13ba21dc035087510de01a8436887300d421c442180461082023c02f008d13c604b84f089d3025c27444ed812e13b2275c09709d5035e00f80d681b7007c06d40d9803e036206ec01f01b90b5e04a82d685b7025416d41bb812606ea0dfc093037d010e0178042808b00bc02240fd806203f207fc03101fd08960198224820300c4080441d8046107216cc09505b1081e0108206837b024c0de42278066089a111c0330445108e0118422883f008c20f420580420812100c0210401080e010820283ff00840ff439f80460e7a5b3c28305b12d960d8832707b52d8e03283a296c311f429e4b5f88fa191a5aec04108c92d6e23e84c496b30c5c4d64b578ada170a5aac04102652d4e321854296a319c432384970bc12d3e0cc8366969b19ac3368066969709941b2477f8efe01c25a4c2a7054a0c021c4c0b707120b8a5a3ca4b0d711dee02987f70ef52d162c0850e9687152c4944b418da2127436b4b3f87e2111259ec0e9062e0c1259dc2ff02191d763ae80068fab20243ea4b39853e0a741804b2383a62c8a59bc36d06c92cd61b68b3381560b8a3e9c8110fa52cc631985290de52cbe0e68204965b01040954b2b839e0d92594c0410a5204c2593c28506c92c9610b85f0964719442f44b2188f214f258fc26d06c92c761b68b1b83a60b8258cc2bf0412092a58bc425098e117a58ac4170bc12c4e1b5836502e2264a588c0710efe1da2587c6510c9127be33e89ee961b184c5344b0b8e2a2c2629f853d052a05c44cb8066960f10b428a4b058aea16bc581c4a50a1d2c06031806507352bfe0cf83cc95fb17f42f94afb85ee0bcc0bb80d895f30e9c1804af783de178a4f0c03313c12bd6169869f0dad2bce00f80230a0d2bc6146839a95df21a40424aed82e2150a3bfc80d0efd2bae00f80230a111e6603880f30f0a200c3cc4ae988021112573c65115cb0b3435c4ae387e2173a552c097012210942168aa495c317ec2e74adf8dea2b4256ec2cd0d6d272628e89c895b70c641814ad987020b8a56bc65314412b56513888895a7025c048884100ee1194233840b08752b4636d88a894d7025c04a8a6a959f17ec4f44acd8072111a4e4c62713912b2e2b7850e9393025c04889c895931814563c42d158b13542224ac3888608ea560c56f15012afe31189ec957b19e404b80950e8e2aee31086d895730c0c4c783008f071e0c0384ab78d321ce255ac6df11022ace0748ab1885a144a557c0ab01be04aa556c56f144d29ae3448a6a955719e452f4aa989aa06c42d84aa781be1442552c45f11112a8e136836a9543194c2e74a9f8c8a0daa54ec1b1153703a408647318e62191a54cc0df01512a4e04b809515252a5e1098304952b194434c86d495271a6436b4a918d4a191a547c42514c92a260558a88951b033417c4a6d8e7a29b2545c34f01a60d4a544c3f10a0d2a1e0f185d0950b19442e74a8381760b92540c4d50b5129fe0f182e094fb1094287411b8246046c0544a7b90ea)) (q (ReplayFast.packedGroup 6 0x34863888715052a3474033849d1a3f17042e48193037534760bb85049a370f041b24d1983821bfc4864d1783f619cc33882f305ee05dc0334d158df2344e0e0890c9a232254008800f105d260e0ee89829a1f00b43af8d0d8956342e0c589749a130c0c15183049a0f02b41714d058c5601042314d038022004c0184d01865a29fa67fc3f10a0133f604780890896221a67dc0a301ad1c5e3a586690e2d234e30788d299f3181c67bc68b19d533d605a87608927134424946618ef61982669c0b519a533ce16283d899e30c9c5114cef852a0e6a676c3f1015613ea675c08f011a1ada4e6c683139933a615281e3112d339e0b985c899cb0ff42224ce38126025c2e44ce189022cba66fc02100462ffa66ec02d0052144a66dc4d719b3014c3f4498985ca26243b94cd7880619545854cd58a2e3192669c0f30a21334619881b107b90cae1958c5a999f195c3594ccd841a17c2665c3eb1993125c20f4c378a7e305e649850886571be437e8c1712be30dc1954cc7885a1112662c6550cae32763b68776986f236c1b7874712b20b3446d885d18610cae37e88db065630da5e9c5a9030616c2195c6fd12be25741958c17193a2f4c5154cc389a6123c3584cc183a630b25e9c1d30cf20d5c51a8b010bce178c35d862312e61072195c6fd11b62574196895f182e32741b78a7f12a60cac2b6836f065a0b8c0558a2b03a619e4454894b10762eac29e853f0a121c6424b817100ce0a1c454883b13261aec5e9432b8dfa252c46d895d06560dbc19688c309e621bc4a58a2b05c607540558c6f0a0a147c4938cbd01821e2c3ac8cbf884e143a65ec1af02d216aa195c32d06de229c4378a71036216bc1ed848907520eac1958b0512e932ee05585089367074c4d94cb9992e06ca65bc4970a8532d62f185e70c4e1072659c6dd10fd32c6164865b0d6532be0478ba68cc31ffc3304cad8cbe1d7a1bbc12f026205cc0de432b86560de41bb875e97b30dbc5ec4cab884a0fba64ccc990a7932a633385e0994f0a1c3244ca58bce328e425864c9943156c64fc0bd09f132763aa8c1699370db45254c998332150a64bc7790f5532562d784890b55324e0b780a501ad28d6337871886f30de451a4c9180761122647c4c908521122646c65f1085322e06581789913147c6324c87892a13a2642c375190706c41ed4c8187fa112a63fc87d001e004c008881296872fd42f841858ab22d0a04fc185013e04ea63ec0df152d31ee0c38181022131e60c5857512e931de30085d298eb15943b287ee98e700444064c718022207a5e3cbc7018109d60e3827504b131be04d851098db13242d74c6b88f213a2634c6dd11ed319e20c85e898cb10642804c6383aa2612630c4130a01317e5998504982f305c1ab8b7c98bb12b42874c4f8efe313c4ba4c17982e316e37e88f098b3100c3ba4c578d1623aa62ac0b90225314e3bf897517fa13e427b840307f61dcc059875c98a302e40578c4f8ee60fdc3ae4c4d8fb625d2625c5770a21312637e894a988f1bf44af4c4597fa2892621c77f12ea1e0c3b0877317fa0fda0e7c1cf04dd310605e80b50ee61ddc3ac8c3f8eda083461ec03d046d30ee5ee895298730dbc5b24c3790c2254a61ac847120930ce33785e298631b7448242a58112023411d42a185420a9411a44fd8efe25d43b98bfd080613f2617c77f0f0625d43b98bfd07ee266c3b043f787ee13da616c3f10bcd30ae1b68714985310042eb4c278bce20ca612c2630c91308e1b78c2183520f6a60fc55b035e16aa60ec6dd118d306e1bc8c19817a0b8a60bc6fd11b6257c38a871106da19bc1928a7f12a53056009800f0065304e01c8238982319cc2f34c0f8072112a606c66f12a5302e32a8c0989a61ac2603c66f11312c2e0f185d696131c54584871095db1c4433787150e220a545758b0b15da05dc03389970a8602945c44aed852a2bac28285090a3a127c20f806707d62bb2602c6210d162512601c3f109f530061f881d317ff19bc2f34bfd8ab6155c3af4bfb865a0dda56ec4d515b92fb62ab8bec97f3198c029880097ef078c544c5d315120b925fac211041a25da5f9c36f05c52fc626385a897df1dfc3e84bed899e16a25f5c5e50bc20a4c0ff4be9943e13a25f3c2cd07b10dde1bb8be583be0b825f1c2cd10a51e4e20380bf0f261f5a5f0c0bb17bf151c27c4bdd8cde1c425edca27124d2f66166832507b12f5e3c580c097ab19bc2f04bd38bc617943288679083225644938bd18c362f3e1668a58979b1b7447e4bcb8bf217425e4c6dd11b92f1e3c78776978b0e9c4824bc3811e022c2d748919122004c007801110052f062038007800e1f5a0aec17f013e057409c4bbf8dfa1bfc4a04bbd8f2e1e0a5ddc6510e212ee62ab8bb7880613da5dac56f11c92ece1998bb1865223125d7cbaf06420cb446e4baf918a0c64463486186de21825d6c6fd0df6242a5d5cbab0aee160449b4bab929615bc4a044bf84be192a25ac4b5097e11925d4c26d16252e9e26984cd0ee92e9622784550da52e8e074851497432e844638337115d2e86191832111552e7e0cc8154973b252c2a58940973727bc0338b998836179a5cbc2b5057207425cac26d169a19225c9cb4d0c8d2e4604184bb0c9e21541374b8f897e12ec1f74b8d833a03fa5c5c4bf08752e260cc8152970f) (q (ReplayFast.packedGroup 6 0x192250dc2bb079d077e0ef8a1b1b4d2e7e02d800d001600242c885930b1a2e7c04288030dfe20244cfc26b133d32062c68b9e9437077c41383b3001a002c0048da51042149c6d5834b101a1ea618989a2884f0ebc107830083bf36cc41688270b3e36944108313001a002c004881f1aba14944158c971076286c60c8c6303be0ebc59c83dd03661e9c3d4876d084d318e18983fd876203c418141df904e0c4c6d9882d001a002c004881f1b4a20846ae85251436306441582dd103a206400f801d19021dac4ba84290a1e144c25380df01de111422483fd07e600ec114834f025616f40ef82e106da0e0438a883883bf207440c81df18c5320641383131b6620b4006800b0012207c6d288211aba149464b883b14363064415881d1032109c3b4876d0efe10a42878513094e03bc22283fd07e61ddc3ae837d03b20b8260cc37f1831109e006800b0012109c1b683811b7a20e250dc82b004600842fc86151435109e17182e1016a207440c84270eba07540ec803b1901109e40e83f3084e13dc22284470912367401d4231857e082400e80210bf208c41278822992f36944108d5d0a4a20ac6d9882d104e167c189881d10320ecc1818d8701e2326c6df8dc107b60f640d98b39192d3706004800b001a1bd461588389b7f1614214850e99370024005800d0dea20e416e882706260ecc6d9882d001a002c004881f0606037c00f8da5104200746ae85bd02560d3c11480f10a4a20ac2cf874b003636543488dbf058a35fc64d83d89b7f361c40e881912ea1dfc3b487a5007606cc1ed837d19031d7c6c48c809b77068c0964d5d85ba36944108dab069e00340058009103e08a46d9882d104e36944108313103a206400f801d001236ec6ae812d01be04046dc8d09060a144c0bd836d05c60b8405a81c51a6d3576413800d001600240d18a2f1aba2022517c313074e28ba6aecda5104206dc0d188270626016c0048dbf06da0f6c1d283b310761cfc6e0815506d6370c39c82b51ab9370e011801d0ada16dc287842508be10b44154dc18e7e1634388853d0c7e1ce26dfc1a31b6620b44138313003a00846df83db06060c046c383dd06fa03c410482bf1672093c2fc8dbd107636fc40e8819001a002c00487150e961c6400d86510d2228d44ba8833148e1d7a6dfc827076620ec6dec73f0e2936ee41383131b6620b46d2882105ba207440c805d00b6007c00e800d0016002441c83a307020b8c17080bd1b7204b40d183db07be28ec1d783b11b1e27144ba877f0ebe1f0c2b082cf0cb21c326dcc82706260034005800901be04040ca830303360e9c6dbc367101136ce6d288210a362bca6d5c01f003a00240978133031e04026d2c8270012003400583131b4a20e46d58d749b4b209c1898da5106236cc1b687150e7e20ec6dac3b3135936ce006800b0012288c6ba4db184d60daa6d7c213101936965758da5105936b61d98da69b570e045114da98ade26326d3c6db107536964138da381d206c418980bb02193686329870c967b084c59e4d9f83c60b926cec1df0ebd35de6bb88309b37199c01180210c4a17a23e4c7650f91366607885109b2f0d94324836d0ca21c326cac5f9004600843078a1a9b27165c29e4a9f829e2a7c2a04d91807e043a6c7c023004217e42fe8a1a98470eac6114d8d865e288a348c6910b0a1c920b1c3dd02c60f626c5c2c516921ada6c4c487091213da6c3cd8307b636160b2816109f1360e0b5816709f1360635b83d50b6135fe1628b490d65355601180211aa935f60f28d7b86fa0b826bcc26b0c9135de006800b001215646bacaeb108135ce27a82e49ae306043ba4d6f8c2e2a1a6b6c593010935ae06f81a3025535a633385e69acf017400e802104a2095415582d89acb0b3411a4d63842608d26b0c2cd0d161aca6afc3810e192176166885c9abb1a840424d5b8ca6006a6acc99b03ca077405e8d5788060fec4c24d558ca2194c6134d538976150a6a8c1930379353e32f83830e193536339867100cd352e06982f49a930db417c4d418c5a119a69bc431086625da698c3970732019a694c6e91a520fc469b8d4111860d2c6988c3a9a8334dc69486dd120a1ba418880e9115220ec5288d41122d351e24f87109a872bb46a0c7151a731c441c98395093e019a69bcd3912a61bb46a086510bc6074c69b895e9a83257c69483f10dde0c446a18d3912a6257c69483f10dba241437686ef062222a4453886f10760d2c46d83811a820b8417188470e1a24d40e981df03aa02d405e89170aa215842f189410eee127c3b0867308620f9c03384691a8b05242a14d43918628cc49a8d418702317a69cc95f1a520fc437783111a620d2c46183811a720b8a69fc4e708c934f61f4843a9a77139c2e44d39815602ec2828934974715d45d14d3787020c441704d3191b634b60f18c769a531bb41888d2912be34b41a588db1a6234d61c082e09a531bb437483111a52236c6988d390ca234dc4e38d349a73236c69887131a6f0db41704d298dd21bbc188834b1a5134d65b489529a63074c0f18d309a53230c6948d3398560b8a698c5e512a534b637788c31a5234b44af4d2f86ce0dac14383a29a5b0c4456c4d2b86ce0a1c1b54d29815602ec28389349a4f06342e14d25859a186c35b4d23860634241d8877e90cb141464988650a85) (ReplayFast.packedGroup 6 0x30a62618646973f0ab416c4a9f84460ae464b4a5786720bda413c7b50435136e15184da8ddf071417044db853a0f6209ec00d0012002c09e8cdf107104f602f86f5010b1b7c41d405f810a20d409e883300be366c411405f80be209c6d289a2884f03bc181413d801a0024005813d102a369402f8827153e0f6415f8085106a2e7c1048daf003a0084318824e827b003400580090dde207c30a813d09b6295c21344db801a002c00486ef103e2a7c09e86151b4a017c1ec82770ba1109e6d2805f001a002c00486ef103e2a7c1ec813d173e0a7430a83db010a207464081650ebe1f1421382cf105a08ac614413d9b4a017c4138301103a04f42488da500be003400580090dde207c54f83d904f60f6c0b2875f0fc61f1430a8085053a109c167882d045e100422584470b4e129426d413d9b4a017c413800d00160024377881f153e0f6413d861507b604f4412801f00422e7c64083ff0916112c117882305ee0d14408810906053206006800b00121bbc40f8a9f173e18546d2805f07b60f644d5842710812e7e4138da500be0c02213c81d19021d7c3e2801f004204f441282f7010a1bbc213829d059e08a41a9851b173e06a44184c81884e06bc0d588310a3620825cfc01f004204f441282f7010a1bbc40e88190ee61d7c3bf87a70f8a0b3c114822f06a6040c64781b2953f04f4412801f00423522297c1b114e208c62d884a709b102166d2800d00160024413813d104a017c181801f00420bdc17c836d07b20b3441183450461017e09e8825003e00846a480090016003441383a710120ecc41d83a500b6017c41a8699010a1d1429787391902267a042c00d0012002c41383b300be20d409e8825074e20246138839010a20cc377881f1b1e0ec41d7881d103220c46bb870d1a9e19744e2877f00e21f843b98805035e1a5c2d885ef085a1362297c7451ada1ce2042c023004235a202fc6a7001a002c00486ef103e209c213813d104a0e9c4048c271072008c00f802105ee36e46aa805f1aee2084292851b068a20ac416875b106618f42f2405f80120034005813d104a209c1d38809184e20e437b8803003e008417c86a7076620ec1d2805d00be040c6d68b9f0a5e1a1c0428d950c91021635086a3153e0212297c6ef003e008409e882505ee0d4c01185e50c561bbc2138aeb0a5d36e66aa870c9b5b36944188d7703621c342d88dab8d5e0f7a377c427027a209400f80210dde0bda6cbc14f0a7d309e00f80210feb0e4417c4427827a20944138023003e003400580090042109c1d283a70766202441d87f505f20db41c888391aee1c346cb8651184d365e1b6800d001600243868da10dee194441a88030d32365c2cb8595010a267c135853b0c95365e6cb8d9586c214fa3fac827084e0ecc41d8009001a002c6d6873f0e8a20e400d859f001a002c0048dab103e04f4412801f00420be41b68d95104e0ecc1d883af1b4a207440c80231aaa141c386882d0dee158c2b089c512ea1dfc3bc875f0f4a1fd4165858907be36ce4c681b29b5b00340058009084e36ac40f8827074e20241d9883b074a04f4412801f0042363c17c839110722e7c39c86890d32006c6aa86b1098e17026d5cdad104d109e6d284269adb16446b64da5827a20941888b829b3b207440c85f30be212b44ba875f1ad7100c2e78af3892213da213c8270606037c09e8825003e0074006800b0012008417c836d07b6068c096823181d220420efc55109f104f60ef8831027a20ec2bb882707660c4c105c725060217b4287413d8db6082c004800d001604f45798840827b08c41058d6b084e04f4004800d001608c440481df1062207c4138313041635ac1d2842718c63694410881d1032016c00f801d01be0bfc0968dab034606f40c68b050b560d9c4ba836d1b662ff26b5c82703be3694410831300b6007c00e830301be36740964427904e36944108313003e00741d78b391a120f7406f8dba8417209c0ef8831001a002c004881f0626369441082dd15d620b46dc8229069e35ac21388270626077c4188be51832318c40e881912ea30bc5fe875f041636241828dab0b5135ae00f801d0aea2c146b5851097cb0df45f24db9904e0c4c6dc8dc7875e371610c83009b73208c413831303be20c4575882d1832318c6dc8303060203bc6e18217103a206461785751a6e143a6e1c37d05c2370613b83d89b73077c575852b104e0c4c006800b0012207c4168c630462207440c8023004204f407782ff1b56143c69b843312ea1ef46db81dd106618ac2f24db785c207241be825a9b5714346c785f2827b209c18981df10623064631881d10320c1428885130ade31e42ba879d027a36ac6db84f707c625e26dbc81d0b462ff41be8db394760b826d5c0b5014136760d181bd032206346ce476f86fe06bc1ed4231904e077c4188da510420c4c40e8819001a002c00483a706de36ac4208db30a3e20ac1ed81af03520b84171830106060f6404d822b04622ce4060878b0f221dfc3b7803b191d36ce16e805d00b60d5c1cd836f104e0e9c6d288210626007c00e83db034636e40964dab904e0c4c1b782e1074e0c040e28c631832077c418881d10320f6413b8b39185e369e2ba89c09b3b209c189800d001600241ed8a2f06da36da6aec4ab0bdd326e0d183da985730ac1ed4c978562)))) (q (q (ReplayFast.packedGroup 6 0x20241c8866f0cee25fc1c387250df615b4401814906d2190c2a0438780120e440198031074a0ecc4ea883f02de0c3c17c833904010d062c383b70e490cf62bb85a8861b1cfc38842f188060fec4c1422d938a10c423683e6827b077c09e820d04590a8628984ab0a2104f62e88843027908b65fa8975046a09ec3af420d84220a842f841e181ce14440c1810c821f17440f081d7041a1ae41198113021e05940718984841b08340b2810d0226038c11987610d661f94006420d80a61ddc3f4876109ae038c252851283bf078409ec1d71309017e1978a230e12017a042c6df107d017e19780bb00ba13ec1fd840314460b946c181e50eca1ddc3f787610ad2038c29b80a080bb0774172401f8cd21b3a00ec5b708bd003625484d680170e1c1704009827a20cc647800b0012003402f801f003a0ce44098341103e0cfc4088aeb105a02ec01185fd0452207440c89c509f6100c20083fb05ca077402e837f1b0e290c0d58d0707be039c3ae829f12e9017640e88190ee61d7c3ac876b01c63642011c37d03ca0ba200ec00d00160024406813d1066008c00e805d1062077c2798cdf041a204429681b1061a2054042850f162e16ba042c05d1062017c2bb808483bf0024006800b1ae90176006800b001201744018d75027a20cc006800b00122034300801f191e017c106881105e2078c0eb8825067a207c4e2830b045a2bf42f8848503be20e461386ff1051121609e88330c02207440c80af1a6e0b04153823902160f72116c13d1066075c0f0881d1032084411689750efe208c05c8c510a9e1d7a178c00d0012002c10688110b3e203400f8c8f00be121441b833d05e1121609e8833001a002c004880d18ee0fec20186010ba219444de820d1022323c40e8819138a0c2c41085f1058e121415084f912ea154c3af4821827a20cc185800d001600244068601138a207440c821117ea1dfc05780e30fc2077c5cf851309ae20e441d85ed1a4a297441a430b81ce0c2a242c0b9046e08d40838c410617160c288420d827a20cc006800b00122034300801f191e083402f405d827a20cc006800b00122034300801f191e017c575882d00ba08361a1833b103e204c6b781e318ee26f4185405d827a20cc299859f001a002c004880d0c02007c647805f1022208419e881f138a121410685f10d122e0c0738c5900ba075c2e88237046a194408382bf059a310427c88350ac620ac36a874b10713166640805e970704f44198c8f001a002c004880d0c02007c02f8821067a207c2cf85331022083416385f1090a27142888b8318b206ac6ce8c818d2a0212163c2c703c208d262cc13d106600340058009101a1804647881d1032043408880b9015e31041ee8235054e075c69b4c41827a20cc40e8819058e0b041198c590ba52e0e02f858701090836242813d106600340058009101a18044e28c8f0422083402e8511170606940c58111045e0f725c1c211041a017409e88330c02207440c89751a6e1fac05784f909f6208c0868403045a06ac2b48cad0ba1017640e881900b9121609e8833001a002c004880d0c02271440e88190a262bf407380e304222fd44ba83fb07ce1f6c2e7848508d9208e09e883309f60fec300881d1032043c08980e701c606ac5fa8237047207841608d9c90430034004800b1022203464782f1902602ec178430d8c0210b42008acc8617123c41042f1827a367c419405d81ce038c69b405b8aa213da00fc00d0016002466f881f0616007c00d8d67101a04f4419805f00460074006800b00121b7c41d868b159e10b46928425102a00862638460803f017402d802117060e6c00f40219882007e0058009001a008400f82f110260c2c66f881f027a20cc575882d00be008c00e86df107617f4640883110560c3440a8461084a10ec5c5850f0972160429e8802861b04f44198aeb105a0034005800919be207c2fe830b003a0084186842d10462bf41048250905704f441984c709ce20ac64bc401198d3206006800b0012017c36f883b0616008c00e86f50aee20e42878a27084a205438a87190d8e1182620c30b001a002c004805f00ba016c011801d00420db436f8b831076204c1d18c410d1219a4324835d04d61c443a588310aee312c2878a2701be109440a830f08c2088c3668254988304f44198c8f001a002c0048cdf103e17f4185801d004217c4104825114fe20325cfc5810a21294e0d8810c8617007c010830b19010fde38284f68617323c2fc813d10662bac4168819061620d45cf88230c6220ac20085cf137a09fc0ee84fb016a02ec05e8a53091612441fb844b0eb21da401d4a53903a20643af87730ed61d6401d8a52973f17e409e883303c60c3463b840310430fec09e883303c6207440c82e517ca02ec620430d827a20cc0f189bc8617337c09e86a70c6e1a9c647800d0012337c2fc8aeb105a04f402f805d0046007401086350616325c06f830d04961b7c15f82d91076020c03f868b189610ec07e86b71062131c292845e861b0c3402f430b8d4e04f4419805f00ba007c00e8021074a2e7c12582090616279441d83c110520dbc51183db1042068c5964bbb9776173a6aac56f0a2135262ac84f6991f323c41b8cdf8dba017a647c311003e00846474c97827a20cc02f830f04121b7c4f2883a991f0ca4640c2f71049) (q (ReplayFast.packedGroup 6 0x22246698dbf1779377e28d8ad29bbb21d46c6888d05c602ac282851715a9376e05d88749baf186c5344dd591521e5c44c807500e601dc39286fd0df61a2433788851122192451a83610a7e16d45694797913a1e5c4408a0b8766282a3cbcad30b6a20f404382fd1baa0ed41db8dd70206149428d8889111a36fc28884010f0613ec3cb8c6f01e537662168ace9baf21d4288850f01c60eb444283b7076a20f4043807500e601dc37d88910a7a14fc23f81511a6e070c3fb4a4b8722292a6eaca0b1139374e30a89bc9ba336ac2d74dcf84fe2fe26e6c0990fed372e13d83d89b931944355871906da0f626ddc15106d136e6200888899b3336426c4db78fc613626d7c07500e601dc2ac8551112a16344484d9d8ada15bc6ce4da582a2150a54ac097012a2a526c8c97507061d7a6c7c3f10bc133fe0998131014604025a1c66f11492b4e41e80970122021c6c88d8f19fe289c4448ad3111a14442878425086210cc552846507e218ac31184fb10f22274637868b0e4a061c5a14ad395a6188c20c889d154a27a26c8c097012201dc2fc86091b2a22226c7c577112a024c2b680970b8533fe44c8d91112a15dc44c8d91112a1c7403b80730b3617f40498091010e01d467f88751b4a14140698c7f0a22037c098850f086210b42198aa511120fc456985d303c621e419f8d8f131e22026c8cd9119c533fe44c871d00e601dc44a859b1b4a141467f81030bfa01d403980770b9e194437d88911b3636b602b80590e3214fc4b083911925369603a807300ee22342878aa507e20e7c27b85471b3b14f44484d918bfa1b8c6c88d9b8dea22926cac4651a7a119a6c8c097012602443a585c3113a15b434589e5159e1c94212842d154a0ecc44483f108ca174c0e285cb107a025c04980870e96170c44e86370ada1a2c4f28acf04521c941a08433076a01c43dc821a9b1f2bf4216888913ca18c444e4d778ce2104432384c107dd35d61c88364987b0c1407780e90602061c2f8842d169234dc3bf81d70ed230f26b6c7230b1133264b98cc88cc3156427b899b017a19843864d6984da19326a6c2f705e605dc6a64d6785e635661c6838f00cd354e17b82f30bc617940bb849f1a9b0a540334b4d969a178a6a1c767100d268631f8293134226624c8c26b132134e6135836505761922698c3470692010a690c7150e220e543404d1790760e6438a4d0b89ce145c2e04d03910200440078013107d337e48a8af9120532b619483811abe266c17083f71832198613f82f1091e1982647c0cd01aa0552641cd530a7d320643a80110026003c4084c5986260c02628c4d30aae0cf2622c17701ad310646288dd108e237a60ac3350362298c1ed413d85961dd2005c1e50015001e1f881b1020613cc2cf86e3107a025c048808700ea01cc03b85090a0202ac298810d022610f407380e3000e22442b7850f160a29c46138425091a153420284610fae17e43b8813d007d001e0d883f10a1202ac08680e30dc6040c2cf85010a6210f4279883d00e601dc60a859b115214fc29e8577014a11fc5388c270fee123420281c3000d30561f881b11829309e1f1850e982b1424055810d01d229e25d4c3f109e632ec1f181b1107a0434089850d01c61104538848d080a1f443eb87590ee2075c01f4b9b8ca21aac587c71906da0f7a3dec311045210f441a8875067e1ef44404a418b960b7404a8091148217f457e8209049e17bc0e9884f0d122c3c2e84a418122025c212846107e2172c188809500b217f42e785d30ca2074c1278a6d041222742f886890d5625cc21187190a3e0db45208874801300246a14b95801234e25c9c0091a612e0e0048d02939b00244e64b81801235325a6c0091a2d2c5e0048d20961300245844b138012305257dc00917352bae0048b94944700245d4407b801201ea4f7c009170126ee0048b9280f3002403c4031801200c203ec00900f900ce0048032806b002401a499d801227ba4ccc009162526560048b4c9327002457d468180121a024c2c0091375260e004899480cf0024033497f8012264a41dc00912fd20de00489988f7b318c41e80870bf218c444e89c5106e10c455c83af074e25d43de880b0a8e355427b899b05fe20cc6db8d36906f2714631883d010e17bc2898afd0d1e0bfc10b8dc318a520d604380bb0362008c0898c450ed600fa419cd5909f120c624f841e905b107c284482b8a3e04b2414c4970901209614682d890470cd4641482182e2054a40ec74b0e211f9632985d08b6f0a1413744fd86320b82242c4a71a150e1e1c38009090a207c3fb897f07321f94004866f101e19a400d8485103e183c3fb897f0732056c32880250f9e1c5439f882f0dbe20fc27e86b10d66302c26682c505961dcc2db8d229033334440843878cd2006c40b868b070d1f96188833505ea033c4084387870e205a27ec009090a207c334801b0cde203c3fb897f0ca21f9418f83990e2a183c0ad80250f9e1cfc41785d10d1a074c17c80ab019e03544088841036228ec347810d01ca13f23f2c66900361a2c40b45b78c1e056c01286b10d660b2c0788cae890b00243fb897f0732267400486dd107e1fdc4bf83990cd201e403d8817079e0ecc24282f502de275429bc6fd101112161cc801b06920d1c408880d059a1c543a48cd1105d0e1e00487f70dfa) (ReplayFast.packedGroup 6 0x1a246718ad31bc6379c2d785ab010e21d42878a270bda222426c851f0c621f8c44688791bca2ff26f3c5fd00b2225441e8087035e06a43bf87730a1e17b421688890c6221e46f2c333058d378e02c8895192a06c443a850f085a222428f8bb911193786248848b0b61377e13c82ce9bbb0cec1794c6d8af631b202fc059112a1c7441e808700ea01cc03b805f074a0eb41db83b5110a377445085770a221bd42cd86fb114a2244287853f0a7a054423f87f71b5e070c1b28d7506da31fc69b832901360b8a6eec6dd0e85017e02c805f112937560e582009b6b195c3b94d9b8c02269a535c68b113a1d1c5354a3d8cd21c623a1c8810e8621e418d83b313451d0e04b80950e86227451e86891b6a228431786d70e8e366a6daca3d1102016444a831f0aee143c2f68a769b5f01cc02a8daf002a09b40a94daf80ea015c3fb815104dd338e02c8097012a1b5c36986690ea128f651e88a111020ecc03a871d00e60f3c03b86f50e4a1bf437d88a50ada2214448853d0a7e11fc0a887f704da35d41b28c7f06da17f427e81d319c328b40e84a3d8e86227437a88a50f131d1c501474391020ecc02c88950d16017e2bb872480b3017c4528ce300b222843a18cd280b31e244468a3d1112145c02c8ad31151016604980970f12223451e88890a2e170c2b68a7d00b12dd6328843480b3338c3a28093012e1e244468a3d1112145c2e1858d0e5a017c048807700b2117c5ba841919c135b60b283da980f02ac17180d310f928f66718a3d180e22a43a28743113a228430c8a00947b35b451e4dad8b02289a6b6cce300be22943a28cd2947b35b44548ce30f12223404b80930dbe1ca444085c3085a146c51e88749adb1a2c44e4b6788262d9a671c05f114a025c04985c719c616346694ce38f122234671807300ee025c04985c70b3a146c6ea478980be22943c48cd38dea22a2648c09301220154099813101460372183c31f060d317641e8087027b0b1409e4bbd8cb60b2c3594789977a017c45287890e8622843a2889d0126317404b8daf0b86149444486190aa21c742cf842d144e144c0c485ef107a021c3ee868f0ff1317627b878907e23174552c09301222a9427c85130156037c0964c5d977a1d0c4508745113a180c3c4883d012602440438525111210b41f9850f0a2613e406f8189013602ac09589c50be62fd44bc8879067e22025dec789020620f40498091010e338c29385251142222462e8bbd113a186427b83f108020fcc44c84f9015610b4513851301be062404d86df0256220466986890bea2c9410989790eb2132c3b48c9099a70c44450889d0ada1b7c44088890c3220f40438739074a334c328846f1571334e2f085e7048a18f25dec78919c6149444486991779317602f88a5012e024c6d785c6977b025404b86d50ca22dac53dc66711311e263c4809701262ef46038a7b1151301e02f8d9a977b15b42e34ad5863a36d2502c6dd11411fe63b387f90b11258607385870a2120b636f88a88fbb12bc62e478990ea017c452859f107a021c3ee86f511521d0c45083350dbe2204074898d1a1226b4150818b0f1235b23f6c61d00720cc450247dd80be1bdc45247978cce363a237c4a7095e1ac202fc093012e11bc3a488a10e7e1d2c3cb856d0b8622a444e807500e6015c03b80590b02224466988990c1e017c446851b0a7e145c29e847f083e20b428486510e1e190c64989611aea0f3c18482f3021f074c2e8405f88de1d24450873f0e961e5c039807500ee22a444e85850b0e167c02f871906da1bf4442839118fe0ca408781030e462ef2087c46f0e92228403b807500e61cfc454805f0e321bf4442839118fe0db46c6887480bf043c23787491142024c04b873f0e961e5c2b685c30b3e2274454807300ea01dc2c0889119a62264328870f0fda149443a860f107a021c2e881d30fba0bcc02f84f8821f11bc3a488a10e7e1d2c3cb889d115201cc03a80770b02224466988990ca2183c2e8846f0e92228404980970e7e1d2c3cb856d0b86167c44e88a900e601d403b85811122334c44c86510e1e1fb42928875066a10f4307883d010e074c3ee84fb09f2100c1fd810f10f236d4440833900bf017c63f47dd815602ec3ee47ed91421d6c44447dd85f221f22b3c47f0a7911be67187111b5a2284237833510ea149428d8889111a19443ad8c0688df2f7456a8715115211bc43e849387221bf4442446f9b5a228444c80970126171c56a807700e6167438a836d0a6622a438886510ada338c2cf8ddd111a146c28b8875111218542e88d07197e1944381883d03ba07943348761113a1f746df846f05c61fb44468087015602dc28487770ace0fc42494ddd9b5a228404b80930b8e15b467185110e2a0db438886510eb620f404388890a4a21d407180bb144a13ec174805d07f60bc40f1875d02ca1dac01f811295ab025c04985c70ada338c6ee852515a9377604b80930b8e37562b68a7a9b5b338c28c888d0a46222438886510cde22642008669113a18442e7482d8126025c2e180590a2e36b44164cd38f2e15b429f866f146a22a403a80770dfa22141b08cb98d4a19225dec83d010e0f641ed8d87058a32e23cbc8a900ea01cc03b8797113237541da83b3075a0edc4428a3506da0e4463f83291bba377c4468103107a021c1718ad30a4a))) (q (ReplayFast.packedGroup 6 0xb8c448888508fe09b46d787f713c622041b383a5060602ac54c4a6d8712228437c888513261aec360800700b22254043807500e601dc5368c7f06520e040058d5f0dee15642ae855f05c622443b28b7f0c921e4423f826d1b9a0302536c389114214bc37c888513261aec360800710ea02540488075152a220418f85d11746074c43c83450496089c527c26d0c91264e4c9805f1152025c04a86510d321b4a4c9c05f115229e4450852f000e21d402c8895063e264c38685590b9e29b4446499391420c7c297838110fa264c5d18878932714bc0038875012a02441a2810f04a914be2fe88a0871322841c485f90c1e14ba1c4c8a1132622941c48a4e9747084c5498afc9737034c17c4a93842617c4256883d010e30f21c4c38910f20ccc41e8087152a220410985f115fa296e2568c3c87130e2418f8a9511010e260038875068a016444a8389012a024c04885d103a6092c1048a9511020c1406f812b0156034c52d888c949f016444a88a50712001c043807500e601dc63f8329070217446af81e50ab215742af80530eca173c17187d70f220304001809b156210124c9c8a11326222403b807500e6293c63f8a9310f21c443288a869527293c003887517360cfc4408ba315262234699c51f0a092a4e02f807700ea01cc63f832900b22254549889d0e0620f4043805700aa3064699871b06da0e6c27e82e306ae079405a8d0f05e219543b984f70a8e1e1a699cc190ca2343c171836f1829343e41e8087016a343c27b82f10ba1343e27a85ce982b306402c889500be021c01184f90aae151c5e5c77b0ef92e8e03b807500e631fc19480ab1a652e6e03b807500e6293c63f8329173602ac03b807500e634cc63f4b9b80ee01d40398059112a001c43a8093165a037c2888d550ada224454a8101014e14fa54ac05f1059293e549889d00be22a438a836d072222145278879152a0c7c53c4a958126001c43a8a95111a0d144428059112a0254048807500e6015c03b8b9b01560314177824b0412073c2f886890c9e13e42a3889108fe1fdc10f8af911012e6e049800710ea0d1402f88a9165a037c36f8a5111012a561a2851f01a62d52527c05f1152217453c499380b22254549889d09aa1c44328899315ca21e24c9c8a10e2a0db43888651000e21d403a807300ee264c4468a4f18fe0ca42e78a6d87e2301c2844a4f932622343888651000e21d41a2810f149d264e38886510eb514be4c9889c8713017c4548653152a2272075c65316d1001e297805f11520e24075889d14da1d0445085fd00b222542e98335000d29b602f88a9152a2f2c4c9438983a603ac081805f1152016444a883d010e06c436f86db11020c74074810d147602ac1c4887d05ee0be41a9836d04520f6c1ef8ba9053e0ec43e18a438efe10cc5d1438980b2225402f88a90db622842fe86df11020c742978a4301d6227402f88a914da229454a87411142016444a83350cba197c0d8808703c60e041c48b9a97530f6c1ef829f059d2e6e1ed83df0ebe0a7c3e282ce96d701dc03a807318fe02ac56c4a6d81d62a4c44e452f81d6227402f88a914da14ba549c05f14da22a2297c88d01d6227402f88a9114a14bc3a08a95132617e43168db90b9d264e02f8a93115114be4468059112a156407580871142264c32f865d01721d7c3f189ab0a5d02e605c84f89327016444a85fd0ab203ac0438b6b0ba2173c386840304fa13e405c875f0fc614ba075c8351142016444a80eb114a17ec32985cf0fca017c454883d010e06c419a8a3b132629c46d085b108de0e1436f88811afe32bc26987730312348a4c9c33500b222542ac8007111903ae07588a1106b017c56840eb866a016444a805f115217ec41a80eb03622e6c2f789930ca21c641b6839107b622141d38a78932717444c985ce973720d402c88950bf606c45cd8a43800e173a4c9c05917522252075c059112a01d4039807718fe03ac4c981b11735264e41a85fb0b9e0164003889481d720d42798059112a17ec41e80870be217bc605899316d217442e786b10d6625840f283e309aa133414e84050fa21f5c3d987590efe014c10d80eb1485264e02c88950bf617bc2f8883d010e194438c836d1a0e1bbc0d88dd109b62d940c58d36906b016444a85fb106a1a2460585ef0be2223404389930ca2195c38c836d0362374426d8c1507be343c357855b0b61264e2fd80590bde109444686e30206025c048875b0b9e37944444835911a016437185fb0206025c0488d9d106a21f46f189930b9e37961f8852d08bd264e37185cb0d4e040c02c8895012e024403a80570ca21c641c886490c8e2214137839f182a00540e68461074e264c31b83391101378e02c88950dc6172c2fd86a7012a024403a8057111218d43ad89bd09aa100432881d3181e192438c88790722073c1274835911a02ec41a8889080213ea41ac059112a22346ce843d1bc62da441a4de3887a223402c88950dc6172c353809701221944323839f08c218dc11488349b3b109402c889500ea01cc03b843b0a1e0fb46ce4ce3947617424b0c1c50ba11d0e00b80d680bf1d0c36e8059112a228438e805f0d121a2c44e8ce30d2a1a4c41e80870aee2b4c6f18de70b5e37940818531087a13643f089610efd379602c88950aee22842fe805f0d261a54345889d0e3a) (q (ReplayFast.packedGroup 6 0x29ee18b85e294df0ca469a4a6780720cc411d4a4190960d924d9c9b313eb001c44c83170bc126ce00388990bf226cc4508621113a2b444f4c42d13d126ce00388991366179c18bc007062e22624d9c9b3000e2264371843d0c7a07ec0e98993115229e403b807500e631fc27e836d13ea0e0445249f5800e28d444c49b3885a17e400388990c4a21e44d98a49110126ce416899380b2225443ec577144d20d619988788fef005406b47c9936614223dec00714f50c5e328805516850b1e02a88a500ee01d40398c7f144a21d418b889d09ee0fc41638055114a001c44c88790c360b34359866f0d12001c43888988a57212c324431780b213dc1f884f30dc6001c44c86790bc2188c2958aa4858f13dc1f8807700ea01cc63f8a2510ea13cc3718007113219bc003889900b217842f3862b048a14ac6484055862e016444a82c700aa22342ac86f50e1a22a4537836d00b222542ac8007113213e405582f903a607ec43c86df1102084c305823507a20c0218bc059112a0b1c02a888d0ab2001c44c83110e1a0db417981fb10f20ccc18d8a6711410b1e03b807500e631fc02a888d00b222542ac8d5e80bf02ec18b82e280ab015456f88a080ab01d40398077058e31fc02a8875065e2dac3de4055800e226402a805f0f9207bc3fb80c70f791f2603b807500e60b1c63f805500be025404887bd0156031c3fb87c90496087c440831915b11f261888381180d1ef603b807500e60b1c63f8059112a001c44c8d5f0a120fc420c88890c1210b422285a1144d0b1e02f8007113207ec163852f81a610be1a282f6858f0b1c2808007113221d420c88890dea2ad445442c780b2001c44c86e3058e106429842c780b2001c44c805f03f61b8c1634055800e226420986e300be0164280850900aa07ec06982c78bca18ac2984055800e226420985090a02005c03a807300aa01dc06b851f0872216c107c6f71121017e43c805f000e2264305860d11422724444405f90f22b7c45080571102292402b88810642084c02f409384fa09e411a405f884a001c44c8097012210b4444841908be147c43a80e90609015e36f8cd2800f20d402f88a914f2083c4c985cb00ae0b1c00383a5074e2214049887d072235d41798389839a0802049c05f11520e244c9873d113a0b1c43c82cd11420c7c29781e31ac5001e163887911420c7c107800710ea024c048807500e601dc2178c7f03c60c0c55782e4885f017c45483891326228418f852f0e7a22741638879059a0f641b683dd00b22254107800710ea0bd438c80ab01a619444468ae50b4e13e2163c8a1063e1ef41048301085e221410789930f9221f41c882c705e51f2602f88a90712264c1d883af0f7a0824450831f041e14bc39e889d000e21d402c8895107a024c0488087060a037c09580ab00460b8c1b6837f07a22e9c5a347bd885e221410788a10b960254048807500e601dc12581d30f7a0e941638c7f109e2cdc27e42c783a614bc16389928f7b024404a820f0496074c21788851326228418f852f000e21d4049830301be04ac05582e510fa0b1e1c882c6885f264c450831f041e14bc0038875012a024c04883a706020c0c10480df049604ac0e98a2b10fa0bbc163c7190ca21742107c8a10a5e017c454838913261cf444e800710ea016444a80950126024403a807300ee0c441638885085e22041d383010606082406f820f10f20d1463f8a2b06de28bc0e982e3035e093c055812d0f921ef452088888f930e2402f88a913261cf400388750b96223428f8634841f22041888059112a20f4043885d059a083c1b6837106e628dc38c8ba715cd10be003887500ea01cc03b833b067e31fc4308878858f017c4548a7906ae0c44297805f11520e244c9873d113a001c43a8059112a20f4043842f10fa0d141c888790e320b3432886b90d66296425484d3146e0b1c3bf82130ed200f411c42c780be22a41c489930e7a227416687030a5e021c1d7820f07b2058c163838b8f920e2a217c357062214bc4c987031526223460c89f5085e343c60a49df93be117a217c05f11520e244c9852f18321cf444e8703000e21d441e80930122021c32a8657182a1ddc3b980ab016a04b406f83051a46085c3468761085e17ba520c8a100b222541c4805f1152264c39e889d0a5e001c043840109aa112c3ad8cc5007527d602f88a90712264c29783111832016444a82fd05ba0d3c114873d113a1c0c0038087182a343c32a86570ebe1dac01d87bd13ea22223dec05f1152264c38188a100b222543de8a409527017c454838913260bf416e834f04520c44450852f0e7a2274003887500b2225441e808715260db427e8c070a0a147c4448c6309aa362c54a85cd088a112c2148b1100752a4e4c987190ca22a4c54ac52f000e21d40918ae30a112a4e4c987190ca214bc536cae30a01264e1c4805913261a9c3ab49939142264c1998a6d10f1264e0038875152a0e2444e88a513261aec360864916fe14bc03a807300ee29b443c86f70df22244442847f04da36bc3fb80c5015203dc4408a93149129b6452889d132618c4452889d14da172c1c489930d762dfc3608cc911122a5400388750e0a26ac4468a9981a6142254ac389113a22944c986bb00be22a4360864916fe228403a807300ae015403b8c7f07460ca41c086f70df2) (ReplayFast.packedGroup 6 0x1b0414b4e118a7e14f40a48e0f88f2019a706c3931695382e19c8d4c9c130cd418f88ae9c0f125c3264cd1859a3342702c1ed05e5380e38a87111c0319fc5c94dff84d200426fec21f0c7937ee36485c49bf30da40cb81549bef1c646fac3951be70e4c0334df18e2a1c441ca89cc93bb18ac4ee4b99939a2e626f7c73d1a4137b61798a8b95160be26f5c74b1a4137a613681d09b970a046e54dc184fa37026f3c26106c9379641d87189bc70c4417b8bae9bb71a6c34e800e9343031c6994007800e2682698c0071a6135360038d4c9acf001c6b34d21800e34826a9c0071aa500260038008972b001c5ca4b93800e2e4a4e6c00713992e060038b80962f001c58b4b09800e2c22576c00715d92bee0038afa95d7001c5754a23800e288a4ddc007137500460038010801f001c0074013800e004a4cec007133926660038998932b001c4ca4681800e1a024c2c0071309010e0038042808b001c0224067800e019a4bfc00712fd20ee003883a906f001c41b4dcd85c20b942e98167091e1dda6dcc5fd03ca174414082e09b5f17f42e74d9d8cd2192a6c7c2910409362e1938d0698e3001c0098c7095df001c2ca859715dd2d3600381fb169935de1d989589ab3001c6ac4d6d8f1a1e9a66cc5a9197a336269bc0071076192269ac00700ce11d429e4d29800e0e541c9835f00ce11e42a04c73800e004c6394b4f833e2d3a68bc1e30ba5343e28285090a2e107a686c3b30e49335e2bb898c99a733144af8ccf8dee2502662c6f50df624fa648c957191b1bd44ac4c85800e003c009838698bb193432382b504dd30f61658cce982b001c008800f00262022603c7330c8d2fd61d38be5863e2ae25d3c2b304dd2e8e0038d170e212e46109860d0be52e0e003847900ce050c29f4b6b83de2e5a5a3c3630c992d0e0b981ba966f0aec15986489627067c5884ae98c2a2ba2588c1970a7d2b9e0a4836895c7099432447bd8c621ef256fc04104952b4e347849295a313343584ac58426085c0f34abd87060b2c1ec4abb870a35b43864a958ee635fc3bf4a9388ba118453dc0410a5929e62588c8694d70a0c16b4a05835232ba4fac29106c92786003847f08f205240a88067134201ea4e4c42d0bfe17ba454c56f0b512296488890f01d62322450c90f03c6232244ec313064a231a44cc9110ca6243a44ac6f91abe237a446c31d074e3212444c611110b10045624881800e003c5c14879830a24ac2a88936892b12c424a84ec90eb0e7c29e487181760c9c5294843837a06fc0b9883d808204ba41ac177074520b600380110026003c41c47c988c6119424d84228f7b010412947418572016600380588cc30b7c3304613800e05bc03345b78c16269a249c02d1a6d12160158bf488e311c46bb434f864a2f9218bc61319ad0ac63008842839f130c5c840978c02323204ac08f090902460168d0c810f1b6c69440778562073a03ac1cd0b6d01ce00389e080b3004458940559896257a003c0550e822224003889900b217e4313862b0c46228443c8bb3113a0b3418b80731102084c11a81d30bce0fc420c8455069d01ce416800711321d0444480590c4e2284311862b00ee01d438e86a50129016603b807500e6015463f808700b20ca4502405980b2228436e808680b32a4c53588a5000e226402c889d0f7a02442f0405980ee01d4039805518fe025c17086a714d622941b680590dc6021c36f82c78eaa1c5204bc00709262262043ca6b114a01dc03a807300aa31fc003889911020c4c0438a7b012301dc03a807300aa31fc003889903a6177c557408780ee01d4039805518fe220418988351142016444a874111121f244468c631832001c44c883d012e024404385e50bc211840e986510f7a109417082c7113a143c1be855717fa15d42d18c5d12ea0ebc1ee47c980ee01d4039805518fe220418987411112001c44c84190f9217921a7c07700ea01cc02a8c7f111a0d3c27d8c911bb520d644080071132124c003889914d6229403b807500e6015463f8741111227244468313106a2a0c43a4835800e22643a08889139201542948c91069621e40038899157a2274166807700ea01cc02a8c7f0626181c6b1449383a629ea04ac00711321d04444805515a6115418b887080af1064284405580aa124c450883500aa0c443a08889000e226404a809103f618ac12a405580ae220402c8895000e22643a08889110a229402a865114d617e4315862310f222741668213046a074c2f383f108323524446488580ae2204003889914f227d453d8007113207ec2ef88790e320db41c888850dfa21744548a5d113929e602b8881000e22643a088890c56188c43c889d062e1c641b6839110ba2212535c0550ca21d0444480071132178453c84191119124e02b888100b2225436d8adf115222942bb83b314d61c9202bc49300ae2292249c3170dbe22a4249871894f3001c44c8059112a01542ac86511367363c27b499386260b823a0c993114a29e445089b30f7a2a543a08cd294f3264c4528cd30c1210b42f98007113226cc04a87bd012e2aec369862510f2084c53c4abb8d3226ca4c9c9b30f7a264c52e88a8956b0ecc3d44aaf94c60b824d9c89d0c0a26ca215c42b12e926ce02c889509aa26cc552c3f1198d28fe0d48a3e952b001c44c8097012a2aea549c0071132))))) (q (q (q (ReplayFast.packedGroup 6 0x3c6e1d3835a8ea318ec22a875114061c6435d8f1b082a14145c9817707360a1c69b4ec186563b04786c3b311e53c1e6ff864894d70674054475194d63c1c775863100c6019424b84211df2150c78c8c99171200546ed864b04de141404182d31d3a1d4273bcc9908f201fc792853f033a163c0548f0d1ced3c960a1814d1e1a019a790cd9b1a053c6e1cf86469e0f29ac31d84550bf23c5c20a85051e323c8478386890c8a1aec792858f1d0203344f780d51e36019a792c4150bf214fc77e8613014a01e478d8e809e472df448a4f1b83e23382783c3f11e1e163c78d832b1e0d3c8631d845514d63c5c2828f1908fa1054790869d1d1638a2790c6491e3637fc78e825f1e3f3c444164f1d80ce09bc065807a9e3703540668067184a3a2c40b4f198a7a3c0c2a14f1788460e7c03180650a7a3c562a18b891e27005462e4f11801e31cc60a8c7118fe203c1ba8d009e0f243c4648e9f18ed29ae783863108a2115434c86470c9211e41cf85051e1e1ca436a82a914d53c3e29f8ebb0c260294786cc2500f13c264068809103e20fc18f8f089e173a4c17c4f09874e268a783c6991996191a782ca2712493c0e0cc8e929e0318ec19c8a57047e0c3a77fc31f1d2a237277ec45508a2170277dc3ad121d3be6665853c9def0eb448a4ef583c623ba779c00f02a5339e48a895b11b2240c19083a719cd3bc6310862d083d3b0e1f5864d166e25cc1b18545033e3b0a777c2650c993bb64a989591542257a741c94b12ba257c4788e8311853bae3128631083d3ba6326847d1dcf1bd47144ee591de240c771cb5911812d6e2ca86a116b53b8613286990c913b7e59b82650c92193423e86a49dbb13dc4204edb86c6151276cc32b167b23cc46488df167a22c276bc6f912253b3637c8ecc9dab0cac48b4ed391e228944614ebd80f63af2768c9091d9f1bf449a4ecd89ee2422764c1d100f53b1e19d82f69d87130c0094ec1865623cc4588913064626b2715c19b1c553a0e1c088229c57065c054807899cf240c4d188d8996b1be44874737922a240c42388d886bf3a0c76087370bba2cdc7158cb508262c4c761835f1d5a2d1a35fcce70a090d7e7618b37135e384429f807d04ca0d7c32482970d7e1a92761c7351d8d38ae51a8393072a0d747038066996b1cdc59b8ec11d0632d4761819f1d5a38ac2068b469c573b0c0cf8b37196a3a9c32384c31d9638aa761ccb51d823a0c2b389af168d32d639a8ec1078a0f0439b8b370bba3a0c1d28567135e14f403e883f08f23a9c65a862b18e2203465bc31f134520666ac82f88e6f3b0439b871907260e541af8cb700cd1cde39b8ec316263b047648b371d5a3a0c40c840b168f3b1440b481999962d1c2a147379d862c4c7608ec9166e3ab474183f10e5e1cdc2ca858d12e6191c74c8ccb08aa1c44416880f074a2062735ce6b12b13b265898ec11d06159c4d7853f06be1c64764881700f601f4765c6f510593b267608ec79c22099439986489d873b04741839f1d0a369429e8ec30c8e1cdc71584c300263b14326835d0e313b1637a88389d870aec4b9807a9d832c4c59b83cd16263a0c39a8b370a7e3b040a98061174e192439983cc9d7b003c00988410b1a3af2760cb61001d3abe7538eaf08393afe2b3884100fa0fc429e853f1d4e054c22a845102da170c75ecd491a2120660098d11001e17e42e985cf0ca6006c36a8631057e20340f18c7f140e206275dc53d0a7e332c7498eb988aa141275bc2e311bd3ad617188f09d672574758c6f512b53abe0328c5c9d5b003c25d8da4823304641254eab92263aa637e895c9d4f125c1f5841c9d4b1a2c4884ea3988e2452750c98d11613a7e45088de9d3b16cc2da86d48ea33a6436a86f10ea13a6e1a282f49d33114424d84e89d2f003c00d4e9586520c4c4804e93814a39fa748c2b71d1f099c0e84e8d87860f140084e839d062cdc008819f166e2c440084e8b96fa3a2637e89149d0f244c4848d8d11613a160cf81970a813a0e23e86471c4e14f2740ce8106562452740c32b16f539fe0b78152985312ec6144e7d83da074273dc1d10dbe089206ec12f026205cc06e4e799cc6257a68bc8f111b6345c4a94e7785ae1d4436a4e75868e3812739c34705e539c64a888d91a5a23ba737c95f1cdb15dc4a44e6b91b6254c734c0eb11e1399e4ac85771289399621689209cc7252c6a489349cc315dc4a34e5f8eaa1c4272ec5771285396e17982f9068a036272cc4971ad1395e1ca80669cab05240bb83689ca725e41804e51879e0d9a727c0671c9b11e44dd4e4b8c9219ac4ca8ae79ab22b9a724c2b7079d391e0ca80a7020139162fe85f0834f069c2d58189022138a60088e2894b7084c52d85f09c872ccc2844e418daa1b3c15482830c4a0b5a664c9bb132a332271fc7cd0775281650283dc97cf0ccc5f34e3d873e118271dc73d1c0538e602988010cc938de3e38ba89c6b08841874e338b6a1402718c47f0c8d38be1c083da9c5b06c44a54e2b9c4e38aa700c7111c021c5a715c19f09860aec714c00f0026205a713c4c3033e0aec0084c5583563152712c6d70d9e0a3c16b4e238f621dda710c47f18b9387e0ba81ba9c3b0dcc6574e1b86da0bea145c25304a20a2c16c4e1980ce106c2804e178a3614125c1c58f170533966c48ce49c2b033c17a4e138d96) (ReplayFast.packedGroup 6 0x39a40238fa30842332c20f806300ca14f42a18c99170e2e242cd801510e93cee137864a9d033c642824421823218cc7d18e6908423a0279cc95112ae23644818ed98d16366a210c421082a115428280d500ce033473480471f463ce44f78b87184939a608c84210a3214140238e690c5a3b62734c1190842146428280471cd23b666658f189cd33e8c02381190c663b64745895312be256473488da9db3046421085190a0a035450384510dca347a210c119008e1084316839f1f463e9a023c119008e1b945ee4eaf91fe2f644634b3d8dda0bda29bc8c5134e2372023cfa51d5e106c08c86270c5218842ee8fa30dba011c29085191db1011e4bd85051e7614fc36e84eb008e1b9437685370b36064c0ce8131167a3dc637e8c348a6f25ec7b885c902e606ec0638f7f0a6e205a7d2c1190c423e8c7d28fa79ea225ec5484fa582323e8c2ee86210c4e3abc20d8fa4986b245c61a88da9f4b11f427586eb0dca1bb42828a0705e6035479d83a11a3e14fc1438b870c913abe08c86270c423abc7d1c6db0231229645288de9f430be4179834901b13e7e46b88470dbe24027cec9131f371be44ad4f7d8dbe339a5abc4f712652bee03c8f6c889b1be446485b711e5075639386488233113408c8f7d0e221c640ea83f10bf22bec3128eaf08363aac38887190eaa2e4c1b68b570dfa241c4f4891096af256449388f11eee10b417180ab0a0a111c222851b1186042c1ef86ad0bdd2bee388871903aa177431e86bb0e962dfc32484971d4e0a1c5c98afb02e214fc19589070f0315b451341d586da1c0c1f8853308aa114420c862b082e188c5c987551d56167c76881d51f1e1a2c7c78bb30dfa232446f84f714661d4416683411a4a0f7c6c481b30f0215a20eacbb31da2229c48b895911b623c45ec84fb05c20b341d583a9016a07541ef849303462d5c2874f998a36281a0b2c16507bd3e5e02c8881061d3e5605582f89f27245c7c8c6f912bd3e3e37e8910814f029c0184bc5978a245a7c6c915121a15644844f8b833a3e2a730ce6112b93e2e0ca85409f1316d42d98f879c8219227c2c6fd0dea24527c1c0d10a093e060688e1692f711f44bd4f7f9bfe3b227bec1191ef13dee2bb890c9ef32df47514f77865223c279dcf3b1d253dd660a86fd1c513dce19c82f29eaf1a2c00d4eaf9d4e107475786470c9a3d4403180151eae02043524f719ede163c79d853e9edf11f42c5853c9d9319243a08ec90d493d1e37e891282330464388872902321c64388853f0a7a05c424b8067050e1c9c69b4f1b808a0d441254ebf921a3c6c47d427b8d6e09ec3584d938286019a08cc1190b2e113475f807f010217741f885f91b2614fc24b818d029a3c9403c86890c8a1c9c0e88e7b041218ac27585c71e8e3da64ab8949158e24927a3c6f9120e10b42fa4ebf8b2e364c29f84970d323c9208cc44d1d7e106c08c858d0a7e25f47a38f1d801e051c79980668233113475f84190bba0d7c7b48731023218f208dc01b105e2b1c40a411992fa1d5c7a3800f0d463ccc78e86490e7201dc282881b0a7614c408d811901513d1e7a38f6d982a1be44164f699d7e25f474c844d0bba1a643248f690a7e1ca47204f698d3219247838f671ed22bea766ca2711e93afe766858d1d7e11327b5c0111a2220b46a488409e2f289c48c4ecd889a0fc44be8f170c561b7c7664ebf92fa3c5c20b853f1d7e1c9c78386491ece019c7b4cf331de53d9e030814700f609ba7b2cbc311253b367668ce69ec7235c7b0c84712013b367a48f5f0ab23b327afc6f912193d7655380a89e931be44844ebf92fa0d7c39c86a3001e004475f882c8e631cc429e4f179d4e3abc7a880109d7b165475e88389e273a1c46f4f0f8ba6173c32b8e239c46079a75bc3a711fd349e1d388f68ea313ec0b484f6889b11343a88eb71932332c22a84510e223c3c3aa858f1a4e14fa787c44d1d6e32641cf8ccb08aa141438884790b2e1c9c7874eb7889a1d4478b8f491e261c643888ebb06da16d42c5850501563c640bb84791996019c5c98459051a0a4414386371a6e1d0412583111d6a1bf475b4f1388460e7c03180650a863c4c0a94f5b9d421bf47acc905131a230a750cea111e53c5e22687511e2e1c4475d87290ea937460d88dd09eaf054c6ff84c30a813d5637a89329ea70c3c3704f1d9ea211e4783864904be3c727a8c647056a19327a6c6fd121d3d262c68ef90a7a14fc22a8451073e170c0c68eba889b1d441f885f9089a3a2c7764f2d9dce20b278ac25f1e9e01ea43ac64b010609ba226c75107e217e479687510c6a1154226845116b621d42cb8f15082a0fc42828f491e9a019a7a7c21d03a13d361f88f331e853d2e47e88e906320b8a7a1c00f1e853d260658f431e8f1a8c7a2cf0700f53d0e4168011101e3d0600d8f3f8ca636ba78ac423073e018c0328f149e7b07ac0e84f3b80fe1a947924f398a7a11f42828ebb1e1e3cde03f86a49e5f3cbc3864f358df22442799c6a304be1922798c14d00f13cb64a7895b1542255243ac53f0a7a3cb43a8863508aa21d420a85f90a0a3aec7878613014a1a24322807919c307ac6704f2f8df22262796c7510c6d3cae0fb82f29e531d3c2e3818d03753c9e17a824505f1376e2c7858b00211d463a88eeb0c62018c24b8ef90a8632645c48ddb0c8d)) (q (ReplayFast.packedGroup 6 0x3daa7c4c291146914ae31286bb0a5529ae1df83bd00210bae02382eb1f6a3e247d68817135e30a45358b37033e38a27dbcd5906cd3ed66b4826d1efe11e423e864903e6019c3528149166e2a8a7c4c2eb1f6a30a45358b37033e3b2a535cc291e7611fc23c8a6b1f113ed602382eb0bce26bc7da81f31c213ed60238fad00fa01ec3528fb38c923ec61328e109f5b11fc1f7864709823cea7bfcd6904da074423e864905721a9223ac53f0a7a052423a806688b7171c22d85c485d7188c17589270f023d4e7808f0b1b2e38a2175cf7f1e1618940238fad0bce07d41118fb1033e06745a782eb1ea53ec67858f011d953ebe0a4838f06cd3eb67858f0110da193429d8ecb033e0daa7d2c00f18e13dfe0238f7f0bce07f47084f7f8c46189402385f90bce212c32486890dea39da785c69d1af127d64fa81fe9e0311f434d86469deb140428480d30a613bc614883a29dd7004c0a785449dcf0eb45e24edd9ab23e82764c0111db93af6466821311ed3a660408f3a9cef28044924dfb8d3225ca6f9c21d1e7934b60d489749a3b162c2c78012904320847854cb99bf6170a023c04707d603f25c2c3a7121d2d2e47181e3119925ae38c840f1be51bae1c08a7e86bf0ecc480411b863e25aa07ecc9912f63d4400940478236011c5a580fd135e14f429f8e11029e0d8414886db092e3bc423e8f7f092e3bc423e807b197103f608d8b851696011c7cb86eb06be011c07e853b073e332c22a8d1c8dd70d7c023811b01fa189c7cb8ea70a761bac68ecd1d1a5d2d2e023835f1a5a2d2c7084d2d82361b6c696835f008e3bd47d34d2d86be011c58f811b0c42011c3168ccb1b4a203c317880d07e203f469688128237011c1af8ec9023639dc75e83f11f2e125c6fa8e9914d63ba47d54ebd823639dc1af80471d923a641f8897b1d7a369479d86470e5a1c6c7d54ebd86be011c77a8ec89cef0d7c0238ec91d323af473b8eeb092e36942a183610c961a6435d88170e223b1273bcebd06be011c7648e99023603f431d84511ced3a666b4853b154539de1f88f97092e37d474c8f970a760dac132826b0c8a019c0bb8f011cee3ab275ec04706be2c7c75e8eeb00c6019424b8da519321c6403d883900fa3e2c7734ebd82363b2402380fd06be1c641f88fad1d333ba4780411b9d92011c1af83f10bf217744bd8e990c4a18ac75e8f97092e37d47cb853b1546046c535cf970a762a8c1b5826504d6019c0bb8b4714d63ab275ecfaf1f12046e2c68ee902353a662ee8ec9008e0d7c74c8a351d7a188c7d28faf84da2cac0e84fa592f63e947d6cef51cb13e9634c85971dd2191c783880d102a14ec21689e3172220fa75ece99146a25ec2ee8ec9008e0d7c1f8863d08323af47c4cf3b1deb14ec1b34e999d92011c1af8ef50c463a647cb84970a763a9c5518f970a760dac7c48265033a01e40338fa382ee02a27c4cf970a760dac132826b0c8a019c756817713de3e242824f979712150a74cc97b0d32163474c87291f0d3bd62ee8ec9008e0d7c1f8863d08aa114420c84171bea25ec75e8f3b0a762a8c4bd836b04ca019c0ba81770e9e17244f78a6b0b353af62cb8ee91f2e3af2774c59702a2267c7564ec9808e0d7c1f8853d0a7e384477a849708fa09947748fa31dd60d94132814f135e0a44764814f13223d0c6384fa39dd203f40238e1104ca14fc0a7853d08fa0d7c1f88365135e0a447808f9794462e5c0084f019026203c696880c9dd3011c2fc8ee90c5614f423e853f029e384413286490e821a244d78f3d14022052774c0470a7a11f429f814f1c22099432487410bba3bd44d783f104c220e477484190c4621047648d490e4e3bf44174ee980f6192431e86991dd13bd60238e111cd30e4c38c4e599b4a2d1a130c26103a1379e49389051aef2acc4614b27847e0af2583cef511b120466bb88fe82333564593881881fb03f437581190a0a0334583804701fa20441af8faf1df21b6c72c89ee960f046407e85190a0a033406a835f0db6011c40889f3160e332c7d14b07882a35640338de7168d20462ee841b0dda359a07ec04702320fc4734845509fe3e5c6658da501fa17e431d8d69101e174c0e9842f0a6103f61af8119008e39a422a84ff1f2e3e646658da501fa3c0477c8d690ada2054408883f01d22c1a7cbc5dd08362062734cf970232141406680d5008e27cc1af8fa51cd2019424b853d1cb23e2c4f74e59808e04641af850501aa39647344fa587e23e9431a84151f5635646f380669f2f0464023835f0a0a3eb40668a071f623ecc665863b008a3be464c856d0b163ed440a807b10222c1c074883f06723e5a7dac1ed0022099c10e82d306ca0bb41254fb38a0a3ebe06a8fae9f633eb406a86351f5f10547344fad81aa3e9620d8e699ab22d2c0334119808e27cc1af81191b4a0fc47d28d6900f601f47344fab903e01ec03e80791e853e96023835f023227cc6d28fa51f453ea60a7858f0a813e962c6853c9d1f3a3c0084fa39ad22d1a7c5c6991c9d3dae6b4807d1e77191c7a886a49cd301e47b54b8986c2193208cc497073e35642ee836506ce20641328612808f04640238b858dca1c42210c90f1a5a232207ecf8b01f9011e7348119008e3e8c210862d1de2332c03180650a7a150c64c8b890b360054041869b1e7521d60418b848843) (q (ReplayFast.packedGroup 6 0x1a245164c779e160042530c2971b76074c0f58dd3102904761c682d504ca07dc14b40a3814619a408e435597261c52051c0a31e8e03dc31d80a3023a011c7fc8fdd11da0d545308e57033e0ef47808fa486ab028c08e80f70c76011c7fc8fdd11da29841aa8e5694c3235c480835f0f5121165118e31103d0d561df83bd1f4a11f434d8edb0c950836029875f0fd20832111c693086617ba106c97509b2298208eceb1014703dc051811d0cd23f4208ec0a301ee18ec1068fd7023a3f4c7ee88cd1089047607b8fd1014703dc31d820d1fae04743348a03008e1c647ee85010a121d2c28f8c9302ee0d54622853f1906019c00a80a30b3621d41c98b1304460c3c760411d81ee18ec1068fd70d4e04747e486c10d8626547fd80f70c7617e45428c769fff237c6b788c89d733efc06a8eb89ff7145c35f4fe982e614127e4c20d1ff6011c08e80f70c763f5c35385f918ed3bde01e823a98ef1bd468988a311b23fa477b88ef160e31da77bc8d90666228c43582dd1dee25bc4608a71036232541ed816b1f913ff66ac8fec9ff7011c07b8fcd0c753f5e33584791cff138c20a84a0823b03dc31d820d0ada047437a8e6e9cdb022c04683dc997314fc2b3852b0a123c9473f48d187ba35641d28fec823b145c29f8d0b19723dbc2b386c10d7605b40c68047023a06ec7838503018e00d2106ce6d01ee18ec7eb8669008e3fe410686fd121e23366fa8a3c908b0cac487420d8cd2011c7fc85f91fa6083446688d117723fec42288c49697003c639484590ee211433487030d4e307c1948db90ef61ffc3318daf0ba20bc405a8a6305c508367e98669008e3fe438186a70bf208344458ffb11c62d2c63bcd6f06660b841a78c7706fe123c5fc4ffb8cd23f72106cd130cd21a9c7b2820c9fef12942f7420d9fd23f6c5dc86fd0e060ccc1068c1f1f920e947fb4ff98cd23f8a7fbcfdd11be395e7f68e0d1cad3f765c987189faf03dc7e88fdd1fad3fd652d8a489fe71f8426c4ff1814a0be27eecfdd1cda03dc31d85f9150a3d947aa8fe91fb60ccc35386f51a2608344778c1f17723f2477b866b1fc711e427184a09f931bf43928fad0d263f227eec33301ee18ec2738fdf0bf23f742c7858b1fc63fbe37a88a29fc71a9c7aa8fdb1d161bd4106882d11de09ac6ac8ef706ca268c1de89029fbb03dc31d8e6d1fba3f8a7f6c36706ca05247f04fe39eaa17e47ed84e71fbe1a9c7f680971fc63eb27f6c5f90dfa3fa47ed84e71fbe1a9c37a820d11de3bdc392869316ae14446c3838b0ebe0f6c0bf89749fc73bdc10688ee9cdb3f8c7364feb9c1a38426f0c1b11bc216c47f3c4871b5d3f8e7e985771a271bf46894fdf8cd6011c7ef4e6d9cda3f5e37a88d89cdb3f5c7364fd989b216c2736c6f51cd93f5e07b863b09ce3f5c2b685f9150a3f647ef8fe30dea3fa477b83331fcd3fa610886950be13bde1d28ef71ab20d9458f836704ca080430982f89fcf3f6c7d6858512662d5c2c38d870ee92d5e499840316ae3f9624885ce9fc70ccc7eec08d01163f741ee4fe184ca019a7efc66b1f9d3f76046808b074a0eb41ef888306da2c7c1b381510ace1f3a7ecc5f91fb61a9c7ec86f511de08344994fdb805a00ac2f94fd990f60cb46744fd781ee3f447e98e5c9fab19a470882650726261c6dd880f163e3c047858369032e00427e9c74b14053f4637a89509f9f11e42504fcd8a2e1402542c5f907e22a140234fc98ebe0e2c61089749f7b0a141c44fad9b960ac2789c4030cba173a700c1af0b6137363a58e0099eb0cb433187ff0ef602f4172420d83c60cb42e98d6f091e083467a86931b9a0edc6e586630ffe30643bd4dcd865a1dfc3fd8db90cc533d60f1832d0ba60fec6b78ccd069e373467a82e49da306346b0c16d0375047629f84e70a2e342c65c86c1031a05b402381bb08be047428142eb86660cd445540f781ee25746b08d710cde0bac2f3891703a6091c51588f08a57033428442479f9228d207bcfbd1e8e35c46b0866f0bce14ac7d68fbd1da207ec0f781f9048e091462e8479146a019c1b6817702ea1b8428486fd10123c4c07b812a9da335c46b0866f0bce14ac7de85f90c7a074c337871906da0a44388875519aa3f245d9884b03fe3e3c76886490c9a070c344847d0d4a0a6467586fd11be0ba41a080b51f97124c2f74fc9852219bc0fa8b9308f231727e3c6fd12113f1637e88de9f7b358433782ea8a5735846b8867905d614ac2f381fd03ea317451a8479172514ae6b08d710cf2179c29587109ac33ef46b08f929c1f194432d86590bce1d7c0f781f902b6383c62e496f8a3e25ba7e1c0f700613f067b3853e9f7f03542844fbd9ac23a2a088c189030604427dcc8c9064223ca6b8c5d9008d35862fc82eb0ca23ee43388b810ce6056c0a48fc11f7a18ac7df836d1ae225544ae8d6111ad35c65d98fc3114e21bc4af88db11e225643868ae5059a2f9c24486b307be0d3c153868d1ae13f0e37a88d91ac2255a7decfbd0dea24944f489569f8305246ac8fbf96a60da27dec9270f0238427ddcc910dea282c4814f298a821d3c2e085251e513ee633382ea86bf0d7c4ae4c71878a0f041e1800f18e13ed675689ae98e30e941e183c51a0631c465b8c729f1310b449242eb808e0bac2f389f30e2214ac7d68f89146a0e5403384791b4a) (ReplayFast.packedGroup 6 0x3dc4a9895f0ca63acc2fc85331dda275c4c4805512be03dc4a9809712b2275c0e98a850b3e194c43788a71d6618d421e8637045217e43a786f90e3e245c49a8f13138a007446183350172028c288850f01ce038c0888bbd03b62b4a088c7730ebe1dfc3f1868f09ae1ac2051c59f087a14cc2b680a31476068c22d40b98ac602e2051c7730ebe1fcc3b58589007e044200ec3450a4a0104051856d0a22143c06f8425003a04c2051c525068a028c6b3498991e2079447888a71eee0e046af82e3091a05a427a8c7488a3170c2288fcc8d7b014c117c7f10ad1015604b80f71d6618d431b822f00aa3f4421e82290bf21bd44ab886b1146252434586bd11de0ca47228209181636e47378fbb0e4a0e941db83b50a22088c06f877f061e1da43b9833f007e32f40d7811311811af637a89570d162a144f28e8912de082435e856d1f761c9419c83a5061e14ac5bc46bd9c22404c19c8e6f1f75015607b8fd101ee025c31b8eb3045e01542fc8f550dea255c4a4868b181623bc19488a310d630646dc87731cde1c941118341076a1dfa02acfd10dea255c4a4868b13ca082402a8e6f01be3eec3928339203108be04b80f70c6a08bc35e8fd08e3f145c7cc85050a0203542288d1e845f025c07b8eb30c6e17e4117856d0b16163c38f8fd11eaa3f6c1118c910dea1a2c6758b5711de20b41a08329053236e460c87748e3f3f447dd85110672037c6488e8b0dea27944168209077a0c3a117c0f71fa23a2c11780971d6617e47aa89af1fb6324437a868b19d62b3c4f2856716ae23bc2188209168e0ca40e1826d03a236e460c81d3131108be1178e8a846705cc0ba82f4845f03dc04b86370c6a08bc6ac838f09c211e4794422f935e159c5a381ed04da396c72a82f8814713842e0409781463e4c05180f712ba340404b863b1fb2252c21e88db0ada254c43788a70bf20ccc542871f09e614247ea850101560db428f88c30362208c4298c950b5e044c0868187053e08cc11785d30be2309c2548bef08091c7e07b80a3012e3f6467a871f1da933d605180f712ba025c31d88db066617e449a8953150a1c0c45386a71ea623c468b81e31ade123c80a8cf5074a3eb280acff91cad3d4e7a980969fb3236c4a98dcd11e21d2c4308d21122d321e36a8c870c95025e04b80a31f2734043188781124d1af65428fcc812f028c7c980f70c7610f405188db12be34042b6895312ba229c35385f906662a1404b86bd129640547ec88c312de147c478838103c60ba405585029fb329c40d8855d0abe3f642d750158ada229c49a8f130ab2307c2d48fd98ebe1f8c26c84a91fed1af64af8fcd0b16163c71486a70bf224d47ef8fd91ab21af27ecc95311b62574199886f114e23c468b8cad09ea367a35ecfdf04d60da4573853b02921af278bc51f140d3ab611687589b9f19ac79e4d35840207347584d01814603dc4a98ead1fb234d41b6895d202a23c47bb8d0105c6236c0558a850a1217e431889270e06229c35389351fa6252c78b85571b9d405638f8eac9a6b3f6475680a31bea19fc1ca83931a6a26bc79e88169fb33ab47eac7150d821c627e4c7730ebe1dfc3f181a91fb13c5e49a891711e20dbc78b4f5393e61b046904ead8146257c7568b7d1ea60a547084f1791e23ddc4d582e1124e078c31888da9d5b028c4af8ead16f93b061fd843107cd3ab605189af0ace205c1368b1f06d2065c0a48e31932a4022530c6c31f921a0212ec25d06c91f160098d108d7b265434e84be814738c405186bc8e3f19a40238fdd17461b247e746bd8d7a3d1a051c71f1c62028c07b8a610f8a3d3435ec669008e233403180651f9e1af472747c58cd2011c3e287190e22142436486bb02ee3f3c65380669c9b0ca472147c58e0618c411486a70f8a1bf44418907121210046e9875109ee406c3ad47c58bf23f547ed8f651e2e3f5468985f90e061a9c5dc8dcf0f8a1c941d28e4d0d76280a726ce571c1a3b023e2c6890d261a543e280631c991f1633489f30d4e395c323819f08fe40243e24dcf93561d6c4de855b1b9d1f160cf88e1202a20546dc8c191d5a1d7c1de87c512ea23d41678a369fab19a43a58fdf17db37d438d4a618e3e38c405180f714c23f547a64a618c62407438186a71fa63d9437e8d1314c2241c48484010eb6374c5f6901e94c318c480e8a608e3f38c438f80a2a0430dbc19483d8a03b19a4023853f0a7a1c642b387110a1211e435d86131e4a0e4c749471f8bf218c47e9901d0e3e280280fc7511b9d40762bb891ca03712446e74a618cd23b14708839305aa099414b8a611b7621026a2ca23108a207c4ca847f1a8940661d2830e9d3b140428480d5132a019c65c82d51d3938c671880a30c621bd47825017811e02242168448a02b0ca44704fdf89ca3f7a806c6c3201a265208ec66d0239404e1c68f2aa02305bc807cccb0a1140362e3816d0a7d402e29f853d08f2184c28450099e0240240084e2180323882804c69d1e0d38c67188f84852f07ac1318296889700ec225500788fe2152802c6f9120d400e37c88089c6315b471890018cda38427fdc951124a1d6c4994fc982ea171a79ec4791ad120be4208559105d38c62fc80a30ada38c47084ec588fe3c047858eea9d83018c7274eb195ce11e43264ae795ce019a718c567135e09947628c251e7a)))) (q (q (ReplayFast.packedGroup 6 0x20fc00e8e831f1638ec34c8c2503ee3c0432486471e660a1c72d4e83803a1a64023863b1fc6019c612883f1c763c0432486471e660a1c1428e5b88fe32ec7f8800f0b2e14fa1b1c7350dbe0d8a65dd003107120fe63a801d1c761a642fc8cbb00c601841c781491ffa2b9c4cf89e3074a0f14323826d1f6a11f423f8839108200943e7880f107e20bc18f8ec907f6271455c4cbb803a3e2c08e80470c763f8c033801d0d3209947254c79878a3a34009800f10810bee17d86df06a531d600e858d0e8a3f7c80687450d3216345e9c6df0e72301c59b864908fe0d8e29f8f2506c60f2a5bcc0d11a651e1634785f1053a1aca099c3790ee503de17285cd09f5025e34786a917a625d200ec1330f0a03dc04b895d003a1d544a9895910de229c5d188f11eee2a1438886511076336c4c08daf02b6245c1b78eb501561fc428489348fe302d41784785826603dc4a9809712b2257443788a7003a1c0c31a85f90a661fc4328883b02b62de44788f77130207945428daf1f9a24d44ef8403016a014c171836f0f092de600e80f7012e18d4099895d0fe220ec328895312b218dc63a8c791302074c65d47f3922e0dbc75a47f192b2011c3f98fdd11e23ddc7e689350b3e254c43788a70e0617e42998b79122e0dbc5158c1b1b723ad405a89df05e2195402987f10ad213da68bc17f0365116678c8508826704cc07b80970c6e18d400e894f08b21d5437e890f19b6397a67ac4e108bd116622c88e919ea22ec197894d0d1617e437e890f16f2194441d8677106e336c35981491c2215b42dc872502f20f445994cf5929a1a2c02085250dfa243c5bc8675107619dc41b81b91c2215b42c5858f1a1a345c19f88fc96f3011c3f98df688b32de463c8f4c8267116404b801d02663a1c3aa8f4719b720dc38a49df8ba20bc42e7413388b2025c4aa868b19ea23b4099801d01ee18d44ef883b19b6145c2828fcd1926032c205853f103e15b437e872512260e945514cdb9076056c328859f117e227c38185f90a6624c42e78403064e02ec51280230d79277e00e8459012e03dc31a80470fe6396c38c422f9302173c0f2822e8ee31dc43eb44598bf203dc04b86370c6a10f400e8cf51d0e1944114883b02b611644ef868b19b617446d78ceb0d66330c7ed8acf13ca07740f2829d00a61dec1f187d70f721014741821a93bf277c04b801d1d0e3e3c41b82c693bf025c07b86350c6e08a400e8cf51d0e194441d815b08b210f42fc859f13be336e34585d11b5e33ac3588acf03ca121c66d49df8b3e1c0c2fc85331136218c54285d11b5e3f340f2892f045f100c1788053045e266a22cc5f911d6315c43d845911ce17443598c0b13ca09dc4b08e2288b321ec21e85f90b3e3a2c47185171f9a11644ef4e8b8ba236bc35986b1159e100c13b8cdb894a336a743c0f7012e18d400e8cf50266011c74387f31cbd3a1e72f8fcd0e320db46fa8fc50dfa3a1a744c2651b753a0e2e882f101de312a58cc51f0a0104ce00e80f7012e18d40998b191d061d547a388370e213a0e74188371e8d3a0e02387f31cb737d47a34b19812e04cc00e82c7003a2c6441d86771e8e0524708858b0b1e3e94680c26b06d12c6638c801c826700746808e8302663a24328883701ee025c31a86370bf2043c34580410bf21acc4f28e5b16313a2604b81330eaa1c4400e4e5b8d160cfc37e890d11e6386e2bb8d0c82673a0c70d80f7012e18d42928e831a0218dc0208cf5003a17e402387f31bea3a241cd81b902ee04cc096833f01be1bf446f8e5b11e53a26345828d052233ac4f28acf0412092c19f86fd11be23cc11184310766263c56d4e839a02007407b80970c6a2a1474187551d121c42741ce831d1320dc7c74e838fe637d47c74d01803a025c68082c69cb70ecc56d4d0199ea007404b8d010e32386e32880f7012e18d429286370082277e34585f90d62131c2fc868b150a277a68bc13119fe22041de8fec9a031c0c2fc88eb1bca1c6432885d11b5e07947c781b902b6226c2cf8533029205e405580d1125e100c35e84f898eb2e8c63a875496a705245a98ae699eb007404b858901ee17e404b86370c6a007463a8b7900c63f743288c79021e32ee1cc8f731eb615b42b380631fba0e6417982f9048603240b783870a82190c0e84c7980c63f740308e5715ce3844159826d0b16163c6424c7595a62de641d80471313262438c4ad38a4a0d1406781b916a926265d18b930e1e1fce2708fce8e3f1c6474d80cf107516263aa8ba283c313b422f41a783ee019a05cc513086225e418240a390aa384202ac6530ab21f9427c82df0e19007602a801d1296025c4ac80f712a6257c329886f114e3acc31a843d0bf2028c4788f77070226040f28eed150a357c2ac855d0abe0b8c49a87770ebe02ac3ea8503080a147c1f18e830a1e17cc1518c788147015400e894b012e256407b895312be3acc31a843d0c6e17e405188c303620cd43f281d3150a02e449a89c5197621bc453822902262a6c0f0803f120a1da47b9877f06da0b141ef40b98362194c19a8ce30fca074c43788a70ab202e478984f9138a368453880ab06da15e417d8a9506722412088c03f034d028e02a801d129603dc4a9895f012e256431a86370bf20d143f281d3150a25bc49a855909f236840558e1a803b167c04b805512b2) (q (ReplayFast.packedGroup 6 0x11464228951003a1b042288933122a228c43580c912ae167c31b82290bf214cc5ab89c50dbe240c18f83a717ea361c00283fb09ee3c3c6dc86bc908b0074360859f08a2032431a819b887a17e436f819a874325fc14383a083371be47ed890f1222220c484889911e61e147898daf138a0c7c1fd8be507621d9c3f484d70d720b2c1e88a950ac63cba0c8c191033604c241fc00f0022356c4074451819218d4360853f0a2e13a40c684508d8303243ab45038a7e145c749850285f71be444c8cb51106237c4848abb13bd0326064801d0d8220fc2b685950b2e188c333884518ee0bea55bc67914b920fe064883f0d8121b64d78078907f007434c86671f651b060648623003a2adc2c686c10e7a20fa360c01d156e163406486230d8220fe34c8667107e2f4c7c346c1803a2adc06486251ae21b0435d85970b2a19243238f0708fe32ec007825f1f163a2c4364ab7803a2c9c6038ab698d714fc2e3818d02da3bca603c0c91ae2007436085e70d7619243238285039a11fc7e08f8a964f03246b88b2700392fc60c487f897db3af418088f6964f1a64333880c950f14fc28481971d25203659b86cb8c9201d42f340c98d96032400e869f1019211678589950292267a34fcaef0d3e0f0c7748d44901b032400e86cb101a26bc55b86c10d762112406c0c9003a1b2c1e183c512fa3e92051c47d01451b2e365801d0e6319a452e46eb932a3c02365c0c91f390e2680b888685bf03c43ba42038022004c40740c98406265416f8149003a1a643368651019217e4708897d0a8615b42cb8ee908fe18ec63f80110712203c3188a8718e518ee1e18a2300f50e26008838885bf080c360801d05be163480642df8c76080c00e86690ca2032436f82df1f1a1be467386311ff518ee1018995003a19a432880c90c7615b436286310d921be47be46c99ffe243a362cf050df21b0e51389068c7714fc0a184e99d760d8a16fc5f90dbe0b7c318873085bf3fec7a98ca7196a1c345f889ab05be238a1b1c80d0a7d080e00e86990406280c1b186c30c6203f47d9856d0b2e3ba4804838886c7007406486c504060d8c07e8597201216342ca883f0d32011c27486311e3e40241ce80fd00f631d46358f8a89d318ec27486d505a63db21b1c01d06c6080e36280470192007434c873d0d921bac1ce82030c762fb42ca85970e5e402407e8fcf1eda01ec365806701961422365c6cb180e097c5934c878df230525f6c6eb0d921b14023801d0d32159c29f8fcf17d92fc665a85d10df21c1c46f84fd11e5080e00e873d01921bac1ce87450d8a011c3188bf10b2a165c804820301fa3c7c7eb807b180e019c635c1470196140c0bc851f037d301e12f8e1297e31b147eb86eb008e007434c85670a7e2fb6792880d9d261422375c01d0e7a1b0c31886eb0ada165c8048ee901fa0e22375c6991f651b0e064801d17661b0c7088ee901fa165c8048813101e2034375883897a72f4c2ca84e8907f018c41f4bd38d321ce46038f0118d51b1600e8a5d003a1a645f88bed0d8a18c45e983630b2a165c80480fd1976003c16986d5190e13a412f80631f150d8e34c8739180e192459b847906c52f4e00e869917e216347ef8bd286c711fc1b14ca789f23d225f8cbed003a1cf43948bf081fb11fc07e4bf18d323c04323847908fe14fc7928f1d201232ea5f6c01d14ba032400e86990d4e2fc46538a230e7216542cb858d1e16004c416800f17d9329e7708e8697e31a6435387451dc21cac511864904d638442ca85971dd2004c4168bed905e1f3c4098841004a32b2362c01d14ba03242fc86c5003a1cc65d986df1d691b1631d8047003a1b1439e8ff917d91b1606486c5003a3e2c0a486990e623c043248f0b0a7e11fc13682d70ada165c2c68ee90e521b544168d11105e2fc2362c01d0d8a018434c8d37050e297a362c01d0d861b1463ac699184a019436f87311e0219247998ce708fe0d8c72d8f108d8b0074361839d0d32309410180651c26097c34c86df0e523c0467385670a7e3c9478846c39dc20072064c01d01921b0c4ca80d51f7e3ae42828ccb0c76150c29e81710b1a3bb429846c38192011c3618fbf0c62011c00e86c5107f01947c546c58d32019c08e8e9d1de91b0e064863b1fae1b0c75c80668d8700740648699194e1b7c32482851bd90bee00780130711090e4d188f28193007471d8c750d3220fc335866d132a1b0c362865105f618c47648ffb1baa0db40648019086e2d6c0f682f91a9a3c640b782430c863ca2064cf2701923c6423f8cba9ea740144924eed819e3a6a764cffd1d0f1cd47084389944e205217dc5f9003a38ec63a8699107e19ac33689950d861b14328863b1d0e0bec00c84230dbe339c6ea836d0712010c2968ec88713033c1c482f89bab3a0c38643899baa0e24327847d1dda05c4794c53f0b2e1cd415e80109ddb1b7c17a83111d693a0e37c8f8c85f7080474180430a5a3bb423f8f190a8605c417d4eed88463b2622f897d08753a0e0678e8308fe150c0b882f89d07033c65d81471d053ad66738cb50df23f6c44188c91fea23ca743c66b0cda26541c7814915ce278c1c48d4d05f2033c1a94e5b8b2e1ce241fc01d1c761a6441f8e5b00c6018471086491d0e3a2e65d80c91ece3a0c65d4e87a012165c792853e9d0714fc2b68f5c9cb7) (ReplayFast.packedGroup 6 0x2e4a16fc19b194e338416f87490e2a1c44530829516020e6c0b881750a82171c23e845b09d50b7e0cd85f905be18cc3178717910a313216fcab919760b7a31cc74916110b7e670819b05be18b4488894d11d6218446a42df994e066c31c874705be1c5c530871085bf338476a832b05bd3386653819b0bf233843198afb9a8a2e8c3a4888595f6378c4938935129610b44424de38d161bf46adca01120d35166568911195a31d2688c749174533ce7e78fdc99c3066c6538cad189a1b7465dcf71122e243c4648ed911e532b63a38e02994f066c63bc6db1ef131d637e895898e7003c4074869862a21a2626cf8f12b1301e4ab868b12bd2fce4a6868b12a52f4e0408f3696bf07f460841e1806a01f40f04b5b8a3214025abc0111d2d2c9e200892695f73d344a94ab98dba066a543c6db16f9292636e89028407003c101484d8db6245a213c1d314890b7e483887d12190af62168b90845b1a0c388419b857a35c40cd8913003a21341168f9e857b213415e801d05be109a21cc5670871109e0cd82bd003a03244aa891311da0dbc35186a11f4a05ec344889f0bf2159c29f814d103e070c36f89011d2a0e9c2138cf31f95274e05e87f0857b007429e8479109a14fc4be8567019218dc0cd8b09149220ec3878147103e0af40b781ed05f10af60cd801d109a194448986df057a24c44a7889f10ce17e44768e9506de274c4b385ce93a713e405a89d294933c942788fa493a713e405e89de92cf13d4171484d83363e723e1c9d30e311c0647f884711a91b2e0fd8a568bb724344798a9d116113a642b888b157223da0e3c3351159066e0cd80c9038e18dc3378d710bce091c425864d08f2114651a853f052205c4033444d922223241668450838f066c0e38d71045b19bc11685e703f628d41cd81710a7d071e0cd801d038e0d6639f8b08838f00740e3819b0e4e2c2216fc72717450b6e26684ab0b510a6e23c864684b312347f24243874e340a0e3c01d033608a422681c70a7e159c4be853d08f23f7441d86430286051c1c38011043a39f20e3c01d03360af4381871d0bf214cc16d8eff0a7a11f423c847f0a7e071c0a18242838f04d412c8c7f11ba0a641d381c684b304d412c8d2706b2306c17180b5074e23f4426887f1a06277c32884f084b30dbc81081c705360d6a0e3ce6d09d237040e388e91092239c47188dd177227146c382df0605071e6e08e6d20420dbc1ed82e306b605840e382590f821efc3dd877b0f621f0c0f482cf0caa173c20183f910ae23dc4e28bf489d339b451588e91092238c46e85d3138a0fec5f2444d8dbe0072215c1f71ee50b6e4878883121a242446f870106522ee46dc8c190ec90af629f84e90ace14f40a18479048720ec792419b803a10ac7be801d03361a24215844c83370074121819b08560b6c15e8f7c85b735c403f86cb0ce6140a15ec01d0486066c064842b0c7a2d846b885f90dbe259c2ed8b810ce6159c29e853f0c863a4c0b68171028e378c22d82f90e560b6c7b68f0905320af40e186f90412220c46488df11e60c1463180ef092629224b3c6470d9611e423f885b89e214fa360c6a116bd140e5c1853c8857090c0cd8d71045a159c7b7853d0a7e11e45c18067028e3db403d81ef1bfe3d3a121c19b085618ac00e8f7d033610ac3158243003a1a24226c6df089911464648d6311e510ae00e819b1ae2032431e84370bf2090c215845109df1b7c481442b9ae2007435086a3019218f42fc8689085510e603c814d0a7d10ae37c842b02f6305221bc22d201510ae37c8d1510a22444441890709aa1adc35885ef0be20a74707842a8487090c00e86df19ce090c00e80c90dbe240c0cd8d710bf218ac21b84ef0872140c228c925085a252445189330a2603c40778f69144e0fcc2ba89790be5090e0648451033618ac00e86df0eae1ce41d286f911923ee41214451833635c400e80c90bf21b0422844f19e0e3c7403d445187121b7c3ab8f530e720e9440686511baa0db44b38f491ebe156427b8a2719ba0fcc37c8575157223ca21bc08308fa1144327864704de19c400c84f1086e2d6a360c01d0192066c6b88757150e1ce2281c53f06c6050c5c0885b1f9e3c92228c47d10a90bee5c0880c845b07e4608419b8192007438e85f90a6618d422882fb0b3e140c0cd886b114608b434489c50be217bc35084310dbe240c10c898f0a221a8c416817b0ff108b64a88933122a228c43585330e720e9436f8903138a2d5c18f8bf506020c0c1fd822d043203c4626419b803a032431a845105f6140c2cf819a8a0714fc77e845b031a140a17dc01d05f6254436085f912662454451886b0dbe240c4e2853d08d23b045fa46c185f6245400e86c10d121b7c48188a310d617e444cc5ef108b10cc2188bf48d830bec4a8891508a2032431a801d0e720e9436f8903150a0c7c4d688c10a3e25bc28388ef01562fca17dc0c9003a17e436f86c105f61a24741889885f7032436085f9003a114436f86370e720e942b3897d0a7e14f40cb8e9308f2321c59b868705260a5478a82f91fb6026477f82fa8d831b0442284e9003a1a8c34480c90c6e17e42b3853f0a7a05340a184790c8a2bec6708066913332d479786f90e0e3f6c6d785ef1222220c479843307c61acc1e88be4908b00742288739162213a2360c08109d1))) (q (ReplayFast.packedGroup 6 0x22fa6a8c6df045a18e4476891310ea256c5138923174624044c688bf1ec2235c6a985950b2e1cb46a880c5019e20ec78380fd103d35461a2871f07322e4c6a88479165a391c2a14d53931a22fc1a2898d117e2bec623c0cf107637b438c4afb9bda0bd243aced7045b18e411688df0dba12e42b688f310ea244436d8a0b122d21d66568a87122908b636e822d0db63dc2116c6391d9e1b6c3f88c4715f60d1c25c8875045a07ec6a98227049a20941794afb8c7212e476786db0fe2311c63a8f8715f6181437e89269f0f3d3c37e8eb4988f1b6c6234ecf8db6311c65687f19f8a23c231cccf10c721fc42c68eaa8fe333c448986391d521be44ad87f10cde1ca43884ead98c631642878217092538d619f8e348fe333c44988947122618e42998ea90df2256c398856d183e3ab43f84e03828e05e2678c6391c0616342b68cf1122e0b747c287490e221c5414a839b02ea1b0c3288749122e148c69d85c91222131c345866f121e17ec3584cf18c72380c2c6858b1f0e1d243888715052a0db416e8b01073605d47c98ecf1f3613ac2e485270dfa33c27cdc7490a46194437e866f12a62da446d86331ecd0d3637986dd06993e4e3a48a029a77148c69d4f878c72380c7bec58d188d3d9e04386f299e333c44614c478df2311a50cc74d0c5a139c50c4ee185a63b827adc68b11793d363378c331e8f01d43244e83801e004c7a34e038c7215b47418e0312221b6c48b86dd0d1634344794e038c723d342b682dd0db60cac7018f4f0dfa2f6a7a7c529008218cc25a859b033a064c5944e0385ba1bf47014815801e004c00888149e9b1b6c7674f478022210273ec7471cf93cde4cd89de9dc318bc36846398c723cdc25c8f471dc225725aec52509ce2d72406c6670e8a1a6439c86cf0c8e20342738ea69e6f12e47ce4f2997723c7478fc75f17fa327a78ec65703ca174231cc4b912260b7431c4a5b8c02296a78ac60914011b060a686c0962f1d2458b4e53860603c40778e52841b2f0c1064cd997863362788c6111401338e32f8ce29e13004c7a14b5396a6019a6eac7031ba9078601781e09dff018470846c18d823c7258bc519162d3bf62fd87849de7186452c49e18c862782003c26d000d20fe009883e8233019408c47e58c1e1f92642c011190922a62a388a89ddb0ca43b7463b8d4618ea774cee9135d3b9e1ab8ee69dc316341ac482987d620a276cc75f0ee625d410a87589d93330c2034c538cae000463784f50af2025c62983a9058a3b0635b85a507b931de13b827f1476169435c4c2187563082591c08b011a0f7a31cc639164612e40cd8931128e23b47548ec1194231da760c8ed1d5b1b7c74a4e9d8af23a2e0d485aa842b1a3c10a85f098ef0dbc29987f10cde2c6c2f147f192aa0dbc498889f10ce258c4a787f1016a0b8a625c68f09b617c23f8c36f05c60b840f281dd0fe21f6432a89de8fb31dcc3ec8759086211b2624c68d12e911b61f3850f0aea11b2591c4b9033631244898909122a3e3446f838109ee0fc47978dd5164629ba624c4b91f363b045578f851d3a066c299836f06521be443588a312ae257c3018a2b05c6306c61181d3138a31244a885e30ca21b7c4818cdf074e35fc10b8dc3185d312605a8bb91b7207743f880530ee61f7c7564aaf9e9224ca31cc4b903361a9c31c87310cd231244898909121a237c48b85770652312c2878c1f08661a5442888830e0631dc48785e303a62aba63bcc771b7200040768c2e8d2b0ed434a8724989312e431c87310cd21a9c0cd8ea91d9e312462d870306de0ca451582e31836074c05a85e30dfa21bc4538c7712a518e635384b90c72220c4898909122a21444868f8d11be13e4330c66114dd18e625c86391d163b0668a89489d7b199c7804e8b9d163a7637c88ee9d171a9c0cd836f1f360ca437c886b114628ac1718c1903a602d463b89fd12a131de2fe8bb91b722fe44ef46398df224ca25ccc770c7212e26f6cb211725317633785e11bda178a25cc4b91d063e3c36e86fd121a23cc3458e1a8e2f0dbc4c944b98db63a0c63b819b0e2e3a5c745819b18ee1c5c74b8e830972317274bc66f048e178a62ec6db11861b7474e89168e2f1b6c63b8e8303363b5474b8ebb0e2e19bc62e47178db63a0c4ac819b18ee3a5c75d89270c0a1c5a75dc4b90cde17842f18eb9882e114225cc5290a7a125425c4021884a008275ac91711863a7644489049d2f24d470189169d1724d474589589c07230c70188f09d17254c4a58e87910a249a741c78918ed39f633c87109cb707ec7b94d5383ea354a707c5271c1d384e29383490de535862e38d610a81328e33385e10bc63a9c6514e0f86961bca701c36f19e11e5e3cb8d4898bb17842f18ea703f207bc62e4ded9d4e0b7e7a882de9bc70e9c4574d5b8a7a14fc1cf8e470a46010459485bf08cd12e61cf845d07da12e421d4d459eaa3132670c425098e117265dc523194f1d3427385c0989b1b6c49a4889874e222255cc8b51a4e23dc444c31d13591bc64a486f512950366052816f01b10b7e03a864c8337066c65382df15da1bc4282853f0a0205bc41d804685bf066c36d82de910b10b444447018e02244216fc19b194e0b7c4428a618e922f72442cca703360b7c116c6210c52189c2fc822d189a3b54345832b1ab508b63728715045a) (q (ReplayFast.packedGroup 6 0x1a1a5c7c47f17e61a1c24f856719322e3c2cd4bf388fe3e9a50fc3911746287c37482f2943f287c10082931dbe383250fc1f713e619d45a9486d8b2e21b233dc67b1629282636d86e3045a083443e86dd141218844f786671e16178c0fa8a1f1ffa356476183cf169e21b250fc47908223962504c20d0dc608b46a8887d0dba28245248ffd074a287c0e08bf30aee386c4c68f5a97e725644618cd111b5287e1a48a1e949319c423c8fa6943f35646b382f503fa033c0334a0991f624142bb8fba930719c4573487d8cde27ca2fbc5e7008e178a259c3d907ba0db42d38a090e31083610686e3045a12cc2fb887d0db6252a43ec6890d1630144a286671d7a178c78586470c921f14142814f1bda393c6cb8b4f033a3e8a2fbc6db0bed212640386968f672f0c2d484a90d8f350c34b460d86fa32ba2fbc8490dc608b410684b30c1a1b1c3d986f511e2256431085f68f671b8c116820d096618343448c071cde18845a889ef0cce3af478585e312e61924416841d10961b746cb89031e9e263446046c78d4e1a3c346868b180e23c42ac88a710de3a746af89750cb6196478f460d8d1219bc30686470c923a9c132826d130518363378c1c896712cc37181c1045917de2ac8a1e89671b6c36384b30bee10b443e88db1862183410985f48bef212410685f7149234b470d85591abe249c32886270f65292661886f5149117de2598849041a1b8c11685f717e6386c46d86071c36236c4938a690ca230763138c098bc2105c6fb4bf397e6181c60e4bf38e0633ac2e58c1d186229a4166857706821a5462886b7099a337403887ff17930d3c33244b38db612ca3b8c3af058a0f72259c4b30d8f23c42bb872507662f22259c20d10921b1c25986db0ee1287e3d986511abd1ece3d985e08ee318142fb87711a5a1bd44ac89ef0f670fc46a4477197e6289a2fbce7d12b2399c7c3872489671b6c424820d0966287c6d182290b962fcc5128557146632840d8832701762f0c089803f0ee21da43b5800508621ecc3af85f706fa136c10d44b3909208342598c310dea292473e86dd18991b1e50086c6979b13546a246c7841a21245e686db096630c42bb83410d2a2f0c2878cdd08661e0c3ea86c709f602ac36e8c0911e91b1e2bb850f08621bd410685cb07e23b244f789211d76255a259c2fd1c3618a449385290d8e257c73e84b28d8f1c0c6a483f10d8d351609e86b69a5b257c7378d0c979b1b6c50f8a251466155c0d88327017608a42e58c690ee2044a50fc8c30aee34345e644b389660fc427d80ab181112ce0208d0508ce12cc50f84ec98d310c42f74c4d9d7623d2604c34b00823d3c294853f1c8e04ba5f9c57718611dc601f8771080d2f3636e88ae961f1d643e88ec8960705241b549ef8c4232a2363c6290a522cc4020875308ce1b1c2f04849841a21244f7892b18d231324f7c68b189921c632c8c08909324bc73e8d44841b27bc7b1820d10f6212447188e711d223ac4788c570aee3d52106c9ef1ec608344a98e5d17e634345e641ad835a16aa248c4910b5d218e0d485ae89231c941ea86b6841b1b8c11681c1041a3df47b18b030dc608b466e849110c6337438183570a66229c46d88710aea15e4587868f12ea2da432a86570d522ff45e5ce010ebd2c3e16683250bf62da435b86510b4a2c3a438c5fb19ba307c438868f0d1a2da418b8f1d0d521d7c69685ae90e3307c2fd8b691816195c5e544919efa083466e8f630922218c74344919efa083466e89ef1ec62c0c75d849110c715dc3458c1f1eca30f2248c8c310e203a4618420d9efa3d8c58189ef041a235419289451cce307c44d89590e063e1c5b48dcb17f2122c248833c841b27bc7b18f7d128a399c60f820d1cca143a106c9ef1ec6399c4ac869510c62514581843d1f0e1c943498ebb117a06c45b28c9506fa083275dc6331e9e3aea7c3c6dd10213df64f78f63125624d4497868b18d315dc6344f7187660c4c7294c699a1a31a27b1cb030dc608b439d8cdb99b61c42581cb0311de1bd436d88f0960727bc36d86f1160624cc43588a3180e25444ab895f1cde3d5660f8c3c9dff20b4775c3c51d9d31ce6398ecf040618ee31d8151133d3b3e0a78aa31d9d31ce1e18e8d078a004c6394ecf80fe165c4368d2188fe3baa31dc6a304d618ec23f864e98f30f0c63c4c3d8bf6143c2198c510d2a0d043bf8c3d0ee52c0e37a86f1126a254c4ac8559070236824f7c6e3045a27bc3a38d2093df27bc371822d08fa150c0a486ea93df1b8c11686db1606166c0cc819d033e2a8c64c847f13de2d3c695883501512c0e36d8b0311de1bd44784b038db61b8c1168b0312be39bc52483b3135e159c41c87250d123bfc5754cd99b861dca581c6db0dea1a9c4a98c31126a252c1c08559114e21bc27c8ca11d3a1c346a78b030cba1dcc2ba877f04320ebc62c4b03944e16a42458b0319b13aa64e982e09bdb11fc13680789aa71bd44814c5b9eaa24d225ccc5b11be12e42c68d111e4534c63a6852309ce1bcc6988d949aa30d1c3148b4c98b7316c6888f7d0971316e25c858d18b518e63158b4c845b08b448986391d512bee33782471d2e21d66b885e68557095412882ab044d18e6116863911da21d44ad8d510ada1b7c4898f631226240457d8345188f222445f4afb9202244c57d8889188e) (ReplayFast.packedGroup 6 0x11d61e7841d8b1e365a15cc95f083a240a0c8c52300820d2c0c883cf0106137a080c60714d1017e36e810101ea001c0dd8c5b1b460ae44af88f111860e0402f42b981ea001c08081bb0dba0ad66d186f50839040615c807f01061b74080800701ea11d426f8b8f1cd63eec2b6826b06ca26bc2b3807b056a2e5c51144df8a4618cc0208e0f069636542df8cfe88eb36ec07a441d8766107215cc0f5000e0ae40dd81191e5a162c23e89af09be2d1c58f8aa308ea35a226fc0f50b16159a15cc6dd0202001c07a8dbb0572126e5c786f51cd50ae607a86330082383c1a5828b1ab6376c11341bb8a461d2438a83951bea138468f410181ea001c313820d0376040403f82b88377040413581bb093627c403d449b88fe19aa0ddcb6b1445040607a86dd020204640dd89ee820303d410680070c4e040408c849b0573020c13585b30572137c4f8867c89bf137c58f467d97d6103403d44df856a3a3a24dc11914c23dbc79641bb8b1611f40dd42b590962c0c77841198b1e3482080c6dd0c4e03d429180411c1e0d2c08c807f19fe16e44d7810101b90466145822703de2cac4128254800f03d437184b9000e046462682b484bb0d9c1b2814902a23ef47d04119856a001c34e82b504ba001c07a8deb0232137c1de849b142e03d46f586f5093516ce135899889bf0ad4003826b0c922c0c4ca44758292282216bc2931db90ad607a85b30dba19f407a8007023209742d982b50d12348436e869b08e90ad607a8007023209742d982b50bf227ac16b84de942f254c48288f111b60e046288a7e89bf03d450b84c709be080c40a8c971d05285e07a85b30e9a400436a49eb81ea34842d9c56d0b16163c272ca2710290ad612e8119000e03d43a685b30dba19f416b82b50d12348427284748b67097400380f502321d3429386dd0b6619f66cb83ce8b6716cc16bc2d705060a341b245b3856a1a24690847509be170223acb4b1e42080a15ad0010da1097600380f51bd61d343178e0f008a11d42c5858f1e5a0b4c12e83470de6094c2d982b90dad097600380f51bd61d3436e862f1c1e11d42b6858b0b1e3cb4022825d074a3d646a986f5083909766f5874d04b90816149820484bb0b4c31782b51dc22d0412e8db088eb03d4003874d0c5e383c022867d05a627ac1a3825304aa08740fb89af08e927ae003867d05a601fc07a874d0c5e383c02286dd13d6286c7248ee1049e0a4c70849eb800e19f407a874d0c5e383c0228deb05a618bc15a8ee1168214fc12ec14900ce282412e42b580fe020c15a874106d60d9412781491de119f607a80070e9a18bc70786dd1b2e27bc272c4df19e1021e04388f0883b3b8c477411981ea001c3a686210dba10742c5858f1c36328c7008a410232286c15682b313d61b4433e8ae68233392c0a480d9133a046403384e5142e27aa725c36706d6356415489ea9483163c310874d069a16cc5208a1b1c8f0ab436b4ca39c3603d400386210e9a384c6514a419bd6391c0a489851de22902723c36b04ce150c7538bea9c37001c07a86dd083a163c2c5874d0c42383c4f786671e1533c62e38ed10a7d107607a800719e2107223ac47500f5380640a8d031ac32acc64049ef9c52340c56a8c80883b1d344f786671d4e3b1420e84e50b82149c6b04cf193de34847538e84800f03d43718007097333c425c4ded84ca2e0432640078dba03d4003856d1b763eec5ed4dbb8e92336a2a0cb59118508363a48df08377159c4d78f6b041a1502003c0f50376365c4d7853d1ede38446dd8011000e34e41488f7e9b9f19cc7084dbb8ace2d1a6d1cd5312093486690814f135e2a8c03c4d2180fe020469041bb8e921c5438883951bea12744cb85c70b823ea429381ba9b37018c030868690bf217c44b87749a8b0b4c11082528db323bc46c8ab512050abe36c86cf055e0b5a24dc93312a224942008e7088cb1fa426c446388ca118c24d84ec9a8723244878d9b11e534d61d983029a5b17442e9865107e233ca656c05905153146189831b1189307638c84a11be93016189830297e70abc1294a1f877a0a2a504c29507451bae1488d388cd73e9c2a1820d82922e0207ac6e3045a083450f866b0db603d2335c26d189a392c34d8011029e0da46e78d58823b1bd460e40f5841a287c50486e3045a1b74626811d0dd605447da8bf301ea19ac60289b08cd7359c23c8da4823b1b8c116820d143e313436e8347023a1bac7da8c511ce6359c33584791f2d31460a880f518a20bbc5a78e1098a305440548b8d135d03d606280f501511bae371822d041a287c62686dd195a1bac5a34c4d8d3a09ac72546eb88fe083450f86e3045a32643754c1d9a5a240a375c013079e3ebc3754a1f8db6287a603c63b00223a347674c0582a23564176847901522e342a24bf39f7a08041488dba943f2824371822d041a287c1368c0503a22fcc36e8225056e0ae44cc4bf38dc608b4739838d071e2fcc4bf4c058dc608b41068a09143e09b40f681f11a6a2b9c24c89b917e72e1c7084b8f9e72257a50fc6e3045a083436e8a1f17e62e3c17982f9069203641b4836704d62c4c1e74b8f9ab20e3423c8b8f168e05444da854518523cea5f9c6e3045a2fcc1008fbd05260a4476f836497e71b8c11681f7171e2d1c0a889b51c2230a42cd8f3b169e11e46ac49b5936a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a2124c8fd170a09220a6c63700861182051c8fb13ee22ba03ac0a3029a1a642728437033613c43338ebd17d219242f186d3055201d2278c4e5029a1a6465d84f08147139421b86db01460d647ce414d8db6028c0a684e506b2256c21b8ed6829b1b6c051843709ca066c3c08beb0ace14f429f8479028605340338b8116c6207a5f5c6db0146253c3c0892317d6316e34489c897d7028c27285670db614fc0a6881f0a7a11e40a1806704c6065c39c8d370ead1e0636d80a3124625544a384d50c0a10b427284370db6028c3c0892289e3329c21bc0a30db618ec1c6c9d1056b3bac7d240a389ca1b6c29f897d0ace14f423c80a30d32032465d8437192e199c2788c5a81470ad427280a30ace14fc1c6819b17d6140c0a6867316c601e25f5c0a309ca0e3429f8e930a0a146c1ac8beb0df2241c45886df156623ca5f5c91511822224277438d89ca0ad44be853f1c2218ec0a782650ce620546518648856b028c4be84e50a7a11e4275856706b214fc36d8963071a01fc0bd8eeb0a0605340c68c6b04e201e42e181c304c6146c1c48beb05ba07c436f872703a239ec7048649041208a43288cad196a17442f885f31fb6079c25687ad0efe1a3c15382b4995b279c4924beb89ca028c4be853d08f213ac29f838d031a170c28d8ef9186d0e3627280a312fa0e347cc8c970c7631346b08814871b139464b86db0c6a028c272856712fa0d64708863b071a3ba460382b918e631341328059102a21b441f87cf00360c6407589811696074c1278f0913920a341fa868d06ca0e9472940a389ca1b6c051869901922fac65d8cad0cce3af46548b510bc619246fd853f09e201d265dc5670a7a14fc23c8143132a3c92656c0a317d6329e2728c979df20d8a62dcf470bc52fae2728b3f8d3210de1068e10871b1394708863b13a21b1477f40a381461b6c1c68437167e4012521c0e9064634245214b11829a15123c0cc97088910de36d84e501460e340cd843717d62c447b444379d2e3be477a438d814610dc2728e1100ca0e347f68e89078a2fac4e88c070026006c2728e11071a01947f683c513a220543e284d50db610b43c04b1187e23bd2051c0a318b63d4c5888ca397d631c63448a009623028c62d86db0eae10dc27286df0e722c441e54c5b89ca066c584853f0ace14f462d847904cf050c41d87271e49028e21b8beb01461a243508eeb14022052051c6db09ca3844362875700c23ecc39c8a0917020a3c14983c50146099c31a886d00b2093c63846c58cee39a221bc6db09ca01fc31d819b086e316c7a986c5167f1be459f46c580fe139431d819b18b62fac64b8f68886f1b6c5f5838909ca18ec0cd86a300fe316c3ab86df1ea61ce41d28b370ca21b1421b86f91ebe214448888df1dda15e42ba842d09aa296444a813d091a111221bcbeb071221ac4a48f6919ce240c2ba83f1086e2f941fa89508d8b139403f863b0336316c3624c9787e20d8a62dc3631df2106c2288c32967f2fac4868b3f1221313636f8d02967f10b426a8781967e3bd2272cc4d09ca1e047a94c518dbe23d2272c5970b2a15b431d84e4989b1ca45ee87110e2a20ec0b88177201e150a5f9c17716812fae301860912412e3e78a891e96d70b540fb825496c707cc2f14b478bfa182448f4b41939a019c38c82910bc5099e00882671d1a0d92595c34516992c0e1b78e4c95cf2e5438a4a7f92a223bc6b788d894fb186448f46118c22253a524c9570c1e2542364c6f90d9121a64a7895b11ae244c480886911d929066f188b08b7f16fc4ab4a17902633fa4f8c1b1116127be69e846293d716542cb801293a3165435080a290db003c009802e90273fa40de42b98c7621b44098c7f02a20ae240bc00f0026006a3d4c24318291b665a58d03108e305233eccad0e822fca335c91512060e9c25c45bf917a23fc4a2888d122112e648a8949118230e4477449b9996193a23ac34720250b5e45d88fd1112243a004c0090a010ae62ca89d0856b0c0447f4233846606f212ec3b31205092647e8b5911750836132866d0c9106ee0318b628323105c6fa40078db6001a08cc74d0c5e383a003c0f50dc6001c25c405f8dea2302003c0f5000e148c02f862d023234c42c58ca6823303d4003805f0c5a1d3436e84e7023232ec2c78a1b1c8e0f3a08cc0f5000e148c02f862d0e9a1b7437984e7023232ec2c58d9503220d340928d3a832318b4598824913de1a7436b405f80be1b740c880f51b7608340dd825d1ab21a1c0308e8905ad097623c8fa914360f3c159864e841b29240dd867315ce09ac3218fa9079d064636e819100be03d4106825d072235645c784791b4a0ad432886f512b2254c46d8b0d0d12288c40b85670b66347215ac4791b4a3cf407e8b46841b017c5248ffc8323017c07a80070a4618cc36e83470de635443a48191037611d415d82ad056e0acc126864f03ee11e434341bb966e3b7c1e7858f1c21064602f800701ea148c3198ffd00ca138423c8e111ede3cec2b6849f14fa117202fc0f5000e017c36e81bb032208346dd849a83771b7402f83a5000e03d40dd82b509bd083636e805f074a03d410682b90a821bd448288f10f52236a2a0c6d912bd137e482854111e10ae607a805f0dba083400381910572137c59b8b81029214fc2b686f51eb1137e07a805f0dba) (ReplayFast.packedGroup 6 0x106422786cf15ea19441a98ce71a9a074c37c85d5121d09064ca806705a22e9210ec21d057200ac39883ec843b00ac03a86db01923f5c34c872906f62de4015869900ea3f5c36d80c90e520dec36f873105720e742ed840b0832165c0df835104e201ec804865104822bd4169821d08a6094a120c24104bd0dee4ca806705a21b421acc9a116f238c403d42b980ea176c205841907e2165c2ca856d0db600ac39885330d3e18ec603878118e60ae462687c5105a00943e7831f070236bc17184fd0cba197c65e8c6f03ba1f62138c1471915099e020882a84c70104127425f91da253c5b488d684831b2453f414d867e01046a2413390f633a443b402b8056163403a853f0a2e04cc0528504826700ac2c6853d08f21b6c03a8cd506b214fc2b3897d0a2e3f341f881331dd606342e287271e4a194440f8f9c8267108403f86a317d62d7a015c075029a106420a802b048204cc12f827104ce1a1a12fc0150872097a120c6db00ea053420c8133005610542058b6106f6090434483871dd601e4295826303e207441048f9d1c8a1b621c3c14d005604cc1c386db00ea1064205841506f62d841f88420848305340158133070e01d4205841506f62d8420c83f10db6108477580790a56066c030826303e225fc17982f903a239ec27f824113dd10867848fa4870f01d4205841506f62d8420c807f0c761a8c03d8f070d0e0a4c410853e86f701d436d8fdd17263c5c41d838701aa1b7c134c2f905ea07b41a94133805601d40a684150b2a165c09980cd001e1a8c36f89a1171a02a429d814700ce12fc133c29505262a3212fc0cd00ea3f745c989a1037e380c41d41338b2e16540158075029a102c20c83f10db600cc0998f4315dd04ce03a814d0816105401580330b2e165420c86db0d4601ec78386df0d0e0a541498d4d04be2a2a019c729174500ae36d814d07e201d420c8269006600ac7748133082a099c13886511b5e19f2138c6c10a7d09a6019802b00ea053420a853f028e20ec36041538082365206bc61711a900ce36f814d07e201d420c85950056165c007863b00661b6c06b81530265099e48889151e7e243a0a9c5bf14860b5c329866a81af01d44d0802a806716540158597001e18ec2b68015029a01d436d89a10dbe035c20c83f112ca290c3288719008e0db4019815308ae317a0a9c8eb11ce3744456403386a200cc06bc94711da244c45f8901074e30e2019c9651486194438c836d1b1e0aac62088ab084100ae0198b610db601d40a684190066105420583f102a6099c77580790dbe14ac030813304d2035c015426980ea0534205826700f21b7c0a98eeb00661b6c1bd413392aa253c4ad865308a900ae20a852b04e2066c0bd841912c60fc413486890be20824015813310d214dc22b850490d31be4452453783d60d44128452b9b2614fa1bdc19b0832258c20a83f10a3e2de44f78067008221a4134868906f602ac699437b86f614ac474437b975e14dc2e982e31d3e0dec583426993a23092133c26902a61b6c03a814d0832102c1f882671f56004436f8dff0d4619243288be884d301d40a6841516f2019c28f86db0832054c019840b07e2099c0cd89f684cf18ec6038c7304d23e920a9c075029a00cc20a840b161214fc133815291570b8416b81e3118e22244554153806614fc0a68075082a10641f886db02a605245bc81710e32194436f8be988aa290e6d782d7849223a20a9c0670d8a054a019c6db029a0fc403a8419081600cc16b85970b2a0fb4351807b1e0e194440f845493ef27bc017804100221b7c4348f3313a3194440fcdaf0db3243c33ec6f912a111564aa8ae1129d0b5e2cb85950c76301c6398aef04d33d0441640338db601d40a684190b2e16541f889f713a2115436f835105ae141422b80330d4619f436c403387e2106416b850508ae0d4420a840b04d2019c41d87191e0e0a34148803300f6092c36c42d7988a0b5c38c8651148509a6205841907e213fc22b896306a209a44aa894f103e3c1c54dc65115c109a64b2826919021ea44d68d0284d325940df807b04d23c1c32786510a7605e41b68a9b03a628546208daf04912a6e2eb82e111d111560a689d100ea11542828c450e521c52521cdaf1535274603a840b0b2e165428f8b7910761c44023872d13de3c1c017478193a23bac007413392ae228c4a48951122a230447789031486302c19781328a57243c4a8837b1e9510de1a8824c829b053403a86db12fa159c29e853f08f212543c08f171f7e14ac284806701562d7c21b836300f207c4131819b08761b7c6088e7b03a2118410482411a9a32e434482d71c8a2a6a21bc6db029e10dc7d24b5f80fe18ec0a94781829a1e0403a4a9d9d2a259447643ed8b2e16547b6414d97d22a7403a85db1e2e3efc29585091e3211fc23c849507da019c5af85970b2a01d436d814d1eda097e03d825f1be52fae0318061165e1a1c23f8f448bb71b7c5f48509015601d4280851f0db6176a5f4c5970b2a15b431d8c4d00ea140428f8b03931a320254ec0750db61404284851f13ee3c6423c8a9d1f7e20ec7ee4a9d81561b7c2edc5db1537244c62389008bb725942ed8b0311ce22b427288dc93ef1ca466d4781963230da278c1f50bcd13960d8831d153510de3e28c81189a0c8c54e43ed87da2e2a154c48d090e)) (q (ReplayFast.packedGroup 6 0x14de14c88a310d6252448a8903063e0e9c4448af9060610846c3821701de124c28785750efe1de422987a10ee6027e04f827284d300ac01982ab0c762abc016819b0dbe09a479a86031ebe15646a484f90df20fc405588f30bca1784328870d06da0d44188831905ea237a1a8c1d3112a07ec22642b186420c6419188d911de2cac460426992ae24544818603129221ac451829911120c7c1d3826919ce337c46083031b0e085c595850d06a223ba016c63b00560aac14c871d0a6614dc2cb86a70dbe00b42df80b9817217f465a40b99a2a32d46a484030802156427c8cdd0af215d437c8d4f110623cc7e48767063e02cc3ef82b1017116fe451886b129224544a889030aea15e42fe86c70a55165e29b863b05560a644b186df0b2e34542ac8f2f1b0632d42ac8cdd1e2627141ba8d4f1d3a220c3ba459792c633744ab88a3129224544a88903084227144ba831f0b2d14de31d802b05562aba140cd830ee60a0413e85d088db26140fc8066884315e46cc42ab806614dc15542b18af2143407785f3056225e215cc7af03cd0aae019863b03360aac03f80830d4619bc5a88f331c42216a155c2b9005618ec11682990e3a14cc4b18cdd0dbe0dec155889b122223fc18f8af905ae119428742ab805618ec11689630dbe0aac047808d19d621fc44186b9063e0e9c6e442ab8a660a6401582b90c7600cc0cd822d12c61b7c38e837b0e060d6466e8083055615e42ba80710efa0b5c47e888511ea04a6015853d092a0e7c23f847908762e4c25f845d0a5a048409482f485af15d41d38bf500061082158c3fb08d90aae299871d053200ac15c822d00661b7c1bd8cdd03361c0c288850f183e0b5c212843108662fd447e8ecd17720aac4ba813d0ebe195c2e782b10d720fc446384c715250aae0d480e701da16bc45784c71a5a074c0ef88c7068a010450a82aa88ab11544ba437b99ba224c486837b0a1e144c4e28bf086b316fc1ac85d5011621ec43f8a2f110517562ba857912ca337403889750efa1754474859711b917564ba8c1b14563ca463b88fd185e085c57c435999ba3d94287835905ad16fe4b28cdd112624344a188e711f60dec60d83a70bde08bc35590208b2f0e9c22b45958af21d9c4ba87d71d9213dc2d0827b17f90ae601982b90a6f1cf458442b9805618ec019819b12620ae401589091d2e30cc36f88e303a623dc1b784fc8a5731a45fa42b9805624c44b4863b121200cc0cd892b057215d4445829910ae15e43c1876d010624b436f88f71572349c18f884711122fd45f6803b07c2295421d8919008214f425fc4951c790ae631d802b12620a6415c4465886210cc4c7851088af2ee422acd87089d10862ba8579063e33746c38e6d0ef225d43bf87a10276108418082731112114c3b9427386e20f64139835a88a71de43c880510aae13e462780bf038a28aa227ce6d027a1d7c1b883d888432444487860f17721d7c63b86570ba108763b682cd1ded00ce01580070b2e1654019801113d6003c3e2802b0ada2bbc10e882d105e313414dc02b1d06004400780350f9e009401784f91a921444513850f18de307c2d48e9d07e2309c15488150866131c23085f90192006c2108bc1080e08545f7421d806616542cb87c515de1b7c2ca8597002227ac00787cf004a15b4681829b003614442878433086200ac7418d031c7631fc18c8e5319421c0c38e853317ea0ebc10e429b93d6165c2ca800f002200ac74187cf0ada144428784330862009460f8bf5182a1084101866f1be21c646fa872d053510860778433086203c44bc86031772090434785f0805300a43cc4033805600cc2b6863b045a09a436f802d955e1a9c14c844f0a1e00b421984311eca1082227c90d10a2220c48a8f8d0a1e10cc2168d491d3a16a43b382a908c909a614c86df04e2143c016843308623d94134842197ea0fb637c890284d3243448889151f1a307c6a48e9d0b520aa465782690cb63752138c27112110d66219843117ea0fb2168c66f10ea30ca019c2d10dbe0d6401685330e3a00ac2b682990c7608b43818f6505ae0dec219843117ea00cc1f6c51112ca23741b78d8d05c6308c6378798870f12b4358437b805a211447d43598ada143a1a8c3a7063e308c6e18c2f0d1a17ba16bc85111e6143c288843301e20b4e405897485a318ec015822d053215b415cc9090dbe09c644588f71a4e0c7c1808303042e03bc07884930a1d09a62ac8c1f1d3a364212fc31f1205094e16688d8848310c407880ef1db2124c32b81db0ba108763c3877d00e23a740c3855719b101d6490875b129900ae03a802b043a16343a28d0a843b25f4120821d00561a6465d8731105a321c10e8b3f0055090610e802b0d321b7c31d807f00ea3f5c36d85670a7e3a4c1298f1706c61414120814702e209a403d425384a600ac31d87310db63e72129c07504a600ac10e853f0ace1a6436f863b08320fc403f8e931fae0d642828241028e01ec16b90090ca236ba129c63b00fe0d8c10ec5970b2a15b436d80750056032434c8731043a094c57789eb11021f14416801110da2e2c12f8c8101a6147c409812c84bf0044436833514e206c42d784c708c236541f88419040636bc328870b174a0afc1ef42538c76087436d8075005603247eb86990e623c5c39486df06f603547df850507e2) (q (ReplayFast.packedGroup 6 0xbd46b380d50526019a139c6750e3108be2cf8bab131905be27f816f192620ec67941298e96342a04fc18102fe0c0a016c935164e254a015c6db005a16345b0802b045e027c094422f805600b439f812992b604a476b419b863a22fa094c02b0c760ad2015c02d0b1a2d84139822f0dbe0a74016858d0252066c0158f350d321ce440682b10a063e2c03983cb0a7e0acc1568b37028e1b5c328853709ce07445a381d30ba232d2158c66d16da1b4214ec02d0b1a09cc015809f0252066c117859f0e3a14cc4ab88a310d61b7c48a890319ce0c7c2b3880d087625444448a5119be17f446080f1043227145ae87f91e0904a604f802d0b1a1b7c59f8128845f09cc117428b83fa178a117c09f051600b42c6819b005614cc36f822e85171a9c04f86df025109ce016858d16c21b7c139428180262d5a139c02d0e7e1d14094827312221be44ab4273805600b43a2873f025214cc2c6819b045f167c38e8273045e1be4479422f8df20c7c2cf871d10a2220c30189c5045e0c041818e53043203c421887f90a1d08be7a4831f0c06220c42889c50b3e1c741d883af12ea1dfc3fc87690a22289c28786c31d42263401e80ef05fe10942928493050232d453988c91a0a2cac1f888df07ee0e041708c191abe076411742818c06275c78982811b42076c2b1877284e7240c49988a310d6245430183a7063e361c66f83030432085c07880ef0926143c3fc87dd08de31a4139822d891e2bca094c02b0c76301c775882d1d06004c0078d030f9e009400d8603063e271414586530cb20fdc3838c4b05360e941d8822d12ea1a243e98a0102510a6e72983d90d5631a2145c603138a0c7c016859f1afe0a2c1d283b1045a1dfc34487e10d6228046c484d685172aec1808abd0606085c07880ef12ea313c117c5610ebd08b6016858d0d8104a6634840681933064117409f805a16345844055863236e46508bb91b4e10843ba402d8db600ac064802d045900ce75484f6805b00cc5b086df005a04a4064802b0066066c2998aaf00aa1be44868f8d11e60c7c6a483f10bc232a42f286511222180c1a840559292245448182b1013d00b636f802b02520324016871d0a66015205cc68f0b7d015605c8aaf00aa027c18f83ec813f0fb466e8da708420e9c57c8e6d1b0e0c0c10c821712ea03bc3ce809f188502e647d89430bfa0dea02ac90d10a2220c48a8f8d11e63054487817b0bfa13e427b84031a9e369c02a828b075e25d43bf875f0502307c6d080b880ab0154330428b921a220c48a8f8d11e6243c18f866b09f104a60198b61025109c60e9871682531b7c01980c90056066c094866f1866317475c85e0825300cc398812912c600b4064827119ba066c344871d0a660a6c47d887f11fe23cc68188fd1b4e27242f8817b11ea08242f7842505a60ea477e8215053a084446382d706220a2c70442d7a042195c5dc8c691b4e115c6c384b31db23c3c62984f885a700cc2b388fb11fa2ee40bd88ff10fe33744ba87830efe1edc14082d706660b4a16bc02b118e086c1cf81c3162201e2169c2cd161a0f7c32b81af0ebd0a6e381837b0536108418f82d6853710844418da718d20b4c5f2427180561a2444588571212226447b412980661cc438180c9005600b438e85330a7a066c23f843b053605ec21c81c304e23d344b1838d11f623fc47988fd110a23d4094839f06b223741d48eae871b14cc38e802b019200cc398853d033611fc21d802d053605ec21c81c304e23d344b18cdd06f61c0c18f838d05af0b5c1d38e6c85af0c7c6d382d3060214ac10c85ed05ae143a1c6c73112c614f423f843b033600ac488890f110a241c094839f1d3e1132169c3a7075e0b4a1bdc2ab06f60c7c6e24273860603bc3b185970f4204ec139427188d2222c495890911ee0c7c1d3830117da0c0c10c80ef04e2124c2ba84e907ce0fc45ea892d073e0fd448c429b8f52340c60a8e83001e00443e2801b004a1f3c18f86031b0e222457c83031b4e108410c80ef0a56114c22a40c9805a0e3436f80330b2a1ccc064847d1db6193a064c595078a0e94015869f005a31e44168d03001e004c00887c5105e0a6c01287cf019215d422e84f90c061844347867c81930f14416802b18f235241f8831f074a361c27c800f0022004c3e780250d4e0324330865f195231ca2cac97d0d3e00cc4d78d21005600b4741882d1a06004c00887c5004a20bc3e7829b0af215d436086890d32006c36385cb0c062c9463484f909ee16540598f15161d16563018c69198615d42bc8bcd0c220ebc2ca46c780563a0c301882d18e620fc6d083850ba91b067d889988d3f00cc66d8e110e5638320e5c1cb044d165e3bb87730ec2165c0778d088cfb0c7c6c384211b4e25d43c68be5135a000c00280bf1b86310a335cd870cbf2ee46a787650f220c0c4d680ef017d18466348be48bb7058c502428b80820a2a2eacceb0d661ac46c4813c8b7f08642f845978efe1d6407782a088ab0e9c5a487dd08a912fe5c288fc88bb0f14746881681af11744aa80d7129911765b988d311ad09a61348955129a1854490426984d21844491402d8db600b21cfc39f092a12fc53d845c8a6f159c03d42ab921a0e9c47d42698c1e29f2016c02b005a18ec116402d80560aac01985330c76066c0168aaf04d21b7c29b87971ebd) (ReplayFast.packedGroup 6 0x4400d8e290dfa202437d88030dea20e43628cdb1c2215b41a887250e963d5a00dc02b112211ac0098011001e009440786c11f4a006c5a5860b00b231fc19681e305c231341098c5907a208d202ccc850dbe006c5a5800f00260044681884713e62022012c02b1122006c5a586c11f4a182c0098011001e0094420820f107201646268321042605743e2854709f202ac11983910fea074c11a82cd15560a02119c0110026003c01288410056224400d815d0f8a151c27b83f1041e20e433782030bce120403281fe840719bc652415d80b20044009800f041e20e4042c73f19b501660088013001e0214009800f0022202400d8847169500d6347815c804b0094107882c804b2f74009800f002200d440a802b11221cfc55687c4803718847148c4d004a1b047d2824118b2085c10c8adb0c4238a40098011001e006c101802b11221f3c63180ef09262b2c37b87c5107200be39f8bdc804b0044009800f004a210400d820318fe07ec0178d030a5e32040748ab113ba2052017c6210dbe38a200dc01b0d9a20b200dc5cb0022004c00782410c4238a401588910f9e00bc02c824304660b7400d87191b7a1f141028105049615bc56582d919020cfc681846518b10b663108e29005622446d48c4c820b0a3c16c401b8026004400782330d823e9419482dd0486006c2e582410f9e00bc02c836d1b1e209417183d907b60b8412780ab058a07742558c811a0e04140d2866a8957068c0098011001e1b0401288411102099c31a42338022003c0098025108200bc4408c7f09560db43688c81068a034c097812b0a3608ca368c6c11f4a09043108e29066a0f6c0d887c50d931cfc5d144ab98fe321438c42438c421cc471440258c4238a40088013001e00ac44882430aa220e42a387c50e7e00945d18c7e804b1b047d284ab063e1884714802b1122090c2a9854f048208a40098011001e1f3c0128c5915b6370c3bb87b10d920b9427d81c503d203bc17846c98c4238a401588910486154c0098011001e1f3c2a782410d823e94255831f1b861d7c3d38adb0aa220e42a387c50e7e02ec68b8c2a895718846268e288487188471480130022003c0428013001e004412188090c4238a401586ff1121090e00984ab18fe090c3108e2900562244008800f09f202ac37b883907223a6c58144ab848609040088013001e1f3c4cd8c5904323ab2121c6211c52004c008800f010a090c3608fa5063e09041ec82bf07b6060c27c8161034602ac0088013001e1f3c01780251102016418083031672026c0828c810256085c1a28c7f1b860b8462781d3095612bc12785f90bdd090e3608fa5063e1884714802b112213e405580110026003c366883904821f3c012816704860c0418181890136086410b857f189d090e1b686211c5209041be827918fe0f7474d8c81036236f43e242418c4238a40088013001e1b3441c802b11220e943608fa50f9e00941218809189a0ebc1d889c30da2006c3648cdb0e7e1f145658d55155a15bc2328431102a17c40ae85470482210401a82028da31cf434c87391bd60d42121c6211c521b7c12146cd8c4238a4107c02b041d18863108eca8cd7124c28946218022003c009862100361a2c36686fd0ada1bec40488031fd61c741e6868b0d9a15b469487190cee3842310c6210f8a004c008800f0dfa19aa366c71d002600440078f750e4a1bec1d288031cae018c33a84791f2e3792364c6c10c063e92363c9c30c0610b43308ab08d831b6c714869f0f8a004400780130dea1bf441c8dbb10111a7e36d8e290c43167c1a880130022003c37a86fb0dfa20e440188090d8a3842276c62113f9109e291862d1a7d07862708b76806b3354213807d00f201ec20c803500c6019434183590bce18ac5a581ff13e620247ba8847010900d603e8419006a00bc27681e108c2147400e84810cde179c60e82de84831f140158891048211ae37b882c848317f401588911aaa31344e1800f0022004c3e78acb0862263c2f88689084215bc38e8357004a09040ae868f050219a439e8a1d0c8d05762d485ab0f6625d4269879d0fb60574235853884831f3c218898f0be200942a685491bde006c34782408cfb19cc571466b9bd62022306ca370ee218341ef41cb8a420104598834b142e020403f8d950d9a1ef40e582548cc3263c2f9465f8a36318231dc84f1036092a308c9350ab2257a2f2cd95096a17022dfc88f0056229a2ccc6f70b31166e2bb856f0b33241401588f88b2b35c45ad458d8a321412281c503118114de47d88b911122432281c503120514ae5ce895e8a07335c4af44e986d20d940cb8a1a89bf2f147738f0c89670ecc47c445d9dce0c020decd2b106a0d9a0c6c175031a06f222bc8f115b2257a22acf2b00cd114e42c8a8f200d113632a8db4887307f403344278cf22afa0d6c54d035909de2e886b312c209dc1158e2287ef346449b43ed90f224fc4a4854712650f2e20a850a873f109c27d438d833a0d421bdc4fb12690d6603389cd16290d462cc802b0b350076015801c85af0b5c27c40218a8e15bc01042d790f2151c49f421f83da087c128402189ee2b2c2d483f100410b4e28e8c64856b1d2438842b3868e021a07ac59f01ea0ac63aa8cda81eb06c42cf890501d20c7407a851d0a0a02ac08642ad920a245c1d384de853b)))) (q (q (ReplayFast.packedGroup 6 0x334c4c684ee806b2214337867112b604b406d88391292199c49f89570c06228c4358b8102b6194437d8acb13863554782842108622fd46448949127e2b2c21889c3114621ac49983ed006a1752442c66f120619bc06d88818dbe334a096c66f01b624fc338895b0cce2e040dc815b0ca23e044ab86fb12be04b42774879808225c2096c603138624cc2cf8103114621ac18f886d0baa1a3c3c1877f0eda1e940d9812d10f2144c2f6830490f3270c077850d0cc200142f982ff0a6a0f6c1ee8279189d04b618f86031266040c4518511144e3c1428780df007a1494212846514e623640208d0519da04b2436c5831b31218649986f7125120e649f856f129105b60ba816d0dd120be36d8cd284bb09744af47db9072237239dca27123519c636d86708ce71a8c2c946078c0e2b92338c66f01b6334a308c6111295051e0a3807881b700ac33780731d4600ac5be40a98ce602a400a8717000d02a65c080a9000e03542c640cb8b1a001a054cb81000e3e042c68073005619bc06d85190b2a3e143ed88f080e719cc5c081490ce201cc003873b1f02163438b80cb188a1ba2039cdcf0ada19c45c0814900561cec2c7858b001e09ac2a1847f0c7e34044cc84631caa0db403980a912ba23c4482882f1eba01e2417ce8f04a7074c27e40a99b9e1cec2c7858b17020524007854308fe09ac31f899900e634041b68e5508c619c433786670ada1bd44ab88ef12063a5455380a900f23a3c0f78253105d215e6418d01001d20465518e2713711cee6e78b810292150c641864310260daa338cb81029219cc40886430a8a19cc5c081490ce235646808b4f0e76003a408c9831d611cee614867116a505762cf856f10c2399a07ac6db12b203d4003873a81eb21b442b893b01ea35c4542894c81eb148436e88ff108223ac42b893b10f200ac40880f50ea6316437982130696235207ac52110ae24ec7c1802b10da057407a48798056256437a89570e9200222c8c5c50b921644275487586da3792436c5210a0121a64ab86f719222186015893a90b7034c763485999962d9c4188646862b0c543008bf690af1b6c380415d8db632340ae473b8df624ea255cf17000d05764ab843d02060574475873b166212ac36e889d11fe084c53b86db12b11cee0ae88eb10ae001c49d873b0e031bec4ac415d82ba1c04488873b18e91c060ae8b310dba1c0242bc6dd11fe0c4c2948505166a2116290850501a23792421c1af0b5d21062908a06907f07ac12a45038a06252241cc3b311e1166e2cd88fa906b252c46d8bcf124d0ade0bb829105de0e6a112c2b7044920be1d983d880bf017c461482d8d421a8c0074241848224d2415c1d318652086479886111b9045608a830e903f289c4654817875a242a07dc0a900f100c607d80308cf7188c33d481587520eac1b88e1c8fbf2ed42bb802b11e10d263a48e0e8517189c14587df07320d22409c19f06a1203e3118c32901b36f41cc89cd06191a16067833b05e90a2e342828a8b2716442c9480989860d4221cc43905e50d261a48e14900737d451a47df8c4e0d622c9c593001d1f6e48b85cb0fb6178420d87df12be14145f98a348fbf178c0e987df11b6245c19289be8fbf1f7c2f085e30836104c0fc81ef00ce01e406585048fbf245c2e587db981a3e423ecc5e10bc60b7c42587cf905212f4324469d8d361a7400747c5970632623dec6010eee30fc6ab47b385be179a3d8c5fb0f531a343cccff70d611e5e3ae83f90ebd1e3631884368f03192425e864c8e8f192432784990901118e1de8db08567020404183cc855b06c42cf8bab0b55004e166861d15ca194400942418a8e250207ac83b1f4e125c5a08cca81bb18cc12088f10f02037449a86dd0a3a3d9c3a3846301ea010450b808113de140207ac0dd126a1474319824111e23d9c3a386dd120a1e044a588c3056603d415644638482021a159c22f1295037615984f3000e18cc12088f10f022eac06e424188c624d428e824113b62e4a231c059122e13cc0038bbe81bb13cc003863311e21e043c68b310e8e2a9c29480410c66037459480171086020421d84628f1b25044a585471da51e063a485231ecd09de2fd8f1d0cae09da3bec6fb11e11d8e1b48365032e0f3a399c94b1552256238bc5191c3214146308713819601e2383c567135e01e2374c26d06d11b6606a850480fb0a4c100407b9272183c49d407980f201f403d800e8287050c2a146d7926a15444a0448989122b92368c92d0c1e24ba21bc263086d1b360ee800100ba0b840b38bc68cd718ac59546218c5627b2255c921117a2cc446a43c98792003a235c74919b62c5c2828f990e2a1c440688cee8483141406a846b019a0b6412081f105e619dc374871288d7019c38c83f7893e140216cc40b0a01090e121872480b3283439d874902ba016436e800717560fdc7ac82d906431bec47c42d999ae0a0637d88b684871bec345893a80b328344f983910dd201620e6c5010a0a127c309415d87221c541c8834905ea033c6a58007018a057417981cd050a1cec36e824300fe20ec120806701021d1c23b8a90848705546808e50848301f403d80790d8105761c8815c846713e4494420f907627ca0aecdf91ae9016633a829c804b141406a883a8027299c6608c0e801f09040074011855213da007c013001e) (q (ReplayFast.packedGroup 6 0x2cf46b382f302ee13844698f991a3d00560cb8014856b021c316805b0a4603ac0048dbb177e0a32075c8db12b2254c075895e80b7189c04386270e92257c33885e1058e0fc4003893500b62502149c6490c9a12f424041258db62efc6698dbb0019021e14982b50a461b74149812509ba1384379811f0db620bc00382d3010e0ef637a8f3886ab30941a1cb970d49021e36e8c35010e356445c8d39001d0a4e14985230de60d0c70986db010e0d5437a854086ab36ec1a640098012001a1a6c6fd05190a4e09284e10a46047c36d834d0dba0d5433880178d0e01841498289052a0be41de836509d21d8c1b48e9110aa01fc05289e1002d0ef614686f90e6d0abe1b283bf077a003a092c5230b82148c37982af0a460492157c9150085049625a85231b29047e316874d09ce252408f8065093e0aba08fc949023e1794291862d0e9a1bcc2738d3b0b8204940db81b9096a109c00783e91432267421149498e9a139c291862d0de617946a08915824a172208fc5e50a4618b43a686f309ce2454283811f1a8124563a6862d0bca148c37984e7122a109c08f8e16922b34f404184c11c491796273874d0c5a148c02185e491a7001c66948cb92b228e44a540e781ce038c4bb40c5818a03ea1cfc39f0ba51cce399892690af215c45cc14f136118163028a009157195c4c0489d92be254c0168aa090f31a3c624455191f2154447b4863916e02ec49448518e9a1464379421f8082087c273852516ba119c1f480c51f8604ba426c33b1a9506562c98738814f029c0ca8014814f029c0ca80168e3716a42d5848b147d1b8e34686a91796025a30ec5e303fa07d438b45b98c3a2b921b1c57d10c50a361468362858f189c4f6428d8dba0a3416388c911e60b4c38d42c78b721b7447986db122e0b1c371428d8db60a3238dc2bd120d0a36146878901910a3648b891116f62454228890b0d161b741b18aed0e9224344798d43051a1b8e66b88b08b73003448644518df6245a1b1c0070db60c5e5d68916858f0b1c42642d1955a241a163cbad051b00ac00380f71e46011e2908f830696211428085051d0220ec15b839b008e0a3461982550082332a07bc841000d032e3188af4801b0034064c9151ef200ac5b7400d801a245c064830c801b03245d682b51226032c3a5816f0e3203dc46f800d15f6243a006cbad01920ad448980cb0e9605bc38c80f711be3f7423c8909001a13dc1f884010942138448340f785ba2c0418b40cb8e22032606486df122e2eb406589130e922bb400340cb81921b7c48b8bad0cde243c33489110cea19440b78909001a032c46f8b93130226dc27c40cb865203da064c8f30196244c18f866f121e19a42cf86511076056c2fe82c70e7e0322163c9110b9e2604479888310a2245c26f816f113a34d46e08909031211bc2018a9481931944337890f0196244c2fe88f3063e19a43818ba311be032416389168193244444188510b3e1bec0b780c91211032e41d87490e2a05dc36d891701962eb2163c02b16de245438a836d14062e8c18686510cde20ec0bb890f1222237c44188510db61b7c489896512c6260417185cf07e2274c2848908801b00342fe8258801b17f438188830b3e00343a885d30b9e194413f86bd0df60c3448b400d8bfa0fc420084f5001a237c19482c6801b241c38188830b3e2e8c6e6873f1222245c5d686fb001a056c41d8988801b1af42b4865705961fbc35c86b30fce0032163c703058e0b8c37d836d1b7a245a163c9151832220c2cf890b058e243c2fe8d6b01ee1af40f28d730ba503de01582c7121e17f448b8c191106214427c899b09ee00cc178836d0ba2194438d82d1164203da18bc6fd121203de7c28bad0dfa0ad44898fdd11be0ca4163890f0e96244460c87bd0c1e167c44188510df61bd4064865501ee1af4531803285a31bf47c283290e96244460c87bd0c1e167c44188510df61bd42b685b90b6a227447985110192037c32a80f70d7a31bc05d89ab11620c5c483887911910b1e1688b1d146905be37e8911175a3e14163890d06c61c64388816f0dc60b4420d8451056e22962da85048dc71c641b6871101fa22ac78c88a508f20ca437148ab9a1e14142da8b20914b02ac78c82e308f21b8e7ee88de82df14242808e330a3616ec0b7853e86c7194406d86771076243c3e2860f0b9e0fc4284850106c605dc2da8714858f2eb47c286fd0e3a1b8c2cf88a50a12397c41d8177058d229648886e307e2397c32880db121e183c2e7489d921a3e147e983b31d4a1c923dec65703ca260212dc25b03910c5e18b832d03c6183c6b78dd30ba6195c3de48998ba2173c0ee8796912b309c203413f806204fc07d429b96460a6a442cfdb1db109de028827685af13cc16b411d8e3a047222ec02b1f4d055617e845c819b17ec78e40b98bf602e203cc0cd00f105160a28078827f04fc03c414b829601e2061c0c300f1031e0638078818b031403c415182a201e2052c0a500f1026604c8078802f005c0aa4159802e056200ac01502a921ae1988d648647151c745412d8a9e121c27b4035825a19bc338895b006a230406d893f0cce255c3018b810ca2270c4428903064626340748ab10b06144c49288c101d221ac0ad8cd5060a24cc2f685d4910b19bc06d893f0df61b7c4af412d8cde00d446080db1072) (ReplayFast.packedGroup 6 0xccc45383e9113e182c04680890472084c36f887e88af33e444d442387022c8a1f4c3e9063632ca1f4ce6d0dba21fc1d98506873b0db4591434b811a023c23a42d5876621fa163cc330cde178416f84971fb90ad60e987e484633cc42a0422f846216aa0f5c0db06d20a244da40dd8a2e276a043c9db00cd01660a48856805b016401680dd12be021c0038cce810f016401680dd03d6021c36e890506260b7429185050156115a043c059005a07ac29188f1068e1b7448280870db208bc80981f7122e14bc44488c2845f019c20a8b5a810f016401680dd11a500b6016808711a629840f5402d810e00b44a98935124e01642ff822f0c5e25646638a010d522882117c953124e17fc04386dd120a07ac02c822f02320d2444e8958845f35dc4934125845e178a043c087024a07aa043c1eb010e254c054805903d617dc117c1ef03f21c5a043c1eb16b614642e58ccb1ede3a0464c80870d8107ae11781eb12b2252c02c82b512a618a433882d30bc2249c1f88ac8856b08bc0f583e900b2172c16380dd124e0ad42808ccb0a7a150c7408b87029226e42118150858f07ac4ac895f0ca617ec11783e914d90a5e319834b1f060104063883f00cd08be02c84e90696252c1f4800703d62eac11786f3058e249c06e8752845f01643198bda83d707ac00389410f121bdc4af41eb929607ac14b88c30dba08bc482429783d601643178bab0dba072c5ed41eb80b20fa44a585050af2245c740847908fe0a5c46181b105aa23c406a81eb00cd0b5636e8a2f120907ae1a386dd03d611ba14bc78910823e0c063839d132a019c16a82968af30fa4282894b0af2230c7c1899501fa25ec78580c70d3e09b40a78b1306d515e636e890507d2141405584e5129514a666d8aec87d30fa429086dd0af10ad615a894a87d30fa429484e9800e1b7427445799186241428e8ab3124d14ae433897680b7095c02d45078db6229a23ac6530d710c762bb8bc284c3109428941eb80561e2402c851d1296257c31789050396230c074831d111a245c23a8303074a34bc6498507081605440f5826104120c12237c62f108201145b5430782a20da2156c4cd0ae216a20cbc2ad0bed004e64c83510a79000e2c48013124e000c4a98307032e106473c419792a6065c4af430792a6257c1f881978dee250400e80db0bc1000e4ac85890026249c0cb895f12ba252c30786f90dee245c4a08ae1000617446af870d03a623c41b68385060e24d47ca84f8860f0fc4453886f12de0bcc46182f9062206c453880ab0b6215b4237810d090e38440c48065027a2342001c95f1296229c43786110ab2157c2ae830711e23ddc1c085810f7a1ddc56c876d0f1e1f5401f8405000603040d88b65160a0f7c63d813c860f15742af855907e2183c49388a712de230c2848335036202ac67181130eee1db43ea803f080a2b942d08c26832f004c2c4895912be194c4a98651124e065c669801d0bc20fc4731419792be194c4a9865113da007466940138b1225744ac894b0af2254c0cb8651060e23c400985f70a561802009c95f0cb619644a5861909aa229c43781fb11b62b7400988c30c4e1844371462781a62a94284430792ba257c1948381163617dc66941978af2254c4ae858912be1bdc4a0819711e23ddc1c082e103a6036c2fb41978af2254c4ae858912b2186421e883512be1bdc4a0801d165615e44a9895d129616244ac8619087a20d40fd895f0dee250400e8a59057e229c43780451186093c12a81b10e66082419c81970abe1574482846f027a06240c583068af325744a5858912b2186421e895f0b961bdc32986f912822964465883517a2245c1658627005a0fd41ff87e50c5a0b2c3298bd109aa1864453886f06520e046af8ad903ba157c3b987770eb21db4683809b0076112425685110af204f2316c1d3087a252c45388f10a5e230c0d88733032e157c2b68e2303861c1a313c65315c117962a384f6864715cc19145898b120ac448b875512ba25644788f7706de179449a82e301562f744a985091cbe0fc454d460197562a022f2c91706de0b8c05a8c3b122e257460d8a2b12b2229c437860f05e22eea2c0c6531add08760f1861b065a22ac10e8776828705dc0a1847f01f515062c7853e862b0a440bb8066855b07bc0fc8067028e14fa145c5810dea24fa123cb810bc50906270841708cd03ae619866f1096178402dc7cf0c99016602d894b01d60c5431382d30a82178c2f286010516016412388c304820ab2300c0eb062a189c2f285410bc2105c1698803000e1f622f2c05b01d60c5416989350c4e15042f0861107e213da2a0c671062b03ac2f2851d12a6236c2a088f1062a30c22f2c8db0a8223c42f2895f0f12256419286dd11b60b344a9860111e2078c6b189048bcb1c0c469454191b61b74482831b042603ac2a084ab19a6016457c828c8a83236c36e8905118603a418d8a9689d32eac7ac44818a0a14040688423907625aa1f4c94b124e0b1e00382b5955a2502112c32b0519065e4a589f912b1016e02d80eb8dba249c21689051722236a043c5cb124e09ac62d849a80b7148c02d80870e921d344af80eb11e22a1c66980070b1a1b645ad86dd082a102c0338ffd00f2099411281f103a1021e043862d12b2016c4a982b511e22e8c4af85230dba30d44eb81d30dda))) (q (ReplayFast.packedGroup 6 0x2f920ffccdd008e296a0fec04719ba2a520fcc0470715077e66e804703bd07ce66e804705e107c60238cdd1065025666e809483df011c66e8d228123011c04841eb808e124a0e7c04717f9072e66e8047189d069e66e8cae832f33743ae417399ba1d82092ccdd0eb1047e66e804712e9047666e80470f05036e0238cdd0efd02a666e80470ecd029666e80470ef101c666e804700e1017e023876480b3011c3bd4053808e014a021c0470eed0096023875e802f011c3b94013808e1212004c047131d001e00986db005a005c02f800700b20d32003c043002600947b780070a322d6c00486db093e1a1c14a80a50d4a18fc15d8fed1d01029600980250012010c0038b5b093e1a1c14782950db6005c02f858d0a3200b442c8b67052e324c42b8f8480bf001c28c8b5b0db20d1c02f849f034e353202fc347000e146436c80251ede163400486db01fa117403c847903da39d46b383430741005e0218013004a3dbc003851916b6163400486db00be1b6400b80fd08ba01e423c806703e20d5200bc6db0dba127c00b405f8086004c0128f6f000e2d6c2c680090db600b437e828d083a003c1358e5500b2127c033829503d63fb44f082bb165d01667b78007083a003c13580250b1a002436d80fd08ba2cdc69c864908f206f418a83430149010e00980251ede001c5ad858d00121b6c0548595083604942fb861d10960c5432486a51a723de2012c0070a322d6c01280a90b2a318420d84ed024a18741184025800e146401281190c5e21440b9834710c90096003851916b600947c1811f063a3322012c00716b63dbc69e85190086109c4328ccb0db2326434e89ba8027001c009851d00b21b6c4ed8025005a1b7425586f50a0500960128fdc80b3001c009851d13b61b6c016805901b6004c19086db005a047437887531662017a08ec6dd0db6001c00980db0c66072c1ce850281b7001c009851d13b60b4c36d802d0dba036c1de8059869a01641f440db800e004c28e850505a61b6c3c4832b051a083434e814f162606f2009c11d000e036c2fb81cf01fa25ec009847900ce065c06a81f50482051c1c6853e832f001c08e80db039e25ec009847901fa17dc0cb80670db607fc1128e110292204c55141cf823a036c2fb86db03f207f414281f30522261c1838224823b073c34484230db600b436e811c839f115c003820d0506004c29e864708b207bc0e7428388ae0a0c727800706421b6c016820d051a0ee42118ccb07123efc06886f509710a0e33688550c9229e414186d50dca1b4a106c007041a393c0a4854310ae05dc1c4445788461b6c22b86f080bf335c02f44578db600b42bb86dd1f75108e00387890a521b9c2808ccb08ba150c33b81cc86431b6c016834d0dba0e7448186db005a108c1908059872a0162211c6dd073a240c21184570db60c8401644578f1220ec22e44238dba0e7448186db005a0c8423c83e98d8a019a1cec6db0dea00b21c4c5090a0a147466541ef803220c20cbc19703f207bc1c6853b00ce1c4c07d423190960a4c324869d04622d8c3e2431d863a1a7208fc119023d0d2e261859c863b149c3a687890db606dc2e2858f19a504ce32784bb0e8d032609980c885ab1bd42cc42a592fe09b41d04009800e14643a4800882e71d34003858d0a32139c69d81731a3d037628b80dd0a0a172403380d1168509060a380fa843f0034099cb6f0dfe24fa07bc3c506ca0d9c0a0808b107626a4323408f8fbe239a046c5f90bc2258a045c26d04ca052c0a0847700cd02262b08bb68093011c64e803e804f011c0138774808f011c45180890dea16fa023c049113e04cc43b808b0112223c294808d10e603dc4228521008e37d4387850509023cf4063408d8092227c044888f011614a43a488930b7e335c65940898112012436d889e8117012444f8007111e1b6c044c6fb114d012e284841b17260be2024c049009639b2036cdf51b7901a60a280668093012445385bf00d201b418686f7114501b6449856f1ec901ae4cb8df480d31944046808f00d2225c333889b0c061ae2034c651011a023c2fe86b911361bdc33488a280930b54025804910f601a4591842306de228c44186df114e37ac44d860319ed01a6449806d178501260998877067201a402488930096022c04785af16460db4426888b115201aa036c56f00d715dc2df406990e604cc43b833900960224045811301560bd4025839c809b0ce431c404b863e21fc025804d063a224a026c04d063e21fa026c04d066a21ca026c31100920ca443d4049826621dc7cc804907d2225c5a685f90711012609988771f320a94055888b08ae13ec1f880490c62226c675868b00971b7c453404980960134034806b00da012409988770a4a0104120885f011a023c10f84671136138435c834b0ca23f7445142418c5609040fd8e0b0bd1115e09988770bf2087c301889a854b04cc43b806d00d601a4026804900961b2c42f83e9054a3b1a1f4c88b110e18542008cfc854b07dc0f6852500822b4c097806701be3f0c270840904c2117a099c3e9113e0ccc23782a502663fba152c45708dd04ce099887b073a023404483e9113e182c11c821310fe0a940e9808b05e60be419d80ab022621ca099c3e9113e182c11482dd054a04cc0e9867907d2227c305880f185a33f2237c3e9113e) (q (ReplayFast.packedGroup 6 0x23e2306c9390056254a300c18b0a2117fe326864917a612f43a045fb8a02141420a871300cd160602584ff0bcd0b260388e3e807300e428d851f0bf500e600382c90a620b2401c88c70b3600ac47d88af11f2001c4808d5515960c2c4e181ad01c610c43068335036232542ff88fd0c021c6452e836d0b0223fa300c007120217f432886690ba223fc51d83068bff185c31042c9805623e416a89030e7e336c161c6ff11e500e600389010c0223f416186990cce192455f88f50c3e10b416488af0a6200e43a28449098e3902164c60111fa0b0c3338abf11ea00ac47c851b0c210b0e30088fd058619bc2ff42c3805623e430088fd11fe0b0c47a80071202186c11482c90a3622bc31e842d0bc20fc456642c9805623e430088fd11fe17ec161c0071202186c114851f0832145c4578ba111f6166c1858d55159606b407186170bce074c4e18431002608d411b82c3059204240d385ae8c2f19bc306c6f712051806114802b11f2001c48086170c0223fc2ff860d0a3e145c457835311f6166c5f181b119a20c2c0d6836d0b5e11646f288f30e32018c328829d14d2237415387bd034d183630088ff0bfe00ac47c88f50c1a19441868611955a23ea306c00712020b3430b8a5916d223ec36488dc8c0317fc71d873d19b620822ffc2d5120517ee2cd8ecc8bef141428080d108362d022f4c41b153115562f48555004917a64948561004906163828007127a180c3c289290ac615840c286f5013e15440128bbd05961a341ef80db06aa1e946d9455188ca1e6408f409f8762027c1ed41818d5611941ec818107bd129e003893d0d121a8c350800f0c0617bc0bd86b10d66129409e44898e06334c3a286990a7502ee003893d125202ec27c832f0e120b8a19bc333059a17a419982cd02ca186c24481850aa232c46928a69004a1c2c3d383df030206cc2fb87e3012a129c151833709ad17de19982cd0c3605942a88a690e160f7c0c08489196200943d381850366005c692850f0a22129408480db054629ca0b2c38502c9154630d84890bee0edc1d886d70dbe1542244c659091117de1538333059a186c0c2868d00e2029405480db0f9a1eac3f486f9002e196c1c18ae50dea0f7c26b83bb0366084c19b45eb86660b342f4c70907b1176e0d983de866f0cdc609441d81ca07ba0b5c5a707be05ac20e45d580e21f1a2e2c5fd1b9637042e845a58b4a192a098c09b060503e60db80f90261057e04e815f027116fe0a583668a9f100c2a784f68b4b11f400745a181521fa22ccc0db1fe5058e0b1859789ae014c3f445958782288a2c6c5a507bd05760ae8944814f05c405345898be22ef45624581827a0f7a1a4c0b5017a0d222bccae90d521d6a274cdaf1dfa0aa420284e90fa10c5e5df8316896b05dc14a83f6865b0cb46cf4193896a0e341a881930261150619f8b548a77334c28e81958b660652295c84b13e914763818cd316de0f141e1800f0d42128c37b83c111f20e9466280070e5624f418f8cb7119e14ac49c853b10d2147443083030602083455e8d8701de03c410b821908620e241aa850e8a77199c312864709621b3a28ec6f70e0633141d28cd316de0f0447c83c50786003c2518007127a14ac49c8cb7119e0c7c1818301157a2dc407882170432147408f88e50f5e0e040f482e08a570c7c2fe83030602083407780f1043231a408f80a90f5e201c34b865313022af455d845d15890f3608e87b704350f261e686a1079114a66e5834c879b2f4c1e6452780f21412291cf831075148633f8e7e8a3b034c1a281fb05ed146603887c7059d141e3c7804287930f1c1e445038c46319a276c4190c42080a274c0db01da0492249c51f0a150e8e4728d751215050e0a78d2b06ce050c1d1448592ba39144a94321829e0d9c69584791546050c033428b82a2150a140c9471cc215bc015893c81eb2c940f585ee800f1b6c2428789000e1b6c01686fb127603d45d58a0b064103d607a800706421b6c01686dd050212cc14587490926239455a88cf16622d6445b44939a220a2e36d828b11a50d26092801685031b6c37d802c81eb03d436d802d000e0a0419080070db600b437d8ab31235046620089bd0b9e09fc1dc40f58db600b400380f50df6246a07ac493085a046407a86db005a1a2c0038349168a12e6788893886931b6c00386290692334a249c3210db600b400384930df60af448d44ab81b6005a249c6fb119d0a2e1458789092511ae2f58ac50ba50a2e00386db005a1b74235828b1f750fde1fb806688d7146423544938db612160038cd2808f011c295421d808e0872073ccdd008e039a23ac04719ba1b8a237ccdd008e1c6a232ccdd008e21e222ec04719ba226213bc04704ed116666e8814889b011c226445799ba011c79b444f808e33743cb4427808e1b32211c0470d8d107666e860c87d3011c33043bd99ba011c6ab43b9808e388a1d0c04708c90e7666e80470b2d0e2e66e844e871333740238c4286ab337402387f88067011c66e8032869b33742ed405599ba011c02a434799ba175218ec0471ca500a60238028860f011c44242f199ba2f02169c04717f10a5e0238e38851f33740238c3c850b011c7b8413d99ba011c09e4283808e33744e9409799ba011c04b4241808e1af2118c04719ba277a112c04719ba2fd2106ccdd008e) (ReplayFast.packedGroup 6 0x432094c929025224e438e831719a619bc51a89f306da37d403688e482531bd449f86fd1216001c49e801b123618546f589e9127503761668b0b03c62b0c2dc40a780c6146c068850b0902107a036c2e1083610d200dc9290002029c00d81291275006e47c8185128201b400d890b00b6222405788e480371a240ef83c50786006c26e81df078a1cac0e280dd127e19f4002893883bf145c511899904ca0b62036c007127a180c2f789a70be21094467821918d210cc003893d063e145c4a082251216167c18e83b106aa263445b804103c201b449f800503dd0616003893d11f20c7c30184b30d1634342f7850d0605029e494818504c60fa428b827503be0c3416c89410e321bf448589f31bea0e541368d69082a25fc2ff84bd0a16074453586a50fee081c0538e3483bf0194030861d127e37947ee839303bd09d61ad8677052a0a2449f86f504e90d6e49c893b06b60fa630e893e86b7194428b867510760d6c16cc2d90bf50d6e1ad850b07e22b821adc61302ee035437481de84eb250437c8d1b1215098e66a8928830b0004494812982520fa2065c2d90a4d00060008489127e032c4a080010dfa09d2065c0cb0ada1cea065c6df11f2001c49e831f00021d142c98263030a139c06588cf04262be41ad43f79b9a0fa6244893e86b716cc48540018002250436f835a878f32fc21685ef0a2a1a341f4435b91f20d6c49f80011282061437c890b0e5214ea1adc007127a00044a0856d0e7e08ac03d850f138a10c41128cdb121507166de830d0a2e12d42824001927615b43458d0d11f20bf4003893d0ada24ec34586051236180c37a871d04c6167c1ad89290bde144418b843301be17c434a83410152082415c87e9061e07140008c6f079a13e427d8d25091a135a0e2c43308620bf401481eb002607144678a83067223921adc93f04c6061428b850108160d6c5d6410d821a23921adca231c1a17ea1a5c481018d029e15780a706d509d66f5890a84c715b41d282750e6a098a13ac275074a001c49e834b0e5e0f1c47c835b1236139c0658cb7119d0d6e2b6843d0e750d2e13a8083033e167213ac3a50b262bfc13a893b1bd6334a13ac56d04e90ae6003893d01120ccc1948335127e233c47288b705270e4438f42758d4e098e1218940830b06143398940845720346f881df91ca016c4854185975a331466d872d19a61d2c5e9834a82fb3f84149408b8576067c261800e80d309ac132808b001e11cc23d806882cb017c3d5413b80ca0fdc70385008223273c293410d800e24f419a80ae81cb1bd44a04089800e24f4381831f110223e2013c0ef03d50016003893d063e183c3298027000a085c6d785d1164a17cc0ed8301076211943e980b11b42061412c808909e610fc20240b1870a0f4401284870d7102263298007127a183c57288cf0d7217444b0808911ca074c37a89410dbe23e418f830506020f440c2852f16e102be7cc88b68113194c0ee8980804f001c49e860f0ca617443d88daf1dfa0c7c0588ae50d720b2c05782591b42357c01383d111ca079c04483030f5a22dc07280da815f183c32985d11dfa0c7c0868709013e154405782b8821b194c6d08d5f070a0ee2058c007127a183c32985d10f6236bc77e831f090e02c46d08d4f1abe0e141dc802513460ec408f40b18ca6001c49e860f1b5e121c2e88efd063e1c2404f85510f5e1fac0578589030a1ab427983df02ca169c2b240af8c1e194c3d8831f0f7a2b640b481fc811302247cc8928804f001c49e86030ba2074c1c088e506ea242c1c183850dea250449b8007127a1c0c1b686031dfa1ec4013892907da2b5c201808907f613e401288b7015e1dac08f833503be0442013c2f305f20c4405580d3116e06c4089810d004e05ec0728c8f13c623e2013c1a7004e09642d840ad859a0b14003893d0c06074c09d809b016202b455888b702fa246a0f7cc65127105f616688cf00820afc003893d0c0617c42f782090866098c125862b067e24e447c809f03de04f42268fe70d6104ee63485f10bde07140f5819718c6209a04ec2fd0d1617c411181c50799016e1ab805b102e25041d3861080b7001c49e8a2b03a61be449f832906de0b8c1158dc307b60f645ec88cf058a09d449c8c330cde2ffc2fc862b1236027402d835a813b05840be809d02761e843ce80a508ca272a13ac1a302c20dbc003893d03ba183c1ff827506b605f404e813b0f3e1e843cd817300be11341fc85ce87ff001c49e860f01560ca43e087bf0f76016422685cf08060fe41ff892902e6246c04d80ad14a222dc47c851f0a8108ae49d8357045518a635b86b304fe122c0124519800202c40f481a70c1e1134358422b92160dbc003893d06521a9c11583170dbe18a447c8937074e027c6e38cb70aea370c28c83d88c53242c37c8fd3127d08ae485822b0dfa185a115c007127a0dbc16e88f9074e0c7c5158af907b2074c104822b057e233c3c6873a8c4f001c2fe893c891312245b7427d8ac213dc2478d5e8113040c16e827d000e24f43078629011218b447c8627070a00943b5803d14ea022413e805f0f220ee400080bf0e1213e2316c36d03a63772314c653000e1d6c49e4627800e0c7c49e461f8e06220230ec6f50c2f1b7c4a042f7800e24f418f84f303f60bdc17980ab06da061427c46118dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x197432a893f12762e4c52f421f835202741ed421d81a63a6a103c001126e02ac0698a53116d07c6154840483df106c0b2c71906da390a072c51f05b1025e346809681771a2c1218511074a037c516830e815f02ac06984e5116d02b600386e0812b19bc0fa8fdd08362ffa011c3291831006e0e98a4b1301000604a88e5004624fc00d89390002120c5c98a3480370004003893d003603940564001812a2394011893f000e24f405d800106660cd446788b70cea2e4c38f400181761944003893d003602b4353816500f624e4011809511ca00042cf8d8703de233c05785d103a637041208a4509f107be003893d003602b4353816500f602ec32887a90002361c49c859f15ca17443ad8dc10b2d02be000809511ca0ce41a280af11f102ee011893f012a239418680ba83c3300c2f34165812a2394011893f101a19bc05d412986da28d205dc9f3062d0256011893f0002001c49e801b015a0ca402d890b1b0e04a404a8939017637c4341873f0e3225041b6869107b60f6409e8587025f05fc28840958252025447c8007127a0ca400d8001015a361c02d802309e6167c3de8017048213dc27c8a25080202ac431891b043a1e1c29288cf0d220cfc2a08041025e068c06f83dd0a22161c09e4129800e24f400d80ad090602ec49c80e58caa100c6d740bb80b6242c0118803127d0256003893d0652006c00080ad1b0e008c49f805b1216167c6028b5901de370c04a84830176345c3d3880301c902ee003893d015a016c4858023127e02542418df500360ca40008dc3180a03bc6318d870ee202ec4a08691023e28d4072c6a7000e24f449c807b0caa117205dc01b000e24f40568329012a000460280ef1b0e008c49f86a70e7e08ac49c807b0caa08c204ac01b000e24f405683290002370c60280ef16b2318c6c38023127e1a9c2cf80250f4e06cc1ee8771027a1a443ee89410e7e08ac03d80f48047000400d80ad09e6167c0448d87157a187c47c802311ca301413e80bb1c5e059468b40238046001c49e801b015a022430f88f90002025446782cd0bd62f9c27c836d01560be4058c1d31ac5025600d80ad0112187c47c80951272000417b8345015f26b445b4023800e24f430180ac800302b4000893f004624e404ac61f000a23e2011c0ad000e24f43018007015a008c04e86a700021d3c04a83af0c2102760c38600812b0274000893f015a008c35380070e9e1be438e801b012a13cc2cf87050ac21ea408f80db06aa0b243d2898d0ac604f42aa83830bb502760568001127e006c27b809d0ca21c342a8838301610276000893f015a008c35380070e9e24f400d809509ee0fc404e88e50bce074c0fd88cf059a08d41098610813b357c5ba8a6e800302bc47280230e7e250440b87030036001c49e80ad012a167c072836d0e1e0e4c6fa83950906000449c809d0f7a07bc075c2410065000605681290b96120c4728007127a02b435380010d1631a40f08229059a333469283df098e068c2e181f1087a18f407541f18036246c29288b71466362c17841e1815a233c4f4891b082e18ac2f04129800e24f42fc861906b2246a072c7190ca228d404ec0af11ca008c39f8941076e0ed42598007127a02b4353893900f60272057c0230e7e250440b83b7076a0e4438c86510036001c49e80ad0b3e180c34587a90d62036c1a38d890fc2056c26b89cd09710256044893f0e7e250415c88168047001c49e8023063e23e415c88170c2d008e04a893f000e24f405683a50d4e00042cf802312821ce4115830d0d1201ec32886df0d661ea447c82c50be217bc1d881e0804703940948095127e006c003893d015a1a9c2cf84b3076a0edc40b8df1072237d449c807b11ca120c04e81ef015e008c019c03309f107be3a880bd0b9a0b9204ec0ad0ba2078c04e412986da039604a8715127d025600d8007127a02b41d284f3000204a41b6838507060dd41c083d11216239404a83370e0a15842aa88cf0fc607bc344873901c907be003893d015a1a9c000859f0d6a1acc263807b0c3217040fd891b09ae14947b98b7105410256381801b000e02b41d286a709ee13e41f880ab163e0d9c1b28069012a14ec3448641011a1aca04ac3f1015a194432986591272009402187d50bc2179c32385f91e4e074c34488cf046a1adc11d82a3012a110c44a41298e06006c00380ad0d4e167c09484f716de1c341f88cd30dea14ec32886df0d1220b404688f90bde05ec1d785f1138a07861aa83a0825302b400d87030e0a158c2b08b6f19a6129c29d410d983235ac057802309f207c401985d106fa0b4a011c4f500460902057c4f70ba6079412040ad927602b41fb88e4815b24ec02d890b03c237ac49f401b840e24fc0f08007127a006c48d80af11ca081c49f83811252043430c81ef11f2027c56c84fd0252167c1e38dc706aa132c34680ad0d6d081e05788e51252043409489411b7a1cfc1b6805b12162b9c72141ef925204340948616830b106c6ac40af925204340948941015e24e4364893f030a0786244893a830b24a40868129128224fc0028610815f24a408681291282203449f821f091224ec0c28b81071e035405782f8830b24a40c280af0bce0be420d841301aa05f2057c01b123624a40e981fb119e1fb405741859ab2106c2f382ef0a110436003893d0652) (ReplayFast.packedGroup 6 0x16b2057c007127a000449b803d11ca0ca4002804b12721c7402d878710161ef477e81e9023e06a405780b1992a16ac00b816906fe0b8a057c03d11ca06240c586df180a23e204bc1e31ade0cb41708167089901ee2d4884304b2005a025c71d007a239402d890b000a24fc6f78787101624ec002893f0cde000449b804b119e025c03d84d51236188431589b31251025e002893f0cde00f44728007127a000449b805b12160ca438c836d1bea0b84171848303a605a461980170c5609fc1658ef3123501ee003893d0c06000449b807b0b5216c416281a9023e11946ae407b800e24f43018001126e1ae404b86b68097001449f803d11ca001c49e8001126e016c4858329069e0b3438c836d1bea0f7c24181af002d00f6002893f000e24f403d803d119e0ccc057893b059a012c30d88f901c202c43fa40e1807a233c02588f9108e242a057c0af000a38ec49f404b8dbe02ba01ec0af0dbe02bc003893d000224dc01e8929000a24fc16e88f9063e061407084f709f6155c2ad813100960db40e583db07b229740d8893b017e0b2c283404b800e24f447c818501c2001449f87190ca219bc334804b127106160578005127e0b741d283a7075e0ec41d1890b0722242c38e8005127e03dc135880b1122128c08f40e1800e24f401e8929000224dc47c831f015e01ec002893f0606037c070836d1726027c1ed83d90906068c0d881af174622dc39e8345165a04ac49d891b006e0b2c09e840109aa18642248297070d038601e8929015e001449f88f9030a242c51a893917461cf449d8007127a000449b831f06060c0403d82f91d36074c45b88ab036203841ed8373042e0ef20c2c007127a00f44948001126e0c7c03d8005127e0b741ab87f51d3607ec45b893903622ee41ed83dd04f2360c0fc40af800e000400280af127d01ee0038001000a24fc03d80af862e2e8c3aa80898cd227ca03dc0ab000e24f40008937007a24a4002893f00f6155c2ad86df11f20c7c27d83f1015e24e420081850ca2072c38a873d127626040e9808905e608a41a288b70362044c51d8048839719d45c94185807a24a40558007127a000449b86df11f213ec002893f07e202bc49c840112360c7c4f9871912160db417682b715f20e9c044820907b60f640d882bf15be22da057c66f0f850226003893d000224dc36f88f9063e02ac002893f119e02240c2871505e602bc39e81d3019e24ec45b8cd10c3621ac0d88b3a830b001449f836d0722242c42e8262815f00146f2893e8113001c36f8005127e0bb4121835280f708cc01ec005127e001c49e803d01a6035445b8335040e2dc410786df062d00f60008937000e24f4002893f0a120fc4005803d13e63f7418b84151c76246c49d807b158d00f649c8007127a194401e804b80f6173a01ec0050cd224fa005c5090096106c2ef8fdc800b001c49e80010e062dbc669800b11ca1b7c00283ed0e0a00f428483f11b5e24e40c28288807b0004381800507da24dc66986df11f2002c05788e4800b002c4728007127a001401e860b0bfa08bc467403d800a1a9c3818cd30dbe23e40008937000e24f404484211b8e002c47286f5138a036c03887ad0fa2201434b85b7164a17bc2f88c691402233c4ff89391a9e072c0f3846b0ba208ac2024005848e1c0c66986df11f2000449b8007127a02242108dc70a3a002c472893b0eae180c0028739138a24e42b680db14e22a0439d850f07421da445b803d0cd629cc46742478e06334c36f88f9000224dc003893d0112108400588e50d121a642db893b119e180c0028bbd10e22c946348a0112720e7448d81fb0c56056c123427d804a36da117c9ff1271072e06d87e1023e000449b89ab1a9e2ee411781af0049002e00580010e06072c1f6838101120b8c05589c5000e24f430485fd1236015c49c41e98c061a34568400b8e0602241c08cd303d209f400583df1c5e0a7c06d809f0c21002e0008937039615742af81e90016010c3c7827d0ab20e0404482e30e06334c0d481b101b6030426d809b060a1842005c0010e06072c1f6838101120b8c055800b1272015c39d427d800224dc0e5855d0abe15641c0808905c60b843c58017147606c463780c083d3000449b81cb0aba157c044838105c21c0c66985a30dbe0f7c7178a3b11f22ce41d884aa8397001c49e8089000224dc1c082e10e06334c37a8d5f04fe07a40e5891b04fa1b7c47c809f0c12371c038880514021a5c32c847484fb000449b84c90aea16a20f4c3810112001c49e8001126e0b846af827f0e06334c37c86f50d121a64416893b02f6194c3018659189617bc2f886ef05b6036c05287ad002e1f2c0f4876f04260eea0e5c3810112000449b82e11abe09fc32882e30e06334c5b782b904fa0e941e083c51c5e1dbc1ec8b6511f222440d48b3918b204c425186ef03960bde06d8bd684fb2dbc0038001126e02246af8651149e0b74324864700d20e04170827f03a61c0c6698e9d0dbe34bc47c815b1b8e0af42b685750e72036c3ab801704fa1974494850312710af62d4850f094a11ba15ccd7916dd0aa62fe832900ba07744b08db9197a174c24782d285472e4c342845485430cec5c9868508710a2647c800705ea0be40fd88cf06a60af448d851f142109d630d823a84c738ec49d4243819e3792115c6510906)) (q (ReplayFast.packedGroup 6 0xf14007847308f605f436f801500d2179c087c007074a000437b895b12060c7c65b88d903f60c0c77280df0187030c07d40fd800e00ac00086f712b6334c06486df12060c7c0398649002a191c03485e706ce074c1b684fd11de35640fd82ef08ee236463e80fa80e700ac00086f7006a00ac66986df000e043c0a1800f02f600ac00086f70ca201cc48180fd12b629246cd886912a200540648105063e089c4c08efd133209942e787b100ce0fc405480db0116120c3f487ad01d20c145588167158a07f460c837f1c8624ca0b3c04f059609dc35c85ed1596135a0a1c02b00021bdc3288073120603f42d980c8821f001c32880730056000437b895b10d225444c080070056000437b84a301061944039890301fa256c5248d9b10d2254400a80c9020a0c7c6bf8227011603a44cc82650c86019c24e810f026735540e0410f810600ac669859304c21312074c00703a625444ad80f101d2230417f8afd195a009c0ff81dd11b223bc0208345049503f6003802b00021bdc4ad8a4910d2254400a80c919a60e941e183c5001e128c045c00712b632dc46c831f0606037c4c08dc11afe173c01889ad041a03c404588c107c20fec1fc80db124a24cc0fe87ad018e2b14133837f1935022e6d783f5063901ce0158cd30dbe00ac00086f71206254403980070056000437b895b0d4e33141d783b101162bf472284ad018b1a5c0548806811700ac0648cd3074a022c0e0800105fe3552039c0070056000437b895b0bfa240c4ca815b0ca20324669831f0062086410b85d10b9e0c0c6e0807307860f1400784a301e203bc0b3407380560324669808b00021bdc41c8c2700e5022e3a2819480e727140044031863e0c0200ac0070056000437b895b0192334c2ca89b9149e288c4818499074a0c7c00a86e906da356447784fd03a6283c6f440158056000437b80c919a616544818a231372006413687470266293c01a84b10056334c064801502da000437b83a50ca225446cd8031000e128c01580010dee256c41c8daf184e0832018c7450b8d00ae0158f790062053c062815104da01cc3278999149e278423e8a6b079d01ce003802b1ef200c40a7869d10d2043c29980c502a21bd4039808b000603f47b7800f056a2e5a039c14f029201ca087c03100563de40628151029e0524087807380e6050a087c03100563de40a7869d01fa03140a881490a66022c52481430ca218fc29e84c3021e0d0a0a1cf3d12f6019c00786eb172d03f60038eb2818b11fc29e80070056031401685331ef200c40e3808b0bfa11fc0a480fd132a000c68e826b0c9e1a24328847f0396019c2f7849f19550316003853300563de401881c7011611fc0a486f512b603f4328899510d229242e783f1030a0fba045c9510dea1832018c1e700563de442b808b00563de40f4802b1ef2022c01886f5005a0db447880c503de0b541298206818b00ac7bc808b006206ec3838c83018a118c007819f033a050a062cc830e0e00ac37a88f105aa0314033817701f6037c0ce800f04d60dac1d28c04818b099414a86488063001c045802b1ef2256c0de833506520c7c46088ef120607bc01880c4837b00ac0458f79037a07a66ac838f08f20a9414541bd811600ac7bc81e908c607bc01880fb02ee06f4504835d077e1692018c02b1ef2022c0f784630062320c00741ef93722a8c23e8a6a83d323bc1b6808b00563de412e890303d207bc58d820780563de45518e9113b214fa0f7c0fb01be0c0a0f4c177037a28241ae8648811700ac7bc81e90c8a0dac045853e83d315140158f7910220a2a0f3c47f0a85072e2e783f108a5071e0a7814908fe01cc6f68f5100ce11c40074185884a2b3a0c0c329038d05a605580d110ea0b8a025c02b0095059e227811e82cb130c25b85c281232b0448f405b9ab20a7201ec28d122500b6016895c800b0d2c28240018096001449f80070002024449c866f1cbe001c49e803d11ca016c48580911272001449f866f065205941b68df505c219ec0f781d318662ffc7538b7f1be105960488939000a28d449f40918002001c01e88e5000a24fc025805b12160ac4003893d007a2394002893f01c2016c48586690122120c6fb40e1865235f2048c6a70122246c0008937000e24f401e88e5065200140258941015e0b4c00b80591ade1f1c070816502ce0edc1e98b0501b5059e0008937000e24f401e88e50652012c4a080af002e1a9c0b2816704fa0d8c06d41678096250400089370af61a4c3924165809625040008bab0d29038646786310d4e00f44728007127a0ca4000893705c22ea40e981b1116e010407083d9057e0b3c12a8b39067e23e2070c001126e06a40258941076a189c11180da815f0dfc3b782e30e4632f2048c04b000a24fc01e88e5000e24f4000893700b6242c19480911252336c3aa8669015e0fc40b240af809600040038005127e24f449b803d11ca250402d890b19b61d5435386150652174c2e781e5015e0964267833c815f0b4c331876f035e1ffc1db83b518da01c2048c61519422ee43ad84011ba626ac13f8a3303c6073c169876b09aa112a025c005127e00f4472805b1216012c6f7893a8097012c49c8007127a183c38e8005007a23941948001126e016c3c3880b015e11341bf876f035e0b8c62583df030205a435785ef0122) (q (ReplayFast.packedGroup 6 0x239a045caad11c101ce1f885d2806b1cc4004402b8c62054a00ac0071c12066c48040098056334c36f800700e600ac00086f719a60054064882d078a00244a880350d12256c481809901160d9c1b2814104ca019c20885e703f616dc46c408b813200ac00086f700e6334c00a80c9105a00244a880350d4223bc04583f11052104c2088eef10c2019c5198141118206d427d80ab02f1022e01580010dee240c0048951006a179c01580010dee23bc039801919a60054064882d078a14ac0e980070056000437b895b0632334c00a882d0012254401a869910d2180c0bd868905ca17bc0458f89016a18844994099800e00ac00086f712060db466980150d4601cc00c8227001225444ad86990d12026447780a9104a16dc27e88d903a618ac21b40a9800e00ac00086f719a600544ad869910d2180c3448e768133001c039802b00021bdc064801519a600244a8895b0d3221a430186891ab2104423b8cab0bdd022e2f885ef164a08640f54073800e00ac0648cd3002a20b41e280731546026400086f712b61a64434860302f61a2436f890301ca022c06f85ef164a34240f5408b8056032400086f719a6005441683c500e60d9c36f890301ca0db4551800912a200d407d80ab05c623bc03c82ef03c22182039c02b0192000437b8cd3002a20b41e2800912a200d4350814b163e35a41b688290dbe179c48181d303ea039407f40098056000437b8cd3002a032441683c5001219041b2836b06da1b7c48180e500e6043c0a54073805603246698015105a0f14004864106ca1a642e58d9b052a019c31f808b00e50026004802b0192334c00a882d078a2c7c2df808b06ca099432280c28013022c00480a9000e00ac66980150d3220b40c7819d01be172c31a8015005600040648cd30e4e116c09940a9800e022c00480fd0056334c00a86990b9618d421e80010dee256c4348603105a05ec34480c91c8a17bc10b8219004e10cc07a80db015223bc6ac84831aaa0282054c0070f5a03a40158cd3002a1a6443480010dee256c07e86891c8a08641b685cb0c6e08a431a882d02f603244c980e105c6045c28c81c08143086410b8069004e10cc21880a901b61f5c3f487ad09ae1ac413d844d08d604dc20280b30141045e0558d07016a230449981b704cd022e003802b19a6005400086f712b61a644348603151d00260158cd30192005441683c50012022c58f85be8117001c01580010dee334c4ad808b0dbe097a045c36d001200ac0648cd3002a20b407e808b02960d84087c0070056005400086f70d12256c2db8e4511b208240e881d303da03fe17088ee811700ac0648cd3002a20b41e28aa30132001c01580010dee334c00a895b0d3221a4301882d02f61a24034c0b901e9002601580c900d2193477780c306c203f400480070056000437b895b19a600543448699019201a42db88d90d46006417e82270b9620940458d59109e10dc126824f022e3c6a045c0070056000437b801512b61a2472282170b6e06ec16e83ef000e120c01580010dee334c00a895b0d3221a430183f1081e102443089250ea20462004c3e10056334c0648015105a0f1400481a102ea022a004c0070056000437b801512b61a242b6850f1c8a10cc004851081fb00ac00086f709de334a074c02b00021bdc66984ef01cb001c18f895a818700ac6698015019220b41e283670282022e03380738056000437b80731f1210241f74073800e00ac00086f719a600544ad869910d2180c53240698056334c00a80c9105a0f143228365000e11dc00a80190b9600ac00086f719a6256c34c88690c0620b40bd86a30d1203241b68d59104a23bc6c783291c8a082417086ef0bde312c58381e31f1210cc21b82fd07990056003802b19a603240458073002a192413585930c8e12ec1a883c502f6000437b895b038211dc034856d01ca254456585110dbe3edc5a7890311de0db418f82e103ba371c013401580e6191c0158cd30192022c034899f0b2615b400a84bb10520e3400086f719a61b7c48180fb0156000437b80c903820b5c782898d12662c644604069805601cc00a80c90c9201a4323408b800e00ac00086f719a61b7c481895b063e001c01580010dee03944a88cd301861ce406480730c920054323806906ce0db44ad85fd0dbe240c662809f1b8e022c0e088390eae2b2c4e286a7074202a44248e44811700ac00086f719a6030c07289510e72032436f89031b8e01cc32480150c8e01a41b3836d013e022c135822704ae1d14434881b01d22ac41828925042e077c430854f0a22144c29a81eb086217b427c80b304ee0e72074c00712b625442fe80ef01d20bfc57e81c903d5022e00380010dee256c2fe8cd306020c0c10b821901e203bc01380f5159634643a288690d1a0a6c04540c3800e01cc324802b01920054323806904d6000437b8cd30dbe240c4ad83a5078a003c23d8473063e05f418189ad01be030c46040e58056000437b8cd301921b7c0398649002a191c034826501fa0fc441483eb092e02040be810f06ce05dc07d80df01fe2ac449280e510c213dc29a8510821f001c01580730c8e03f424b80c907d605f441484a307e2000437b895b19a61b7c4818649002a01a423483a5021e178c65b88d90c5608347c483e681fb00ac0398647019219241358cd301fa) (ReplayFast.packedGroup 6 0x19bc005809507222e4c15b85810221011611986df008a01e2040c69d1b3901160fb804500c60e444f987150d0204ca03cc07901020cd445886fd1185030e37f88b0810307dc022806304660c4442d80d30102213406181ed0a12125c2078fc301f60634095823d061e1b7c71582b302ae0d440f440c380f208cc04080c31c7608e419986fd119108e619988da8443105424940c384660114039c6df00cb04cc5d140459f3201e4022833500e501160fb806300ca0c44119807905d6021c11c8fd3008a1a0c2c08e18808b0114061811304a20884412407380f23f4c45e81f700c6019417580871166186411c839103a60adc0fd850900e622ea11cc27303ef01e411983111726213417a82f301aa019c0fb82ea82270114061825480f308cc03c811301ca0cc40a086cb03f6396c06a8b99172501e611980790472050419880e501a6213428f83cb172508e603c8233062208e436f802d0486035404380670df6093409981c90a41093638a89970722038a121c2f50a1210545c9407984661b7c03c4239872e10aa03cc02d0df60c4411c80d501a603941988141048601e40718de503922e4a03cc0d50722404c4f9871500f2019c24c840f1c6607a2121c0d301fa05b466580e30002404c0e689f284730c4417a85050a122e4c665849f000207a438881990b6a20243234233847200541888233007a090c016824b8dfe012a11cc0151f3208e478b831f1d99090e00a83110466090c18880150466091e37e803c84870c7c37e88f28473065418f859a84670e446a5410b8156042c70b88c2835706ac09e422f8456324c00081e7092e38ca115c5050a1216d424b81e8818304c406042278ae6047a107c56f074108366f28a35202107fe2b5805f80be1fba0f8c5d1125901e6702807882a305240f88aeb02a107c60e5864683b72ab409b40f19ea2003c0f181e8808f03c407780468353077c0f081e8833b07240f4418782920002093cdf702dd04660a881e6822b171c2e08e1f024e0452089c5e9054103661c88d7513aa036417a82f906723ef2071c1e91e06000204cc0e9000e0b8a049c51f13b5023e02b83da81030e444264057835e06a4255402f8862143a010c5490041004e01788e700962ab4040808f009600bc473801311d203a42fe8e450bde15bc1d08056811f012c01788e70ade012c01788e7006a23ac00988e901d206745658431011601ec0bf818713f501ee347868d0bfa119406d87d303e236bc32b86a900f5022e56584310d1e2f7c4548323183e31bc35481a708ca065c0ed89808103012c0178d5511cd00be025802f0dfe237a017c0850011004e01a8009002600bc47340578dbe237201bc5e10bce18ac42540218a9a04f2009c04b011603a42cf801d11d602040258021006e004c02b88c5059a023c11c82751596355410885ed1a4a29a413f82bd069a15340c381a680af012c0ff80410c5622b40d8859f011e2b2c67085ae8027008401b80e90b3e00740098041115a06c408980ab00ae0462010c04b03fe0264009862b0b3e023c5658021084a238c230851f098e28c44564013810203a4475859f003a10f42e5804b118a0b340478acb1aaa270c218820d0a3e22b40d88cd110a60c2c53881ad01c616bc64a84590026152c04981f8841b167c04788e30232151c5ef88a909ee307c0968103040f31bc3c940998096020447581ff040e23142cf808f1596109422f84c7092a2b942d488a90ca2026427688e2840f012c3158c650042238a0ffc3f108321794471411b8236045c18d814083fb1acc24586b683eb077c0f441ef8a4a010422f8d0509c2137431d8df5055d071e2bb81c6809f013c13b41eb8a6616720acc53302b1055e29981568003150c00041e98a7a00020f3c53f000105460a88000828f051c0004149829200020a7c14f0001078e2c7800083c3162c00041df88fa00020e5c47f0001072623c8000838f1a2c14740a3802a028a013c0f1004d06f615d83c880eb01d408741bb971e02ca043c517010d06de312846c836b17f42e8419f86760a8a0c9c5fd0059053636880f481773ddc016408192da03a2015cbb10281007e5d18008803b0ca45d9800706220cd4456808f005602044708041033a3ddc00f88eb12da144405d86fd01be007446f8a1f061d02060478a268057082401588e10c12279a015c209066a22b400f896d033a3ddc62b85f0803f001c5d98631029a01041888009036a00ac07c84e716ba1d2c63f84c1003d00ae1888007176600240da86df1eee010431888e70fbe064c3f8819f0cd206dc47181bb0056119c040869b08160ddc5278fc28377138c6fb41b789e61bec2878001084a159c3e441b5800e06d436f88f0836b14940478007176618c40a68fc50df6000428880df0cd23c0400783bf029e0c842a1419f8cd219ec6fb419d8dbe001e0038a9c81af001c06b419b800e12120cac00705010076003801c8007001c0014047800e011a046c0070119063e0038268830b001c7b0417d800e0d7a0b6c0071de9059e0038e9482a7001c755414b800e37f20a1c00706a5050600388d6826f001c4a34133800e1d5208cc0070a59045e0038900821f001c4aa40ff800e248a07ec0070a6103d6003893081d3001c47640e5800e22fa064c0070c79030e00386348167001c4a740a9800e258a04cc8ef0a96)))) (q (q (ReplayFast.packedGroup 6 0xe4c6fa83950836386404085088033011451a40058032146c0058e170a020344002883b1bca0e6c1438102800b001400cc073031e002c04c802100c20db4580805b0a12343c1f080190d121bec47880bb12b2249c4a988c3122e0b840708d8b03ba0de40b98125089a04d402140198032332c24d897310aa01dc5d3826f0e1e020c03f84eb03d6045202dc00b00e6018458081770e86107c02d406180e600840c787151bca1c64031815b00c2194406580ab0a12141468785bd003205e40ac807f02f609bc24d86890df62564493807d0d621acc268813c819701cc00580c182de23c405d87f280b701cc00580c111e202ec02d8916818301cc37d802080b70dbc72140218016016c04a839b10760a1c38881030a1238cc010409582ee05c42848ccb0001016e38a80951996083402d409581c622940f440738016026404a80731926118c040850119963a645a1800f02ca191a040ccdb0b7a16ec2da80c080e7002c04c82fd06ae01cc04a871906da37d42418081072a14244b580ca8103063c05d8959118601f41858c4b05920202065cccb1ad2032c07d80df173d032e6658b8881831c641ca8df5192613fc67d8463183a11cc00783bf0341025604c800b00e6194441b80c1192614241f886fb01290306328818f0efa118c3748367020a0814065870106120cbc08986fb124e03744a9407399b601140398de481031c0404080ca81333f4c04c81c501320c346de804b018220dc069c6ff0079030604c830d0ca21cfc00580131b7a20ec33788370cea05dc0ba85910a3609245268dae814f1bfc006409981a6146c05380990e96139c2e481b90d02207204cc0c1001603a405380d30a36385c04980ab007a0dbc04c40c181a6002c00380c111e205a470b40938126148c6fb40c181a6029c70b809301a220ec09340a79fa6002c06080d3005a001c05380e9007a0dbc5998e16814f146c0888cdb0a3612040538de5107637d437d81448207332c32640c181a6146c0058007018228d41b6810318be23c2081c0d30a360304088816e8183034c081800b000e167c279813b11e224140b684df122e30141b78a2f05c6058468b8d6d018105b628d80a71bca0db462f413b81a605bc002c0a71bca37d428d800504da04ea0a2c1c9045635a406341118a0217dc20d85d91bed034e088851701a61d2c27386bf1a3d034e0698117005a2b5407240d38222145c00580d3028a3ad2069c6fb01a5051628281439926050c0bb83930fee0b620a1cde50dd2018416c40d38222145c0058505192600040f381df03c6003c06980451a0104467e9811102fa002c074811716b2039206ec0dd11b5044608886fb1bcd04d626886b08223002c0888135146904460058111026b011406941118e2a379403980d382de3ad2039c1870292332c02dce3303cd01166fa822f132e2e5460b80008043324c0f3400b808a1b7c02d8b93001600840a180451c76063c7cc839100e60aac02580e7074e2ab447a407380b60db40398b93001600840a180451c763e641c88675009634645658e6517ce012c2b780d302da332c16f842f103d039e025856f122223cc1e389068187252c1d6890c808b016c5c9804507222e8c09981350cea07240f480798002066434e8646808b3e64010c0210dbe044403c805b1726039c21e848307220db402281ab01862e8c37d8133122e252c35383a9184215bc0d88b050b3216ba088c05b1726039c20a8391028a1422073c07900b62e4c1c8836d008a03f408881c3034a06ac06186fb122e249c4a583a90ade2b2c6aa8cbf0852039a0d5c0c30df638b41ed41a5828a141203cc05b072201e409ac6fb02571bfc48b40d592b20eb4488407980f2016a040c3d901020f6a065c6fb118502060d281aa80fb1bec49384290afe143a010c05b07220db40228081009638ec065812b0556290406a81b107be01f42cd8a7106162c14010412b8a6e0f6c0d880c280fb0e9c03e40d59d6e2442065c6c90103035402d839109be0db403980810df6032c4a5408181aa2e8c099805b17260e4426f836d00e601140e481e90002066409a808104ae3afc06586fd13e20f6a06ac05b00f20e4437d8eb480f32e4c1c881c901c601e2065c823118501e6284822b1a8d016e03c8f1700b501f66d488b080b701f436f807d1b7a379406a87190cd2194451a8079008a016c09580cb0a1200e41f882f903a602a42eb88bb097e26b20c6caad124d02b64a58dad123901e603e8dbd02da28d438c865100e601f46de804b07e201e46d78087955a247a03eca350e3219a46f280d500c62e8c09980ad05f20bd419c808700f902566d7895280f336bc4a1407380f201cc1c880948287034c11040958dbe054a039c079147a01cc38c8de5146a19dc33a80d505f20bd419c8201010f00646874079812a3e6404a80790a2e032c09583970732021a095cde501aa0be417a81ed028501e65d180950e7e00b403c812b01aa37941c88b930df605160e480e282571cfc01686fb0a0a14242da8ccb03d1025604a8ba300f204cc09580d3026e05145c9822101fe055e556804a828b3c5c38c8de500c2034c10e8b9b0402006441885088257045c07281951319016e1c889f301ee379433b867500b606fc06a814302f220640f68145039a142420580fc812b38ec334802d13e6091a03cca350017) (q (ReplayFast.packedGroup 6 0x167c0028703125e253403a88eb06521bec054810c80eb1bec022c39113e6379433b814900ea34045a781e1001d00ee04e8d8680431f84049400d801a00b401086fb0072091a010c00d0041008e1a4824109f1003603e8005001a24d44ac89270c32167c5138ab1085a06246728023008a0dec3a88445088e026c08384cb146a04f41b680950ed21e9401d81b306660f7a04ac79501b60ebc079404580460e94002800d126a249c4ac807d1562037c33783f107e62ffc2f080c9048a08fc18784df120a108c01c4023801a00144ac89270c3201f433780231d4e31c43234023801a001449a8959124e186403e842d19ca2ac451381890cde2ffc2f081d3019207ec47880bb004628ac51a891706da00e402283d880fb00340028953126a2564493805f939210b42bc404580fa04f200cc2a7126a1d4404e80db089a36ba006c019001a0eb4002807718ba241c2fc80448033003400c818f07660ed41d683b7074a1a2c04a80b1121e017c48340b1800a167c058891f11ea271406388e10652034660c80cb9ad602b2063c39101b21a146f240b18376017e200805e80ff036c09e844d0d65017e6df875101b611341a3400d80be1bf437d80390019017e03f81bb003201fc04a818f0b3e1c0c37e86fb1ad6003402f8691068202b40ad8d8710760ca44f988e0815b0d1c09e86570147165c35b405f9ad610044d5875b0ea215a432b805e812b0014496800513922462049c44d010f135c09e86b880ff1a2c00c407b8dfa003203ac1e90392072c6fa80670232052437440199f1e001400c83a5076e0ed4706807500ef1bec01c4075924224bc2cf894d080224bc3818dbf09ee1bec3a880a50fde15a42418df500fe019a00cc00500321c0401c401980320ccc19a832911aa22f414988ea807319bc0d4871901e207246fa40198e062484497894d0802361c27b894d031e24846e9807504b23704169400b8b0604ba002c00b003201dc00284190cde2f7401b81d4800b00e4002807701fe076c02540778032001403b866f17ba2afc0994077807201dc0a9406d830a050201cc00b0072004c38e8005003a0064036807b08322adc3378bff0c4200dc04681d30c921a24416817b1456243448888c9059a04046928235099a084410982c90a5101ee036803900f6012c37f82d080f700e402580051a3101b601c800b000a007400c80130cde1c641b6806d1be900e600c80390cf22afc043807b003200e400580050126245c76a8a2b0c4a20aa049c005010e025437e86c2810f006401c8679157e01de03b80870df60632043c077000a02b203dc07b00161fc203dc005003200e4005867911ce01dc5568abf11c100e6002801902662f7200cc07b003200e4069804a80f700e400c804b00f6020e37f890e80f7006436f80390016001400c8013009600d468c8081006a02a4125804b09e623cc073856f1596355421e807a81031bfc48840278172009c288407b886201ea01cc0050032021c01c81950102263404180e481031b7c08b404980e606c402485af0bde1ab40b540738b5616a415684d300ad01260d881ad0b5e02c40d384a5083900e60028019010e02dc025803900921b7c47e40499b52020c45d403980321b7c00c8def015200140398081010e02dc0058005003a0064025850f0862270c6aa843d002613cc03087bd00f600e45fb8a8903ba13a432a844d009204946378093014501ce002800b0032012c0408013010e02dc21e8def129a03844e18073010622f2060c44d0caa11d43b781af06fe36ac6c040b79a32012a04cc37f0899021e00c804b000a021c0ed80fe810f001400c804b1a32021c040800b000a00646f7818f009634640098def009613cc5658d551cca055c2188c5100f7318c077807b00d102060028019009615bc68c4061835e153450940198032020404c8953001602ec478891706de001417180ab005a038400186a71daa08a44a586ff18460dbc27987030a0a147c46181b118720de40308ba9075215d42ea40998132020412340998df6002c002801d010200642798703012a1fc40b78d130dfa19a448787190a2202bc070836d01be018417082e3034606c445080ab04ce22c204ac6fd1ef5020600580050102254c00186a7129600b44788019087a01dc2b789c301c201cc46180838a3e024a039c1b100e606b413e85ae81031bec03bc00500ed01fe0a4836680ef336c09986690e3200046fa40738a923782030c5ab192a07fa00cc061003204ac37d801980c20064002800b140619a438c836d012a0e6c57882870522040c2848501015603f4090812312fe1aec12a832b1d3e00f446f801d05d1018600c80050cd21c646fa800100c206344a540618df6000202dc4770c8d00060e48001008705440a7869c8033001409980030e2a1c4441d86fb0129001604c86df1fa60014005801902a6002c00280190a2e141405580c08033145c2828093028500160058005005a091c016802100861bec00c4021821e00b407f8dd90165001600280990042146c32f8e170bee140406380d10bb217740a58e1903a20a1c38c40218042001451a836d001623c405d8959124e230c7218603085a0b8c1f880b7088e11140858107099613441ed83df0a2a062c09e4021804205ba022c9e901a9008600280210087146c088402181320014005866f146a) (ReplayFast.packedGroup 6 0x136200bc1f900b238da00ac07100ae1f1c00d4003801604cc5ee80150166001407a810f001604dc0018195183e071a00ac00b02662f74054800b0266000c002870300460074689802b002a005c00c88e9194200e439284910d2a0edc01d84cd023e069c09e86291af500e6650857b0afa1c8c6e18039058a1e140fe82968073047c01c81cf198613da01dc55709a6360201cc85f027a09ec1be858c803300140058003004600746898133015200ac00a8019002f005c49640159a2602a44a6801511d500de6b7821a802b24bc0ae869504460052015c00b00061a2c005800302661bf466d8910802b05745138c1f177236e413e80148047002c032401f8cde1924323884b1d4e2ffa00cc00b0266000c3078ba3003a00643078c0b003e1c9460f83b7076a01fa00fc60f181615f43ef80af0e4604f476040198af6133424840178aee0d043928491003e0ed460584cd003a238c08f87bd015e009200ac0570b5d002e7e9800a801b154c64f400b802e016c0068019002a005c005802301760ca47e240238cde0c4402682eb0542018c270841709e2128454f84771f860c3c0de82fa802f002c00c800d0cde01b44f9802b17660c94074400b801600b4123803f0017005400c800d087a167c0028023126a256401b89170c0600e44e1803b11b60b3400b804f0016040469281fd0146372c26b83a90b4100ee315804d186623c40e98a28802f1a3c4e18603059a013c00580db0f4a1f8400b805106e2021c1ef827f036608ec43581090bda144a00bc017007608b430340398cde245c2cf87030e3201141b68b9311e2306417081d318662ffc31583f111b613dc5fd8241045a362430340378046256400c85cb001a10f42cf8703007219bc4f9803711e2180c4e1868900da236c1668dd71a4a07f426b87e30ffa2f22036c66f0c56302201dcd890b2d008e011807a802b0064006803b000e0054335811a807700ec01f805a80bb00f4335806c80b701ec016404589c2105c04b403f804600b201dc019001a00ec01f8905008218ac61a4041922e0b1c619827111e100fe03d803b803219bc2e5800d087a167c0028703007227cc011893512b22414478860318320ff46e389c301b61f843fd80370d120d1c116866509ae09ea01bc66f0c9200dc0c88a34804701dc00c401b87ba377c1ed4019801a001403a802d126a25644a9860f00320c4405d8239066a0c7c46189050a4a01040cf84e10cea0e7c1f884a108be11dc022401980ea00b44a989590c1e271403a89530036006448b802d000a25643078935001a10f42cf8703007600fc03783ab1b0e016c46d819b18d2171402e88f106de1bfc3778d6b0045017617e8339073e0fc420180250f6a086c37f89610ca202647ee405b8c1e2c3416680b0807f00b4307843d0b3e032c60d87511b0e013c47883f107520b3408e88db0eda00fc62a85ef11861094292819f008233d201dc02d0c1e137c4828d8707fa032a00cc917005a00144ac860f126a003421e859f0fba00ec347801911b60b34027802107560f740c1812e809f0dcc6c283de8043036c04a8051004100662cf8917005a183c49a870300320eac6c385c5009e23c41b786ff1ad603aa027c60f0b3e1c0c19c839f08061bfc1208dc909f2174405581d314ad0066114859f0d1e00b430789350fba1a2421e8465023a036c3b6807d007e00641f884030042056c60d8c55107623c44618525033e0104270805b0942117c022c473087500ee01684df120a361c1fe8b490b8a025200dc075005a006c05d8239066a0e4438f88c280370d5c03a802d000a254c4ac860f126a003421e859f008a024c0cd89c5009e006c46d82cd0422028c01d809c803700b43078935009e27144828357087a167c3818229003623c4050809d1ad6306401280170f6a1e1c10d85830616017428888c30156037c292833f1079028616284db06fe028a04ec2c91b0e0252049c005001a01d44ac8953008a00b43078935087a167c0cd85ef18d202e459289c50742013c6b583fd073a0d5460c80a0808b0d5c016860f126a10f42cf87030fba024c482868f013a23c4022801b0a9e236c166800b01b60b246c38020813b1a3c016860f126a1f743de8c191ad6025400b87870b06002c28886ab01da08c200dc39100363dca005c09d00160f72049c02d0c1e167c3478d6b07fa036c010815b183220ec4f988f080fb361c2268a47071501d603d807d012601d405640b18cae028a056c0e9000a03d4059810f001a02a40568327064a03940a08223001a1bec18881670a4a010407c80b1064a0d0406340b1853202c434a40c7819a0c4c03880950f720dfc05e82e703ba086c4f240b18ada07d400740ad815a16144e040ad887a167c1a080d0814707f40514095823e036c012844d08062b82049c07d0d16043a03ec70300fa024c04a8075015a23a41948341015230641118347045a0a5c1be827f05c102b603a8095012601f4307800d087a167c37d83411ad602c41888181000e2ecc2f7822313ca109405682090ea20fc40f740b18c1e003421e859f044602b40ad8d870ea220ec1d283f11c1a019c04cc4e1012f07242504095812601f4006843d0b3e00140a6892d00ea238c19487bd068239141118c69050a02541da82c50d6e07f40b1409581b6025c1e6896101321bba049c68b00fb))) (q (ReplayFast.packedGroup 6 0x26440088b250712128c07b800e802300c400885ab0b5212a402b401980021b7c00280030002004c1948017009623dc6e3800d05c6027c030856f138636a463782f6802f000402580171a3100360948007800200d400080050096000c009800d0166005c09b810f01521b7c07a8547022e001c07a8c19017200cc22b80cd133613dc1b7844d077a07cc3dd821704b500562a382ad09ee15bc6aa8a27184e0044014821505e1003600086df0006005c00080050e0600d400e8013009602a400a800d128623f44a6854717be0c8c1568dc7133613dc052811f0f421bfc0af80190ade01ca00cc37d05c2076463b819707ca14e2006c0150a9e00340548d1901c2151c5ef832300a6266c27b828310020fec2e88663055a0c1a00ac0a9125623dc496892f00c2371c00c801b055a01cc2b9801501b6069c06085b10d7211741ea83d702620b8a00dc0191b8e096429a8049084e009c565401983ca0df44c940178002012c04280a6802b15c4113400380021b7c00a80010096045c0018137032a2634072801710fa2ab402e80fe802f005400181370002012c00280f5022e06540598017028200d408780d70a8e02e400c865700e5006605c802f161a1a34288804703ae174200bc015000600040258117032a263407280d3002a0004025800501ea04dc2a3839113163a6a00ac0010dbe00040258017002a19bc40680350b9600641638d190a8e2f7c27b83f10f662ffc23481fb019210f45658d55115215bc50983e302fe026c096853902c2101c37f81390f461f5a00cc87d0029005e0028001002a203447b892b00962b2c4e18431044a21f44844015801600040258015010600540018001000a005c000804b0586000402580351a320c8c2fe80810ade3554077808b00d1005e02586ff121100560018001006a0b740258005002a250c4a6892d11fa151c27b8bdf012210f42b78da900c2309c0088206802b00540018001006a012c00b82dd0036153c27b84f906460fec05587f503a602a400c88ff0b360ab460f8c6f11560c1a00cc0a909f2153c4d581b50ade36a456588a900c22714637820f017e39143c886a90031006e00180b70001005e00a8001000600d402585470aa627cc4a288fb0ca2183c43687a9068e005c02f8020802f0c7c5a44015800a23dc0028003125627cc32883911bca00140008035029a012c2b7898d116a033c3fa81d303e1002e36f800080071b24000c00100061bec0164003802a002c00b8001000619a40028703003624d44a5854709ee0fc401185e117fe188c312884b1daa080c00f87810d7601ac1574023926a252c478854709ee2f7c00686a712a6064c2a782830ba203841694015802a000200bc023002e0004001800b000a006c49a894b120a23c42a384f707e22ffc65481d30c4618944c9801f06da0092011c003002e27fc08d80010d4e002c002801b126a252c48288db0a8e13dc19183f117fe32a40e985f90c46084c4938237046a110422182c10bea00c42d4401b8df6000200bc0010006002c0028703002e005637f8014802f001c35386fb126a252c4a988f117be151c0c980bd016a00cc27b81f306fa100c16985d0802b0004228808900050006001800b000a005400080170056008c195801b0079008e00b86690c4a2bdc62e8c330bc219ec16f840d036e077c0a3871903ce0c5409f83508037001400180150002005c015800b003a19a448b890d11be3dec00d86950045009635d89c68047242465086c30022369c311811f186600940e98d7a800300040a98003002a0004015800b00460cac31286fd00822412011c00b003a137c48b88f300462432015c66917460b1c5bf81c91fb9005600a802d048e000600186690002233400140158006005400b86a700160014381802b126a252c4a98917032600dc00e88f101c230641b782e3016a08c45dc82d2806f00dc0014031895e0312015c003002a005c17e86a700160014381802b075a030c77d83b5121200dc46f85fd194215dc3908d6b01c2391401282d3055200c201bc66900723f72015c003002a005c33486a7001600dc01d803f003a1bf4381890f0056237a01fc0370076000c00a800b007e0ccc19a86fd008500e60e480790071010e00b8669119222c40cf81c9007215b44d28724807f005c38186fd05ba243c2fe85c51ad63dec34a8725183e1a4c0fc808e807319a401c403b8016344a01cc19d1fb900de0018015002e00147e340178cd2010c00084631bea0d9c1b483bf04ca003c03381df030d005600186a7001600143818015126a252c4a9890503260c7c00b84df122e17140aa8847042e00e401b836f1ad600cc4b382d31b5d00de5dc8036807306bc1b983da806f0ee416981b4802f0224478831f1b8e015200ac00b002a005c26f801d1a261bf401188f2802f00140058015003a000c35387030382005c3908723076a0ecc3ed88f711fa32846dc80110bfa391401282d312c200c63da8036802f002c0e080030cd2005400e86a70e06005c01188fd11ba00ae2fe8bb90b8a32841698daf08ae298c4b34017801607040028015003a008c47b40158006022426f800500161a9c7e382dd0e06344c37e88f3121e0c7c65b85fd006208646b585c5002a1c9460f869300ae005a00ac57b0afa0052008c5570021008e2bb820a8037298c10f40198fce) (q (ReplayFast.packedGroup 2 0x13dc60089928017000401a800b000600040098329002e012c00c854709ee0fc45ef80b506462f8465080070b9619bc5ff808d03a60b84007801506fa0c8c6e381a71151003e000800300260ca400b8007009600642a384f707e22ffc0e982e106fa0db4515866f011a2f7c05a832319421c7447f89111b8e) (ReplayFast.packedGroup 1 0x480010dbe00040258005001603d408b80170a8e00340008005001603d400380030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h32 h43 h44 h51 h58 h59 h61 h64 h110 h117 h122 h123 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R u1 Z15 1),(R u1 Z15 1)⟩,Z894,Z1707,(R u51 Z2651 51)⟩,⟨⟨(R u71 Z312 71),Z3986,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),(R Z1900 u69 69),Z2794⟩,⟨⟨(R Z526 u107 107),Z4074,(R Z526 u107 107),(R Z526 u107 107)⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u61 (R Z3129 u53 53) 61)⟩,⟨(R u7 Z694 7),(R u32 Z1494 32),(R u43 Z2394 43),Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3904,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z929,Z1743,Z2684⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z4010,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u7 Z1120 7),(R Z1952 u110 110),(R u117 Z2846 117)⟩,⟨⟨Z568,Z4109,Z568,Z568⟩,Z1384,Z2265,(R u61 Z3226 61)⟩,⟨Z735,(R Z1531 u96 96),Z2437,Z3446⟩⟩,⟨⟨⟨Z187,Z3942,Z187,Z187⟩,Z985,Z1803,(R u117 Z2730 117)⟩,⟨⟨(R Z443 u2 2),Z4030,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u32 Z1168 32),(R u71 Z2003 71),Z2896⟩,⟨⟨Z609,Z4139,Z609,Z609⟩,Z1410,(R (R Z2326 u110 110) u125 125),Z3295⟩,⟨(R Z791 u96 96),Z1573,(R Z2482 u110 110),Z3524⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3966,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1035,Z1848,(R Z2776 u53 53)⟩,⟨⟨Z477,Z4051,Z477,Z477⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z2048,(R u123 (R (R Z3050 u107 107) u115 115) 123)⟩,⟨(R u6 Z644 6),Z1462,Z2346,Z3321⟩,⟨Z858,Z1640,(R (R Z2588 u113 113) u122 122),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,Z898,Z1720,(R u51 Z2655 51)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3992,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1093 70),(R u6 Z1920 6),Z2806⟩,⟨⟨Z532,Z4079,Z532,Z532⟩,(R u123 Z1355 123),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u61 Z3168 61)⟩,⟨(R u7 Z704 7),Z1500,Z2406,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z951,(R u43 Z1751 43),Z2688⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4014,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1139 71),(R u7 Z1968 7),Z2862⟩,⟨⟨Z573,Z4114,Z573,Z573⟩,(R u32 Z1388 32),Z2269,(R u123 Z3243 123)⟩,⟨(R u32 Z749 32),(R u32 Z1536 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3471⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3947,(R u6 Z255 6),(R u6 Z255 6)⟩,Z994,(R (R Z1824 u44 44) u164 164),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z453,Z4034,Z453,Z453⟩,Z1176,Z2016,Z2902⟩,⟨⟨Z616,Z4145,Z616,Z616⟩,Z1417,Z2331,Z3302⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z1579,(R Z2487 u110 110),Z3602⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3974,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u117 Z1043 117),Z1852,(R u117 Z2781 117)⟩,⟨⟨(R u43 Z484 43),Z4056,(R u43 Z484 43),(R u43 Z484 43)⟩,(R (R Z1295 u58 58) u154 154),Z2059,(R u123 Z3085 123)⟩,⟨(R u6 Z651 6),(R (R Z1479 u89 89) u125 125),Z2353,Z3351⟩,⟨(R Z868 u2 2),(R u65 Z1670 65),(R Z2593 u122 122),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u51 Z905 51),Z1725,Z2659⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3998,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1100 70),(R u6 Z1925 6),Z2814⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4086,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1375,(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z720 71),Z1514,Z2416,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3924,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,(R u51 (R u43 Z1760 43) 51),Z2692⟩,⟨⟨Z427,Z4018,Z427,Z427⟩,(R u71 Z1148 71),(R u71 Z1988 71),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z578,Z4120,Z578,Z578⟩,(R u32 Z1392 32),(R Z2274 u107 107),(R u123 Z3254 123)⟩,⟨(R u32 Z758 32),(R u32 Z1540 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3491⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3951,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1001,Z1837,Z2753⟩,⟨⟨Z460,Z4040,Z460,Z460⟩,Z1193,Z2023,Z2907⟩,⟨⟨Z625,Z4151,Z625,Z625⟩,(R Z1424 u96 96),Z2335,(R Z3313 u96 96)⟩,⟨(R (R Z840 u89 89) u113 113),(R u32 Z1589 32),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3978,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1057,Z1879,(R u117 Z2785 117)⟩,⟨⟨(R u43 Z493 43),Z4062,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1316 u89 89),Z2063,Z3095⟩,⟨(R u70 Z667 70),(R u32 Z1483 32),Z2384,Z3359⟩,⟨Z876,Z1693,(R (R (R u51 (R Z2616 u49 49) 51) u59 59) u179 179),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3897,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u51 Z916 51),Z1733,Z2664⟩,⟨⟨Z368,Z4002,Z368,Z368⟩,Z1110,(R u70 Z1941 70),(R u117 Z2834 117)⟩,⟨⟨Z562,Z4102,Z562,Z562⟩,Z1379,Z2261,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z727 71),Z1526,(R Z2430 u107 107),Z3427⟩⟩,⟨⟨⟨Z161,Z3936,Z161,Z161⟩,(R Z976 u148 148),(R (R Z1797 u107 107) u115 115),(R Z2696 u115 115)⟩,⟨⟨Z434,Z4024,Z434,Z434⟩,(R u71 Z1155 71),(R u71 Z1997 71),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z601 u5 5),Z4133,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1403,(R (R Z2298 u41 41) u173 173),(R Z3261 u125 125)⟩,⟨Z778,Z1547,Z2471,Z3505⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3958,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1027 u5 5) u53 53),Z1841,Z2767⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,(R Z1213 u96 96),Z2034,Z2911⟩,⟨⟨(R Z632 u69 69),Z4164,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u61 Z1432 61),Z2341,Z3317⟩,⟨Z850,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2579,Z3661⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3982,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1071 6),(R u117 Z1886 117),Z2790⟩,⟨⟨Z506,Z4068,Z506,Z506⟩,(R (R Z1320 u89 89) u122 122),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u61 (R u57 Z3112 57) 61)⟩,⟨(R Z682 u110 110),Z1487,(R u43 Z2389 43),Z3376⟩,⟨Z884,Z1699,Z2647,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,Z895,Z1710,(R u51 Z2652 51)⟩,⟨⟨(R u71 Z313 71),Z3987,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),Z1905,Z2796⟩,⟨⟨Z527,Z4075,Z527,Z527⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R Z2165 u105 105) u110 110),Z3158⟩,⟨(R u7 Z695 7),(R u32 Z1496 32),(R u43 Z2395 43),Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3906,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z947 u115 115),Z1744,Z2685⟩,⟨⟨(R u65 Z396 65),Z4011,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1127 7),Z1958,(R u117 Z2847 117)⟩,⟨⟨Z569,Z4110,Z569,Z569⟩,Z1385,Z2266,(R u61 Z3227 61)⟩,⟨Z739,(R Z1533 u96 96),Z2439,Z3449⟩⟩,⟨⟨⟨Z188,Z3944,Z188,Z188⟩,Z986,Z1812,(R u117 Z2736 117)⟩,⟨⟨Z448,Z4031,Z448,Z448⟩,Z1170,(R u71 Z2004 71),Z2897⟩,⟨⟨Z610,Z4140,Z610,Z610⟩,Z1411,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3296⟩,⟨Z792,Z1575,(R Z2483 u110 110),Z3545⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3971,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u117 Z1037 117),Z1849,(R Z2777 u53 53)⟩,⟨⟨(R u43 Z478 43),Z4052,(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z2049,Z3052⟩,⟨(R u6 Z647 6),Z1468,Z2348,Z3323⟩,⟨Z860,(R u1 Z1644 1),(R (R Z2589 u113 113) u122 122),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3865,(R u65 Z22 65),(R u65 Z22 65)⟩,Z900,Z1721,(R u51 Z2656 51)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3993,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1095 70),(R u6 Z1921 6),(R u51 Z2811 51)⟩,⟨⟨Z538,Z4081,Z538,Z538⟩,Z1365,(R (R Z2169 u110 110) u122 122),Z3178⟩,⟨(R u7 Z706 7),Z1506,Z2410,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3916,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,(R u51 Z1752 51),Z2689⟩,⟨⟨Z421,Z4015,Z421,Z421⟩,(R u71 Z1142 71),(R u7 Z1976 7),Z2863⟩,⟨⟨Z574,Z4115,Z574,Z574⟩,Z1389,(R Z2270 u107 107),(R u123 Z3244 123)⟩,⟨(R u32 Z751 32),(R u32 Z1537 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3472⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3948,(R u6 Z256 6),(R u6 Z256 6)⟩,Z998,(R (R Z1825 u44 44) u164 164),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z454,Z4036,Z454,Z454⟩,(R u32 Z1178 32),Z2017,Z2903⟩,⟨⟨Z618,Z4146,Z618,Z618⟩,Z1421,Z2332,Z3304⟩,⟨(R u65 Z821 65),(R Z1581 u96 96),Z2541,Z3610⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3975,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u117 Z1045 117),(R (R Z1875 u5 5) u53 53),(R u117 Z2782 117)⟩,⟨⟨Z486,Z4059,Z486,Z486⟩,Z1306,Z2060,(R u123 Z3086 123)⟩,⟨(R u6 Z653 6),(R (R Z1480 u89 89) u125 125),Z2354,Z3352⟩,⟨Z872,(R u65 Z1673 65),(R u51 Z2604 51),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3870,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u51 Z907 51),Z1727,Z2660⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3999,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1102 70),(R Z1926 u166 166),(R u51 Z2823 51)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4087,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u32 Z1376 32),(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z721 71),Z1516,Z2418,Z3420⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3926,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z963,(R u51 (R u43 Z1763 43) 51),Z2693⟩,⟨⟨Z428,Z4020,Z428,Z428⟩,(R u71 Z1150 71),(R u71 Z1991 71),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z579,Z4121,Z579,Z579⟩,(R u32 Z1393 32),Z2276,(R u123 Z3255 123)⟩,⟨Z761,(R u32 Z1541 32),Z2466,Z3498⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3952,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,Z1002,Z1838,Z2764⟩,⟨⟨Z463,Z4041,Z463,Z463⟩,Z1196,Z2025,Z2908⟩,⟨⟨(R Z627 u69 69),Z4152,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1426 u96 96),Z2336,(R Z3314 u96 96)⟩,⟨Z845,(R u32 Z1590 32),(R (R (R Z2565 u49 49) u58 58) u178 178),Z3633⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3979,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1060 6),(R u117 Z1881 117),(R u117 Z2786 117)⟩,⟨⟨Z495,Z4063,Z495,Z495⟩,(R (R Z1317 u89 89) u122 122),Z2117,(R Z3104 u122 122)⟩,⟨(R u70 Z670 70),(R u32 Z1484 32),Z2386,Z3372⟩,⟨Z878,Z1695,(R (R (R u51 (R Z2618 u49 49) 51) u59 59) u179 179),Z3750⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3898,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z919,Z1736,Z2665⟩,⟨⟨(R u1 Z370 1),Z4007,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1113 7),(R u70 Z1944 70),(R u117 Z2835 117)⟩,⟨⟨Z563,Z4104,Z563,Z563⟩,(R u32 Z1380 32),Z2262,(R (R Z3210 u110 110) u122 122)⟩,⟨(R u71 Z729 71),(R Z1528 u96 96),(R Z2433 u107 107),Z3441⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3938,(R Z162 u2 2),(R Z162 u2 2)⟩,(R Z977 u148 148),(R (R Z1798 u107 107) u115 115),(R Z2697 u115 115)⟩,⟨⟨Z437,Z4025,Z437,Z437⟩,(R u71 Z1156 71),(R u71 Z1999 71),Z2890⟩,⟨⟨(R Z602 u5 5),Z4136,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1404,Z2317,Z3291⟩,⟨(R Z786 u96 96),Z1560,Z2478,Z3517⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3962,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z1028 u5 5) u53 53),Z1842,Z2768⟩,⟨⟨Z471,Z4047,Z471,Z471⟩,(R Z1215 u96 96),Z2035,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z633,Z4165,Z633,Z633⟩,(R (R Z1449 u25 25) u157 157),Z2342,Z3318⟩,⟨Z852,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2580,Z3663⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3983,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1073 6),(R u117 Z1890 117),Z2791⟩,⟨⟨Z512,Z4069,Z512,Z512⟩,(R Z1321 u122 122),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u61 (R u57 Z3117 57) 61)⟩,⟨Z686,Z1488,Z2390,Z3378⟩,⟨Z886,Z1701,(R u51 Z2648 51),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,Z896,(R Z1715 u2 2),(R u51 Z2653 51)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3988,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1089 70),(R u6 Z1915 6),Z2797⟩,⟨⟨Z528,Z4076,Z528,Z528⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z2166 u105 105) u110 110) u122 122),(R u61 Z3166 61)⟩,⟨(R u7 Z697 7),(R u32 Z1497 32),(R u43 Z2399 43),Z3386⟩⟩,⟨⟨⟨Z88,Z3908,Z88,Z88⟩,(R Z949 u115 115),Z1746,Z2686⟩,⟨⟨(R u65 Z399 65),Z4012,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1129 7),(R u7 Z1965 7),(R Z2857 u115 115)⟩,⟨⟨Z570,Z4111,Z570,Z570⟩,(R u32 Z1386 32),Z2267,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u32 Z745 32),Z1534,Z2444,Z3469⟩⟩,⟨⟨⟨Z189,Z3945,Z189,Z189⟩,Z992,(R (R Z1820 u44 44) u164 164),(R u117 Z2742 117)⟩,⟨⟨Z450,Z4032,Z450,Z450⟩,(R u32 Z1172 32),Z2005,Z2898⟩,⟨⟨Z612,Z4143,Z612,Z612⟩,Z1415,(R (R Z2328 u105 105) u125 125),Z3298⟩,⟨(R u1 Z795 1),Z1576,(R Z2484 u110 110),Z3546⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3972,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u117 Z1039 117),Z1850,(R Z2778 u53 53)⟩,⟨⟨Z480,Z4054,Z480,Z480⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z2051,(R u123 Z3083 123)⟩,⟨(R u6 Z648 6),(R (R Z1476 u89 89) u125 125),Z2351,Z3327⟩,⟨Z863,(R u1 Z1647 1),(R (R Z2591 u113 113) u122 122),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u51 Z902 51),Z1722,(R u51 Z2657 51)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3994,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1097 70),(R u6 Z1923 6),(R u51 Z2812 51)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4082,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u123 Z1368 123),(R u43 Z2188 43),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z714 71),Z1512,Z2411,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3918,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z954,(R u51 (R u43 Z1754 43) 51),Z2690⟩,⟨⟨Z424,Z4016,Z424,Z424⟩,(R u71 Z1144 71),(R u7 Z1977 7),Z2869⟩,⟨⟨Z575,Z4116,Z575,Z575⟩,Z1390,(R Z2272 u107 107),Z3245⟩,⟨Z752,(R u32 Z1538 32),(R (R Z2459 u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3949,(R u6 Z257 6),(R u6 Z257 6)⟩,Z999,Z1828,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z457,Z4037,Z457,Z457⟩,(R u32 Z1181 32),Z2019,Z2905⟩,⟨⟨Z619,Z4149,Z619,Z619⟩,(R Z1422 u96 96),Z2333,Z3307⟩,⟨(R u65 Z824 65),(R Z1584 u96 96),Z2560,Z3611⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3976,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u117 Z1048 117),(R (R Z1876 u5 5) u53 53),(R u117 Z2783 117)⟩,⟨⟨(R u43 Z487 43),Z4060,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1307,Z2061,(R u123 Z3087 123)⟩,⟨(R u70 Z661 70),Z1481,Z2382,Z3353⟩,⟨Z873,(R u65 Z1679 65),(R u51 Z2613 51),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3871,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u51 Z911 51),Z1730,Z2661⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4000,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1103 70),(R u70 Z1935 70),(R u51 Z2824 51)⟩,⟨⟨Z560,Z4088,Z560,Z560⟩,Z1377,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z723 71),Z1517,Z2422,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3932,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z973 u148 148),Z1773,(R Z2694 u115 115)⟩,⟨⟨Z431,Z4021,Z431,Z431⟩,(R u71 Z1152 71),(R u71 Z1993 71),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z580,Z4122,Z580,Z580⟩,(R u32 Z1394 32),(R u61 Z2279 61),(R u123 Z3256 123)⟩,⟨Z766,(R u32 Z1543 32),Z2467,Z3500⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3956,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1003,Z1839,Z2765⟩,⟨⟨Z466,Z4044,Z466,Z466⟩,Z1202,Z2028,Z2909⟩,⟨⟨(R Z628 u69 69),Z4162,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1427 u96 96),Z2337,(R Z3315 u96 96)⟩,⟨Z847,(R u32 Z1595 32),(R (R (R Z2566 u49 49) u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3980,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1063 6),Z1883,(R u117 Z2787 117)⟩,⟨⟨Z501,Z4065,Z501,Z501⟩,(R (R Z1318 u89 89) u122 122),Z2135,(R u61 (R u57 Z3106 57) 61)⟩,⟨(R u70 Z673 70),(R u32 Z1485 32),(R u43 Z2387 43),Z3373⟩,⟨Z880,Z1696,(R (R (R u51 Z2619 51) u59 59) u179 179),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3901,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z925,Z1741,Z2666⟩,⟨⟨(R u1 Z373 1),Z4008,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1116 7),(R u70 Z1947 70),(R u117 Z2836 117)⟩,⟨⟨Z564,Z4105,Z564,Z564⟩,(R u32 Z1381 32),Z2263,Z3211⟩,⟨(R u71 Z730 71),(R Z1529 u96 96),(R Z2434 u107 107),Z3443⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3940,(R Z163 u2 2),(R Z163 u2 2)⟩,Z980,Z1799,(R Z2698 u115 115)⟩,⟨⟨Z440,Z4028,Z440,Z440⟩,Z1158,(R u71 Z2000 71),Z2891⟩,⟨⟨(R Z604 u5 5),Z4137,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1405,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3292⟩,⟨(R Z789 u96 96),Z1571,Z2480,Z3519⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3964,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1032,Z1846,Z2770⟩,⟨⟨Z472,Z4048,Z472,Z472⟩,Z1269,Z2042,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u6 Z635 6),Z4166,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1456,Z2343,Z3319⟩,⟨Z854,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2583,Z3665⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3984,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1074 6),(R u117 Z1892 117),Z2792⟩,⟨⟨(R Z522 u107 107),Z4070,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1322,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u61 (R u57 Z3118 57) 61)⟩,⟨(R u7 Z688 7),(R u32 Z1492 32),Z2392,Z3380⟩,⟨Z889,Z1704,(R u51 Z2649 51),Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3825,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z897,(R Z1716 u2 2),(R u51 Z2654 51)⟩,⟨⟨Z315,Z3991,Z315,Z315⟩,(R u70 Z1091 70),(R u6 Z1918 6),Z2805⟩,⟨⟨Z529,Z4078,Z529,Z529⟩,(R (R Z1347 u59 59) u155 155),(R (R Z2167 u105 105) u122 122),(R u61 Z3167 61)⟩,⟨(R u7 Z703 7),Z1499,(R u43 Z2401 43),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z950 u115 115),(R u43 Z1748 43),Z2687⟩,⟨⟨(R u65 Z405 65),Z4013,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),(R u7 Z1967 7),Z2859⟩,⟨⟨Z572,Z4112,Z572,Z572⟩,(R u32 Z1387 32),Z2268,(R u123 Z3242 123)⟩,⟨Z746,(R u32 Z1535 32),Z2450,Z3470⟩⟩,⟨⟨⟨Z190,Z3946,Z190,Z190⟩,Z993,(R (R Z1823 u44 44) u164 164),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z451,Z4033,Z451,Z451⟩,(R u32 Z1174 32),Z2011,Z2899⟩,⟨⟨Z613,Z4144,Z613,Z613⟩,Z1416,Z2330,Z3301⟩,⟨(R u1 Z798 1),Z1578,(R Z2485 u110 110),Z3550⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3973,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1041,Z1851,(R u117 Z2780 117)⟩,⟨⟨(R u43 Z481 43),Z4055,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),Z2054,(R u123 Z3084 123)⟩,⟨(R u6 Z650 6),(R (R Z1477 u89 89) u125 125),Z2352,Z3328⟩,⟨(R Z866 u2 2),(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R Z2592 u113 113) u122 122),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3867,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,Z1724,Z2658⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3997,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1099 70),(R u6 Z1924 6),(R u51 Z2813 51)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4083,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R Z1369 u89 89),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z3199⟩,⟨(R u71 Z717 71),Z1513,Z2412,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3922,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z957,(R u51 Z1758 51),Z2691⟩,⟨⟨Z425,Z4017,Z425,Z425⟩,(R u71 Z1146 71),(R u7 Z1978 7),Z2875⟩,⟨⟨Z577,Z4119,Z577,Z577⟩,Z1391,(R Z2273 u107 107),Z3247⟩,⟨(R u32 Z755 32),(R u32 Z1539 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3489⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3950,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1000,Z1836,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z459,Z4039,Z459,Z459⟩,Z1186,Z2022,Z2906⟩,⟨⟨Z622,Z4150,Z622,Z622⟩,(R Z1423 u96 96),Z2334,(R Z3312 u96 96)⟩,⟨(R u65 Z830 65),(R Z1585 u96 96),(R (R (R Z2562 u49 49) u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3977,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1051 u69 69),(R (R Z1878 u5 5) u53 53),(R u117 Z2784 117)⟩,⟨⟨(R u43 Z490 43),Z4061,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1312,Z2062,(R u123 Z3088 123)⟩,⟨(R u70 Z664 70),(R u32 Z1482 32),(R u43 Z2383 43),Z3355⟩,⟨Z875,(R (R Z1687 u105 105) u113 113),(R (R (R u51 (R Z2615 u49 49) 51) u59 59) u179 179),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3872,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u51 Z913 51),Z1731,Z2662⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4001,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1105,(R u70 Z1938 70),(R Z2830 u53 53)⟩,⟨⟨Z561,Z4089,Z561,Z561⟩,Z1378,Z2260,(R (R Z3208 u110 110) u125 125)⟩,⟨(R u71 Z726 71),Z1525,Z2424,Z3425⟩⟩,⟨⟨⟨Z141,Z3934,Z141,Z141⟩,(R Z975 u148 148),(R (R Z1796 u107 107) u115 115),(R Z2695 u115 115)⟩,⟨⟨Z433,Z4023,Z433,Z433⟩,(R u71 Z1153 71),(R u71 Z1994 71),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z587,Z4132,Z587,Z587⟩,Z1395,(R u61 Z2286 61),Z3257⟩,⟨Z772,(R u32 Z1544 32),Z2470,Z3501⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3957,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1004,Z1840,Z2766⟩,⟨⟨Z468,Z4045,Z468,Z468⟩,(R Z1210 u96 96),Z2033,Z2910⟩,⟨⟨(R Z630 u69 69),Z4163,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1428,Z2340,(R Z3316 u96 96)⟩,⟨Z849,(R u32 Z1601 32),(R (R Z2567 u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3981,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1069 6),(R u117 Z1884 117),(R u117 Z2788 117)⟩,⟨⟨Z503,Z4066,Z503,Z503⟩,(R (R Z1319 u89 89) u122 122),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u61 (R u57 Z3111 57) 61)⟩,⟨(R u70 Z676 70),Z1486,(R u43 Z2388 43),Z3375⟩,⟨Z882,Z1698,(R (R (R u51 (R Z2620 u49 49) 51) u59 59) u179 179),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3902,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z926,Z1742,Z2667⟩,⟨⟨(R u1 Z379 1),Z4009,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1118 7),(R u70 Z1950 70),Z2841⟩,⟨⟨Z567,Z4106,Z567,Z567⟩,(R u32 Z1382 32),Z2264,(R u61 Z3225 61)⟩,⟨(R u71 Z732 71),(R Z1530 u96 96),Z2435,Z3445⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3941,(R Z164 u2 2),(R Z164 u2 2)⟩,Z981,Z1800,(R u117 Z2729 117)⟩,⟨⟨(R Z442 u2 2),Z4029,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1163,(R u71 Z2002 71),Z2892⟩,⟨⟨Z607,Z4138,Z607,Z607⟩,Z1409,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3293⟩,⟨(R Z790 u96 96),Z1572,Z2481,Z3521⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3965,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u117 Z1034 117),Z1847,Z2771⟩,⟨⟨Z474,Z4049,Z474,Z474⟩,Z1286,Z2045,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u6 Z638 6),Z4167,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1457,Z2345,Z3320⟩,⟨Z856,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2586,Z3670⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3985,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),(R u117 Z1895 117),Z2793⟩,⟨⟨(R Z525 u107 107),Z4073,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1339,Z2158,(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u7 Z691 7),(R u32 Z1493 32),(R u43 Z2393 43),Z3382⟩,⟨Z892,Z1705,(R u51 Z2650 51),Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
