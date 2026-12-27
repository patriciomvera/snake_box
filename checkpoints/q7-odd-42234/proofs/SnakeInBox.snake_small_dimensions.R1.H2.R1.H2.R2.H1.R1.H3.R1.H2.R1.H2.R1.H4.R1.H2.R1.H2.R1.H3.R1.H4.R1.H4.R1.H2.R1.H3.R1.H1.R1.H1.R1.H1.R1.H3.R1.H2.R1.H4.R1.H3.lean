import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (lf 3288670247) (lf 118211393167559) (lf 9445746397716005126304)) (node (node (lf 1695903) (lf 1785989) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 7449862223) (lf 13429720636300764741676)) (node (node (lf 14564139157) (lf 15033573472) (lf 14564139157) (lf 14564139157)) (lf 8120639541) (lf 999917878962176198) (lf 141303956054201)) (node (node (lf 1008894837821505680) (lf 123158724870216) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015911309487) (lf 139103053766869) (lf 3244301))) (node (node (node (lf 172037) (lf 3490145) (lf 172037) (lf 172037)) (lf 96218878664867) (lf 119310502125765) (lf 125909316706469)) (node (node (lf 10134659219) (lf 1187975) (lf 10134659219) (lf 10134659219)) (lf 12282388643) (lf 53331750395977) (lf 139104127590573)) (node (node (lf 102815008776339) (lf 109962437656616) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559987) (lf 123709622509781) (lf 141304224522429)) (node (node (lf 29139809902627) (lf 14631485526) (lf 29139809902627) (lf 29139809902627)) (lf 1597507) (lf 9298167940976408625308) (lf 3211543))) (node (node (node (lf 9740061023700435124228) (lf 3449251) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288703013) (lf 129207314784459) (lf 127008761233574)) (node (node (lf 14295408787) (lf 1785991) (lf 14295408787) (lf 14295408787)) (lf 103915996881045) (lf 14430134419) (lf 16040911023)) (node (node (lf 14832345243) (lf 14631206964) (lf 14832345243) (lf 14832345243)) (lf 8389107771) (lf 15101272265) (lf 140754603065566)) (node (node (lf 125906229502117) (lf 126458870415456) (lf 125906229502117) (lf 125906229502117)) (lf 46734143692867) (lf 140202833862863) (lf 3211569))) (node (node (node (lf 1679517) (lf 1089543) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 14832738507) (lf 131407546245291)) (node (node (lf 14429642899) (lf 11275477032) (lf 14429642899) (lf 14429642899)) (lf 105015642841255) (lf 990910679573217428) (lf 17248919761)) (node (node (lf 12819112095) (lf 138550679928886) (lf 12819112095) (lf 12819112095)) (lf 851282596235411612) (lf 999920078253801626) (lf 3162371)) (node (node (lf 100616656707747) (lf 139653681234026) (lf 100616656707747) (lf 100616656707747)) (lf 125908377247941) (lf 12986944728738600517712) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (lf 97318121824393) (lf 127007486173379) (lf 15772459235)) (node (node (lf 139273) (lf 15435874309) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 14966989007) (lf 15906726061)) (node (node (lf 972878685320429716) (lf 15436226662) (lf 972878685320429716) (lf 972878685320429716)) (lf 12416639157) (lf 999917328870719638) (lf 16711876792)) (node (node (lf 1306066984232058915) (lf 136352864600136) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200551866527) (lf 123709890928845) (lf 3162383))) (node (node (node (lf 1220741) (lf 3391851) (lf 1220741) (lf 1220741)) (lf 129204227498147) (lf 119311039013061) (lf 125909249589412)) (node (node (lf 10403111059) (lf 12080701492) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 15101206735) (lf 61030076833839)) (node (node (lf 837756402579759250) (lf 123156577386536) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399583387) (lf 123709622509769) (lf 140754468700348)) (node (node (lf 55528894308389) (lf 128657222615126) (lf 55528894308389) (lf 55528894308389)) (lf 1450199766641705027) (lf 53332690001951) (lf 3277083))) (node (node (node (lf 368657) (lf 3187075) (lf 368657) (lf 368657)) (lf 7315234853) (lf 981897982156300482) (lf 6913040457)) (node (node (lf 12147990677) (lf 15301927012) (lf 12147990677) (lf 12147990677)) (lf 846776247694688404) (lf 1744981) (lf 131407411994831)) (node (node (lf 12684861589) (lf 128654940913716) (lf 12684861589) (lf 12684861589)) (lf 4094074909) (lf 122610379350227) (lf 140203706269886)) (node (node (lf 8412526040113556504708) (lf 139653010145376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042054213) (lf 122610245099679) (lf 3375413))) (node (node (node (lf 385041) (lf 1187973) (lf 385041) (lf 385041)) (lf 4228259887) (lf 15906513101) (lf 131407411962027)) (node (node (lf 100615985488019) (lf 12215001142) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552530070) (lf 1761367) (lf 140753462198480)) (node (node (lf 14966579355) (lf 117660227125306) (lf 14966579355) (lf 14966579355)) (lf 1135011022027194524) (lf 53332555767885) (lf 3227907)) (node (lf 127005875314855) (lf 8412670172896167501956) (lf 123710025212121) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (lf 828759099802173604) (lf 8486430125394151096454) (lf 15504007363)) (node (node (lf 1187977) (lf 16643981317) (lf 1187977) (lf 1187977)) (lf 11879702697) (lf 16040714443) (lf 139104127639757)) (node (node (lf 1270031589472165906) (lf 16644186232) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 16711622839) (lf 66526426882133) (lf 1024059)) (node (node (lf 15235063971) (lf 14631469140) (lf 15235063971) (lf 15235063971)) (lf 1144019321196232862) (lf 139103322218653) (lf 3293455))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (lf 129205167055019) (lf 936859236700815496) (lf 7449927719)) (node (node (lf 7748434236364146507923) (lf 12483354682) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674337476628) (lf 15101206729) (lf 13503516619794991923246)) (node (node (lf 2214830101) (lf 136350717116456) (lf 2214830101) (lf 2214830101)) (lf 855787295844221098) (lf 14564384969) (lf 2089087)) (node (node (lf 99517145063587) (lf 15034171488) (lf 99517145063587) (lf 99517145063587)) (lf 15235326147) (lf 69825364418591) (lf 3211559))) (node (node (node (lf 9887797121271134814212) (lf 3441021) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992683) (lf 5167996997) (lf 6912811049)) (node (node (lf 7822230220957683957892) (lf 15704580202) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437260579666835849238) (lf 1531272257522401300) (lf 140203773452495)) (node (node (lf 1302559) (lf 102266795671606) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 121510733439131) (lf 17249067257)) (node (node (lf 56627600613411) (lf 138553766936676) (lf 56627600613411) (lf 56627600613411)) (lf 117111478853827) (lf 140202699579551) (lf 3359031))) (node (node (node (lf 9961593105864873607174) (lf 12214255621) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 8707854109071898132676) (lf 1071986469458690218)) (node (node (lf 7896026205551422750854) (lf 13422960712) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1515577) (lf 1540279456911376406) (lf 140753461969072)) (node (node (lf 8191210140627843104918) (lf 126456320278586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341791) (lf 68725987057693) (lf 3449251)) (node (lf 127005875364007) (lf 56630687899719) (lf 141302345490641) (lf 3195205)))) (node (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (lf 828759099802157192) (lf 48933703852103) (lf 8634112179769926238370)) (node (node (lf 1204243) (lf 17046683653) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 8781650092566125297862) (lf 15906676909)) (node (node (lf 120407194837147) (lf 17046839422) (lf 120407194837147) (lf 120407194837147)) (lf 16711622825) (lf 53332287332425) (lf 2072701)) (node (node (lf 12013887651) (lf 128657088397396) (lf 12013887651) (lf 12013887651)) (lf 1441185969646010416) (lf 8265136760400524181660) (lf 3195157))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 1053944579064430763) (lf 1663051) (lf 131407143526567)) (node (node (lf 10182836931262867980292) (lf 14228185172) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101716973740197) (lf 14295916739) (lf 16040943823)) (node (node (lf 6241624093) (lf 102266661453876) (lf 6241624093) (lf 6241624093)) (lf 855786745484361882) (lf 136903762026697) (lf 141304358887647)) (node (node (lf 125906229436579) (lf 16644784248) (lf 125906229436579) (lf 125906229436579)) (lf 14161633475) (lf 123710025195679) (lf 3457321))) (node (node (node (lf 1286277) (lf 3383707) (lf 1286277) (lf 1286277)) (lf 15906250925) (lf 6241755205) (lf 8120770601)) (node (node (lf 10256632915856606773254) (lf 16912539772) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11437260579666835849238) (lf 121510599237829) (lf 16040960209)) (node (node (lf 4228112407) (lf 125356540198966) (lf 4228112407) (lf 4228112407)) (lf 139100906021037) (lf 122610245001371) (lf 141304224751841)) (node (node (lf 56628540137507) (lf 138553901154406) (lf 56628540137507) (lf 56628540137507)) (lf 125908377182403) (lf 9371950412022486253726) (lf 3506487))) (node (node (node (lf 1302663) (lf 13422862408) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 7449747535) (lf 1941613)) (node (node (lf 14563942551) (lf 14362484822) (lf 14563942551) (lf 14563942551)) (lf 3825655849) (lf 122610110881991) (lf 1728691)) (node (node (lf 10805829789) (lf 139650460008506) (lf 10805829789) (lf 10805829789)) (lf 8523341879) (lf 123709890977997) (lf 3383707)) (node (lf 8486322024707295297670) (lf 98531217785703672605851654) (lf 141302345474209) (lf 3342663))))) (node (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (lf 89462576903014139050622984) (lf 127007486189767) (lf 9445746397715736690848)) (node (node (lf 1695919) (lf 15033475168) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 100949364644900102929465414) (lf 15906726117)) (node (node (lf 14564139169) (lf 15301640209) (lf 14564139169) (lf 14564139169)) (lf 66524279119913) (lf 999917878962176150) (lf 17181909208)) (node (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 121510733455517) (lf 3260685))) (node (node (node (lf 303109) (lf 3514795) (lf 303109) (lf 303109)) (lf 102816082665643) (lf 110514274869385) (lf 130307497435301)) (node (node (lf 10403094675) (lf 11274616839) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 12396576851988690042896) (lf 9298226494919463764140)) (node (node (lf 120407194820755) (lf 116559507521576) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559979) (lf 119311441764553) (lf 139104127525053)) (node (node (lf 29140078338083) (lf 123159664394326) (lf 29140078338083) (lf 29140078338083)) (lf 4765294659) (lf 1826911) (lf 3227927))) (node (node (node (lf 13490266249) (lf 3473785) (lf 13490266249) (lf 13490266249)) (lf 4094042157) (lf 120410416439491) (lf 130857387475110)) (node (node (lf 99516339626131) (lf 15033171975) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571364) (lf 14698569923) (lf 17114718415)) (node (node (lf 10805813397) (lf 123157382692916) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 16711950553) (lf 140754603065534)) (node (node (lf 6641602578041397330052) (lf 128657893703776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734412128323) (lf 140202833862815) (lf 3244337))) (node (node (node (lf 1679533) (lf 1106053) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 15906480331) (lf 130307900334251)) (node (node (lf 12282224791) (lf 12080021521) (lf 12282224791) (lf 12282224791)) (lf 105015642841239) (lf 972894631594852500) (lf 17248919729)) (node (node (lf 14966595743) (lf 139650191573046) (lf 14966595743) (lf 14966595743)) (lf 1135011022429913260) (lf 990912328639266970) (lf 3187075)) (node (node (lf 127004935774371) (lf 138555109113976) (lf 127004935774371) (lf 127004935774371)) (lf 7822338331541218279556) (lf 12986944728738600517664) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (lf 101716168335497) (lf 127008023044291) (lf 15369789635)) (node (node (lf 270353) (lf 15436128358) (lf 270353) (lf 270353)) (lf 1450033) (lf 16040730831) (lf 139104127639781)) (node (node (lf 972878684649324680) (lf 15704342545) (lf 972878684649324680) (lf 972878684649324680)) (lf 136901614297269) (lf 1777753) (lf 140754200232120)) (node (node (lf 11208532131) (lf 138551887888456) (lf 11208532131) (lf 11208532131)) (lf 140200551833775) (lf 139103322218709) (lf 3211535))) (node (node (node (lf 1351813) (lf 3195245) (lf 1351813) (lf 1351813)) (lf 129205167038635) (lf 114912455598217) (lf 1062975421309026468)) (node (node (lf 12013723795) (lf 12214255623) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 123709085556937) (lf 69826438291535)) (node (node (lf 981871590655615122) (lf 125355600674856) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276699) (lf 136904298930391) (lf 1153060608667254972)) (node (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (lf 13356277955) (lf 69825498701903) (lf 3359011))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (lf 7315365933) (lf 1053955576194228418) (lf 6913040425)) (node (node (lf 14295474325) (lf 15435874311) (lf 14295474325) (lf 14295474325)) (lf 846777897163456660) (lf 51132995510293) (lf 131407411994799)) (node (node (lf 14832345237) (lf 136351522422836) (lf 14832345237) (lf 14832345237)) (lf 8389107765) (lf 122610379350219) (lf 141304359002361)) (node (node (lf 8412526040113757855876) (lf 126459138850916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55531042086981) (lf 140202699612367) (lf 3391797))) (node (node (node (lf 647185) (lf 11275378728) (lf 647185) (lf 647185)) (lf 7449485359) (lf 14832738501) (lf 131407411765419)) (node (node (lf 118208171532435) (lf 12482723857) (lf 118208171532435) (lf 118208171532435)) (lf 828762948696850582) (lf 52232641372183) (lf 140753462198448)) (node (node (lf 12819095703) (lf 14631256122) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 68725987057749) (lf 3326211)) (node (lf 100617059360931) (lf 1630279) (lf 141302345490653) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 8486466157489704943750) (lf 15504007331)) (node (node (lf 1319057) (lf 16644087928) (lf 1319057) (lf 1319057)) (lf 11879686313) (lf 14966972615) (lf 139104127639725)) (node (node (lf 1270046982769180699) (lf 16912449553) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 12416622761) (lf 53332287348809) (lf 1040491)) (node (node (lf 11476983971) (lf 123159530176596) (lf 11476983971) (lf 11476983971)) (lf 1144019320927797406) (lf 139103053717709) (lf 3326223))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 972888033719779464) (lf 61029808136231)) (node (node (lf 1220629) (lf 13422362631) (lf 1220629) (lf 1220629)) (lf 1387139475112755220) (lf 8265082710607389065360) (lf 13503584176538449985582)) (node (node (lf 6241394717) (lf 138549740404776) (lf 6241394717) (lf 6241394717)) (lf 855787295844221082) (lf 16711885015) (lf 8523735103)) (node (node (lf 125905424130211) (lf 15302606948) (lf 125905424130211) (lf 125905424130211)) (lf 13624729795) (lf 123710025195735) (lf 3227943))) (node (node (node (lf 1286289) (lf 3506557) (lf 1286289) (lf 1286289)) (lf 15906218155) (lf 5436448837) (lf 8121000009)) (node (node (lf 1237015) (lf 16643981319) (lf 1237015) (lf 1237015)) (lf 1396149973103861798) (lf 1531274456545656852) (lf 140203773452463)) (node (node (lf 2214846487) (lf 109963377180726) (lf 2214846487) (lf 2214846487)) (lf 103916399665325) (lf 121510733373595) (lf 141304358969569)) (node (node (lf 30239724216359) (lf 139653278580836) (lf 30239724216359) (lf 30239724216359)) (lf 125907571876035) (lf 8265145767599913156766) (lf 3408183))) (node (node (node (lf 1302673) (lf 12214902838) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 12416376981) (lf 14227767313) (lf 12416376981) (lf 12416376981)) (lf 3825655861) (lf 12617996333166656798742) (lf 140753327751344)) (node (node (lf 1318945) (lf 128655343566906) (lf 1318945) (lf 1318945)) (lf 8523341883) (lf 68725718556749) (lf 3482023)) (node (lf 6715398561535624495238) (lf 47834057990211) (lf 123709890961617) (lf 3162439)))) (node (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (lf 58826892337187) (lf 5436416069) (lf 1876069)) (node (node (lf 1543675923) (lf 17046741118) (lf 1543675923) (lf 1543675923)) (lf 12148170915) (lf 1712209) (lf 16980484301)) (node (node (lf 102814874558611) (lf 98967321215016) (lf 102814874558611) (lf 102814874558611)) (lf 1116994424628740264) (lf 66526963769429) (lf 1711436585126035516)) (node (node (lf 15235113123) (lf 136353669906516) (lf 15235113123) (lf 15235113123)) (lf 1441185969646010400) (lf 9298167940976811344028) (lf 3227925))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 1486230763086635074) (lf 130857387704518)) (node (node (lf 10182981046450943836164) (lf 14362001415) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 103915996995749) (lf 14295916691) (lf 16040943791)) (node (node (lf 10805813403) (lf 109963242962996) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 14564368585) (lf 141304358887615)) (node (node (lf 99517413531813) (lf 16913219708) (lf 99517413531813) (lf 99517413531813)) (lf 15235375299) (lf 123710025162959) (lf 3162411))) (node (node (node (lf 1417349) (lf 3441023) (lf 1417349) (lf 1417349)) (lf 12684992677) (lf 7315497029) (lf 1925227)) (node (node (lf 10256777031044682629126) (lf 17046683655) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 105015777091763) (lf 121510599237781) (lf 16040960177)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (lf 139100906021021) (lf 120410684874907) (lf 17249050849)) (node (node (lf 56628540203047) (lf 139653412798566) (lf 56628540203047) (lf 56628540203047)) (lf 117111747322053) (lf 1843297) (lf 3522871))) (node (node (node (lf 1433735) (lf 14228168788) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 5302214727) (lf 68726792478821)) (node (node (lf 14563860617) (lf 1785873) (lf 14563860617) (lf 14563860617)) (lf 8120639543) (lf 122610110881943) (lf 15168323762)) (node (node (lf 123705863954589) (lf 116561655005256) (lf 123705863954589) (lf 123705863954589)) (lf 8523341871) (lf 139103322218715) (lf 3260681)) (node (lf 1384489) (lf 98531217821735768159698950) (lf 9445746397716005191888) (lf 3457353))))) (node (node (node (node (node (lf 548899) (lf 3342673) (lf 548899) (lf 548899)) (lf 97318121824421) (lf 127008023060679) (lf 9445746396616225063072)) (node (node (lf 927837191354318982) (lf 15301640197) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 14027448523) (lf 16980484331)) (node (node (lf 828750302433935496) (lf 15302008932) (lf 828750302433935496) (lf 828750302433935496)) (lf 8120639529) (lf 972895731106496662) (lf 17181909176)) (node (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (lf 140200551866551) (lf 139103053766861) (lf 3293453))) (node (node (node (lf 565253) (lf 3391845) (lf 565253) (lf 565253)) (lf 129204361732267) (lf 119311039013063) (lf 129757741859012)) (node (node (lf 12013707411) (lf 11275395112) (lf 12013707411) (lf 12013707411)) (lf 12550824099) (lf 14027448525) (lf 1957999)) (node (node (lf 120409073901723) (lf 117659019165736) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559963) (lf 136903762043093) (lf 140754468831452)) (node (node (lf 55528894275619) (lf 125358687682646) (lf 55528894275619) (lf 55528894275619)) (lf 5033730115) (lf 53332690001999) (lf 3277079))) (node (node (node (lf 7379454313395251101828) (lf 3506553) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315267629) (lf 129207314800843) (lf 1071983720075411622)) (node (node (lf 117108525670547) (lf 15033491552) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571348) (lf 14698569875) (lf 17114718383)) (node (node (lf 12684894365) (lf 125356405981236) (lf 12684894365) (lf 12684894365)) (lf 68723570860085) (lf 16711885001) (lf 140754602934462)) (node (node (lf 8412490009117514285188) (lf 136354475212896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042021443) (lf 122610245099727) (lf 3260721))) (node (node (node (lf 918828892453732484) (lf 1187845) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719403) (lf 14027432133) (lf 130307900137643)) (node (node (lf 14429708439) (lf 12080783412) (lf 14429708439) (lf 14429708439)) (lf 105015642742935) (lf 990909030104334484) (lf 15906513073)) (node (node (lf 10671579287) (lf 109963645616186) (lf 10671579287) (lf 10671579287)) (lf 1135011022429913244) (lf 999919527894007962) (lf 3195139)) (node (node (lf 100617059377319) (lf 139654620758136) (lf 100617059377319) (lf 100617059377319)) (lf 8412634141899923931268) (lf 12986944728738332016672) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (lf 101716705222821) (lf 127008023109831) (lf 15369789603)) (node (node (lf 401425) (lf 15704342533) (lf 401425) (lf 401425)) (lf 11215841098488869093392) (lf 13893198023) (lf 130307900350669)) (node (node (lf 972878685320429704) (lf 15704662122) (lf 972878685320429704) (lf 972878685320429704)) (lf 12416639145) (lf 53332287348821) (lf 1040509)) (node (node (lf 11476967587) (lf 139651399532616) (lf 11476967587) (lf 11476967587)) (lf 140200551833759) (lf 123709890928797) (lf 3244303))) (node (node (node (lf 1613957) (lf 3342701) (lf 1613957) (lf 1613957)) (lf 102816082649251) (lf 972891882211819716) (lf 129757741613220)) (node (node (lf 14161207443) (lf 12214919222) (lf 14161207443) (lf 14161207443)) (lf 33538661720085) (lf 14027432137) (lf 69826438291503)) (node (node (lf 981886983818403986) (lf 126455112319016) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015911211163) (lf 15101272279) (lf 139104060407996)) (node (node (lf 88255274378863047984037892) (lf 138552827412566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624713411) (lf 69825498701855) (lf 3391779))) (node (node (node (lf 368669) (lf 3391869) (lf 368669) (lf 368669)) (lf 11879686315) (lf 1053962173398221003) (lf 8121016393)) (node (node (lf 14295670933) (lf 15436144742) (lf 14295670933) (lf 14295670933)) (lf 1499191) (lf 1531274456747122756) (lf 140203773485263)) (node (node (lf 14832607389) (lf 138550545711156) (lf 14832607389) (lf 14832607389)) (lf 8389107757) (lf 122610379350171) (lf 17249067261)) (node (node (lf 1368103) (lf 128658162139236) (lf 1368103) (lf 1368103)) (lf 97926681079912863791333380) (lf 140202699612319) (lf 3424565))) (node (node (node (lf 385055) (lf 12080021509) (lf 385055) (lf 385055)) (lf 3154468903) (lf 15906480325) (lf 129207851638955)) (node (node (lf 118209782145171) (lf 12483436602) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552431766) (lf 1540282755513507910) (lf 130857723101360)) (node (node (lf 14966579351) (lf 123157785346106) (lf 14966579351) (lf 14966579351)) (lf 4228341815) (lf 53332555767837) (lf 3350935)) (node (lf 127005338427555) (lf 47833655337027) (lf 141302345490649) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (lf 828755251310133384) (lf 1646665) (lf 15772442819)) (node (node (lf 1450129) (lf 16912449541) (lf 1450129) (lf 1450129)) (lf 797232803100295312) (lf 16040714439) (lf 16980484325)) (node (node (lf 87421711769747) (lf 16912621692) (lf 87421711769747) (lf 87421711769747)) (lf 136901614280873) (lf 66526963769431) (lf 1040443)) (node (node (lf 12013854883) (lf 125358553464916) (lf 12013854883) (lf 12013854883)) (lf 4228358177) (lf 139103053717661) (lf 3522835))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (lf 837765199746654370) (lf 972891882211819656) (lf 1612349146650951718)) (node (node (lf 46732801122323) (lf 13422878792) (lf 46732801122323) (lf 46732801122323)) (lf 11363464596172608667668) (lf 14430150867) (lf 16040943847)) (node (node (lf 4093878293) (lf 139649252048936) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 123709622493385) (lf 8523604031)) (node (node (lf 99517413499043) (lf 15436824678) (lf 99517413499043) (lf 99517413499043)) (lf 14161600707) (lf 123710025195727) (lf 3309863))) (node (node (node (lf 1417361) (lf 3539325) (lf 1417361) (lf 1417361)) (lf 11879686309) (lf 6241787981) (lf 8120999977)) (node (node (lf 47832446984211) (lf 16644104312) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973103861782) (lf 12544200349672429617172) (lf 9372022478413690945710)) (node (node (lf 4228128799) (lf 117659958689846) (lf 4228128799) (lf 4228128799)) (lf 103916399665309) (lf 122610245066955) (lf 17249067233)) (node (node (lf 56628540153895) (lf 128658296356966) (lf 56628540153895) (lf 56628540153895)) (lf 117111747289283) (lf 9371954918371161129118) (lf 3424567))) (node (node (node (lf 1433745) (lf 12482723845) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 5436465223) (lf 1062978719843958954)) (node (node (lf 14563860629) (lf 14228267092) (lf 14563860629) (lf 14563860629)) (lf 31339772813353) (lf 1540282755446259734) (lf 1859795)) (node (node (lf 6509830175) (lf 136351925076026) (lf 6509830175) (lf 6509830175)) (lf 4228309039) (lf 12839492372788570325020) (lf 3514795)) (node (lf 8486285992611741450374) (lf 56630687883331) (lf 141302345474265) (lf 3227975)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (lf 10994520702001000833058) (lf 99135164195684672269221896) (lf 1603340847750348836)) (node (node (lf 1812127763) (lf 1187847) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 53331750412365) (lf 16980484269)) (node (node (lf 120407060603027) (lf 100066832859176) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 66526426865737) (lf 141304224653533)) (node (node (lf 8338730055520019054755) (lf 138552693194836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1441185969377509408) (lf 9298167940976811278492) (lf 3277077))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (lf 3288703019) (lf 120410416455883) (lf 130857387704486)) (node (node (lf 10537312403) (lf 14362402902) (lf 10537312403) (lf 10537312403)) (lf 99517816152213) (lf 14698602707) (lf 17114718439)) (node (node (lf 10537361557) (lf 116560312827956) (lf 10537361557) (lf 10537361557)) (lf 4094124085) (lf 16711885013) (lf 141304358756543)) (node (node (lf 125905692598437) (lf 17047437438) (lf 125905692598437) (lf 125905692598437)) (lf 8338874188302428700867) (lf 140202833862871) (lf 3195179))) (node (node (node (lf 1679493) (lf 3539327) (lf 1679493) (lf 1679493)) (lf 15906218149) (lf 14027432139) (lf 13355938164705535279146)) (node (node (lf 10671546515) (lf 17046757502) (lf 10671546515) (lf 10671546515)) (lf 105015777091735) (lf 121510330671253) (lf 17248936145)) (node (node (lf 10805829787) (lf 128655075131446) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 999920078253867210) (lf 17249018081)) (node (node (lf 88859811084653856798556166) (lf 136355146301546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125907840344261) (lf 53332690051105) (lf 3391803))) (node (node (node (lf 1695879) (lf 14362386518) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 6375989319) (lf 68726792429645)) (node (node (lf 14564139159) (lf 1786001) (lf 14564139159) (lf 14564139159)) (lf 66524279136297) (lf 118211661586583) (lf 2039929)) (node (node (lf 15100813471) (lf 117661166649416) (lf 15100813471) (lf 15100813471)) (lf 8523341855) (lf 123709890977949) (lf 3178765)) (node (lf 26940786663461) (lf 118210990497987) (lf 8302034753247350751392) (lf 3195211))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375445) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716705222823) (lf 118211393151171) (lf 15504023779)) (node (node (lf 1187857) (lf 15301910628) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 14027448519) (lf 15906726093)) (node (node (lf 972865490509791368) (lf 15435874321) (lf 972865490509791368) (lf 972865490509791368)) (lf 101717107974313) (lf 999917878962077846) (lf 140754200232120)) (node (node (lf 2886000675) (lf 128656283091016) (lf 2886000675) (lf 2886000675)) (lf 140200551866543) (lf 139103053766813) (lf 3326221))) (node (node (node (lf 1122437) (lf 3457383) (lf 1122437) (lf 1122437)) (lf 102815948431523) (lf 114912455614601) (lf 129757741858980)) (node (node (lf 14161191059) (lf 12080021511) (lf 14161191059) (lf 14161191059)) (lf 12550824083) (lf 14027448521) (lf 69826438324327)) (node (node (lf 120409073868947) (lf 14631108648) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648923) (lf 14564384981) (lf 140754468831420)) (node (node (lf 29140078370853) (lf 126458199326806) (lf 29140078370853) (lf 29140078370853)) (lf 5033746499) (lf 69825498701911) (lf 3195163))) (node (node (node (lf 237585) (lf 3539321) (lf 237585) (lf 237585)) (lf 4094009381) (lf 129207314768067) (lf 8121016421)) (node (node (lf 117110136283283) (lf 15301640199) (lf 117110136283283) (lf 117110136283283)) (lf 828761849185206420) (lf 8043744303020015894674) (lf 140203773485287)) (node (node (lf 14832378013) (lf 126455917625396) (lf 14832378013) (lf 14832378013)) (lf 4094074925) (lf 9150593986187843240136) (lf 1153061708313116862)) (node (node (lf 8412526037914533249156) (lf 138553498501216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 46734412161093) (lf 140202699612375) (lf 3309873))) (node (node (node (lf 253969) (lf 1089553) (lf 253969) (lf 253969)) (lf 3288719399) (lf 14832771277) (lf 131407411962059)) (node (node (lf 14429905047) (lf 12214255633) (lf 14429905047) (lf 14429905047)) (lf 855785096552530086) (lf 990910679573102740) (lf 17248690353)) (node (node (lf 12819095707) (lf 116560715481146) (lf 12819095707) (lf 12819095707)) (lf 1135011022429847708) (lf 1810525) (lf 3219847)) (node (node (lf 127005338443943) (lf 139654889193596) (lf 127005338443943) (lf 127005338443943)) (lf 8412670172895966150788) (lf 12986944727638820388896) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (lf 97318121808009) (lf 7896134315035445444742) (lf 15772475619)) (node (node (lf 663569) (lf 15704563818) (lf 663569) (lf 663569)) (lf 11879702701) (lf 14966972619) (lf 130307900350637)) (node (node (lf 972878685320413320) (lf 16643981329) (lf 972878685320413320) (lf 972878685320413320)) (lf 136901614297257) (lf 48934106603593) (lf 1024107)) (node (node (lf 12013838499) (lf 117661971955796) (lf 12013838499) (lf 12013838499)) (lf 860289795624386718) (lf 139103322218701) (lf 3260687))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (lf 129204361715875) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 12013756563) (lf 12482723847) (lf 12013756563) (lf 12013756563)) (lf 1387141674337476644) (lf 15101206733) (lf 13503584176538450182190)) (node (node (lf 1286173) (lf 128654135607336) (lf 1286173) (lf 1286173)) (lf 102816351084699) (lf 136903762043081) (lf 1153060608667254972)) (node (node (lf 95119098552483) (lf 139652339056726) (lf 95119098552483) (lf 95119098552483)) (lf 14161584323) (lf 69825364418639) (lf 3227941))) (node (node (node (lf 630829) (lf 3416479) (lf 630829) (lf 630829)) (lf 11611234469) (lf 1679437) (lf 8121016361)) (node (node (lf 117110136348821) (lf 15704342535) (lf 117110136348821) (lf 117110136348821)) (lf 34638307581975) (lf 1531274456747122708) (lf 140203773485231)) (node (node (lf 8117414157133615939732) (lf 139650057355316) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107741) (lf 121510733439179) (lf 141304359002337)) (node (node (lf 30239321546787) (lf 136354743648356) (lf 30239321546787) (lf 30239321546787)) (lf 112713432342723) (lf 140202699579599) (lf 3506485))) (node (node (node (lf 647199) (lf 12080685108) (lf 647199) (lf 647199)) (lf 4228243495) (lf 15906611405) (lf 1071986469458690250)) (node (node (lf 118209782210711) (lf 13422362641) (lf 118209782210711) (lf 118209782210711)) (lf 855784546461073558) (lf 1540282755513507862) (lf 1153052362329948336)) (node (node (lf 14966841503) (lf 125356808634426) (lf 14966841503) (lf 14966841503)) (lf 4228341807) (lf 68725987057741) (lf 3416479)) (node (lf 127005875298467) (lf 47834058006599) (lf 123710025179297) (lf 3391811)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (lf 828759099802173576) (lf 44535120453701) (lf 15772442787)) (node (node (lf 1712273) (lf 16912523388) (lf 1712273) (lf 1712273)) (lf 12282405043) (lf 16040845519) (lf 15906676941)) (node (node (lf 102815008792731) (lf 17046683665) (lf 102815008792731) (lf 102815008792731)) (lf 16711622837) (lf 66526426882121) (lf 876603)) (node (node (lf 15235080355) (lf 126458065109076) (lf 15235080355) (lf 15235080355)) (lf 4094042145) (lf 9298167940976811344076) (lf 3178773))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 972891882211803272) (lf 131407143526599)) (node (node (lf 46732801187861) (lf 14227767303) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447603) (lf 14698586323) (lf 17114718443)) (node (node (lf 6241361941) (lf 100067638165556) (lf 6241361941) (lf 6241361941)) (lf 846779546229620890) (lf 15101272277) (lf 1720444884026638398)) (node (node (lf 125905692565667) (lf 15705260138) (lf 125905692565667) (lf 125905692565667)) (lf 15235342531) (lf 140202833862875) (lf 3424553))) (node (node (node (lf 1679505) (lf 3359103) (lf 1679505) (lf 1679505)) (lf 12685025453) (lf 7315529805) (lf 6778593321)) (node (node (lf 47832447049751) (lf 16912449543) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501730326) (lf 121510330785941) (lf 17248936173)) (node (node (lf 2080595991) (lf 14631223350) (lf 2080595991) (lf 2080595991)) (lf 139100906021045) (lf 122610245066907) (lf 17249050873)) (node (node (lf 30239724199971) (lf 136354877866086) (lf 30239724199971) (lf 30239724199971)) (lf 125907840311491) (lf 9371954918370892693662) (lf 3473719))) (node (node (node (lf 1695889) (lf 12483338298) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 6376005711) (lf 1071985919098699946)) (node (node (lf 12416458903) (lf 14362001425) (lf 12416458903) (lf 12416458903)) (lf 66524279136309) (lf 119311441748167) (lf 1859763)) (node (node (lf 6509830173) (lf 138550948364346) (lf 6509830173) (lf 6509830173)) (lf 4228309023) (lf 123709890978005) (lf 3547567)) (node (lf 8486322021408760414342) (lf 56630687948871) (lf 141302345474257) (lf 3260743)))) (node (node (node (node (lf 73733) (lf 3440993) (lf 73733) (lf 73733)) (lf 10994736881380318609451) (lf 114912455614661) (lf 130307497681093)) (node (node (lf 1234000593027235859) (lf 1105937) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12550856883) (lf 53331750412361) (lf 139104127590605)) (node (node (lf 120409073885339) (lf 102265856147496) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455803985946) (lf 66526963769417) (lf 141304224653501)) (node (node (lf 1351717) (lf 139652204838996) (lf 1351717) (lf 1351717)) (lf 1441184869865881632) (lf 9298154428528259072156) (lf 3162391))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (lf 4094009387) (lf 120410282221763) (lf 1071983720075411622)) (node (node (lf 12147925139) (lf 1785863) (lf 12147925139) (lf 12147925139)) (lf 103916265447573) (lf 14430134467) (lf 16040911055)) (node (node (lf 12684861595) (lf 117659824472116) (lf 12684861595) (lf 12684861595)) (lf 4094124077) (lf 136904298930377) (lf 140203773386943)) (node (node (lf 125906229469349) (lf 125359358771296) (lf 125906229469349) (lf 125906229469349)) (lf 1613893) (lf 123710025162911) (lf 3178801))) (node (node (node (lf 1417373) (lf 1105925) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 13758980293) (lf 131407546245323)) (node (node (lf 12282159251) (lf 11274616849) (lf 12282159251) (lf 12282159251)) (lf 101717107859607) (lf 990910679573217476) (lf 17248936113)) (node (node (lf 10805829783) (lf 136351656640566) (lf 10805829783) (lf 10805829783)) (lf 139100905971869) (lf 999920078253867162) (lf 1157564759124410592)) (node (node (lf 96218610196643) (lf 138554169589866) (lf 96218610196643) (lf 96218610196643)) (lf 125908377215173) (lf 53332690018337) (lf 3350935))) (node (node (node (lf 1433759) (lf 1785861) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 7449731143) (lf 68726792429613)) (node (node (lf 14563844233) (lf 15033171985) (lf 14563844233) (lf 14563844233)) (lf 3825639465) (lf 122609976533143) (lf 206716306915384)) (node (node (lf 15100813469) (lf 14631370824) (lf 15100813469) (lf 15100813469)) (lf 69823216672815) (lf 121510733455565) (lf 3195149)) (node (lf 2751782949) (lf 127007083520195) (lf 9445746397716005191840) (lf 3440975))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee2561c5c5088a1592560c6a100c92afe35e8742957b102c2844abb909e213255cc4b50a092ade2978702956b1d4c3814ab38b921422556c4b715592ac655382ae955f111c2b24aad8aee157a555c5d10d8a0212554c2b3154f1f2c3b78aa5907a1bfa551c297060e0baa550c77510192a7e4068a9d90461f3a54dc84f10112a6618a8708952f11bc2ce4a95837e0842549c85910ad2a462e38508951f0a8c150801a8f6720e43d94a8d804600841594a83880a2a0a545c3df086d2a263458726950f204c420885a950b101432047f590721fd2541c4b50a461412540c6bd0de1293e52787ca94ff0a5c18582ea94fb14ac53dc75d0e0529e6202852f0c821bd42824a778ea629d62a1870694d31184534426584ca0872539c6290c4e11b434c806494e318a4313846d07c5295624a8a5494df1b4c24a808494db08cc33b4a618d6a19da52ac287010928ee3a887408e57184c00d43258e56270c38789c70e26272452a8a0d1476298452a872b13861c4c4e4870f138e26c448088c511060d6c1ac8065064a158421e8a630e910c9639589c31476298438989c9064a1d22535c22d067128ee39589c30e1e271c38989c9120226c453088c514760e1c5244a618e56270c38989c9118a24044d88a610d8a28ea530ca550e56270c38989c90e1e271c4d88901118a298439d8a6309221584192872894d3118c3924a678df20c9c2af4a618e56270c38989c90e1e297c4e34a558e56270c38989c90e1e271c4d88901118a220c2c2858700ca0d6452a8a6314ce29843a24a6794761534532c2230669298e1c483870109298639589c30e1e271c389874d1391295652a82a7118a220c152801b0df21cac4e189b10e1e271c38989c90b96110c2b2832b14bf1d343a24a558e56270c38789c71362161448088830b0e01941ac871313922954198825314bb1d343934a5b899a0fac1df83bc94ab1cac4e189b112021c4c4e488c507120e1c0428a3b14a9296630986fa94af183437d4a558e1e271c38989c914a71d34528c6c30e81293e427883c949b035c06a8a4a904f20dc4134a4b83b2076c500ca01000d287e3a687408e57287c39589c894931d343a14a47899a290e1df8624944f02ac37d4a25871217443a44a2189761bea50fca43138e287c5108231046608ac48088c51106289c4d88447088a1104512801b010a019409382a70b0e2912395c9011442287c11588831486271c523835b00ca11843a6872a948f290c4e38a21143e19943968a21143e290c52389c69487287c5108231046608ac48088c511061c344e489b1088e11142208a25003602140328a43024e0a9c1c4814d0665291e115890111061184032858713612916199816f0abd290e50f8a21046208cc48088c511061c344e489b1088e28ec00d8a41824e157a395ca21143e19ac33282311482271c3958323144e1d0c4e44a419202231438689c9136228ec3a04a1f944208cc4628883143e28944d84a3f83aa0b4a519c4ef099e28b6519880e943f2884118822b120223144418a2d143e272438689c713620494093811f010a286c50580650cde161424b855c943f28b4510823104562404462888313620494093811f1476287c50d80650aba28f6237866e945b28b42b289b0945b28841188233045626c448088c51106158c51d89c90e1a271c516858700c928ee2e685cb010928e63b787cb056128de30786fa94671de44034a17800e06ac50b4a2d8b0a158c512c4c50986006a510c9011106288451286f50dee0cdc5168a3313921c344e389b106b60d642b18a358b0a0192519ca2d1442289437b83390dea24044628389070e02144d885cb0ac928b65108a250dee0cdc19c8901118a289c4e48389070e021422289b0944b23144808a25139228cc50f86771442220c51689b1088a02141c38a2b067128ce51289c914422314441838906721be415282a7003628b44d885cd0ac928c61ad8a0a944b288448088c511061c344e389b1144a111c513833714570a94153801a944f1c344e3835b144d289633a8a0b06b6161c19b86f90ac5288648088c51106288409f89b1024a049c50d8a23143e27243868a27138e282c5124a238ce219dc12f846300c928865118883118a286c51582a5003626c448088c51106049408f8a1d088e282c33b89c70e1a2882515c883118a286c480833102ce28ac338867708c628b400d89b1023e1114032808504ba28be141819c945b111c4d84a2b82ce24044628883050e021436684911392289438689c71362047c5054a29839a067c0ce4a279202220c38689c713620d642208064944b231444186750c2a185c00d8a23824e26c2510c9c9143f1b3c36680848f171e2c3bfc0510ecf1d9c3bf47618ec2001a50ec615088e19d250dc6150c2e006a50cc007142f01443b088490ef9285642c87d094271d2c3a04a0f941e1e22508c69d00c9283e4248800941b1d343944a0b8d261a440324a09888a172c2ae4a078dee27d2502c4050a01280e22183bc940301c43b2884b0f1527fe3c5807093fb1dc442849fb87620eb433749f983c619024fbc0e70a0927d60f4864093e7033427149f185f61bfa48ec305123927be4f789a30a3e25f24f7c5150a2e26024f6c2fb060224da4f5c9a50a2a26fa4f4c9e913d6263c28a899293d7146c28889a293d3266c4d5850d1389) (ReplayFast.packedGroup 6 0x239439588e90546006c59d8a5b907620f43bc876f101e202452d84ec8e57244447282f70a1a168c2b3872a97c313d457088f51222151c47c89010a1a168c2b3829b0542239447482f70e571cac37f4bdd8ace1d2c5d28bdb8dee23d447c89010a1a01d44508545163e0c4418c88f117b22f6c0f98bdd120a2f7e34a862697bb2f3c1e48909099a190440383eb16312f6e47886f711f223d403b88a110d200640ca840f14e219044828bcf12112f6602a8869031e070a5ebc81710461f623b1cbc100e601dc27a85d30a9a2b842d185670ec52f5608080fd01612f4e00a80170c312f2e3038b848ec71bec3b189110e962f2c51b860717a32df44824bcb91ea23e4480850d114221a44848bcb0c16183400d854511e20fc4276880f0ef2201c26780b3016203f43824bcb921223d447c850d120a2f3c5e588f0979f0fc41e484ed145a13325e5c09701222e8c1db83b108612e8e04b809100ee228402b886908260f9c2184a338e96192c5d187048ec723d447c89010a1a025404886fd0a8e1cac59d86ff11ca0bc418282fb11c223a410c8217037e07a45df472b8a1a025c048883b107a1de43b7880f101213b43b184cc8bd3228443486110e5513d647a88f90ace024c04885e909ea28cc488851117961bfc41e876f1012133c0598106979b181c37d4bcb812602445e4c2f102192f1e37886f30d7a1a545dfc90916d3191c4824ae191ea23e451989110a2213d42b380930122043408382f1016620fe5b486fe8ee31dc441f4a33946617ac3814a3380ee01cc02b80530bae16843bac74b0e0513d647a85a30ace01dc039805700a61dd448085d70b4228cc488874b09e928ce47c850d01a628cc27780b3101e2f1c3bc88e510762cea3bac0d311ea23e42d18567012602443ba89110a2213bc519880f01661de441d8b9d021d1dd647a85670b4617ac27acae101260244029886909ea037c18880d1021d13d606988f511f2025c049809100e6228447480f1002a028405480ab021e0bc418c88e117921f643ba881709de13d428783eb177d2f2603a805505ae0b540ea836b06f20db4484891911da1d0c19c86c7046d2b86049809115c22f1c4888317021d2f1e06988f9012e024c048851109de203c3bc8807099a0efc087831311c219645e2c43711e12b8606988f900e6228405980a101e22b84488851114652f0e58a883a9783152447e4bbf886a23c25dec3bb08912eee1e484cc97730254048830f16c12ede2b385e0976b0cec3964bb3862a1c125d8c5a712312ebe3238908975b07bc3224bab83de19025b3c0970122195c5b34ba98af61ca25d3c44b0ac91fae3a68724856b2a9c15a47778eee1faa5d2c74b0e092e8e18c88e097430c2c14b82c2973f0254048830f04312e7617886fe973707f41cc4b998126024403988a1019a0b1c082829d052e03c25cbc6790e592e5614d829d00352e4e3ab870497231c3c48a4b8f812e02543ab86f296fb2df4484890d0c362e365c28b8b8e2624625c4c0070f621d964258764970f025c048840508611e2e3c58070970b025c04a805700aa1af45ba8b838d461bb2123c24704820e7a5c0c31504312dfe2c088fc96fb191c32489110a8a23c25bdc33d07352de62bd88fc96ef0c0419e82ae96eb025c04a874d15012dce2e388fc8efb1df40284b71812e02543794b6f8ca623c23b1c3eb077e10c23b0c7630ec12db62d988fc96d70fc42764b69908a2a842674b67886223c2561c4bd15850d961d6845f07cd0d8e1b2805f06c52d9625b855e96c71ca4393859514212d860f4821696bf11a4232862496bb1b040f6863c966f103459b4b5b88de01942c886a296b311ac1f14b578032102c31d86410d8207ca5aac46b07cd2d4e36086f096a31af44844b4f807600fc28488bc969b015402b80970d461bca5a5c02b005a21e43288b498cae222c4438b478c0e18a25a2cb45130a195c4964b458c92192c4904b438a0610942844a358b0e28d25a0c6c3094e1bc259fc4030c752cf637a84e29573149c55c4b3b86021bfa59cc4b1086920de0f082ea8ff720dc3fd4b378d7e18ea59ac299146d2cce0e68644966307bc1754b2f87d61912596c3df09cd2cae35e863c965318f41b68b27839a0b4a592c26b07392c8e54d883c9643096c0324b1f862e1c1258ec60f0c752c6e54d84d496331de440784ec962f1adc51d4a87950e13b2409c84110252c5642c880e96270c5c3844b11862e2c3e2998708961b12c45454b0b896e1bea584c6090df52aa6011802115512c1e0df8b058c121e4e34186268edb01c43b6879296071bdc3384adf897a2b7a40ec809109e2072580c3ab08212bfe185870895fb0d5c3964afb824e0ce257cc69700c92bde34186ec8f6f21043db4af587be1892508c69b142127f64fe87cc95e70a7c1994af183d218f2577c29f070a0cca576c4950de12bae2e786d10e812ba63038ae7880a18ea572c1e915452aae3a18aab0e892b8e14180848ee31dc440f4ae186161c1a3f1c7e30f97213c3e54adf8b66140a412c84f10492b76202850695b71a9c31a47e18fa221643f04ad98ee220fa56bc16f072609fc19b4ad5907e21043f24ad382de0e4a568c29906651e9e42587a6959f0d5c1994acd853e0ba2565c02500421342564c30b0e092b1e0df8626958b0f8403247b9852e0c2c17447738ee6)) (q (ReplayFast.packedGroup 6 0x30ae30784470aca30641978a60984f17d457bc097012a1ad457b473b91fa17d4307805300ae2e342d084b70df613d403a80730d8e1d043a4873b05b60e3a60dc53915152e3627a809701262e34478853f18352e3629584f50bea23f4274807500aa228403b84150d6a2e32610c5430c05202e420880a971b183c31d840f0032130c22386770aca08d4515c32f0df5286e36387408beb17d448687d11721202660888ec8fa31d5c38145f58fa2014c02b88090bea14f42d048098fa2025c04a86f10d7a2f9a3e8c90d171e2e32295c8f90fa22444299852a8bd314bc32488f08a571f44488852b0eae1f4438189108a5717a43e8891111f2014c02b85250a5616822f4c9150bd22fd447e84f511f212f42808869114228ac1d9856506561dbc5e245e991fa13d447c84bd0a0630842808097012a01d4039805500a621a4450807700ae038437d88090bd2286c1db812908222a2c3518c2718531b543764c278fa2244439d87029013202437d4c258e760e3a611c39b0fc20b52336c66d0ac9308627a87d11222025c049805300ae168460dc75d0c05202650d83b7174d1f4647c87d11011203e291880e982b24042bb88f497bb194c4824b6f81ce140a404cb6f17cd1f4647c8c1516de246447e857b120223a425e84f5101214240698c1b0b0223d428d82fb0dfe20ec42c87d105a91f6e3f687da90132dbc610890911fa15ec480858111ea146c03a80770ace2f8c36a868505f61bfc41e884f1012133432383bf17ba2412610c8fd097a13d403a805510d2228403b80570816308c37d8a2b1832159422586850d6a19c40cc8234982b23f447c84bd09ea30842848503182a102c54786fb184718dc5f14c1591fa12f427a88a100ee14c420883b71829308607388f896df2dbc5e3c74d178d2dbe5b784f5012e024c3aa86030e8214a435e8a05940a23c25b7c05300ae2dbc2d04c1d802e02a45d34b6f812e025460f89090d7a1bb460e860f0c761a0c2028b6f120930765c286071839307e323864d120a23c42918c00983b23f425e86fb09ea01d403986bd0e921d0431e873b05c20e3a60dc37911d11dbe27a876f0e8930660398053182f02bc0944c158766159460a86fa951f21a44508a8e982b01cc029829f054604a2609c2970df5304614f86fa981f21a44508b950df530363a686bd0e81302e04b8091114201dc21a843707a2104a604c411002e00641db8c0785521bea52dc097012a01d403b8be314b61bca602c097012a19e433d86ed0d6a2432600c64d1801300e14c8b0898032a2c4784bff85c61bea545c09701222a2a591cb2309992ff614e86fa971f1a545c74a9d896a1402406c80d153a0ac25fdc0150032131a5fcc2d5149a0b4a3c6c78d00e12fde069810497e71bc43268b5097df1a5452e4bc7812e02545e34aef8c9a2dd44844a058c9a2422410c82310411cee39d88fc901f12d4502473b8eaa1cea3bcc80f12111cee48a876f09ea228402b805310d2168425b873b0df628ac1958565088e2fb239dc05300ae168425b89010ede0e14474873b06d613d404b80911476244417d87790dfe142c28a851f11f223c42808405086e24241ef8b688ef3245417d805300ae16845f6883b0ef21f4437b84b709ea228402a805310d2286c09385650cda0cdc1b480c715de02c25f4c017024e2e9a5ccc2af033e18a23b7c4f50e9a1dbc48a4b738d6e1d22577c0d305a92b8637c8447143a0cbc2b2484d87b21892407c60712091dbe3a486b717d917ae188870889eb2fa448a8ae116e623e427a85a30ace01dc03a8073114201544348bef0bd61cf439c87511202174c4888515096e152c2a68aef11d20bec37f883b107a1de43b7880f109a2e64066871111da0a6419c86fb033608dc50d84ef01a602c25ccc91500aa014c472836906961c6c38787110cf22434476866f0dee0cca577c5a317d22b845f78751122217ac4808b7300e601dc2e9854d09ea12dc39c873d1732245402a805306122bba5ccc91511f2145402a8053173220ec3bc880f17e62bbe1b48aef17eb1c444764bf3852e0ba45f8c0d309dd2e6647c8515012e0254450805700aa21a437f8b3b0dda0c1447288e1052e2e6417486fb037e037c50d86a297df2b845f48097012a1bc435b891517db1c3c4864beb8a7a1c0a5f4cb7309ea01dc03985810b16174a5b9cb7315c32b845f3c915178b1c3448c4b8b812e02443298bc495e7024c04880e706220432570c4f500ee01cc2c0858b0ba9167e06382c889eb015c02984f50b3e16f42e385988b3f167c47a85a300ae014c48c8ae1120216642a68b8b10af1a1404b809501222f8c35286b50de6242439087571222146c57988570ef220ec37f86470c9e0bc4180890511c223945f2c1bf04312bce39b871506d60de44768af311d12e2e5c5890c97c7025c04a86f10e3a1bb25f0c097012a1d5c3784bdd8c1218925e0c09701221014297843496db14bc3844ae196da13d23eac8410fa9296e34286d48ec7183c33745d981ce04322cfc4f500ae014c2d085b30b3d13d603b807309ea24642eb85d90af61cae386891489eb015c02984f50b4216dc2cf44f580e601dc27a85d30a9623d447c89010a1a2b845e085a30ace228443487630dee2f74488854717c21cac14e801b14b61bfc14b82fb11d11cae48886f70a1a168c2b388a110d2) (ReplayFast.packedGroup 6 0x208a40dc86f1035205e44588168fff221c3ff47fd90d61ff23fbc8770fed1fbe44087ee810b21a404247ed90d21fb23efc8670fbd00e60138038805f218401747dd803a1f72022c02b18dd00c60138044803f0224018801e810b218c042401380260212008c0110109003e0078084803722f400d48599172006a427c8ad0035212e46c801a9093231400d483991aa006a418c8dd003520ae468801a904722d400d481b9152006a40bc8cd00351ffe464801a8ffb229400d47f79162006a3f7c8c100351fb6450801a8fbf227c00d407b80f6006a03cc079003500fe01f801a807b00f400d40398072006a017c02f00351f7642f801a80fb01f400d403b8076006a028c7df00a1001e3ef800680e3206c038478390621e0a3b5c8310ed51f1641887f68f7b20c43e2477b90621dea3b4c8390ed11ebe41c87ae8f4720e43d1479b90721e6a3ddc84b10551eb642587fc8f57212c3de479990961e623cfc8490f751e56424879e8753213c1d44189909e06223c8c84f0fb91e1e42c8786813f1fb404f478f9046205a241c7ff09050ea63f783a883131eb40c447878f56062204fc795013d01c63c880708f071e3c03840518f0e01423c0c78100a11dae3c18050800f1dac00347698ed2001a536c61714d931a6308862496af004c5ab4a4d80662932525c0351495312601f8c48983b131460e4be9898a2fa2627c609190d2d3604a8b4c8e170c643854c47807e311a5aec2a1189d2cee18c8c68959f0a645674aa98c262d72537c2f71551298628a8b3a87f700fc53740db8066036a1fcc60f14c10a36046828c8177008405d41ad804606b206cc03301b1077601a81dc879b00dc1fd4041806e0fe2012c0250799007e00f80408947023c25140b9804202e2637c24f18dd11a604b846895e714cc5794b01807e2c025acc02d16b12d560168b54882700fc209440f807e103a208c03f0821011601c80448967025c25940d18052034214ac0950529099611e826494ab00fc52a41f3807a07ca078c03b01e10f8e01683e2839700ac0e54181812606020fbc03d03ed07e601e81f883eb00f40fa43e7805a0f9a1f2c02d07c90fa601683e8839300ac0e441c5805607120e3c02b038d070e01581c29843117c6104365805a0d92650c14d0b42327e0318368993b11142ae4c9b8d0a1c9a64cc4450cdd325e375848b0de53256222860f0d9219ba649c60f0c8932460218434991f12f428048418086043a3e6c8410f9932363038c8b837a189a414c84f105132261ee862c990f1a34337845f0c4932160b4833299071a1c34480649903282c3934c7f84560cc23c4c78900e131f6129823698f716f43a24c798c660b4a63bc27304e20b4a63acc610c591e16028881b0f0931ce55d88108ecb1d94003476780a21d9c3e04b0396060cc2638c26904ce0b4a3f8c80310961fc2385c5450e1531be0c681c898db010c0824c6b87d618ea634c0430a8a0432633c5450e11283e507807098cb08cc1984c63867631860cf82ae98bf0f4c3124c5d833e084262dc5c70e91316625e86fa82e304940b84c578c9a25ea62ac3dd0c49314e19c8331027e288a57cc69915f11efe03887890f7d1fce42487f298a307a41734c4f83de0bba626c4b70b021ca45b28c4b8aba097c09f8a6900c92eae3098baa9893103c24384950dd9311e1c18a54988b16542c980649883163c2c88064987716942f2847509d930be030806306c12d3e28684cc94e329c4555c02d0c5111a623484b28bd32d3c46085e894c70db416945e9987617a43a88aab18761d4455b85e914c61b1413c87410b7a30ba531c5e9187631043a88ab7010a17440b58a63097e10442998506981306cc3134a638ea217440b5838d0bd230ec5318c41156e30242848411076e1bec6228a5d056e1c12622c6950e0a0c54621cb45139630d64c1865112552d3e61d85e90ea213a42e384bd0e8a1d0458b8b4f0d8a02140b3816b0abe159428485851869310661d85e90ea21af460687030e86174427c864315c700f45714c3f8d8a30f61c387429877173c5294c3985221b143784c37805200b42714c358766112a619c8c1010930c612b8360985f1bac378869b096517a63a88095012e2e3c48286f10ea21af448485e90e0530ae46a8084984f05ac2844c09981214221dcc55f0ac20ee42254c25827e158a3c4c8490f1130861d6844a97c700a40a48a1097b712dc4dd4bb1805200b42724b8d92122e3448c8ae1120a17d448884f5012e025403a80730caa238435e8b850de21d24307863d03d230925c6c72b15c313d45708909181a2f8c48c86b516d31c4c4864ae18bea296e5b48910946701c406c878f10621e9242bc38505dd1cee0598bf68beb1cec2fa8909171e2414519873b0eae17d452d473b8e7614f439589190edf1d44381473b89ea025c049805300ae16843ae8c208beb17d427a873b0ede1d2c50d476f8bea23f439d876f0aa216045c689010a5623d448c85a710ad1dbe47e873b0b02309c5c689010bea183c29584e909ea159c37d8c2b088e159460c8ae106561c743b787030e0a2ec45ed4c2b8c1e13a443488a100ee015c1f38c2f012e02442a28436972b21a44508b948e772e342fa860f11fa14ac27a805300ae24542d084b70df630ac61885390e121cec5e24c318c1e13a44508077185f103c616c6b50c75))) (q (q (ReplayFast.packedGroup 6 0x11f40ad89fe9bbf0b5413782d69bbb0fb42784ac589c2138c0a68ac49bb7010c2194caf8dee32ba6d1c3db1b45376600880130075375e35a863c9bab00a401684e694f7150c53d4dd387c21892440c57b11fa22046204dd18eb61c926e7c51109dd373628884ef1b972f0c37f4dc58a8637126e4c4b70aee13826e3c3b3091a103a6e2c7590e05370e29f87028b7716fc2dd8d169b7f0efc05984d095831a7c5604dbb9b7e36ea6e0c029005a21ec2c584e69b7f024c04b84f50c0936f625a84e09b77024c04b86029b7300dc01984f09b6f01444024db58a6a15dc25b8d56984b30946a54db3877e2d3a6d8c50d09d936be2b38bb49aa30eb422f83e4984b35446124dab8c1a06dc3134cfb81a607fc16b4c258e2a30944f387570e2a279465d871513ce36ac38a89c9126a27946d78cfa9b571c5449a89e50606279c4e4865513a61a546d58daf907a1f2c5bb819f1a7236b638b89e09b571bfc28f864f1b5326346b989da826f05dc09b85e29b4f0f7c6d14da5816613926d1c4b50a46137a6d0c09b01b5367e29384e09b3b12dc2c084e093fb27f41584d9b896a12dc6664d998a7a1c22587c311161d365e1888c668bd714f42f54d8f9b1e15726cac6830c49344644f86749a1f13146874cfb99f6146c68889e897bf181c5ef4d938542364630b86fa94af0a8452b4d8f82d2158a6c6c1f10c79362e2f284550bc536260f886449b07360c37f4d878c9e27626c2c69d0e59360e422882119b13606345872c9aff344c4ff4d7d8d1618aa6bdc659116535e622e84b291cb239400780130022206a6bbc515135d35d62b589909ae7181c57a4157896a138a088c147021d02760ab809d022135c60ad85a513fd35be32589da9adb00443fe4a6f802220e2438ca6f10e135ae3cd80ba99ff15bc67f4d698176359e04d84ee9acb02cc2704d63893e17926b0c3df0c59357e073810a9abb12dc2704d5b8cb223ba6acc60f0c79355e1ef84de86870abc1a18d55834228626a9c3d909bd30966128d51863a2f3a6a7c0b5099d353623f84ec9a8f1e246a389fe984b30946a5c715129d352639487270d4228d26a3c77d07861d926a2c5a709dd309661287151391350e303860913821a9c4e14c25984a350638a89e69a7f1e244ff878d0ed21df468983c29a7b064c11a4c25984a1e8c38a871713c224d469e89e5063a335c44d89190992263432b89d315121a2c3048c2f0e4a28d4128825b143a0f8c3154d3d8e2a1c5c4f089350606146c37f883d0f9622b45bb89d31a77067c69cc68b1a6f18243134d3586da258a406c80d099d34ce32789da9a630a8415188309a5f039c696c531080a1412695c1ef081a345a694c64b13ad349e29885009a4b146c37f883d15361e243c689ff0efa344c1e187691a4702d441f43c38786133223dc2d518ee11ec06d4d218a361bfa579c8e915e623e268fc7e30561347630b82290ce1346e19e81750735346605b82b0984b1e8c18e87150e2e246449a89e7133e27842c08c250e4a2794345865513a5345e009800f00791e4e30387929a2b1824347862a989b181c3134c4b8e521c94625855e984b1604394872504be12dc5d88c4d184a1a2c34f8065027e05242b184e5194b123c6104c258b021ca4392825f096e2ec46268c2502920194534856301463292612c25f096e16045d884e109ca14e423683e500ca0eb46124d138ada15a43bf4d118caa193c32c8995132e25ec303840515ce1a5436086410c4a189c1e9818b10b207cc2608d0f85461bea686c56919fd342e32b897e9a13241c465878a9a0f19644c14d058c9e26d2681c52709bd340666886fe99ff12842f04cfd833e18b267dc3030dfd33e6314862504ba070a67bc6950dd12d7e5af84b299eb039c1744343868633ce0d382ae96332c6441d4cf183e633be00c818b14e133b667689930a1e2602676c50d0a2625ea675c49f0f1533a63cb80ba99cf12542074ce58c0e18ea671c4b907b20ef2670c6070c49249632a892499bf1bdc1744cdd8a7a0c443834cdb8f361e0266cc08f01161792619c8fd1865335e2a287028ff30c4438247a38e2a26f223dc7a30f19001e01b847b0082001c3fc4cd58ad20f2c2664cd38caa249a668c3050602246a456c33d1159333e38a896a999b26f44d885a71341332e11286729993173c2e88012998f12242498434998b32ac1db850499870db41a08398998308cc6294cbf8caa24a428a8924997b1c3c4154cbb93a632e632a8934996f0f843154cb583da1912659c233190619c2658cc830cdd32be33b88a1046932b6388870f12e532ae01f803b0a0932a62498412994f1c3c4db4ca582d204a2555c02b1555328e03f85d6990f185c14d86fa98df01f403c85d6979f1c44386897896af12e430a86fa94430f6c21748dd82da03c246cc6110c7500c6048803091ab002400582a891a300640cc84490ced2336271814b09bd232614e8a20916b13d42bf88b4918b03b417448c18e2225aa45ec8490a2a006a45cc03f007a191244fc18d113d22d62a5858311420192458c2c7058a096c0e248ad85fe22a60d482ae914b111c1de48a18cde094c33b489f849e070a44bc7e10731218e3088b5690bf143c5e7401b90fa006a42cc87b10b1213e439884e9097225c42548499106212241cc893107120c644d88309057223c415482390f2) (ReplayFast.packedGroup 6 0x1fdc14f887306f220ec50a82d3039a07646eb888a9c230b6c38a889a9abf003400580091abe2ec616d870d11352aae006800b00120c8441c830105f638a2171c00d0016002419088390df200b4014850b0a362aaa16dc2b70df2003400580090e9a212c16d883d15760b8c388873d0fee1c3c1c4832b070e1fbc4158565088a021216dc00d001600241908839056e0b6c43982fb0eaa220c37c802d00523844690850b1557138c42c42e3856e1d544418009001600343a6884b05c61bdc38887f70e1e0a643f7882b10361adc1a587490e3617342e58679010a2356118867085c71be4006800b0012159c2b58bb110b10b6e15b8009001600343a68e1f10950ade71b8aab11360024005800d10760adc4258e270e861d040b782db0b96021461f8e1c85b70024005800d0fdd0ade1718e271556226c3a182db0e8205bc37c805900ba38fc2de85c70b9e021461f88d5056e1ca42cc8527186d38fe1718e271556226c3a182db10e60bc41b58a1505a6073416a8b150e82168c006800b00120c8441c86f710ce218400e887d01aa035c71f88bd09da0fac322881703b607646ff4e3f9c4e2aac44d8741001a002c00485b70fdd2aae71382e305e238dc41d8a15155538ee0b980d30052009c2858106955700340058009064220e437b8aab110e191c32a888b10d618f457881cd10e638e61bc82d29c6f389c17182f1001a002c004832110721be437b802d005238442858aab09c6221c43d86470ca61444445882315ce006a713c00d00160024713889b0e1a212c71b8713111d38de006800b00120c8441c86f7005a00ac35a88170d0a18ac71b4e27801a002400586bd102e0c8441c86f71c71388e32a87fc9c431ad45734e11801a002c00483210dfe20e2707c647102d13ee2bb87ee85c70034005800905c6216427d889b001a002c004802d00521be4272870d1c4d357e71d884a89f7383c70884fb1abe0024006800b0d8638843a04e11801200340058e2285c71324006800b0012383c40d82e306760d2c19e884b0fee1c9c342888f1c221c4c44d4e3d82de38f2708c7270d0a1ca402d800b187e08dc708808507121d1471ec1690669384602c805d14a6308c2e585989abf021461f838b11a9308e2e08a528e0f00a4013817d02d6041227dc389071a2352171c00b00120034707881b1c22226c71e832110720c0402c8029004e308c171801b0a5a13ec08285ef8d1e1c1c0c044fb89f6039470b874085c7308c006800b00120c8441c80590052009c37f883b108e285458a87770bde04140698dcf0b461d141b582e305aa21ca2f7c17307360dac2f78744984700340058009064220e402c8029004e043c085815f01a60604611887d01e21bfc171883b0e8a2c542d18dce984731ec6af836b184621ca71ec00d00160024190883910d200b401480270a161474288851b1046006c44184b1021e31ec2de842f02fa29543a04e11801a002c004832110720c0471e8e11109d38f6006800b00120c8441c8029004e0de4611850b0dfe20ec4238a150eee0b541cd8e3581a605cc0824c238052009c6114e0f853238d4707889a9847043c085817301a6308a71dc6f9005a00a4006800b001238942724e3580b200a40138e351c7616f4347810509f6382271dc00d0016002419088390dee1d0435e88171c732aac71bc647110d38d6006800b00121be402e8e350e8a1d0436286c30d6e021422581670aca1fba71ac29700b200a4013800911ba042c08285ef8bde1a3a70bc6c51c2d38ce42386fe9c471d0c3a286c50d86388c0424e318c7638be32086c103e5382602c8029004e043c08580e50301357e01480271abd0c8637b8aab110e0c840168027001a002c0048e090a5e10cc3848405102e00340058009063238b632587fc9c130c84006800b001214cc704870886430c842a187030eba0c8270dc10f0216057c0c043219c360024005800d06422e4c4254e2b8d0a19ba70dc00900160034190884b0eae386a714c84f052e21ba713c84b1c4b16043f74e238b9a1fba710c5cb0fdd385e361808486430c8402c805d0e321be42d0853d186d0c86006800b00120c844258e171c3f0a7c70ec71110ed286605b83cb078a286270dc7031c1b03f40818e0c9c331bdc55543218642385e02c800d001600243f78e151c1a1be446e80f102ca157a70ac6f903020574347855e86430c84709c89b1c230a7c707c71510ed381e24785628643016c02c874b0e520c8414b829f06c10c863a5872900b2002470383210e8a23743478e0d8052009c006800b0012382e08381050a8a382618c8b4b0ff9381e46a82b7174938160b3838e94ef171c3f7470782c21d1233fc74b0e0e00a4013800914ee19fc29988dd020a1a3e0b181808cff284c3a28287071e05ac0b08104869b19fc1a6871a8d1b1a3c34680649c0703341624e0180c2017c3514dff87ea0fdc5004dfd86ba0d7c0324b218e4e1c94313814d164137ee08f85629bf3194449a4df78d061ba26fac3ab082537ce4ed8df18c9624d251cc141066d09b616a8a390fa5087619982510671061e1368187043931f6568833704fe31f26f7c385066137b60df868f0d1a0b0c163814900c937ae3888de9864a25b26f3c9010022003c4244a17834a285a616c60f1859379618582e69bc300dc3bf8de09bc71844309882a9bc3)) (q (ReplayFast.packedGroup 6 0x1dec3e284a11a1a0f1c1e1801f0eca10740ec847d07992ad626380f700b206043d9836b14bd1ece07b887305e600a4013800d001600243d982d501a6041c285853310721bfc423877710a91ece441800d001600243ed88470bd220e437f850b0a361eca42ac87305e60e6c1cc8029004e0034005800901a638ec083853310721bfc41d8a1504020b4a263c0f700b20604274888310e60bcc155886700b60034005801d0012212c1b4834b05c6131c28585330a62149c41c887910f627c42b5883d1076211c6918a9b15761f2c50a87770e360abc68c82d5073609240ba84cd01b60f1c3bf87a0898f03dc441887305e600a4013800d0016002408380d3098e20e416a87db108e34843d9c43b10b1131e006800b00121c3c58b882a85a30bcc42888550f9a1f543bb82af17360b42190c6d106410b8e43982b700b60034005800906d60db43fb83311c9e1d2207bc009001a002c263801b01ee226c2de852d10d21fbc25e8adf0a0203943aa874114aa31ea07bc009001600346ee875b10e603dc44d8379186e0024006800b098e006c29682f305c6034c16a87db108e1c0c41c87b31c52208a3d9c51d0dfd0b8e004800d0016131c171801a8e9f1ecc0ee4707850e0e4a07bc009001a002c263801b0a5a16f43a787410e8a0a1c3838ab501ee03947208602956b14b44348029004e041c283817d14a91c1e3838e16898f131c2a18dc5156a226a726c231070e0ce270ec54315693716006800b001237146eec70d109537166e284c69a3708dc19b44c7801a002c0048839098e150468d4d5585e60ddc06b82d4834f219c430801d034e355268cc3491a31346e70e887895ab218400e82cf030a3772100c28b039a009c01582010f8517e637f8ad5073516be2d784fb87de13b2263c4fb10f6003400580091072144443984e905e60aac01480270056057c18d85f9098e346c44d83790dfe20ec4238a150eee0b5416980d3039a041c0b98e4b9c960e7268dc2ab10e60adc02d8059001a002c00485b71a360dac1b687450e921fdc3a7836906660cc40928e4e9a3713ec43d851110e60bcc155805b00b200a4013800d0016002468d874f0dfe212c1b4883b108e0d2c50a87770736391c724c173020d346e27d887b0a2221cc1798029004e003400580090dfe20ec4238a150eee0b54069810702e60e6c19d834b1752212a2fcc2ab09d2057c18d800d0016002441c81fb09f621ec288887309d20bcc43388610052009c00e80090dfe20f441d88470f96285458a87770bf2346c08380d301e2391c6ef82d709de13c40a8833b08fa0ac4157878d016a06143d98dff03b9346e439800d001600240b98b7b1a361fda5bdc2f306da2dea68dc17d02e621cc17982b700b6016400580091c920cec1cd836b06f2226c3a78d1b02560ce472687471c9f0a0404286cd046d39362e0808505021d0a68dc74f0af616dc392855d0bf61d1c2458d1a9c9305f40b9887305e6009c0158e4905a60e740e68e4b8516084a724c873056e0164004836b06f20ccc44d812b0e9e2ea22fcc87305e613ec43d85110dfe211c3bb883b142a0aac02d80590052009c006800b0012212c1b4834b1c8e17e40834e4790e613a417982b7001a002c00480d301e2059416a816b06da391619987f68bf321cc17982b700b60164006800b001205cc0be839b06d60db41bc87f711360ccc198812b0b6e1d243a282810bf208dc64e808489f7003400580090a6e13ec6ea415f8052009c004810b021e057c0784ddd9bba1d92721c3690665390624580849ac716946b14e3f9c7e140a6f0c3471bc138fe25e87ee9c6f0164016802900ba138c6ea84b70b3934de3fe8655110e00b4015864f1a6d2f0e37f8bc309e138a60168027096214a421b4e1d805a003400580090056194c4438b471c33193440b4e158fde384e01680290b02370625b84e49403144437f43ed87da280261bc009001a002c42c85371b8110ee25a8c36874b0e9421d4e1196d6205a6afc0d709dd34de5a3888a9a37003402e865f08952ec609287ee88ab00b4015862c82730dc468d41358a22133a099c45308aa1332098c135073604cc09884ce826b04e409a84ce955714c428147c3842621aa3e0c5b70e890c86369808485c714b456f87ee85b714b428142b7801a002c0048321107201640148027056e0b6c44d8bb110961d6c44182e315561bfc41e883b153628546af887b1c2238644438e1310e60de416a80d30f8238743e180d50136006c26883c910461fbc2988e15020d1f0670c88871abe21ec006800b00120c8441c82b71762212c3ad888305c62aac37f883d0f962a6c16d889b10ce00741e284cd0e2a34dc3fb87c10532344c713881a8f87218400e87690f8634da709c2db1c2534de708800d001600241908839056e2ec4425875b11060b8c55586ff108e1ddc41d8a15107a1f2c16d889b00561c4c38a882b0fee1a1469b8299053e1cb4443881b10e60cec1bc82d3055e0e640d581fd18e20a32708cd5f10f600340058009064220e415b8bb110961d6c44182e315561bfc41e87cb15361bdc4338861005a007401585670e3a18ac4438e110fee0a6440d8d4f107e133405b83cb078a38743b487811c4f06ac70fc347055d3876006800900161bdc5d8884b056e1d6c44182e3064220e455586ff05b6226c389882b1c22) (q (ReplayFast.packedGroup 6 0x7469285a509da37fc1f98b8903b909061a382af04820e62016c01f01ee01342a3841510e60bcc43e8883001a002c00488390a2a1bfc43d883b142a35544228821162a069c3fb886710c200741b5809f01aa0b3c08984ed07d6021440b8dff07ee27fc3dd874f0e8600b4013802b0c8e10c444386d90c591d3e441800d0016002441c85150dfe20f43e58abb15361d34425834b0ad61c3c157871b099a06940d1845b0d010216441802d004e003400580090862126c2f0856b10961fbc60685cd0b960c8404284eb83ce190a089c36b0a2a1bfc4218827056e016c006800b0012168c27587ef0226222c3a483210da61b1c09282370671044e31a86a50e91027e43982f3003e21f407b88830a2a1bfc41e87cb1a3220ec50a8d55108e1ddc58a8a9b10ce218400e82d709de13c46b885a50f4e1e3408987f5013e19fc26683a31496010233fc867003a1774689834709f7091c15742018a2a219c00e82b10f5e133a04fc0b5013d0136439801f10fa03dc441800d0016002441c851505e61bfc41d8a151aaa2c5443388610a7621e40d683750cfe013400080d505ae13bc27885a507e21d3c3c6404d8a2a1bfc4238777108a208441d8b15107a1f2c4338861009a35c427d89fe809b132443388610f3208046b187bf009908060bb839501760ac2026c799099200340058009009a02ec10082b0809b01341a4828d073d19fe15581fb06360024006800b034e1fdc0d6836b01ee0adc02d80590052009c33f80d3020a1dd60c0815d066638541b4467f8012003400581ad06d621cc00f887d01ee220c41c851505e61bfc41d8b15142a0b5c0ea888b09de168c263c6bd0e9106b6006800b001206b441c43c382e606040b083c182ba0e5a0d6c00d001600240d682018696385442541ad803e21f443982f301ee220c28a8200834f21cc179800d001600241b6833d034e21640d6850b0a7a20e4100c6ff1076211c50a877705a608041cc41ad8012003400581a710b2007c43e80f711060b8c41c851503590b8e00f80f700b200a401380091c6e1d2c2f7810701e223740b58744834f00340058009034e1c4442541a7803e069c07b888310fa14340d68775112506b6155805b00b20c741b0833d10e60db400f887d05e600a401386ff0bf220ec0b98a151c8e041a0d3c0f71106007c43e850d0556016c02c831d06c20cf443982f3001a002c00481ad14c2224c2a2887905c61f4c54d87cb1a320abc15880b50e22212c33f874b06321ca43fe8567099a0f1c1e081a685c7007c43e80f7110606b453088930a8a21e4439836d063a0bcc02c802d001a002c004802b05a61c44425867f06321ff40ea8b48835b21cc179833d107a1f2c157836d1076285416981cd108e1ddc013802b07320a2c0fe87c2803f21cc179800d00160024171850b0a6620e437f88470eee007c43b836d067a1c545bd8711113605cc3d9884a803f00340058009035a2ec443982f301ee06b407283c310f60034005800905c614cc41c850b11061bfc41e87cb1a32211c3bb8845104220ec50a88430ff62a6c298887902a213a41558029004e131c1b5816f02c20b541698105063607ec3f784bd0abe159c6918855068e007a263c1ad055621cc15b805b00b20ccc19d8369098e0de444d85d114bd131e43982f3001a002c00482e30a6620e428586ff108e1ddc41d8a15072e0b540b9885488f70adc02d800b06721adc11b439790e60bcc15b800d001600241cd8b7b06763912171c0f7035a0394004800d001601640138029020e1a3c71f41578a4e055a0d6c00d001600240d683c310b106b6171889b01ee0adc006800b00121c4c3f7882b097a06b429986fb161238243078887063238b440b41ad88f621cc171889b06f203dc4418059030213a417982ab0052009c006800b001220e428d8d23107e1bfc05b883d108620ec422884715361fec50a88210eee0b54169885501a60d1c0838105035a14c418d839710f207ec2f185ad003d11ee004800d00160b8c44d87ef097a1c4c415887306f203dc441805903020bcc014802708f6382408380d305aa1f6c423877b056e0034005800906321bec58484c70ff911ee004800b001a21cc171889b06f203dc441805903020bcc155886710c200a4013801d0a1614cc41c86ff1076211c5498a150eee0b540698105063611ec39b85ad0bba16ac1cd839d068e31c46bf447b90e60de4179883b142a0b4c0e688470eee003400580090e2620ac07b888309d2009c01587c508f605d472547c58d4a1aac6ac888a88f721cc179883b142a31dc41e87cb06f203dc441886710c2007423d89ff016a344c1a382b08f5f0d1c689477b9a4220e2263c60f110e192c40b42e3801a002c0048a7705c510ee199841d8e960da21e6c23106710b8e26383c301ee01640c0886900ba2ad419d82e3079a224c299874b14261d143948a55191e16621e6c349068e0f0c43d80f7110621cc17982ab0052009c01586fd0a3606b437f828b1076285416a82d301a6073408283c984260c6a1e1c527087506b637e84e901ee220c43982f30556219c0148027003a146c37f883d108620ec422884715361f2c3fd8a1510421ddc16a82d3073a034c0ba8107020a14c418d887903f6007c00080b51a461344159856907921e043d781ac803f219c430801d01b61e843d28d130efe) (ReplayFast.packedGroup 6 0x29d4441402980160024006801d0052009c2ed82011136016407c810501c62e9442587110fee1d4470b826e80b3016401480271c3509be1c2874281f3007415b805901f206040b082e884cf1d443824201801a002c00487050eae37720fbc55d092e19ba0e9c6cd0b961d220e7c0e70a5a2b7a0d6c28303e9069e5fb84f0822709bc089415f830a0aba089c267073103de3048d7c813f0034005800908aa1a0c34a884b0e1e223a02ece231071016e2f38477094501361ab82c8803b00340058009009a20e400e886f056e00a4006800b001200ac16383131a6d013600e886f056e00a4015802d862e0b1a00fc3cb19b602e200ec873005a226c1bc805b009a007442e8777039d007602d8027005221cc00f887d05e600b444d8379009a0b54069810702e635540af80f71106169c4338861001a002c00e80090e6e1c3463b81cf10961fbc3f287e91c261f344098ad9104221ec530850d112630ec2f1831913fe1ff40428d12809b016c026801f10fa03dc441802d1136169c439837900b200a4013800d001600243ec87d50e1a1e3c3f2884b0fde384c43d850d09de034c02e810680b7007c43e80f7110600b444d85a710e60de4179886710c200a4013801d0a16016c04f8a61112614f42a2887b10f2044c3e987d90faa2a6c3e5878f10421f9442d813109de16bc68682410e6e034c06b877f020a27fc0b98b24822721cc07b805b005a226c026837905e60164014802705aa034c082817303020574089885d0eee0e5a089c0f700b2016c014802710e6007c43e82f3005a226c1bc82d501a604140c0815d02e603541698d551106027c53088930a8a21e4285804d0b4e0adc4338861001a002c00e80090e2a1cdc3fb8c7706660e5c19d87e50f9a204c15785af09da06141f6409f809a21cc016889b06f203dc17980590052009c41d8847142a1ddc16a80d3020a01760b983c10301016e285801f10fa03dc441802d1136169c439837905e60034005800900b6383404f405b8a16007c43e80f7110600b444d85a710e60de4179800d001600240e682d30fb21f543ed878f10b6211c39b8a610e261a9444984ed10560c641f58b1d03ed0136439802d11360de41798029004e0034005800900ba01fc0b58161020e0414285804d039a07cc16983190fb638cc41c404d80ba0584013802902d6041c285810500fe03dc00f887d10e600b444d83791106169c179805b001a002c004804d052a0c6404fc8390dfe20ec5498a15162a1cdc16984ed0e261a9431983eb1056324c445404d80ba0584013802902d6041c026810480bb03dc00f802d00b200a40138009030203c41c98107020a09e4141804d80ba013443c405d8556009c015854507910136439802d11360de400f80f7082a01344358319035a151a026c415169500b600f80f7055600a4013800d001600240d387f7005a013404f805d071203c4705409f805a14f4171405d813e0aac07b8009001a002c0d387f7005a013401480270226041c02e81048227027c03f8009001a002c0d387f7003e23740b2847b0e91017615b805b00b21c043a1874500ba05a4721409f813e1f643c782ab01ee0024006800b034e1fdc016804d003e21f4014802701e2041c082850b0a8a1c0443c87430e8a0c842d18e10813f0aac07b8009001a002c0d387f7005a01340148027013e382a02ec2b700b60164005805d00fe17340b4859906721c943308236813f00b4004801f10fa0aac02d805901e223740b58e47083a1d12026c2b700b601640c0816102ba10ec2f7402d8012003400581a70fee21cc00f887d01ee220c17982ab056e016c02c8029004e20e428a86ff1076211c50a8777005a073c1b5804d10b2027c3ba8106813f00b4004800d0016013442c8dd501ee220c41c8873003e21f428a82f30dfe20ec50a88470eee073c1b582ab00b6016446e8e4706d21c843a2404d8012003400581a701ee220c41c8873003e21f428a82f30dfe20ec50a88470eee00b40e7804d162a20f43e58a9b10ce218400e8d1902260b5c27784f1013e35c4100867f016a133456a83c71bc20aba089c01f10fa0024006800b034e1fdc07b8883107221cc28a82f30dfe20ec50a88470eee00b40e7836b009a35544228821162a20f43e582b710ce218402c8029004e007406982cf020e044c0b9818102ba30ec2f1833313fe0cec27d8d12839f21cc07b82f300b200a401382d501a60f0c083404d90e60bcc014802706ea31c46ef839d01a63922016c873003e21f407b8883001a002c00488390a2a0bcc37f8845104220ec58a8a150556013443d802d03f60c6c1a381cf06ea074c16941cf90e60bcc00f887d01ee220c28a86ff107a1f2c0428d19107628546aa884510422a6c004800d0016069c3fb886710c200744ff8d251a261dfc0e7813305a60b5c08985e0868f145401480270b4a30ec71a8dce810b0d1c679402d803e03dc026854710f621cc43e8883001a002c00488390a2a0bcc37f88470eee2114410883b162a2854435802d06ea31c4169839903b60212016c86b10e60bcc00f887d01ee220c006800b001220e428a86ff107a1f2c026887b1a32151c41d8a151aaa211c3bb884510422c5401682d505a6035412086d9030a0764157808591160d2c42580850b463032042c4ed07d6021236cc5150dfe20ec58a886710c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2a31bc5ed0dea01d4039807700ae18dc3bcc6090c16112c59246a38f3602e231bc719120a18e44888097012a024402b86530c8e23c4484860f16962d8c5a686ed0c6e10c459985350ebd17b631c89110e3201cc03b805710d21a8c3bc890516b62d8c3298b7111e217b42eb852316662e1a5adc639122221a45df87798c72244404b809500ea01dc303860912121b5432688f116ce1bb2351c63912221a8c478864d0ca61de2351cb5b10d2025c04a807500ee1a8c482860716ce30a2351cb5b0e32015402b861b0d462da631c8911012e025404886470dda10d431b890896b718e4488860f0c122efa434c8690e322d8c4848b5b11e22d9c52dc63914b52d9e04b80910c16187c218843709f232a25b1c05500ae183c30386a296b718e432689109697183c5e54b499b6e128a401c803094521a604b80950dda1ce437947018b462c9231cc639120a18244868b8f172118e630d8b4900ae1c0429c88f11616192431c89088e03186c5a480970122015c599863912121924478852f169518e630d8b49012a0244307861316b618e431b8b6711c221a4380821696b7025c04a805500ae2f845c14b4b97460edc2184b498e061d5c3a88be696670ec41f34b258aba30ca590c1270ac52c760fc821296170ec41f24adf87620f22434c055176607244344ad58bfa2dd448c4ac58bfa24645ba86fd09d20b3456a8ac50636024c048807315be2c8458580cd053a03c40834adf8bfa2b7c48c4b0b89d22c845858b1c964324542748ad505e2240428a86ff10762c54029805711ea168428a84e915aa0bc4049809100ea01cc03b856b107e02cc08380d301e213bc05680a90b46157c6194b1d8126024403980cd020e138405680f0961718bc0298057171a23f42d0860716152be62b3883e958b01dc03a807309d20b3456a831311ca0bc42fe89190126024456280d3020e02cc5ba891506960ac43e5883d14c2240456fc7551b752b56049809100e62a0a562c5fd12320bc404b80950d7a2dd437889150eaa240428a870f178624341f58c2c8bfb17f428a89011b761d6c3954ac1812a02440f4830d042d2ae625c8d52956b103c31d4a83821e043405080f08bfb17f44788a831212194c482881195ee2da22feca8310222e342fe890909d2025c0488057086a10dc1f583ab07ce2ad458c86fe8bfb025c04985a30b4e17f44804ab5812a024c048807500e601dc178810d021e028407880cd0fda07bc472821706062382408c097012602445458435086e23d41f583bf156a20443c78a9b108a134437f80b305e2043a55ac0970126024427684f10b46169c06989010bfa159c2668a9b107a2f2437f4a8389d218bc04b809100ee193453a88f094ef03342704a75886a37d421b4a73861e1c1251ac35705320cc2518c51d177501463878abb153615ac2668d4f016e014438d41ad85d606b41744a2f846619d2509c2c7058605245094a2386a60d540324a178536183416382c30c4e18a40a4846d1427097c0324a118eda20d2505c6170cbe097451785ae91730a94153884e916b1314261884e913711bc0a68064912710145418ae70c8623640708613007917be44585910bde1154447c3590e4d222e394872506b61152443c3ed06be1ca2441c4b10a6a17ea43ec1e70c7921ee4748011001e004c427487992ee298c4b0482d853a183c14d86d9053232bc1d9863a8d0318f431d83ff03de00fa028c24900ba116c028882d0d0121de16986a5166521ce25b8e0716c9207628680b710d62074267486f85e60b4a435c1770ada178a434c0950122084a15bc1ab056d0e8e1d184ec90cf01d40398077096e30ca004c0091bf916ee00485ba90c300246ec485d80122b02346c0090d1921560048c808ff700246f647f580122c823e2c00915891f0e0048c4a8f7f00246a447bb801234aa3d9c0091a2d1ebe0048cb28f1b0024660407b801201ea3bdc00918dd1dd60048cb08e9f002445a4079801201e201dc009007501f6004807c807b002401e46e1801232aa01fc009007d1b6600488b88cff002466246618012311231fc00915f117be0048c408b5f002462944fb8012320a23ec00916c511ee0048b5a88ab0024508443b801228d220ec00914e50196004806487f3002451143ed8012282a1e5c00914610f1637c856309ea1592193c3b30bb613d403980770df2102c2e9856318320c9c19783c5141a24521e2c3f917d90d1e0a68141066900a600486f7007a00fc1e287ff068e190440b83cb0a7200a21e5c009078a00f401f86f70c82205c3ff864910450f2623683e4868f00241a387ed142200241a386f91c4a137c23683c507ca138401f803902921ca421a86e1068d0f1634a834687870f6c1e0c53b09bd0e5e29d810686a3117c2244347801201e401d803f00fa0d1c712872d0fd61fbc1a88ab90bad0d4637c855f14ce04fc09443478b163742190c24f0469027e1a5871a80bb0f2c1e28a16804f002401e803f0c8e205c00ec60f0d6a18fa006c4f108fa13ba005c1a50565002604f8887003a00340058009004e0c44186805c85c7183c36588d4859f1b1c3a142b786a22ac2137c7591b8508062e4850281f31044284405981de0bba015c49b086100a63238838804f002c004800d013e221c0148839003a009c015865510d608540f48e0e805300a4441875d0052) (ReplayFast.packedGroup 6 0x13d403a807300ee2e0447082f915e6143426780b3058e06e45d241a78bea23d431c89010ad6024c048807500e601dc47282d105e20cbc17f82f3013e2384474885115e62ee44058813021a151428684cf121223c405983f1034d0cbe03b807500e62394180891085a30b4403b807500e623942fa88f50c7224042b5880b064d0b4603b807500e623942fa88f50c7224042b582d1064f214404f42d18bea23d431c89010ad61f3416888f9169e0efc03b807500e6239400f890509ea0d2c5cc42d189d21f543e682d1122201dc03a807311ca17d4049809115e614cc086831911c20d2c15782b1016633ec08342f58c72240404980910a1614642868107021e23c447c8af301a60c645e082d711c2075448442d180ee01d403988e50c7224042fa88f50ad63484043c83d1576027a02bc5f511ea18e4480856b00ae014c38c85a109ea01d403980770df2021c488851b05a2239438888ed054a0a9c14f87ed11d20bdc37f883d10762a6c58a870d0e1e30cc48c84cd121a111c2ae83bf077a171c1938412814b2f9447040878bea021c00a8017014a02ac14e801f120a13d4049809100aa041408383190a8a070c5384087810e0b4614c8bf4810f01dc03a807311ca17d447a8639120215ac04f885110161f342fa805301a20cbc5ec807700ea01cc47288e111ea18e4480856b00ae1c642d0801f120a13d40498091068623a417a83450696027c0428d19055e0ac40d080b5010e041c29988f91b6618a2043c853104223a400f89050c72240444e80970122021c039886501a603f407882d106ea0ddc1b688ed054a1fb41d087650ec227fc3be849d078a178428c88f107a60ff421743c58df201d403980770b46140461983b30ab90d1602980d10126024403983c4868701dc03a807311ca18e4480856b113a021c43282cd151e0c4414f8af30742319c476850d099e23c41a28d4f016e0f1c17f8342865f17d431c805700a61c642d08bc7065e1fb21e2c10d15c20412197c07700ea01cc37c84f50e1a1c3c3888919121a30cc4768447078a157419786770e722e122fac5f5140a2bdc4884bc7803e241404a8091036606541094b81803e241404a809117012f160668a8186260b1a502ca811212307c5408a050a76302a502ca8114092e060df8b8095ef14f45c145f591c217d44848a81803e241457b8bec8beb007c482864f0ca2244460d88f08bdb06540f9401f8bda246400f8751003e17b448c8a81121217d400f8b8586321c12570c53301e107160c681c4958b14ec2704ac1819a13921a7c2330ce1007e48885ed1232186c31c890109ea021c43286470ca62f1c32a890911e224544708c0515822e1461686b7165623a420283ff03c60bec47c802715c22b1428a8099107a14ec54d8abb11ea15ac38d834d013e133c5a7834f003d18de31c89010a16146c28a863711ea23e40668dbc952312f45484bbf83c20b9a5ddc01501a12a661b682d48e030c4c29d80cd1081104e1f5807500e601dc47c841309da0ed41d9870095031d4454045f58c962382121c243051917b62fa8a991222195432385ec953317d454c8bb911c2195c5cfcd9711e12e461858c66953317d430d80551212192c32488e111e20c3c5cf8b910392151454c4bb1852e37925d7c29f18b12e262868d448fa315143e845f5812e02542fa86a51712244437887570e552e966198ba38df62e6e26284c30fd92e4604a80910432062c10b4b8d8432085c0c581c8971323a42fa86a505f62b8441d8a1517122eba5c5c3b308212e2627a863d039a38e2570c639120213d437f86470ca6145448488f115ce23e22fac8e90c72240404b80910bea244417d8ae110b62b6437f86470ca6142c28a890911e210d420288f895c323a41bc807500e618e4480861b09ea01dc38687370e261c5448a85a30b4e24344768c3315c21a1447c84bd0aba157c22381270fda08cc33886b5175d17d62fa8713121a1c3448a8757170f1a143924b8386321c223b3c76705192dd61a582b08c7318e448a8b7517890f1e2b983c709992df6120878a821b024c0488053021e043405080d096f30bec16c4acd870a2b325bac7551b76150c488854111e2025c04a8bf29503025c04a8a8096d3064c19c4b6789861bea240c4811a9929062628a4096c706e41644b5b89ea157c37d829918312d3614c86fa9697316461946398eb618e2599c4470ab918e66dd8639166624442a088f10d2a2f72599c5431b75296e1d786fa8c732de439245ed92122b0447044f589ea17b448286391222015c5998b8b0bda296c484860f17a1296e2f68a5a964b0edc2084869876e104a2fec0bf02090916122839889eb2d2c02b85ed10d22c2c31c8911120a025c04884f511f210d42028bae89eb2d2c31c891109ea24542fe8b249697015c2f688690a762c2a592cbc7123121a627a89150bda2b8437a890509be2df431c89110c1e2eba2f6c6070c1213d448a86391222025c04a807500ee2f1c34a8c2889eb21a4306860b0fda17b427a88fd00ae01dc3048be917e921a62f6886914b62422434c62f0c0e2e323bcc127066d18de47e852b0a2a144460a45ed8c6e18e448887190dea015c2f688f509be1de44828b0b0c8e24245b18b688ef318e44888607180224222f6c5ed0dea01d4039807700ae1de431b84c90c72244402b89051666)) (q (ReplayFast.packedGroup 6 0x1104032857d0232157a47ac0ed05dd23c615382a5103523b636987488e57059439548e9823e0cda470c4010a0103ae075807891a305ac058417d82fa180a462c319108122262428d7890fb078c10a486784b60cc2430c01f088e110408f812700ca282c03d481188c2112a404c96f0352247a3f6c16b071d1f3e2b2855d028204a23d9c05f0b411cae05481288cff007c00788608c7335d44d8436586ca15942ae814108d6168231bc1e505cd187e0c081430086042a2fec14906d1166e1878339032607d22cbc01f0022004c007884a87cf10cc21a846507cd14ae0b58a5489fb0a14016c01f00590ab600f85d119920044007887b007a00ec1774051855a014227bc2a3118913d600f813d00c901762cb80610b35014601080508047008c02e44d3806e37fa209c6f711a10f1e4448d08810b0bfc04243a78d2e374a003c3a7000d0d1637a867e86431b0443e42f58c2632d215ec617145d0ace3638c92834f0a7c6f7410d8c16338a068c27d1a79025e2468b8a812b187c56f4093831a0c82048c60f1bc501de2198487086d01d600f8011001e004c40b4073967e015e00f800f0026004436c4055818202c2029c01f15c500b600887b2803f01dc03a807300aa2394029801f0602025200fc053012a0244029807700ea01cc02a88e50c72240427a801f11ea015c47c8a61107a1f2c5bb88671011007e1a286391202146c0168915003e241427a81a70c4a0efc37f883d15361f2c0498567169e14aa04ac4f71221024627a801f120a067c15e4053805a245403b807500e60154472872b11e2007c4828639120213d447482f305ea2444029850b0dfe20f454d87cb012223d429888f908260efc5a78567057a024e03b807500e60154472801f120a067c3118810812301dc03a807300aa239447482f305ea2444029850b0dfe20f43e5802d122a1cac478801f120a13d41ef8b7f0c52067c4338da50565014e17a8911005a245439588f1012e024421a8053080a2b5447c405385ea007c482872b11e22a2c04b8091086e0434474807700ea01cc02a88e505e6244431c890111ea146c37f883d0f960f4c21a80950126014c6fa83c7020e02cc06882b3002a067c58e43c789ea038427e87ed178e1bea086c0550636043217ac02d122a007c5c78904805b01dc03a807300aa239400f89050c72240427a802d069619e41e386270c4a23d40cf83bf0ad617f447482f310ca1f243e787cb142a2a8441e8d211222134c26680b305e917f60168679078e23d427a801f120a189c0cf8639120201dc03a807300aa239427b89110a3610ba27bc72b173d0f1e39588f1003e241427a8af484730f7c2724055803e241402a81b90689015602a872b11e2007c48287ed07a6104a02ac9191222015411c88e105fa23a417880930122037c2fe4345803e241427a82bd834e189a11cc05505e2007c482809501222f9202bc4e90a561cac478801f1b4e241202ac05511f21cac47884f5012e024402b8437086213dc1fe8c0e80af015447c872b11e2007c48283d3172a015a052c56b169d015600f89050e5623c427a8909122a015447a83df11fa2dfc31486f9057a139202ac01f120a13d41e3891912220d1447486370dfe20ec50a883d1536242448a801f120a1cac47884f500ea01cc02a8077077e0f4c2688b95016630cc37d8b9b0372189c16480a506ae23b411c836d164e0672484c919122218dc37f883d153600b433c872b11e2007c48284f50c4a24241ef88f492331cac478890d862e319a31bc72b11e2007c4828639120218dc4888c1b11ea143447c831716d90d161a2850b0c6e2bfc4884345852e0d1447ec01f120a1cac47883df09ea1bec46484b90fda06e43144345852e13d403a807300ee0d145a588f8868b243414b830911ea244437f883d153623f441d8b150e5623c400f8905012e024c048891903720d142768dcf07d6034c2188dbf0209246600f890509ea18a46df82c691fb007c4828639120213d42b388fd169e0efc37d862903722e6a486c72b172223c2484c01f120a18e448084f5005a15ac33c8a43169d22761a5886585e60aba39cc1f30c811cae4328911034e2dc43a889190e721caa432c739034e18e404b80950dfa21943af86f290cb069c04b80950c9a2d443764739803e24145c789110e722bbc48c4811976a0aba39cc01f120a2e3c488864d102224222fac2a50df5127625a86fa885f0c041a58ab08827007c48284f5078f069c31243c5881e19021a2c07500e601dc2d18c3317362d6a052c01f120a19e434580a486870a7c1c282e685a30a5c073830905d5069e00f89050cf21a54052c02d1229015e27a807500e601dc5a5402d8bea23d431c8901014a0b444288ad9005a3484488402d834e17d431c890111ea15ac02b82d110a2202c016801f120a06e427a807500e601dc5d2402d865e00b447a8639120202cc15f84cf0a32319c478432f862e0b0a168c0a50c7224040d380570bea23d42b5807500e601dc38d8c3306760cbc168831712210b4619d8639120215ac00f890509ea146c41f80b305a20b22197c01f120a13d419740a58c7224040d380570bea23d42b5801f120a13d403a807300ee0bc4052871b18660cec197c2c305a306e45d140a585e2007c482809501220b44488830501490b46428880b05e2007c48286391202) (q (ReplayFast.packedGroup 6 0x19344ed459f853a167a723c45f075a0f8a16ec10705ba043a722cc2512f1390e041838e9c8330841d6807c9c7f0a5c1634e3b901224e271bc4b70ac237642704e358756103a716c9df0d4e2762714c3130589389658a83250e26261c4ea8adf1351146628c89a29c4700ec0d64e1786020bcc4af4e158b961574709c4c3098a01f26d6cdad0e2a1c4c4b94dad9b5a25e26ecc0a31bb1384665689770e2e277a707c4c3098a01ea706c9870a3a2662705c977129a22b44994e09869625126f9cdf313a5381e27c840e9c07262c32689d89bff0a941418dfd845a06726fac387071200426f2cdb71bc937be5e7871512ed37b6143827f0ce137966e989e69ac7358c4cf4de382de059c2b04de1871a0e2c0084ddd923e19544b74dd9827a04a26eac9ef131226ac28989c4832b19140ca86fa9b0f278c6c389329ba71c3438989de8bf71d542fd4dc5862a0b0a6dfc9d113b2192c4994dbd93ce26b42d389c69b7727244cf850d135d36ce6d989ae9b6f1c3438789e09b672724052899e93d727ac4e74d77939235dc4f2435b86b601926d2c4291aff11941f14a4b94960b4a6bec06508821dd26bac2990ce21a1c27d88e9944623a20b2c16b02ca0ce26b8c165015203c26b6c4b71379358e28d8511139216cc4d74b3389862cca658c011196135661ae869d0e4d013614c804c90e712dc4398c210ac52a9e27284df0166142c55382b09aa71ae435d867e90fb06c443e45358a6a33ca6a6c6c70e91352637d829b053a00fa6a2c6f7058d34f630786c715cd34de5fa852714ed345e2938d17019a13842358661001206ec1654d2b8a02140c20680e50cfd345e06681569a1b181c31e4d09880a190a600c74d180133ee303807280530a8c150802899e7181c48048f582d20a7c19c8aef04a208da02cc5d10b9e23d40f880590dee0a84622864480b307c4177805909fe0bd247ac2a3001e07c447a4ce7867209f41774a498d8a2922470c52311c1338e1c5838d002503d627280f509bd336e1ff8a06974b1b445d24cc981c60bb2622c40b007d016602c82ef11ea311463d8cb3007501661c68058998b0d2c1cd4cc18062041a65bc40d17820e041c18ba2996b13f432049f58c0e27d2659c40b0c8932c60078013106132ae24b816f050e004264dc0ed09821422649c6bf0d8219fa12cc6f10dd2096414a4c8f852e0c1c6284c858026003c008801a99071b343a44c81852e0c1c31b4c7f80ca0f8426f4c7b8c26184401d4c6f890e103a629c2951891312e29b8ae109c1311e0dc82c6988b1b44369867e988300c42a3810a986f0e143a448f98b7223e2614c195031e084a11ac6730cde066c11a47238e4630a2615c35715fa30a616280c908a9307e0f482ea983330642af4c1b896e2d9460cc55d023e11040324c158dea19dc45080d08fc71f8c1574c0f86b231fa605c71712d5300623e8bf31801301629c876e98031c9c392859300112fe60d9862897ef1ca43928bf38d3600225f0c63d19ce1902117c22f0021135e26b835d06be2f8226bc6f905922fcc26b885d0e592fd625a84b7134104ae19b816702552fce37c80cf05912fb63968be786b62f961ac806497c71ca4392835b10b92f8637a806510ba32da5eec3590cc128a651482d297b31d3444545ef861a0d0a125c75b0bdd0916125824497a304ac032816706b2089c1984bcb8d721aec0074bc981822b125e3cbc71256193c4e54bc78c8e1954496489b93a21954499401f803e226a2f7c01f0bdd222e00f888a942f007c50b4009803e00222ddc01f0b75217600f885c8d1b007c3464855803e21523fdc01f0ff51fd600f87f48f8b007c3e247c3803e1f0a3dfc01f0f7d1eee00f87ba8f5f007c3d7478d803e1e323bac01f0ee9004600f8010801f007c0074013803e004a330c01f0cc118fe00f863e9783007c62345af803e16ba27dc01f09f52ee600f8be288fb007c23e447b803e11ea22ac01f08a910ee00f843a87f7007c1fd441d803e107252ac01f14a9019600f806487f3007c1fc43ed803e0fb21e5c01f07952ed635f8ba58806190a5d1c01f005a003c0098011007e190a2ecc30d0bb12e7e34286729737007c2c1857f00c92e6637c84b909760b1c0d8803a972b03340a281471c061be42704b9186122dfe0668b7e971f0c3467a4b8b8c16183441c4b8184ba0b22537c01f002629ba509c01f0b961734615446d803e06fc563862908da284a511c01f14452dfe70182c716e3096c0a6836696db097c12e82ca9693178409b8b4896b7007c1f6867096a3007c0098d6c969f007c004869518a914ae00f82eb0c8214ac31e4b4b89222c9e25e85651522157458ec1410e552bce28586fe95df05bc6424ae38dee190446c828503e52b8600f85890b1a019256fc51316d52b562bf856295430de439b4a8f923213142618a8b90961c344184919937a1c344dd48878d0a221a484c6750cde0a0411a4887803e24643938357110e2424667897906ba0024230814d122928be00f8011001e004c3fb49118cde24443394a0b86da281617d8bf89233007c4438909063a1e8c64d835d029a1c8c0048461122b007c35b87750ce61d0c488c61704fe08d2484c01f0b0a161c0048854910f007c4438724920b007c34a8c550fe9240600f83df1aae189431488cd08de097403248fd891a0ecc22448f9803e) (ReplayFast.packedGroup 6 0x1ffa7ccc4b70abe37642724f8d801e004c7c64f979f2a172c259491580c2018c48a4f958d6e1d020fbc615088e07da336c6f5024e19b43bc4f938ce21bdc19c4f8d9f1a212a7c8c5c70e81245648a8064914b130c4524f8f935a1c444b44f8d8e221fda7c5c3891bea004c00788589f133d444c54f8781c200ea48ac44112293e160658f7e804702d401143cb87da161c1e587289f07049c03e43c1896e0f027c0c5850e493dfe25b8ac49efb169c5504f7b8602251a7bcc541062603240bf88409eef06ec0324f759142306a7b9c9c10a2a269a7b8c2f705a90676119819c9edf050c0a282c497732ee43924a778a7629da7b6c6871e9d3b5e1528ed69ed713ec7ac4f69854a0cda7b3c27f06653d962c0847d170e1c9422a8bb9027e21cc6e04de78026379a665c4fb0d76332a58dcb1b10793d8e38989869ec3023c04585e6977f0a845df4f5f8e2a24e27a4c6891e913d7625b84de9eb701f42254f598c2e3c3400886bb1d253d5e0d7822904c13d5635d80109ea7185422388a09ea31c444b24f4f88820af278ac44102960192424c8590ad62122468c2a71e2a23440074f4d80ca288c0a582ca9e97047c2b248e9853223a40324f4986a60a4c11581bb04c13d1e092821d1e511e3630b82a50f193d161538f1498372e6c60d4f3b8532288c79d4f438d0e110425683db0afe11c27a0c08b011a0e72607c00f16a10d6e79d8c0f06b53cfe004872c9e7b3abc479851b11fd3cee1998331023e3ce26f4c7151bd1229630a88a49e7308ac0324c19887630620e2c24f0389220e2bb88829e6f3cdc0e0843b1b013cde12d868b0c1206e4004844112113cd60e0843b0e593cce04085b90771374634a857b1ba13cc629d89f28ff706fc30487fb0c5527ce25b89f29e5f05042b24f2d92760bdc4a948b5916a2ff44274f2b9832158437c8665066d3ca65cd8b649e473c8c4c54a6f87120e1c0078a6e9e4f112c5904f25823e0da2791c97b0ad62602537c387071229ba787cf0f1c2929be03a8a6f0c9e2d42790c5cb14a13c7e4c583f1135939be73787249e3b0d6421d4e7787060e040084e259c4a1c4c73b4f1b854a0ce4144812500211de615387789e332bf40e0843a9e170a640938f0b14813c5e05084e29e2b049c520821d066615945cd8579029a11842d04f13801e29ba734c0110026003c6428517104522e614f88b891ab1aec46a45798af239a2433c86703853c4604b850881f3004c33f80f89e1b111435c866e8f0f326c78641d1843a2e6a0d0c1a103a21e1a787c44300f93bc622180128f67018c3d94eeb9de2146c7754f0d9e0a1422785c56508c2288c784cad1066e09fc11b4f0784b60da240bc8171072193c3fe4f058c16183401d4f038986004c092856486e70dcc69a4eb180623ac2777ce530532093c7774f018d6e27ea77fc03f0076141a77ec2510ce929961ac8a649df70a9411383389df317142e480129def16d42dc80129deb261c32b892e9de7172c77380129de325ec28f899297cb1cb41ea8be49c1b38344c34eef94460cc2776c1e505113bae28e89809c1b27544d48e0d16d53ba617d891c83ef130c6c781f70502004a773c751187d3b96370877a945728ac33a4c65854a3192771c14901610ca619486749d9f0a947674ee18aba157c22f811f00c93b7e1bc895c9dbb049419c4edb8c2617d26fec2a50c2637f40f680109db30d643964ed7844e067276ac9db1da724d4328898c9da30de44ad4ecf84660ce2766c9dd0caa24ba6fecdfd002117ee2db85fa9c7f25bc48f864b12e1328e0418ca299db07c4173498f896e3a2c4398c210f8302046ec4191852e0c2c71f86fb032222c228ccced12fa14644c747538ea61f02765c0e30cfd00a601486fa81e70b9c07982ee9d9300b433f82ec9a6b34d44bc4ab3897a2aca763c97712da15ac4b34ec58e2a3b0e38689769d83032c27041f7888a07da75fc96d0b4e25a275ec301129d3aee517871519613ae614b830705853ade22285b50ab93ad6007811d1d3f3a7c0324eb392a619344ad4eb186360412757ccd911fd3ab602b82f50db13aae0ed80d509a50286050803a850319bc14086749d531c544b84ea792b2251417b82b09d4b003c03a80110c8e1ffa751c1af03393a860c083969d3f1b3c11286708247048c03c4e9d93a23a6e32389d89d3312446104e9784a20b2274ac37912a13a4e30b822f0ce13a4630b82290ce93a2608c81231d120192747c2ef1d1b037c01d4e8b8aba3a142b14e899a3a01e2743c9ad13b22dac4c54e8582d23762741c9cf1d03262432b89309cff35441f2846b0ab939f62c08b549cc3003c0944d1b87020a7c68d43b187620eb426186751bda27ec196856502de398273dc95905ee251273cc22b0ce939de4d485a7138539660b78e589ceb1bec739c2a7054a1b826a9c67f1aa611143394e538532394a738c16b0cfd39be21d83590f7d39b638889749cb7130c72d4e6b8df6321c14e80789cb7005c2238e5a9cd315f40324e67829605341644e65860e38fa731c3091c7d398624b80129cab1c444b743e988d60fa46a883e5096e160c2b280171ca9397e15082a300f939764e385151359396e72b85649cb302040b38c210ac9395e0a08e5582ce04a2729ca23059139462628c9d001d393e5208e410ab9392e007848f164313145904e49931a)))) (q (q (ReplayFast.packedGroup 6 0x2922137cb490e1616dc137903712e109be5a4870b0b6e1d644bc8ec504de25943e1864912dd1d665a4870b0b6e40ec3ac857b0e4a1a146d6503b96921c2c2db8d418e22350281cc68b1a72024c33850098d8a405c13c8cd708d31bc423486ea8e171c2c4b89009206f1c544ed500992e21c444ec87c31ffa402c8044b45801e004c5a250178ea21b143a14b3b8a8a010c66385d702da058c59d4e3f801e004c0088822968b004442c470b96921c2c5a289770f8625dc7fe8e3ea00718243418dec968b2d2438582ab168a30947fe8d40968b2d243858751168a1f0c3b787050a8a0c647ee4b4596921c2c80590031ffa2d123e1c7570f861c0a7fec7571709245600b801905511c2e38c871112d2259c7638bcf0b461c643a88e110e1624544b7470b90be25943858ffc922b335c48a4fd584b618b27c8cb33107213147ea4c918a8212c46484ea192ea15b638889e2816f02dc2b684ce969309644ba871104b2278c12c8975205e3eb480b402180422d221b8c51506e1345e0218ea0825b005409640598716016247ac16f11e92bae1898d1684ff1b1c7c8860f059e2bac3a085d104fd3ee63ad8d5911022fda13fc0530c8a015c13f86771bda118c47e4a4b85aa035c06a8a4a969333645a44ea580263a925e8c4b71f71234609388d0912f0bcc44b412d97a204b2818c50d206140b62bd902c9e130a6478440598da601620cac613032923d603f88f498570a6461548618cca2182156c5cf055920762b6881c98fb0a6463e4d158c123452797c5cb1e5d3f4e2c3888a9ddf018c777498f89ba263a68bc4b51a2d2b8e00c8ae2964f171c5934f858b063e12665c05f1995143e2878b6a9f3b1b3c7ce47878dea1e1a725ce4b1481396e72d8b32979312ec5e44bad8c262eb27aec4b511c134de2748d3680ab12ec02a4ad5896e2b523ddc1f10f751ebe30b87ae86e70c741b94e078c1a3f4a623c5811eb923c62498e0688a30a6c62343a588a20e921d3c607074d17e614c88f086a30eb41a8401f84be007a1b8c37102ea17e281ac0b70ada04d2819c08b011a0e7a818c0b70ada2032356c5a902ea178a1bdc37b0d5a1cda817c71513c9405e12c871713b93fbe028842e9e1b1a0c7864fe58c121a2c31290170c4d3c4619e886499131be426284c319123f940d9803b05d5322637a84c314e11c7e38f8c8900113696246843497533fbc4e942599e22096434dc757170e15ec34d42599e223fb43ab82590af62ea43928c2f08aa051409f860109520ee23e1c7570f7e1a5481587250c1610ec12d82570c5a369437942599e221d5c12c869b99ae40b212cc7570e4a1f0c39484550d36130c09f87050ac20ee418c8fcf0106121412c502d8b0a161c21d84550e4e095c64bc6f3192e12ca815cf810d2a1fd277acef5139940a6328898a81f31c0c3a087451e421b1407c4eff897a140c30486830df6189c055818f1dfd409e27e8216a04b118c3124eb9837e3ae250bc1b9142d408e2358624918b15144625021942e07e610c8215052207e2688c6090d0618943138e471a21370e3ae8dc2a03f365c4c5501d8ea21fe280dc751163d40660dc8a70a02f391c80ac281012619d2809c751170940467218748a01f1bec0c78626a01b0c64633500b8a8a1dba804c92d1396195c4c24f119bde2c5c70840f9897a14bc07c816702d63c442b25007984a3b0a801d00313a140162998b82a00719244c550018e2225327fccff912cd3ffe42f898a9ffb192c48f4ec39d8625e26f7cdef1ff72f3c4f34ff98e2226727fbc9710e22276261ac46f08ce1bca5a2cb4518693fd66de8e869fe7005c2628fcf0ac93fc63df8f8100113fbe4c6865712692e264cc89a91712270a7f6c7571ab210ec5fb4bf397e61ca244bc89710dd3fae00787fe9fd319244c64fe7850607e27d2c00f1f493f960c5803c9fc312f47f0850283230c2c643829703221bec0d6861501413f8e328892e9fc3140404b8b1c9fbf275438789d89fbb262c7edc65112653f6625b85810f853e0634f8f809d6b294c78947479d6a1d1a58ec55d163a15927ebc43b0a9e1a4c7484fd59666048c2af4023816e008a136c0d5016a09b27e9c6a1036e18aa7e8c717125d3f3e248844a9ccb06fc7324fcd817e01e27e5c2fb12b9390e0408e429f930e2c3a44fc78102005c22181290ac93f1679f84410cdd228637a843b0a9e22827e1c36d10f53f064b8864d12c93ad62bb8fb499331b3464c4c1d823215825a5c495169502a60548c1d0aca11842af4e939d263ad403d4d158b062e6c3468d15049e19c27dfc44511413ef61fc825106cd28f62208a3c9cdf1a547374fbb871201e47a2c4c51e8939be3a68e6e9f2f1a6431f811f1e513c363048f0c922b1adc34189151f2e1ba2730c15d027639827dcc1c117362b027dbc4610ac93ece35b86831f652e4614b8b909f6b2d946e081671bb13ece3048ded0ce2024c315488f88761a744474fb1854e0742797c4451f563cbc5044f75888a3dd27d7c27f173e152c5c34fad8e9a3e527d5c4fb1e193ea62b385629f4f267428889ac9f4b004400987fe9f472f6421d869d06b229720e8c54d03a13e8600b844a980f005c00c83bb180d2e9e7308013174d3e7e1c58742954f0cf41808aa69f3b0e1c3c6807a9f371c444b2883b162a25c44b68adf12d12d460078b510caa) (ReplayFast.packedGroup 6 0x379c1278125201235f426282a7205e2bbc0b68ee284e33c842cb426b8dfa09bc2cd83190f861a946ac855b10163e741a5885304d611e42d18a3a84d709ac1398271112d11e62b5850d05e61a9423c87d5102613b431982d306d61d443a144798e621a9440f86ad0bc21c3c24d86b308f1214e51d85cb0b9a3b9c428c02d002619fc43d88b910ad1ace46787511bed11e666c85e108f22844359480b8d4a3b9c3a88a3b1e4217342cb455b9ab21bf4137859b06321f0c4fd870d129e156c54f8851101602941df86a99b2a37922adc91711b615ac286855b10a2214c4058813104202946a784810d5a0efc6ca8ef313c20fc43548a3309e127ee37e826f0b360c643e186a513ce38b462786091b2a1a0c78688d50c4e27ec33786710b2e0f8c44f9009098a0a9c59d902e86330c6437e832504dd24de10e823686331bf413789371f3a1bf4137859b126e1efc18c8a2d082a3fd46888fe8945b1bf4137859b126e1efc18c8eab10a235645508ff50ad6027c3878679145a18248058fe2954324dc805901d12a524de755885b0b361bf41378aa1129e169c38687130e6e3df44a6894906d624dc304868b053e343c1ad880d1e9e206a550c59b06322a843e18df90e1a3f6a2adc9e712c615ac04f829f0e1e19e44f08b09151e0af4222855b1cee3b3a550cd591d56216c428859b08362a84779870d1fd5106e3e1859a8633166c37e826f06323e7481f43198b363aac42d8851103e356437e826f0632404c20d4a2d8696189c516862488371f0c550841b061e258c386896095432a8454fc34b0ad6027c33c8db70c1236543138a2d877e067c0528a9f10c9106e20a8c8915be28b420d4c898b4e36f44b1829f19122c246db441b882a143464c856b014a106c2f04c9993ce25846e9829f19122c2218cceab10a2166c37e826f1932166c755885b1e461bf41378ef3063240344a9431986320a7c6cb8c8916123d8a7f5d01f12c13c8e7be8fea9543279c6de8aa099331efc806898b1e46027c3878679130e18244038c990c4e38fc0d98b669fd740344c64eab8b363fac755903f929e1f0c386894c9d573fac6ac859b207e3aac3e189c69d57202c2868acb1d5540fe81f870d139140fe40580a5077e36546db4feb9ab2166c37e826f0f7e404c7fa8feb1dce1d447908f8b1bcd3fd649986512016262a7f5c80b014a0efc6ca900b1fd31c3c7f1cfe3130d3aae3e188130faa244c4f38dbd1fea13b46cb83f707ea3aac4b04f9d9dce1d4479088e51f1717347c0c3890e89356637e826f1ab2166a3dfc74b0f7e3e045f34f558a162e0a6acc7c3133a3564795cee70ea23c843e48b450b9a1d1278ec1750bc93aae1bc82f314952f4e5e98d0e9c9b1c9478e87269be30e246a54dbb96fa352c7d28807900e0a9c0938e4c9a9704947678b6696fb0e1c6fa838900263faa5b3c07f0b9a3eec447c4471e05201e36782311f3a185422386768f930e1c7c5459b8dfa09bc2cd87598eae223c445459b9a96201c2cd80830102352c37e826f16ce279c4ec899d13a2374c22286b914da2a3c3ac85671c96158c03e811f0c2a3eaa3accdbd1226235c44a89c713ce26b46dd875912c119f622286b9101a29b403e459b9a96201c37e826f1a961f2465185d702d205b40b7859b0b4619f44d689e7138e27644ce889511ae244c4e889611ba61d647678567151e363c223877b118b0a9c577821d0bfa02c22cdc29f05d2166c17747c99a961f24403c94d0e1a253a3e4cd4b0dfa09bc5b389ad13ce271c4ec899d13a236f46e987c912c20a7c6dd880d0ace29044258e770f1a231476747c9903a143448988d7112a0de417987590ace15a45208b331096060c30b8233100e1f9442d837b0e6e1a9435587af0ce2017c08f8f2b067609b41cd8b4902ea1f245be480785e61f544098d5510de0b5475584ec8eb30bcc1bc850d10be1d6440f885b0bc21ab41bd87370d561e2440084a30266201c50a8b490006292a3acc80b0faa204c6a78d5510de13b40ed87589b7736f44d6885f203d2d9e6a5867d8e1a19f2462c1251ea9203630a8b668cfb276c4e9867d12c60c446338fe88cfb267c4e4834b0ad636ec48b88db113226bc179880d206240f440f88510d5a1c6c1a688c50cfa1df42d2878903b60dd443787d30f96014415748c58166217c4c685e302e623146f8503d933e36ec4e4856b101a245c46d880b0f9a36cc81dc023055d3bce4b18d971319352e37e826f1dce1d447908d4b0b4617347798597001e01d45a28011190a1ffc424885f201638fa6a5c7511dce1d141c48d4b0b2d3d2e2228f4b1f5540de3868596a05f01fc092855f0aca118465087b30b420cdc0a588d12012112c00c8236a013111c11980789e6b26746acc70d133d352e3a88ee70e8a2c5c6fa8389001e004c65e426f9a9625d4137902e969f1a543138b4f1e692fce0df902084df352c137894b2012278c3f5c74d1ab210ec5f987eaa013352c7364d958c123652800c6710126189a7d7c4750041352e1378d4b127209647f68977179e172c2e68751201228ba6a5c26f1f5e35047f68d4a9f5f09642e585cd0ea240047f688e5202e1b147d787171291400680d9000990332040c84ec5a05e25d25a4ca15162a355443784ed0eb30764269426f84de25d45a4902f0e22278c50986c50e9a1c5c4ee870b9f5e)) (q (ReplayFast.packedGroup 6 0x1b245364c81892212345d64227844e0cda5f4cfb717d11efe15289fb169a32040088dfd0f7e0b8a640cb4d205d31f626184c518b1234609280fb00f213144684ae396fa014c52a863c91a327ec5a6855f0aca328423084470b4231640a582a70d3e234201ec9fb0eb23d1457184bd17962cdc76d803c95c71d647a289fb01222b8c35f863b081201f43c68de48123184430980910e1e212a571c75913f600f400c82a51552299c00886b5024a08741998339032619042078ae300c205341dc4ae3921a0da201ec7591e8a27ec5718c59098631f401e83b31e061594360811f0c7a168413b846f08ce1bb263ec55d0abe04945be83b3007d2b8e7a2825915c61ad427d80570db2047c7078aae807b1d643d989fb0c8218ec01e86c109fa130c11b8125169a328419a4a038812280a62cc03d007e190262ac01300220f2a5e5c6110c260f2a571cf4504b20b8c0098011007e32d47564a8787fe2b8a533c63d03da064c76e8ba2820716145f3843b0b0e0fb4115810286b7169c543432994ce1be41ad869108821cb4194856094cf1bec60c8a670d261cb2543ca871ef92df632084fd0c752d9e248848d0c752d5631e84950c812cee2b083b908be409258bc565024e0cac54f86fa962312342164b0f854a3c6c198833904ae3c92515c70714560e4a57dc2530ef12b3e21f8470956f1a7c3bc82a500f52a86305860d00f52a7e305860d00f929fe1538afa945b094c3dc8336945709e43784a11803233e246ac6830c1223524fdca7b01f1246e304822b0d1a19d2442c7131de9214e3c5862508c6019240fc01f0c4d1e2e314825d0c49096607d81251e8a3b3c03c40fb80fe020444740f981f609642e3875101f11a6e44688cf12161e2a331c885118e240c3c543cb807e00ec284439181ce0c443318cf485530e4476442178522079410b425981f62c4407d83cb04b2171440f88530eae1a6c55b902d097a1ca43928c2f08aa04fc2b1844b002e00641dd82a918b1214e802900687971d641e58de48beb18342fa469f9ece0cda1e5c0fb07961a7c3ac84bd10a6246c6f948378de61ba413d829487971a7c76a87591bca0f2c07d88370d3e246e3868dbe87971d5c1e548e9854a36420fcc1c903f1225e40284a290bf1d5c5394857839a067c10948538a5e365458483d31ce520de25e86091b2a1a0c72388d5145615942b18ef916b1207e58780fa902708dc19a48118aca20442af4637853e0e0431b480d85e60be448d480b85e60b523e1c5870876217464547bf84ba072a3dcc25f06d11ace07388368d3f401407d43cb87963932336c72117ce1104590466380a60baa252c03b007a0baa081c1031cf109ce1eb862481fb1114709856281f71bf413780fb04e603f218cc6a716ce3212107c713135103f607d89af01fa3fb40b840fb841e0c6437e826f01f63b9c3a88f211f1601d47d2864b181d03ee07e8fed01f63792107c0fd1fda03ec6f28751176503ee18c86fd04de03f414c8fed032203ec4038f2b0ea22c5c35b880d1e421d0c2d185cd16fa003c2cb80751092217c805882283230a6430b82330f8635d435c8011024a0cdc7b68a2281f703f47f686fd04de0a6440587bf041e328c37e826f01fa0a6418c8fed10161bd407d81910f7e12945e5820f024e0e4c0078e4b043a0ccc244801f052a1bb2252c1270dea207a107c1270dea19b434f856481f7202c37a80fd1fda1bf413782991e921efc09380fb194608c42b2844111d103ee37e826f01fa0a6418c8fed1016198c3df8127062a1c2430a86f50d662f2c1c9800f1c963cec7a283330ace2d5400f84a50b4632a43768f35041e03ec0fc420f841e10c43dc870d13b6274c42f898c8f7327647ff89d08d671bf413780fd05323fb440587bf024e1bd440946638c2a1bd47f686fd04de0a64359866307023202331c83117960c5430a8299001e392c22286631b8a351400f80a10ce60c8c3dc46639062003c09386f5088a15942448bcb062a185414c88530ef20b1433180a10dda081453f48539062003c09384450aca12247258bcb05320b0400f80b11aa61bb41918205176120c61c180e90f71202e07e86fd04de0a6440584c50df5207e14c8813817e0374058480b8dfa09bc07e82991fda1efa3e1c6bb046235d23dfc80d0d6719f4418807b00f240da353c807002237d46a5469f8882288a07dc0bf01f602c218cc0fd20360c622cdc5cd1f75156e34b8c5488f3017c1d8c1c108390cbe5118065023e3c2218cc0fd065e1bf413783191bc90cbe37e826f01fa0c6414c8609065e3c346ca868311aa189c0dc81c108f23cec511806507620e4c5778079098a030c468447988820f5c2358b211515106e18a846c865f18241858d0f101a1a0c50b8ac71c450c6614c8ff106ae1efc135831908361c7478c832e88370d5c57e885d0d3e1a8408f88e9159e31f4116839302de02041dc431984d60d5c14c830b142e0b0c78c885d023e31f2135c6090d163c6431340fd8dfa09bc07e826b04e73b9c3a88f211f163212135c0fd135e106c0b8c70d1359040e2a9833481fb166c37e826f04d609cc3b78ee70ea21c1479080fd020601d42e6838902e109ce4ed87c30e1a2762135c59b0dfa09bc18c86a50f8609ac13989c91dce1d4451d8f210b9a379a139c6a50d4e350c4e186831e1a189c46a866f0ce2) (q (ReplayFast.packedGroup 6 0x2bc2e384b701e6181c35e8c5b166e364457140f3815e171c25b86bd1b2202bc2e380f30d7a316c13b83e90afe12dc1c782e10c222f2c40880a302ad0e3e2e38083081a356464d8c8085c3316c02985830b8e12dc322840b1022305c24e427781e602bc35e8c5b0b8e12dc2ae8d511f6903ce05786bd0b8e12dc28c8a25174610342938500815f02bc363860f01e612dc13b8d4d1cb63cbc55a4277815e1b1c30780f31952173461e874f06421d2c6e240af81e612dc13b80af0c0e1bec35e87491b2218f4170838e815f09dc07984b7015e15dc2ae8d511f6a1d543a240af8d7a0f942c0857f1952375413b80f3096e1d246c880af07f62a941c7838b19022e8a1c7c7491ab20e3c3088ae2954b005c5c8838e87f73a0c6df8cd115490e3e3a4838f1ab20a0c2078642815f12dc13b8d9101e60fec0574d91810236421fdc74907f60e2c0f48ba3091a190a057c2770e9203cc25b8b1d0aca395c0b380af07f633ae1868c1e87f70e3c6ac86d887930f2437f43e584ee03cc25b855d1aa23ed426343c99e5a194c73d427787f6354c35e8ca90b6e37542e685cb0b4603cc5d182630db209dc2b38b9b0afe08ec14784b3094211a4376873d04a60a240f88e831be61bfc49582fd12b109de2e685cb0d7a2e8c65485b71aa61b6417a80f30e96103c321827703e237dc1f283c908ca1bb23a5c031096e005c308874b11b218f47458563075607c40948d7115820c6c09d8104894321144108f89195a3abc44a88d7138e26b42f185e10d5a05dc2508cea9b7f1f2c6568e0b13a1354e3a68f648db31b4c0f3863d1aa6190a1fdc5cb0b9a0bd430383fb07b23712079c6d901e530f62e585cd00ad280e3088a0300252bee1c38fb100f503ce25b80f3187a354457d85cb0b9a231471a86bd16fa2e8c46c8b0b00f6049c56a4c3d8c0e0f642fa8c3d0df52bee28c8e7f1aa236fa079c4b701e614646fe86bd0e920e245d182bf15f6157452088ec95f72e8c25b8b9b1db601f40938565090a123432181f305261bb412f8afa857f184415f4dfd8a320b3461b8385053e1b447a38850987b0a9c62c48ed96ce184c78740f39952172c2e685b711da0fec35e8c3d17461d3439e82231b8237dc14f81f101e537e625986ec9bef12dc5608dd51b8202cc060807b0c220c846fb467b93ba273c33d89e29bef13e44f686ff107a1f2c6f989d11c123a9a6f9c6530caa248227cc9dd0e1e278a111cb9b0afe1534111828f096613e419a43fb8b9a172c303878b0c5237145be8bd10386346c1fd81e71a19223e65e85968e572c74225881100c21caa36cc4b7146e1b1c30788e9100e0a9c68886d91a36223a6e2c5cb0b9a2f5a6dfc611057e3c0a6dec177073530f661e8ba29b2f0a647298353049e0cda6c8c74902ce20442b283b311b1356636890109aa718442074d4b8d7a28ea4fec34b13f932063e78ef119023d6a6a1c29f03a1346e2e585cd0025344625b85cb0d9a11147ba85650c2a3e0a66cc00f002600e265ac1810286051c27049fd93fa027a654c75117d5328e3048900993f3f0c5174c07896e301a64cc0c109c52c4e29e8b12980f3a2c27040959aa2025433b4be9871e1cfc0b38565180e20425ebc40f16f9204e5388cf90386018c1f1430f83d20c3c3a9c52b18a11d2e5b383b316f91b2e3658676878b15942ae81411f8d00f64fd803d17ae02042e68389024a3e2c6a687530e96166c00c8613054a29641998339097a0c9c0c9890d0789166e09283890b9a01fc040859b126e130c14c855f064e1ecc4094bd7807a27ec3a88ee71e422a2e35e8ba285eb0064008840f0da60bd2533c90d081d23b630982a5002237d43698a668eb31b4c03d83ff11b11c267b781808a330e1c47642bf8da2102431d403d93f600f428c86110c26183c15f812502de234215fca7b057e1d644fd85190c1e184c30886f7007a1c242e283908e13175c651877b0926122424b81271c96190c49b87b303d20a5468d84f9803e1bb215fca7b0eb227ec28c860f0c26184437b86f5007a2a2c0938be901061b04651869f19160afc321805317ad0afe27f84f901620afc3844c8b832232847934a8b8c2618445454c73887632825f4c393126d2f5e13e8a7e91a301fc03c82a7126d231655480108a3300f44fd87590f7e14645548011024a05bc7678de48a3327ec01e87bf0eb2168c63e8b4d17d21ad461685a10c7a0fac6be81cd023e23442dc85c9118a316422383ff1b1e19bc28c8567194219e4577829f17ae26bc4a789e709da31cc04f4bd78e1a2f5c644c37912c1234657188d117452fa63ac8de48ab315641de48c582da05bc4624937926e0ce2468c6cb046219dc53f8447007d20360078c5884f709ec13b863c8f7f124c24b863a807b29ec01e45a184561a243384091832618f201ec9fb0eb200f437a86130c1e02440938a41077215943d98083087a16821dcc12717d2290201ec759007a3792193cca1077206460308c9e807b2344152875913f600f41b581910d6a30b411987af191218f41f58671023e39dc0e681e30cf21a0c19b87bf067612f4645899f1392253c4b189e713a620342b5903d064d322e79a8c8b0e1a271c28689ac99171c345ebc9ad1b7a25844a684ed17ae21ba468c759007a37943ac88d11c263d2a468c9fb11a22b8a2d0c5a1046e05343bc4c89888a) (ReplayFast.packedGroup 6 0x1ee41b4868f161e0a3c0f581df0dda0c6c2158a8281e717342e580af01e6346c0088d11807e336429d843281e702bc25b80f31542330629d890081e7354c0798e1088b30c3402182168447345c18d810881e703d42a58d53015e32a425b838708b203cc660822309f133064e6870f13a132f61488eec87cb01941f281288e9f17342e5861700221b3c3a74b81803e2e02657c7471be2003a64cc53b1931326e04084450f9d30f670b89ed1295305e4c78f7e964b181c3c54b01891a0ecc4084aad8712049410e4985896e29da490cf31015d223e51182e08b3f0a640e844598a9a2e6c77d8afa81e703cc2cf445388b2114c2f0481b8c2618f23a5c5e1138d167e1ff83bc81eb0f0405740f38c22184c03d40af995202bc07a80f31f5a278c73680af01e603d46548c1b100e1d1c1f284b39be23c4a057c0f301ea02bc35b87550e810f162d08c1a815f03cc07a86b70e9624841e280af0c121a0c7868d9508f2313c31386711e023ca47498092878b12dc040892d0b062e6c2bf84fb1a3a12cc376824d04ae095450e859f00f102be490874b01ea1adc079888f0b062e6c27d80af1a3a12dc0418445078a01f43398caf018e024c74b40af8e9602bc40d8ea4925b2ccc2ae855f0882046427d8e88924303d435b874b182e18243418f0d16be189c33886ed01260a4444f481b81ea1adc079881b0e91223e25b8b331cfe3e6240dc4b71cb609e473f8fb50b0615fc27d8df88e9702bc65480f501e61adc60d874700c61a2425986ed052629bc3a447478d9a11145368d108bff2c94580862487cb16043498ed881e732a407a85cb0b6e1adc05780f31426275c4c486510c9224c44e782910c121a0c5af86ec81e703d407983e50bf71284326864f0c121a0c563892087cb03cc07a80af130a1964329892d160e272a079c0f50b6e02bc6a985c70b4603cc1f281f983f219347a843e5934e27044a389d91f3629820cbc3e50ce503ce2e685cb100e03ca0abc30905d103d60ab84b701ea065c2bb855d155a1d542fd84a918421d1c3628e610a6e17fa0abc0f5032e2ab409284b70aee15743aa85fb095e12a422581571de117ee2bb85370bf5065e0cb8ca909f203d43a68fd8832f206c07a80af032e149c7f04197832e206c2bf8b9b01ea223c3a584b71f2e17d455383cb0c160f643c5474b815e1d2a1f4c38507d12f4614981bb0431260e2c08e10911f02bc0cb85811c05206e0cb85811c22065c2bf8b9b0b06206c26c84dd111e3bbc6cb8e5307120e146b881bb03023302447c197103632a46ea85810afe2e6c07a80af096e223c1b5838513da2a9437f8f9707b220ec6d58a15130632f4553c12707723fcc2b284850dda093412b8778930725844a6884b10160a9c09380d300a9223e05780f51e8a2a947cb83d91b5632f4425481b832e16045cd858301ea02bc40d8aa51f2e2f44316474b89421d2a40dc0af195203d45528f970f1618b43058f07037a093c3bc860d102d0fa6166829f186e087436286c3024a21421e4c0310209065e0cb8d531c210cae326893a8447191c7ef4197896e03d42af855d023e065c25b8d511c9e3b8431f8daa832f12dc07a855d0446157c092811f148202bc0cb8853153e03ca0cbcd53096e03d42ae82230abe0494778811f148202bc1f483c90656127421e8f0f00ca310c14981af032d12863238982832f12dc6e084df0df6065c07f8212893b004444743e98d860fa21e4c0f50e9108ee42e80650e5a096c3134223896e03d42ae8083184201fc7cc82118d8a0e1c3a44157870e1d1207ac5b70b9603d42bf84b31736160c65480af0b9a055c789898913ae1b1414786ed0c7e12720abc0af195216dc2e580f50afe12cc5cd823b0b06159c6a985c71baa168c0ab82630d8a0a3c10884690dda1cf400f863f04a6097414484a10dfe2f1c17881e50792033416542118b6e172c3628387044503d607a8d5319523a840578ca901ea354c2e385b71baa12dc60b881b131e21cc1ec83e10b9a172c07985b70b9612cc2e385a3154e18fc311811d00f6084409f829b059108467018f9b0dfe0bc466881df05220842553c6c50dda0a3c032811d1542403c03d481b896e2b046e08e8b01960304429860b0c1a1fdc553881a982f02bc55a4bcb8c8e3e925c5c64713992ad655a8b8a9723191c4ea4b8b9396260e3268982956b191c329898481eb02bc65480f5156a173465485cb01ea3c4c25b85f5171632941ec8b2100f52e2e6e080cb018218fc5c58624956b2ad44c44acd931219244eb4ab593ae127632489ce81eb02bc25b80f5194a2c8455a83d90bea127255ac0af1aa62a9670188238e96191c38789cc8e971c3c4ea40f5815e12dc07a85f51b82032c060863f0c4a182c24ece1910450fa63628ea483f319344c540f58b6e12dc56080af1aa617342e58dc109be03d4065810101fe2b340fc84b300ca2f1c14990270526086412e86ec83f3018c0c882e103f2310a170c2a5002208b46fa833084ff191c4e84277862611b20abc5cd0b9603ce03a864d1c7d02be05785c701e635340ab8e5b04fe09dc7d984d91dfd09fe05780f304fe183c25b8f2f0eaa171c6a681571cb61b1c73f82e10b062e6c2bf84fb096619c41f2c24d0dd90b867da8d4c84ef353430784b71412157c0b38ae282af1b1c30785c70a323dd45128ba281e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x383c36c81b702860e2c52483fa82870c6c09dc0310b8e00542a385cd0b962a0c0c0813b028601840a38c410ac63e8446e41b7870e06dc14f81f11822184474741b7863602ae01885471506060409d8143028a31040558332836b2664387899c834706fc1898043204102ae05588dc832f181c68681ed16fa383c1ff8d488313062426989ff043604ca0c4c3f7153620746aa80d509a627fc0c481a30267344c3bf80f18266178206ec43b0a9a2992057c6f90aae29ac70740a99382264c4c0850f1345005605780150b6e1d544414015836e2e6c00a86b70b0613ec68e8f53015202bc7a184b701ba03c403c8e89053a031c058816b0e9103c60da80af002a1adc0db8b9b0b0613ec0cb80f11aa608860e38596836b037405780150d6e06dc5cd858309f6065c68e8f5301e23d0c6a98df1195e06d466c803f09ba136c21940dd836e2e6c00a86b70b0613ec68e8f5301e202a465480af0442089403c874902c20e343f6853b018208b202ac0dd00a9089600a80af015203c40db82211aa61adc5cd858309f6065c68e8f8c832f129c222819684432e6c35b858309f634746a98ca90e8e0f146f8822b17461bdc0168cd90ce61d242a98a6f066e0a4c7838212836f02bc25b8a77096e005450480f101521adc4968d530b2e06dc0e3c711145d06de25b8015141232a407880a90d6e24b47898d530b2e2394180834b1ca22ccc0088de70cfe00fc5488c8514c220f43e582b1016602bc2af8c1b07d2047c11040f1815232a405780151e861adc6a984b700fe201c7e480f501e2160c5cd84fb030206dc7a98ccb044a0a3c7ac86f70c12154c376807b0e920dac1e081c70e02361c5e38e6c838f0d8c13082e1038d0f0629185010a06107c78b42e18a76030402a884101a60bc41708ea1195a1bfa170c83b142a0b544b082dd8e222542078c0af01520054599807f01e103d603f80831a9a183c57140a9802a02a407a8b9b0a96332a054c0af01520f441ef8ca90b9a172c00a8a13001e00440138fa4836f13ec74f40f5815e02a41e885cd002a03c65e48f851ed601ea054c5cd0b9632a400a86b7015203d42c18b9b0e9e34542a584fb1ea6332c3398a13005a3364049824d04262d42054c5cd0b9602bc00a8d53100e1a9c6578d1b1a21005600a80a90b062e6c2bf80af01e20f4426e8983036b02bc14c8e531b2e2ab40da8127030200e401d839681e302bc7988014815312dc00a8a77015d005605780a907be005465484b701e2263c0db86bd1d321b143618565163a398458781df80860e5a0dbc0a9036e13642c180f1131e02bc1ed83d107be005465484b70e9239640c081df07160b745d384230856010c72f8499161e154c5d28c8105ca01520efc4b71c861cac11041b7815e02a460b80f1815e02a41e880151aa612dc0788e990d8a1b0c2b283b9024a1272078c0af01520f6c6548015186e06dc2c18b9b09ba088c1108c371aa602bc25b81df070e19fc4708d7101e20a9c5168aa683bf30dc7a28c5b01e106de00a80af01520f7c6548d53096e15745208c21091a23b4253853b086a010c5e384f88253191c4a240f396021592054cd531c2200540548ca9015e12dc7cb83c11ae618b457a8b9b0afe06f40db860b154e205a054c015015e12dc29d80f3015204941c482230aca1d1458086dd085903ce1dc812702521592054c015015e32a4054853b03be2e6c1f485830ace354c25b80f284470e243a440f38a76060411184a7086e10b4021840301e6238418d80b301e20422079cbc701e5088e009849c83bf12dc2ae855f1482049477881290022112c01f8cd9095a2882094c4a7162102a66548015015e12dc041807f0d8a03d42c181df1f9204a400b80a910223764110c1810a76088a094c1df01ea15fc2c1807f0106005425b87cf08960eec4298ca9015e1b1404180f50afe01fc00a84b703be1f3c225858302522c0446c8b0f03d714ec6ed41df802a0842079c94b13c619ec70b89fc802b03cc00a80c7053a32a46a980af03d60f7c2e585cd001e1b142e385a3096e14ec53b8cb50ace2e6c0ef8701051e2e045bf86ed05e2126c2cf89eb197e13e200ac2210b061a3c6a980f3002a172c2e6800f002e2bec5cd81eb09ba13642b380af07be1b142e385a3195212dc1708619144e1d2a656c9eb0c8e3dca170ccad1d4233441708cbf13d532b614781e71932190c12e841f0dd932660f389858086084a170c28f0dfe20f41708dbf0936079c02186ed04ba084a3a5c3df072e042468b842306363624587422181e62f2405741eb81e602bc25b8c9881e717342e580af19521d2c1ef83d101e6284c01680111f4a00fc3238c0700e903ce057874b07b60f4407985cd0b96171c362807b0536223c4c789850b062e6c1478221170207ac376868f11ba10ac1cb4985930a02ba603c6bd0c85248631f8af48e972484079459f85c21bfc65689e285c321144108cad0e95077e1c3859e81e717342e580af195203cc1ef81df14263e943238a8b00e9077e05780f307a232a42e386c500f6077c2c18b9b09ba0a3c11081eb05c12c3e5e389cf1a5224c2170c68f05c107ae1c581eb051121ce1c581eb05420bba0efc0f310e602bc1e8807b194a14ec0ef8c0685c314ec46e822d82120e5c021831a83bf02bc29d86c50b9a172c2e38d5319520e1c170811f045a) (ReplayFast.packedGroup 6 0x259c28d896c808b02743678045043602d47c78c5b200608f204ec21b016a3842022c02b002a13a407a8045042209ba022c4e901ea005405a89e90056086c11e8ff90d8a3f247fb80451bd61c4404e428f814a1a0c130c609148502763628fc912a227c441e8a9b014a0efc3878d9512e5011627482631226225446b89c712ee258417d836d140220f441d884715361e4450a8b150eee298c16a81330262076406a84d305ea16943c48783008a1ea43be804f813a013a11ec0f5043602d4112cff704fe191c72a421b805608420f6c6c50e91071e20e81bd00c904ce2d48d5e81eb02d4015851901ea384205ac02b0d8a287a057c02b1819013e19f8399047a0c7a022c7830f3a348441e87cb1536013c2b4883f1a8e02e40c28b76805700542e585cd008a00ac54589fa8153181c5be402b8b9a172c02280111a36003c6f385c7190a00542d18a13015202bc2cb8849005621440e3402b802a2d1403a850d0022003c01f803913e220f441d884515362c5441080a50a1e17841df802b1c7d02be02285cb0b9a02a403a8a130022346c00787df0fba00bc6f385c7190a00545a285a3015e0b344288a2f0fd62394286881d14c20c0419e883d10762114423837115361f2c58a88210eee0ac46e784ed016a0fdc51980d906de1e84120813281bb23945518c0e815f00542e585cd168a171c642850d0022346c00787df0fba168c43d87eb11ca0bdc37f883b162a13b41fb83f5002a2d14286887b0fd6239417b86ff107628545258c9f1cde2f2a054c0450b9617345454045808a02a480b801513f6183c2e685cb15c502a62e380af008a201c7c780150b8e27a406e80af008a201c13781ed1fee02a437f864d0c9e0c0413085fb127502a600a85a30b8e098c022880713d2037413780af051e0b340f68ff7044a02a43278711059a086a112c96d044a191c530864f12de24e4583891e84eb1a0c563422592da3b1c47588af107a20ec422822515362c5441083f7099e373c356827483db00542d185c7008a201c137828f132e193432781ed12f50a3e7fc8f8f04c60b847fb82f5006e0fdc1fa828f0dfe193c4f682610bf50a3e41e883b108a2a6c50a882115963cf414742f5844a1bfc326864f05f63e24388821a85c325b445788eb12e225dc763895113e220f44228225153620841fb83f1014a1ab42f0876d08a6225a147ca0b05131c444b040af815e0112141c3bf114909d66b38a3281bb00542e389e9008a201c0578ea1008a30b41f580af0c1e0c8436788070b8e168c11286ff05f618f40f8891c815f1b3c3a6870a81570bec16940458b960054362804513f6405c3a8828304f21c0c3218469084a2d4a022c5c7002a27a402280ab015e09bc06e8f8f12d2269c362874d0fd63e7c49f89ed12aa1bfc1b6883d1076193c3e58a151fa2010c5bb886f0522215a130ca0105f6086c388891f08b2254210dc93308b225820f6c4591245037606e80af1c21037602285c7002a02bc13789e90d8a098c2d1874d0fd607b47cf89ed0dfe20ec06e8b15111a242c4ea8973129225746e7836d01aa2d2206ec0150b461b142e389e9008a02bc137874d108a20840fc821b01ba1c5c116c64712dd086e38b896c83f31c5c4b841ed9326265c49e8a61108a2084323899501bb33dc34a849b176e1c92057c0dd09f203742e380af036f26a438789ac8277191c4d240af81ba02ac02280af0276065e4118e9c8313265c32389948277086c2e685cb1542156c23c888f065d02be00a80dd0156171c4f481b5015e3404500845913d902be00a85a30b8e27a406e81b501561054131883d1076211454d8b15104213b46e78db91e7a0c94057856b014a17842f1845308ea128c0a98a0e815f01142e380dd002a168c4f481b5107a2a6c565883b162a13b46dc884510423cf41928dcf01a60fac50a80ab04c6277c4a689d9103a0fdc1fa864713a202bc4b080d501ae29340c440af8b960a241c380af053e21cc0db82ef00f609f41e98559067102ae00a85c7008a065c3f580ab04de07e47fb40a990762c547c48ff715be02a2055c1970fd613e402285c704c204ec0cb8299070e00543f585c7008a27a42e685cb0b462ad40f68a0105e2285c0558a7f06620ce4550807b144615345af869707ae2b3a055c38704fa09d41a18a95015507b641d8b1503da383209dc015008a04ea0cbc1971c221b142e5874d08d209e4524419781ba13e42e3804504c200542e38045027627a41168d011402065c4f6422d802a03742d185c7008a27a441d8b15045a3832144c1b7154109864d3864d12f908b62e385a303db1c3c743419783ca17ba06ec38701ba2f6209dc99b18ae265a022c6c50b9a172c022860715522b8c524813b032e1d640db8e108277171c02286c50c0e18f40f885cb0b9a2df45548e0f064238d40f686fb168e0ae409d41ed8b96171c2e680450c0e2df471a8aa9064233e2022c0450fd607b4554875904363842112c83b162a13b47c7421b8d8a0e1c0938a7f15a209d451184ad0dda007c2318b2083db172c2e386d903da37cc74041ed939e050e683892a808b172c0a18aa90eb206dc02281ed04361c5c4e6421b8e2e3b320f6cddd12e90116554829103ce3264362804503920a2412e873d0dd506de00b8015070e049c1538a4919161a7a0a1c0150b8e27a42e685cb05ea)) (q (ReplayFast.packedGroup 6 0xac00a807d14821ecc11b8f0b18e61de2052cb4b1c86316a02bc01b0056294a011cbd30f9d006e001802b097a011402b801b00462dcc0b58df11cb60294548802f0821029600d802b008a000c25e8057004637c400a8d4d0d8e183c052836b1cb62b9c7758e6b03da0734595402f81ca2aaa011c02b1f5a006e001802b008a12f402b801b0056000c02284bd00ae03cc011874518b603d401786d702620ff410d41318bfe089207ac02b0006011425e8057098e03ce25e816b02ce03cc5484057801e3152017c003097a01140158015077200bc0118c55009f04942cd8019102100be1c48df500260f2a011c02b14bd006e0728ab280070054001801b009e09bc363860f004611140da40238006006c0158015009e09bc4ba89c513d201142b6860f014a3534789816702c2396c1b586c712ea00544cd802f0872110402b80f50046252a07ace6b001222847e283ed0192053a011c95f0c1e26ac70b833d206203d4136802280af40e44e74023867a1f2c15782b11536183c48788d311223354456893100ae06ac0d280230ace1df47c8876103c62cbc1d440f58fa62ca202bca9b0f9640ec266404f8036000c0cb804f0d9a3c3402b8224815711143668015193628242b287b3023a13ec4884057888a06da027c02b008a000c027819700362dcc1c68220809f000c02b8609002a065c00d89e900563e3c7fc80ab1fee2dcc72d81311bd603d402782f113da0bec50b88b48263271c4bb896105f6013a07ac96d12a227c441e8a9b051d02ae001801b00ae182402286c70d06400202bc02b008a000c02b80a516e60e347524057802a065c00d805713d23e3c7fb80f51ff208b402782fb0781013e37f883d1076211c54d8791142a2c543bb8acb05120bd4170813306da298c7a0813105aa076c0ec89ff01aa1e9c0278d3e80af00540cb801b000627a4022802b1a9a1b1c307805706d6396c3f681611ff23e3c616863d081e07340f682ab044602ac37f82f11dd2078c7e68c6c815720ec50a80ab0511088e4b6887511d625dc763895112de27c417d883d1076211c41f8a9b142a1ddc1b741ed93da1bfc41d8a1510f20b4c16e41b78c1e06d67df867701a218f2057c19f1e2102966a686c70c1e0e3402b402f9bc622842b2401b800601140158015003600bc25986cd088a29b47098e150aca1ecc08f812700ca06dc41c402f815e3c4c07d8389036a088a00dc003008a00ac00a8197014a00bc18c86cd088a29b47098e150aca1ecc08f812700ca006c0dbc61514790296166838503a60964428402f800600ac01786cd088a29b47098f2f0aca1bdc093867c805f06dc1c48015032e011400189e90b2e21ec00780130022379c42483890b2e00543e489f1107a2a6c05283bf05f60dac4238777026220ec50a883f001e004400987df005e1f747f783c51b2a36ea0dbc02b16e6000a057c6cd015e1d020dac1251d9e06d403c866914fd06d60818328832f00ac7d68002815f11145368e131c2a306438e822b0ce500363c0877d0ed2003406a8dde800702bc27c80af000638420c9c613116102e606f8c7a8007000c1668015015e01140158c37070a0a7c35e86c310a2166c09280b906720c9c1aa818d0326066c20e8343060e2f1a001c0af1c2202bc00181b6817304941c48332800702bc00189610e1e2572001c01513d202bc0f681b5032e0bec500883d1076211454d8b1510420bd400183250ad6029441f83bf01663d8438789d50c9e24bc7f78949037e18b434b8e5280070bec500883b162a0bd450a831d0056244c4e389df13b20fa43278933057e0dac05c856714823c3c54f8183054a000c0ed886f04ee2532001c2fb140220ec58a82f51226271c05c864f126604cc170883d15362b2c4238777142a20a44ff80030f561eb468984d1074a091411f82770cba2534318886e81730bec500883b142a20fc00181db05a5000e17d8a01107a2a6c4238777026220ec58a813305c22b2c50a87cb13fe1e645028003000a02e41208d3e847f099411f839887d3011401580150b2e166c0928389054a183419c83331676063440f43c18c8e25621b7c13107890afe361874883db02bc70880af036e00ac35e874907120dac00a80af13d201140da8ba3057e07b467d8d0d06de07344f68a01107628541e0870f05a625720f6c0450d7a00ac3a48389174607b438789c312ba27344f886550ca620f449789871536010c20184a708620efc05241ed805600544e8889b0ca607b44c58e130086100c253836508610f1655d8a9b19aa0d343b5879d05aa035405c436f8c0e00541b743c1839a181c4b0886f129a17e413b901903e506d600a81b486df2d3453881b918f902be057804500560dbc52f8a53071a3784671800f10550dbe057802b14a600ac022836f14be0e3438b8a2e86df0e1452f41f9849e08da057c0af002a07e47d1826e867f3e2c75a41f9815e011401581f913aa3e8c19f8b8a83f302bc7d1802b008a07e438b822d067f294c3f5874d20561bd452f8be90e810b861fb82e0863f0a5c18f432f83d2343218fc0e302ad0bd601b803309e222ea006c7890ec2035400642e18b4a13b20f6c61303c62d5205ac01317ad011600a804513f61b4c0158a3a808b011405a89e3005607b41c38e6c847b039c548421b8e562aaa108c51b138203d632389be813b) (ReplayFast.packedGroup 6 0xee40da80a90a7230142198cb107b61fbc25b8cb5072e0f2412243978026004400780390cfe13741cb43c9896e003c5b284e1027a0f9481b40a9871e38fc2a280110026003c01f8039071e38fc05483e6878b0e3c71f80110026003c01f8039077219fc0168a790a5e27ec283876f0ba90e961d28cb0871f0e94658838f0eae40da1c7cbeb071e1d5c3a885970e1a32c21c7cb8500260044007838f0ffe195c607438f8022004c007803f015302a41c743a98a4a0ea21dcc53f16710ea625a86e0874b000c619438f93f630ca1b9c36b10dd0dbe2c584e0868b142c0088013001e00fc01c834500ea0dbc78986470c9a0dca1b7c36f1c7e142c0088013001e00fc01c838f07ce0d1403a87ff0c962bdc3fe438f86de38fc28580110026003c01f8039086a12c46f38433068a19fc1ef876f13f621642ea850d0a0e32121b7c34500ea004c008800f0ca23d543fe43458a160044009800f007e00e433f802d0c860d14642836f10721c0c3ae86dd1bce10d42898e3e86df003c01680110cfe004c01f850b06de0d161a2864086e73e9471f8433086a0f7c25888590a36379a1b7c0110026003c01f80391cd22ce445e40578026004400786ff13e20c141808057109d0d9602f822b16b50d0e64287ef062b12f41e540278bb606d425e800f0022004c01385330dc1009e0098011001e1ffc789800319621c4c05580110026003c0134103800632c443d83790726004c008800f0e263aec39b80ab0e1a1a94304884b0206313c5f38d80814f029c18a8266867f24646f28b9b0c1e1ad42d0432d8a522b72194c2fb1a410c9e4cf856b13cd0c6614b846c8617039407088c500750b7627f816d16f90afe6968ae701ca324a15cc01f029a185423583ad1dfa0192147c4b907b2139400f862a851323ec001891684f7258c001895684e3017c2ce426f862e099a136cc2d0d6a23f4337426797263664133826d13ce1c544bb803d137509b66cc82670e1a04cc0bc4265976a19fa122c4b71c823b9403c8e4f1c6d08f6308823c847f0a6c52c423d875638c2053c23d007a005c48680a6847b0c5c5c98dee82f31c444bc40b59a6a0dcc74a40a79366342c4934017847e181c0538017047a0c2c14b830f048a3394686868108160eac20481f10062189405a81790c7d091613280a70dae091211ec0a7047a0eac136423d8c0e339411e80ac84db09943a887570d510996053860715922ecc38280ad07560ed45a382b90df506061b982d2814f029c58f40ad8c0e38bc67240a784ca181c62c829d083611e43ab875d0df6029c056826d0c7e019431283dd08ca09bc0c086bf0d82103c39c426f853a0c2c162826f10620d9a136c60718b22324030826d19ca1b5c312890d07c509b63ae860718b20a7437d80ad014e106c136826f862e243438483c884db09940408a668153339435f80a884cb181c62c84c117f9091630386250d821afc563847907560f4c1eb80130c8200c403281f3061605e607181790192041211fc317142d08f65d986d7158d060631e86ed04f607ca0aec21d0bfa0cca0a2c14502ba0602113c94f16ea279a112c33d1a3e2dea111c713136d08861bc895684370a9411341ed8ca627920e9c1c100c906de0b681b58ba6000c2eb41ab88de16620aac6391375054e0d881e10429043e06783170a7a2e540874133807a26f2079c1dd0f621ed43b280710b4a0fcc27640dd83321bdc209867108c619da027c58112d5011609989ae802b05540a982d48007005402289fb000616dc6a54045800616dc02780451f2902960e0862680af19fc01680dc809f01147908057009e3c4c0228f8b014a384202bc0570e3203cc708414f8c9e24ba098c57d0af203d60de841c81e703cc022804f1f163c8405540f38e1e015a055c013001e00444154057808a015c708804f008a015c7c5827080af0294027800300ae308c6e88ea4814b000c2db87450af6059c6f18a691e65015e00185b71819013e00185b7008a1b143a040458eaa000a015c6c51f3d000e0158003002a352c4fd401b8766103a001c01b009e25d42b6802b1f5a00ac529801b000601140158f1301e6297a027c01b008a02ac02b804f1e1a12ca027c0570156000c07a804e80af02ac00d8003008a015c25986cd088a2b0c0e98a6d023e049c19681ab1071015e00d89cf0156000c25e80450056013c02b813113ae192405241318056011400180150156013c04084bd06ca04c202bc9cf00ae1004566404f8036000c25e8045005600540278f128157006c022802b0e9a0cfa052cd271311015e25e840d08163c4c011c1251021006e00184bd0056006c02b814f1696316c052802301562a443c38bfe832f1a6437640ab80562d2c25e8081008a0054200848d080e121c3e7855d0aca2c7472f87b316b2047431f86ed0c5a0a54106820505d5008e0a7802b0006006c0528057047a2d2c62d84bd0156065c040848d0045065e04084bd081a0e3c21e8b26814b00ac001801b014a053e00d814f1e1a000c0a78057003603d60cb84bd00562c5c2fa844301e9053e00d8003029e1b342228ac303a629b408f8127065a01f40d5c4fb1439065e3618c5a829f000c01584bd032e053c69380571549065e0a780570036000c2008aa4829f005400184bd00ae00ac1b2801b01020114098c40d0da2280c0ca80f5808a))) (q (q (ReplayFast.packedGroup 6 0x182421586250c4e0f841ec81bd0366019402a80c509c216546a0442b88461a344de84258b063b02211caf7096e0aac34186090c4a189c80a889f08370d442488670880f274c57b82ab1ada101a209c2330c1218941e683510579101e30488e9161233e415383d900a90ff65aa864117c238d450843fb8d721aec00743e986e62f32054c08101510f9e14c833687cb274c4f283e38c8e276a1e6c6f50ce2124433a43cb8dea12fc25e83c58ce219dc23184488773123433b4373898212fc02a436587020f32193ca07183d017601e8ffd00b90c8619b833102ce0e4a16ec5d1001d09b62c189fa84272ccc52080548413130c557420784663da2102c1cd06e506be25d84b900aa1bd40c0c3df17f105fe0d782131d4505ee28282dd0a0104be5708c7e822f123c226407d8f7e2df203ccc450c8a01e4029407b898a130c02a407982de309a02ac07900fa01ec007403f80aa1a144f3817900aa1a144f3868313a613ec3438679007e05ec1d489630d6a183c4f281fb05f6045c41e8abb137a047c0bf828b0de204bc33b8a6d046208141a5894f1e76081c1c9412f8d0a279c33c89c90d06183c35a89d313ca0bec08b883d157626f441d8a1509f604bc48b88990cca22246ba8ae7129e35dc04f82b718e215bc3b3417f80aa13ec342867902f61a0c30786b513a60ea44b189e505f6045c41e8abb137a047c42387770f961a1c01f82090de20604332888902fe111c6ba81e7156e253c63189848303279c4de811f0cee29b411882050696253c79d839303020204234420980aa13ec34289e70cf205ec341860f0d6a274c1d4896313ca0bec08b883d157626f408f8687007e0a44372817f14da08141a5894f1e7628ac103c16f18fa1592102c71b151e3ea20bfc60f0d6a1a0c4e98685022e211c3bb883d1576279c27d8679139219944de8445088e047c6ba800f129e0d2c04f83990ace0c9c1b58b650f1a29fc2e4877a822f279437f8653078a35da02ac03f0d6a183c374817f13ce05e402a845d0cdd015635a803f0dd60a4c032817f13ce0ea44b189e505f60a4414586e902f62724307891711b619c433784851112003c57381171aee27c441e88470f961ddc0c0820506660d540a4814d129e089c7f7899f0a760154273900906a1081630786b50cde19c41539009041106061b5816b02c20e641a5894f06260324636417f8d6a00fc37582930dd2183c338866f08ba01941c7863b01a23f4c47e403f8d6a183c0bf86850ce219bc190838f0c762d9c0f1800f007e08140318180840b05fc342860f0d6a19c4337838f0c76078c1908b67001e00fc0e683a912c6279417d817b00ca0a4c1b286ed12f235e45318ae70fb635dc719403f876600fc307806100be045447e80d118fa161c336855f054e2bba0bfc75f02f71ad44f2817b02fe081434384af0dd908164f2817b0eb605fc3078321071e078c13686890772081c10243c595ce26321dccc7d137908161c7817f0c1e0c840f1826d0d1213ec35a863b0772081400743b9877226f408cc1190ac509b635a860f0dda17dc2f884a9001e082463e892c8413183c13642059d6e26f20bfc75b0dc60a4c35a860f02fe06066be89bc82ff0a4c1d4896305f6279c35a860f00c205fc0c086710cde08cc1e2418185160ea44b18979030207341c7417f8522003c64a89bc82f71ad41e5829305220814032817b001e12a43748685040e05fc30085b5123105ee35a860f02f618f2103c5791231081634384af0dd105ee1d483cb05220a4c35a860f03c6081c102820902f61a1444086710cde1ba439780d108ba2f9a0bdc9e50516258c17d81cd07c61ad44f3818112f227c441e883b0f9628541f2868709f61b940bd83e702f60d544168f4d15de18021f3c963044e1cec16b43e58d6a183c1f243e38d6a183c1f183e58cde1ba422e83c487c7142c27d86e502f6180c302816d029604120c0ccc30fc206021e5c6b513ca1bac378868309620f264e9865313190f16616860f11fa31f41dcc8f911f90ea60f4838e874b1b0435f800e871f183c6eb438d800626e21a2c30919e90d0e34a8ac6862b062c0f942eb819a14dc1b7416380862dbc07385d902c6187a008c5d10b9e0042154c033006a0b5c45542538c121a2c3928625049b11ac3fa4245871a003a095c7290b222152081c67307f21bbc1dd84a9089102ae7218743092e1d12054c083072501d614c8357066e3c2402f806304a6166457e405794b61892016c29906ae04ac51a402785320d5c39387291512217435081411cce06e4784401d97c20ed4320400f80723c4c0078c0f0caa3e9400880750c0e02a2008c00f181e00e43278f12801f0e9481b801d1bce004c008800f0e2a092c3fb401d80723c4c1a2805710762854154873300723c4c12682fb05a60b3438980ab001e004400987ef062a2c545498345007e00b400e8075020618cc01384ed04890936007801100261cc475d884f11720c342524213849a084a154c31500723c4c1a2834310b62b644f887310cfe004c008802d001e213c1c782a911720baa1cbc3571d710e3e01c8f13068a2e721a1c7310cfe004c008802d001e3aec39b836b06f2213c45c82ee862b004c008800f0b46169c1a14245862a3212054c0110026203201cc0130022003c01c83a9078900e60088013001e00fc01c838f1c7e) (ReplayFast.packedGroup 6 0x274a224c6710cea1244224433186620e0c1c0800e8b1715143b7805d054e36541ef8711025600f448c4519810601fc0da85188b1302fc058457f8a7a32d4060810689c71ad4338403f8c361bf465d8647007e276a26ec4dd0d3e157c2b1848f001d13760928a4489a3183430586f5058f0304271428f851e07043e284e3058a0f6414e428f858e0a3c165443599f218a4312818b0dae18f220cc39117990a3e37b828f0539015602a835f8cc20d7421a405589a2015442e80cf06be139431183d9083101562bf84dd0c4a183402a457f89a2139426ec3e11e7d10d62ca866110ba070426e82c90dee10d414e44dd8cc207042ca885d09ba18ac70380548adb218c1c845598e821d0c1c382dc8aaf10ac14a45479852078c0bf42d189820b422a1c2871ce114fe67883fc852b0a543a2402f85ba3d74017800e88f70c4c23d452f8086054c2588541192210dc1d580bf1d1a042a294c30d02c500463a88ee7041a004216ec5cf05b914963aa8521987e1406215874089d70e940298642884f0e0c1e5440d83d22ed42548c51183e05ac00783a504f2085c27584270dd903962e485c5001d0386186852080fb1034282850101ca038403e440d8dea27e41b9430b88161034185452181ce0c9c60f840b018d144e32989cc821f033429e8cdd021e1d7470d450d8a2227c2283c69915e90b9e29582e6826b04d42668d4f1431129630784a48257017409544ff8316070a27cc5ad1e3913de20284bd0b66140202ac60b00a9131e6cc89fa8853131c214412b92ee37bc00188c08207000c34286b7170e1644440858f020604aa26dcd3918c6360226cc0c70df5135e0f484a905dd106614e82c885a30dcc168841903ca16ea012c0250fe2128a268c4d703720a8a196c5bf01ca0cb2267c0b30161131e0018dac898b0c3429881628143184430980a086df148c480412f86de162c0658ab910ba04bc6d580c0822f00ec08a80b0821b14842058ab9021a2a742c48116883314b45b74417882e1064266422585e6089211ec01904790cfe19f8dee85c3143417044c185421aca25fc12111a112be03d8e4e884b12dc212406f895e01ba25dc0031ac50d9614f8364868b0a5c1a244b38d8e1d8a257cfd700f512a666d80c6854712e425440c785420a8a02ac0c700a9046e08d8054822b045402a412182420152076c0ed00a902f605e80548183030402a40bf817e0152093c12700a912a625d805485470a8c02a409981320152203c0cb0b1a2cb2062c407018900e664489e6802300447c08038894b343c6c98054823b047402a445d852e117224ec51116322802062c0c5129d110e7678cab14d9103e2888b2314010e46152840e805b052c3308581018e093c016437f86fe31dc39b405780ae06b2037c4b90b2619843498e9104520f34224406d80da01bc35843118ff21c0c5c2860719ae14f458f844319de0ff2070c0e118f502b600c840b015901e618880e700f21be4598837280f30c442998b6f13ee103424e816f00f21bdc1c8449d89ee127203cc53313ee10345b7816f0722295415082a300f1127662284ff16b9126e0b78ae288f7033470d44699aa2308424280431b490f2e1d28642840312f429980e504010b060a4825b05820d82153c2a7000601746f2430f92921c4c4a742a780ba0a1214ac389001d0a1665389ba845f1be437a830e841b173c52841ed86e608bc1e5413d8d9a1b3c007410384a2095c08140ab88fa162c5dc836e80bb1d5c38185450eae1c0c3828ffd00ba222c09e820d0a8614cc1888ba9027a1d5c05581ed050a1af462140e9984603a40158244841b3ff41068685027a2212058c0b100a903a6524842b14bd0176106869d0d0a04f43ab847b0cc203a436d82a70bd21d0c3a0828504f206d414a805d14e602aa153c20d0d0a1a7421d8223844626f2074cffd01d10a163a1816f0e8107b600781b50d8a28ea074c13d01d21f4462140e98eae1fe40f6403b81d200ea0f6c49b0eae083422a81410d3a198421d813d0d0a11ec38187050a66335c0f686f70df20a1476d82a71c62015420484690d7a088c5d441ed83da006430886fb076a38c20f6c1ed093a1bd43098bd500a9127637d8bfb1c610a1637b891503da2f8431d82850bd9126e3ab8b1e8853302c4db420d8eae1c94393814d0e06083403282570de617cc2a28c96841b1d5c0a680630b1e164c233883700ba2ecc1b0413d8eae1a5409e87050e4a1c9c0a6825700ca11ac233862d041a20da126c24d0e4904f634a87570de61c0c39287270be630d40a68c9700ca10a47ea40a385320d5c0268337014604f4016443587b218aa14dc29b086906ae39481ab0e4d12664e98003136511b649f89410b4e000c4a74465929e000c4a044638c120c62088c0c90221037e00c860d2031015e06f8f0500ae015214ec29b053a015222ec0c9089b0c2416240c381860152052c6a10149107e20f8d7e8857170421544438c0e33e466b80ad1026102471a443d892e06d20e9c1d3058510d614c829d12120eb402a442b8b86003a211cab70d3e0664207c2a700a907b62078c6f15d902e60f68d31061a07a46288c1f017214aa0f6c1e90c2219041ff898d13a607b40f486110c7a0e94211838312f2217c38889e6884707a4308863d074a0c3466440c592f2031438182ab0eba3092062c42312f2)) (q (ReplayFast.packedGroup 6 0x23dc1f581fb11e6030c48986950c4a0efc20f811511c60c0c278806504aa096c3798a5d0eb6245c0e5849c89e3101447b840307d6017c0e188c5093a103c2d18567183a23ea08acb4f11f5030e20288f70a22181c26c855b07fe0fac0cf808d011213dc47181c10372019406183051402210c41d8773162a080c27881cd01a60ffc68683a5022a02c403d88fa89ef181c26c819f011a022418184f710861dcc10181cd16561c3448b44f78caa240c18184f71ab51366024806b009601a40238067014a1a6c26c85078e1e244a27bcd2111fe280447b832d865a0e9457444d988be243c26ac04900d6012c034804700ce2f7c13544a580ba244a22fc0a5054d09ae32a866284bb1c4447541cb8b4e23fa0d4c50b11fe245c75785a70a6623da052c0a50c1e06a448783050396240c3418d95189a06e432c88ef08f20f4c57a88f711e6280442388fb05121ddc03d84a51e820de447341cb898e06a613780a5839602943c98902814b238c0528913071e07340d4834b0ee61f9c17f9032835306a4046808905fe080a0e5c60f03f6227c13581cb04ba138a14dc68302f109ae0fd889f1b2a188c0bc40a589aa240c307868b0c4a0efc69c805d121e0c1426c80a5053609ac1a8835715fa159c1af846b110223cc2cc840f029623dc2cf8bcc86a334e413580a50d16189480a835108be391c3308f3e84d709ac79b44d983f61354481860f0d1634e444f84e289ab0174263c655121d0b2e30482ca897703144f2849b80ae0b2a23cc60f1c41016e02d85e288df272428d899e8877274c062803f13c90cfe30a844703ee39e42bc42f38d060b2e01f89d284db18243418af4818b03145c1853d00ba162a117c60713ea0cbc11784d90dae0eac63440f58e1a03d2130c7bf093505e630784e28263000c45f40f5800601744f3817900062bdc0624057826209b402b80031ff617ac01e4057859603d42bc81bd0d3218b41df80030aee267c4f2813100ae159c20781cf135d03d6165826d0006279402b856713920bcc1308b9b01ea06f4303862d13b60f7c326898c84c3000c4cf851b1a4220f454d8003133e000c4f38db704c21332165c26d000627944f3813100ae159c49a82cb13920bcc19f883d15362f3c6db829f0c1223547868cb10706049412c8ecf0b4615242a58d4301ca12ec0db899f135e36cc41f849d077e02cc1f583bd01610cfe37f8d210a3e193c6d4899e85e709b423742cb8afa18fc001893504da37bc00189e51a66000c13681311bca15f42bc8c9505c6246c007854b07060962136c4d50876381c2c3857b000609b417981c1037a093c12d86f70c16391409383368263000c16589db0262279c2c0843b0b0e09b44fd81bd07622792098c003026218246db4227817e0b22098c71900060b2c4ed822713ca04c44a7846f158e0ec2113c003018a03d44fd413180060aac38c82cb00ae0a2419f899f13f6279411389c900060b2c4ed81310763193c49a433f80060b2c4ed8b9b0a0e03d476942cb8006015c144860708f2279416589c905e60ec4113833f133d089e4a789e711b6348441e87cb044e146c7f742cb800611e44f280570ace15e42bb899f059624d432c898d0a8213dc59289af077e103a165c57b0af206f400186070596189a23cc003018a181c3e180f50b150ec600189e507622724303805713ce11e45cd899f1a4220f454d846f0c4e189456381b9077e36cc4318e31080a2d62237c00305950ec630385790afa0ec2179c43b09aa1e2a165c6831bc90aee1c8833681eb2e6c2c180f484db135442e862c80af000c02b894f05760bc423782cb13ca18fc13686070e0a1b5c57882f312c511be0018057129e0aec2378627037a10ec5cd89e7098e16d44f244c7800605e601e817888df000c17886070596131c4f242cb8006015c75e42bb818a24d418189e480af0bc4001846f08a20b2c0e081bf0876031449a89e505fa16dc2dd8963003e0aec23586250c0e015a165cd45103e0b2a237c14b0b8206e40e0806508de11ac2cb86248b83052c17885c105861bdc20e45c1803e189c2dfc60b0c1a02fa2ddc2f1000616dc511801f16e2351431345b785e20b141658297037e258c17e89348b6b000c1558ebc89ab11ac1df8567000615ec2c089c9133e16d437b86070c4203e44f2851b0b52253c26a89af1d7a103a2d4c00905860b2417880b316361bfa26ac57b000616042da860701f227944e4899f0a360efc2b382ab0b52135454d883d1d7a1bfa2d4c5b508761a846d58581016616a22dac43b000616044cf857b13921f0c05280c5126a253c4f283030a361bfc41e8a9b000627244f28581133e146c2b383bf099916a603d86f70c162d647c385310162153428144af80f612bc65285628b3f1be45b183728b37363c0da855c84ef2a0413b8a170b2f182c05f411980f605340a48119088e02c2174cced1d960ba22c8c0190c2e11222c6c25b029201922c5c919007a37ba20dc625083619d21a8c6091a721a2c80a862506a20f741e9808301261122099c07b0df5031602e89e70266162c0624133926a274c6b7858d14f604cc1538d6d018a30b41ff860f14f61634722858f87221bea099c1331c89163648680c489230a5c543829c818b263449a8657054e1244589853d01890a3e066828e892304cc02e89e70e2204aa062c94f018a) (q (ReplayFast.packedGroup 6 0x146c2b385a883c304c438688da8397070c0e588c303c21d6c0fa82038e26233a0fac15311a6191c463860902c622ec46b8711115e2ebc45f41e18396230c01b803502a6234c1808647118e22ac15487d30fae1f2c4138adb119e1824341875b0c4e235c0cf889c839700dc01a815311a60c0432388c70e62176c3af81cb05521f4c3eb87db0f96209c4238adb1a42233c45f88b70b02136a0e5c15311a6191c4638163039622dc5fa8713119e2c246ca83d9018d072e39881530bb600dc01a88d30602191c463875f0d2a058c45d8d21107a210c3e5882715b6233c30481cb03ab193c45141cb861a13043138373033e30445bb88ae83930fe41198fbc82a7054c0e1c13111b5058e0b188be831f35840de866082c7058c469818f1186145400188db006e00cc2d384f30f1e211432388c7006a20544138adb119e1a0c304864f11462b1c53088a683531934459418f82c6234c00188db09d200d40198037035222dc28882f51786193c32388151146231c4138adb119e1a0c3048ac7031d06a60b188d30c9a22cc6da8647118d063e18088a682c7000c46d815380ba04ce38688d6825f183430582c6821f142c08788bb0a22145445b88c31ae6101c31f410f8c0e10145738641085a2d1c0c5848b06e605ea075cb5304f22afa06fc9a11b622642046c29703d2323c1838ae50a560284162408b918226ea044c46d128501ae03f808106620c82034c05d1371011e16e8d2a80230a240e5801100ba243a008c2890022073404488e702a6011c3f287d51c71019e29183df035e2332025c613058d012663c8736808f02244738153011a022c1bc839c803b1bd400e4011802223bc035806900ce012c023804901be0044477806b00d2019c0258047009219344838607071e2cac08740c38a6e04ba008c0c3120e004447f813311ee2a1468486f50c2618441d280eb1a5904ce28a818e821f04cc48b4011809201ac0258069008e019c00888df0186241c1c7869b021e1c4c48b410f89621d5435e8c390a01030e06188ff05120224473815300d601a4033804b008e01241bc8f410fca2b64690871311e6242c136810e8187058c489875b0186245c32389030e26094c48540c382c6244c3ad806b00d2019c02580470092030c47581030e2e1a6a0b1c70d122e0974061c7550a4a30fc3618556811f06bc6ab4089811e238c0a981630dfe211c3bb9033067a23ac04489130496030a0b1c01111be058c47b851111e60c340e186f50df20a8c0f08bbf035214ac48341c38022237c0b188f70a2e23bc021830d0a2223cc061808f0352241c0f4853516c2085412a81c90c2612a43a941a98022237c0b188f70a2e23bc021851111e6142c0618647161a240a0b1c0c3039e23ea061c01111be23fc061850b0a3e146c28a88ef11e623dc18684b502c5030e04788e302a6004446f808d01161bfc061884703521ddc47b9033073a0cf41b588eb053e2e3a0c7c1a90187054c6c1408f8022237c183818f018623fc0a981c3011a022c0478845108e20843bb85e5073a0dac1a281a911ed070e0c781530dfd06a62d38288831f0a5c00888df031e23dc28a851111fe23cc052c1150149063e285801111be0c1c16884c111fe0dcc28f816311dd054e14482fb11ce01ac03480670096011c024818f02a60f1a0c7c01111be01ac03480670096011c02483a90265054e18088e305f6239c178801111be1c4c323890308c6242a087c6470cc5037e32986628187004446f80df0dea030c08785410086054c05f83af076a10ca087c01111be043c18c8902822b2f140d882a281bf004446f8297014a030c08a810f1206037c2cb8318822b004429788de8187004446f806b00d2019c025804700923994331810f0186398a087c65311dd030e0dd81b10a82010c7bc810b00ca3a3425583cf086d02960668bc50376312a008c06700d201240358047009602941e380110c9e243a008c011094902261a59032802302940fd80c311c6004417882f911ce319c018810f13f623ea008c0c311c6019c034804900d6011c02580a5078e07ec04490331e820cec1a0836b11d60a6408a88e706f2245c0088e1d0ea21d143a18aef0879045614c8ba11762062c0fa808304fa0cc2044c0c311c6019c034804900d6011c02580a5078e023404487e50fd21edc41086510c9623bc4818dc3022a1dbc48b818f15fe067c47381d50405063e0338069009201ac023804b160a04ce389869a822b23fc38c808b011e142c0d485390bce000c0aa40c380ce01a4024806b008e012c05283c70186192c33140c38e1e242c1a582ff20661f943e68c61160902960528115009201ac0258069008e019c052869b0186135428340c384de238c133819f0186244c1a587e32065030e13781fb0186063c0e1825b04d61bdc67c862304ce1be41268a5d0eb6245c47f8c25026623ac47b8c110ad909ae024806b009601a4023806704d509be137890f018607ec32c849111dd099e06182fd121e0bc413342fd86060bf4471829711cd030e024806b009601a402380670186198c22f84c68187030c22f890e83971c3448940c38186356a099c08b011e14542d381cb0bc9030e06184d90c0e19040c5813311f5072e3b886fe818702940618115854e243a061c0c30a7633cc25b88fa818702941ff84030c0e13642ad844b080a) (ReplayFast.packedGroup 6 0x12dc03b8023198e3272011c50b13de1bf44f4811100c601dc02f84b70216166c22382930d1235740608f571eb2008c1b14077896e023c03b859b089630841d981ea80ef010c03b8cc708d2157202fc50b13de1bf44f48111011e010c0b884b7188e36741e880c100be11a42cd8cc70ab9017e02f83ed0c2e08a468e87251f56138c36e8a7482e3012c28a89b082231bf4025851513d204442c089b08223012c28a8deb1cb9042e02585150dfa27a44f7850b02e224a402183130222042a0b8c6fd13d2142c025851502e227cc4d841718096145437e89ef13d204ee1ef812f8caa26fa025c6fd13d227bc285804a8223044423d404b825e2694492804b0276269c02183d107b62fd41638065052605c427080c11852078c309817e82e30f6c1638065025e0f440b88e7d134105c6138800302e226ba163c425134104ee097813a809704bc4d28bf5124a0b1c02181eb00ee0edc0258868858f04bc4d28bf5124a010c26f88cd03d610dc23380650526191c4d383ff0a8e0b1a097cbf507be04bc48043198c8e26ca183c5211231072630b81c885fb0bf41838069124e26cc32b900b12fd0c1e1838b8485fb0bf4183c3030ea20312181c73100d301a448c42ff913e219a034c6fd00d10bf617e89b50e0614cc18842fd99ae25fc32882fc859f0b3c50d42fd970a249a167c261059d0bd644e894085d7020c03f81b4819b14f418b80cc831f16540c740679b4e019c0c7c85d031d0a3e25a8d9e84e3018c13840cd819a0a3c22882a285d31b2433b42df810601fc5eb410b819a0c4c29d804314ee2e6408541158df2045200ec2a3096a07bc00e41d187c2074216cc0710f8e0a32168c0c705be02c215fc60708690aa65ed8cf2848b0e2c1224289966e0e946c6800e84fb3d7c4a742398a76139a11bc6170ce9082e0d7823883370a7c0cd800e83a31a5c31640fb896e01fc0928023003203ec0e88299126e05bc2b283bb0df5074607d80230032049425b81d10b02363c5b284af087e08dc5f38d8483a3042407dc023096e03ec22386151b1e2e6c1158e7904be38f20cdc383126d04260018de4820f049403f821d066624dc08c836881030424083820b0635008e09280811e520e4410e802302d612dc47480c1016102060118391096e05bc0b681d104f6363a011c4b707220204011816f024a0ce425f819b0df509ee0928333043a1104767811900c908de00c807f096e2e6c11b8d8f09ca38f421f8be70bf909be03d81270ac509b60dc8b4684d736544d94267936a09765b5897e826b0d246de403383aa04ca008c011006604d2079c033002203ca006c03300220032129c03300222812028c03300220142126c01109a5085601980111a49080e01980111a8d0786019801113fd075600880330f11073e01980110ed9072e01980110f0501c6019801100e1070e008876a82c700443c2415380221e020a1c0110efd04ce008877c82630fec3ba410fa0522762070cdf30285030e1ab8a39035502964ba8969093a259a03ec22d12e100ee29882bf080a218c28286131f0d00de386827a806b159c57e403382a6234c01d88ab006e00d40198b7906f2070a01bc15311a600dc01d88ab01c204cc46587db108e27c432a88c70cb222cc1ef810e806f228c0e180e100fa229c066803b1156054c469803500660de45bc87d90f1e029446188bf0e1a235c5758d9d1176142c01b40a581c201f44538163014a0bac14c88d70e2222ba03ec16302a6234c01d88ab05f6038409988cb05521f6c423813111b61bfc28581cb035201f4459830b0a3e194c28188c3118e16cc0618918839700ec455815311a60bec15487db108e038445d8a6111861c3445f88d70eb63d920b1c0e1096e22fa01dc1c302a6234c070816317ea22ec01d88a30266232c6978d7a82c7054c469803b11460c140b188c30a2a372c01b416382a6234c01d88a3039603840e781631165073e0a9865911a5072e32a88c6807704cc465803b01c2181c38a88bf115e12dc608403b82a6234c463803b0ca622ca01dc133119607a4254803b08060ffc0e5830d05d23a34309852a839704cc46584a919d500ee09988cb03d219045d586430c2200ec1868326807704cc465803b074903860ea81cb114604c446d88b702a6234c09988cb006a00cc41d8a15162a073c07088ab06f22de20eac1cb114622dc0a988d30266232c0ea88b30a3a1bfc1788653118e181c18082fb114e0c6445541d58266232c0e588a3116e054c46981a91176280409988cb02a6234c18082fb114e22ac0f48ae508b22ed476541cb916e054c46981331196196432a88b3118e072c0ea883b1a422804461832d117507560a988d30262236c32c88b3116e04cc4658b15039e11e410141cf82a6234c45d851105e9072e0a9830511a5011e2de852d0a06011c7c386d303ce206a0d4c4050a6201f20b1cdb5117d00de019803709e6169c0e1413382a6234c0e181631156072c3178035006600dc326864f0c8e22cc45188c7008606a41bc82d90fae209c56d88cf04a604ca0d4c8ab05e20bdc5f988a682c706a40b188bb039e058c45d81e106e607540fac30d098107860b188bb0a62193c29488a2839f073c45f41cb8396229c0a988d303c2235c32388c70c9a193c45988a306861a543ad81bf0dee358431688c30e3e22dc1df83dd0e5a))))) (q (q (q (ReplayFast.packedGroup 6 0xaa11cc23912d630340b842398d7a30da0adc15902b6373a00ec607003a304210dc2fd0ca626e207cc0f9043626ea117c1bf124d089611886090b5d086e7dc8941008e092c4b542019e7211220ffc28703fb05bc24b800e83d70bf432689b8837f0bf44dc86590c9e19544bf89b5035e26ca0bec3191369040e32689b481430bf44dc80a1060a249a050c2fd1372028417d89568143040c05089b3037e0bc414b82768143040c178871905fa26e430d86530c8e25fc4da813912ae0a5c106840d191e2b940f48e0102d608045da80a1001e0b145b6863706cd04e617e82fb1371043632389b482070bf44dc8301128103ce3a6869514ba222c2358be681d7035412640a786ee0782023c31d009e0c7417e89b90602011c2d180a713621d542de842b134203a437f851712fe040c258829101d634144934047867a0c7417e89b9060204e40be895706da011c41e883b108e03a400a87cb142a1ddc5bb80f30561011e0b982fd13720c0437f850b03fa26c43aa8603096225fc326851d0cb2194c28b89b51322249c4d989a103d604345fa804683fb177c0534139827205f610d81718e2226ea09cc2fd13720c0418e895716f608940b887e50166034c3e687d50e222ddc53189bb033e07340ff874d181a249c4da86470c9a26cc4bf86950c5a24144c283d30dea1bdc306874505223814058410385fa26e418080e914c21bfc4d8850b0a2e1d544bf84b116821bc4362842b02fa003a074c96b107a1c444dd88470eee20ec50a87cb067a0bf44dc830101d2168c027821b181a040c4ab89b513620db400a81930c9e169412082d90731040e4b5871113761d6c0818717136d03a64b587111376029c38a89b1137a1d6c0818428814f25ac05380e90e2226ec38a802b1379029e17e89b912d60c0427481390dfe3484285851f132225fc25a8715137a00bc3628893136a191c05389b2830b06a44da413985fa26e44b5833d060220f441d88470f961c4450a877716ee0ac44dd8715027226f4015895706da03ce5318a9904820e640fe81130136036c14687bd0f4903a617e89b90bb60cf44ab836d05f621fc4d0802314c20dc441e883b108e1f2c50a8b150eee2ddc1588a630732067c6b381cd030a07f4089828b124e03cc4c2825c80571d3401587430d6e10a2015c74d0436091439f84890056250414b8bf706121c8c374402b84360914244873f06d60bf44dc874d01d226c401582dd134225ac180833d14c2211c3bb839905161bc210dca5f14a60912061c38504360e142ed80c314be0a12061c385053e1b0c21e81b702d2030a10dc7430e9a0a12106c2fd137219543238927075226d207cc0f91181021e28885730602103c37f845b010d07ee06b82d502b637320cec2a5033906be3038cc1041a06bc1ef8b25168e07ec27f889f0c0e2bd434a863f165608e437c8ae1003e050461283371d8508363038af5019618fa100c2e50a5507ee1ef826d05450606306818083e706b423e41eb8eaa183c16741db852e28da085c53b021506b65ee8bd883570e241c3800f0d861a14529848f0ce60c8c39340c391ea2da4177407586ae0a640d580c31cce05040c68074804f2fdc001802706ae0a6452e81ab0e46030c73383130389064e0ed837505a505ee43f8142802b211c3bb883b142a0ddc00a839a821f0c344ab40f98e32246465387550d6e0c1a066c2fb107a1f2c15888470eee20ec50a82411ee2054c04d8d6a815b13140fa8372814f0f7c268836e807b00f4339401b96ce006a03cc6130c2202fc0c9406981360b5202fcc3f041a0b7414a405980b20b7200bc017035900f6222800e8063073c402401795ee17ac00b893313a200c432589d88063366418b853d00be1c0c3ae8c2512ee26ec21284b71db60a9c1c784fb05c607ca00bca7b00be005c4b087f90bd600c4053822f007900c602f81ea802f017c018801712662bdc2c5403180be03342c5401783f60b3400b80f900622764303831107fa0afc11e82df137614fc18a853d084a1072018c1fb01f23f7200bc10f01f2401402f806900f202b42998607166e005c0188a7d097a08040bd88c5061615fc409410fa00a24cc07c810e83d727ec034403d93ce30944bb803d060503e607c81ad80be162a07cc0f90a720aa207cc5451b8626ec07c84250c7e042a0bfce65035905c65bd87e1153104ee001838704620d1c33984610b3904be30583ad0c4904b634b902281eb183c2c7844705d21b2c781407781ea0bf202fc00305f9013e3d18ccf12f1012e612804e8047008c37e804b0a2a142c4f789e9025a1bf44f4805f097227bc1e8850b119a008c0258515025d017e01186fd009614544f4805f00ee04ec097c63f025d04ee2c189b0825b042c09741118b2619842c08be7025a086a085c3df09a22bd203bc0230dfa012c28a89ef13d2142c03b8655137e0f7c59e8af480ef1bf4011804b0a2a27a44f780cb00ee0302047c5930cc21604114859080bf1bf44f4805f01821bf44f480cb0046012c28a89ef00ef01dc32a8921137d01de0fd860d0c262f1a02fc6fd0046012c28a89e913de142c09d84e680471bf4025851513d227bc285802300be0f6c03284251361017e02585150a1627bc37e89e912520444021802309ce032c03284ad086d008e0258515125226c403181110dfa27bc02189e90a16) (ReplayFast.packedGroup 6 0x168c04f81530f3600cc5128d69134100ce307800f036a08c41718e2109ca1e4c04a402981f21c6402881550ace0d2c05082fd137200bc37f883d0f960ac405989b505fa26e432681bf0c8e25fc493820b1365005638c8919194e1adc65380f90e3201440aa802905fa26e4050802f0dfe211c3bb883b162a0d2c1558919118200cc034809b073e33141b5826903aa00540ac895709de0a7c61b89a1055a0244041836504be0da45ab811a813721fc07c89b100a215bc2b88033013e054c3cd80690ad60d2c05082fd137200bc37f883d0f960ac4423877710762c5450a8719123223040ba81d50176098c0898d670136268416b82dd0205027e07c871900a2055403785670696028417e89b9005e1bfc41e87cb056202cc41d8b1511820adc04289b3124e082c14784e513420f6420c826680d303e44d880510ae215ac38c81550ace0d2c05082fd137200bc37f883d0f960ac4059883b162a1e5c05d828f1ace2682019c0f9136201442b7857105fa26e4050802f0dfe211c3bb883b142a0d2c55887191232230443f85a30bba30dc1cf8cc5048e255c63883770065014617e89b9014200bc37f883b142a20f455d82ab0e32246465388c1013e19e4047808300d225fc06e8c3300a2168c61b89570c9a26d46a684b306d6123443781cd05650146017808f05fa26e407c89b101421bfc41e8abb013e01a44bf834b15621f2c158884510421c3c3868cff026e01440f580f6820730dc4ab40dd805e023c17e89b901f226c405086ff107a2aec04f806912fe0d2c3e582b1108a208441d8b1515361c6448c870f11821c3451289a101ba168c67f81370bc213b456f841701ed037638c891911820e2465382fd13723534081408f8e32246435b8ca680d30d2c05082fd137203e44d8802f15621bfc41e8abb013e092433c87cb0562211c3bb883b142a2a6c15587191232230443f8083011e0dac1c28389198a04d41cc8957186605d4638886f00d211cc0af820303aa33a2047c2ab05fa26e4050802f0dfe20f455d809f0cf2020c38c8919194e023c4d082dd16e5023e65382fd137203e44d880a1005e1bfc41e8abb013e10541a58ab104921f2c1588845104220ec58a871912322dcc2d185e109da115c7d740838e3224646538083118100be1a587191232329c46080a101f226c417e89b90a16146c28f8023132225fc037808f005e20f41c386cf0f962dcc15880dd1ac905c630b834e81bf31ac06f412181ce0a7c5b78509081632dc67a82ef16ba040416881210f75019e07c89b105fa26e428f897f0a36264401181bf00cd056e17e89b9060203e44d88d2114c21bfc4c889a10a3e06fc4bf8067924e06a4033817c811b0bf44dc8647011a26d20abc309052e002422e81d28277183430385bf1d1a0c240bf402b82ea056c1cd402781f21d34013802a80df01bc15141398e9a07ca088c6b70e9a06ac3a14083810608c41c38b030ce619c40c88bbc81ef0bf44dc80f913620c0428f86ff107a1f2c33c8ad9136e0d2c023896b137a21fc4da805909660b8c4ab8439113a033400a824906d60dd40b1814316e6078441985a305ba127c4d083ef0d5e120a074c2fd1372191c07b408f81d20bf44dc80f91362298404789a10a1634f4651817c81ef26cc3048af481d300a415140dd8ab21cf416e823102760d1c54b4091834e30dc11882dc811f0bf44dc80a10dfd01be0148285005226dc03787131379021e2ca811080df01bc5fa8c010e9a250423e81ad01d101be17e89b901f22fd44d88c0114c22502014c08700520244037808f008e2f644b540918c2e00646438941008e163c4b5408b9076285441e87cb1376028417e89b906d6185c045838512ae193c1698927039a06740cf81b105e900a64dd82fd137200a44da80dd063226ec0478091118208cc6fa86830799037606e89b30e2217d44b5408f811e246206ec2fd137200a4086408f811e185c00c858f005226d417e89b90c8e26cc3458412811f00a44da82fd137225ac0478318812300a44da82fd13720c6430b8019011e25ac6328ecf027e1a3410083e11b29023e38889bb0d06024404781b91e7e0f8407b4091808e2502043c941005226d417e89b9037e191c2fd8927030226ca014c0290d8e185c04380dd012229b460a863c812300a436386170032123404883c481bb00a436386170c75021e3638617146e06540cc83b901b900a648c81570c2e00a413080868053055c1b582fd137203e44de8617003204e437f883b1526285458a802912ae05c42c78cce82e32fd46cd84ed0e6e0fac43b4029803200a45fa8d9b09da1cdc1f586a5175904e6178813912ae0a840f7852a82af26f466786b50f19021e07c89b105fa26e428f8023101e25fa02cc2390b4601644d082fd137203e401182451376028437f883b162a2fc416682390b4601644d082fd137203e4011824502ae250404389bb069605c44b58385053e028437f883d0f962d7417782a303d2249c5e688a91365021e17e80f9137626e405086ff108a208441d8b15107a2aec54d89b110fe26440aa9035010e373c691809f085e1ab406c82490f2a04ca0abc17112d60e1414f82fd137203e411c8059004609144dd80a10dfe20ec58a89a10b4608bc4c88dcf01a6055a117c17112d60e14647822e82e305c4122c245049b1d3455f4245870a)) (q (ReplayFast.packedGroup 6 0x26744f180b31f4e20fc05f801713c6253417b8cd100d2258203bc9e71ba6246403d84450aca124c78689d1002e278c6168e9a80d3005c6f7891900de0fec034800f13c60ea44ec8f0d04fd01d600b891900f637bc14f861501621d7c0a584fb0dd101be00b83a913b20a7c4f1807f070603ec0928259133a0ccc767821d0b4616e40b680e500f6008c13d8119135a363c27d806508d6119c037849d09da0bc440a82ed19be209c0e6866f0d4a18d2037c07b07d63c7c452842d086203fc058406984620e0465e4021805a32e4323802113b5019e2c0801480bf1bdc03c405d831a07e200bc05d00ee005a013c003004d016e6fd801480b3049c00a4051896e01ba027c13d0e0d011e0a683688067185c0ce4031825625d2016c0c513c9008637f8653004606a44c64015802a26ec033802704460bf44dc8021128200b44d980151376056c41e87cb060200c419d8d3b055d00c6013822300422504023896b005a26cc018822b002a26ec345860902b620f454d8d810ace19845238990806300544dd802704461a2c304841a805b0bf44dc8021128200544dd815b107a1f2c017821b12fe009c1118a9b01f226c4023896b0d0a00b42278cd517ce26443968661045600544dd802704461a140bc80e9136900be1808e26805b086c4bf80f913620bf44dc802112820c0400a89bb02b620f43e588451042211c3bb8027137a00a441d8b1510fe04cc0b186550f8e249c016802f00620df4110839503aa02b461d89a0806303e44d882fd137200844a08301002a26ec0ad883d0f96211441088470eee009c4de802910fe04cc4bf802f0062009427c81d48063009c4de8015137600844a0815b10762c5454980f9136216ac39b84810d5606144d0402f804e088c4de8015137600844a0815b10762a4c07c802f12ae0ea405689b5199a0dea017c027137a00544dd80211282056c41d8a1515260bf44dc830101f20dfc0c98185199900b64938015137600844a0815b108e1ddc41d8a15107a1f2c17e89b906020abc0cf8043005a0e64145828d043231c4087402d804e088c4de820d044100a61a4813505621cd409b402780520bf44dc80f9136200844a0804712d600544dd874d00be268409c89910a36009c4d9815b10762c5427685a3181a0432014c2fd137203e44d880211282011c4b5801513761d3402f8111004e26cc0ad883b142a0fac06189570c8e26d41268205180d009e0138015137600844a0815b107a1f2c17e89b9008e25ac1808bef01e60cec63a4027802a1a544dd4021804e008400a89bb01f21d344438bf700ea10a2013c02705fa26e407c89b10042264428d80151376013c111829906ae0134162868505e22bf46908567107a2a6c26683bf005238a400a89bb04461a1402782fd1372249c32789b505c60c846ca81c4805300544dd804f004e0d5c14c844c804f0bf44dc80f9136200844c8851b002a26ec0598027009e088c14c83570d0a2bf42b3814b107e166417882fb060a11ac4ab89270ff602344d940278166009c2b380151376283400a89bb06ae10a43a68886804f0bf44dc80f9136200844c8851b002a26ec41f82fb004e255a010c01513763004014801513760084330804f044600b411580a2805300544dd80210cc20d7c4d982fd137200a4027804d0376334a014c015180226ea010c0151376008457e8c01009d008600a89bb18021a1411140158e32246465386b7005e00a44da88c1002a250414c87191232329c05082fd137203e44d8802102a228941c489a100462dcc37f85a315de20ec4228a23142a2c54410844f15be13b42f0831f07ee255c2518193006100be01489b5118200544a08ca70e3203e417e89b902aa01bc0194021804226440378050804b050c4014021804a0084007402581f226c405082fd137234844228821107a2aec54d851b107e230400a894105321c6448c8ca710fe08c41c382250b5e1d243c689b30c2a168c1a68cd5013204dc351815280430bf44dc80f91362146c0508d21107a2a6c2668845104220ec58a8abb107e00a44da871912322304239802f134201644ab8c370b46178456f8453074600841a6802480b303e44d880a105fa26e469088451042146c356883b142a00a44da80151282329c0c9864f124e014437a805904ea26ca02cc1d51002078407c89b101420bf44dc8d21108a208441e8abb1536146c518834d19aa016c0bb817a80a300a44da80151282329c46082fd137200ce6018318805f03e44d880a105fa26e4690883b142a20f454d8029136a00544a087191232329c46085cf186e320c4ab836b01160b541b980d3180614244d98401146225fa014c7191232329c07c89b105fa26e402c86c712ae00a44c88155065220f454d802f006601a402881ec80d300cc17e89b90e32246402c895701f226c40148991065220f454d8155194e1b1c4608519001e014617e89b901f226c428d84cd077e183c59f897f146209aa019c2fd13721c6448c805912ae03e44d8802913220ca441d8b15194e1b1c30788c1144a0e245b985a301bd00be65388c1002a2cd44a04029994e183c00a8941118201bc5a640158e32246465388c101420bf44dc80f9136221fc1a5802f0dfe2ac441e883b033e1f2c58a82b1016601442b381550ad615c42b7806f002a11cc047802900b2255c066836b16e6) (q (ReplayFast.packedGroup 6 0xe2084c1051d0a005204fcca518421f04081405f807e00e6389802c803f019c0288527013e0a3c26f803907aa030400f86131ce9007e324801e809f184c308829706123a3460f805e807b3ba401e82f9009d017e303805e820f184c0f782e6815714dc02880aa807734bc01d40a38c16028a00ac563002904162ae80148207157c00a40fd8246005207dc11d002903e62c3801481ef153400a40f5823e0052079c125002903b62aa801481d7154400a40e98a9e0052073c43f002903962c2801481c7172400a40df8af6005206ec445002903362238014818b110400a407b80f60052061c4bd002902f606b80ea807706a401d40ab8eb602aa019c189006502ee0638116815b018c6cb40a5997200b2051c29d027502863048350808f21c4023409f8b26368a043c2a5010d027604e803081333f2c01f40959d7a00b2048ccbb005902361d5841e80370c04668801705e2026449f80910036025449d8043011a12a460f821704c9025604c8095127d0266668801705e2039c0fa8373015a24ec04c864d1ef5026e0728014813307a460f82ed0dee031c2058cb303fe142204accd1002e006c32689470ca625141d2832e8123334400b81e91ef60cac668801703d2023200dc01b1ef60c0419583010119006e27480170602038c66882f103d2307c17686f70df212a40b3816f1276194c4a289f50036023e2b28014811b000c7bd84650e620c3c00b8cd105e23d7c09486850086182469c8d950ab606cc1e98be7038e3a3439680bd028e0412045c10b1275020e24a84fd0daa0a1c17740818a12121c5a1841080ef1bdc30981f10c2201da03cc60b0c1a03b203bc0ed05dd005e00b8c3c80eb005c1c6406f802e3b12034c0170149015e00b8eb080a7005c6ea404f802e24c2023c017112100fe00b89dc807b005c4af4039802e262201bc01713d100ce00b899a803f005c4eb4019802e273a001c00302120a12009c1cf1069000e00a80031bde004c09280190722049c1198617003e19dc2d7817110c2111473b8392803f000c6f78077002500660018def0026047c03784fb03ed004e001801900261c3401684c3088e126c2b14019802e000c6f783910032007c2118333066e081c115807b09ba15e45cd8037001e2b0c4f48033009d00de03d816f02d6159478a80b08067000c6f78391003e081c03d84dd0e1a12ea00fc0170032000c6f7803306a6288c1aa8441039209bc00f857908ce1d7c3744033800637bc00c80330e1a00b401b82f302e100de0018def003200cc0c88039072200f410980fd006e0d94007816f02da041a01bc0fd042601ec001870d129e00b419d8391006e011c03281490162034c0b6800f04620ce41b5880b0fa61f2c157819f007e2c1424c404780061c34016822b04be0b2c338403d80661c340404039800600cc386802d1d7a000c019870d005a00646f7835314460d5422081c905f609bc4b1857908ce28f474680748067005c00c80031bde0e444f1803306020bec4a689610072011c03d85888067005c00189e3003237bc1c8803306a6288c1aa844115aa0724137899d00f6159c03c8565009e20fc0b684ce806700640018def072200cc1b2803900f6011c058814902ba1ee419183830079011e0018def00323a3401cca6d1d9e111473b4033802e25344f1833b0032000c6f7839100722584023805714da07240b88445029a1a0c4e880330316191c1c789d88067000c6f78ecf0c2e08cc0198dff00a62b4c07d80830abd015e00b89e3000637bc1c8807b0162034c40587db108e1bfc2858f871f4e372472e4047802e06444f181490b1a057403287b903920c8c12b86710c1e18247f38d8713b226142504019800637bc1c8801908821114333866b0cbe0ce419b8ded06d6150c0ff833b1446003c07d81610706020c2af8567029a32840238f0700ae02c4040870d05b601a2040c0030975015e00b8083000637bc5dd8ed701021c3402b80f507c9020600b81cd187a278c4f389611c721f6c4238af30101020e00b8c3d000612f403d808b13c625344ce89ad1f4e25840418a008117005c61e870d006e00b44cf89af129e1434288808390762ac450a8a288033000c6f780190aca158403d8233046e007c1034019800637bc1c88019092e110c03d826f0af22e6c0ff8339066608c407281b7016202fc65040198456087419b828704be19d437a81fd0ac9004e0018def088e130c1048563003201e40098f5280f3005c4f185791736271c28d899c8027125c30a822b1cf2097c19a8e3d050e004a037c0031bde047c2a9806f024e18543ba80031bde01de09283fa80df154c0018def024a0fec536404f802e000c6f780190722013c3d784fb024e01dc00782311f2609e437586ed0bee1d7a027cdef029a050434f820700ee003a00cc0031bde1854223808b002e013c4d684c3088e18542b380031bde279c4f182090b46006407d816f0b7226744e380830666007c15c866f077a1a941f5849d06b60c144b0806f126500661048019000637bc0468f530af201e40da408d887a15e477b833f0456097c1438334809f111c30a80031bde023410485c901ca08c41b282810cee007c0278334811b111c30a80031bde022e08f81250261020e00b89e305320a7c1c8894d12c2082417b85a3093a103c1f5828280f3000c03b4069802e) (ReplayFast.packedGroup 6 0x2e5c30e400781aa20f43e5802f02661e7c0a183eb10761c5c31780630036211c3bb8b15142a20a454d800d0022001c1d083f30ace0e440f0804b18e231dc4378399039a061c19d83cb0c86197402e8679130a1b7c3974043804210a40218090809f258c05c83e2807f00844e9803f07c5010e14c8357062638a461582c3019203947bb403f8042019c01089d3007600844b182fb0032267c03189c90a36274c41e8a9b19aa10a4423877710762c5450a87cb113226bc02285a5007e022405b802f0266050c0ea80a718e221bc1ce81d70bba004201fc02113a6194c048898d00860c4c5e8887d019500ee061865300762632010c0a9013e02bc043808b00c600840278d2105e2006c14b810700f600fa027c08b010e02bc0108715012a030c389804f12e5025628d808b00c620ec58a80190e2626a42148b8909da034c1f58653130e195449781e9084e135a010c0210186033c32983290129033e010883b1526285438980991dbe257439b86a51c72194c0e68d09130d008631780211a421c4c04c40cb98560d5c14c8f0901ca13d416240218a3620ec5498a15162a1c4c4d480991dbe2574276873708fe0082057c0190e262662045c08b015102ae1bc83c11da102a604f87131721022e045809f8e262732045c08b01861c4c329803b130d025601d89528117021c2d3820e810f018c6f4407781ca047a023c04710d901ae5f180eb01f22172033c0b90121018e031875b01be2e1a031c24b0851015e4bc80a11a7202bc4a74055873a090c1cd405388ea11dc24e405187da00a40318f3e80971e540ea837501b100e62d880d71b9900a61f68120804307ec63b801380261ac200fc07b02390066013801900de0084028801e8043017c00cc0270031007614f816505dd006600c80ab00721a54010801d07be2bd46b086f50232063c025401d803a392400e80210e2a3f02010c02100321a5401c80ab0036019c028872d06762f9c1f084e509be02cc28582b5033e0742010c01900721a5400e89470c9a022a00ec0190042006434a810d17be0e9c0d78039003a2f9c1c8872d0cc2021c6468255049e0fa417f806b189202a427540218d2a04345ef83a70c0e06bc03380510e5a08ec12d809f027e04d40bc86b5020623c406886428033009c00c80530052274c0288039012a253c4bc833d0156008441e87cb056202cc0338ac4805300a4029813680530064014852300a6019c02a871508f201f2014c0390156006c01186ff108e1ddc422882110762c5441e87cb00a60064264871900ce015c03b827d151a37a438a868512d225bc39684ef005200bc19d80d3019e2ac41588173101202cc0ef40778e2a3afa02bc0670a760152029c0510032019c29d83c309c22f9c065813c803f019c073401980a200640298067051e042403b401980ae014c033813101c6026c07a80f30032019c14780cb027a007c5f340f580ce08c409c8685018a2fb2079c7130a26261a067c5e31b1604b2029c05301e5015e1e4802c80a7019c02b80ab00a600e4342872d067630bc08a83611862094412d80cf09ca137c05980ff020208646128e3b006224e400d82b481e710a402bc06700ae039e342872d17ce03860628015018304ac07983fa80af017c1e480390156014c00d86ff107603d422a813d018213842728d5102822f94082814501e60164478843d00ae2eb455a40579ae204ec02b40c1815603d409e8be706b21154445803901ce35440a08be5020a03cc06082eb001e10f4249805300361bfc41d813b01c1039e26f810101fe014c00d86ff107603845c686e70dbe11c46e380e7018204ee71281e30c8503d607a81410196139208ac149027e13946a880148213354408440cf9aa22c2c33a409f80a2052409f814109c900e601c80090b2634dc7dc835d06ae027c348859300a20314082801505d605a41fd8234813f00e41ab842880ab014404f84e08073019c09d8067022a033c02a803900a21ca4396813d09c2139436b83d108420a74164814101f606c40c58643178d050600a8ca50205033e03380cf027b1154396409f80a2042404f84de822b019c08a813b8d0a1cb208ac055007204ec08a80e08277015439684551582354402d8428807300e46008685005a019c57e813682730fec5cf41378e2a00c2053c375014d04d6032866109c20524396413180a204146a88d02825b15d40e18818825703d409487af00b104a606686150cdd049e37b861500b20cda092c06501f21cb2090c1210cdd048e33785a102430314032411f818a041208ec059020501ce30383a515e233946c680731c6a1024629411b8c0e0a2208cc72d0582139208bc607047a1892089c0f900c9023630386c103ce0a4432186ed011a189207bc0f700b21cb4305827317cd0446087809701ea0164305812f0c4a071c2358104812f040c04780f901ca04bc2258fcf00ca1214149819680ff030c14f8c110bea01fc34f819b01361e1c0478401012d03ae0758be2821f1834604410d8c16213203bc4b51a0500f607c8076802f005c0d1803c8217030c5e640eb8e4e03945f340bf8146055c0968afc815b0394396407f80b203ac30586fa80ef0394032405d80fe0174035407581862bf414c823f0df603e4072861100ca016405f80ac809f048404d83810d8201dc6c6403f809e1bea01cc03f00ea)))) (q (q (ReplayFast.packedGroup 5 0x24009c71500f9002e34280c106ae2bf41f380f901ca3ce2004c0050d0a1ad43078e2b025219c4062829d00123cfc07c80290452093c1134005800a017a003c56901e1001600c8063000a11bc38989990a36270a002c4290026001400380210075001e18e801300c6001c4e180191332278444680050d2a26a400585a713aa02fc00d89490dfe127440e883d1076211442383f707e21f2c5498b1510421ddc4c3837b005600540f0892f0f56021410f81a10429004e214800700c6278400c899913863b7c4ae8099065220ec5498a15162a00444d4883d0f96001400989d5002e252401f814e802f001c00c80171331004e4ae8695021601d41c88949007e045a008c5a700721cdc24e848118ee0124009400b8d2a00745ef4007800a018c00887130016008401d8979000e006c4a78e4500821bfc04d883d052207943e58b77061a3172003c0050022001c005c4290e26002c008804313b626bc0318005008a006c37f883b162a00d4287898d002a0ec2015c6ad1b5e00aa00ac695021e00bc03d88f501ee06d421e84a7091e1bb400a8293007901161cb83b08087001434a8bdf003a10a2020c0c3000a1a5402086f7018e18941eb812f038e03e408240418186001434a8097004200ec52b86fb0c1601e43c3808101f603f404186ed052630c405680648077030c52b829f1822182c03c80590076007c04d838119cd00ee035872100fd0086061810b0236031c07180ef157900766708607182201ec0f78dab031a2eac31e807317820072008c00b000a018c38989c9002200844a7803b0852276c4b18329107a1f2c01f83b08003000406d403f80d6030c34a8111021e026c07b803f0e5a1a7c07c80e50dee071a01fc33b0e4221940a08cfc8077276c4b189c9065220ec50a82fb03262c5444c8695135e0b84214806b007613bc24e850f07ea02f44c6825303060dac03d803f0df6182c02c893706660bac390801e807f1bdc62f83908077276c01ac5a3076200be34a8111021e01ea010c429002f001434a829915fa159c07c80e500ca070402685a9077e16fc315401180c627244b18329107a1f2c54d80050d2a2f7c670819f077e00444a7886506761cb42b384cc8023133401a8428801b348419480171d65002e00c8713133d001e06180a31825001602f8063003200844cf89c913a600140528329009d001601089d307c600844e9803b0c5e0084021894f00c6006c00c899f1392146c4228821007e21ac41d8b15107a1f2c54d882513a6278444c89af19aa1c5c6e6849d12f200bc09987f30122194c05c898d12c601140038005034a002c0208ab100a60cec2f085670996) (ReplayFast.packedGroup 4 0x14000800b0e2a08b200ac0050002002c0318019002a006c754801380161a1435a80130252031c51b80c300f63afc03483eb17590056002800100163aa434286b50c1e076c33780ed01d23cfc03080770dea0142009c6850d6a183c1d4866f184a03140ed80e91e7d002e34280c10016003e07280c501c20af403d400b86ca0a7c5f3820706660cdc03d83830456003c03280dd01f2016a004c0770226040a000c00500c600640008eeb006e11e41088063000a00640008eeb006e11e40194001800a10ec0058013001602ac0318325000a1a14060800b0012006c32d801500020f04002868501821bfc423877710762c5450a8a930cb6004451f82d50326034c00b87370d4a04a40b8839100f602c4059883f0ace007c0708be715ae0cca00bc5ab0b5a072c03887a50f8e01542ee8da1107d000637f88470eee20ec58a8a15152620f43e58a9b008e272c4ad894719aa004416982d5016e09040a189a70f421ec441786550186005c39b837f00da00040ee40178b4616b40818da115f1005600580190311002e00c80630012006c37f883b162a285454980050016005405a865b1bd21c544a8896f0022194c4b4847912c9005638a89668017001434286b50c1e19bc062812901820b8c0b8812307222f9c1998ad301f2007a004c0050016)) (q (ReplayFast.packedGroup 3 0x34e40a1819f1c3d0036007806f003200143428001001e02840318011184a34e400a8715133e27244b18057149e003200ac29b011a024a008c063003602d4002865b003225e44a8809d10ea259c4b68939065220f441d8845108e2a6c3e58a93142a2c5441087770482346471c82d50022073400a89710c9e064c0ec80170e6e3f943558415000e085401284f8802f0ca44238777002d005635a8d0c80030014000802d002a002c09b4015800200b409b800f800a1a1400780050d0a03045f3820700f6005400e8ad30462049c6f6401d97ce0cd41158124802b1a140608be70012023c11580cd05750006002843b002a) (q (ReplayFast.packedGroup 2 0x71c06e80f901f61cb4004858d017606d2003c019000a0004006800b0142018c00d800f0022008c37f88470eee2114410883b162a2a4c41e87cb15361a144bc896712da24e475f8969002600ac4b8837b000d00460618b08801f002c3048685018e033480a8d38800f259c05b897110ea25a400382e103c2) (ReplayFast.packedGroup 1 0xc013800500c60064000800d001602840048c25000e00c2004c00f0022002c3048685021e3f9469c862500f6156c80a81bd07a6)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h45 h52 h58 h59 h61 h64 h76 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u52 Z958 52),Z1777,Z2485⟩,⟨⟨(R u71 Z312 71),(R Z3922 u45 45),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R u7 Z1978 7),(R Z2776 u56 56)⟩,⟨⟨(R u76 Z569 76),Z4000,(R u76 Z569 76),(R u76 Z569 76)⟩,(R u32 Z1388 32),(R Z2217 u123 123),Z3097⟩,⟨⟨(R Z789 u96 96),Z4105,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1571,Z2361,Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3762,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1031,Z1827,Z2577⟩,⟨⟨(R u65 Z396 65),Z3942,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1257 121),Z2022,Z2797⟩,⟨⟨Z618,Z4036,Z618,Z618⟩,Z1455,Z2250,Z3200⟩,⟨⟨Z847,(R Z4123 u45 45),Z847,Z847⟩,Z1640,Z2381,Z3424⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3861,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u6 Z1069 6),Z1886,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u76 Z451 76),(R Z3962 u45 45),(R u76 Z451 76),(R u76 Z451 76)⟩,Z1312,(R u121 Z2106 121),(R u120 Z2839 120)⟩,⟨⟨(R u70 Z668 70),(R Z4054 u45 45),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1485 32),(R u76 Z2267 76),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z889,Z4141,Z889,Z889⟩,Z1695,Z2416,Z3546⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3897,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,(R u70 Z1940 70),Z2730⟩,⟨⟨(R u76 Z504 76),Z3982,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1359,(R Z2166 u122 122),(R u120 Z2899 120)⟩,⟨⟨(R u71 Z720 71),Z4075,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1528 u96 96),(R Z2326 u125 125),Z3317⟩,⟨⟨Z926,Z4161,Z926,Z926⟩,Z1736,(R Z2456 u64 64),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,Z983,Z1784,(R u121 Z2519 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3927,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,(R u71 Z1993 71),(R u120 Z2783 120)⟩,⟨⟨(R u76 Z576 76),Z4004,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u76 Z1404 76),(R Z2222 u123 123),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4110,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1576,Z2366,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3803,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1037,Z1836,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3948,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1263,(R u120 Z2045 120),Z2819⟩,⟨⟨(R Z627 u69 69),Z4040,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1462,Z2254,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z860,Z4127,Z860,Z860⟩,(R (R Z1661 u41 41) u49 49),Z2389,Z3446⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3866,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1076 6),(R Z1900 u69 69),(R u52 Z2650 52)⟩,⟨⟨(R u76 Z459 76),Z3966,(R u76 Z459 76),(R u76 Z459 76)⟩,(R Z1320 u122 122),Z2117,Z2844⟩,⟨⟨(R u70 Z676 70),Z4058,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1493 32),Z2303,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z896,Z4146,Z896,Z896⟩,Z1707,Z2421,Z3563⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3902,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1118 7),(R u70 Z1947 70),Z2739⟩,⟨⟨Z512,Z3986,Z512,Z512⟩,(R Z1371 u123 123),Z2170,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u71 Z727 71),Z4080,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1533 u96 96),Z2340,Z3321⟩,⟨Z933,Z1745,Z2462,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z999 u116 116),Z1795,(R u121 Z2528 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3933,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u120 Z1196 120),(R u71 Z2000 71),Z2787⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4010,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u76 Z1411 76),Z2226,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u65 Z828 65),(R Z4114 u45 45),(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1584 u96 96),Z2371,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1045,(R Z1848 u116 116),(R u52 Z2601 52)⟩,⟨⟨Z417,Z3952,Z417,Z417⟩,(R (R Z1292 u25 25) u58 58),(R u120 Z2054 120),(R Z2829 u56 56)⟩,⟨⟨(R u6 Z644 6),Z4045,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1476 u125 125),(R u76 Z2258 76),Z3211⟩,⟨⟨Z873,(R Z4132 u45 45),Z873,Z873⟩,(R u65 Z1676 65),Z2401,Z3500⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3876,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1091 70),(R u6 Z1912 6),(R u52 Z2657 52)⟩,⟨⟨Z472,Z3970,Z472,Z472⟩,(R Z1343 u25 25),(R (R Z2141 u41 41) u58 58),Z2849⟩,⟨⟨Z686,Z4063,Z686,Z686⟩,Z1499,Z2309,(R u120 Z3295 120)⟩,⟨⟨Z902,Z4151,Z902,Z902⟩,Z1721,Z2427,Z3572⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3909,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),Z1952,(R Z2748 u125 125)⟩,⟨⟨Z526,Z3992,Z526,Z526⟩,Z1375,(R (R Z2194 u41 41) u59 59),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z735,Z4084,Z735,Z735⟩,(R u32 Z1537 32),Z2345,Z3333⟩,⟨Z942,Z1754,Z2469,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1003 u116 116),Z1804,Z2537⟩,⟨⟨Z368,Z3937,Z368,Z368⟩,(R u121 Z1249 121),Z2005,(R u120 Z2792 120)⟩,⟨⟨Z610,Z4014,Z610,Z610⟩,(R u76 Z1421 76),Z2234,Z3158⟩,⟨⟨(R u65 Z835 65),Z4118,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R u32 Z1609 32) u64 64),Z2377,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1054 u69 69),Z1852,Z2633⟩,⟨⟨(R Z442 u12 12),Z3958,(R Z442 u12 12),(R Z442 u12 12)⟩,Z1297,(R u121 Z2098 121),(R u120 Z2835 120)⟩,⟨⟨(R u6 Z653 6),Z4049,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1480 u125 125),Z2263,Z3245⟩,⟨⟨Z880,(R Z4137 u45 45),Z880,Z880⟩,(R u65 Z1684 65),Z2412,Z3512⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3881,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1099 70),(R u6 Z1923 6),(R u52 Z2667 52)⟩,⟨⟨(R Z495 u12 12),Z3976,(R Z495 u12 12),(R Z495 u12 12)⟩,(R Z1347 u59 59),Z2154,(R u120 Z2888 120)⟩,⟨⟨(R u7 Z703 7),Z4070,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1516,Z2317,Z3302⟩,⟨⟨Z913,Z4156,Z913,Z913⟩,Z1727,Z2434,Z3578⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3916,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1144 71),(R u7 Z1968 7),Z2753⟩,⟨⟨(R u76 Z560 76),Z3996,(R u76 Z560 76),(R u76 Z560 76)⟩,(R u32 Z1380 32),Z2201,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z766 76),Z4089,(R u76 Z766 76),(R u76 Z766 76)⟩,(R u32 Z1541 32),Z2357,Z3341⟩,⟨Z950,Z1769,Z2477,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,Z972,Z1778,Z2486⟩,⟨⟨(R u71 Z313 71),Z3924,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),Z1979,(R u120 Z2780 120)⟩,⟨⟨(R u76 Z572 76),Z4001,(R u76 Z572 76),(R u76 Z572 76)⟩,Z1390,(R Z2219 u123 123),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z792,Z4106,Z792,Z792⟩,Z1572,Z2362,Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3763,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1032,Z1829,Z2586⟩,⟨⟨(R u65 Z399 65),Z3945,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1258 121),(R Z2034 u56 56),Z2804⟩,⟨⟨Z619,Z4037,Z619,Z619⟩,Z1456,Z2251,Z3204⟩,⟨⟨Z850,Z4124,Z850,Z850⟩,(R u1 Z1644 1),Z2382,Z3425⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3862,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u6 Z1071 6),Z1889,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z453,Z3963,Z453,Z453⟩,(R Z1317 u122 122),(R u121 Z2107 121),(R u120 Z2840 120)⟩,⟨⟨(R u70 Z670 70),Z4055,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,(R u76 Z2268 76),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z892,Z4142,Z892,Z892⟩,Z1698,Z2418,Z3547⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3898,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,(R u70 Z1941 70),Z2733⟩,⟨⟨(R u76 Z506 76),Z3983,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1360,(R Z2167 u122 122),(R u120 Z2900 120)⟩,⟨⟨(R u71 Z721 71),Z4076,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1529 u96 96),(R Z2327 u125 125),Z3318⟩,⟨⟨Z928,Z4165,Z928,Z928⟩,Z1741,(R Z2458 u64 64),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,Z985,Z1786,(R u121 Z2522 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3928,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,(R u71 Z1994 71),Z2784⟩,⟨⟨(R u76 Z577 76),Z4005,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1405,Z2223,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u65 Z821 65),Z4111,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1578,Z2367,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3811,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1039,Z1838,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z408 65),Z3949,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1269,Z2048,Z2823⟩,⟨⟨(R Z628 u69 69),Z4041,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1466,Z2255,(R Z3208 u125 125)⟩,⟨⟨Z863,Z4129,Z863,Z863⟩,(R u65 Z1670 65),Z2390,Z3477⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3868,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1077 6),(R Z1901 u69 69),(R u52 Z2651 52)⟩,⟨⟨(R u76 Z460 76),Z3967,(R u76 Z460 76),(R u76 Z460 76)⟩,(R Z1321 u122 122),Z2135,Z2845⟩,⟨⟨(R u70 Z677 70),Z4060,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1494 32),Z2304,Z3291⟩,⟨⟨Z897,Z4147,Z897,Z897⟩,Z1710,Z2422,Z3564⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3906,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1120 7),(R u70 Z1949 70),Z2742⟩,⟨⟨Z513,Z3987,Z513,Z513⟩,(R Z1372 u123 123),Z2188,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u71 Z729 71),(R Z4081 u45 45),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2341,Z3327⟩,⟨Z935,Z1746,Z2464,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1000 u116 116),Z1798,(R u121 Z2529 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3934,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u120 Z1202 120),(R u71 Z2002 71),Z2788⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z4011,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u76 Z1415 76),Z2228,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u65 Z830 65),Z4115,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1585 u96 96),Z2372,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1048,(R Z1849 u116 116),Z2613⟩,⟨⟨Z421,Z3955,Z421,Z421⟩,(R (R Z1293 u25 25) u58 58),Z2059,(R Z2830 u56 56)⟩,⟨⟨(R u6 Z648 6),Z4046,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1477 u125 125),(R u76 Z2259 76),(R u61 Z3226 61)⟩,⟨⟨Z875,(R Z4133 u45 45),Z875,Z875⟩,(R u65 Z1679 65),Z2409,Z3501⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3878,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1093 70),(R u6 Z1918 6),(R u52 Z2661 52)⟩,⟨⟨Z474,Z3973,Z474,Z474⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2142 u41 41) u58 58),Z2850⟩,⟨⟨(R u7 Z691 7),Z4065,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1512,Z2311,Z3296⟩,⟨⟨Z903,Z4152,Z903,Z903⟩,Z1722,Z2430,Z3574⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3910,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1130 7),Z1958,(R Z2750 u125 125)⟩,⟨⟨(R u76 Z556 76),Z3993,(R u76 Z556 76),(R u76 Z556 76)⟩,(R u32 Z1376 32),(R Z2195 u59 59),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z739,Z4085,Z739,Z739⟩,(R u32 Z1538 32),Z2346,Z3335⟩,⟨Z945,Z1757,Z2472,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3756,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1011,(R u52 Z1811 52),Z2541⟩,⟨⟨(R u1 Z370 1),Z3938,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1251 121),Z2011,(R u120 Z2793 120)⟩,⟨⟨Z612,Z4032,Z612,Z612⟩,(R Z1423 u96 96),Z2235,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z837 65),Z4120,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R u32 Z1610 32) u64 64),Z2378,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1057,(R (R Z1874 u5 5) u45 45),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R Z443 u12 12),Z3959,(R Z443 u12 12),(R Z443 u12 12)⟩,Z1300,(R u121 Z2100 121),(R u120 Z2836 120)⟩,⟨⟨(R u70 Z661 70),Z4051,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,(R u76 Z2264 76),Z3246⟩,⟨⟨Z882,(R Z4138 u45 45),Z882,Z882⟩,(R u65 Z1685 65),Z2413,Z3517⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3883,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1100 70),(R u6 Z1924 6),Z2700⟩,⟨⟨(R Z496 u12 12),Z3977,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1349,Z2156,(R u120 Z2889 120)⟩,⟨⟨(R u7 Z706 7),Z4071,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1517,Z2320,(R u120 Z3304 120)⟩,⟨⟨Z916,Z4157,Z916,Z916⟩,Z1730,Z2435,Z3579⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3918,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),(R u7 Z1971 7),Z2758⟩,⟨⟨(R u76 Z562 76),(R Z3997 u45 45),(R u76 Z562 76),(R u76 Z562 76)⟩,(R u32 Z1382 32),Z2203,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z769,Z4102,Z769,Z769⟩,(R u32 Z1543 32),Z2358,Z3355⟩,⟨Z951,Z1772,Z2482,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R u1 Z17 1),(R u1 Z17 1)⟩,Z978,Z1780,Z2487⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3925,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),(R u71 Z1988 71),(R u120 Z2781 120)⟩,⟨⟨(R u76 Z574 76),Z4002,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u32 Z1393 32),(R Z2220 u123 123),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z4107,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1573,Z2363,Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3776,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1034,Z1830,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u65 Z402 65),Z3946,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1260 121),(R u120 Z2040 120),Z2806⟩,⟨⟨Z622,Z4038,Z622,Z622⟩,Z1457,Z2252,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z854,Z4125,Z854,Z854⟩,(R u1 Z1647 1),Z2387,Z3427⟩⟩,⟨⟨⟨Z190,Z3863,Z190,Z190⟩,(R u6 Z1073 6),Z1892,(R Z2646 u123 123)⟩,⟨⟨Z454,Z3964,Z454,Z454⟩,(R Z1318 u122 122),(R u121 Z2109 121),(R u120 Z2841 120)⟩,⟨⟨(R u70 Z673 70),Z4056,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1488,(R u76 Z2269 76),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z894,Z4144,Z894,Z894⟩,Z1701,Z2419,Z3548⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3900,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1113 7),(R u70 Z1944 70),Z2736⟩,⟨⟨(R u76 Z507 76),Z3984,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1365,(R Z2168 u122 122),(R u120 Z2901 120)⟩,⟨⟨(R u71 Z723 71),Z4078,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1530 u96 96),(R Z2328 u125 125),Z3319⟩,⟨⟨Z929,Z4166,Z929,Z929⟩,Z1742,(R Z2460 u64 64),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,Z988,Z1789,(R u121 Z2523 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3929,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1186 u56 56),(R u71 Z1997 71),Z2785⟩,⟨⟨(R u76 Z578 76),Z4006,(R u76 Z578 76),(R u76 Z578 76)⟩,(R u76 Z1409 76),Z2224,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u65 Z824 65),Z4112,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1579,Z2368,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3817,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1041,(R Z1846 u116 116),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u65 Z409 65),Z3950,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1286,(R u120 Z2049 120),Z2824⟩,⟨⟨(R Z631 u69 69),Z4042,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1468,(R u76 Z2256 76),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z868,Z4130,Z868,Z868⟩,(R u65 Z1673 65),Z2392,Z3479⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3874,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),(R Z1902 u69 69),(R u52 Z2655 52)⟩,⟨⟨(R u76 Z463 76),Z3968,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1322,(R (R Z2138 u41 41) u58 58),Z2846⟩,⟨⟨(R u70 Z679 70),Z4061,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1496 32),Z2306,(R u120 Z3292 120)⟩,⟨⟨Z898,Z4148,Z898,Z898⟩,Z1716,Z2424,Z3566⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3907,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1122 7),(R u70 Z1950 70),Z2745⟩,⟨⟨Z516,Z3988,Z516,Z516⟩,(R Z1373 u123 123),(R (R Z2191 u41 41) u59 59),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u71 Z730 71),Z4082,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1535 32),Z2342,Z3328⟩,⟨Z937,Z1748,Z2467,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1001 u116 116),Z1799,(R u121 Z2531 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3935,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1210 u96 96),(R u71 Z2003 71),(R u120 Z2790 120)⟩,⟨⟨Z607,Z4012,Z607,Z607⟩,Z1416,Z2229,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u65 Z832 65),Z4116,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1590 32),Z2374,Z3410⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1051 u69 69),(R Z1850 u116 116),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z431,Z3956,Z431,Z431⟩,(R Z1295 u58 58),(R u121 Z2093 121),(R u120 Z2833 120)⟩,⟨⟨(R u6 Z650 6),Z4047,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),Z2260,(R u61 Z3227 61)⟩,⟨⟨Z876,(R Z4134 u45 45),Z876,Z876⟩,(R u65 Z1681 65),Z2410,Z3505⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3879,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1095 70),(R u6 Z1920 6),(R u52 Z2662 52)⟩,⟨⟨Z490,Z3974,Z490,Z490⟩,(R (R Z1345 u25 25) u59 59),(R Z2143 u58 58),Z2858⟩,⟨⟨(R u7 Z694 7),Z4067,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1513,Z2313,(R u120 Z3298 120)⟩,⟨⟨Z907,Z4153,Z907,Z907⟩,Z1724,Z2432,Z3575⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3911,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1139 71),(R u7 Z1965 7),(R Z2751 u125 125)⟩,⟨⟨(R u76 Z557 76),Z3994,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1377,(R (R Z2196 u41 41) u59 59),(R u121 Z2942 121)⟩,⟨⟨(R u32 Z749 32),Z4087,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1539 32),(R Z2354 u45 45),Z3337⟩,⟨Z947,Z1760,Z2473,Z3645⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,(R Z1025 u5 5),Z1821,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u1 Z379 1),Z3940,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1252 121),Z2013,(R u120 Z2794 120)⟩,⟨⟨Z613,Z4033,Z613,Z613⟩,Z1428,Z2237,Z3198⟩,⟨⟨Z840,Z4121,Z840,Z840⟩,(R (R u32 Z1612 32) u64 64),Z2379,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1060 6),Z1880,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u76 Z448 76),Z3960,(R u76 Z448 76),(R u76 Z448 76)⟩,Z1303,(R u121 Z2102 121),(R u120 Z2837 120)⟩,⟨⟨(R u70 Z664 70),Z4052,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1482 32),(R u76 Z2265 76),Z3247⟩,⟨⟨Z884,(R Z4139 u45 45),Z884,Z884⟩,Z1687,Z2414,Z3519⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3886,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1102 70),(R u70 Z1935 70),(R Z2723 u49 49)⟩,⟨⟨(R u76 Z501 76),Z3978,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1354,Z2161,(R u120 Z2893 120)⟩,⟨⟨(R u71 Z714 71),Z4072,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,(R Z2323 u125 125),(R u120 Z3307 120)⟩,⟨⟨Z921,Z4159,Z921,Z921⟩,Z1731,Z2439,Z3591⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3920,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),(R u7 Z1976 7),Z2770⟩,⟨⟨(R u76 Z563 76),(R Z3998 u45 45),(R u76 Z563 76),(R u76 Z563 76)⟩,Z1384,Z2211,Z3052⟩,⟨⟨(R u76 Z772 76),Z4103,(R u76 Z772 76),(R u76 Z772 76)⟩,(R u32 Z1544 32),Z2359,Z3372⟩,⟨Z952,Z1774,Z2483,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3707,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,Z1783,(R u121 Z2516 121)⟩,⟨⟨Z315,Z3926,Z315,Z315⟩,(R u71 Z1156 71),(R u71 Z1991 71),(R u120 Z2782 120)⟩,⟨⟨(R u76 Z575 76),Z4003,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1403,(R Z2221 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),Z4108,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1575,Z2365,Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3789,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1035,Z1832,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u65 Z403 65),Z3947,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1261 121),(R u120 Z2043 120),Z2817⟩,⟨⟨Z625,(R Z4039 u45 45),Z625,Z625⟩,Z1460,(R u76 Z2253 76),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z856,Z4126,Z856,Z856⟩,(R u1 Z1653 1),Z2388,Z3443⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3864,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1074 6),Z1895,(R u52 Z2649 52)⟩,⟨⟨Z457,Z3965,Z457,Z457⟩,(R Z1319 u122 122),Z2112,Z2843⟩,⟨⟨(R u70 Z674 70),Z4057,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1492 32),Z2270,(R Z3262 u123 123)⟩,⟨⟨Z895,Z4145,Z895,Z895⟩,Z1704,Z2420,Z3550⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3901,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1116 7),(R u70 Z1946 70),Z2738⟩,⟨⟨(R u76 Z510 76),Z3985,(R u76 Z510 76),(R u76 Z510 76)⟩,(R Z1370 u123 123),(R Z2169 u122 122),(R u120 Z2905 120)⟩,⟨⟨(R u71 Z726 71),Z4079,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1531 u96 96),Z2329,Z3320⟩,⟨⟨Z931,Z4167,Z931,Z931⟩,Z1744,(R Z2461 u64 64),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,Z1794,(R u121 Z2525 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3930,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u120 Z1193 120),(R u71 Z1999 71),Z2786⟩,⟨⟨(R u76 Z579 76),Z4009,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1410,Z2225,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u65 Z826 65),Z4113,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1581 u96 96),Z2369,Z3386⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,Z1043,Z1847,Z2594⟩,⟨⟨(R u65 Z411 65),Z3951,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1291 u25 25) u58 58),(R u120 Z2051 120),(R Z2828 u56 56)⟩,⟨⟨Z633,Z4043,Z633,Z633⟩,Z1471,Z2257,(R Z3210 u122 122)⟩,⟨⟨Z872,Z4131,Z872,Z872⟩,(R u65 Z1675 65),Z2399,Z3491⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3875,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),Z1905,(R u52 Z2656 52)⟩,⟨⟨Z466,Z3969,Z466,Z466⟩,Z1339,(R (R Z2140 u41 41) u58 58),Z2847⟩,⟨⟨Z682,Z4062,Z682,Z682⟩,(R u32 Z1497 32),Z2307,Z3293⟩,⟨⟨Z900,Z4150,Z900,Z900⟩,Z1720,Z2425,Z3569⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3908,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1127 7),(R u70 Z1951 70),(R Z2747 u125 125)⟩,⟨⟨Z519,Z3991,Z519,Z519⟩,(R Z1374 u123 123),(R (R Z2193 u41 41) u59 59),(R u120 Z2909 120)⟩,⟨⟨(R u71 Z732 71),Z4083,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1536 32),Z2343,Z3331⟩,⟨Z939,Z1751,Z2468,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1002 u116 116),Z1800,(R u121 Z2532 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3936,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1246 121),(R u71 Z2004 71),(R u120 Z2791 120)⟩,⟨⟨Z609,Z4013,Z609,Z609⟩,(R u76 Z1417 76),Z2231,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u65 Z834 65),Z4117,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1601 32),Z2376,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1053 u69 69),(R Z1851 u116 116),Z2632⟩,⟨⟨Z440,Z3957,Z440,Z440⟩,Z1296,(R u121 Z2096 121),(R u120 Z2834 120)⟩,⟨⟨(R u6 Z651 6),Z4048,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1479 u125 125),(R u76 Z2262 76),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z878,(R Z4135 u45 45),Z878,Z878⟩,(R u65 Z1682 65),Z2411,Z3510⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3880,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1097 70),(R u6 Z1921 6),(R u52 Z2663 52)⟩,⟨⟨Z493,Z3975,Z493,Z493⟩,(R (R Z1346 u25 25) u59 59),Z2150,(R u120 Z2887 120)⟩,⟨⟨(R u7 Z697 7),(R Z4068 u45 45),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1514,Z2315,(R u120 Z3301 120)⟩,⟨⟨Z909,Z4155,Z909,Z909⟩,Z1725,Z2433,Z3577⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3912,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1142 71),(R u7 Z1967 7),(R Z2752 u125 125)⟩,⟨⟨(R u76 Z559 76),Z3995,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1379,Z2198,(R u121 Z2943 121)⟩,⟨⟨(R u32 Z755 32),Z4088,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1540 32),Z2356,Z3339⟩,⟨Z948,Z1763,Z2475,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3760,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1028 u5 5),Z1826,Z2573⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3941,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 Z1255 121),Z2016,Z2796⟩,⟨⟨Z616,Z4034,Z616,Z616⟩,(R Z1449 u25 25),Z2240,Z3199⟩,⟨⟨Z845,Z4122,Z845,Z845⟩,(R (R u32 Z1613 32) u64 64),Z2380,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1065 6),Z1883,(R Z2643 u116 116)⟩,⟨⟨(R u76 Z450 76),(R Z3961 u45 45),(R u76 Z450 76),(R u76 Z450 76)⟩,Z1307,(R u121 Z2104 121),(R u120 Z2838 120)⟩,⟨⟨(R u70 Z667 70),Z4053,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1483 32),Z2266,Z3257⟩,⟨⟨Z886,Z4140,Z886,Z886⟩,Z1693,Z2415,Z3545⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3896,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),(R u70 Z1938 70),Z2729⟩,⟨⟨(R u76 Z503 76),Z3981,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1356,(R Z2164 u122 122),(R u120 Z2894 120)⟩,⟨⟨(R u71 Z717 71),Z4074,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1526,(R Z2325 u125 125),(R Z3313 u96 96)⟩,⟨⟨Z925,Z4160,Z925,Z925⟩,Z1733,Z2442,Z3613⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3921 u45 45),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),(R u7 Z1977 7),Z2771⟩,⟨⟨(R u76 Z568 76),Z3999,(R u76 Z568 76),(R u76 Z568 76)⟩,(R u32 Z1386 32),Z2214,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u76 Z778 76),(R Z4104 u45 45),(R u76 Z778 76),(R u76 Z778 76)⟩,Z1552,Z2360,Z3373⟩,⟨(R u52 Z955 52),Z1775,Z2484,Z3683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
