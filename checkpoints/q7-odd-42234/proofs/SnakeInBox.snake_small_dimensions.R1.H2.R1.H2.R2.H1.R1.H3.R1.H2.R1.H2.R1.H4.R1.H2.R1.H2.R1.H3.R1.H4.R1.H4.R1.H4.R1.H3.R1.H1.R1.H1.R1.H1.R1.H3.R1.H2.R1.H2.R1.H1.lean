import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 8523833403) (lf 286727) (lf 286727)) (node (lf 11611218085) (lf 1089648) (lf 11611218085) (lf 11611218085)) (lf 855787295844221082) (lf 6510256153)) (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 15704342545) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 96114251522628260181950494) (lf 52232909938767)) (node (node (lf 18143619768341) (lf 3522871) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751766697) (lf 105565599039546) (lf 106114751766697) (lf 106114751766697)) (lf 1459208065340948484) (lf 61029808365607)) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (node (lf 35737953558581) (lf 139654620758136) (lf 35737953558581) (lf 35737953558581)) (lf 5436465227) (lf 69826438324271))) (node (node (node (lf 172037) (lf 69826438225983) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 12214255623) (lf 96218610196643) (lf 96218610196643)) (lf 68723839311925) (lf 121510733439131)) (node (node (lf 1812127763) (lf 3326223) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 10201251864) (lf 3020251173) (lf 3020251173)) (lf 140200551833759) (lf 1144037465621381278)) (node (node (lf 828750302635278472) (lf 3195205) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12550840499) (lf 128655746220096) (lf 12550840499) (lf 12550840499)) (lf 15637995717) (lf 66528037642343)) (node (node (lf 1318945) (lf 3539321) (lf 1318945) (lf 1318945)) (lf 35737953443865) (lf 16040714443) (lf 7584211025))) (node (node (node (lf 11342651529) (lf 1153061708850118846) (lf 11342651529) (lf 11342651529)) (node (lf 26940786663461) (lf 15704342535) (lf 26940786663461) (lf 26940786663461)) (lf 106115557138589) (lf 68725718605909)) (node (node (lf 46732801122323) (lf 3244321) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 123156577386536) (lf 3288719399) (lf 3288719399)) (lf 106115691421857) (lf 1153045214564942032)) (node (node (lf 120409073901723) (lf 3424597) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608667668) (lf 15435874390) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 50033081278531) (lf 7181459531)) (node (node (lf 123708011454617) (lf 3539327) (lf 123708011454617) (lf 123708011454617)) (lf 136902151184565) (lf 5839167571) (lf 2023651))) (node (node (node (lf 253969) (lf 1157564759124213952) (lf 253969) (lf 253969)) (node (lf 97318121808009) (lf 12214255633) (lf 97318121808009) (lf 97318121808009)) (lf 69823350956091) (lf 139103053766813)) (node (node (lf 30238650343447) (lf 3244331) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452267) (lf 12080513076) (lf 16040452267) (lf 16040452267)) (lf 9445602264933327044768) (lf 1859747)) (node (node (lf 10537361557) (lf 3342687) (lf 10537361557) (lf 10537361557)) (node (lf 11437233557518980268054) (lf 136354475212896) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1053962173398212802) (lf 8389484621)) (node (node (lf 12013838499) (lf 12483338298) (lf 12013838499) (lf 12013838499)) (lf 34638576115755) (lf 5839151127) (lf 141303956300009)))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 16912523388) (lf 1368103) (lf 1368103)) (lf 1548349) (lf 1549304248956256280)) (node (node (lf 270353) (lf 3227913) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 16643981329) (lf 129204361732267) (lf 129204361732267)) (lf 140200686117051) (lf 69825364451359)) (node (node (lf 2214797333) (lf 3506491) (lf 2214797333) (lf 2214797333)) (node (lf 864788446778294416) (lf 123157785346106) (lf 864788446778294416) (lf 864788446778294416)) (lf 1679557) (lf 13208337187768711561254)) (node (node (lf 6375858207) (lf 3482023) (lf 6375858207) (lf 6375858207)) (lf 35737953558569) (lf 6375989323) (lf 131407411994831))) (node (node (node (lf 1220741) (lf 14093884496544365527102) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 12885426183) (lf 127005338443943) (lf 127005338443943)) (lf 68723570810909) (lf 122610245001371)) (node (node (lf 10403094675) (lf 3277077) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 128653061865496) (lf 4094009381) (lf 4094009381)) (lf 9371810785588751483038) (lf 6510338129)) (node (node (lf 50029859659795) (lf 3342663) (lf 50029859659795) (lf 50029859659795)) (node (lf 12282388643) (lf 139650862661696) (lf 12282388643) (lf 12282388643)) (lf 15638077637) (lf 16712016103)) (node (node (lf 53330676293661) (lf 3391869) (lf 53330676293661) (lf 53330676293661)) (lf 106115288719541) (lf 8781650092566125297862) (lf 62129856716849))) (node (node (node (lf 630801) (lf 141304359002361) (lf 630801) (lf 630801)) (node (lf 57727649128485) (lf 16643981319) (lf 57727649128485) (lf 57727649128485)) (lf 139100905971885) (lf 53332555767885)) (node (node (lf 83417800140907063963435012) (lf 3227941) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 136350717116456) (lf 4228243499) (lf 4228243499)) (lf 141300197744801) (lf 1153045214564843680)) (node (node (lf 1286173) (lf 3473751) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 16912449622) (lf 103916265447573) (lf 103916265447573)) (lf 113813212455107) (lf 58830516477995)) (node (node (lf 8265006124671624741008) (lf 1187845) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115288604825) (lf 6107619411) (lf 1859763))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 12885426193) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823350956079) (lf 1008927827197264028)) (node (node (lf 47832447049751) (lf 3522863) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 102266795671606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5570617411) (lf 15772442819)) (node (node (lf 12684894365) (lf 3195235) (lf 12684894365) (lf 12684894365)) (node (lf 135802505339063) (lf 15435956326) (lf 135802505339063) (lf 135802505339063)) (lf 5436448837) (lf 1639371844128178220)) (node (node (lf 15235113123) (lf 1089620) (lf 15235113123) (lf 15235113123)) (lf 94905178124557991190806554) (lf 52232641470535) (lf 140754200477928)))) (node (node (node (node (lf 1335431) (lf 17181941980) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 1105937) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311931) (lf 104576584825608357357961290)) (node (node (lf 1319057) (lf 3260685) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 17046683665) (lf 102816082649251) (lf 102816082649251)) (lf 140200686117039) (lf 123710025195727)) (node (node (lf 101715631349911) (lf 3277119) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557187619) (lf 136351925076026) (lf 3557187619) (lf 3557187619)) (lf 12027664488512300269574) (lf 135805189808295)) (node (node (lf 14966595743) (lf 3473779) (lf 14966595743) (lf 14966595743)) (lf 66524279136297) (lf 7449862223) (lf 140203773452495))) (node (node (node (lf 188423) (lf 141304358953151) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 704519) (lf 127005875298467) (lf 127005875298467)) (lf 106115557187741) (lf 999920078253801626)) (node (node (lf 12013723795) (lf 3162395) (lf 12013723795) (lf 12013723795)) (node (lf 11611234469) (lf 139648178307096) (lf 11611234469) (lf 11611234469)) (lf 35738356260921) (lf 12986944728738600452128)) (node (node (lf 10404368998033204142098) (lf 3457359) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 6863008549520194945170) (lf 15435874388) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 114362498449544) (lf 136904835915945)) (node (node (lf 106113677910173) (lf 3506557) (lf 106113677910173) (lf 106113677910173)) (lf 106115288719529) (lf 12396644407632502292496) (lf 13577312605488242360368))) (node (node (node (lf 9887797121271134814212) (lf 141304358969537) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347790445215167578120) (lf 17046683655) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9298023808194401697948) (lf 68725987057693)) (node (node (lf 99516339626131) (lf 3227943) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 102266661453876) (lf 7449600047) (lf 7449600047)) (lf 141300197728433) (lf 6913024067)) (node (node (lf 6241361947) (lf 3359067) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163571348) (lf 128657491050586) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206375243971) (lf 130857656139978)) (node (node (lf 2885984291) (lf 10201636888) (lf 2885984291) (lf 2885984291)) (lf 7084382990303170461848) (lf 6107586579) (lf 16712130791))) (node (node (node (lf 1302673) (lf 3260675) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 704529) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823216705591) (lf 1826911)) (node (node (lf 100615582834835) (lf 3424565) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446959) (lf 119858981978166) (lf 62126769446959) (lf 62126769446959)) (lf 13356277955) (lf 15637979301)) (node (node (lf 14832607389) (lf 3424615) (lf 14832607389) (lf 14832607389)) (node (lf 135801968320663) (lf 15704391786) (lf 135801968320663) (lf 135801968320663)) (lf 14027432139) (lf 69826572574827)) (node (node (lf 29140078370853) (lf 14630821978) (lf 29140078370853) (lf 29140078370853)) (lf 103916399648939) (lf 12617996332616565440534) (lf 1153058410315186360)))) (node (node (node (node (lf 1597603) (lf 16980345020) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 11274616839) (lf 56628540203047) (lf 56628540203047)) (lf 68723570860077) (lf 122610379350227)) (node (node (lf 1543675923) (lf 3211535) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 100065759117336) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551866551) (lf 140202833862815)) (node (node (lf 6789122479188201341064) (lf 3440961) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405331) (lf 12885606464) (lf 3691405331) (lf 3691405331)) (lf 15503843527) (lf 9076843046387410583718)) (node (node (lf 12819095703) (lf 3408249) (lf 12819095703) (lf 12819095703)) (lf 66524816023605) (lf 14966989007) (lf 1076488969238724782))) (node (node (node (lf 1237127) (lf 140204310388927) (lf 1237127) (lf 1237127)) (node (lf 8486322021408760414342) (lf 15033171975) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 139100906021045) (lf 53332555817045)) (node (node (lf 7748434236364146507923) (lf 3293467) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992677) (lf 105564391079976) (lf 12684992677) (lf 12684992677)) (lf 11806208975238779502624) (lf 141302345490593)) (node (node (lf 120407060603027) (lf 3244369) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782372) (lf 16912449620) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1663051) (lf 1908905)) (node (node (lf 123708011454623) (lf 3408255) (lf 123708011454623) (lf 123708011454623)) (lf 136901614297257) (lf 15101206735) (lf 811091))) (node (node (node (lf 1417373) (lf 141304224555201) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 11274616849) (lf 101716168335525) (lf 101716168335525)) (lf 1564735) (lf 123709890977997)) (node (node (lf 810733704834072708) (lf 3424553) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819243183) (lf 119858847760436) (lf 12819243183) (lf 12819243183)) (lf 7121298999747529801888) (lf 13060772241828601151522)) (node (node (lf 4093878293) (lf 3277149) (lf 4093878293) (lf 4093878293)) (node (lf 1499191) (lf 139652607492186) (lf 1499191) (lf 1499191)) (lf 129207314800843) (lf 1071985919098699946)) (node (node (lf 6644097059) (lf 12080685108) (lf 6644097059) (lf 6644097059)) (lf 9150449853405299277976) (lf 5704933397) (lf 16577781943))) (node (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 15033171985) (lf 58827831877675) (lf 58827831877675)) (lf 69823216672799) (lf 53332690034719)) (node (node (lf 819738705199775878) (lf 3408183) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 62126769446953) (lf 12214730806) (lf 62126769446953) (lf 62126769446953)) (lf 15235342531) (lf 15168209060)) (node (node (lf 2214846487) (lf 3457387) (lf 2214846487) (lf 2214846487)) (node (lf 9076626847213796245654) (lf 16643981424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832771277) (lf 69826572574799)) (node (node (lf 11342749859) (lf 15436128358) (lf 11342749859) (lf 11342749859)) (lf 105015911276699) (lf 8120967255) (lf 8389615707))))) (node (node (node (node (node (lf 286739) (lf 8255266907) (lf 286739) (lf 286739)) (node (lf 12148088997) (lf 16643981317) (lf 12148088997) (lf 12148088997)) (lf 855787295844155546) (lf 8120868889)) (node (node (lf 927837191354318982) (lf 3383707) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380184383522) (lf 15704662122) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 106115691405495) (lf 69825364451415)) (node (node (lf 1677910037) (lf 3359035) (lf 1677910037) (lf 1677910037)) (node (lf 797232803100295312) (lf 12482936890) (lf 797232803100295312) (lf 797232803100295312)) (lf 13758931139) (lf 56631493189671)) (node (node (lf 6375596059) (lf 3375473) (lf 6375596059) (lf 6375596059)) (node (lf 31339772813353) (lf 139654889193596) (lf 31339772813353) (lf 31339772813353)) (lf 5436465223) (lf 69826438291535))) (node (node (node (lf 303109) (lf 1720444884832075870) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 12214919222) (lf 100616656707747) (lf 100616656707747)) (lf 68723839311917) (lf 121510733373595)) (node (node (lf 5570256915) (lf 3522835) (lf 5570256915) (lf 5570256915)) (node (lf 368683) (lf 119856968712216) (lf 368683) (lf 368683)) (lf 7084410014100092207262) (lf 1144036915530023070)) (node (node (lf 828750302635262088) (lf 3227973) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12148170915) (lf 12885819456) (lf 12148170915) (lf 12148170915)) (lf 13356277897) (lf 62129454243881)) (node (node (lf 35736342749209) (lf 3187075) (lf 35736342749209) (lf 35736342749209)) (lf 66524816023593) (lf 14966972615) (lf 7584210993))) (node (node (node (lf 6198790635083801870468) (lf 1153061708849987774) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174565) (lf 15704580202) (lf 31338833174565) (lf 31338833174565)) (lf 139101174472885) (lf 51133398294557)) (node (node (lf 29139004497941) (lf 3277089) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 126455112319016) (lf 4228259887) (lf 4228259887)) (lf 141300197744829) (lf 1013431976714698912)) (node (node (lf 120409073868947) (lf 3359063) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716973740197) (lf 15704342614) (lf 101716973740197) (lf 101716973740197)) (lf 58829979639883) (lf 7181459499)) (node (node (lf 7084274890716363292816) (lf 57349) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 101716973658265) (lf 6107603027) (lf 2023635))) (node (node (node (lf 385041) (lf 1157564758855778496) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 12215001142) (lf 128105521160357) (lf 128105521160357)) (lf 35738356211759) (lf 139103322218701)) (node (node (lf 47832447000599) (lf 3260715) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 136351522422836) (lf 12819226791) (lf 12819226791)) (lf 9445602263833815416992) (lf 15772475619)) (node (node (lf 12684861595) (lf 3490145) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835849238) (lf 138553498501216) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1679437) (lf 8389484589)) (node (node (lf 11476983971) (lf 12885426181) (lf 11476983971) (lf 11476983971)) (lf 94905178124558541550665770) (lf 6376054855) (lf 141303956299961)))) (node (node (node (node (lf 1335429) (lf 8389369917) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 17046683653) (lf 30239321546787) (lf 30239321546787)) (lf 35738222026805) (lf 1794139)) (node (node (lf 401425) (lf 3178765) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 16644186232) (lf 102815948431523) (lf 102815948431523)) (lf 106115691372719) (lf 69825364418639)) (node (node (lf 1677893641) (lf 3522875) (lf 1677893641) (lf 1677893641)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (lf 1630279) (lf 13208364209916567142438)) (node (node (lf 10805829787) (lf 3359091) (lf 10805829787) (lf 10805829787)) (lf 35737953558553) (lf 7449731147) (lf 131407411994799))) (node (node (node (lf 1351813) (lf 1720444884026638398) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 12886007872) (lf 127005875314855) (lf 127005875314855)) (lf 95507501207548606221221916) (lf 120410684874907)) (node (node (lf 12013707411) (lf 3211543) (lf 12013707411) (lf 12013707411)) (node (lf 368677) (lf 10201464856) (lf 368677) (lf 368677)) (lf 9371810785588483047582) (lf 6510338081)) (node (node (lf 50031738740763) (lf 3162443) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388627) (lf 704596) (lf 12282388627) (lf 12282388627)) (lf 15637979273) (lf 1908967)) (node (node (lf 53330676293657) (lf 3416479) (lf 53330676293657) (lf 53330676293657)) (lf 101717107974313) (lf 1712209) (lf 7584161873))) (node (node (node (lf 368669) (lf 141304359002337) (lf 368669) (lf 368669)) (node (lf 57728185999397) (lf 16644104312) (lf 57728185999397) (lf 57728185999397)) (lf 139100905971869) (lf 68725987057749)) (node (node (lf 83418980732527781374738436) (lf 3309861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 138549740404776) (lf 7449468971) (lf 7449468971)) (lf 106115557171377) (lf 1153045214430625952)) (node (node (lf 2214830107) (lf 3490135) (lf 2214830107) (lf 2214830107)) (node (lf 101716973625493) (lf 17046683734) (lf 101716973625493) (lf 101716973625493)) (lf 120410416455883) (lf 109412288176132714901618730)) (node (node (lf 8265006124671490523280) (lf 1089553) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 136902151184553) (lf 5839151171) (lf 1728691))) (node (node (node (lf 647199) (lf 3195139) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 12886089792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823350956063) (lf 1135030266232520860)) (node (node (lf 84022336846697872777953286) (lf 3211569) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (lf 6644359235) (lf 15772442787)) (node (node (lf 14832378013) (lf 3309923) (lf 14832378013) (lf 14832378013)) (node (lf 135802102669479) (lf 136354877866086) (lf 135802102669479) (lf 135802102669479)) (lf 663629) (lf 1639378441197944876)) (node (node (lf 8338730055520019054755) (lf 704517) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105016045559987) (lf 52232641470487) (lf 1153058410315186360)))) (node (node (node (node (lf 1597575) (lf 17181941948) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 1187975) (lf 56628540153895) (lf 56628540153895)) (lf 33539064504365) (lf 104576584825608357357961242)) (node (node (lf 1450129) (lf 3293453) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 17046839422) (lf 129204361715875) (lf 129204361715875)) (lf 140200686117023) (lf 140202833862875)) (node (node (lf 101715094462601) (lf 3350935) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187603) (lf 138550948364346) (lf 3557187603) (lf 3557187603)) (lf 12027736546106338197510) (lf 9076870068535266394310)) (node (node (lf 10671579287) (lf 3539315) (lf 10671579287) (lf 10671579287)) (lf 66524279136281) (lf 100949364644900102929465414) (lf 140203773452463))) (node (node (node (lf 319495) (lf 141304358887647) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 1106006) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472891) (lf 990912328639266970)) (node (node (lf 14161207443) (lf 3195163) (lf 14161207443) (lf 14161207443)) (node (lf 12684992683) (lf 98967321215016) (lf 12684992683) (lf 12684992683)) (lf 35738356228145) (lf 141302345490653)) (node (node (lf 102815008792731) (lf 3490127) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 15704342612) (lf 1482805) (lf 1482805)) (lf 127556637982856) (lf 15638257833)) (node (node (lf 123705863954589) (lf 3539325) (lf 123705863954589) (lf 123705863954589)) (lf 106115288719513) (lf 12396716465226540220432) (lf 1007715))) (node (node (node (lf 1286289) (lf 141304358772929) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582280) (lf 17046757502) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9298023808194401632412) (lf 68725718556749)) (node (node (lf 99516339658901) (lf 3309863) (lf 99516339658901) (lf 99516339658901)) (node (lf 91277957943850287122169894) (lf 105565196386356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 141300197728417) (lf 6913024035)) (node (node (lf 2214830101) (lf 3391835) (lf 2214830101) (lf 2214830101)) (node (lf 828761849185206420) (lf 14630649946) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314784459) (lf 130857656139946)) (node (node (lf 6644080675) (lf 11274616837) (lf 6644080675) (lf 6644080675)) (lf 9150449853405433594024) (lf 14698569923) (lf 16712130743))) (node (node (node (lf 1433745) (lf 3293443) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 1187926) (lf 1400875) (lf 1400875)) (lf 69823216705583) (lf 53332690034775)) (node (node (lf 100615985504407) (lf 3473717) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737416605737) (lf 123157516910646) (lf 35737416605737) (lf 35737416605737)) (lf 13624713411) (lf 15571108036)) (node (node (lf 8117414157133615939732) (lf 3457383) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7010591510958326464662) (lf 136355146301546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13758980293) (lf 69826572574823)) (node (node (lf 10773096719422698307588) (lf 15033171973) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 103916399648923) (lf 6510272597) (lf 140754200363192)))) (node (node (node (node (lf 873787397950718084) (lf 140754468700348) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 11275395112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 68723570860061) (lf 122610379350219)) (node (node (lf 1812111379) (lf 3244303) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 102264782405656) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200551866543) (lf 140202699612367)) (node (node (lf 720660063086346376) (lf 3522881) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959840803) (lf 119859653066816) (lf 3959840803) (lf 3959840803)) (lf 127007486173379) (lf 9076870068535266164902)) (node (node (lf 14966579351) (lf 3424633) (lf 14966579351) (lf 14966579351)) (lf 31339638497305) (lf 16040730831) (lf 1144045712696787118))) (node (node (node (lf 1368199) (lf 140204310257855) (lf 1368199) (lf 1368199)) (node (lf 8486322024707362447494) (lf 15033491552) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 139100906021037) (lf 68725987057755)) (node (node (lf 1220629) (lf 3490077) (lf 1220629) (lf 1220629)) (node (lf 846773498580123812) (lf 11274977320) (lf 846773498580123812) (lf 846773498580123812)) (lf 11806208975238511067168) (lf 141302345474257)) (node (node (lf 120409073885339) (lf 3342673) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782356) (lf 17046683732) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 50033081294923) (lf 16712016041)) (node (node (lf 106113677893785) (lf 3441023) (lf 106113677893785) (lf 106113677893785)) (lf 136901614297241) (lf 15101206733) (lf 811059))) (node (node (node (lf 1679517) (lf 141303956119745) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 11275477032) (lf 128104984289447) (lf 128104984289447)) (lf 35738356244535) (lf 139103322218715)) (node (node (lf 810733705035423876) (lf 3457321) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (lf 9445602264933595545776) (lf 1892579)) (node (node (lf 6241361941) (lf 3342685) (lf 6241361941) (lf 6241361941)) (node (lf 34638307581975) (lf 126458870415456) (lf 34638307581975) (lf 34638307581975)) (lf 129207314768067) (lf 8389533803)) (node (node (lf 6644129827) (lf 12214255621) (lf 6644129827) (lf 6644129827)) (lf 1531963) (lf 51132995624981) (lf 1144050661371723958))) (node (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 15033573472) (lf 58827831894059) (lf 58827831894059)) (lf 96111964126363120197550110) (lf 69825498701911)) (node (node (lf 819742003801809030) (lf 3424567) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 91880723694654925561987088) (lf 136351656640566) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14161633475) (lf 15570862244)) (node (node (lf 4228128799) (lf 3195245) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651826838) (lf 16912449648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832738501) (lf 69826572574767)) (node (node (lf 11611185315) (lf 15704342533) (lf 11611185315) (lf 11611185315)) (lf 105015911211163) (lf 6510272537) (lf 8389615675))))) (node (node (node (node (node (lf 548883) (lf 8255266875) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 16644087928) (lf 12148121765) (lf 12148121765)) (lf 846779546229620890) (lf 8120967193)) (node (node (lf 1187857) (lf 3178761) (lf 1187857) (lf 1187857)) (node (lf 96218878664867) (lf 917521) (lf 96218878664867) (lf 96218878664867)) (lf 106115691405487) (lf 52232909938719)) (node (node (lf 2214797335) (lf 3391803) (lf 2214797335) (lf 2214797335)) (node (lf 864788446912544912) (lf 12482953274) (lf 864788446912544912) (lf 864788446912544912)) (lf 1614019) (lf 13208364209916567371846)) (node (node (lf 4228112407) (lf 3441009) (lf 4228112407) (lf 4228112407)) (lf 31339772813337) (lf 6376005711) (lf 69826438291503))) (node (node (node (lf 565253) (lf 1720444884832075838) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 12482723847) (lf 127004935774371) (lf 127004935774371)) (lf 68723839311901) (lf 122610245066955)) (node (node (lf 82814444134824463330082835) (lf 3195157) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703013) (lf 123155503644696) (lf 3288703013) (lf 3288703013)) (lf 9371810785588751548590) (lf 1843297)) (node (node (lf 1269787) (lf 3162439) (lf 1269787) (lf 1269787)) (node (lf 12148170899) (lf 136352327729216) (lf 12148170899) (lf 12148170899)) (lf 15638077639) (lf 66527500754985)) (node (node (lf 53330676293663) (lf 3219847) (lf 53330676293663) (lf 53330676293663)) (lf 66524816023577) (lf 16040714439) (lf 62129856913489))) (node (node (node (lf 237585) (lf 1153061708313116862) (lf 237585) (lf 237585)) (node (lf 31339370061863) (lf 917511) (lf 31339370061863) (lf 31339370061863)) (lf 139101174472877) (lf 68725718605901)) (node (node (lf 46732801155093) (lf 3178789) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 128654135607336) (lf 7449485359) (lf 7449485359)) (lf 106115691389089) (lf 1153045214564941984)) (node (node (lf 837756402579759250) (lf 3408215) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996995733) (lf 917590) (lf 103915996995733) (lf 103915996995733)) (lf 58829979607107) (lf 61030076801099)) (node (node (lf 8264866511433774596240) (lf 1105925) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 136901614280873) (lf 5704933443) (lf 2023603))) (node (node (node (lf 647185) (lf 1157563659344150720) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 12482723857) (lf 128104447385737) (lf 128104447385737)) (lf 35738356211743) (lf 139103322218653)) (node (node (lf 30238650327059) (lf 3309867) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040452263) (lf 138550545711156) (lf 16040452263) (lf 16040452263)) (lf 5033730115) (lf 15504007363)) (node (node (lf 14832345243) (lf 3514795) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579116744491030) (lf 139653010145376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436448843) (lf 8389533773)) (node (node (lf 12013854883) (lf 12885991488) (lf 12013854883) (lf 12013854883)) (lf 94905178124558541550665754) (lf 6376054807) (lf 136905775456441)))) (node (node (node (node (lf 1597573) (lf 1711436586065559612) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 17046741118) (lf 56627600613411) (lf 56627600613411)) (lf 35738222026797) (lf 52233044189211)) (node (node (lf 663569) (lf 3195149) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 16912449553) (lf 129204227498147) (lf 129204227498147)) (lf 106115691372703) (lf 69825364418591)) (node (node (lf 88520954929301) (lf 3277117) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691421747) (lf 128655343566906) (lf 3691421747) (lf 3691421747)) (lf 56630687883331) (lf 13208364209366475784230)) (node (node (lf 10805829783) (lf 3391859) (lf 10805829783) (lf 10805829783)) (lf 66524816023607) (lf 6375989319) (lf 140203773485263))) (node (node (node (lf 1613957) (lf 14093884496544365527102) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 688135) (lf 100617059360931) (lf 100617059360931)) (lf 106115557187765) (lf 999920078253867210)) (node (node (lf 14161191059) (lf 3227927) (lf 14161191059) (lf 14161191059)) (node (lf 499757) (lf 136349643374616) (lf 499757) (lf 499757)) (lf 9371806279240076607646) (lf 53332689952801)) (node (node (lf 50031738707987) (lf 3195211) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824099) (lf 14630469716) (lf 12550824099) (lf 12550824099)) (lf 15638077577) (lf 15638257833)) (node (node (lf 87045020344130017658339344) (lf 3441021) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 101717107974297) (lf 62128917192783) (lf 7584161841))) (node (node (node (lf 630813) (lf 141304359002305) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 16912449543) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7084401006900703232156) (lf 53332555767837)) (node (node (lf 86321931657363) (lf 3162407) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 139649252048936) (lf 4228243495) (lf 4228243495)) (lf 141300197728441) (lf 1859683)) (node (node (lf 1946378261) (lf 3277145) (lf 1946378261) (lf 1946378261)) (node (lf 103915996881045) (lf 123159932829786) (lf 103915996881045) (lf 103915996881045)) (lf 129206509478091) (lf 131407411962027)) (node (node (lf 1335331) (lf 1187973) (lf 1335331) (lf 1335331)) (lf 136902151184537) (lf 5839151123) (lf 135255098540210))) (node (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 688145) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 34638576148527) (lf 1135028616763637916)) (node (node (lf 84023517438318590189256710) (lf 3375413) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416622121) (lf 12214501430) (lf 35737416622121) (lf 35737416622121)) (lf 6644392003) (lf 15638225093)) (node (node (lf 12684861589) (lf 3359079) (lf 12684861589) (lf 12684861589)) (node (lf 135802102669463) (lf 138553901154406) (lf 135802102669463) (lf 135802102669463)) (lf 630853) (lf 1957999)) (node (node (lf 1351717) (lf 1089622) (lf 1351717) (lf 1351717)) (lf 105016045559979) (lf 47834326425623) (lf 140754200477880)))) (node (node (node (node (lf 1335443) (lf 140754468700348) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 10200743943) (lf 56628003266595) (lf 56628003266595)) (lf 33539064504349) (lf 104576584816600607743361050)) (node (node (lf 1712273) (lf 3326221) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 92369177608216) (lf 129205167055019) (lf 129205167055019)) (lf 105015911309487) (lf 123710025195679)) (node (node (lf 101715631349909) (lf 3375425) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959873587) (lf 139650460008506) (lf 3959873587) (lf 3959873587)) (lf 13893165251) (lf 9076870068535266394278)) (node (node (lf 12819095707) (lf 3252619) (lf 12819095707) (lf 12819095707)) (lf 35737953542185) (lf 14027448523) (lf 1144045712696983758))) (node (node (node (lf 581639) (lf 141304358887615) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 14630469639) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 103916399665325) (lf 999919527894007962)) (node (node (lf 12013756563) (lf 3244315) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 100066832859176) (lf 11879686309) (lf 11879686309)) (lf 11806208975238779568176) (lf 141302345490641)) (node (node (lf 120407194837147) (lf 3178833) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834773) (lf 917588) (lf 33538661834773) (lf 33538661834773)) (lf 127557309087880) (lf 2040041)) (node (node (lf 106113677910169) (lf 3359103) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184567) (lf 14027448525) (lf 1007699))) (node (node (node (lf 1417361) (lf 141304224751841) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678565896) (lf 10200743953) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9298010295745849426076) (lf 68725718556701)) (node (node (lf 702645114753925252) (lf 3375401) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879702699) (lf 12080283700) (lf 11879702699) (lf 11879702699)) (lf 141300197695665) (lf 7181459523)) (node (node (lf 4093911069) (lf 3440987) (lf 4093911069) (lf 4093911069)) (node (lf 846776247694688404) (lf 136354072559706) (lf 846776247694688404) (lf 846776247694688404)) (lf 120410416439491) (lf 130857655943338)) (node (node (lf 2886000675) (lf 11275378728) (lf 2886000675) (lf 2886000675)) (lf 9150418326558640242840) (lf 14698569875) (lf 17114783975))) (node (node (node (lf 1695889) (lf 3326211) (lf 1695889) (lf 1695889)) (node (lf 32438747504683) (lf 14630469649) (lf 32438747504683) (lf 32438747504683)) (lf 69823216705567) (lf 53332690034767)) (node (node (lf 100615985488019) (lf 3522869) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695672361) (lf 126456051843126) (lf 62125695672361) (lf 62125695672361)) (lf 14161584323) (lf 15571108004)) (node (node (lf 1302559) (lf 3506535) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925158) (lf 138554169589866) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832738507) (lf 62129856897103)) (node (node (lf 10773132750418740527108) (lf 15033475168) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 103916399583387) (lf 8120885333) (lf 8523849851)))) (node (node (node (node (lf 1089541) (lf 2089087) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 12080021511) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738221977645) (lf 122610379350171)) (node (node (lf 3422724115) (lf 3260687) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 105563317338136) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 140200551866527) (lf 140202699612319)) (node (node (lf 828750302635278484) (lf 3547567) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959840787) (lf 123158187999296) (lf 3959840787) (lf 3959840787)) (lf 1035941177349128326) (lf 9076870067985174806694)) (node (node (lf 14966841503) (lf 3449251) (lf 14966841503) (lf 14966841503)) (lf 66524279119913) (lf 13893198023) (lf 1144045712428351662))) (node (node (node (lf 1630343) (lf 140203773386943) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 15435874311) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 139100906021021) (lf 53332555816989)) (node (node (lf 29138736029715) (lf 3178785) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 11274993704) (lf 1433647) (lf 1433647)) (lf 11806208974138999439392) (lf 141302345474209)) (node (node (lf 102815008776339) (lf 3375445) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363446580124630417428) (lf 14630469718) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 50032947060803) (lf 1925227)) (node (node (lf 123705863938201) (lf 3473791) (lf 123705863938201) (lf 123705863938201)) (lf 106115288703145) (lf 1008921229322190992) (lf 679987))) (node (node (node (lf 1679533) (lf 1157564759124410592) (lf 1679533) (lf 1679533)) (node (lf 101716168335497) (lf 12080021521) (lf 101716168335497) (lf 101716168335497)) (lf 35738356244527) (lf 123709890977949)) (node (node (lf 1237015) (lf 3162411) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 126455917625396) (lf 11745452199) (lf 11745452199)) (lf 9445602264933595545760) (lf 1925347)) (node (node (lf 85837127663781805736280084) (lf 3211615) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666835947558) (lf 128657893703776) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 981897982156300482) (lf 7584178253)) (node (node (lf 11208532131) (lf 12214902838) (lf 11208532131) (lf 11208532131)) (lf 34638710399003) (lf 6241820693) (lf 2039929))) (node (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 15435874321) (lf 58827831861283) (lf 58827831861283)) (lf 96114251527134608856891422) (lf 69825498701903)) (node (node (lf 819742003734659206) (lf 3473719) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751783085) (lf 138550679928886) (lf 106114751783085) (lf 106114751783085)) (lf 8338874188302428700867) (lf 1892455)) (node (node (lf 6375612447) (lf 3309933) (lf 6375612447) (lf 6375612447)) (node (lf 9076653868811560468630) (lf 17046683760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 990906280989769924) (lf 69826438324327)) (node (node (lf 12148056227) (lf 15704563818) (lf 12148056227) (lf 12148056227)) (lf 102816351084699) (lf 8120885273) (lf 8523833451))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8255135803) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 16912449541) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 855786745484361882) (lf 1549304248285167640)) (node (node (lf 139273) (lf 3211529) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 1187952) (lf 102816082665643) (lf 102816082665643)) (lf 106115691405471) (lf 69825364451407)) (node (node (lf 3825410071) (lf 3440955) (lf 3825410071) (lf 3825410071)) (node (lf 864788446912512144) (lf 119859250413626) (lf 864788446912512144) (lf 864788446912512144)) (lf 13758931139) (lf 13208364209916567371814)) (node (node (lf 6375596055) (lf 3457393) (lf 6375596055) (lf 6375596055)) (lf 66524279136309) (lf 7449747535) (lf 140203773485287))) (node (node (node (lf 1122437) (lf 1720444884831944766) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 12483354682) (lf 100617059377319) (lf 100617059377319)) (lf 68723570810925) (lf 122610245066907)) (node (node (lf 10134659219) (lf 3227925) (lf 10134659219) (lf 10134659219)) (node (lf 401453) (lf 126454038577176) (lf 401453) (lf 401453)) (lf 9371810785588751548574) (lf 6510338141)) (node (node (lf 50031738724379) (lf 3227975) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550856883) (lf 138551351017536) (lf 12550856883) (lf 12550856883)) (lf 14027382921) (lf 66528037642281)) (node (node (lf 35736342732825) (lf 3375485) (lf 35736342732825) (lf 35736342732825)) (lf 66524279021593) (lf 16040845519) (lf 62129856913457))) (node (node (node (lf 368657) (lf 1148553160883421374) (lf 368657) (lf 368657)) (node (lf 31339370061861) (lf 1106032) (lf 31339370061861) (lf 31339370061861)) (lf 139101174472861) (lf 68725718605853)) (node (node (lf 46732801187861) (lf 3195173) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 11275206696) (lf 3154468903) (lf 3154468903)) (lf 141300197744825) (lf 9445746397716005126304)) (node (node (lf 981871590655615122) (lf 3424599) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447589) (lf 16643981398) (lf 103916265447589) (lf 103916265447589)) (lf 12175328513094859710530) (lf 61030076801067)) (node (node (lf 8265006124671624773776) (lf 1089543) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 136901614280857) (lf 5704933395) (lf 1859795))) (node (node (node (lf 647175) (lf 3162371) (lf 647175) (lf 647175)) (node (lf 6789194545579406164104) (lf 12483436602) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823350956087) (lf 1135030266232520908)) (node (node (lf 47832446984211) (lf 3457327) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 139650057355316) (lf 16040583343) (lf 16040583343)) (lf 6644342851) (lf 15504007331)) (node (node (lf 10805813397) (lf 3162467) (lf 10805813397) (lf 10805813397)) (node (lf 105015777091751) (lf 128658296356966) (lf 105015777091751) (lf 105015777091751)) (lf 630859) (lf 8389533741)) (node (node (lf 12013887651) (lf 688133) (lf 12013887651) (lf 12013887651)) (lf 94905178115550791936065562) (lf 5839052823) (lf 141303956185273)))) (node (node (node (node (lf 1204359) (lf 141304224522429) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 139271) (lf 30239724216359) (lf 30239724216359)) (lf 35738222026781) (lf 51133398278171)) (node (node (lf 1187977) (lf 3244301) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 16912621692) (lf 129205167038635) (lf 129205167038635)) (lf 140200686117047) (lf 105784551419033653416149022)) (node (node (lf 101715094462613) (lf 3211583) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959857203) (lf 12483166266) (lf 3959857203) (lf 3959857203)) (lf 56630687948871) (lf 131407277777063)) (node (node (lf 12819112095) (lf 3424627) (lf 12819112095) (lf 12819112095)) (lf 31339772715033) (lf 7449731143) (lf 140203773485231))) (node (node (node (lf 73735) (lf 141304358953199) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 1106004) (lf 127005338427555) (lf 127005338427555)) (lf 106115557187757) (lf 999920078253867162)) (node (node (lf 10403111059) (lf 3277079) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 138548666662936) (lf 11879686315) (lf 11879686315)) (lf 1581121) (lf 6510321697)) (node (node (lf 10404224882845128286226) (lf 3342667) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824083) (lf 15033172052) (lf 12550824083) (lf 12550824083)) (lf 127557309087940) (lf 16712016103)) (node (node (lf 87046200935750735069642768) (lf 3473789) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 136901614297269) (lf 62128917192781) (lf 7583965233))) (node (node (node (lf 630829) (lf 141304358969569) (lf 630829) (lf 630829)) (node (lf 89464347826477860678582308) (lf 16912539772) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9298023808194401697964) (lf 68725987057741)) (node (node (lf 99516071190675) (lf 3211559) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 100067638165556) (lf 7449468967) (lf 7449468967)) (lf 106115557105825) (lf 7181492323)) (node (node (lf 4093878299) (lf 3293529) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163571364) (lf 126458467762266) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410282221763) (lf 131407411765419)) (node (node (lf 2617548835) (lf 10200743941) (lf 2617548835) (lf 2617548835)) (lf 136901614182553) (lf 6107586627) (lf 17114800375))) (node (node (node (lf 9961593105864873607174) (lf 3227907) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 1187924) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 34638576148511) (lf 1135030266232406172)) (node (node (lf 87421443301523) (lf 3391797) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695688745) (lf 12214517814) (lf 62125695688745) (lf 62125695688745)) (lf 97322144410151951708749891) (lf 15638225061)) (node (node (lf 14832345237) (lf 3408231) (lf 14832345237) (lf 14832345237)) (node (lf 105015642742935) (lf 139653412798566) (lf 105015642742935) (lf 105015642742935)) (lf 761933) (lf 62129856929895)) (node (node (lf 29139809902627) (lf 14630469637) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559963) (lf 52232641372183) (lf 136905708339384)))) (node (node (node (node (lf 1597587) (lf 140754468700348) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 10201653272) (lf 56628540137507) (lf 56628540137507)) (lf 68723570860085) (lf 104576584825607806998102042)) (node (node (lf 1204243) (lf 3162383) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 98966247473176) (lf 129205167022243) (lf 129205167022243)) (lf 105015911309471) (lf 140202833862863)) (node (node (lf 101715631349897) (lf 3408193) (lf 101715631349897) (lf 101715631349897)) (node (lf 3691405347) (lf 12885590080) (lf 3691405347) (lf 3691405347)) (lf 15503777987) (lf 8781695141208057757862)) (node (node (lf 14966579355) (lf 3375481) (lf 14966579355) (lf 14966579355)) (lf 35737953542169) (lf 14027448519) (lf 1144045712696983726))) (node (node (node (lf 1122439) (lf 141304358756543) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 14630838362) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 103916399665309) (lf 1810525)) (node (node (lf 14161240211) (lf 3277083) (lf 14161240211) (lf 14161240211)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 11806208975238779568160) (lf 123710025113761)) (node (node (lf 102814874558611) (lf 3211601) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286613) (lf 16643981396) (lf 33538930286613) (lf 33538930286613)) (lf 127557309071496) (lf 16712016041)) (node (node (lf 123705863954585) (lf 3383707) (lf 123705863954585) (lf 123705863954585)) (lf 101717107875993) (lf 123709085573325) (lf 1007667))) (node (node (node (lf 1679505) (lf 141304224751809) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 10201735192) (lf 97318121824421) (lf 97318121824421)) (lf 9298023808193998979228) (lf 105180088500219139439820828)) (node (node (lf 810731505810817156) (lf 3408169) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11879702695) (lf 12080300084) (lf 11879702695) (lf 11879702695)) (lf 141300197630113) (lf 7181459491)) (node (node (lf 6241394717) (lf 3490139) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163456660) (lf 138553095848026) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509461699) (lf 129207784521898)) (node (node (lf 3422871587) (lf 12080021509) (lf 3422871587) (lf 3422871587)) (lf 9150449853405433495704) (lf 119860928987282) (lf 17114783927))) (node (node (node (lf 1302663) (lf 3350935) (lf 1302663) (lf 1302663)) (node (lf 32438613270563) (lf 14630920282) (lf 32438613270563) (lf 32438613270563)) (lf 69823216672815) (lf 69825498701915)) (node (node (lf 711652314142883974) (lf 3359031) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62126769446957) (lf 128655075131446) (lf 62126769446957) (lf 62126769446957)) (lf 13624729795) (lf 127558517031076)) (node (node (lf 2214846491) (lf 3391851) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651925142) (lf 139653681234026) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14027432133) (lf 62129856897071)) (node (node (lf 99517145063587) (lf 15435874309) (lf 99517145063587) (lf 99517145063587)) (lf 105015911276715) (lf 5839167513) (lf 8389615723)))) (node (node (node (node (lf 73733) (lf 69827243532351) (lf 73733) (lf 73733)) (node (lf 88859811120685952352403462) (lf 12080701492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738221977629) (lf 121510733439179)) (node (node (lf 5570207763) (lf 3293455) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 10201235480) (lf 1417261) (lf 1417261)) (lf 140200551833775) (lf 1008928926708908190)) (node (node (lf 828746454143238280) (lf 3391811) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12282405043) (lf 126456722931776) (lf 12282405043) (lf 12282405043)) (lf 14027382981) (lf 1908841)) (node (node (lf 8191210140627843104918) (lf 3473785) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279119897) (lf 14966972619) (lf 7584211049))) (node (node (node (lf 9739988966106397196292) (lf 1153061708850118878) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1384489) (lf 15436144742) (lf 1384489) (lf 1384489)) (lf 106115557138605) (lf 51133398294605)) (node (node (lf 46731190509587) (lf 3211553) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719403) (lf 119858042454056) (lf 3288719403) (lf 3288719403)) (lf 106115691421881) (lf 141302345375905)) (node (node (lf 120407194820755) (lf 3391829) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464594523139899412) (lf 15033172054) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 58829979623499) (lf 7449960491)) (node (node (lf 123708011454621) (lf 3506559) (lf 123708011454621) (lf 123708011454621)) (lf 106115288703129) (lf 1728595) (lf 1666398938913718322))) (node (node (node (lf 918828892453732484) (lf 1157564759124410560) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 12080783412) (lf 128105521160359) (lf 128105521160359)) (lf 35738356244511) (lf 139103053766861)) (node (node (lf 30238247673875) (lf 3195179) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226795) (lf 128654940913716) (lf 12819226795) (lf 12819226795)) (lf 9445602264933595480224) (lf 1859779)) (node (node (lf 10805813403) (lf 3318163) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947542) (lf 15033303136) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1053955576194228418) (lf 7584178221)) (node (node (lf 11476967587) (lf 12482723845) (lf 11476967587) (lf 11476967587)) (lf 33539064487963) (lf 12544200348022960848916) (lf 206716307046456))) (node (node (node (lf 1695903) (lf 3514795) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 15436226662) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 96114251527134608856825886) (lf 69825498701855)) (node (node (lf 1253401) (lf 3506487) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 139650191573046) (lf 106114751783081) (lf 106114751783081)) (lf 1613893) (lf 61029808365639)) (node (node (lf 2080595991) (lf 3342701) (lf 2080595991) (lf 2080595991)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 61030076833839)) (node (node (lf 99517413531813) (lf 917509) (lf 99517413531813) (lf 99517413531813)) (lf 855787295844221098) (lf 8120967253) (lf 8523833435))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26a2626c87913522032625c85b0fd131261e087ea988f008c010830d067a0d74622cbbb11d92ece2448bb2988721e44b74c418cee209a61fc31f07520dda60ecc1d11b530f6101834e987710e44094c398db630de10186f491eb220447a4c35910626d44124c33888a017a618c31f07560de2617c8570fd930664288857183124fe4d5893e985b0f143f74c2b9096204a614c825184f265c612c9b71369308e282801a98431f241a74c1f8c76203260ec989133d306e42788551833282c3fa8a0691a326544684c17876a1faa60ac3e31207220c4814c138046008419e4c11876a1fb2607c7290fd1303644d8927932a249a605c6cf0f7d2fbe5f788ee98130c7c3e983af06f1301e4268c058886204a601c8b711c726044714c01861e105c19c4bff8da2172c3df496d936e25b25fec57b00bd2fee3e7884f0fd92fe62ba881097e716945f94bf78f2616940414bf58fa21f325f9c2e701052f9e09d814302822f9c00d828b0522017c2a5808297cf04ec0a0854f0aaa017c143808297bf0a44203474d8e9a2d743fb8b630ffa2d945ef8be710212fc63b78b5a87e71f2c1f9862e97bf1d345ae87f716c6200c5a6865f14f627d4330805f08761ff45ef8b6497df26ac4cc4bd781d2039c5d54bd3954a031456d4b9d91fa25ce4c489728e9b2f5c5b28bf117ae2d9453d8a3b17a60a545f98083093a1d343a78b9d17de2d8a5f9cb9d16c62f5c5b28bd30e9a0a3c53d89f50a9a017c21e8bde97d702c43e64bd7973a2d8c3a68bd3052a0a5c1478a7b147627d43ff8bd7169a156c2ac855317aa006c041805f02860cbc3308bea97e31f3c5c24bef97ce21025cec74d17a60a5414b828f14f628ec4fa87f50ff22d945a6855b0ab2154c5ea801b0106017c5ce8143065e12740b8840097d710040ce862e973b1d345e98295052e29ec51d89f50fea1fe45b28b4d0ab62e7400d8be1828618ba5e8c48708012f16071835e906f084c1ae474d93ea28ec5e98297106e2f545a687f916c61ffc3a68b64906f2f4c14a828f14f628ec4fa883717a22d943fa87ff16c62d340a081430276020c5e2805f0ea2197c2d3862c97a320dc53d8a3b13ea1d345b187f9169a05040a18bd1178a1d423a6c74d17bd20de3a688370c6a2d343ff8b650ff22d8c5efcbe7102520de3a68bd3052a0a5c1478bdf169a1ffc3fc8b6516c620dc3a88833102520de3e48813106e10025efca7b147627d43198b9d16ca1fd45b18bdf0cc2017a3a6cbd3052a0a5c53d8a3b13ea0fd45f08b650e9a2d8c3fc8b4d17aa18d45cec69d0d36020a3a6cbe116ca2f4c1f683f108120a3c53d89f5087a10cc21c805f163a2e743a64be990f223bc19d474d970a1f3c42487cd0e9a2102436c86d018221ac0034b9d95b629ec51d87c30f8e1d443b68bd10f0e2d6c5f38811108615ec0cd8beb170a2fa456d87b3173a23b4441896d0e0e08241be8af304262b045f6c73b0fd12fae1bf838106ee2bca5f4c71f0de52e763db8b9c97cf21245c24be58f8e13d437c4be197a60fd414b828f14f628ec4fa87f50ffe2d8c5a6843d00be2f7e32f863317ab17542e9801a97a729ec4fa8bd517be1f1c3e4840517c22f4c5b287f50ffe2d8c5a6843d087618cc5f1c65f00bd2f4e5f08bd517be1f242038a7b147612745e94be197aa2f7c3e48405080e29ec51d89f517ae2d9424e849b010615342ac8be097bf28ec53d8bdf16ca2f8c5e8875297c72f7c5b28bd5147627d424e8403080e0cb4197801b0eae29ec4fa855b0aa22f865a687f916c610f421d805e97bf2f5451d89f50ffe2d343ab855b17ae10145edc32d065e006a5ebc7f516c610f45eb4bd594f628ec4fa8bdf02c62f6c0a08143178a1d4c5e88b6517ae2f525edcbdb17bf29ec51d8bdf02860cbc09b813d169a0ffc3ff87f916ca2d8c24d808317aa1534334881897bf28ec4fa8bc517c22f1c00d832d17bd2f865f0814702ca2d343fc881916c52f865a687f916c604cc5ea88190aea19a25efc3ff0ea6065453d8a3b05ce020c2d08bd497b72d343fc8b630ffe2d945ea8a7b147627d420483ef02c60fcc219843b08722c7402f8adb0aa215345ed813d032e006c37587530eda1e1c5af8b5b17be2d843e7884910852f7e3db87b307321c843ef89971332220c43c896d11de1c1c19c820917bb07b40f54bdb969a1ffc5b28a7b1476020c3c78bd98dba1d4a5ebca7b13ea1fd43ff8b63169a10ec2a9805e97ab29ec51d89f50eae1d5437486eb0036050c09e8b4d0ffe2f445b24bd38eaa2f463c7878d01052f3e44c8bcd80a22236436888c97971dbc3834bc990ce001a5e3c6e90ab61d5a5e2c6e90dd6006a5e1c00700a2219c4d1888a9783268c4334bbf86ba2ef64cb8bbb936e23da5dbcbb7112d2ee64958bb7934624d25dac5590d3618b25d9c321085a10025d8c7c90f8a2e7a5d7c47110492eb628a855509f92eae10b82191753001c037886b134a22625d3c89900dd2e9643d89ac97470edc0904ba18e421f7a5cfc22b0e312e7619c8b9b83da1be25ccc04104d92e5e56e872115c12e3e5c78b8c97230e645754b8f971e2e441018aeb172b0e8c55a4b9396621c8459a4b91971e0e441c6820315712e3e1bf834f171b2e2c5758399159d2e2e1c3838d15a52e165c28b89970e2cac2fc8b2e970f17fc2fa8b3e970b2cdc5a385f316c1) (q (ReplayFast.packedGroup 6 0x208a67ec5d5028933ee1da8a6299f3102440c4cf784621c6267ac55f0c6931062308c40923712dc440c881123533ce3be870499e319ec4114cef862a0d7a676c45908e2137c2198a6699d71df43834ce981c6339e22d835e99cb2124408486b934a21aa5e7cbcf00dd338e15482a509793386071836099bf0c341af4cdd8ffa1df41ad4cdb834a119425d4cd9881612da66bc39917930c3c20583389117222c028486990d22f2266ac48f09c124ae210880c84fb031419d427984f209f43098611024e04b42a2853f178520a6230882888a3268c495444f88a2016422748838fea20344d38883136a2eba619c22b04dd111e2238c3299a715dc3794cd199a2198c4084cd19022204c3328c32999f1b6c37b4ccb9022204c2228be38cc22f8a661c48f108532f61e481c1024132ee28c87129973332c19e4cb783f232ae37086f498a717d44f34c478f8e1bd260cc9e70bea27aa4e4c1fd0de9235e2388c7890f30ae402f435b88ce2092126c2090e290416501835b049a0dfc08287ed0fa61f3c4ed8a0b10021fd44ef8a071876275c1c08c5713c50416126837f06b6280c08289cf1392007460c89e310f21f143e987cf13b6282c1c0838910021fd43ff89d713a6277c50389ef08720d441a780d303fe017c32f881890f3280c126837f0e6a311a126c35b140604144e7824d10f21f4c3e887cf13b627dc50588010fea277c5038c3b13ae33141e683cf13c6314c4e948798f6e008c01087e91836275c19e88ef10f21fb446b83cd079e32ec4f14c1b878e1fb2126c35b0f6e280c01180211832278c60d89f3049a1f4c3e887cf0fc2276c4f589f71416119c33d89ff0ee620ac4da888311da0cf465b89d6849b280c39a8a03049a1fba623c7ef140524f63718712849b280c1ad8c1913c61edc08289cf004600841e383bb079e275c4ed89d3067a23b4477888310f226d446b8917049a282c3fa87fd08ce281c4fd8c4710aa082410989f313ee1b8c38a876d105619ec4f5435b94060d6c49e873506fe1fca64bcc25134d24f61ad8a03192e1f0c3e987d10f9e1f844ed89eb1416279c49e89e310b617cc4f9493d93d617041bf8105139e03744e2802500420e242f285f313a633244f989b5008221544418121140e24f435e8cb90bbd325e1ad837f197e280a639c37f197d319e3b98c3486b7280c1ad8c6698d310244094c67997a275c08289cf198a008c01083bb079a0f3c4ed89e313a60c3419e88ef10f2235c63987e90fa21f3c4fb8a0b18a7084c2338c4686b7280c65e89d701ba27ac1ad8c5313e6216c42a884f13c6281c4ff8a0b18ce1164233846113b6277c3e98c6898a70d6c65e89d7192e278c4288a0b13fe19ec65f802300421f4c3e889db13ee0c343b98c52992f0d6c661835b197a275c0118021061a0cf447688ef110621e44da88d7122e333450587cf049a325c3f7435b997a275c08289cf004600841dd83cd079e1f8c3f389db13c6274c186833d11da23bc4418879131626d446b8917049a282c66484670bd6311c41287bf0412084c3b686cd0e2a27da126c023003e27fc17c824d06b6212465584b4999b19ec6644ccb861a276a664c467104d251e4ce8946997b04144e78cbd198d250e4db8942997b27ac65e89e310b627cc2f989e6997b04144e783c7198e32f450587cf197d331e1e38cc58e6a1fca65ec105139e0f1c65e8cc393b633063e98cbf8e6a1fba65ec9eb0bca119c41389b51106235465b8737197731cc4e94cb7927a23542f08105139e0f1c06e89c5004a00843f787c30fa227dc4f385f30bbe27cc31b89ff196e21544e98a07008232e63208cb913dd32de011801f0e4632da65cc1210d721afc31685350a6e13cc2ce851c996f0be412a4cb580de11ec659c89d13022442658c449102532be36e87cc995b196c40b4cab8842281a654c6dd0de9329e20883e48b0f16142c34ca5864210b41a748a192c221de03788771141328e3e987ec9943105c1f24c9f8f921d4a64ec78310453236186833c820f0ebc3f74105820a27ac07181070bfa17ec64689da993710e440c4c998286101a46cc99d11b1325e39d89d2992b2e944064c8d940627cc60d8c8c987f1f5c2478c3e974b2e944784c93890631a2648c22b0e29323e1938499080131e633d8826820f038c4ed80dd004600842fe85fb0bca041c50189f30fa6323442d8855109e31e44f18a0713fe282c22c846118be277c4eb832708420ddc1a083b911de274c43c82f9122e12f2646c7d319171cd43f44c7990b6215442789e3140e27fc5058827136a220c48a84b70976108417c8c7913ad32263c8883e990f0b8c0414c85875e1fb2641cc7d122d32062ef89e68b0f161c4114c7f87821fb263ec9ab11dd30a65d08773185131ee47b89b7122921ee43d899a9163268c4584c7993a631de39d8c2c98eb209c2c88824913301bc0988899116726944594c738e3e008c00f825505f227fa638c55b0c6531be3bc882298db0d1c37a4c6b88721002634c32706ed319e011802108420d0447688ef110621e44da8917104a1e8c25a4c6584061ce437a4c63933e31864b9870698bf1f4c18f83af06ed236e208880c90fb21f446d4c5d9096204262dc7bf11da26dc4c54c598ab218d262bc4331025315639883cb0fd5314e19e88ed110626d44114c51901a313e4cc89a99356) (ReplayFast.packedGroup 6 0x9c40b384d303f2036400b8da49b9b07940f183fe9b7f1f2436e86e105360ffa6d2cbdb1b7e006a6a8c041024130f64778db11b7123de0718a9e91df096c51788ef0f8a23dc2688c3d1b9923de3e0825b0e7228bc53789e91b4a373a477c25b15da36ec56a830d0e72037451789e911de134461e80f900821fbc59b83870fbe265c4db88f706c2082413681f900361b7c6de48ef84b62bb46dd8ad5061a1ce406e8a2f0fde2cdc1c387df1332265c4d589b711de23dc1b0820904de354402084d9031a03ea6e8cbdb0a2e1c4a6d7c0a71b5d373e26c8c3d031a03f26e6c0fd0326100249ec76d0ee224f45994dcb842e1b4c3834dc994de27a42048431085e0ce402f81ed1b8f142437d4cb38eea1ddc0378cb308fd07160e284009b8b1df44114bb7976e01ba6e1c29707fd370620081c509b136fe05484009b7b14143794d51881213446a84dbb840632926a8c33903da09a261ec32f1aa107160c5815f0389096e12d8c3d0fa636e659b8b2b170a17f454f8db7808232f261ec25b0fa62cdc61e8db5965636ae2fe8a9e987b30f41d8825b0fa627a40788041170a070426e8daf0245308e0fc8c22987b30f412d83710fa62cdc59583b1064e27a45c285fd153e1ce407881c1008209bc09184d101b20584200425b864e0ec4649825b1b562cda6d9c75b166536ae1d883750446089c1d88b2b1b662a7c5178a6f13d21cec6d54db38bf62cbc42d87f18e761fc26d8c73b0fdd096e1d8832706ea088c1138c93145e29bc4f487dd16562e142fe8a9f01e201046bd81c10036048c04185150b7214d412d84d91b5f10b421880d89b5b17245964dab876203c40208d7b0036020c28a85050a6530f61d88327085a30f26d4c54d0aae017c00d84311b4f04dc2004da5886210bc6d1c05f1b4314243794d9f8dc61d4a6cec2dd0ea524964d189249b3708ac1ba4971933a25c43834d99862a11c41f24d97975e20946cac46115d5364e118837c894f1b6c252c5190e310dee253807d09490dce1bd87c506e532463ec8c909b2311e46c7c68d104d33de37387d919ed356e3db87bb1ab620926c6cac116be2d945848d8b85f2118425a4d89892e2fca6c3cbef06713616331866500bd360e26684c306e9360602d805d089935fe0ce84a89afb0d4c1a7816d01a935ee24680f306ed35e65868411164135de01686f69aeb0e2418a8d7388b60d726b8c98d0f7d35be0fc86f4990f00ec6434d6d8942210a6b5c30f061a2ba26b4c62f0c6213ec2af48979346225a6b2c4f30abd33c632d8b84915f01bc075889d130222ba541c30f0671284e24c837c939b048409180a701f926d642487cf107d25063fa8cf080af015c04a808f142601d439a85370a6a141428e4343852e1d5a02bc87f0e5e2a0c37180570fa229cc02a80950122023c31b865b151e29bc2e08d6515261fd429b86c909fe216c5358a870fde0d0c1bf89ad133a25042ef85f70176295c08d83bb01ba26d45314343939a284c49583429acf26744a04d658fa2213c5eac787107d2a0e5418bd514e6015c32d8a7b0be629ba5eaca870eb62a3a1a1ca5f0dea0d0c0fe8bd50f99356e6ad89bc9ac721443f64d6185f212ea6afc6cf0efa3462480c91d1201357636e86f29ab725cc3824d59802e02bc67a4d578ffa20926aac0b50289354e18f87cc9aa302bc2004d4f88b212ea683cd07151533ee613882299db024c048845919da33ec2704ced812602446764d4d9a1e208a6a5c7d11a931cbc3f74d4791b6313c3ef4d458eda209253fc321195d26d64d389b7136a26b44ce88fb08ce0d8c41282090eda1dc43b98a8314fe1b7469ec7290e29015e02980571a7a19b26a1c6ef0f9934f669e8d3b9a762a2a6a0c5390ea134fe4de87b1130f26244c34d3d80aa0254048805300ae34f436486689a7b014c02b88550cd134ee6838a6e9a73118441245d7802a00642eb4d378f760d725ebc35f17ae0d7244dc89b00dd258e4b289629a6b005c0a18cf487fb1f2c2ad863507fa2f1a699c7290db61bd2698c7fb082e203246dc7fb11b52f060038bc1117934be3dd87069a5b26cc47a8338930726d44db89829a571e743a84d2986421002693cc97101934963f783b510c1348e3b786cf0e09348618683389a3f0c9c1ff4d1d88b2210267fc7fd19fd346e2888c0d981a01ba68cc2130e0d310e10987bf0e0e310c4c64d1788ce332468ac35d1a2726ec688c99d11f5343e4dd8d0d933a25c2681c6e30ea1340618f86db0f9901565378a731a0229bc04780550122340c0908d0b94ae17dc5394d0988122032681c05514e629bc04a8091011e01d45098053139a21fc3598d030bee295c08d80d9002e1cd43f487d10a3a14d2681c3c71a0534161098a6785f2094a43fca6f10fe29ca02aca7314de015443fc5f314f501565378a731a0229bc33886b31a0a29cc6818a5f0122023c02989cd00aa03c41dd80d90245015606e8a6f14e6170404a8091011e01c45098a6301fa0c3400a80a7015e02c4091837f079e0f3452d8a6b00aa23fc43f894b0be2142c39a853480ab01cc02a836106be084c22c846708b629fc5498a670fa22104203878705353416048808f00e2284c6828d071516321407d83c70245341e2fa8a729a0b29cc0388a13014e03f46808c858fa63212681c5f714ad34062fa8a8a988b31141af4cff8ee2))) (q (ReplayFast.packedGroup 6 0x7cc43389a31189374615783049b4b0c9c6cd493d83560e5c25b48fb82e219bc475c05d08ad07160e28dd911f612fc4758813167123ae47d83bd15aa07142418aed061a0f2454f837f166a23ac3e08489167628bc5378485090e020c22c8b2b1b4a26746e848fb91f62cdc0e28483090e2cac6fa8b2f165617f449e81c1153d36963fa8da49beb23ec2fc8b369bb323ec59b81c50906121c26384c9127936964dd8827104a1d6c341876d1b4a2cca49ecb2b145e17f449e4dcf8ab218b25ffc5590ead23ee47d8b2f139b216c4cd48fb966a23ec4cdc3cb1ba923ee0e2848315da122459d845911d61f445988773165619ec41589bb133a263c47d83cb145e29bc2428487010615fc53689e7145a132442b8b390fea36ec56a830d17fe2f5c1c2893d953e01044e648eb966a266c47581c509062bb42448b3b145e29bc2428487010611646e7837f07960f2426283bd166e2a7c56a830d0c0a2cbc49e8dd1133a26ec6fa493d8eda1dc459986e3127a097c38e85970b461b226e7cb351bb22cdc4cd81c509062bb42448b3b145e29bc2428487010611646e74df783821b2a6fac459104a355c3ff8b331b822cb26ecc8eb0fe1302e4c18824931b26ac4c68c0a9ba323ec1af80e3165536965968be78ab21d424cdcb31166a374459b899b167210cc0e28489167628bc5378485090e020c2418aed08b236924cdc1c509122cec3b9848315da11643fa8825137626744cd8be7174137464758da787961fc2475c1c5098e23ac59b8da709122cec5178a6f090a121c041848315da116459a8dcf8e5a1b6c6dd8be715aa0c3449e85191b9d24f628c893c9b9f1c4c38c878904122ccc1ae8d131aad37062ac86e30f121d426dfc7310fdd369e0e284c309062bb42448b3b145e29bc2428487010611644758b371b4b2f9c5988a6f13d22cd45c987730fbe266c4ce89bb104a355c3fa87ff16662ce459686dd0ab21d5c40c828f17c5368e63c8b2a97b715642d449798cf62caa475c1c5098e36c2446c385178909864c4897884af36cc59a41c5838a23ac38f8a6f13d2095c218842f1b46017a12bc8eb038a1b6c38f8a2f14de27a412b425b8082048a0e2c88d11d607145c98b3684af1bcc37a8bdb0a12080402f41c5838a23ac38f885104b60bfc18084d10f3a36fc2cd85a504c214d20e2c1c5085e29bc4f4843100be23ac38f82571b471b6c6d04c238fa21fc212bc2571119071612b88eb0e3e28bc53789e9038a0bfc180888d1ba210041ff86db1c0a0a6c11281f90e2e333c28c8509010604cc02f488d91d61c7c5c98ddb166d071612b88eb0e3e28bc53789e909b6137c1e583c9166e2e4c6e881c5037e1b6c6e78da284af22344758da50db627a4517871f1ba2134418082ff14de10041ff82570536308c0fc8509199d369644684d1166a0c0417f88eb0e3e2e4c59b88571b7e2ce46d98a2f14de27a46fd805f17b71bcc37a850503f22f6c6d3801a97cf0dfc1c38dd8911b096c4758a6f13d222342198431085e2f9c02f4c9f867223c64ce88f097cf2cdc5c98b390e3e2cd46d986db1bf5223612d8b37111a2f9a611c05f026e1bcc61186f497cf23ac26c8da50db627a4517871f1ba229bc200815f1b821ae435e86bf193e2f9a6efc68316592f9e6e883ff0802373c02f85090afa14bc2ce8be70a2e15826e7c6db1b53080437a4c9f9ba20ffc14b8295051e377c64f8da90b5137064f48a2f11d61c7c6e883ff14de37d46e08df7008208a4112827104020a6a6d2c25b166e2e4c4754977935625da6aec8531709096e4288b3b166a215c59c885b165e37f4475871f14de27a4595894113762674478825b086210bc02f875b0a123574599425b879623ac38f825b145e373c6d887c51b49381617f82569c07057c26e4c558fa23152700c7d5108137fe3e788409ba31f243e28dd09bfb37f459a4df784de01046e087c90f8a1c5264fcc9f01061f146fb4c9f8e2a1c4c6e68dde84af1b8c64f82971bbe1c5c12b86f49bbf146428b8dde9bfb1e7c4754dfb8ea237e62b986f29beb1b8c6fa88eb0e3e28bc53789e91bf2217440c8c9f0ea21bcc2ba828f0a0a017c5ed8165080137e6475871f07961f443f74df7831610026fac8eb0e3e28bc53789e910a22cdc5c987d5108e1b6c38a87130452146428b808317b637ce0cb84009be317245954def851e0ffa44bc89700dd37b62a687509bd71a5c4224de98ca2379e214880c859f0b44167835c8187030c214833a9bcb056c19d4ddf81062f6c6ef4de383be0ffa6efcddf080137862d2859d0ea1224e028895f1125377e09e801a9bbb18ec5964ddb87961fca6eccdbb15a9375e3e787ea9ba713dc3a84daf966623be3ad8b3890d721ac00341c5838a137a475c8ef07962cdc446c3c91b690bee17d8051111a23aa64fcc9f07fd248e4ca892291df2cac47787391b5e2a7c3f98dd29b731f043794daf91de37546d74921934a24826d7c04113d22e146d78db89bab1cec3f94dd38bfa2cda6d7c1c1024636bc26e4c3d8e762e12477c8ef187a36e2130c2610de93726054816101b104660208118987b30f43e288ef16561f443e787e110ae216c5988b3b166a2ce45978773128226ec4ce88f11b4a135c6a885fb153d36966dd8ad504b62bb4186885b14de369454f8dc1070a37226d2cdbb145e27a4020811f1aa2) (q (ReplayFast.packedGroup 6 0x39de5968b311666172472c4ccf89fe07b46674e758dba204440986f30af619a60b886689ce708d4738c1dd0de939be44089c09cdb28fc23883831cd7084c7334e6983da1bd2733cd131c1d39967228aee9cc70be41ca84b49cc30f343f94c178fa6305a72fc9bb1372270447889051102397619d83e5127a12dc0a5809b02ee04c406588a71169396e238835e9cb31b3c3be894b1caf26e44114e558db61ca43e887129ca72e045b285f91695394639586f29c9f2dfc2fc8b489c9b11d42398bce9c9733fc5a24e498fa63042723c3151c49303e3e88c0e9c8b1f4c3f683b507762a72606c7d307761fb253bc12d1785163e01a84731046163c6068512922729dc009800f0022244a4d1c2f91345390e187894a9c830f343f64e3f8f9e210a71ecb391c772d8c71cc5f3169138de5848b031c6b17cc5824e3387761faa718cad515b617cc56b4e2f9002201c5ac4e2d8da6144a457c473115d38ae456889a9c5317cc55e4e27947e38964a589b89c4717cc59e4c6184263182710cad90ce62b5a70fcb430f0e2d0270ec8b3174d386e49685469c3338641d183991565386655c839d15a5385e70b8391073a2b3a70bcab3070e2ad270ac8010ffe2c1a709c801148d38467088e13169a1a0c59f4e138cee19ec59e4e1196ca2d2c3398b589c1f0c541ae4e0d96c218ec5aa4e0b8b32168c29a4e09958217e455e45ad8b5e16b45e74e07961a2c8422d83e49c0b381455a83a7153138161c98391152937f617082e503d537ee117871c9beb0a5c3a94d958b3e1d426c9c7fb0fee2c326bbc19b01f535c62d1851c99d71fe43fb8b5097e31b3c6754a4f96ba18ec5a84a47949e291a529c46108e22baa527c827147e3652525ca3f15f233fc57b4a47960233245744a43805635da51fc471104d28ee5858af5062a11c41f14a378b4e1e74519c07d0d4128be3758a2b86461f32513c07b00ee1a82511c7fb0fea2c524f0c19b01ed181630289e0943f1b943894a1b97e22d7250bca17156a0e2c54a4a1787420e2454c4a11940a2a2c02f46058c0a2cfc2fe8aa494131fe43fd8b0693e30c0c15787528c0b17e43028aa093cb26042fc899293c32d845a385fb1559276656d8ad70bf22b8a4e8c03d00761c722f6c94b0e1217b41b049a583be26924e2c7270fbd26de22d8389096926ae0d583a109792696158820693470c5422d838904260d744cecc7b0969265642c8cd08037280400d499393da26724c8c9e91329263e4f28992931727744c849899412263a4c0c9f5131525ee502898892d728344c0496993fa25ea4b3c9d912d525964e8896892bf27e44b3495793aa25924a9c9e112bd244e4f8895681271f646c940379396254a013c027006d007600e891281070b540494043804e010a00fc087005e007a009c013010500460088082801f003c041401b948e006a4ceca3300352656517801a932728ac00d49919446006a4c7ca4f0035262e51d801a9313292c00d498194a6006a4bdca43003525ae50f801a92d3285c00d4967947e006a4b2ca1b0035257e513801a92af28dc00d49539422006a03cc079003501de03b801a807b00f400d403b8076006a01bc0370035244e4e2801a80f701ec00d40398072006a028c91300a1001e489800680df257c037487392be21ca4a7c95f129d22e64af88b8912326044484875930221d2438c98110e121be4ca886e9193265446448ad932a22b2453c995114d22264ca88888db3269436c4951934a25ea496c9a51259237e4d288de918f269446348a5934a2292451c9a3114523764d188dc919b268c46648e9933a23a24a5c9ab1ae113be4d584ee926726ac4a9490593562412473c9b711cd24764db8950912b247444a40a5923a0292485c91d121522764b2889c82bb25940ae493192ca255a48fc9651295164e4c4859285a7262416947bf93261efa474c98f0f7d239e4c587be917726443df46d992d21b62451c9670db1227e4b586d88b2724c42c9489d9266164a277c91f09dd0b4e47382d2912b23a4169415d91760572052c8a3014901be44f806e912322740374051912a0142447c88f00a121d64488050800f21d4003487390e6001a438c871000d21be437800684f3201413c4cb38ee632ca5d5c033175535662ea8d589a6b175469a48678046219a6ecc6dd1bf520a6400882891af200446b4dd5879e37526c4c03d1b11129e39584a69b270ca46c94da5879e35426cdc7d91b4935ee3ec8d9a9a030ecc6bd4c6b864231aa5fbc7d91a012ebe01e8bf681db00c407641ad811206b20d7c089035d032e01080ca8b6320045d741f5804607d20f9c02303e503ae01880ea843b00cc10e421b8066086a10fc033043d144601a85108a2700d42894501804a140201fc08d0b61007e00f803e8b6702342d940c9804203226e8c7f51049315e42b8c569b770f046524093812637422dec3bd1b75147601e851c81af02542de40298052035a06ac02901a9036601480d88607024c181430781260c1a184c0930611070e04881c2839302440e44043806e010a0e5c09103952fce01e8bf281ef00e407b40fb807203ea07cc03901f108ee01d823a846b00ec11a40fd807203f206dc02901b50c160498304838f02440e34239807608e211ec03b047908de01d8236840f00ac1034dc9805237226b2c5731ac9219e36886d3000e) (ReplayFast.packedGroup 6 0x2a6277cc28107cd09261248e309def1f4438e4ef58cf62b5a779cae10ee62b72717cadf0ee22b824fac601152d0926717824916c62cbc5b28801158229e451c860b07b627d458e846108160e545c28ef3150607b477a8825138222046c64ef59d5e1bd436d86dd16b61df45ae4e338fa638ca779c39508161184400830f11da31f44818c25122e0f941f18825104e12dc0c182cb0b22052c44b8877117a25840d785f70d1d27d653d89f51995393e5af877116b9092672782491c713bc62e285c710d53bbe17584e08def13fc37b4eeb8ee6399e1098e6710493b960f18298915f11d44574ee381ce21a2124ce4f1c5e09244008eda8493092476d4ed588163b52770c5c116953b6e2f98b4a9cbf2ca422d8afe9c570f944e5c1250c5d02164e58085199533b65028a8b199509261248b84938f0d7c1678e2b01d922b645a88b710de238c222ced90501092672f824907060e541cd8ced1cbe0e6c1ca83831026204422280571dca2f8a124ce5f138e092476d8ee10cf622b2770c81310221024222805715062f8c4768c25147e39244ee4edb9cbe271c1248edb0cf620841ed8813102210243308a83089a31f415989170eda3b8c59187710ee62c846cf8b1e9db7397c12483db1026102454188ed184a291c41384611dd109260f6824910262044222805717c600b437d872914021dcc4fc424984923b6c33f81ed1dc23a8437a8b230db63b9e3b98b1e9dc3204c20488210cf63b8463e89171dc712d417c8b449dc3204c20481f103de0c3c3058ecb067603045a282f90ee21dec25a8917120a0f941f18c038262300c1404edb87b6291c41387d308c23a843f583bb0c022a72750ce9d0ee62c8a124cea1049211d47714ea18be622b2124c60b1d4219f433d82489d43270444089b9120a26ec76d8ea09d732c843b88b229d4307b41878ee115d63a8473686f50db62c7a4e3c9c70cf63b9c75c8eea9ddb0f341da8a989d733ae44dd4ee7938e19ec7738eeb915a20942308d971dd318047224ee79cbe271c33d867d0cfe0924456c8131022111402b89ed17c509264dd88f11d9626e448281f103de008c187860b049211cc2308a691452226c5d3881308120cec0608ec31db221ba124c9bb11e23b2c4dc89051a2207c40f7830f0c16204c204833b07ca0f8c06080c5026222d445b88b3115a238c076835f049233b67228aea8493270444089bb1a1a07b425b84b501120bb41208249174e0a045f88d331479271e4e3847510463b8c23a89c1110206944dc89051376344418788131022102402b83e519da3b9a771c9c1110206944dc89051376344418788131dc2102457583e519db05fc1af49c78c16397c41189bb137224144e088811db60c3c4e384711dc633b44118ee7937623c440988110812111419d8be3018a3b9672289dc9dc7182c41189bb137224144e088811db60c3c5298ee1937623c440984090676031472249c78c16397c41189bb137224144e088811db623c4765830f10261024541833b07ca030409888b51dbe11144e38ed780ae20424e3ced703de07b44dd88f1061e304c01689c710de171447486cd0df13b7e2f98b189dbb27746654edb91e23b2c1878c1308c2102c25a8a8306760f941f182f905da0bcc0f780c1026222d445b88e305023b64522886e9db3171436a88e89cbf397c33d8abc9dab031449e8c8306753b4e375828d0ea5397e72f8ab908c2209c76689c1110226e448289bb11e2102c230860b1506069476a8ed2834b102c0d284b69daf2f8c4084ed58826275452d830f05420f8c665846115713b4e4dd88f11d9626e4482830f08c2102c1f283e315060cec04d81d1026222d4768c8c903e53b3e2e088e89d9b0dfc1c08ca315693b2e18784151d03031c19d4e5f93aa296c6654e4f9c9e200459d4e4f9c5e3a0472f8e4e9d93004c007803a9d8f0cec0a683e49d8b159c3a54ec39166237c14083e7013604c2760c8df174d3afe4d287529d7b1b7437c4ebb835a1ac2740ce2f0c16397c5c18e810cf62d22740cacb1d7a3aec7404ebd87060e5475e4e8190463a043948b7b0ee62db275dcb491d7639764e08881137224144dd88f1061e11842058e5c9d7b0e6c7228afc9d7717ec7228afd181e39b45b64e5f96762aec4bc8e5e91330b2c44c4eb991e231a45414e5f93d229bc187860b19962c5c230840b072a397c4134eb78b3e359275aceb107c93ace1098d169d63242c4e04eaf8e522d6c756c77316bd3aae2ff8b808c9b180455846498c9a19245e64e8b861e3a2a754c7730b613a9e27385009d4b17142e388689d471fa43f68e451d420f3454c87291cda2a9a750ce9d1d3f39b45754e9d8e522c7a74dce97129617462e8886e9d3329f451e8bce9d2f1b5474ac5cf12953a4e108820d175133ee67d87de9d2313fc3794e8f9592398c5bc4e8d85f212d2745c4131d1307c419c425584aa094c0e7821e9d0f0be44d54e858ba2173c0958ba89d070be43d84e2f9c5e38f2740c827147e118457e8c17164d38be7178b849cff20444098bf90cd138be7178e7796ca2d2c2f98b3a9c97241c4aa827907c538be7088e2f1cee2cac59e8ad7167e170c18786390e6a39d45a18e4b137626e447489330e82184273ec461163139de39a8e771cf72b5473cc5f315b539de73a8e111c5e0c3c6078e770b8217cc5ae8e5916b5)))) (q (q (ReplayFast.packedGroup 6 0x3cbe4828916977b1c9410987df177a383a795c7df1deb1c9c5a24ed5861e3b5244cc30f06760f941f180c10306226213ac76d04e93b5620a8de49cbb15bc5e64e2d974e383646f8280994f0c3c76a4c1184ea0f8a4ecc3e704eb09cc3a9424987b60924511827515ce2b6c6538ad90c7627646088ef51371304656d8ad90cee3042653c27504920f6c5118ae714ba275c56d8ab30c16383472e89bb1372270468889051dea193c3288e2d159e0c542388f2d111622c4653838f1e560d7a653c31508e2329c796c41905460f8a653ca9708e219443278a5d13ae222c4588f2d062a0dfc1e6835f15a6368c6534f2d8c9e275c52e8651111622c423883150fda1f4456e821306ca3cae6d1880b07c938b644087d3181a2a5c71687ec9e3f11d42398ba69c5b0dfc1da8e2d15a53bd64d488db1dea17ec56b4ef595a62a5c1e68cc49cbb09d412483db14462b9c7068adb1dea304651f8827159e11843e98c1115a5396e18a8e5a9c5b11846514e0d84ea27625dfc72504262efc3ef4ca3882206ac25b4a5f94be003c009801112cd09d613a8e768acb14f4308427584ea0f6c1248a230aca0dfc7068ac1157e3ca42388ab51c12328c5644e0d8aca09d41248383073a0e6c7068e5d07b6288c7948e2d16a938362b2839b073a0e0c7068e5d95e62d846068aa49c1b15941bf8cc51c1938b65788c0d154538362b2839507060e741cd824904ea39742398475061e0f6c5118b551c1a280c5248a891a6226b44d38947123a30944118b470b9223a430886130b1613b40968ba7113622bc43589271c5a17c26eec64b1bb9159613a824907b6288c2b28ac1157e3ca42388461156a2ae47048f1e8acb09d41878249082e0f6c5118565169a3cac79688ed11ea240c61289b307ca209c3068d309e5b3cac5c2841707b6288c5418e8b03da07bc7968b4d14f227cc51c830f082e0f6c5118d310ade191c4478e11167e209c2e489bb137223a448286cd07ca1bd4096872910de1b445ad4f2d934e309470888269e5711c42308af3163a39245c2409f920a027a2b2c27507b60924511830f082e159479489ef146a29d4596864b1a62269c4818c2507c620944138c75059619fc7824f298c7619dc6988f27992e209a2b2c47108c22e142b28b2d15da2c5c31d86771a62269c6128823182e1ca4507cb310ee62cd22b2c46108e611d418784170c9634c44d689a7136223c448e8c2512c6304c5418ecb1d160cec0f780c1018a3c9c33b85c310461844474858b0e8a13b42b2892f8a8e24bc0288a0f000d159602485650d6217cc0d688bd1462225a793c0c50c9634c44d3890308c211c451a8a7515e23c1c3e98ea29b4705fc050813084eb09d46d18b3a9e4b060476d409f8136027c1f3894b05923c3a6d1c2751b462cba78ac30f082e34c42b78c1512b205440ad83e5067623c448349598cae21d44ac4da384ea092478a8da315753c8e00889569e433b444474f1980d20a026d1c3db1446368a789c33f0136032a763c01112f5397633d8e651e3131160828c13188a276a6d1cb851b460e0c1ca839b1e25368e18784171b462bb472e8de9135a269c47889031d8d397653689e70c160c3c20b8979104e26ec4dc88f11a2226a4482835f1a620f940bf864f1db5368e3058da30fa639746088b16818737a45d280c28f0319f433f830f082e1e044d689a711e2240c612833b07ca0f8c41280bd11311e0633e867f061e105c698864f182a2f344498ba712fa1e0441289bb137223c44828edb07c91e063c0877b0ed130561878c149e3f39245644f1584ea3c5278ecb730ee22de278dc1f1067d3c6633d8b469e2b2e1478a85fb16553c5e1da8cc09e2b11842388f139c8a2bb2788c77916893c1e2398475061e105c33e8f069e1f1d0c1404f0d9452288450a87d31c813c1e5d38bcd0ec23b0a774ca831d1607bc5e14edb861e3a2c19d8875013622dc098427584ea238e76d8b6484eb0c3c124841707b6288c77488e313e629e413a8069167e17043468f0f104d09d65c28ac114f629e44f9860b061e105c78682bd1e0e0e0c1ca839b15e62c7455287d3167e17047888825137626e447489a9120a1b3469883e507c6194c32a874304e609d443a8b5d178e22dc3a981310eae025c2d08981065234040084f0794f227cc18784171e223c1c4124f118ef62d7a786cb85158229e44f9860b061e105c59f85c11e1a3c3e4dd89b911d226a44828d3107c6194c32a874303b60a8c44988e505013c3651c89f314f23c241ca8b1d07062bcc4128eaf182d3c2e18789ad134e23c4474890307ca0f8c0ed87470502012c0f8813101820cfa784c30f082e3c1463a8f07937626e447889a9120a3b2c7458d3107ca194c77f88b111153c1618784171122225c45b8f051a62194c32a888b182b3a2c1518c1511d93c1618789ad134e23c44818eff07c9238e18784170c9634c44d38903184a0f941f18825104e31e433f8b850c022af44d6860b082e238c1c183951cc9238e16588f1061e2a0c745833b1dfe07bc2ec88b711d2238c781c74705013c06063833e9dff0c3c765833b1dfb03040984ee9849211c42308b851dd23bf457948bb92e622ea77ece4916393ba623084711dfa3ba455a4efd9dfe0e6c23084711df93bfe3258d31135a23c42308471061e105c19d80c51dfb17cc7324efb9c8a) (q (ReplayFast.packedGroup 6 0x224c5ae8921916e239436e851303da0cfc06085db026223a403488a583b63c3a3d2c8f106751e0632986551c9a177420947459126239420b830f1e491aa640088ed11ea30944d988231a621de433fc6530caa2532324cb850492012c2d9886108e23c5c57945b3958229e451c8801061e0f6c42b8b1d16be118420583951b1a246448b891511e224146128e8b15060f941f188270b5f31d441281ef03060b2c0d2cba70ee23832025c04b194d030e0ba86a0809706945c28249009620047948417018616bc33f867d0cf616cc3258d31134e30944128a3114e218f618789a712060f8c16583e5135a23c47ac806f11222e9c47288b71e16171c778813103de3c022d9c0c312f216be20b8801061e209c4dd89b9137e23c44d4890512c63d646988de907ca3cb47aa864f0c96223c59a88a70eb62ccc36e851303da3c4a289c7350de9030e4008f29082e0c3c28988270186192c0d685ad974a34c2061c39b04a2200418780c31e52279c51687808a270e6c128830f0186105c4dd89b911e226a44828f59035a30047458d3107ca0f8c59a81ef0c9e1d6c4498edb11ca3c62025c809009621820d6c39b04f9012e238804b0cf606b477682f5165629c451884710cf62d1418784171a6226b447889a7120626bc4c388210a2616b43b3830f1a62269c4818801082e11d4063867d1e3e22cc33b80c102620f9c4d688f11eb23c1c0ed85d911d116b619f824b048e1aa43d88e288a270c3c20b8f590cee2004600833b1d163b2c49642f58c962caa0d6c417061e0e6c12881ad145a192c0628d3104ef2e9419d42518c0229b20d6c801061e0e6c0618677082e06b469889ad134e23c44818f5918020cec745892c835b2004187839b018619f4327864b13ce253459a404b88e2105c4008d491dda33044d389b1184a258c4118f55009618ec7a88801134e3094411830f135a23c47ac89b112c62474481846108e611c423a87dd035a170c31e88e90c22192471c84ed0e8a013c70d8f1e835b200441188f108c211cc23a830f166a33fc3bc85ae8097200466089a7184a208c2388f51198226c44b18f551002269c6128823120626b44a388f111b21184239847108ea105c18785ad0096013c0f88413114a144c06085f31e223c7c43b889b035a22cc49d888911a21ac4098801f0b660f9c3b982f50f4a09dc10f82508a2711cc23a8512914b11cc23a864b0a272cd43bc87731e3e21dc452892901962cac2e685128b5b33044d889631eaa20044d38c2510460c3c20b89ad11e23d6448184711e9616b47af804d018e0cfc0f789211c723c7a490cd6712423bc44748ea70bbd3d7e4008823061e105c4788f5908c211cc23884750c9338e43248e288b5b2004411830f1eb211842398475166a33fc3bc8f1f1122237c46185ad02a61e843584f4b8ca23d2a7aaca6d0c963d5271cc7831c713d2e327864b1c9a1de459a4cc188e234c43258cc115d93526238841710020c3c1cd8f4b135a269c4788c250676208c0628aed166a1f4c1da87731a922cc27a5c801061e0e6c0618473082e34c4327864b0c76279c5368a2d166a1d6c3b38e4d11261de44728823137626e447889051e4b30047928f4a9ebb000c04d841305013d6e12387b09eb30084011833e9eaf1c7c3918eff0fdd25363b38e4c925b07bc7834607928e17c22d7c8911e3e253446f892d0b5e054c0d645af8d6216bc30385c911d2184427685469eab023404486b08b1f20044138475147e163c45785f09ea709cc3b6877b050223944498a811b3e29f27a8ca4514421dcc3e98d491479054e025830f02a6052c19f8f4b87ce07bc1404eff8fa21f4c57a4e399a96330457a4e2999822be20d2c1a5194f38a455d4c41872e329a0d2cb850492069471c8b38915b17045a44279879a352a0d2c801061e215c0d28279115a1184205839505f212d448c8917122a23c44828c2506762a0c74583e5104e209463a814d03de060c33b877b0ee228d453a8ec3174d22b6400830f162e2c6c33b85c30c7222b44dd89b911d224cc36686110a721d0459087351e861d5a456c67710020f6c4118a470c021dcc3e98f4b153909e6400830f166a2d4c52289ff150a2c8c62086770b8618e4230840b1372252c48289330d9a0f8c13c861104e62dc429c8756834b182c7a989bb137227044828881034a3d4476f8b168c932e9c4488649118616b20d2c8f110020c3c59a8a4513fe2c8c230840b072a069425a833b15060f941f18e8b05da026c0f788ad1dfd3d4e3058801061e3d547a9867f0cf62c64230840b072a0be441284b50ef61dc448c891711e22414745833b15060f941f1809b029a07bc6014f5390023d4c4134f5590022c8c2308c7916893d4e400846114a63d4c33d8b189ea71f4c4118cff0eda1dcc5908b1f0dc61cbc38a87130462145c7a0898e9ea31184731c40b1cc53d3e3e98f4d877632fa7a5c3bb1a922c7a620c80116a631045914f4988c2209a78dc0e31691104e18784131e353aee75d862c9e8f313c6984f458df226943ab4f43934a1bd27a0c5d506561f3279fc8dd05013cde4be876a8c7b18f479b4f3d979a222c5d388690ef215042c94f3b88c2102c49e4f3986521bac3e64f37824e184a289c0cb000a026428985f09e6b03ac2f84ebb832e18ca2d6c5ad1d7506b60d68f339122230a798c22d06e9) (ReplayFast.packedGroup 6 0x163a273c67f1a61104e78f841710020c3c209833f03de1e0469889ad1ace23a42ef84e70db11e0632a86531c9914f632286471c99021e20b8801061e275419d8087104e26ec4dc887b1352271469885dd166d021e4ec80870b921e0429e89bb137221ec4d489c51a62190459b4781951229b44e286411e8d14f640088230ef230040f78e8b061e105c19d8c131e3e1e044e28b371d9603043208e4d10d634c429e89a7123a18423c0c80110461de478f88df0ee633fc2398475061e105c19d8c131332267c4d4894b1a621b642758ed50c8a1e8404f8f3c810f11cc745830f1826200404389bb137221ec4d48905138a34c45448b370caa194c3ad8744810f11cc238847513b220044118cff0f021dcc04349d99492233e2fa8a2c810f30040f78e8b1512021c4e2821f1332276446747819002208c3bc8cff08e611d460081ef1d160c3c20b833b18263c7c4ec8999138a2cdc76587811d8634c44eec90b136527661878417067626a44828d311daa3b0a4eac41710020c3c47688f5120630944d989a1104e208c67f8d310ece27143b6877916e61d945018a4915121b74726815113b1021e043808b15121c9c4e28c1d04a522260968127019516be43d87de810b012c4448085159616bc42a8e0d157e1a0c55e492d85e212d23a3c1c10d8909f61cb827c8b5f16bc55c88551d9a2af456385af1572102c2308801061e209c4dc890507ca0f8c4e08881137623c442a8a190d4a0cec54184b7096a053404d81d1054205dc1788abb0b8203144748a95035e219c60688bd156a233410e8d168b5f21544ea8a5b19a102164448801061e012c4ee80850e8e29345468b7b164e118420583950b5d1d1e49688551c1a27e461a874718fa245c58c8c6788c23c1a61ac39507360e0c732474790aa319c34486871d162154400830f181e30d42e18c6908c2102c7838a831232245c48a81ef11d2241461283e314e620943a38773050228f453e8ec098d3303c4008b1f0ee631a47228a5315d639ac6cb4c69861e31a40d64c3590022c5c59884611e0e1dcc61a891498cf200458d84611e0e303c48a8c67169d27e6400830f0d1a1a2c3418b1b146a29d4230840b072a3c1c48c8917122a23c44828c2515060cec74583e514e620940f7814d174e1dc4761492d90aa38344fc4085810a24b45bd4a0190022e9c78f8d48925b216c4008e49181e2bf45b6847107063baa042c08514012286450868e810b216c7248055095e02141cd83831cca1a0c74f408590b6303c7248055061e24b44dd88f11a22304c042864908e2383c1098b408c93216c7248aee810b3444400868d0d161a0c04289e91d3e11c41af8e0f006217ac073820f0416226c32488e8925b24b442d8e4900aa3b743418b430ee216c45774edd93d21dc42d88e9f9dba2bc2500c85b140127e65a9868316892776444804b13ba27e45bd8ed7164d27e674f89f89daf0e547874e9f90aa200460787350fd21fcc3e9837f1e1e3a7c58f49f990aa20041878b2308c2102c1ca8827137627044788d1111022a0c19d84b50482383c57c8c0d1556031459a49dd9112012c4ee885b10020c3c7248afd08e20e0c51f8e6d13762db468887d106be1fb41e68f1b155d24b642d8ed71259277642d8c0f00aa3924668880113f239b44ee4a4390b6015439a87e90f82290c4ca488991123bb66c68ac89d1f24d401f4d8d957a33b62fa8aba8b5f16bc7834a8b811a022c3d84a73900211cc4fec77b104927a64968b5113fa332a496c9950dba363202aca8b0122025402a86ca911324b4747888913d22dfc5a3868319da2d524f4ce2913d229ca706c65b10213636015802d0df129ce539804a9517024404a86c894e727b4539899493d31a0c2fa89e8810b021453a4a87910a007a4f4ca6f13d2332c5964a01968a2804543868319962d4a444ce8f1002012c7578a8b149a2a345bf8e0d073a1c9c4cf899710fa30944138a3f1046116423a847315fa1dcc3bc889b111223446c68aaf003e07041d98eef04a92a2e0258eed151628144ca4ef18c2e184409681270c7e2f0a20ac30f082a3c02776c801073a27144cb8c25104633fc3b687731dda17d47784e518db63942788c5f516893c3e40084611e0e39bc4134e8f80963a3c496c92d1c370e741ca8b24925b3abc78788011e22386c3b687710ee624b44d088811e0e2c62788ceaf1e1e20047888e1b904a26ec4e0887b1102271470d4f119d5e3c3c3b687710ee63c44496c9c516e624b45b54f119342220470d8f071e153c3e2308b2516321184785c5f5162d16be48c8917122a23c44828c251d162a0c1f285af07c53c1e2058e8c9de32d0c4968b409ddb2ccc4968b309d5f2de4753cb450bea2cd2747c8591c732dfc714cb490bea2ce270dcb2508163a3a706cb7f16f60e744e24d8d8bfa2d22357c6af096d35263bd82ef174933063b38cc10eca222a660c65108362032653c3291e61012e0258e30974b34fc4124979874206ac25d494d8426383a106c6d3041a1c1a496c6e30e563d0c3a9492985020f8a025c04b1ced192636a886e81db026407645b38586094a124cf33035d012e0258249170a16cc5b1880116be192449488250ee22d743b98b5b0dc61db43a98eaf1e8524a6597841714f227cc18789bb137223c44d489051a620f941f18f2d0c82194c32a875b10ea))) (q (ReplayFast.packedGroup 6 0xc3c35286d91dae00bc41389bb137226f447889a9120a261c7ac8d310ece0f8c1f287650eb605442a0887511262f3444584eb116e239449b838310da042c32082470aca0a04752806911d204c400288a30e4600fc500456591e207bc0ed833f0bb623a2123c06b00da3d74098410b9dae0e0c43681510a82222c6868801061e1a9408589590e461dcc10682468a832004030806300ca29a404f885b1cda303c74c44eb91e20c3c20b8c0103de07b40a88f5910021a944498bcd11ca24dc140806900da1dec1778edb0c1e23a436686f50e3e087e01f87b0805f1b6410f8801134e30944118773005e11c476b810a84a728a442d8f0c843f00bc1bf847308e23b5c20b8801061e34c43b387650eb621b4457809f043e191c29e889311161de447288231eae042c4dd89b91a1a2414106828107ce091e096860f10d2090e36888e8843f3b5c2388417013e22bc436875b0eca1d9c698802f08e611d410f86550f021aa443a8893116e23944008779104626f44c389b9120a26ec686837f1dae0c3c7ab810b041a0a041f3813101820cfc12182470e16160c3d8421f9dae027c457886d06fe200418786a512b2056c0a88f5702161dcc41189bb137223c46868905067e08341f3821f1c59042e77f839b06fe20040858ea2843f07bc1cd87dd10020c3c3528779104626e448283e7050223944a7860882171fbc42d8e9c805f11cc23884751dae105c400830f10da22bc04f802f135a269c4788903123a3094600833b1d16208c67f81ef0ef22e9c46f828107ce053404d8bcd1d8621ac3228e850ac9027e53481a514c100be40084170eb61d9469887671dae11c4457886d08e60c3c0178e4d10ea223c4498779115223444728823137626e44de88d911e22414600833b0e8a07bc04f864110de032c2e7854111d213ac3688593043e1eac3d7810b04a522be4ed81a513c521b651481a5144100be239847108ea20041878ed502a223cc476887d120630941f388230ee61de43d1879f10da0a0447288e1005e01ba436c1ef03aa093a36cc41710020c3c3528a4513fe2a142c78827137626e44d489051a623cb41f183e50db2092e1ca838304951b660a8856f112625f444788f1082e0c3c600833b0ed207bc04d874310de3a6c76c89588b1f11c4230824b95f22c8c0d2c85b1c91021e042804b010e3abc2c786d9034a22bc757858f15122924338841710022d1c346868b0496269c61288250c7a2cda125ce1b07362ab40e08a891492280c20b8801061e34c43b386370eca1b0c2d58b370caa21d45e688b7174e2804539824b137626e44788905067e3bf41f241a58db23abc2c78a891492280c20b8801061e21b4343868911ea26b44d388f1120630946008e8b07c629cc41281ef034923d63448687082e20041878d310ece1834322864707ca2f344858ba7138229ca436ceaf0b1e2a245248a0310da269c39f8b3690db3abc2c78a891492280c40086a51a623c543b286550e7e23b4436868d168d21b620b8801061e3c2476d8eb514e51cfe20b8801061e240c61283e514e631d40c18f048db33abc2c7873f0db226b44788b470d063abc2c7839b155a1b644d38903135e261c4d68461164a07044108a891492280c338841710020c3c5a3868b11ea2cdc2e088e710da1d943b389f99c9a10541258f5a90db17045248a891e3e2d546b3847308ea280c400830f0d4a16ac361865d0cb2284414f89d90ad227542ef8ed90dae21b24ecc47308ea225c74749d591660c3c02685690bbe0304761813103b60f9a47aca891492280c33f8b368f431d6c5b9473f9d5e163c39f88f513661b666988767151229245018b370db21e0239fc58f082e30040f7873f134e1e84457c683168d1e86481830f06763a2c2398475151229245018801166e3b2c0608b470d16170478f88e71d861b54435473f9d162a245248a031a623b543b28e4d0db31a2c5a3458f882e2004187839d0e4e27144cc899f132e26a463e8905130e309469887671eb20ce45398ed50eca1d6c0f7858f07c620943b98f528b1f3b5418784171eb220044108a8b11161d1446e860d1df1104e1f1873f10490956187841701d7177419d4087810a105c400830f00961a94757808701d6209c4dd89b911e221ec4d489051a621d9c1f183e50eca1d6c12a8151061e105c7ac8801180227140f681ef15122dcc5e6888b0dba24dc46e86f505021c7c036803f1a9103ae0758255873a2d1a075c0eb137621ec4e28b4681d72754400882314e22d1c3bc87731d160c3c609847308e21c9c4e28999133e26a443e8d311daa1d943d1888f1c9a00be468802f04a9021e02580851d5e105c400830f0d4a021c1ce839b0706280c5248a890826209c4dd89b9128e26a44828d310ece0f8c1f287650eb609cc0a88bcd11162dcc45588b111ba1b7407589591b461d4c2e085f10eae168447484eb03b6228c14086fd057a1e72075c9470b9204ac09688e901d6076c2f884eb10d1104e043839d1512292450184130d522cda209c473010e0e741cd8a891492280c1c1841710020c3c59b85c1082626ec4dc89bd128e26a448289871a621d9c27386550ca61d6c3bc8875112622dc47285dd0c820cfc187824b03de091c14087b107ce160c6d185f088271704400830f104633fc3b987790826030445784e7135a251c47485f109d6) (q (ReplayFast.packedGroup 6 0x1b44369886e9e3718b4502c5a70ea105f63c6869b108d00b60bd817d104d00ae16c8304801300b401586fb00121cd45024f1985c608da78bc7d3076a30ba78ac9a9122d3c4e1d981c109b13c3e0dc86c285830b341604f0d83ae073c19c42c1858212d2784c3190b8e252a782c09917853c063fb898c9df719043fc880c9d1310747444ef9883a0ce4152c2a50969029606080a49ddf192c6984eed8ff224aa775c295080d3ba62c687049dbb245c4d4892a9db70a543ac4ed785ce12aa766c2950936101a761c6370d893b062108467061a0e044dd89c11d6b23c4688888106720d741208e9e9d5f1fd432086831e4e2832751c8551c193a863ff86831a2d3a7e21084b49d370c341c0846501d20d7a740c41f1d0133661c0845b19b13a163b88d569cfb209c63a88a09cdb17f44c94e6b8bee2642732c7c10fd1392611a871c9c8b161c01f4e2d88f20d7c0c388269c27026c0974db985ba0a6a4f6c6770ffe209c3098459024a100225fc353097e0d52004c00913d924363ad801a88571314362400d8f8620fa005c875121a10aa004c00d001600246a4c5f5132133063fd8cc09a73239c4cb4c6384260e4463189c499f310b41ff4cd18ede1b3c6214c6985b60c0a633c8591025055625d815509693116425883e986b33e425a4c1d8f8a12244298c158d26210a605c22709160dca5fec477059e20925f4c2950ea52f2e4f2897a94f7119c1ae4a11900234e2506c7f5125528062fa899293f30be44db49d98912214442149d585f2255a4b0c8e7134d253e0ca84a2924319ec709490184261b441b080e710dd228e286850f175121b6224844b00bd1f9640988110892112c5fe47e38fca1f8c3e08a93141a21b4451850910f3204c40886f502e221e247ac9010f7d228e5a588a311e72ac42fb8b3a91471f043f286f503da2e0c3e98aff061a0ccc3e88b6f0f8a0dfc1e783cd159a2694594821308420ce44768bbb06ba116422d8b15080e0ffc15c88a2915f13c428e48a382c6115a436c7e51b711ebe1af878197d223e23a2c7c50802101c15984568e7f100415984068db310444d146a985f21c9c3d8467f884a069c25e46498f760ce231ec1910385182624c83fe8b271fec2c7c74d161115a653d8011001e26022b2c3af06e9150601a8bcd082513ae1df8ca4888b1b94373896888271634165c189174d09561af82cd06c1094e05e83130675092e39c80410a65091e3678bca843f1bc42be41db8022004c01c415d8d0e3272085c687104502162e1861280cf012c0428001158e019c4008abb1b1a2b2408588250eda1dc43b98ac515861b8c3a987291e85042e4e98a59082e0c3c4dd89b911e226a44828d310ece0f8c1f286410ca619543ad887511262484562409f97de0cea043c1d105420a02033c47108c22ad455c81a51dd9013e19f8efd07cd00be0e981f2800b17d455e4001810a012c043802f048e013c0008395070622bc04f800106fe0e541cd838300ce105c400830f10da00144d689a7120630941f183e514e6209463a81830ee218f45d385c311be23a40ed8767050100160008395070621b41bf839b00ce105c400830f0d4a34c43b388f50ca619543ad887500a22f3444588b712761114346868b0b822e9c3bd82ef14e626ec4dc89bd11d224144c383e307ca1594098800511461c8c10f40679002042c033815d14d2295477f84128217278c4e7810b13b5019e12988010d4a092c4dc882500ce0b2a125c41710020c3c4d489051a621d9c47a83e50eca054e0a8895880cf1dcc77f84131d421fba000c4eb02a6150420b8801061e019c12581530a8200044768254800334c432a88010ece194c44988e5082e1d6c320830f1206309439f83e314e60004140425582a609546984067900201ac033806d0d0e3c220a9c54109d6054a2a0c7dd061e3114609835918fa22bc48b8c6689d720040ae8a7d181e1ca442d8a6918ce246436d88f109cf39a4600415d8e461dcc6058a8a82a7105c400830f0d4a054c0ae824b935a269c4d988f11a22240c612888118023a2c1f183e514e6209463381ef03061dc414088e500de00c41af886c82bb200478a8683146223d20a9c8010d0e31d464b8f14809f00bc123824b061e105c27389ad11e23d644d38903136215041cd846108e611c4400886d013e0b2c3b287670eb613ac02786871e3e393446f80c702a6049c0ae404f8d4a150427389ad135e261c4d3890308c211c4436809f0ece1d94187841711e23d641cd88210ad21a2c02789f88ad311c4230844489d71184238809f10da19c431b867f0d1613ac73e404f88ea11cc43b896111360c3c20b88f11eb219fc78f8d6710021a3c2e088e913b215a402785df1db21b5c060886e809f013c4ea454188c211cc2388801115e21b404f84e7135a269c47889031d963a2c3b2875b1c9a1a1c3a244e788c211c404f886d115e139c34586491cf913ae42d874684971184238824a888b2c6442d8e648827216c72042cb953a216c77d424b962e06945764247805e163c54289ff148a2cd4125841710020c3c12389ad134e23c44818c2518020cec74583e307ca209463a81ef0182060c165889b00de21bc4728444848f105c4008d310ca6195460a889312fa1da4400830f048e23c476c833b01823ba2123c801120e26ec209410b90b63032017c4171002) (ReplayFast.packedGroup 6 0x41463a78634a09f11c418a8364a09b03bc03b504b83721b12824c22504d9411e4a589b91059411604b8868a0870ae41ff50418d22297a81fcc971e9140f65688315159d40ee1c08ce6a0730e041ca8ab49ed72b4c56884111ed540de02c866ea06b02bc0a241db80a6003c0ed4fa59f4a2d6a7b6cae11eda2b72819cddd165e19045a650318a46149c2be502f85d609a2816d02b0c6a18b40b285790cdd40ae2ca857101ad40a60d08da4917722ec6915027844e0dd20e4c1c70392059c020811ea04b05b422b50238772101c0f18236a0430b7c3a9501f8336402a80ec49f2031406e3c6883ea0331e3c420501785ce1e623c0c7811789405602980110026003c4c4501385b209ba808c19917e5403e0208270a01b0104137500b85ca3b22804c60115313efe3008aa09d93014c7644fa58c022a9a778c8071de1019e199806699a31c8c6684001847e0002490c4af12411e5e40e8fa48a931ba42a4479587163efa38dc05302c2017a38bc71b0e2d19ae3ca80810f2d199e333805b0cd53bc62e18ef080cf08fc0334001903a0002631c72518c5228e01a88a29f4b0ccc0334f2d8ff63cb272cc7fd1cb13a4e0198e929497200452545498a923e9274cc9f71d31365e4008d969e9320047a44e89872a3a2274bc8031d2d36562d38d9499e71b3c67942cb811a0b2a0aec7ff02b9104e01a84129bf71b9c6fd4a3f900228fa6ccc8011b310d0e375834298170ec46054609864e18223f1c7cf0fc5229615188a49dcb0b747724f5d83be3d72222c6e30889401e5b3875b16d140160298011001e004c4af500380a600440078013131d32ee65d8ffea003014c3c88baf190e1c627a8c0af1ea13ffe029800f002600444e84c8780a6321a764c0111d913ff610386f8902f10cc40b4ffb83da13fc37d4ff98752123c1ba4ff788e2383a43fc2091c1d014e029887e9feb00540fe8d7c9fe71084690c3811a413fc623382131ee53fbe20485849fdb0cb43e64feb90a21f3c63f40bd817a0cf27f4c67b19fd3f9e3eb832709320dd233ec67d18dd3f963fa8ccc8dff1bfc4a04fe3818a0e1419d4fe1882227e2696c4211a593f7e10183bd069d3f763ea87cc9fb7119c7b94fc1864e32ba0f2c1e5046939063e788511c813eae11183749a7702bc3174d0b88b633ba683c48910812a4e1868360911b0c344464a8f9a4e2092537cbcd110f221c00f41078fa6041a535c31f0ac9298e109897080a7014c5374a5b82ae12da04ac421061a0cea048c6470c8a2f32047c29900eb1e743a94055802a0512029c05314d6015442d8d3a80e7109402bc6551019014e69d8d071526342c7e08a8f012a024402b86c30ce2014c1e380730fa63eaa039c0911a163f045478d071526015c04a86c30ce2014c038c3c7197d014e3fa807300e201d452f805307760f3c5318a5b1d823322029c091011e014c7ecc1230242029c06c4fd787761fba683c055109e341a6a0cd410c21330e3eb8cc29fab1ca43f54fd38956078c2034fd18ba61f327e7c38b018a108418687811f7d3f364d285129f971dec23b8dd09f9303141a04fc7876235ea5f0c5d517c13f163c28dd09f87108c25a4fc180aa215469d4fbf88ce2f127dec55b0c592e7e3968b9e9f770be425e4fb9984e355a7dbc353014e35f27dac2a70969097e1be825f06ed3ece0a184049f63050c3194faf8b9238947934beb81662faa7d6c34b0de93eae048808f00e23ea244ac4770ef60bbc10788949f53048c09080a701f91c6e3e0871a9f4f1f643e64dd38a6a22bc29b44f98a3a13e46e94fa58a0e1d442d284fc9f470ea41a84fa188222ba27cfc3b90fd53e7621c8f9b86420ffa7a9c7d51ea53e665748b151abe2c327cbc9c1110212d278cc3791e320dda797c45b062a26dc79783e29f2b0c841a78f93886a10dc02f4f91865a0cbc4c54f8f89360a543c788471f1b1f043a94f8b852a0ffc173875285870b0c4fe4f89901a1d9420d888a9f0f1f14200840702e20acc02f4f85878a0f1c0214f838dc21be22e8c5d50ba6262a2e7c5cf0ba13e064088d851eff10ec4094f7d84521c527bdcaf70eb62be27bcc49310853dde4288c549eeb298c008800f0026262a4bfc6df0dc2262a162c82518ea00b41628ba68ed301444bf876893c302cc4f04a5794ae0044009800f12c93dce186838106b93dc63e587c306ea0de40cc80f69edf02b40144f6d8ede2b7a7b5cab315ba2b3c5708ad313462b427b4cb41129a2c123f2c353015a35f2004c0090fc921b6004886c83b700240ed4879801221e2764c0091d9101e6004807880ef002403b4039801200e203dc00900f500ee004803a807b002401e49d1801227426c2c0091b0935f60048d7c9997002466544478012111a5f1c00917c5017e004805e9ecf05c40b284029ecb1ffc34188229ec715cc2ae4f61856e0c12513c009144d3d7e0b18144980b1b3c4744bcb980a215c42c8bca9ebb0ac414c4d8780123d722c2c387061a361c3ef42cb8b0a0b2a7aec76d0ee627444af4995801226527adc1d504393d66346846b10553d5e1d884831b3516b62d68c009eab1b8c3c58be89ea71e1c4204f51832603da7a5c68319fd3d1e42a87e89e871a2c64e4d9d9b3a08da656c859195936761728d9c9e7b217426e4f338efa355a798c49910813ca62358bce9e4f1ffc34188269e4b))))) (q (q (q (ReplayFast.packedGroup 6 0x455640c88110866218a1f6c69b22aa1cd41f65159a2b2457454f85fb165d45762f9915b8bee2a928accb3f1f7e2caa8aad1550a9642e28aac63107de20621f6c6f10dc21a6c24c832d01020fb46448739047607ac1fd86310c5e1684006515395ca415682a8ae087db1bc4370869b09121264196808108b21c7c41a886510621f342df85210a521cac39c85090d8616a411d81a10ab207ac1f6828b00be059c0de835522a645545938b7f15fa2db4565839922af0c345df5155a2aa2bec5b58b7315922de418687f719a1455670c87df1342220488a8b170c062a728a9ca9715ae17f45714c898faa32228a8c54b229f1cd485c885e9b0f1a540c786c2888b361c3b98771088a257a736c16b02de39b2670c21319c139b6009800f004e076c08d8e6d14ad2eae5d5835ca29b154c3a850619f2641828a5c1990326101a8a4c193015e03f28a3c32f080d3ef62e98fbca28b11b42378ba6a287080c1de83568eff08443bf8706a217004488551418aee15ec36548bb8d9e22ea89fc2ff0916138289ec05f1e0a439a89dc1f7209144e657785f515d944de1468756a26b1e1c42351338f9a0c8c192803ca2631f241a9512f8db61c4c38e872d046944b6101872d0de944ae0ff8356a1931b6c8644a77824e29da894c75b15ed449e1d18e8ca1771b6c85d512581e20f62891c4a10d32211a890c0f307b1447e586875b161d447601d837ca2370ca403b511987660dca5d8c7330a2e2ec288bc3b7222d311634b8c4484cf0bfc13350ab8f2242aa88bc4a101e60dca88ac421096d444e8058718973f1b6c5cf511189061002887d0111f8d443629c8610a217003c009896aa213169c0ce82e700212f761398bdca20f1234643831f0752122c0ed8378a20b1e2c3c481daa207232444751018eb62b1287fc55b210924364868968a1fb004c0078011132537ae1198ec90f2237aa87dc727158543e646d83e5139718dc4e550f78f1e4252182c26f04da0ad418250f58f1a211a813c31f0756409a879c715046632ea878c2b5060543be8658b48989f313c46d50ed8f221e4c0ed507190ca20fa380c2050df10b1e24c884685431a5483841cf839e0b1c1508700a1d70b5c18150e98766324a873c0d306a1439632086149e0b110421f805e9cbb18bc316813b0aa6017a466c421058212d419c8ef904821c0610e88cd03e50b163fa84670e021b4478242a788421fd448c89ad13763a7c25b892b054e0b140ab8e5c97af344447486d117ad438e2e985d512bd320e25a8c83067143861dd83b90085437e21d8deea1bb1cec86dc3b90fdd0e4e1c98a9d071a2a621c9c3a507262baa86ccaa9074a2c8231ec6cb0c7a1b0286bc80510062c1a86acf71044600ea782c42107020c3441289bb137227044788d11135222041ae835f12563be419d8f0d02b615bc78250d3836e1284079819e9a9b1df46a68bf092f30be44bc50d183ee0d3a29ec79715ad042e0fe86f88123201c4cc89971352309453980910a7a1de4085453d88ea1d9c403853d112e3e22048c997184a29cc4cc89a90ece201c4138c750d12225c5d380911f11433e0fe8352a19b010c298509988b64262865cb430eb62d12149c293002143263998714a18f206426188109a731b3c69c50c58f262102861c6cf214943062028195028d42fe3ad8b42a17b10c4217805ea1771cac65d50b9903242de21e843b00bd42d629f8bcea1671f1c3a950b189060dd27dacabd07462c62154c2ad1f690a9615482a4a15f0e2418b820b14f53e1614583fe983f182c5048c1e80a7014c7c24f8780a63e1a7cac0531f293e060298f808013014c004486d80a621b24f4c05313d121e602988788023014c008400f80a6003a009c053002536260298d889b0b014c6c24ccb80a6332a4cac0531329111e029844697c7014c5f14baf80a62eba021c05300852fce0298bf280bf014c02f50ad855a002a855c5190e2d42a60298ec9001e004c008803d0e2d429e1cc8ba0a14b0c3c1cc8d399a722e82129c39704a5428e36f86e112f53b1e02980131d8d4286420900b06f9427e2fa8b4aa13b2df42338b22a1372bcc1098b5aa1330e3479f87de9f27014c7c9421582e2114a05fc935126e24e444b8bcd042a02fc437509780a610f421d83ef00be2f8c2a986309e47014c0098f22a023014c3ec83790e32404438a50958eb62d9a849c49b07fe0b844234df3833a37ca848c7c50f921c6450f908f85ca08d2846c4671055422e84485d50ba626243fa896aa11342245c187f916b142263fa87ff16ad421e5bd87f516f942163ab875105c20a62841c0530022003c0098952a1031f0441c8750a0ff0b7c14c507d80a6197c4368812a0f705bc1a8507980a6215c665507780a6368443c5075879636c26dfc7d11b7d358e3e78d62a0e7167427b855c8aaf00642ab829aa0e3014c2a9805f0cba04d4317506f83f237f2836c32f065a259a835c01701ed41a63c98846a06b064c81a506782ce070a831c19d20c541963958714a0c7065431750618276101282fc28f0ea541763be8adea0b701047d45041833a410282cc4111df5233646688c485ef108c17b84b4a0af070436450558eb62b7a79fc9a11102265c5dd8999120a26a43fd8411062a236c3b38e0f07ca0f8c2b781510eb6222c16081d51e7d384e30a86110306384a829c9b90b61) (q (ReplayFast.packedGroup 6 0x1f848d286f107da13242568081237e35948de87290e6e130c3e284bf0c65130e90391a5095a02046b291bf078247c42618c7ea2fb45f48c5520d96ea2bf45b68d5f1595482e406864b04ad12fe8d084bf240f47148ff91dda3ba470c56b51dd9ad61e5c586917515d22c2c55b8cd1161d470e5708ad1159e2b7c56a8ab323862b728dec83b234a132425680811aca0fb48df87e10de2116438f91bd0f8a18b43198671234212fc8ee91ed0e5a1f6a8f6d17122d947768e28997184a209c8ff51bd907613248e283ed08b21c7c8ee8671237a1cac39c91eca3ff47945c151eda35e47b46c38826a37b0fb43f0883b099247748d284ad010235948df86f10a52142478286a1237a47c61ab91a10c6547768d284ad237e1bb48ee4f9996163e6455b51af962a2bfc18a91ae899320ec3f091a50de2122c8f887c30f8a1f4c26487390a1245dc90344c9899218b28f8c7350fc2122c41d91a523e247fc39c9206a4132e143488013001e35266a490fca40f2e14348904122161e5c84152058f363ffa8b0d161002547fe8b09106a3e31f841f691f10f96174c2ea897b132200ec01c83790c060ecc4b251f18dda0fb48ee44c99aca16542644e2f9c5e2b9a215c4c70855477e5858773161d45b65888b810f2e2b8a41dc7e107da124424791a50dda47c48ef87cf107620c43168d650b2a45b27b4caef1ed22af28fdcf0506a947c68e285bf0ba617548e585d112d2254c4c8831523e21ca439b801b200a334479151f1a1fa17d476351dfa34a477434d86930026003c2b490fd0be626423f0d1a50de21bb41f684590e3e477c8e3837b095202048df8d6523f619c48f88811103218cc2048163024a46840a2832b0f9a1f841b491d923d6209c39c89bb137221ec48291ff240738643ef51ff96222b8c18783e4a3fb0aec02f51f1a34a477c25480811aca0fb48df837b238e1bc422c871f23fa1f4c3ec83690c6604948d091d923d647c48ff91eca3fb1cd48fe520196262e0c3cb8ae48a7b14f458251fda3f619c48d291df09520b8c17391c70dda116438f91fd0a421c748f591ed104e26ec43d87df23ff1ce470c51fda3be0fb437691a5095246fc6a9837aa3f746948ef84a9010235941f691bf0c59477e39a91dea3f32c848fbc75b164547d62e985d523e724344c451dfa35a477a8d2c07f1aca46928f8d1c523d647b43ef8999132e21ec4828c25104a478c82e91ef13be289453282a7162547be187840b07c947b659b8b1116e62d1c5b58ae3061e17043678e251e6547ae59d91e9969617d45c051e780962c528f2cb770eb62df28f1cb211e662c7a8efc3ed23be478c2e985d5237e01dc25151e38c5e18b40ca8d6523c3020425151df8de21bb41f684a10fae47743e585d30baa00ec013803923b60de431891a1028a058c0af851306aa1ce408d83d8a3bb1f34317862d016a476e6b284f300f5476618f8352a0bb417456e51d795fe0e1c57351d587721fb28e9c0af01ed392639887d11c9147463e983270f99473e01c8f18a39b0e8c7914b918426091a5c5cb8b15f60e045924b8b97162e423f0c7e10f99472e2e985d500f547267af8818a38f471c40087fd1619471e58a880516ed46f626391bca34302a48d051c59b262c4c4028b74a3870c542e08cd0a3831e845bf51bf8ba6175403c51bd898a1b2a8ddc5f5169146e62fa8b32a36f016c02e84529b0f26ec43d917087db0fb46c386e10de246c48da8011028206743188d65052e1d4c395879ca36b0cb417191b3852207aa8d8c49b093a00428d5cb4722df17dc556516387261f7a884d16322dd361e37683ed0a521c7c378872b0e721cd48848d65204200446c38b84a353288c4008b12a2d3209c41291670ee645a28d1ca95177e2a62810c2e72041442622c91a3235619c40ce91090022321c3a882df03d61f2c1858323065218cc0b18819235a46a48d78827137621ec8b88ac91622000457151af959a2e04573839d159a2dbc5c08bbf15fd46b63498b84a35718c409a8011190e0b7c0f587cb0c5946a6511916fa2de2e0a8d3d09f1675468e8d191a5833a065431851a3802a0044643814505be18cc3e581eaa34305840a2519f861e32828b9c7cd03d61f5c11d43ed87da020403f86e10de245cc2ac85950b3e144c8cf84a909932e1436084c90d85467e5c28c5d232d46763ad8b20a3372b0c5858b1f1cc62b728ccc34f06aa0eb48335197a32223be59988ef166946468c891950bea42fc5a4519596e6464e3ad8b7ea3233c445bc40d9823e04840b380d8a31f1b3c383518d961e2c8c5708b5f18822aaa8c5cb350b822d128c4cb330d9e2cc28c3cb7f16f62dd45658afd16da46163b791838d9e318a8c0c75b16b945fe84d8ac0a0e31f5c2479070a2e71bc4370851322e545f63ad85c1168545ee5998d4d166145ce1f6916122e545e62238818a2ef3c141d4834ea2eb2c142e08b02a2e701fc00a8631028a057c29486c3170945c670b87dea2df1fd43fe8b74a2db1b045c245f9969217e45b150d1878a43428b5cb83169219ec5b1516996b619ec5a0516796fa2d1433d8b5ea2cb1b9c5fa43ed8e6a0fb28b1c7f50fee2dda1f6c3ed22c31a445c2515f96922ce48a8c5f7155d1e863d08b7887db0fb429085290e56457c8a88b84a2bf0d0c33585a8a2a31b0436184c922a145765a3867b16c1) (ReplayFast.packedGroup 6 0x116c58b5273828a0a4c2d38630a4e349b456b85fd152d49be3a882e10ead49b61c3839f153149ae934877315f228fc5875269961628fc57a5267a35233ea047c011011d49963c7925700f1498e03e879d177d498603e879c85131e3c1448752a2370cac88d51358faa44d28e9c22706ea0df41db91d2a4bf16846b2525d9602119c574525b970a1a548fc5259882e0f9a92bc6eb05261d4a89bc6eb226d2efe09a813f177e017a892c37d06ea449401c52558c5a48843194bbf9da601da4a9c95f131e255c4a9897b13160e345df5253a3420d525dfc45b177d40f622d8afc9ad735ac81e525186ee0dd401c822d03b5493e1df8120a46f11c45765221832e468290cc47115f54846589847115f947e629486c0a3b32c4c5b68b7515fa1df42d851af9626118459351a3961a11845905197801e05125decb1316fe2b2c57e8b270722116c5de5157a2ae1dcc3b88b66a2af2da43be8b70a18f0f041a84115822a1bb43788512822b141408a508185be0b6415d4fd99666180c5544f7f864e3e9a5edc28f0ead22b6255819d24310fb65b38ac522ae2bda1b4cb4915ca2bf44468aae868b1a6c3c68bda86630c84908411587da0cc42bd863708b213fc38f86ed0de214ac29085290e561ce41a28b850cba196c02f8f6b0cd604543e585d50c42187c30c85a91efe22b4418916106d246d424380109eff017c7c9923b080a0a2c8b04f6ba0420a3c256c7530eae0cd62ac879c822b196c32e863708b2442408a88ad1062461c70b9171095a26644cb893f1352309482a880d246e4794413867122ee0cd40e08fd8866b0cd42ef86030f7a3daa19ac335018a3dae8d18aa6915b116424191c106d338643ef8999132e26a461292370bea2d2c58c8ad7141a2d2208ac65b22120c847c98f95115a1f341aa917706d2217c08a83d687f71d5c1fd863498b306640ed483197022dcc5648b6b16f2431c57d44ad8f4245c44cc89971352309482a892b23c647921f5cf7f17c50d161f687390e5614a4290852b0de21bb4198857b0e3e126c2448307068a2e1432e805f051e0fac3a987571072187c65743458932126c2448307093a15ec5c286930cba196c02f83eb068a175430f80fd095a0f4c06c81c30d9220d48c385a90f4246c46a444ad9f260aec145883a868b12642448459068a1f3441886c90342461c3d08e1722e226844409055222a47e21f5c3f707d60aea1a2c48909320c847c98f950f9a0d541eb8831022b0454364433187da1bb48cb9021068a1cd41984345a42636540ce801286630cc48cb86ed20420fb42bd83450c3e1d443ab872b0f3a472c146805f0cba2e121a2c3ed0662465c37690210de215ec22c85290e561ce478a8b850cba196c02f8345095a1f6c92591af245a45b42fa853c868b48fc833834518b13c5630d87510b4e1e7262ccd5306d24762198d1970dda0fb42648735066125367b58ae4907b3c5440644c98c3620f43a84331a32e1bc437683ed0af618dc38f9213170a197432d805f0a5614a439587390662175430f8757051a20ea198c05f2042116462c84c9066206640c7849307a604849108bbd129a26b4735922b160634c456a4e6b962234c45714331a042128c5ff905706621f34840855921fa003c7358a568993408425087d717fe1f3490d832b099131669248c590946415c7829177069e0d5c19280d498b3063c92588310d910cc61988d5518b2003a909c5d3242549361c88bbea4971f34517832500ed49263eb8d52a427005c2ad9212a48f2b3457381ad156149165b292438c9a2cea920c65d00bd48f691e911ea47f48b48b692298bea14f48d348ad8c3219c431b8459115a0c7c191832522c122b622c87cd0fb60da4833834f23b2102405d9229247e22b459c523f9a12269c612882723d248da8fec07923f948de5999237167548f66989054a4770d541a783ad01a948e61df834ea46f3ccc5985235875647628a1cf05228548ce173883ea463355431a51978de21bb48cb83eca2ef131426386c8a0cf0c7c8bb434590be1b240c7906709520b8c16f82d90576113c1a280cf245f07ac03c522d96062cec3cb8ad4a457180c2fa8aa0a32f144c6789196909b213466551978a26465a82bc85320ad48a671c880d135a26cc6b388810bbe2cd459b8abb224e2c5a913d1ab166d48961d691d897ff0a3400886eb17fd488e20b841115a5488670c8a1716492ef65898afd16da2dfc5de8aca929b344443d87df16222b245b5894d15f5487e7828350a43b3c147d1521b86520cac03d521980fe06546b28634a42f2ccc90ac5f51685484e31a8165032a0512908cf9306a9483e57c8ac716463b045705207871a1f7a6e7c72f0f3912fe4dc8dd087db12fc376902107da373c6ca8735033a003c009883aa3fb003c9048ec69b9f12fc376902107da3ef439a91f1107617546e7800ea3e3065403b85d50c5d2e1e7de89910de21bb431781450a2614a40af897b0d862e1a8dec819234b10ec21e850900bd12fe39a84bea2c3262c4b589690036255c4af90c79722141e6878f32897f0fb437884bf0a0e46948638c7f22c220ea863cbe11f62174c41d4fb197c2476c316450781020b7c16c91bf1aca2804319807907de04ec28391fc98ff003c2cf8a018baa3ec241dc97b0fc328044c844c99a923b1a261cf0d119912fe3f090c71076))) (q (ReplayFast.packedGroup 6 0x4a1c2d7c9ad1c3216ba1ebd1c5177a00dc4d6887b0fbe3634146c391227100de4068d790eb62c3c46d8b22803b0a241a2830705760a346ce801d1c321f7c4cb8bbb006e2ef479f85f5251500de3eb8847224a1d3c3e5911b246100769438037105e00742ea924b001d007603b801c806f1d4442386230f8a0d541a780a707ae067c0678036a50f1f5c18f8d530baa48ea14cc6930c6e102414c8843108a1f5c3b69287251b415c9135287977a25bc40689ad10f61f7c8cdcd8d07220e8c575496f8f661fec55b8b0b161e318c57442998af6197402f82b308121a4c31b84ff0d7a214c2278299238a466c4b792490c6a461c8a4880d135a21ec8b187df06fe04824b7c5bf0f861f2c4238b870f32472c0f58209047636d491280bb250e25bc4cc87df1b1a0e8c5908b23048e2c7a943c93f1352177c4068b38a33718dc30f8d65249201fc8c3880d135a21ec8b187df06fe3ea214cc3450eae1d4c30f882f24924a7c3e6408f8532023c8cd8818a503265c4d08c251102365c55b8b0f16022ba42339126a3b320047a48ee71045466e38f872b0e721424436844722da386491687df134222048ec923f24e61dcc787919aa4e738643ef8997184a493c931c5f51609493e3cb923994222b4a8ecd09f245946469068d0f23b1043e1ba810f06f945760ab84bc8363209c0d891a294973b240ed8372850b0eb491341b18efa3c3a047c1b1011e0a648ae828489970d4c26583548527292c1498b0c850b1cac39c917b0a124714378828523ba3c148c880fd01f602c491c52199622486441851918e56471439c8b8522f6477429592270382493a8bdcb7d17022ddc5b78acd230a2bfa142c72b0e72461c28485290a56471437886ed0e3e217c5c2927f23f21b2c8ff926323ba0dfc70281bd00be0a1408f8353064a03f2142d1ff238a19c452389bb1a1a3e64529918724fe498c70291dd170a1a44067801d22c24ab414281eb041246448bd5267a2ae33ea931c67123fe455c93391c09e173c2c58c525b8baa4a1291fcb0f0f2e2b828f6cb0d0f2e2b7a8ccc0af0071457614c81b10de2045429487390a124574833923ea2bb217c5c286c10d961a4491f919902d218f4912810d075a033c1b9803b045a3b2272fce5f16293c6e588846116493c3e5858461163d2ffe0cd8bfe83630a640d84ee188ce2c02769d15d17012ffe0c9863092a73b8459d41b18a5206c47878b84852733fc58741b190be496a047c72b12a60a6437886ed022a1ce428491ed250e21740d88293011e28be2ac8f1a811f045437686f10532254c954873923da4a1c42e850903620a4c350808e85fb0bf415d408f8e7214ac14c86ed022a18bc8a491a10fb61f3405a8d5500b2380c940808f07aa28bc03c42938f9617549528293010215645028bff0ea21d5c939863106064a320d8c07f00fa498c3ce89f109be06c40c8805f0c5e3b4c95252878e720a6495486ed250e1f6c3e692af064a48fa957d23f255b0c8c41d5287a3da14a478782990de21bb43e585d5254a0a4c2ac8691250e18c2952c5d5107547b68f68b8485270a4c91751ed85324aa439c8bbd1446217c376871f23f219c434a86910fb64ab43e6929f23da45b44cb8c25148e2a4495252ad8baa1894937801c940b15645024ee79dce2c8a955c31f07560d3a954c95305321bc429487390a124aa4833916d0e721424378906724514aa65c2885f0d961b0434a923f23330c7c8cc52a7856e1152950ced512b1254e4a98299254148a6914922c92a71cac4a952a59446291c5058b15254a2df294fc7c506460c94925929ea54b2ca484c8afea53f01e400e49538532217c94f8b850e7214a422782990dda47e436581690fb6114c15987570c4a1f34517830b064a254a951c5ff16114a7e14c929f25431ce42848f05245a45b439c85091e0a48a2917c753201648bc3ce4f0f8d2a3c3a94fcb850532217c22786f10dda045429491f90d961a54348816908a618f41599225075a1d4c086900b06e54a7631786330d36359294dc3e3030204c214cc29918ba2e1294cccd115294a163e587c306fa3b24942803aa1872014861522b953e2aec7438b1685330a6434e8b850a521b0c0db9227a44e36d69158db4a52f0f9c1f282c9050149663fd9258a52b2c1417a8d30a5271ce48b95291801e04e4144805ea4cb10845804037a4ca00767638011210640548018f750036007401b9098a51f304c4eb4e0382c6380a703d27b24461d6c703528d82be137a945cb0515de2c64944c45b1ed10a6637886ed022a2e1434982990f861f2c2ea8843108e214c5c392870c62168439587392016400c791801103b6420c802901506fa104400d89a30ba14a1e0a2815f0a521b0a14ccb850d261bb438f872b0c5e468429585290e7247e4361885302be070c81a8d55023e1f341bf87d70532461c8e087df23223cfe53689e716062cd45768b1724ea3cfa942c7cb0f8608b41be528396ba091c5ad4b878f9637f48df42998dda2ed4284862f170e20bc92b87530532017c14491968533016409c807905314a060dd811aa4ff2c445648b6b16f22c9436c8afa85eb0bd459f4b87976a0454422878f001e00445c351fd8d3647f293ecd11120d49ee591845b15f149d693a8aeca4f30c5457d4dfb9ffe37ec4e8527781ce228a04fc09f0fbd029e0538038a4eb) (q (ReplayFast.packedGroup 6 0x1564972873f00ea100a973c63525ca1cfc19791daa2b7456c59f52e385661d5a6e1cb6f159a2ddc5948aff162a2e445ce8bbc8c3342f420143f18e6a14141b5861d0c3215ec08a801d230a3e1c1f88be31b864b94197883a87e315ec30e8f870c3219c438f8dc30e560cbc19692e307e14b96196828b080d4b7e8e2920b16ba471401b875b217129ae3e98a6aa5af169c3cd52d38d221a5400952cda59a2d72960cb35168a17dc55542fda17a0bf402f52bd9ebe494a78dd1a31e1e2fc44b9899f24063c6a862c7d5218906c60d888228efb1f7c4cb8c250ffa33ec413877d24bd33fe41391fd19fe4a7a17ec28705f90dae282836aa5272bec2338b24a45f0e341c88ab8a3fb2c846648af69d7717d459d4a2f8ba63aec517926f002546b65af8b451f6317cc59a4d3f9a7e208a6e1c6ed0f992f7e5a185f715510dae39a836a8bff0cb46e1436b8e720daa222d1fd0c5247e4517867100ea101c147829500be05b41f88fb118fd0fc64bd896712be006c4b5898925be1dcc9604075865e0fc403c807487e719c491d862908021f14197906d12f6006c4b5898925be4b5a1b5c36b235a20645ef86ed145e1bc41f986710e5600748c281150e3e17fc91d8629080247e43e28444a3fb18cc1fa8756a35b1bc437683f306d61cac5ef9185003a045438f85290a1242dc51785ff247618a48d691f9865a4af28d6ca2f0ce211143e28407051e017c218816902da217c3658a270d423ec60cd80b88bff1a747d891fd065a17fa7d8c69d065e050c7668c7e8bff37d46fe801087e71ce400e836b17be397414786ed0ea61bc4316855917c21cac08a83f307fe0aec19682db12f61e741838c1d17110fce1b5801d17be18b42ac862f0282397414786ed0ea6402c3788be10e560fcc65792d312f6264491785ff105e47e44c04573a2ae208a1b5c01d17be1bb47d8832d0f9a1bc43959185022a46b41b59155103210ec2b986910d2a4b2c3ed436b8e720daa2b9c62d0c5e15cc09d805e9d6f2bdc2338b2086d74424376832d0de21c7c284836b0ce23adc319813b00be0a2c1ff842f23fe455c8e0852b9c3233ea1b5c52b065a1f3400a862d0c5e359409d808100be4b4c11d837106d6036491351ad803a2f7c7d8872b252646b43165293a53a04ec376832d0de215cc6b2805f01020a2c9494fb18e562f7c00e9185022a1c7c7d886711d6e28044bd896712be25a496f92e312d61df497052e392f61a4c4f252e18ffa33ea96fc03900760dfc1c3837313154b760a08406888b111496dc32f0f9911164bd8967003625ac4ab8989088a1fd496cc39d19f54b5e22292c08e3b168c2d3871ca5ab0cb437391b3045e0042969c28b03d54b463e2832d24092f7e39a8bdea59f0c3466851f7884247da902c07900f601dc902529fa13a2be292fcb1f08ce2bd25efc72b17bd453e0e09226a1734a7c59a4f858f961f1c9674bdf803a142485c8b850baa20ec28487390a521f2c37886ed230a007408a871f24be3e1434886950c4e2f7c0084f858a521f2c00e81150d861b048a784d3037e3e1292fc7cb0f861a4c3618843108e0684429876d24be0d0c318813b00be0a2c1ff81eb0812082471c87a11c321f7c4cf89a112e622047dd875b231e2da27ddcb7116423eec562525f8f96497c31592bd852e101a7c2cf8500bd461600e8115257a15ec7c9872b0e6a34a40a19184a59f004411091b2a59b192c59952cb802208b48d952c982821a5431852c796624b162fa8b40a57b1cd495e52c3a37e0a6a95ec72b257946ce8d98010a5831fd467d52bd803a045495e8a0123094afe1a1807b24771d44937879ca30b1bc419087390a123e4c19883ff1a5204ec38d923b051e0a2c4bd895712d2257c00d918513154af619085731f261bc41ff8d290662050c38d828f0516476a95dc5f3168128ce0408a32a5734aa45c152b784660dd295ac0a71e314ace3cb8ae115ba2acc54b8acf04261dcc1c784711a2a16c2958cadd15662b4c4d18acea55f2c8457b8b6713462b12956d26f145e34aa954cb1516de2df45668b290db22bfa5ffcbff01ed4a962fd8aaea5471e3c008401d8e6a007217ac2f516914a7e5bd864b16bd4a361aa834f078e035260ac7cf109e3052933d22d00964a8a047d1c70ce2499c8d3401d811e33c400e528795762ef457652659102398a00ec72b003940fe81f88da989f288c406401d803a023c2bd8637189e2dac5c08b790ee62dfc58886f10e3e1ce4564916d192e2c948338afb042616c44dd8d111a1a413c38585e7168d325e46d8c971421313e00e8c4f011d492e3b98a10989f15ec31b86f10e3e14ac39c8c4ea453288c4069223162a2b445068b00989f38a49149231189e3c2c7829067249636d406783bf069e0c8c5c281c100ee3ea2925cf0506ae0efc9134c4f989e35d2918d263160535d63ef83a31b19007600e8b84977b084c6ba4b8f836a0f521ebc80d24462b444958b008513488c9328ad0803b023c2bd86f10dda045427f871f0a5614842948739003a197402f8693251a2cdc5a385c116f22dfc58886930c6e2c9493f919511b61f5c1448345135a210c6b386bd0bbe489c05d811b053303cc0ed401d8af6197402f8693053238a400e88430f8a1f5c9468b8f0fbe3cfc4cb85f517764a2a00ec6371c52197434986bd10a600748e283d7006e) (ReplayFast.packedGroup 6 0x134436e861d0ba211142fc896b065e17540a1897f140a48ec2a983f32042067488545f98ba617e22e8c5d1140a48ec2a986290ab625ec19787e107e70fcc41dcf9308011f86810819d1d8d187636e832d06860a5c29285530ab21d4c0fd805f0f3a04ec81091f88ba317442e9861b8baa25ea2e8c5f912fe25ea222c4d10dba16bc22283210df208140fe87e10bf21744502923b0aa6186c7c98f8b1be631fc41d45d18dba17e44bf8e5d257e01ec03b8079230a154c736866e888b134436e871f0ba2281491d861b0ab60fcc810819d200a31fc008801b0ee61ce48ed43f3940a48ec2ad86290c4a186c2a991f9088a0fca2e8c4d10dba16bc38f861d133e17444b987b3210e1fd45b687730e0e08244c485d30baa422c95f82970ab218ac68449898dba17e44bf92bf1312154c2ac832d052e27940f5461d89a21b7438f87df1b0e174c2ea92bf0ab218ac79e861c9b0f1c7c3ef84d10dba16bc2fc897f1d7a18740fd8d871cb918764b3839d0e72255a2e8c4d10dba16bc4cb8c251d7a17442fc897f0c3a262495f8b6d16f60a5c0fd85530ee6397402f882508b23d9a2e8c5d30baa4afc2ac862b0ba23cf614b8d09a3f21d4c810879c8ba3174c2ea92bf0c5615643e587c303da1c7c4b380790072257c00d879d0ee61d4c41289a508b2097c2008fef0ba118762d784d11d7a265c612899913521b742fc897f257e18742a98559052e27960fd87531cba017c3ce90211ecd25fe197814325b22f8431a8f6b2042154c2ac805f2372003a30ec5af0bf2259c03d8079257e257c00d879d0aa61dcc3a98825051e269422c8e5d00be4614131863702e205ac4958f3d131d17e62ad84fd0ea2169491d452586860a5c0f585590ea60b943ce44d1a3fe442426885250bf2470488486710ae626ec43d86ef0642455c38f8cfb06fe32941a987390dbe1b84053837f0f823c649179163019e25fa2fcd1c10dde1b8436f87c7064217e41bf8ca51f2a01747c7807b00ee01e44c78739239917e68ab871f0e721f1c3ef8997184a209422c92d920b91496268910925ea19c42b989b9135247042d786f903fa14942e985d5237e01dc90445258b5e1be40fe820506421f3488485f90a4a050c7c3834d01721f6c07892268a4b0c842d785251f0e18cc9798f928a4b16bc09d862900be15f429285bb09fa27922fcc3210c6e18748c28f871a1217e297ac4d10b5e1be48e081fd040a4bd43f0c5d30baa1f8297ad2f51f1f0c840a18f8f17c14bd66c3862f0c5a04ec02f92f38a9e15c401e80270a61134639c84d0a5cb174c317862d0276153c02f4cdd8eb63ada268d15722121c7c66e84d10f821f1c3e486e120ba050c96c84070e7e19c414d857305ba26ec43d91c119f645c41bf8374a0bb417485152d982862f8439f84010c6a46140b885750cdd417637086df0f921f0436686f10036257c01d895706fa318c4bf44d18e3e33742d784d10df2269482e814125b1417637c89a519ba4174103832d080e0ffc09d861d0c52307485e857d0b3216ec519801089a31c7c66e85af09a2050437c89a525b31fdc196840699bb455c8848cdd23811346972871f0b5e4174103832d134a0ffc2038163183a134402f441391be104a268c20703ba269433592d900220ba426884cf170a4bc68c286c4a5b316bc96c505d934a455c884866b056a0ae40fd905d23814bbe11c82e90025417666e83ff0f960cbc193823922e20ba44cf8973175a004c791900520ba3dd25d6cbad00f54b962d786f8906311642418830a5b316d42a5857d1b0f46145c24cdd88b2337441284831b0d1fde4d287f7040d49061df913ca3b719c40089015001e297c3fa92d912ad46e60cc91b89d8f003c76351b982de02e28c7cf670cdd3e461938f90a30b19649205043a086081a88cc483223141766af8968a0a3050c200503780ba40da66ece192406265c43d8c2519b93e3e31a85751f263e1e694840505be0a6a678d0a30f9a1be42e981fd12f533768f1882520ba33747998a7d147a27dc1538b6c99bb2a0452089fb054e2dd260ec2b908ad1fde15c84028de31b7c37080388ddb174c00981410c6916be395801c8a43180c55043f1964a108457143d594a6397a08acb0d162a2c2c5808cdd15d1007608a850500390dae55e8b4116862bbc109918e868b2e045888c971649045639a811485fb1f2c310873e822b0454678836a822b0bf437683f106d615ec08a871f0a4214a42828739230a0f541a285af0cde04ec0b88f671f0e100442387cb20a116be7c7865d00be2f6c31192e50e7e0cbc97743d58c6e16bc5c290bd0cba017c60e88531986415c1ff83d5055e136a2d7ce390f423c2c90189991352415449587f723722d0a17ec7350de21bb41f8836b0af604542d78be30cc2196c21d881310c60bf429085290a0a01d433592f30a0a34d497845af87e20dac2bd81150b5e017c09d81711ece10043e5832d065e18d48ed855b0ab20a54977c07725dd16be37683f106d6045429085290a0a01d433585af25e716a430f862325cd16be08a836b0dda141403a9109230a1ce402c86f107e215ec31b871f1a6a38e42d782fd25e34bbc0a092e500ed4bbe7638d49802235222d7c7a10b5e47de406905523ee4baa976cabb04262bb2975cb7715be283459051b9a3722dca974c8f11fe501d65ed828f0c46)))) (q (q (ReplayFast.packedGroup 6 0x19a2fcc07f0d2a35a22f7cf991a1e0452140c28123d50db632a865311150a0639c828107da0db45888b7f16f22b243cb8ae318c6270444085ef06fe0ea459284111b1517be63189c111020a041b683ed16221e5c571831f159217bc36e8b79003a17e44c5820503fa42144bd85530baa017c068813906a202e4204844101e22c9455682f908c20e8425a4c63850217bc36e836d07da2c443cb8ae3063e2dac5bc8773235200744128a111046116459286711da60ea42fc898b095a08140fe837506e646144bd87c31a7517be1b691c085030db45b58b790ee60fb458891a9003a1c7c57d84710b6226ec4dc8d0d135224146e585ef0502080c75e919485032c445bf8b791512280c8e08ae31cd61d9c39e86dd233e32942b7815104e61d4c3ab88930ab223943ce82bd050117be1b68afb16d62de43b9871f07da2c442d889bb1a1a372c4de8987137226a46888b7f1512292450191a91592084c3b3904f0e0e1c2c3688b470a1e03a407388a310d621a4177893719823e243d8856f007d0db639c8c631a1217bc1f6801d0e3e0db43ef837f1b6a38a46a686dd1316421c10281fd204241fc8428335866a1d4a843c6dd0bf2262c25681fd06e639b607880389a9b3a9c525c75b242d22865388a311141262e18f86f906a61f0436f86e125690db68d48e6d0dba265c612831f003a0db43b685f90df21d4c3a8820503fa3d742a9805f131601e48ec80d12439262e36e86f9040a1db43a8855300be07f42fc8671104245a44c58773230a438c6a6895e93171b742fc86f90ea61d4410281fd1eba154c8c2801b237e262a1b6c6dd132e309418f801d104a284441184590ce217e437c820503fa42142a9855900be292c09c85d506d939b64cb8c25133e25cc4cc871f22ae1df42b9847308ea39b45038a8d16da2b2c5ba820d0d9e33cc5a485e911460c744a54e6d932e30942b9847508e6455c4cf89870e3e39b4545875b16ce26644d4876708ea11cc4cb8c250eca1d6c52089fb16863d0c44b8e4d1f1219545994e6da2ae267c4b989990e3e2a144ff8ac716d22dc41068cf3168a17a4451831d1e01318e1f692309317353402f45ef9a120fb48d4801d0e3e1ce42f7898b22721c7c3ef83911b190d5e0698356931746a47368997184a262c5b68b7b1d522bf24c5c997184a262c935882118c62be482ec77315e9318e3b68c62a0a32b1c9268b6898c70c544cb8bbb1332241443d86dd0bf21be43a9875104ea08140fe82731eba154c20483e9237e01e402f8125064a034405c835101ba0dfc72d498b932e30944cf89730b6220944118ab515f22bd42398767041a2bd457c8a6113b6288436e87650bf21be410281fd210a262c2a9809700be0524447854110de279636887048bdf2c4c5858b0f156e2ba44f2877318c61f7c3dd899f132e25cc6128bbb0bdd39b68ab91911f6639b43ef8fef9ef60e448808ac69cdb455c4cb8c251cd93ece5858b0f156e2c348c18ae89a130fb439c853c895b3674684822d095914f629e85f52459346e3b28bcc8bdf28945328b0b156e2ba43b98c6304263f2c71688230da20d8438585ef0b1a346a79ec1f90df12e6e63e8b9a9cdb16c47bd4db995aa0e1c5764965931e44f44b2436d8c5e354c068817101720db41a84a4b80ee263c03c83a91495361e18a924c9a9b04e43174b9b9736300213ac90713760f8c13a88249a13078c6ce4ca5882e0c3c1f149018da6240263fc39d074e2a5a2d9c2110b65019e2d88ab500ce2b3a0d3c1a7179d279655b839115d1262620b888292ff42f430e48318fee421c3fa8b6d15fa2c9c3b9908c8fef209c411929f0ee6497a3bed157104918761939110898f4a4c5c0444580220a6a1f9c3f90aaa18d21f6c5af07e60fb436e86f90bf201d45f18819087a017c2a98a01257d01d636e82b91ed601d440c43eb87d620421f6d1eb07e61c7c22287c10f921b7c37083ed21461ce40a18b7316d6187432d8c9b098d18768aa8be308761cfc409883110c5131e5718ac90ffa196c4088be110b219c43488695164a386c6a6800f0fc2082457d849522490fb639c84450dde1b8436f87c907e616bc38f861d22aa2f8c21d881310c60fb45e58ca50286131c39f43eda2ae1df422c84831c2e45c44cb8c251aae0fb23bec7c920a2417230ec6e10dbe1f243e091570cb6204464d881910b210f421d920300be265c2dd8c250afa187433886290efa20ac22c87f68c3b1f1c5f0862f07de4172222c73912fe2dcc5b583f30b5e1be4268866b0e3e269430e915517c60ae40fd88130ba2218c222897a8c3b2b2426889a515c6196c408881910b210f421d8309164a386c02f82070fc216ec0ee8afb0afa152c30e8497092a00424bfc73907e616bc37c84d122ae19ac38f89a512fe07ec0ee8be31022455440c8859081210f470c830900be1f7c2dd8997134215f461288810a96187422c8d5723c62dc48938ac492ff1be426889a522ae19ac10382b91032204c2e8865b10c611144b4807b00ee01e44ab898112ce1ff41ce8cfb0cf643f2222c9a5040e0ae42e885d3175a1114243848500251fde2038db922491df670c877d1d6e0fb23f0c2131abe0c345ce8a7a8c3b0cb420382e9028200422e8c32f1f65134664d820517c50fb61f68ade888b081c15c82b5134a0ffc3fb832702824bba1f9c5af0e3e) (q (ReplayFast.packedGroup 6 0x3af27f7d30116d13ece4cb8bbb25f23ecc7f78f7b062a4bfc84a90509f673ecc5858b0f0ede2c32986c07d25eb1b7497a5291a4ae4a4403c530ba5ee211a5f3c6dd17cd4c065a28b7115f24c0456353098df2081491e50718fae41c4423429d9d7a1be414e82baa60f1e345f35305831e0664090521f877a487a966d18b259a2be2981c30109b14bce9798b6aa107127403b8d8b8baa362a5c7c4092106137c5c784daa6031b3c2f652ff932e2eec4cc921725f6170478052fd8aea18d297dcb0325da383c57652f99ed22af41c88aeea107297c20b9082a4a71f1c37792530c5d32963fd8ca4853b1b8414e52f78dba408497ac7531eba1be2979cbbd15f5304620887fb120a3042977c49f1d8d441e4029106a59b0c544a545ed932e2eec4cf897313320e4410983150bd9465e9668b74858f1f5c1634cf5a32e004c67a52d99af22bdc18a83e4a56b127c42052939bea01e280ec7d7203928be374855b145d4a063e28350a4e7124c34e8844a4d72d2417a8b1911b62c128f8c69d23e1499e24e91b10026003c4c85265963a236c5845209851e48245e3896aa4ab05e40d7524f8aa64ab2925c5c11cad48e655385fd1681487642c8e0ca05740ac06b859b0ea14866568839f1535482614785d0a3c70b740f1823c9caf200472b8e439002390a8edc65f1021473647485c1168d423633d908ca3732b542fa8ad6a33b152c2a7851ca32b41f44085183a3062cd2133c22104cd43562e985d521a946461c38cdea307180c55541eb852e07aa8bdcb7b164e492c589416782ce05a41a851798cb216ec36051638a7215f28aac003063607441f183e708be04c2277c50d09dd44f61968404a2230b7c2005107861e239a67ec62d19fa18c287fc1c1219915a60098568a1c7005406a4dc58ffa3712852cb09061e2b6a7d5c3291f55422e85e8862a10f0f0c556506395be105c586506180321ba487f4fc38b7e18ba7ccc3c90382138a794cb0b11b62c7a791c55306853c6e78d85530ead3c6e190906100bd37d63758df49e0f0d0c2ff85532179362e19792d89aeb1fd44d682a704cb11a41324d4d8f06143c3824d3b892e12547634d0986423e4c4314ccb8112022c25d4c63801e3c8a618c86d10312fbe78284dc976f29b452dc5f514e1218e20083ff02760fb22c7c8010b1d14c63018aae89d3017c0df92f087db0a3c02f43ab934222044cc89a9084a296c40642f3806a00cc384428185e63f0a02bc42900ad09960398f2884c716342f484e90a21062e0c5815f0385044e0898530848f401c5b641b1a20e0dda05fc3a3074a2a52047d19d164d019e0338281003a023c6658859017e1b741f686f9022a479c10081f917c642142a99178817f0a04047801d017e110c0d883bd04060d3c3e486f88363019c140808f017e34248bd40bf80ce0a040478ccb10b20fb439c91e6811f019c5c08b6f050200745948b7d011e1b741f686f9162a07b408a8ae7214e2fbc66b408f8e72019c5bb80bf00ce2df45b7876f16522b341f68b150d9e2e045288a9105021c7c047840910da158c32f881110c61a941f0899f1342261c4b988810d521dfc69191270b0600fc22f8bb6817f019c5948b7d159a2e041d18b6f16ee1b3c3b78a5114162a44140871f15ce429c4cf89a1130e25cc44086a91a46091c2b585830ebe0fb40478b15238e479c20490a5061e3c1c35284e9013e117c01f80bf1675045608a8c6280cf0a0400e83ed00ce1b7437c81b116d62de43b9873916222b2413189951862012a131cb1116f22c940478a1108c204544e0926515c506c600e828100ce1b7437c83ed036207e4100826504c642145f185531032017c0b681690246489a0d8c01d0502019c36e86f907da1c7c0d883ab1863110c63143ab932a499a0d8c6dd011e04544d2922d0ea61db4939411585721b740fe886d0aa64212033c739022a0a0403381b11a120fb48b641b1822a0fb45888b7900ce455c5928461142226f44e08987110206c45718739164a2de4140801d0e3e2b2417c87b10b56023c204886d096a12e432f857d06fe0e840d0854f13162ab40fe834d023a03c44bd41b19cc61ce4564411580ce0fb4140801d022a0c7c68481b10756080c1a992ab10da197c37c87c10f8e1b7c3709255014e152c12f8c3120c6321a684c31f0752110c1a78c63840a2f2e5f18818836306c44dd887b07c31c7c20941b187da471c3be91a3036204548ab8281003a023c436865f1022218c35285bb0afa14e41f045ef9606284458b43e19e1e1c7c1f084139aea3c2a1f0c6cf0312182c4cc899f12ee25cc3a58cf317e20a8c16481d50b1a22842f4894b07c22994209827e822b1ce408a452ba4722b4208ac3ed05021c7c08a8ccb10b2499a08ad157238e386404791ed240648fc2958409133e265c4d0898712e630944408a8b0efa493c0c48f1b1e1e0b345128ab716021b3c38282f90d52163425e856b112e1ab4747406787da1c7c03387392431019e39c8066811f2064409865b10c5019e03383ed0502007438f9157011e20642048443250217bc08a8a531382220426a922f0fbd135657c8ab5224e2baa047c65f17c6196c436820510261be443187c70f921b7c37091fb069e2f2c1bf84d501520aec14e80810abe023c31a406787da1ce403341159b2e0452033d1570e3e45c47d98997184a) (ReplayFast.packedGroup 6 0x2c445b9880516d61b3c00e8b790e3e35e45a384e90fae0f8414e8cf50c5e18b42aa921b166e46842ca859d0f9a170486686ef13e24894571413f801a2de4033884d164a044c5888b73100a2dac367801d0b7e1f0c3e585d5027e35e44f88cf115c527c61878e6311021efa274cb6b15f64bcc5ce8b90827f00743e385d3001a17544bd8bc517c61f2c033884d02262e3c09f85a1239218c209fcb8f003a2f145f187991bfa07f440c8d811ebe35a2089c01d001a2c445bc8b6b00ce1b74089884d260e1be4592811515c6102c09f8ac9134a268c5e387530eae2bec3c785530fae3b1c28e84a12236210c3e6884b0baa40ac4bd90cd03ba03cc1be413f8dba1be482881f917c641844bd90850baa154c14241138dba0074006806716fe044c3e187cb0ba617544bd813f09d21e343c78ec713e220bc5c249f1a4fe128437c8cf103ba0dd4890837c89d3044c3e1930a827f003408985d30baa25ec36e801d1e79044e006801d00ce044c7de8bb50c5e18b42a984e90f1e3b1c09f81351f6513a603381130c5a154c3178bb51f7a003436e8bbe82273cfc0068b7f0dba007458880670c6e044c3c7873915922e14429896f15f613a437c8ae303da0e0c2d641139e7e1b7400e800d00ce453439c93071aba3b1c4f8849324e6214c816866f261e05c40b581650a3a13640cf8113219935762488d5d10893cfe00e800d00ce3cfc3c6878f1d8e3de47de862f0c5a04fc09a85531f6725ec02f81fb1d793de6033800d16fe3cfc59b876d16222c9420887fb0dba2de45b58a891492280c38f8637101a26b44d388f11a1a1d9c5a385c10e7249fc5649249041a2b8c3b28395061e3b2c19d88e7111e0304368886e9e7f1ce40068b7f0dba019c93f93071805381e5f1861f226d35e6592845908b6211c3eb8afa8f5f039c06087ae977f2efc9488ec69a87241c1f24cf587c2104c7634ca18922124c7634c038fae41c489192ef108d2f160fd86f88eff2da4380cb2315f22ef4563452d96ce2c8457b8bbd158913165a18bc515510c1e1019234853b2f8c330865f109a1f5c1f08413107e33d4183880f057e0a7490d8d42838f057c0e344c180fe4782209c7d7093e211a1f0c7d70942211a15fc07f002e15540a28634850b206431782b902c6017a006c00d00ce2e140f0c65b18b9042e25a84b7057e05dc601400d80ce1c7c5c286a503c21ce40068b7b140e29345468b6d16262b2c5ba91870ede1b3c4b78b2707460be43ef899f1342261c4b988810d52348c3bf856b0ebe160c01f8935126e225c5e6845f02a900365c2873903c2019c0068b8f02160a144b783e10e3e1f7c913837f20ae07042968fa887c3019c39c800d170a0784085828510a625bc00e899913520f8442187c10826453c36244138c6e4c248c243e188b23eca142d11f238a1c7c14284130baa174c3e587c3171e0f844cc89a9006e18dc260901724a2496c1d680f6898317543e585a1239618c40fe92bc850b447c8e2871f08262e3c8e2831f24920f8436f8999135200dc98886370b42494c8db855e821700345c2873903c2471400e80670e3e447c1428e192406042c4cc87c71e7d0a1638f911f10a625bc8b88fef133226a491e86370d8a07043ad8fd882172e3c90189991352241491e86370c5a18bc2d08125202e402c14287d702150a169118d6b1ef6381c1f2410b82161f3437c83291aaa0164103410b8f921b7c3709124801b2e1439c81e1238a019c14287c70f86174c2ea800d10a6211c22c8ca1003a0f844d0888109821d6c085801a898335e47bc428580ce2e140f091c50e72328400e828510a6211441f92730f821c0431786c5234213042629280850b019c0f08739238a447c38f82850fae104e2098fef0eb6470e6bc92ae850b019c0f08739238a447c38f884708b20a1420989991fde26a448280370c6e18bc092875b25b10a160338b8503c21ce48e28ca1003a4924377828513153de65b88ac5224e2c82650c01d0e3e447c65087c7001a214c70c920313323cfe5cd905499431c7c88f801d19421f043eb91711c2e26645cd91c32601328641f884710a61164901899920aa272e18789a9120a48f44e58ca0971f01fc03e879892df214c66147018e024612417c8531ef107867148067261a1e3c3b68b850dba1ce4983801d0e3e07843e187d7105e20e44b78d4905421be415882b503f608145e3807722e2385c09f89990c5e26a49808637101a2e3c79f41e180ce4c343c7876d170a1b7439c9307003a1c7c6a481e10ba6175403b86f903fa174c2ea80770f961e3c3b686dd0e3e1be40f68f5d03f607743ab91850aa618ac02f81b325e2214c41a8e192406113c4cc899f02e631f44c380bb1ede043c3618d6b0b560cf45708ab30d522b4a0f0c6dd0f9a0a8475e82b1056a07841028bc700ee446c09f896f22e2385c31789990c6e26a4980880d1e7e214c2498b8e9e7f45c470b85f51e7d3526009800f1a9113a636e86f91eba08143ab855309d14c3698a801d26194c560338b850dba4c1c00e930b0f861b7437c87510ea64bd42a9855b05624a448c2862e85434614150862ca617019c00e930aa6271b442804d59815e356431a85750c5d4c463e387c90dde18d431691a10c6e2034204835524794c3e7de903720c14c065828b9b15ad4bfe1588bc6a5f34a5456b50518402))) (q (q (ReplayFast.packedGroup 6 0x259c4f58a7114622bbc56b8b4b08b641128a4d2230dba27dc51e8a7d15ba2dbc57a8f0f208b0e0415388f11f3f39a46904967a4461b746b58a230d4a00343058f9f0b82452457089d7143a29745738acf0ee6268c5088c97156626ec3b287670c6e195447486f51f7a222c36886d303f241144b351498c161a947cf85c1244635ac511800d0bee453c3e1914908c246343b98e2b9422325c4dc8637120a38aa8c6c9ff148a2a148ee8af8a29300346b5860b0d4a3e7c2e086dd0bee453c3e18bb50fc64aa455886f50402461402f862f037a37248a48118a29f288c8c684610f2e453c4e7ca99139e285452a91dd87020a9c68888e9058a3dca8c6d2a9229e2ac27cfd22313ce29b45168b3b15aa2bb493a8b350ee6220c1c082a70ade23c43b392a0939735ac98b8a231396277c5328b0b144a45d45808b1515a22ba45868467070249f24e5cd6b262e272c58f8b1716322bac5948ee7164217047cf85b093974c5c51191dd21964154803800d231a0f3c3f787c31446480c4c591ff08c2272c50852038f86288c5be8af9213a2dc479989cb939626e28eed1dd25714636901918d13ee28f453e9314a62f4aec075531595ba2dbc91b8aa6a6232cac58289eb14e228c458c8ad7169648dc550530d9ad62cac58289eb14e228c45778b1915ae2d2c911845b230e0e041538aa11a223da4945c3cf0fe546de8db8b16a407480c9438aed13b629845108ae915fe2b3c54c923788c248da943d1e107162a5a901cd6b1446480c5818b1515a22ba47e78a9aa407488c8c6928713b629845108aff159e480c54c528788b617049438ce911f231f4780827d15bd4a1e54b8ab1139e285452a8aa924fb3014153518d93ce29b45168b3b15aa2bb493a8a9f01c64632075ce3d01d6428a89bcea916953e7e78089b899eb0c7c9248c370baa174c67a86f498f31b7461b452d9a2223a4367852c842b49bc7ae875681d700340758f9f18f2448400680eb1f3e31e48ac83c70fde1f043e187c50fa630dc10a8125226e2c745b28af3158210446cc927d177944de76f864b0822236c4d389030be639dc6cc8aee842b08543174c7994462c0c5978b2b162e2cec2308c79137634448ac83c70fde1f043e98c37250d3e7e0758a23001a38dc02588611baa3cec89b87d31f3d44de89b8d6b0c02488c4f98a3914f22c7456d920316c944de5528a9d15422ac432591369e772cbc5958b1716762b5454f84611e7639bc63c40eb9c6e1f3c0758f4d22b125361d78cbe81d71f3c0069301197e0dfc988930d00a645641e780eb12991bde0f686f681d735ac91187fb251623e44d48c7d01d60f5a945c701251617cc6ae5311a05a1f1c66980d70b364c2a986c5350a6e22bc2d2930b8982211a984cce915494c0645d8ca325e30f3c65f4ca3a4ea2bb458b8a9f0716328a977c5d50ba6272403b4ca3965e2cac58b8aed153e328c96ccc7b19d14af63e987eea5770034957c7cf2523213c3f45261878e1fba8c6c31507024632730c85b1cc1494e68883151b3223a41f18da3114a0864827523d8fa60ebc3f5523788220c3c8c34ce9862a0e2c67452358f9e1fa2912cb05243717dc54d520388c2461a8f0c381070a2a720a9cf2d02a60f928e7c8510fd1375e4288dd6a39335745af507b9ab22cc210ac635206e15d410a907b0cdd470e58c91b78bee2a728d0c31511ea2ef2767cecf137545ae5c18b4922d6492a8c9c8e9054d46361538d112075461e1cb80c50f4b1e9415351718b823dc67a48d7d9c8626e206ac31f0baa174c7b885951af902a6054816101a9453e1e787ee9faf1f4c7eb4fbf87ae26b447485c11f7d45362f98aeea26f19ec81f507da2b62cba67ecb3916062cec4418aec98832c145958b3f163231045504ce5a31a2cd2377c84920fa339200ec737003a1f4c1d7831f19fa1bba892c04b1615448e916804b22432c14866c5f31611428e59892bb16b541465a185f316b940d658c8b17205717cc58e4ff58712345a7f7c5f315d91bbe39b83af0dde354a4cec99d1ee53f660ed800f01b13ece6b58ad125662b9a7c1d23f16f93de65bd877317053d7e03f92609e7f2cec6fecb4b0bee2ac2515c6e11455262e8ab876f16ed1bbe377898a9af307f47c14d558f9e1cdc1d78d549abb2b0457986d91639356645d8b029aab0c7c00e86dd249233f64c585d50ba633d60fe91ce99e3470c5864be786463fd2006c735001912b636e8737003a1f4c6a985d50ba61be425681fd007230225dfc1db18112ed602d805d0aa619641508cfc8acb0c7c3e984ad181215940cc9021095127c65638af9259a2c8c47c8bbc91772cd455d8aed0db22c5a426c5f316bd201668983628b2b077401d44e9a46e2c0a1f0c78d19410aee15a82b909bd0a763c68be6827f1e3498387c1107d044e1c18ae2801b00345bc811316e604fc8c9414584020aea09fc739001a019c089801d0e3e2b2409f829d171e2cdc564884d164a2c445b9880516d61b3c5bc84e90fae05143cc901720160af41f08ae31aa60c7c8518d5906f90f865a385c1164a2dac40286cf15122924501830f1c3627c445d88e708be143c47688971d963a2c3ae888a828b2cdc5a385c115922c4404085a50b42166c3168635219a198481a81451aaa005411b8f1906fa0eb422c89f115c50a760068ac9027e019c4268b250226) (ReplayFast.packedGroup 6 0x1f4c86e45578102155a8d4c81d235141b6190906c9ec713cc7b15291861e192c3fd89611a61403e1e4900ea497022404584bc85831ddc1608706a4071dd45d3502981364a5a3d7c96107ad03ae0758ea30f5e03ac0068eb1240603ac00691591cca448a767c801061e3b3c58e8b190cf6492a758c6dd022a1bd2732c3cf0fde1f043e186f30dea14241008be305091ebe948800d1fae1eba6e1c46114223ac48f74c218f9617542e98c470b2a07e401c83788f5f003407592910f5e30841e38cbf0f8236846184a3b9a220f1c58b8aed177a28ec55d4c0596de370c3918acc94774a8461b47af81d6399442a92031ad639dc3d792031cca03ac42b88551cee455c6b59291238e0f546cb89bb137227044788d11120a220451d92b3180a2c645778ad7177a40ec66c9029157930162f985c1180a2d7251dcb1f15ba2bd420580011ee634840e78a3aa56734446b58b1715aa2bb495d903b19b240a606e90289b8f371c436512596562c5c54f8ce915d93d365af8b450bf62aaa3d7cb0b16122c148ba87ae984303ac732800d17c6203c7a69291078e081461086f49e9b44943e98f4d25213b3e2308a111d9e3102672cb2308c23392892c0eb17c6399442a88572406003494892b323ce3e0c8f6804b224a2c045688ae9156e40e439187e0a5772c5c56a903925f54ace1e782010dea4a863e08cbea52303ac732927d90aa4562732c0eb102203ac006865f1cca21e2929c5fb152d31066208ad6a46b0cec88388eca40703ac00687cf23bb21243f451dba3b621e247bc8f71655473e7bd8afca31b41ec101827104da0bfc11e4fc395fa2ef45654f01a3022d7a67ec64d16c9259658e827d154903ae00680eb19fa0f044b28dd790b61fca4b2ce3d001a03ac67e83c11bae41ec4b28b4105ea2d145a58d5b15de1f4c86586dd1aa63d042e989929ab71dcc5188a7113d62c1444185b10832106c4dd8d0d0eb62d0c3b286dd186e1bd44478abd040a1c8c68c820d20c21b444c9809710dd259600680eb19fa25945e1c3c12579259600680eb19fa0354866800d01d633f406a8d65001a03ac67e83c11bae03547e1884d22b203fc2e08a2320f612bc3b98d5b137626e44d487670be627cc51c8a7915e60c5478088e916ba1b3436886d3197e4c3c4b289810caa194c04b8bc281ab0f046eb80d5167544de10192aa99831c8c68c40d5966a2cac66087d31e9a03546d98d538dba354a83dc1fd19553b8e381836499832c0c59889e714da28b45978aed166a235c3b989bb1372344468689a9198232fc3e08c3715764bb43918d19041a413c3688ee29f8700340758cfd0782375c73b49658f8a313c2049281069e1bcc067820503fa14244b24f698af61bca67ec0eb001a33f43e983b50fdd33f6075800d19fa39848af800d1cc235ac7e18b4116562c145a28aef15ae2a8420b80c5070a0cec4768c25177644dc42d87cf182a369c22c8f689f8700347308fc3208a486c0068e6110b635ac83d8ddb256541ee73088f2a08b288c5988b3b15aa2bb459a84e9153e1dcc4468d1310493f0e006885b246935162fb8a988f0303141c2878099fb38f471b8d4519fa2d0417a8b4515de2b5c5a58773131133f67158d451446182c73b8cfd0b8217cc4f98a7915e62d7c56d8d998ee611c441289b9120a26ec20b88830caa194c8224cfd9446182c4f38a6d165e2b545768b3509d2105c46b877319fa26ec4dc86370ca226a44828cc11b3222c446e81251f86494a715cb311acb17cc5ad4d5b928216c45794d4581d600343e791ce9a6f180458447af961a19ec72c47019aca1bca075c00d01d61c045898b6d164e1ebc95d8b831ef228444dd8d11185a041c57e4c2d977a2b2c4b3d1dd18591ebe3808b6d16922c9c59c8b1301d60034572830f08161ebc7eb8aaf04fa23b4612896722f62e0a4b3c7d325211ebe5938b1315ca102c1878b390b822db45268afd2576116c1c087af170646a48bd80011376270447888e911022a0c77c88668e0300344b3810701d6259c95d8a23001a1c045858b01162a2c3c574877308ce20944dd8d111a1a447c63c8ab714a71c8c4eac213071234dc68c4701801a03ac4b392bb0e022c7c5918b1716322bac5948ee70b820c542d889bb137234446868f01164231e455c87230426413c2f3c5e70e151c0600680eb12ce4aec511918d0dba31e495c907b14a61c0457a8b6915860c547f08917122a30446128d448e03294c36e870106fe1fbc3e18e2b0f760c5418d831d13e2276c5308a21156a1dcc3918c971ab61d943b38655111621a42868aee8e03294c36e841124fa38ac2ea85d32406294c2088a111376270468888810dea1c0425a81fd13a949f652987bb062a27c455a877305f23e5c5084e2b94a638ac901c76d0ee6304447c87009c57104471551dd8f8230da8c6c25722fa14b68038a2323fe455c50889bb1ef60c54474852d0d9a30da4e5c3c70fe5259e006931712ce3f5c98889cb153617dc58149cba62e00344b38fd72622272c8a4cad521b717dc54b49cb8fa63f5c47990db0f2d259e98b8a2301d635ac4e5896713be29945858a2522ea2c0458a8ad115d2119c8ee49679446182c9118967163e2c8c58b89e314d22c645758b291dce17045298d97110626ec4dc86550ca62414822c767111622c446e925292cf488c36e800d2292)) (q (ReplayFast.packedGroup 6 0x19547a489bb137223c447489050b8e17142ed8f2d07c60cfc44781d110dd0a963f187f284eb17041878275082e1fec47388ed19ca4794594827d15623d3c39a86dd1f3e2bfa0a9c30f162e29b44f38b3b1672102c400903f08c23d242b789b9120a054a061c04f0186428c71b82a506663366025896583224562152c2a509931f3c4288c8a854b1a7434d87cf0d9e1b3426482a5109233645a1896521f9336642487cf0d9e1b3430d85f316ba25963c7902110810a962648e370da61b4436787bb0f66182c8ac896513d628c459f8b1924d6102c4d689a713663d3c4788d11120622045778d212076336422d8381054a06a498892a292cb456479d87cf0be62592767d2f12391186e2f9856889931a7434d87cf0d9a2c0c8c486510f1e456430d8b391092132230dc7cf0c35030e06190a292f741e45b644c99082132440840c3809e19c419980c31d9e25ec5828b4b168a20043b98823137226a497c9079169125ee7df897b219940663e991d492f73efc767867120f2170480c897b16be4aec5b250199ef245aa7dfcecf0ce20ccc5818b35165e2cec4008773104626e44d49079203248b435081911f7d40664008b39082e482c36e8a049f7f2cec3388b350ee62c0c4008823137226a40ce819b20f22cbc59d8b0310020ccc59c922d082e411462783b924161f4c1bb8637145e446a767c69b0d3a3b3c42887cf1f7e43f424888410f1e41e48774fbfa0f221443e785f316be2d8c2b4849110821e3c8c04f1f89224062767c8510f9e194424888410f1e41e44774d7d8be643f24bdc5c12521194600780130ca1030e71b804f1e3e0ccc061804b12f60646020873b1c161a840cd81911b4933966be91d892f70ccc4718ce50ee63b3a061c04f1e3e030c3e78fbf12f62d227dfc7cf12f63cee2f98b629e3f19c41998b17166a3c7c59d880108c2476479d89bb138222049598e630fa60eec6d88aba9e3f030c59c8d5d8f9e25ee4248c8a8ca300444c84275964e2d248b88b82818738dc40483330ca2218402580c31baa09d2328c7cf0ca209d44bd9295163226b46888f4f197e2bbc1bf83cf251125ee2e0929112cb2d7c7a78cbf079e3572328c7cf22b2186e7a79300850b202417a8b4b207e2c62061c7fb061e19c43058b17167629b45958b2f13ce40fc7a484610c6e15bc32889bb137223a448285bf0b9a467c7968125111618cc458859f018604c213ac7fb061e202419982750b820bd47df8b3e84eb0ccc91187fb061e239c94888ed12c9013e075800d16d64af4142804f16f22c4430586cf13d22dfc5b986cd0f662d1c59b833304ea2e048b691ab0c36182c2e08a891406366457d8fbd03820ec402086c304b632f42dc80f3014e076c92b832920dd186e151918484eb214c91381c10d8a214c8c2930719420aec37a404f850a4af490e80eb050a4af4588830f168e2cdc2e08b6b16fe1fec47387bf11d2269c476890b23821b7413a804f170109d6588830f0b821fec47388ed134e105c199896f15f63f8c13a8aac85470c04100900e84eb07044298ec31cd5013e4dd8b11082e1fec1878a491512280c199860b1cd6015c7a182750ca6393478f847505560a8c459804e850b4af40758b6b001a0ccc4bd865b25a21b3c5b98ca910323ef462e8d8122da0a140fc861aa5a34af44bd865b01d62c945888b47166e17045b58b7918ba2e0472187731ff726e45084c03836e1b124bdc0eb16d64b4436786d30da21b345888b7f0ff62c9495e8b47166e1704006922716f21d9c4bd80c70caa01cc4d68d6711e2177c7fd841492f72de45bf840b061e29245448a0312f62e043b98a110eca26ec478931492f72dcc5bf87fb08160c3c5248a030c1625ec329892b135a269c4788d1112064c4447092a3252e40ec0928afb21a64c1c601878f1d8d4c46464931110dd4a8e45a88e11b464a5a4bdcb7316fe1fec205830f14922a24501860b262a21d444588ed11e222dc46e88691776240c4d69297012e236c0928da30c6e40ec9838fbd15f625ec60190d325454c56445888f10d22324988c0c106760cfc1ca81f2a5a303ac5888b7f0ff62c94205830f168e2cdc2e08a891406182c47387bf134e23b448588db00e615bc2ee833b067e0e541558875111e22dc464915503e54b2e22f91eea57b03ac5c252bb8ee6395a8c3c421230d364e3b38d92a2d320748b44faf8ffe3eba3c0c30d0f01439619792ba97231c8c5c84f898b864392052c313014932c66588d8510212eae3c387cf109e20fc3718697108206748108ffe91330d7c07480e7175516462c8889884cb1fd41324e4b9006392a13ac80104e9364e3fd8f888bdb1c942f64cff903a33fa162c033058926761c0899c806f364c01b50a18fae42826e1c8011b8543fe35b90fe8fc30e543f052bb8f924b427c3c3211f0d474e03e91d280030ccc0004bada3962eb292dc5d324b54ade19492caa3670cb48d950e58ff24392848c019212140063ea9000a0770c3481d40a58b8e0292490c3db12414a4e3c79292905f1a64417498b8dfa262a950c7d9256d49661879258a427484c7de519f8ff6467a868c32321a1434e34c90d2a0cb1b6c832513f876244fa837c6e120dd41a63ea906893d321644f443d587b60f52943c4af250d2f163708bc497170ccc5c54b878f8e2e1a5cfc7d9173d433e19190cea1bb) (ReplayFast.packedGroup 6 0x413c4ed44ef96422dd439a852c87c324a4075867111761a4c8ec89bb1a221a444b283e116322d245a28aef0eb62ef45a1888315790f864b386dd0b8247644dc89a9095a0f84966894b15d6276c5308a2115fa0c7418d88db00e61d9c39a8653111e1bcc91d886f09fe14e427749678b820f848e74965967235644a6c73712cd22ee0758693117624a63e9894c917747fc95c88838dba1bbe39b8c36895b1fec4008b82883303ac34986910d2a19c44eb8a5d15ba2b545698a5f15ce0af4400846108321eec36786d31d462b945708ef3082240fc41487670ca619544dc888b120a2374494441981d61a4c5738ad70ce22b542e083e1159e3d3c86d401d803a2e121f0c801062a389a0e6c84307c220fa06ac20320f609c413682d704790076851801d20f238f4027801d039a38c47f580eb146e28cc36786cd01aa2d0c3a98f5d0a25035606a80eb146e0f042f98b5d0e6a45646ec80711e0a1f141a78285840a49020e6c0eb0ce207345988b4116162b742e0907916da1fec1428b6f08322da45e184ad212910665858af51c8e49a2142c7cf0d361a74428900509222da487b8840839b38c471b81cd0e6a2f0a0e6d079039a38f213acf3b167107367f580eb146e41e451986710ff609d45388b4b13d628c45958b4505ea2bbc3b98883062a28fc20c841b0eca1d6c4dd888b168623a475292f5039a16bc6ad42759fd603ac33880d50b821fec73b884d0ee6208c4dd85f311d20c5457940d58e6a03520a9c7c11b4100768518e37003a1b3c0278153050a09d439a8eb120a2462213ac0eb146e19c443088bb04ea321481586cf0f761b341ea85f316ca2d745b18f49182226e2142ccd901d5054e71886ef01d61a7434d87cf0d9a054c58c8b45169225942088aef134631dc55e41538d9a054c4b28285205525963e783af063e49247a085d324a2321c24f8bbe850b1f3c36787bb0d9a17cc5798b5d0ad22d8c22d878f18223b3c47c930882a7054c59c4275850a2d2200ed0a31c6e013c13a89650fa625ec86e804b075e00743f74965809e09d44bd80eb0ce227a45a58b1915de20043fb89bb1a222ef44b28abc93d3013c13a897b01d619c451d89e916ca2c745798ac122fe200418a8ff4989f2ae45c88aea9477013c075827512f625924f4c5f304e925ee4bd884913d2465456b49e98be6465456d47f1878a1fc24bdce3b01d61f3c34d869d12f627a456b8b3f163243f45a2926b0822127c4d9902711022af417c89ab13e33d3c55049e981d61a7434d87cf1cf20ebc2f98b1d0ad22d7c24f8ca714d646fc10489e9135a343481387cf15821c8c6a9928293d310446a992de92f738ec3fd897b13e227a458c8aef0db22af24f4c5f3239125ee4bd8c7715ad25ee3fd85c118ee2b6c6b5864b0f5d09d60758671009e2c5c56a827514662cec7a489bb1afe1cd44bd83af063e3d3c5358c5f20f608dc1018fb692f7344451d912491772c5c59d80eb0ce23d244dd8b3910c21cd491e8a3b194509d60a986ef1671054e3e782570dba054c1d78d5519e9054e63b88ba809f182c199804f0ce2030c59b8b4714062a245b58b110b820c3c0a986950d221a4c7638b8100ce200413a8c4f0d9e27a45bf841716f21dcc6cc879710462bec17f83b1137626e4113826911e226a40f6897b1cd5313e5a38b6b0d262e042e0867125762de213ac0c3009e054c3498b8100ce2c4459b8b470b822dac33882750d9e1b443698b73189e196c51788111ae21ad43cb8535008245ba627cb81164a1184205830f14922a245018b7f207e3d242b78655137626e447889051e5a4c5213acb811ee22c920a9cb850187013c33880c30d2609d43d987bb02a62c145858b150da21b4c627885b161e1dcc41189bb1a221cd40d2899b1cc21fcc5748ab715360dfc6704c4f9d462c4c58a8b0314ca277c5128b01161e1dcc41189bb137223c44d4842100e624ac3b3856f2629054e0a98c4f10b6266c3cb4c4f90b623ce39a82a482a73a8c3dd87b30d261a4434a86a50ce2182c0a988f313ee29f48028b6f163e2db415e8f0f207e209c3298655137224147968ca5139f224c47288a492f7177419f48f38c1619c4352869302a60ccc22787bb0f721b343d986910d2a23cc8ec879713761cec478897b0d721acc35a89cf164e102c13e8aaf1e9e0f3c82d49cf882e1bcc37a8509115e14140f6820103f214d419f805f004e02ec09c817292f71cec19987f31baa0ee41ea897b261a2d224bdd1510bee273c54e48f396962ca45c1873511e617dc7a7914f25521f8c6ea80410d723ea2162c2c514f509d602780c30d2619c413a8b3116822c2c5b785c11c8626e4672897b16622d042e08b0b082e2dbc400830f11ce269c72189b914fa27dc51e8b691cae313c02b8767104e15bc3bc8e4c99cb3d2458f4275809e030c349867104ea2c148ba8b1516063a8c8d48333161e1dcc39a8823137623a46b58c5b9fae486a13ac0c31d4609d22e3c85510210a9615287e88b8b1fa43f987d307a109d6187804f01861a4c338833304ea17142e38b4917061704400894b13723de441681a52421171e19986930ce209d42e2873510b639846ed87fb082e0c3c199879712a6316c92345c596722cac42d922d0e6e305c730904484eb0c3c352860b02a609d45388b4b13d628c458c8b49100240fc230840b0ca6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64603a81911fd601d40c887dd003a36ec10290790c3623bc03a90790fba00740c88dbb040a186c13a85f31e01186e1908549248245620c8c07520f2064447781910be62d7c03a907923022d8a0c8c0750fba00740c887cf10a2122445c8bbd02fa186c32841918fba007403a828720f2064459889e714da07145978ad5166a2ce455d8b3b15da4bb43b983830e461fd41868941130226ec23c84771a223434549820d24ee1c2a0c8cd650fba007403a8549217a0644431832f0bfe22ba0c8ce770fba007403a8485090e11640c888bb0b820a1c2f9916915b627cc51c8a7915e62b042b489bb061a0e0c2bf8bd68a933c8c2a449819a2a45a2457c6dd0be6220c4c041918be606422cbc6dd1475152636e85530a92472c91d419180ea0f2c39b90790dba17dc5528cbf008206442cb87c3205a14d46f088ae917728dc45d4cd3879a32fa51dc1f90a4928de2f98592917701d483c8f3a9107156c1fe8a370ea10a1e36e87d309060c9c1da84ef1e82324c783803880eb220c3ee801d14761f3c03a82871175331e5a08213168a45a43b98723137634446868d2f06b920ae8ab882a994f033c07780b899470f1439d8304926b1a7484148838fba007403a8a3b050e24d44418b34926b1f7400e807514760a1c2f9893498d71b8436f91f2986b1b7419081fd03d50d261908f8f028635dc7c383490171308610286f497973e4c02f813b1f0d28ee3ee801d00ea0a1c8ac8861198d259e1e384d08a931b742a9926f24764ab478a85490c6a050c95f44d186423e4c7ca8351040a034c02f42878642465421c8967142628ec64d865f0cc22f8c268928d1f2a17540a185d10fce31ac14388ad915a1bea51dc43906420ebc268834e94271b74268874d8df216bc37a40758fba00743a680750f9e259c45dcb4921961b7445c82f5093a4c1c87e42f5917205f445d90fc80eb1d3456b8b1916822d2c03a82f5139f1dcc5a242f596920bd450689a7184a1fd44128467142501d63a68b4b16562b5c58c8b41146229c44f587dd003a0f6c03a8a3b08ce0c341c089cf16861b3c3fe8f33137626e44e088f11a223b644bb8f0911023a047b98ef90432085c43788e1111e09fc76249cf8dba273c1f5880f17c60a3c5ed8f6b177f188c20149cf903228bc4e790b694771d34509c9e915dd1d363a68d651475280631b8c348e9b1f7400e874d00ea328c756893516c925ee764801303b63dd47c88a1280eb259c4bd8b7d00ea455a4bdc96700ea262a3a6ca3b0e9a40aa03ac6dd12ce1cd465486f30a0a142403a90b717951d364bd89bb130a328c3ee801d0e9a2d944b3893596c6329c5af474d9eb21f7400e874d1e8628e453c882508d2225c49a846715e611645af8a0115821c8c17c87b10ad63912500c3270fa61cdc1dc8377140203c461086f123a128061dc8bbf044e0c9c3e983771f5643545008f51195e1bc48a38cc18e7e0a6a5e1c46305e212ea5dfc7d3064e0dd24f2cf4f15f925ee51d902b147625ec73c45978082092c29b859719a6035a4bdca3b177e34446518b6512f627a4560839515e645fc5e1497b96ca29e451c89f31a2217044f48af3061a0b143ca8b6312f62a92286c50d13c92efe3ee801d12ce28ec79d8bbf0fba00744b38a3b0be6329e3ad8b5d0dba22e498389650ad1328e2f98a3a990b04ec2034bbf909a28ea162c30d07020b142964bbd8d3a12744214a3b8fba00745988b35177a26ec5df8b17165e2cd48ac8f4f15da28ec8468b3a977b2cd45de87dd003a2cc45dfc77314762cea5dec7dd003a2cc45de8b3b1a222c5c56a8bbf13d230b655d839515da4bb45e1c30d14f52efe3ee801d166a23c45de8bbf12f645625dfc73516762c5c5978ad51672218421089410fea26e44e089a91102482c36e86f503da34845768f4f203248aa5decb351477259c4414a01a3a20ee486a488396721d6c59986dd11724c1c44188bb0ca127a67a7915892fb224c445897d10d21dac1898e58939f154c7918a01132525ee39d81911cc9259e42483ea92cb127445d48b991720cbc0a18ecc917705048fc807d0d3a420c376c55b0dd922e63c7829525261ba42ad87589107126c93345658fa60c9c1bb902306f914b63fa830d08ce0e048c944ef8dd23f4220cc55b052e01da075c3e110b603ac3498735133606947308fb287c303ac349869507c22c2c5688b03162a13bc58991a9125219c45828b01161e1dcc41189bb0e6a3444574911f0dba17dc54d83c713961ae47d4841900821eec55b8213071229ea20ccd0d186e330455b43e181d61a4c338841909de12b41f08b1f16de2db42308827138222045b490070dba144c1018ac30aca3f8457a44ef90aa46521f0c92907c203ac33888bb0d2647644dc890513521eec25686910d2a0f544b284ef14e227ac58c8b4921fa236c20880731e5a0af432989cf07c513be338869323b226ec68886cf0f7212b434884ef0e6a14b45938c2d15f914b61ea867123b226e448289a91376251c68887bb1e5a14b436986d113c628a45348aeb1646220c073886910de364c3298655111d220e3dc85f10e06413a296c90513521eec79687b90d9a19c430588db082201cc60886370ca60f8c1f2879d145e48ec37a8125057a18942a9820503fa229402f807911ca23740688097064a02e445c80dd026217c403087031116) (q (ReplayFast.packedGroup 6 0x36c0d2818b090a121c22c885b133641e4662837f066a1a4482092d3221600440078c63200a40547ba830d0036084c3fa8da8866b1214243845922ee10ac2dc8d15002600440078c63200a006c39191608317007406d885b13361cd473087e900861f140c583350d221a546e985bb0d6e42f426f83ff05aa0abc222433590b61cd43f487c50f82266c8bc90bd1f9a0ffa0c5c5492115036e06d833507f6062c00e8cd90e6a0c8429287c10f8e1b846358071197e050c1a48435040a264c456418b803a1b748108f6b03163c6c25591850baa106496443fb866a036c39a83fb0a0e1f04292c6f50de607f410285091795141e39a832100e232fc28380150baa050c39f83488a0f007466c832118d61f344e491f486b744245b68b8316f62c9c5658afd16ea0d6c6878b9087f7152468443359252036a16fc7c10ddd062e8108f6b0956461434a8e5c81b70cd40c58459003a336406d80fb07f61fd416f877d1376483c6888c2d200e3dec82a875b22fa27ec5208a81058a2c821fdcb6f16fa2ca457f8ae7159a108417c821313390b7e36e90210a921b7428340fb96da2e0c5bd8b2715fa2b944c78acb1ef2220c18688fd0e46084c4b987070f66165a06dc01d19b21cd419a818b08b20fec8af852522121ae435a86370ae212ac07d82df0c4235dc19781430ba2036c05c45718d2a063c2b846b996762d2c5948aff15ce2ac421087808d6b1df44dc89a923ed14960c586dd20421492310c07d010246fc0fc8f848a4b152436e801d03160cd4283c4ab00fe1e7434a8f6b230a35c21fdc041079e4c1425580810a490cd600e8f4f07f64374021818b092a125c3e984590e6a0cd428385f98bf21d6c96045f997be2cca2e2c00f1219141e5b68b8316f62dd480a8acb0b721c8c29a850b0a0d0cd619386dd09de3d0436e86f5257e269419a4565861a3892292c73b00824a2c1e78dd30d7e3ea21fdc8550cb6205421e90b70b7618f20c5c01d0e6a336435c8745008617140c5808100fa376c6e986bb0d6a2f846f0418b8e8a1ae400e8cd90e6a14940c585f91ab61a446c583fa83173364431818b1b161a44007418b99b2218c3e986f101ee159492d818b0c42189c2dc86c290c71a545ff45258e8a1ae400e8cd90dba152467a8d2f23a20c9c2ea8ce510c6321429247458d721cd486e874500fa03ec6bb85d5065e050c05c80db132535de6bb86df0dc201e26bbc07d010236f403c822103f246ca3a2c01d21ba1ae466c87351a5e17e46ad86911b161d145d6c6df0dc201ea3a2cd6f175a141403d45f999b21cd434a81411b1603e40cf81b30e8a1fa435e86bf0bf24b24284919d0a5d34be67a8d5b0d2234ba67ac69519bd1ae600e8cd90e6a1ae46bf8cf50102376c6f08017065e050c4c9873f080e115c02d91850abe35da6f0cc6b1c4e0cb41488de107fd376e04086dd052a2f641728ddb1c4e32661978c989bb7376c2ff4e278de6141403c4bd9852a2f626edc32d190a46ca67ac7351e9e33646bf8e271bb6322c34887c11b160fec7518ddb0d22156467a8d8b257d389e7a7873510aa35fc6ed86911b160fec697c5591a5e35648c243fb98d6389c37986f50a0a26941fd83fe9c4f1bcc28283fb1bc31bd4642c9a5190a30726edc0130022297c8859005202a003c7ba8c63200640e43fa801b08ce0c346ddc2131b531dcc2cb4d7f8d2a050466f81b71b1615c4635918505fa4b9c37946b99e9e1cd400e804125160f3c42a8d7f00fa3ea435c8d8b01fa03626bfc305047a07e46e68f6104e135de14883f5258618ca616cb31162e30b456a4be98f822fa26b8c14117c24b242fc862f083242ca547c7f5151d359615b83fe8fc71f8c5734d5ba006405487e865122163dd452b8fcf14bd356636e8bda9aab0c347f14d2f9f7a2f8436e92be9a2b152436e9185051e3dac5ed86230c3133d62ad8fbd17b64612672c5d323963392378ca05064e474436f86f1223900b601684b699cb00e4942435ba2ae0d6a2b8c1410ae24b22670c30d070209da66fc6ed0282362c8fc80768ddb01f403f86ec8ae31b0c2b885f897ff050403e8327092e1594203873f1b161004079918525ca2ffc03b841903c617e4535805b08ad336642a83ea998f12244214bcf93f629045408bce981308f41374227844e09ba51dcb131f862c9a51bcb3316ba18045544a058dc23fb24c9d1110809263e5b68ae5164e2b2c7f88afc93030c348c3496b8c962c9a4b4c2db0079257e29a85330aee035a3bfc77f161d255e1af8e5b1dc1250658b87e115a922ee6048c8718bd22be7648304811f023c59144038536100a283c50719e5220e1c08389156520ae40c857d216d1f861c08cde81b705b406d461b9056497c4158dc51d6d0fee197832d12d241b47c8801b12ae25ac4c7895f0e461f8217acda917c50b6e27886f2850f20243fa8d271061064616d826e80eb2efc5ed401d8fba007403a8191050e1f3c2448c5716920bd48654287832201d43ee801d07f641e45a490cb0b7a2af45a5907916921fd4143854915de34244b3845915420e3c66343fb832201d43ee801d07f62b5a2cbcd15104909de13b880c87f741e45a48b45217e2d2c83c8b490fea0a1c2a48aef0b2e422c1fd8459157a0e0c66345978dba0cb4197888313250fee2a486dd2116165c243848521fa15648e58a0507f5) (ReplayFast.packedGroup 6 0x20562108ce0832322bc80581908e3b13042518c8720251bb61af8c7b2229174634d8c88886f124486244038796358a1fdc8510d3a124c71f42db8f163df20e5c22b077240446bd40eb81861f4401d80eb00fe1a7424e8141177a276489a8c151092362c16d832d0802101c43181e3086e29ac2a481ca85b7050424e869d00fa01fc49a86bb0ba60c843178863206e100a075c0c30e5e00ec075869b01861f441fd82db001e126c64c86db07ed15261e38d4a87f71b9c196801123621e4c2a442db807603ac34d80c30fa21b6c1fd82db0a0d17163c980790a2e287a075c5c50076030c37685d10e5203aa2e8c0c300761bb400a85d502862f8400786350f2215642a589b50ba11bb624d906881d7030c37686e700761f440088791094a106442381dd188e03aa378cb2f24562cd2376c03b01861f4436d86ec81af15e406b46ed87f6146c1f090690025146e3c8851b0e25171601d80c31756213c3498c151912336424d91b1202a004c2e246b59a221f8201dc0c30db600ea03ac7f51a4e208a01dc03b0d6a1a54061807504f2456235ac0c30e52030c3e8803b03ca01d462586a08c4f2c9c2338afc83cb168c2d3871280eb00ec06187d103ca01d419691650c4e1bc403e819d23f21e6c397854880eb030c3e886b5121a00ec03a85d319b2289a03ac0c30fa21ad448681e500761bb40a0819d00ee01d4397871c80eb01d4638471d8d6a079437680c30fa2243403b85170d7d1bb601d8cd90d411ad60f2803b01861f4437687cb0c4e1ad4378807d033a101c8fc81e30f3634f2378c7d100220a44203872f07c11bb606188150d6b030c39486b501861f441fe46bb9982101a35ac0c303ca00ec3e886950a0e0f8435a83f7193225a235ac69525a6003c1fd43f785ba0b8438a41e58076030c3e880810e3a168c2d387130e620fdc3e691d103c90fde040807f0f96472c31382311fa500ee06186db01861ca41fb80c300761f4473884a48c43045c02144f78c422cd21fbc3f9018600ec8e580810fa2129420c8635028601ec28d87130b360fdc8e8823487ef1f4429a825d0fdd00ee01d80c307ee111642d8c0e87ef030c39484f7065a1ad406187d1088a0fdc96a807d02821e6c20281e30e290fde19681dd03be1c541fb83fe888b030c3e884f70d6a1afc01d8019002a336406184450dea1bcc0fd8c1d0a3e46140b486c289ef030c39486b501861f441f586bf09ee25a235ac0c30e5e00ec37686b501861f4466c86bb07c2063c1a186f50de6187c0ee86c30a3e1c6235dccdf0d751ad635a86ed81861cbc01d8cd901861f4437880c30fa20fac37692db00ed1bc61f086f089ef050c27b8be090c723ec6b4805b11d50fce58e8af31ee62b6a17ecec1104900ee061803b01020fcc3e386e50dce1b8c03d814317c218d42ba82fd0ba340dc337829b02e2174217ec03b07e61f1c06186e70dca01ec0a186350b3a1684040807f05fa315c255872f0fa21c5c1b387ee87e700ec06183f310c61ca406187d1094a0774623486387e61ad6196916501850fce17e803b01861f448e5890d0f9a0fcc03d403b90c600ea27bd2fd1a6900ee061872f05fa00ec06187d107c2121c1fec8610fd10fe639780c287d7174c2ea83fa87c3141c6438bf30e2900ee06186db01861cbc17e80c300760cb48b283eb07ee1f4438a8c8702820f821fbc2e70f350f8606182fd00760cb48b283eb03c6101485b865f07c10fae84b8e07103100ee3e8890d115a0fdc3e585d3237e00e401d807720f20fac25587e706f10fde3e8890d115a1f348e883f90c6a0fdc90284f70d6a0b9c1718ef687ef0fdc83c83fd0ea601dc76b490d8baa4b6a456c7d107f6174c3e683f90c6a0ff427b86be839703e40e5819e87f700ec01e871885fb030c17e8c571b16218c1fd88ad010240dc3e88729094a243437a86f303ba15ec14d918e921b1f443c48df51caa146c4e848ad915a030c17e8c571b1624341fd492986422fd2486c7d10e521bd437986bf09e215ec872803d217a378a456c0c305fa315c3e8872f0de11ae642b8c5487f7218c35c80c30fa21ca4252841907f5218e36d80c28d73030c43185d30fa22f8435c92050f961ca41f0854902761e6c5c381fb102f368402f46b990c60bf440b8be10186337c35d85d301861f448df803d13a2373c35c486397c2030c3e8862d10c622b48729165240922b63e884f70e521afa431c2fd17c2030c3e88fbd1cba10bc2ff803b007a274403c8dcf0e31205e42b8816902b0cb48b247458be62d0a378cd8b19be3d540098011007a1ae235fc7190e260b943cd46bb9bea1e2c00846b9a22637ea35bc51721211ad63cd8e488c431dc459945959c9e2d922b8c4670b2d152638a822f03c64b7485440758cbe42dc5f1828f00e914968e18b168a0f1c648058712888b1ca436d87d10dea07f490242fd85fa2184215cc0f018510662d0859d0e250fee5f0862d0ba6165462342fd81861ca436d841905fa284c21542fd8e521b6c3e883fb17c61bcc17e850521ca1f32215c3eb19520fec40789a5177e1d5a20cc6db05ea0fee40c91a50de50f863188df91ad1030e061801d06931f3c4278c8a866b0f1c5fd40eb8c6a050c1fc8bad0f99036e39d83cf2019030e00e87dd01b6030c1f080eb0317216c19a40db803a036c42d818b066b0f04662418b803a))) (q (ReplayFast.packedGroup 6 0x1e3c3498c15108d042e05883f711722762058c3f7011e1a4c09a813f1d4e0fdc09a81e1011e1a4c2e880b108260924006860b0d3a042c46d87c10f861f145da8a1f12ca25ec41c86510e020a8414f80a90996128c3908d6b02ea1db43fd873d0c1626644cf89a9120a261c4b98a8b0bea27ac5778cc115ae0db46e58417013e015c45888dd1dfa4a5a265caf515ba0e1c47d84e7133102a60478693054206e450f85d11e0a137c26e8301056a0abc26583bf22e62f1c05380a9033d139e63e84e715b919461fb813503c2236c4bd8839011e1a4c30585d1049202c4209810b143e1f0c5da8b310ca206e45f78ba110f626b45ea4bef86fe2fbc6dc4bd587ee04d40f088db0f86023c349860b0ba2092400680b10826042c50f865105421a744b287c117aa18dc6988c2115a92f561fb813503c2023c349860b0ba2092405884130216287c825865092f7023c349860b0ba209240f080b10826042c50f92731a912596124923091b7182c04786930ba209240f080b10826042c78f8bff19c9104e80e8cf4816307841248e29095e023c34985d1001a182c08587d7203a02c4918865108264012124c1e1049117463ea8bd482fb1fec5ee87c7182104d61fb829d1d4e023c4298f0b011e1a4c1fb8135049a212c0be81d5001a1f5c91885d112ca236c209c413061e17d487e887f15ad104e46d808f0d2609343eb841307320e942fa90fd15ae326455044138e42236c20887fb011e1a4c12687d70e7a182c5d08999134226a463e890511021d9c039924b0e0205d42fa89eb06da1b7445888dd08262b5c04f833901824554098929691b7023c349824d0fae194425088db07320e9456a898f153d236e53689e70fae023c352860b174226644d48c7d11b61d9c2b789591daa1b742098ad492cb023c34981d5258d21fe36e8413a5de354a126c78f0825075689a849f12f505f60478693117205f209ac3f7049a3a9c047885310960924305810b8e7a38a489c8f0b026a042c18a9262821704d41c688fb134222044cb8bbb1332241443f87fb0822116c3b38d7319ce0eac1f183e503aa0284085487fa4c604d2126cea72272023c1fb8853109609247148f0b049a0c54918424d871a023c349913508b21b8c3c387d510fe17d44f58a71160a304484c88f90e3e0934707487f871a023c349913508b21b8c3c38b031822336447c887e849322e44b28d4882ef05dc0a582489a130c3c13e4bff8bea2ffa67ac08f0d2625bc058900299cb43f44178b1897ff19444178b1697bb023c3498bfe933b1d843b1888e92d71f5c24c884291f717d45d08b40874f2ae41d38a9c91d706bc25d47018bea43f234ec1e11c511746047884b1c510fde1fb87a11d4e485c3ad83f689472e841fdc5f519810fde71c81e183c2023a1ebce0d011d0b8e18881f3068104d64f38a6d16062bb45c9909881631f5c34e8d6c811f2e1407582e30162030c04791350f9e1e1c41f885119ca0f5c25192130dc61cbc38a83f7026a47c21fbd0371dca1d4a1ebcdc112f504d60f18752811f2e144f48b8501861b6c39480eb19ca471405887cf05c617441fb83fb026a1f2c1f58701011e465c1eb8b1712d62c721ebd0b90db61d6c475408f970a030c67280b10e520b8c2e883f7026a1f2c36d87cf07d61c041fd80eb0dea07b40fe808f238a23ac7bd83d720aa4ba44d648eb96262dec57e88fb15960c5422d854907120be4572840b133a320c797820917b91c0636d8d6e87ef1b6c39487cf19762ebc1fb4135970a030c3e78ce50e521c0436d80b10c5a18d481b81351ed2017a2e8c7cf01d6030c2e8885111d523ee589903d11f533965c280c310921ca436d91da92832504576436d8ece0db46c94cdf83c608d266cc7d50f0e41924bdc7d7226a1e1c37184a11ffd05f61ac87d7093205f466f897a99832bbc1c38ad6995704c41f34c998942263a644c2030df532161018dc7255531ee158829a98e3080c1e1834e931f0c7c4c74c6b8faa2e7c1158c55222e2eba62ac22b2191263e079898e988f1b6c8964c2d839e0f8a60ec5f514611e4e0fe874c85c72e140618793016241a417187cf20c92ffe4d4890517fd3056371902097ff104487c4be196122bcc22d8b1c97bf010406a4b95986e2b1a34dc20100bd141e1c68b94881b10345e643f78e521b6c28340b181621a6c34e85690d3a1a6c6be8650816302c43c78b8501861f3c371872f07ed19be4fc8c11122d1716371873105b50fde1fb8752816302c45c280c310a210da117c7d7256902c65c280c30f261f3c34e869b0e521b6c72a8bdf07c21c548628233045208bc42486f3237e148c3e685c50a12352c05880b501560f4494e811b02d619ba5efc0c30f261f3c34e869b0db64194395822f0a0e46fc28b913297732ee401f4bcb80fa02043ea91350dc60f824bccb1112f22c925dfc22b21552ef63c78752971b2e2c5c68ae2975b2e3c0ca8846970f0f246a84a278a2e13f2269c4cd09a63ea250fc4910f1e21124ecc9651d8d266e0f68ca892f725ec3eb8f74931f0eb41bb497995f64bcc6749087159125a602f881905721bd249ac1fb19551c0636d84190e01146e3ea86e50a35243611490c891f72d8c57e8b4915962c4c47d8aae886b0c8419884350562101247dd2d912f123ae3c8930a915f127c86248ad9ea20df2431c3951529) (q (ReplayFast.packedGroup 6 0x2f7659b864116a92f5631f888a978f2dfc03a8b80977f13742708e03254d10de4298436976b0abc1814a8b960a0c545774a87984a2eec51f85eb1cb5298e34091449177357c5ce88ba94bf2ca40278b1a94af127c2508bbf001d287e018803315262882168c82305a2209a46fc8df10d604b494b49e9801e1a5c80d49d995fe2bac2da83d51f2e133a1e0c3c11bad274636e9076932315ec43c498d958a0ee457b497b95563754563497994aa29646ea8a8892cb1e8c25e49538942003a4a7cc5d0ea61d5433186e90ab9130626088410b4e210a489cc0516f9236e04084aa85430ebc1a8407980f249f461d407b85422d9203cc43910260c8421c83c706a2034c07580cf11b60d3c0ef82b110ae2124489807900fa0a6c03b86e900be01fc2a887511a961e7203cc321028e264c2558d2880ef01ec03c8077001d236e190843911b5244e42a89e891b743047ce48bb8722084c7fb458d993a1e0c2c6870a9173200c4c6481b8dba3d122d9c84b1f0115a64cb8bbb04260e444cf89730e4a1c1c3dd836106ba0614368870b041a21f407180e7114621a454385b2866b1f5439686db0e31089e1cc82a683c310e489b41db9b0a206a01ec8591035009e10988250b2e006e4dd87bb14c5004e18681e08023119c1c0830d044d003e45c80110026003c01381db1d92264487e85f30bee15a452b801b007a04847ec81a1038222ec651854920063dd4061833518c60be4489910b07121a0c3ff8467199239bc25d403d91721cd445c80110026003c4c890fd0bee295c1dd8f75078e297c18683cf18c60f34801837f007a17cc2b488390186401448982131d42442c42788f29173352476346d58ffe1a0c3b98d3e8b97172c36a894a90ff037433884d690772cec3258b8290731f4436d8e55211e1c623d2c3150f4a20e42fb8abb1d662cc241ccaa71d662a523d2cabd1d662d020e1c7c5107505ae6e9807f1c161b04364816b03851c7662887de8e2305c437486f90af613cc971805e8e0329d40278a908d6b19ec3398aff009e2bc2207c1a9029e12f2206c40f08191a8683987508d3f2cfc5a4863b16791a762cf81f68d27254c328c04f01f916d65758fa115f9157e22c83ff07a903f62af80fd16550f5672f83d524b915de57884671635157e07e8dac8a2b2c9c3208b1689cf1cfc812840089af332423386b51375134e4c984aa899f365c92e882488572b6c58e842b15e5132e94f8b2315c21f8457c442b88ce1f821b8c7fd0ffe2d421b7caff16de084c5494353840a017a176d03316ae2d8c31c8b3884cf21547c042298dae252a113c4210f49072e3718731039507fe20c855e834f12d425b82ed034d07de0cd81ba821b1b6c6488b9f091a2fca077c0ef008232f408681f7187a257a0fbc0ef008232f461e80ef170e01041e4811f019e04340da81f7007a145c0098c0b23190436113810d00821ccc28c85350b6a017c0ff8301201d089e04080ef170e06d41e48041044e1cec86e8dd509a6135c8688c08844f03bc0208cbd170907de0fb8267002106ee34f804f0d4104361e480d30376096a033c04f00cd03be39c80ee81fb170c2e08b3c81df03bc1e4804101fa03cc8c640fd879203f412d8353038231dc5c240fd81de0f2402080cf01a604341b880a7045214cc28a81db01fa0bfc1134229814e140c782805f06020dba077c3c900821ccc89d822901de076c28c842b0a66141405340ef8e660f24020913b01de06640da807704b6145c06985350a6615dc782930300bd08a611482ff04dd0dbe251826f09b20dbc11e44a3810201f417f826f190e1362215c3c90082096c29a8533037615dc782912b00bd0dc607e81f7044609b21a9c3c900824a041a9826f099e096a1a9c3c904b60f243e2835303ee487c02081c1036a047c020837104521c4476485b50a690dc61b8823d0102257c28e801701f902f61cf83130179104e2cd85a70d910fde42a8cb087af0e2c6df80c287170f3c79f42a18bf62ac214ec42105f23b7425a42498842119c50682a71d6a26ca0f0c39708ce1e540eacd11054d073636e86f9040a07f4842857500bd05f697f906082f3119c7dc9206826b080c1de834f0f923192085c17b02f20d7a058c2f902aa23aa054c1cf1ee5023e8d3804f811e013c427842a809f0fdc14e81cd0162023c34983f7026a17440be83d70216013c57187c3176a1f143e08ca1143e02a476341cd8162023c34983f7026a17440be83d70216013c57187d715f62c4418a8b7f0ff600343e187c1164a116c5ee88f925e630dc564417d816204d4047869307ee17440e6883f10861e3c763849d09420784006804f16fe2b8c63c927e826b02c4047869310a6212c5bf810b026a1f043ea87d7001a49fc0278c3715c504d6058808f1096042c1fb8693026a0754126800d1d8e013c43f8ae2827f0e2c5564135811e02c4425810b16fe214c09a927f0d2600341fb804f18f22b8a09ac0b1011e212c0858b1110a62c945bf8b7915f60fdc18a845b0f0e05f448b8fe1159223e409a8693226a253c90986e31d8e2d1c6748aad0e5a1c5410482251ee60fac4e88ae3064a329a09ac0b1011e212c0858b1115f60c544298b2508b62dfc5bc83f70d2601f43c7884702fa23e448b8fe1159204d40068afb16222c945a3804f19d22b8c556897900821c7209ac08f07ee) (ReplayFast.packedGroup 6 0x4c5443788b5113614ec7094a3392f6054c0278b530ff22b1c01d8b691e9e2be41098b23101228cc5708f7311f226a439a92af217224aa519c1530f9e01c20a9cac700762da47a78af904262c8c1c4892112f62a1452289ff16fa4a7c39a81d515c201c40a9896683ab07547b949219e9e24845be8a3306922d7a519c03b0efe23e44d4892116fa013c5a9897b16462c3c2088c1e924325ec5918b0f08221fec01d80ff168a3d3c3bf8a331a262482519cb0f164611845638b69150a291457c877f062a0e24109859711f234443c18785120a24641f28177096d25ee5a28b7b12f6112c570497b964600ec5b480ff06662cd48c580c30be62d4c5af8dc110aa0c346ea897b042628cc45c851316e128ce1c0830d11f229ec47944cb8ffe159201dcb45181e00ec5bd88551f622d7a01dcc9f16fa1fd413c8b4514660ccc01d8d110e5e1f449788fd7253e483c26585e5104d00ee59a8b23135a2b842108efb16a6327c5be87d100764bc491f484d9d5e2dec42a884c97572eac6bf4d8b8912137264fcc9f181d34b63e88fd4993f213c8d64c958776352a519c54915c11afe64a83388d6b0a9c2108c9e8cc334b449543e1833a0f8232fc5fb168518d61e5886087d7362c54c8acf072e2baa15fcad308ce2b9a0ffcaf30d6a2bba05acdad0cbe196c3308be301861f44027803b0e521b6c37989351b9e0fac3e68a3307d6013c05a84f1057e1afa05ac3eb03fe01dc05a8634946728cc0f2800f25ae1afc38a84f1223608d21ebc04f07ad373e36d82f49b5b171c6d680c30fa2013c01d854925e2448a6e4c3b91b7d36b62e39158889b05b415c834d08990dc61b8804f01d6471a1b8c3710879308e1e78c2299d71274007443d99d636b45ba43719aba0dc206bcf8101ae2042057c327093225ac42085a7171e1e6485082e10c12101c21e80af028d0dc61b88b7710062d626e3c75b16a137065af8d1515f115c63b98570804f1bf45698ab315ce3bcc233802684930e541244d41926635026ded17b16d9218e6de8a9d10c62a5a6decdbd07360e5c55c4dbd95a60e845594dad90062d5a6d4caf315822d749678b5e9b4b1e343c7800e9b2f2aa494c8aa69b2b2cd455d8b33166233445764d8ba50e478456945438a8642d26bfc6e31ea617440ce8d95037535de33184469ae7204c6c08668982b30545964d0795de172457844e989d22cea05cc0b900ed079e420819d107d05960b28f670802079c14d40f5962a0c3c573403981ea00e2586d0d7161a201c5a849919322204254ac7cf10a2341a277c493001d03c67048ab3073e2a5470c8e1706fe07046bb885910a62b2c5638d73159a1e5c55b8abd055e102485e842f01e21f043e187d915861dcc2778abf0d0601d46bec641157513be56391850eb6493c56240f1956638641bf8e17073e35dc42c8acb158e214c5668797156e35cc54a832703820abc21790bd08623404874837501e235f40a391011afe0c9c27792509aff46142db86910d8535f620381e305ba08dc35d8c3d8dc630f2157c32709b235f415783fe9afb0c9c18182d507fd35de54a81c1156635cc27084dd1ae60adc1818c6921d635dc56687d7108135de6b98ac70f2e2adc193843306ea2b2c5f491009ae7123c2418acd1ae31e5c55b4d6d8fae330c4178d6c9aa71b8c7d343238646354a1abc3c306ad24261f489090c2935be38f87230df6080c5644d6d8d2e003a69acad71c4219ec0278ae68a2734d42894c2b93462b02225c73500e21f043e28c211a5e112c6a84a2b8bae28aa3d2ca170f491c6672a871905ca39ca334c8110cd2204a5cecb9d106d0c96191832500ed112661584491875073606981cc9877361462e41cd875a0d42004cc3b1022204c004817103990346068807692631a5c4984a058bae28126b4c8491ac738fc4208b8f1abf169c0dd4d5b86a60d3a624c85b1891354e1908325210a13cc03b4d51878e439a6a4c4dd09c60b6418145138dba204c408817100be0ae42894d3f9a7e1b7407590b70aba20642d080d71d7d34fe36e8757042a269485b80d7103134d64088bf90af6206a697c735102d24c634c800e921324c4484432f865e01da693c6dd0de61bd410a89a51a373d8c2d087529a2b21546064d0f8be6290c5b24cf5923226b417b80731a35236e03f88da99cf0c842024cbd862a23d470745658aca3322653c4211f9127d624a8eea92bf0f3461741c98e760724573880f1ced072639d83c50fe62cec42a88e281b3010439d80d91b4a005c0e4807f0a3a257a407c8550549071e56a8adb25e227d206bd159079e36fc67380eb0cce32f44078849194e4bc43e280d6832b10141ff81950955035e1e7873b0082035c03f808109563ea40e3840081af035c6e94ce78fa64bc2672c3cf1b7d33663b98f64997b37548ac4cb1893a126c0074ca781d6315c3334ca3a21215ca273cdc909cd0ebe3e9831f075e3c6403e8199046e29aa64cc2972279321e3c28473104931e63688e94868b0d145bf4c63831a1b0a628cab10ee22aa2221c44318cd30f688287511eaa153400747e58f961f9260ac677165d30460cd8fa898171f141a74c09890e0ffa602c7890f16003a3cdc64116791756243800e894b1c54252879a8ba717542e9807697ff28c453889eb16922d2c5828b4501222cf25f9cded001d2fbe59d864116b1)))) (q (q (ReplayFast.packedGroup 6 0xa82712c05d1ff938860258de581d6006a66ed14915ad10f63ff802795ba2acc40e8ae10e46009a0f7c60119c106a63ad842116662d4466e81a91316479403a8683168506a6404843d166633745628395084212bc5a88efb136622047dd87230e3a2dcc4d688f1134e170c5208a8113f60d2451b8b5d03523d3c57b830d1fe63a2447381ef0da237926f3c767179d37962108765262933763208dc716a52d9e8ff8a539ef633748ab877d13761d6c6888d0d16422d9c5298ac482c305840c9402795a62b745678883004d03ee31380fa9a6f006c95c92010f2e488c9584d258eee480a622c409082e0ffc00d449b908220fc24d89308a2731140f3822f001d0026004851299ab082469e443f83721374270843f0605333e77d8b50993b2a8c0628b2c98df1e5c56949dd93ba34c24c1c9831ec900b6235802c98b7191c6f3491b884a374454789c102ae246a5fdc80b096908a618b82288917122c246800e83630c7c0d84b09926221120c9cb0903260052584d1990326051a568c85319a91e0e64e87831dd12a6e808837494670e1c1868e2c929f0c341c384291bca1c72113c467044d213e344846b104d1ad62108efa834b2154607401b97f62ba45818f4f1536006c58488551a6d006e00d81a5162a38dc4278c0e834b2fec5748f4f15362c0c40e81a51a6d0a2639787d11a4a303a0d2c94f16262fec5748f4f1536006c3978b030d6a1f4465f8107034a0dfc568828924522c0406289ad04ee359c47887bd0bbe333c5d8417d946605f437a4bfb97f61cbc00d4bfb97f6006c3e88c5b24c22b4262dc01b0fa2316c5898f471c6d316e00d827900361b6c404894f061a0ccc35a8b0105120e0473486be94671b8c5194b9988ca068c25d4b09981e006a583c857181d1ad65818e350d69072e09b81ca8d6b006c35a854924491ad600d87291612006c35a844516011ad600d87d11e8e2c4c58285c718b61ad2532c68b18dd1ad63208b07009e2c542578ad100361f444ef8a65144a2ba41ea8d6b070200440ea82a70d6a461c2ed820911d207b454d86cd0e2a1db44128ec1156e0f3c5cc4c618e4623f641b87bb1a31006e5fd87350036398471b401b8e6a030c583801b1c6e4abc58a86831609006e58191211e9e2ba45808b0f11fa2adc1c48b0b04261c8c39a85c7255e2c543b98cc9003615c25fdcbfb15351ece3b987230f652fee58185f7160923f671b80c3160e2c2c47e8b1310aa375247ecb0f0b8e2c041e789df14ca28945fd8b150ee6437497884cf15d20b7c4dd8b0515a234442e482c48e071eec38183608f670e541868467042620dc2cb88fd0f663182706c1c1076613826fdce211096207422488f315a1171e4a785c7161b37ec586494f962612b40278a088b8f171c58a884b009e38346c286630dba204c4a782b305721e343ab87110ab9383670685c79c2a196c2e38e21a4622c426f6c7d71bd9253e0278a091626204c0278c3b0566253c3a987c11889383662e8b149c1308ac3ec813706f9381e1008d849bff1e146ff4d8f88d6363a701c77b1bff11a4412410d8e5a04347e34dfb809e471a6fcc31301820cf26f6c84b13d2407449888429bc7234c10e49dd93ba32926f0c8531bed376e1028509248135be4248dfe834f0e840d345919d9616420eac38103a90a1e40e8286993f12bc64f40af809e02ba376c30d0dd91fde40e87f692031eec4804ca3903a328a681c04f2411329e3908d6e853b0e5414e4bad832e2eb2643c801190d22ee39288ba97630e5c65349f5981e2e120e6c31f03990cae19389f486531e1c6814137976202ce19480b280ef04dc03b413d827a01da066c0cd00ed033e06780768287050c03b40ab815601da05bc0b700ed02b6056807681670cac03b4097816601da014c09700ed005e00b8028828f005c0a34015802a051a07bc01501ed35f66be8abe9baf145458d4dcf83f21ce41344dc197421f7c3928ac6849b020403e81bb049936f64298d6da03a35b25d1c041174519865ac8aff16762ca4320830d070219826ddc03b1e9936b61978cae9a27208c8ec91de99c300ec5554cbb957e36ec5a746278c4e2e0a15fc2bf159d26064ff8a45150a2dec5be803b15c22aac57c909d1646260459a4beb96821c8c55e44ef90a21f3c78f883f10861e3427740f997d603e24f4d01d094227a264fc6d91689285e50b8a9d15720e3c57546d995de2d245a08b05157a1b6458c44d38d062bbc2338b1882bf057c0d984d289c70c8436e829703fa17fc8da819483e3138c0f884dc94f700ec9604a3b96da28ec6898dbc907720ec5b24a338fb23d0479c80768c6b36fc31a8c0e92f7013c4bd8a23981e09e4430497b809e45b2490c2db0c0d04e609c80768b07160c38544ad895a288c589432f865a0cba426c1c10d85181e007878919750b66338857285af1f5c1ba82d71ad9054e352867302a6459a0f8c2d921e1054e0278b5281ab181c4dd403b80761cd473091ac8077054c01d90dd15f100ee0a9873b008237541e78b2300760d640f88b5325e203543e78ae1166a2d145be929f109907c601d80c282a72c8c7a78af91466118c232897b02a6013c5a987f90f9e2b1c1c4892107b600ec5b48a85148a27fc39a8071255e2b845af8421061a18ec670892b0d7e26b44d381f103de23c448e8b350b863a0406088e90da2) (q (ReplayFast.packedGroup 6 0x1a442cf841321121fa431ac7c10fc61d44529457b81f618dc33887f30fd21f043e287e310621fd44dc89a92452203452984091f1637cc00742078fe60d242bd85370086014c870811700761b2c33186590aea42246078d3701f6081c3f18c8a840f01745298343040e32a22bdc05b0fe615ec8a086c10c7a045c207ce0b05fb303c6e94279810201f43514249965627ac59e8a7114622af43208248848f103c123865f081e091c17e873504f23984061863516990bf61b3803b081e091c0ce8f4f06e219dc33f85490eb60bf233fc37116cd19de97887d10186371a32fcb57018603ac3e8854925e2480217ecaf716423adc56f82fd1589103e6d7803a848f0d9c2e182470d4a19dc2078a230c6a27945ba8b6d061a396231ac03b0b2b1d6c3a2424786ce00ec2ca875b0c6a0d9c2ca85c3033a3d3c39a837113ca2d8c5038a4d151a2b94730830d164e189c1c08d570b2e26ec4dc89c1041223c46888ed911d224cc45c88811df23a043f086cd0dae091c3e884a516924bc415e8e9b01ce1e5c4348bd51c3918d61b3859500763d3c39a80710a920b7c3ad8b631cc20d6a2cac03b033a3d3c39a837116ba2dd4730864116423adc547842115be01c42a482df14a5103e33b91530e8a00ec7a780710a920b7c65189bb1a1a1d6c1238acb0e464832179c7dd018603ac2a4863512f5082e05a859510ae082c7118f4f016a165442b820b06ce20240ce83710b4618e433b85c3047e186c4dd89b9138223c468689331102184c308865f11722e44627853f0a8a1b3c39182f3062229844ed82f9072a1d7c207897c8cbf27dc53e8a3d15ea497c58f830d0706165c17c820f19b63be474085428b4718e41b386770b8606741b88d4b06fe208c4dd89b9138224cc30986110be62bbc6888a1f110223c418688e90e922254199830d251e29c458c82f9081e3a2466d8542841703fc1b3819d06e227cc51c8b1d1e9e0be41ca8af3061a119c2cb8d57041626ec4e08e11167e23c476c888109ae3a0425d925501ce2f022cac23f016a0dc42ca8b4d0b863d3c6078da916b5165639a8367047e02d41b88e330b2a08fc5788cc5181e0c341c183cd0aee32ea2cace3306ce06741b88677181e208c4dd8d0d0be60dae5f5836a86cf2cec47191e517061cd41b381a5101e07247a38ae70fa601e448943679a1e2d2a0d5c3c115cd06760d1867f033a0d245bb875b033a0d240d18b83034a06aa0cec1ab0fa2068c39a819d16960d9c8ee8b4886cf06743588b42833b067433f9181033a19fc3ad85f3166506760d581a30e6a1db42d183670b2a06745b18c95254916560d185a306ce06ac2ca8c952485168e02780b517050d9e71e81ab0fa2068c39a876d0db6395483285190a2e0d9c59d81c90b460ccc8f386f3140a0cbc28487cd016e08d485b89928b471f4467e807115cd0d9e3e889b507c235ba0cec7d1136a35bc424849f033a1fac00783670b461c5a1ddc3cd0fdd06ae0d1867f1c9e06ac6ae8e48835726340d5867f0ede1cd40d18e4f13621f3c3f78e41079e0eec67841ab86e21db40d1867f1c9e2a5472b83491436013c4b1865f1eda1dbc3e781ab15524bc40d4465f834619fc727876f0f9e1cd432f92611551197e0d1867f1c9e1dbc32f49b18cfe1dbc55481a30cfe393c32fc3490cbe286a4c6d0950cfd258e50d8a4f0c761dbc5a747a992561d6c52741ab95be2c844958397136226cc4b1888103551ac63ad867e83571db421081ab222a12f422c87a9108e19c4358467f83462df41a48dba8347068c53d427d93523bea0d1d1570fa2207439a8b0703461fbc3f483cd10c2068c39a8e611d721dc45838b75150227ec52091570fa220743b686db0a9234f47eb8e2f04122bdc75b81d483471dc48ab81a304fa311c562427d8e6a068c083873522ae1f443b88e5d16ba068c6248eb9103a31441d084f7160e2dd454089fb14821de43bd837115ee3adc13e8d110cfe245c48a89a9184a01cc3b291fd1bce1a240708b511cb6379233fc73522ae1f443b88e5d16ba068c6248eb915ee1dec3bc8b0716ea20746288eb707420be45cc867f05ee335213ec3a105f2246467a8b99174d068e27b87711cba2d7440e8c51160e2dd43bc877b22ae1f44717898d0c822d44075801b20c6068c75c885b1b4e47b20d1c30f072e09f463e89170345263627b881d18a238bc0628771160e2dd48ab873506e226341cd8bcf1d724bac21089ad04ee359c3de86db1d22177a5e7c7711cba2d742229156931b13dc40e8c51018a1dc472e8b5d160e2dd48ab8ac5131a2f3c75c8d2d90b634b25e7c0c5150227ec52080111b922bda4c6c771158a2c1c5ba8a8113f629041e5898d00223ae20d1c7a30eca1d9c4b2867f03462f3a72ec81d18a2180427b4cd58eca2f3a583c7350ee2455c3e88f47103a1654583865f18a12c1e05a8e5d103a455c3e887351e8e165433b8b071d721dc43b683710fde0dfc1dd83c715ee38bc1868d170db63352583cb0722ad39765a9877116a1395e5918b210ede2c7a727c98b16dd39265b68b7b0ede2dd2723cf7916d9355620b8d549c8b034405c4c338e6630ca117c48f0766070470684dd056e0c0c634822e9c3b150c30a8611025e1a1c70e4a5f8ce619ec52f4e3b8196000c8144e378d021a1444d4e358ffe1de43438cfa9c4f17ec54e42a1863e) (ReplayFast.packedGroup 6 0x181a1adc04306ab1cd42cf420b9ace03142fb879b0bbd040e021804b0e6a01ec66e8797003603ac2cf80272112010c02583d10e6a01ec0d18cbf1a961f04105810306b619fc5a9420b86b62d9c59a410386b6285c2e1864114a62b1c555929f15f22da4412821313761bcc6b38d1109fe0d8c08185de8087009c025804322bd06ae26985768087010c02585f8820f2d443208b3280871cd4013810703561f4402183fc82131b743c9855e80871cd436e89c90e6a041c084804b0086057c0d587d1197e13e436e855f107241cc1aa820b0dba3eb2105c4f904150d5636e8c6c84171b7410a835482131cd4025804302be009c08381ab0fa21b7403d80eb125216fc7c984e31072142c28b8519005202b405b810882bf16ec2848536821342241ed84f9142e0ccc7c984351326100402f8235001e11640af814920ca05d496081730eda18dc72884ff22be2a3c084876514d2278c8564109904a27044408ccb137224cc4dd89471ace0bdc3b2820b05e6177c0108875115203242fb81091ac22af2179cddf1655082e1058b2b153e2bb407185f08417177c0108875116e22a409780c9010a17dc59e41ab8dba1cd437a86f3040a07f4105850900be141446d81ab1f2601dc69441ab8096009c36e87350dea1bcc10281fd0416010c0d5875304fb16942cd85348417030c7b1923a8357006c061908900f609cc772907f14d6285c51d83d5041610440d5877f166a2d4c13e88f884172ae45758b1f1dce399a0d5d089082206ac5618d7d0ee6325a0d5c2f91e5e41744ec404b804e1cd412386dd0096152406186f50de614242828967038608547ae80811ec5012e01382470dba1cd402587d1144606ac2dc81e5083214643c485a88357012c7a780270fa2091c36e803b0e6a06ac69e86f30dba01ec105801b240235ac1ea879718de488c559866f159d082e36e80eb140a3d8c76d82348357012c39a8f4f004e091c51181ab0a2e352c1bf87d10dba00ec3b6878b001e06dc17980eb041636b2179c07b00364804029cc6f2446014a105c5d7015a1bcc8268523023506ae3e886dd0e31012e01382470dba1cd4061857a804f009c8ac82f3004e384403d87350356167c1b8804b1e9e00ec67f89c111020dac299820b162e2bb455d8ad508ce0e0c17c8a00841700ec31c8abf16a2082c56c453380762d7456085a3165d0dae013804b0e6a06ac179859f06e23d3c708807b19fe270444089b9126626ec68888f10076068c1b5853316ba2b042d1c20b15b5167e36e857b995226943798d1b0ead0dae7a7803b05e6009c708804b035601ec1b88cff137626e44e088f11a22343449988810a6617cc56b8b3d157a2d0c2d1836a8a6703f458b8aed14da2ccc4f38a2d15762b545958b2d08ce0e0c1868f731d360be43088e89041e05542a1404b98ae06ac00d804b004f1cd442a8a43004d0bce0d58ea31c4106ae22583f722b103d636e8ca9042a1bcc7b185090a0a02047ae81c280f706ac5b28b3b00f603d4225864c81eb2b345be873506ce01ec4e8885716520be436e86f503da1bcc282850903562b9c69f8533003603d4693840b1906030c1ea8c95248901ee39a83670dba1bd40f686f30a0a14240d58acd170620ec03d8ae7134a0bcc558839b0b5a006c07581c285e70d9c39a86dd0de6141428482f3038501ee1b386dd0e6a1bcc28285090dea0c94102807b1e9e15244b392412571157e06185d317e914ce1c1839507362bfc5948ab10fa6257a27cc31f0d6e0c9203dcb4b035601ea1a5c0d1218d002642a800883571cd41a588f30356009a1a5c7350696215442d8b8306ce1b7437986f50a12030c59d81ed2112104c95c866115ce259c6fe434b981e0d2c5738b3b0fa201c46fe434b8696104e7a78f3e86971cbc3e88f471706216c59484211a960dfc5668b7d05f20d9c3718aff06960c341ea8e6919050d2e1b386e30e5e1f447a38b83181e216c075908905fb39a4330424990b6012a0e1c7530eae16842ae40fb8e6a009a029c46114221e5c4e08ab311023a32013c0fb0b761fa43e08879181e030c3f487d30f8a1f0460780fb0b7216ec3f98349004e0d9c95c87e31f26014c7c5879d09f21d447b18532804f0d243f487d3181e1fcc1bf802719c24a7c57c8ac716d22d4c5a280e31e4e084c40240278fd21f0407d85b9004e1db40d187511ec61bca013c34921121fa43e98c0f01f616ac0138b1b157e2d3c2bb82f90e462e92013cc0f01f616ac0138b2715962db45a482f90e4605aa013c34921121fa43e987c50f82303c07d85b90b761fcc124802703861b643798f9316ce3d8c7c58d2a83870f1c3e986830a4a070c6a28aec83870f1c3e987c50f861f043d2801b1f261bd437981fd040a0d2c282805f00ee070c4c98c59017109261a487e90fa61f143e08c0f0fe60dfc19982490d063d944dd8d111a1a0bf46eb8ab915d62c7c37a828718c22694204855e85fb26e44d4842105fa3bec7608aec84932bbc58c830d0491103e21082078c82081a17ecabd1afa081e341807482d7260c3d8411787fe125c24a800e81f71fcc1a48207022e1b243108535181e1fa417e87c10b3a16940b58751139600ec1b888790fa618d407d41178fe6103c0218053022e1b2c8708c0f0fe60d242098f471f02196c3f18e1500361e5c0134413869200ec3f980fb0af6))) (q (ReplayFast.packedGroup 6 0x19c0838b7906ce214c482880907b60f043ad8b731b7a2bec1c28aad05fe32843c6841285ff0dfc42983330382138426e82b708aa05c417f83e792621b1217fd01d05fe2bec1c18ac88783019c0838b790eb6041c1b3885300ce2dcc1f08b6b1ada0f021f0c8530faa1e1c21a43c198fa30040278067020e2d545a385c90ff60c3c4a581d315f62de45018a4906b624cc482841718f20f04155876511be29dc1f28a630c250f060338107070f013c5ee410786ce214c027835b1266241463e89a90ff6105c18783870782304c60083e11262041c66185d109c61f042488b5315f22da45a28c790b92252c0e983e70f1a104c42243e796a6172452281ed0ff6003c0dc8ec305561be446f8f630eae09cc1f183e7228a29dc340853b0c21138e4298435105e1e34007449198fa0c3c60987fb13521d9c1ad8417101a15bc76a805112b60d9c352804f0922195c269c5f5167912463fd89a90ece105c406856f06b631f41878c131daa224c472887511520cec03389051df638ec07f9226820f105c3fd89a9070e013c08343e1882e1fec4d48387009e0f84083c10710190f8604084170ff626a41b383870782214c3c78f1f0f82013c48287fb082e0c3c1f08f6317350f06429833306fe0e741cf80f1101a0f04498849105fe13840e08aa9203a49b21e0c63710a6330c3a3926c870f0d9c429880906660f6c3ad83c106fe0e741c3839f158e2be4555848f038238345df84dd227e0c0486984551262003c58481710b361b1a1e0c75b13fe29140278b5318fa30041ad89a90ff6105c4068647133a15bc1ad89050ff6105c18783c107fa252a1e0c7fb0dae1d8c1e0444f9492280c5d44435908220fc2488930882711642488ca5126209cc7c6883e8783241474b874307810ff630785cf03a249621b3c41706cd0f863aa875104e61f0468e83e2878329dc1f3436b8556440c01742a583ca0f82033c06713521fec20b81ad21ba01ec40683491012013c1764067835a31f44d487fb082e202415280670fde0dfc4068c0103da1bd436d86dd0186041c176875b06922df2033c1ad0e52019c404873700f60d244d483c086cf013c4d487fb10120bb440642a5835a31f44d487fb082e20243e087cf00f62bfc39b82a5101a1bd40f68ff31652216c41d41cb80d204c20d6cc7d1352105c1878333035a030c3e8836706d6072c77786db0e9a07b419f8cd317a5072e1b581ad103a2cbc4d487fb082e203431b8de90c9e279c061835b18fa0c3c19983db0e521b6c37a81ed15060cfc59a920b0ece28bc916887503f222a40e5802901960e14576436b86ce06b422280c286cf06b41b380c30fa21bf463e84171d3a1b6c37a81ed18e62a0a0d6c367135220240d68dd71a6106b64d483fd035a31f41b5837f180207b4699436b9a5a06b61b3835b18fa26a420b830f06d62cb45a78b1b07fa216c2098aa31aaa06b45789019157d104e42d89ef165a1fec6068af101fa36645a943fd90120f061768d3086d70d9c4d487fb082e0ccc1ed836b162e2074404880d245a2734176436b9352105c77d4367935228344828461233e05442b78ca5061e3cb41ad8c7d0ff6105c1b380210136224c447888b1196239445388b106d62a0c1cb80cb20b2176c0988069114a252a1b5c1d103e628340a8846106660f6c11f923f0eb6398c043891500d21dec61281310c1a20a21b3c33b067e0e5401181d11e410d6e53689a91a6231f43208a750e02296c54480c30fa20d6c0628a5525e21e5a1adc0c3082e0c3c19d837f1a950d2e323871c85eb017402c866c85332f342b3856d1c26177a0fdc76514de299a047c04f03f6104c04741fb809e2bfc1a58b6f00ce07ec5c1865b17c60bd45e2835b0532030c10282010f921b7c5c08ae7159a0c3492691e708b2050c39f4067809e019c1b5807a83f7013c0fd86dd06ce023e027808e83f70d2c0fd80c3009e0ff20fdc04f16fa18dc03d8e53230a1d6c5bb874d126a07b410282b91a0607ea1a5c04f23d61b6c027807b07820d2a207cf55001d0ff672983c1a30a08043a6436b8e6e019a1adc2f50df5023e0478b808697013c73b42f5809e196c5b28b3b05ea1b6c00e8eaa85eb16bc14cc04f16760bd403d91e8851305045e842498e56019a105c7d925420a641bb41fb959a01ec58a8ae722da0e742d641ef89163c4a0d9c4671e4d06a641181ab1049068e2fb8ce08207422407584ac80971cd4013804300a6091c02583c122b1012e021804b004e014c12380430206457c22281a28207009c029824722be009c021810310b6014c12381a384ae28dc3ad81ef16bd040e0138053048e010c39a8c1722be415453d810315da2a640bec5f715dd040e07e8371061a36546cb85f7157a2d046688b4280a7010c02981030097030c075804b0035040e021835500a71b7439a907b0dea1bcc10285090a0a0c8c782834b00bd012e1248c0e8087012c0218863004e1cd403d81030346014c075915f20aa05f40d48b3516a6103c59141a9a36e36cc0d489a7184a17dc7b28aa2835310843ad8cce82fb03f45a28b2b16322cf4550842103523bec5a089ad0db623c410586f71761014e03d81a300364804029923e8207040c3e980430096009c39a86dd06b6030c075817d089e1d347288f6f0ba626940fd82150a121d4c02f862b0c3e1e2c0b982890366) (q (ReplayFast.packedGroup 6 0x3e6c16a84d881ab16ec32c86c2806b0a340778d8c806328b40188c1d149100ce429822e806305644a18a31006200d40198a51009e28d42e482fd0be100ce06a8a3d1a960dfc0d48a3902b2250c5dd872f146200cc01880350cf617c42fd87bd142a0d847eb8a20835328c41a48a5101aa28f4397815912862eec0198031006a28b42e085f10bee1a0c50a8a350a9239840758a1d145228947ed8a211b921e5a0acc0d5147a1cbc3e881591452312c0ac8a29146228e406a8a3d0e5e1f441dd81a882b3269c51880d5147a00cc018803502b228840e58a390bf628542a48a1d061a0e041b088ff1a22247c4dd8c0f0532294433d8ccd0f6a17c214cc04f109228d4526863b1dd9072e0ac8a2101aa28f439787d10d4a0d247a38a51149a072c50e825198ee012a0e5c04508ce1fd451888ed122a269c01889c309ae28341868381084209443418157055215bc19d85dd12b1056606a8a3d02b20d246e4804a82b328b451885f3147103565188031006a0a6451a85c901aa072c52882df05fa0d243e785f1147225144d48159109221445268a4514521fe431d87231256286463b8a1c82b30b7c0e58a510f9e05643f441cb806a0a6451a85c900621a0c2f8894713760d6c0e540d5853228d42e48033006200d41648a4901aa293417e85f1128a252449989730e121c2c36686cf0eda290419f8a5106b71dcc522433f8ff20d2451c87510c76443217ec6830ce601ec1a48a3881ab0b245248299146a17240ac8031006a291406a833f14820bf469140d5948a0a6451a85c9006200d442a884914a2384406a8cd8867f05644e842fd92ea247c3f485f10f9e1a0c528429985320b7e52482c9983a28b214cc6fd018506a62fd8a1482b3233c39a8a488267011434386890fbe26644d48efb055a19042e18933127e1fe444d8ba7124604cc0268159029e177c30a84e50a0104ce02288b30b8624cc49f8298811b17cc596408b965618e459f40898b8e28244038b5680cb34d456d4063852e0a3c09e81330aa2017a030c07d00fe045c0ca4049835203ac267404799ca0d248ac404594da0d9c17e8a8d00c2018c0238065008a01240448e9914e22edc544833f14b229541e78a6d018629d4320808d15221a0c1648a79150a1dcc04580750e3e36c416f8e61070d02365368bb706b62a22045ca7100c2018c0238065008a01240448e990116023436a42fd94da29c41c582fd176e2a2419f885512f10e2e1b38a6c84a30e043764089867e29645db8a891b7e094419f8a59176e2a24045808906fe0f141e783cb0772297452a8a6914c2119c18684bb123234443ca8a7084a30cfc52c8bb715122a441a48a7907162a344248c2304a10e2e2518a6915222edc544834914f21c043fc863b09c62edc544833f14b20dfc1e28a5d1dba0e2a271cbb715120cfc6df8a5889472a445db8a89067e3ddc52c449190962644728407780ee017a151c1c107621ce46db804104b60a8c079815f00be05b40b784a3001e16e4705884c821b04dc08644738e723222209c32721610ff63eb831f1ff10f5e40e804a87830d24025438b8842492a1c3ca69084229721b3c5f714e10d6e1a482fd14e10cfe11f8a7114da0cfc2fa8a88867f29b4538804b06920bf62f98a7884a3094452a4115995203d45098114859329c42f98a6c83a3215440941cb946a3d9451841c980f647aa0a8ce6d017104c636e8c2081470c7c7d1407b80f639dc4e6873b03922e0c05183d7020604c43e087d305f904c603d838b197d028e03d894d15cd021e04380a316fa041e4d487fb082e20342b781070046028c1ad830f000204c402b836b2316252a098c0a31669041e051841718fa2a0c0338b79073e2aac66b8b23061e0cfc4d487fb010e202440683db06663e0c05d837f2172070412d40a393520d6c03381511406021c59b836d11ba22c43fd80571702041c20b880d120a31f4187800101460cfc2ed80c10262252c1b383e482a3041c4d480870ff61d9c20b875b101a24141c383c116760004051815124b20b240e88ed111c1028e01189a90ff6105c406856f0ece1d6c1ad8905061e21d4449836b116e232c472894b03e60b2405181ca87830e1c01189a90ff6105c406856f0ece1d6c1ad890518fa0c3c02b836d112622c446e88cb059204c419d839d03e6000c0e5c1d1253504c64d487fb00ae105c4068905061e176c060894b026206040e5438793521fec20b80871012203431b856f0ece1d6c1ad890518fa0c3c1998a83067e0dfc1ce839f0042056c07888751126223c45b88a911ca38ec2ed80c11296072c22c836714a247fc5ac91d7145e02cc6bd8f2516dd0d9e2398475114a32aa0e5cca5233e072c452410793521fec20b8067010e20342b787670eb60d6c4828c7d061e182c77d864717ba2cec4f38a2d10ea224c44788a911ca00040838a83067e0e7c71d410793521fec20b880d0c8e15bc1ad8905061e0ff41b3408786b6241463e89a90ff6105c404830f009e041c406856f070e0f046098c0106763b541558875112622dc45488e51bae11543ad82c90136021c0988efb1112104c595408780d2117c0438ca488ab2d4c77d8b3485931fec20b830f07ca49641648086882717f41c343c18ff6105c40688090732375a1c3c9a90ff6105c033838710190d9e1b5894a85ff214c78f84e2820f) (ReplayFast.packedGroup 6 0x13b425688b683871cd473a41a390ae0a7c00487c10cd2016c02e8d2e801300243e781a2835725b45dd88fc834727340254009853e03f407a87cf00f61f0431a800913ce2c5c23381a31672036c31e8ad483471f3c03d829f00122cb43ff80f5162e0bcc31a885507ee2cd456a87b309ae2aec6ea88f6801318d414f80f50f9e01ec3e9800916362cf42bb81a310aa2d4c0d58ad90f662afc6ea8aa30f0210240e841ab87ee068e3e7807b053e1f4c2bb8b1b13de18d407e80f50f822d5c06d863d15b1036e1c082a71a220b12004c29f01ea1f3c03d87d30fa21f143e0800908b2119c0d583d51632099c3138dd702922b4c2fb8a9d050e1cd402582470812311402083cf1f16478c18240098f9e01ec3ff8635053e03f407a87d101b62c6434181a310aa0fdc7738ad3105a0c344dc88b90a4a2c846ea800883471f3c03d80db16321a0c4f187ff0c6a0a7c07e80f50fa61f443e08b271bae0524569830d13023b9c14390470e6a012c21484270eca1b4c36886f30dea0bd41f3850503f200a20a4c7cf0f8218f206dc7cf0f8218f40d186350e6a1f3c03d87ff01ea1f4c3e887c50f8226040258773104a26e44d480db061a35ac56b8ae51df641542fb84090dea2a5c7c581f9079e010411e830481b71f3c03d87d313021dcc3ff8825138222044dc89bb1a2223c40258735053e03f43e887c111d222e463c86d3098a1bcc37a85090a0a08040fc80290386017c8f180830292036c1f5836905ee4a3c3b2864d87ce0bd2262cb7516863abc56f41a38f9e01ec3ff8635053e03f407a87d310aa0fdc0d18773104a1cd40258267198a26ec4dc89d11baa35ac1bf8d11117213120d1c1a3168918d63e7807b0fa61f445988b1f24be18d4553864d10aa3754021464d8f9e01ec3e88b41053e2d3c59887c116da3abc56e863d8dde012a31ac7d10bee2d02009c9e7153e004c56a462b87720bd2310c267003510f621e8ad8889f26ec3dd8970871f038c1c78362808b0114227436b808a0daa113c0450ed107ee02281fa806300c402282268c3f00c40228e368c1f00c40228e7c8bf300c40228d248a87011401885428ba300c40228cb483ab00c402281d4881b011420645cf808a33d22b4c031008a15a2008c031008a00420d3c031008a069a009c0450062004a0bbc031008a05da1b6c04506d916fe02288988b5f00c4022931485f7011417d45a5808a3662296c045006214b2162c031008a0b122d1c031008a48da005c0450015164601880451ae90996018804504c915ee018804514ed0a9e0228031054d15b6018804517ad024602280310121157e01885ce8a9301146c942cb80620b2a2a0c031120114ee01880451de114de02288a28a6b01142a0453380623a92291c04500621642280c04500623932272c04512b1138e0188045138d13760188872800f00c400344ad806221c2251c03110d5110e02280311c950fa6018886e87cf00c443443c5806201145d343bb8062011444d43b9808a00c444b438b8062011443b438780620114448406f806201140374367808a21d21adc045112501460228050867f011444742fd808a2f3217ac04511150b7e0228e9285ab00c443342c980620114659429f8fa2030a14ccb1d14be2c6207ac7d101861f4c1648af315de1f3c03d8af10d06341c14f829915fa3bfc1fb87351ad603d472c8af685931f4c7f78aee853f1f4c14c8afd15de099c7f78af285331f3c03d87d315de3bfc3e887c101862bb457886410d062be402587730dde01d456785f308422bcc4e68aea8527065c6af4289a4f22c4213cc7330dc62482047c72516d102261928278806b023c6038035011e1f740448b8484f3033c1a8415985aa2ed2099cb2d0ce62cba044c04f01de0efc0e0885301aa072c09980891332102478289a90b76378431b880d1c5104ce0278d4903e2137417a908107cd03562168d8a811f2e2489c803501de0704047844302b201742b185bb051221343388279060642241df8333095e072c4cb80d5184a0f6c2168e2909b204cc22c882717dd0a365a98641166904ce0e58997184a266449981328513110c0ac8563011e44e401a80ef066612bc3ee8637039626644cb80d5126630941ed8e39026704cc0d4c22f0bea06a2117cef5157904ce84491a7008a03f438e813313ce0bcc59690ad029e184a099c04500621c742fa89eb167a2d148568fcb029e04cc0424159811e00d407783bf0396134406ac997184a2ffc75d85f509d23c9c596408f838208bc06a8f05195a1a9489c803501de072c4cb8c2517760564144800f0b721b0c14984ad051a023c6c88a8b1c590a4e0e0822f01aa0efc26842899e0a05d4146832105110a360e58997133212b4918804500622eec61289050c160efc18a81c91cb62ff42388ff7051a16c20acc1c1045e03547828cad227200d41df81c101aa3c140ac86a501de12b48d3804500620efc7828159057a072c4cb8bbb184a2664482860b24620c5472d8ff708e216c4716828d81ba31d473e811d112201bc54380d3116e2394473805f03b20a7c781824987c60fa40a78da2845f08bc4ca8e28845f0efc3488695001e07043389139006a03bc3ee81c90fea072c4cb8c25147e208c3b6822f1e0a10b414982491bb108be0ac92308397072c7958abc839717d43ef81a995761c9c59a4159890a))))) (q (q (q (ReplayFast.packedGroup 6 0x202459f869f05421db43c38beb001a01942108395125626bc4d9898711021ec435684bc801b00342bb8e1102a604cc30682a10f0e2fac39e8e1f0eda0c1459f86750cf2202434f8d0d11b20a6425582f90ff20ccc1f2842302c212c40ff82131b96118c12781f5118e0f121f2c2f9001220f44d580711541003630685771c220a843c7878d001e00340a981330f0e2fac39e8e1f106a1db4404869f167e343468884ab060a1fe414c8009053a275403281ff131e0584550883d1d0d0a8615085771c22054c14c813309560c143fc88090d3e19c4004884708b22cfc17c883d0d5612e2150c5771c22054c14c813309560c143fc88090d3e18343388009108e116414e80650812104400d83212126127400786dd0ea215344b3915882a7054c5af41338aee0c1439b82a10ce62d7c0998065040618f2099c577060a0a8414c83e5135a1ad409943e58532108431a8543054215dc18285c90e6e1fe447890dd03fe0c3469088e903da1b3c65483e48c9f058c0c942a18aee1cdc18287f90532202434f864f05421b7461b8065125626b44788ff321ba07fa150c2a11689193e5a2873703da18f665482a18eb60f920b0c40908220a8400d8499191e058462f46358aee011c708460d87ca1d6c6dd458f8182031c3264577801a202402788608a872d6c1678b4089572b041678abc87f313746f143e596ba0b3c5a1400d801a150a167c67b0ce601ec0278304801b00341fc8e10801b0a6400682cf009e0c14339867102a61d6c5a18bab0e6e202464f84ab217d0b3e02783050ce600243388843107e1274167878d217e054a006c00d07ca03ac70843e596be00243388843107e1274167878d2301003633883e51c221ca400643e58532006c2088593167e19c402783050b921ca45ad858f0aee2b6c8528dbb0f5e239c3df860d134e242c1f287a909562f822c7cb5b053219c43678b5d09561cdc5af8c2b03fd15de5af86fd0532104400486710eb62d7425581ff134631dc56043b1876204dc115910e856b1a0c67d426f876e39b41bc426d84da0ad4137456797d22c22149c851069200245d98cc705262a522a1c0090fd114963bc83c48a070f3c0048db0895b3094666430580120c1458d90750959131623b89fc895b12b41828b1b10a2012a182cb3d098a01ec1a48304898b2074262804a89fb269482144c5898a2d5c00489ef25e2253456c90dd15e2327400844eb895e010a262c81d095e010c2568855167a2d3400485fb25e22a8a255c96b095512b60048c8a89574074004883f07d638fa254c32119f106ee040807d0375121e1dd88d1043500f6223803c88972a8c3398aa487d70fac3c6829e884f00246b143eb9ebe12a21e9c35b1e6d0e465ce8b9083cf00241a48d6910920b3c80b81e686d312644568c8e82a7054c5a24353a4a62b5a071caa5167e2bcc071842a859f00240dd800f246638fa162c6e5144d0ac61a99066853f127c4a9427d824e150a13ac6dd042a1be212ec3b91d1d091e3b68d9f047b067478e41a38dbe1b8406741498fb23152089c11d023609741e940f58f1e1e3467540c996c22d1c7698673009e2d52046ce171592044c57d405383fa13aa014c7bb132e2eec1c885690a820b3c1dd40098012068c71e87cf053e002470881a3211200a403d80f5011a2c7466489b9126626a44dd8d1100a62d342e487d116b627cc0a487d30f8a1f0c3e082ed0cce0b14932880d0c26184456d8409024a14e41e38d510802264c2029281069e12ac15881df019e4c1402f8503206213f2046c053005202342f98b16811b03d43e7807b00a63f944dc89a90012068c14f90891c220bb481f880d1256108c212808d00121f3c0d18029053e42244dc89a905da2034204801b01fa24cc4dd8d67029203fc70887d30f8a184c30881250ace10044c984ab02ea08f409788b5116e229c1b380c9004a320211ec009053e068c17680fd1372014c3e7908901ea1f4418c80e7129617cc11e8b30829300248ac405380121f3c0d18029053e422470880f500f61a7c58c8b49199226e44d4892b02922b5a014c7cf053e068c84480091c221f443e08029167a1a7c5a4827501fe091c4998ce101fa1d6c3088b430a72014c3a8923b0e6a010413e427580522a840048b3f0c022caa123c7cf00f60a7c014800903461f445a090891c2226e44e78822805300240d1802904e908f62e487cf053e0024708807b047a25144dc86ff0be108f62e487cf053e068c84480091c2203d403d87c5135224cc4068613081204944f68401137611646888947047900a600487d11c56091c3e7807b053e29ec00481a305da0da42e480f5061a422470887c50f8239643b98cd900ea26ec4dc87670eca102420b842911d224cc63c801b0da6184c308812500961cd43798401080a264c0e286f50a0a121c0ef85f30052003c4f9857f125d0da614f8009060b02345a64247848e1f3c004915901de012a123c0091cf5068e14f87cf00f6068c3ff8b3d001202342c741a38f9e0a7c00480f50fa61f440d1824705ef456406cc07b1c221fdc4dd8d1104ce0a1c06e80d900850a1e21585f3162e119c4a0426780f62cfc5a08b2b16322d1456b860108ce1f843d98aa101ba2af406cc3cf01b1091e03c844b00360a7c3e987cf0012384403d87d101ea1f0429286ef0f4908f677185f083a3) (q (ReplayFast.packedGroup 6 0x1d7417a42cd859a17422a1c4771f8914fe374875080c7018c3a8419782c60052084c197021114861478d84860b0c1459645138fae27a442144c38c9e101a0eac42103aa0c34261407787660c9c1054063852a0a3c031800f0a9a155c03b44f38fae144a223c5bb088d121624285d4886f1d9431544358faa214c21b882f09e610d2128c7d510a6094421b882f09e71e4400744d38b7637da1b6ca7307720db2182c30509a62d521d7c203075e3192277c0e70a6d130623283c4896324c4432449387861ce45ef41fb842607ea196c6d307d10a962b48775005107ae19681ea8227044c258418f968e1484595411382261f54978872b0db6400402782a5106a06640c78041170a1cac36d8c0302be046c0b788790cd9044e36d872b0faa4324389890d2176089428b8199031e124c26080ad188e12c4978811289831cac61c87d5121a42ec249818f03321cac36d8713219212c43ea92f10a2e089436d87cd0156044a258d1590692489a256c1f90e5a4122255c19b18c51206862893083cf13040f343cb80120f2c617444b801232fa221caed007603ec8a68af2887b0c7c6a943a7900623a422140bf817e0e9a1aecabf009e2b3210cc21908c60d72085c9a11102265c5dd8465021612da211c7a30bf205ee25a817b0979100e768833e87cb0e8c4e282f9134222041f28bfa87ef10948ae43e58746271417c89a111020f940bd880b09790f961f284d316590f961d189c51342220432083e501fe36d21f2cddd13ce2cb4322864705f21d9c17e880b117e0f460d784bc879b07041d6842d09060aba1d7c1a322610e361c68467075e1a9c66443af9382220435742d1818603ea12ccb31007635745b642518f8a10d211dd0b71032381c65442398a7e18fc308417d80762c5a061c03b018605f459841f588ce07520bec03b162e0f0401d834900f605f486e8aec82fb00ec4f3846701fa036a081c84f02ba0ee204cc09906bd019e0db80f3024100ee404803b0692040c03d8009197e012c12390dd25e204cc0be8305018603ac00d81f5009226ec4dc8d1100ce2b4c56b8a9719d22b3a0fac6db00121db486482590e9905f6404803b0692091c00481330096437403d92f1020605f486d8ad682fb05f45508a9d1532119c757417d8c8203140fa881502f907d62fb8b18826700241284071847208ec1728df4804b009401085de807704cc0fa8ad705a22bbc186803b168245641d7804f060a1fe42e180710c9600241e68b19125626b447486cf25e20d545a143cd8012334a0fac5f300e100ee8ac8071075e1cbc01d82d103ea1652168c0710c0217cc4f84181984a2474413882305a2184430981810b1617421d7c04b21ba0eba0a6c09b029a04ba1d7c04b00124bc4404810300f601c4325824710c21fc41a98edf1256180480489a7095a2a82038c00900e2012c978915a80e301c456d85930012013c81983af08064bc458e8bd3102a437457943af80e22d7c8c08355809e0d52038c00900e2456a0fac009008e07d20d2ca9510a200241da896b0826324c2d3901e81f7054c42a8009034a3d1c3f6873b01f6306c1e68d15069201ec061843d069201ec3cb862081f7054c1d78f1700123d1c39d885501f50ebe4ca885500121fb47a3873b07ee0f4209ec13d08010e3e42782d107890a8615081ae841f1dec107859685430e1c4614051807e014449d424f801241d20a9c1530012012c978915e848f002483a804a83ff0c1c78c41f58dc61e1c38a875303bb0b7466f41a783ba08da0a9c3491c79052e8cd81ca821301f424e86ba80cb1b7c27986f2803b1834006c671001a13bc70880eb00360074371807b00121f740848065020e26e439486f5009604342e281ff1eba091c2d841098ce200342778e111012052c1928108829703ac987400d8aee40cc2bb83050ff200344d6829912560194099c00900e24562006c5771c22054c09984ab060a1fe414c80090ce23444306800d0ce61a144f981f50a86052c2fc876d108e1164150829d00ca069c2088423084a058400d82fd03fe426c2b1838f12ce112a0d3c5771c22054c14c813309560c143fc860d0ce200240a5876d108e1164150829d00ca07d400686810d0a150c2fc867313e61d9c1d7804d07ca245c0d3824e87cb1fe462643af8ece0e563b282fc854315dc708860d03ea052c182800d0d0a054c2a185f90ce627cc32286470ece0bf211ac3a1035d052e2bb9033029507d636e87290f0e39546ec86a0829715dc30686dd1c22054c09984ab001219c40a581f50e3e1c8c2a18787226a2f2c69e8a2b2176128411a41f5829600342bb8299026612ac00481f50742093e038844a83eb052c2bb8305001a18347088d0d1a220a6409984ab02a60be43fc80090ce207d412784090822058400d81ff0642424c63085430f0e44d424e90ba849f20f425a41f5860a19cc4f986810d0a384425580090ce2116489a90f5108e150c3c781f5001e07fc51583ae829715dc182800d0ce627cc34086850c1a1cf46868d11053204cc2558e1102a60be43fc881d0ce201942108395053a24ac22c89a7136644d448188810a8612f4391850d0ece1d9410681f5029608442f1870a82970eec1dc838700de0fa417a891111ca0c4c0a59297090107d668c84630a820eea006c60d053204cc25585771c22054c17c83050ff2) (ReplayFast.packedGroup 6 0x10c00d840b009e0c144d68c1f0026054a061c1a1023902d603d8443001a006c22d80b50076022c00e800d00124bc462040b580f6110c01380430702003400d840b08b600ec0458d6b003a012416788d71376270468b88f11102082425a82eb22b21cdc006801b079e09a40f68a828093003400d87dd100e200405a4043811600ec013800925e20d4a01dc03b0092054a01dc043009e00ec18240498086013c0244013809e01ec009403b80762c5c03d8443001a006c22d88070116009c01d863b166a2b5414e8aba8093022c02440b5860a013c20f407b9e9e01ea050c04f0609022e07a807b803a4562013c01d004e03fc83e4013803a21240094027803a002455292f1004d01e648c89bb02aa12ec63a884f0541009e0138153003a00ec59740138386004a024c849003a00346b9401d81f600ec00e8049129a2b52024c01d01f600ec4f38b1700120b4402492f1153d012607d800d00360d2403d81ad122e23e42088461072e12dc0248dc9088501261cb8e5b0202004200ec0fb00762c5c1a484ea80270034004884903cd003603c800d01b2091a006c08b00f200742218013061a0284024800d00122c645908b1f02fa2c7455c815307062c8c627839112e611644de8d691fd201ea045c0790142022c0a983cb16322c7405a83cf1c4d02d600680b5060a02841e58b190b92012458f8b2100f20a6400e844300260c3400487ed1092396403d408b8142002483a817c80f3004c024800901f6030c42d8da701f600ec0248013003a110c186800d06e203ac07e8d948027028403c801302fa03ea03cc01301f600ec0c58ad480270284006808b16462c8456980790025022e004808b00f22b5c56d895f24a5022e045815281c7077c63d40d9809200344288489084d035e4248bec81431f74050841f01ae00ec6ae815281af01243ee80a1083e09641a4800d003a110c0048b33166a036403c8d6910922b5422c80d7061a0e041c88aba81b300340098b32814312bc024801d001a0dc4221881d08ce022c0a980fb016a01e48b489bb1a22099c14380d9034a3e9447b408b801a0422013cd5d004d012602480a100760742024c0a10076054c013801d088601ec00680a10076054c0ce807901f603ac18285c306e21ae40248e11137626e40828d1102fe038c31f86430c72022c5ae89f315b610ac0738229061a107476c864c814303ac0068371003a110c0508b170266054c07d807915aa07ac03d8c1509ae012c00481c683d704cc0e8c15301f621244fa4133801a095a050c00d16662cd462b80138eb6054a006c00d0142111400680fb00760d2403d801d0886002458b804302664bc40098b2a814302841e0800c81431b7400680fb0076071437785b0801b00340e8807a801b02840a9803b001a0714149835483a302840a9803b001a07141eb409b91d218540e984ed07d10036050815300762c5c4f380eb060a1fe4176801d08860f6c07e800d165607ac56a830d125610841c08815135a269c35f8d1111d2247474d81d30c26184404d81d1029907ae050815300762cbc59585fb153e03d61e3844a8143315c03c80eb060a007422180f5014218dc40c88110812212403d87ff02fe119c6648dbb138222040718883096a0be456086391575038e03d83050ffe110c0bf8cc9138222044dd8d1111e2119c0f58adb01c60fcc690838101b20f3c10481ed096a1cc481741eb860a022c221807b0ffe05fc66489bb1a220a1c0048639038f4bc447b417f962e18e458e410581d603f4182801d08860f6c00487dd206a02740e340a181d607ac0508849214639fc19440a1849a03d407580fd060a007422183db0fba01ec04e8c57206902763ff830d0702332426b84cb1a2e26ec4dc810503b223c449986130c2202840bf84ed07d222d40a6809d025d093603c8e3083d703ac62b8079003a07aa07ac0eb001219c470889b5109203d442141eb834a21240e141a58dfa0c1403d87ff05ee110a0c6c5a70b361b0a0c0c17108ad05860f184c31b9902be37581ea803b007405790dd09d502be00480eb06f2168405781530076437458b83b50826324c0b08e6d0dd2367400480eb06f21684057815300762c5c1da8c9302c239b419386e90f9a13ec680859e82c30024057815300762c5c1da8c930826120c07583790b42007403d82f301fa0c143fc90dd064e0d641ed8f510c3a0cac2038409046e354c04b815920d60634270885b05da06044d3880c803b03ac057815306920bb401d81a5162e05841bc849921ba00242d0824d003a08dc535835482c300ec18287f9125620340b08ad4803b02bc0a98349003a00ec07580fd034a0bb418287f921ba269c4d9891d1102184c0928c8f192a102437845b181862b521bcc0af02a6042601d8256815f0de440480fb01d60c9c0048a050b62212424c8109015d16c686e8026821338042d881091abd16c6424896a8b43175c79c459fa20a1d421bcc80901f601e486e80eb064e002450281c30b3e32bc36e87e70e5236741bc809709f613d440d4595861e04ac4748d42868300840118340815f002442480ae8b27006c588441f80f62e0208bcf8b0eae1d4c0ca85a1022d027620f833a8133027404c458b875a0c7c43681cd1ab507fe37086db0f82068c73683ad03fd15de18983e884933d6c12445118e0e1c2c36885108aaf))) (q (ReplayFast.packedGroup 6 0x8ce499894b010a0c6c2bd421f90960faa0c6c1d1031a07de224808a831b1f5c0e8818d03ee0fac42188411abe263c8ac41f7915e1f5c14f84a10f2242ea0c6c18d094220d424f87d7217500de4cc89a9006e190412b418d83a20fc41188233063e02845fb83f3126220cc07e818d072630fc04b81f713c2146c5f28599043e0a121f9c3f10fae211c3c8900b131e03ea1f8c31f0fae0dd41d680fa831b03f40c6869d187d0a1e3ea82870085004e396837f0026070a1f5c7d50902210a1f2c72b0db612421ecc513203a24c21ebc6410b8635021e7c6f30df21ce44d241d195ae074406c43cb8b72415a014c0e90051093e199839f049e021c55743c78b86258477d43898a0e04441c4815287870c3c91a43c18ad61ec21dac1bd068e1b0a1d8c7f50b4901ee36e807a85af0ea416b42af89060aba025cdf5009508e6401823883ff1b7c0ff43af8c1619b200ac60b0029051e30581468727182c33343918c16175a1c7c60b0ab90e0e3058560860b18cc18243818c5a0c121bcc62f0609050e0a18304827304e418243718aaa0c121b5c62306090da63148304827704ec182414182820c121afc62506090d562a7830486a71a5418243498d220c121a3c65d06090d1632d8304866b196418243238ab20c1217bc54b06090bce2ad830485db154c18242e78ba60c12170c809004e37a216ec809004e203216dc809004e24aa06dc46701b50b5e18f82d685a31ffc1c7420f88ee083a167c07d087d0abe1d982ae82071ffc08142c981d213ba163c2e707d50aae26a8110853b306409e42398b8608e214dc0210b1d09be059826e80c3302403042998ffe213a145c6e30c0d07fe19281fe82270a2c0894077891601da149c733076102561c080948523008c1b541b1875206c2146c7c906450a2e3998a5685131b8479e42878dc60b6a136c3c3075d09ae91c8092845f08bc07b4269a2720442017c2ab005d099e42584f284bf330407b42599e1604ca127d2190b250936629813c849736e407a4247a1b2047211bcb9301e907ae5cb80d881e303c40a941e78bea04f20f2c505049500ae020802a83c718c4182402b8e6608ac09b8c3304da00ac6bd41d18bea2b520e3c7210e0d063e4008826820f28fc08389b8801300240c741c380122e32046c0090119032600480c8837700241444045801201120d6c009194d06960048344833b00245e3419b801234ea0cbc00925e5064e00491cc831b0024838418b8012131a0c2c00907e106060048b8a82ff00248e0417d801245b20b2c0091c350586004885e82a70024564413f80122d8209ec009140504ce0048b24823b00245b9411180122bea084c00916f10416004885c820300245bf40fd8012219207bc009168d03d60048b3681b3002457140d780122ab205ac0090fb5024e0048b6a811700245c2404f80120e4c57d813f164900ee24c83270fae022c1be803b1b9a182464782dd01c6013c11b86db1fba1be427a80b6809f022c19384990fae03d41bb403b864e12643eb808b06fa00ec0f182dd07ea1aea01dc08b0126013c3eb832709320ddc1be870f0466035c01d404f81160c9c24c87d70126097c203840906ee0dfc1be801d009e2eb405a82370102428426680d881270c9c24c87d701160ddc04980f5876e03ea049c009064e126420384090fae022c1bb837f06fa007402780f701262eb485084cd01f9036607a80ea81270c9c24c87d701160ddc04986db01b21bd207bc499064e1f5c027807f010202d411b87910db6079416340d9868e13f2045c499064e013c04584c307fd022e00487d7064e013c24c808b01b20b8401d82dd01ee10046c184091fce007408083b7244d0406004837f009e03f68e080f5804e072c4cc89a9101a03d422a40fb8012489a07bc04f064e126404580d905c20b1c0dd808b009e0494193849901b20b747f3837f05c200ec1638671003a1f5c182881d004e214c8e9869301d6072c4cc89330c260a3407acd7d07ca375a06cc6bb053601640c9408b89320c9c02780d90522022a06cd14b0169022e02787d714560364498896f058e0a2c193804f093205847f380f501e60444045800e81eb0364498896f01060b1c0ef828b01ea2e3c07b40f580120c9c027849902c23f9c1ec87d721da0cd4396836904d6060429384aa81d700243d040d9864e126402781611fce03644b580090c0a0ecc43240d9864e013c24c81611fce1f5c0cd8d5f01ee0ecc02340d7899a011a05ac3ff032e101a045c18d0302059400a8c8e80f71f5c1938019093a49244c784f50df2080c6ce8fe7068e0da2031c32f0279012e0318752804f002401383050ff238e2024c1850591011e00488410962211a021c0091ea612c489a403b8fae3cc2013c009009e38e43fa81c8803b002471c401b8ffe185a009c22b0fb204dc36d8a9a801b0c5447a8d0a80130024264804b049e002601380091632036471340098076140c0098027001a006c03d87dd016a107c021840b0886116c01d8009154224f448b808701ae054a009c07b0886010c1c0800d0036004c6888027011600743ee80b5083e013c6dd830508b600ec11f8d6b0092002444685c906be039c02380d9154e1cec8ee81530c761d9c2d682d511d10366281803a808f1f7405a841f008e00ea009c7dd016a107c01d80470fba02d420f800d004e) (q (ReplayFast.packedGroup 6 0x70c0e08fa9035a02dc0808109103a009c06c8019014e1b740498f5f04961dcc4c488230b2626e41eb8238816f070c0d6808d033602dc1c9824a816f216405b8d77088e37da130c28f17b612141b5861884870a545de42258abe090c1f441f9898a208c1658824815f07e411280ae84bf000c0974145860210bc147814484731b740e08121090a050c2179302828707040d1823305da42f40a1805e846749bc1a1800f05ce0d4c1c04121864635641a18120845b01b434741e58ef61492093c6e30f12049a0edc1db0ea1029e0e080a683b70bb402f41ad87f6092a0cdc01924e20e1406c4143827632640b982e7019a0bcc18240a78082096c5c384ad014e145c0f2412786461d42090c1a305ce038e19180bb86920e0205bc8591f320c040ed406982423044362401984be04442fa824a802b1c8c390815280270ccc1ce80f0800f03d404580bb01d6040408e81090ebe03dc2e080690026005420f80930ede1b3c3ae8359027a265409980190336164c0038637068a1a0c11c4007932a04cc00388188033022c05d80eb02020474084875f01ee17040348013002a2654099841f0cd6024c3b786cf0eba0d6400c83451032001c2c990b701ca10ec3fe85090b7615f429c8355007a09cc1e7874b0f8e1b84130833d137a0b6201ec327080e05040a1800f051208b418482e8800f1ff4049876f0d9e03dc2e086a5027a28444dd89b9137a34340c989771c86261c18e831b01b221b428485bb035a15f45f8850d1a9a14e400384dd0e9624ec469827b007e3a0c10d4019811602ec0758101023a04243af80f70b8201a40098015132a04cc20f80930ede1b3c09e86831eca39644dd89b906163434499803d103200642c98e4304720c7418d80d90c8621b41f5850907ce06b42864019a16e326c28485bb0afa0e0c00c86df00ca1ce4712403d8ffa04f431b8663047202142c98125216e100200ac11d01261b3c09e80a10fae26542d98c5d04ce37ec224884b053e200c09986370f32036442182bd08160c3c33888e9074e255422f808504fa1842009c08b017603ac08080690db60f943958e51083e1bd42848505047a00540f683e500262164245803d1b0a0aec0e080fa8027164c20f8133142226ec47880fb0b1603640be8013179100560598f7f033642dc40c840100c20d143328015016d01a607581010176020409380690fb21b6c253872b1ca20fd411886f50a12141407180b30466164c7bf90b7016e1012119c0f707b605f42c5844480d3049c20f823d023a042407581010176022c049866b04661ff42dc80f70b82164c7c080690c6e0d1435986bd0d063d944dd89b9128e343449986110a7216a42858cf30be21c8c07d80dd1746054a034c5930d9e1ff42e0875f027a206464d90b701b21424415853905ee1a0c7b28e5913720c44189893312ee184430b874b0c860fac45888dd025e01a413f4233823a024c3678127083e08f43fe808b0b7203dc2e081090ebe03ac080813d046626540998a11137626e468681931266390c18d80d9186214240d6857d0a1a14e417b86830a7508ce08e80930d9e049c20f87fd01ee1704084875d0ebe03ac080808b027a18dc1a28683046626e42b941278afe03dc2e0811d02121d743af80eb020202ec045813d01421f5c4ca85b318ba1a5c6fd84491096210c1f28803026618dc06c845901260c3c205840d0d9e241c2ca91ef07c6049c13d83f287eb1b6c213872d08390fc61fa8d08867b050c1bc4331810e3fea11cc5c30ffa118441689b9126608e41194241875a13420d1c335068e017a05dc08b085602ea0bfc14106a610043e58378817704440bf80d9061a070c05d80a1031604cc08e841f0ffa03d4045813d034604041a283f1021208f4742875f0eba165c4dd88f11db23a0421f41a381b20c3409987fd027a1d8c3b08185054e07d400888f11db23c3406385ae82ff02ec201808b02fe03961a28c9a8177100c07a811101161a9408e813d0b8603ac0808433026604242d9841f03163a144dd8d6701be036464d86371b0a198c10283310176177c27f86f9034603ea06fce85138222042e18803137208a44dd8d1111e21d743af830d03023f6c3f0894b1d2e3a0414d83eb05fa0cf41f388bf0522090407280df11d510ce20180eb0202022c2198c66888b17dc06b4385870a035a221c67106f1100e201842b011510362e18ed911d21b5c3a187410af62422201c1bb0b262c3407a81110116047409e813308b6103406c81c3081603ac08481010ebe1d74201841f047a3a142cb89bb11e23b64765843f9e1a16ba201c59301b2102c088845b01ea04f405085c307ca024c36791a1220e0f0c65e88ed018e085c2018d20881b04442c9813308b606ec58680f501161a9408e80eb021204043af875d0892107c74289bb1382344476c8881081a311c04986cf0325103608885930266116c0dd813d02a60e2417c90af12ae26dc0aa84bb081a0bd445f83e701be4952215c0eb132a0402213c6db0faa1cb465b814904562e7c379879109e22ebc14f80b300720df2122c2450f6110763ec822b09490fd6204840b226e03621f9c3b907d50fc62048421103204021f5c75f0aad01f6673899301c5018603e80e300c10e6e1cd80d6872704fc2f980f6850b0e04910830484af049c3154233900624cc11985450c21) (ReplayFast.packedGroup 6 0x2c2a059c345016e0c6c36e872b1ca232a44b48505042a05a40598d5305ce0d7c67b851f0d8502c658b8b03245a118439c8cb718520b9c14a8b30813b00f436e80650d4a0c9c18e811706861ffc0bc876d1d4e027447d8997184a3d944128b1908b202c486f8739102e016c11d409d8ffe2cac11b82b4807b0964032803d066e027478880df16862c143b88461142230a44dd8b4110f6072c015800881bf019401e83370bea027659a84f7162e2c0c2f78461137630a443d8b3106d6072a01ecf0b00ca1a9404e8f11007a17d45a187710162037c4dd887b06d623ea06fc23f0ee2170c2fa87ff06b20a6470188251046116434383bb11a2037c47d8b411332267c3678721117225cc0eb870681bf0a245cf8e090722145c04b40b18ffe08bc55e81cb19f638d417c825c807b019404e8f11071219ac47d8997184a00f43fe9214807b0e241a285730efa19c422c8c9b063610ec85b85bb0a1215f41aa82f7061200f40f483ce813b2ccc59a84f71656027456a80b107121a0c970872706d62aea058cb330ffa13dc59a89e723122cc411b8ba1185233ec4cf846b08d21a2c4b983bb0e0a143417485e91a7102765958b35087244dc0e58997184a3d2c072406580ca0064027826d0195019635280650266107c08480f501ee062c088809d0b2606ec19b80b1023a037c7938ea11f5e26ec4dc89c10bee23c468889051102035c68580e701f2036420580011df22a0c1f182d5039d03e62c9811504da1cac0cb815281bf1b7420f833701ea04cc1a2831b081202dc43680d902fa1e0439c8cb701ae32a44b482e7008211340b48163023621fc1bc40b78b7614241b840b18b8204f474280b7137626e44e080d91a223b6411488811a1633a407480e701ae0f9c13688bd0162054a04ec0f50b8204440c5841f026604f41ed80070dba0c7408b83430ffe3c9c341809301b226ec4e084d7013a159436986d1061a23c444080e70c8618fc77c864c816f3a144e088810b821ff44dc822913763444478830d1d361f847ed888d0b9623a474080e707ce137436788bd11a60bc40d78d61043901968d3816f07aa037c19b806504b2076c0f68c29033501960b7833706f60f5406f86dd099e291c3b686710ea21d4c05b825b0e5632a46ec80651eba02041c740b78dba1d4c3a8834506360bb419182b310da017c05b83cf02d2058c92b81df06f2067c65487c301f214a41da41ed81be05bc1ea8f1103b70cdc59a8b0315da30a418a8b310e5604546548ad503da102c66b8585190623b43d38c2503b505be0b791a682f31b7482f87531b0a46f41e7416f84b2037c18e87ff022e05bc78885f515de2d042338c28822f1b741a1872b1ca232a42848505216e08ec19789a5022d05be18e87ff166a2cac576868308ce209c61489bb166221ec3958e510396142411d40df9e161a9406f91a707aa2c340b78f111852066c0bc84ce833726ec4dc89c111e2344443d89051102072c2fa80fb15160c041368ad682f30f540b783831e2105be5868b33166a13dc5818aed1d0a30a40bc89bb070a1c9c6888abb04da449206fd1a701be0e64962816f01ca066c4dd887b03962e8424992c082df455c1cc92c51d4e1c845d0899f132e25cc6128bbb02de3d6430d824d0b821434345839d0f6e1ff440f85bf15ed0e765d08997184a30a47018eb7057e0eec1748d388733455c5998aed046e05e206fc6a50dfa3a9c1c4819b0ffe26ec43d81cb04d2311c2338383070a17d45a189eb01be2b5a1c4c31b234a39421c2c9e716662cac56a8aed061a119c0bc8597104a1c9c4dd89b9138234442e58881111a464407385e104520fe41f488c105e10e0e27b877124290b360c482cc87031b8c3ec8733045604dc54d42f185e22f0c0aa925485b3076410e418182660e5c0c0816505b101461e0805086e30bb42be41d783ae086a1b5c02b01f50d0e19084391936148408b433d8276017a0edca11104a1ffc18e85c6816f1b7405b81db05ce04e41bc405180a21ec219bc8010b8d0c7636e8121068a0c6c11982ed216d0c6e1a2881884bb267c4cb8689130e30941e086a91c060972185cb33166a3d2c595430985ce0cf2182c59d225d0c065828aef0816335c22d8e0f13f230b2174c3110aed04ae403812b25950b660a9802b01ad0aee22e892c852b04dc6a9402b876e00aa144c6db1efd09fe58c8461160909f624b819e84b7096c13dcf270ffe30a45a0427387320962131cb7d08c22c3a12dcb7d1e4e2d12125d27b161d06b61c787588337066c0b78b1881770dc405d419b8ffe1a0c67f416f96862bbc5a284671d09032e1c4919b0265026604c80ca827f118c26040c985da1d5a05bc2f30a7d02360439052803302dc1bf81c3011a066c0d68019083e022c034c0a100820704429825b00d23ea40b783af0d3216ec82b4019835a001c0d680b702020064125864b027e09ec07b401984e602dc0d6819b003202340e1837f0496098c05380c884c70404084802701b204f41bf80930ee626242c98263019208e466c80f684c70c344dd89b91a1a26a43b380570eca203417a833f066e2494491827d04c61ee429982170e1909f66b388e92626177a139c1ad01ee022c139827b833606b405b81010212036409e8019011a070c1bf80a70126092c2e08641076208e42c942738336022c046804106fe)))) (q (q (ReplayFast.packedGroup 6 0x9c0fc4225804e1312034c02704490036006806887d7009c62d4287801a0a1a1e3c027078d0f5e01383d6875f00341d743e5801a43ba01dc00d0075011e0068046808700340214079804e01e204dc02701350e36013838c841f009c10743e3804e310a1ecc02714c90f4e0138c28879f009c5fe43c3804e28ca1dac0270c1d0ec601387828757009c6ff43a7801a391a1d0c027129d0e7e01386be873b009c6c74399804e380a1c9c0270ae10e3e00686d8871300343134385804e31e21c1c00d09cd069600681a48703009c2e7437b804e411a0cec00d03390de6013858c86e7009c38e4371801a14521afc00d0b690d3600688ee84ef009c13b434b804e20521a2c0270b2d0d0e01385ec8327009c0c94337804e0eaa02bc02700ad0cbe0138572865b009c67d4323801a47fa18ec00d24210c6e00691ae8603003490042f1804e34e216fc0270ad90b66013867c80e7009c03942d1804e38b2163c02719a10b0e0138f42810b009c04242b9804e3b6215ac02718e90ace01388e8853f009c4a54295804e3322149c0270b0d09fe0068a0684f7009c4114279804e20920b0c00d02c109be013861284cf009c308425d804e185a127c00d16e9041600681048493003457e4101801a040211dc00d164d08ae0068ae481fb003407e4229801a2aba10fc00d167108760068b6c843700345c1420b801a114a104c00d159507de0068b1282f705ec1e841ed89321f5c8e98ecc83d30034187830d16262bf41ec803a8207009c3ef8997184a040c17a84250695079e00687d50e6609e424e828683c300345a441df804e1a0c4cc89971352309462d876714ca0e5416841dd813a049e093840e830f309401384671992209463a81870bca138a0edc46703a9075e0068b7a823f06fc08f402d804e00b20e7c6d30d52086a0dcc02700da0b0c0284137801a0dfc00c8013073e1f647ab8293026e08ac1c086e70dca3f1c1378459155e2ac41278aab18a212fa0cdc00d2375065e01384290caa031c13b409f804e10a438e815b013d05e62ec8010803b003400e4171801a14c208fc431023d009e013800d801a2654045416f806a45620b4c1b9091a138208fc48509bd046e36e82610646356208bc48b0415045606e8209223103c64008ea91fee396c18a84710491037e61381ca81672be45b88b6911762b1a053c3c9014d000600082d91fed00f62e18df0801b022c01e80b3023e0032059c00d007a02cc6f6808a8167022c06f8b0d022a00f40e88273001a20740788dfb04b21a4c1878ea7016617d45a190c3168102ce5988d39166500360458115007a02844258813023636040598117022204cc08d859308b605a4049803d01ea045400c81d101420474367800c822f022c06f8115007a028442588131b0202cc08b816987ca00f206fc11b011502ce36e80df18ba30ec3c682b30165058e63c832d1295047e6f68006801b102c4018111061a170c09e80f7001a0f0c2f285dd074d045e08a803d03a209cc050881d022d046e2d9803c822f1a4c1348117061a17d45a18b41168a200c69c411796662bb45988b3510060c3469c411583ee00f2056c30704062f9405640f98dba1f543c38c470ea6077483240f184ce087c3c8829e81cb0e4c07a40df9022204c0b886dd0ea61d441598bf900bd03360f389ea807b00f404540c389ee17ba059c757071e0ae4388409d82820d4c1bc406596fa2c8c5878ac716d2455c50883a3184e3702030d157104a26ec43d87df046e180c9608c29154d00f6032803d06fe018406f86dd01660394099841f021203d42c98093066e11843b98825137626f44e088f1130e220404e817d01b21ce41f88cb719521bcc06b82010a0a010440b8e6d019a047a04ec37f022a027438f815307420be406b87b10b1616ac331850910323af46bc857d08120d342a884b91cda030a072c06500c200f406f807d01661b741bf809d017e162c33185bb0a1235e42be8d9d0aa239b41b982c725ed037e003807d013a02c67da80b104b1034e16f81c681630e8c676409d8e723212030c03d00c21b7404e834301e238640b280d880c3001c01e806500c201f613991b880c30c9c1bf843903c20d441a780bf01a601f40fe80610112051c072403d80ca00f4099841f021203d407b85c10162164c23080070166024c3b98a11137626e44de89c111e2261c44080df01f20364205830f00022a0c7218dc31df204b416a40f98ee61b7439e859308c204f4404811518ca1c7c0a982f902aa0f0415483d281bf164c1a2831b016e102443680d9023605f2058c03d01ea03dc2e08109083e04cc09e80650d4a202406f873d0dba0c7408b809d06861a0c0498153002a03640bc877319b20be44dd89b902d623c468689330ad61434058803f0afe16043ce801b024a0caa06fc007007b00f48d340b381f202ca058c937127225441748e890ed5027636e87391b4208ea01ec065007a027419b80b11d4e037c07c88fb132e309413d8d130d0609fa07cc6dd0e561f647288ca90a12141410a8419071d037e58b8b2b16061a0c2308f49185217f44dd8b31153e21ec015c02b039502c604e8337007a01941a2831b016e10244368ea7016202cc47d8999132e31f44828c251a26037c29580f9160231bc08dca830e72266a07cc8fb132e3094508926281bf1dcc4108ef30a46) (q (ReplayFast.packedGroup 6 0x2b845738ad715661a0c4e28727065a26643b68e2f07ae2b5202bd1a70176029c75380bd0396265c612826900ae026411740bd814e02ec5c481c100261f641d981cb1332265c4d48c250a7a0c9c64982af1a02102485e8efb187a0c2a05dd1b9234e3a9c05d80a7039626644cb89a918fa30945dd8767004209a418683c3044a14f405e83d9078a103455d8727013e0e5205ec1cb132e30941128bbb078626644d480130db62e24352822f16560ed4206845903ca0f14196857f0ce20f940a18bdb00ba0bcc13040bb814e004c5c4853d00ef0ecc3ec81c1192601dc1578413217a08c419a8e6d05ce02ea053c0fb0026029c5c440998f3e3d9202bc30d0fbe027c4cc899718fa30945dd8767004208941e18028804b19042e187df1c6a26644cb893f135230945dd8025081a08941e183c480931d9c17082d9086d00a671a84368047084c4cc89970ad20a7c5dd877500520d82009c02302e2008c0eb821d045609fc5c484af0132004c10481f9132e2eec05e83db00ae214c20181e9049201240f04057817a0f6c01181d70456026400981f9132e30944cf897304120874390827f171212bc1d3821b065a09e40c481e10d060f642b482cd00ae092205ec02303ae08ac04c801303f2082410e827f171207dc180830f00660924926846f03c20a941a14099971202f404c80cd8806003204cc0bd0046075c10e8721045609fc5c483a70436078404c801904922e841e9832d061a267c0c484770d161a0c4b983bb047214346e583e9049e1734178405780ae093a05ec023171202f410d82a3001902f601181d7043a2e241518019063a0f4a006c3c9001902661518b888047008c8dc406d8a9209bc09683e68047008c00c801317120a8c07d40238046074202bc6dd132e30942578359057a015a011c023258d015e090923b001e0bb40a0897e8047102c1ed8ea717121a942578721174226644cf8997135231f4499897317761d9c02b876507d60334069802105ea0cfc074845100da172428682e9004e0bc414f81290372008c2a082688047000c010833f05d20d9c454835b11960bf44878ab503e617d405e80e700463232036cba1133226a43b387210eca0fac63e802105fa243c19f84af0d4a0f6c06689971776267c4b9898716962bbc1868dcb070a157c1788115168636940ba809918c211fc036822c81330cfc1f4830d06ce22a41ad88cb05fa243c45581f301c232346fc80ed0047026412a847e804300840118cb881d3015c5c4840b095e1a9475383db019a1db43b781150b92034c5d0899913520fac3b28767132e2eec17e833f0bf2071407488530912126c5848be915ee2b141868541053d03a657f8acd01d20dba0e2c40b037317d40e2411596962d0c42984890ace0bfa069c4af0d4a0f6c0668ba1133226a41f587210eca1d9c4cb8943133e25cc4c3893306b2100c5a58a0b0b920bf417a833f121e237422880d3159a06e4286820d05d20fa41788283025211f408a8681078a0bbc10882d2822b17245058721045a143c2fe870b0be20454558422d878a0bbc02841298b9201ac34281290a8e09720dcc76d131617e436e868507ae2cea069cba1133226a41f587670e421d942018a0b067e0bf42e4899f12e631f411f80d30a1a0ba40138003017a0a8c55840d38eda262c2fc86dd0d0a0f5c0e240cd974226644d483eb0e421d943b38997184a267c4c3877307a6336471a827b031227ac17e890f078a3f2c20240578142469c0668ea71742266463e840b07b62e2435284af0ee60f4c02b8359061a304c6c6856901c62caa02bc3db0d4a12bc6c6829d132e30943b9827b0312267c4b9899913521c840dc8057013e2cac3dd83130586143406941b9932e30943b3899f130e0e543b9827b0312243c0dc40cd81422e24753840b234e08fc5d089990ece265c612899f130e31f439084af0ee60f4c066830d0a860e8460982fa819b265c612877304f626644d483db0d4a12bc0e280cd081a17d411640e1861a0bf439080e10179098621782610bfe0c22071c3d30e421dcc1968189174226644d48767132e30944cf8973130e31f43b28057081e0c3423b8c131142038c1098378881f276c116840d8ece1d9402b82fc845b0624487895d045a11ea205c40b03a10126109924d0ad20124549440b9d4e4b1c5d0821f9332021c58285f5043d09ae151826a880b1c843b983d3065a1a240dcc1b908f507e64e28ba11585038e39087731f9607e204ec09d01c6003a15ec3db057a2f642e8876d04f1100e6de803a84730f2411c418f8d1a11d40c740bd86b60cfc46580bc842f1f5c7e0803a817b07cc05e83e881c3085c6e5836101c217e217dc76503f30bf417d81f90f61100610e83fb87a6075a19ec33d12fd0e6e63f839b01b1088e1118dce83eb26a477d821e83b300f456a8b2b162e279c57683fb061a1a0c0fa852d08ce23c414a81d91cde23321fac6db19222e7c1db8d891b35087e1fa8ad482e305c410f43fb962e279c0188aec87f31f64879432ba3f20b9a13ec32b001e0d4c0db80f304f9046e08d81a28543040404389b9122e105c187813d0266065c2d18461142200b425b82b50f0a0a820cdc19b043d05e60bc80da87eb087c0438b02859b3ccc6e282cd17e10fce2418d1e87e31a240c741638306099a013c02702c50186013806083f3) (ReplayFast.packedGroup 6 0x5941cb815301ae03dc009871f0082057c033800d134e309450882790b2611641938383024606f402f820104e2020c6b2400d8202000409980f5030a081c08480d9027a1034075800d0dba26e40438593024209f40c8804a8027000c07b80f50032107c08480930ee60004099808b0d4a004c4d789a7130e30941cc8f5904f20f6425983b907823a3c3d840198006107c08480930ee6040400081850266036409e808b0d4a03d41508593064e03dc00c871f0e46005401289ad134e26cc4788c2511020e647ac827907b2003422c83b9070622f40178563009a17dc06b81af00820edc25e812305d606f434d8270805f1d9c46382fd1d02031c17140258006107c04586a50126036400080f50542164c0848773020204cc0c28207027a1d9c3b2840d01d61eb43d5800d02421b7491d89bf138214e44408e9f04ca143c345889c8033000c07b841f0212024c3b981010002061409980d9027a004c4d689a711e23434612850d07323d641ec83bb05d2064c19d86d301820fa2009c0030202000409980930212107c3b380f70ee6061406c813d00e61d94206833f001a26ec4788d0d0a1a0ba40c986d30b5d00361cc8f5907b20f12001c0010032070c001821b15ce2dbc5be8a0b16522bfc39090a708420c344cf89971342042c1b98585013e261c4b98bbb11021d9c10c876500ee0cfc17e8dcb11920f140f982130b061aa2001c0010032070c04586a50006003403e8013162e17d4012401380fa006400081c3001a000c04586a5002627dc5988af524be0c3401880110c0623c468880c103b61f840c389148027108400081c30ee61c84853876707a6004c19683731332267c23384690ca6195463e898712e6276c19f82fd0a6a232416587050d5200bc32440258002070c58f8aeb1dce2c5c390808d004a038a03ec0190002070c006800316d227fc5918b3502f22be2009c4210002070c39090a70ece0f4c1b9899f132e26842338973184a22044ed87650025006600c91a680ef2594211815705f9006600e800100fa0d6475380190fbe23ec11b401980ee3a9c04586a5258e26644d48767134222044cb8c25133e25cc4c38c7d10f61dcc39083d304f6029c21082db07560d042b7801300e610342c882cb0031029e000825880ef00044eb81eb15ba2b4c5708ef315aa1f7c3b383d308d226644cf89971352261c4b98c250eca01cc132833f05260ec41bc88d1039d00661d886a905221922009c421005a0e643b987210206004c27282f907ed004e08184e5013e1eec18881c70762121a006c00107121002001c00115ba0afc1e98ae08003004c00080190116000c00682510176054c019839a801b000c0008019002600341cd810d02a5003600980f70006022c0008019021a05f403b80a701e9000e04580010032004c08080031b7a03aa001c0fb0116070400980930212107c3b9800100320404151817d055e03dc20490bd01ea081c0458013020202ac0754001802604040008003001a0f8407540bb891e3f1a006c01301c9000e00980930002028408480d9011603dc2e480030806044418680bb023a0b1c0a9800d01f502ee04580010006122417f87c5017603ec06680bd0f1e2fa205ec1c110a60284498830307961b1482b811f0af20eba05dc42f1bdd000e009810101d6004c2c980010126022c6de800301e9005e6e580bc8007004c06c830f0202105c00080f701421904088808711f2042409e83c71df616b402b86d10da626b406084a30006054c00a8213106e11b423785f901a5000e3698013027a1b4426e88cb047e00ba000c013083e042406c813d0202005c37e86db000202ec1ed80f70d0603d43ad811d014e04441868003032e01ba053c013083e0404084875b023a1a0c1ed86db095e0d643ec80a70eda1dec3bc8bd907ae26e479385d102ea42ea037c73d0c82170c37e827b0eca1d9c4dd89b906b60d9c159893307ae22dc0428267180a13b40ba825f113d000e18681970c82170c3bc877b0ee21db41eb88f913720b440f2806f116610344d689a7056624740428267025e13b4001889e8177000400b8013083e0364080817d0b26021c4dc80f70d063d94083876d02920442000c013000e005c045800101c242f40908127090a046c0bf4001802603dc00b86fd083e042406c810102fa164c11f830f010e23e44dc818f14e60f64037838711a622dc0868111020e396c00080f10bd60acc48340178026107c08480d9027a0404049877301ea03dc2e080bb0b26005c66c875b0d0619044dc811d033a24cc36e87650ece10a413380a705ea14e4088845124760c342bf83850a8d038619a86dd05da0484119401780260404075801301b2042420f80f50176164c07b85c101261dcc04586a5027a040400b8153002a02ac05b8111061a084c107819707c60d14369847901a626144d689bb0ece10341ec822c81a734446868a93017b0b2438540b7a17a0cf414783f281570cd405b4017847205140d180b7217a017c0df813b02e632647b780170156264c04e40bb81ee024c09e8101061e021c20b89b9031e29cc1ec836d135a23c40c9833b0da21b4c0608044814f0404320841f04f606744dc840912661874092808480af0c3c20b82768027004c02b84351711015e00e91b900ae04dc009409988ea0fc202bc0fb014e004c36d80bb00ae))) (q (q (ReplayFast.packedGroup 6 0x72c1738997184a00b4017c2f3050900b6221832e804f00045c480270561004636e801105da48ec03f834900aa078a015c5f507c9009e2dd850901560cd401280df065e19c442680fa804b11cc00040198bea0062010c08f158d006659884e925f5004e00083a9063e01642208167226e3522008c05d0dba0bb4842400d87a61f7c6a389971342003461288811e660aa42b78226801b118419b4005800a2bba004c65508360b72002c471062a30945dd8a3f079e0ad416888a080070ccc000c00501b200040048181000500260028109020200040c2813301b204f4004841f01420044088830d00260f6c07a85c31df619040cb89ad134e26cc1a5839f1a22247444080c50182003435280f71d3600640a982f9097a06bc45e88c11162053404d4019800a0404004841f014203d4000818501b20044088830d1df626b40098003047e006415c81e70239006600280d900220444186810100020614004841f014203d4320839f078e074c0998efb135a344407b8e9b001a1a941a580c1018a26cc4408197027a128c1f388bf118a06bc67181f28027001400881110006002420f80a10212000409980d902021bf42c9808708b623e448b8e6301ea19042d680a913b900460028009083e004400187d5004900460028009083e028408481010002061409980d9027a000c2c9830f010e245c07a8efb0c82065c4d689a700ae23c448180c50256035c635815305f23a2c25e800d0d4a06bc1ca88be801b000c0028009083e040400080fd1afe03aa004c00502120404000818502660364001881d001200340a9817d05f203d40458011137227044d488810d6a3a7c25e80eb08b206840938353002500460008005026604040c2881d0012003404586a501ea04240a982f902fa03dc06c813d073a0f641cc83c5081a269c4d9891d11023a7c25e84590342004434186410bee05dc0424011800a0404001801104f619c40758013864e1b6c0098c050282067c8fc840700720b9c3a785050589004600186db000a1db4009823c8013001407b881d0212000409980d9027a040400186fd0222062c00882a711e234440ea8e9b122e24544d48c2505b61d9c1ec83990011004e82f8bd91bea068c173809c801b000c36d80050e5a32443b6800d0062164a006c001000a04cc06c8331020100263b2815b0c5500168dc801d000209cc00180a700123a9c002871f0e4e469c00689990396044c1438a4a801b02842108003000226a40fa875b0d6a2ccc0f38aba800b029c75380050842000413980030fbe0dcc4cc875b002602843ea864103ea2ccc3c383291eaa0032009d1a700130014053800104e63a9c0048013122e26e413484671ba21e9c74f401380123a9c00280a7000209cc00186fd135231f416d87670eca1e7c009864103b1004e010842104d2119c04a838d1236177427240099d4e004c00c400580061f640048005234e009624c803b0f0e0092002c005014e10840008273000607d407d89990055002600280a71d4e1084000827300261c7c39380270012072c11789d303bd0026001814907ea1db400482071b55009e0028ea700261c9c00080270005004e0538421000209cc3ef83731332265c4d0864718fa30944408767068200b41cc8028800b00bc0098ea70e4e0014020402f805e004c38f8031000501060098ea70e4e00bc38f8003157600c61fa80fa805f004c0508001000607247538727004f0dac6b840138142029c210800104e6000c1b986370026006473b91e5024e07740a0849706550066009800104e61f7c4cc89a9014e3a9c3ad876708420dcc2b78c7d068226844408997184a267c4c3863710f6000c153802d073211640248019081a16440f285f505262e241f286a903ba2af405782e680332ccc597812703ba05041954013800209cc10f87de801b010c6fa83051961000e000800301420744009800d020204cc0c281090126044418680f50c820f1c1a586d10da61d943b3829a8027000c0e8800d002600641bf800102ca054c099839701ae009c2c9830f01ee024c0808185014203d41e386b50c8226b44d389b311e22474017812d014a1794042402f820204243b386d30da204f41f382d5082a1d9417a40278fae000424c832703da0ddc02380f31b4900660018013001a03dc049810900021f5c013801501ea00642c98499064e17dc0458383004a035c6d283b701e606dc08c40278026003407b80930212040400081850266000c3eb81d1014203d435a8641135a26bc4d98d0d130e22042fb80d70032164c24c8327004a1db46d2850d0ece05d4079802706ee0f1c13b83b70da60a6c0a982f90781009e28687bb06220c4c16087050a1e0112012c00117b2011a00cc00301420034080864101ee074400081330d6a26b42fb89b31102269c48189470b92024c0848185027a0d64187805702560aec1e380c10da21b4c03485370946187c4558f348027001c006c01d014e4b1c00180a103a23a9c40e8693084200041398721214e1d941b98999133e268431d86410c8e31f4499897311022cac4f387670eb60bf417a833f00ee22fc228850d05d20a7c19c80270522094c09482f907a1000e0008003020204f406c8133030a0424049841f0ee60034088818b01b6004454785db01e90036001841f0212024c3b9800102660364045801906fe) (ReplayFast.packedGroup 6 0x5d40a088c3009206bc6a740278012028400880212336052c75380190bea3a9c0048b89004200440a58997184a006c352800516320f9457784670732049c0ba83b480331d9c3b2829d132e309458b8b2b16762bb4233839907b20e7419b862a8023001400d8b89004a006436d87d900ca012c04782e70046018411892b7006a043c1f780108043010c00dc01b001203fc01380212336052c4cc899f135221f414e8ea70eca1d9c6c6803304d20964963803180e600c2019c009004e00848cd8033012a0dcc0a5899f10fa03fc04c40338012009c010814b233602847538d8d234e002401985f515de2c645a0846707a500ce14e8aed16562cc450785688043009c0028019011a023c2b180211d4e1d9c019803b1fce085c1c88d9c806700cc84f8009016200cc7538009039638d44cc89971352309414e825b04ca0962019cea7001200cc5958b3116761a0c3b9832c804300140478b8900120094050833502c214242dd80910afa1b04173835506d201b40a8401b804e006c01040298fbe265c612802881330ab458b89e7166a2bb455d8b31084a07ea018c0311a090256004919b17121a9407f86410c8a191c1b8880b13ce2cd45768abb046e481c3b382f913420d9c44088c302f5019624b8064800302b400040919af20002047c241000101ee03d8000811b07fc000408994fe0002043c2b10001020e051800081030354000407f8262000203ec1b1000101de068800080db033c0004069851a0002033cc0b000101964c78000801730d400040038006002a030d0cf00010176833800080b73c140004059a482000202bcbe7000101567c9800080a741ec000404f986e0002026c5bd0001012e5fb8000809334a400040418752000201fc31f000100d61a78000804b0c84000402383fa000200cc3ad0001004e1df8000801300040028321085a0efc268805318e20d4402d80cf001202845d98489028e12a40da815909b100260048001000a01041e68034801300040208005020a05bc00083bf085a120c26d815907e50016000800506fe00240098019017e013c18f87d700460c1c89b816d04160adc11180ad195e091c3ad918280470064009800504760e941144019804e001405880138012001401280191c0a2e2401180128033000401a800900322e22004c005001200f4058403380662c5a01ec0fb004f09b4000401b8e4243ea004c0fb000200d400e8001008a0c7c002837f0012045c5c485b70e561464284852e80230cd41a482f703c500268d38001004a07fc7538027008a2e242dd85090d4a158c02e800506fe48c4963875b242e004437c8d790092006c2fa8abd13d600f44dc89a91df610240f7808902b231a4004403d8ee6321c0ae809906da0eec1c589ad135e249c49d8d0d130e144401f8244803700f43b9856313ce2aec5958f650d0626ec4dc8d0d135224cc286820d0ece15ec036801b0c6e458a024c54d04290116000831f056201649204027804e43ea020c0ef000100960008135004a3c1201bce45000100ce1d18aba8047094405d8022800b001400e4029853200a2015c0f90001008e00088530752123c1fe82cf1bd500262a88754800b00140048023014200ac0198037039500ae00087d501421cac36d87870262376483287131dca146428b81ac8047002401981cb132e309401183230056030a011c009008200cc0e5899913520a74011825920b248c2021cc470001010600080050e5604c4004802f07aa00cc0e584f9132e26845dd888100820004002872b0db6394437a85090a0a07f402f82e701a204e405c923101ba33ba020c35f055500ce0008c47000900be000872b0db600bc4e482e6805f10f4000402d80060632011cb3b00462c0a004c0fb0002001401a831f0db60022011c09116690026000872b1ca2376c37a4005803a03ec000802d000a028440e80ff04da1a4c0e58999134226a4440829d1d4e00cc1c7802f0012190482c8f2915722bac18a80228067000405081ff075a48c4019905904b100ce00087d7063e028458b834d157610446579127072211646ce837480130024598402f805a00bc0fc899f10fa26644d48b0b13be2c045818ae9156e1c8403987651a0a1d9c018c2fd110d00be5b48b0f04962b1c6c38af8805b00b407d40138002214c18f83a9091e0ff461f801305ae3edc1588ad102d2080c0d3850920d60204172851d21fe2112016c005005a2e2200cc019000100b60008035003303bc019400d98ca0002004cabb15da49d46c34005800a002410e821b06360fea004d1a7258e00040028009001a0f4c032826d00c100368d1875b04c62c8a004c0050dba009c3ef8999132e26a4612829d0032498c0068008804f000438f87250e422e52004c00916462c641e987650ece0f642804019941e17ba006c4610019001600e91a70002001401a80fa800b00145c4923100321f7c0e5826b0e423a9a00cc29d01223a9a002cb890d4a48c4013800500320096284802480230cd402d8010803300049188b890d4a009c00283bd04063c14018802d068e3f7c8a183570fca00bc19240058396265c5dd8019000900c69188027000200d409a8061016611c4894402d804e02d4000805f040a3af436e80350a0a0c948fd87cd21c60b9a013c00117120ea4013805b00b211041a381cd014644dc5f3871b01a2)) (q (ReplayFast.packedGroup 5 0x1400e829d004e003405080010006032c07a8133012625541c0800b0bf1003e002829d003a009c04987770eea1d943b380010006032c00a815301ea04440998465027e0ee417e888500e6007c4d688d91a09003600280270126000408881530426000c06580150266107c0c587730726113c13c400b803a19042e181631f11000600e80050016000c075800d0002164a006c01d004e001414e808b0d4a000c09980eb0dba00340a982f90126005400587650ece1d6c05080f520b226b44d789a71a1a261c48e800f0f6203dc286801b041a15ea00dc01d0c823e2404285891772151a009c2fd00a20b2c2c08266801f009c00e829d0c82170c3b687750eee1d4429c8f8904ce060c12b400b800a007414e802701ea022c3528093083e1dcc001813301d61d9c36e800d02a6005417c80f70b82002c00786410d063d94103816b137226f42128933130e099c2c080508017001400e829d004e04cc17c841f0b26069420884611422195400d89bd138222fc4c3888100a212d425c806b0469000e00e800501d6000c008808b01f6214c17f801303820204005805b0a12134c2ba8274801707c40334003803a00140758005003a009c0058093083e1dcc25786dd001a03d40a980150c8203dc3418f6500ea26ec4dc87670eca3434499820d0005002e00e8027000a024c04580f7083e03ac36e80ab001a054c00a8033022202d410980350016022201ac005004e04443b9859303763aa423889bb1a2234342f383648067016c36e80410106021c022805d016e015c10a82f300ed000e013829d0ee6170c042814f00060f742bd83df0da20dea014c6dd00fe1bcc284806900b1009e00281088043001400e80f5052a0f5c4dc401b803a0a74329865505f9001e0038005800a03ea00cc199006d000605082170722085c3eb84990dba009412180011b3a011c1be8da500f6025a008c6dd0019002e01282e700160a5c03882210022013402a819480231b74064400f81c2002424a84970242003a004c055004a01241ff813b07d900160cd80050e3e006c36d804f0351001600d8ea70eb6001400480110056485a008c01b1d760f940158b4a8013001475387670022006c004881d0042009c12686830086466c0a5832d133200643bd89a900e600a2013c021000a3a9c008801b17121a9400480ff15de010c9179207132e21ec6128b19157a2bbc1cc82f908ce01e2002c00500361f6403286db1d4e1d6c04792171eaa30145f9402180120962008cea71712002401080110296266414e89a1110226a48cd80050142006c35280ff0eca1d9c00c802716520d748f2807305f20384093836700aa) (ReplayFast.packedGroup 4 0x38001001a001400e8001053a009c00183db007a054c371841f001604cc17c80f700121a0c00781110316032c0d989b9138224cc4408155050203d401086410eca1db4602808506ce01bc0ba88b7063204ba007c0010012000c14483910002000c7aa87d90e56394414585090a0a125c02a806280130004001812702820094371872b1ca201fc37a85090a0a017c011800905ce0062001c00100060036016802a8007009c00e829d000a164c01e8153083e000c08881bb08e2002c09980cb1fc2246448b89151a2226a461282b505a20db407a400b80021cac01480fa800700142c98005003a000401f841f0dc61cac01780f50c8203dc341903f0266010402980030f12045c07d400380021f6438983f90a32145c01c807c8003001400e80eb0022001407b80f50bee001400e8027053a054c04980150002000c065800d01161a943b2876701ee194405080f5022204cc005800f0356269c46a8030801f009c002829d012600040888213000604cc17c8463001e34446868d190e16005c381400f800a007414e8027000604cc000811108c603d43208955130a26b43d880730025002e0028027053a1b740008003001a03dc32880930222054c10980cb002a1db43ba87770ea214e4007800b1a22343416f83630f760c5c16487088017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h100 h106 h107 h114 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z3118 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u114 Z884 114),(R Z3932 u120 120),(R u114 Z884 114),(R u114 Z884 114)⟩,(R Z1477 u125 125),(R u44 Z2236 44)⟩,⟨⟨(R u71 Z313 71),Z3339,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4005,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1560,Z2393⟩,⟨⟨Z528,Z3579,Z528,Z528⟩,⟨Z1200,Z4077,Z1200,Z1200⟩,(R (R Z1716 u36 36) u50 50),Z2607⟩,⟨⟨(R u7 Z700 7),Z3823,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1376,Z4166,Z1376,Z1376⟩,(R u7 Z1962 7),Z2821⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3231,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z3949,Z925,Z925⟩,Z1494,Z2309⟩,⟨⟨(R u1 Z379 1),Z3390,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),(R Z4022 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1579,(R Z2433 u107 107)⟩,⟨⟨(R Z578 u108 108),Z3633,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1249 121),Z4097,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1828 100),Z2652⟩,⟨⟨Z739,Z3864,Z739,Z739⟩,Z1392,(R u71 Z2000 71),(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z3259 u125 125),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z952,Z3969,Z952,Z952⟩,Z1519,Z2335⟩,⟨⟨Z431,Z3471,Z431,Z431⟩,⟨(R u7 Z1116 7),Z4040,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1616,(R Z2482 u108 108)⟩,⟨⟨Z622,Z3710,Z622,Z622⟩,⟨(R Z1295 u58 58),(R Z4126 u107 107),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1863,(R u54 Z2706 54)⟩,⟨⟨Z784,Z3886,Z784,Z784⟩,Z1414,(R u57 Z2067 57),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3314 u120 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z989,Z3985,Z989,Z989⟩,Z1538,Z2365⟩,⟨⟨Z480,Z3521,Z480,Z480⟩,⟨(R u71 Z1152 71),(R Z4059 u120 120),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1638,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u70 Z664 70),Z3757,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1346 u59 59),Z4144,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z1904 u69 69),(R u54 Z2761 54)⟩,⟨⟨(R u65 Z826 65),Z3912,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1439,(R u44 Z2174 44),Z3083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3936,Z898,Z898⟩,Z1481,(R u44 (R Z2249 u36 36) 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3353,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z4009,Z1034,Z1034⟩,Z1564,Z2398⟩,⟨⟨(R u44 Z540 44),Z3595,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R Z1215 u120 120),Z4082,(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R u114 (R u100 Z1731 100) 114),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3830,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1380,(R u7 Z1973 7),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3235 u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z3953,Z931,Z931⟩,Z1500,Z2317⟩,⟨⟨(R u65 Z399 65),Z3417,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z4027,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1584,(R u44 Z2440 44)⟩,⟨⟨Z593,Z3651,Z593,Z593⟩,⟨(R u121 Z1257 121),Z4101,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u100 Z1837 100),(R u114 Z2675 114)⟩,⟨⟨Z755,Z3874,Z755,Z755⟩,Z1402,Z2005,Z2869⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3291,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z964,Z3973,Z964,Z964⟩,Z1525,Z2340⟩,⟨⟨Z442,Z3491,Z442,Z442⟩,⟨(R u7 Z1124 7),Z4045,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1623,(R Z2486 u108 108)⟩,⟨⟨Z633,Z3721,Z633,Z633⟩,⟨Z1307,(R Z4130 u107 107),Z1307,Z1307⟩,Z1879,Z2719⟩,⟨⟨Z790,Z3900,Z790,Z790⟩,Z1418,(R u57 Z2076 57),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3318,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z3989,Z999,Z999⟩,Z1543,(R Z2377 u106 106)⟩,⟨⟨Z493,Z3543,Z493,Z493⟩,⟨Z1158,Z4063,Z1158,Z1158⟩,(R u1 Z1655 1),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z673 70),Z3767,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1355,(R Z4154 u120 120),Z1355,Z1355⟩,(R u6 Z1918 6),(R u54 (R Z2776 u50 50) 54)⟩,⟨⟨(R u65 Z837 65),(R Z3918 u106 106),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1454,Z2181,(R (R Z3099 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z3941,Z905,Z905⟩,Z1485,Z2297⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3376,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z4013,Z1041,Z1041⟩,Z1569,Z2410⟩,⟨⟨Z559,Z3610,Z559,Z559⟩,⟨(R u57 Z1225 57),Z4087,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1768 u36 36),Z2640⟩,⟨⟨(R u71 Z721 71),Z3839,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1384,(R u7 Z1978 7),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3244,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,(R Z3959 u107 107),Z939,Z939⟩,Z1510,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3441,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1089 70),Z4031,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1588,(R Z2459 u64 64)⟩,⟨⟨(R Z602 u5 5),Z3684,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1263,(R Z4117 u106 106),Z1263,Z1263⟩,(R (R u100 Z1847 100) u108 108),Z2682⟩,⟨⟨Z768,Z3878,Z768,Z768⟩,Z1406,(R Z2033 u36 36),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3297,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z974,Z3977,Z974,Z974⟩,Z1530,Z2345⟩,⟨⟨Z453,Z3501,Z453,Z453⟩,⟨(R u7 Z1130 7),Z4049,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1628,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z642 6),Z3733,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1318 u122 122),Z4135,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1884,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3904,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1422,(R u57 Z2083 57),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3323,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,(R Z3995 u107 107),Z1003,Z1003⟩,Z1547,Z2382⟩,⟨⟨Z503,Z3566,Z503,Z503⟩,⟨Z1172,Z4068,Z1172,Z1172⟩,(R u65 Z1670 65),(R u114 Z2583 114)⟩,⟨⟨(R u70 Z679 70),Z3787,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1368,(R Z4158 u120 120),Z1368,Z1368⟩,(R u70 Z1935 70),Z2808⟩,⟨⟨Z856,Z3922,Z856,Z856⟩,Z1459,(R Z2196 u59 59),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,Z3945,Z916,Z916⟩,Z1490,Z2303⟩,⟨⟨(R u1 Z370 1),Z3384,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z4017,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1573,Z2418⟩,⟨⟨Z574,Z3616,Z574,Z574⟩,⟨(R u57 Z1232 57),(R Z4092 u107 107),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1778 100),Z2644⟩,⟨⟨(R u71 Z729 71),Z3859,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1388,(R u71 Z1993 71),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3255,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,Z3963,Z948,Z948⟩,Z1514,Z2330⟩,⟨⟨Z417,Z3447,Z417,Z417⟩,⟨(R u70 Z1100 70),Z4035,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1611 u64 64),Z2471⟩,⟨⟨Z613,Z3691,Z613,Z613⟩,⟨(R Z1291 u58 58),(R Z4121 u106 106),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1852,(R u114 (R u100 Z2689 100) 114)⟩,⟨⟨Z775,Z3882,Z775,Z775⟩,Z1410,(R u100 Z2042 100),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3306,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z3981,Z979,Z979⟩,Z1534,Z2357⟩,⟨⟨(R Z472 u106 106),Z3510,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1144 71),Z4054,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1634,(R Z2511 u50 50)⟩,⟨⟨(R u6 Z650 6),Z3746,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1322,Z4139,Z1322,Z1322⟩,Z1892,(R Z2752 u125 125)⟩,⟨⟨(R u1 Z808 1),Z3908,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1427,(R u44 Z2121 44),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3331,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z3999,Z1013,Z1013⟩,Z1553,Z2386⟩,⟨⟨(R Z524 u107 107),Z3574,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1181,(R Z4073 u120 120),Z1181,Z1181⟩,(R u65 Z1682 65),(R (R (R u114 Z2592 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z691 7),Z3806,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1372,(R Z4162 u120 120),Z1372,Z1372⟩,(R u70 Z1946 70),Z2814⟩,⟨⟨(R u114 Z875 114),Z3928,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1466,(R u44 Z2229 44),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3122 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z886 114),Z3933,(R u114 Z886 114),(R u114 Z886 114)⟩,(R Z1478 u125 125),(R u44 Z2239 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3341,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1029 u5 5),Z4006,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1561,Z2394⟩,⟨⟨(R u44 Z531 44),Z3589,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1212 u120 120),(R Z4079 u106 106),(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u100 Z1720 100),Z2610⟩,⟨⟨(R u7 Z701 7),Z3826,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1377,Z4167,Z1377,Z1377⟩,(R u7 Z1965 7),Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3232 u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z3950,Z926,Z926⟩,Z1496,Z2311⟩,⟨⟨(R u1 Z386 1),Z3410,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4023,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1581,(R Z2434 u107 107)⟩,⟨⟨(R Z579 u108 108),Z3635,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1251 121),(R Z4098 u120 120),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u100 Z1829 100),Z2654⟩,⟨⟨Z745,Z3866,Z745,Z745⟩,Z1393,(R u71 Z2002 71),(R u54 Z2863 54)⟩⟩,⟨⟨⟨Z188,(R Z3260 u125 125),Z188,Z188⟩,⟨Z953,Z3970,Z953,Z953⟩,Z1520,Z2336⟩,⟨⟨Z433,Z3472,Z433,Z433⟩,⟨(R u7 Z1118 7),Z4042,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1617,(R Z2483 u108 108)⟩,⟨⟨Z625,Z3716,Z625,Z625⟩,⟨Z1297,(R Z4127 u107 107),Z1297,Z1297⟩,Z1866,(R u54 Z2707 54)⟩,⟨⟨Z786,Z3895,Z786,Z786⟩,Z1415,(R u57 Z2070 57),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3315 u120 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z3986,Z992,Z992⟩,Z1539,Z2369⟩,⟨⟨Z484,Z3522,Z484,Z484⟩,⟨(R u71 Z1153 71),Z4060,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1639,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z667 70),Z3762,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1347 u59 59),Z4145,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1905,(R u54 Z2762 54)⟩,⟨⟨(R u65 Z830 65),Z3913,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1450,(R u44 Z2175 44),Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u54 Z3178 54),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,Z3937,Z900,Z900⟩,Z1482,Z2276⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3372,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z4010,Z1035,Z1035⟩,Z1565,Z2399⟩,⟨⟨(R u44 Z542 44),Z3596,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1216,Z4084,Z1216,Z1216⟩,Z1746,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3833,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1381,(R u7 Z1974 7),Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,Z3954,Z933,Z933⟩,Z1502,Z2320⟩,⟨⟨(R u65 Z402 65),Z3424,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z4028 u120 120),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1585,(R u44 Z2442 44)⟩,⟨⟨Z596,Z3661,Z596,Z596⟩,⟨(R u121 Z1258 121),(R (R Z4113 u106 106) u107 107),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u100 Z1841 100),(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨Z758,Z3875,Z758,Z758⟩,Z1403,Z2011,(R u54 Z2871 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3293,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z966,Z3974,Z966,Z966⟩,Z1526,Z2341⟩,⟨⟨Z443,Z3495,Z443,Z443⟩,⟨(R u7 Z1126 7),Z4046,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1624,(R Z2487 u108 108)⟩,⟨⟨(R u6 Z635 6),Z3722,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1309,(R Z4131 u107 107),Z1309,Z1309⟩,Z1880,Z2726⟩,⟨⟨Z791,Z3901,Z791,Z791⟩,Z1419,(R u57 Z2078 57),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3319,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z3990,Z1000,Z1000⟩,Z1544,(R Z2378 u106 106)⟩,⟨⟨Z495,Z3546,Z495,Z495⟩,⟨Z1163,Z4064,Z1163,Z1163⟩,(R u1 Z1656 1),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z674 70),Z3773,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1357,Z4155,Z1357,Z1357⟩,(R u54 (R u6 Z1921 6) 54),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨Z840,(R Z3919 u107 107),Z840,Z840⟩,Z1455,Z2183,(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z3942,Z907,Z907⟩,Z1486,Z2299⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3378,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z4014,Z1043,Z1043⟩,Z1570,Z2411⟩,⟨⟨Z561,Z3613,Z561,Z561⟩,⟨(R u57 Z1226 57),Z4088,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1769 u36 36),Z2641⟩,⟨⟨(R u71 Z723 71),Z3841,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1385,Z1979,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3245,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,(R Z3960 u107 107),Z942,Z942⟩,Z1511,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z409 65),Z3443,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1091 70),Z4032,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1592,Z2464⟩,⟨⟨Z609,Z3686,Z609,Z609⟩,⟨Z1269,(R Z4118 u106 106),Z1269,Z1269⟩,(R (R u100 Z1849 100) u108 108),(R u100 Z2683 100)⟩,⟨⟨Z769,Z3879,Z769,Z769⟩,Z1407,(R Z2034 u36 36),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3300,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z976,Z3978,Z976,Z976⟩,Z1531,Z2346⟩,⟨⟨Z459,Z3505,Z459,Z459⟩,⟨Z1132,Z4050,Z1132,Z1132⟩,Z1629,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z644 6),Z3735,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1319 u122 122),(R Z4136 u120 120),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1886,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3905,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1423,(R u121 Z2107 121),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3325,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,(R Z3996 u107 107),Z1004,Z1004⟩,Z1549,Z2383⟩,⟨⟨Z506,Z3568,Z506,Z506⟩,⟨Z1174,Z4069,Z1174,Z1174⟩,(R u65 Z1673 65),(R (R (R u114 Z2588 114) u118 118) u122 122)⟩,⟨⟨Z682,Z3789,Z682,Z682⟩,⟨Z1369,Z4159,Z1369,Z1369⟩,(R u70 Z1938 70),Z2811⟩,⟨⟨(R Z868 u50 50),Z3923,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1460,(R u44 Z2224 44),(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3210 u118 118) u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z3946,Z919,Z919⟩,Z1491,Z2304⟩,⟨⟨(R u1 Z373 1),Z3385,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z4018,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1575,Z2422⟩,⟨⟨(R Z575 u108 108),Z3619,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1234 57),Z4093,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1784,Z2645⟩,⟨⟨(R u71 Z730 71),Z3860,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1389,(R u71 Z1994 71),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3256,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z949,Z3964,Z949,Z949⟩,Z1516,Z2332⟩,⟨⟨Z421,Z3456,Z421,Z421⟩,⟨(R Z1105 u118 118),(R Z4037 u106 106),(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R Z1612 u64 64),Z2475⟩,⟨⟨Z616,Z3696,Z616,Z616⟩,⟨(R Z1292 u58 58),(R Z4122 u106 106),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1854,(R u100 Z2693 100)⟩,⟨⟨Z777,Z3883,Z777,Z777⟩,Z1411,(R u100 Z2048 100),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3309,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z3982,Z984,Z984⟩,Z1535,Z2358⟩,⟨⟨(R Z473 u106 106),Z3512,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1146 71),Z4055,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1635,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u6 Z651 6),Z3749,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1339,Z4141,Z1339,Z1339⟩,Z1895,(R u54 Z2755 54)⟩,⟨⟨(R u1 Z811 1),Z3909,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1428,Z2124,(R Z3050 u107 107)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3333,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4000,Z1019,Z1019⟩,Z1555,Z2388⟩,⟨⟨(R Z525 u107 107),Z3575,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1184,Z4074,Z1184,Z1184⟩,(R u65 Z1684 65),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z694 7),Z3811,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1373,(R Z4163 u120 120),Z1373,Z1373⟩,(R u70 Z1949 70),Z2815⟩,⟨⟨(R u114 Z878 114),Z3929,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1468,(R u44 Z2230 44),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3123 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 Z889 114),Z3934,(R u114 Z889 114),(R u114 Z889 114)⟩,(R Z1479 u125 125),(R u44 Z2242 44)⟩,⟨⟨Z315,Z3351,Z315,Z315⟩,⟨Z1031,(R Z4007 u120 120),Z1031,Z1031⟩,Z1562,Z2395⟩,⟨⟨(R u44 Z534 44),Z3591,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R Z1213 u120 120),(R Z4080 u107 107),(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u114 (R u100 Z1722 100) 114),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z703 7),Z3828,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1378,(R u7 Z1967 7),Z2824⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3233 u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z3951,Z928,Z928⟩,Z1497,Z2313⟩,⟨⟨Z391,Z3413,Z391,Z391⟩,⟨(R u6 Z1069 6),Z4024,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1582,Z2435⟩,⟨⟨Z580,Z3642,Z580,Z580⟩,⟨(R u121 Z1252 121),Z4099,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1831 100),Z2656⟩,⟨⟨Z749,Z3868,Z749,Z749⟩,Z1394,(R u71 Z2003 71),Z2865⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3261 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z956,(R Z3971 u120 120),Z956,Z956⟩,Z1522,Z2337⟩,⟨⟨Z437,Z3488,Z437,Z437⟩,⟨(R u7 Z1120 7),Z4043,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1619,(R Z2484 u108 108)⟩,⟨⟨(R Z627 u69 69),Z3718,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1301,(R (R Z4128 u107 107) u120 120),Z1301,Z1301⟩,Z1869,Z2712⟩,⟨⟨Z787,Z3896,Z787,Z787⟩,Z1416,(R u57 Z2072 57),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3316 u120 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,Z3987,Z993,Z993⟩,Z1540,Z2371⟩,⟨⟨Z486,Z3524,Z486,Z486⟩,⟨(R u71 Z1155 71),Z4061,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u1 Z1647 1),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z668 70),Z3763,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1348 u59 59),Z4146,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1909 6),(R u54 Z2767 54)⟩,⟨⟨(R u65 Z832 65),Z3914,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1451,(R u44 Z2177 44),Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3181 u58 58) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z3938,Z902,Z902⟩,Z1483,Z2280⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3373,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z4011,Z1037,Z1037⟩,Z1566,Z2401⟩,⟨⟨Z554,Z3602,Z554,Z554⟩,⟨(R u57 Z1220 57),Z4085,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1760,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3835,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1382,(R u7 Z1976 7),Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3237 u59 59),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,(R Z3957 u106 106),Z935,Z935⟩,Z1508,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3425,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4029,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1586,Z2444⟩,⟨⟨Z599,Z3663,Z599,Z599⟩,⟨(R u121 Z1260 121),(R Z4114 u106 106),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u100 Z1844 100),(R u114 Z2677 114)⟩,⟨⟨Z760,Z3876,Z760,Z760⟩,Z1404,Z2019,(R u54 Z2872 54)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3294,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,Z3975,Z972,Z972⟩,Z1528,Z2342⟩,⟨⟨Z448,Z3498,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4047,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1626,Z2488⟩,⟨⟨(R u6 Z638 6),Z3729,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1312,Z4132,Z1312,Z1312⟩,Z1881,Z2739⟩,⟨⟨Z792,Z3902,Z792,Z792⟩,Z1420,(R u57 Z2080 57),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3320,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,(R Z3993 u106 106),Z1001,Z1001⟩,Z1545,(R Z2380 u106 106)⟩,⟨⟨Z496,Z3563,Z496,Z496⟩,⟨Z1168,(R Z4066 u106 106),Z1168,Z1168⟩,(R u1 Z1659 1),(R u114 Z2570 114)⟩,⟨⟨(R u70 Z676 70),Z3784,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1358,Z4156,Z1358,Z1358⟩,(R u54 (R u6 Z1924 6) 54),Z2806⟩,⟨⟨Z845,(R Z3920 u107 107),Z845,Z845⟩,Z1456,Z2185,(R (R Z3101 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3207 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z3943,Z911,Z911⟩,Z1487,Z2301⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3380,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z4015,Z1045,Z1045⟩,Z1571,Z2412⟩,⟨⟨Z565,Z3614,Z565,Z565⟩,⟨(R u57 Z1229 57),Z4089,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1773 100),Z2642⟩,⟨⟨(R u71 Z726 71),Z3854,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1386,(R u71 Z1988 71),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3246,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z3961,Z945,Z945⟩,Z1512,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z411 65),Z3445,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z4033,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1609 u64 64),Z2469⟩,⟨⟨Z610,Z3689,Z610,Z610⟩,⟨Z1275,(R (R Z4119 u106 106) u120 120),Z1275,Z1275⟩,(R (R u100 Z1850 100) u108 108),(R u114 (R u100 Z2687 100) 114)⟩,⟨⟨Z771,Z3880,Z771,Z771⟩,Z1408,(R u100 Z2038 100),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3302,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z977,Z3979,Z977,Z977⟩,Z1532,Z2348⟩,⟨⟨(R Z469 u106 106),Z3508,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1139 71),(R Z4052 u106 106),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1631,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z647 6),Z3737,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1320 u122 122),Z4137,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1889,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3906,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1425,(R u121 Z2109 121),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3327,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1006,Z3997,Z1006,Z1006⟩,Z1550,Z2384⟩,⟨⟨Z512,Z3570,Z512,Z512⟩,⟨Z1176,Z4071,Z1176,Z1176⟩,(R u65 Z1675 65),(R (R (R u114 Z2589 114) u118 118) u122 122)⟩,⟨⟨Z686,Z3791,Z686,Z686⟩,⟨Z1370,Z4160,Z1370,Z1370⟩,(R u70 Z1940 70),Z2812⟩,⟨⟨(R Z870 u50 50),Z3924,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1462,(R u44 Z2226 44),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3211,Z35,Z35⟩,⟨Z921,Z3947,Z921,Z921⟩,Z1492,Z2306⟩,⟨⟨(R u1 Z376 1),Z3386,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),Z4019,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1576,Z2424⟩,⟨⟨(R Z576 u108 108),Z3620,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1235 57),Z4094,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1798 u107 107),Z2646⟩,⟨⟨(R u71 Z732 71),Z3861,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1390,(R u71 Z1997 71),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3257,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z950,Z3967,Z950,Z950⟩,Z1517,Z2333⟩,⟨⟨Z424,Z3469,Z424,Z424⟩,⟨Z1110,(R Z4038 u107 107),Z1110,Z1110⟩,(R Z1613 u64 64),Z2477⟩,⟨⟨Z618,Z3707,Z618,Z618⟩,⟨(R Z1293 u58 58),(R Z4123 u107 107),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1857,Z2700⟩,⟨⟨Z778,Z3884,Z778,Z778⟩,Z1412,(R Z2061 u120 120),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3311 u120 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z985,Z3983,Z985,Z985⟩,Z1536,Z2359⟩,⟨⟨Z474,Z3517,Z474,Z474⟩,⟨(R u71 Z1148 71),Z4057,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1636,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z656,Z3752,Z656,Z656⟩,⟨(R Z1344 u59 59),Z4142,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1900 u69 69),(R u54 Z2756 54)⟩,⟨⟨(R u65 Z821 65),Z3910,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1431,(R u44 Z2130 44),Z3052⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3335,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4003,Z1022,Z1022⟩,Z1557,Z2390⟩,⟨⟨(R Z526 u107 107),Z3577,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1191,Z4075,Z1191,Z1191⟩,Z1687,Z2594⟩,⟨⟨(R u7 Z695 7),Z3816,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1374,(R Z4164 u120 120),Z1374,Z1374⟩,(R Z1952 u118 118),Z2817⟩,⟨⟨(R u114 Z880 114),Z3930,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1471,(R u44 Z2233 44),(R u57 Z3116 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3124 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z3935,Z892,Z892⟩,(R Z1480 u125 125),(R u44 (R Z2247 u36 36) 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3352,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,(R Z4008 u120 120),Z1032,Z1032⟩,Z1563,Z2396⟩,⟨⟨(R u44 Z537 44),Z3593,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R Z1214 u120 120),Z4081,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R u114 Z1725 114),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z704 7),Z3829,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1379,(R u7 Z1968 7),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3234 u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z3952,Z929,Z929⟩,Z1499,Z2315⟩,⟨⟨(R u65 Z396 65),Z3415,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4026,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1583,(R u44 Z2436 44)⟩,⟨⟨Z590,Z3645,Z590,Z590⟩,⟨(R u121 Z1255 121),Z4100,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z1832 100),Z2665⟩,⟨⟨Z751,Z3873,Z751,Z751⟩,Z1395,(R u71 Z2004 71),Z2866⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3263 u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z962,(R Z3972 u120 120),Z962,Z962⟩,Z1523,Z2339⟩,⟨⟨Z440,Z3489,Z440,Z440⟩,⟨(R u7 Z1122 7),(R Z4044 u120 120),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1620,Z2485⟩,⟨⟨(R Z628 u69 69),Z3719,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1306,(R Z4129 u107 107),Z1306,Z1306⟩,(R Z1875 u5 5),Z2713⟩,⟨⟨Z789,Z3897,Z789,Z789⟩,Z1417,(R u57 Z2074 57),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3317,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z998,Z3988,Z998,Z998⟩,Z1541,(R Z2376 u106 106)⟩,⟨⟨Z490,Z3540,Z490,Z490⟩,⟨(R u71 Z1156 71),Z4062,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u1 Z1650 1),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z670 70),Z3765,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1353,Z4153,Z1353,Z1353⟩,(R u54 (R u6 Z1915 6) 54),(R u54 Z2768 54)⟩,⟨⟨(R u65 Z835 65),(R Z3917 u106 106),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1453,(R u44 Z2179 44),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3200,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,Z3939,Z903,Z903⟩,Z1484,Z2283⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3375,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z4012,Z1039,Z1039⟩,Z1567,Z2404⟩,⟨⟨Z556,Z3608,Z556,Z556⟩,⟨(R u57 Z1223 57),(R Z4086 u120 120),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1763,Z2627⟩,⟨⟨(R u71 Z720 71),Z3837,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1383,(R u7 Z1977 7),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3242,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,(R Z3958 u106 106),Z937,Z937⟩,Z1509,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3427,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4030,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1587,(R u44 Z2448 44)⟩,⟨⟨(R Z601 u5 5),Z3670,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1261 121),(R Z4115 u106 106),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R (R u100 Z1846 100) u108 108),(R u100 Z2681 100)⟩,⟨⟨Z761,Z3877,Z761,Z761⟩,Z1405,Z2025,(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3296,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z973,Z3976,Z973,Z973⟩,Z1529,Z2343⟩,⟨⟨Z450,Z3500,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4048,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1627,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z641 6),Z3730,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1317 u122 122),Z4134,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1883,Z2742⟩,⟨⟨(R u1 Z795 1),Z3903,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1421,(R u57 Z2081 57),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3321,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,(R Z3994 u106 106),Z1002,Z1002⟩,Z1546,(R Z2381 u106 106)⟩,⟨⟨Z501,Z3564,Z501,Z501⟩,⟨Z1170,(R Z4067 u107 107),Z1170,Z1170⟩,Z1661,(R u114 Z2571 114)⟩,⟨⟨(R u70 Z677 70),Z3786,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1365,Z4157,Z1365,Z1365⟩,(R u54 (R u6 Z1925 6) 54),Z2807⟩,⟨⟨Z847,Z3921,Z847,Z847⟩,Z1457,Z2188,(R (R Z3102 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3208 u118 118) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z3944,Z913,Z913⟩,Z1488,Z2302⟩,⟨⟨Z368,Z3382,Z368,Z368⟩,⟨Z1048,Z4016,Z1048,Z1048⟩,Z1572,Z2416⟩,⟨⟨Z570,Z3615,Z570,Z570⟩,⟨(R u57 Z1231 57),(R Z4091 u106 106),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1775 100),Z2643⟩,⟨⟨(R u71 Z727 71),Z3858,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1387,(R u71 Z1991 71),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3247,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z3962,Z947,Z947⟩,Z1513,Z2329⟩,⟨⟨(R u65 Z412 65),Z3446,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1610 u64 64),Z2470⟩,⟨⟨Z612,Z3690,Z612,Z612⟩,⟨Z1281,(R Z4120 u106 106),Z1281,Z1281⟩,(R (R u100 Z1851 100) u108 108),(R u114 Z2688 114)⟩,⟨⟨Z772,Z3881,Z772,Z772⟩,Z1409,Z2039,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3303,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z3980,Z978,Z978⟩,Z1533,Z2351⟩,⟨⟨(R Z471 u106 106),Z3509,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u71 Z1142 71),(R Z4053 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1633,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z648 6),Z3739,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1321 u122 122),Z4138,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1890,(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3907,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1426,(R (R Z2112 u106 106) u107 107),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3328,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1009,Z3998,Z1009,Z1009⟩,Z1552,Z2385⟩,⟨⟨(R Z522 u107 107),Z3572,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1178,Z4072,Z1178,Z1178⟩,(R u65 Z1679 65),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u7 Z688 7),Z3803,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1371,Z4161,Z1371,Z1371⟩,(R u70 Z1944 70),Z2813⟩,⟨⟨Z873,Z3927,Z873,Z873⟩,Z1465,(R u44 Z2227 44),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3227,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z924,Z3948,Z924,Z924⟩,Z1493,Z2307⟩,⟨⟨(R u1 Z377 1),Z3388,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,(R Z4021 u106 106),Z1057,Z1057⟩,Z1578,(R Z2430 u107 107)⟩,⟨⟨(R Z577 u108 108),Z3623,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1246 121),Z4096,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1826 100),Z2647⟩,⟨⟨Z735,Z3862,Z735,Z735⟩,Z1391,(R u71 Z1999 71),(R u54 Z2860 54)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3258 u125 125),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z951,Z3968,Z951,Z951⟩,Z1518,Z2334⟩,⟨⟨Z428,Z3470,Z428,Z428⟩,⟨(R u7 Z1113 7),Z4039,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1614,Z2481⟩,⟨⟨Z619,Z3708,Z619,Z619⟩,⟨(R Z1294 u58 58),(R Z4124 u107 107),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1860,(R u54 Z2704 54)⟩,⟨⟨Z781,Z3885,Z781,Z781⟩,Z1413,Z2064,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3312 u120 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z3984,Z986,Z986⟩,Z1537,Z2363⟩,⟨⟨Z477,Z3519,Z477,Z477⟩,⟨(R u71 Z1150 71),Z4058,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1637,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R u70 Z661 70),Z3756,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1345 u59 59),(R Z4143 u120 120),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z1901 u69 69),(R u54 Z2757 54)⟩,⟨⟨(R u65 Z824 65),Z3911,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1434,(R Z2142 u58 58),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3337,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4004,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1558,Z2392⟩,⟨⟨Z527,Z3578,Z527,Z527⟩,⟨Z1194,Z4076,Z1194,Z1194⟩,Z1693,Z2606⟩,⟨⟨(R u7 Z697 7),Z3817,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1375,Z4165,Z1375,Z1375⟩,Z1958,Z2819⟩,⟨⟨Z882,(R Z3931 u120 120),Z882,Z882⟩,(R Z1476 u125 125),(R u44 Z2235 44),(R u57 Z3117 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
